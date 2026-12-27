import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3326247) (lf 548899) (lf 548899)) (node (lf 29140078338053) (lf 15302418532) (lf 29140078338053) (lf 29140078338053)) (lf 680003) (lf 6913024035)) (node (node (lf 918828891648401540) (lf 3342673) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827026571307) (lf 1053962173398220994) (lf 136905372803273)) (node (node (lf 954848892909928580) (lf 3473789) (lf 954848892909928580) (lf 954848892909928580)) (lf 132503030849709) (lf 12544200349672429617172) (lf 16175177937)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 14698569883) (lf 16980582593))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 14227767375) (lf 125905424130181) (lf 125905424130181)) (lf 117111747322053) (lf 13134568226422340206660)) (node (node (lf 5435957257) (lf 3211609) (lf 5435957257) (lf 5435957257)) (lf 26941055082509) (lf 13758931085) (lf 16040943787)) (node (node (lf 5972877321) (lf 12482723847) (lf 5972877321) (lf 5972877321)) (lf 417827) (lf 12617969311018801217558) (lf 2056371)) (node (node (lf 6509830175) (lf 16644407340) (lf 6509830175) (lf 6509830175)) (lf 139100906021045) (lf 68725718556749) (lf 3285391))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 123159530176596) (lf 6912532515) (lf 6912532515)) (lf 127008023060679) (lf 13208364209916567371846)) (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 1966215) (lf 102814874558611) (lf 102814874558611)) (lf 12148170917) (lf 6510288983) (lf 8389615723)) (node (node (lf 123705863938193) (lf 12482797626) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244511) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 900812293645844612) (lf 3375433) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 57727112241161) (lf 138553498501216) (lf 57727112241161) (lf 57727112241161)) (lf 128107132035271) (lf 1621353597059760200)) (node (node (lf 1946329093) (lf 3285391) (lf 1946329093) (lf 1946329093)) (lf 12819226791) (lf 102157552558725185994768402) (lf 9298240007368015970476)) (node (node (lf 121506572230805) (lf 126454307012636) (lf 121506572230805) (lf 121506572230805)) (lf 170428463366166) (lf 136904298930377) (lf 208915598884956)) (node (node (lf 15235063971) (lf 116561118134336) (lf 15235063971) (lf 15235063971)) (lf 105565935485086) (lf 1008928926708908190) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 2031683) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1728707) (lf 15772475619)) (node (node (lf 385041) (lf 3375445) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 7315529805) (lf 1925227)) (node (node (lf 5838659603) (lf 3383707) (lf 5838659603) (lf 5838659603)) (lf 106114751766673) (lf 121510599237781) (lf 1007699)) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 53332555817045) (lf 16712081633))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 15033172047) (lf 125906229436549) (lf 125906229436549)) (lf 125907571875973) (lf 13134568226422339960868)) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11068532857727317475340) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 1261056275651919880) (lf 1597575) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 12550840499) (lf 118211661586583) (lf 1126035161941164210)) (node (node (lf 6509830173) (lf 12080144436) (lf 6509830173) (lf 6509830173)) (lf 106115557138605) (lf 105180088500219139439820828) (lf 3391749))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 16644735060) (lf 127004935774371) (lf 127004935774371)) (lf 1646665) (lf 13208364209366475784230)) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 12685058213) (lf 5973385289) (lf 1007707)) (node (node (lf 1008911880453062800) (lf 117660227125306) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 532543) (lf 9298167940976811344028) (lf 3293455))) (node (node (node (lf 24740957921293) (lf 3490121) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920688686960707141640) (lf 138553766936676) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 5704425477) (lf 3359091) (lf 5704425477) (lf 5704425477)) (lf 1450033) (lf 14698602707) (lf 7449960551)) (node (node (lf 6936696433977169445004) (lf 94569274638376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16711590057) (lf 6376104027) (lf 139105067049149)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (lf 175926223028256) (lf 53332690051153) (lf 3375389)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 13422420040) (lf 99517413499043) (lf 99517413499043)) (lf 55531042054213) (lf 1876069)) (node (node (lf 1433759) (lf 3490133) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 7315628109) (lf 7449960547)) (node (node (lf 118208171532435) (lf 3506559) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607889) (lf 990910679573217428) (lf 679987)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (lf 9224218816401005428890) (lf 51133398294557) (lf 138554573062336))) (node (node (node (lf 13221601413) (lf 3408183) (lf 13221601413) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 15435874383) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7822338331541218279556) (lf 1062977070778040484)) (node (node (lf 11879456905) (lf 3440993) (lf 11879456905) (lf 11879456905)) (lf 103915460059301) (lf 909391) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 14228185172) (lf 32437673631771) (lf 32437673631771)) (lf 12550824083) (lf 9076770979996205891734) (lf 136356019618006)) (node (node (lf 4362346513) (lf 117659824472116) (lf 4362346513) (lf 4362346513)) (lf 103915996946589) (lf 121510733455517) (lf 3482023))) (node (node (node (lf 4899086345) (lf 3547567) (lf 4899086345) (lf 4899086345)) (node (lf 1035923583082487942) (lf 126458199326806) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 44535120437257) (lf 9076843046387410583718)) (node (node (lf 10403111059) (lf 3178857) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 8855446076609906966728) (lf 132507057627309)) (node (node (lf 85837127537679366701088780) (lf 102265050841116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 846776247694688404) (lf 119311441764553) (lf 16980599003)) (node (node (lf 6644080675) (lf 16107651130) (lf 6644080675) (lf 6644080675)) (lf 4228341791) (lf 6510338139) (lf 3358995))) (node (node (node (lf 9887797121271134814221) (lf 3244363) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 10920940892388331913224) (lf 2031856) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 876611) (lf 136904835915977)) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 51132995625029) (lf 132507192090855)) (node (node (lf 8117414157133615890572) (lf 11274838056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16644571304) (lf 8255135771) (lf 139104127525053)) (node (node (lf 29140078338083) (lf 13422362691) (lf 29140078338083) (lf 29140078338083)) (lf 12953575585) (lf 12986944727638820388896) (lf 3522847)))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 125357748158536) (lf 95119098552453) (lf 95119098552453)) (lf 46734412128261) (lf 59930162520101)) (node (node (lf 1140957193) (lf 3424599) (lf 1140957193) (lf 1140957193)) (lf 1053944579064422562) (lf 14832771277) (lf 15906726115)) (node (node (lf 1543675913) (lf 11274616839) (lf 1543675913) (lf 1543675913)) (lf 3959857203) (lf 1761367) (lf 2023635)) (node (node (lf 1318945) (lf 123156845821996) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 53332555767837) (lf 3195139))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 2031823) (lf 3154452519) (lf 3154452519)) (lf 56630687899719) (lf 1892455)) (node (node (lf 14027202705) (lf 3375461) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 1958095) (lf 13429720636300764741676)) (node (node (lf 10404369013426501156891) (lf 15033491552) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 169328347856916) (lf 53332287348821) (lf 2040025)) (node (node (lf 87046201075363972919820304) (lf 16107601972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7084401006900703232156) (lf 123709890928797) (lf 3178761))) (node (node (node (lf 110512261111941) (lf 3162439) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 125359358771296) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527527676485877768) (lf 57731273498697)) (node (node (lf 1946329107) (lf 3309933) (lf 1946329107) (lf 1946329107)) (lf 12819243183) (lf 5839167571) (lf 139104127393965)) (node (node (lf 88521223397525) (lf 10469629980) (lf 88521223397525) (lf 88521223397525)) (lf 4228177943) (lf 136903762043081) (lf 1135045110511911098)) (node (node (lf 87650737709102135901454371) (lf 13087801408) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 516143) (lf 6376087639) (lf 3473689))) (node (node (node (lf 112710479126669) (lf 3457357) (lf 112710479126669) (lf 112710479126669)) (lf 15637749925) (lf 1794253) (lf 132506789388457)) (node (node (lf 117108525670533) (lf 3375485) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 12544200349672429731908) (lf 1076488969238724782)) (node (node (lf 6375612447) (lf 116559507521576) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957909018) (lf 14832853147) (lf 210014908956734)) (node (node (lf 55528357437477) (lf 14362894422) (lf 55528357437477) (lf 55528357437477)) (lf 12953460897) (lf 1859683) (lf 3457315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 15435874371) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 15504023779)) (node (node (lf 918828892453707908) (lf 3195219) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438613270563) (lf 1679437) (lf 132506789159081)) (node (node (lf 954862087049461892) (lf 3506557) (lf 954862087049461892) (lf 954862087049461892)) (lf 106114751766697) (lf 119311307530437) (lf 16175177905)) (node (node (lf 86441664369572614550798358) (lf 16107503656) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 138001528610971) (lf 16846119067) (lf 16980517089))) (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 14228774996) (lf 99517413499013) (lf 99517413499013)) (lf 125907840344261) (lf 13134568226422340206628)) (node (node (lf 3288604689) (lf 3277149) (lf 3288604689) (lf 3288604689)) (lf 59926672416805) (lf 15906611405) (lf 15772442795)) (node (node (lf 1261025489326342152) (lf 12483354682) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 417811) (lf 12617996333166656798742) (lf 1859795)) (node (node (lf 53330676293663) (lf 138550008840236) (lf 53330676293663) (lf 53330676293663)) (lf 103916399599773) (lf 51132995575837) (lf 3293443))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 125358553464916) (lf 6912598055) (lf 6912598055)) (lf 7896134315035445444742) (lf 13208364209916567371814)) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 53331750363153) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 2031623) (lf 120407060603027) (lf 120407060603027)) (lf 12148170901) (lf 5973401673) (lf 8389615707)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 4362592315) (lf 139103053652125) (lf 3211535))) (node (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 126459138850916) (lf 26940786647049) (lf 26940786647049)) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 3557007381) (lf 3309935) (lf 3557007381) (lf 3557007381)) (lf 16040452263) (lf 14430150867) (lf 9298226494919463764140)) (node (node (lf 121506572230797) (lf 16107405340) (lf 121506572230797) (lf 121506572230797)) (lf 1396149972701069334) (lf 1117015867454570696) (lf 1711436586065690716)) (node (node (lf 11476983971) (lf 117660629778496) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 1004422578034032798) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 2031811) (lf 95119098552483) (lf 95119098552483)) (lf 1859779) (lf 15504007331)) (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318609451) (lf 5436448781) (lf 7449976939)) (node (node (lf 253975) (lf 3408255) (lf 253975) (lf 253975)) (lf 132504104607917) (lf 119311307415701) (lf 1007667)) (node (node (lf 14966595743) (lf 102266124582956) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029098) (lf 68725987057755) (lf 16712081601))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 15034081376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 130307766132901)) (node (node (lf 9731940489) (lf 3342687) (lf 9731940489) (lf 9731940489)) (lf 11068532859376786243596) (lf 663631) (lf 68726792478821)) (node (node (lf 1261056276323024904) (lf 13422362631) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 12148170915) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 35736342732817) (lf 109963242962996) (lf 35736342732817) (lf 35736342732817)) (lf 106115557138589) (lf 123709890978005) (lf 3416479))) (node (node (node (lf 2751537157) (lf 3473729) (lf 2751537157) (lf 2751537157)) (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (lf 44535120453701) (lf 9076870068535266394310)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 132506252353737) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 92369446043676) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685058197) (lf 6510288969) (lf 1007675)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (lf 4362592303) (lf 9298167940976811278492) (lf 3326223))) (node (node (node (lf 24740957888517) (lf 3539273) (lf 24740957888517) (lf 24740957888517)) (node (lf 10920940892388331929636) (lf 16108011622) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 5704687637) (lf 3391859) (lf 5704687637) (lf 5704687637)) (lf 26941189365801) (lf 14430134419) (lf 7449960495)) (node (node (lf 8117414157133615939732) (lf 98967321215016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711688361) (lf 6241869851) (lf 16980484317)) (node (node (lf 24741763391523) (lf 16107700288) (lf 24741763391523) (lf 24741763391523)) (lf 1441187619047604256) (lf 12986944728738600517712) (lf 3391773)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 116561655005256) (lf 125905692565667) (lf 125905692565667)) (lf 46734143692805) (lf 59930430972003)) (node (node (lf 1695903) (lf 3539285) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 7315496973) (lf 7449960491)) (node (node (lf 86871553228934) (lf 3539327) (lf 86871553228934) (lf 86871553228934)) (lf 8855301943827497287824) (lf 972894631594852500) (lf 1666398938913718322)) (node (node (lf 12819095703) (lf 13892943916) (lf 12819095703) (lf 12819095703)) (lf 9224227823600260169882) (lf 68725718605853) (lf 136355549806784))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 1966159) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412634141899923931268) (lf 1044961022799544484)) (node (node (lf 14026940553) (lf 3490145) (lf 14026940553) (lf 14026940553)) (lf 95119232770189) (lf 1712335) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 14362001415) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 9076798002144061472918) (lf 2040055)) (node (node (lf 6509830161) (lf 123157382692916) (lf 6509830161) (lf 6509830161)) (lf 139100905971885) (lf 139103053766813) (lf 3514795))) (node (node (node (lf 4899282953) (lf 3178821) (lf 4899282953) (lf 4899282953)) (node (lf 1035923583015338118) (lf 16107880534) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 99135754527527676485877828) (lf 9076870068535266164902)) (node (node (lf 14161240211) (lf 3211625) (lf 14161240211) (lf 14161240211)) (lf 91277957943850287122169894) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 10478164982626875818004) (lf 105563585773596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 4228276263) (lf 136903762043093) (lf 16980598971)) (node (node (lf 2886000675) (lf 16644522042) (lf 2886000675) (lf 2886000675)) (lf 516155) (lf 6510338135) (lf 3375385))) (node (node (node (lf 86321394720901) (lf 3260747) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879653543) (lf 16913399932) (lf 11879653543) (lf 11879653543)) (lf 876635) (lf 136904835915945)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 1302559) (lf 13087604776) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 55528894275619) (lf 14227767363) (lf 55528894275619) (lf 55528894275619)) (lf 1581247) (lf 15101321437) (lf 3178785)))) (node (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 16107765832) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021381) (lf 55531981545509)) (node (node (lf 5435957261) (lf 3473751) (lf 5435957261) (lf 5435957261)) (lf 1417261) (lf 15906513101) (lf 16846266603)) (node (node (lf 5972877333) (lf 11275395112) (lf 5972877333) (lf 5972877333)) (lf 3557187619) (lf 52232775720983) (lf 2023603)) (node (node (lf 2214846493) (lf 125355869110316) (lf 2214846493) (lf 2214846493)) (lf 139101174472891) (lf 68725987057741) (lf 3227907))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 16912449615) (lf 56628003282983) (lf 56628003282983)) (lf 98530627489893313900199942) (lf 61029942616103)) (node (node (lf 7674638256168252833928) (lf 3391845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 1712209) (lf 132507057873125)) (node (node (lf 10404369013426501148690) (lf 15301927012) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387137825643986964) (lf 48934106603593) (lf 16712016089)) (node (node (lf 106113677910173) (lf 16644472884) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808193998979228) (lf 123709890863261) (lf 3326217))) (node (node (node (lf 110512261177481) (lf 3211591) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241189) (lf 126458870415456) (lf 57727112241189) (lf 57727112241189)) (lf 99135754527527676485861384) (lf 57731273498665)) (node (node (lf 3556941843) (lf 3211631) (lf 3556941843) (lf 3556941843)) (lf 11745452199) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (lf 170428463464486) (lf 123709622493385) (lf 2072701)) (node (node (lf 11208532131) (lf 109964048269376) (lf 11208532131) (lf 11208532131)) (lf 516127) (lf 6376054815) (lf 3490073))) (node (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 1925325) (lf 136904835899593)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681342992) (lf 12544200349672429731860) (lf 16175194349)) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (lf 11585104751532957843482) (lf 14967070931) (lf 210014103650366)) (node (node (lf 29139809902597) (lf 15033172035) (lf 29139809902597) (lf 29139809902597)) (lf 1581217) (lf 6913040483) (lf 3178789))))) (node (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 55528357404677) (lf 1966147) (lf 55528357404677) (lf 55528357404677)) (lf 1614019) (lf 15772459235)) (node (node (lf 139271) (lf 3227987) (lf 139271) (lf 139271)) (lf 58826892337187) (lf 5436448837) (lf 136904835670185)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 121510330785989) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 16644374568) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 9224371956933029675162) (lf 16980517057))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 14362001487) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 13134550210374361710628)) (node (node (lf 5436088337) (lf 3211615) (lf 5436088337) (lf 5436088337)) (lf 11068262641749675245580) (lf 14832738445) (lf 16846250155)) (node (node (lf 10330573015638220111880) (lf 12885426183) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 3959840803) (lf 12617996332616565440534) (lf 1859763)) (node (node (lf 2214830097) (lf 102266661453876) (lf 2214830097) (lf 2214830097)) (lf 139100906021037) (lf 68725718556701) (lf 3326211))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8486430125394151096454) (lf 13208337187768711561254)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 2031751) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 53332287332425) (lf 8389615675)) (node (node (lf 1008911880453079196) (lf 12482895930) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592303) (lf 9298167940976811344076) (lf 3244303))) (node (node (node (lf 15944059559941) (lf 3424585) (lf 15944059559941) (lf 15944059559941)) (node (lf 57727112224777) (lf 16107995236) (lf 57727112224777) (lf 57727112224777)) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 5704491029) (lf 3342703) (lf 5704491029) (lf 5704491029)) (lf 16040583343) (lf 14698586323) (lf 9298240007367613317292)) (node (node (lf 88521223348365) (lf 16644276252) (lf 88521223348365) (lf 88521223348365)) (lf 12953493673) (lf 1117015867454554312) (lf 208915598770268)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (lf 1441187619047604256) (lf 1843297) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 16912449603) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 15772442787)) (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 7315497029) (lf 7315742819)) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (lf 132503030833297) (lf 121510330671253) (lf 811091)) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029082) (lf 53332555816989) (lf 16711950529))) (node (node (node (lf 10000375941) (lf 3522869) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 15301640271) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 117111747289221) (lf 130307497435301)) (node (node (lf 10805715085) (lf 3375457) (lf 10805715085) (lf 10805715085)) (lf 97318390292645) (lf 647239) (lf 59930565189677)) (node (node (lf 1261056276323008520) (lf 1695879) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 12148170899) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 53328528777233) (lf 12080242740) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472885) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 4899020805) (lf 3506497) (lf 4899020805) (lf 4899020805)) (node (lf 127005338427555) (lf 123159664394326) (lf 127005338427555) (lf 127005338427555)) (lf 40136939708425) (lf 9076870068535266394278)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 123709085524113) (lf 139104396091597)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (lf 12148056213) (lf 12691792317210438565960) (lf 8255266875)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (lf 4362592287) (lf 9298167940976408625308) (lf 3457297))) (node (node (node (lf 42334217805837) (lf 3162443) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940888539839889416) (lf 16644882534) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622125) (lf 14698569875) (lf 7449927727)) (node (node (lf 8117414157133615939724) (lf 102265856147496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12886376616) (lf 6376087635) (lf 16980484285)) (node (node (lf 29139809902627) (lf 16644571200) (lf 29139809902627) (lf 29139809902627)) (lf 175926222913568) (lf 12986944728738600517664) (lf 3490077)))) (node (node (node (node (lf 1597603) (lf 3326251) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 117661166649416) (lf 125906229436579) (lf 125906229436579)) (lf 55530236715013) (lf 57731139264581)) (node (node (lf 927837191354318982) (lf 3359063) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 100344827939109294114897932) (lf 109412288176133265261609002)) (node (node (lf 117658348609670) (lf 10469212167) (lf 117658348609670) (lf 117658348609670)) (lf 1466419) (lf 990909030104334484) (lf 2056439)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 53332555767885) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3473719) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1966287) (lf 1368103) (lf 1368103)) (lf 8412670172895966150788) (lf 1062975421309026468)) (node (node (lf 11879587985) (lf 3514795) (lf 11879587985) (lf 11879587985)) (lf 130303739125925) (lf 1695943) (lf 59930162339885)) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 9076798001593970114710) (lf 16712130777)) (node (node (lf 6510092321) (lf 125356405981236) (lf 6510092321) (lf 6510092321)) (lf 139100905971869) (lf 123709890928845) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 16644751446) (lf 1384489) (lf 1384489)) (lf 99135164195684672269221896) (lf 9076870067985174806694)) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 8855446076609906966672) (lf 139104127590573)) (node (node (lf 10478164982626875817996) (lf 10469531676) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 4228276247) (lf 123709622509769) (lf 16846250171)) (node (node (lf 6644097059) (lf 138550948364346) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 95117487743109) (lf 3293515) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879653541) (lf 16913465468) (lf 11879653541) (lf 11879653541)) (lf 12175328519692063703106) (lf 136905372803301)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 46734814781461) (lf 1080995317913796814)) (node (node (lf 2214846487) (lf 109962437656616) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 14832853203) (lf 210014909087838)) (node (node (lf 29140078370853) (lf 14228676692) (lf 29140078370853) (lf 29140078370853)) (lf 12953575585) (lf 15101305041) (lf 3359011)))) (node (node (node (node (lf 4630585349) (lf 3522861) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 16644636744) (lf 99517145063557) (lf 99517145063557)) (lf 97926090784102505085681668) (lf 59930430971973)) (node (node (lf 2214731785) (lf 3490135) (lf 2214731785) (lf 2214731785)) (lf 26941055131685) (lf 14832738501) (lf 15906726059)) (node (node (lf 2214780937) (lf 11543830572) (lf 2214780937) (lf 2214780937)) (lf 3557187603) (lf 12617996333166656897094) (lf 2056419)) (node (node (lf 35736342749213) (lf 126455380754476) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665325) (lf 53332555702301) (lf 3252619))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 16913129596) (lf 6912548903) (lf 6912548903)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 87421711769747) (lf 15435874311) (lf 87421711769747) (lf 87421711769747)) (lf 1387137825643986964) (lf 5973401685) (lf 2056315)) (node (node (lf 123705863954589) (lf 138550545711156) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 139103053717709) (lf 3178765))) (node (node (node (lf 756683911430455428) (lf 3227975) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 16107962464) (lf 26940786663433) (lf 26940786663433)) (lf 119310502125765) (lf 57731273269289)) (node (node (lf 5704425491) (lf 3244399) (lf 5704425491) (lf 5704425491)) (lf 12819226795) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 121506840682651) (lf 117658213859356) (lf 121506840682651) (lf 121506840682651)) (lf 170428463464470) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 11476967587) (lf 12885549120) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 105784551419033653416149022) (lf 3522841))) (node (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 1794243) (lf 136904835899561)) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (lf 97318524526761) (lf 12544182333624451366932) (lf 16175194321)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 11585104749883086422042) (lf 16846151899) (lf 16980582641)) (node (node (lf 55528894308389) (lf 15033983072) (lf 55528894308389) (lf 55528894308389)) (lf 565315) (lf 7181475939) (lf 3211559))))) (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 1966275) (lf 55528894275589) (lf 55528894275589)) (lf 1630403) (lf 15369789603)) (node (node (lf 253969) (lf 3277139) (lf 253969) (lf 253969)) (lf 58827831877675) (lf 6241787981) (lf 8855486620552901755048)) (node (node (lf 188435) (lf 3359103) (lf 188435) (lf 188435)) (lf 132503030833321) (lf 117112149942421) (lf 1007715)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 138001260044443) (lf 1810525) (lf 16980385985))) (node (node (node (lf 78582687194285503361908741) (lf 3424565) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125905692565637) (lf 14362992726) (lf 125905692565637) (lf 125905692565637)) (lf 117111478853765) (lf 13134568224772871192612)) (node (node (lf 5436219409) (lf 3277151) (lf 5436219409) (lf 5436219409)) (lf 11068532859376786292772) (lf 15906480269) (lf 9224444023324234498218)) (node (node (lf 1261056276323024916) (lf 12886007872) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 3959840787) (lf 119311441649815) (lf 1728691)) (node (node (lf 4362346525) (lf 105565196386356) (lf 4362346525) (lf 4362346525)) (lf 139100906021021) (lf 68725718491165) (lf 3350935))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 16107864148) (lf 96218610196643) (lf 96218610196643)) (lf 8486466157489704943750) (lf 13208364209916567142438)) (node (node (lf 5570224147) (lf 3408231) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 12396644407632502292496) (lf 139104396091621)) (node (node (lf 102815008776339) (lf 16912449543) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 6510288981) (lf 1007723)) (node (node (lf 1008911880453079184) (lf 116560715481146) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4362592287) (lf 8265136760400524181660) (lf 3260687))) (node (node (node (lf 24740152582149) (lf 3457353) (lf 24740152582149) (lf 24740152582149)) (node (lf 57727649128457) (lf 16644866148) (lf 57727649128457) (lf 57727649128457)) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 3556941829) (lf 3482023) (lf 3556941829) (lf 3556941829)) (lf 8781505959783715651750) (lf 14295916691) (lf 1957999)) (node (node (lf 121508719730837) (lf 138548935098396) (lf 121508719730837) (lf 121508719730837)) (lf 16711688373) (lf 1794139) (lf 16980598973)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 175926223028272) (lf 53332690051161) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 16913031292) (lf 125905424130211) (lf 125905424130211)) (lf 55530505183301) (lf 8634112179769926238370)) (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 5167947789) (lf 7315742763)) (node (node (lf 712727) (lf 3473791) (lf 712727) (lf 712727)) (lf 132504104607913) (lf 990910679573217476) (lf 811059)) (node (node (lf 12819095707) (lf 13087637548) (lf 12819095707) (lf 12819095707)) (lf 9224227824150619963546) (lf 68725718605909) (lf 16175079617))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 15302516836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377182341) (lf 1062977070778040516)) (node (node (lf 10805715081) (lf 3408225) (lf 10805715081) (lf 10805715081)) (lf 97318390292621) (lf 778319) (lf 68726792478765)) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 53330676293661) (lf 116560312827956) (lf 53330676293661) (lf 53330676293661)) (lf 106115557073053) (lf 139103053766869) (lf 3457285))) (node (node (node (lf 2751602697) (lf 3522881) (lf 2751602697) (lf 2751602697)) (node (lf 783718705347707014) (lf 125358687682646) (lf 783718705347707014) (lf 783718705347707014)) (lf 57729796874309) (lf 8781695141208057757862)) (node (node (lf 12013707411) (lf 3539303) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 132505178546321) (lf 139104396091565)) (node (node (lf 10477894764999764770828) (lf 98966515908636) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 103915996881045) (lf 123709622509781) (lf 16980599019)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 1826911) (lf 3490065))) (node (node (node (lf 9887797112474236461060) (lf 3195211) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10920940892388331929608) (lf 138553901154406) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 876621) (lf 132506789404841)) (node (node (lf 46732801122309) (lf 3539315) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 1744981) (lf 13503516619794991923246)) (node (node (lf 8117414155484147122316) (lf 105564391079976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16644473000) (lf 6376087579) (lf 16980353213)) (node (node (lf 55528088969251) (lf 138551351017536) (lf 55528088969251) (lf 55528088969251)) (lf 12953575601) (lf 12986944728738332016672) (lf 3522845)))) (node (node (node (node (lf 873787397950718084) (lf 3375405) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 59930162520133)) (node (node (lf 1187857) (lf 3408215) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 14027432133) (lf 16040960235)) (node (node (lf 2214780949) (lf 10470088732) (lf 2214780949) (lf 2214780949)) (lf 434227) (lf 990910679573102740) (lf 2023651)) (node (node (lf 14966841503) (lf 117659287601196) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 68725987057749) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (node (lf 2751782947) (lf 2031695) (lf 2751782947) (lf 2751782947)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 14027071633) (lf 3539297) (lf 14027071633) (lf 14027071633)) (lf 130303739076749) (lf 1827023) (lf 68726792233005)) (node (node (lf 10404368998033204142098) (lf 15033171975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328347856932) (lf 1777753) (lf 2040041)) (node (node (lf 53330676293649) (lf 126455917625396) (lf 53330676293649) (lf 53330676293649)) (lf 139100905906333) (lf 139103322218709) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663461) (lf 138552827412566) (lf 26940786663461) (lf 26940786663461)) (lf 99135754527523827993837576) (lf 1908841)) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1728595) (lf 130307497500845)) (node (node (lf 10478164982626875768844) (lf 109961632350236) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 3422871575) (lf 136904298930391) (lf 16846119099)) (node (node (lf 6644129827) (lf 12885450816) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 6510338079) (lf 3424537))) (node (node (node (lf 95118293082253) (lf 3342667) (lf 95118293082253) (lf 95118293082253)) (lf 11342749833) (lf 1679555) (lf 132506789388489)) (node (node (lf 99516339626117) (lf 3219847) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 51132995510293) (lf 1080995317913600174)) (node (node (lf 4228128799) (lf 11274936360) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909034) (lf 16846135515) (lf 210014909087806)) (node (node (lf 24741763391493) (lf 14362001475) (lf 24741763391493) (lf 24741763391493)) (lf 1581245) (lf 8302034753247350751392) (lf 3424547)))) (node (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 3288473609) (lf 3539287) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 15906480325) (lf 16846282987)) (node (node (lf 5972959255) (lf 12080021511) (lf 5972959255) (lf 5972959255)) (lf 483379) (lf 12617996333166656897046) (lf 2056403)) (node (node (lf 4362346527) (lf 16107536428) (lf 4362346527) (lf 4362346527)) (lf 103916399665309) (lf 68725987057693) (lf 3260675))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 117661971955796) (lf 3154436131) (lf 3154436131)) (lf 98531217821735768159698950) (lf 61029808136231)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 44535388905489) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 1966087) (lf 102815008792731) (lf 102815008792731)) (lf 169328347742228) (lf 53332287348809) (lf 1024123)) (node (node (lf 106113677893777) (lf 105565599039546) (lf 106113677893777) (lf 106113677893777)) (lf 4362592315) (lf 121510330736797) (lf 3195149))) (node (node (node (lf 900799099506311300) (lf 3342663) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128487) (lf 16644833376) (lf 57727649128487) (lf 57727649128487)) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 46732801122323) (lf 3260783) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 86322065875085) (lf 123155772080156) (lf 86322065875085) (lf 86322065875085)) (lf 170427658059798) (lf 136903762026697) (lf 208915598884972)) (node (node (lf 12013838499) (lf 13893107776) (lf 12013838499) (lf 12013838499)) (lf 106115691405471) (lf 123710025195735) (lf 3162395))) (node (node (node (lf 918820095555379332) (lf 3244369) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 1925339) (lf 128108474212521)) (node (node (lf 810733704834072708) (lf 3441021) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751783085) (lf 12544200348022960848916) (lf 16175177961)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 94905178124557991190806554) (lf 14967070875) (lf 16980582625)) (node (node (lf 55528088969221) (lf 15301640259) (lf 55528088969221) (lf 55528088969221)) (lf 581699) (lf 6778806307) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d2612c33915ae048a611c54701d6307a56ac329073a0d42412c54701d6165c0968ad5104930860958bcd07d92f9e2fd865b17762f9c3114c1f825a2b5c19c4c1d862e0d7a60dc4e3183315442884c178b5e161260ac5b90ab6145a609c6a10e0930462898c0f8e4e0d42606c8b10be122fe385870f0ec622fc3114c0b8b2e13ea604c3bf063e0f9454e8bfe980f1c2427d4c05862e0cda601c10b020e2a4a5f2c1fd16bd222e2088be4904b20944458c0186762cb638884fa90132cb44044b83970613ea5ffc10f06b92f6618482ff01292cee0d485f096671d7445fcb3b117d1f762a58bd88fb72ccc3ed47d791e61f5a3dac7b50fb91f0e3e1808a97fb2b5c0964bfb909220cc5e04bf980fa0afa3d8c7b110112fde1418a8a97eb1c7439b863097e72a5c138480791e6201a5f8c22506a12fbe331863097db03945ec4beb863e0efc11e8bc1162a09ba54bca97100d21c6438847497d3069c1f44be7917620125f2c5fb0c412f8e2a381b5024d2f862a284110a012f660d48bd897bf086c3184bdd881a14025edc54917b3014c0964bd78cd218c25eac0eb09f9228e0fb827090e7228c3d0c4750f4221ca5e9c07d05812f4645a87da979f0f945e6ca970fad2f2e3b187070c452f261d28291057d2f1e18c8abe978b180c39784410cce19425e1c72b0ce207225e0c23d06b52d965b2875e977f00ec01e835e977b188c383875e9777196c11e826a97731c2c58e4bb7847a19741364b01836a2c043af4bb38b5e2eca44ac0eb067d08ce4848894845b08b40048232976b02d404a4bb389ca14525d8c603084a199c3194baf844210bc3194bad8bbe13a42954bab83d20cda5d4c3c907cd2b46568883a974f2acc5cd4ba589ca143a5d1ca9b11f12e8635d8b9f8c0a18ba436c4210a1d1e5e3cb886d08e92e7618c833697371cfc3af4b9986320cf4559875e972f23cc47f4b958d2e1bdc17282df071507262208b470e4619420e2c1c5011a07225c9c09f013a0faa5c8c1910afe17825c7c4d90a3d2e36075854906721c4427e4b8b8e960dda5c4c70b0ef12e1e4dd81fd14cd2e16523878314812e0e47f888d91e622325c0c3d306b92dfe26b852e96fb1c2c3b04b7b884a18ba27fc4db0b1e13fa5bcc68f0c4d2dde38e877296eb110429a4b738c0e18c25b8c86f08e91fb61ce838c8f671ecc3f64b6f851e0e425b6c5c116d7138c2884b3587ba2cd25b4c5d30ef12d5e1c6839103122d5a17ec2fd01292d9e391851096cb1de45b1caf311f12d8656784fc96bf0c5c19d4b5d851e0aea5adcacf06792d66198832f002d2d5e16e809496ab180c3174b5387662d461088350969f089436a86308fd723f43f54b4d8d521c125a5c6c70c612d261f68335908e0c5c19a4b4788821cbc2984b458e7e1acc3af4b438e8a1d825a0c72b0e5a111a59fc7170c612cf638a838c90370aac40d875e9677239c4804b39884a18ca123c20b05fa091c13d4b37880a101c2344b3587be0252599c8b512052cc616c818901292cbe1078632965b1ec441447ef8f6a1fba40dc90111ce206a45dc8fd1175125e272851088d711ac234849708691eb63d688b09657136427e47e191ee1f8240cc8fd10312ca607a8b20964f2c9c181830713d52c9e4c6830f133d2c961c08846901f23dc4074b238e421dca4fac9f5002d2c8627380d4917b23cc45e463d8c7a1dda58fc63b0eed2c7656d83e696370efc5514b1995e622b258bc5d30a3d2c5654d88029627181c3194b1187a61de2417c82f12121f4a587c08b08ea1f0c586c8f710dd2c2e23f85ca8f6f1edc4174b09881a144a281c7230a0618ca3dbc7b7160f21141f44b058b721442581c5b70a212c0655583ec916722d44594aff8bda23ee47d88fd115d2bf6271853095f70f241f44adb8eee241e56d8906919323cc4644af9885e145241cc7b510712bde33e863095eb16640d785ec95e724244834af1919223cc4864aef8ea61ca2576c6030cd219320c6c18d01a2044a575c5d30f6e225428f47ab8ba617b219ac7ab104a0cd2574c6030c992b9e486883391e620ca572c90d15c723cc44c4ae189ca1ca256fc23d0c852b760da83ea95b72424422482d8f6a20b256cc4e30a552b5e4128ad591fa1f52569c6a90ebd23a6389876111d22b4648488f8959f22444154acd8b4a1d82565c7b709ae2b2647487128f73022c02a87c111ea1ee2563c0fb06a12b1603b82c08f97217c3d3c08b0f4e1f2a561c07701292b062cf85ec957f07d419b4abd80ee02ea55dc203066d094e0f18252956f19d455b4ab98d9608943184ab78d9618c255ac1fd066d2ace54488fe91231ecc4484ab186320ce214cc2c1057a077414c4aad836a2ab2557caab07d12ab61f487611557211c554c8fd11f52a9e2768728954b17ec0fc823d0c46190c45c88c592122312551c2f1154308f41f28a9f86b62a764228a9b921220ba54cc007002208ba54bc8f310912a560ab815300d604cc0988a938006022c3cc88f70f851e76001879b8f3a1e6a548c8e7117d2a3e18b8338909f1ed44274a8d91fa222a545c00308ea1e6c478887095131eb44134a878e8a1d7a542c14507212a0e417835c870323f441241c187460e0415e41bd838206f404a4a8186d226e253fc9c3139a271c53ec41109f129ee11e86430e1e0d6a53cc51f0e220d7253bc4250a1d) (ReplayFast.packedGroup 6 0xd9c4f083bf17d2069c1788845109221345518c0915361f5c5228a3f0e56182c6018b85142619c42208c5f0ca12e1651089f300a604b40958b8501c22fb2601c31f04720d6a5c2c0690f82130c5c24b99874601dc15c4b718e3e14425acc9fb145224dc5494b41851e31ec00a4b3d866231bc0094b1b866231642df814100261d541c644cd899a02ea507c31712120ce4505c3811061281e3ab858494031d5c0a485df0b0927f6296852f0e5e11124fcc6050e5127d6198832f08f9276618d831d0f39263e251849f0a2924c63ab88f507190bfe1cb82ff061224c24b9c71b167925062e885d310ee1e843e787a50bfe0c3249ac331164124c659a8095027e0e2247bc5790eae23dc496c32f072124a638f851292371c9c28a4909862e0d7247ec31706b523de3ab847d11ea0cc41c8464f8c9e1c5c32948f5829211f2479c01311a923c6393832f11df101428a48ed8d961afc00a887891d71e543ce87fb10e21ac410448e7857a0ae435f86cb002a002c11848e187462d6246fc7451731235e18f8b1a802f250400b48a9927222a244ec9491139221e4a28886910b249c44248d5926227d2441c935110521e649d887890eb246c43a4843923a210a465c751182d12064968480880f011c203453f85ca14fa45ac4b51681094e0228252888f12d42234443896a110a222c4b5088910fe256843e887b12b421e443b895a10ea21fc3ff087d10f61ff843c88770ffc21d44819252120200ac0150901002e00584808027004c2404017940e005a454c9fd002d22765078016910f282c00b488593b2005a441c9f9002d21e6500801690eb25cc00b4843931e005a23ec47d002d101e20380168813102400b447788ee005a202c405002d102e20580168f4b210c3d2481590862052400c84310011f9e42187e68f77210c3dd4475915211d2045c8a90115000e45480028f3f23843cf486991c2237a270c8f109c1219e47888d48fff23c43ff485d91e221723e6c8f70f99216647b8b708f3323dc3cc47bf91ee1efa3d7c8f50f5d1f7e47a87de90a323d442c418390a2060a406c85110192076428881c8fe323cc3f847c991e61f22432c8f310c91f4647e87d08f4723f43d1483d91fa20f23e0c8b50f81207e45a889c8ff322d4434449591ce12523e2c8e70f8902a647380a8804f239c01347f791ce232a3fac8e710cd1a56484869485a7242416941d992120762064c90901911c4e47787128fe323b438947d191d61c4a34ac8d70d29138644284e08f9f221c27047cd9106138224ac879092911d643a847485a7207c16941d98fea07623e4c7f703b11f163fc81d883071fc40c140c98fa20322054c7cd01511f063e780a881171f2404547af8f82022a3d4c7c50115009e3d780268f471ea401340038f46000a3cfc79f00051e963d280028a7f1a5c37d86f6889714fc2254b5988fa2d625f6c03b180521be258886e972b15145f64b3789722e52235cb3708d52a9632d8aa48f7300e43dc4c878a7a321a0e4c72f039130b63968c2c982f139460b4bc38ab22f0a5e4c6c517912d4e1958b5297030c7c5c04245807a0912270c40109c1131625584c4883f0ff420f46ef89621bba2eec4af0bb910761fe841c80ab00e402a443f807e10fa21ec03f087910ee01f843a898f12ac2634b41880e2d02218c40508610176020805c80bf010402f44d38966134a26ac4b309a9134625984d08227010c089411580860452129c2db04a509460228250849f011412745e1896e1782219c40508651bd625c86f48def12e437b460f8816183a2f1c4b70bc5111e20384468887101c22146f989721be2222c407088901860208060987b0b7c61e4b91896e2e420c6c043031932362fd86429917301c3b04c898e5e11043254c8789b2043c28f438f871e022a299c5a50a65321618e831b03f61e72641c7170c692c362ee8475161a22923ccc7990005320641e88fd121531fe208845696632a44314484190a2210241dc90910752b2605a8b30861b24245644301861a0c0404a4c7d851e0e2a63dc75507151e6e09b80030f361f8a437c4750dde21bc47b88da98f314bc391864c98ef2cb419c4c758946129415e4c738ec231c6559833e97072e0c3b04c6f8eaa0a441c54c6d83fa2992635c6cb0c6d31a62ed85d9161d319e2088c6598a613e23f9c7f30115112e2f5844b0a391fce3e088f50fe5318e3978aec98831b2c10d863695072424541453381da3102296c52d0e3214ca630c73f0ec1317e11a835a8f8f1cbc2208532871f23843e34389871e1c841c44abd861606fc55e4c5d8946171262dc31717812d662bc8c5902d201ec5ac4c598aee15e41c64c579396174c4e44abd899e2af262ac07702d110d6202843498a71c3427a862498a3136427d48278e7e209a575caeb11f1313e3738776989b15d42b9852a9897127424c846298930c5c55f4c478ec21c2427c4c4589b21482621c6b314c9173633b862e8b93173423c85c89883209c19c4b97820a14ba413c827172e1d8261fc1050b9e14ba61ec6a1052d30ee105828f057130e614781e6986f05040b5433d86320cf261ac73f0ef11e5647a87950005215647888549867043c0944c31820e04a244cc10f0352147c3d6c5ed0f5a2262617c31701c63092616c5570a5d30ae2a9852e98532b3c27d4c278e8a167c3b0487790ee)) (q (ReplayFast.packedGroup 6 0x213454d8a8d0fae22cc62f4ca38f0e292a44cc3e311320dc465189d519631df44e84ca988821192651cca3077e0c7c07281a717d221144248a9b0fae2ffc5e08bdb11e6325e52b8a6f192e287a64dc441025a049c024810508d22d1c20684d709f923ce07281a7077e2fa442487d717b60c7c4228a9b17fe2f04653884d1166211c546877f11e6317c2a38a4d192e296a62fc0e5025a049c025804f18be16642f8850109560ff45bf4c5f93f628a45bfc46b06b523ce0d380e5142a285c2a3859917c617b427d81050b9e2dfa44cca4b14921e1e3be8a46887f0054479423f982e08fc21f896b12da252c4c2878706ce25ba3c3c0e5063e14dc1df81a717d221144238849109a2a6c54687d711662ffc096897b0ab2155c4ba897d0b3217c42288500887f08fc60b843f1342262465c874d929a03944c58537077e32645f485610ab221244cc89970fae043c5f1443f847e14dc60b8cc3087e27b45048a75128628dc4e98965063e03943c38a5f07a616640d48cb7025a049c025804f19662224235835b106220f43a6446b847232c221fcc9b0a6e32a421f85610ab2331426c846b0b32174c44c443f81ca14dc62f843e9233014c48c443f8a6e33142ab846b199610fc0d4859901ca04b43e987d50fb21f5c54d87eb151a1ec445881570a0217b42f8806907fa12bc1b389ab123e3322665c1a90b32039449289d713ba276c02987dd0fa61f543ec87d715361fac54687b11162055c28085f100d233262278591152a331e1e78c02998b278c1b389b0998714dc1788cc1141228dc4e98965077e03940d383e7108a21243eb812d1966049a660c2f10a6e33042b08559198625444af895d036a3022661c2f101ca069c1f6884510921f5c0968127021e27244fb8a25077e32ca660c2f10a6e32644a8891512aa255c18f83bf00a60f9c4228849153620ec57987d717fe25742ab895f036a325409580dd01d2042c65fc31f0e962e2c1bc8779050615bc3cd4c938fc604da11fc23f192532f600a8013110d32ee1b3898499730d9c4c64cb7863e1f4c3ea8a9b0fd60d6c6018157046e01a454a4cb584fe2a4a659c04f00960c7c54d835b180632c611b8bec9927324c657c9ed195b29d4655c78514e132a64a7836712a5326e4df83671349324e60689ef06ce26f262fc10f18be1f4c094843f80a610fa62fc10f0f7130363c0877d13d526763eb8c0c923304a43e987b995362e022d1c9eb06ce26e22c8c23703d609b2235c9b306ce279221fc9db06ce26aa1bac4ad0f9610fa11fcc17047e0dd44b289670a8e1dfc4af43758392261c4c285470b2107260e489a11346151c3bf89988393151c09089d313aa1dfc4e5412185e2069c1f68849100e21145798a9b0a7a15241df88d706ea048452a8a6d08820724648852c8393173c3a5877882430c7c29e812114ae325c53741218a7a0c7c2a38b81020a0484235877f149a296c62f81c888d7195c338867b04e207e45314375943a287c3be8a1a847f326c11f894d12a225944a582f1063e0efc1f3884515362ffc5e0895d192e258211fc44908d625a44b68977123225c44c38985063e0efc5f480e5034e21144238849153620ec3f58a8d0fae049c096810b133a168c1ba87b9047e0d6a2d1c06b0b45267603485a382ae16642c8c77f12f911ae07281a70b2226844d1898b063e0efc5f4884510922a6c3eb8bff178204b40938997133a329c02481050ce21df45a3844117861c8c275840908d6076c126864b0c621a5c37b4591834e039417883ed108a211c424883b151a1f5c09681270072012c0278105021e0a045048a3713a629541df88d706ea29b40e58b4709d6221a140c3c9034e039417883ed10921f5c096804f009600e40938847151a211441d8a9b0502283451d89d506ea0c7c649428181ca069c17883ed10921f5c093812d009e012c01c8847151a20644228a9b194a0a041908c92850327144e0810705e203942248bed0f3a1e5411c885306b61c4427d84fd0b46164420f887103f20a0435682a6994b069c07282f107da21243eb812d009e012c093884d1166211c546884515360c7c6018c930216041c652877f16b1329e395872d14a1329607285990be2140425583fd17d9326e64d89651947259c650c77d12c5327e3328603193b18cc318849f0861326e64c896912da25dc48c897112ea0c7c1df8be901ca069c4228847109220ec54687d7024e04b402680510e9b0dd42b8c28317150dd608380e5063e1e945f6827f06ea0ddc2b887090e9a13ec2d18876993303940d38c95992a0efc4c589c305e2014c1f68bcd025932561f4884510922a6c3eb8127025a012c029804f13e228444e18c03063e2fb4649c23706b5305e4e389af12f2292c524895b132a305c6498c6f8a6e28844f983bf17d2069c1788845109221346048a9b0fae201c51f8c030ab2155c5098a4100a61f7409580e10f8231bc5f647c180d2130c3e04c17932a256c4bc8c1719262a8e18f83bf17d2069c17888451546302454d8a45147e32545098c9797020d6c0828235178532562a5877f1481323e0fc8270982f26544ad8979182e323c649c36713c1323e18f83bf17d2069c1788845109221345518c0915361f5c4038a45147e300c2758c8f14262d1c648c1051701323e0298b8518df08dc0f58268982f256c18f88d50396) (ReplayFast.packedGroup 6 0x299451786cd002a002c43c4d2d8d9e34b24cdc99f0d8e266a6a2c3db07b21f0a6a1c9d910e135060f786229a7f0c6c18e81fb0f3a33aa69ec04f036204b269dc1af07d134e61088bd3002934de18f8d169a6b16242f64d33807600e40954d31890e12142804d2f87660ed44a64d2d8daa2992695c40908161ca2694c4ab095e17ba693cbc1182d34963f985dc9a47136c1864d2188020ff427e4ccb8e5e199c66543c1833e0f041f44d1f8daa1dca68ec2f703620faa68dc19f0302049a3f9c4db0ad213ea0bcc17702f21de20dcc7f30371346625884af0ee9345e20084030619340e3a585d71a0534560f785ff18a60c325bbcb770c69021e04389871a222612689c3e306d934463be89829a1f1b9c3264d0d970220bc5f14d0b8fe2243266dc10f0ba6336a684c0eb19ed341e08281269a0b136c2c484fa9a070f5c3bc45cd88461732680c12f0b9e161267fc091011a0c4a67ec74f0d821dca67dc3c3122d10fe005843e97d30f0c5f447bd8c4a230c460882d11220cec3888bd480df0aac153806f050e1e5c3de4c6f93be31ba67cc89515ae2f6a67bcab10702211c67ac3c307d133ce01d803902512026404827099e32c941f44cef8fee20a2676c1f5169133ae1e583cd0f5133a62fd865b0c45339e262879710f533960728599172a1f545468be099c71d2c1e18b6899c307e43114cdf836a069c4af4cdd951a335266dc4d90a8e2f8c28f8cd984661f4a66bca8d0a0133562a380e50b3213ea669c74b16d1334630186650c61333e325865105c61bda666c40d0c49332e2208603178a192c17186f7049e1a5c0ed8630998316242ca8876992f130c25e8c9a810f021c64b8cc099931ea442e843c998708f432d8cc2998b08f4661c5fb0c89330653a89ef0f1629ca65fc381178d325e0438c97197132f60058cbc997332ac4f64cb781160e3c40987e5051232ce09b837e993717442eb8b0e9933013c0d9812c992f021c6064c95809609b2064c4dd020e03224c9c2f300d20aaa421c993133e1b34005884290f3004c43c4c7f89ba13ea637c0150026002c4424b8595ce1dda043c08715f70f8c1b8491d81ee03c444340878392021a44cc381108e2ea21dfc84715f50a064238381157d07261f1833306d904860758338810f072452589d5137a22644d1808712ce330c0d380e502420a02043c3bf063e245c4228a9b17fe295c41d88490fae2bcc51d8a0d128e292c0a6891d0a6e15642ab8a1f14c2014c0da812b025a041c043491d829a0efc18f8917108a2a6c5ff8af3170a1d2c5c0891d0ef2041c085856f026e17743f388aa970b0efc18f8917108a2a6c5e08a6f17fe295c42487d7108e2a34579883b147628344a38a4b036a151c6378b85143d31be18f8bff178229bc52b8a3b141a251c525867119360374043c0e9197e021c5bf48999132292a60bc74b0eee0dfc1668693177f022c47186ee91330efc18f889912ce069c0728be9108a212454d87d717fe2f045ed8c9691330ec460b873907620a6c44c83bf063e2f045378bff14ae28ec506894717020d6c08282351786287c5df8b85863e0efc1ad8235170204143a58bc117fe329c1f185e5036a1e443358b8507d6211457987770ef21b9c2e78c78970b1524029831f077e0d6c11c8b8102162f045ff82f704be2dfc1ba80e91709300e3fa87d8913322645dfca6111e71e245394899906624341df874b0ef2173c3bb8a9b108a20dc5e88831107a053418f8a3b128e06d42a385d30bae17441f58a5705ee0bbc396808b071e204c3f28bbf06fe1a4c14481cb180622720e4c1c9113223cc6584c5f8e46192a60bc07b01ee05c2479c3b70efa23cc03d817101ee26e2479c7390efa1dfc1db829b11e620c441b8a9b106620f45e88845121a291c1df831f029a1d2c3bb87790962173c52e81b50a8e174c2eb85d107d60bdc17789b914a624fc396808b071e204c3f28bbf06fe1a4c14481cb002e300e07884eb02d606342974bbf826e0304083812691e70efc18f8bc117fe1df43bf874b17020d6c5df8105021608d411c8a4711e629740da854707d60bdc12f825d06ea28cc5028a5314d611ac5e180e914362e1609684130fb22a8e3fa845691e7329c3be884510922bcc43287770ef21b9c2e788f315461dcc38f852f14a52a8e2a386d514a629ac5328bc30a5a286c21b80530cbe31fa479cca70efe293452d852f0e461cdc3264869886e14b23a6c6930007000c4098288839321a40e4423f8efa267a0e4c23f12a2262c4e381a7198603940e482818502325211fc23f00321dfc479894d132a317c3a681c891e7300c1df831f0efa1dfc60b884515362f045ff8af310762e2c5c08bbf06b60a0c0828107021608d45c288f3154628fc5e18a4498073304637895a9547069c1df8917108a2a6c60188490fae21346598aa30a8e32625c2c955197d2a8e178895b14262a8c5c24cb39482257c0908c98847f08fc434ccb1077e1df460b8845153620ec579899f077e300c18f8bc10e962e043bb8779020e042c4344843802600544214ca58e4614aa434c74b029a24745c5856f050e04dc3f288690ddd305e48b899e923b0bc41f38379107a211a48bc2f107cd08fe60b823f123a248c48b83bf198604846524b7f87a60c7c5bf8b8091330f8c44c873906e1317e1df831f034e2fa442288471092))) (q (q (ReplayFast.packedGroup 6 0x2c541b04e5981d2104c094845709fa39645958105086e135c29889c89d0304a473fc0dd01d21e6270ac58f161d347668e8e149cf70ec4607c0fb181e2c1268ec657124227044e2823d13a21a0433a89c3139a014c1e48e7b109e20e44068d1d06b60d84136826f06420c8c08581ff05de2a4a73dc65713a21a044e18675139a0f242fd80530c72248c222823d1962275449089c1138a230c46789130c86191421c89c9186a1bb437485cf1bd2271c208888b0c4a1ac40ff81ef1cf609bc17b8c9b1cfb1e244e54e7b9006201c54d884906c234745f64e79878e0f1441c880d04da09bc0ff81ef05ee2fb43e18e779baa0d7a55fc23d07921cfc18b88fd1cd620c4482891307021d7c3b08777186a2ad455f84910dd239d62b486b89ce71e244e84e6b862e213c41688391cd60f9a5c2c6510c9608d43738b8511f939c62c58e6f8e861d82736c7610ebe12442c588709cd70d6c12b83369cd30f2447e4e6785ee06dc1f64e6581ae038c58289509cc7038c0d38bfd97fa0cfa730c0d70b0e144272fc33f066e397607389d89cb71f0c3d4879913b2036c19c499d933a04b2614c0eb1852241447f882d111a31da614c0eb16fa1d8409087091851396629b8cb113aa2cac28089c90b2e155c4e547bd88221ef272bc8bd11fe2e6a57fcaff0ec139565798c349ca70fa45e6812a91f723ec3b04e5183522b02727c6ab173539363b08ddf1205321619c8c85067d191e57886469c9710e422c4e49924227044e289131216213c5548d750ebe1d843d385870b16124453b88770d562732722ce451869391e4868c349c8b2b942914e438b3e3182589c675162539065cd83c9155d1bfe37f8772919b23342914dcb8bf6372a71fc7730e3a18c271ec5310a56065471dc0cb022538e65798c4e9c3f387c5114e27906e20cc40f890d1c4d3886710862e9c671d1c7194e37918a218271ac4e30a1d38ce3a48b0e9c6318243944e2f8e921dd2716c10f14f3150453c4e2b8e1a189a67cc0eb19f133a60fe8ce89c531504511884504662bcc713c51f0e122da2712c4370a45388e3888d649c4300dc2184a9d953a242242bc7a510ad387e5928338956b0c5c55a4e1d86be20bc0944e1b867e282c1af4e19821e283a70bc0eb141d2cc659888289c2b273c33589d08f7b03ac3de4e138eee1c245ea4e118c4a230c707c82d1809383608781269c1710bc01986369c13181c10a8b389c0f0da44d24e058352049a701caf316d1380654e83ea919b207c4664dff90920f926fec36912d937ee08285cf13f92fce5f983ec9bf3213c5114df78e4e14426fac679169537ce3f888fe9be30f1c0d183e89bdf151c18b80eb181637b65678338953f06d41e883e90e162a7a6f5ca9b06b537a6396855315b1379e26484a89bcb081c19d4c7d865e31f26f1c33102820e326dacbff1b6a321a5c6c31707920d725b0c381151a2e323dec1fd0f7a1c3c3868b610675378621d885d10e11ef60fe87bc9bbf2f444598127187e17b23e5c7cb087537763fb88349bb7143c2888035086524a6494849d16e1376602580e10259375e38587769bab0c8419187989ba710943198dd18e46144a3d6c5470f5a321a6e7c859078e0f143e14dcd8fae22c26e5cdc30d662a44480875e9b93174c3ba4dc78ebe367e55983369a2b15142cb876111fe22f444688f90822197c5f08dbd1b3a13e435886ab0e22137462988771a2a07fc3d24acd81ca16946cf8acc9b8b2acc5a14dc38d6633826d4c5471b51370639586510c960b8e171824e9b7f08946354dbd8822197c6ddc6210e1a13e26dcc607157136de1bc80c50d1f0ddc1bc868f026e1f9c43b4bdb81ca069c5ed4d9d89b6163c6ce87609b6b207c41b4db38a7a165c3ae88f911fe240c119888d116636a2595c53d165536c61d880f106a136be2a385971b3e1d726d6c32d0656221a628c53d18a136ae348830c9b53165c26c85d31816147c08b85ec9b4f0f4c18f8cd315ce2ffa6d2c86511fd368e06b84fc955b151c60543d18b2e2ab21e7c3d1079e1ea26d0c32d0e51367e47f888d0a01367647f888d09f135de5148d7696030bc45804d9b8c062ae2562c3091589366626e84fc9b2f01dc0b84d958b9e30d26c9c17b026d36460ba81810bd9363e4078d8d91b61bba6c5c3250bfe1f42193c32709ba1f42566c74515993626164886e99671a4c6594d879436294c5e28a6a9aaf0c7c0858d569b0b21c42ff879c9b070bbc1e583e69b0301ec0b84d539aa60dda6bfc31f178135f61e9877691b30f4c1bf42fb90420bea35cc6b908ea23626bdc6eb0eed35e649f8a05161d35de49b89fb161d35d617b81b107d935ce4b183b1133d35c64af83b1133121ce0d0810b025516a643985a89adf05ec1bc4d6d92be03c407b88a883af0c340eb837e895712ac25785ea9ad710041fe84f89a8317fc6a04d678c06199c3184cf399e634845874b758e5e2dd2451cd670f3a012c4514d69826e0de26b3c1eb046e09aa6b2c35b08d60d726b1c1b10f513586303840a9abf181c31a4d5d889210c26adc04b03fe09c26acc6930511355e1e8835c9aab03745454d53864e1e726a8ca3d002a002c009889c9a9f173c3bc4a23836a0fa221fca23087d21e66a388789a9b0bcc1384d4b809e06940964d498d9e1b645174d478d8e1b4c517ca35002a002c009801690f3) (ReplayFast.packedGroup 6 0x175c3bc47db93ca1e2c52e4363821e0f4c1b18ae716d104963ed81249c972aa45a24e4981ae36ba1b1c31f07a60d8a723ce471482150451f4e478a8e14f452649d38d1e2e6a1d6c3a1075a274c1e189ec9c0f06d46174dfd81ce01340964b038a9e2c0a6edc6090de219526cdcba30ec136162cb87609a3b169462847bd8a92197c3de4cf9800e00441184cf18b3e2bfa3f6c3290fd932c6271854f0b6e376a369ca390d821b4c65e4bb5830a2ed2366ca390d9a1af465e4c2f80a6152c09642e185ba0b840f34c2d89da03342c24bdf86a20ea41b84b6b980e1d72596c3b1158d0cee0fe831d01b60cea27ec4fd0e1a18822c6c58d0ba217b254ec8710f9e1d1c18649d58bfa36122c9c5931cdd190e16482c70c85272e0f9879c9393198c6cd49c78b861b343b9496d837e25b24e2c6f10c1232224e1c6f10c1219324e0c20913a526961838bd292db06ec04a495182d605a425280809243180c5e282e3191122d630186cb17bd226625084308ff7028404e85ee8f2b1c2c5ff437595362a34596835c84130dd44b6820906d60da44df89a507920c5c08e8e1712121e5454d88451445047608c811d19e20ce23fac4e30aa61442292c7410d5e1d7a104c2090a4a26fc3fa89c71a3a269418b889902411fd63fa85e509de1e523fac525137e08244e581b507da21243eb87f51392043c2a0812a8feb32c44ea82090a4a26fc1ba896d13961fd44e3855309c606d41f6884715520e041b489a5062e25423fac1b507da211c554859718c108261048e73139508261048d1d134a32c44ea87d98b2e151c6144209938e08243cac9c7139615741ba896d196227544e089c506d60da44df89a507920c5c1e289c909c639945078339020a208c61683c795e636521e2c3170e7e043c5ff8a0f106220cc0718aa9121a2e6c3b08c350eee15a4248868b0b510efe37b808f00bd08261e3837512da24844e089c506d60da44df89a5036a0c5c1df85370aa6157c60f89c91386039c06d810f02561f4c3ea87d915360e043fa8bff06be0cdc1e281cd0f321e5472d87fd0ff6029c17a82450412196472543bf8bca0dd44b6836b137e06d454e89c9021e15041df812b09ae22d43e94a9d89c60efa483c90714450efe1ba896d06d626fc1b489a5036a0efc18b8cb113aa0e0455489518e7e273a1e3c37512da042c4a889cb06d60da44df89a5078e2a746f8495199f227241ba896d12a2067c1b589be92a3042c2ab837512da0da44d28317184a30bc06b80eb12a2271c2dc8b6a99f30dd44b68cf9062e381a68ec3751bf933e61ed8bff1066243465889d50bb630d262bc239046e2a4a58ccdcd025529e60ca8112939f0ce473087609247165c61448b58466315c28f489b953623141af8645020a10dc298437586ea26fc292c78b13a1148608785430872149429087110e1a0d7c6ee86448a4b227c44d88390fee0d7c387864486eb0f2465889d506ea2c644e343758a4a0dd47398c5686eb29e44918cf9116a0dd44e1855f0882138c4e7852f047a04141b089d115361e244228a231395149665889d50e7e33e421b837513861de448989111072207c29289c90882138c68e89ce8a4b043c5ff87110a4929e667c8437196227542e78a7909ae138c4e4810f0a4a2b8c7234a798b9e33e41ba89c31a3a273c2208a791391347611e8cf906ea270c2af84371962275439f87791226243c41c87f717820d84387810b13a219243c486ed1c92272a67cc375138629e44e4872d0ab233e42718de910c617ce71e85f30a2133e64e38cb113aa2c6639f89d10f120f444e54a9f9baa1f0a53cce731962275439f810f0a32272c62b8b691226244441c881f14f10dd665889d500a627441ba89c9021e150c1e4873f1cfa29fe0da8b6902561ed448949cd95522e6a227c7110a410dd61e4872d089e27441f182551962275449183750aa6138c3c489cb06da152c0da873f10c610dc4e680d701f625442cf8e4c939b152c27180530892144c288840d0b0e262c2e789fd020a04ac3e987d915361fd41b0825f08ad262e3bc8b190bd9218e27185530e5a37a457e8e3d032a1444329c5730bc10dd622782f11316274417b82ef1a3a32c44ea89c706ea273c11e8789153e272a1bac9c70a92146402989210c72194c4e6865f08221e244e581b514fe1f54431812b08ae042c1ba4a7f996227544e38597139a197c2a48449124227044e28a8d11762f8453f8dbd01d2037426d8c530d621aac0f78a8a8ca71b2c301878919a22ae44e581e9134a06d467c444f80a632c44ea89c1138a194c4e887891396152c0da8e83138e165c1e48add108a211c424884d15362a343eb88b3025604b42f880e9089e130c27c846b0e220d6a741cd1d0892194c4e8865d139e197c4e68e8307923a2a741c6030e5632c44ea89231392110c08786510c9608d4373873f079239663bb8ae706c1194e1e48652963b043c21c8c448ca7014c2248d1d196227544918e591392110c0878e83046a08f44e7872b0ca61b9c39f8b1c9cb327440298cb113aa27044e2872d1d16271c2a48789139606d42cb8add108e21244268a8d0fae201c43288b31cb204ac13785f1098611aa745c053089232c44ea892309c6154c3c489cb0a9606d456e884510922bcc3eb8c351bf604aa744c10513f93a1e07d8b049d0b035c0964e8384de)) (q (ReplayFast.packedGroup 6 0x1452473c2bd0da2239a4bac97d12ea25ec4c389810ba610e40878e449dcb08445964ebb8dae0052561c28f001e00245b783a3065e20247938015168218344968755077a063c3948ac317f23ccc79682bd03d2084436286bf18763ccc15e86a902c21034396872b09de3cc475d85e5160a035c3c68ee512ee25c44b5897b1e5f0f144c34ee59dca3cd431488c3105a2f944dc4ebb9e620af43548f2f0b0e144406b89831dca1cfc53286291172230c579882d17ca3aec4d94f379e62260c7728f351cae18a279ac9b5145a27fc5318abf13cd3cce0b1815f0a212fe616c8bf89e5f0af447386a91e5e3cc64c18a650cb629aa797c9831dca1cfc3ae88f911fe2a6c45e8629136a316c5314ee5937a29a45378629062e3b945e04f2d851e0e8c197800f05c20ae45fcc2ff07c1058628781610a252b0e2128f2c90130a3c007800916de0e8c197880917f2084c30382e11e5a10ac00a86c3125a0afc0c78ac29e5b181c109850f0c6a16fc361801497f32024147800f00122dbc1d18ea517f2143c2df8161125a00525fcc28f0746003c0048433093e127425082bd15920b6417f816d1253063c1f04809851e003c0048b6f074631f45a08389125216fc03e813f01ae03ec287849f08562fe415e81e904160ba4180898310123cae532865f143520264dc8a1b00a6202419f4f299b063bba793c4210b7e143a792c42701f2144a5a4c0e3034e2d22791c3e7164a2ad2591cb2306a13c860b5816f1e3f02b40404f1d87a60d6a78dc38115522df419c4b0b88f62c2a78cc7510ee52dbe1d181450eae27d45b74f178abe29da63fc0dd18fd3c561ee83889e2710bc48d4f118f3a39b2787c6771d89367e6cf8b9a9e1b08044ec4e6f951239ba785c14502d93c262cb85009e0f2e9c19f481b8d6607e440d4f05842a0d42781c07b05810b463bc82d10ee93c060d9804f02553bfe3aa829387ba0a4c1c54efd8e4a1a9a77dca8d15522daa77cca8d180124b63aa892c9def1aec3184ef58eae05141c64c7b8d3a31ea779c1bf00e605c272aca231caa2112778c6b10b361d92777c73f1c9e2e6c3b086b10b162c3a72ec38115520cfc19b8e5d1d5d2b6e56d83e89ddb07ec0f6879c9dd71b2435d8d509bff201c6ff48c98bf608f432d8645119e232441c890d1dd32e245e04c39865e182c1058c389d4f14447538ea4991f197c6474ee3825620bc1b04e79847a014c73c8ee29dcf138c56c8e3d032a3a94003811299df196c6774ee59072230a677c5fb047a2f9467786449dc708f40298839101a2f041b08bb704de0c840ff82f705de2fb2770c2351a1d3b7e36886bf1aa13b760a2816e9db70a4435f86f10d4d3b560a28a069d8b1c8c3174ebd9ba218ba4a0cd17128137860288ec4971f1c5475e4b0387fe3782064c0dd019124c600689308dcb138c5814045808a011c327444b8b2e1cfc3b088f915e6372429c823309b2174c47f888d09f2240c459844b16d20b445c7817f096200ec2f685eb014a12143d7887b09891b7636e847b0dc9250625789409c53174c7144a9f80722a7a762c54b1da93af638d8ec49d5b0ff475646418a86190264bc4af192d315e01e8c569c4710047114c69895e31a269cc3b11a71326e2578c9a9bc312bc6f04db18e463af21b1c74b06c522d633188b49af328cc6bc47c184aa021a0d6c1ad0f8123b636888ec96830cbc5a04b1d864a3b6a29dc53b1639269636889a49243199c4904d9d8e863672064c323019123c619888f092631d5c498488b8cb2222a5f7c60317dd35261968db08b9b1b242e64ac5875e2b12500c4eb1401210e6a388428fb73a343ed49c58cda27126a3c6c51a9134b63608d46933734b44cd4cbd947232f2223c047088d111602384449db71d14141837e899b01dc2664a9f809e012c54f4e1b862e03ac70d4ed997fe3b5e41c871297570e045d54ed5898606cc22c8c03980604aa584c0d716113b4e14883909da302cc02e4ecf83260452766c4250a25381608785411c091ede3db88fc979b2f3409344a9847a12a2765c6a90ec912a632e8520856329242718a54855b17ec32c862280eb01d4003803700560ac415682b5071a02ec254815d02953b260cb857b0bc13b1e1ee839103ba0a5a732c5d31b6924c60a483310022001c23f89311cca0e42762c97307220f7414b4ec381f2221a6f0c5d30ba23782760c67f0c5d2e7e212867f173d110e02384429d7f10343548dae9d7b143c28880350196102a75dcb6913613ae630582490c99392e725890a9d6f1cfc4c683d3168a2d8c5b44eb595521d9234ac6e9050e1a52759c4c3036e17c2758c3a3028205ba757ce4f1cd93ab6207841515153aae2e98b690e121472754cb910a693a6e39f8774919b0e7c74d46418872043c46686409b771d8c47f888d117a36ea623ca8d1552311a751cbaf085e3a8c3028ea78b7e16c40054e9b9d361d7a752c5130a2212742194ea3975e03e439185149d4312ec02484669d3f0f2c37687769d3b126c26a4e9b8e8a082274cc3d319a53a5e07285a517053a563a9832907420e325a5c21f16953a4e5308e918efa297221ac49f08693a3e747878b0f0229ca747c9eb0efa27ba746c7890f1a27aa745c9e70f162992741c6ab0d6221da73ec8850f16005a739c5110a1e03d42024e6f91fe2d12732c2dd052d39866a287c31c9b) (ReplayFast.packedGroup 6 0x944230c2bd05b31b444c142518602260a081c383051e0e8c197800f04aa0b64128810318fa0e2438e813f03ce0c04108846085b309542f183830746003c0048b6f051e0b8434382bd05721aa436881e904223cc45328bf91371040e0078ac905d20ef42f18061074600245b7828f05c21a1c00882d9057e07a410881030a0a05a409f830085b3095436882d8925b12a450d425185ae0942282ca6b14ca14144dc45e396820a3c1d1800f00122dbc00a892d027e178a5a0c00f00122dbc00a86bf07460b84147892d027e0bf44c183830d0e29943548b41137211945358e5719d12d061d182e1051e003c0048b6f002a24b409f8b410c1a084479643138572079c16b831289fb014c2a4841104de201454688bb09f923b623283a3001e00245b7828f05c21a1c00889b504220afc4768a6488cb11941d1800f00122dbc14782e10d0e29941c18b9912ee1aa45d38ab497f32ad45dec82915122a4447f8bbc92ef0b8414783a312ee0afa5d5c5610ce211b2232c0b906660b84147800f00122dbc1d18f3911ce1d5400a86d108ca0afa5ccca6301720e8c007800916de0a3c170833312de0c5c5cc8f3911ce1d54174801517521b444238bab057d2e6605c898294c7298c1d1800f00122dbc14782ff01720b8415c821111ce1e345384a6394c6003c030800900220a3c1d182e105fe0ae41088b6f07061d6c56b8b37820605c256bcc750b89298e1d1800f00122dbc14782ff01720b8415c821111ce1a1c03082bd086a1aa41c181c312da06fc74e805d07ba31f439e8a62958703ac2cb85470eba241447f882d111a3002531ca65148e26e44c18a5d1b661ef45298a1b0a7e29c24dbcad7024d25de14782e10746119415e45e3851e0b841d182bd001e00245b78bf916811196147800f05fe082c108836c87070b84147800f00122dbc1d185e308ca0e0c15f82bd03d2076c0f0821104160ba417f83011e7204fc38a873d0ea60e2453a89bd130e27bc1de8ac912ee05a453780d70cd62f943268e391045178e004800f16de178c7228a729303128c0b6497787921412494c7550ded202654d8af3171a17de61f87788bc7178c53942d985b20c4c0468bf88bc70e8c147800f05c20af417f8753065e0e2c16c8929072114fe2ac8ca88a0b2eec58a8c5a88cb391476f43838746003c0048b6f051e0b843438a6914ca1d4c6a38f3904220afa172c10f0bb90b86007800916de0e8c03e82e5168102e61248c3880c30184147800f00122dbc1d180b916820e2403e813f05c2261417ec00f18760c1417e42e180c20cbc772827384aa0dba123c98318da26e205cc32f1dca0b9405c8b9907063ce40308a7081730e8c007800916de0a3c1728061065e3b94564824711ce29c2030c32f1dca0a3c007800916de0e8c4c08f271d7601842af8ac30e461c7c1c583911e720ef4172818f0d0e09cc28281e903b602e415e86a908ca0b840ae81590a2e10341f88f3688cb19c429f864c85c301842af800f00122dbc1978ee51e4e3aec561871f051e0e8c1c58f390722063c17286870e4609cc05c82bd05c211942f184cd077a135c5298a730e7e29744dc8a6514d63cd42fd83171a1513362dc85f688cb02cc4044461946626e45028f3b13d50b861d180610abe2b0c197828f0e3e0e2c17282e1001e3aec1c8818f01720af4354850503b62604391827300122dbc3438ee51e723c9c232849b002a1a5c2308655101213341de898314e6294c52e873f16d2244c485882d11762aa43ae858702e2035c4bb89b919d229924bbca6317ca26da404c3bd09de3a7452985e51d1a26e4404897712e23cba404ca331e7a29ca230c4610c9a111a05cc55f15920b6404a80b101720b84232c46d08ca19c42234505874601842af8ac30e460cbc147871f07160b941398ee5001e0ae417f836c85c3141c282817084e70a3c197820b187609cc0f34061851e0e8c197800f00c2157440487230e3e0e2c1c882e5031e2cdc1058c3b060a0b8404a4b378746003c0048b6f051e0cbc030855d10121c7c1c582e51dca3ce439185b91d763c9c4c08b371e7d1a1e1098687057d2cde197828f07160e440c7800f0bc62cdc56482d90bee02e404a4b37851e0cbc15e82b903b62cda79fce8d130628cc53989b91e7b281479dcabf14d5383e70789049e730cbc14783a307160e440c782e5001e00245b78301048e239a030c061074631f438f873915850186147800f05ca018456482ff1732063c18089eb05ca01840078ac91732063c18082e91d763c9c1de8a5d07ce21145798a531e6b29cc799c73f16d13aee271855315852e66147800f00122dbc1d1816d125a16fc00a46878d863aea315c31717fd01861728981065e3b94147800f00122dbc1d18061048e0af415c88e70c56076c0f08687166e1c7c39d8ac2966f1ca459b865509c6110a172c28f001e00245b783a3065e01f403b8015166a18344968755031e0f8417082e5056e1a9a123c28f001e00245b783a3065e082c61d8b9900fa0054306892d05c23cca030c28f001e00245b783a300c2082c61d8b9900fa017c00a8247125a3cce0c7809489a3174c72a4061801201841978ee5051e003c5b783a306da0fc459a8077057a239c26880ba9e4f003c0048b6f07461d4c2e087731c8b1b64362801489a3126c26849818e321cd4561415f82be)))) (q (q (q (ReplayFast.packedGroup 6 0x8d43858b890eee173c3738a6283571f1c5a38b910e4e06aa7d2c0a10be13dd6220872f0cce180c66582e31ee933c639f8cf081db03b45474aaf955e31827d1c03b007a0d8267ecf7719fa1c7c3a88fa19dbe1452219c03108653e7e17880b0993f1cac3328c9e944f289c21e42818502245a7cec3311eb106260c483e09f37197450e42e38ca2192c0ed82e29f330ca45774c9f8c063704328800903b6327a7cbc77d14d53e5611183509f271b9c11a864e9f2321bc161824e9f1f08e44374f8d8282378c38f80d49dd32a6c5798ee89ee73dcc1a84f8b845208544434ea989d63aa406a4f5989d63d627c4cea5006e144a7c3c4250cfe11a27c2ca570e7e295c4bd8a51149e372c4cb45398a722bd27c1c3e9108a211c579838117120cda7c0c1f5066a245a0d5cec9071906766c1819d07d206ac1f64f7f8bf6196c6e14f7d884a19dc2314d358ba234d2592cb2519e938de71b845691df10244774d4f89ae1c246a785349ef71ddc74f86e919353de667b89c098ef0e045468c769eef1dcc363879298ab00340a08c5501293dd636386770c613dce10a8229110933c62e981af19e13dc63bb877b0e7e174c52b41ab85ee33aa0cec19d03561ea268fc3a51a3d33262f684870b122162256c4ad19913dbe00288829d572bcc11983ff1d5627da7b6c7a919d60bbc1f54f6b8ee61b3c3c94c65882222ec5468c6517c1068e0d185ec8eeb0b444378774964b2c945ce4f698e7e33c276ac4e51da93d9e0a081689ecb2684676c2f119d93d8e0cc81689ec31c7c2748db78d9a1dca106c20d043a221a6b7cd6f1b6d38c63a78e309ebf00ac01b84669e333c6465e4f5d81f62db27adc0f501fa34aa7acc14101a93d5e01a86329eab161c2f64f53885e089c31a4f5193421b4435f8cbc9e9f1b2435d8cbc9e9b0ac428942218442083c4434f4b8b623b7a549c28315253d262da8cbc974b18d436b86c3197a16ac5d24f2d8d523cb27a3c6730d0a1112600c4e318013d1676f8b549e87067c72d4ec381e63b0a7a0c5b30b8632f279fc6c10c691176288845d0a293cf676f86329e7705ac0b78187015a071a79cc3a707193cde27587289e5f13a42c24f2d881a2d52793c4050c653c760f4826c9e07166c3ae4ee7898a17aa76fc42f085612062408edb802600542024ec78c0e1ca275dc5b10b7e32f25decbbd066d3a9e02180470a6105fe0bf812a9d47180c10d86329d3b076c1274e4581ae391272bc4e31dce14c2722c5870fe929e653c852a9c731c8c35486309c4f10947628f1698030edc2e087731952143c36c84328173138c6004093812602e2030c09300c1380e0498ea691cf024c473438381260e0a5dac0931769371e0498ea292db024c4b64d39812634e2005c0930015004e04980129637024c58d4b3d81262cf25ecc09317b10bfe04982fe802b024c00a430181260c025abc09316ad2cd60498b34812b024c04a41bd812606f26d9c8ff15a5342e30186cb16f531d603e82b918ea00cc0b84ce98d6216a2654c50f006a1442652c5af0b7a32f2625c9c50cda110456c8c4b0ae632f2636c57d0e51209e413833698b718243aa8eda987310dc57e4c018aa229da5fcc74f0ea232f25f1c4e91da92eae057805c946b035c0758a349733152450e4b6f9336268c3658a72947b29244b285c114e928e612e812a890f17b424385ee946b295c3fa8a4a9457174c7134a278f4a217a4efc10f1c2d12e607b807b02dd12de17482c0896b3b1c1c644b3842a08a4273840885fb2b744228a9b046638b20f1c1e3049d024e51c84b5012612dc399873905fa2eac51342fd85fa28d425984b914721cdc38282e90efa28f439f878914562e644ef83c916de2b725d5c52b0a5a13ac0894b9994721e2c51a4b6f9c0621125a0c5d30792395259bc21f1be92bde0fa833e95931c5c0f34aab844a2b52531cca50ca92606159816892ef08f41b0495184323c0a476c31f1e391bd60fa83171b8d178e17a8b0e85fb28d42f182fc86270ef479942fd947a0c4c4ef86a905fa28e22f1c5e314691a1e0d38c088bc71df451c453f80a62eda27ec1f905e22eea24dc2f108cb2ea45558b9a88c300a402e44358646041c1af43138f1628e217ec789145606d472042e1907a20c2081c60702050b6618b8e1e8207083c57b40b980c2003c0048095027e2542058c3e715562d12030c3a3051e0b842f1810301721194030896b04220b6415f4061820611942f189770da226e42f1810312ee1b4453189eb04220bf456a80d7065e0e8c14782e10572040c30580b914c6178c23089770da20c4c05881e7046a0ba424d8009001e2dbc3438061086a1aa41c18a470a7e3cac27e8a1a8a7f291c29f8bab14a6391c52e810f0b2e2f8c77d87d488c323b408142fd820611941d1828f05c2178c4dd8211057e1b44538425182fe049a081c5e308f601841d1800f00120a3c170801102060bfc15e82b918ea1b4410886f504a22cd40df8b3684a30a3c1d182e1001e0bfc15c821103b6178c63a806100120044173896d166d040e2f183a3001e0a3c170810304a211845648b4104160bf415f813f13012d06007825107460b8414785e30206118456482e9077a25bc4c183010da204fc15f81690422035c4b583e70a0b2c945474461851e30ec23042518206178c1d1800f051e0b841c4813f05fa) (ReplayFast.packedGroup 6 0x20643eb88b31992022417a8a931382019c345886f0bf60c9c18f868e80cf0aac153806701320a1c1418d550259020639e874b138e1dcc4e086cd065224c40a2820d1d2a0e441a882dd01ee0f840c4808d01023c2a337c5871946299c4a281b50a8e112420885650cde1de45b485cf14aa3d844fe8a7d1092288a549c7530b6636da53ec1050b0e1f5c09380d71c7d19be6518a670e7a1c1c384874b0ee6270435486cd0652189c49888c1041a22446d183508553085c7b589a517f10a9648383711dce19bc53e877b036a250c2a38d35034617b42f885cf0ba612ec51188471092206454687d71412287452a86831e32268415284830982122c2448d3101ae03a406e8bf713821d2c3bb82ab05520b245494bf78ea60ca42d98e3106a232f413a8be3031a0e42152ca090ef606d44a185471af60284053809b025a04ac06b80e901ba041471889c10e961ddc15582a50d162fda718c3291eb238c278cc217060e1b3c4d282bb17c63d0478c4e31841a0d42337c66f14fb37e445b466f8ef606d44a18371029a151c7738d35034617b42f88eb3097a28245118845108e212441d8a8d14fa27043a58f7b14da19bc5338c7f082213e471587110d1d29f62e98a551412173c3a983290b66271c65e84fb1ef629b4337872f1c6229f453344fb8e1213ec27c80d708220d4410f8a6698cb197c6324cc9943a282443e85cf0ba629547b08cc90ee63dac36689a10b6616144e0812f0e960dec3bb8287059a326a664c5d314aa282438e873d0eee3dec3738ff314d921f669485ef0ef213143a38cc910f935ee262887d10f621643d787471af53fce3368c889827250c3bb86e70e0a198c5048f7b14d92f8e35e8c128b6716cc5f14ee792463ee449189ba9c7f063479d4ca38d8e087c33c8e3e9247328c4f289e10a8e3fcc49189ee904b03ac2a385971df222bc0d98fa5104922063d38c9b11023b9a3ddc5d313c501562a385010be204b40508d3108a2131402a87bb1101403e08387a49fe7328c606cc0d13d9328e6518ff31482292c1e4900e8bc714942f147fb8ff604aa807c73f144227cc4978a231caa211442385d115e60e04554877717363184345849110ee21c472f901303e2080480787a4a027403443886b903e6081c808c8eb201f276406d8e1ea01b07f40fa86b89fe7328c7f98a6107924032684caa90a4a3422806c0eb151e1cfc4118a8915e6212447f877707d20f9c5cd8c61059206c40cf84910d16163c6bb500b92be337c557c5a5155d402639f882315122bcc42488ff0eee0fa46c18d75173631840cf87c309221a2c2c78858a00f21144248a9b0fae0d6c0968235009209ea802c6eb10e1400e025812ca00313741864ff99ef62e226a1c49d02dd34261c08f1b0672163c6a14ca39a121d6c7fc8ca29fff0f2416c4ffd81c62a3a7fdc10f1f893fe67f9875b1d263422786c1211e1a22527fbc0eb151d3fd6362829105753c2e2d98f0a9fe70f247f94ca18b3232827f9c0eb05b13fbe20b85009fdb035c5474fdd9fba211a36cc6050c61170e2e186d90ee53be61c08ef89a1329246848a5f0fb229d2684ca5f149206d468489c10ea63fb42c3859912ca0e9c7bb8a671fe6080c7f789a09fe7297c075833f151221247f54ff18e8e2a6c579835b0eee1ba41224fef8ea60e9c7b54fed94be29242a380eb18ee211c7f5c3c914452b3e0d184ab159d1d263a485d10ef12f5620083fd17aa27ca7d0c68b0eed358633d86370c6210a46b04ded8e3e1d5c3aa8fa09b3310946cc8bb0982310946088d998966144a06fc0df1bda36627f4c6b31c8132066408b8a8c7b0c5c1e48a9b15e60c3431e8e689fcf0f2454d8af3163e39a27f2cf930eed3f8e105824904f53cfe3028f3e9cdf39bc55d43058d8a0e941488bc905760c1403f4fe1887219a45364f39904623e44e74b4b83161782337c66f16953b2647f8e2b917a223471584f89bcb112c52a452d8ea614c4296872717223b2479c4b4b8c062d2a567c3eb1fc217c2565c317159620220d1c5d7034520861f585f105922082077c0ef0836379456785009fc30b1c4104fdf83d230120dbc1b707d6029c2f84de581de37926ccc0df1b313f761c08c048ef712c4257877a94c705a40b5807d056623dc2e2452995363eac29483510a5a088c10884068a532bcc54d81050a52298a7edc72d0fea144c21284451bd214c40ca86528bef2a6c57985f712113f666fd87789faf23e43b04fc387163f0c1c846df893e1b7a7eac5f7170130fe54d8ee9187e25da404c3c910113f4e3058fce9fa319ec5bd4fcf865e2bba7e6c6ef10de239426087a69f972a6c579835d1bf630d2648cc910a5d06be0d7859f155d3e9e5a384411f4d3f26214863698f320c4485890911fa1ddc08282350dce31e27e3c823151d3f16515890894fb135c53e4fc3831e052a7e0c2390ddd3efe5548c609f7b1d2c4768ae70ef12a9e1988aa69f770f24735891318693ee63be89b89f6f1df45324c9f8886327a7dac33102823b4c0094fb3847223f27d8c2dd0311323611e8c8c9f5f08f44764fad858e0b246eb835a9043029c17cc08b10420be25aec21116b914e62e985388a0b14141f44fab8e362e5a7d4cf8b06a11f1e5798a9b0f8d2e5e18a8727172e0d723e3c4410f8e3e9e0828a62850326ec4d083170501298e397836106ba)) (q (ReplayFast.packedGroup 6 0x32843be823f81e211c20c2c1b519320bdc5e740d186e61d6c1b480871b4e071c068818b030a123c11f41d7907616242ca859901d203742798d37198221c43ce87e7064a04dc0eb40b59dce020400085870a8e099c01d848b06d202d227dc2c705f102d63a583730eb6021c0e2815901e203dc29c884515e6334c27d80b5038e1df467f4539838a34443a581b507d60ba46d384fb12261ed441c812d04ba23b227dc7790b9e08fc24787510e9e351c69c877d002d123e3b9877d1a8e3cbc529448b9dce0204000858704ce00ec1b981b50a8e1d6c1b48d11010e369c18f8d0d0072042c08380d1020a1dcc354899b0efa267c5298d4709d2122c1778e01198d122e519874b0b1216542cc8d79071e17f43f281370916242c45d87d109e2189a245c74b0eee1de434986e90b9e0dfc7cb8b75107e286c3eb8e068077161c104875306521df43b98ca1133e00ec03083511a9211c607b801684cf3b9c0408001010b035c1b484f301ba03a42c485950b0e06d42a3875b010a0dcc0438d111b4e00e406882670efa28ca068c1c50e421c7c38a875106a22d2c3be8739133e294c2958b53044614bc20380d11e75099e18f874b0ee6063c4cd8b7f13aa3b5a042c58704121d4c194877d0ee60d4401dc7531942267c15a8a851a8d00060da8547007608243a5898b0ba20004042809f172613ec0db409f909221343eb88b31f4a04b2042c547036a02141b48d11009e0bdc1f58845108e2124426884f15e62a3445d87d7100e22cc09585f11d6613046b582a4800306d42a38039007608240da809f07d6151c3a5898b0bae12bc0008267115a22dc4578a9b15e61ed45468777025a1404164801d07fa2dfc17c426786d2151c0da85f100760004104809f07d61d2c4c585d7095e099c17c82c9058e1ddc57388ec84cf06d404f85470e96262c2eb84af036a0fac177838f0fca2fa42e88547063e343408381370142012c09687d3153620ec5798d26800308240da809f17d2151c3a5898b0bae174425780e901ba0da413388ad153620ec57980010eed099e2a381b50be203740748209013e1d2c4c580a19a22063c0da83eb05d22fa42eb85d1095e0bbc7b6838f0f861f9409b80a0831f1df450240a190ba0c7c2e985d7095e1d2c0c78c570f3a20c441a8833107a1fdc4868c1706fe3dec300827d097a10ec322865b1f6e266c3be848b0576267a04fc5470e96262c2eb85d1095e2114424884d153620ec57987d711661ddc699818901ca03a406e836900031d2c18f88ed059e1f0c0c7800108e232da01dc1b50a8e028401d81a3091e099c053809f133913ee6e6812c891f1df449f41a38bae068c4c588af151a301a133c0a100760da40da8547091e22b445b88af15362bcc3da8a8d025a140460383fd04cd123e0da81891445099e00e87770592099a245c77d044a267a0c4c5470be234d4422884710922bcc54687d7011100ee0da854706d20aa401c818905ee344201cc03b007200f477142a9836a175c0d1810b131622b43858a8283130da40da8547055222b4579877b03123442154c32901ae0da41a880e50ea606d42a38d290bda173c2e9818912d225ec4a58b530446170c2d98fb510e906261b480e905de1f0c1f48845108e2a6c5468d6b031d02860da854707d621144238849109a213c54d8af3151a22ec3eb8807116634cc69a81a30be2062475984c1014204b40958d6b06d23444152c0dd01d21dec1388269047a08dc1ab8e7f0f3a234c43886610e8e17f43bb87130d1613d431341898a8e17b42e985f11a6a34cc3bd83290ea6022406b80e501d206241a88d6b1d2a0e2c1b4818d03ba0a940a881190f850a96194896912f6252c1118f5910e9099e3bd82668113151c699877b025a140469883fd011106262a3877b0652035c07280e906a20da46b5818904cf1f0c0c7c1511a21062606b875305860f840c4818f072204644b489811295046611c826902320d820a8cdd51ac902061e4808112ca16640728943141228dc0da854702a234ec42288471092213457987eb151a1f5c45981570a0204b469a81a30be2123c034808882a329c404089650b3203944a18a37036a151c0a889131216244442787b5151a22cc1f5812d0a02068c2f881b7003a34c422884c500aa21ec17787ae82a302044b2859901ca250c5048a37036a151c0a888471092213454687d7116614040968d35034617c40508d31011105464d0808112ca16640728943146e06d42a38ee707d62fa44e087531ed6054445b88af0f6a2a3445d812d0a022e4c2068c0713161ddc2eb82c905f2014c13382a5143a105c53386771b7d0a962e88777128628247bd8a6d1b12272434586910c46299a0a8c96517d206d41f5859901ca250c51b85471a6a2bd429c81a30be206dc2e78a55054a120c25e848b1a62171c50e8889112615d446287b50fde049c0a88105018a04ec5ba87e30fca29b442e838f1d3e10ec16482c70e0e1922152c547036a16642f884bb036e068c57a8d3517d2270419483eb13421b3c4a18a09146e35ec152898510422b3c3bb870b09f637ac44442a585d2250c5048a3705de33947198c1314cd02262288d7a810329c44838ee706e20a942c382a9010226846518a67141228dc2c48595036a250c0a685470cde1de45b487770b9e175c52a8a23108a211c424884d1076) (ReplayFast.packedGroup 6 0x2e0466388ed178234643bb87071a6a041c11b8259025a34dc03785f109e636ac0eb406f8f3e3f343f28cb280cf151c0da83c906d206240c28209006a00e427783e315ba245c131825705ee063c4768fbd1dc6019c41b84af020e2f440378707010a02842f840b5830a08240c48547036a0da41e481ab006a0f8c27780d7016a161c3e081c502b203c407b818b108a212454d87d711da0964096418b87c6245c29c41858312151c1e481ab006a07a4194835101ae061405a877d1942099c0d18383133d02d62a381b5007211bc05a812d07fa335c3ea41898a8e06d41e481ab006a07a44a38a0d1476019c0b28a57031208243a5831f055201bc06b80dd01d20d440c584f3036e2b744228af303ae0c343488776836f0c7c3a582ef05ee1f0c39e8e7f03a21f420c5c72504120aa418f874b0e5a06d42f685cf0316211454d8af311da2e5c5e08777046a1cec6878a6e831728ec5068947036a07a448b81b71eda268c3ce8a7303de2adc534406f836a151c0338d35030a02d42ca806f15ba098c12b812d105e23b20c4c1ab079206d42a38a0d128e019c69a8a3b006a07a4194835101ae061405a8595031502d62a38185036a11bc0c4812d15ba1f4c3ea8a9b15e62a3405a80250a01027e04f8a23108a2bcc6818849100e20ec54d874b141a259c05a83b1063e2e0447689a306f2041c12d88a3192513064598d28886300c42184489923a2592242c9a10b862592237c547030a098c0c48adc806b0f8c27789230002130c30081ab06d20f2401a41ab879206aa152c2c70592396201ac001141a251c4c3806702ca00d452b418b80de288a0b2c5d31cca321c044cae51711019e0da8547115a22dc54d8af3109e1ed456e8707016900d626187330e6e1ce40008791124618044c38a3b128e28340da85471a6a0a94104803b063e259c01a85870b2a021c03389a30762022404b818505ee071c06b83eb1542062c0c3884514de14bc275852881130aa401d896713460ec42ca831f0e9628ec4a38a0d036a151c39e806f15ba0ba4177808914d22dbc112871302ca0b02154cd5715ce340a044c8bb107a0e3c58787e50bfa0c9c3e8813709e22de41bf406f8a8e211442484c10fae1c1a033c31f0e960bc448b8845108e212454d883b10321f5c5c08d6f0e0e019c03740358076259c18f874b0a8e06d469a8a3b128e28342f882a901120bc417b82ef13460ec439e846f14d208946dc8dbf0e26352401a889c88df22ec546883d0f5e21ec2a38c7f18ca13142378489090a32dc2ff86268e7b20c43ea870716fd1c4e5f8872515710a962a381b51a6a00043c884c30e661cdc39c89230c0228ec4a38a0d144621144248a9b15e61f5c38380b50112161c2cc859512ce13041cf8185054a035c38940b585ee0bbc05a471380c20ca456a8223113a050479d8f588d9f01845558ab901ee03c420542a59476251c50681b50a8e268c17883eb108a211c424884f15e622ec3eb88070e0e13040c2804f1e0209c415280d70cbe1b3c534470781d2400a260caf31536359405a870b06460c843bb879d200902262a382a9036a17c469a83eb108a211c424884f15362bcc45d87d7100e02240748119016a013c7598f0109820a92044c8490fae211c546884515e606d42a3818501111b3e19483510452085444e814112623d642758f3b1dd6171461f849d16aa29ba337c8f715ad18061e481ab1379171e39f8845108e2bcc55487770eba1b9c5a645c380c22472261c0010792130a2bac04f161d14b620884f79d921d72261ca7503571cfc1e8400180023a440d5448f9786296a245cc4519b204a2238cbcd07d506ae52f80019dce00041d081ab0412027c01dc59901ca0f0c01d409f876a24544aa89591a5e0e8410483c30e9606d42a383e9108a213454d883b15e622cc68187771a6a0c7c5c088ed020e2e2c1bc82cf03a60a1c09b87e30fca1f9c3ce838f198203a404f41ab9dce00041da8965075a02062cc80e5007706d42a381aa800302047738001079206d42a3803b01ca16640d5cd3b01a3027c0c4403b81a208240da854707d221344598d3510921f5c699874b108a2bcc3bb8d030ef620ec54d831f170223b45c58379059e0a1c01d8107026e1f943f3838f013e06140d58cc0807706d41f4884510760c7c5c58287153623b40e9874b15e60de42a3884d116634d442487d71a66340c3bd80e901ba04dc0eb87e300761e740d5c36912e1068e2a381b50072336c3a982f10355062642688b3036a151c0d1818881a31d4c0da854706d2034466d80391a220bc40c281ab87d62114424884d15362bcc3eb88b30ef604b40938c2f0096041408581890b2a1df439c8a0514a6286c6b2887d03561c2c7bd8a6a81a30da40da854701d200e468882f107d621144238849109a213c54d8af311761f5c4038865116634d401d81190b2a13dc650877d0e661ce450280b5009e3c04082810f054a294c2618455086e14b205ac77b1aca05443858e60807706d42a382f107d621344598d351092201c3eb884711762114579884f007200ec0278f0104d217c47598105021e08d411e84c1054a27dc4f88bc3140500ee2a382a9036a00e407482f107d62114423884915362bcc54688070ef604643e18d6b02a100061e480810a8e3b9c0008587016a025c01d80d101ae06141b48d1084cf))) (q (q (ReplayFast.packedGroup 6 0x8fe11f898284cf03ac2c78c7301d6163c3b0890511fe20b4446812109fe00944ec425987d2360c6ba8f4284af03ac39f87611e362414423882d1aea048469f8894847f29ac5028a33127e07aa0ebc23f15aa088c00b800d03ad07ae11e83c90e7e00042f281eb1b060fa46ba819f0f4e217c455825704b223e45cd87610b422c3c345868d0eee244c48788390fee25dc53d8649021e197421d425995363ba4172897684af163c26d876111f22a6c4bb811f022e2e0a0f5c73f108a211c54d8af31dd22aa44bb87770ec2043c08586e90b42163c58641d782820744758816b00fa01dc5ab8757036d07462d685bb036f3ed43aa80128357069c55741a3968a1acc47f88bd1115063e2d08c688317088c108888683131ac46344185842a08a400b4173828e02520b2c20d130904662fd865b19c1020639f883d15522e2c14f875e80370da44d940018036000452f403985920be2000c3e309de248c00d89b300020da44be40018036297c00d83e309de248c4d983c9000200e44cc82f1010229841d083b50412257c66f83e5108a212454d87d717b6285c5c088ed0d0e235c0828235091e2932040c3e309de248c00d89b30792000401c899905e2402c1f380b1073e21144238a5904122a6c55488cd0d520d24040411583621f0a040ccd11f5e296a01cc3b30762402c53040018036297c00d8001007207e452c81eb03ee07a40408e9281a3245c05ac845013f2a6c57988ed1dc21dda040c2f10792006c4fd893714520f9c2328845108e1aa435786b715362bcc5548cd1186a318452d856912ee403c43b403980363a4c00d899907c613bc49189b3000207a41e48937127228a439f900b029a352401c8d6d11522b5403d820900ce31843af85870d5212e40b882bf05820b545da403980360f24805814d0e7e266400081e913f624dc514806104120c7c033808080030f8c277801b079227ec514800114c21cfc805814d0072082405a8917108a211c54d883b155231843af85a10b1e0c7c04f40b580360f8c277800114c200e410483c92016053439f8923136627ec49b8a29133202d46b6831f00ce31843af85a10b1e02844fd893714520f046c18d7514ba2c3c3558a590cea1c4a033c8f900ce2a6c11b88ec816b006c4cc83e309de0004530803904120f24805814d0e7e248c4d989fb126e28a40e58211063e019c040cc610ebe16842c780810143211454d883b013f35bc5c040818d5227ec49b8a2907ce0f046c18d7505d2297458782bb0d56079455b8a5880cf0c7c39f88f9120a2a6c41d8af3109e2e046638d5717160de461a87771aea0314349856f196d00e61f1801b079213bc0008a612016053439f8923136627ec514832900720bc448b80b1108a211c52c8a9b15e62aa43bb8c610a4a1d7c2d0858f10b21aa446d8a5d0cea00ec6b68351045222a404089771f820d8201dc21516e500e61f184ef1246006c4d9832907920004530900b029a24e44cc80611ada0d4411188a90282298c0cc808100ce02142c38039007502160a08f3b1d62035403e871f09da3ed2033c01b07c60f2480584ef124626cc194814d00c235b41a8822311520504033403b807611c2040c105021e3d64526403b824e00ec1ba87d2807313bc00d893907c600041e48a612016266449189b3029a01846b6832906a2088c454814114c6066401c80679c8e15247ac8111142e3cec0e3808f015e02dc1f08a5d18b2019c24e8b3c80730f8c00d80e9079213bc0008a6120162664030892313660ca40a68d6d06a2088c45480bd1556296439f89fb126e020401c83eb108a211c4248a9b15e62aa44038c350eee1d7408c8bbb0d561ac4377886f11ba236c2b6879d1baa17fc3f84039933201844548141017a0dcc53083e313f624dc49c8a2905d20bbc17b808515521d74355803902e60f8404782dd038e19bc0b54039926e28a43e18039101e0a2a042c8310076054408587c281030f8c00d80e9079213bc0008a612016018449189b3065205346b68351044622a40a08aab14b21cfc4fd8937127228a47c68de30712041479d875705660a342e28169093a12640c38115012a025c057808107d62114423884915362bcc554880702a225dc3bb875d0232236c35586ee8103297401d8a8d1176019c50b865f18cd019e2ac868108d900ee41887d514720d8201cc9fb126e28a43e18c5716b205446ea85ff006b1f1441a401b87c613bc491801b1376006c1f184ef124606ac7dc89bc803706ac1e4803914ea027c01a81e900360f2401c835106520c540da89430a8e28246d689c100321d2c01d82a9144621144268a9b107622cc1ae835b06f234d40e681070f35006e0d583c9007229d400d8067076a270401d89648037020406b803503560f2401c808514ea06d44a18547141228dc4b2891d0396059452a8a23108a21240508af30fae161c2c48595024e04b4083801b0f321e743fe88710e8e1de43bb85cf0dd629c47f88a93063e2702050c547036a0342040c3c90101027e1da808112c9021601c806f87c609541b8403986d200e40d58d11130d00e62a381b5079206ac01a80391446212442687d7116634cc3838d3500ce082401d809e80cf0e841cf808112cd00e62a381b5079200d40f4818504121d2c01d80b506a20c5401c82a900ce2114424884d153620ec57987d71166) (ReplayFast.packedGroup 6 0x8fc2fd865b0962014c39f893307922edc04689811006230c4828913033e06c477482ad1c9e1d8474f8818847f014c32d83ff07fa27dc2a1823e896312c425786411449266e254899b03de07fc0d389330792023411e8e4107d2241435886ab108a164c54d887106b60c8c3ce499b834e014c4c0c3c9176e2a5c1f44959834e1cfc7298c2102560bdc3ea8aa912b21d7a4b8c54b0a8629324acce4f0b261ac46e7445b92b2116a3e2c73f10460e045798d950f89256603383e312461e245234181957e060222dc45b10d7019c4d7445b86d224e4033892f144227cc5098a4b148625e452080530a96116c43581ff03de0dce1e481b51ca6395472081070ba20dca435ca4100a6292c32f89f3144224bc1bac3c9036a1cfc4108e551c822fcc3bb85d106e91d461e4810f0ea1116e1e481b500ce284c2a5865f0e7e014c4f98a21125e18e404684a9047a111443588cf122628fc7718707186a3a7c3968105020e1ba42e88d4f192e21d422d83211d5925563598b00928f019c1b489ae92731e244874915821e2a6c3ff8f9306c1243e0338a46920f181477b48db8b563d2246bc443170923363a98d1e915700dc202489d8e7e0f2418b8c05104e208c544858f0b422a6c579884911fe23f43bb8ba91c9e0b1c437488b8e3e1d543ab8edf0a1d191e323877683031cfc1e48ab51cd6208c48289131536393c0c0890891030c5c39f882311f230144e78b9b03d238e243ec72d0e7e138c43e88090b0e3f5a43ec73f09c61fd41f5c0d707d521d62fd8ed71781217e042882f8b7e16c40db48219226242c4278aa91cce37c479448198d6215a458741e183c23d6a347c4910d1d200632d8dca85a709fc11d86ed05a50a7e18f8a9b10762bcc4768b8b0eee0b3c349829f0dde20044724811863e2fec67d428b8516062a0dec945066205046f1839105ba0a440de83e102da0a2c0cb807d185a32f2407c9bb1eca26122abc55713411ffe54d8af31bae2ffa3fec3511eae32720bac17502f21c2c1ae429f863e1d2c14f88ec8833106428047f78e5e180c79b8f8a8fe72bcc54d817d02f62e241ae47f192623e2a182cbc9005a0c122f1c2ed0bc501d623c80748e8f15443a344ab895622023e2c72f18f10f164ef83c4811b197c73c4075811a01d23a8c54114fd1d3e2588fcc8e8f1cbc625430588f60c1239ec3d31f791c4e20189d4863b0e8c62a428b87460a2a06fc31d01bd1c1e32d8c8c8dd70cc47c641d187460742256c3a51fe900fe01f84ac8d9f0e745ae41b7874606da348c67b1c4d1a363348ea28d0f198c6854043808636c2340c6c71dd510ce1958ee485b7128421941e385b6078a339c31d067119be0338a708b77346c3f98cf28aaf085c2428ad489e30a3417342d58b421ac43ae406780021e24000877f14e616ec07584f105aa019c39f83c9151e277c4118ca715362bcc7348777046a1b9c5768a6a89e300043c48556823b152418b83c901d61cfc6148a8f1c2e208c415811d15362bcc31e8fe70ff239a43bb84f10c7e115a2abc0010efe19bc00080eb14e61cfc1e489df151e294c2ab88228cdf00043c485ba85ab00043bf82d48c03080c4cb45bb9502019a2abc63d0e5a155c26b85f68b130da44de43eb87920fac547453b968a080c638453987921cfc1e38845108e2a6c5798aa9188e0d843bb8e4f0b420bba1e3c3c90e7e2ea41f482a5091d063e359818f033e390216ac2d500ce000429c8a7314ca26e439f80eb0a7629ac39586730792277c5478a5310460e042ab83c718f114ee075873f000217ec1e489df151e294c411872d0aae2b2a08ac19f022914e61b480668a5320e45ff406780021dfc03344ed834e0bc460444c38446005a0c0cab510462a6c734823907923c8c3bc877705ee06045df44b99126223441688ff024222545cd8b451c9e0c6c18e820711d5123e0d882f888e3224c4828b2b1e5a2e6a12bc1fd112a2a24804884911fe0f2c1e682571aea393c2d08e1488df23e44828af3109e30d46ba8d830bb61ea21f5c5f710450f962578fba848b100c708418f821e0f2439f80b1168a0a9417a88f90f522a6c3ff8bff06c20c8412240a387921cfc29d889f112e2b8c4278aa9121a0f9c1f48b9b18c230d43bb8e9f01461a2c0c7437b8f3a1e6c408837b059a35621c1c89f15c620e44868fe506c10dd635886ab1b110dce3d28e8285df0b3c43742e992ba265c11286cf1b7235247b742e58d522e6a033c06705ab1e2400042b384462b5212cc839020a25da11fce37198905460cf8d6280cf29cc11f8983127e28cc502806713720f248048121112a0c6c0f4824703f633443548b9b120a213c12c4067940a1cfc31c8001079206ac4b181510cca019c3548cd116aa00ec112834d04520d244cf8017122e1adc3578845108e0aa455482090ec205042c3816f02d6128478f406792c60f24519893f0e7e1d7c23282f1133e019c0eb820882a30f240d58963140a28cc49f873f000229940a88c430d621aac4cf81d70412019c1548761108a163c6c18d75078235e20ebc329073e01840eb415187921cfc3af8e4108ca23e447f819f03620bbc54d8af3117a1e9c3e181510eee239420d81ff0dde1a4431342a9863e1cfc54d883b15e6331c1bc8777186a15bc437429f86ee074c122428b828207440b5423f847e29ca137c05304dd)) (q (ReplayFast.packedGroup 6 0x1574271872d0be637a2283c1a701c633da282c31907861cfc422884710762bcc1c08aa906f230d45588b9b168605f42b780db0d1d07260e4845b9336116a227c10f089d116e1ff808d07c614144e0836d06ea0f0c2ae873f08b61cac33286030f12027c422891717d2267c4b182251cf5116e3c48a6b088a286c11e84a90e7a116c529450587fe02341f1836d0f121412227ca9b0466113a24dc3c905e22ea44228af30ef62a6c7d18849100e211c5548bc112ee1ba424d832316fa043c2488569142a27dc438865d1145141628289830aba1cac33286030a0e1cfc4cf83c905e20f9c4228a9b15e630d43bb85cf0dce192c3268045088608d42718e8906c1141e1948225155618cc283850d11161ca2282c9830aba286c535865d047a0f242908a5309c61cb432084c1987e12de0d38b0688b7173c6f443ff87c624e4491894712721cfc04683ff13820f0c0338a4112f206d41f4884515362bcc7998a3f0e5a0c7c47687771782291c11a86e7148a19d457443ff8792019c50989af148225e439f80530ea228fc2a581b50652288c7298849020a1f5c70380d7035e256c1cf8f9d06a2085411488d4847f213c4168d7519d607b672f8eed01b632120cec1a701c6398c60f812d03f60672046c45b011a07b41ff8987096e287c530854b036a0f8c1e483170806259c7fd8a570aa6138c396823f088a3d1c3c887b71c3e08d406b89c31c0512fe1e48fdd144512de0f688f28807069c071850488030f2419a43ff87fe0232177c2ef0a210ffe12a81c887cb03e40b841ed811a116c0f6855310f90e0e1e683cb1cb509165a282f5120a1ea44168e5e83db02340f689ff145a0e0a0f6c245011a07b41f28a151682285a1f2c73f12e20ff41e483e5080212da1f2c9f707fe0f921e2c3c9078907b639f83c903da100425f8d1912260c5c29444018802100c18b8ed8897f17941e243ff83e6081c101873f13ee24cc5268a231caa211c2e88aa917363abc727901087fb1cfc68c8a29122206d426043e58e7e24cc5268e5d108e288a122c08d07ca09144ff8383949e0f2425b424587ca1cfc0fe83fd00a609141c183c907fe12de26883c487ff197c02983ff096d0ff61f289f112560602122c1fd03da197c1e484bf07fa091225fc5e507ca0f120f6c78914a5043639f84390cba07b40fd854300a60fa47298845108e21240868af307022aa443287770ef23a7c72d8b9b08b21ba42ec84bf201925a639f83e91f062b6c5f988470bb61bb417b83811cbe1ea20cec7d713b221240ce4335834e038c19a83e89277144465480f3002d023604689bd12d2116c49d808d047e10dc1e4855309c6287c534865f11e629840da897f10920fa24bfc54b00a61f5c4328e071612115a4b5caf315361d2c7ec8b80927702344de893b12d30da44c3493b811a220e50f8a570a86014c1e4810f11e629843cac75114561e52046c08d136a25fc22d896b09c6154c50c893b00a60f244b4888314b125ae4b5897f86d225fa227c44f17fd25ae50c8053149e1cfc4b4875114b125a63c48a64896328ac5728e2c85fb32a4739425d8ea228ac17e825d06c10bbe2878ca901e61012046c73f08b602344c8855309c61cb411f8ea7088a18e4258896906d226a44d983c9036a39545118e410b9e174442286b10d5627f454d8af3020a1ddc177836092d3138c4b5897d036a0f241f48fe9035e395442289691296173c54d80fb07623eac7c48ac6932302342588991133b25f45a0897a93370da4154499186d226064d889b312b30f240878e28927b0f240d744b185520da41bac78913050dce1cf89c085531e244dc41e381fa03d400b408d88b602340f189ab142227c449583c91f3e286c4c88789142e06d441081af144639047998957108a1ac43558a1501f60aa42a984e31f122b544e041e3811a095422d83e300a6197c1b9855309c61cb411f8ea7088a12c41b6837507923e7c0f188838a9620660da8e551bf6394a0f1ca5d0cd6257c6b8899901f6380c2898f890d7e270c16d81e3057d0dd632f873f034e0f2472081af07d21ac4355893713f628a41ba44b18aa61cb42718ea70f1212c4320c9b91d0e258a258c73f034e2814519893f079239041f486b10d560dd6422884710922bcc7e58aa9100e1ddc19083230b26362443b8d5b0f490dce02982550e7e110c32084b112e20e0c1ba81e903f207fc0f7895906e61d444d98a5d12be35c44cc866b01f60d4421987251b810dce49e8a3106e6296a1c1c9f70ea227ea1bac0530cbe20641ba866b12e21cfc25b83c9021e1d4448a8e53070624dc42288f9033e06c46c1875f1c9e1ac46bb8c6909be147a1baca5d140a28cc49f8374903324f45188a0306ea296a258c6410aba1e2402989b912c612c41e480fb0b7206647cf85171ae60b6c0b846418cbe014c0d384b10f1225c4441881903fe07bc3208959944a24cc1b98a4c910727dc67889fa903312dc320ccf1126e043c5148958896f28944998375149912c652983c9021e150c729408d8e7e116c31c8445047e02344f8892b142a0f24087897710622a6c4198aa9108a24343af8e4f031335d46c18189186908fe2a9872d1cad0236029873f0cb617ec31c8255096208fc4cd84a913623e14499895d07fe023407d83b1086607a44828d4915aa1d7c44189c10d5201ec25b8bea87ff) (ReplayFast.packedGroup 6 0x1b9c4238aa9053628dc4a18a0903d619bc1408b9b18c2149453686630d521adc2c786030e5e193401d8f908147006c1e48a75011a287451b8a0914aa110c0878e2914be0f144dd8afb043e028c52484b11342119442283e90332069c4b285b901f62cb41d88d811b5911962a1844f1fc21192258ca49146e28241e4810f1c520f144dd821f14e219e44838465108a23e41f48b9b18c214940d386a90d6e16a431b85671dbd0a2e194828a88cb150c2278915087229b2051ca75146e28241e4810f1c520f144dd821f128619bc051867914da24545f788f905c900e610d82550e7e19bc33c8c6b081a2d84423890b07d20f9c3bb819f036200e21c1c0fd01ea221a1bdce9f05f10b1e10081f107050ab635b86af10ed068e3aa89f8823b163c26d8b82811b006c53a8a3712862824533808d14be06d40e883c91fd206bc00081171376155c4e080a10ba2395208bc3c9036a1cfc18b83e9097e390472a8e1f108a081c35886ab01b62502046c01b14ce29d44a28a37128628242f2808d13820f0c0e88255023a29240d189bb063e0a945ff8a550562153c4b58116854b0f0c39f8831153620cc41e8aa9108a24341bc8e4f173631845f48c350ade33a20d1c3c30e7e126c18c824519ea0f041f381b105f20b241628c810eed047612a801b14ea0f0c39f8a1d146e250c504854908222b346ce811d0142067c0d881a308ca2ea435886ab108a2c3c5798e9f053d068e1e1873f03460a7c47c8b4505aa393c17c87a1058e229c2ee873c81430c7c1e1873f1c820fa435880a0823b15242088d9d159a0f0c08780a3023a063c1e0853883471cfc2fd865903460be474f8af10c85047626c873f108a211c41d8af3151a2aa46c58c350eee2cac5a285db01ba03a41bd41179d0e211406fcbe912c902362f2801b14ea299c39f8a1d128a28dc4a18a0903a209541e4808d13760f1418b8a5501be2924158854f1f96208c4228c05151e0fa41f3820703e6045c0cf81b1054a396a06fc3c507921524208811d1c2e03ac44e8b6101be3674085820703e6242c3cc84b9186a2294692408d84aa179453a8a6706520ab44d08217073a116c524808d06a203f407a8e41110e1aa4367830714e1116e1e48a750356155a156c32907921cfc51b8943168a3fa405888f9034e067c0d882ed15e62594045838f186a1ddc1cf88e3114e0ab40c786ef08e61772156cb4511fe22f435981a3055a29240f48ac6848b2d1410180b1120a0bb4122884f033e0fa21ffc3cb079a2d141018905048a213c41683ed02a3397c0a841d180362bea0dec1d103790a2e1cf8ac681a3103c35884571b4a1d7a046c9a10332069c4b2848505162cb200dc08d003603441ff867d14c206d41f1845b0e5a019c1e48a4b10c60da42228791137a180c3db83e9046a211c32683810df63f7c668445b943e29842a58a5707923fec2c443ff803603444a4808d07c6261c1ff845b13820f0c0338a4b0aa6138c431896b088a211448b8a7306da27244d1445b8e5a0f8c0338a4b09c6218c22286650c0629cc1b683290e521d543ab86811e890ffe00d88828393369c4e040d191e6006e04683ff039203441f1801b0aa6138c39688631d4e0da42228791116a0ff443e873f135a131c48f89a9135626241e48a2310322114423804d1f962aa419083230a4a3c421fec55310fa26ca00dc56d07fa006c22d836905d1116e1e48459836a1cfc2688a2313ee24cc4228847062e12fc72087b715e62aa470f8021039a1ddc06d879d0d1639b2174c73f13620f2408785d309622da200dc56d07fa27ec52683c500350436364862e81a307241ff873f011a0f8c22c810d13820f0c174872d10c61114332860306da1e444e480b581a202d451140d1878625f4068899885d30f8c221899d05d2116a263c9ab0a9626ca24dc50706321cfc4228d170a0904361f1810d09c61cb443184450cca180c1b683290e521d543ab8edf0a260d34319410d87c6110c08682e98e561994301864b05c61e4437d8cd0821b15b41e48975021a15b41e48975098e1cfc24d856d079225d417484c68adb25c450b89710a82285222cc1c907fe1cfc0468553088611644e083c3133a116c39586650c06192c17186e719a21ddc35489cd1215116e1e184c71446395442285d3153635fc52844598aa6110c29b845908b626741e4810c88b7154c22184590a6e0f2422d897488b31cac33286030c960b8c6e086310c66140c197845888b70f242a9873f098e116c24dc5d316d2244c4888839103e38b222dc553098e0f2429b82e99362294c33a8a1514a2197449981b5144639544228847109a2a6c4628aa9116629ec22d849b05d1131e50b8a4d0952296a22cc6970e5208ee3ab8ede821b0ff439f810d09a2288c52889f7126621144238af307022aa43bb81ed0dd239b2086c3fd0e7e24dc4fd8a17149a296c21c865d021a1164376823b0c8d11660d8819f00a605443d7887b03da20ac54487f911fe115c22c8b9b091a131a086c65d00a604344b4419d80a6067222dc73f15e61ddc61a859f1d563ccc3b285f114a228543458e9f192d07261ff808d0aba116c0e4856d079221f433e86030e561cfc46b456d811a0ffc0e4845b088a14a42ae867d0bca13bc39f83c9062e220454d8af312122ffc61a810b020e294431e856d0ad317743e688a48a53))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32a424f8cb10da6177c50085b301fd014601c804d137628744a18a0900360f8c02889c107861d2c18c81e114be06d42a58a23108a212441d8af30fae0de45c58d030eee1de46fe8693059a174404180a31342000c1db81cf066a2592051c29b05060ee40a6879a8107036c062812680a3006c2638039009a26ec1f58a1d128a1d4c1d38965034e038c028808303c2297c2a583c914460cd442481e90fae049c0828a710cf21b1c6fa8b3f0c6e2fbc3928607085e11146958afd0a163aa2041c039009a26ec00d83a51342299c1018a710f0612fc52f4051807201344dd801b074e259407181a7074a203a026c3eb007228744a289431412006c1f181e114be06d42a583ad0146131c27183c9009a299c229821f00a227043a5831f17d221144268a9b10762bcc4b588b311da0ddc1bc87790eee0b2c09785cf0d26325c46585f10da6161c591850b16ed01463a983291eee0d44652850d1e7d013602689c10e9600e405184c707920fac271825503c2297c50e8a3712862824140884510922bcc43287790ba20a7a026c4c701460eb40f0801b07d600e43ad83e30ea601440a6804d1342085c7b58ad5060a3292028c4ef12ca28f407d8e3f1c61013614d803901460eb4263832900361d4c1e48a1d03c2297c2a581b507d625144a18a0907c6053469d81c5109221343eb88b314e201342c385bd194a17b42f886890b9e12ec64b82c300a20d4410e820d04f209d413b808317c602ec0b9839080a3138c06b85091d12049a026c8490fae2114579832900361d4c01c80a3075a131c1e48255143a078452f854b036a28dc50487730dfe1b34381893102ca0d4406b80fd025a049c803888700920134028870b064209ec5f682491d3e29b2229c4ef0eb6259451e856c875b00e450e81e114be006c1f58a3714120e841d683b3076a27044d089650e96114c26384e31a76211454d8af30bba26144768b810ef21ddc11a81050b9e1b9c63184450a6a29c438b8b368bbb34ec42288490fae2a6c426854b036a014c1788dd9035a2dfa263c03903c2000452444538072006c1da8965076626841d089c1075a28740f08a5f0a9606d451b89431412299c69d84c7108a212442688651166163414fc74b15e61ddc3bc8a9b0a960a7c4768b810cb23a7c31f86e90482041c22944c780a6131a29cc3c30a7115b607d8cfc896320ac5e88e0c87d700e450e8a550a86078452f85d30792043c044ca2b17fe022471641e1803600e405ac78314e1028e57d803980361d6c1e480b50ada0784258872d0aa6138c753877f10c611147a380390c062ebc05189c10e960fac31e8e9287d726cc2ee8a2281473f4c0514039803615b4258877f0aa61df40f0872d09c60f2401c89c10e9626e41f5863d9446202442243eb89c618f41f58b6c807326e401c840312c518f6201895e8b53386452944b183c20f2400d85a90efa12c2306c9b1080625722f9c08511dd114e64b8ead08a507861b480b483a31a741c840b587c60db40e8872d03c2006c2b683c90efe17cc4e0874b10c611143328603169e02d22f9c77f09c61cb47cc88630c0611122ecc0670b1115b6090801a83c30784688801a83c3006c3be81d10792006c2d481e1138215b4795872d121e154c2718f5d1d4e176450b89571a7617764b588448bb3154c7ae8cdf09c61cb40298a5d12c6152c69d8e531092041461c897e83c30f8c1b687530e5a0ca4487855309c63e6475385d903c23e222ecc5530e5a138c753832907421d4c1a888631eb63f4c22245a98efe006a276ca4d12be13b44cc41d18792074400d4589924626ba2c2c1fd173915b64dc8a5d048e06d45924539836a338c489884f07d1141e4bd894b17d2043c3dc88448a0b019c52044c785e237fc64744b981c62ff2258c56d14a626e47fd8a5c83a31df450d877f0ada29744c18a5300a6043c3ca412180ce1e1a051caef0662101a046c0e319d900e62718ea70ea6170460083a705de1dcc71a8fcf0c1a1b7a00dc01b1412250c51b8945143a29d439f808d0792028c28c81d104aa04844d084b113760c5c201803912ca292415884b914be06d45118e550ba2387c25f8e410f6e211406d80e7039a2bcc7d088ea89730c5c2a78b051f96035c7e344b180360f2453a873f011a028c0e8812113420f44524851905620a044228af30eee30d44238aa90c2228dc5048b9b18c21a2c2488e7487a329d40d5866f12ca19e46dc8ab9076224743928bf082430744051851900360f2453a808d143a251451b89431412048452482b107a226ec18b8a710cf212c42a78a5f036a39542e88e1f097e390406d80e703e21e9415644b1862e0f247e5888087a3006c1e48a75011a028c50e851903a2048452482b1050221145798c350b9e211c554821f1736318453886a90b0e19e43188bef0c6e2cfc483871d088a3b7c29a818d0b090a0651183e914be069c1404121879229d451b894314121524337837313760c5c61481210b1e2a24424838e86e719e41e481ab12ca1cfc1e88a371286282410f890709620e3c422884715362bcc5548c351736149435486b70f4218c401d88a70e4a24742ee83511aae0dca1c7c73f07a20fa41f3819f03620bb41c787a7114e0ab42ee8b648963159c6ce8cbd081a11963648636850325942a78e8683d70f2453a873f130a245c4228af30eee) (ReplayFast.packedGroup 6 0x2aa4422890d1c9e06245cd408d8792006c2248a2513ee24cc5268a51104206d472a8a231ee2390442286e90d6223145818cc280a3006c026855f00a21cac338808d1762180c1a682e3008f011c6cc40cb8e46182c17e408d80a201341ba878914e618e400d87890abe0ccc01c8a53140a29941e48f9f133e021c320896309ce303c21984c2810f0f2408781a707d2390442288470d621aac54d87ff15520d842c98f8e80a3006c01c8789009a157c277844700a2010633d842508d2118c02080b3182203f402e405194e6260c2f2805113820f245298a051466299418f82a517fd014639f8a5314d62994400823d0792043c4cf836103ae2a6c25b8962809b059439f8067147e25e41e4810f1272391c28285d304b900e600d83e3009a00e4028872d0ab2021c1b480670efa1d9c3b6876f0b121a443fa8e3509c6218c06b842708823a440da89b91ef20e9c07f80110662033406587290a5e183c23f86a30bc2065c1c9408787c60db400d80510ab21cb401c83a113820f0c3a5808d1446211454d8af3010e138c7ea411b8b9e3242043c3e3009a00e41da81c507421d6c3b78086811b0f8c0268039076a07141d080510eb625f43b7834b0fea1f02028c039009a006c04680511302046c0b38959149e0f2430684bf076e18020b3ca4d14b20f240878167141624220b3cc05151e080c0718999076e257a046c3690072006c140808d02371db43b78690811b00e402681671302046c046895912f502360da808d138233d429c8847149e0e042c2408d836a0e941d389590119059e00d82810abe00e402683a107660ed44e083c90e96059c29c8a230a0e265c422881114a2329c338809f0ede0d2c5b3416789da25f2046c997011a257208dc0390eb60134749405187c6176201cc04d0036014401c8a6102ca06d42af83c912b2288c52b8845108e213439684e315360e044598369137a2e340828a8f0a5e28d408d85cf1ea900e600d80510d0a01341f181730abe09d4271886306d21e442208039084a02e47ed816718820eea01cc04d0036157c1b483fd10fa06d44da89ad13520f247f48e55035e174401c80a1138109d600d805102e6013414f83691302020c13a8304853f05cc277804d053e2604182821d12b224cc08b4305949a27ec51483c4853f0da4028417380a20134051c3e306d21762028c04d00360f8c0b9805114c205942af842501460782028c01b02e60f8c14f855f084a0144051c4e30a260d2c1b64051853e05cc026801b00a2020c482884f1fd61cfc47c8af31a322414416897d149a24dc4fd823f0145014600d829f0abe05cc33d804d00a2260416582c3008e111c1a58d988597256452942c3884a3df423484cf0e0201747058ebc80a3006c212855f0cf601344be8a4d14ba26cc6df80511332161c17883c907ce21144238a9b15522df45ff429f82e601341f1879100ce25e42c4804d1482006c14085590e5a19ec1a489070792288c72a88450b9e1f1c5228c3f0e4613a42e6843e850301340338a3f12b2290213cce4301c631c20f0c95914ad05ce00d804d02e6157c0f08a61130e0f24511884515362bcc4ac8a570e5a138c61f8fa714dd07861f1836d009a05cc27781e1003601340b9855f0e5a218c271834b088211740f6c58703da1cfc3b08275879237e448241ed8e7e25f452d83c9187e3f5a0f0c99d03c206d410e81ed13820f2429c8e55035e28944fb85d1014107b61cf839d03d908761e484d1149d07b639f8955127a25320f0ca4d13f628a452c810f07923e7c4cc839d033b270418f82a5170105ce02683e31246013443581650e7e019c5218a4112f225541e48995035e0ec44ad416580ce292a026c77f11e624e40268165003615842f28789140a0f1443e8a5282cb1e2451940bb968a080c70740a383da11ba041cb9b18c21aa42c38690809b1dfc49c82a9003601341a4867b0ac20d2c6e94051884a19ec78b85170e460d3c59c404d80361e2427785e5009a27041e1874b00a229cc5028a331ae629945f48845108e2aa4727875f18c2164c358858710b221dc3cb88711142205442980a306d2020a051c74b0ac21cac338834b16ce027a041c98317d221243eb884711762114579883b034e299449f8a050e960f0c00d844914d63cc474f85fb0ef2020c0258dd901c2048c28d854c8107107431281ef0512354a028c04d13820f0c3c4836914e629947cf8982809b1e241cf8963073a1e240d3899f0f1229cc7f48a64807300e44a783a3131100e61cf839d1299006e01c8a09128628dc50e804d1376006c4e083c30e960c640f08a5f036a152c5118845108e2124426883b15e60e043eb88b306f22e2c68187770ef237f40418693059a174464b85f100a2073c5ce40518f361e742ce88708037006c26384ef00a200e402689bb07d6287451b894314121d6c1f187530146297c2a580bb13423dac51e819d00720f8c00d83eb009a014426380a3017626843a98f6b194a1b143c989bb0eb613bc51e82910b8216f451b8943130a0c1c15d82bd03d2086403f83351692025c1e683cb05f102ee01c801b07d6013402884c70146297c0da875309de26ec3ad83e3053602ec7bb8ca5147a1814071880f0f2637d40f48400817700e402689bb00360fac02884c70146297c5338203097d028e3a984e30b6e153c37287730a1e)) (q (ReplayFast.packedGroup 6 0x29d4020801b149229c433b86110e7e28dc50483c9008e26ec075808913be2a3c52a88231512155457988ff0f8a1ddc6308b9b14da1ba42c785a10d71011e00f8a4900820f241f1804713420f441b840478082007c53a8a49079206ac39f8a371412011c4e0831f011a26140408845108e2a6c41d8aa917020de46308b9b0ad616846b74081803e011c4e0831f079229c45d483e9010220c45c08bff023e0dca046c01f14ea292402083c904aa07ac0464047803e0f240d58965003629c433b873f146e250c50483e306520e7c1b8821f06a2035c48e86070076011c31986a90ace10343af890511fe213c4468b2b071d028601d8f8b1f92221a046c01f141228dc48b8847155231842c78b9b055a1f9c4228af3107606ac4a18a55186a176c04680dd01d204dc58e87a4811b245c4228af3003e30d452a853d108e2aa463085a10a4a21243eb8a8d109e0bc400d8a710cee28dc2388d3d0b760b4c536408981d6007c51b894314120224423838115523c6c78685250b1e16844384089803e28244a18a370e7e02241f483e7071e067c0d882ed04ce1ea2044c0eb0a7a047461485a10112211c1c08a8d1a1222540128b2a81130fa41f3819f03620bb42f187a9120a20b478640478cee181c10a85cd120e32f2020c01f1492000400f8a67149229c453a873f146e250c504801b008226ec07582570a762614341804714aa15541e48a0f151e042c4118a890f8a2bcc4248a6d1d3e2ea424783e8808f007c5048a370bca0f12020c01f149229c400d84cb14ce29d402085190aaa0f240d5896500de261402389a108b6085c1d889c1134a0224536872f088227145d68cbc81130c7c00f898514e22684183801b0d0606ac39f8a37141217ec0448845108e171c54d883b15520c9c2c785a11aae274a044c31f0e7e007c51b894317520fa41e081b106f60be448982c510820dda023c73f003e28dc4a18a091fd22d1405882ed033e06c408a88f9120a23fc3d38af3109e22344728777071e11cc2c784db0dde17ec47483211baa39fc023406f803e01ba023c41b09fd010600f8a75003e0f240d58a55021e14f451b894300820954023855713820c7c5c08db51536176c42283c6808f043c1e4801f146e250c5a2818f11f22a6c3ff844f0c7e0d82020cafb003f006c023801f0ab20224020877d06d226e40468fff01ae038c5b68962811b0234020c01b003e1a14023808909c6156402084250172144c06b80a110fa02a47ff8a60815310942d585b50bea35442368b9f0d3209dc59c40a18036007c02385590112138c39680410172161c1b489bd01420ff4051c3c91caa288c2e78845108e14bc54d8aa9020a2df41ae40a19336007a020c041008e006c00f8559011221f453480a314c206d418b83c907c61a143c8886309c612fc70f87b703d2080c06b82351346144c183845f04f501061e4801f01460da44de89ad135226cc4da81af036a253c7f48989036a006c1e481af008e02242ac872d09c63a9c5118e55108e174455480a118c227042c380408147006c00f8047011215641b48789055221f453940899272028c00f4067821e15040334047808e1df41e480a9011226e40598a528153011c046c77f1d21011e046808901520f240238a57137a02ce08785411f89011e0238459095e3952023c047136102a653083051365023604485e50f1229cc52989b9140a28cc1e2408986d2007a033c5d30111007e00f877d13060f8c1b6801b0166019c05488630882157c39684e31d4e007c04680b91fb60d343b580f51ac10236033801f0152006c2af80b30efa218c220843709c61cb41e48a65011a29aa059c067024202ca0b2c55f0cf60112090c77d003d02ce1658a5c8153048400f40678efe007a028cca90a1e1084240401f87c6007c1b6403983d20cd200fc01f130e006c01c85590e5a0f8c02883c900ce292c2718863086e11040268a6f011a29a200fc3e3003e0db2046c8c91986173c46782590a5d013622084e30ab210947ed879101fa03d41a68b13080d007e00d80390ab2014400f88630882138c396808d009a25f449e894a811b006c01c855900a2007c431844109c61cb407d81ed0fe9013666f808d12c20f24026408d99be0f241f481af108a30fc52d408788822d1c2958e3d031a06543298f3a803f006c01c855900a21cfc0338979144224bc4f98a41036a0f241f48e55108a211c424884b0b9e175c54d8af315521f5c3e38777148a1bb437489771782041c1908b7d153e39b42cd85e70bd204b43ce8c9b003e0bdc054405187c60db400d803912720144220852880a3006c3c4803912720ccc2ac872d1306138c535864107921302026cc3f160d011e2a082e8808b109423484630166017401580291ba5010603082ee8073344c01c801b07c601342af8051008219c43c8804702ca01144ce404797620b0c1a68046808b1cfc31c83e30792021c0da8959043a255472a8a23144a27dc49989970ba2211c41081af01422aa47b8895d1382318437380fb08660ca41458587008a088c2f94087879213bc1f18a4d13f628a452c810f010e3e7c4af8999033a10cc07d83290516088c4548085028224d47678b1a8083006c026855f00a200e42238041011a05960f08a60811b2674046821d14b102361e4808d021e256449b89fb14b625dc4188a9b1066) (ReplayFast.packedGroup 6 0x144c7a58510842f1b0c36c420d8436371c2058f26830f0634089818702d107961ce832915aa1ca41c881e51eb5081e4db8a8e840b1a0c10d842518d5043676f810c84032d0c5598ab083e3128c37041ed8b6228ba0f5c9d90672036c01c41e782060bba0f0cc0503e230141008e5a83af12c454741d5840e272a0e8c1411bc63ec41c841c5853201dc04a40ad82de02b40b541bd9a8e210c35e899e836b218422b41b181ca34720d7c15709261d8a0d5c23d0e221c345e08ddd0c91069e2ca8fee833f34b443c86bd14c906765e08ddd1985065e6018456831f050c0b741898b32054a0c0c17704a1055673f8dd502aa1f420b9c0f71f29059e07b822906a105560ea835e82a303a420c414f8e261892090c3250ae1047e167877681bf1d540e840b18eaa3b4a054c0f10dd501be2508430808f3884318404184020cfa01cc79d13b207c419b401b88461192000c01b003e01043ad800109de0f240238a67084a02a44d0811f137601bc6528a3d00723cfa037c01f008200040238a670036109405489a1023e26ec18b83c90172233452a89c112b22ffc52f8a9b00de21141db80de8153000400d801f008e299c02080a90b5e3294369860516f619dc53840a98002006c00f804714ce10941e48041017229544ac8a5f0ab602c40378a770a2e048427280d713761b4c7c080a880df156c0378a770ee613943694047803e0f24020875b000213bc0238a3d0b6e297c20189bb07c60544652814f13421e4c511884510761b141b88307042e0aec256827d13820c7c5c5414f8002006c00f83c90082011c2db8a5f00ce29542a884ef0562170466f875b147a161c0a88d3b108a211c4248a9b15e61fac45d880702ce29b427e8985029e055c0aa80d7025e144c206842702e6038c4dd41738bf636b41a881e9041a035408281730c49053e00f801b000213bc1e480410b6e297c0338a550aa21d6c51e8d3b108a2a6c579816714da28dc4a18a0900d201ac03680b50e163fe205ac35b06ba090c1208bec808f007c1e4800109de006c05a8a5f00ce295415885510a22035c02382d91375011e020800102a2007c00d83c9016a297c0338a550aa238d42108bf90ee61aa4277840d1eba259469d8845108e2a6c57988bb02ce29b42fd8621008e1d2c58f88ec808f007c00d800109de0f2405a8a5f00ce29542a883e30082054402389a11eba259469d884515362bcc0b38a6d0bf6211c45d87eb128a0ac417e81cb1c6a10845fc87730f261b342b386a90a22035c20681b5146e250c50486270c4208140b9810702161e943cf879d0fca04ec0a9814f0b3a0a8443b8a9d0dd22ee20b9c35d06c21c2c58f416794aa0ac47d34151803e0f2400084ef00821d6c09089bb02a2100c51e4151803e04844dd831707920004277801b016a297c4ac8e1f14aa0ac406b8c188243007c1e4800109de010400d83a113821d2c18f8121194a16dc3b4877114be25645118a55056221142a88a9b10762bcc5c08b8b0eee1de4082827d0dce173c0a886a68243007c02083a113820c7c3a583c9000213bc4a2801b0242297c4ac8a2314aa0ac442285510a220bf454d883b15e60d3c1a28b8111da2e2c3bc8105046a09f42e781e702a31c5c2974121803600042ad801f00820e844e0831f0e960ed44b283c909de25145f48845153620ec5798b8111da2ffc5c58779020a08d452a82b104fa173c37282fd1f5614bc1a78ac8823f1b541d982251e7e32945bb41178e1e189a05ac041003e02d208ac4870989011e0238f6a814715043d5406f8ab616dc023c71f10da2fe2000c01f149229c402087830001010600f801b14ea0104277804714be01bc21283c912b2288c72a8a550562211442385cf0aa202e454d8aa90f8e161c53680a30eca2df438b86a9178202a67608984811b14543038ec280df007c0238a5f008213bc53a894314ce01bc08b89ba80df007c53a804714be06d402084ef00360f8c03783c91fd206bc03389a112ca0ac47928dad165a085c1b840898e8e29b2037c01f008e297c020801b0aa2256452a4047803e01bc4dd801b0082011c0468a7080df01bc00f801b0082011c058842514ea1cfc51b89431412022453888f9120a19dc579884f105a18cc3bb83e907ce07a4164815080df006c00f8041008e02c4212855b015201bc4d0898504362e92059c0f51f150236058855b099619dc7be8b7b011a1aec46d40b18ab61c8c30288db14ed01be00f80410036156c023842514ea28dc4a18a09047e241403740a9803e010400d8047084a156c51b894314120224482884f105a08fc4c2867f015225942dc8c1514ee3b0c3918b2e8153007c51b89431412069c07183ed067e0bd4163408d817229dc22384e71f162ec2044c0410036011c212801f14ea156c037cc611736161c53886a91e1e29da023c5e5008213bc00f8a75146e250c504801b07c6299c02389bb00de26841e48317080606044b280891382126c15283e907ce0f0473481b109f502262dc855b128a01841d18ec3182a2dc421381bd080901be1ff8244808f007c53a8a67003601042ad873f008e26841e4806f130a085c73d8965034e39041f486a914e221142658683060e2bcc040cc4f0e09011e00f8a75003601042ad8b4511f22bcc1e48fe9186a06640d38a710b9e259426584cc8083007c5248001003e))) (q (q (ReplayFast.packedGroup 6 0x144c4f3840d084e276c4b5854b00a6197c0da411b8efa0e74194811b02aa03f47ca411b82360ca41ce8011051e0844399873903263f0c14f871f18de1b4415f84a1094a143a0c9c211073a249c272875703ca31f45c8818d077a14bc03389e282ab046c194839d124e221407a84e70e7239cc2898b0b093a31bc0a488f718b22c84146819307c1046e194839d086605cc120888482070c5c747873f0fb6040c2af8155137e369c1e989e30e5a046a0aac33302aa0db2081c9eb1d1e3a343ed804d0206279c18b873f13ae276c0f089bf02aa25bc0fe865f00a62ad413c8827177a208c41489530b0e166c2c586ab15e61ec41698bb70fea1eec3ba4155809a0a6c74689eb1d1e2c9c133815512a5078618b873f124e369c1e989e30aa6138c7e58f3882ab01841d1824105a6086444241038666249c33a86cb02aa0db41338103116a254c222820d10c609044f18da7137d0556102836c8233181c55b40d1881a36ba041c5970e7e174c26c8067021e1eb464383db07b206cc44f88970f8620e45468aad01d20552026c0831d1a27ac026898d1d1e1cfc3ed81e113ce1acc5a288ff117a03444a9839f03ce278419389e306d21cb42a38597117a26344f386b3124a27744eb896f04ae046468a8e2b13d2276c206866b0882156423180870dfa317a0f3c9e7131a03ec14583690e661cdc39c896f058e3e2408c8f250a2227a411785b10b7e076c4e18c6e81a32d1448188b311fe22f448287b511f2231439f892513ba0bf42cf81a913c2028c4f1886306d210dc4b78cc313d211044ed854b0cbe014c3ee82750b1a3764068812b017e1c4a0f0c9eb01061f6c747867503ce0b0c4a9821d01ae082c07e80f503c2221448283690c0e1ed44b78b3905510b0e07d821d8e7208b20f3c9eb0cea3a34026808306521f6c3be8e8f13c2165c2a382fd064e31844a989e311fe0e7c0b3888d03ce3dcc44280d7069a2f7458941e7873e0ca407889311f3a050479d85c518ba1274252862f02d21c740e841e181f603f407a8953110a167c765803a8107263474689eb1d1e1cfc3ed8927134e248c18b8e6f13ce19d404189e30aa6138c1b6826712a6078454488ff0ec22e6c2c386a903cd07865478c0501ae07a4483821c810719d40f0855f0106109416289050a2620b47f641e1821e146418b873f124a27744eb89db088607844f4872b0c06192c32886e7046a3724573835e83c3019c1ec83db021e15042e983170e7e10e4291889f15c620b441c890d03c20d7c6e4863b1bc105460d48f68809b26fc747873f0fb63a3418f83d31b4e278c396804d066a269c49185530237138c2fb8f38809b1f6c4df89eb1d1a369c4f1872d07a61df44c68e8f0e7e046c4f0855309c601344d385f710462f1a08dc92513ae0bf40a8404d937e369c4f183d3063e249c08d855310c6138c4f3804d045a276c7e580d701f61f4c161415187a60c7c39f85970a8e318447c88ff153620ec579888d1aae331c5e0837906ee04843bb8c3518fe15bc143879b02a221ba19ac36912dd046e1e9898d168a3adc47c89e315362bcc396855309c6046c61a423b8eaa08ea193c44b0fb50b1e74689e5045a279c74784e313c6043c2a084d7124a27744eb85d300ce147c1ed83d9113e225c3da8aa91e023bba116ce8f0e661d6c74689270f2219d41b4896f058e08b42898dd1096618ca116ce8d085e109476f89db09ca14442bb822d0c062b84196832b1cf908b64f48fdb04590b1e33a836912de3a344f289270c0a241c35d8349068208547e88ebd1ee60b1c4ed840d09ce1d5434f80530a9626fc6d3831f07a6278c4318fdb1f9610dc4e1886108aa093c25d82d70e090c1e3a086ab0eb90bf617e888d060b23fc72142fd81ca151c2d2850105f233540d889ed0352151c4578ac10b9e16943ea80e51a0e278c39684d70a8e17c4297855913b6114409642f9951a2aa464542f78eaa1ca217ac72f09c61ca419582fc85e3174c29142ef875603ec0b8417d87ae0de40be877885db1acc29642e9966a31ea16cc3a312da0a3478a41178d662d1448288ff105a22f408b833685a7018412080f911090b2e0728e04852b0a541c542c7845222142738da0845b12a44f1420b869a269c16389e713d600cc0f4820b045a08c467c8c0d01fe27bc0e5829b12de035c49289dd13ae053403089bf067a208c544883b15e623fc1698c611c9e237c24882ca85a727943c489ec85971cfc18c82c91a06162c3d0847510ee1f9440982890f4e0df402781b3026e031461242c987aa0ddc1668776841727b44f582c9058e279c1a689a703d2082c079895304f23a3a105c34d134e00cc06b81e9110a082c4c68e8f0d663c1a163c9eb069a269c01980d703d20b1c107888501e6254c19f8a8911fe27b43be89ef1c860b263c489e4858f0d341b642c5884a1c8c2728ec50b9a1aec63742c38fba254a154c7dd13b50a962a98e34854306a42cf86b30e8a1d8c48287ef103a264c54a827f05d60a9a14fc7551f850a6623c847f0dc50a0618b853284ef149473642758cbe370a120c0f30481099e3ed825d9c8624144168ffc84b303d456a425793ce26340fc896e848b08a412242518762365a122c2150811090e5d882150452101a0bfc17702fd086610c807b12a2269411f86bf001509061d1833110bd08fe2d88edc843b) (ReplayFast.packedGroup 6 0x140e84245800a0912174c00505d10b6600282d885eb001417a4197800a065a0c3c005030d111e00288aa838b00140e240cb800a032a1e6c0050799111600288ee88830014739443f800a25b2218c00511e9108e00289f4883b00145ec4419800a23c2202c0050809102e002840a8813001423e4403800a1022200c00511ed0bfe00282fe87ff001423b43fd800a27f21f6c00511c10fae0028b5687d3001459a4095800a02521f3c98f145e1b6c62c8af8870f263c517438585aa0d3c31941c184920cd203ac00507461264251807b027e05745ec8c75058207041468387070a01d404a41798bae05e42f643e58abe144a1f0c5510a55082e53c853080831cfc02041b7836e082a17ac2f50415090e121820a813f027c10540cb8196082a1ebc7c504150f563fb820a87a33ae410543cd9b32082a1e5cfe304150b8e171820a8793327c10543c79eea082a1e2c68d04150f0e343820a878318e479843bb98b6082a1dccb7504150ede6ed820a876b272410543b3916a082a1d8cc8904150eb6667820a874f2d5410543a59242082a1d0c9c504150e764e1820a87272fbc105438f9b82082a1c0cd6704150df6668820a86f7332c10543779762082a1bacbc504150dce5a3820a849b0934105424b8496082a124c24904150dc6220820a86db1bcc10543698de2082a1aec60b04150d3e332820a869b1cbc105434b8e56082a1a4c66904150d16338820a8687199c105433d8cda082a129c63904a50ce632a820a866b193c10543278c9a082a182c65104150c06325820a85fb182410542d58c06082a169c639088d0b2e31c86f8858f18e4222400f8cc6082a006c6390e6100164a2800f000a00340008e7c858b06cc3fd42c383d23332101c983125a294a08bc203022d000e19b874b00050aa61f9838c8543165c5a1415982b20b6208ec7430239082e1058a6a84ef035c043420b8002082c4f4404d809a0cda133c1a904cd09d6417816a84df25b416c828d02b60af20f5c1e9104d010613b81eb01ce0102133c54b00a612e212bc67716f509061968b28845b1d0c2c5875c843b1d2c58842198dde23942e885d70e9e21bc2cd85f103661e9a108c10f162d08362cc8b3a84171e2c5364101911a0402102c1f90541079e1bc8ad10ebd07966c7828883c301ec1f241d187460b640b641cf8e7e1bd2084c51f0a3a042451341cd91762aa45e540a78366013c2f880a704e1071e06d8672836f180c5eb402180423dfa098c74b06f22e2c0988133196903067258f3280431acc5994003859200845c583790eee1a4c0e780c1000506d6164802107a62e044768b8b0eee02fc0e6874c832f109c2108eda8327008472d418787a625aa0aac74b1af9046e2d2875d120603944488500823300d44f6411189b20b2c66e87d48207197413741019162028a05bcbe510522a443d8865f03fa17ec6778bb7089a1892043cba7151d0216547804d95120c1201ace8f1d1a1f6c026810313c2248c4d38035010a03dc08c40858446046c4eb89dd124a020c4f1872d0a8e165c39f8ad506a226fc39c872707a60464003807b030e14bc2e78b911ec6262a01ace8f0fb63a344f5804d0206278449189a70236040404088850e7200d2040c32b16a100d639f89e11246269c4eb89dd124a020c4f182fd12a6046c1b4896f0e5a151c2cb877d124e02f41968d4909d62fc40f4873713ce05540748197010e26fc0a080851f3a00d45318111032607440e3830110661d5c05b890d18ba0202043c54713ba275c04385cf13161cf40d081b318ad021e18f85470a5e14ac08284371702067441889e918ca021c4ed403583d202f40a080851f3a298c08281110332074418081c713161d5c56b80970bae17440db827d18ae1ea43e1848306c21e746ea87130069065e49189a7065a2fc44f384eb12de278449383bd07a626fc0a080851f3a3bd453185c5020a06645d58b4b093a1264295846d086e276c02984110cbe065a0aac9d713ba249404189e309d6254c2cb873f02aa223447f876083270f6411c8cc706c226fc0828f9c82ab275c4ee89250106278c2a385970e7e2ab46828be10a021c444ed84170836021c4f4815517a2377c64c81a103261bb41ec87071bba02d20c9c7cb0325055632d823d106e240c4058bc1060e09b41ed83d90ae9046e1d8811985fa254a080c9d713ba249474787db1d1a27ac08189e10106278c49189a70a8e165c026873f01ae1ce408d84d709d6302c08088851112224c446806104220da408c8a9b15e61ed447f89bf12de279c64c82d5060e0f4c6638c9b1869046e06b89d713ba249474787db1d1a27ac08189e10106278c3968923134e165c026829b0e7e249c71e843702360da4220896f13d20d2c1a1834d02aa0ef41e983db07b226fc0c989e70d962fd46b081ab819a0e320c9c5470b2e330c46788c70f6a2a345548c991a0a0b541838b0e82ab151c2cb873f187e222447c8aad1a0a14043ae871103561234345819d0d71046e21b854713b611144e489e706d22f84208896f111e014c32f8aa282073a344f5804d0fb63a3c4938103134e046c4df8da7063e0f4c4f1855310c6138c1b4843712de05540c9820b01f603d44a988850232279c0ce8c2713d223e4220896a832710dc2718553045a3a944f38441033a27a20aac4e30aa60f4c49380fd045a)) (q (ReplayFast.packedGroup 6 0x1c94193409d824e027409441fb865a3cda0cdc1fb01ce2d7a0c2c237030a11ac06c812b033613120a3c33102c2051c04a415d82ba0b622a6c42302c114ee2a3859701d62b0c3858b5b180d14e60ff8c948a6b0d3c296c2d5064d14a6393832d0415009633f8b3880470094011833e873f0e7c61b452387d20e2a19cc5f9067114761a683711899146e2c684ec8a1b00044f04509847a014c29f81030b2207dc17582f3091d115604784548a0f32fc4184505847a0c7c29f8b1506b5140e46e86ee84a306fc12840ad8eae051405644ff8afe114227ec9071e791136272844d14ed13ee09980d902a50d160868013028616c479042f5804604a20dcc34d09c60d12065c0cb05e9027604e81b8806b0d9c240401f803e00d2174c00113d904c61748130830b0ba40c2421985d20862020c2e90081020e1748082840b0ba410244ed85d2339a156c2e9055913661748a8a829f0ba40a740b585d202d226ac2e90e25134e1748a9e89a30ba475744cd85d23ab2265c2e91981131e1748e60898b0ba462b44c385d2388a260c2e91add12fe1748d14879f0ba41e741b985d206e225cc2e91ac912de1748d4489670ba458744b185d233ca257c2e90f4112b6174885889530ba443b44a585d21e9a24fc2e90f85022e174808a89370ba43d7446b85d211aa24cc2e910e1124e17487a889230ba45bf448f85d22fb2246c0eb1491121e0078a7089072a6c7d74481800232e223ec781195511de5798e9886af1c3c1ab864488eb15ec6364473951a2ab2238c5810b061ca210fc0011319067e1a183e7033e10941bb846908c6087c1148ed087c30d0c16a8b7a868b0dc41f042af868a0aba0f3c74503cd0b263a582c882fb1d2c0be417582ee05d2086c479021911be2d88ed488cb19e4620445f8f0a0b5a22ec5e50ac9116e2f285ca88b317942e244578bca158a22ac5e509a5114e2f284d488a317942f0444f8bca17220dec5ad037911362d581bc8873153c0de4431899606f2200c5b903790fbe3c781bc87d71e340de41c3838606f21f3c55b03790f363608b7a870f0d341b88304836f086c0db4313905a3fda17fc78b05ad0ba616b8a370f1628ca16ec31506321ca43ab89c085af000408c42cf897a166c2f841818302393204fc3d3013d0ace07e82b2856b0e5c17f82b8855f1cb41b8838f0022082a14bc34d06e238f213ac14104e906d618c87451686080441388f9153620ec57981b4815b02b41f5816a84ef19dc59c42478dce0ce2121c2d71d3908fe303840a837b06f452f41ed884a374c281851483c70bfc20e82af027e07420ebc34b06ba2b840a841bd80021f6a0d2c4e7048a140a0cfc24301ea0f320c9c55106e504c60908130830b04b409481a517d905861f4838c81ff00cc07f407386d601ca066caf3062501ce00089ea8063000474787d90fb5001e4e8816113d6001c01885a314e100c60188a7300e629c41b58185019a154c2af87350e76110c101835d075906163548276819b03342728a2f0946127c28b40cd931e144451786e1051e1002018c0730062005c27380cd030a28bc3ab82a8830b139c251849f131e143c06b80f301ea14dc4b189b914e20a942ae8a5314ba06a40eb415180220a3c0308fc28297174c0a840cd802e10c40668386810f174c2f28067021e0f641ed85230a3e0b1401f84d70892158c2874073806211fc34d869918f60ef4039819f037a037c04389b88227138c1a6872881bf0d9c5384087862e2aec4118a9b0c56078a039c03118f60ef406f869b0d3229c41b389b900e6050406989630e52038c39685a880e700c463d83bd14e20d9c4dc8a7305d2025c3548a33127e281400b81cb062e1cfc5cd88f9120a2a6c579882d121223f43bb8337151e042c167819280630cbc1988016800f1aa44f5814b00e611fc34d808707220e2438d872706520f7c4dc816114e609dc1de800713d629c4089818514ba157428983ef085e00dc01882b90db906162f285e100ce30ac529408793d6052c039808702c31d6c0acce8f14e1021e354818513720c5c043840d085e00dc018842714ca1b7415c83031306091c7958b31066d021e3548a73030a26e413b873f0d12001c04381590b0e16e452e875d11f2240c1198af3116607b4393816114e229cc39f853702f224fc50285530abe294c50d810f1e6a174c1788dc907b2147c2f5843909be1d3a0f6ca730d321a6c63d83bd1e66078e52984e314e21cb4394415992363bcc174408788fe0a7c393891b0a262c2c2ae8a7080e7052c4f581ed00e6021c53986a9089d021e1c48159010e1c9c48d898f0af228ba043c38b0e3e0f9a039c18513720fa4043896301f201cc779823f094628ba0c2c009000e0ca40f18351030a088c36e408794e61aa40718086829727ac0a581ed8f0229c208fc11f11f9052e34e89eb02960a5c25181ec852f03e434e815914e61aa4779891b0a2e0fa477a8537145e129c0b881c314ba145426b84e314a62e6c0878aea82b310bc24f86da829729cc34e8009000e1aa44f58a7102b210bc15a81f10dc20a5c23c809105ba052c226844f84ee03f44dc444d9bda246c1c642b5885e1a7435482b50dae0d9c1c28a2f137213945cd8905105a3fb41f285130aa60dac101415994e229cc3548a6506ce26e45d38ab506d6260a002c00502b109be002826e83a3) (ReplayFast.packedGroup 6 0x174410e8913121620e43e88b8109ae137c26d810514aa064c5244079973a06d42c5846e80d70f4c61388f910762bcc0e94069800227b44e083ef047a08d42d5896507520c2c1c3837107421c941ae833502e612241b686fb0baa10fc0e2813d02d500be0268a670cbe2874538800113da098432b823d046a00f412a829b017626ec0c283ef0f0a29d43598069005e27041e981ad150d01a611a823d0cae0134533865f143a097c1308a71000227b41f7878514ea1acc39f8a090b3e06a45a2881b05562414035806907b60d643da84c501b2048a017c329000227b41ca8965005e29541c3837106ba0cd424486fd06a23d7c117402f865200044f683950f0a29d41f78a0900ce020c1de8a4901f60a2c03c83fb02e20e7c1c5802f03ba221a13ec3d3018106b60d688f881271cfc18f83d317020b841bc4079800227b41d5871d0e421c541c38305064e0e7452a843706da043c21f827d02d60d440b88583153200bc3ac8cbd07fe01e4049427d81ae03ec2458a48830b02ec4dd804d14ce197c50e8a71000227b432b823d030a25940de800113da0eac2c38a67046a1cfc35982ad077a0f4c4e0832907de1d7447c823315e60b9c0c8818d068a295413e8386868b174c2a08dc90dce1552173c38d12e61c7419383870dce372452a42ad94ce1acc2c382ab8e7e00044f683ef0eba019c47c8a5515e60dc42a78776835b2a6c5c0810515e61cfc0608c35035a29542e7827d8e460ee20fdc78513d9061600089ed029a161c0268a670cbe28745388a0904c2097c11e823907de1e1453a844f0e7e1acc3b1881b01122414035806914aa1ed42a0818481770134538800113da02ec0dec78514e9010e1ae87230aa2064c0448042817702ec533404d809a29c20bdc3970eae070c0de814502da155c03b854c82630e543f8404d809a018e00083ef13d901362f2873f03f6159c23f8479047a0b54308800113da2824130825f04b6195c11c8235007a013455c821f075a27040988965075605ec0d6881711f20a9c155876504fa018c2c3859714920bbc1f883f905ce10fa0d6caf3013e3a641a68a5482f7259416a86571572087c3088a090d521abc35b803b074e147c24c8489006e3e2c43383451aba1982098c3d3063e1cfc2cf8131055a1abc35b849910de219c3bb8913122220e44208661035a2e041bc817b094904c61e9876511f2241441d881d02620aaa1d6c2d5072a0ca44988f8b0a3e18cc1a886a9081a035c6d78a4901f60ddc4b28a1d0fba167c75a87d4809b0b5400089ed1412195c11a89bb062e01344b285e7066e159c4118af308de27041cc83ac88df2a2447f882310762a6c18b873f07a62d0c5438b810b3613021d6c46f028a173c61a8e9b077a1b9c4b9832683f7195c11e823503f629c41a9c2d51e9e2dec1d641fb94e2178c52485e508963d3c11e825b0bc629242f283530b2e1cfc3ad82d50cae08d452a834d06ea14b4193839d0bce2ae401d83a70a3e30f422384eb03f61d6422e8fd715e63a6c3bb85cf077a0ff40c683888bcf29242cb89bb062e209a1a9c5970e7e0b5400089ed0cae112c3b08a5511f20d342968af3013e1ddc4e08353072a209c4dd45e5800232ba2f1c0010ac227b21d6c3a71dbe0e741b4834d08860cd2109c213043d005613081291e02039c1d6400b802a002c00984068bc337145ce40b3816626ea245c53d0915177e55c821e8bab0d74205421b8436087a22cc3ff081211620bbc5d502ee17ba2eec5b91375176e18f83d31715029616880a5093d1766635821e8b971d2c6c2809f11f117261a5834f0601171e2cb875c8b8b0f6c25b84c51ced16de26283610b6e0d7a2e0c8fb0bd516f6185821e8b770e5c10f45b98b7200044d345b98f1626e22dacf010b6916de6ea84b68b6b08f41af897706420f641ed84b709a63a02176c73f0a8a165c0fc82ec8b5b138c2d645b38ba238ba2d7c4db09b116b621c8186804b083c01240878a82208c415823317a222cc04345ab9b4e29522d4c55f00a116863c58a4688af145422b85168b2b1d2c04f445789c6115a14ac755065e0a522c9c1a107b613fa2c7c31f07a61d2c1bc8d01043916262cf8b3a86ab2a6c119835506bd1616271829706e20dcc1a68c4d1835109e21380fd0a250dce1a683728adf1e642b7458185aa0ddc5bd81e90d52367a2bdc4e308721442226c3e7089913fe08587f30bae060a0f2c1cb091d074e18f815505922e2c34981d303c906460c884fe8af30c1c3ae86b1095115d6303832f0e510916122835085cf0db417345718e821d0c24c4323864640022b7c4b709710dce271855106e5080621284e30172144c2c380d70401156e2ad8516804b181c012445188620f9c0cf82d31ef90dce1b88373032a2b6217bc2fd05ed087e10f899e875b036c262430185aa0c041d682e30d2e0df20cac19508a115b61a783a6843f26843c5821e89c3031c08784e0826301ac034831f026115ae1b2898488db11b42a882d2829715040a5456585fa1a9a2b1c6e7064d15861f78a7085f3169417c41ed8cfe07b22aec7e10275100e27384028ab7139c21384028a5b08d432b86e70c760d3429641e392c6267c0f189d08aaf05ac016816c8357033c0d540a5814a17b22aac23506b2389419a451f85aa18c21aac71106aa147a052c0a50bd5153e3738334824f)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca447c8477007910de2ee8ba718090ff62ee81f5180a2a2447f811485170fbc2e9873d13820a2c1ca82b706a2167c06b80a2824b14441fe80d701f6041415b859f035204943b24433862a10742178dad084617744e0801507a63124505835a883b3cac17f8a1d0cbe299a178c65d14350566162800102b10b1600082ff037a046208acad3072500b6267802c807f174c17882c5087a00fc42e81a102ee21fc08a44138b7e01f46f344018b620ada038c7190e461d2c03843d19562061c411406385fe018a0e0c3d103820d3422143ff8bfa1ab431143f9930a0fd617f835687db03ec15b41378e7e0c7c1e988d90e9204dc3f3857887bf0fa41c443dd89c6154476643d7997600044b743cb86e2119c230805d1ebe0d421e4c2d10a050f1611d85748787071415b43bb88020ada0e1c1c3056f0adc4b243b5846a158a0e9c5bb1abe0a24197823b0a46074c11743b386563b1a1bfc1d506fd05fe026839282e7014c0b9817e856f0bfc4b1416986620504058816900ee01f41f482b719790ebe22a8704875b03f4193872505f50ea619680f505f50e8e0fa8826873f04dc3f0849e873b227c44b882d15520102093c0eb0b4a049c280439786d6007a133c1f504cd0dfe2688ef10ae10d760c885b886b30f4c3a588748187030c3e7435780e6260a1a2c679120d04060808c50866f246c10f8514814706a40518dcd1c09087e040821f06a10a6e2ad8510843f07842014005800a087a03ac075043d01ae035821e82f705ec10f4131853604c2193cf53043d0946128821e863b2f7c10f42b38566087a0ebc1d7043d05460a8821e836f06dc10f4313878a087a188c3cb043d09be137821e86170eec10f4309876a087a182c3c3043d07c614d81f083a3074410f429985360a6212cc259043d0206040821e842f085c10f430388ca087a058c0b1043d062e0c5821e86030ecc10f406180c2087a17dcbf1043d0b9e219821e85c3239c10f42df853612d216cc29b171d0b0614d8930857f2cb410f42bd967a087a15dc41d043d0ae661d821e856f0fb410f42b5957a087a156cad5043d01de03b821e85230a4410f42ab856e087a147c6c3043d0a3614d86e280f701ec10f4289851e087a13ac303043d08ae14d822a84c30afc10f425b857a087a03ec07d043d091e36b821e845f0aec10f42278582087a112c6bf043d088e368821e84131b5410f41e18446087a0eec227043d074e184821e838b0ebc10f41ad8746087a0d3c3a9043d064e538819186ce007a0c2cbc112ee04144348356809f013c6a6417f847a014c29f8509020616440fb897705e60bac3ce817f0925060e78085b682eb17141b0417381ba30c20aec6cf043d01ce0398a70827b020c52941278626224a091c28d043d031e15c821e8117022c17d40bb86563c12038ca9b15e623b43bb8235048d01a6112821e809b1b2c10f403d8e2a1c6c38b834b02262952002c06102ba06fc21f82d9000a0a340a0815b056a111c48d85150e3e148a017caf31536175c1ed8d910fe605d40c1402d86221c1200ac02d005e0054013c3670b71005600a802f005a098412d823d047200f412a878b07d601345af8027104620ac5798bd11122291c2a38d21025221cc64c8359020e13140388f2b079214b40344071893623442248660809b00b40178015009901a624d88d11c26104c330402784b62d7c4148a91105622445e88015005e00b41308239007a16842a38d05025a04a40d38bd510e632640d481070962127c26285fd0f7e106c31380270d5a01c2026c0eb0b410056017802d06ce16e41f5802d005e1e2c502823d009a00bc016865700d2154c3c58f2b0a320c5c1f1825b046a3a3c6c383370a960f5c1ac823d005e00b432b80690aa60c5c1f1825b1d1e0cdc41583d717a20f6c00a4069809a00b4017823d0696195c11a8443060a0b543c58f2a809b00bc016823d0f160fac1b383f307ee16e4026843706e22814529810f0a82019c17883db113e1ed400a404d805a00bc1f5878b07c608f41a5825b0cae08d401e8255066a0c04182871d0e4a0bf437b82df0716082418b8e8f1d162814737803384f201e2017c01f005b096c0268a6714e200044f683ef0f0a29d412a8235047a195c32f8a1d005e087c034803312ca09e44dd80c70616098405d802d000227b41f981a9024629542a0810f1632028a091c38709d61c743f6818d03220ee2016c397031600b456a40bb800227b43c28a750e7e0fbc11a86a90df61d74155833511f20dc41198af3068a2952016c18b0d9e0b040168886806700044f6839707760c2c03080bb024601d465e81450eae049c443807b058200cc0b44127872e0cc46f1816107be0f74562831d0b8633e203ac397061601f45e9807519f203c47b3407586160e5c5e9807d00c2221c22380331bce01d40b44123800227b4063839707761e1453a86a90da21bec1558cbd077a051477a8973024d02ee1cb830b0175031e1cb878514ea0fbc18585870b3e165c4b28a4900d602ee137843f07ea1bec278406b80c23b0c0f08275110d01a600089ed009a299c538878514ea1cfc1f7802f043e197c50e8a0904b6195c11e8237047208d401e89c1063e0f4c0358079137601a42c382ab0c261aac35880bb10de12a40aa87e7102a244c4858289107221043e8837f1702031c6c940bb863e) (ReplayFast.packedGroup 6 0x27041ca814905b100a638b85cd0bbe1c5438d878514ea2cfc050802b138204c41ca8029197a00b435083f3071500ae150848311f100a60988395197a0a4c0a340058002195c04f81ab13da001432d8a6714e200fc014845f14e900a621280ad008a00a405c82d314aa3df41f3814b056e00ac12b8ec5011900ae02680431e9d00a60228255011e01742128029005617646e9808907cd023e02284251742023c1658063005a022402640ad88da119a044c5dd084a2e840fa8043197a16fc13c82b6808b10945d082550f0a382453a838307ba0b4c52a8451008a069428a8209010f3aec15b403f8356001432d8a670cae027c2128a71174200044f684bb0862132465e84e5007e1e1453a873f1c120e0c1ee8ecd0a2a295429b85870ba6170201fc4251742132465e843108be29d402185d903d200fa021c5dd03ea00fe2ee84e5084a09e415b85b10a2a035c761833f0c0e2a245bd88ff05c900160d580050bc5008e7a783e0800b03fc00281ab013e195c12a802309ca00fc2a8804307620e1c1b680870022093a043c371041500fe01181ab0cae027c00089ed000a02cc53a80ff027e00fc0434023804606ac07f80b314ea001400089ed013e195c1b98a55007e02b445688af15e62aa42de873f1b921b9c38284c9197a1a242e9813f14ce282404484df0eea1ac478140ad8a82174c72882b7015a32f418581c8815b108420940898b7a02242a08210811315042e9873f128628241198ae3115a24343bc82d11b921b9c38284bb099217bc2f58177197a06cc2c5859b0d1212ca01fc1ab14aa15042e980b314ea195c04f800113da001407f813f14ce1cfc4a18a0908921acc0fc801500ce043c1ec83db06aa1f4c45688b911f23c0401f875d045a129444f859b095220e42fe843506be060c31384d305e9008e0d580b314ea195c04f800113da001407f813f14ce1cfc4a18a0908921aa4044837314aa174c2a08f51015a17747378117073a1c4418d875f021224144168022815b29d45338f5102960adc13e89c1065203341ca80ad051a129c1fd82ee815b0bf434d869d07221ca40cf80d3053d022632b809f035600044f68005016629d407f813f0532021e0af8001035627b40598a750cae027c00280ff027e021c04489c0810f03fc0d580b314ea00044f6809f06521d5c0438a55002a02b2044c0fb011216c40f88a5481f703ec15b814b14aa15442c240fb81f6306c2d5415f8bba2e1c13c82b70b6201aa09fc42505aa0ddc1f083050d523d3c11484e50bba0b742c040ff835629c2060c1df1d860302059c1ab016629c2060c0cf068e03fa059c001035607ea043c0430225001600081ab13da027c32b80b3002a021c53883ef037a29c4533803d0e2a1c6438d894314120304002827d138204fc05182b6827f0fcc1cc8ef5071a04fc0af8369052600b404a415f997a065c2df815f1bcd001653880c1007a1c6c12a80ad04120adc0e28da713820c2c0028075197908264a18a090147167c2e98541021e028c0338e5101c203641ed88ad116e2a6c3da8182815b174c05681f0831f2aa472140ad829a07142d8806b05ce0e0c056873d138103063ad803d0e36030414c814b056e07142d8806b05ce0afc1c1818b0556063a035c2b7038a250c50485dd170e01e40358005138103067a886a914ce1d6c01e87150e321c6c0fc80c1051a263c21b80fb03e3052c15b40c184fa2704354873f0d3a067c15b859f0eba030448283bd105a0e2c62483950bb9067e1cc83f318f50336354873f0eb6161c251845b0eba32f41cc88f9019a31ea043c37707c207a43548087033e1134369843714e9021e1f08377084a00f41a6871713da07c453a83cd04121b4c6528bb301ae369c04389c115ee04c42ee41f187c21aa41bb8425007a1c6438d875b04ce01a410a822907063d3c6d380670a2a27041de81f1072a31ea133c6a903d210da059c7170356027c32b865b14ce29c45bd86c71e9e29d42268717167207a438c82671d9a29dc2d882b704f202ca133c551001906ae04f855f05fe000432b825502323a3c3ed85a307ee0fcc00a82670782059416983dd040227040038fd11c161c7430381ab002d099e17f844904ce294c2a08067021e0f6460e883717a2207c459803e84cf157c2c2409f80020a2c538809f07d627aa04fc28b05e229c41a5841d05aa056439f80010cae095408c8a1b0b46172418b844307ee0fcc39c84e3057a312413381f5104e208c15b8587013e143c49d83c513810af649f8a0506960b541b183af1382001c28f83a7064e084c21582bd08090f461478326875f138c1b189c10eae1ca4211842f03ba18ca1b1c4e3036a39141e8406b84f20adc4a18a0900f2071403589c085170954145833585fe0dba145c00102320fbc20e82ff1f36195c145851f042a0e0c1d3842f080636b47c582d50bbe000408c8255066a04c44e08015075e0d8c01e43af8e5211c417185770482110c2938510866b0bfc28f83a708563b7c1a9824386d2090c1d78e9c8517107417f8f9b05aa000408c81590e7e195c354804d1e9e018c37d843f0c6610cc1fe844f024a0bfc2218a55066a08d4145412589ca28741a6811308ea15dc2a580530249113e319850b07ee0d4221fc6a90c5a08a40e785dc8453139416a8229042a04c46d68383138214542c385770eca)) (q (ReplayFast.packedGroup 6 0x299c17f8a648117057c04541b183620cda0dec17700fa00420ddc18b012905be250816e80db12f403640cb8aa2032c28e837283630b6c00841af828205aa0b9c8310faa20140b941ad85fe2e62036c6b50b3a01b4207849482430f4c41d8af30592176c0908155050e1e646c641ab8ad617720d2c5cf020a0ee202dc46908c6016c229409b81360a2408d8145072106862a18c32833f0b1c72b4195832a14c2058c141016105360a6845a80ff053403f416d82da0ada0b7c16f056d05ae0b582b6832f06ec15b407780ee0ada03dc07b056d03e607c82b681ef03dc15b418b837e0ada0c1c399056d05ee1d582b681e703cc15b40f181e20ada03ec07d056d05de2df82b6828b051415b416382c60ada0adc15b056d050e0a182b68283050415b41738a9205ca052c179014905d60d084fe82e319742844169863e0d620b3c1910639057e1ec8fac82af15641574151865e075a04fc599013d011e17f80468293084c0e941478e4e091209fc71b0a5104de2de81e2826301cc101412d8eae2a9a047c755011d046e1978150822f0644242411188061102086c60507a1042617f8f50803719dc00d40ff85fe3d3a07dc191031503b61a5853481a7168428640cd859a1d32059ca1d05fe286a056c5a7035d02a64a182ff127d028650482ff1409000e579883b0632000c558409f81ca06a40ab409d88f6043204dc1ad056d023e148856480eb07a41318e8506a101866f9875e80af0b241cf837880932a3c2ee404583f217fc14183251a82076412f82a680631c9c10f402d898a09aa008c171056d001612a8011008a299c538865b000227b420e8005005a17740188329072a023c0de875b00920c2c030875702f6051402b816080c316f47a88cbd04de01d202bc14d090a01841ca81bf04a20ad40b4805708b10126022800113da00445338a71005a023c0de873f0cae001420e865b006200542ee83951492250c50486b303f2026c52a83ef0a8e011c27b875d081a185420d88f9120a0c8c54d87b5101a164c0c183f3020a0e841b883291412095477a80a9197a132423383cb0092015c04b8269110e0bac0f2409b9286282404183ee811f0114000800514e229244f682b7011e295408883ee811f00440228a6714e2196c00089ed083a0dc41f78045000227b40088a6714e2195c002841d037a1cfc52482b701ca28242248547008e06a401f86ab0d6201e630e8f09112622343da88b11a96146c2c4403f8352151c072811b1df610343ea88af025a3a842c44031808a00044f68005149200445338a710062011c2a389c10cb600544768831106e20cc5468aa91166243401f85010c3a1e145b58a74808f165c0de403f95522a3441e83d3063e151c3a589431412039407480dd007e1f4427981bd186a340c0aa8307026e0b3410c403f8e1a17fc2fe86150f4a132c27c4031808a178a016c255008a00fa008c00100220bfc4f58027000a0044014c2ff0062291a008c01114e200044f68f9b000a195c00a80290f0a29d4023808f1492169439f82d5005a1aa47a7876311f2241454d882d11da31244e085dd065204c43fe402d808e1e1453a8a491286287403c8393074e3e2c2068549017a018c566802c80f31cfc03c408f8e7e2924184807985021772023c78514ea250c504808f0612177402682b705aa05fc1d3804700c607a410981dd1132101424e8079138205040e8408f856e1e1453a8a490112177404789c111da20c455482a107dd023e16a83290ffa059c7c5813101e205047a783a7008e22646a1408984aa00fe199836e8053005400089ed007e177404482b70732071401489c0811300fc2ee8005002a2924538800113da022407689c115120e6c47f808f14e900fe538800113da1e141d5839514ea0adc4e0803f120a023e72183ee807f005401f408d886a05d201fc83911d9004601f801114e102264768a0b01d901762dd838a8053141c4764011889200a4308866111a2214421e88d3007e00540028a49000227b44a18a090cae004452a853d021e31143c2889f112e29d43da8839151a020c1af836103620c841ed83d91cfe0272008c94314120b5412a834d06e20e941e382e30022072c53a83ef1cfe1cfc3ec85dd01423afc319403f803e00a417f800504aa16840c885dd06f600fc5294029805201160008119000a16840c880438062177201fc317002a03ac087853d1c36099470e40298002046422480051412292453882730f0a29d401483ef00861aa40268f4f0ace00fc7c58045000a2924538800102321e1453a873f0b8e23e454d80151f5e112c52a84e912862704194875706a20ecc21a802d091100fe39f85c711f22a6c2b38a09008a0b0401f40458a8e1cfc2e38903116623fc44689050fde23e42cb83ab072a0adc4e081a901ca3a5c10681571a621c3404d869509d9010e5388001023209cc32b800507de0fdc05083f30f0a29d452489431412151c05e85970e7e1d8447c890515361ed47d789c1005a0adc05481050b6900b639f85970ec2240c45988f9120a164c3f787b51536151c0d480e51d2e16346ec8d4b0312130c015c55d096d00a6538800102320fbc5388001023209cc3c28a750cae1c5c2ef871b0e7e001452480290d521aec7a785c711f22a6c0158f8b0c661034016803f9f5e2702016c3951c920d42015c0110056) (ReplayFast.packedGroup 6 0xf0c1f1815f03fa022417f8317015200cc4e0800700e2018407c80f3002e209c0a882890b0e1d5c3aa8137037e28ba030c061002101c61e1819703160aec1f480950246056c12d401185fe008400881bd03ad018617f825500420bf4148808f0dce0114529855309c6055c2898f8901bd0116088873f02be1504033810f1b92244c41687b51072066c19d8f010b89004601080c902d600442af814100f60b6c222811b0a2900fe65e8109052203bc11782e100f608c2017c20d002b00540008e8f0bca0056088815f0e7e165c0228015032216e40fe854701d61ef4412853b1df2028405480fb0d5620c4485807105a2174425684b71f65005616b8111002a03942cb815f0352040452a8943141201146728a1d005e057c022811119ca039407d81a90a8e165c39f86570cb60dc401f86ab00f1005608885970e7e057c3b08905105a23e454d8a09008a250c25f8a1d0896295412a8ff70bba00bc32b80150cb60372017c1110b2e1cfc0af8761120a23e42a389031166011401788ff111a31fc3da8af315362aa40008061170632642808711083612e401683d90b8a07bc24740618222165c39f815f0ec224144168ff70bba23e42a389031166011401788ff111a31fc5798aa904aa000401080d701d202940168dbb03d2186c27a8061062a059a07dc1110e7e057c35884171b5d037601088ed01ba045c4e040dd86e20d3401083c311da2704194835101f60b8c1f981410e3a0e32052c0dd01d204442a380450b2e1cfc000815f02f202942ff81ef064200b43e888bb18a5029606e80e902be1ac435581110a8e165c39f8e7f09b21744052402d900a20c40888021014e022c016404589de0114088407d802205ac03e807b0282051465e80ef110d031e063898681ef078407b83508223046416b40518eaa014207ec11101fa0a6a08dc71f09ca046a08fc4030b5104661f5856080c7018c12a83eb06dd01b65798a9b0e9613bc1e988ed0b5a0554315806d046a110c373803d067103be3aa811a81bf0b6c13040c996e2026c06440518e3e1d5c02840c98022145c0b5807b02821012063c36b14e9031607981d8817f026c15c87570eaa01f465e406387ea018c174406d90762bcc186817d06f21de409981350ad1018e1f7835680ab31340ca852a808b0fe4000811906d6000408c806d1492250c504806302be1234022841100a901160318a490b2e057c2a3831701de00844a18a09036a1cfc299848d066636bc78486ab0d622224449882d0b26031c0f986191a46011202ac59702be151c18b80ef0e7e02fc0f9861f0c36171c77d88f9120a23fc41887d5115e242c1918593111a01540ea87990366124c25b811e817f151c2cb873f02be14ec77c86ab0c2e20c448580bf07b2047a05fc59702be151c18b80ef0e7e105c03881f30c3e171c47c830d064616ba038c5470b2e1cfc4128ef90faa22bc48581810955018e1fc800102320dac031406d86ca1772031c20314e9015e0aa89c0804300840c9815880430084031404f86e22bcc54d83d3043a2e0403881a4808b12bc26c87e502720322010c1590002046406f82ff058a013c06281211492167c0af873f004207e45a288ff117a24143da890111f2052c52a81a90d6602a405080010232056402289c1072a015c10588bf07fe18a405980530a961f74036841502562bfc05f8940808b057c5a28905103a1acc0fc899311fe22f447c8a9b008a124407082048243167c0af873f00422d1447f88bd111a0bfc0a58a550d6613bc0d6833d06e200fa062c2ff000204642b58158809f0b140af86b305fe02a40508001023205640bd821f024206345cd8a4907da057c0fc86b311f223fc11988bd009e0ca402b8dc30c5217e4386840d018a084452a82b1007a044c17b85150eae0722062ca490a6e15047a64057883a00541058a550a82174c0f18066809f23e44828593101a2bcc41d8a9b0e7e270418f83d303ce23b45c08749018a00540278056831b057c0fc873f0d663dfc5528be71172230c45e86ed0dd20bcc2c988ff094a1d74116859b0951048617f815f043e0b141768a1d0d661cfc2e388ff117a3dfc44688f90466240c4598da914aa0e8419e854702b2000408c804718fe24144068af3153607e427b841b04aa05ec05480a1024206341148d41014e15ba114c15f0d661cfc2e388f90a8e240c4598905005e1ed40fc84f70836105c47f82ed0152028400a8615045106361948371069a151c39f87111baa2ab405280d70b9e0d44171871d0e46063416f42299536151c1ad835f061a0f6427a8c990956123c14287c8824302a405089c1063e048210fc1590002074c08c41b986e607c40dc420b89c60d341b8855106e60b04105420995e6057c2fe85ff09aa25043ce83c90b6505662ee820902b108360698a4884130c5c737815e8407000408c878506ad07ee1f68177085a0cda0faca4914aa0ac42a8829683e310042bf816a83cb06442fd8bc1106222ec55486210b8e1d742068a490b0e0fb419b41e3821e0d520adc15b0711076607c888683af100451741d386ca0f5a0e8c55f0bf6138c44d83e5117233320e4c1771979071653a82ff14e506ee0cb81ba816b0c7c1e780b4818f17742468b5e80ff01fc06341ad949228740d68dbc837f01f412d409b865e026a0b0c18b02c106360c683b882bf))) (q (q (ReplayFast.packedGroup 6 0x7b400040ed81da0002077cba1000103ae13b800081c30d2400040df85aa000206ec381000103661a18000819b0ddc00040cb874a0002064c3750001003e0078000818f0df400040c3869e000205fc301000102e61c98000816f0e1400040b19bda0002053c23b0001029610b8000813b0c0c000409783460002049c1650001023e483800081170f5400040898ffa0002040cf8b000100ee01d800080ff3e1c000407d9dbe000203dc5d9000101e6641800080eb2ebc0004071851e0002035c6330001019e107800080cb085400040618cee000202ec4290001000e001841e80a3091c000404f88560002026c42f000101163178000807f18c4000403d8c6a0002018c637000100be3038000805b013400040238cf20002010c4250001005e33f8000800f19ec000400594ea0b5c0d585dd000e005c0d38395138204640008943000a09540518a55007a008450e83431c120e92010c0010b3e06a41e9873f12860b542a5898b0ba2008424385948043014c2cf81a90fa61fa440188ad11f2008200bc007023200044a182d509de028c52a8017070607d410a832b14e2003c1c984fd0c661aa42858124802f00044a180a3007a29542cf81a90e7e001412a82d507ba2874029854b003229c4007801713820f4c2ca898b0fa61fa440188ad11f21744010cdd909f6164416787650d5e136200cc001061229c2003c00102f60fb400383bb038615ec0b58a55025e043c04989c1065205047d4401180020fb405d83a905f6221c0868f1303f60042003c00107da02ec002825505aa29c40078309002e27046d38a55007a001c2ca8a1d0fa6200c45680530a9621cc2c88019107e20f4419890b11da0ed40aa401980020f4c18f8a7106121cfc4a185db06f20a1c13f8019106624340aa821904390066000812f001e250c4768b81046a041408383530482159c20480190f35005e000800f05aa0274184832906a23e2c1608353004632f407f8242802b000416a84391116044a003c00106e6100405c40038c2200060508015041a00042ee82d7000e0fd43c080030222057c0fe82790389001e16b80010bba32b4001825d0221000616b8191000232b40c882d70ad6000c088800713823ebc5d18c26800f00840c882d70ad608f408880030352069c1948007143a152c00b87d3100614fc03a8102802f00840c88007143a0acc16b80030222057c2b5823d14e216f439f865b0bf6250c0d38a9b118a2bcc21a8adf0dda005c0f481ff03de09643cc8887098e05741448097044601fa00bc053002e202c136400785ae00840c880030222167c0af856b14e216f44a180a314aa0054158873f0cb617ec2a88007117223e43ae86a902ba0e0c15682c30a25001e22482d70042064400181110b3e057c2b5823d14e216f44a180a314aa0054158875b0cb62a6c4628435198610ec42d8007039605743cc86a903fe14e40e68804800f231454d85510652057c010819105ae15ac32d81a70006044407e83830a2612740a6857318b20ef40c240018322000453a803505ad0006010819105ae15ac08880030352250c2cf80a314aa00044e08c2711f2241454d883b15e6013c3da87ef11da176c0aa8a1d0fba13ec11b80e101990006010819112860b5c2b581110006028c52a859f03520acc0038a1d083a152c0298a71005a09640f480010fa6200c4568dd9025609b4053846a805b0b5c01085bd06520acc0c888870baa057408987570211000657982d70042064400181110b3e057c4a18a710b7a014c2a5873f0352005400b890310162304183875d04da09c435486b1047208dc0ae8887017a00b431280010e1e1f546ec8208805b04440af8415099a1e646c685b280032bcc54d80030222167c39f815f0352000400a80210c4a1c3c10480e11bb21e8c3eb8065116205e4045401795e6014c088854b0006167c39f815f0352000400a8bd111661f746ec8873059e163472880d9005a22ec554814f060e13341908940800f0444065875706e5000e16b80a108fa001c063811102be0084017800703a617741fa835701520fe400185bd078602fc0628017032e062c038809507d2042409181450711005e2de83c300fa005c112829104b601dc0b183de800727041e98033036a162c2378003038e23e41bf401780fa06f4008c4011979001e0e2802f00420f0c00a811102be1cfc018865b000e17740c8823d14e200444e083d3063e369c0b4873d033a07942e886ab0d6212bc24c8b03018613842a5891880230f0c03d8078800f057c0fe83330222008418b80a90066270401f82ff000e035c07c80f3016e005c05988270136157c2c38050800f0084088815f03fa00cc1f183c305fe001c038823d062e196c008804514a6154c39681d1033d011601082910eaa04440338045077a1b9c77e805c807f095401083c3022201ac5388177080216f401f4031805e00841e180610bba064453885bd07f600c203dc18b032e02541f683c307e202040c882b300e2048c443810902860e22018c02107da064408881bd00f227046d38a55007a06e450e80530362107401083ed010200c40c88401197a0424044807b02c6221c6d68ea504820d44082852717020edc41a82350f623c72044c2fd04b6089c3528341022501e61f681bd01020644159832900fa221c20080b119790186088802f0042) (ReplayFast.packedGroup 6 0x28244a183d3002e11bc0078048802f1d245b18e70801f036c07383d30e7e11bc020803911f224143f1883b02ea35a2006c58702ee10044138cbd03d20532005c0d7018a01240178067151236cc01f4009800601b422b8419009e002465e814d1dfe04340dd81ae801302c40a281610011001e002830f00060f0c016809d025e089c026822f00ee094c02f827a8007001c3c08002800f29c43c2800382320714001802704ba001a001ca750006001c0a58a54800729d40058003130a29244a18005000e03942a381a90b3e1cfc17c87611d2e047457f88310faa241438884dd0bae3ebc64c87ef178200ac0c4400386ca000a005c00309c604d42a8842701ea000404080eb14e1000e00280070b3e112400585dd01c6250c5048a49035237bc02483170a8e049c63b8c230e12137426d882b1512081c418801d0f6623fc085809f015a054c001809910a621543ef80b50275002e003813501ae02142ee4007801a0fac0068367038a0014006800b05a6003c00382ff0042157c049807f00b6009402c847908f605dc08f400b8b720fdc1b583f30052156401082a5026a04040498177080203e407989c100160a54203400f85fe034c49f8a05027900362b08a71001a003c0bd8a750062005c4e082a111f22a6c0028faf0ad5005e2b584490652006c03280810912050400280bd047a151c50489430106295427580d5020a005c074804b025238743ea871108e5005e002873f047a151c2cb80330eba005c444801f112500ce002823d11f2241400fca9b0f6a3c040464017800a1cfc11e85470b2e1adc00f87110642005c27c401b80c2023c00d8045197900c6019803114e100ee0198725005e03dc205403180d200b4030803b00620144202401790ae000a007c00d14ea1f642ee400d94920014010800f02f60fb409a80170a2a161c0bb8401147a32f42b58a55047a043c00689c10e8a0c7c00fcd9b06bd0036002817b07da005c194800d012d005e2738108801f0dbc00b8021001e03bc538400f804a0314043802101f61454273810c800b003c00f800f0f02003c00f800f06ce00140e2800f07d61f642dc4005801e0bfc0028a4680a301740998030808b1d5c1ca8329028a0aa2007c00f0bc500ce19680f10249006607881ae801f1204174805100e226140028a4914ea165c0228a55001e318448287b500322e5450e4019800a29242cb8c6111f22bcc06f80d900660ec41ca86e700ad003e00c817b0066003c538404594ea28244a18082801f003c0028a4901be0d3402285cb13810116194800501be003c04480650102022c24482c102821d5407f8cbd008a12740b7403381b21cfc0028a491412250c06f808314aa032c019806501761aa403580d701a1014603889850bba0c5c0028a4914ea165c1d18a7500e20014524873f05020c5c2cb83c300ea29c4002800f005a16f40f5805080eb28244a180051492165c0da89c10e7e0a046f280df01b2032c1d880c90236026c1268147125101c61b28a750bba00143ec8a4880a301ec01bc06f044d00ce1a680df01b20dc417180dc800b0b5c0198781000900ce0028033006e07140c885b90d521cfc3af8905105a31241fa4037806600140c8834b01860bfc06f8107018e045c01b839704560b8c0ed81df088603b439c84e30226029c34f87590dee15dc2be8497012238ec2974033800a030c1a5801f01be00cc028807106d601d403e80a70eae02dc00582e280eb00cc0e289c10d5201d203ec07d06d60d2c06180df0b7605441c78407025a002a03ec04d026602da03ac34b0186037c543859511f100ce061834b0322007c1f585b901be041c0638123022e07a408d82e3088e110c39c80750226029c4e082ff140a29cc49f803280eb033c1988df71382161c2f081c480db013407c8456800b282424080048047008c039400585ae001453a400989ca060c0a281f1140d0016004800500da07a4538807504f20fba03ac1e9180a2a2447f800f01be2e6c29286a90d6e01141f7804d062e07a44138587151223fc4118af30e7e037c738846f0eea27042e980a714aa044c060841880db00140368ffd151223fc721856080db00140048a7101721aa403681cf130901b606f800f00d6013407e840109ca03341878075049209ec02f80af015601b40c1814502d901d606f800f00d6013407e840109ca101400a806d9382003c39f80df022a23e441d8af30b2a1c542c7401583060b02004ca75000a0ccc004812f06dd0026002831701be033450e80091ffa038c411882b15122f4447f8e4318c22e6c03685870d52270409181210292261444380530662068400a8a548013033405f8005066601d41b7800901c209d4052809480eb0014199836f019a037c070807500fa221a04ac0e103820efc188407d81e6044407080a500fa09d406f8075078610040a1816b032e062c02f8095049609ea05fc005066602fc19a400586ba0012000c23f0001006e00d8000822b04540004149829200020a6c3450001051e0bf8000817702ec0004139875a000209bc3a9000104d61ee800082670774000412f84360002092c2fb000103fe07f800080d301a40004123836e0002090c3270001046e1098000822f15b4000411186260002086c221000104260a38000804b0094000410787c20002080c201000103f627e800081f7)) (q (ReplayFast.packedGroup 3 0x11c7df80050cba05ca008c005047a27047d783d3106220d4282883d0f62176c14e8102801f001400383ed047a19742908a5509c6014c0bd832906a207a40408bb7002a0504401880b04822a6c5e8810502560d840cc83bd003225cc0bb80970025002e003817b00060644034803b14e2004401685bd001500360e98007800e018a005c0370079002600180b2800f002400380d30086001a004c005000e0bfc00182c702621cb4271855300aa38f42884007823232ac0038003143a151453a859718521772003c48106de29242ee800704ba29d2003c02300e6177418b800714ea1cfc005800d001e27040c18008801f) (q (ReplayFast.packedGroup 2 0x2012000c00500160034004800700060b1c0c88069034e02840548a71014600b42de8a55045e089c000845d00de04fc03c803d024a1c8c71e4001800e069c0348191000604dc09c84e3000236b4443803d024a0a2428580d713821f740c387d280170024006854b01520284005800706ce29c4008800f1492) (ReplayFast.packedGroup 1 0x16b8001000e00d40e2400182320014005859f001a002400080a1015208f42a580030a7e040c0b881f7054600cc3b24003831e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h12 h27 h30 h56 h58 h60 h63 h64 h92 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z881,Z4092,Z881,Z881⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57)⟩,⟨⟨(R Z296 u69 69),Z3696,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),Z2690⟩,⟨⟨(R Z488 u76 76),Z3877,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1212,(R Z2143 u58 58),(R u128 Z2899 128)⟩,⟨⟨(R u7 Z723 7),Z3994,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1487,(R u101 Z2320 101),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,Z4114,Z906,Z906⟩,Z1749,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3726,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1088,(R u101 Z1938 101),(R u101 Z2742 101)⟩,⟨⟨(R u12 Z555 12),Z3907,(R u12 Z555 12),(R u12 Z555 12)⟩,(R u57 (R u27 Z1250 27) 57),(R Z2194 u59 59),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z765 12),(R Z4014 u60 60),(R u12 Z765 12),(R u12 Z765 12)⟩,Z1533,Z2346,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z932 27),Z4133,(R u27 Z932 27),(R u27 Z932 27)⟩,Z1799,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z392 1),Z3782,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,Z2026,Z2784⟩,⟨⟨Z631,(R Z3932 u56 56),Z631,Z631⟩,(R u92 Z1316 92),(R u12 Z2230 12),(R u57 Z3110 57)⟩,⟨⟨Z799,Z4051,Z799,Z799⟩,Z1556,Z2374,Z3382⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3652,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z980,Z4151,Z980,Z980⟩,Z1850,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u12 Z451 12),Z3823,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u71 Z1172 71),Z2086,Z2803⟩,⟨⟨Z685,Z3975,Z685,Z685⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2266,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z847 65),Z4070,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1604 u91 91) u127 127),(R Z2432 u127 127),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z4097 u60 60),Z887,Z887⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z305 7),Z3707,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u37 Z1908 37),Z2700⟩,⟨⟨(R u12 Z497 12),Z3881,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1222,Z2156,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z739 71),Z3999,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1494,Z2330,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z4118,Z910,Z910⟩,Z1754,(R Z2567 u58 58)⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,(R Z1101 u30 30),Z1957,Z2753⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z3914,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R u121 Z1268 121),Z2211,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z771 12),Z4020,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1537,Z2351,Z3330⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z947,(R Z4137 u60 60),Z947,Z947⟩,Z1818,(R Z2620 u59 59)⟩,⟨⟨Z410,Z3787,Z410,Z410⟩,(R u7 Z1139 7),Z2049,Z2791⟩,⟨⟨Z644,Z3936,Z644,Z644⟩,(R u92 Z1325 92),(R u12 Z2238 12),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z810 u76 76),Z4057,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u63 (R u27 Z1560 27) 63),Z2378,Z3388⟩⟩,⟨⟨⟨Z261,Z3658,Z261,Z261⟩,⟨(R Z991 u28 28),Z4156,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1868,Z2677⟩,⟨⟨(R u12 Z455 12),Z3833,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1182,(R u121 Z2102 121),(R u63 Z2817 63)⟩,⟨⟨Z699,Z3980,Z699,Z699⟩,(R u92 Z1435 92),(R u37 Z2278 37),Z3194⟩,⟨⟨Z864,Z4074,Z864,Z864⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2437,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z4103,Z895,Z895⟩,Z1726,Z2541⟩,⟨⟨(R u71 Z330 71),Z3713,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u37 Z1913 37),(R u37 Z2712 37)⟩,⟨⟨Z532,Z3885,Z532,Z532⟩,Z1228,(R Z2166 u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z746 71),Z4005,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1498,Z2336,(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,Z4122,Z914,Z914⟩,Z1760,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3760,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1107,(R u37 (R u7 Z1974 7) 37),Z2770⟩,⟨⟨Z602,Z3922,Z602,Z602⟩,(R u121 Z1280 121),Z2220,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u12 Z775 12),Z4026,(R u12 Z775 12),(R u12 Z775 12)⟩,Z1543,Z2362,Z3335⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3620,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z968 u91 91),Z4142,(R Z968 u91 91),(R Z968 u91 91)⟩,Z1831,Z2644⟩,⟨⟨(R u65 Z424 65),Z3793,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),Z2058,Z2795⟩,⟨⟨Z674,Z3964,Z674,Z674⟩,(R Z1339 u122 122),Z2251,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z821 1),(R Z4061 u56 56),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u27 Z1565 27),(R u63 Z2385 63),Z3401⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3665,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z996 u28 28),(R (R Z4162 u56 56) u60 60),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1883 37),Z2681⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,Z1193,Z2122,Z2833⟩,⟨⟨Z704,Z3985,Z704,Z704⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R u37 Z2296 37),Z3204⟩,⟨⟨Z869,Z4079,Z869,Z869⟩,(R u92 Z1638 92),(R Z2461 u64 64),Z3467⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨Z902,Z4108,Z902,Z902⟩,Z1730,Z2548⟩,⟨⟨(R u7 Z335 7),Z3719,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1075 u69 69),(R u101 Z1933 101),(R u101 Z2732 101)⟩,⟨⟨(R u12 Z548 12),Z3899,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u57 Z1242 57),Z2170,(R u121 Z2937 121)⟩,⟨⟨Z758,Z4010,Z758,Z758⟩,Z1529,Z2342,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z922 27),(R Z4127 u60 60),(R u27 Z922 27),(R u27 Z922 27)⟩,Z1773,Z2594⟩,⟨⟨(R u71 Z370 71),Z3775,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u101 (R u71 Z2000 71) 101),(R Z2776 u56 56)⟩,⟨⟨(R Z623 u5 5),Z3926,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2224,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z782,(R Z4030 u56 56),Z782,Z782⟩,Z1547,Z2368,Z3351⟩⟩,⟨⟨⟨Z183,Z3642,Z183,Z183⟩,⟨Z973,Z4147,Z973,Z973⟩,Z1843,Z2650⟩,⟨⟨(R u12 Z441 12),Z3816,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u71 Z1163 71),(R u57 Z2067 57),Z2799⟩,⟨⟨Z679,Z3969,Z679,Z679⟩,(R u27 Z1358 27),Z2257,(R Z3155 u127 127)⟩,⟨⟨Z833,Z4066,Z833,Z833⟩,(R u63 (R u27 Z1571 27) 63),(R u63 Z2394 63),Z3436⟩⟩,⟨⟨⟨Z288,Z3675,Z288,Z288⟩,(R u92 Z1011 92),(R u101 Z1891 101),Z2686⟩,⟨⟨Z484,Z3873,Z484,Z484⟩,(R Z1205 u56 56),(R Z2138 u58 58),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z714 7),Z3990,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1470 u30 30),(R u101 Z2311 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z877,Z4088,Z877,Z877⟩,(R u92 Z1649 92),Z2488,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4093,Z882,Z882⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121)⟩,⟨⟨(R Z298 u69 69),Z3699,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1028,Z1905,Z2692⟩,⟨⟨(R Z490 u76 76),Z3878,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1219,Z2145,(R u128 Z2900 128)⟩,⟨⟨Z728,(R Z3995 u56 56),Z728,Z728⟩,Z1489,(R u101 Z2322 101),(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,Z4115,Z907,Z907⟩,Z1750,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z342 7),Z3746,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1089,(R u101 Z1939 101),(R u101 Z2745 101)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z3908,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2195 u59 59),(R u121 Z2942 121)⟩,⟨⟨Z768,Z4015,Z768,Z768⟩,Z1534,Z2347,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z935 27),Z4134,(R u27 Z935 27),(R u27 Z935 27)⟩,Z1813,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z396 1),Z3783,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1129,Z2029,Z2786⟩,⟨⟨Z632,(R Z3933 u60 60),Z632,Z632⟩,(R u92 Z1317 92),(R u12 Z2232 12),(R u57 Z3111 57)⟩,⟨⟨Z800,Z4053,Z800,Z800⟩,(R u63 Z1557 63),Z2375,Z3384⟩⟩,⟨⟨⟨Z247,Z3653,Z247,Z247⟩,⟨Z982,Z4153,Z982,Z982⟩,Z1865,Z2674⟩,⟨⟨(R u12 Z452 12),Z3824,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z2804⟩,⟨⟨Z687,(R Z3976 u56 56),Z687,Z687⟩,(R (R u27 Z1367 27) u59 59),(R Z2274 u76 76),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z849 65),Z4071,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1606,(R Z2434 u127 127),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z891,(R Z4098 u60 60),Z891,Z891⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2529 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3708,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1047 u5 5),(R u37 Z1909 37),(R u37 Z2703 37)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z3882,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,Z1223,Z2158,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z740 71),Z4001,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1495,Z2332,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,Z4119,Z911,Z911⟩,Z1755,Z2580⟩,⟨⟨(R u71 Z361 71),Z3757,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1102 u30 30),(R u37 (R u7 Z1962 7) 37),Z2758⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z3915,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R u121 Z1270 121),Z2217,(R u121 Z3027 121)⟩,⟨⟨Z772,Z4022,Z772,Z772⟩,Z1538,Z2356,Z3331⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3617,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z950,Z4138,Z950,Z950⟩,Z1819,Z2641⟩,⟨⟨(R u65 Z415 65),Z3789,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),Z2054,Z2792⟩,⟨⟨(R Z647 u69 69),Z3960,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1326 92),(R u12 Z2241 12),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z811,Z4058,Z811,Z811⟩,(R u63 Z1562 63),Z2379,Z3390⟩⟩,⟨⟨⟨Z264,Z3660,Z264,Z264⟩,⟨(R Z992 u28 28),(R Z4158 u56 56),(R Z992 u28 28),(R Z992 u28 28)⟩,Z1869,Z2678⟩,⟨⟨(R u12 Z456 12),Z3835,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1183,(R u121 Z2106 121),(R u63 Z2821 63)⟩,⟨⟨Z701,Z3981,Z701,Z701⟩,(R u92 Z1438 92),(R u37 Z2285 37),(R u128 Z3198 128)⟩,⟨⟨Z865,(R Z4075 u56 56),Z865,Z865⟩,(R (R Z1631 u28 28) u64 64),(R Z2456 u64 64),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4105,Z897,Z897⟩,Z1727,Z2542⟩,⟨⟨(R u71 Z331 71),Z3715,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u37 Z1915 37),(R u37 Z2716 37)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z3886,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1233,(R Z2167 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z748 71),Z4007,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1499,Z2339,(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,(R Z4124 u56 56),Z916,Z916⟩,Z1761,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3762,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1108,(R u101 (R u71 Z1988 71) 101),Z2771⟩,⟨⟨Z605,Z3923,Z605,Z605⟩,Z1288,Z2221,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨(R u12 Z776 12),Z4027,(R u12 Z776 12),(R u12 Z776 12)⟩,Z1544,Z2365,Z3337⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3632,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z969 u91 91),(R Z4143 u56 56),(R Z969 u91 91),(R Z969 u91 91)⟩,Z1839,Z2645⟩,⟨⟨(R u65 Z431 65),Z3794,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1151,Z2059,Z2796⟩,⟨⟨(R Z675 u30 30),Z3965,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u27 Z1352 27),Z2252,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z823 1),(R Z4062 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u63 (R u27 Z1566 27) 63),(R u63 Z2388 63),Z3432⟩⟩,⟨⟨⟨Z284,Z3666,Z284,Z284⟩,⟨(R u92 Z1001 92),(R Z4163 u56 56),(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R u37 Z1885 37),Z2682⟩,⟨⟨Z473,Z3861,Z473,Z473⟩,Z1194,Z2124,Z2839⟩,⟨⟨Z705,Z3986,Z705,Z705⟩,Z1447,(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨Z873,Z4085,Z873,Z873⟩,(R u128 (R u92 Z1639 92) 128),(R u128 Z2464 128),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,(R Z4110 u56 56),Z903,Z903⟩,Z1732,Z2551⟩,⟨⟨(R u7 Z338 7),Z3721,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1076,(R u101 Z1934 101),(R u101 Z2734 101)⟩,⟨⟨(R u12 Z550 12),Z3900,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u57 Z1244 57),Z2177,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z759 12),Z4011,(R u12 Z759 12),(R u12 Z759 12)⟩,Z1530,Z2343,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4128,Z924,Z924⟩,Z1787,Z2601⟩,⟨⟨Z386,Z3776,Z386,Z386⟩,Z1124,Z2011,Z2780⟩,⟨⟨(R Z625 u5 5),Z3928,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2225,(R u92 Z3098 92)⟩,⟨⟨Z787,(R Z4031 u60 60),Z787,Z787⟩,Z1552,Z2370,Z3359⟩⟩,⟨⟨⟨Z186,Z3644,Z186,Z186⟩,⟨Z974,Z4148,Z974,Z974⟩,Z1844,Z2651⟩,⟨⟨(R u12 Z443 12),Z3820,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z2800⟩,⟨⟨Z680,Z3971,Z680,Z680⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2260,Z3158⟩,⟨⟨(R u65 Z840 65),Z4067,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u63 (R u27 Z1572 27) 63),(R u63 Z2401 63),Z3437⟩⟩,⟨⟨⟨Z290,Z3689,Z290,Z290⟩,Z1019,(R u101 Z1892 101),Z2687⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,(R Z1206 u56 56),(R Z2140 u58 58),(R u128 Z2887 128)⟩,⟨⟨(R u7 Z716 7),Z3991,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1471 u30 30),(R u101 Z2313 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z878,Z4089,Z878,Z878⟩,(R u128 (R u92 Z1651 92) 128),(R u57 Z2490 57),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z4095 u56 56),Z883,Z883⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z303 7),Z3701,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1030,(R u37 Z1906 37),Z2693⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,Z1220,Z2148,Z2908⟩,⟨⟨(R u71 Z733 71),(R Z3996 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1490,Z2325,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z4116,Z908,Z908⟩,Z1752,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3752,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1097 u30 30),(R u101 Z1940 101),(R u101 Z2746 101)⟩,⟨⟨(R u12 Z568 12),Z3909,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u57 Z1253 57),(R Z2196 u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z769 12),Z4018,(R u12 Z769 12),(R u12 Z769 12)⟩,Z1535,Z2348,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,Z4135,Z940,Z940⟩,Z1814,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3784,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1132 7),(R Z2034 u56 56),Z2788⟩,⟨⟨Z635,(R Z3934 u60 60),Z635,Z635⟩,Z1320,Z2234,(R u57 Z3112 57)⟩,⟨⟨(R Z807 u76 76),Z4054,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u27 Z1558 27),Z2376,Z3385⟩⟩,⟨⟨⟨Z258,Z3654,Z258,Z258⟩,⟨Z986,(R Z4154 u56 56),Z986,Z986⟩,Z1866,Z2675⟩,⟨⟨(R u12 Z453 12),Z3825,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u71 Z1175 71),(R u121 Z2096 121),Z2805⟩,⟨⟨Z689,(R Z3977 u60 60),Z689,Z689⟩,(R u92 Z1431 92),(R Z2275 u76 76),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z856 65),Z4072,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1627 u28 28) u30 30),Z2435,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z4099,Z892,Z892⟩,Z1712,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z320 71),Z3710,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u37 Z1911 37),(R u37 Z2706 37)⟩,⟨⟨(R u12 Z500 12),Z3883,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1224,Z2161,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z742 71),Z4002,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1496,Z2333,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z912,Z4120,Z912,Z912⟩,Z1756,Z2586⟩,⟨⟨(R u71 Z362 71),Z3758,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1103,(R u37 (R u7 Z1971 7) 37),Z2760⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z3920,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u121 Z1271 121),Z2218,(R u121 Z3028 121)⟩,⟨⟨Z773,Z4023,Z773,Z773⟩,Z1539,Z2359,Z3333⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3618,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z956,Z4140,Z956,Z956⟩,Z1822,Z2642⟩,⟨⟨(R u65 Z418 65),Z3791,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),Z2055,Z2793⟩,⟨⟨Z652,Z3961,Z652,Z652⟩,(R u92 Z1328 92),(R Z2244 u60 60),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z814 1),Z4059,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u63 Z1563 63),Z2381,Z3395⟩⟩,⟨⟨⟨Z267,Z3661,Z267,Z267⟩,⟨(R Z994 u28 28),(R Z4159 u60 60),(R Z994 u28 28),(R Z994 u28 28)⟩,Z1870,Z2679⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,Z1184,(R u121 Z2109 121),(R u63 Z2824 63)⟩,⟨⟨Z702,Z3983,Z702,Z702⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u37 Z2287 37),(R u128 Z3199 128)⟩,⟨⟨Z866,(R Z4076 u60 60),Z866,Z866⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2458 u64 64),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3525,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z4106,Z899,Z899⟩,Z1728,Z2544⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3716,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1067,Z1931,Z2722⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z3897,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1235,(R Z2168 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z749 71),Z4008,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1527,Z2340,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3577,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z4125 u56 56),Z917,Z917⟩,Z1763,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3763,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1109,(R u101 (R u71 Z1997 71) 101),Z2772⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,(R (R Z1309 u28 28) u30 30),Z2222,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z777 12),Z4028,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1545,Z2366,Z3339⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z970,(R Z4144 u60 60),Z970,Z970⟩,Z1840,Z2646⟩,⟨⟨Z436,Z3795,Z436,Z436⟩,(R u71 Z1158 71),Z2061,Z2797⟩,⟨⟨(R Z676 u30 30),Z3966,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u27 Z1353 27),Z2254,(R u121 Z3149 121)⟩,⟨⟨(R u1 Z827 1),Z4063,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u63 Z1568 63),Z2389,Z3433⟩⟩,⟨⟨⟨Z285,Z3668,Z285,Z285⟩,⟨(R u92 Z1007 92),(R Z4165 u60 60),(R u92 Z1007 92),(R u92 Z1007 92)⟩,(R u37 (R Z1888 u5 5) 37),Z2684⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,Z1196,Z2126,(R Z2853 u127 127)⟩,⟨⟨(R u7 Z710 7),Z3987,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1468 u30 30),(R u101 Z2307 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z875,Z4086,Z875,Z875⟩,(R u128 Z1642 128),(R u128 Z2475 128),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,(R Z4111 u60 60),Z904,Z904⟩,Z1734,Z2553⟩,⟨⟨(R u7 Z339 7),Z3722,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1077,(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨⟨(R u12 Z551 12),Z3902,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u57 Z1245 57),(R Z2191 u59 59),(R u121 Z2939 121)⟩,⟨⟨Z761,Z4012,Z761,Z761⟩,Z1531,Z2344,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z926 27),Z4129,(R u27 Z926 27),(R u27 Z926 27)⟩,Z1788,Z2607⟩,⟨⟨Z387,Z3778,Z387,Z387⟩,Z1126,Z2022,Z2781⟩,⟨⟨Z626,Z3929,Z626,Z626⟩,(R (R Z1313 u30 30) u58 58),(R u12 Z2227 12),Z3105⟩,⟨⟨Z788,Z4032,Z788,Z788⟩,Z1553,Z2372,Z3372⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3645,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z976,(R Z4149 u56 56),Z976,Z976⟩,Z1846,Z2657⟩,⟨⟨(R u12 Z444 12),Z3821,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z2801⟩,⟨⟨Z682,Z3972,Z682,Z682⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z843 65),Z4068,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1581,Z2404,Z3439⟩⟩,⟨⟨⟨Z293,Z3690,Z293,Z293⟩,Z1023,(R u101 Z1898 101),Z2688⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,Z1209,(R Z2141 u58 58),(R u128 Z2893 128)⟩,⟨⟨(R u7 Z720 7),Z3992,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1472 u30 30),(R u101 Z2316 101),(R u128 Z3301 128)⟩,⟨⟨Z879,Z4090,Z879,Z879⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z4096 u56 56),Z884,Z884⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z304 7),Z3703,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1032,(R u37 Z1907 37),Z2696⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z3880,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,Z1221,Z2152,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z736 71),Z3997,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1493,Z2329,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z61,Z3566,Z61,Z61⟩,⟨Z909,Z4117,Z909,Z909⟩,Z1753,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z344 7),Z3754,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1098 u30 30),(R u101 Z1941 101),Z2748⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z3910,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u57 Z1254 57),Z2205,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z770 12),Z4019,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1536,Z2349,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z944,(R Z4136 u56 56),Z944,Z944⟩,Z1817,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z402 1),Z3786,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1135 7),(R Z2035 u56 56),Z2790⟩,⟨⟨Z637,Z3935,Z637,Z637⟩,Z1322,(R u12 Z2236 12),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z809 u76 76),Z4056,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u27 Z1559 27),Z2377,Z3386⟩⟩,⟨⟨⟨Z259,Z3656,Z259,Z259⟩,⟨Z989,(R Z4155 u60 60),Z989,Z989⟩,Z1867,Z2676⟩,⟨⟨(R u12 Z454 12),Z3830,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1177,(R u121 Z2100 121),Z2806⟩,⟨⟨Z697,Z3978,Z697,Z697⟩,(R u92 Z1433 92),Z2276,(R u128 Z3188 128)⟩,⟨⟨Z859,Z4073,Z859,Z859⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2436,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4100,Z894,Z894⟩,Z1724,Z2537⟩,⟨⟨(R u71 Z321 71),Z3712,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u37 Z1912 37),(R u37 Z2710 37)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z3884,(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,Z1226,(R Z2164 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z745 71),Z4004,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1497,Z2335,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z913,Z4121,Z913,Z913⟩,Z1758,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3759,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1105,(R u37 (R u7 Z1973 7) 37),Z2762⟩,⟨⟨Z599,Z3921,Z599,Z599⟩,(R u121 Z1279 121),Z2219,(R u121 Z3039 121)⟩,⟨⟨Z774,Z4025,Z774,Z774⟩,Z1540,Z2361,Z3334⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3619,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z964 u91 91),Z4141,(R Z964 u91 91),(R Z964 u91 91)⟩,Z1830,Z2643⟩,⟨⟨(R u65 Z421 65),Z3792,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1148 7),Z2056,Z2794⟩,⟨⟨(R Z673 u30 30),Z3962,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1331,Z2250,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z817 1),Z4060,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u27 Z1564 27),Z2382,Z3397⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3663,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z995 u28 28),Z4160,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1876 37),Z2680⟩,⟨⟨Z460,Z3841,Z460,Z460⟩,Z1187,Z2117,(R Z2829 u56 56)⟩,⟨⟨Z703,Z3984,Z703,Z703⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u37 Z2291 37),(R u128 Z3200 128)⟩,⟨⟨Z868,Z4077,Z868,Z868⟩,(R u92 Z1637 92),(R Z2460 u64 64),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3527,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z901,Z4107,Z901,Z901⟩,Z1729,Z2547⟩,⟨⟨Z334,Z3718,Z334,Z334⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨(R u12 Z547 12),Z3898,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2169 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z751 71),Z4009,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1528,Z2341,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z919 27),(R Z4126 u60 60),(R u27 Z919 27),(R u27 Z919 27)⟩,Z1765,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z369 71),Z3764,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1121,(R u101 (R u71 Z1999 71) 101),Z2773⟩,⟨⟨(R Z621 u5 5),Z3925,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2223,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z778,Z4029,Z778,Z778⟩,Z1546,Z2367,Z3341⟩⟩,⟨⟨⟨Z180,Z3641,Z180,Z180⟩,⟨Z971,Z4145,Z971,Z971⟩,Z1842,Z2647⟩,⟨⟨Z440,Z3801,Z440,Z440⟩,(R u71 Z1161 71),Z2064,Z2798⟩,⟨⟨(R Z678 u30 30),Z3968,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u27 Z1355 27),Z2255,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z830 1),Z4065,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u63 Z1569 63),(R u63 Z2392 63),Z3434⟩⟩,⟨⟨⟨Z287,Z3670,Z287,Z287⟩,(R u92 Z1010 92),(R u101 Z1890 101),Z2685⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,Z1199,Z2135,(R Z2856 u127 127)⟩,⟨⟨(R u7 Z713 7),Z3988,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1469 u30 30),(R u101 Z2310 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z876,Z4087,Z876,Z876⟩,(R u128 (R u92 Z1645 92) 128),Z2483,Z3481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z905,Z4112,Z905,Z905⟩,Z1735,Z2560⟩,⟨⟨(R u7 Z340 7),Z3724,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,(R u101 Z1937 101),(R u101 Z2740 101)⟩,⟨⟨(R u12 Z553 12),Z3903,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2193 u59 59),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z764 12),(R Z4013 u56 56),(R u12 Z764 12),(R u12 Z764 12)⟩,Z1532,Z2345,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z928 27),Z4132,(R u27 Z928 27),(R u27 Z928 27)⟩,Z1791,Z2613⟩,⟨⟨(R u1 Z389 1),Z3780,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,Z2024,Z2783⟩,⟨⟨Z628,(R Z3931 u56 56),Z628,Z628⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2228,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z798,Z4050,Z798,Z798⟩,(R u27 Z1554 27),Z2373,Z3373⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3651,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z977,(R Z4150 u60 60),Z977,Z977⟩,Z1848,Z2663⟩,⟨⟨Z450,Z3822,Z450,Z450⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z2802⟩,⟨⟨Z683,Z3973,Z683,Z683⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2263,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z845 65),Z4069,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1582,Z2409,Z3441⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3691,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,(R u101 Z1901 101),Z2689⟩,⟨⟨(R Z487 u76 76),Z3876,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1210,(R Z2142 u58 58),(R u128 Z2896 128)⟩,⟨⟨(R u7 Z722 7),Z3993,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1473,(R u101 Z2317 101),(R u128 Z3302 128)⟩,⟨⟨Z880,Z4091,Z880,Z880⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
