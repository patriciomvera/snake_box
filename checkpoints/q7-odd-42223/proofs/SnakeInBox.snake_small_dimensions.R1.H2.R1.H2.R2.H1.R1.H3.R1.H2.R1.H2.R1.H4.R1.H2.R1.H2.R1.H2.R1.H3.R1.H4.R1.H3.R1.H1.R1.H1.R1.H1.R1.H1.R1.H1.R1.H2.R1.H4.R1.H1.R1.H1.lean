import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98967589650476) (lf 155653) (lf 155653)) (lf 3422855203) (lf 114912455614661) (lf 1639370194860736556)) (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 1728595) (lf 1859763)) (node (lf 117108525670547) (lf 417811) (lf 8255168603) (lf 3293443)) (node (lf 87971467575444) (lf 140200686117051) (lf 15772442787) (lf 3277149))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 1486246157188972620) (lf 139104127393965)) (node (node (lf 5436219409) (lf 123159530176596) (lf 5436219409) (lf 5436219409)) (lf 486415151055323148) (lf 51132995510293) (lf 16980598971)) (node (lf 2080579607) (lf 12148056213) (lf 53332690034775) (lf 3195157)) (node (lf 12819112095) (lf 17248559265) (lf 1892455) (lf 10201653272))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 12148056197) (lf 7315497029) (lf 140203773452463)) (node (node (lf 5570224147) (lf 16913317990) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 51682885648454) (lf 69826438225983)) (node (lf 17593863946260) (lf 549473243359494186) (lf 122610245099679) (lf 3211559)) (node (lf 35736342732825) (lf 11953940561512800755716) (lf 9076870067985174806694) (lf 17046757502))) (node (node (node (lf 86321394720901) (lf 16913006656) (lf 86321394720901) (lf 86321394720901)) (lf 1368201) (lf 1827023) (lf 1153051262549885104)) (node (lf 15944596496389) (lf 1450159) (lf 123709622509721) (lf 141304359002305)) (node (lf 120409073885339) (lf 35738356244511) (lf 1013431976446263456) (lf 3260743)) (node (lf 88521223381137) (lf 1468220762757857351) (lf 1925227) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 119310502125705) (lf 139104127639781)) (node (node (lf 1695903) (lf 14362992726) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 6107619411) (lf 17114783959)) (node (lf 117108525703317) (lf 12148170915) (lf 14967070875) (lf 3211529)) (node (lf 2214846487) (lf 140200551866527) (lf 486445941139456068) (lf 3318163))) (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 1925325) (lf 69826438324271)) (node (node (lf 11879456909) (lf 139652204838996) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907620) (lf 50583239688212) (lf 16846250171)) (node (lf 5838659603) (lf 4228177943) (lf 69825498701855) (lf 3227927)) (node (lf 14966579355) (lf 1728707) (lf 61029808365639) (lf 12483354682))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436549) (lf 15906513101) (lf 17248936169)) (node (lf 10403094675) (lf 12819226795) (lf 122610110881991) (lf 69826371108926)) (node (lf 10268893321) (lf 4501284809600976371738) (lf 9371954918370892693662) (lf 3195179)) (node (lf 53330676293661) (lf 125908377215173) (lf 7047274569) (lf 102264782405656))) (node (node (node (lf 112710479093893) (lf 14228676692) (lf 112710479093893) (lf 112710479093893)) (lf 1908901) (lf 53331750395921) (lf 811091)) (node (lf 46730922074117) (lf 11879686289) (lf 119311307448473) (lf 17249050849)) (node (lf 837756402579759250) (lf 8523358271) (lf 1153045214162190496) (lf 3244363)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 8255299691) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (lf 12013854883) (lf 8560226109437932765320) (lf 15906676941)) (node (node (lf 2214731789) (lf 15302516836) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 14430150867) (lf 8523833451)) (node (lf 117108525670533) (lf 837768498751226002) (lf 51133398294557) (lf 3195149)) (node (lf 4228112411) (lf 35738356162593) (lf 486445941139210276) (lf 3211631))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 12148056227) (lf 1925315) (lf 16040943847)) (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (lf 1062946280693858444) (lf 118761551708308) (lf 140754468946156)) (node (lf 118208171548823) (lf 4161060886) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 8191210140627843104918) (lf 55530505183301) (lf 495453140528414758) (lf 1105999))) (node (node (node (lf 10268778629) (lf 109964048269376) (lf 10268778629) (lf 10268778629)) (lf 6912598055) (lf 15906480269) (lf 17248919729)) (node (lf 7748434236364146507923) (lf 16040583343) (lf 9076798002144061571222) (lf 9445881521099734106334)) (node (lf 32437539397651) (lf 1126004372998078634) (lf 53332622934096) (lf 3260721)) (node (lf 53330676293649) (lf 117111747289221) (lf 15638257893) (lf 10201194520))) (node (node (node (lf 253969) (lf 15436636262) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 14027432137) (lf 2056439)) (node (lf 46732801187861) (lf 12953460881) (lf 1008925627905540248) (lf 1157564759124213952)) (node (lf 18143888236565) (lf 4228341791) (lf 6778806307) (lf 3178833)) (node (lf 123708011454609) (lf 44535120453701) (lf 15906726059) (lf 13892812828)))) (node (node (node (node (lf 1597603) (lf 16912842796) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 647245) (lf 15906480301)) (node (node (lf 3288473609) (lf 2064591) (lf 3288473609) (lf 3288473609)) (lf 26941055082509) (lf 14430134419) (lf 8255135803)) (node (lf 7822230218758660702340) (lf 3557179412) (lf 51132995575837) (lf 3260687)) (node (lf 6375858207) (lf 35738289045536) (lf 1062977070778040484) (lf 3342703))) (node (node (node (lf 13221798021) (lf 13087752250) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 5436448837) (lf 16040911023)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 1761367) (lf 2089087)) (node (lf 18143619768341) (lf 1581209) (lf 140202833862875) (lf 3178789)) (node (lf 35736342749209) (lf 55531042086981) (lf 9076870068535266394278) (lf 15033491552))) (node (node (node (lf 13490135177) (lf 117660629778496) (lf 13490135177) (lf 13490135177)) (lf 15503581351) (lf 778319) (lf 1153052362330144944)) (node (lf 46730922074131) (lf 35737416605713) (lf 123709622509781) (lf 9445881518900173848766)) (node (lf 10404369013426501148690) (lf 9224227823600260169882) (lf 53332488618016) (lf 3178821)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 15638241481) (lf 123155503644696))) (node (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (lf 96218878664867) (lf 123709085524113) (lf 2056419)) (node (lf 83418980840616371454885892) (lf 3557187619) (lf 6241869907) (lf 3227907)) (node (lf 414348759850500108) (lf 8523341871) (lf 15772459235) (lf 3277139)) (node (lf 8265006124671624741008) (lf 468418346611163204) (lf 9224444023324234498218) (lf 125354795368476))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 2886000675) (lf 119310502125765) (lf 15906726117)) (node (node (lf 1302663) (lf 14227767375) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 5839167571) (lf 1728691)) (node (lf 117110136283283) (lf 3959840803) (lf 6376087579) (lf 3326211)) (node (lf 87971467575436) (lf 140200686117039) (lf 8634112179769926238370) (lf 3211615))) (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 1695949) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 125358553464916) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 486415151055273996) (lf 50583239802948) (lf 17114816747)) (node (lf 47830836387863) (lf 99517749035156) (lf 69825498701915) (lf 3227925)) (node (lf 14966595743) (lf 1153027620231053472) (lf 61029942616135) (lf 10470088732))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 15369412773) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 5570256915) (lf 139653412798566) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 51682885648406) (lf 69827176546398)) (node (lf 13745371906056) (lf 549473243359494170) (lf 140202699579551) (lf 3227943)) (node (lf 53328528777241) (lf 117111747322053) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 1908903) (lf 1958095) (lf 1007715)) (node (lf 29139004497941) (lf 11879686289) (lf 119311441666201) (lf 17249067233)) (node (lf 102815008776339) (lf 69823350956091) (lf 1153045214564909216) (lf 3342663)) (node (lf 106113677893785) (lf 1468229558850879559) (lf 7449976939) (lf 94568469331996)))) (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 128107668906181) (lf 130307900350637)) (node (node (lf 1695919) (lf 15033172047) (lf 1695919) (lf 1695919)) (lf 837765199746654370) (lf 5839151123) (lf 16577781975)) (node (lf 117108257235077) (lf 12148170899) (lf 1126021967331868826) (lf 3227913)) (node (lf 4228128799) (lf 864796144299262110) (lf 486445941139456036) (lf 3342687))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 10773132750418740527108) (lf 1794255) (lf 69826438291503)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 8707655931444491223180) (lf 119311307530437) (lf 16846119099)) (node (lf 5838725143) (lf 4161159206) (lf 69825364451415) (lf 3277079)) (node (lf 12819095703) (lf 1859779) (lf 61029808365607) (lf 12886007872))) (node (node (node (lf 1188963496839159812) (lf 16912957498) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1368103) (lf 14027432077) (lf 17248936145)) (node (lf 12013707411) (lf 16040452267) (lf 135804653084887) (lf 141304358985967)) (node (lf 14563942553) (lf 105015911211163) (lf 9371950412022486253726) (lf 3309867)) (node (lf 35736342700049) (lf 117111478853765) (lf 7047258185) (lf 105563317338136))) (node (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881714614408) (lf 53331750363153) (lf 811059)) (node (lf 46732801155093) (lf 12953460881) (lf 123709622395033) (lf 17249050817)) (node (lf 981871590655615122) (lf 69823350956079) (lf 1859683) (lf 3260747)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 7449960491) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 15235080355) (lf 8560262138234951729288) (lf 15906676909)) (node (node (lf 3288473613) (lf 15435874383) (lf 3288473613) (lf 3288473613)) (lf 1417261) (lf 14698586323) (lf 8523833435)) (node (lf 117110136348821) (lf 1482805) (lf 53332555767885) (lf 3162383)) (node (lf 6375596059) (lf 35738289045536) (lf 130307497681093) (lf 3244399))) (node (node (node (lf 13221601413) (lf 16912908340) (lf 13221601413) (lf 13221601413)) (lf 15369281699) (lf 1925339) (lf 17114718443)) (node (node (lf 14027202705) (lf 125359358771296) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 972894631594852500) (lf 17181942010)) (node (lf 711652314142883974) (lf 1581237) (lf 105785658228184424664121374) (lf 3277083)) (node (lf 1318945) (lf 55531042054213) (lf 468430992672604198) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 12885549120) (lf 110511187370117) (lf 110511187370117)) (lf 1324114368627269666) (lf 1062963875027648652) (lf 17248886993)) (node (lf 1220629) (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 9445881521099734106302)) (node (lf 50031738724379) (lf 1126004372998078618) (lf 436900847076114464) (lf 3309873)) (node (lf 87045020344130017658339344) (lf 125907840311429) (lf 15638257865) (lf 13892780056))) (node (node (node (lf 647185) (lf 2064579) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 114912724066449) (lf 2023651)) (node (lf 46732801122309) (lf 1466419) (lf 1008925627771322520) (lf 3162371)) (node (lf 51129505521685) (lf 8523341883) (lf 7181492323) (lf 3211601)) (node (lf 7084274890716363292816) (lf 57729796874309) (lf 16040943843) (lf 116558702215196)))) (node (node (node (node (lf 873787397950718084) (lf 139649520484396) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 745551) (lf 139104127590605)) (node (node (lf 5435957257) (lf 17046683727) (lf 5435957257) (lf 5435957257)) (lf 59926672416805) (lf 14698569875) (lf 17114833147)) (node (lf 1237015) (lf 29140413874196) (lf 12839366271999406604316) (lf 3293455)) (node (lf 3468267126628559306774) (lf 35738289045536) (lf 1044961022799544484) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 109963645616186) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148121765) (lf 6241787981) (lf 17114718383)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 52232641470535) (lf 69827243663455)) (node (lf 13745439023113) (lf 12886376600) (lf 140202833862871) (lf 3227941)) (node (lf 53328528793625) (lf 46734412128261) (lf 8781695141208057757862) (lf 15301927012))) (node (node (node (lf 7379382255801213173892) (lf 123158187999296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1035923583015338118) (lf 909391) (lf 1071986469257216176)) (node (lf 29139004465171) (lf 1369121227842879504) (lf 119311441764553) (lf 9408965512754617893054)) (node (lf 102815008792731) (lf 1564735) (lf 123710025179345) (lf 3227973)) (node (lf 123705863954589) (lf 8412670172895966150788) (lf 1908965) (lf 125354526933016))) (node (node (node (lf 1216014783430770704) (lf 125357748158536) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 102816082665643) (lf 14027399313) (lf 2056403)) (node (lf 86321931657363) (lf 3557187603) (lf 8255152219) (lf 3252619)) (node (lf 414348759850450956) (lf 8523341855) (lf 15369789603) (lf 3342675)) (node (lf 1335331) (lf 468414498119122952) (lf 1941613) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (lf 6644097059) (lf 119311039013063) (lf 16980484331)) (node (node (lf 1433735) (lf 14228774996) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 6107603027) (lf 1126035161941164210)) (node (lf 86321931657349) (lf 3959840787) (lf 14967070931) (lf 3350935)) (node (lf 86321998758028) (lf 140200686117023) (lf 1876069) (lf 3244383))) (node (node (node (lf 2483134469) (lf 12080242740) (lf 2483134469) (lf 2483134469)) (lf 55528894341157) (lf 1679555) (lf 69826438324327)) (node (node (lf 9731940489) (lf 126458065109076) (lf 9731940489) (lf 9731940489)) (lf 130303739076749) (lf 50583239802900) (lf 17114816731)) (node (lf 5838675991) (lf 4228276247) (lf 69825498701911) (lf 3277077)) (node (lf 10671579287) (lf 1614019) (lf 61029942616103) (lf 11543830572))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 15369281669) (lf 3984911095072614285324) (lf 17248936173)) (node (node (lf 3025491222364862709779) (lf 17047715966) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 47834259308566) (lf 69827176546366)) (node (lf 17593863946248) (lf 549473243359428634) (lf 8265145767599913156766) (lf 3309863)) (node (lf 35736342732817) (lf 125907840344261) (lf 7047274597) (lf 94568200896536))) (node (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 1450149) (lf 1712209) (lf 1007699)) (node (lf 46731190542357) (lf 1450157) (lf 123709622493385) (lf 17249067201)) (node (lf 120409073901723) (lf 4362592303) (lf 1153045214564843680) (lf 3162443)) (node (lf 123705863938201) (lf 1468229559387799623) (lf 7315742763) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 927837191354318982) (lf 15034081376) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 6107586579) (lf 139654554501334)) (node (lf 117110136316053) (lf 12550824099) (lf 53332555817045) (lf 3326217)) (node (lf 6375612447) (lf 1144019871287591070) (lf 468429893160960036) (lf 3309933))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (lf 10773348923200854310916) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 14026940553) (lf 126458199326806) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907596) (lf 119311307415701) (lf 141304224768237)) (node (lf 10256777031044749778962) (lf 4161159190) (lf 52232909938719) (lf 3326231)) (node (lf 14966579351) (lf 1613893) (lf 61029808136231) (lf 1597575))) (node (node (node (lf 1188989885118226436) (lf 139650460008506) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 3154436131) (lf 15906480325) (lf 17248919785)) (node (lf 10403111059) (lf 12819226791) (lf 9076798002144061571270) (lf 141304358887647)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 1843297) (lf 3178801)) (node (lf 53328528744465) (lf 125907571875973) (lf 15638257893) (lf 13087473688))) (node (node (node (lf 918820095555379332) (lf 15033983072) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 12396576851988690042896) (lf 679987)) (node (lf 29139004465157) (lf 1581233) (lf 1008925627905638600) (lf 141304224555201)) (node (lf 981886983952621714) (lf 69823350956063) (lf 6913040483) (lf 3293515)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 4501501009324950700074) (lf 109961632350236)))) (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (lf 12013887651) (lf 8560262142083443769480) (lf 16980484301)) (node (node (lf 5435957261) (lf 15436734566) (lf 5435957261) (lf 5435957261)) (lf 26941055131685) (lf 14295916691) (lf 8523833403)) (node (lf 117110136283269) (lf 29140480991253) (lf 53332555767837) (lf 3211535)) (node (lf 4228112407) (lf 4362584112) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 1053962173398220994) (lf 16040943791)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 117112082825364) (lf 16980590828)) (node (lf 963857191877664902) (lf 12953493657) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 18144022470681) (lf 46734143692805) (lf 495452590436827174) (lf 14228185172))) (node (node (node (lf 13490004101) (lf 13893107776) (lf 13490004101) (lf 13490004101)) (lf 11745419427) (lf 663631) (lf 17248886961)) (node (lf 15944596496403) (lf 1450033) (lf 9076798002144061472918) (lf 9445881521099733975230)) (node (lf 10404368998033204142098) (lf 1126004372998013082) (lf 53332622934048) (lf 3326257)) (node (lf 87046200935750735069642768) (lf 125908377182341) (lf 1908967) (lf 116558433779736))) (node (node (node (lf 385055) (lf 17047249022) (lf 385055) (lf 385055)) (lf 10994736874783114616866) (lf 15101206733) (lf 2023635)) (node (lf 83417800140907063963435012) (lf 434227) (lf 1794139) (lf 3187075)) (node (lf 144131132739452940) (lf 69823216705583) (lf 6913024035) (lf 3342673)) (node (lf 8264866511433774596240) (lf 44535120437257) (lf 16040943787) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 102266661453876) (lf 1089541) (lf 1089541)) (lf 29140078338083) (lf 876623) (lf 139104127590573)) (node (node (lf 3288604689) (lf 17047347326) (lf 3288604689) (lf 3288604689)) (lf 216197523944275980) (lf 1744981) (lf 16980599019)) (node (lf 1677910035) (lf 3557064724) (lf 12839352759550854397980) (lf 3326223)) (node (lf 10805829787) (lf 4362469408) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 11611185285) (lf 7315529805) (lf 140203773485287)) (node (node (lf 5570207763) (lf 16913301604) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 52232641470487) (lf 69827243663423)) (node (lf 18143619751945) (lf 1531963) (lf 140202833862815) (lf 3309861)) (node (lf 53330676293663) (lf 55531042021381) (lf 9076843046387410583718) (lf 15436144742))) (node (node (node (lf 42334217805837) (lf 125357211287616) (lf 42334217805837) (lf 42334217805837)) (lf 1368229) (lf 1712335) (lf 1153052362329948336)) (node (lf 46731190509587) (lf 11879702701) (lf 119311441764505) (lf 17249067261)) (node (lf 102814874558611) (lf 4362592315) (lf 141302345441441) (lf 3211591)) (node (lf 123705863954585) (lf 1630279) (lf 15638241481) (lf 126454038577176))) (node (node (node (lf 1187975) (lf 126457259802696) (lf 1187975) (lf 1187975)) (lf 129204361732267) (lf 15101206673) (lf 2056371)) (node (lf 117108257235091) (lf 483379) (lf 6241869851) (lf 3260675)) (node (lf 88521223348365) (lf 106115691405487) (lf 15772475619) (lf 3178845)) (node (lf 2617548835) (lf 468418346611163144) (lf 59930565189677) (lf 16912711708))))) (node (node (node (node (node (lf 141839281831940) (lf 13087637548) (lf 141839281831940) (lf 141839281831940)) (lf 3422904355) (lf 128107668906183) (lf 15906726061)) (node (node (lf 1433759) (lf 14362001487) (lf 1433759) (lf 1433759)) (lf 129205167055019) (lf 5704933395) (lf 17114783975)) (node (lf 99516339658901) (lf 12550840499) (lf 16846151899) (lf 3178761)) (node (lf 87971467526284) (lf 140200551866543) (lf 55531981545509) (lf 3277151))) (node (node (node (lf 2483200005) (lf 13893009460) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 1794253) (lf 61030076833839)) (node (node (lf 10805715085) (lf 16913170516) (lf 10805715085) (lf 10805715085)) (lf 792728653582860428) (lf 46734747664404) (lf 17114816699)) (node (lf 2080563219) (lf 3422871575) (lf 53332690001951) (lf 3211543)) (node (lf 12819095707) (lf 1630403) (lf 57731273252903) (lf 12080701492))) (node (node (node (lf 40133852209157) (lf 125356808634426) (lf 40133852209157) (lf 40133852209157)) (lf 99517413499013) (lf 14027432133) (lf 16040960209)) (node (lf 10134659219) (lf 11745452199) (lf 51682885550102) (lf 69827176415294)) (node (lf 17593863929864) (lf 549471593488007194) (lf 9371954918371161129118) (lf 3326247)) (node (lf 53328528777233) (lf 112713432342661) (lf 57731273498697) (lf 98966247473176))) (node (node (node (lf 95118293049477) (lf 1597519) (lf 95118293049477) (lf 95118293049477)) (lf 1351817) (lf 53331750395977) (lf 1007667)) (node (lf 29138736029701) (lf 12953460909) (lf 123709622493337) (lf 141304358772929)) (node (lf 120409073868947) (lf 4362592287) (lf 9445746397715736690848) (lf 3195211)) (node (lf 106113677893777) (lf 127008023060679) (lf 7449960547) (lf 102265050841116)))) (node (node (node (node (lf 1597573) (lf 116559775957036) (lf 1597573) (lf 1597573)) (lf 11476983971) (lf 7969930299079227113608) (lf 16980484325)) (node (node (lf 1187857) (lf 15301640271) (lf 1187857) (lf 1187857)) (lf 1053944579064430763) (lf 12470404365078758055954) (lf 2056315)) (node (lf 99516339626117) (lf 12550824083) (lf 53332555816989) (lf 3178765)) (node (lf 2080595991) (lf 1581121) (lf 486444291670442020) (lf 3162479))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 11611185315) (lf 1794243) (lf 13503584176538449985582)) (node (node (lf 11879587985) (lf 16913186902) (lf 11879587985) (lf 11879587985)) (lf 1062944631225090188) (lf 118761551708356) (lf 140754468946156)) (node (lf 118207768879251) (lf 3355754518) (lf 69825364418591) (lf 3195163)) (node (lf 14966841503) (lf 46734412161093) (lf 495453140528414790) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (lf 6912532515) (lf 13758931085) (lf 17248919761)) (node (lf 12013756563) (lf 16040452263) (lf 8191327264458147414166) (lf 140203773386943)) (node (lf 1269787) (lf 855786745484361882) (lf 53332690051105) (lf 3244337)) (node (lf 53330676293657) (lf 125908377247941) (lf 128108608659657) (lf 109961363914776))) (node (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827026571307) (lf 12396644407632502292496) (lf 67076786634802)) (node (lf 46731190509573) (lf 1450129) (lf 1008925627905638552) (lf 17248821441)) (node (lf 1286173) (lf 4228341807) (lf 7181475939) (lf 3342667)) (node (lf 123708011454617) (lf 1646665) (lf 16040960235) (lf 10469629980)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (lf 15235113123) (lf 8560262142083443753096) (lf 16980484269)) (node (node (lf 2214731785) (lf 2064463) (lf 2214731785) (lf 2214731785)) (lf 59926672416811) (lf 14698602707) (lf 8255266875)) (node (lf 6641530511650192507012) (lf 3557179428) (lf 53332555702301) (lf 3244303)) (node (lf 6375596055) (lf 4362584096) (lf 1062977070778040516) (lf 3309935))) (node (node (node (lf 13221666949) (lf 105565599039546) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 1679437) (lf 17114718439)) (node (node (lf 1204243) (lf 16913268832) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 118761551593620) (lf 17181941996)) (node (lf 1253401) (lf 1482905) (lf 123710025195735) (lf 3277089)) (node (lf 35736342749213) (lf 55530236715013) (lf 9076870068535266394310) (lf 14362402902))) (node (node (node (lf 13490069641) (lf 116561118134336) (lf 13490069641) (lf 13490069641)) (lf 15503515811) (lf 647239) (lf 1153052362330144976)) (node (lf 29138736029715) (lf 35737416622125) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 10404369013426501156891) (lf 1126002723126591642) (lf 53332622835744) (lf 3350935)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 15638257865) (lf 117657945423896))) (node (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 10994736881380318601250) (lf 15101206729) (lf 2023603)) (node (lf 83418980732527781374738436) (lf 3959857203) (lf 6376104027) (lf 3195139)) (node (lf 414348759850500116) (lf 69823216705567) (lf 15504023779) (lf 3227987)) (node (lf 8265006124671624773776) (lf 57729796874249) (lf 15772442795) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 876635) (lf 130307497500845)) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (lf 486415151055323172) (lf 46734814781461) (lf 16980599003)) (node (lf 47830433718291) (lf 12148170901) (lf 1826911) (lf 3178773)) (node (lf 10805829783) (lf 12953575601) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 15369347237) (lf 6241755205) (lf 140203773485231)) (node (node (lf 1812127763) (lf 139653278580836) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 47834326425623) (lf 69827243532351)) (node (lf 144128933447761928) (lf 279255615845777434) (lf 140202699612375) (lf 3326245)) (node (lf 18143888220177) (lf 11953868503918762827780) (lf 9076870068535266164902) (lf 2064519))) (node (node (node (lf 9887797112474236461060) (lf 126456722931776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450151) (lf 1695943) (lf 1153052362061512880)) (node (lf 46732801122323) (lf 12953460911) (lf 123709622509769) (lf 141304359002337)) (node (lf 120407060603027) (lf 35738356244527) (lf 1153045214564909264) (lf 3227975)) (node (lf 123708011454623) (lf 56630687899719) (lf 1908937) (lf 16912678936))) (node (node (node (lf 1302673) (lf 16913072200) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 8265082710607389065360) (lf 1859795)) (node (lf 99516339626131) (lf 417827) (lf 6376087635) (lf 3285391)) (node (lf 720662262378037388) (lf 106115691405471) (lf 15504007331) (lf 3195229)) (node (lf 2885984291) (lf 468418346611146760) (lf 59930162339885) (lf 139648446742556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1562463c3c9095d 0x19b419648c98a2e 0x149c1b388cb8986 0x49426248cd8256) (w 0x10c6218801a919f 0x76e0f481db0119 0xb6c389879d0e99 0xb9432c474d80f6)) (q (w 0x2b6056826a91a3 0x1c0e00387050e05 0x234e23e82ef0cbd 0x108437c879b0ed1) (w 0x2041c548d5800e 0x183c35748d780fe 0x236e17a831a91b3 0x9aa46ec2f50631))) (q (q (w 0xbdc18b48df85aa 0x1be637d86f891c3 0x1e7c38a46fb800e 0x238e003807b0dee) (w 0xe5a106c20d0b05 0x126c34248e58392 0x23a623e856491cf 0xa42475c1cf072d)) (q (w 0x23b615882ad0416 0xe8a477c2f70631 0x92c13548f185ce 0x23d6107825a91e7) (w 0xc5a47bc225062d 0x1c1438e48f98436 0x1c763b1870580f6 0x1c1a47dc1130645)))) (q (q (q (w 0x1ec02687130f3a 0x23fe022814491fb 0x1332480c1ed0119 0x124426849038922) (w 0x8e4124801a920b 0x24260e0839c920f 0x4ca485c5250aa9 0x16e2066c1a5019a)) (q (w 0x1662486c5770ba2 0x1a84342490f8bb6 0x14540e485549223 0x245624884d29227) (w 0x1ac248bc3690729 0x12ac2cd49198d36 0x1e7c3b3491b8cfe 0x247603d84210e2a))) (q (q (w 0x5aa48fc3730d8d 0xbb432f49218352 0x249637685689247 0x20e641c87a90035) (w 0x6a493c49501a1 0x2214046492981fa 0x17142c6492b8f6a 0x90c43d492d8ada)) (q (w 0x21a400d487b9046 0x24be19c881e90d3 0x19f435a4931866e 0x1d263cf87489267) (w 0x201249ac5150951 0x1cba49bc2e505da 0x1a24268472f8f3e 0x11dc37786609273))))) (q (q (q (q (w 0x24f624184a69277 0x19fc2bd89290965 0x24fe0f7814c9253 0x1054209844707b5) (w 0x250e24984b09283 0x2324a2c6170d61 0x68404642df85be 0xdfc0464947858a)) (q (w 0x252e17a832a9293 0x25361d283a70825 0x1a841a9494f8036 0x254e12a826a92a3) (w 0x21724aac3c90b35 0x19c41a94957925a 0xf9c34584d292b3 0x1d863ca876092b7))) (q (q (w 0x1aba4aec6370da5 0x185c330495f889a 0x17ec357496185ca 0x2596307859892c7) (w 0x165a4b3c2350645 0xb2404649698aee 0xe0c1c2808c92d7 0x11dc275856892db)) (q (w 0x25c634f843492df 0x19fc25849738d3a 0xa8c2f2827692eb 0xb740464277853a) (w 0xd5c0d0896a8547 0x25ae0ce85e586a6 0x229a4bbc5250d8d 0xdf44a44979926a)))) (q (q (q (w 0x25ee1c683529293 0x25f635086a71189 0x12c24bfc1e50299 0x260e08489818922) (w 0xd6c1b4897d06a5 0x261e13f8356930b 0x1b524c4c0990739 0x1b7c4c5c53b0d12)) (q (w 0x263e00f831c931b 0x2324c8c60f10b9 0x217a4c9c3870712 0x1a2c2de49958bae) (w 0x1d9c210499787ce 0x266e1f384d69333 0x165a4cec6790d69 0x1204268499f8792))) (q (q (w 0x268e1b9832c9343 0x269631d82e10cbd 0x1b1a4d3c6e91141 0x1a541a049a98cce) (w 0xc6433684a69357 0xfec04d83f8935b 0x26c624184c2935f 0x26ce0d485090a8d)) (q (w 0x26d62f185e70b11 0x26de04c80970735 0xf9c4ad867f0b79 0x181430a89709373) (w 0x26ee35b86b312e3 0x238a0b4c1a702d1 0xcac0948251049e 0x15b42c549bd865a)))))) (q (q (q (q (q (w 0x1bd43b28420937f 0x1d9623d808c8deb 0x198216fc2f105bd 0x1a6c4ae42f18bbe) (w 0x270633c86d292bb 0x2324e1c10b0965 0x124c25749c585c2 0x27260d98396938f)) (q (w 0x272e29b84970999 0x2736318857d0b6d 0x166a4e7c13109a1 0x166a4e8c24507aa) (w 0x274e2bb83c90b9e 0x1c7a4eac4930969 0x1c07b86f30f3a 0x275e057808c81ef))) (q (q (w 0x3ac18e49d98346 0xf9c2e785bc93b7 0x24024eec5770d16 0xa0c157490183ba) (w 0x278608d814093bf 0x1aba4f1c3cd0b35 0x136c25749e58cf2 0xac24f3c67b0786)) (q (w 0x1bfc3b549e980d6 0x1ba445c46ff8842 0x27ae0d9839c8ed7 0x1a6c43a889d12e1) (w 0x89448788be92e3 0x206c33c83170436 0x53c1368346921f 0x27b60358185055e)))) (q (q (q (w 0x23ba4f7c0eb0635 0x1a8434d884d01e2 0x27c634d88350ffe 0x186c45f83b30b11) (w 0x21d444e89730bf6 0x1bac4dd49f38d36 0x27de2e8859893eb 0x27b440d8225117e)) (q (w 0xc6410d80d312e2 0x25cc347867911c2 0x213443a889d05ee 0x27c441a86a10d36) (w 0x15b445f49718d36 0x22744b9861b13e6 0x243a4f9c69b10ea 0xc6410d80d313da))) (q (q (w 0x230c2e489f311c2 0x25cc347888112e2 0x20d4350884d05ee 0x1a6c43a889d13e2) (w 0x243e2ee85989103 0x86c33c8225117e 0x61c16a89ea92e3 0x25c440d806b0562)) (q (w 0x238418c821b01a6 0x21d444e82f712e6 0x20d4350869b109a 0x1854440869b13e2) (w 0x1a6c43a889d12e6 0x21d444e89f49103 0x1a6c44088630d36 0x25c61d984a89103))))) (q (q (q (q (w 0x129a4f5c3b31279 0x25c24f6c58d0cd2 0x5024f8c0f10a2a 0x153c0a049f3839e) (w 0x27e62b6858893eb 0xe5a4fdc4830945 0x1da421049fd8382 0x27fe1ae88ea8ed3)) (q (w 0x2202500c4830949 0x1ba435b4a038666 0x281e1ae8396940b 0x1f8450289ff1171) (w 0x25cc30a8881066e 0x1a844268875113a 0x220634d8a0310c6 0x1f82501c1c90739))) (q (q (w 0x28161cb81cf066e 0xbf4504c35d0655 0x283631089e89417 0x12ba507c1a902d9) (w 0x284633d8569088e 0xc62509c22511c1 0x15b42d74a1581a6 0x227443a89ba942f)) (q (w 0x1c5403d4a198d36 0x241e08189068e2b 0x241c41a82f71429 0x19e41e7859d096a) (w 0x1a8442687c10cf6 0x21d444088a912e6 0x2864356869b113a 0x1a84477884c920f)))) (q (q (q (w 0x1a6c41a80d30d36 0x286e092814092e7 0xccc431835d13f9 0x44c3ff86a1109a) (w 0x22a44b9810d0fc2 0xf7c2d949739102 0x287e092832c943b 0x27e2510c66d0949)) (q (w 0x47447149f98766 0xbd418b4a238242 0x289e33284a4944b 0x15d62b9857511a9) (w 0x129a514c0590825 0x3ac0a34a2b8766 0x12cc3418322945b 0x134420484d6945f))) (q (q (w 0x28ce23583fc9463 0x28d624884db0961 0x28c251bc0e30631 0xbd41974a318922) (w 0x28ee2fd86b49473 0x197a51ec3070645 0x1dbc21045ef8bde 0x12dc24884f08edf)) (q (w 0x288418c4a3f896a 0x151a520c0f11443 0x290e26984d5092e 0x1a12522c6150d5d) (w 0x16da523c6870afe 0x1c2a524c6870c6e 0x4740a1470b8f36 0x3ac07881d29497))))))) (q (q (q (q (q (q (w 0x293e15a832a949b 0x1d6a528c35b0655 0x1bcc003475b8f36 0x14842604a538f3a) (w 0x5740c04a558912 0x296613f821894af 0x296e117827f054d 0xa3252ec2450b31)) (q (w 0x147c26845f58bea 0x1ea40464a5f8236 0x298e2bb8a4894c3 0x16e2532c11b09a1) (w 0x1312320c2590c82 0x19942514a678906 0x118c22e865e94d3 0x180c2bc859894d7))) (q (q (w 0x2802537c5db14db 0x19c436b4a7181e2 0xf7c26246d78db2 0x29461258a508db3) (w 0x1632539c12f09a1 0x105224fc669093e 0x3c446e4a75808a 0x29e60d983a294ef)) (q (w 0x29ee2e986370cbd 0x5fa1edc3a507b5 0x86c1354a7d80c6 0x19f41a74a7f8496) (w 0x2704524434f86aa 0x1e5438c43558c6e 0x1a2c1f384d48e33 0x133c33a84d49503)))) (q (q (q (w 0x118422e8566899f 0x184c11f859e89ab 0x2a16345890c9507 0x1cd6389879d0e69) (w 0x17020e9c07b03a6 0x34c0a64a878c46 0x1edc28f84ce9513 0x1cd639a807a9517)) (q (w 0x2a3637286370cb1 0x2472547c49f0945 0xd4a295c52f0a56 0x8443424a9182d6) (w 0x2a56309859e9527 0x2a5e354828306a1 0x1cda530c83f14c1 0x1e423a8c7510f2a))) (q (q (w 0x108431687670f3e 0x1c37c87308ecf 0xb8c04646f982aa 0x2a6e35483509533) (w 0xa8a54ec27f06a1 0x137c2af42a385d2 0x2a7e29d82e988ee 0x8b4379879d0e71)) (q (w 0x19ac2c546f3800e 0x2a8e33c85b89543 0xfe24a3c0af128d 0x147c36d4aa58766) (w 0xa0614082a8954f 0xe8a554c0d311b5 0x1bdc0034aab8dde 0x2ab607588ee8def))))) (q (q (q (q (w 0x1cac38cc71900f5 0x28a61f38a28955f 0x2ac624181250985 0x2ace34583e70b6d) (w 0x23255ac53b0ac5 0xfc066447988f2 0x26ce23089b2819b 0x17d24b9c69b12e5)) (q (w 0xe9c1f545f58596 0x190e231864287d7 0xfb21f4c3a707d1 0x11842a443ed874e) (w 0x151623085448a93 0x160a2a5c4610a95 0xeac10645838756 0xf661d283d8841b))) (q (q (w 0x96a2a3c4610a8d 0xb1c47a425b8082 0x4d601f813491eb 0x11fa099c03f0265) (w 0xf402d447f88ba 0xf5e1d283d680b7 0x11ba4ecc46113b1 0x1164299446f88aa)) (q (w 0x14c622c85308a67 0x18b229ac4590a69 0x1154236462d88b6 0x18be22d862e88db) (w 0x259a4d1c2fd1345 0x17144df49678612 0x277e30689de937f 0x190255bc4930a15)))) (q (q (q (w 0x1a2c4dc46418d0e 0x25064a689409373 0x25aa494c3ab1251 0xe944dd494d8112) (w 0x1d9e22d876692d7 0x1a37ec6fd000d 0x1c5c03d40078e02 0x1c4e389807a8e03)) (q (w 0x108203dc71b00f5 0x1de424744218eda 0x1c6e3bd848e8e2f 0x1e3a247c777091d) (w 0x1e74389476d8f3a 0x1c463cf87108e27 0x1dfa390c79f0e41 0x1e7c37b47778f3e))) (q (q (w 0x1de63cf89988def 0x1c8a3afc79b0ebd 0x1e6c39447238f36 0x1cee3cd873a8e53) (w 0x123a3a1c79b0e85 0x1e5437e448f8f36 0x1e3c480068dfb 0x108203dc78900f5)) (q (w 0x1d5c38644218f12 0x1cb63ab872c8e1b 0x1d1a39fc7570e7d 0x1d5c3aa47478eae) (w 0xeae1d5801a8eab 0x6a1d2c3a50035 0xea400d4425884a 0xe9e1d3801a8753)))))) (q (q (q (q (q (w 0x6a217c42f0035 0x219400d475790ce 0x1dfe403801a8ef7 0x6a3c4c8750035) (w 0x1fac00d478f90de 0x1e6e438801a8f2b 0x6a3cec86b0035 0x213c00d479f9042)) (q (w 0x1f363e6801a8fd7 0x6a403c8730035 0x5c21a401b90da 0x3e0078434802f) (w 0x10d200cc0190869 0x115c1f044358f5a 0xf8e22b83e287c3 0xfaa1f2c45707c9))) (q (q (w 0x117c1f443eb88be 0xfb622f83ec87d3 0xe9a3d6c04111e9 0x1ec43ab43a78086) (w 0x10d63d984348eaf 0x1dea3d9c69f156d 0x1e943bf477b8f5e 0x1e263e087888eff)) (q (w 0x1e523c7c7bb0f1d 0x1ef43cd47958f46 0x1e763db879c8f37 0x1e7a3d1c7b510d1) (w 0x1eac3f5479f8f4e 0x1f363d087cc8f6b 0x6a3f5c7bf100d 0x20c4a6401b8f72)))) (q (q (q (w 0x201e00b87b48f73 0xc34410c3a50969 0x5c3d1484f8d06 0x219e0b3842e90cb) (w 0x16ee2dd86730b7d 0x12d2434c2f50659 0xc341ab486b8d06 0x21be187892690db)) (q (w 0x19ba438c67712b1 0x219c1a948738ade 0x113425a48758d56 0x249e22784b491eb) (w 0x253617c82fb0df5 0x2566187830d085d 0xfaa4ccc5790d09 0x26ee26784d10d16))) (q (q (w 0x5a55bc6ab0a15 0x2aaa54bc30f152e 0x2a6c00c4aab85ce 0x46c5444ab984fe) (w 0x2a2617a88690632 0x53255dc75711c5 0x92c197811b04c2 0x2af644588e284c3)) (q (w 0xa9a55fc67b0961 0x18f42db4ac180c6 0x1c741f2463d8d0e 0x147c36a471d88ae) (w 0x1d9a561cab106b6 0x644324ac584e6 0x268628f89a090cb 0x2b1e00c80170f29))))) (q (q (q (q (w 0x2b2600c80171071 0x1adc34e869f0c42 0x5c3e64acb8d66 0x19fc2664acd8032) (w 0x5c00c877e959f 0x1a7c310800e95a3 0x2b4e35986b70d3a 0x9d6003874b04e9)) (q (w 0x19fc2db474b8bd6 0x2b2e5698aca95ab 0x2b5e03d87970c59 0x133c26986cd15a9) (w 0x2b5607583188d9b 0xd02565c83f1595 0x140c0aa4ad98d2e 0x2b4c00c880695b7))) (q (q (w 0x1adc310860d10aa 0x1ed2403c6b30d3e 0x2b4e00c8017001e 0x6400b800f0f3d) (w 0x181430a869f15bb 0x2b7e41386b70d66 0x1e3a570c4870949 0x3c5684ae3802e)) (q (w 0x2b96406861515a3 0x316243811d0189 0x2b9e29185291239 0x2b22574c6170d6d) (w 0xecc4f64ac9801e 0x2bb62b685b295d7 0x1c04577c75f07c5 0x11ac2338ae695e3)))) (q (q (q (w 0x1434289876e95e7 0x25da57bc70315eb 0x7043fb4af98d2a 0x209c56e4afb839e) (w 0x1a541b1897695bb 0x186c3048adc95fb 0xdac1b6870095ff 0xf7431185b69603)) (q (w 0x2c1623a86609607 0x2b4a563c00f158d 0xd8c4fe4ad390aa 0x21960078864960f) (w 0x2c2634e86090d69 0x165a585c045028d 0x1b1a586c3c50b9e 0x1434252437786ee))) (q (q (w 0x3408c4b0f890a 0x2c4e14a89aa9623 0x2a1a58ac3630d8d 0x188c2dc4a878496) (w 0x26764ce859c962f 0xdde34a852906ed 0x2c6622d84590d85 0x1b1a58dc0bf0df1)) (q (w 0xf0258ec18b031a 0x121c25284a7087e 0x1c4c38a87590dee 0x2c6e2818b1a8783) (w 0x2c7e24284f70949 0x2c860dc81970281 0x218a591c61d0d69 0x222a592c6eb0dba)))))))) (q (q (q (q (q (q (q (w 0xd841cb4b278dd2 0x1bdc3a04b298372 0x129421f851a9657 0x1e1c2988483127a) (w 0x2c7c38987190efa 0x1bfc3c0851a8a63 0x129421f84a68a37 0x115422c85568efb)) (q (w 0xea41d58684927b 0x10ec21c84a8965b 0x1dae36e876a965f 0x1f32598c2b90d89) (w 0x146a599c0ff021e 0x2c7c252851b8efa 0x2cd617b8342963f 0x1f4c34e869f1599))) (q (q (w 0x2cde0ca8140959b 0xde438a4b398376 0x73c1ce4b3b86f6 0x201e4038804967b) (w 0x205259fc60f0ff1 0x3c5714b418c1e 0x224644886150032 0x2b4a571c4750ac9)) (q (w 0x183c4484b438c2a 0x2d1634e869f1123 0x2d1e34e869f15a5 0x1a743e9800f1599) (w 0x22144324acd8d3e 0x221628f86c690cb 0x6400780170fd5 0xdc41964b499132)))) (q (q (q (w 0x2d360dc83969697 0x1dba5a7c0670075 0x199434b86990efa 0x2d4e2bd859c96a3) (w 0x266a5aac1cb0e01 0x125c342499b8d16 0x2d66447891c96af 0xd225adc4210f19)) (q (w 0xdcc3624b5d86e6 0x2d861ee84d696bf 0x2d8e3b485710df5 0x2d2a5b2c6690b65) (w 0x16225a5c2fd0242 0x121c3374b678ade 0x1e8a5b5c30516d3 0x15525b6c10f01fe))) (q (q (w 0x129a5b7c189032e 0xdbc3804b71890e 0xdcc57c437186e2 0x179e2f3866e96e7) (w 0x128a5bac2490efd 0x1b0a5bbc5890cd2 0x1b0a581c4c11606 0xda43634b798a4a)) (q (w 0x18fe31f86d296f7 0x240a5bec67f0965 0x2df42cd4b7f8a76 0x43451e4b818792) (w 0xbfc18086f69707 0x1da42968700970b 0x2e261448218970f 0x2e2e244848b11a9))))) (q (q (q (q (w 0x11e25c6c6670d89 0x11e62b185690a7a 0x12c45c7c03707b1 0x12c25c9c4af1723) (w 0x11dc20b4b958212 0x2e663af8768972f 0xda41964b9b87c2 0xbbc4e24b9d85ea)) (q (w 0x2e7e107828c938b 0x2e86187815d06a5 0xc6a54ec30d1539 0xb1c5cf4ba38452) (w 0x2e960de8396973f 0x13a42594ba786ce 0x2eae2ed89649753 0x2eb625a85950d69))) (q (q (w 0x12c25d7ca1911b1 0x147c4dd4bb18d06 0x19e42cb4bb38236 0x2ed630786b112d6) (w 0x1aca5dbc1c30281 0x18545648bb98d3e 0x2eee41f86b70c0a 0x16ba565cacb1005)) (q (w 0xbd456a4bbd87be 0xeb4307859e977f 0x287c33684c29783 0xf2c4e14bc3824a) (w 0x2f1e2be8684978b 0x24725e4c6690b5d 0x12442574bcb8d26 0x2f3e4d4832a979b)))) (q (q (q (w 0x2f2a5e8c4830981 0x1c3c02f4bcb8d22 0x31c099470f8e26 0x2f4e26984cd035a) (w 0x263642689731319 0x2f5635a86790b31 0x18dc37189c10b81 0x193435a49c18d0e)) (q (w 0x17a43374bd78d66 0x2f6e06984b097b3 0xa425eec94d1601 0x19c15882a70be2) (w 0xeb425a4291847a 0xdac1b6891c97bf 0x2f8e550831697c3 0x1bdc4a680d70631))) (q (q (w 0x24725f2c7150e02 0xe725f3c5270a42 0x74448e4be983a2 0xe541ce8ba706ca) (w 0x2fb633a84b297d7 0x2fbe2bb857b04b5 0x2fc606c80e90ded 0x13125f9c1130961)) (q (w 0xf9c3664bf58cda 0xc2418588388d9b 0x1314336832e97ef 0xc625fcc12507be) (w 0xf7c2634bdb97b6 0x2ff610e8be497f7 0x155a5ffc5df0cbd 0x1b4a600c09b012e)))))) (q (q (q (q (q (w 0x18dc34386d1035e 0x14ec37186d09807 0x298e2e68a62980b 0x1d9653d8c030ec9) (w 0x15dc309823f0b31 0x27a617289e8980f 0x3026318857d0b71 0x302e318857d1565)) (q (w 0x27aa606c6150d69 0x17344b44c0f81e2 0x304636e86b292d3 0x89416d4c138d36) (w 0x305e11086fa982b 0x306618b866b0b19 0x1bdc60dc0db0631 0x30761108229129a))) (q (q (w 0x2eea4b0c6e912c1 0x305260fc8450dd2 0xe5c18b874f056e 0x36c07680a10df6) (w 0x307c0e48319073a 0x307e42585710cd6 0x19ac4b088f71005 0x25724b0c4771096)) (q (w 0x2134610c6dd0d0e 0x7241cb835b06d2 0x15b44248961108a 0x15b442485d71096) (w 0x12c0e2898892c3 0x161c37b870907fe 0xc5c06d80e301da 0x258441d85cb0632)))) (q (q (q (w 0x161e3358571183e 0x124442080f11455 0xecc4d649618902 0xc62515c0f11313) (w 0x12c4069898d17ba 0xd6c41e8a2b1082 0x1aba4c6c4e112c2 0x162442685fb0dbe)) (q (w 0x12dc37d83ad1602 0xc6406980db157e 0x303c42084e705ea 0x1f241ca898d1086) (w 0x20f41ce81c1038a 0x211411482210b0e 0x263642585cb1406 0x17541aa86dd1095))) (q (q (w 0x213409684b907d2 0x1ea41b48367065e 0xda44264bdd86b6 0xadc1298bdd0d0e) (w 0xad44a54bdd9092 0xe5c0db81c50e2a 0x1bdc3a2872b17ba 0x38c18a80070dfa)) (q (w 0x20f44c688dd01b6 0x263611482211076 0x2f7615c82b50b61 0x1c0437d894d1835) (w 0xe5c0db81c517ba 0x5ec27e8158981f 0x1c40e2809302ea 0x1cc43a78c150127))))) (q (q (q (q (w 0x8a418c82fb129a 0x2f7460a415997ba 0x12ca60fc5870b96 0xf7c421896109ba) (w 0x2641ff83fd075a 0x1f243a98c1f0142 0x34c06d80e3000e 0x8842e5858702b2)) (q (w 0x56651588410452 0x6dc0e283650e01 0x1bea3a9c39d072a 0xbd43a9831901b6) (w 0x8a44c68159107a 0x12da0acc83b0442 0x21043e4875389ce 0x34c07880e3075a))) (q (q (w 0x280c422831d0b1a 0x56441d85cb0b0e 0x2840cc870092c3 0x263615b85590aaa) (w 0x2134515c6dd0d5d 0x210c25a8b790cf6 0x212c3b484dd0bc6 0xe5c4c6850f096e)) (q (w 0x20f43a988450392 0x21043e485fb0cce 0x3b41d683b10df6 0xbec06980f101c6) (w 0xc742c6858b05f2 0x20ec2e58587062e 0x2f920acc96102b2 0x38c59c81470132)))) (q (q (q (w 0x19623a9c2b70392 0xda4311884d0dba 0x212c12586170b62 0x16416a85df04d6) (w 0x25860e4839d072e 0x1f22479c5df11e5 0xe5c1ce875312c2 0x5642c3883d0392)) (q (w 0x200c11482210436 0x1d4e2e28a25044a 0x9ac4d2890104c1 0xb5423b85df0dc6) (w 0x1bec38081c5073a 0xc6442680d301b6 0xbd41b3836906ca 0x16441f87a9107a))) (q (q (w 0x303c1ca47a989ca 0x2f940ca813e92c3 0x1cc43848093009a 0xbec4a68bdd0dee) (w 0x38c0e08319073a 0x21144b087a90f92 0x161c41e85c50ea6 0x88410d815907de)) (q (w 0x2372049ca250452 0x2724544413f81c6 0x1f2402c84e90f52 0x8a410d8159027e) (w 0x1b6a2c3ca250442 0x29840d18637157e 0x1a1c047825904c2 0xb54426870104d6))))))) (q (q (q (q (q (q (w 0xe741ad836906ca 0x72441e8ba7072e 0x36c37d8587108a 0x16417a831901a6) (w 0x175c09f87c909d2 0x88411480931092 0x24e0ac8a250436 0x21020acc5151481)) (q (w 0xefa049c09314ee 0x1d92130ca530eb2 0x1a1c4ae82df0706 0x20da2c3c69b1806) (w 0xce43e447538672 0x24c41b82f5146e 0x1d9633d84b48127 0x19ba3d4c56f16c5))) (q (q (w 0x25763b487170d22 0x258628785230aa9 0x16224c6c2f511ed 0x2cb2520c4a70cd2) (w 0x5c00784350622 0x126c064850a9513 0x2a2600c8a889673 0x2d5e352868916ad)) (q (w 0x2d8e16482cd0431 0x303e35086ab1691 0x120433288850a15 0x175c1f385be910b) (w 0x6744eb45bf8d16 0x124426c8b9293af 0x308e3758922983f 0xd4a3f8c7f1158d)))) (q (q (q (w 0xb1454c4ac7860e 0x3c407187d49533 0x309e26c84b0984b 0x30a62dc84070b81) (w 0x25ac35886790b39 0xacc4714c2b8c1e 0x7441c8834103fe 0x30be18587b4985b)) (q (w 0x2cec38a85290d8d 0x30ce31d86d29863 0xe9261ac2c90519 0x30de25884af0206) (w 0xf6a61cc6230b75 0x90c4b243db889a 0x2b1e3508ac692cb 0x1e2261dc5f50db5))) (q (q (w 0x1b1261ec2310482 0x1bea61fc36b0c56 0x31c25a4c41843a 0x19fc25a4c43892a) (w 0x31161ea89d10222 0xea2437c15d10dd 0x135a623c2310482 0x19942604c499366)) (q (w 0x2352625c52512ee 0xffa626c3b1076e 0x15b450e4c4f88d6 0x5740c24a1d8b8e) (w 0x314e235855698a3 0x315623581d10ab1 0x16e2576c5c715d9 0xeaa62bc57f04ae))))) (q (q (q (q (w 0x12bc2588037018e 0xfa602183e8818f 0x2e6a62cc68f0d69 0x16625cdc5250a46) (w 0x2f242624c5b8ce6 0x21d461a83569793 0xc3c00a800b0866 0x82c146487582ce)) (q (w 0x151a61ac37d06ae 0x162a62ec1af0a0a 0x1e2262fc56d0b8e 0x318644e8019002e) (w 0x318e1db82290b19 0xd5a5dbc125176d 0xecc2c64c658506 0x3182633c56d0b8e))) (q (q (w 0x17e2630c89d001e 0xa02634c2c905a2 0x10c1f54237846e 0xfae02183ec8503) (w 0x303a1f6c30717ed 0x20fc5644bf78d52 0x2b464068ad09593 0x2ba22bec57d0c79)) (q (w 0x185c5a0463d8dd6 0x2cce0838b329683 0x25a25b6c11316d9 0x174c60549698c1e) (w 0x1ee603f87b89817 0x2c32572c61715c9 0xc345c44b0d8aee 0x27de2bb89f69713)))) (q (q (q (w 0x27e2602c6891809 0x1aac43a49f98b8e 0x8de305823690eb 0x312305c30f109d) (w 0xbdc51b40c58602 0xd563438354909f 0x2ae24f4c61913d1 0x1fbc48e4ab9861a)) (q (w 0x161e36e8586981f 0x1b32148c00d0521 0x173460346cd8d0e 0x31e33f80c6980f) (w 0x2b9a5cdc4591735 0x135423c4ae788b2 0x135622c852a88f3 0x2f9a295c459170d))) (q (q (w 0x11645794b8788b2 0x2c7e22c8b1e95e7 0x16ea298c4590a61 0x16ea5f3c45f08c6) (w 0x2b22635c0410086 0x31b635386a30d4a 0x309a5c4c5811711 0x4443a4c278922)) (q (w 0x31606c80c490eb 0x165a637cb7d0b2d 0x58455b4c718cfe 0x14fc2a0897a98e7) (w 0x5840c2454182c2 0x18643038b4892f7 0x2c5e1258b1698eb 0xc342bf822f14b1)))))) (q (q (q (q (q (w 0x8d412387ea94b3 0x1cd639a81d498ef 0x31e630886031691 0x1ac2539c49914e5) (w 0x2e40a24c7b8c0a 0x17c62f88a9a98fb 0x2a6e355816106a5 0x196263fc27b054d)) (q (w 0x1aa44364c8184d2 0x320e33c86d490db 0x1b0a642c07b0f2d 0xc8a643c6c70586) (w 0x181435b4c8990d6 0x323617683a29917 0x2902647c1610305 0x32462e58a418766))) (q (q (w 0x31c2649c6330cb9 0x31c625a8a3f0bb2 0x325632f84490cb1 0x16ba64bc3d510d5) (w 0x12042524b9b9736 0x326e44086b29933 0x1ad264ec37d069d 0x3ac25247658eca)) (q (w 0x1aac4ac8986993f 0x1a7c35a498782c2 0x3b44a64ca18c3a 0x32961b9832a9947) (w 0x614653c0a700dd 0x24cc1914ca98302 0x8d611a88fa9267 0x21b45b181a70119)))) (q (q (q (w 0x2b0403580190b02 0x261c186822f14b6 0x32ae13f8013001a 0x2d8c16882a50bf1) (w 0x21b435481a7071a 0x644a489930b02 0x261c186806b00c6 0xa9613f8013001a)) (q (w 0x1aca436c2f5143d 0x251c6554b638d42 0x2a6452d49478026 0x4c4a38183034e) (w 0x86c2c542a5854a 0x251e15682a70bf6 0x56c00982a314b5 0xa9455c834f00d6))) (q (q (w 0x9fc009800d130e 0x261e12b8a58854b 0x1b1a52cc0df0ded 0x19ac1954a5f94be) (w 0x2ae624188ce9533 0x3292655c53b07d1 0x17545f34ca585fa 0x51a656c89517cf)) (q (w 0x9ac4468045039e 0x215435986510dd2 0x34c22e84631846 0x1b6633686d8995f) (w 0xc8c19b8caf0fa5 0x17ec4df8225104e 0x8944df47d38d42 0x287c09286d8995f))))) (q (q (q (q (w 0x1a845eb87d28db3 0x2e7c10a820b195a 0x2b94448828f051a 0x22c21688990c2e) (w 0x8942c542158856 0x1acc36e838c851f 0xc1c1a8808b0112 0x15b42e2828f104e)) (q (w 0x32bc41383330d42 0x15b414747d38bf6 0xa3c1998826851f 0x11742318c230b86) (w 0xa3e5f388950bf6 0xd041ca8295137d 0x1b5c413c89d0d2a 0x118c17e835d0716))) (q (q (w 0x2154045808908c2 0x1b744134c23907e 0x308c1ae82fd0bf6 0x1f4c41f828f10aa) (w 0x17ec215842d1122 0xa3e5f38895042a 0x1de416b82d90e29 0x203414788988fa7)) (q (w 0xbd41b4832a851f 0x209e1ae8394901b 0xa3c131825f14d5 0x98e375889884bf) (w 0xbcc17e83511591 0x108c1c683690656 0x10ac0458089085a 0x1ab4125889d10aa)))) (q (q (q (w 0x98c10a88990dba 0xcba044c28f04be 0x185c63a408b8172 0x226044842b042b) (w 0x164212fc11b09ad 0x1374481428f8766 0x10ae25f85b28847 0x215417682630cb9)) (q (w 0x98e044845d08c6 0x1702216c1d10e09 0x1b8c36b46ad959e 0x118c1ad8369113a) (w 0xb645f4485588c2 0xe5c05d8c2c912b 0x1a541a18027072a 0xddc47088ef06c6))) (q (q (w 0xda44724a6b85ee 0x2f9e1ae88e4959f 0xda444e86dd0dad 0x2fa6230846306b6) (w 0x20fc444825f1345 0x19c434786a112ee 0x97e22f84610cf6 0x1ad222fc23b1479)) (q (w 0x2244468be904be 0x118634d8a2a84bf 0x98c044825f113a 0x21541ca425f9132) (w 0x118c374865d05aa 0x1ac2044c45d0112 0x22412f445d8d42 0x2eaa044c2631132))))))))) (q (q (q (q (q (q (q (q (w 0x12541d4425f8486 0x118e11c824904c7 0x14c241fc6a10d69 0x328c18e485597e2) (w 0x223661a83529113 0x43c44cc0670309 0x238e0fe88e2913b 0x8aa515c3df0981)) (q (w 0xf625f4c0070e7a 0xd8c1cb4bf18072 0x30d65a086b49847 0x10ee2aa843b0aad) (w 0x206263ac3c9096d 0xe925a0cb410c26 0x125c6394ca3879a 0x32c626d88c6995b))) (q (q (w 0x2e3a659c5070d09 0x2e3e25784b112be 0x32d625780370961 0x9ac017802d096d) (w 0x2240ed402d847a 0x236044808c805f 0x17920edc0891291 0x22448045e58112)) (q (w 0x2526044896a9203 0x290a16fc08905bd 0x224151496b8112 0x25b6044896c8547) (w 0x624c9c0891325 0x22454b40198112 0x5e04480169487 0x2712007c089001d)))) (q (q (q (w 0x2245da49c58112 0x161e0448586952f 0x30aa544c0891511 0x2244eb4bb58112) (w 0x22604482a493af 0x22a2152c4911961 0x30ae4408973157e 0x16e2658c78b0a69)) (q (w 0xadc5f24cb78c6e 0x32ee06981409973 0x1aca65ec1950289 0x10c2694cbf9432) (w 0x1b7446c4cc1807e 0x2d0e3028b429987 0x2922662c71d07f5 0x174c32b4cc78ba6))) (q (q (w 0x332e23b8cc98c6e 0x167a666c6371809 0x1aca30fc3cf0c3e 0x3c3cd4ccf8dc2) (w 0xe92668c0170032 0x10d4669c0170032 0x335e1ea83cf19ab 0x5c00780190035)) (q (w 0x5c00c879c99b3 0x137c2b34cdb801e 0x284626c8a1099bb 0x2baa66fc4970a15) (w 0x29c0fc4ce18b96 0x338e0c08185033e 0x2752672ccd70b35 0x1a8c4cc4ce7875a))))) (q (q (q (q (w 0x1676304859c99d3 0x16ea304caa31809 0x17543044aa38c6e 0x1b7c36846098c6e) (w 0xf7461c4ceb8d36 0x6f46164c398496 0x188c28f86d6985b 0x266466b4ced86b6)) (q (w 0x33be3528cd69333 0x25a41f484011991 0x1962664ca630c1e 0x33ce32b8cf18166) (w 0x1f3267ac1e10119 0x13744c14cf7802e 0x95c0978ca299f3 0x1644ee86cd0826))) (q (q (w 0x1b362e884e307ce 0x27760288105169d 0x11fa5a7c2590119 0x195c32c895f0166) (w 0x15dc2e689691566 0x23462ea88d08167 0x257e26b869f0a8d 0x1b6a651c6a71741)) (q (w 0x104a67dc6a50a7e 0x33f62e783e7078a 0x270a53dc47b14f5 0x183c05949c387aa) (w 0x332636e8cc88167 0x41402781e10299 0x3c00c8cf699ff 0x30b605d8c2c99ef)))) (q (q (q (w 0x34061fd89af0095 0x232681c15d01a1 0x1b5c33d82cd139e 0x1b8c666860911a6) (w 0x138429d86370baa 0x40c08a8b2c939f 0x34160898980999b 0x31ca1e9c3d30075)) (q (w 0x4143d14d078926 0x4143ce4d0981f6 0x4143f54d0b81f6 0x6f42aa4d0d81f6) (w 0xed61da84a29a1f 0x25c61d98a8f12e1 0x1ad2547c069030d 0x222418b4d118c2e))) (q (q (w 0xf8c21c8b989113 0x27ec2a886910d26 0x344e29289771896 0x2f42578c45715e1) (w 0xdb45d24d158a4a 0x306e17d8c1a9a2f 0x34660db81c50e01 0x60435a81611685)) (q (w 0x71c6294d1b8d42 0x314e082879e838f 0x29c2049c093108d 0x7243fe4a718a2a) (w 0x183c4874d1d872e 0x347e30a8adc921f 0x440ae8a7d0119 0x348616c839c94fb)))))) (q (q (q (q (q (w 0x227a691c6711a21 0x349641587f502b2 0x5fa693c60f0d69 0x2f2c3374d2983ae) (w 0x74e04f81d29a57 0x2c52696c54f072d 0xa5c2c54b158d2a 0x30fc3128ae6852f)) (q (w 0x1a846934ae78d8a 0x34c6050839a9a5f 0x208267ac1d719e9 0x185c3f148218752) (w 0x308c61683949a67 0xbdc1b186950686 0x171443d4c2d804e 0x172c45d4d358b92))) (q (q (w 0x2af243ecd3510fa 0xb5c39a4d3583fa 0x34de1cb8395013a 0x34e624580b90989) (w 0x1792616cc2d11dd 0x223c6164d3b97ee 0x34c42ab4c2d908e 0x34f605085569a63)) (q (w 0x1ad269fc44104c1 0x17642064d41957e 0x56c694440d8792 0x317662e83529a53) (w 0x350608486171a81 0x210a6a1c4810981 0x16426a2c88714d6 0xf5c2cb4d47875a)))) (q (q (q (w 0x17742094a5d94ba 0x352e02c8d498792 0x228c41781590ff1 0x9c0fe80f69147) (w 0x340e24c8d029a9b 0x312624c8c4901a1 0x16c26a7c5ad0d91 0x20226a8c66f0d7a)) (q (w 0x12926a9c8150766 0x2e14243832d0172 0x19c0c34d558dee 0x1a4422d8ad69aaf) (w 0x1de256bcb7b0d92 0x1a4c689875d0a26 0x25dc22b83e30d22 0x92c2dd475d9a2a))) (q (q (w 0x1d0c1294d138c46 0x2a643b486c50582 0x1434331856f0ae2 0x16444b8858d0886) (w 0x2bcc1fc4a998766 0x34f604e8d3c9ab3 0x16326adc3071221 0x356c191856b0436)) (q (w 0x5840c04d5b860e 0x1ca4000812c9abb 0x2dbc38a87011aaa 0x1a3c3624d5598aa) (w 0x1bf439280f49abf 0x6860d0838c9ac3 0x340e187812f1a05 0x74e2aa81d30aa1))))) (q (q (q (q (w 0x2a626b1cd2f10c1 0x15bc57b4d65925a 0xcc1ec4af78ae2 0x35a63508d109acf) (w 0x1a7c6b5ccd70969 0x35b66938b090cf6 0x10b2534ca690d89 0x1a84422442d837a)) (q (w 0x340e07d8d029adf 0xee45adcb5b0c01 0x22626b8c9bf125a 0x1a0c62e4899820a) (w 0x3176540895b1366 0x1b1428f86230d59 0xcb412586671352 0x1b22356c68b0662))) (q (q (w 0xed2543c94b150e 0x1c541968b850cda 0xc8a1dacc551aaa 0x46c3564d73848e) (w 0xcb2356c3e71502 0x2996179868314ca 0x1b142c685e31899 0x19ac17f83011542)) (q (w 0xe42094aa18cce 0x1a3c6934d759282 0x2e6a6bbc3690d8e 0xe6a35dc6910d76) (w 0x35c45cdc1d105b2 0x1aec3628ae70c4a 0x148c49683b30772 0x1d326b8c56d0b8a)))) (q (q (q (w 0x2e341954d798142 0x35e46bdc2b50572 0x319400b4d7d8a52 0x2b92632c30f02ba) (w 0x6840c04ae58c0a 0x5745d0835704f6 0x68635080fb061e 0x252c68a8c390d91)) (q (w 0x35fe3028adc9873 0x239a6c0c60510c9 0x4c426748e7861e 0x36160d3816a9b07) (w 0x19bc40682511795 0x37c5704d8785ea 0x120c243812c95c3 0x362e6968b7a9b13))) (q (q (w 0x2d6a6c6c6630b19 0x11a43824b5b887a 0x11a631687670f32 0x1b242ab82c10b5a) (w 0x1a4c19588cd0982 0x2dec33386650d22 0x24426c7c52506d2 0xd5a6c8c57f061a)) (q (w 0x1b1a6c2c3511b0a 0x297c4344bb39766 0x364e06988dc94bf 0xc5a6cac60519b1) (w 0x29646cbc94d043a 0x1b1a510ca2101e6 0x2884289854f1796 0xb5c16c87010e2a))))))) (q (q (q (q (q (q (w 0x288668b8395072e 0x225637b88950e29 0x316a6ccc2dd18fd 0x172c6b24c5b847e) (w 0x366e51d89f89acb 0x30342ea8c0915a1 0x92c6cd88170d16 0x34546a7875c9813)) (q (w 0x13b440883ef0a4a 0x29ac69788029a9f 0x16ea6cec8051016 0x1acc26485d50c8a) (w 0x205c24b8c730d6a 0x367440a8d9b1812 0x202c53588030d42 0x353c12581590fc6))) (q (q (w 0x20244028369101a 0xda44068d4f09c6 0x92c46f44c9900a 0x289410d880d072a) (w 0x1bdc39348df86d2 0x2e74512812d043a 0xc640de80f301be 0x30261b482f5072e)) (q (w 0x237a6a7c4b9026e 0x353c27680590bbe 0x366e6b188369a9f 0x1bf4395812d06ee) (w 0xc5c07980df043a 0x367e25c81370632 0x8946d0c3b31ac9 0xbd44348d9f10ba)))) (q (q (q (w 0x34bc41b4da390a6 0x1ea26d1cda306e6 0x3cc06f85ff0a1a 0x236c147858d12e2) (w 0x217411285cb0766 0x214c27188511b46 0x30e42d6885e851f 0x30e6292894b0d92)) (q (w 0x177461c83731b35 0x16b44ca4d9b9a2a 0x14944a586c91872 0xf8c2fe8b98932b) (w 0x12843d4892d0b1e 0xde40e985130a1a 0x89418d80f3132a 0x4ac0948d9b10ba))) (q (q (w 0x14945388d151362 0xa3c276885907de 0x4dc2648d4f10a6 0x88c07b428f85ea) (w 0x239451280b9043a 0x203c1b48319173a 0xbd409b828f10ae 0x13262ed8bd4851f)) (q (w 0x28ca30ec61d047e 0x93c1f28701136e 0x1ca437b8761049a 0x93609687270e56) (w 0x1a4416d875515e9 0x6f45b78b7b0736 0x93403a80710a52 0x52c6ab424d86d2))))) (q (q (q (q (w 0x2240d0877b0ec3 0x1b225ccc7ed1076 0x8b25eac45b08b2 0x93400385cb0e7a) (w 0x8b60fe836917aa 0x30b404481a10f1d 0xc4c00e82291146 0x2244ee878e8e7b)) (q (w 0xeb41d988a3185a 0x2dc06f8487094e 0xa4c1898137045a 0x8b610d880d173a) (w 0x2240d081050ef5 0x1fb4535883b1732 0x2f54512873d045a 0xda414781590c3a))) (q (q (w 0x3572116c4e30972 0x277c1e38cdb0296 0x1e7411e80670076 0x34946a280890342) (w 0x26f23bdc0590626 0x363c3ae88cd03a2 0x34c079877b0fdb 0xda45ea83ef05ea)) (q (w 0x1dec0448d0a9077 0x1fb41898d251a8a 0x187441d88db0e7a 0xda417a828f17aa) (w 0x8b611684ed07de 0xecc4b88af70b19 0x37c30e885d0b96 0x1cf6429831b01e6)))) (q (q (q (w 0x2dbc618869115e9 0x1cac096807500e2 0x1dee38186fd0dee 0xac23f6c0df16e1) (w 0x1ed42fd8067126e 0x94c04481a113f2 0x268c1978379106e 0x1c3bd874510d2)) (q (w 0x88411487e90fda 0x187442e83b313e2 0x138c428873d0436 0xa4c17a81370972) (w 0xf1c569483b90a6 0x226401d89df02c2 0x1ed411e810500ce 0xdcc41b80890342))) (q (q (w 0x29c468a87e9132a 0x20ec276885900b2 0x1e8a01dc28f045a 0x2240d08d090ec2) (w 0x29ac42088e50fe6 0xec42b888306d2 0x340c3cf403b851e 0x90c1228233103a)) (q (w 0x34bc19b881c845b 0x153c6aa428f9346 0x2dec1cb82d704e2 0x1a5417e88271356) (w 0x90c43d822d1002 0xda45ea84b9026e 0xa4534483b8b0a 0x1c8438c80f50582)))))) (q (q (q (q (q (w 0x2e409687270e56 0xb0438c472197aa 0x19946c486c50e56 0x1c865ea8721094a) (w 0x132434f833715fd 0xa3e147883b1a4e 0xcdc393c8e50fc9 0x2a82147c369051e)) (q (w 0x20ee411882f0b96 0x26d4289829b17d5 0x172c1da83b30b12 0x2004411882f1076) (w 0x148c17f866b17aa 0x1b1416089a90a52 0xda4198832d0cce 0x129a41dc137066e))) (q (q (w 0x89c3bd84870172 0x20bc1d98d65043e 0xcdc5ea88011046 0x12e41b481371076) (w 0xec271828f851e 0x26a42d6832a9077 0x14943ae8d150d92 0xcdc415475d86d2)) (q (w 0x13b41f7875d10f7 0x20ee01d883b1147 0x26f604481a10f3d 0x2bd41ff89b70e09) (w 0xb044da83b515e6 0xddc5bd86c503fa 0xda45ea8695194a 0x1d821dac5cb0766)))) (q (q (q (w 0xed440e89bd020a 0x187441783b31aca 0xda45ea883b026e 0x138c01d88230972) (w 0xe6c6be85588ec3 0x1f940e485151226 0x20ec149803b0ec2 0x228c19b836917aa)) (q (w 0x1d8601d89310076 0x1d8441dc3371051 0x28846ce403b8076 0x9323b0c36917aa) (w 0x172c3f68d650452 0x302440a8d531012 0x2f544068b9d0ec2 0x177446f424d86d2))) (q (q (w 0x228e0798ba28ec3 0x19bc0e886bb1a61 0x121c093877d1b0e 0x93c451877b01be) (w 0x317440b85c50ada 0x205453588030d42 0xfbc02c87611812 0xbd401d8137049a)) (q (w 0x46c1b48bd5101a 0x1562126c4b9173a 0x2860e8839b0142 0x344433d868f14bd) (w 0xda401d824d1a46 0xe6c69e82da849b 0x2f5457a8755085a 0x1d561608ad68d77))))) (q (q (q (q (w 0x345436481d107be 0x14946c7875d119a 0x28323b0c36917aa 0x5841cd800f05aa) (w 0x5344ef81850366 0x1e74028823d00ce 0x349404481a11a16 0x28843b08d451022)) (q (w 0x20345ea811b049a 0x6861b4803b173a 0x4b2126c0df0631 0x2e9c16c82d7155e) (w 0x175c4dc48df872a 0x26f615a8d789373 0xe6c2ac82b91af1 0x27c62948d0e93bb))) (q (q (w 0x8b43368bc10945 0x177446f89a3065a 0x1c9c4008825026e 0x8b614784b906d2) (w 0x129425183bd1ac1 0xcb252fc66d05fe 0x20ba390c32b0e42 0x1c841808a5f045a)) (q (w 0x2e6c472813713e2 0x8b625c83691002 0x29a61b48d2d1aed 0x147c356c6ad1061) (w 0xda433389a915ce 0x20941b488de9543 0x34aa557c4b91002 0x28a256bc56d04a2)))) (q (q (q (w 0xeb456b88310bae 0x2e42438127094e 0x2a84195832d155e 0x8b42898a69105e) (w 0x2e6c4128137051e 0x2f3a093c3691002 0x8b61b485250ec2 0x7241cd89bd0ab1)) (q (w 0x2844f8832b0e42 0x7244ee428f86d2 0x199c18086c514be 0x27c430e882f051e) (w 0xa3e149882506d2 0x15bc5bd89a10cdd 0x14a435d47618d22 0xb0435d49a180ea))) (q (q (w 0x35c435646bb8d92 0xecc41186bb0a3e 0x405c822b094e 0x26840968d89000a) (w 0x1d8457a872d0e7e 0xda4195832d0236 0x26a2000c82b104a 0x187441780011a5a)) (q (w 0x49c149828f1a46 0x4dc0d0822d1056 0x1c82000c3690076 0x8b44f880a111ca) (w 0xcdc000400586d2 0x367c47b885c8003 0x49e42c886905ea 0x1cf442f89b910a1)))))))) (q (q (q (q (q (q (q (w 0x92c17a81fd049e 0x228c126877a8343 0xbd4429861d10ba 0x49c40281a1100a) (w 0x46c4a5813710b2 0x7f4129412790d2 0x21743a38a990343 0x217c0e985d115ea)) (q (w 0x1a4416088510b86 0x1b244ca8c390b5a 0x29c468a89770256 0x252c43481270a4a) (w 0x25c2093c853026e 0x171450b424d8b96 0x2a041ee885f051f 0x1204266461d899e))) (q (q (w 0x217c337868b07ce 0x94a102c24f040a 0x1d8c3a083e1051e 0x214410287030dee) (w 0xbd44518225049a 0x1872102cae110b2 0x93419788510236 0x147c36086bf040a)) (q (w 0xdec17a885303a6 0x816112885906f2 0x14343d48a3b0b1d 0x81406f84a10a26) (w 0x2174451822511b6 0xbd442981371a4e 0x49c1b988370d42 0x18942f6420582b2)))) (q (q (q (w 0x8146b4880487c3 0xec0938373106e 0x172c57742058002 0x1a44496858d0ed2) (w 0x1ea446d866f0942 0x201442e88a3044a 0x35a4289850d1ac6 0x26c468a812903a6)) (q (w 0x814292848314e2 0xdcc1bd8379106e 0x214c01d8137024e 0x2592093c00105ea) (w 0x49c49841d38aee 0xb5463f40018002 0x6cc0eb839b011a 0x8f40338cff029a))) (q (q (w 0x3424004812780a2 0xc62102c0890f46 0x81440788df0172 0x239408d87f31a06) (w 0xbd45358841173a 0xda444181371052 0x1d52102c337113e 0x203462586c90b5a)) (q (w 0x21a46c7812b03a2 0x14941b488831052 0xec0008857040a 0x58444c4001866e) (w 0x340c04487ea8077 0x225c535884a840b 0x225c51088188c3b 0x355c10246ad86d2))))) (q (q (q (q (w 0x1aee3fe86ad0c3a 0x13b41f7875d115d 0x4140a586ba89db 0x1ab4276861d040a) (w 0xcdc41944ed8ffa 0x13b643084ed0d77 0x24c235fc369072d 0x13b62768acf14ee)) (q (w 0x49a356c6ad0d75 0x1efc102811b020a 0xda468e861d173a 0x22ba093c6ad0d76) (w 0x21842768127045a 0x600088a70002 0x1c543808c1d1111 0x289405c8d4c824f))) (q (q (w 0xc644068b9d11ca 0x127409b836905ea 0x2e445e642058002 0x74e2ea81d289db) (w 0x30343028d5d15b9 0x6cc347881d0d6a 0x20946c78b7b15fa 0x81426e887b0a4a)) (q (w 0x187619b80010212 0x1874356c3370fc9 0x35fa30ecacf040a 0x19ec24986b5181a) (w 0x814000861d172a 0xcdc10283690e4e 0x187410288328c3b 0x1c0c38d4205866e)))) (q (q (q (w 0x1c6e47b88048c3b 0x4390c4dd1301 0x166a393c2f5142a 0x71c09345d18ba2) (w 0x174442e822101ee 0x9c10d8a8706f2 0x4ac42f8319062e 0x130426183df0252)) (q (w 0x19fc24086750956 0xbd4429849d026e 0x81442888590a4a 0x1c9c00084e907d2) (w 0x1bdc0e387148957 0x4a409582c101ee 0x252c43486c903fa 0x2d922e8c0270a4a))) (q (q (w 0xf7c26384c10652 0x35b442e472d8b92 0x346c3f481c7024e 0xdcc1bd8379106e) (w 0x4dc18c83170ba2 0xbd44298001093a 0x81439388590a4a 0x71e1608bca824f)) (q (w 0x21a44bb86c90256 0x26d22e8c5251296 0x2764285473d8b96 0x9641ea865b10ce) (w 0x21744c88cd704ae 0x188c39e85e10b76 0x1e645bc85d50c5a 0x1c145e5885f0d42)))))) (q (q (q (q (q (w 0xdec1bc872d106e 0x12d41d685d106e6 0x10ec2ab846508d6 0x1eac42981270366) (w 0x81442888590a4a 0x1c9c00084e907d2 0x49c42844ab8956 0x16ec2ab85d70366)) (q (w 0xf742d6885f08d2 0x1a4c31182c10982 0x92c09586650d22 0x252c43489770d92) (w 0x21646c9852510a6 0x2c0a2e8c2050e4e 0x17545e584810cea 0x155c23589750962))) (q (q (w 0x1cb40d9885f0876 0x12ac2928853024e 0x439388591b26 0x8142e8837906f6) (w 0x8946888804824f 0x13041ee8d4910ba 0xbd4350831700b2 0x1cb624084b08877)) (q (w 0x20dc09388510876 0x364c25585d106e6 0x1c9c42c85250002 0x81440f8861040a) (w 0x3c439a4001866e 0xc6415a809d0312 0x1672093c395072e 0x49c40642058af2)))) (q (q (q (w 0xda4445813710d2 0x417a88a110b6 0x10ee19b882c824f 0x34d2093c001024e) (w 0x289401382b5013a 0x4ac18c8395072e 0x22ac434880d0252 0x12ae17a836909ba)) (q (w 0x250c35a86151b29 0x2af22cec6a10212 0xad40db809d01da 0xe5c18c80b903fa) (w 0x2894434880d072a 0x28922e8c2f506d2 0x17443fb47278436 0x49c255859d0ba3))) (q (q (w 0x34da2cec00110b6 0x22ac4098b7b0a5e 0x4dc0b789831a82 0x216c09383691116) (w 0x1a5425585d10002 0x216c093859d108a 0x22dc000843b0002 0x27a463040018002)) (q (w 0xee03389df0076 0x252c04e82b511c5 0x2252093c395072e 0xec3c444ab843a) (w 0x2e84255881b0112 0xd6c1b2835d109a 0x3cc06f821b024e 0x1ffc18c8ba7144a))))) (q (q (q (q (w 0xbd444d888102b2 0xee00088631172 0x28940948027024d 0xc644588869119a) (w 0xbd444d84dd0253 0x14bc4c181288a5f 0x4a645c82f51136 0x1ecc26e81d70a91)) (q (w 0x31844a18d5d02c2 0x1a8435a86150c0a 0x424094835d109a 0x401d88a910c6) (w 0x4a647288b88077 0x28942558d111035 0x226c18c8c1b01da 0xd941b388b905ea))) (q (q (w 0x4a41ae884d0d42 0x4431803b0ffe 0x4a608589288077 0xf2451784630965) (w 0xec19b883488c7 0x600088c50002 0x9c43480b9024d 0x1aac3548d6a8077)) (q (w 0x1f4c5f541278cf6 0x148c363452f974e 0x34443e2459d8d26 0x23aa2e8c0010d42) (w 0x8942e8473f86d2 0x1a8469387db144a 0x43e88a6b0f92 0x845f245d18e7e)))) (q (q (q (w 0x1a4458f47418132 0x2efc45047558cca 0x174600085d10fb2 0x1d7637b87090099) (w 0x22dc3b0c73f0fbd 0x1ad22e8c5d10002 0xee4254477b8c42 0x121424381548fa7)) (q (w 0x2534247866e901b 0x225660081449113 0x11b4026870d0ee9 0x51c04d8b2f07ea) (w 0x1f2a44cc4a90ab2 0x227e0008857177e 0x186c35a45d18ba2 0x238e311865a91bf))) (q (q (w 0x16c24b2c62115a5 0xbcc0024975857e 0x90c4c1c7c70646 0x2ccc3e149918f8e) (w 0x15641e081c903f6 0x30fc1d78b2f0776 0x16144b487dd15ce 0x12a41d689f10fa2)) (q (w 0x34c25286650d8e 0x2dc52f8004875f 0x8c412087cd11ca 0x1f1c4c889830fb6) (w 0x183c12184c88777 0x17ec62c86c68783 0x338a264c9bf1ae2 0x1a2c1f38c49019a))))))) (q (q (q (q (q (q (w 0x8b46d087d70f9e 0x43ec87d10616 0x8c412087cc9307 0x1f5c2df87ce9323) (w 0x8b46d0824b0c8a 0xbcc33e832b0d66 0x260c4c883231266 0xf043ed84c90fba)) (q (w 0x1f441dd85150f86 0xda400087d90f8e 0x16fc125832a8777 0x35c431187cf0fba) (w 0x1b1c36287d7049a 0x19b433284830fb6 0x1f4405084a5075e 0x265c3e743af81a6))) (q (q (w 0x15fc1168da10fae 0x13243ee85d504ae 0xf043e187db1666 0xda43e883af0a2a) (w 0x17443e387d90776 0x185435b43af8002 0x132639f83ae8777 0x24d40a380231131)) (q (w 0x2cc43a648998a2a 0x2656585826a9307 0x1a84565499781a6 0x102413549a18d66) (w 0x299426b84f3080e 0x14c2203c6770d06 0xc8c0698147136e 0x147c1cd82d5080e)))) (q (q (q (w 0x102628d8a26880f 0xbfc36282c11579 0x4e419683310cce 0x1b2228dc0e901b2) (w 0x1d54195877d038e 0x2c7a0e3c6670cca 0xb04314832b0cda 0x1b1436386298a62)) (q (w 0x72c0dc851b038e 0xebc44583690d7e 0x35a442244c98992 0x70435f451b960e) (w 0xebe1d784c90eab 0x1d82264c10f0fd5 0x19823b0c001075e 0x12743b046138c26))) (q (q (w 0xf5a3b0c6b9071e 0x13243fe477d8066 0x26e601584a88993 0x16252866d0009) (w 0x15041a982c906ad 0x181467b8cad02c2 0xb2635086b50c2a 0xb243e486951b15)) (q (w 0xc7c11687d7000a 0x1f0c24e85d101a6 0x41b487df11ca 0x1f3a002c38f0d72) (w 0xed4328826b00aa 0x8b412587db0c9a 0x349c35987c90f9a 0xc1c18489330656))))) (q (q (q (q (w 0xc8c179867d0616 0xe3c00087df000a 0xda43b0821b0d72 0x1f1a002c36911d6) (w 0x174400080050e7e 0x1635c838f093a 0x1ac33d849b18c9 0x5746718c5101a2)) (q (w 0x329458b86c4845b 0xed60e587148593 0x14c224dc2b90e99 0x2fa420380270396) (w 0x92c0fe82c11156 0x1b1c50f811b023a 0x268c6528b4b0d8a 0x35a4422869505fa))) (q (q (w 0xda445b83af0a36 0x43ec88130476 0xe3c24e85d1105a 0xe5a203c0050d72) (w 0x18a4362451b95f6 0x6e40e581c716f6 0xc1c19180d30d7e 0x86c28d816f1116)) (q (w 0x174441688b7075e 0x43ec8369093a 0x71e002838f0d72 0xbf42a0cb13104d) (w 0x22dc1d781c7108a 0xe3c24e840706d2 0x1dfa002c0050d72 0x71e11d82310482)))) (q (q (q (w 0xebe21986a91521 0x28aa203c6c11791 0x2641fe46298906 0x26f611887ea8ec3) (w 0x314a4ecc5fb137d 0x27942cb49dd81f6 0x277e37485db0c1e 0x90c50ac6e91769)) (q (w 0x28860c4803a942f 0x289e63286a9002d 0x1e7a4a6c02b1299 0x61c0c0806702ba) (w 0x80c1294a298112 0x113c6534a5f8682 0x1322532c1850302 0x2d52264c7fd01fe))) (q (q (w 0x63439a4a698372 0x91e1238a3c94e3 0x1fc2027c04f0169 0xed205ac69d0d3e) (w 0x185c22e43b58372 0x1a4c332840888bb 0x288451244098d22 0x1fc65ce839711ba)) (q (w 0x28860e080e50281 0xc6251ecb850659 0x2a1e06f8a8185f6 0x8d2548c44f1acd) (w 0x183c63c42358612 0x2a862c28b409533 0x2772557c68919f5 0xfc06349dd820e)))))) (q (q (q (q (q (w 0x2af63718cca818f 0x1822565c4e91789 0x1a244e746098d12 0x2b5e22a8b5a939f) (w 0x2d8a573c6e915d1 0x116c2344aef8dd2 0x2bde34d8c2a88d3 0x2a5a57fc69b199d)) (q (w 0x3cc52c4b038dd6 0x12ae11184aa94b3 0xe5c1ca809d14e1 0x63c4d4832c94e3) (w 0x297c652418f8326 0xcb20c9c2fd0d2a 0x297e0c48b1d0cce 0x24ce2fd821b1265))) (q (q (w 0x2c2e00780191659 0x132589cb8d143d 0x85c2c14b178e16 0x1d1c3cc45f78bee) (w 0xb042f581930c5a 0xbf465289ab0d8a 0x1d1e6c4866e8327 0x1f324dec2411379)) (q (w 0x2b3258fc1150206 0x4443e64b2d8c2a 0x335c2574b318202 0x2d0601c83a49667) (w 0x2e025aac6e911b1 0x1774094c9550252 0x344c1984b5b8792 0xe925b2c1251626)))) (q (q (q (w 0x2dc62578cb50202 0x287a5c6ccb5186d 0x2a4425b4b9197ea 0x1a545d989a2972b) (w 0x404088801a9733 0x2ece08881869737 0x2e425b8cb710961 0x1aac66b4b91824a)) (q (w 0x454081801a9783 0x2f3e3088596978b 0x2fae389877108dd 0x23ea5faca910969) (w 0x18442cf4c09860e 0x135c066850a9837 0x30ae18783a6983b 0xbf450f4c2d9222))) (q (q (w 0x1a7434f8b32986f 0x36446164b338cf6 0x19fc2bf8b8c985b 0x12bc1e18cd49873) (w 0x14945e14c49996a 0x19e42bd8ccc9897 0x90c2cd8b810ce6 0x23f2628c3c90bba)) (q (w 0x3412629c09905ae 0x93c5114c5989b6 0x3176195832d04a2 0xe3c00080050fa9) (w 0x243e64c658d72 0x1d440ea4c798022 0xa6c63341d585b6 0x5cc4fd42db93f2))))) (q (q (q (q (w 0x2cba3a8c3b313d6 0xfe46808beb01de 0xb5c68c871d0e16 0x7141d985cb05b6) (w 0xa5414b42db836e 0x26ac2b685c5072a 0x1f1434a82fd0326 0x1f7c5778ae70f92)) (q (w 0x2cb435b429798ca 0x1fc435d49f98d66 0x35ec3a64b2d97aa 0xe541cb81c5036e) (w 0xae40ea41c597aa 0x75604e86c5163a 0x2c761b48b2d052d 0xb6e1cb875105b5))) (q (q (w 0x1d461cb81b312dd 0xb6e1ca8bd505b5 0x208a4b7c6950325 0x1d42597c33714ee) (w 0xf9c41547518dd2 0x1d445974c679062 0xa5c632854d05b6 0xda40e28b1d06d2)) (q (w 0xe5c52f8d36838b 0x31942a6829797aa 0x1cd216dc1c506d2 0x75452f8667149e) (w 0x2f541ca8397013a 0xda4632854d05b6 0x16ac3a341c5838a 0x1ca44d18ca50d8a)))) (q (q (q (w 0xe5c16b81b71a32 0x25bc17e8695072a 0x22f44478aef108e 0x6de0e28c6506d2) (w 0x6dc40a8ae71179 0x20520dbc1c518ca 0x22f43748ae9052e 0x31942a681c5036e)) (q (w 0x1fc441441b786d2 0x1f541b48883066e 0x306a0eac1b7038b 0x88c18e4297878a) (w 0x23843e442db81e6 0x86c50b87c716c6 0x75463286e9142a 0x1a7c5aa45ab8fbe))) (q (q (w 0x16ac1b48b2c8e6b 0x1d462ec8a968e8f 0x1f56374894913bd 0x1d1e3a381d518ca) (w 0x1df24a4cb0514b9 0x18c69d477d889e 0x25be0c2818100d6 0x1fac1418067055d)) (q (w 0xabe0448b4918ee 0x13245a4816112dd 0x285604483070f7e 0xc8a24dcb210935) (w 0x95410c4a178462 0x95611d83228433 0x126e362849b0d8d 0x14c620485310d8d)))))))))) (q (q (q (q (w 0x3482527caef0009 0x260a52ecb0114d2 0x2f5457388030d2a 0x14c65ea85309307) (w 0x297e18182711355 0x14c409c80e91479 0xb5c5ea8ae7876a 0x2740dc854d1306)) (q (w 0xda41ca8005072e 0x16324c1ca4f0eaa 0x28a44004a4f8f52 0x25364a689da9453) (w 0x29a41ce80991459 0xbe4015894d17ca 0x3ac4ed8ad5135a 0x25364c188971066))) (q (q (w 0x295c2198607055d 0x2244f484c9142a 0x2b9a157c7fd0476 0x1534157881905ae) (w 0xe5404e8897000a 0xe5c0e081b90366 0x126a157c98306d2 0x253407582d70812)) (q (w 0x7040dc82af1066 0xda41ca8397013a 0x260c44b80050a9a 0xc0c56d8342855f) (w 0x36407486fb0e5e 0xae42988a69076a 0x212c34a86c50d8e 0x260c44b80050a9a)))) (q (q (q (w 0x7041ca809d055e 0xabe1b483970372 0xa8414f802500bd 0x17e0878d72804b) (w 0x24f214fc5091241 0x126e4458303839e 0x14c622b8bd1110d 0x1b5c2b2863b005d)) (q (w 0x221c48e492188ea 0x260e0c58b36929b 0x1b6a298c4590a61 0x1a9c4254a158c6e) (w 0x304c4574a2d8d36 0x28b4371898b15b7 0x2bbe60888b695cf 0x13cc14089e109a5))) (q (w 0x16642cf867f078a 0x90c2ed8a9913ee 0x22f2580c427026e 0x2c063448b011822) (w 0x18dc2bd825b1329 0x2abc5ab82d50c76 0x29b41ad8b49073a 0x9958bb6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(2,123153825833025),(3,222653386473476),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(18,663568504858214719061443706896),(22,70125667490451823923609733),(23,1013405584475791494),(29,23576451838467167586861077),(39,62870636594534725597626501),(45,900803498022609028),(47,815249400700051589),(61,1824000733125787664),(68,102815948365981),(69,27490341003283),(70,95668115996806),(73,1026922973514604573),(80,436899745752399889),(86,8560230599291517042833),(89,633901773896649346618704527575),(90,1139548708125507612),(98,46730989215763),(99,1022435876964417687),(102,10403119255),(123,25388696716618210033680388),(147,1130529414847094932),(148,4706086069875033720018330048471174),(153,86871620378770),(154,117658348617879),(159,3557007385),(172,53332018634781),(180,860289793879400594),(199,69823149367323),(201,572024229730959419),(208,1324114368627269669),(219,8412670130557251231768),(226,954832945628586008),(227,99516876472364),(233,139103724937397),(234,1026937271796375576),(237,869299743993495686),(258,1139539913710534820),(262,1053968771944571045),(266,15906586797),(268,8338730058269066559651),(278,4543735176716909648072957469294739),(282,959366238043398301),(283,1058471818326024355),(291,842272647731642501),(294,454914145604149284),(298,99517749108884),(301,126455515504802),(303,139103590695093),(304,25390246441303525124358148),(305,959382729979379844),(314,32038231518424479794610180),(315,737829794609565677363315097612),(320,15436677319),(327,60480052568134),(328,6862981524623493144709),(331,1044961021390299300),(335,122606016749714),(337,97318390186118),(338,125908511531209),(343,69824693149721),(356,609136625549358389139276808251),(365,46732801318917),(367,106114751643782),(372,1153045214564901065),(376,1153051260939215024),(385,53331616079897),(423,104466155389082),(426,9445881511203122495678),(440,1783468337620541456),(443,69825498406943),(466,887298196832829572),(467,109412279795844),(468,950348591616016516),(469,1022406185653944452),(471,71031402507378471101235346),(474,14462598670296438546457),(477,17181941965),(480,16980418741),(489,69218567076679453313663109),(491,954875284611965060),(492,1026932878649892996),(493,1067478470241067140),(496,38387896264766051968630826),(497,179227241021511),(498,179227241136199),(500,14362935495),(501,15436792007),(502,99517815881786),(515,314468205850253739165141688342),(516,38387933104198907553087508),(518,8449581680390435315910),(528,1824016129241759820),(529,9076798001594171441305),(530,923326993851793540),(533,31435871780660140518457367),(534,15089873544343584096289),(535,986377388634980484),(536,1058434982672908420),(538,128657491853447),(541,123155570753588),(558,140754468429997),(559,102816485318804),(560,17114833132),(561,69218973125754596474650758),(564,274854729019146898384798203934),(566,1513254010118275088),(567,1513262256791060496),(572,633902377437122854559646220422),(575,1008921229187940496),(583,14647120165776485146642),(589,123150604443673),(591,3837377677628765667349),(597,1967586869847340681245629293510674),(612,1135006622772535324),(615,999917878962077846),(618,38387305910397901178519568),(630,68916741679864737452097736),(653,1008892082800541721),(661,119687567279481713177509904),(663,32040113293504825300361261),(664,14361993295),(665,12913288357932669026334),(666,12913288357382577635358),(672,38385793128749674384433189),(674,1008928926708973726),(675,1144037465621479582),(676,1144037465621446814),(677,1144036915530088606),(698,31133492715770148257153028),(702,1148547113166889158),(705,1053968771944571042),(707,9408979015304679530630),(718,69825498669118),(725,954846692409614360),(733,1071984270166769830),(735,1071983719337238694),(744,9371954912322101698613),(754,75564763609927145485369478),(755,549500184615862322),(759,9445800448059164459184),(760,1067482317055287474),(762,131403183644834),(763,126459139874987),(772,1148544913673740454),(773,7859155246946811166852),(777,9445777926760881848493),(782,27204004159657835187290116),(783,8560320691627646886052),(788,463922444504834121),(790,1648378493627318318),(791,1648386740300103726),(798,16980123821),(799,77380661420849021597499567),(800,1148545463832297647),(801,1144045712696983726),(854,85772175048732),(861,16912687156),(863,8523358240),(870,636378257737113098487508181126),(875,1153061708313116862),(876,463918595274424345),(889,3689546993468761587716),(890,1751958535203831884),(891,216056316706820),(892,27202085455049552476389380),(893,218255339962372),(894,220454363217924),(895,1806001730732277836),(896,1783468336479453200),(897,224852409729028),(898,1842015131635269648),(901,3252489),(902,3350793),(903,193141617416327579002919297028),(904,3219725),(905,1751943139087859728),(906,1765453937969971216),(907,14757800630218742456338),(908,1805986334616305680),(909,7084324398970008150066),(910,3763523139640452431888),(912,118211795427476),(913,3252501),(915,1351733),(916,3252503),(918,118761551200339),(919,3219739),(922,139103590686939),(925,3252517),(926,499958389288804420),(927,69825498456089),(928,1582159185540033100762893500227593),(929,3252519),(931,116556755902488),(932,3219755),(933,33549388792942766262992900),(934,2877912777172151681040),(936,140754468774089),(937,102264849563706),(938,69823350677529),(939,89070240825423),(941,3252549),(942,2656484278898184495108),(943,3252551),(944,3837283095438648811537),(946,1139540462392606868),(947,4095654622005155168302),(948,1783483732595425356),(949,141304223744096),(950,3187055),(951,1837526928123871308),(955,3219805),(956,1769972933713313868),(957,139104999809197),(958,116561655931021),(959,774708206148550700),(964,1144003375592931454),(967,1026909785281298532),(970,729668911339962396),(973,1035916984536039526),(974,963859390498111574),(975,810737003167514676),(977,954852191243370580),(980,30529029805962833669799940),(982,15436439719),(985,1139532766214004890),(986,864780198695960640),(988,1126002723126517919),(998,729666712316706840),(1001,454914145604182036),(1002,16980418785),(1013,138549337931908),(1014,46733808017427),(1016,572000037992120373),(1027,1153060605713186860),(1030,10404346509172259651611),(1040,7859042639913562456196),(1043,4362559536),(1052,837758600931737658),(1053,116558500888628),(1055,16980476091),(1063,32439150026777),(1066,65300272639490241651902877536354508816),(1074,1053962173800874068),(1075,8080516166485946712196),(1076,4161183766),(1077,117111143162004),(1078,47832916992025),(1079,7859155234852317593747),(1080,135802438246554),(1081,549497985189953586),(1082,120409074008211),(1085,117658012532788),(1086,8486529204583670816820),(1088,139105066270805),(1090,9224358409844088791102),(1092,8052418699641302172941567645597700),(1094,619040748924423076706566578330),(1096,1139541013557887076),(1098,3579091706258489786385),(1100,3579051173862111911956),(1102,815246650847215749),(1103,9371954912322101182517),(1105,454910295165779973),(1123,1031443076219551945),(1124,436893149487693853),(1125,51682885484566),(1126,53332152950815),(1127,47834259308569),(1128,1153052362330136749),(1129,1153052362061652113),(1130,32039854985043495507607556),(1131,105565935583377),(1132,140754468946149),(1133,3557064724),(1134,434196),(1135,139105000005837),(1136,3959857188),(1137,1062977069368344687),(1138,53330676531229),(1139,9224480046622621261971),(1140,1153045214564450449),(1141,53330676531225),(1142,71335257271255916770336908),(1143,3959857172),(1144,1153027620231028896),(1145,905320293131681831),(1146,1067470223769706644),(1147,55528894382125),(1148,11073396786),(1149,959366238378950813),(1150,23576710020813959689478148),(1151,75318694191126),(1152,1013405584475758726),(1153,9076798002144061595846),(1154,9076798002144061595798),(1155,139105067114622),(1156,35737349365785),(1157,572010485164728352),(1158,1108016365720871078),(1159,1139536614974365860),(1160,9335160511064274591922),(1161,436900846606229533),(1162,9076770979996407218326),(1163,8523358256),(1164,140754603188460),(1165,8560320693827207323812),(1166,32039854985043496313012240),(1167,69827176415291),(1168,633902377437149878357507416198),(1169,1153052362061512897),(1170,9335065929974407504032),(1171,959382183109361805),(1172,567045152502920110435027959940),(1173,954858789118541908),(1174,56631627382820),(1175,98966314680372),(1176,10268180532),(1177,1139510221460054053),(1178,436895897662758932),(1179,11878793260),(1180,9408839395470833500310),(1181,8707908161613006905520),(1182,6510207008),(1183,68010047216041584393093256),(1184,574473094970082794893887996036),(1185,120411020501140),(1186,140754468946093),(1187,53199119402182096639008866),(1188,5192881236359517492391724896026800),(1189,4161183782),(1190,529870376669163829950157144080),(1191,574469467638996418572978274436),(1192,1139515171880190106),(1193,8560081979953923776648),(1194,8560320698775009566884),(1195,8412580045369423429668),(1196,986391134744920196),(1197,8523368657784919367830),(1198,544517586435401577992574348370583384113170),(1199,42208120937321059761590064915854639254),(1200,572010485097168925),(1201,140754468946029),(1202,76473302901278406086074432),(1203,99517413482644),(1204,139103724937412),(1205,628947897159993720095179522198),(1206,1148524020670529670),(1207,56523849887083212051742854),(1208,3837377681477190885412),(1209,139105066459262),(1210,4058752127208773902383),(1211,572024229395619902),(1212,9298113829601494147092),(1213,986391133268639884),(1214,16845856894),(1215,68010047053911997807755400),(1216,118761685950612),(1217,34636696854548),(1218,842270997188452415),(1219,127006143783075),(1220,454910296507981844),(1221,9445881521098324631742),(1222,6778429485),(1223,29139474128901),(1224,815242252465094680),(1225,1148522920890466438),(1226,2843688055492023359058316410612411020314091540),(1227,70124191539250145991589913),(1228,619044377030187124733630783666),(1229,8523395679382683590806),(1230,1139540463466348708),(1231,8707908163813708046537),(1232,140754467373100),(1233,8523309078),(1234,1153061707910348975),(1235,1157564206682996820),(1236,69825297104947),(1237,571991241496346666),(1238,46733808017428),(1239,468414498119122961),(1240,51682885672982),(1241,139653010940059),(1242,499958389490360388),(1243,35738288791561),(1244,414377897445457925),(1245,67103352950441143751065734),(1246,138550613155986),(1247,59380540940324),(1248,9408879932814141145254),(1249,8449581680390569140357),(1250,11879563398),(1251,120411020501188),(1252,10805059646),(1253,9076811514592278274246),(1254,1108014716520554694),(1255,9408879932815281692806),(1256,1044961022799683717),(1257,1040457422299799716),(1258,120410819035284),(1259,797232802361991302),(1260,130299040931876),(1261,46732801245209),(1262,729669461565677620),(1263,139103590686916),(1264,83015275585556),(1265,8560320698774203957381),(1266,140754468831459),(1267,1130521718265848009),(1268,112711553024157),(1269,454911396825079828),(1270,3837377677627759034388),(1271,382835108740366361),(1272,572010485164548127),(1273,436884899660742676),(1274,3579096243393221804052),(1275,129757876101284),(1276,140754468143128),(1277,50583374045252),(1278,35738288889881),(1279,53330676506649),(1280,50583374045204),(1281,53330676416541),(1282,9371761210252748922942),(1283,4362559520),(1284,35738087735334),(1285,4362559526),(1286,9334975835989278490781),(1287,1004422576154566802),(1288,77380513734289397330321568),(1289,55529297059885),(1290,9408965512754148131006),(1291,99517749026964),(1292,140754468954238),(1293,47830903496724),(1294,463926292795432998),(1295,47832916967449),(1296,382841704400756758),(1297,23575750736076182955098116),(1298,434212),(1299,8043699253277296402579),(1300,56523923615512711330693164),(1301,463922444504809545),(1302,17114816570),(1303,7969952814327443783828),(1304,74357129229059452648472713),(1305,3837359656632313847816),(1306,118211795820692),(1307,29140413816857),(1308,3557081110),(1309,16980590701),(1310,216058195787780),(1311,8265100721706826399892),(1312,3984965149813551734804),(1313,8043699254927503499411),(1314,140754468946125),(1315,9408965504506401276067),(1316,1148545463832297670),(1317,13745237680136),(1318,713079154663467799570886598672),(1319,2109620689871418346621656369348612),(1320,12819161138),(1321,213857293451268),(1322,53332421566534),(1323,842261101785809043),(1324,1769961386357833749),(1325,842269898952695948),(1326,980486897386778786308576092185),(1327,571991241496305699),(1328,837765198806908986),(1329,140203236565190),(1330,7268791870499469820036),(1331,47834460635158),(1332,14610172622886114959385),(1333,4685909886771397091381),(1334,129208187396260),(1335,15772459172),(1336,237713202408993703785947955224),(1337,9076798002144061104275),(1338,8560262142083443769353),(1339,5704687645),(1340,1153027620231053345),(1341,9445881510651353235601),(1342,463042169349179571497212215443),(1343,1044931879700324389),(1344,3556933651),(1345,127558718357677),(1346,1071983720276877478),(1347,5704687635),(1348,75566940577960761782386868),(1349,7969885235041178214486),(1350,9408902454662783312048),(1351,923325895078477957),(1352,125357748953229),(1353,9224480046622017118371),(1354,1044961020786090148),(1355,140754468798693),(1356,15906676954),(1357,986392784549593245),(1358,1126004372998037667),(1359,1153061707440644297),(1360,15906676780),(1361,1148545463832068262),(1362,3837377677628564643910),(1363,9408965512754617630815),(1364,9999654948),(1365,1013416031782543520),(1366,46733204037657),(1368,51682885672985),(1369,8781695141208057897161),(1370,9445881507353825304736),(1371,999919527893885082),(1372,47834460635161),(1373,3286111874179291240596150509764612),(1374,1148547662855545033),(1375,138003206545556),(1376,6494033130150792765585),(1377,633902378359595103555808649241),(1378,274853519650510833349640429611),(1379,1139515171880214682),(1380,1053962173263855674),(1381,959382182840967301),(1382,1139548708125474840),(1383,69825498456093),(1384,1053962173263740972),(1385,1053962173263904832),(1386,46732801359897),(1387,490950639540117548),(1388,481919248948936746),(1389,17114513494),(1390,1053962173263806516),(1391,140754468372532),(1392,50583239565331),(1393,1153045214564819104),(1394,139104127500332),(1395,1148541612788990010),(1396,17181941933),(1397,3837377677628094578708),(1398,463926291855884326),(1399,140204511592544),(1400,3763460089245669244944),(1401,38387305919409498815537198),(1402,15053020599040051159118),(1403,139105067008126),(1404,572010484828979259),(1405,1008892082800304153),(1406,572010484829003835),(1407,17114833089),(1408,347129557178017640869169651885505706663956),(1409,139103792046273),(1411,571992890763616281),(1412,16980467941),(1413,619044377214654560520776073350),(1414,1062976521022054601),(1415,53332421550100),(1416,7822230224806176006290),(1417,572017631654559769),(1418,69825297129531),(1419,1787968635558502404),(1420,8523825231),(1421,28713242729567838944813060),(1423,7859128216003466666008),(1425,139105000005805),(1426,141304223744064),(1427,141304223498319),(1428,35738087579673),(1429,162180246945796),(1432,7859042644861767557144),(1433,1139548709803720917),(1434,549473243359518746),(1436,1126021967331369107),(1437,1765480878152605712),(1438,53330676416537),(1439,1139541008322428956),(1440,887299847174111366),(1441,1139541012483932224),(1442,139105067180132),(1443,1139548708125802560),(1444,138554170360012),(1445,3959676953),(1446,35738288906265),(1447,1040423333747884166),(1448,15053097153635639844884),(1449,1062975419295498403),(1450,139105000005857),(1451,1148542164492017842),(1452,564532698138107373520033136656),(1453,69218973125754595333841030),(1454,4686022466315714117658),(1455,69827176546363),(1456,9076798001593969721415),(1457,17181941947),(1458,70126220825193096992505881),(1459,486447590608248900),(1460,549493036313624595),(1461,549493036313698323),(1462,815240603533221972),(1463,53332488216599),(1464,7969952822022750052486),(1465,69825498636347),(1466,69217681669002059599462444),(1467,3984965149814021595204),(1468,572024230268117079),(1469,69827176415297),(1470,1022435876964696212),(1471,77078097811945552831226054),(1472,70126147119328882098208916),(1473,959369537115160729),(1474,26374201348),(1475,32040113316027771239383056),(1476,1058448727910678691),(1477,32039744327098153717481476),(1478,7969952822024025161862),(1479,633901773896604302375019757768),(1480,47833453936665),(1481,8412688192243150454984),(1482,8412688192242478907533),(1483,8560302678878136598664),(1484,534855084482621869633850294331),(1485,8265100700813488201824),(1486,69823350874134),(1487,128654404575399),(1488,1126004372997906579),(1489,454892702778163205),(1490,53330676531231),(1491,6510092319),(1492,7859258841836089974932),(1493,139103590695076),(1494,76473782494103576826388628),(1495,140754468774014),(1496,118761551454356),(1497,959354692097376389),(1498,140754468774052),(1499,436896994557108244),(1500,17181941979),(1501,140754468421690),(1502,4058752127208774099017),(1503,5704687641),(1504,9261319493223376789691),(1505,51682885484569),(1506,8265100711259184210016),(1507,9224480051571229081778),(1508,4058752127208035762198),(1509,38387933023129164310626320),(1510,118761685950660),(1511,1044961022799618244),(1512,51682885673030),(1513,74356907868128918665101461),(1514,8523472958),(1515,16980590825),(1516,499958389087551538),(1517,972894631593680946),(1518,468430992672432175),(1519,117112082432069),(1520,314468809833471633321965903888),(1521,486445941139087396),(1522,193134666092882810383789850628),(1523,53330676506653),(1524,1918659562392644632580),(1525,29017208394613596604317712),(1526,1112507869512106132),(1527,125909316518055),(1528,1026932878649893029),(1529,972894631594729629),(1530,8412674679794329354381),(1531,16845996219),(1532,463918595274227737),(1533,463922444504735766),(1534,1582159184633301842561574841221124),(1535,1153052360450842800),(1536,53332622319625),(1537,1153061709118496927),(1538,1148555359906701527),(1539,15504023725),(1540,959369537115160733),(1541,129208120172745),(1542,16980590797),(1543,386269332112014665571836854288),(1544,17114833146),(1545,2089213),(1546,91882088771732427979923472),(1547,14647169687227289714692),(1548,468429891147571236),(1549,1044961021390258340),(1550,619044376771937212400836067480),(1551,8412728725739509743816),(1552,140204712976574),(1553,69823350923296),(1554,954846687443263509),(1555,123709488275604),(1556,74357719596934553291792550),(1557,896319142197739652),(1558,626472017339722409824876978308),(1559,7084364974254185283648),(1560,118479416344720867435331600),(1561,9445881521099733713071),(1562,139104998948908),(1563,47832917041177),(1564,8523418197930777419910),(1565,631424986976067842369496899746),(1566,1144013822228578430),(1567,572024229798092847),(1568,14646953510047129419780),(1569,117111142932627),(1570,1044961021926809733),(1571,950359038251647110),(1572,8634058129976388632777),(1573,572010484828979225),(1574,262473817026211141840735059986),(1575,3837359656632179630088),(1576,69218973125754596474896518),(1577,193140409191569816914415919108),(1578,436899746289295377),(1579,1108016365787996323),(1580,968391031363379357),(1581,1112518865903722669),(1582,31132717826402866304253956),(1583,486445391383437348),(1584,1144042962843959422),(1585,3837377684774920298501),(1586,1008922873286893592),(1587,7416487432919978786868),(1588,9224435015574619676847),(1589,130857454854279),(1590,140204578537530),(1591,71335183677956398759051412),(1592,71335072974972307956236436),(1593,999919527893885085),(1594,1031443076219478164),(1596,89070643503128),(1597,140754468946155),(1598,144128933380644872),(1600,1153052362329686181),(1601,9445881518899435651262),(1602,1652863947285708816),(1603,69827176415279),(1604,959374484917485716),(1605,17181941995),(1606,140750441922720),(1607,986391133470040204),(1608,486444290798067732),(1609,9445881513402414268592),(1610,1153052362061488304),(1611,1031441424669900933),(1612,116004651442196),(1613,140754467930197),(1614,869297544165146778),(1615,414377900465627161),(1616,139103590637741),(1617,1148522371134759059),(1618,8523309094),(1620,7527046287531403542660),(1621,1148541615004516551),(1622,999919528229429405),(1623,486445391383273517),(1624,15053110669932885622814),(1625,9076816020391130185906),(1626,118761551708293),(1627,9408947490659057287334),(1628,1582183945549855294934464673742852),(1629,81915763957782),(1630,283744370790965256),(1631,17181941886),(1632,1108004270019068039),(1633,140204713132261),(1634,2109623164542386594285947847835656),(1635,1148544913740734662),(1636,1148557008704413910),(1638,619044376439724661944037318790),(1639,140204713132225),(1640,1053968771273293926),(1641,8634058123378244501636),(1643,1053968221517553861),(1644,1053965472738410592),(1646,77379554490086765215948960),(1647,1126021967331909786),(1648,454910296507842580),(1650,70730720768154582065520804),(1651,120410818641989),(1652,9408947492308190380210),(1653,9408979023553500029150),(1654,1153061699789250623),(1655,9408970009756571443397),(1656,9445804952208547651729),(1657,1153052362330144913),(1658,783714856385847430),(1659,1053962173263577112),(1660,118211795460249),(1662,69823915664426324584898696),(1664,79792941346134117385961476),(1666,972895731307683997),(1667,999919528095211677),(1670,1134996177076560021),(1672,16980590765),(1675,69825498456095),(1679,9335119983066211582004),(1680,35737148063761),(1683,16980590821),(1684,6899798442230055862412),(1687,16980418747),(1689,1139541008321970204),(1692,47833453600787),(1694,53332622581777),(1695,32946327961800136819097604),(1697,116004785676358),(1699,887268507200036900),(1701,8449581680389965529241),(1704,314468205850267247214774861862),(1708,2576128494387741050672339195822126),(1709,5132058759698706451638407383523396),(1710,986391133470040212),(1711,137997233012798),(1716,16980074669),(1718,139103590588564),(1719,1139548709467193402),(1722,574473094970082794893888233608),(1728,9335119974269716103252),(1729,8191327264457341788313),(1730,75565907348601459046580370),(1732,10256772556582583205911),(1734,553999935549767716),(1736,9335160513813053661347),(1737,1220661),(1738,9335119977568653639776),(1739,1787958192144408580),(1740,842269349196890252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c4ca86dd1769 0x304c45e4995860e 0x73c24e8b01132a 0xfdc520499595de) (w 0x17f429a855708da 0x24743a687870ee2 0x2c3c04c87190e26 0x73c157839d028e)) (q (w 0x1e1e28987d287ef 0x2bbc4ca83f787ee 0x20ba3e9c36706ca 0x20b436e83f7175e) (w 0xd9415787d31066 0x291456443f786ce 0x1b54369853f0c66 0x1a241fb884b0dba))) (q (q (w 0xfde1ad8ae7145a 0x328c3e9c9bd0645 0x304418387fd132b 0xeec56e4a4586b6) (w 0x1b54369853f0c66 0x39452288330dba 0x28b424d83f701a6 0xd6c56d868915ce)) (q (w 0xfdc608884a87ef 0x14540bb43f7945a 0x126e29f8cac82ef 0xfda522c0171615) (w 0x28b456143f786ba 0x147c4904aaf86ba 0x13245c480191362 0xd443d689bd0646)))) (q (q (q (w 0xd6c0b78ca31536 0xc1c51681250f7e 0x2abc343835d1096 0x132451087fc8993) (w 0x2652264c1250dc6 0x28844f987fd01a6 0xc1c092835b116e 0x1326264835d1096)) (q (w 0x20ca490c3df10fd 0x29121fbc3f70992 0xabc64d44c9886a 0x1b7c5b149958dba) (w 0x288604c88fc93e7 0x1a121fbc99507ed 0x2efc1fb4a458b06 0x115c22c8bd087ef))) (q (q (w 0x2b0e36e8ae8955f 0x231256dcbbf1069 0x2ba61fb82af1936 0x23141ae883f1099) (w 0x3182577c3f7055e 0xc1c54d85f10c2a 0x1ffc1ad835d109a 0xfdc15788c515de)) (q (w 0x53c0bb876a95df 0xd6c1ae884d158e 0x7041fb82af118a 0x2b6c5748aef01ca) (w 0x22da0bbc3f7055e 0x5dc1cb81cf15ce 0x14ec01788e887ef 0x1efc45788b71326))))) (q (q (q (q (w 0x5dc1cb81cf070e 0x5dc475402f8ffa 0x73c37188b691d3 0xfdc0bb802f072e) (w 0x2b8c66f8ac8805f 0x1a2429d86d10c66 0x69c46b8a6087ef 0x30141fb898b05a2)) (q (w 0x21141cb81b30dc6 0x5dc1c7884311d2 0x1b8c571402f805e 0x211429d83970366) (w 0x1a9c63688eb1086 0x1292017c177005e 0xd0c0aa880d09fa 0xed4382872f16a2))) (q (q (w 0x47409c82b50396 0xcac5a58397072a 0x225c17e8177065a 0x21541da402f805e) (w 0xad40dc81cb039e 0xcc41cb839505fe 0x4940bb89b1143e 0x195a017c02f112e)) (q (w 0x14ca0d3c6110bb2 0x11c62e43b5832e 0x5dc1cb43f78092 0x13f6075898882ef) (w 0x1b8c23b853b19b9 0x20363718a9e8e5f 0x224242ac6df1935 0x265401749898c0a)))) (q (q (q (w 0x125c29f8c1c805f 0xfde1fb81469317 0xbe01781c102ed 0x30ca0bbc47b05e1) (w 0x152a178c08d1326 0x1dac64d45078a0e 0xabc01788c511d2 0xabe36e8944805f)) (q (w 0x23a60c280a70301 0x144c28684a1149d 0x2656010804c928b 0x2dfa4d8c229182d) (w 0x89462f4a9f89b2 0xe1c14683569593 0x2b8e34d8cc295b7 0x2f3a573c6750969))) (q (q (w 0xf2454a4ae999ae 0x2ad2577c5df047e 0x14fc3d94ab589b2 0x20417182909603) (w 0x5fa148c19d03f2 0xb8e0668133033e 0x1982116c30f0459 0xbc4534b058c22)) (q (w 0x11f45a786089617 0x20342af819f0502 0x1a246608a9f156a 0x136429d84911272) (w 0x24e616b83948c13 0x2a7e17e835d143d 0x2ad61c781370675 0x93c262848b0df5)))))) (q (q (q (q (q (w 0x92c4e088c107be 0x2e141f7832f07d2 0xd9c38087151442 0xb6416b801f06b6) (w 0xe740a28141072e 0x27064578125112e 0x212c6048ca31379 0x94a58ec35b06ba)) (q (w 0x158c3a184e51242 0xb5c17f851f14d2 0x2e4450f83311196 0x7043fe8b1d072a) (w 0x49444b89c10366 0x20645858609115e 0x28941b28bfc8e87 0x72c18c80e710da))) (q (q (w 0x182445789c10372 0x20643a1883305ea 0x306a0dccb0b112e 0xa7c1ac47439332) (w 0x3482490c015042e 0xd9c5a641cb8396 0x90c2ed87429333 0x1a142f986370b06)) (q (w 0x248426486890922 0x1b5434286330a7e 0x212c51683070da6 0x1a241ad835d163a) (w 0x28922c1c3970922 0xb5c06b89990956 0x20cc17a839d0632 0xd522f9c1cf112e)))) (q (q (q (w 0xfa412788c10baa 0x35419783ef0dee 0x7c3fe8b851442 0x50438a835b163a) (w 0xb5c4668397028a 0x49444b81cb073a 0x73c2f98583115e 0x2c2c0dc8819116e)) (q (w 0x116c642862e8373 0x147c51686da8b07 0xe5c2aa835b06ba 0x1fac1858b568be7) (w 0x15dc4fb89d11532 0x1a2431b8c570486 0xeb45b347438baa 0x11b41f785cb147e))) (q (q (w 0x147c29785570bfa 0x1b6c2878517199a 0x212c51687fd060e 0xd6c1ae8b1d0ee2) (w 0x17cc4cc83970e26 0x4dc1ce81cb05ae 0x22dc0e787bf112e 0x315c3a188bd0be7)) (q (w 0x206437185d50c6e 0x18cc52247438d12 0x1b2e45e85f30d96 0x188c0668b610b5d) (w 0x248410b86db06b2 0x1a2409b86cb0d0a 0x22f42e2856d0922 0x212c1ad8b1d1182))))) (q (q (q (q (w 0x73c1cb835d145a 0xd744258307116e 0x73c3a18819072e 0x93c1974359916e) (w 0x3540708b850df6 0x1b2e4578125176e 0x1d0e24884d917e5 0x1c5438086cb0ff9)) (q (w 0x225c4cc8b1d06b2 0x20641ce82d705b2 0x1b8c45b81cf072e 0x229c34388c106b3) (w 0x1b2e121823b005e 0x8ec0178359114d 0x18dc2f943598486 0x22f411d88190462))) (q (q (w 0x1b2c01788a70486 0xd6637183591182 0x16ca0c5c18b1979 0x2f1a2f9c3df0b92) (w 0x17143c746cb8d46 0x8e41d4478f8f36 0x33a467786849243 0x9244904999896a)) (q (w 0x205449688169243 0x6e61ac81b89383 0x1a9c5d0815d15b5 0x288619b87de86b3) (w 0x25144b841b98372 0x172c4f680df01e6 0x1a7c0b649458766 0x2d0419149718d42)))) (q (q (q (w 0x1a2c6c88ccd096a 0x176c3094a2d860e 0x8b6080822c8c27 0x130c260812b15e1) (w 0x2b6e26c8bcc948b 0x32da203c407098d 0x2c862ea8b1d8d0e 0x1b12592cb25197d)) (q (w 0xaf61ba8341057a 0xdd650c869b0ba1 0x61a2e8c30b04a9 0x19c44e83070522) (w 0x17443e6405f80be 0x64a02fc23500be 0x64e1ae8695125a 0x6e63f08c130371))) (q (q (w 0x64c3e4815d14c9 0xeb412187db0372 0x125447d84b50436 0x64e3e5800b0616) (w 0x6e611c857b1755 0xc8a11ac53919d5 0x2b32148c3071322 0x17464ce8d270c36)) (q (w 0x349a44ec68104bd 0x1f7c10d8bab0cf2 0xda417985409323 0x1f0c60488fb0f92) (w 0x15346328acf0436 0x8944c887da8a83 0x2f8a2a0c5410f8e 0x1f6c2fd85410b96))))))) (q (q (q (q (q (q (w 0x35a469386b50f8a 0x1f243e787df0d42 0x26463ec87d114d6 0x17a4cecacf0f85) (w 0x335c2e8405f8226 0x35b4584869f0642 0x25c435a43219a4e 0x6140c385fb033a)) (q (w 0x64c1d68a910b22 0x2b3c3e18113147e 0x150419087db0b96 0x1f3c3ec838f0f8a) (w 0x1f7c2d589910f8e 0x17c47287c28327 0x64c6b487c906c6 0xe3c4c887c70fbe))) (q (q (w 0x1f5a02fc7d90b56 0x1a844f387c915fa 0x1f0a0c9c5ab159a 0x2bf447287d718b2) (w 0xa42190c5ab06c6 0x21d44ce85ab0226 0x1ad430a860519ee 0x17c3ec81931a22)) (q (w 0x17c3ec83210f92 0x1494263405f8fbe 0xda43e887f08327 0x98a02fc05f0f8e) (w 0x274c46389d10466 0x2243e242638aee 0xc8623d865e8523 0x131a23dc6a91781)))) (q (q (q (w 0x4945c88bc919da 0x174630689648a83 0x2fea463c0e3176d 0x1a545af49658a3e) (w 0x26461b98b9892e3 0x2f924f3c74504a5 0x19d42644a19804e 0x2cb64a184b114cb)) (q (w 0x5c1d283a9095d 0x2cbe21a8019001e 0x1dac2728af70d65 0x8cc1d34af78a9a) (w 0x2d6c2ee8d4b13a2 0x18fe351863e966f 0x2d361e583c319a5 0x1b1405c81fd0e95))) (q (q (w 0x1d2e4d18ca51356 0x2d3e15e802706e6 0x1d2e15e80270e95 0xcbc19581950259) (w 0x2d463708b62825b 0x6144b7806712b1 0x4bc269496f82c2 0x1424507412f8932)) (q (w 0x272c29f8000941f 0x2a024e5c497099a 0x1a1c3654a8181ae 0x17241ef854096bf) (w 0xc2411888fa8a83 0x1fc61b487f096c3 0x1d040a348939126 0xdb41b582f9063a))))) (q (q (q (q (w 0x38c4fe8319073a 0x1844007436b8382 0x322c5a647418c06 0xba637482e90a6e) (w 0x284426981b313c1 0x2e3c1408c1f0ce2 0x12443de86e905d2 0x4343ee80d315b6)) (q (w 0x2d52174c585184e 0xba617488bb1666 0x13c24f0c0671765 0x61c507855d09ae) (w 0xcc140818505c6 0x1acc435879b0796 0x19f4341830b171a 0x30240898b610cee))) (q (q (w 0x4dc01788a511f6 0xb8e460885f0f7a 0xb8c2aec3370fb9 0x229401787dc85c7) (w 0xea083c113020e 0x1aca3cdc35d174e 0x1a243694a118dda 0x2d5630786b69667)) (q (w 0x5025b0c6731905 0x232a0dac121036a 0x4840a08983031a 0x11dc272840c831b) (w 0x247e34a891e881b 0x136c25a887d1a8d 0x2dcc4568d050922 0x41c1898d6d1176)))) (q (q (q (w 0x217c46082e30436 0x304c46142e38666 0xb8e3fd88c105c6 0x217c2aec02f0ab9) (w 0x212417188a50666 0x217c424835d11ca 0x287c3ee42e38666 0xbf461388ad066e)) (q (w 0x21f6199885f06ba 0x287c45684d905d1 0xbf443e810d0fba 0xccc42f88c106ba) (w 0x22b43a187fa85d3 0xd7417e8a1f13fa 0x230243ec33310be 0x22b617188b50faa))) (q (q (w 0x22b40db88551185 0x22d417488a5005e 0x217c42488c105c6 0x246446142e38666) (w 0xccc42f849d036e 0x2afa0dbc5850dd2 0xba635784e7021a 0x1f7417481b71149)) (q (w 0x1f5445d41b78dd2 0x230417185fb036e 0xbc43e88a4836f 0xccc42f8849036e) (w 0xba6121859e836f 0x11a43eac4430ab1 0x1b1416085e30ece 0x148c29481cf0656)))))) (q (q (q (q (q (w 0x434a8b7b0fba 0xd7417e84611186 0x217c45a85fb1182 0x212417181b70666) (w 0xb8e2ae88a4836f 0x25ec0b080311951 0xda4461455d884e 0x1f760e486dd072e)) (q (w 0x217a424c6051181 0x6dc5b183330fba 0x136c34647dd9182 0x8341ec86dd1222) (w 0x2cb44ea8bad0072 0x2d8c35083070646 0x1f743fd420d8926 0x217c668820d020e))) (q (q (w 0x6dc41f88490666 0x230441f86151182 0x1ba445a4107836e 0x6dc4608b63020e) (w 0x41e199885f05c6 0x23040dbc6dd197d 0x224c418420d9186 0x32e2106c20d020e)) (q (w 0xe740ca80990042 0x73c0a08147072e 0x26618c82f9063a 0x4a61e484e90251) (w 0x65630786eb0d6d 0x2302171c2f7068d 0x83442f88bb032a 0x23dc31e8816868f)))) (q (q (q (w 0x20c41a3820d10be 0x41c41882f5020e 0xac18e41079182 0x352a106c0f3135a) (w 0x1a545a7434789d2 0x279449d89488fbb 0x24042b247fb8c1e 0x14e411a863b0c8e)) (q (w 0x194c3278598846b 0x3260648a0e8c8f 0x303454d85f10869 0xbc3a345f18d6a) (w 0x443a3c7a30c9f 0x10d240bc0130012 0x183c17448318926 0x1e9a424c5c305d3))) (q (q (w 0x34c086885591ba 0x124c5ed485f8e42 0xbd442f80830a8a 0x192436d487d8f4e) (w 0x12c435386750daa 0xb54530835b04d6 0x1ed41ce879b072e 0x1f402087b103c6)) (q (w 0x4400d80850106 0x6cc43e80130012 0xf401f80d3029a 0x1e9c17a83170436) (w 0x192419c81f68c93 0x34c0a6808300fa 0xbd418c803d007e 0xe845b141f78f4e))))) (q (q (q (q (w 0x1efc46e80d3029a 0x247c530803d007e 0x1494041807d010a 0x1e9c0fb87c10002) (w 0x4c00480110036 0x7de19b885f0f6e 0xfc5008a8b0aa9 0x2b0c3bf43a18086)) (q (w 0x1e6e19b88548c93 0x2400882250c91 0x25043d746498026 0x192452789450b86) (w 0x10c01e87b10f76 0x243d180f301be 0x128457180130022 0x1efc0f180010f36))) (q (q (w 0x1454289850d0f2a 0x240fb87a30036 0xcdc3d380130022 0x16bc5ec852e81bf) (w 0x2a0c08387a50aea 0xfc43dd85db14c6 0x103c3d783b307e6 0x27ec29083ad0872)) (q (w 0x1edc3da80010906 0x11943ca84cf03c6 0x156407980f10a3e 0x37c57083a10aaa) (w 0xf43d8803f0366 0x1e9c17a801b0086 0x240fb87a3066e 0x1e6a06fc0130022)))) (q (q (q (w 0xfc06f814d01a6 0x6ec0a040df807a 0x4944fa41f78242 0x333c4b543a19562) (w 0x10c01f86750cf6 0x7f455d43f38106 0x2db43d388db0042 0x122c19782bf0962)) (q (w 0x130c46584810cda 0x1e5449580970a9e 0x6341d081430282 0x240088125176e) (w 0x214041807d0026 0xe861ad8870812f 0x247c5308671110a 0x103e041807d010a))) (q (q (w 0x17ec30785890f75 0xcac331883f0b4a 0x26a436386c90f7e 0x26cc48f8a610742) (w 0x1a241d681070f82 0x1f448a8bcd0d16 0x133c28f80850106 0x1aca1d0c043007e)) (q (w 0x330433884a18dd6 0xbc3d587bf07e6 0x2400883a10f46 0x1b9436a43a18026) (w 0x1bac5b143f38f12 0xfca2bac7bf0a43 0x7e42ba88391346 0x443db812500fa)))))))) (q (q (q (q (q (q (q (w 0x20c2a2835b0012 0x4c06f8c790742 0x268c1f987aa8aeb 0x24008883906ba) (w 0x1e9a1f9c35b0026 0x1e540b580e3158e 0x20c00980090022 0x10d4306806e8c93)) (q (w 0x19240c386b508a2 0x15142ba83f30f7e 0x34c092808300fa 0x31e41d087b7012e) (w 0x24008801b01be 0x1e221f9c35b0026 0x1efc29286b30dc2 0x1e8c0178ab10f56))) (q (q (w 0x34c1f9894308a3 0x31e41d087b7012e 0x24008801b01be 0x149444043f38026) (w 0x2afc3d18ab10f7e 0x15d600980090022 0xbc3d58b510f7d 0x2b1c1c087aa8c93)) (q (w 0x5bc0b587bf072e 0x192449580f91286 0x51400f86fd0e4a 0x153c3c487a714c2) (w 0x21b417f830105fa 0x1f450f8bc31896 0x34c09280850106 0x24008801b0f6e)))) (q (q (q (w 0x12c4228416b8026 0x15d40b583f30cea 0xe843db809701a6 0x31e400480110036) (w 0x1eaa04bc01301be 0xe86017816b8666 0xfc439e85cd0f75 0x1ef42348af118d6)) (q (w 0x12245bc86230b5a 0x154426181cd0cca 0x14940c9837b1216 0x49417a832f057e) (w 0x39c5d143f390da 0x153e57f87be88a3 0x1e9c1f985758f12 0x4400d87ab0666))) (q (q (w 0x37c63c80970012 0x304c3df43f38026 0x44370c7890c93 0x73c48580130012) (w 0x24008801b07e6 0x25c00980df18f2 0x1c964d9818087e7 0x15543cdc1cf02d5)) (q (w 0x10c01f84cf0a3e 0x6c06f8c79012e 0x217e00480110026 0x134c3d18481193d) (w 0x2401f8011122a 0x1c9243ec0430026 0x217c3d3887d0d12 0x15540d981c30f2a))))) (q (q (q (q (w 0xfcc3db84cf0a3e 0x4400d8043007e 0x4c06f8c790012 0x34c42a43f3812e) (w 0x28045b6879490bf 0x4c0048011176e 0x32643d1487d81a6 0xfc008891517a6)) (q (w 0x34c02180130012 0x151c20784a4910b 0x1a245b687c11366 0x15540e188850f2a) (w 0x21f43db84cf0a3e 0x10c01f80d310be 0x24008801b0106 0x25c00980df18f2))) (q (q (w 0x1f045b98838812f 0x2400886a30d52 0x25c1f940df8026 0x10d41e184b4812f) (w 0xcba1e1c67b0d4a 0x30a433681070b5a 0x14940c986230986 0x37c1e187c116f2)) (q (w 0x10433c86710d1e 0x175c63540df824a 0x2de42d686230f7a 0x130c3368665065e) (w 0x64e09285250326 0x18dc635840b0969 0xfce04b87bd0787 0x102e4df802b0b11)))) (q (q (q (w 0x1d72207c1cd1129 0x62e4c1818b003e 0x1aa60e7816b0f4d 0x7c010814111b6) (w 0x51407386a88043 0x62c55d80210286 0xfbc1f9824f081e 0x4400d81930f12)) (q (w 0x122c24080130012 0x287c092832f057e 0x153c3d5418b8cda 0x240088789039e) (w 0x7c02643f38026 0x1c1c1f98141028a 0x1aa615f87b10e26 0x2e2a1e1c3c3012d))) (q (q (w 0x1eec4da85890886 0x2f2425a83ad0792 0x1d7633484810f62 0x1d743c783c90969) (w 0x15641e18107049e 0x5040a2801f0136 0x149c25d86a9039a 0x19b450f832f0316)) (q (w 0x1e241f781250902 0x24008801b0326 0x21243df418b8026 0xf2419782f50f4e) (w 0x24008878f0b4e 0x20c21e1c5a10026 0x31c425a860308e2 0xf41e485dd0822)))))) (q (q (q (q (q (w 0x12e427884ef0086 0x192c36d44bb812e 0xf42088ae70daa 0x11843df44118086) (w 0x10441d685890bf6 0x1eec2b6835b0bbe 0x64c3c483c30976 0x130c28f88cf01be)) (q (w 0x12e427884ef0316 0x6c63c8125012e 0xf0e00980090022 0xf0c3de86871429) (w 0x37c0c9878906b6 0x13bc0c584c30a3e 0x49404b84b909e2 0x24008801b18f2))) (q (q (w 0x175c55143c38026 0x10c02082510f7a 0x1eac66787be8823 0x10440108abb136e) (w 0x287c19882ff0602 0x37c0c987890786 0x13bc0c584c30a4e 0x49404b84b909e2)) (q (w 0x24008801b18f2 0xccc3d340218026 0x841f9814481bf 0x12e42788193024a) (w 0x4400d8c79012e 0x2152010c0130012 0x34c5db879516da 0x12e4277849d0042)))) (q (q (q (w 0x25c00480110036 0x236a010c01318f2 0x1cdc5268143132a 0x1ec438987070e32) (w 0xfbc26d87a301be 0x1eac01087b7012e 0x7340dd82bf039e 0x24008801b18f2)) (q (w 0x1e6c00d40df8026 0x2400880130317 0x135c2a787248327 0x2aec12787bd0d16) (w 0x50c06980e701ae 0x7340d98043007e 0x1e540e787ab0376 0x1e9c3db84910386))) (q (q (w 0xafc04b84f30326 0xcb419780df0042 0x24008801b18f2 0x4f446e40d78026) (w 0x31e40c987a701ae 0x4e446e40d78026 0x35e0098c7901ae 0xf42ef82ed04d5)) (q (w 0x440c540418082 0x1e9c0098c790012 0x1a244c540d781ae 0xda41ae878918da) (w 0x10c00980090022 0x90c3dd40df884e 0xe5a09ec5cb0273 0x4419987b501be))))) (q (q (q (q (w 0x1edc06b80130012 0x1ad43df40df8042 0x90c3dd89bf0bf6 0x86c338868b020e) (w 0x86c49681388317 0x135c32485468273 0x10c01f868b0327 0xfda15fc4910106)) (q (w 0xc8c3e080d306d2 0x64c3d886770d12 0x10c01f82bf020e 0x35c63c84910106) (w 0x1edc04b84db0f5e 0x243da80df0042 0x35e19980130022 0x10c01f818b0325))) (q (q (w 0x20c01087b70922 0x257a06bc0df01ae 0xfc23086b50ce2 0x1edc24880830086) (w 0x2aa44ea40df8042 0x10d43dd83d9044a 0x181430a860f0f4a 0x243df80df0c2e)) (q (w 0x843db809709b6 0x1e8a06bc0d70f4e 0x4463c80d70742 0x333a06fc0130012) (w 0x2400887891102 0x86c020418b8026 0x3ac46d802f0f56 0x1e8c27980df0f4e)))) (q (q (q (w 0x25c004801101ae 0x31e2020c01318f2 0x10417a87a70742 0x4e419140d78026) (w 0xbcc0698a3f075a 0x41c02082f50f4e 0xfc24884d70d16 0x24ac26d80430a3e)) (q (w 0x1f4042808301ae 0x37e01087b7012e 0x124362862b1575 0x5040a38325008e) (w 0x199c00980090022 0x37c3cd830105fe 0x135c3d7868b020e 0x35c495849109b6))) (q (q (w 0x10c01f851f0a52 0x25c00480110036 0x843db801318f2 0x21402082f50f4e) (w 0x24aa06bc08300fa 0x8c3d784a709b6 0x20c03e8143008e 0x4e466240df810a)) (q (w 0x136c60487af027a 0x384014892b0f2a 0x2aec06f80e9003e 0x1b1c1bd8325081e) (w 0x4400d80d7190e 0x4c63c80970012 0x19b433380210f6e 0xbd43d3830105fe))))))) (q (q (q (q (q (q (w 0x21402082fd14c2 0x44370808300fa 0x200dc0130012 0x863df801b1826) (w 0x6e01083390035 0x62c5b189a31071 0x4409287bf0dda 0x8600d80130012)) (q (w 0x8601083350f41 0xbc020c3370f41 0x4400480210f6a 0x205c3e040218026) (w 0x1e8427084cf0a76 0x843db816b005e 0x6c021803f093a 0x1efc5638a608043))) (q (q (w 0xe3c5bd838d0d2a 0xfc267829f0a3e 0x1f0400887430086 0x13642488cc10d12) (w 0x21404180211256 0x1efa021c01b00fa 0x19c402187ab1422 0x6c24884d91982)) (q (w 0x21404180211256 0x32ec12a402180fa 0xd443ca828d0382 0x1b7c1c685f1075e) (w 0x2400886a116c6 0xe3c04280830026 0x298400483ed0f7e 0x843db8125153e)))) (q (q (q (w 0x1f4042808302d6 0x1ed2010c0410036 0x5340d981ef140e 0x1e8418c84e701a6) (w 0x2401f8011109e 0xbd400d803d0026 0x25fa020c0210f4e 0x602021c03d007e)) (q (w 0x7ac3738563141e 0x2a7c4d187ab0f12 0x1edc0218c79024a 0x20e402087951302) (w 0x6c00480110026 0x268c2ba87aa8083 0x31e43db8125153e 0x4c00d84e709b2))) (q (q (w 0x10204bc0090022 0x843d380971b26 0x4c00480111072 0x2efc19c87a08083) (w 0x1e8c01087a7012f 0x4c00880090082 0x35e0c483968083 0x2384477803b10d2)) (q (w 0x843d387b106ba 0x4c00480111072 0x37c02087aa81bf 0x1e84273893e8083) (w 0xfc07880e31256 0x214041807d007a 0x139c021403d81a6 0xd6c5d88350807f))))) (q (q (q (q (w 0x10d4037886d0506 0x2afc4c0844f0f6e 0x5840c3807d096e 0xfc63c81eb0302) (w 0x24008803d0f2a 0x2aaa021c01301a6 0x1edc436835b03d6 0x31e4020804309b2)) (q (w 0x1eac01e8795007e 0xc6406980090022 0x1e9c009801b05ea 0x49c1a840838042) (w 0x113c3dd828d10d6 0x1e9403788f70852 0x1edc436835b0106 0xfc63c804309b2))) (q (q (w 0x34c042807d030e 0xc6401e879503d6 0x6c01087a705ea 0x1eac00480110026) (w 0x25c3d1403d8082 0x4c0048011007a 0xf63d580210f4e 0x1fc43c489f30f7d)) (q (w 0x843d38041007a 0x4c00480110036 0x180c32b40098f62 0x4e2d0868c8023) (w 0xa0200dc5cd020d 0x168432140218b42 0xfe2d083ea807b 0x41a020c577020d)))) (q (q (q (w 0x16dc08340438c6e 0x20e2de810680fb 0x41a042c5b9020d 0x170408340978b76) (w 0x4e62d0825a81bf 0x41a09ec5a10f59 0x173c083414d8ba6 0x6262ea810682d7)) (q (w 0x41a0c5c68b020d 0x15fc08341938d0e 0x96e318810683df 0x41a140c639020d) (w 0x95c083429f87ce 0x96612c810684af 0x41a15fc95b020d 0x292408342ff93a6))) (q (q (w 0xe865238106871b 0x41a1d7c641020d 0x2a3408343c38afa 0xfae586810687cf) (w 0x41a1f6c587020d 0x25a408343f39806 0x1046610810687ef 0x41a21ac9f7020d)) (q (w 0xd54083444f9816 0x129e559810686ab 0x41a25dcc07020d 0x261c08344ef8b7e) (w 0x149e4cd810689e7 0x41a2a7c9cf020d 0x331c08345759992 0x15f655e81068aef)))))) (q (q (q (q (q (w 0x41a2bfc8d1020d 0x2cc083458794f6 0x169e48681068167 0x41a2dbccfd020d) (w 0x74c08345b98d9a 0x16ee6c8810683a7 0x41a2decc57020d 0x273408345bf96ca)) (q (w 0x173661c81068b83 0x41a164c2c9020d 0x30b408345cf950a 0x175658e81068ba7) (w 0x27022ebca2d020d 0x1b2c08345f18b42 0x18c659081068c57 0x41a31bcb5f020d))) (q (q (w 0x16842fb410784c6 0x24069882084c7 0xbc3d185a191ba 0x18e63cf87b50bef) (w 0x462320c4e7165d 0xc643cf4119863e 0x190e17980d30226 0x464321831f022d)) (q (w 0x44c6c9879e8233 0xc7e3e6802f0f46 0x33343448a1b0f39 0xc7c3ca81170382) (w 0x34c3c4842518da 0x1f3401787a30232 0x1d543ca41178012 0x1e8c31c882116da)))) (q (q (q (w 0x466004838f005e 0x2401788210f45 0xe5c1ae8116863f 0xc7c5b687950382) (w 0x17dc3cf802f026e 0x19043a341178232 0x4212842f0862 0xe3c08b87cd0d72)) (q (w 0xcdc3cf431f8012 0x109608b87cd0b42 0x114a2d0c4db0999 0xd7c49c445387a2) (w 0x87418c8b291432 0x72e0e582f7062e 0xd7e3598b450d6d 0x23216fc00905bd))) (q (q (w 0x24494408d8012 0x76e00481da8bef 0x24022f2c0090bc9 0x2415146418012) (w 0x190e004896c8547 0x26ea324c0091325 0x241d4464b8012 0x10c600484308753)) (q (w 0x10ba343c009129d 0x241d5442f8012 0xe9600483a48757 0x2562305c0090c15) (w 0x24433468b8012 0x1aa600489c48d1b 0xfb223cc00908f1 0x2462343ed8012))))) (q (q (q (q (w 0x1b3600489d68d97 0x153a370c0091999 0x242dc454f8012 0x1bb600488208b73) (w 0x2e32231c00908c5 0x245ad47198012 0x173600485cc8e4b 0x314239bc00916e1)) (q (w 0x2417847438012 0x175e00485d685e3 0x2d023a3c009166d 0x244c8475d8012) (w 0x1e3e0048cf48f13 0x25ba3cdc0091699 0x24490479d8012 0x41e00481068f43))) (q (q (w 0x8d2094c0090251 0x62c34240098012 0x2246c242358922 0x8623d1c01504fe) (w 0x28ca10cc30d050a 0x3cc3d447a58092 0x4944d140f38fda 0xee06b803a8f4f)) (q (w 0x228445b80050ed5 0x14375885a800b 0xce43ec4005916e 0x89431e881281af) (w 0x236c10d8bb51166 0x1eae0ed83528f53 0x1445b80eb0f51 0x15d206bc0d71142)))) (q (q (q (w 0xe2a059c0430166 0x33cc0d78649058a 0xb1636986d10cb2 0xe2e50986171025) (w 0x22cc1c58b631089 0xe2e45b80050c1e 0xb121bac3750d61 0xdd2162c0430312)) (q (w 0x35c45b80050716 0x35e2748106800b 0x18345cd879d19b1 0x1a8435a84f30ef6) (w 0xf2c5484375916e 0xc7c5cd89d512f6 0x21c40d785488717 0x1dac1c585bb0316))) (q (q (w 0x58443a8d070dba 0x3654249860f16c6 0x2384422438b8c2a 0x183c45982250716) (w 0xdac02f438b9026 0x1fdc60988b90002 0xe2e1c7888b0716 0x1ad22bac1930589)) (q (w 0x17c306c1cb1ade 0x222c23088b90002 0xe2e1c58813071e 0x15d636e869b0ae9) (w 0x23841b1874b11dd 0x1ad4422868f05ee 0x222c1b587f706ea 0x22e4000805f0526))))))))) (q (q (q (q (q (q (q (q (w 0x141c586170aea 0x27a2002c8b7071e 0x211466c82f711f2 0x1ad441f869f0d3a) (w 0x213c3ec436b8c2e 0x2114230838f0002 0x20fc1b587f70c2e 0x284c422436b8c2e)) (q (w 0x1b745718b631166 0x183c65788b286eb 0x222c306438b8bf6 0xdd400087d90716) (w 0x22dc002836b1026 0x4745954005871e 0xdae65289a304a6 0x51c0a181bf1445))) (q (q (w 0xdd62748746837f 0xbb4302825b0cb1 0x33621c5c1890dd6 0x1bac359869d0776) (w 0x15d600288b710b6 0x12820b4c1690da9 0x15d442d84a18d3e 0x20b2002c8b7000a)) (q (w 0x5a22bac0050666 0x18546ca8b010a7e 0x1b7400a86890d5e 0x2c1c45c88b70d36) (w 0x216c01788a1067a 0x820b4c7f70aea 0x142413584d71462 0x36145eb8651019a)))) (q (q (q (w 0x84c5b1883f06ae 0x19cc33c81ef04c6 0x8c418480150922 0xda428d42138372) (w 0x84c48886891172 0x22842488169108a 0x15d442d87d9005e 0x22dc002882d0612)) (q (w 0x20b4184823111f6 0x1f6401788a1000a 0x61a0b4c57510b6 0x22e454883691392) (w 0x28d460984b50782 0x5a45e28491116e 0x216c3ec802f1142 0x5a6002882d0aea))) (q (q (w 0x84e45b8c131171 0x15d442d8afb0d7e 0xafa0b4c7d902d2 0x62404b423189b6) (w 0x188c12585ad0783 0x2e44589833107ba 0x216c109812506d2 0x1f640b488ab0aea)) (q (w 0x5a4002843a82d3 0x5a602186d0800b 0x2ca109c60f0869 0x4ba059c69b0dba) (w 0x1043424331853e 0x146e11e8ac08877 0xf245c0891b0969 0x6c02085d48aeb))))) (q (q (q (q (w 0x18362bd83aa8bab 0x12ca3a3cb5719ad 0xfc343849101fa 0x1c941a38233048a) (w 0x232392c3c900b2 0xb0c317474b850e 0x1ea62ee89e28f3b 0x15d206fc62301bd)) (q (w 0x95c31847ad8bb2 0x17644aa463183de 0xc6401d832c8f5f 0x60201dc2f5144a) (w 0x2f4a2f2c8e90bca 0x161a3d8c18b053e 0x91a0bbc17713b2 0x13a42fb4247822a))) (q (q (w 0x186422947b78792 0x402f87e088a7 0x39c6cb8be480bf 0xe7416c893d0132) (w 0x40431c47bb839e 0x21c0fc89e1030e 0xab4476820b0102 0x17a156c06b141a)) (q (w 0x2a6a31cc0050e7e 0x181463088f705e6 0x35b435a8c0d117e 0x21341ad80d30d42) (w 0x24f40e583970132 0x18e44548005039e 0xab20e5c05f005e 0x1a7c630839d05aa)))) (q (q (q (w 0x35a468886170d3a 0x18e445481cb1036 0x140e780010626 0x12d20e5c05f005e) (w 0x44433d8bf707a2 0x7e423984528e7f 0x27844358a3f0f72 0x1cfc088806707a2)) (q (w 0x146a229c02f114e 0x6140ad81f9015e 0xa0c088806713c2 0x19c4bd8453001e) (w 0x8b404481190222 0x212c40c802f114e 0x231400281cf1846 0x2be0e5800100be))) (q (q (w 0xe7415b87bb14b9 0x23140578d1711d6 0x17c0e7893d0396 0x38c04c40af800a) (w 0x24f405786390ffe 0x17e002805f039e 0x349c402822510b9 0x20dc04cc6a11ad2)) (q (w 0x218418c831d05ee 0x339c2c740af80be 0x1ad442e85fb1686 0xc5441b86a11a4e) (w 0x218444f866b05ee 0x46605780d300be 0x46418b809910c1 0xb74366409980be)))))) (q (q (q (q (q (w 0x1ac1568187030a 0x1a7434f8b470ba2 0x217411288051a22 0x4fc3f483131ada) (w 0x2bc0698861113e 0x17c3e58119062e 0xb2202fc0990002 0x116c2d7409986e6)) (q (w 0xa9401f40af88ae 0xbc4418119881a 0x8b61b48bd48397 0x1b8c4d286410e5d) (w 0x193c44142ad88ee 0xb2419c88528593 0x105401f82ad1136 0x13ac392805908ee))) (q (q (w 0x1c9c13542ad8bb6 0x4c40d842dd80b2 0x20f4298815b0a86 0x99409488271106) (w 0x1e3c1ca835b05aa 0xb843548a030fde 0xce442982dd05aa 0x2ebc44b41298bb6)) (q (w 0xc0c429889b0dca 0x226c00281290fa2 0x220c40685308253 0x46644d81290232) (w 0x2c0c42981cb00bd 0xce400041298fa2 0x1ae444b8129055a 0x172412588770232)))) (q (q (q (w 0x116c22b80af0b6a 0x171405740018bb6 0x223a000c001111e 0x466000856d16aa) (w 0x600086631631 0x462094c02f1105 0x225c000889b0dba 0x4660b983188003)) (q (w 0x2be2608669015d 0x115c22a85c71549 0x221c6a184ae82e7 0x116422b84e715b6) (w 0x1fbc67c88868363 0x199c33281190982 0x1458c8551127a 0x116422b84550362))) (q (q (w 0x72e26e8bcc8363 0x46425a81090fdd 0x116422a8551127a 0x41fb88968233) (w 0x223c2e58aa4855b 0xab622b8455055a 0x46216ecaff112d 0x72c44384c10902)) (q (w 0xb7442983030fa2 0x226c156888308ae 0x225a08cc2f508b2 0x226c000854d0166) (w 0x115c22a83f88167 0x46608c83ad0397 0x4642e580b3111d 0x1bac1ad8a788167))))) (q (q (q (q (w 0x46644b8bd5127a 0x2cc35c805f05da 0x1cd466b40b38a9a 0xab617687fb13be) (w 0x894336813b0635 0x221c40584c1098e 0x6c456d863d0fa2 0xfe41d683b31106)) (q (w 0xab444785cb07fa 0x116422b84550716 0x2cc00288970312 0x8b442941b18002) (w 0x225c59381b1055b 0x32ac36b41b18166 0xb76371804306aa 0x1824094c1290fa1))) (q (q (w 0x232170c6e30a9e 0x25c33c825907e6 0x214c17083e9071a 0x1b8c46982dd0c86) (w 0x6240d8889b0086 0x2cc00283ef0002 0x226c00083ec8167 0xf6a0d8c0b310ee)) (q (w 0x18140048615001e 0x13ac02c857d172e 0x6c4429802f0fa2 0x1b7c0008193029a) (w 0x21dc57b88831136 0xa7c04140098166 0x1a7c62440838316 0x1fba0d8c67b0d3a)))) (q (q (q (w 0x249216ec1eb027e 0x2cc43b82dd08ee 0x220a16ec3390fa2 0x137c27288871562) (w 0x116419c87d105ba 0x2415680b310ee 0xfb408c889a8013 0x1405988770002)) (q (w 0x1aa208cc2ed0012 0x1922156c4110712 0xab420886dd0b0e 0x2408c800100be) (w 0x2382156c0b310ee 0x209c16a894b14fe 0x164156883d06ba 0x46442983030fa2))) (q (q (w 0x40598877029a 0x220a004c009000a 0x137c272888717a2 0x2cc43b845908ae) (w 0x5c00787568233 0x190423c42ad8032 0x2bdc441802f0fa2 0x21dc0a686b9075e)) (q (w 0x408c80410166 0x41c16442dd8012 0x53408c82dd1136 0x400480b310ee) (w 0xb2427281068233 0x53408c86df1136 0x400480b310ee 0x35e0a680d6820f))))))) (q (q (q (q (q (q (w 0x272c1e18b631511 0xa7c27185b90b6e 0x35c4418bd1110e 0x53422c84570626) (w 0x1a6c00081930012 0xc0c3e8805900be 0x21dc4298107000a 0x186c1f540d78166)) (q (w 0x2c2425082ac820f 0x2cc43b8009020e 0x226a004c0d70002 0x116c347869b0d86) (w 0x1ba402f40d788b2 0x1394002405f8dba 0x4660f58004820f 0x120f5c6e70009))) (q (q (w 0x139c00242dd8dd2 0xc56377800485c3 0x120f4c1e90009 0x1b8c00241e583ca) (w 0xe2e23a800486ab 0x121c6c53b0009 0x14f400243af8a72 0xfae23b800487b7)) (q (w 0x121f6c47d0009 0x13ac00243f38ab6 0x114e26f8004881b 0x12239c4e10009) (w 0x14dc002447589b2 0x77e0ef800488ef 0x120eec1dd0009 0x7b400241f183e2)))) (q (q (q (w 0x11e62b4800483db 0x1223ec55f0009 0x159400244a18ac6 0x137e2b0800489b3) (w 0x1522002c5670009 0x15342a244e18a9a 0x139e2a6854689cb 0x13c223fc54d08fd)) (q (w 0x15340fc44eb8a9a 0x7d62a681f483f3 0x17a278c54d0de1 0x176c541405f8dd6) (w 0x6c608381b08a37 0xcc20d3c471034d 0x41c624433189c6 0x14de2138ae888e3))) (q (q (w 0x197a15ec6950579 0x14e604682df0502 0x11f423c81a303e2 0x14f60d886b28a77) (w 0xab22a1c6eb1915 0x150c359869f0776 0xc0c3e845438dd6 0x12ca2a2c4e9020e)) (q (w 0xc0c42945478f36 0x1b7429e45498a86 0x14f644d87d10a92 0x116422b872d0981) (w 0x214c2a2810d0a93 0xf0c2a3454d8a86 0x221a2a3c29f0922 0x4344a185470a9a))))) (q (q (q (q (w 0x150c42985450a7a 0xa7c2bb453d9136 0x1cc33f8aaf129a 0x106c20c807900ee) (w 0x111c0074547883a 0x14fc2a6c4150826 0xcc426681490756 0x2abc4a6829f057e)) (q (w 0x1cc31586850742 0x106c20c807900ee 0xbc3e8869b083a 0x220c2a3854310a6) (w 0xab20a4c89b0a7a 0xf0c209853f078e 0x2abc4a6829f099a 0xc2c184875700a6))) (q (q (w 0x1dc03985470292 0x107420d841900f2 0x220c01787d11136 0x14e2a188530a7a) (w 0x20e0f782570105 0x1f4402984e30a61 0x214c29e8883005e 0xcc43ae40538a86)) (q (w 0x243c1fb894d0472 0x75455787d10082 0x1dc039849d005e 0x107420d841900f2) (w 0x1c820a4c54310a6 0x1ec425842ad821a 0x220c2a28491055a 0x150c42980530292)))) (q (q (q (w 0x6c46a18684855b 0x1f4418481ef0606 0x454081810d063e 0x150c429845908ae) (w 0x221c02981491106 0xcdc3e843c3855a 0x220c2a28548878f 0xf0c2a188530292)) (q (w 0x14e02982ad110e 0x214c0c9822d1135 0x53402941498a86 0x2441240538292) (w 0x74c412400980a6 0x2d6400488770166 0x106403c807700e6 0x214a029c41d0836))) (q (q (w 0x17ec35883690dd6 0x2c645ea86630b16 0x14c2e5821b01ae 0x1b820a4c00910ee) (w 0x220c0c584910b76 0xfe426083b3129a 0x1cc22c845708aa 0x106c20c807900ee)) (q (w 0x172c0598825083a 0x20f4029800910ee 0xc8c58c86650d2a 0x21dc0a480b3104a) (w 0x25c441e40538012 0x2cc412845b060e 0x2cc06b80528167 0x226a004c00910ee)))))) (q (q (q (q (q (w 0x1a6c35980090dba 0x1982004c0091136 0x115c057405387d6 0x2be443800908b2) (w 0x21dc5ac83c905d1 0x2bc2e185c90b8a 0x1dc03985311106 0x107420d841900f2)) (q (w 0x2be0048001104a 0x44128303078d 0xccc42940b38012 0x2400088250166) (w 0x11cc23a81288167 0x150c42980b3015e 0x2d641648bae81af 0x1dc039888302e6))) (q (q (w 0x107420d841900f2 0x21dc004854310a6 0x2c9c06b847d07d6 0x4340f940738166) (w 0x1cc2488d050962 0xfac01084cf033e 0x2094250847d0162 0x150c05780090002)) (q (w 0x60598b2701ae 0x1ce23881b118f5 0x1cc43b85c90395 0x242488bcd075a) (w 0x423b8b2701ae 0x226c16480b3015e 0x214c0578001071a 0x11f2000c0b30a86)))) (q (q (q (w 0x1682004c4a10162 0x1044cf4073853e 0xe2c23e407782d6 0x2be24884ec80f3) (w 0x1d1a000c001112d 0x2c624886370082 0x2012059c4db0b99 0x1ad206bc7c5005e)) (q (w 0x14146594129968e 0x19ac19385f28293 0x176c307859682d7 0x1a7434f8cd70cf2) (w 0x64007831e82e7 0x2eaa0cfcad3002e 0x17c35b41b18cf2 0x74e1c584788397))) (q (q (w 0x1a84470864f1081 0x241c0d8821b02e6 0xab600088fc845b 0x1c02164c0011445) (w 0x43b442e98002 0xc7e00087128607 0x1c5203dc00100f5 0x438243278002)) (q (w 0xf1e000876e8787 0x1bfa1fbc0010ef1 0x437a44138002 0x106e00084208833) (w 0x2cea20ec0011239 0x41b844218002 0x11560008b8a86e3 0x2f9222bc0010e1d))))) (q (q (q (q (w 0x461844598002 0x133e0008af488b7 0x2572276c0011899 0x453545058002) (w 0x10b6000842c8a63 0x14ba29ec0011795 0x43a6452f8002 0x12ae00084aa8a87)) (q (w 0x10222a2c00114e1 0x453444098002 0x15260008be08a8f 0x293a2a7c00118b9) (w 0x45f5455b8002 0x158600088d48abf 0x3ca2b1c00118a5 0x40df40f38002))) (q (q (w 0x6000803a837f 0xee121864f1051 0x241c0d88173045a 0x90c470881e82e7) (w 0x1a8441b81b10436 0xba20b9c19502e6 0x24b40c941958df6 0x62c24880728363)) (q (w 0x32a4493818480e7 0x5a60c98168845b 0x3182008c25b0021 0x29b4672425b981a) (w 0x7c40ef85388acb 0x5842f24539862a 0x1e4c31645678d56 0x15e02b826a8ad3)))) (q (q (q (w 0x12029c5df00a5 0xfac20a457787da 0x161e2ef86588afb 0x1a7c35b86151b01) (w 0x163e45386b3114e 0x77e0ef81f10119 0x2e922d0c2a30cb9 0x54c2b0436186c2)) (q (w 0x2ccc272415182a2 0x89c1db858c82a7 0x16de047854e8b6b 0x16e60ec837f0745) (w 0x195a0b4c3af02d1 0x2223c597088e 0x17245de45c786ba 0x151c01386fa8b9b))) (q (q (w 0x23bc54082b303fe 0xd041ca839711c2 0x9d44d541ff85ee 0xe5213ac37305fa) (w 0xa418e42b386ca 0x87c2b0402b8056 0x121c077849f063b 0x3be25184a9090a)) (q (w 0x1c0c2888519078d 0x15c401380dd0946 0x29042c88b670cd2 0x3762e583b30b12) (w 0xc762ff85fd0639 0x121e2ef83eb082d 0x65c16089b50b05 0x299c50e85af135e)))))))) (q (q (q (q (q (q (w 0xf7c2b683b30c52 0xbc1998862893f 0x2312288c3370fc2 0x5741164519997e) (w 0x27fc3f04547892a 0x17461998863066e 0x17961998a0510c5 0x34c022821f037d)) (q (w 0x26fc2e2856d0816 0x175c3ff832304d6 0x2e7c43a8a9b187a 0x185c302881b04b6) (w 0x12442fd864d0ca2 0x1f8428c85111152 0x20fc1838351066e 0x25f42f2835b06ca))) (q (q (w 0x218c45f85d1109a 0x14643b588c50666 0x1b8419141bf918a 0x2eac0dc86730d02) (w 0x22a40df824302e6 0x1ad20dfc8c50a22 0x21d412d85118c0a 0x34c12a8323187a)) (q (w 0x494183897d0282 0x1f840e781bf1162 0x23141998863066e 0x96c54f884c84b7) (w 0xcdc3f0833310c6 0x14643b581bf1162 0x41c1ec41bf918a 0x540818719096a)))) (q (q (q (w 0x17c5aa425b8016 0x20d402f8cbe8a33 0x6fc41a45d1837e 0x17960208084837f) (w 0xc3c3d581630119 0x17ce1c583d682c7 0x2304c05f08b9 0x1d7c2b4461b86d2)) (q (w 0x199434884c107c6 0xf8e29289770d92 0x24604880950aad 0x30041ff843f0ecd) (w 0xf7404b85c307c6 0x11a42a8824b0c46 0xb0433284c10b5a 0x232c09589a90656))) (q (q (w 0x25dc34986c90d22 0xc12940958a4a 0x1d1421f83ff0096 0x1ec522853d0e0e) (w 0x170c2a88095063e 0xf742d6809708d2 0xcac260824b0582 0x199434986910c46)) (q (w 0x25dc36489a90256 0xe62585251196 0x1f1c4118347105d 0xcdc3e540959052) (w 0x24bc3e343478666 0x1b2c1914347868e 0xc1b4834687c7 0x17c22e871a868f))))) (q (q (q (q (w 0x1176290885d087f 0x1174350805f11b1 0x11743a987c888bb 0xdcc1b4834705ea) (w 0x16a45bc43478006 0x2a5c42e445d8cc6 0x10ac6a8446980be 0x19a422e84c08857)) (q (w 0x10ac197445d8a4a 0x19b419284c28857 0x19942d68b78864b 0xc9426184c7065e) (w 0xc2928347024a 0x2de431183c0868f 0x92c1a384c30cca 0xf740018325065e))) (q (q (w 0x13062928125098e 0x30d229ec51d0aa9 0x9143d445698d42 0x1f2c29087c88c5b) (w 0xdcc26083390a43 0x11a231bc00306d2 0x20dc4988189087e 0x130419285210c6e)) (q (w 0xc1b48373068e 0x10fe41983478a4a 0x1542234c33310c1 0x16b421544c187e2) (w 0xdec578845d0b46 0x131c292832506f2 0xc962928125081e 0xda41a38469087d)))) (q (q (q (w 0x68446d442b8006 0xfbc27584b101a6 0x1d145bc83250b5a 0x229c03d84810cca) (w 0x103c51c84c3098e 0x12e43ef81251562 0xc1bc837b0a4a 0x2cc203dc42b068e)) (q (w 0x6863e487c30522 0xda4148c33910c1 0xe03d83470006 0x1fa20b2c165069d) (w 0xc9635683390c36 0x1f9c00182dd16c5 0xc943e181251346 0xc5464643258ffa))) (q (q (w 0x9ac0098188869f 0xd5c10b820f0292 0x294217868b111a 0x60c080811100c6) (w 0x141c21981610302 0x76c1f684d90a96 0x464176834f0b72 0xfac23c4013862a)) (q (w 0x17920a4c107014b 0x170c31185a50316 0x78453e42178496 0x2e8432483870712) (w 0xba207dc6a701f6 0x193a207c2d905ae 0x5cc0ea443f893a 0x1176017849d1102)))))) (q (q (q (q (q (w 0x2321d4c4950751 0xfe20eec1ed03ba 0x7fa21ec441087a 0x2cd20ffc69506c6) (w 0x23ba220c69506c6 0x5c6611844102e2 0x14c436382bd0a89 0x110617b83630d2a)) (q (w 0x11a6414864f1069 0xcfe19f86670689 0x130e33586630685 0x141e02c840d0af9) (w 0x14861ec844d0d69 0x137a292c2dd0d65 0xeb449644df87d6 0x141e2ef85068a63))) (q (q (w 0x123a0d2c1a50a15 0x2e3a247c0c1024a 0x71a2a2c69f0926 0xe2419b813510de) (w 0x139461d41358226 0xd4c1a8815b0416 0x25da09ac1350d4e 0x12540e3420b9b1a)) (q (w 0x41a2a5c1130962 0x1b2a2a5c54b0006 0x44c258857d892a 0xc1c09a881a8b47) (w 0x136c08381130aba 0x13a426d881100f6 0x204209ac5a3020e 0x157626d854b8a96)))) (q (q (q (w 0x26fc2fd86b51031 0x64c338821b102a 0x90c09a855d1036 0x62c2a5881a8abb) (w 0x20541d685f10362 0x4d42ae846317da 0x1f1209ac1130436 0x1634170866b143e)) (q (w 0x86c25a83ad0416 0x202440a85cb1022 0xd643ae84b48363 0x1a9c0c9862b0742) (w 0x2e4419b87c48417 0x6c440d820b07be 0xc1c08988110afa 0x4d609a88090b46))) (q (q (w 0x71a0d8cbdf1259 0x12d401c822d02ba 0xe608981350922 0x8e412485470efd) (w 0x1eba01cc1130072 0x53404141358af6 0x82e11c8b748107 0x41c357894315c9)) (q (w 0x1a7c3cd84b4845b 0x3022124c67b0d3a 0x304c40d40398072 0xe86221858886b3) (w 0xbe417d802b1a7d 0xae18b8c1917c6 0xae616182b90729 0x18ba17cc4751799))))) (q (q (q (q (w 0x17c5b142b98572 0x110e18a805285f7 0x2002231c1890cbd 0x5cc21d41c7838e) (w 0x151e19988008877 0x20022a5c8dd1001 0xce43e2455d866e 0x168e1808b688afb)) (q (w 0x22a2a3c8dd0a8d 0x3642ad408b8602 0xb4e14082d28603 0xb8440885410f89) (w 0x4342a5454188ea 0x206a2adc72101a6 0x2d5457182dd0006 0x151457286b68b4b))) (q (q (w 0x206c1a382e105ba 0xfbc40c85a51826 0xc8a1a3c55b1022 0x8442ea45458f42) (w 0x8405880cf0efe 0x14fc344850b1316 0xf541a383ef09d6 0x1b52058c6a50926)) (q (w 0x2a7c1ad880503d6 0x182c40180cf943e 0x1f142bd899905e6 0xbf40674211868e) (w 0x142c108868d1006 0x20443528493075e 0xd1c3e2894308ea 0x150436e8818819f)))) (q (q (q (w 0x250c05880cf0326 0x11c0ca40b187aa 0x13140a189af0916 0x2fe41278251031a) (w 0x1724408812507be 0x2fea067c1930d12 0x2ce4408851f024a 0x15ec010877f17a6)) (q (w 0xd1c3e283ef0082 0xc6440041438926 0xbcc065877f0612 0x12b406781430d0a) (w 0x1f1435280b101a6 0x124c1ea83ad068e 0x80c02382c88163 0xf745ae89af07f6))) (q (w 0x147c28584d7029e 0x1b1c08d82170582 0x1a541968ca50d8a 0x200c1b98a1f1022) (w 0x32e179867d0d16 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4362584117),(1,8523620439),(2,9445732883617782431840),(3,222653386473476),(4,1153043564894232672),(7,128657491853445),(8,9445791439210440949862),(9,76774685711365336334573664),(11,128657491853459),(12,128657491853475),(13,15638241382),(16,13423403111),(18,663568504858214719061443706896),(21,3837377677078271795236),(22,70125667490451823923609733),(23,5704785945),(28,64382199792008672016056364),(29,8449563639598209835060),(30,1144045712696524903),(31,14362927207),(32,15369789542),(33,17114718310),(39,62870636594534725597626501),(41,1153051260469248096),(43,8560194570494498078865),(45,900803498022609028),(47,17249050677),(57,999917329072070758),(59,1062975420436652134),(60,1153043564894724192),(61,83571407331415),(62,9076870068534930620518),(65,118210990202982),(66,9076870068534930358374),(68,102815948365981),(69,2550308883),(70,11678236816),(72,53332622319629),(73,1026922973514604573),(74,59848469349196826644217880),(75,1071984267951915110),(76,74357498213433238438592571),(80,436899745752399889),(82,1153040265352839264),(86,8560230599291517042833),(87,8412688193342863409352),(88,631418639119350157037657464876),(89,8375790200495499812966),(90,1139548708125507612),(98,46730989215763),(99,1022435876964417687),(100,122608030015637),(101,2743303394459242359904787415128903379996475417),(102,10403119255),(107,864785696656367660),(110,486444290798067741),(111,9076816006643677257830),(119,2150192940044019953062291205103645),(121,250093812170479058623748546581),(123,25388696716618210033680388),(125,9408681745840482754707),(131,119311307448416),(139,729663412841750553),(140,106113677893728),(147,1130529414847094932),(148,1139540461788594240),(150,10256777042040805589010),(151,9076770979995400216723),(153,86871620378770),(154,1031441426146427043),(156,95668720124007),(158,11476983911),(159,3557007385),(164,1153038616085397600),(166,15638012006),(168,32039338390617948640468996),(169,5192928283521508552986680471306337),(172,53332018634781),(177,9224241334398873657488),(178,986392784549527711),(180,9445881521097921052768),(181,463918595274334231),(184,571992890763812893),(185,16980599013),(187,77380661200134150908846116),(196,1908838),(197,16577650790),(199,69823149367323),(201,17114783846),(202,1697253593662491852804),(207,1053962173263904895),(208,64380908375745644525223960),(210,9224371956382669463703),(211,1153052361860161737),(216,7859258812692790288420),(218,17044376592404),(219,17114833022),(220,139103590326435),(223,17046683700),(226,954832945628586008),(227,774709855415337004),(229,16980475957),(233,1153040265621274720),(234,1026937271796375576),(237,106115691405456),(238,95668317397088),(239,106114550341728),(242,88521223381088),(244,88521223315552),(245,141304358510688),(246,88520954880096),(247,15235047526),(248,106113677795424),(250,5940563246247708852321),(251,53328394526740),(252,7084274890716094791777),(255,571992890763812889),(258,1139539913710534820),(261,8449424031860602847276),(262,5704687621),(265,139103590187110),(266,15906586797),(268,1017916331868324003),(278,633901773896536740129908981804),(280,7933059333877948137574),(282,9224389968582357172326),(283,1058471818326024355),(291,959369537115234437),(292,1139548708729856148),(294,454914145604149284),(298,99517749108884),(299,11208515686),(300,11745419366),(301,68916630976877347308986464),(303,139103590695093),(304,25390246441303525124358148),(305,125359560679527),(314,314468808689629367969631059972),(315,737829794609565677363315097612),(320,16040452198),(327,60480052568134),(328,16912687168),(331,1044961021390299300),(335,118210990497894),(337,11879686302),(338,125908511531209),(342,2656538328690782707716),(343,140204713132205),(345,4362469423),(348,1648386740300103745),(350,69822948196399),(351,7969961829224621981798),(354,77380661420849021664624742),(356,1697253590914048327684),(361,7010555477762724118630),(365,46732801318917),(366,17249050720),(367,12953460894),(368,119311307055200),(369,549471593689333786),(372,217706389553168),(376,77380661420849018376011920),(380,118211795779680),(381,16980074549),(383,1031441426146426982),(384,17282012691428774715708934579229466628),(385,217710416576588),(394,17248559200),(398,32946955232150242298314756),(399,213858098855952),(400,9445804950007443751057),(402,85770430504988),(403,215507366297616),(408,9076766468696171503718),(415,34088820228122),(419,959361288898158636),(423,106115624075360),(426,17249067104),(428,139099764670508),(431,17181941860),(432,53330676506655),(437,38387158174293182109655044),(440,217707530641424),(442,8449626716386238865554),(443,69825498406943),(453,14027432032),(454,140202699579488),(464,3837377684776262672452),(466,108312768168068),(467,109412279795844),(468,117112149655684),(469,124805442584708),(471,140202699612256),(474,12913288357932669026327),(477,17181941965),(480,130855172620390),(481,224853215133712),(483,224307486343244),(489,69218567076679453313663109),(491,954875284611965060),(492,1026932878649892996),(493,140202699120736),(496,38387896264766051968630826),(497,950359039124078738),(498,179227241136199),(499,9408902454660233035878),(500,14362935495),(501,14027399264),(502,14026940512),(505,122610110832736),(507,216061149134924),(515,38387232159450402956763158),(516,4686026990258655297556),(517,3984965150914137309189),(518,119310501748832),(519,1783461189855322142),(520,140204712640614),(521,220459195646028),(524,213862125879372),(525,222658218901580),(526,3911115109377417396240),(528,215512802385936),(529,9076798001594171441305),(530,959355790870741057),(533,69825498636340),(534,1842025578270933025),(535,120407396073604),(536,129203489095812),(538,129757741351014),(541,9335160512713541959782),(542,490949539156009030),(543,8523522113),(544,4685765761137155211288),(545,1062960025931481184),(547,77380034168492423705805005),(551,129207046316134),(552,454892702778204165),(553,119311441666144),(554,3911101602428839280644),(555,22971287808256118655918084),(556,16019964363487499526471684),(557,14462819378017683750928),(558,139105065934913),(559,102816485318804),(560,17114833132),(561,1153052360450637926),(564,1144030865664778292),(566,1513254010118275088),(567,1513262256791060496),(568,8634058128326919790688),(569,119311441272928),(570,119311441764448),(571,122610245099616),(572,1153040265822601312),(573,1130529414847176891),(574,1153043564894748768),(575,941364485729419361),(579,972888033585070176),(583,14647120164676905934871),(589,1148538315932655773),(591,38085000704554443385512009),(592,1153043564894355552),(595,8781695138458540515430),(597,240180014621494573192085487634),(605,15369347174),(608,3579091739247060246597),(609,54429986807834),(612,9224480051020600803506),(615,1837526928593756245),(618,38387305910397901178519568),(620,1153043564357484640),(623,999917878022242400),(624,1144036915261194337),(626,1004422578033639521),(627,1144036915529629793),(629,977398780306587745),(630,32040260867454665727688722),(631,1071974922304405606),(632,1157564759123951713),(633,102815948365926),(638,454910296507981849),(642,66469431937915231688546673384946548754),(643,110514207400032),(648,16980590827),(652,16980418613),(653,15369535661),(656,9335178526561624694916),(658,16980590688),(659,8191322758109136601190),(661,119687567279481713177509904),(663,3911146642273403936813),(664,108308808376356),(665,12913288357932669026334),(666,12913288357382577635358),(667,8634121187518869840077),(668,8560226105037402456160),(669,77379812717478350087307360),(670,861635587262143582095725035548),(673,220701673461628944),(674,8449559144798098718866),(675,106114415165460),(676,38387305887873854989656080),(677,98967589584916),(678,579426064126848921316006887557),(679,3800308529850533150724),(686,94568268070956),(687,3542139695506580029456),(688,3911115109376611991556),(689,21763063050494030152540164),(690,8560320698775345209508),(691,986391134677999764),(692,139100771090476),(698,8560320691627378376852),(699,9445732883614561083488),(702,106114415165464),(703,1153052362329661542),(705,4649079464410648657936),(707,1153052362329890992),(711,17181605972),(718,69825498669118),(720,9445804952206936744094),(721,67076786659347),(723,1108016365586137190),(725,954846692409614360),(730,3837377684774920232965),(731,5350019686225605238788),(733,9335160502266637869158),(734,1108016365787439206),(735,70125003020314914723446809),(736,1108014716520284262),(739,4362559541),(742,495452590436966473),(743,1071982619825324134),(744,17047724158),(745,626472017155182905445623824486),(747,5132068664731137370516560779821158),(755,549500184615862322),(759,9445800448059164459184),(761,7822360849539354624096),(762,131403183644834),(763,69219378967641615043338372),(772,139100771688501),(773,959369536980811908),(774,125909316288644),(777,1153047412648313005),(781,8523358261),(782,27204004159657835187290116),(783,8560320691627646886052),(788,463922444504834121),(790,125909249630341),(791,1648386740300103726),(792,17114095718),(798,16980123821),(799,9445881518899972260015),(803,1157551013483913380),(804,140200551866512),(805,8191327264458147430550),(807,116556756066369),(835,70125667436400930001584260),(837,120409074065540),(852,1450142),(854,85772175048732),(861,16912687156),(863,8523358240),(875,1153061708313116862),(876,463918595274424345),(880,75566940483364826897465493),(886,959355791005073540),(889,3689546993468761587716),(891,216056316706820),(892,27202085455049552476389380),(893,218255339962372),(894,220454363217924),(897,224852409729028),(901,3252489),(902,3350793),(904,3219725),(907,14757800630218742456338),(910,3763523139640452431888),(912,118211795427476),(913,3252501),(916,3252503),(923,972894631594573981),(925,3252517),(926,499958389288804420),(928,130307497607301),(929,8449581680389965390002),(932,3219755),(933,1058448728246173840),(936,140754468774089),(938,69823350677529),(941,3252549),(942,108312969625746),(944,3837283095438648811537),(946,1139540462392606868),(950,3187055),(955,3219805),(957,139104999809197),(958,116561655931021),(959,774708206148550700),(963,454916894383251476),(964,7969961829224554684475),(967,95668317429913),(970,729668911339962396),(973,1053962173867958469),(974,1648386740300103743),(975,810737003167514676),(977,9224353924389826568355),(978,3837359656632313913361),(979,69824827318297),(981,9224241334399142150288),(982,1031441426146427028),(984,65289927305008103409492070),(985,1139532766214004890),(986,864780198695960640),(987,8449631219985866236036),(998,729666712316706840),(1001,1135006623846269074),(1002,490945691066671136),(1006,4685738734590984757269),(1013,138549337931908),(1027,1153060605713186860),(1043,4362559536),(1053,116558500888628),(1055,16980476091),(1063,32439150026777),(1074,1053962173800874068),(1076,4161183766),(1077,117111143162004),(1078,47832916992025),(1080,135802438246554),(1081,549497985189953586),(1082,120409074008211),(1085,117658012532788),(1092,8052418699641302172941567645597700),(1096,1139541013557887076),(1100,3579051173862111911956),(1102,139103590326451),(1105,454910295165779973),(1123,436896996167753753),(1124,436893149487693853),(1126,53332152950815),(1131,105565935583377),(1133,3557064724),(1134,434196),(1135,139105000005837),(1136,3959857188),(1137,1062977069368344687),(1138,53330676531229),(1139,9224480046622621261971),(1141,53330676531225),(1143,3959857172),(1144,1153027620231028896),(1145,905320293131681831),(1146,1067470223769706644),(1148,11073396786),(1151,75318694191126),(1153,9076798002144061595846),(1154,9076798002144061595798),(1156,35737349365785),(1161,436900846606229533),(1163,8523358256),(1167,8523595835),(1169,1153052362061512897),(1174,56631627382820),(1176,10268180532),(1177,1139510221460054053),(1178,436895897662758932),(1179,11878793260),(1185,120411020501140),(1187,53199119402182096639008866),(1189,4161183782),(1192,1139515171880190106),(1193,8560081979953923776648),(1194,8560320698775009566884),(1195,8412580045369423429668),(1200,572010485097168925),(1201,140754468946029),(1202,1004359347591520278),(1203,99517413482644),(1208,8523726907),(1209,139105066459262),(1210,4058752127208773902383),(1212,9298113829601494147092),(1214,16845856894),(1218,842270997188452415),(1220,139104127500388),(1222,6778429485),(1223,29139474128901),(1227,70124191539250145991589913),(1230,5756068767966238875672),(1232,140754467373100),(1233,8523309078),(1235,1157564206682996820),(1237,571991241496346666),(1240,1787984580960362514),(1242,499958389490360388),(1243,35738288791561),(1244,414377897445457925),(1246,138550613155986),(1247,59380540940324),(1249,8449581680390569140357),(1251,120411020501188),(1253,74357018553099709329178777),(1256,1044961022799683717),(1258,120410819035284),(1261,46732801245209),(1262,729669461565677620),(1267,1819510327638024226),(1269,454911396825079828),(1270,3837377677627759034388),(1271,382835108740366361),(1272,572010485164548127),(1274,3579096243393221804052),(1276,140754468143128),(1277,50583374045252),(1278,35738288889881),(1281,53330676416541),(1283,4362559520),(1284,35738087735334),(1285,4362559526),(1287,122608030015634),(1289,55529297059885),(1291,99517749026964),(1294,463926292795432998),(1295,47832916967449),(1296,16912916504),(1298,434212),(1299,8043699253277296402579),(1300,56523923615512711330693164),(1301,463922444504809545),(1303,7969952814327443783828),(1306,118211795820692),(1307,29140413816857),(1308,3557081110),(1309,16980590701),(1310,216058195787780),(1313,8043699254927503499411),(1317,13745237680136),(1320,12819161138),(1321,213857293451268),(1322,53332421566534),(1323,842261101785809043),(1324,1769961386357833749),(1325,842269898952695948),(1327,571991241496305699),(1330,9224425999028509573298),(1331,47834460635158),(1334,129208187396260),(1335,15772459172),(1337,9076798002144061104275),(1338,8560262142083443769353),(1339,5704687645),(1344,3556974611),(1347,5704687635),(1348,75566940577960761782386868),(1351,923325895078477957),(1352,125357748953229),(1353,9224480046622017118371),(1354,1044961020786090148),(1356,15906676954),(1358,1126004372998037667),(1359,47833118367769),(1360,15906676780),(1363,9408965512754617630815),(1366,46733204037657),(1368,51682885672985),(1370,12080128025),(1371,999919527893885082),(1372,47834460635161),(1375,138003206545556),(1378,274853519650510833349640429611),(1380,3984960646213118894125),(1381,959382182840967301),(1382,1139548708125474840),(1383,69825498456093),(1384,1053962173263740972),(1385,1053962173263904832),(1386,46732801359897),(1387,490950639540117548),(1388,481919248948936746),(1390,1053962173263806516),(1391,140754468372532),(1392,50583239565331),(1393,17114833125),(1394,139104127500332),(1397,3837377677628094578708),(1398,463926291855884326),(1399,125908377215149),(1401,38387305919409498815537198),(1404,572010484828979259),(1406,572010484829003835),(1407,17114833089),(1410,9445777926760882086064),(1411,571992890763616281),(1412,16980467941),(1413,138552692711449),(1415,53332421550100),(1416,7822230224806176006290),(1418,69825297129531),(1419,1787968635558502404),(1421,28713242729567838944813060),(1423,7859128216003466666008),(1425,139105000005805),(1426,16979574848),(1430,75566497775035450681344148),(1438,53330676416537),(1439,1139541008322428956),(1441,1139541012483932224),(1444,138554170360012),(1445,3959676953),(1449,1062975419295498403),(1450,17181941989),(1456,1153061707574919358),(1457,17181941947),(1459,486447590608248900),(1461,549493036313698323),(1463,53332488216599),(1467,3984965149814021595204),(1469,69827176415297),(1470,1022435876964696212),(1473,959369537115160729),(1474,26374201348),(1475,32040113316027771239383056),(1476,1058448727910678691),(1480,47833453936665),(1481,8412688192243150454984),(1482,8412688192242478907533),(1486,69823350874134),(1487,128654404575399),(1491,6510092319),(1492,7859258841836089974932),(1493,139103590695076),(1496,118761551454356),(1499,436896994557108244),(1500,17181941979),(1501,140754468421690),(1503,5704687641),(1508,4058752127208035762198),(1510,118761685950660),(1512,51682885673030),(1513,74356907868128918665101461),(1518,468430992672432175),(1523,53330676506653),(1524,1918659562392644632580),(1527,125909316518055),(1528,1026932878649893029),(1530,8412674679794329354381),(1531,16845996219),(1532,463918595274227737),(1535,1153052360450842800),(1536,53332622319625),(1542,16980590797),(1543,386269332112014665571836854288),(1545,2089213),(1546,91882088771732427979923472),(1553,69823350923296),(1554,954846687443263509),(1557,896319142197739652),(1559,7084364974254185283648),(1563,47832917041177),(1567,572024229798092847),(1568,14646953510047129419780),(1569,117111142932627),(1570,1044961021926809733),(1575,3837359656632179630088),(1578,436899746289295377),(1581,1112518865903722669),(1583,486445391383437348),(1585,3837377684774920298501),(1587,7416487432919978786868),(1588,9224435015574619676847),(1591,71335183677956398759051412),(1593,999919527893885085),(1594,1031443076219478164),(1598,144128933380644872),(1600,1153052362329686181),(1604,959374484917485716),(1605,17181941995),(1607,986391133470040204),(1608,486444290798067732),(1609,9445881513402414268592),(1610,1153052362061488304),(1611,1031441424669900933),(1614,869297544165146778),(1615,414377900465627161),(1616,139103590637741),(1617,1148522371134759059),(1618,8523309094),(1623,486445391383273517),(1624,15053110669932885622814),(1626,118761551708293),(1629,81915763957782),(1643,1053968221517553861),(1648,454910296507842580),(1651,120410818641989),(1656,9445804952208547651729),(1659,1053962173263577112),(1660,118211795460249),(1664,79792941346134117385961476),(1667,999919528095211677),(1670,1134996177076560021),(1675,69825498456095),(1679,9335119983066211582004),(1683,16980590821),(1684,6899798442230055862412),(1687,16980418747),(1689,1139541008321970204),(1692,47833453600787),(1694,53332622581777),(1708,2576128494387741050672339195822126),(1709,5132058759698706451638407383523396),(1710,986391133470040212),(1711,137997233012798),(1722,574473094970082794893888233608),(1729,8191327264457341788313),(1732,10256772556582583205911),(1737,1220661),(1740,842269349196890252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5cc34285930d69 0xd1c3e280cb1032 0x206c24983d5075a 0x19c469340b18162) (w 0xccc40240b18162 0x192c0668ab68197 0x336249847508ee 0x2062067c0cb1001)) (q (w 0x2002058ccd70162 0x50e10d820b11b6 0x636020801b0b35 0x12d440084950a89) (w 0x151c06980e310d6 0x2012105c3470f8a 0xd1c3e2820b0eaa 0x8462c285688417))) (q (q (w 0x1aac68384cb0d09 0x184456842178922 0x15ec1868b53042e 0x444080877f0286) (w 0x12445e684b501a6 0x82c3f180031022 0x44c2a541438162 0x201210bc7e301a6)) (q (w 0x15144008b9d0026 0x125440881250d72 0xbe410b886b096a 0x1f1410587e30286) (w 0x1a12009c0b1068e 0x20620a1c57b061a 0x4c40d820b95c6 0x1f8c58380ca8027)))) (q (q (q (w 0x146440042178226 0x124425a8819042e 0x206c1b98a1f1022 0x4c40182fd0416) (w 0x4e1a387c50162 0x7f413a862506d5 0x47417e845111b6 0x2c665282c11346)) (q (w 0xeb41ff873d15e5 0x2c4069813b096a 0x2044248878908ea 0x25c448f8a1f0582) (w 0x206c1b98ca51346 0xfbc2e3880515fe 0xd1c3e282fd0b96 0x2bfc40240b1902a))) (q (q (w 0x49454f89a31036 0x23c2d6871c8417 0x2bcc0ce81f907f2 0x2a4439e8187030a) (w 0x1f8c08984b5075a 0x2d2c2e5880513fa 0x25c4160891f06e6 0xfbc3c48475194a)) (q (w 0x200410588110922 0xd1c3e288150162 0x2004609881b0666 0x2fa2058c0130162) (w 0x317c0a0840b023a 0x175c0e181fb0ada 0x45408187e30efe 0x17ec2e580d30226))))) (q (q (q (q (w 0xd1c3e286a10d6a 0xc8a10bc4910626 0x9d625a88f517e2 0x33417c844d15a1) (w 0xfbc2488275042e 0x4c40a86a10d6a 0x2c44018307068e 0xd6403d82dc819b)) (q (w 0xd1c4d080cd1022 0x17c400407b8162 0x1ee05889a100f6 0x11e02380490591) (w 0x2c66ae81050d15 0xc2418583cb0efd 0x125439b40cd945e 0x5640781c7002a))) (q (q (w 0xc8a0e3c5310965 0x20242748015019a 0xbc0ea4015868e 0x1ec2388808819b) (w 0x117434e869f101e 0x238210bc5250cf6 0x2e437d80f503fa 0x362425184a50052)) (q (w 0x2dbc17487230e52 0x1bca050c02f0142 0xc5c0fe820d150e 0x35c17e85850aba) (w 0x27417440b9871e 0xc5c5d383971362 0x15741ae82fd150e 0xcac15a80b9102a)))) (q (q (q (w 0xbf41c7880f01ae 0x2e610b882706ba 0x2004089849d0029 0x674005816c802b) (w 0x10cc0c3818507b2 0x12d403d8a910852 0x44c51a84911012 0x82c40840f59002)) (q (w 0x543e2833d01ea 0x202412187ac802b 0x44c00a8b090026 0x1f8c05c85c71002) (w 0x4e40c821717ce 0x560098b631005 0xefc0148023028d 0x63c294819a8053))) (q (q (w 0x23943f140b98242 0x1b7440d83690072 0x4c401805f1002 0xe6407801505ba) (w 0xe41c7855d01ad 0x3d602f86b081af 0x200c55086a101ae 0x1b7400a40138026)) (q (w 0x127401781d51036 0xcb2009c0390026 0x26e446d401586ce 0xe657086f714b2) (w 0x12c206bc5e90bcd 0x2062090c49108ea 0x10cc57240138026 0x5b6404881900f6)))))) (q (q (q (q (q (w 0x5b403d869d0d69 0x8b203dc8191012 0x28d440880030dd6 0x201446e80d30492) (w 0x1ee03d88190026 0x1ec40d8aff1031 0x161a03dc013100a 0x4c067416d926e)) (q (w 0x14240d484e4819f 0xf2c08a84b2831f 0x1ee03d80ce8337 0x1aca065c0130195) (w 0x1a7c57240cf8cfa 0x2e20d4c6b70d66 0x15f205cc1bb06f6 0x200403d880f177e))) (q (q (w 0x4e00988050196 0x13aa03dc37d06a5 0x3ac64840cb8922 0x26634a80988377) (w 0x211a105c05f0d65 0x12da10bc6a102e6 0x1be2065c4b50196 0x1a5c17183410322)) (q (w 0x8b617b841f04e6 0x1be2124c42b1055 0xc5c05f85030446 0xd0c52f86c706ee) (w 0x2fe34a82f51346 0x4d215ac05f103d 0x33c423f41358466 0xbe61f585f285c7)))) (q (q (q (w 0x1a541a18a5f02a1 0xb141cf83e682a3 0x1b740c9869b0822 0x54e0a986d6858b) (w 0x17f42e583b301dd 0xa6c1ce40ef8bfe 0x172c2c4858d068f 0xb0c4ba43598ada)) (q (w 0x1f7c0db87e086ef 0xdee1bb8394836f 0xdf60e881bd064e 0x1ab441d8cf910f5) (w 0xe7c48b81b6873f 0xe7e28684a2836f 0xe7c0db83df14a9 0xdf41fb86f7091a))) (q (q (w 0x17fc1ac81c9039e 0x89c10f829b0bfa 0x172c2c68589044a 0x31542a443598ada) (w 0x10b4317851d0732 0x104c1e387910f02 0x74422b437d87ee 0x17ac15088cd073a)) (q (w 0xec41d9837d0bfa 0xb0452a8359076e 0x28742b683df0b5e 0x122c06b42a18b96) (w 0x14bc19386f7170a 0x16bc1608a55119a 0x10b429e439987be 0x104c1e38b870f02))))) (q (q (q (q (w 0xe640fe89bf0bfa 0xec41d982a105b2 0xb0452a8359076e 0x28742b683df0b5e) (w 0x27c420e42a18b96 0x1e0416c862f0a3a 0xfdc209837d0f22 0xf660cc839686fb)) (q (w 0x7442358c010145 0x14d4193809105b2 0x35a048c783174e 0xe445c28a3d0182) (w 0xf0c3c585350aaa 0x28e62a86f70c4a 0x28c0de83d90aa9 0x1ddc28e8c55004a))) (q (q (w 0x26fc10f80910e22 0x17ac31282a1076e 0xd641d983b106fa 0xec41d9837d0bfa) (w 0x744193402586b2 0x13dc2ab4091837a 0x30662a846b0147 0x107c1b383690b05)) (q (w 0xdf61cb80c18182 0x19bc57684f90981 0x9dc14e82070406 0x8940db42038ada) (w 0x1b1c1c883630406 0x115c3a485230d26 0x7440e780910b06 0x9420f837d037a)))) (q (q (q (w 0xec415083b70766 0x13ec2a8402586b2 0x13e42a841d18a02 0x10b4658420389fe) (w 0x14742ac8551037a 0x1ddc0e883f70d22 0xa5459e81b6837b 0x17f42f68ac9137e)) (q (w 0x2e14337820307ee 0x16bc1f881bd076e 0xecc1d882a1004a 0x962e5856d06b2) (w 0xc9a051c0a30ab1 0x2441ce8ba705b2 0x15b41bd4025804a 0x962e5802505ae))) (q (q (w 0x92048c3f10b5d 0x1b0429a41b79406 0x16c41f8837d0aae 0x7241ac8aed143a) (w 0xb5c1e1878b004a 0x15b42e581b705b2 0x2f40618174837b 0x155c1f885af01ae)) (q (w 0x1bec1cc83690a6a 0x17f44df821f0532 0xf0c3c583b1083a 0x940e481bd170a) (w 0xb5c16c82e9064e 0x172c1ac83b7036e 0x30404840c38ada 0x2462e5856d0146))))))) (q (q (q (q (q (q (w 0xd640488ba70185 0x6dc16b80250392 0x16d2012c02511ca 0x17fc1fb40918b96) (w 0xda40df40c18bfa 0x11d448140c3931a 0x1274327849e836f 0x1a4c1b686c6837b)) (q (w 0x17f4060862f0a5a 0x172c2d789bf0abe 0x1dcc16b83df0ada 0xec423787710eda) (w 0x122451541bf804a 0x1c2438580c10a56 0x10720e8c5fd0762 0x28ac26384890246))) (q (q (w 0x14b4060412387be 0x135415c85830f22 0x17f40e8804b0246 0x172c2d789bf07fa) (w 0xec416b83df0ada 0x48e49681bf076e 0x1bec025811f0989 0x14ac515404b8e16)) (q (w 0xec41ef84550096 0x1bec09582e88097 0xf7c51584c70916 0xcb41b382e8837f) (w 0x19b424584bd0df6 0x35c0b584c483a3 0x16bc02581bf03a2 0x12e2e5856d07be)))) (q (q (q (w 0x6640cb8a3d0ee5 0xff42af81bf08de 0x172c1ef83b10096 0x89c10f829b0b12) (w 0x15b42e582d70246 0x27c0a2404b804a 0xd7a04fc04907fa 0x217445e81238dd6)) (q (w 0x17ec1d6876482d7 0x24e4278092832f 0x17d414582c70109 0x7461c38350837f) (w 0x347a101c9dd02fd 0xb9c00942078c0a 0xa2e54a801284ef 0xa5617e83731355))) (q (q (w 0xa6e41785cb1045 0x4a002c1dd0009 0x5c1d341dd847e 0x4a11fc019001e) (w 0xdfc0b2429d9942 0xa862ed8c5a82cb 0x9be313826f0bd9 0xcfa002c3eb0009)) (q (w 0xae61b7894b0576 0x349a163c68b0d09 0x2c8c00942e782e6 0x5c60b88440867f) (w 0x18541acc2dd0d6d 0xd7e3ef8525159a 0xdb63028615033d 0x1d744df8209012d))))) (q (q (q (q (w 0x275413a821b0806 0x124c2fd8323165a 0x824089899c8413 0x19343ed819f10ea) (w 0x181430786150c8a 0x1f7c18386a10b56 0x8261c7835f0526 0x2d8a1b7c83f0fbd)) (q (w 0x8263ef836f0412 0x10940b3877b1485 0xc1c3508a9d06a6 0x82400982470fbe) (w 0x295c21241678b56 0x7243e181a10112 0x59c1ad83970366 0x16ac1048013048e))) (q (q (w 0x1f1a0b3c33d06be 0x59e3ef816705f6 0xd7a0d0c2e70fbd 0x59c3e4836311ca) (w 0x28d45fa81868413 0xe5c3eb81b30922 0x8243e1811315f2 0xd8c0b887c70342)) (q (w 0x16ac1af81670f92 0xcac050832c82cf 0x6860a684a68143 0x111a104c61519ed) (w 0xbee00d82478c22 0xaa1b7c3df051d 0xae2e28025044a 0xdee1f5814d0a71)))) (q (q (q (w 0x15a157c2af0025 0x5de2ef81770436 0x37a1bec1670f95 0x37e65286c50496) (w 0x1dd21bfc6eb13f1 0x2b2c3db43918786 0xa9c00943998cfe 0xb04161894a854f)) (q (w 0x9ee13d80128587 0x76a05fc373017d 0xc8a1ecc35b0b6e 0xf742df43e79976) (w 0x36452543f19722 0xfde350835081b3 0x4a11dc23b0025 0x8bc00942e585ca))) (q (q (w 0x8f611e8012845f 0x4a1fec6170025 0x181c00944038c32 0xac615880128823) (w 0x4a154c2a90025 0x1ac009441f8c42 0xaae155801280d7 0x1ba146c2930519)) (q (w 0x9fc009406f8526 0x19e033801284ff 0x4a141c2830025 0x9f4009427984f2) (w 0x18e031801284fb 0x4a212c9670025 0xa4c2fa42a38546 0x10b652d80128857)))))) (q (q (q (q (q (w 0x4a220c63d0025 0xa4c5cf444791e2 0x115e149887488ab 0x4a237ca9d0025) (w 0x8dc0094471928e 0x85610a8012846f 0x4a016c02d0025 0x12ec00940898112)) (q (w 0x123630f80128913 0x4a252ca270025 0x146c00944a795de 0x12ee6cc8012895b) (w 0x4a12ac2550025 0x15fc00944bd8c26 0x132e27980128983 0x4a26ac7a30025))) (q (q (w 0x3ec00944f38c12 0x13de2d0801281f7 0x6fa22fc45f0025 0xa8400941bf8526) (w 0xa4e22684ae8027 0x3c150c1170f99 0x3a44f6444d802e 0x6422640e9877a)) (q (w 0x2f7404e8c14877b 0x17142b68395072e 0x2f605e8716813b 0xe563e7802f10f1) (w 0x52226cb0b0fbd 0xd42fb40158256 0x2a84145859718de 0x4ae23a80ae806b)))) (q (q (q (w 0x2c12257c5d11189 0x9642d344f98716 0x3540a044fb8502 0x106c3c640d5823e) (w 0x2efc3e1411f8c02 0x13fe69987fc8837 0x14a280c5c70fcd 0x304c3ff450385ca)) (q (w 0x21ca284c49d0c9e 0x1a641a0451b8d2e 0x1d415c82bb02aa 0xbdc1ae832b04a6) (w 0xccc20d87e480eb 0x14243f483390fd2 0x94e19287f482ab 0xae60c9818b0ffe))) (q (q (w 0x1ff215dc38b09ed 0xcc4343415582aa 0xcc60a680590106 0x2c7a118c4910461) (w 0x4340818115022e 0xd0622f84cb022f 0xc943fa88eb08e9 0x304c25887ff0186)) (q (w 0x1fcc19182430ff2 0x9041d487fd02aa 0x5543f981170646 0x482061c3370f86) (w 0xd7454f87f511d6 0x45c06183070fce 0xcdc3e181550fe6 0x2643ff40c38fd2))))) (q (q (q (q (w 0x9543f382c50d02 0x1fa408b83410312 0x1ff41fe81550fe6 0x8d2061c2b90186) (w 0x16f43fa86231abe 0x1ffc15c8369064a 0x7bc18481890c62 0x1fa40aa87f30186)) (q (w 0x5c60ff81708187 0x1ff40ffc4f30a01 0x9063f480c30fca 0x1ff215cca250fc9) (w 0x1fe410d8435167e 0x1f9412082b9044a 0x14643fe40c38186 0x45c0dc87fc8483))) (q (q (w 0x9043f281550fe6 0x227419142b98fd2 0x9043f282430ffa 0x1a2434242418572) (w 0x1ff40ff87e88573 0xb1619b81ff8fca 0x51a192c45f03fd 0x294c4db871f01f2)) (q (w 0x2f74127801d0592 0xe6c1958795023a 0xbf41ae830b065a 0x1fe42b685c504aa) (w 0x109418980c30482 0x1f0c0e781ff02aa 0xc943f387e9058a 0x18944db8c0e81f3)))) (q (q (q (w 0x30fc21b89710b3a 0x1a3c05a897306ba 0x13fc41f86b50fce 0x1f0c0e7814703ee) (w 0x1ff407c80d3021a 0x7fc0aa87f30186 0x1ff469983590fd2 0x43660987fc81f3)) (q (w 0x3e40aa802b0d59 0x9043fc80c30fd2 0x1a4c2918b7a8057 0x4343ff87590832) (w 0x3e42fe85ff0fd2 0x24b20fbc2410ff2 0x17fc0fb8029068e 0x1fe4061802502aa))) (q (q (w 0x1f0c0e780f90482 0xe6a0fbc7e90056 0xac3e181cf06d2 0x7fe3f4810d0ffe) (w 0xab437b8c7d028d 0xb5c16c8d17064e 0x162c205821f03fe 0xac3e181cf03ee)) (q (w 0x30c2b685c5004a 0x1ffc07c82410ff2 0x1f9a015c7e9021a 0xe5c1b182dd16c6) (w 0x4343ff87fd0056 0xda43ff40c38fd2 0x94a07cc7e9021a 0x1fcc28f84a108ea)))))))) (q (q (q (q (q (q (q (w 0x6cc3fe82dd02aa 0x4343ff802b0186 0x1b1c34786b28187 0xac16e80f90186) (w 0xae08687ff0ffa 0x2d2061c5df0641 0xac3fe86eb0776 0xac3fe86eb0d66)) (q (w 0x2d60ef84468057 0x30dc42540f9862a 0xaa086c7df115e 0xdec05241198232) (w 0x3c458740a5820e 0x77e0c5833082ab 0x2ea20fbc23312a5 0xf241ba80fd092a))) (q (q (w 0x9060b9833e83ff 0x94e01583a90e6d 0xe9a084c1090055 0x79401542ad80a2) (w 0x77c4e5854c858b 0x177c227818b053e 0x21420efc4e300b2 0x5a4257432599c2)) (q (w 0x37607780dc82d3 0x1e3a077c1130055 0xc45741138c6a 0x8421186050663) (w 0x17e434186771596 0xa1c33e86810226 0x79435c84e70f1e 0x218219fc43303ae)))) (q (q (q (w 0xcfc302874103aa 0x17e421981e3026e 0xa1c33e86810226 0x32bc419433f8f1e) (w 0x10cc2088741117a 0x8f425d43758bf6 0x17e4183837486f7 0xa1c089867d0d02)) (q (w 0x192431f86dd0f1e 0x78433b833f095e 0x19c1bd433f8f1e 0x9640c4808486eb) (w 0x44c19f86770d02 0xf4443541138f1e 0x13742708d07001e 0x4dc25781d50962))) (q (q (w 0x7940eb81050d06 0x1b7417841e58226 0x75c0f2867d0cee 0x6140188bab03c2) (w 0x414340800f02c2 0xad433e8c0d0226 0x75e0f1830716c6 0x22ba0f2c06907a5)) (q (w 0x147c453887f0c52 0x31140a589cb18e6 0x19dc27d85db0042 0x3c316878f0d06) (w 0x414028824503ca 0x75c34081e30226 0x52e4c688328227 0x75c08988bd060e))))) (q (q (q (q (w 0xa9a089c78f06ea 0xd3469482a3047a 0x19c082811302fe 0x2a3c288800e82ff) (w 0x44c082867d0162 0xcc2ed859a801f 0x41434081870062 0x263445e40b18226)) (q (w 0x5fc00788330162 0x2634448400f860e 0x19f43f5805f0d62 0x3c3cf8431085e) (w 0x2c6183830f061a 0x3c33e82af0fd5 0x2c6058830f061a 0x12bc19c861b0f69))) (q (q (w 0xc34007879f0162 0x1aca007c307061e 0x81a058c2dd0d36 0xff44488333131a) (w 0x9cc0a8411386b2 0x5461b982fd052a 0x5fe2b785fd0b15 0x44c0ebc2dd1915)) (q (w 0x75c1dd819e8227 0x2c4257811305ba 0x1624113831c8163 0x44e2b685c512ae) (w 0x2c616e8bb90161 0x75e13882730ac1 0x13b20ddc5fb0375 0xd14182858904e6)))) (q (q (q (w 0x1ecc0a783430986 0x13d452f86c70a3e 0x1134430414f8d2a 0x796069812083c7) (w 0x37a05ac27b0169 0x37e33a867f0d2a 0x31a11ec0b110fd 0xc63340c783de)) (q (w 0x29618a80a484b3 0x8e62bd823912a9 0x25a138c39108d9 0xaa04bc281059a) (w 0xb842584273830e 0xb8c32b42818926 0xad64c486b08547 0x29d2166c38d095d))) (q (q (w 0x46c2ab814508ca 0x1cc14f82bf0a3e 0xafe26d8491029a 0x4dc1c783130675) (w 0xb8e1aa84ae85bb 0xbc62c789a7114d 0xd8c17888eb0389 0x237c537819e838b)) (q (w 0x59a0cfc173053a 0xc161b4833711d6 0x1a84182820b1051 0x2c445381c51082) (w 0x1b742c741c5914e 0x7160e284af114e 0x103a0e8c27b03a1 0x4f4155427b9882)))))) (q (q (q (q (q (w 0xcfe36e84ae863b 0x12bc0e8878f1451 0x41422e821103aa 0x71401787c7001e) (w 0x20ac24082b88423 0x54a15cc9fb0946 0x19241fb842b0dba 0x3422e818703c2)) (q (w 0x34a4108800f0ace 0xbc3e381051066 0x19540274153838a 0x7862bc8a6d0c8e) (w 0x165c32a8653009d 0x1e3c04681e10eba 0x13e2bc800d0016 0x13c634828707ed))) (q (q (w 0x237c3588add0af2 0x54c25780cd0c1e 0x4142b3845d1a52 0x71401787c7001e) (w 0x56c3a5404f9066 0x12bc324895107ee 0xcc56e820503aa 0x13c034803100c2)) (q (w 0x3c41981050ace 0xc60e2802f0f8e 0x10cc36e82071925 0x5742c083aa809f) (w 0x20ca030c3570bf2 0x23405580a9009e 0x71401781d5095e 0x208c36e8176809f)))) (q (q (q (w 0x27741ab89eb041e 0x159c0b0882b01a6 0x12bc0278add0936 0x20cc22e81d5105e) (w 0x71401787c7001e 0x13e04680a900ca 0x13c032c2e71065 0xa74252879e809f)) (q (w 0x1a646f806f0112 0xfdc65182850f3d 0x754257864900df 0x3c22e808100d2) (w 0x2a60e2802f0f8e 0x25440ea8649095d 0x13c03f815b00d2 0x3c419845d0152))) (q (q (w 0xc40e2802f0f8e 0xa246478d1e809f 0x7542578ca30f3e 0x13c00783f70062) (w 0x20cc01787c70f1e 0x11844194069838a 0x71401781d5095e 0x1fa034c06900ff)) (q (w 0x20ca03fc8330c2a 0xa2410140a98c0a 0x18cc03041058696 0x71401781d5095e) (w 0x1fc56e81050152 0x1e3c647803108ba 0x20cc3e3800f009e 0x13e0e2802f00d2))))) (q (q (q (q (w 0x12bc027838700dd 0x1f1c007883303aa 0xb9c01881c5005e 0x117415740319066) (w 0x7542578833009f 0x1860e2802f00ca 0x11b433b83b90571 0x1b743b886d516c2)) (q (w 0xb5c1ad8199063e 0x280c47280dd05b2 0x75441784af00c2 0x244c2ac851f00ca) (w 0xc401585150392 0x714419845d005e 0xd7416b80a08063 0x281c0e4882705fa))) (q (q (w 0x1ca46c44061903a 0x14bc207832d0a36 0x20bc41382fd06ba 0x184286851315c6) (w 0xd842348833005e 0xc60e28031103a 0x12bc066803b033d 0x20cc22e8031055e)) (q (w 0x1d2018c1c5071e 0x1d3c3a2835d013a 0x8844d880070e62 0x1bcc0fe8a088077) (w 0x10fc257403b8076 0x12ac13d82b280c3 0x19c0c34065944a 0x3ec0e887eb0f1e)))) (q (q (q (w 0x343400784af12fa 0x564015864f0112 0x3e0e2802f0fbe 0x2384543820d0075) (w 0x564007884b05ee 0x192007c1c50062 0xee16d8a87174e 0x3e0e28031001e)) (q (w 0x714007804f00c1 0x13c01d81c4809f 0x310418b40318062 0x14da01dc2db150e) (w 0xd6c436404f8852 0x1961d784ae80c3 0x12ba034c6fb081d 0xe640ff406f954e))) (q (q (w 0x19d41f98b9280eb 0x226058886080ff 0x71204ec1c510ad 0x3340e240a18c9e) (w 0x4e55080128153 0x12f2066c5d9052d 0x6c00840fb85ca 0x41617684428023)) (q (w 0x30a0a9c30d09a9 0x1aac47340c385de 0x5de24a825a82b3 0x120c3c485073d) (w 0x10417d4005881a 0x7162b9826e833f 0x102a025c2d90095 0x1a6c25741d18ada))))))) (q (q (q (q (q (q (w 0x78626d890483ab 0x12ba0ffc689095d 0x1a9425742038d46 0x64e0c984ae840b) (w 0x12ba103c6e5095d 0x10c257420d8d9e 0x83e31984ae8087 0x12ba108c63b095d)) (q (w 0x14fc257425b8702 0xa1e1c184ae84df 0x12ba144c385095d 0xe1c25742978712) (w 0x7ae0f584ae853b 0x12ba157c3db095d 0x1b4c25742b38dae 0xb6e36a84ae8573))) (q (q (w 0x12ba173c6d1095d 0x1ae401e42ef8db6 0xbde35c84e6807b 0xaa17dc6b909e1) (w 0x57c015415d82ba 0x56e0ad802a82bf 0xaa0b0c1610055 0x3fc015406b80d6)) (q (w 0x406080802a81ff 0xaa0f3c1e70055 0x43c015417d82fa 0x446088802a821f) (w 0xaa033c0670055 0x764015406380c6 0x7a60f4802a83b3 0xaa0c0c1810055)))) (q (q (q (w 0x60c0154185830a 0x1b60b7806c8057 0x7d20c1c16f03e5 0x17bc3cd416f82de) (w 0x11f40d180650d52 0x7ce1f581490bbe 0x7d6311836f0085 0x2ffa1a1c2110571)) (q (w 0x7a426c43458d52 0xa7c55c885883d3 0x3fc3da434b87ba 0x1ac15840ff821e) (w 0x134c0d682f6821f 0x6b44a182f6869b 0x124411880730f62 0x124414980ae80e7))) (q (q (w 0x54c0b08356815f 0x42425b415384fe 0xa4e084872084ff 0xbde28f811b0a4d) (w 0x2a440c280370a41 0xae031802a86ab 0x7fc16681e10c95 0xf020f0c49108ea)) (q (w 0x2c6c36343598086 0x1a2a1a4c6950692 0x8d426d8bd30216 0xc415818b146a) (w 0x124c35080b104b2 0x964063823084b3 0x28ec2c440c789b6 0xeb4063856d0b8a))))) (q (q (q (q (w 0xc41584db138e 0x31e350882f0162 0xd54150811113a9 0x23942dd816108ae) (w 0x2e4c01284dd0316 0xc41580c71046 0x109c35083690162 0x31e697882f0926)) (q (w 0x2d9a12cc14d0641 0x306193841d0182 0x602055c0ab08fd 0xd5c0f3828d1622) (w 0x10cc0b084570f56 0x2eec509816a8643 0x1bac1c78b6316aa 0xec4222416b8882))) (q (q (w 0x1762ff851700ba 0x1bac0b5833315bd 0xc9e0f78a9282d7 0x10cc043828d02c9) (w 0x1ce26d807282cb 0x271a0d2c1ad0349 0x1f20d6c401080a 0x814101828d847e)) (q (w 0xc8a1aac1930cf2 0xef4569436181de 0x5a40c9828c86df 0x248a146c2e306aa) (w 0xdd62ef83eb062a 0xa1e14482870119 0x6de16681ff036d 0xe0616681ff05cd)))) (q (q (q (w 0x11cc15981ab0265 0xb340ff84cd09ae 0x327a00bc017047e 0x70451041338906) (w 0x43412b8b888357 0x1e6c1e583a5137a 0x28d425884b7092a 0x1f7c0e781071286)) (q (w 0xe5c0d5833701de 0x12543e9423f86d2 0x34212bc0ef0d06 0x24b40ae83ad1886) (w 0xc1c191821b137a 0x41c26f40d181de 0xe5c475851f0366 0x3444258363162a))) (q (q (w 0xcdc11f87df04ae 0x26fc2ff802881a3 0x6ac35f4029925a 0x34645e80a901a2) (w 0x51c0a081fb008d 0x9ca023c0d3022e 0x95c25a81ab9522 0x6cc3ef81c101de)) (q (w 0xcdc05480d1072e 0x71c15f40d186d2 0x11bc08b41c789b6 0x95e1848a16847f) (w 0x28d21c1c33706f9 0xc14058438581de 0x8fc22f430581a2 0xe1e47280b0847f)))))) (q (q (q (q (q (w 0x16a41d0438986d2 0x2bcc6ac85590e3a 0xe364da83c3078e 0xf8a13ac2750d69) (w 0xe663418391892a 0x28d442181711055 0x2a40018acf0212 0xdb435a439b860a)) (q (w 0x2b3c35081091286 0xe6c054838f09d2 0xe7e1fe883e8737 0x16221d0c2dd0491) (w 0x17142b6892d068e 0xeb40a0811b0462 0x136c51a8bcd01a6 0xd1e1d0839f039e))) (q (q (w 0x20bc1a38c231039 0xe6c0b382dd039e 0xd1e05880a9060a 0x26340d4c05f0351) (w 0x5c410b820a8737 0x11d405741718736 0x6ae0d5827e815f 0xd8c105c83f1039)) (q (w 0xe24149816711d6 0x2bf410541678162 0x59e05881671056 0x31c40e8363029d) (w 0x59c2fd83fd06da 0x5c414d882f1046 0xc14054838f068e 0x31c30d8832818f)))) (q (q (q (w 0xec428240c7860a 0x7942ce8c4f029f 0x15b4631854f0092 0x9ca0b3c4b905ea) (w 0x5c623a8119172a 0x11ac62780a3029d 0x10840248171039a 0x15b41f784b902ce)) (q (w 0x28e07180d305ea 0xf7c092809f0841 0x1bdc05188af143e 0x218454089b10dfa) (w 0x15b463188a7018e 0xbd418b822111ba 0xce43ef40a3917a 0x31c43080a3029f))) (q (q (w 0x59e06382908147 0xde451c800713cd 0x287c09284510442 0x22bc54082f5144a) (w 0x28c0b387df117a 0xfec34884ec839b 0x1674160813b0d8a 0x108422c894b065a)) (q (w 0x38c0b887a50172 0x31c430831901a6 0x1c0c3b183e50dee 0x59c3ef8a810442) (w 0x22f411483ef114e 0xc5c05181cd0972 0x13f40a740a385ea 0x22f406388610146))))) (q (q (q (q (w 0x4ee56a814e8147 0x54c033815d0fd5 0x2afc13981811762 0x1eaa0a9c1070232) (w 0x11bc3f5830f02ba 0x59e031806703b6 0x61425b81610f35 0x2afc0b382a70506)) (q (w 0x54c00188af09b6 0x1f7c07187dd1096 0x34c09d88a70522 0x9dc10d887f0632) (w 0x289417a8861044a 0x28e45e80c70146 0x4ee02182070571 0xfa20a9c11104e5))) (q (q (w 0x21820c0c07d0702 0x436086884b06ba 0x9ca0e6c0430571 0xb6a105c1b30382) (w 0x283c0ce81f911ae 0x22bc139818508ea 0x3441ae8a1f13fa 0x19dc17980cf1096)) (q (w 0x1a0c65a83070cfa 0x325c43583cb1522 0x45c09b830b0542 0xc241c7802f013a) (w 0xcfc42540cf956a 0xa8464b8307060a 0x27408b81370616 0x2ad4184838f005e)))) (q (q (q (w 0x82c50340cf819e 0x21ac1e580cf1522 0xc2c1508117192e 0xbc04e81370612) (w 0x212a067cab5071e 0x119c02e40d186ba 0xda44be846e80bb 0x150a105c35b01a2)) (q (w 0x54a10bc39d1a7a 0x72410587eb00ce 0x4bc28f82170366 0xcdc00784dd0846) (w 0x31c45781ff06ce 0x280c235876080cf 0x23744d880f705d2 0x20cc2458a2518c6))) (q (q (w 0xca41278337098a 0x127c50e83df06ce 0x1614063813700ce 0xddc1f78021004a) (w 0x8fa033c5c50ada 0x82e068815392fa 0x1f7c22682dd1066 0x31c1ad802500ce)) (q (w 0x33c1f340678b0a 0x89616e8833039e 0x90c08181b11179 0x494112821b137a) (w 0x20cc33a81ff115e 0x98c1a841b185ba 0x26f412184950d0a 0xb242b18144844b))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c014821f044e 0xa601782d9081e 0x33c0148a0306c1 0x45c2ba4029839e) (w 0xa445e81350bba 0x25f40a981b1044a 0x3441b4836706ca 0x113406782dd1066)) (q (w 0xa643f835b0fbe 0x6c623982af1b05 0x10c14383550275 0xda40a942258326) (w 0xcfc359415386b6 0x22f4063823f83aa 0x9fe0f3808c84c7 0x197c64a83ed0449))) (q (q (w 0x49419742838086 0x1eac0ad808c8523 0xa6e035827282b7 0xacc15c81ff031d) (w 0xccc42e418f92fa 0x83426c426384c6 0x4cc4fa8ab0841b 0x107c08742a1824a)) (q (w 0x36c076827a821f 0x446e8a2506ce 0x7545dc82b481db 0x17c091885d018e) (w 0x6aa091c263105e 0xa0a0d5c2e10212 0x96c1a7426383d6 0x624131427b8232)))) (q (q (q (w 0x1e745e4426385da 0xa0e0928a1f07be 0x12091c1231179 0x32541124005855e) (w 0x81c0a68259044b 0x25f414e8342829b 0xad6102816884b3 0x3cc20c87390455)) (q (w 0x16245b380270ae2 0xecc2e58c910b22 0xb8c0a481aa804f 0x21c00240f3858a) (w 0x80c1078380800b 0x12840048182810f 0x21c1b78205034a 0x784248847500f2))) (q (q (w 0x19423e4009859a 0x60e27b8079842a 0x85400b81310575 0xe0433d820509a2) (w 0x21c23982cd03fe 0x4c62f5862e802f 0x41c4a1879b096d 0x81410183bc834b)) (q (w 0x78602184c08357 0x92c15989650781 0x287c148812506b6 0x141a2420385ea) (w 0x852002c3eb0086 0x7d40de84c1056a 0x14a0dec87f0b96 0xb9420683eb00f2))))) (q (q (q (q (w 0x27445781bd00a7 0x274017835e837b 0x6f617181bd056b 0x6c20f6c1ed0aed) (w 0x844021808d0042 0xb34029801703da 0x2240de82e308e6 0x6c604482b50246)) (q (w 0x120dec04308c5 0xcdc0a5400585c6 0xd7c0d8812303db 0x6c6044809d005e) (w 0x6c215ac24f0ac1 0x3bc12a41b18162 0xd040a986d884ab 0x170464a84c88577))) (q (q (w 0x5a40c980430312 0x3ce07981b082d3 0xb8c15c86750961 0x2341f6818285d3) (w 0x25f4174829d052e 0x4c456c418385c6 0x15b412885cd0c5e 0x344505824b06b2)) (q (w 0x1c0c3cc81831096 0x8a418c80d301b6 0xfa40fa8a250442 0x4c643f82f5115e) (w 0x6dc00b80210085 0x3cc17180530262 0xb8404481231066 0x263409140178362)))) (q (q (q (w 0x48c0a5801680a7 0x11f200bc7df066e 0xb8c0218345055e 0xaec08640f387d6) (w 0x21fc1718009115e 0x33c16e883304aa 0x54c0684131826e 0xfac03c850282a7)) (q (w 0x6c4098810705c6 0x5da03cc089002e 0x26f41328269192a 0xb8c45781f50646) (w 0xb7441980ef0242 0x2240d88017019e 0x7cc32b41218246 0x177c1f584b7041e))) (q (q (w 0x48443f8107034a 0xb7441980ef05c6 0x4860d88089002e 0xb8c16a804b02d1) (w 0xacc4b281928097 0x12c1c9835b0572 0xfa40fa810d12fa 0xb8c067813710fe)) (q (w 0x1052025c8af024a 0xfac079803f11fe 0x49402581070bbe 0x7041718009115e) (w 0x48c0d880790242 0x2c40448017026e 0x5e08c83a28013 0x18c01580c904e5)))))) (q (q (q (q (q (w 0x22bc16681e88057 0x1f7c0f583ed143e 0xccc41982f50672 0x24c004828706b6) (w 0x1f7c199883304b6 0x5a025c0090672 0x12c09f82ed03d6 0xccc19c88330fbe)) (q (w 0xae2004c0b10012 0x64c0e6404b83fe 0x1ac45dc8b4280f3 0x15640cc82708193) (w 0x2ddc1c383b91226 0x280c16b82d901ba 0x77c42c40dd8392 0x95c617832281e7))) (q (q (w 0xd64156826a821b 0x16f405b808b0496 0x48607b81930086 0x21840048337001d) (w 0x8ec5c1400f8fbe 0x8a411081208263 0x62418c8a250436 0x48617a849d0fbe)) (q (w 0x21fc045805911e5 0x8a4110806701ee 0x289446e80010436 0x1f7c19b88330242) (w 0x85a045c2e5093a 0x3441b3897d00de 0x280c00082b706b6 0x10c35d81930392)))) (q (q (q (w 0x12fc06b862e80df 0x28e409685b30b62 0x1642ef826b0496 0x1bf443f87930e56) (w 0x36c1b280670df6 0x410d82290442 0x1f7c17a8a2511ba 0x20ca033c5c50ada)) (q (w 0x2f9c42580670262 0xb943ef808b00de 0x21840048123001e 0x73c0a98396801f) (w 0xbc04e82dd1066 0x3e0048861001e 0x9a017c3b916ed 0xecc0c38b770a26))) (q (q (w 0x21ac53284b4804f 0x8fc007406793aa 0x1be0798850801f 0x22e09181ed001d) (w 0x32a059c0b30341 0x5744de40d7875a 0xe5c0688323130a 0x20cc07781cf019e)) (q (w 0xa41cb40db85ba 0x1f7c06d844c8053 0x8fc00488610116 0x86c1d68c888117) (w 0x36e2b689bf0b12 0x3ce43583910969 0x3c19f898d15bd 0x3c091814b0246))))) (q (q (q (q (w 0xfd4164814481ef 0x17ec06e4121843e 0x119403c86610b8a 0xe742ac835b05aa) (w 0x7540e48515072e 0x2ec03440dd867e 0xa640bc817b0322 0xe5c4df821f044e)) (q (w 0x6440ba40698392 0x1d64033831f01a6 0xefc1d686150c0a 0x1a428b85890d5e) (w 0x89c14c82d705b2 0x17144df839d072e 0x1392033c1c90ada 0x2cc1a28097035a))) (q (q (w 0xb9c06181af011a 0x177c0c9804300f2 0x19a034c33f03aa 0x37404e806912c6) (w 0x177c1f781d5067e 0x25e19b80f680d3 0xa205dc49d03c5 0x2c5a014c1c907de)) (q (w 0x2edc207814501c2 0xb644728367024a 0x2cc3ef88af1212 0x2ec04e80290086) (w 0x1a404b83ef0392 0x48c07b808b001e 0x127403340298012 0xe1a033c025072a)))) (q (q (q (w 0x754045807906b6 0x258c0334069867e 0x3c0ea833f00d2 0xa400481230116) (w 0xedc0904067812e 0x143c29780c102fe 0xbbc28f85550aae 0x1f7c068897d06ce)) (q (w 0xb6402e88e506b6 0x172c0e48a0305ae 0x9402180250326 0x48c04b806710fe) (w 0xa4004808b001e 0x14d404d8552801f 0x963848783009a 0x3c0ea833f0191))) (q (q (w 0xe92007c00f10c2 0xce400740298612 0x1a609f87ce80cf 0xe8c16d81a304fd) (w 0x81c4be825b04b2 0x25e3758ade8117 0x63c0ad82850855 0x19dc43881e706a2)) (q (w 0x96c4be808b0746 0x153a04dc2ed040e 0x3a059c2fd06e2 0x5ac00740bb8666) (w 0x30e176814c8183 0x7640f382df0449 0x21fa064c043040e 0x4ec14482df029a))))))) (q (q (q (q (q (q (w 0x21fa068c0430326 0x20ca061c0430186 0x37605d80530182 0x46c0928231115d) (w 0x9f40ec808c81c3 0x1ac1438b49088e 0x85415882a900c6 0xd6c2db828681ef)) (q (w 0x84402588ae8243 0x79c0a0808d024a 0x48422381b303b2 0x86c11480f7040a) (w 0x229c3ef80eb13de 0x782025c83305ea 0x9dc02580c30376 0xce441987df114e))) (q (q (w 0x3c09180c1040e 0x554012404b81ba 0x88401c8147036a 0x3c449a89ef0766) (w 0xbd445181330386 0x1f7c00481230a2a 0x30441988a70672 0x11c2012c00f0096)) (q (w 0x4040be87eb04f2 0x339c2c440398222 0xe3c0b685fb042a 0x3dc10a8c808097) (w 0x8410188af04de 0x844159804b10fe 0x79c0ec808d0072 0xbd42288121088e)))) (q (q (q (w 0x9dc2b685c50fbe 0xac17340399066 0x1124064835508fe 0x7840c4808b07de) (w 0x9dc0618043037a 0x2409180390326 0x37401280c100ce 0x1c40264025801e)) (q (w 0x94103800e8057 0x3c060814e804b 0x85405382b08073 0xb6c0d1826f02de) (w 0xe8c5db88af03fe 0x81c071813704ee 0x24c10d897d04b6 0x2401c80e311b6))) (q (q (w 0x9441980dd001e 0x1e7a004c0bb0182 0xb6a007c0fd0216 0x960ff820504de) (w 0x31c01cc16b103d 0xba025c0091066 0x12a017c5130bfe 0x4fc1be404b80a6)) (q (w 0x14e09f87de809b 0x19e00483830095 0x1f7a038c04b066a 0x1c6038808b86fe) (w 0x1a540ab40a780ce 0x158439980c50b46 0x48c0bf80e90826 0x75c1a440bb8012))))) (q (q (q (q (w 0xbf41b98b6b1346 0x55c06240c18d2a 0x30e20985610e66 0xd442fe826d07c1) (w 0x1a4431286c506b6 0x30441b86a10186 0x7ec18480bb044e 0x2e406980ff161e)) (q (w 0x242e2802f0ada 0x167415a40bb8246 0x1a541b98b6b194a 0x31441f8836818b) (w 0x26fc0bf80e90bf6 0x242e2802f0ada 0x167406040c58246 0xc8c183883706e6))) (q (q (w 0x31410d821f044e 0x15b42e2802f0176 0x2ee00481230172 0x34c07f80830649) (w 0x268c06f82f68183 0x13ba062c373123e 0x2d8c191825d0c8a 0x31441b8307107e)) (q (w 0x143418040c98696 0xecc01780e915d6 0x32442885cb049a 0x48c00188590182) (w 0x30a017c0bb0012 0x214404c8c910bfa 0x2c3c3c3808303de 0x48c05c80d301fe)))) (q (q (q (w 0x2400188590316 0xc1c04c88368107 0x89c04183230d02 0x624017821b043e) (w 0xc42c80bb0316 0x255a017c0090246 0x20e09180db1266 0x32942ce82c10719)) (q (w 0x20dc1b9891f12e2 0x23c041818b1ab6 0x9cc0ce81b303f2 0xeb454885cb030a) (w 0xe1424880f310a2 0x4dc017809d01de 0x48c05c800310b2 0x31c43080a70012))) (q (q (w 0x20a017c04b0012 0x20e09189bf032e 0xbe0258333005d 0x226205cc29f0189) (w 0x19c05dc0e50386 0xbc05d8071005e 0x148c15e8ac480cf 0x247c17e829512e2)) (q (w 0x98423288c880e3 0xfbc2ef84db082e 0x71422d40c1875a 0x13b402485fd0d22) (w 0x8c37b80c110a2 0x47402281fb0226 0x4540a081470f6a 0x216404e80d30206)))))) (q (q (q (q (q (w 0x70c09189610006 0x86c08640238012 0x124426d81c70336 0xc8c10d80828183) (w 0x1740a88837060e 0x8c06088510122 0x216404e856d0b8a 0x240e181230006)) (q (w 0x16ec37082748047 0x1c441b83070d42 0x62c15f885100ba 0xc42c84910046) (w 0x29c0e1804b0246 0x2184033809d005e 0x12c1998009018e 0x163c37588a68047))) (q (q (w 0x31c1998088805f 0x8e011804b0012 0x12e18a81190291 0x9aa02ec2cb0079) (w 0x16c41ee824b1aea 0x138c0b68623051e 0xff402f80590bbe 0x8c430885110b2)) (q (w 0x17142b680090152 0x2a449b83390246 0x19e00480030046 0x2a4033833900dd) (w 0x2182033c0090006 0x22a037c0230352 0x2a4033806f15aa 0x2182033c2f50012)))) (q (q (q (w 0x20e19c80718396 0x48c2e58023004d 0x8c22087de804f 0x17ec038808309fa) (w 0x2a40918067004e 0x43c09440278012 0xdf41fe823b0176 0x24dc0048861103e)) (q (w 0x8c22040678046 0x20e199883280e3 0x9c498806700e2 0x1332013c0090152) (w 0x110404e4067869a 0x9e0118027114e 0x10540368267054d 0xb3c165803f005a))) (q (q (w 0x11f401e81f108ee 0x100c20880a508f2 0x177c0828375042a 0x241f5804b020e) (w 0xb6011831504ee 0x86c05a80af0551 0x38c04988db07b2 0x114418a802304ee)) (q (w 0x2f4a025c2f50246 0x74c250847900fe 0xc54025811902e2 0x12e24884750042) (w 0x173450f86c1098d 0x12c457812507be 0x2443f82f50ada 0x48c05888330fbe))))) (q (q (q (q (w 0xc541c5853a8097 0x1fe0c484750256 0x212c07c80b505a5 0xa443d3835b0496) (w 0x12c03f88af143e 0x243ef82f5005a 0xccc419831504ee 0x22419c80b10046)) (q (w 0x1ed2016c009018e 0x4443f5404b822e 0x2fdc0b3407f8202 0x246139829b0117) (w 0xb400480a90111 0x20ca053c339014b 0x2efc1af40a98162 0xccc05480a7015f))) (q (q (w 0xb417840a5814a 0x1ac045402d814a 0x9e013802c80d7 0x5ac0a7408b893a) (w 0x132c1bd86ec814b 0x2d604588a6814f 0x2f624780bd0281 0x79c0ae80a70119)) (q (w 0x1fc048818503b2 0xc0a046c06b0996 0x8c04640918bc6 0x222421e8090811b) (w 0x15c40fe83dd0b16 0x21fc1b584d70b96 0xb0c08d811d0a3e 0x268c48f80b90b3a)))) (q (q (q (w 0x1a541b98971194a 0x22c0c5808d1096 0x114400188af0922 0x20cc004802d05ea) (w 0x29409180b50666 0x2342e280a2811b 0x48c19988330012 0x31c430407180e2)) (q (w 0x952046c0710012 0xff440f86b50cfa 0x234063880700be 0x1c404e80230012) (w 0x20c430405f8116 0x236199809700e3 0x8c08f8ad70fa9 0x17c0e1800912c2))) (q (q (w 0xe7c41b4091805a 0x2442f1809792e2 0x25a051c0090046 0xff4004865b0c46) (w 0x112c05540978046 0xff40c482b1012e 0x1cc0168023126e 0x24016800310b2)) (q (w 0x177c4cb80c080e7 0x48c016805f0386 0xcaa04bc0230476 0x7f433785b10d7a) (w 0x1cec05e822b0402 0x22c01183030826 0x70c00489610006 0x17142b6802d00be)))))))) (q (q (q (q (q (q (w 0x1a441f040a58246 0x25c42883b1014a 0x1624154826d027a 0x28c1fe89bf03a2) (w 0xb40018859126e 0x207c011823b0012 0x1cc09185c50ada 0x1c4011881f0476)) (q (w 0x1c6004808d06fa 0x1c4017c02f0139 0x10e42ac40718116 0x1ce04885170b12) (w 0x92c02484211295 0x624070826b10fe 0x1a44039408d808a 0x15b42e2866f0a0a))) (q (q (w 0x1bec10d8147011a 0x22c4b088c70c3a 0xc6c11086fd0dee 0x47409182f508a2) (w 0xb40e180090282 0x8c13b805f01c6 0x13cc049402d8fbe 0x1c4016802300be)) (q (w 0x134038802d06fe 0x9c038805f0012 0x207a013c3390047 0x8e0118027066e) (w 0x8e011802700dd 0x2601180c70011 0xa9400440238b0a 0xb62448008804f)))) (q (q (q (w 0x434026c0cf0645 0x10400d89d10486 0x1f202fc0ef0012 0x64c020801b0086) (w 0x27f402f406f8012 0x8d202fc86106d2 0xbfc1f483cf0356 0x6c121806f0b36)) (q (w 0x17c037c0090082 0x20cc0418861019e 0xc2c014405f826e 0x2744121806f0b36) (w 0x1f2c00480410036 0x20cc041833706fa 0x264425401b80be 0x17e2ee80088053))) (q (q (w 0x22037c3c90011 0x90c0044071878a 0x20e2ed800880e7 0x22045caa10011) (w 0x15ec004408d8af2 0x24e2cf80088123 0x2204bc5990011 0x165400440a387aa)) (q (w 0x29e1e78008814b 0x22055c3cd0011 0x8cc00440b5848a 0x2f62cd80088173) (w 0x22060c6030011 0xa2c00440c593a2 0x3265848008818f 0x2206dc25f0011))))) (q (q (q (q (w 0x2a6400440dd846e 0x38666b800881bf 0x22071c9c30011 0x129c00440e58e86) (w 0x3c6256800881d3 0x2207bc1a70011 0x11ec00440f981f6 0x3fe093800881f7)) (q (w 0x22080c7410011 0x104004410b886a 0x4362e780088083 0x22087c2130011) (w 0x6e400441138ea2 0x47631680088237 0x22011c0230129 0x4400440958f5a))) (q (q (w 0x47e2b280088023 0x22090cd270011 0x5cc0044123848e 0x1de03b8008824f) (w 0x22094c43b0011 0x634004412b826a 0x4c60a18008825b 0x22099c5190011)) (q (w 0x31d400441358482 0x50e24680088277 0x220a3c19f0011 0x77400440138026) (w 0x52e0fb80088293 0x220a6c4f90011 0x1d40044035806a 0x53e537800880eb)))) (q (q (q (w 0x220a8c2390011 0x13c0044153992e 0x3360668008809f 0x220aac60d0011) (w 0x40c025400997de 0x1aac098404b822a 0x62c07d82c68207 0xc05f88af1096)) (q (w 0x28c249801b0082 0x22bc030801681f7 0x1f7c17a831903ca 0xc5400d801785da) (w 0x62408f80bd01f6 0x1f7c0168a370082 0x32a07dc01b05ea 0x8d4098830f0eba))) (q (q (w 0x236c42580d317ee 0x12440c580270132 0x1040278003115e 0x5a08ac21b0312) (w 0x3ec51b8115062a 0x5e00d82f50fbe 0x5a07dc8f90215 0xb7443040178672)) (q (w 0x45600d801706fa 0x6c00b861b10c1 0x57c137850a802f 0x8144a1842f09d6) (w 0x43c08a41318752 0x8d4067803882af 0x1cc02081271056 0xe610d8003144a)))))) (q (q (q (q (q (w 0x55c01c816b06f9 0xe608a80b1022a 0x218406f820501a1 0xfbc03b87df05ba) (w 0x37c13783e880ef 0xd5415182e700fa 0x81c0218189028e 0xe403b81930082)) (q (w 0x1f7c00d82dd10c2 0x6c16e886104c6 0xe411f80390fbe 0x28c08880ca8073) (w 0x346039810a80ef 0x10ba088cc2b0469 0x124c0ac810301c6 0x16f408883e88207))) (q (q (w 0x1f401c8075018a 0x64c02181890082 0x2942fc40c592fa 0x12cc137811f1512) (w 0x6fc18880fd14e6 0x13742488235064e 0x1f4042835507d2 0x1040218189009e)) (q (w 0x31403a81930072 0x5c01c801b0626 0x174c0334017805a 0xe402084dd0316) (w 0x62c248810301c6 0x6e01c804109ba 0xcdc09987891039 0xe426e80270922)))) (q (q (q (w 0x92200dc0170036 0xcdc00b801b0266 0x8fc00b80b10072 0x1df41584017802e) (w 0x30944bc401b818e 0xeb43be8037030a 0x20cc17a80fa804f 0xc840b0807a806f)) (q (w 0xde04580368073 0x1a2c096811d004d 0x104355803902c2 0xc6c10d8029002e) (w 0x1f7c17a80eb0176 0x62c0c48833114e 0x5c02080370662 0x86c08540278672))) (q (q (w 0x1f7c41980eb11b6 0xa619c8017114e 0xa201bc3ad0125 0x344013c02701be) (w 0x1aac18386848053 0x37c04c84971096 0xa40c580410312 0x2182013c331004e)) (q (w 0x5c01380298142 0x4a201cc16b004f 0x2d43da8499061e 0x26441b810f0172) (w 0x21640c580410312 0xe401380310006 0x10406d4003802e 0xe01380030073))))) (q (q (q (q (w 0x1e2013c017114d 0x32541aa810d14a2 0x624021820705da 0xa82027c83305ea) (w 0x22bc19c87df01d6 0xc013804f1066 0x9e03880928007 0xe199816b0005)) (q (w 0x5c027c03110c1 0x4cc40f40678006 0x19c00b80718062 0x5c0f140678006) (w 0x19c001833700eb 0xc01c80668007 0x22bc030835e8007 0xc541f5853b08a6))) (q (q (w 0x20cc19c8189069e 0xa401cc0030232 0x2b543ef4061802e 0x1d203cc2f500cf) (w 0xc0308039000a 0x23c16182c8800b 0xd6c0ed88690d8a 0x1024111821d069e)) (q (w 0xe6075811911b6 0x5c41988a706be 0xb619c8003005a 0xfc404c818b1055) (w 0x1043e3881d06e6 0x18405788a680c3 0xb40c480170006 0xb600b80290672)))) (q (q (q (w 0x10402182e30301 0x48c1aa40618326 0x184020804305c6 0x624002802d00c3) (w 0x309446e40058006 0x20cc00280170672 0xb453b809c805b 0x1600b8833000a)) (q (w 0xa3200dc08b0035 0x1841f580f70022 0x104021818905c6 0x5c19980288023) (w 0x2c40018011000a 0xed453340038006 0x12d405a83a8800b 0x1fc095806f012a))) (q (q (w 0x23426440118256 0x9a00bc6790d02 0x9e0a4805f0806 0x1faa008c011114d) (w 0x9ac02b805502c6 0x10b425d8bf70272 0x17c13b8149004e 0xd5a014c06b0006)) (q (w 0x56c175805708aa 0x17c0488219061a 0xb60b086ab0866 0x9ac09c84551939) (w 0x59421782df00aa 0x115c219805f005a 0x16c00302c2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362584117),(1,102),(2,866596112205286806849086726214),(3,222653386473476),(4,15235137703),(7,7859123712403906404404),(8,138551954669596),(9,2023468),(10,47833118294047),(11,135255165714636),(12,128657491853475),(13,8560244123285209776172),(16,13423403111),(17,7305721347306229760024),(18,1153041915560050814),(19,13758963756),(20,9298064342790137282588),(21,1188989886124859396),(22,66196105084316121980837916),(23,1736788),(24,116560312934465),(26,8560262144831886925868),(27,129757942677573),(28,3914968081466402054506368706248729),(29,1787975784867446829),(30,1076488965479981159),(31,14362927207),(35,527417166126368091552641974297),(37,959372285894213781),(38,815241702440181785),(39,1135023667216285793),(41,138548666081309),(45,900803498022609028),(46,1076488965278654567),(47,1908937),(49,79724055724060),(50,122610244370528),(51,1134990674685763634),(52,900803493190082589),(54,918813498284212253),(55,14295834821),(56,1139527266843656289),(57,1482917),(59,7859213778897553072156),(60,138548666343477),(65,233),(67,1153050711652548704),(68,12885688384),(69,1941548),(70,1925347),(72,1859747),(73,129757942939812),(75,129757943185572),(77,7121285454857947684892),(79,3837251568588969656337),(80,14228119617),(81,14295801989),(82,15906414757),(83,14295867589),(84,12080382004),(85,13490495621),(86,8560230599291517042833),(88,2072672),(89,14610285209576854913028),(90,1351813),(92,1351843),(94,127558517031076),(95,4685909876325231206428),(96,1941739),(97,17614096571487242375376374920693096452),(100,2072811),(101,7859213803088084369505),(102,13758963876),(103,12013019161),(106,391830761713639443),(107,7859213778898559705157),(108,46730922057736),(110,129204428759084),(111,1941722),(112,128657491927237),(113,972894631594500229),(114,972894630990749874),(116,14295834668),(118,292763116125921309),(119,117110136283164),(120,1605676),(121,117111143178388),(122,139105000063029),(124,17181573164),(127,138003005005972),(128,15906586757),(130,129755862540384),(131,119311307448416),(132,117108257234972),(137,17181941961),(139,959366237305086017),(140,106113677393948),(141,16980025507),(143,1044959372995371172),(144,2072826),(147,2072827),(149,14295834787),(151,9076770979995400216723),(152,36391937033082632644865325209702113308),(153,2072629),(154,2072620),(156,95668720124007),(157,118761551634580),(158,11476983911),(159,3557007385),(161,1044952225296973868),(164,1351724),(165,1044931882318585992),(166,1153049061714428000),(167,1925284),(168,1044952225028677795),(169,117110002057349),(170,15234908292),(174,102814740275228),(176,120409073868828),(181,2072769),(202,1697253593662491852804),(219,968391031161602144),(241,138552693751960),(245,141300197212256),(255,16577650814),(259,17248559230),(260,9335119983066211352600),(261,623986162110304106368490528812),(262,77380070935857236938834016),(264,16040452222),(278,264937002018468247098760511492),(279,11074297900),(286,13422559304),(287,2072702),(292,963869284827406388),(297,972894628373102620),(299,12148039828),(315,12953460780),(317,869297540876206108),(320,986405426651365472),(321,7423673907866782897467568540762137),(323,106115691053182),(329,118211795427356),(340,1062946280492531756),(341,8707655929794820931628),(344,1062946280089681964),(354,88520954478620),(358,122609975935072),(368,119311307055200),(369,17248010336),(370,1450028),(380,954878033189175392),(381,1157563655585259617),(394,17248559200),(398,71333117363368374190268460),(423,106115624075360),(431,10201333784),(432,959366238378950684),(442,130855374168160),(446,105563317854232),(460,117112149811348),(466,108312768168068),(491,954875284611965060),(492,58337718294871773251051524),(501,14027399264),(502,14026940512),(515,38387232159450402956763158),(518,119310501748832),(535,120407396073604),(555,120409073803309),(569,119311441272928),(570,119311441764448),(571,122610245099616),(574,1153043564894748768),(575,941364485729419361),(579,972888033585070176),(592,1153043564894355552),(597,240180014621494573192085487634),(615,1837526928593756245),(620,1153043564357484640),(643,110514207400032),(665,12913288357932669026334),(688,3911115109376611991556),(742,495452590436966473),(773,959369536980811908),(781,8523358261),(835,70125667436400930001584260),(891,216056316706820),(893,218255339962372),(902,3350793),(912,118211795427476),(958,116561655931021),(1013,138549337931908),(1074,1053962173800874068),(1133,3557064724),(1134,434196),(1137,1062977069368344687),(1138,53330676531229),(1143,3959857172),(1185,120411020501140),(1223,29139474128901),(1253,74357018553099709329178777),(1261,46732801245209),(1278,35738288889881),(1281,53330676416541),(1295,47832916967449),(1298,434212),(1301,463922444504809545),(1321,213857293451268),(1339,5704687645),(1344,3556974611),(1347,5704687635),(1366,46733204037657),(1415,53332421550100),(1426,16979574848),(1444,138554170360012),(1470,1022435876964696212),(1476,1058448727910678691),(1480,47833453936665),(1491,6510092319),(1503,5704687641),(1512,51682885673030),(1532,463918595274227737),(1575,3837359656632179630088),(1626,118761551708293),(1664,79792941346134117385961476),(1692,47833453600787),(1737,1220661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xb405c80b5085d 0xac06c402d88ae 0x133c2b080c30e1a 0xeb405e402b8a26) (w 0x874111802b0952 0x3ac19e88db161e 0x2d22015c5e1011a 0x1f7c419802b019a)) (q (w 0xae016805f07de 0x86c3ef89db1065 0xa601480110056 0x1f7c4198aad1095) (w 0x4619980290022 0xa627481090275 0xd3a008c3390021 0x1364032803d05a2))) (q (q (w 0x4141ba80df0182 0x46400183eb062a 0x14c41940118022 0xce419980110057) (w 0x1bc02f80348023 0x1bac089402d89d2 0x32410440118022 0x3ca01ac1270d6a)) (q (w 0x9aa020c06f01de 0xaa4031813d00b6 0x3c40a482b10146 0xc17680110116) (w 0x2d2405c8b888087 0x4f40ae81610fd6 0xf64053835106a6 0x39c065860b01fe)))) (q (q (q (w 0xc008807701a6 0x10c05f884b0632 0x20cc3ef82f50106 0x15619c883300a6) (w 0x9dc0a480830035 0x154453401b8022 0x8bc04b405582d6 0x127400d40578122)) (q (w 0x15403c883280b7 0x6a02ac16b0672 0x10e041801b8086 0x11fc10880090159) (w 0x3e40a18659012e 0x9dc04580830292 0x4402a88a7040e 0x35c627400980b6))) (q (q (w 0x34c37d80b30092 0x23745408223043a 0x172404d884b144a 0xc45387df0022) (w 0x44004887f00aa 0x20cc17a80671066 0x260b583390056 0x6e04183390035)) (q (w 0x244015c0b9023d 0x32d4250825308ee 0x2a2024c4750922 0x4403440558012) (w 0xaac006806c80b7 0x9ac09e82cf0272 0x11941f683ff008a 0x52432c814d075a))))) (q (q (q (q (w 0xc5404180f101f2 0x172400182770116 0xc00d800900b6 0x212a006c33900aa) (w 0x229c07588ef0072 0x20c02480b10fbe 0x2402a8119062a 0x2c4029400d801a)) (q (w 0x22bc02a800d0012 0x3619c80090162 0xf7c17a8407143d 0xd7c11e81250b92) (w 0x2405880111066 0x3619c800d0006 0xa1c1f6820d0cbd 0x219200dc2ed03d6))) (q (q (w 0x960db8087004a 0xa0a01cc00904f5 0x22bc11680070f2e 0x2a040128223043a) (w 0x2efc00d814d144a 0x84021808305da 0xbd4425811903d6 0x1724419800d0072)) (q (w 0xd7c0b5801110fe 0x2a2003c0030012 0x1c004835f027e 0x2c445740078672) (w 0x160028bd08013 0xcec003c333000d 0x11fc040803c801b 0x3a4053814f0cb2)))) (q (q (q (w 0x3e4078814905ca 0x4600180830116 0x48200dc0730645 0x1c4308025824e) (w 0x4d417d80108073 0x1cc0264011800e 0x280c16b80468087 0x12c077815110fe)) (q (w 0x10e00381cf0086 0x10c08d804b0645 0x33c03980830022 0x341be8039000e) (w 0x460038089000e 0x33c1b489fd06c1 0x34039800706fa 0x940f140118022))) (q (q (w 0x460038011004b 0x1ad41cc80a50969 0xe609380ef0646 0x1c0088b2510c1) (w 0x11608380e48087 0x10c067801b0019 0x12600680ef0037 0x54c02082570261)) (q (w 0x1243ef8039006a 0xd6006801101de 0x441cb835b0415 0x3409a80350392) (w 0x45c19140398086 0x33c00680730256 0x11c00d40418086 0x72443f8a0305ae)))))) (q (q (q (q (q (w 0xd401c800d0082 0x6e008823f0086 0x6c3ef8011047d 0x35400f81948037) (w 0x27c127825106ce 0x2fe45c881450282 0x242e483df024a 0x6dc00181c1047a)) (q (w 0x3400880450042 0x10c02480cf0036 0x6c1af40098006 0x2600380250012) (w 0x238c2e6400d826e 0x25c1fc856b08ca 0xb940788149075a 0xf7c2e4808b0106))) (q (q (w 0xac1d240118006 0x4bc4a184b302aa 0x7fc24884dd01c6 0xc00480290042) (w 0x3404111898e8037 0x2200fc00d07f6 0x4cc4304025866e 0x22ba015c007103e)) (q (w 0x4d443f80110526 0x8a01ac0090052 0x8424e887f0266 0x24001800d0052) (w 0x12ac1ef8d38801b 0x2e9c00d8365115e 0x186c0008a2511ba 0x20c00480030212)))) (q (q (q (w 0x3401580351066 0x36124823e8003 0x400482930266 0x22bc26e89ca8003) (w 0x25c05380170022 0x20c00980f10292 0xb4010808b10fe 0x460018009000e)) (q (w 0x15c00787210019 0x24008808b0106 0x280a006c0110266 0x34015883301da) (w 0xda411f400d8002 0x34000802b11ca 0x3845be4001804a 0xa04170814f023e))) (q (q (w 0x3604180090002 0x3410d8a251065 0x20cc6c980010162 0x601280010162) (w 0x4027400d805e 0xc74135400f800e 0xc0a480510066 0x1640a540118012)) (q (w 0x109c21983d7007a 0x4e00080030012 0xf5c155842900b9 0x5e00080030efa) (w 0x5c01380dd0031 0x3e432d82e30026 0x3c00883a505f2 0x20c0a482e501e2))))) (q (q (q (q (w 0x207a007c0010116 0x49c058803101ea 0x4003808b001e 0x10340558486801f) (w 0xfa008c00900a2 0x1034283847d059a 0x2400182e307d6 0x5e00388608027)) (q (w 0x103402c80110d0d 0xb3425040118012 0x2416282e308e6 0x13d408080928033) (w 0xf7c00f8005075a 0x294c3838019115e 0x87401d8a870f0a 0xbd400e80b5144a))) (q (q (w 0x8f43f585c914ee 0x3404180a10022 0xda008c0010006 0x1c1c27a801f01be) (w 0x28ac3c28a530a66 0x2a1c24183df002a 0x6411188af0076 0xbd42e48a77144a)) (q (w 0x7ec05c8013047a 0xc05080830022 0x5c0188001001a 0x3e000800f1066) (w 0x3c008c0710161 0x282007c001000e 0xbe407c40158002 0x4ba00cc00101e2)))) (q (q (w 0x26004847303fe 0x2c00a82e30031 0x400b8031001e 0x13d406f80928017) (w 0x1e0c00f8005075a 0x88c52986f70e0e 0xf7c18b821b043a 0x8f445782f50b92)) (q (w 0x20c00980210012 0xc00680a1016e 0x3c00588330002 0x4400080170062) (w 0x128001000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h110 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3999,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z819 1),Z1845,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,Z2064,(R u121 Z2943 121)⟩,⟨Z473,(R u57 (R u27 Z1251 27) 57),(R u37 Z2290 37),Z3325⟩,⟨(R (R Z701 u94 94) u110 110),Z1583,(R u121 Z2532 121),Z3746⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2799⟩,⟨⟨(R u7 Z344 7),Z4133,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1100 u30 30) u150 150),Z2135,(R u121 Z3138 121)⟩,⟨(R u27 Z499 27),(R u92 Z1328 92),Z2383,Z3413⟩,⟨(R u71 Z739 71),(R u92 Z1651 92),Z2594,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z904 84),(R u37 Z1911 37),Z2850⟩,⟨⟨(R u1 Z402 1),(R Z4160 u62 62),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1148 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1469 u30 30) u157 157),Z2421,Z3500⟩,⟨Z770,(R Z1735 u33 33),Z2646,Z3938⟩⟩,⟨⟨⟨Z284,(R Z4077 u62 62),Z284,Z284⟩,(R u92 (R u84 Z1004 84) 92),(R u101 (R u71 Z1999 71) 101),(R u120 Z2911 120)⟩,⟨Z451,(R u120 (R u84 Z1215 84) 120),Z2256,Z3294⟩,⟨Z635,Z1556,(R Z2483 u110 110),Z3647⟩,⟨Z795,(R (R Z1787 u3 3) u33 33),Z2700,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),Z1853,Z2784⟩,⟨⟨(R u71 Z331 71),Z4117,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨Z479,(R u121 Z1270 121),(R u101 Z2317 101),Z3352⟩,⟨(R u7 Z710 7),Z1595,(R (R Z2562 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,Z884,(R u101 Z1892 101),Z2821⟩,⟨⟨(R u71 Z363 71),Z4139,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1124 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R u27 Z509 27),(R u27 Z1358 27),Z2392,Z3425⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1703 65) 101),Z2606,Z3908⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z910,(R u101 Z1934 101),(R u120 Z2890 120)⟩,⟨(R u65 Z418 65),(R u71 Z1169 71),Z2201,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z580 92),(R Z1473 u157 157),Z2433,Z3519⟩,⟨Z774,Z1752,(R u60 Z2655 60),Z3944⟩⟩,⟨⟨⟨Z291,Z4086,Z291,Z291⟩,(R u92 (R u84 Z1011 84) 92),Z2026,(R u57 Z2926 57)⟩,⟨Z455,(R u120 Z1224 120),Z2264,(R u120 Z3304 120)⟩,⟨(R Z646 u69 69),(R u27 Z1560 27),(R Z2487 u110 110),Z3665⟩,⟨Z799,Z1813,(R u37 Z2714 37),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z851 65),Z1867,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z336 7),Z4121,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),(R u121 Z2093 121),(R u57 Z3116 57)⟩,⟨Z484,(R Z1282 u91 91),Z2336,Z3373⟩,⟨(R u7 Z719 7),Z1614,(R (R Z2567 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z892 84),(R u101 Z1899 101),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z369 71),Z4146,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1128 u94 94),(R (R Z2166 u110 110) u122 122),(R (R Z3206 u94 94) u122 122)⟩,⟨Z526,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2404,Z3445⟩,⟨Z754,Z1724,(R (R Z2616 u59 59) u179 179),Z3919⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4067,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u27 Z935 27),(R u101 Z1941 101),(R u120 Z2900 120)⟩,⟨Z436,(R u71 Z1175 71),Z2219,Z3258⟩,⟨Z605,(R Z1495 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3548⟩,⟨Z778,Z1756,(R u84 Z2677 84),Z3949⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4094,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,(R u120 Z2049 120),(R u121 Z2935 121)⟩,⟨Z459,(R u120 Z1228 120),(R Z2274 u124 124),(R Z3313 u124 124)⟩,⟨Z653,(R u27 Z1565 27),(R u57 Z2497 57),Z3689⟩,⟨Z804,Z1819,(R u101 Z2736 101),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4015 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R u37 Z1873 37),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z340 7),(R Z4129 u62 62),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1088,(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨Z490,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2347,Z3386⟩,⟨(R u7 Z725 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2589 u122 122),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z389 1),Z4152,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),Z2170,Z3211⟩,⟨Z547,(R u92 (R u84 Z1437 84) 92),Z2411,Z3488⟩,⟨Z764,Z1729,Z2642,Z3926⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4071,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z950 84),(R u37 (R u7 Z1973 7) 37),(R u120 Z2907 120)⟩,⟨Z444,Z1196,Z2250,Z3262⟩,⟨(R Z625 u5 5),Z1499,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z787,Z1761,(R u120 Z2685 120),Z3953⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4105,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1050,Z2055,(R u121 Z2939 121)⟩,⟨Z465,(R u57 Z1244 57),(R u37 Z2281 37),Z3321⟩,⟨(R (R Z676 u30 30) u142 142),(R u27 Z1571 27),(R u121 Z2519 121),Z3703⟩,⟨Z809,(R (R Z1839 u44 44) u164 164),Z2748,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),Z1846,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨Z476,(R u57 Z1253 57),(R u37 Z2291 37),Z3327⟩,⟨(R (R Z702 u94 94) u110 110),Z1588,Z2537,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,Z881,(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z360 u136 136),Z4134,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨Z500,(R (R Z1339 u94 94) u122 122),Z2385,Z3415⟩,⟨(R u71 Z740 71),(R Z1656 u94 94),Z2600,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z905 84),(R u37 Z1913 37),Z2858⟩,⟨⟨(R u1 Z405 1),Z4161,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1149 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),Z2427,Z3501⟩,⟨Z771,Z1749,Z2647,Z3939⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,(R u92 (R u84 Z1005 84) 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨Z452,(R u84 Z1220 84),Z2258,(R u120 Z3298 120)⟩,⟨Z637,Z1557,(R Z2484 u110 110),Z3651⟩,⟨Z796,(R (R Z1788 u3 3) u33 33),(R u37 Z2703 37),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1858,Z2786⟩,⟨⟨(R u71 Z332 71),Z4118,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1070 u69 69),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z481,(R u121 Z1271 121),(R Z2325 u110 110),Z3353⟩,⟨(R u7 Z713 7),(R Z1600 u91 91),(R (R Z2563 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z885 u20 20),(R u101 Z1895 101),Z2824⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1125,Z2145,(R u121 Z3150 121)⟩,⟨(R u27 Z512 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2394,Z3427⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),Z2607,Z3910⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4063 u62 62),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z917,(R u101 Z1935 101),(R u120 Z2893 120)⟩,⟨(R u65 Z421 65),(R u71 Z1171 71),Z2202,Z3239⟩,⟨(R u92 Z591 92),Z1487,Z2434,Z3524⟩,⟨Z775,Z1753,(R u60 Z2661 60),Z3945⟩⟩,⟨⟨⟨Z293,Z4088,Z293,Z293⟩,(R u84 Z1019 84),Z2029,(R u57 Z2927 57)⟩,⟨Z456,(R u84 Z1225 84),Z2267,(R u120 Z3305 120)⟩,⟨(R Z647 u69 69),Z1562,Z2488,Z3666⟩,⟨Z800,Z1814,(R u37 Z2716 37),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z853 65),Z1868,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z337 7),Z4122,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1076,(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨Z485,Z1288,Z2340,Z3382⟩,⟨(R u7 Z720 7),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2573,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z894 84),(R u101 Z1901 101),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z370 71),Z4147,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R Z2167 u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R Z540 u91 91),(R u92 (R u84 Z1431 84) 92),Z2406,Z3446⟩,⟨Z758,Z1726,(R (R Z2618 u59 59) u179 179),Z3920⟩⟩,⟨⟨⟨Z182,Z4068,Z182,Z182⟩,(R (R Z940 u3 3) u20 20),(R Z1957 u110 110),(R u120 Z2902 120)⟩,⟨Z440,Z1177,Z2220,Z3259⟩,⟨Z609,(R Z1496 u94 94),(R (R Z2457 u44 44) u176 176),Z3550⟩,⟨Z779,Z1757,(R u120 Z2679 120),Z3950⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4100 u62 62),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,Z2050,(R u121 Z2936 121)⟩,⟨Z460,Z1235,(R Z2275 u124 124),Z3317⟩,⟨Z665,(R u27 Z1566 27),(R u57 Z2499 57),Z3690⟩,⟨Z805,Z1830,(R u101 Z2738 101),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u37 Z1879 37),Z2796⟩,⟨⟨(R u7 Z341 7),Z4130,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1089,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨Z493,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2353 u62 62),Z3388⟩,⟨(R Z728 u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3854⟩⟩,⟨⟨⟨Z87,Z4053,Z87,Z87⟩,(R u84 Z901 84),(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z392 1),Z4153,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1141 7),Z2181,Z3225⟩,⟨Z548,(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2414,Z3491⟩,⟨Z765,Z1730,Z2643,Z3928⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,(R Z969 u91 91),(R u37 (R u7 Z1974 7) 37),(R u120 Z2908 120)⟩,⟨Z446,(R (R Z1205 u20 20) u56 56),Z2251,Z3263⟩,⟨Z628,Z1553,Z2466,Z3635⟩,⟨Z788,Z1763,(R u120 (R u84 Z2686 84) 120),Z3954⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4108,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1051,(R u120 Z2056 120),(R u121 Z2940 121)⟩,⟨Z467,(R u57 Z1245 57),(R u37 Z2284 37),Z3322⟩,⟨(R (R Z678 u30 30) u142 142),(R u27 Z1572 27),(R u121 Z2523 121),Z3706⟩,⟨Z811,(R (R Z1842 u44 44) u164 164),Z2753,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4002,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),Z1849,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z328 71),Z4115,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1060,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z477,(R u57 Z1254 57),(R u101 Z2313 101),Z3328⟩,⟨(R (R Z703 u94 94) u110 110),Z1589,Z2541,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4023,(R u1 Z41 1),(R u1 Z41 1)⟩,Z882,(R u101 Z1890 101),Z2817⟩,⟨⟨(R u71 Z361 71),Z4135,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1121,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u27 Z503 27),(R u27 Z1353 27),Z2388,Z3417⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),Z2601,Z3902⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,(R u84 Z906 84),(R Z1931 u166 166),(R u120 Z2887 120)⟩,⟨⟨(R Z410 u137 137),(R Z4167 u62 62),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1163 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1471 u30 30) u157 157),Z2430,Z3505⟩,⟨Z772,Z1750,(R u60 Z2649 60),Z3941⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,(R u92 (R u84 Z1007 84) 92),Z2011,(R u57 Z2924 57)⟩,⟨Z453,(R u120 (R u84 Z1221 84) 120),Z2260,(R u120 Z3299 120)⟩,⟨Z641,(R u27 Z1558 27),(R Z2485 u110 110),Z3661⟩,⟨Z797,(R (R Z1791 u3 3) u33 33),(R u37 Z2710 37),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),Z1865,Z2788⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4119,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u57 Z2083 57),(R (R Z3050 u91 91) u124 124)⟩,⟨Z482,(R u121 Z1279 121),Z2330,Z3359⟩,⟨(R u7 Z714 7),(R Z1604 u91 91),(R (R Z2565 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z887 u20 20),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z367 71),Z4142,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1126 u94 94),Z2158,Z3186⟩,⟨(R Z515 u3 3),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2395,Z3430⟩,⟨(R u71 Z749 71),Z1712,Z2613,Z3914⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4064,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u27 Z928 27),(R u101 Z1937 101),(R u120 Z2896 120)⟩,⟨(R u65 Z424 65),(R u71 Z1172 71),Z2217,Z3245⟩,⟨Z594,Z1490,Z2435,Z3545⟩,⟨Z776,Z1754,(R u120 Z2674 120),Z3947⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4090,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R Z2034 u56 56),(R u57 Z2928 57)⟩,⟨Z457,(R u120 (R u84 Z1226 84) 120),(R Z2270 u124 124),Z3306⟩,⟨(R Z651 u69 69),Z1563,(R u57 Z2490 57),Z3668⟩,⟨Z802,Z1817,(R Z2722 u181 181),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z854 65),Z1869,(R u120 Z2793 120)⟩,⟨⟨(R u7 Z338 7),Z4123,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1077,(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨Z486,Z1296,Z2342,Z3384⟩,⟨(R u7 Z722 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2586,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R u101 (R Z1904 u69 69) 101),(R u120 Z2836 120)⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,(R u7 Z1135 7),(R (R Z2168 u110 110) u122 122),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R Z544 u91 91),(R u92 Z1432 92),Z2408,Z3469⟩,⟨Z759,Z1727,(R (R Z2620 u59 59) u179 179),Z3922⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4069,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z944 84),(R u37 (R u7 Z1962 7) 37),(R u120 Z2903 120)⟩,⟨Z441,Z1182,Z2221,Z3260⟩,⟨(R Z621 u5 5),(R Z1497 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩,⟨Z780,Z1758,(R u120 (R u84 Z2680 84) 120),Z3951⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4102,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1046 u5 5),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨Z461,(R u57 (R u27 Z1239 27) 57),Z2276,Z3318⟩,⟨(R (R Z673 u30 30) u142 142),Z1568,(R u57 Z2503 57),Z3696⟩,⟨Z806,Z1831,(R u101 Z2742 101),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,Z869,(R u37 Z1880 37),Z2797⟩,⟨⟨(R u7 Z342 7),Z4131,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1097 u30 30) u150 150),Z2117,(R u121 Z3136 121)⟩,⟨(R u27 Z496 27),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2354 u62 62),Z3390⟩,⟨(R u71 Z733 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2592 u122 122),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z902 84),(R u37 Z1908 37),Z2843⟩,⟨⟨(R u1 Z396 1),(R Z4156 u62 62),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1145 7),Z2183,Z3226⟩,⟨Z557,Z1447,Z2418,Z3495⟩,⟨Z768,Z1732,Z2644,Z3930⟩⟩,⟨⟨⟨Z267,Z4073,Z267,Z267⟩,(R u92 (R u84 Z998 84) 92),(R u101 (R u71 Z1988 71) 101),(R u120 Z2909 120)⟩,⟨Z447,(R u84 Z1209 84),Z2253,(R u120 Z3292 120)⟩,⟨Z631,(R u27 Z1554 27),Z2480,Z3644⟩,⟨Z791,Z1765,(R u84 Z2689 84),Z3955⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4109,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1053,(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨Z470,(R u57 (R u27 Z1248 27) 57),(R u37 Z2285 37),Z3323⟩,⟨Z689,Z1581,(R u121 Z2525 121),Z3742⟩,⟨(R u1 Z814 1),(R (R Z1843 u44 44) u164 164),Z2760,(R Z3978 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4004,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z828 1),Z1852,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z330 71),Z4116,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1064,(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨Z478,(R u121 Z1268 121),(R u101 Z2316 101),Z3351⟩,⟨(R (R Z704 u94 94) u110 110),Z1594,Z2551,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,(R u101 Z1891 101),Z2819⟩,⟨⟨(R u71 Z362 71),(R Z4138 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1123 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u27 Z505 27),(R u27 Z1355 27),Z2389,Z3424⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),Z2604,Z3904⟩⟩,⟨⟨⟨Z156,Z4059,Z156,Z156⟩,Z907,(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1472 u30 30) u157 157),Z2432,Z3506⟩,⟨Z773,Z1751,Z2650,Z3942⟩⟩,⟨⟨⟨Z290,Z4083,Z290,Z290⟩,(R u92 (R u84 Z1010 84) 92),Z2022,(R u57 Z2925 57)⟩,⟨Z454,(R u120 Z1223 120),Z2262,Z3300⟩,⟨Z644,(R u27 Z1559 27),Z2486,Z3663⟩,⟨Z798,Z1799,(R u37 Z2712 37),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z849 65),Z1866,(R u120 Z2790 120)⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,(R Z1073 u69 69),(R Z2086 u33 33),Z3105⟩,⟨Z483,(R u121 Z1280 121),Z2333,Z3372⟩,⟨(R u7 Z716 7),Z1606,(R (R Z2566 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z891 84),(R u101 Z1898 101),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z368 71),(R Z4145 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1127 u94 94),(R (R Z2164 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,⟨Z523,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2401,Z3443⟩,⟨(R u71 Z751 71),Z1723,(R (R Z2615 u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨Z178,Z4066,Z178,Z178⟩,(R u27 Z932 27),(R u101 Z1938 101),(R u120 Z2899 120)⟩,⟨(R u65 Z430 65),(R u71 Z1174 71),Z2218,Z3257⟩,⟨Z599,(R Z1494 u94 94),Z2439,Z3547⟩,⟨Z777,Z1755,Z2676,Z3948⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1027,(R Z2035 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z458,(R u120 (R u84 Z1227 84) 120),(R Z2272 u124 124),(R u120 Z3310 120)⟩,⟨Z652,(R u27 Z1564 27),(R u57 Z2493 57),Z3670⟩,⟨Z803,Z1818,(R u101 Z2729 101),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z856 65),Z1870,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z339 7),(R Z4128 u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1080,(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨Z487,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2344,Z3385⟩,⟨(R u7 Z723 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2588 u122 122),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1905,(R u120 Z2837 120)⟩,⟨⟨Z387,(R Z4151 u62 62),Z387,Z387⟩,(R u7 Z1137 7),(R (R Z2169 u110 110) u122 122),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z546,(R u92 (R u84 Z1434 84) 92),Z2409,Z3472⟩,⟨Z761,Z1728,Z2641,Z3924⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4070,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),(R u120 Z2906 120)⟩,⟨Z443,Z1184,Z2222,Z3261⟩,⟨(R Z623 u5 5),(R Z1498 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨Z785,Z1760,(R u84 Z2683 84),Z3952⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1049 u5 5),(R u120 Z2054 120),(R u121 Z2938 121)⟩,⟨Z462,(R u57 Z1242 57),(R u37 Z2278 37),Z3319⟩,⟨(R (R Z675 u30 30) u142 142),Z1569,(R u121 Z2516 121),Z3701⟩,⟨Z808,Z1837,(R u101 Z2745 101),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,(R u37 Z1885 37),Z2798⟩,⟨⟨(R u7 Z343 7),Z4132,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1098 u30 30) u150 150),Z2126,(R u121 Z3137 121)⟩,⟨Z497,(R u92 Z1317 92),Z2382,Z3412⟩,⟨(R u71 Z736 71),(R u92 Z1637 92),(R Z2593 u122 122),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z903 84),(R u37 Z1910 37),Z2847⟩,⟨⟨(R u1 Z398 1),Z4157,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),Z2185,Z3227⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1468 u30 30) u157 157),Z2420,Z3496⟩,⟨Z769,(R Z1734 u33 33),Z2645,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4074,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 (R u71 Z1997 71) 101),(R u120 Z2910 120)⟩,⟨Z450,(R u84 Z1213 84),Z2254,Z3293⟩,⟨Z632,Z1555,(R Z2482 u110 110),Z3645⟩,⟨Z794,Z1773,(R u120 (R u84 Z2692 84) 120),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4112 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,Z2059,(R u121 Z2942 121)⟩,⟨Z472,(R u57 (R u27 Z1250 27) 57),(R u37 Z2287 37),Z3324⟩,⟨(R Z699 u94 94),Z1582,(R u121 Z2529 121),Z3743⟩,⟨(R u1 Z817 1),(R (R Z1844 u44 44) u164 164),Z2772,Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
