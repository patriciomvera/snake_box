import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751766563) (lf 16644833376) (lf 2751766563) (lf 2751766563)) (lf 1613893) (lf 62129454243941)) (node (node (lf 1302673) (lf 1105999) (lf 1302673) (lf 1302673)) (lf 1044928033423917192) (lf 909391) (lf 7584210991)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (lf 1080961229026295952) (lf 119311441764505) (lf 16846119099)) (node (node (lf 990879889489084556) (lf 16644571200) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126004372998078618) (lf 1843297) (lf 3375401))) (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130211) (lf 12027628456416746422278) (lf 136905372803301)) (node (node (lf 10805715085) (lf 16912449543) (lf 10805715085) (lf 10805715085)) (lf 401445) (lf 132506252353681) (lf 111225344864161882050265136)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 14967087323) (lf 1720442135784570942)) (node (node (lf 10671579287) (lf 16107044931) (lf 10671579287) (lf 10671579287)) (lf 8389140533) (lf 6913040483) (lf 3473719))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 745551) (lf 1941613)) (node (node (lf 12013723795) (lf 125354526933016) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 46734814781461) (lf 1007715)) (node (node (lf 88520954929301) (lf 14362787894) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 53332555702301) (lf 3482023)) (node (node (lf 53330676293661) (lf 14227767375) (lf 53330676293661) (lf 53330676293661)) (lf 4228341807) (lf 13134568226422340206628) (lf 3342663))) (node (node (node (lf 756683911430455428) (lf 10470088732) (lf 756683911430455428) (lf 756683911430455428)) (lf 1384489) (lf 6241787981) (lf 139104127639781)) (node (node (lf 83417800140907063963435012) (lf 14362574876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703081) (lf 119311441748167) (lf 7986798647)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 139103053717709) (lf 3277077)) (node (node (lf 106113677861009) (lf 14363033684) (lf 106113677861009) (lf 106113677861009)) (lf 4362592289) (lf 61029808365639) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 6778298403) (lf 16644866148) (lf 6778298403) (lf 6778298403)) (lf 46734143692805) (lf 62129454243881)) (node (node (lf 1433735) (lf 1753095) (lf 1433735) (lf 1433735)) (lf 3154468899) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 30238247673875) (lf 126455112319016) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 136904298930389) (lf 139105067180253)) (node (node (lf 2214846491) (lf 1695811) (lf 2214846491) (lf 2214846491)) (lf 4362559541) (lf 53332555735073) (lf 3506473))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 40136939708425) (lf 1080992019110461608)) (node (node (lf 11879456905) (lf 98966247473176) (lf 11879456905) (lf 11879456905)) (lf 7315169293) (lf 1728595) (lf 132507057856689)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 16846151899) (lf 14093861976347205419070)) (node (node (lf 14966579351) (lf 16912449603) (lf 14966579351) (lf 14966579351)) (lf 434205) (lf 6913024035) (lf 3277119))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 1695949) (lf 68726792478821)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 12544182333624451366932) (lf 811059)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (lf 93696104703966975552176150) (lf 105181121531399715726917660) (lf 3211529)) (node (node (lf 53330676293649) (lf 15033172047) (lf 53330676293649) (lf 53330676293649)) (lf 96111964126363120197550110) (lf 130307766132963) (lf 3457353))) (node (node (node (lf 1946263557) (lf 12080701492) (lf 1946263557) (lf 1946263557)) (lf 89462576903014139050622984) (lf 14832771277) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 131951865233436) (lf 99516339626131) (lf 99516339626131)) (lf 35737416572945) (lf 999917878962176198) (lf 16712007896)) (node (node (lf 120407194820755) (lf 138550948364346) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 8264866511433774596240) (lf 131955623329876) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953567392) (lf 108203214782563847118798886) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 6778331173) (lf 138553901154406) (lf 6778331173) (lf 6778331173)) (lf 55531042021381) (lf 57731139051561)) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 7181131819) (lf 62128917192781) (lf 1080995317645164718)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 1117015867454570708) (lf 139105000063196)) (node (node (lf 4228112407) (lf 1753155) (lf 4228112407) (lf 4228112407)) (lf 483381) (lf 12986944727638820388896) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (lf 1026913085091496068) (lf 44535120437257) (lf 16040960235)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 14698586323) (lf 8892402629997261095088)) (node (node (lf 31338296188949) (lf 102266795671606) (lf 31338296188949) (lf 31338296188949)) (lf 3557072917) (lf 9224371956933029675162) (lf 3252619)) (node (node (lf 18144022470681) (lf 14227767368) (lf 18144022470681) (lf 18144022470681)) (lf 1564735) (lf 15772475619) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 1794255) (lf 7584194661)) (node (node (lf 46731190509587) (lf 102265050841116) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 117112149942421) (lf 2056403)) (node (node (lf 972865490711134356) (lf 12482797626) (lf 972865490711134356) (lf 972865490711134356)) (lf 100617327796375) (lf 139103053766869) (lf 3244303)) (node (node (lf 106113677910169) (lf 15435874383) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 130307766132901) (lf 3195211))) (node (node (node (lf 112710479126669) (lf 12483354682) (lf 112710479126669) (lf 112710479126669)) (lf 89464347826477860678582280) (lf 15906480325) (lf 1135039063399416012)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 999917328870719638) (lf 1007723)) (node (node (lf 981886983952621714) (lf 12885549120) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953443865) (lf 12913153249393756454942) (lf 3490073)) (node (node (lf 11476967587) (lf 15302574180) (lf 11476967587) (lf 11476967587)) (lf 565315) (lf 128108608413863) (lf 3342687)))) (node (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (lf 3557072901) (lf 954875284410613892) (lf 128108608659625)) (node (node (lf 5435957257) (lf 16107044871) (lf 5435957257) (lf 5435957257)) (lf 128654538793122) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 118209782161559) (lf 13087703092) (lf 118209782161559) (lf 118209782161559)) (lf 12550840499) (lf 1117015867454554264) (lf 7986864191)) (node (node (lf 10805829787) (lf 15301640259) (lf 10805829787) (lf 10805829787)) (lf 1024059) (lf 1013431976714698912) (lf 3522869))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 56627600613411) (lf 99135754527523827993837576) (lf 16040943843)) (node (node (lf 10134659219) (lf 13892780056) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 14698569875) (lf 1007735)) (node (node (lf 84628054252200188107210772) (lf 12214403126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148162708) (lf 68725718605909) (lf 3350935)) (node (node (lf 18143888220177) (lf 15435874376) (lf 18143888220177) (lf 18143888220177)) (lf 4362592287) (lf 1876069) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 1925339) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 10469572636) (lf 46730922074117) (lf 46730922074117)) (lf 62125695688745) (lf 990910679573217428) (lf 1728691)) (node (node (lf 1269787) (lf 13893058618) (lf 1269787) (lf 1269787)) (lf 100617260679318) (lf 123709890928797) (lf 3457297)) (node (node (lf 106113677893785) (lf 2031695) (lf 106113677893785) (lf 106113677893785)) (lf 864796144299262110) (lf 1044961022799544484) (lf 3440973))) (node (node (node (lf 647199) (lf 1597575) (lf 647199) (lf 647199)) (lf 128104984289447) (lf 1695823) (lf 62129856929895)) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 48933972287513) (lf 16980599019)) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (lf 138001528610971) (lf 122610245099679) (lf 3440927)) (node (node (lf 12013887651) (lf 16913186940) (lf 12013887651) (lf 12013887651)) (lf 1614019) (lf 1044962122311188646) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 46734412161093) (lf 57731273498697)) (node (node (lf 1433745) (lf 1695879) (lf 1433745) (lf 1433745)) (lf 1044931881915957384) (lf 1712335) (lf 7449960551)) (node (node (lf 7822122132367603810436) (lf 14362673192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080969475564880016) (lf 136904298930391) (lf 1135045110511911098)) (node (node (lf 990878240020267148) (lf 138551351017536) (lf 990878240020267148) (lf 990878240020267148)) (lf 1126004372998013082) (lf 53332690051153) (lf 3408169))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 12027736546106338197510) (lf 132506789388457)) (node (node (lf 11879456909) (lf 16912539772) (lf 11879456909) (lf 11879456909)) (lf 401421) (lf 1080987069898670284) (lf 13577312605488510795824)) (node (node (lf 7895918115861830975622) (lf 14362771508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 14832853203) (lf 1720442135784439870)) (node (node (lf 12819095707) (lf 16107724912) (lf 12819095707) (lf 12819095707)) (lf 532509) (lf 7181475939) (lf 3506487))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 876623) (lf 62129722712165)) (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 51132995510293) (lf 1007699)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (lf 93694038668630720082395158) (lf 68725987057693) (lf 3514795)) (node (node (lf 35736342700049) (lf 14228774996) (lf 35736342700049) (lf 35736342700049)) (lf 4228341791) (lf 13134550210374361710628) (lf 3375433))) (node (node (node (lf 1155085) (lf 11274616839) (lf 1155085) (lf 1155085)) (lf 26940786663433) (lf 6241755205) (lf 139104396091621)) (node (node (lf 86321931657363) (lf 123155772080156) (lf 86321931657363) (lf 86321931657363)) (lf 4362477585) (lf 119311441748119) (lf 16712007896)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 139103053717661) (lf 3211543)) (node (node (lf 123705863905425) (lf 123159530176596) (lf 123705863905425) (lf 123705863905425)) (lf 11806208975238511067168) (lf 61029808136231) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 55530236715013) (lf 57731273269289)) (node (node (lf 1433759) (lf 1753223) (lf 1433759) (lf 1433759)) (lf 7181033515) (lf 1712209) (lf 132507192090855)) (node (node (lf 30238650343447) (lf 131952670539816) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 123709622493337) (lf 139105000063196)) (node (node (lf 2214846487) (lf 1695939) (lf 2214846487) (lf 2214846487)) (lf 532539) (lf 12986944728738600517712) (lf 3522857))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 48933703852103) (lf 1117024664621449384)) (node (node (lf 11879587985) (lf 100065759117336) (lf 11879587985) (lf 11879587985)) (lf 11068532859376584917004) (lf 6107603027) (lf 132506789224625)) (node (node (lf 13745439023113) (lf 131953475846196) (lf 13745439023113) (lf 13745439023113)) (lf 3557187621) (lf 14967070875) (lf 3187075)) (node (node (lf 14966841503) (lf 16913031292) (lf 14966841503) (lf 14966841503)) (lf 1024053) (lf 15504023779) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3506557) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 1679555) (lf 7315742821)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 12544200348022960848916) (lf 679987)) (node (node (lf 88520954912905) (lf 16644489270) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407757334) (lf 123709890978005) (lf 3326221)) (node (node (lf 87045020344130017658339344) (lf 15034081376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405495) (lf 128108474425541) (lf 3490121))) (node (node (node (lf 5167489029) (lf 12214255623) (lf 5167489029) (lf 5167489029)) (lf 89464347826477860678582308) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 117108525670547) (lf 16644276252) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446953) (lf 999917878962176150) (lf 16712007896)) (node (node (lf 120409073901723) (lf 12885450816) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 1826911) (lf 3408153)) (node (node (lf 8265006124671624773776) (lf 16644735060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115624206496) (lf 108203214755541699262988326) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 29139809902597) (lf 16644964464) (lf 29139809902597) (lf 29139809902597)) (lf 97926681079912863791333380) (lf 62129453998121)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 62128917192777) (lf 1076488969238724782)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 1008925627905638552) (lf 16980476124)) (node (node (lf 6375596055) (lf 1753283) (lf 6375596055) (lf 6375596055)) (lf 3959857181) (lf 123709890961569) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 1026919682362613892) (lf 57729796874249) (lf 15906726115)) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 14295916691) (lf 1085498367919390896)) (node (node (lf 31337759285257) (lf 105565330604086) (lf 31337759285257) (lf 31337759285257)) (lf 11363446580124630417428) (lf 1810525) (lf 3260675)) (node (node (lf 35736342749209) (lf 1753160) (lf 35736342749209) (lf 35736342749209)) (lf 4362592315) (lf 15504007331) (lf 3473729))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 1925327) (lf 68727060930637)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 4362477615) (lf 121510599237781) (lf 2056371)) (node (node (lf 972861642219094152) (lf 13087752250) (lf 972861642219094152) (lf 972861642219094152)) (lf 855784546461073558) (lf 121510733455517) (lf 3260687)) (node (node (lf 123705863954585) (lf 15436734566) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 112710479093893) (lf 12885426183) (lf 112710479093893) (lf 112710479093893)) (lf 89464347826477860678565896) (lf 13758931085) (lf 1135037413930598604)) (node (node (lf 117108525703317) (lf 102265856147496) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 1777753) (lf 1007707)) (node (node (lf 1286173) (lf 13893107776) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 123710025195735) (lf 3522841)) (node (node (lf 12013838499) (lf 15436791910) (lf 12013838499) (lf 12013838499)) (lf 581699) (lf 127008828350631) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (lf 6778429477) (lf 1026932878448541828) (lf 136905372803303)) (node (node (lf 3288604689) (lf 16107233392) (lf 3288604689) (lf 3288604689)) (lf 128655344124075) (lf 101553310987325458780586000) (lf 62129722499121)) (node (node (lf 100615985488019) (lf 12080185396) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 1794139) (lf 7986733119)) (node (node (lf 10805829783) (lf 15302418532) (lf 10805829783) (lf 10805829783)) (lf 8389091357) (lf 1013431976446263456) (lf 3359031))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 99135754527527676485877768) (lf 16846282987)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 8043744303020015894674) (lf 974947)) (node (node (lf 84628054252196339615170568) (lf 12214460470) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 99517749035156) (lf 53332555767885) (lf 3391749)) (node (node (lf 35736342732825) (lf 16107044936) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148527) (lf 57731139264581) (lf 3178821))) (node (node (node (lf 92919001325701) (lf 10200743943) (lf 92919001325701) (lf 92919001325701)) (lf 8486322021408760414342) (lf 1053962173398220994) (lf 8389501029)) (node (node (lf 46732801155093) (lf 10469629980) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446959) (lf 972894631594852500) (lf 137454121795762)) (node (node (lf 50029725442067) (lf 116560715481146) (lf 50029725442067) (lf 50029725442067)) (lf 104465886920854) (lf 139103322218701) (lf 3490065)) (node (node (lf 123705863938201) (lf 2031823) (lf 123705863938201) (lf 123705863938201)) (lf 864796144030826654) (lf 1062975421309026468) (lf 3457357))) (node (node (node (lf 647215) (lf 589831) (lf 647215) (lf 647215)) (lf 128104447385737) (lf 663631) (lf 7584211051)) (node (node (lf 99516339626117) (lf 11274879016) (lf 99516339626117) (lf 99516339626117)) (lf 132503030800529) (lf 53332287234073) (lf 16980599003)) (node (node (lf 121506840682645) (lf 125357211287616) (lf 121506840682645) (lf 121506840682645)) (lf 102816351084699) (lf 1008928926708908190) (lf 3178785)) (node (node (lf 15235113123) (lf 125359358771296) (lf 15235113123) (lf 15235113123)) (lf 1630403) (lf 1071984270166769830) (lf 3490145))))) (node (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 126459138850916) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 57731273498665)) (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 1044931881915941000) (lf 1695943) (lf 7449960495)) (node (node (lf 7822230218758660702340) (lf 123156577386536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 123709622509721) (lf 2072701)) (node (node (lf 990879889489035404) (lf 589891) (lf 990879889489035404) (lf 990879889489035404)) (lf 1126002723126591642) (lf 53332690051105) (lf 3424553))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 963883583311200390) (lf 136904835899561)) (node (node (lf 14026940557) (lf 85772107743256) (lf 14026940557) (lf 14026940557)) (lf 892977) (lf 1008921229322190992) (lf 13577312605488242360368)) (node (node (lf 7896026205551422750854) (lf 123157382692916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824099) (lf 16846135515) (lf 1720442135247568958)) (node (node (lf 14966579355) (lf 2031683) (lf 14966579355) (lf 14966579355)) (lf 1024065) (lf 6778806307) (lf 3522871))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 876635) (lf 68727060930667)) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 12544200349672429731908) (lf 1007667)) (node (node (lf 88520954929289) (lf 125356540198966) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730989123407855654) (lf 68725718556749) (lf 3547567)) (node (node (lf 53328528744465) (lf 1753167) (lf 53328528744465) (lf 53328528744465)) (lf 4228309039) (lf 13134568224772871192612) (lf 3408201))) (node (node (node (lf 1140957189) (lf 11275395112) (lf 1140957189) (lf 1140957189)) (lf 26940786647049) (lf 7315497029) (lf 132507057823949)) (node (node (lf 99516071190675) (lf 125354795368476) (lf 99516071190675) (lf 99516071190675)) (lf 7583834161) (lf 119311441649815) (lf 2040040)) (node (node (lf 120407060603027) (lf 131953878499386) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 139103053652125) (lf 3277079)) (node (node (lf 123708011454617) (lf 125358553464916) (lf 123708011454617) (lf 123708011454617)) (lf 106115624206496) (lf 65427854647335) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 3557105701) (lf 131956831289446) (lf 3557105701) (lf 3557105701)) (lf 55531042086981) (lf 62129454227529)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 3959775267) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 10256524826167014998022) (lf 16644374568) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187603) (lf 136903762026649) (lf 16980590828)) (node (node (lf 4228128799) (lf 14227767363) (lf 4228128799) (lf 4228128799)) (lf 4362559517) (lf 12986944728738600517664) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 810740302977712260) (lf 44535120453641) (lf 1925227)) (node (node (lf 14027071633) (lf 102264782405656) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 5704933395) (lf 1085498367919587536)) (node (node (lf 18143619768329) (lf 16644472884) (lf 18143619768329) (lf 18143619768329)) (lf 3825639461) (lf 14698569883) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 647240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389042205) (lf 15772459235) (lf 3375425))) (node (node (node (lf 40134925950981) (lf 3359103) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 1794253) (lf 68727060930661)) (node (node (lf 29138736029715) (lf 98966515908636) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 12544200349672429617172) (lf 13651140118577370775602)) (node (node (lf 119307817394325) (lf 138550679928886) (lf 119307817394325) (lf 119307817394325)) (lf 105015642841255) (lf 139103322218715) (lf 3162383)) (node (node (lf 88521357631641) (lf 15301640271) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405487) (lf 128108474425509) (lf 3539273))) (node (node (node (lf 9887797112474236461060) (lf 12214919222) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347790445215167578120) (lf 14027432077) (lf 1135039063399416036)) (node (node (lf 117110136283283) (lf 138548935098396) (lf 117110136283283) (lf 117110136283283)) (lf 62125695639569) (lf 972895731106496662) (lf 2056315)) (node (node (lf 120409073868947) (lf 13087801408) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 6510338139) (lf 3424537)) (node (node (lf 87650737709102135901454371) (lf 138552693194836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953452704) (lf 108203214782563847118569510) (lf 3359067)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 125908377247941) (lf 132506789404901)) (node (node (lf 1140957193) (lf 15435874311) (lf 1140957193) (lf 1140957193)) (lf 129205167055019) (lf 53331750363153) (lf 1974385)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 1117012018962530456) (lf 8255299679)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 8389091381) (lf 8302034753247350751392) (lf 3473717))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 99135754527527676485877828) (lf 16846266603)) (node (node (lf 1812127763) (lf 10201137176) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 14698602707) (lf 1085498367650955440)) (node (node (lf 31338296188937) (lf 12214362166) (lf 31338296188937) (lf 31338296188937)) (lf 99517816152213) (lf 53332555817045) (lf 3285391)) (node (node (lf 53328528793625) (lf 15033172040) (lf 53328528793625) (lf 53328528793625)) (lf 4362592311) (lf 15772442787) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 1794243) (lf 8389533805)) (node (node (lf 29139004497941) (lf 10469531676) (lf 29139004497941) (lf 29139004497941)) (lf 7583703087) (lf 121510330671253) (lf 1859795)) (node (node (lf 972865490711134344) (lf 12482838586) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465887019174) (lf 139103053766813) (lf 3326223)) (node (node (lf 123708011454623) (lf 16107044943) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309487) (lf 1062977070778040516) (lf 3260747))) (node (node (node (lf 112159850864772) (lf 12886007872) (lf 112159850864772) (lf 112159850864772)) (lf 92919941079177) (lf 15906611405) (lf 1135039063399366860)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 53332287332425) (lf 1007675)) (node (node (lf 51129237020685) (lf 116561118134336) (lf 51129237020685) (lf 51129237020685)) (lf 8254873627) (lf 123710025195679) (lf 3244315)) (node (node (lf 15235063971) (lf 16107880560) (lf 15235063971) (lf 15235063971)) (lf 680003) (lf 1071984270166999238) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3457387) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 1026937276495052932) (lf 132506789404841)) (node (node (lf 5436219409) (lf 2031623) (lf 5436219409) (lf 5436219409)) (lf 3288686629) (lf 101553901283135817486237712) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 12080242740) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 6376104027) (lf 7449862207)) (node (node (lf 12819112095) (lf 15435874371) (lf 12819112095) (lf 12819112095)) (lf 532533) (lf 1013430876934635680) (lf 3408183))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 99135754527527676485861384) (lf 15772442795)) (node (node (lf 14161191059) (lf 14362542104) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 1744981) (lf 974931)) (node (node (lf 84628054252200188107210760) (lf 13893025846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 99517749035156) (lf 68725987057749) (lf 3416479)) (node (node (lf 53328528777241) (lf 2031688) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 10201653272) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707362447494) (lf 1679437) (lf 132507057873125)) (node (node (lf 46731190509573) (lf 13892812828) (lf 46731190509573) (lf 46731190509573)) (lf 4362477609) (lf 990909030104334484) (lf 974951)) (node (node (lf 10404369013426501156891) (lf 14362820666) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855784546461073558) (lf 123709890863261) (lf 3358995)) (node (node (lf 106113677893777) (lf 16912449615) (lf 106113677893777) (lf 106113677893777)) (lf 860289795624386718) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 9961593105864873607174) (lf 1105992) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792726454291169416) (lf 647239) (lf 7584211047)) (node (node (lf 117108525670533) (lf 11274936360) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 123709622509781) (lf 16980598971)) (node (node (lf 720662262378037388) (lf 126456722931776) (lf 720662262378037388) (lf 720662262378037388)) (lf 855786745484361882) (lf 1008928926440472734) (lf 3391779)) (node (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1728707) (lf 1071983720075411622) (lf 3514795))))) (node (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 3557072931) (lf 131956697071716) (lf 3557072931) (lf 3557072931)) (lf 55531042054213) (lf 62129454243913)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 1827023) (lf 7449927727)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 136903762043033) (lf 1711436586065690716)) (node (node (lf 1302559) (lf 1597512) (lf 1302559) (lf 1302559)) (lf 9224227823600260169882) (lf 53332689952801) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 1035941177349128326) (lf 136905372803241)) (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (lf 892965) (lf 1080978823360118928) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 14832853147) (lf 1720439936224313406)) (node (node (lf 12819095703) (lf 2031811) (lf 12819095703) (lf 12819095703)) (lf 8389140509) (lf 7181492323) (lf 3391803))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 12175328519692063703106) (lf 7584194667)) (node (node (lf 14161240211) (lf 16644243480) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 119307817394327) (lf 126456051843126) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730989123407855638) (lf 68725718556701) (lf 3178761)) (node (node (lf 53330676293657) (lf 1753295) (lf 53330676293657) (lf 53330676293657)) (lf 4228309023) (lf 13134568226422339960868) (lf 3424585))) (node (node (node (lf 5167521805) (lf 12080021511) (lf 5167521805) (lf 5167521805)) (lf 57727112224777) (lf 100344827939109294114897932) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 7583703057) (lf 118211661586583) (lf 2040024)) (node (node (lf 120409073885339) (lf 16644522042) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 8265136760400524181660) (lf 3326231)) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (lf 12953567408) (lf 108203214782563847118798918) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 2751766533) (lf 16644882534) (lf 2751766533) (lf 2751766533)) (lf 46734412128261) (lf 62129454227497)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 7181000739) (lf 62127843418185) (lf 1080995317913600174)) (node (node (lf 10256632915856606773254) (lf 138549740404776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959873587) (lf 136904298930329) (lf 16980590812)) (node (node (lf 6375612447) (lf 14228676692) (lf 6375612447) (lf 6375612447)) (lf 8389140539) (lf 12986944728738332016672) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (lf 1026919682362613922) (lf 57729796874309) (lf 109412288176133265261609002)) (node (node (lf 14027202705) (lf 105563317338136) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 14430150867) (lf 1085498367919587504)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 31339638464533) (lf 16846119067) (lf 3227907)) (node (node (lf 1318945) (lf 1695816) (lf 1318945) (lf 1318945)) (lf 1024029) (lf 15369789603) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 1925325) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 100066027552796) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 119311307530437) (lf 2056419)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642841239) (lf 123709890977949) (lf 3211535)) (node (node (lf 106113677910173) (lf 15302516836) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 130307766132933) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 12482723847) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826474012186542088) (lf 14832738501) (lf 1080994218402152652)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446929) (lf 999917878962077846) (lf 1024123)) (node (node (lf 981871590655615122) (lf 12885491776) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 6510338079) (lf 3473689)) (node (node (lf 11208532131) (lf 15034138720) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 128108608643239) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 55528088969221) (lf 16913465468) (lf 55528088969221) (lf 55528088969221)) (lf 125908377182341) (lf 136904835916005)) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (lf 129205167022243) (lf 62127843385361) (lf 62129856946257)) (node (node (lf 118208171548823) (lf 12080144436) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 1117015867454570648) (lf 7986864223)) (node (node (lf 86441664369572614550798358) (lf 15033983072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 483357) (lf 1013431976714764448) (lf 3506485))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (lf 30239321546787) (lf 99135164195684672269221896) (lf 15906726059)) (node (node (lf 82814444134824463330082835) (lf 10201194520) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 14430134419) (lf 1085497268139327664)) (node (node (lf 84628054144109948558278664) (lf 13087719478) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12148162724) (lf 53332555816989) (lf 3326211)) (node (node (lf 53330676293663) (lf 15301640264) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 8634112179769926238370) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 1925315) (lf 7584194637)) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 990910679573217476) (lf 1859763)) (node (node (lf 972865490711117960) (lf 12482895930) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465887019158) (lf 139103322218709) (lf 3375377)) (node (node (lf 88521223381137) (lf 16107823216) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309471) (lf 1062977070778040484) (lf 3342667))) (node (node (node (lf 647185) (lf 1105987) (lf 647185) (lf 647185)) (lf 128104447402149) (lf 15906480269) (lf 1957999)) (node (node (lf 117108257235077) (lf 11274838056) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 53332287332377) (lf 8255266875)) (node (node (lf 88521223397525) (lf 14362869824) (lf 88521223397525) (lf 88521223397525)) (lf 94905178124557991190806554) (lf 123710025162911) (lf 3326235)) (node (node (lf 11476983971) (lf 2031830) (lf 11476983971) (lf 11476983971)) (lf 811075) (lf 1071984270166999206) (lf 3440993)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 1630279) (lf 136904835915945)) (node (node (lf 82209907429036952849055752) (lf 2031751) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 352293) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 118209782210711) (lf 13893009460) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 104576584825608357357961242) (lf 1720442135784570974)) (node (node (lf 14966595743) (lf 15436636262) (lf 14966595743) (lf 14966595743)) (lf 4362510365) (lf 1859683) (lf 3424567))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 647245) (lf 9224444023324234498218)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 51132995625029) (lf 974899)) (node (node (lf 84628054252200188107194376) (lf 116560447045686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148048020) (lf 53332555767837) (lf 3424517)) (node (node (lf 35736342732817) (lf 16912449608) (lf 35736342732817) (lf 35736342732817)) (lf 4228341815) (lf 13134568226422340206660) (lf 3227975))) (node (node (node (lf 684626317392527492) (lf 10469212167) (lf 684626317392527492) (lf 684626317392527492)) (lf 8486322024707295297670) (lf 5436448837) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (lf 3288670225) (lf 990910679573102740) (lf 974903)) (node (node (lf 10404369013426366930962) (lf 123157785346106) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35737953558581) (lf 139103322218653) (lf 3424531)) (node (node (lf 123708011454621) (lf 16913129596) (lf 123708011454621) (lf 123708011454621)) (lf 1581121) (lf 1892455) (lf 3211601))) (node (node (node (lf 1187975) (lf 1695751) (lf 1187975) (lf 1187975)) (lf 1044931881915957412) (lf 778319) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 13892911144) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912512144) (lf 136903762043093) (lf 16846250171)) (node (node (lf 990879889489084564) (lf 131954281152576) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126004372998078634) (lf 1004422578034032798) (lf 3211559)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 1908841) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c26c4bc98aa214c25e3c49508752b8e1ac835705922b8a1a9c35304ea0cea5e2c6ff04652f0e3fb85909783011c0ff827c977f169c2d48a28977b14f42634bbb8d86131a5dcc10b02121cc25dbc215176b0c1c1994bb3846a0d625bfc40716fd2ec619986cb098d2ebe28186e6975b094c5534bab84922a9a403c8070b7d2bc6383880795e2201a5b3c4fb17111dce27d8b668edb20ec3b647458e8a1dca3a7c74f00f92ea62d085e6974f03e419c4ba581fe0ce25d1c0bb02e11e1e0d281708e831d043c34ba180fa1f7441e874c973f0aec14d4b9d84a20d525cdc1ef154d2906369800f017229041ac82c906ad11a623584690e252e660d783b107d12e5e36983368f0b20ec3c24b95844e0cda5c9c6150bad2e4606b8b668ee32a6c2c84743846a1dc413887430f1128e613983e314721e125c7c6d306712e3624981c7087a0f8c5c5ca390f8d2e262498590970f04741ac47d38fa6111a5c2cad316dd2e0e0e382eb06e20154139813f14bf1e1c416876e8fc7297c3f14b8195b21e0a5bfc5a10b7d2df608c84ec96f7101c30685c696f308d41354b57817e2d5a5bbc5070dd12dd606f8b738a7e2dba5b8c5c30d8e13225b7c4f5080e13325b6c3b106a92dae28386e696cf06f45b34b6989f22d9e02a813e96cb143c3734b6382320d5a5b0c0db09912d7e038818096bb0be435b4b5b828a09f25acc24906a91f5610782728e6b111c39a87d4877708ec1dd834496af06840b84b558ffa1dc2517c6cf0b5a28bc3854b5394721db25a8c6a5086a19dc20f85fc83c72cdc11481e2969f0c5c1ac41e38502175c2ec8471004e10620e9c1d303c52d36309849308752d2e08c835896931b8411f8344968f086c2e344d189a210625a2c605047e09aa582c23f0c1609ba581cb030e1a11bc5824b438c421b9259cc551167108ce18f83cb070108be117800704652d0605d8b3f8a4e05ba3d4c75310421ea259ec19f167702ac0484b398962137259bc229082e176259ac573096a13a2599c11501212cc631d86da965f0bcc04840f781ee136a596c2fd05ea02423e7c0ab05820242395c72b0f9e111a595c2ef1653126435342c78c621a3c16682c706fd2c0e389870f0cbe199c5814a1d8dbe0ed433e860914392c9e0d2852b0af51c9e21c809908691c9639386b90e492c9635f86c50e452c8e496821514112c8642387e590761f9258fc6df077e0d1a1ebc16107ae0e0258ec67d0d392c6e3678710963316bc2eb4b178fa2111a58ac38b12d12c4e1d28a0296230c5c19c4b0f872224c2586c0f31617158c25784d896130c7c1eb835695d70f345754afd83320e041c2819d15f92c1e0ec814e949f293c4de4b058df22c0e37d845a955b14f42c8480d955a2032580c3cb06ad297652e84c895ff0bcc1414afd858a024257dc67d0bd12be62d585d495ef198c2eb4af58c822bce299870a95e320b44244aef84920c841ac4aed8f320cca123c24704f928d61998a350b852bae1e7809095d3201c41687e695cf09341e8835a95cb0afc571c19d01212b86178824d05051e3e416878e95bf0bc40484add8d4e171c56dc82715b321144014ad7843e0cda56ac31b066d1e36422878c958f03b45634ad38b222a5e54b87e295a30c740728338959f1b4c388473d90061cf441386a6959b1bf418c838495970c6419b498f931e0052564c88713860242563c4b30191201641d880492a7254c4388014958b089c19f4ac385f20a0a560c2f90d692afe30b86e2957b1c7c55dc84d0fe52ae62e88336956f176c2378712956b0c7419c4ab38dae1762558ca430f012abe27f86e6955b213c4124aab877e1c8a3cdc79b109e1da2554c07d088e1d3c41f87d08ad311642b44aa786aa0d640d38122954b156426c4aa38c421b8a550c6fd153f158c3874a9d8c2e1b9254dc7b50ff71ff43fd4a998a1a1ba254bc8450fe92a5625784ec9527210c4134a918d3e1c7c547c84d10492a3618e80ed0671204641d88109517105c26e47a58e8a1e92544c6250bad2a1e29f81c10b192a162ff86e8909b213c4264a8386e20f8a540c101067d29fe408883b10a529f618b835694f71bf436d4a79901a17a253bc5ab0c3217da53ac1a1017e0482539c67d0d3d29c62b5871e94df158c3884a6d90a61e7e41d879e94d70c5c12883550bf217ec2d882cd0d1d29a627f86e894cf12c436d4a658c821c32531c23f0bd11e663a2879894c312bc27447938f26297e422876a94bb1fa43cb40e781ce12cc26c41e383c60242419c8330d99296e03e80570e9a20f43a34a5981fe0cf252bc6e10bd21b241a44a558a661c1a3aac7c10e7301f439c875494a710042644a5181960ce2527c50713651fa63a187e8908721144214a4d8a1a1b9a525c6e10b42084411f85c10bd229264008a47909e2032522c7ad1487213c3cd4a41802a096451fc0b906b128f6002800f046128ee31386e4947320ec3d84731800201f4396883f0e9d1cbe00087310e5d28de2e08a358f2a28ce41688068f6f1d143db4a31908a1f8a517c54d0ab6116a516c0cb067928ae2068a298002111c39788390fa5289e0b38384944b21143c94a238c3a09441414a2192aa25844ad8a1f880e131222bc4570029287611f83650bd21b241a24243848619fc2f44541892215042c84a1b8716259a1afc35f125928661af83671151) (ReplayFast.packedGroup 6 0x3a40b841a5871622b4489870f0e261be437d8c3f0cce19a4235847712ca25840c281810422032c0748171034a166441f895e98ab186c3724c53838e313a628c61b0cce17e4008801307f5313e27b80550c26124c5b4843d09861642626cb8104e5312e1c58912945b07fc5164c2f868230ba5e1c1bd0a7e13dc5e18b9098932d24558826a988f0efc36f830f06d22c7c6168344988b2da44df483f907e2552621c967071a23aa620c013002220aa61fc0130022254a61ec055169930ee00980110fd930e61c688de909f015427d8b4c8e67004c427406981ba01a4204804d041e1cca617cb17187230ba616c23b18592e0e1088369137a146402a85990c262e0c139878b10b130e661b839711da268c4694c37929e268c4b44c35940630ce28189f89863004c0088820985f259c1cb88ea985b08dc5dc4a4b8ca2292a5e7c211179d30ae3208712985310242664bc389261db45e14c2782761da45218b1e984b0b843534c238d4e30863c28828983f08dc100826e983b11f43aa8422983722fc5e4c4f511692e0e2b586df0dea1c8a58bc3a30716234257ec6170b5629062ec85d7135711c420c49a78c361b8a4d1c7130dca0fa41f686a9133f0afc1ee899b81020c024cbc21104e5264e1cb88de931f1b7c1a2498b834202fc09249878e0214c24b6c5ad0db524de193832508a92466185830d0e5d23e623984dc91af11d423884dc90c31c04430838091672bac048816106f9223e1928384910f1b6426e4879860e0d1a43bc307068921860b68454909f004441c484587f2137241fc4fb170520f60058a409077021c57e40159136005241ac88f106920b6451882c905721744154821913e208240ec86d1039206e43a881a903321a440c4839910e263a409c88b10251ff644b87fc8fdb21843f647db91261f6a3ecc8650fb11f2e43e87ca906f1bec5e444d18062134222dc88308b50fee02283fa87df21dc1f74425890a1092213c485084d1eae44187aa884711f4211442188fa1082211c3f3084510861f9842088b721e422d40138026116a004c00908b50046008845a802b268c00a4835932e0052416c9ab002920ae45980149043269c00a481d926e005240dc96d0029206648c80149027264c00a47fd933e00523f6c8d700291f6e4cd80148fb323e400a47cb930e00523d5c98b0029115622a801487f70fec00a43ef87de00521fec3fd0029112e225801487f30fe400a43ff87fe005239bc7ab0e6d1dde3d587768ecf1eac3b3474b8f561d2a000c82100011efe41c87be8f7320fc58b472d907e1cb203ec83d00f91e2e3dc878a8ea320ec3a84021907600823e3c83b0f8d1d76422875c8eb321143ac41ed908a07b2399c8450e651e9e42287a68e9b1ff43a647c98ffa1f2a3adc82d0eb51d5e4168756813f20b404f477d905a20aa3bcc82d10251d7e41687c88c5f213c317451f909e147a05bc84f016d1b3641b86cc8ebb20d4366462f903218ba3adc81d0c5d1d6640d862e8a3f1fb428f44678fb2119a3abc7db08cd07b63be81ec832f1de40cb40b78eba02da3a8c75f016d027e3ac809e8e9b1d6c04f473f8eae027a03ec74d00f91cee3a8807c80431cfc01047338e760082000c73300011cde39b80009707184c5c14a41802229025dcc0391771078e00481e2888f12042234bbf87ee2efa5c8c4f517212c0e1fc8b02858f12241634afd811a2bf2525c6051495296e01b8a5a945f0ffc51742438dc2090a5e4c4b1179113461fc84d0963f0c3c58f42458076091224ec47b0939104e1f884128d131204344457188fe15c202bc03700ad108e01e8422884300f4210449b88f6126a087c039021d043601c810c8f9f12243e74b3d890e2cf220cc3f90831018601f806080bf00fc02f44a78906129a252c4830949128e24184a282470104091412580820492090c04102410976021825c84b3010c12c42578086095a12fc04304bd15ee243857a89770ff425d441b87f2106a20ec3f908391a3e244868e8d23122434845b787fe16da2bfc4870afd15f6243857c884b0fec212469389121a4a12dc04304b5109e1fd842697b700fc5ed4b4182f22d02593c487164d29d60208a748ea719f41e4c5a10bd10e0e1c1807c832b1c8434f82d90e3e1a7c0ca82ed0ea60f22396c72d000130662038438982f08fc1374ae581562b92419c11d06ad207e42788328fa31bfc1bf4447888e1a243e8883f103d305638f856b09d1304e08f8356982304642774beb92b22faa607c8a7042a2302606c16f0701200e42288030b8d1dee26084c4839701f40e5874d107a1dea605c08301020f72604c67d12c51ea611f867d0bd91d4e3d4807c870720843a9437d87061b4c1be4c07860e2d22602c5250a4e0e0253cc84f14f1130636384c10b85300e08984ea9803122424285fa97ff069c0484bfd8a4614842744bfb87a60f440484bf9843608344834bf785ee2b7a058c05d01612fd624484830d692fce32d8655140d2fc624986a697df16ac2fa4bed820e13aa5f5c87101212fa6083856b09d52f9e11485d697cb058c0bf4be38dde1c8a5f0c2af0d3d2f7e084813a97bb13b427784b50af52f6e05380230296017a5ecc4ff09d52f5e31386ea97ab137426f84af0a2d1f5e3eb844697a70c6419e4bd1842a183c1394bcf8b4218145a28b810b812f3618383489797)) (q (ReplayFast.packedGroup 6 0x32ae389870f0df21bec1c5895912ca199c1544b9b80422e6c37285ff0dce1c4c38786fb1942249c49182110a06249448d840715b92e6e5cd8ca50d2a329a654c78b0e8a3272653c6e5062e1c4c3878c7906721be437d85d1005e19bc1188477001e07bc081835916ae0602652c9a312652e6e55c838b1262244c65286e5062e21c43898c7917360ce2652c6e50dce0c5c281895f12aa314c1d883550e2631e419c85d1194707bc0178230994319a43308597923e165a64fc2110b81327618b827304e207fc11a833b06b2032c083813a99370d541ac81a7193302e40914c97838e06ec4714c95927a004c00480111039314e1b882eb038e314c1f14c9394621332648c2c903de096241fc4930d4a20c4414882f0e8a20fa647cadb0d3d323608f857b09d131be63786a499171fec4174c87862e088c115881b023a321a644c4f701ae14fc2634c8786ae0d64642c2c904b1320e0ff8c78990308444f84c7f8b56185c2eb4c7d801e001c0814c7b8dea0692629c7b50ff61ec43e3876d06e2314a63cc317066d31de2fa85f905961a3a55cc8ad07222ae256ec2e10ca2124c56e4c75880e170a639c5350a761f5a55cc8ab115a2ae445e4b9b805e1744118800f173531b656c882714e52ae645486e50bfe1b9c27983170a0622fc45a8ab9118a186c31088c31182101c2d084670b862004404884d0f921fa43fd8c6d115e1c4c35483ec98db17fc45b885b11621bd41d986dd0e461c84343868318da31c624a848d00cd31b62b78407087a014c026838300ce1d8429d8b6f098a164425681c101c12ae637388b50a0622fc37285ff062e124c1708c6d11822ae43894c6f905e1fec2c84c6d9856119c3538adb16f5317e24988b4987f19ec3dc4c378b561d7c3be86a70d4a190433b85d50bea30ce200841f0869119e0ff8336834b1b7433e87208043069401089ed119225a450b839108cd30c63e38828970708d413747a781b60da419987950e82015458280db06d20ccc3cb879516aa1f243a0836909ee019402a861316d209bc5a681b50476307239fc611080e2dc2233c92f018a25a41df86f50dbe0c3c1b489dd135222842358a0309ee119c50a873f0f3a1e8c3cf8a3116aa214c03287230e421b945a1861b141628444df86870d062dbc29d80668e7f0da45a48c55142111ae61986e688cf1a544c18341081f0fb44cf83e8818b032c06b833f11da03140158184804306941a08021186e259a154c009187d008615483bf0042284c1bbc9db0e26197c333806b04cf1bec387412b834606ac298409f872224b2010c9eb118e0b840108a0113b61c3c38986f90df601ac334846b14122e0c2ce406b801230c2010c39711d630ac01040678ada15bc5544065809e071409f402185c20c3c1b486f518c213dc36f89d9113a26941338a43109a2c7c1a287230e42042411b856d0cf6008406580d9025204ac0c28c470e6e018c24c87d7013e14ec3fc859080430da458f810909ee0194623820f00410196170804f038a126409f876f013e019c0328a2880430da458f810b188e1ce402487d7092214ec035840f0042119a133c2e1061e0da437a8c610dbe276444e89a504ce032c06780d9030a05fc03181590e7e1e743d38377051a0a4439b872f18bd1cfe1b48b1f188e04a409584990e7d317e3d0879f10a61c8c2b6856f0fae1cec248804f038a027a133c8250ed20b8418783690dea318427b86df13b22694636820f0402317c0e28c4717721e7c613885304ce1c8c2c386a698db1e041b489bd18d70154309827298d3184c4de4c5f86d204fc09c804f17710aa60d28c5f07220aa205bc4ad021202da633c0110fb53196170827298a312b426342a9877e31441544c6392562c5648f87130e1e197c3338b1498a30d044d14b158df6165e009801100122062154c2a912f225d41b4830f0dea165c4bf8c51169225dc58a897c98a31e7456c896f0e261904331897b0422101c30885c68b2f1b7c170897712de140c309859d0b2e30ac245856b0d4e2a3c39142a992ea13dc631897306d20c3c36f82a912fe31945a4834512fa08d4389870f0cbe199c36786fb00123142632c91512e625d41b487a316aa25bc5c88b6911a6032c0c287130e1e11dc32f86630da61bec19e8013001208c2154c6f50dbe25c44b5887306d20c3c1708c610551318e4b987130e1e1be437d8c6512fe199c627c0130022002440d42a9989e2d2458f8345021208dc4b780550c26124c6318c670e821df404f827305521a9a633c49309ee1fe43b788550b222da439085350a76036433d8a28989f1e843d1875f16aa1fec627896e98cb0c3c1b486f518c21b7c170897112d621cc0da81c50e7231945a48b1f188e3074096820f12de184c5a682730f161f32632c2e112e225ac3d0879f0efa214c39187210ada161c33d87d70cae1a9c309896e98c701541b48b1f021613dc6238c1d01b204fc62c8b4c98c31b7c11d8681068a29b43904c5f8682268c4574c5d81f603a441041a5873a0692371c5030dc52c5628189a6834b069458a4c5b8ca22dea5c6c05505d6184c5c640c582fe0ce4062831b105931663af876e98af0c74074833894eb29d42754c2f89222aa260cc611183106960d28b170716244c07d818500560cfa41fc7c70ff6313a0d2cc2f034a1124042808d08a2247c03a81850302) (ReplayFast.packedGroup 6 0xd646af823503fe09a26bcc4f5099a331c2018aa89aef015430586e1047e2c1460f834904e2083c16f8bb89aeb196c64f4d738bf217d4165c2cb04ad1f8e3f1813a9ae3101c30885bf0d8e13126b7c37101ae06ec5b44d6d89e204840d383e8935731fc4d585d89ad70b646748a8f0d492af655e858a9ad327f46b3cbaf13e5173618b861718f22c4411585cd020620f436d4d4991ce03ec6a44d65919e03ec40e4d6391b2358607d87ca9a9713dc29e8d4b0e0d357e18b833a9abb11ec23e8461186210ea6adc75f0fcd35661b483711265355e18e831b1041355627b8499038a2ab26a9c4f70c9a183c02a84071aa129ce24986130e0e211c424884b0f8e1df43fd8b4d0d4e1a742c582d905da19f45394d518a7a124c383843d0f8e211a6a7cbfb07d1353627b8bbc94db0c3c1df8b4914da31ea25cc4b9063a1b6a6a5c8470fca13326a4c8e701d21ff26a3c5a3193d062e0c581930b19351607d80e910710c5618a84ad0eb90ace15b82b304d5350e0c5813a9a83168c2df43bb861e0eea1dec30f02160ef22d2c7d30b4a1cba69fc85f11aa2aa2673c7b91a0a339c5544d3d8fa61efc2104d3b8b66094c2fb4cff866e0cfc18e831b19fd34e656c8a310822085c5b84d37863a20aa69ac4ab098934ce34287209a6306d4085813c9a5f19ec3904d2d91c603a407d88349a57151432987069a5311ec23f858a9a4f0c7440e4d038b4a340a692ccb319e22aa2691c9cd133222445544d21994e1bec334858899bf1c3c38986670cbe1bec2c446798cf2179a3eac3ed19be0fa2100c2010e5e01243ea4201840208dc1354d1f868a30b41a34cc98092085c13943bd877a0d1a5cdccc91736193c3dc4ba18c9e190c2de87d70e6e12b406784c889371a7c35382b71742126a68ec9df00260024008882c9a3715ac391473393861cca620c6fb0df222e40048c409a33198c3854d178df21bec6274c679a1e319a68ac2df04e5344e627866712fd2ece13781071765344602781b9027d343e33186691a1b275c009800900220052633ca07139e199c009800918cd342e4958663124d342611a85e89a0f1be437d8596832f34145dc874f0ade06d40cb4d05878e0f143a74d03840a1702680c0e919ff03ec4a94c4191721be437d8c4099fb07fc1354c3f8d4e30fc24c874e8a3b147426384630a9133ee135801904e133ae07480fb105524d6675830f126933e629a858c99ef00e401b813c88c311ec24086a488bf118422f84cc99eb0ff41ff86da8fdf0b6415a82b904d616f434f4735892214ec2c54463898e118c26445498e6a1fbc2a44cf387620692678c3f507e21322677cb55027d1476255851d098d147e25585350ada147a0c7c18d031e1c8a676c48108fe1c7a675c3f507ee207a660c6f50ade330261fc6a70d3e124461f4ce98dea0f04673c6810e412e6e66485c7081a1ee258dcb1b0bb5008601088f3121e24341c58b9a8b1323fc2c44ce3975e240a5cdcb9b134623d2670c6770bed335e3728621062e1c4c63c870f0672197c33386fb005e004c1184b9b91e60e445cd88ee94e715bc60e48a38c9e1f4a2c4c009002600443ec40c5876631ea010c02114e625344f688c912d2285c66b8a15072224bc67188a313be03143728b430dce17fc30d8a0b09e626fc5088c83080e01542d085c3101620243a287c90fd210f426689f90a06280c2c48137020e29f41f68cdf87a62cb266bc94d12d2335c67189ed1192337c16783ec99bf031437384f30dca17fc6708a0b153a337c50888ed137e19f461a8c6f837a14fc2498c6e99c3320c61a84f30bfe3382672c4931709338e1c5898299c326fc02a8407092610f43e28a3115b232d266ec33903de00bc66e4cdf862e31e419c822b04463376074882c99b70e244c14cd9892626fa66bc969072224ba66ac00702092d7e3098bf094e70084539896716be027a669c56b19a319f436e871e999f0e4c4754ccd820e0d62665c58f0d321c92664c6430b461702663c4ab0a6a131a662c6a50b0e1c92661c67b0c861a7a660c3c30e452d7e4b3870f0df2276c37d806b12960c5c38986690716260419c8337005e08c45af800f020532fe3fd878896bf0c5c44f89db18ba07bc1aa835917f62d5c5af4a918c1219f45484cbd951e1a7a65dc2cd0d1d329e37c86610e2129ce0108a7312b624fc653839112411cce0048732994f256c5cdc38b194d2ae602a89b094e7008455c8b9b14e61b9410685ff01b60dbc1c889650c42186c373895512c2258c27984070b422c3e2e1880b10121e643f483330d962d82539c2e115720dbc06d839d0d2a29cc1068b0f0f2a1df43a086e506de08342ff826b046a31ac2ff86950e261c3c32086cf0da61a7c33b8629127221f42fe84250dce2e8e2728358961f0ccc58783090e261c3c4a786f90df60ea433783e911a211dc1e9818517460602539c2e1041a1b9430b85ff06de0e444aa896318d61e1441487130c8229ca627c973189d32e65bd896e996f25e42818976996b13e439f4c3b801230ea659c039006e04ea658c20d18d532961c8894e991b32342764c638ef21e525cdc021173632946314cad8b4218142e04cab81ae14fc6568b90994b32ac6538ca4995f2b643e24ca78dca0c5c389870f18f20ce465386a90cbe199c37d85d1005e0fb41188973002532b63b58a3116dd))) (q (q (ReplayFast.packedGroup 6 0x25846ee88ad18121a944138ad912ba2abc4ad8c6f16fe23443208dbc9813335c4798c091bbf187c3724a9b95360f8a6ebc4930c261a926dac4931bd136be328869e99af102c4a78d7f12be375c4ad8daf0c82335c4b08db50df615443874cd785d6183c108895509261a9c418878b19ad375e4aa8ddf0c82102c4a782eb1afe257c24986131b761a9c46888271bae2b644b0821116f5377e25e840b129e377c498836505d635fc4af886f12a2255c389870d1b7a14cc37686fb11a2159c1da86df038211741f187ad0f6a21343fd87210e4619ec3408067093225546f4c4f50b21377e6ef8de78bfe1b926efcddf1bc5379651884c69bbf102c4a783711afe257c6ef86411b5e36f44ad88d1178625526efcddf1bc737744564ddf8816253c6bf895f1bbe25526f0cc791225377e1b881c705d6124c27d80550d4e20c43a2878b027e36dc6bd833112252a0e0e38a829bbb1b9c6ecc50712b9335e6db8a4d1159102e205895c901b2c7440685e693470c14528440b88162dac456440b8dca102c3738aaf09e6255466b8641134625846ec86270ca225926edcb970e1937664ad89a312c2101c09386e50bfe35fc4af88f306d20dbc02a89311226200c63c8b110e261c346de802f0a66040c5b7883d0fce186c3af8ddc9347049c4d186e499af102c4aa8aaf12b6049c3728dd919ae25844d1c62511e60da41b789311226268c2e686d10e19335e37384f30dca17fc66b4dd988161b9c4aa8aaf12b613cc37285ff1bb6258466bccd70c4e187c4b289631bb220145bf4cd7880e1b942ff8d7f12be2564479836906de01544988913100631e40ff85c71b3a202429987c919ae377621e849312c9376e3128db50b9223cc37d84b506d20dbc36d8931062e244a6ecc82912aa35fc4af84930dca17fc58e440b8dca17fc6bf895f081623cc31286270c3e25844b2895512c62abc24985a112b6101c6a788d11b7a19046e9c5bf1b9320144148b1c9b7b2564389870d0aaa15946e44d4f89f6124c5c2c0d7037a14fc5c24adf98ca353c5fd81cf15be0f9a632c1dd14bb0bdc1f64a3f962209dc51f8dbc9007032c06d8b111225102e20589310dce13fc4aa895b1006036c632891290071b9c27982610dca17fc6bf895f12b2200c4688dd712c2101c52e891318f207fc6e98cd715ba25926ebcdd70e1e1c4c37d8db49baf25642aa85651b6a0aa46d6c6f90e19268e63c8dad04463402401c6e51afe268c4af440b8dca35fc4af83410816244c557895b12aa200c46889a3995625843108bc312c9200e63282610dca17fc67f81ff1ba6268c38981af0c8217445b489610ed6101c4014dd383fe1b946bf895f12b214cc2aa856505521be438686410ba236744b04c6580aa1b942ff89590196035c6d68339067e23444b086d3063a0c6c0ff84070e1e1c344a985550aca190400485c70cbe202c4b2878b18c9102e20580cb01aa036c468895b09fe2c2a205c9551afe257c372840b12c60c1c2ff895112ae374c6eac20d0665374e18384fb047e1b8402a8dd10f221e5c3ca8a4316aa1d045a48065160a09c4101821305622ee2205c5ff12a2255c30b861b12c225944aa8bb7042a124c02a84fb0f2e1e545aa87c90e8204ec032843d04de102c6164dd186921e6c09d4dcf85c231aa6e6c80b0f1631aa6e5c0db14b9372637c82a89b8f03b408089529b8b14243734dc389f60dc46e14dbb8a7e124c27a81c11b7536be38687130df236ba6e1c1c705d601542498613027e1dbc3b6877d0f621fdc35283e30e3a163a60ac4af1829370613f82810152017a6d7c9590aa236ba581c6630e1a2c0c36785d4948b2d2452283e29b5b0ce418e831b1b5a0cfa6dfc5570e1d36f6112821f12a536ee2c88c8b0d4d2e3627d8b8c9b731d7c3fc4db786e20bac6354db592b2198433482a89b6716ac2fc4db18db213626d7c561055136b611589529b5713742e98710871f0e841c789129b531df43d94da78732253a6d2ca430689298627f8a609b471af425685eb0e5a36863de84209b3f165c1b585889b3b101c3088b6f15d2171a597c2c3165d366e193816307012cbe0fb829885f70bec5974c4588d631126ccc1a70241365e0178102961f0c5c1aa4b01863e2c0252ec36f042a2c3c36486c714ba0cca57dca4715f52c3e10a8b0e9b2b17a42f3823d0ea9364e1998ce58f2e2d543fd813917d216323aac75508413116501853f037a13dc06b8d93142a31144a68d9519ca243a6cacd93142a0da45e189be99b317a43638c88988b280c6c98a150a7e06f427b80d71b2e243c6ca8c4519b1365e50a84f719cb18946724d959b2614fc0de80d706de0dc44978983062e26fc50a84f700aa124c2c887f30ffe1fd44268745146204dc5b7810714160d5c30b83b10796284463d89689b2714fc06b85ff1476186c310890f142226fc50585a116de101c65587e706d20dbc519894d125e320e64185c299b333642c84c458ffe1d146224ce5937e33945054d6d9ada36460cd81209b1f135c6c6c4d91b1700c420d4d89818204926c3c6c50e412cce5fd835506ae09545994d478c96351a6c2c32106460fe26c1c31106261cb2539c6ef0a7a29ca6bbc3691aed354e24984f900aa19346a984070d8216fc657843c9b031c7c547869c9aff2ebc4ae4d7d92a6340455a4d7b862e04f409f81070196) (ReplayFast.packedGroup 6 0x39462d5822904420fec2fc4e4f880e183435288271c9b28c456c8b7098770c641c048dd91ba30ea54bca970b15392e30f86e89c9312bc27e85571b1d391e4ed86610cd201aa59dc199167539164ed86670cbe01aa721c05509f604fa68dc4a90d86346c2984d1d8dfa1c0468e4e17858a0b240fe4df1811a023c1ee4ad584462b526f1cbbb0e0d35fe26486c70b7d35f62de8ba10956132229bc5370ada16326bbc4930b1516962d185a4822b0bdc1788bfb012204541ad4d538ada162a67fc1570336054a66bc61515f130562b286670e2123ce0ee88f295f70be413f4ab38d1616c42fb4a718562259a479c1cf012102662398418812f025c04c86a688172d2411f86c90bd10ac653882b111e6102c4b483af07562344489821f044a35f2538c40b12d20ebc1d588d119fe244a4aac4af09fe13624a8c64500cd21c613f8283004a017a437c625044e2acc5ca480389fe1ba430f84271ae11cc60e282ed027a1a9c3be876e8bc308ec11b87308b5306a409042b192ba2ebc4af89550dce13fc4ad86e50562258c6f1840b12d217fc30d861712ca354c4b044c183fe1762158c6e7056225944018931047e2554305895d09fe140c4af8d7f12b6378c02a880312620da45a18df1098223443c1826f03fe33fa158c8031262378c1b4823f12aa182c02a82b10f020b8413842b18562200c498823f12aa182c3708afa8563335c40189311bc60da411f89550c16257402a85df10e2109c37086c90d82178415885a904e21e04521884d14e116a640189311bc6177c438842712aa0da411f895d0d921b0466b85e1056235dc51885a90d8e1b8417682d91c2e0d243cf885310de30544ad486f900624c4364823f1bc60da437083490f3e214c2d486c100aa21bc4a8895709f237447198d050349385e6f18803126225444ab810717722a544ad84f901b210242644d77847e1b841b4879d10a229c61a4810714e213ba158c5a90d92200c4988de306d208fc305895d00aa1b84205896912a2255c27984ff0a06256c4af84931aee1e743c187c50fea0d245a4827104de10f46aa82b1003e2ee26bbc40b12d214f436088431c2e1c1a66bc803126208fc4aa860b0dc235dc2f585ed0b4225845a18cd69aef200c4988de306d208fc4aa860b00aa205c3c5826f03fe35dc1828307066e244a6bbc9550c16378c401893106d2015411f88170f1609c43d2895112ae2d241588d769c830c6c18e89529bd30da46f44e3f9b061d3a71ec2c904ad2aee3918abb0b1935c625784ff14c22a5470781a909b22886290857a8983102c4b4895b0a7a25843088de309f221bc4a8895714622b645b78a211ae2036406784ab09821964324c649040a28a2552c0ff154932f665e87209c77214456c85be9c7304ec719c0cf01b21cb2618c6a7186210f2717cd83069137b60d2867d1979378607984de9bbb21340d24dc78c3e2dda657c5bf195e10d26bfce331225340631286e899af19f44b24c83946213125d6c6e1047e2c1421485ea947f1bbc3838a931639200e3738cd71afe38cc4898a3f16862584372861b12c616844aa85ff0dce102c4b4895d09fe256c20388030a7a2dbc3f38a33190528fe4aa8965147e1b9468089610c52385c6ee8e3312261b9c5888c79019607fc5d6895b080e2dec5748e2e975b38cc489831710e22abc5468bad1b8d340671989131bc2088c7198913062e37b468088d09bdb102c1d789689bc338cc6f04d7f9afe257a51fce331226377c4b186e512aa38dc4b0840b12d219342ff8ded12b62dfc40487e9080e1b9c18b8e2f019628fc6af4e378c4a1b9271ac6c10e0d38ce20583ab12d138c61f381dd17f538be279840b12d213344ae853d0a06257a716c4071b9538ae33b87289c53183c10a826a899f133c6c286da9c4f182433f86a49c4b1a0433d8aa89c4716c43474e21804600bc1404e1f804e00cc1404e1d8926181c58e4e1b8c3e17ea70cc2cd07b1354632a8d509ab7356c21e4d51892614f43778707108e212442587e50efa1fec34e8d550b221a0433d8131036a35e26a5c64d080e18346a581331aa137966f287f49c2f102c32a89689753180436e867d17511d4e30087529c2b0b241ec4e13883219a423787110d9e175a708c4930b1d383e27684e9035202e409043318f0a1db409f833104e5383627784ed17ba1b640d58c129a03340419c4e0b8b56113c3308e0998fe37666ec85d49c0f03e45884e058062113420d4e038f6e0b941f14e0187c636a43514dff89ca17e254bca97098937ce3788df29bfb10d42f38a470f8537ee1db82db07c537e66dc843491471efc32188a29bef12bc26b4df58cfa069439286f100cd374e24985a10c9e10146e94df38de62aa2576c7cd01962bb26f7c0f1067136f6428885710aa2b643e4877d0b8610f435281ff008e0b3c13e4c4d8b621b6a617c6f30e3d302624c8c2e881735fc4af8ddd115a37b44ad84f70816253c60489651bde1b9451d8df10bfe188430d88f311a225844aa8963080e168402a8dcb122636f467f864103fe0b7462685c09be31b9451d862111e6258465589549bdf0dc451d88f29bdb2abc4ae4deb8d8e1712349c6b70d5a0b043494cad842a32b26f4c6cb0d7a347a6ecc0330831335e6ec88ac9813102c4a782e512aa335c4798ddf12c6181c6bf895f09261b94373862509e6)) (q (ReplayFast.packedGroup 6 0x13ec2c08d8b1242352c2038b851ba624bc6de88cd15be24540e380c505620c7c37e8ebd06aa398c1d88091034a1c9404986f100ce0b6c35288271a122b643208b7e826b35ac33e8d51124e200c18a813111de248c48f886910ce245c48e849309f6160440a8a470f921fec4128b1d0d4a190c3278d8b1242101c5c2843d119a014409a8adf1c22245416d80669d7b0c7c12683d506a935ae09888ef1bbe24a26a8c1311c6e23ba684c82f0ff62bcc2c8495187160ac243ec6fd0e21194e27d8d5082631b9443e81311a121b9a098c87d06de0c5402a84fb1006185c37389290ca62544098831f0561194e17682d90ca5356e26b84d9006202e41ff4a739ab6131252ac84314a9194e3778867122e247424986dd0cfa248c55789210a7a29cc55e86450ca6019a098c87d06de0dc448a83150c26124c27d880312a20ac41e58355046a342430b89290dba19f46eb8923104a209c4178aaf148e28c43fd89210bd22ab43638131177934261b78315124e352c68449518c26015427d895112522a74493864d1d7925464338917123a184c02a849309f61b7433e8dd71ad6248c4128829105e2abc42687c70ff62484760843d080635544a88a7290fb0dbc1b88915062a184c02a84fb100624bc373887d12522a7449382e10ca23af62498ebd18613b5e18f823302460d5a75ec4071a13248427f892290fb184c13086950bbe1b7433e862912462abc4908ebd0dda1b0437a887d056220941e5831f148e34241aa4ebd8cfa184c24984fb1d7a1bec6838ca11d8623340de853f18de164453287f31bbb0ec46ee4ec38aca1c4a75ec67d0c2613ec43e8825109a06941d88a6518de2334387870d0aaa3282532c2cf07cd21f6309849314ca1a7218ac31510f93aee1aa8ea58db213a243ec8fb06de246a18ac8030b0221f4752891b062a26c46c589b29d73086c3288e72862b26bc43e8adf11b21b9431289b70c3e26e42d0867d0dba1b9c27985ff130a21ec4d680db0a7e0c5475c8235043619447338a490b813ae61aa831f1d670e4415843158b421b741d883cb05621bd463d885110aa28c456c83150ef213346638ba9082210843de872d04162e6a734c3950561016617b80590509362e53484af09fe189430f842714c23234226852112aa362c26b48039cca200c75e4e65925a0d8c4a548038dca124c27d8eb31cca049c50c85810bfe189430f8ebb0dba19f47348eb906c621b44a288031cfa101c5c28dbd119e319475b83b115d631ec1584eb99d66187c75d8e690cfa1b7431285ff092613ec0938e65143216044348927100639f42038b85119a319475b83b115d60ac474ecc7b1b7b168442a8dbd0ef23a7275bc3e707d20bc44794eb39d6624441b488ee9d670d8c1b788f09a9713ec3778d4a9d53241c49383611289228e51d8a191d523b6471b8ec31dbe3adc27d84931d722abc7598b851d1a3b5c1b38ad718ae228c40d4edf975e3ae2011c0070046388401882850bb20af42d5825e9dbb035c5b948a39d263b5a099c407092618343e387e5100a10f421a813307e611f42118d7f198e228a76dcae916f526ae2d589aa9db325241b3897e9daf233c1b388d29757003c5d54291852218ba76ac1a307b13b4e1d589149da312dc08e84f09d9f180c2d08c749ca7394c3744ecd892a07242c84ecb8066221a764c4ff11793b1e24a843c9cdb1b0c55d4e6386b2069c1aa485d9cda217250cce63143222ba762c03108313b0e4bd836712893ad6203813502623ad2760c6ef0e3d3afe47280fb1d1d3af649c836312353aee4948363128d3ae64bb836712813ade4a1836712f13ad66ad8b6e9d6724fc1b389749d23113c7484eb1804e09f2197c60d080e1f944028d7f065e2dea757c21f044a0ff2756c4db09b211bc20d4e6d8016000c0068e6c9d57010402183589d5325bc1b38938860709fc14083029d4f28b42e14ea592de0db448d4ea384fe00941414bab86422eaa5acc32116b13a86492836d12f1289e14c8a269d3f09441ac4123817e048a70cc92906da25f25e2c1a71c3122ce18f83cb06ae0d5412682491d0a0bdc04888b303422f1414c4e9d846a399a74dc92706da25ea549ca930e0d3a6636e83b70d0e1c826f2c1c10a7e379269bc33f0672087c1128d369d2f0ebc46f4e9598ae3a4c41a8ad786362b5a749c0fb1d153a4622c85669d1f1f6c07488e498771bf461d4e8d919e315c744831b103a3594745c225067d3a264678c57066e0ce410f8d6495ef089c57b4e8785ca25f2742c8f307c93a0e1df8c7a9d03136426b80ed07f139fe16282989cfb24fc1b189209cf70f2c1f34e798c6e0a6273bc64d1ce539d636f8d050e9e15bc3914e738b4218042e04de59bca163250cca1911551d4e36e87529ce325fc1b6892a9cdf25dc1b689229ccb247c1b1893c9cc7398c73289329cc70db47314e6d90320db440d4e6b820e06bc09b4e6992820d8c4914e678b4218042f44e65922a0d8c4574e6394322442730c3f507e2132a34ccc090d3218ba72fc1c706e2390a091c1a102453976190825306b1396e03081549cb3054401181549caf395c47a836d114d395e1b5836f115d395619083fa9c5b13e43088e2c850309fc05482809c4717e4598c0450849030e1918355059a0d640618e2316621a3a5c3c323170d394e128861f1c3617dc27286d706b1) (q (ReplayFast.packedGroup 6 0x1441e40598e0201625bfc60316fd228e09388a2972716ac5c94c33874a369a28fc6f30a3d307601e8c1c9077020441d40c5818a24325e0c66319ad2efe07f8d4496e303c46754b6d8cc2343a154c959055101ae4ed806a96a71bfc68e4b3f86323902213c045084d19e625584ad0e6e19e258dc1f704b119e63e087d7084219e253cc13d14be09a24b3c04f009238fa366c7a50d99220e3c5826a90c3207c400480381ea089419d475199061f12092ccff02491a6e5a981388d331a6c34c46538f620f8a18ac9eb095e27da0b6c5a10c0617020acc3cd070a07c414c405f862e0ce41ac80cb14f101660b68327001e001422c88611cfe0e12025c695024e200c02580c5121a194c1b68981113e276c4418a09062a259c1e5831f1636017c6098b5906aa0d5c4598ebd141e024411a8107023a23ac41081bd01aa005c11480590bfe26f427d81590ea20eb450b47518dfa0e0459f871082b3124c33e86dd13b222743208b1d104a20a44178a470ff617a470885370a82164436486c70ad62efc2a1853f0ea2285c4f58159106e391a58dc04b13ed177619188208263094409843158722194a02fc9db113e09442d58619062a2e1c02f85f7104239443478e1f0c621772556c0db1357101c2644883937a1834249836d130218ec50782510722259c3aac3cb063e0d5209ac67d0c023ae431d8801100a12645238829175204d43aa4653809624b21f5c56d1a790c565ac822105022fea09ac65105aa1a7a099c4170bb62c6c2d685510ac20022098c6191b6503161b7892c8097200c2c08695024e0c5409880c50096219472b81331bce0fac48786531212185c09a8abe8ca704cc43285810bbe109c4818653120213fc257885d94c221742908c8c90bb29a427f84af14c2323426b85290b96105c6c28a668ca7049c72b813307d6243c47b886311fa194a1f5c8650dca185c484842712062abc48080db07d61c4c690870e902b1c1401083cb07d10fae481849309f614cc1f58591037a232c2b285550b121d9e37c86610e190fae33e86dd092613ec3f987ff0fea1fe4523884d0e8a28c43be84cd098e1a9425486c30d8e0b3c0d28abd0bce0ec42b5842907d639ac27841338d2a04cc197c5df065b18a43724133920e0874099413789fe12bc09b8c3309ad08765578902826f13fc2578955191a381426b41338c1a049c72b88ff10ca124c27d89011a962e1448788cb02661fdc41481370a661c4c38786410dfa1a9c01082cf1c6104de27d8eb50b21030e2998b6e809726ac5b880c5062a200c2c08607018638dc10e8815009613fc6c58041110601140438bdc8097181c249804b0c762792025c03b0c0e19f436e849309f60d0406d832d19e20cbc2d08dd3080e012c5b78dbd099237f458e86a50d8612b423e8643055e1c7c63980670ade16143b38051021e10f462c8136865f036c30388150cfa1b742ef849309f6224c4e78cd9084e12a436186c715be23940de853f0b22133455e87f30ffe15ac523874509e2179c0838429026d0cb6303867d092613ec3f387e50ebe28cc3be87f70d4a0b3c1968893139e0cbc0de8aac865f273c44985910a7e2ab2196c5a1080e2db210ece37018600ec18a86070cfa1b745b880c506da124c27d88030b02049c42e896b12e23a6c4bb832d0b42260c6c5897501b6101c6de821d059e012c58e8641065e1f9c3af8a3316db10f45e085c2865f101c5b784c90a661b0c38881a50da62db2025c827105228c456c87c700960cba10ec0db0d4a393c4138829043a082c5188d7d065d29e6083813681870c545b880c51006030c71b836d14f219f436e804110ea224c1ad8b011cce0ec41588d099022214c63d4a798c0e0db424984fb15c227c44e7897b14f20bdc1788bfb0122047c1ad4a798b0227c44bd8d8b139e19f436e89e519b21b0c36385e91022214c39083b107d606bc53c8aac99b3273c6448aad95be2392061c3150c0e19f436e8b71018a0db424984fb100616043f087e70fca291c426877d0fee399c2f48b1d0d4a167c3608641059e1c841d88b5906aa0d6c36983230082030c6c58cd912f627941f581af155a16445798a0a99b318940f183f90ba9294e2cf86c714a6176253cc53f191216443638a790fe52dc671b83151356181c33e86dd008608d4062836d092613ec401858116e227c44e7897b15be362c47289e5037a14fc2c887f30fea291c5188cd896e326ac18a80c515c31834553c4930c75012e2d0860d01b6101c6788dfd087a2dc401e847d0096082c6be405f95c20934178805f004a09fa4d5cddf01860c544018581112e38646c589e7135638dc50249ab93a6225c24984fb170a2b7c47340c390061a5409389ab1662030a4d5cde7018a0db418a880312ee1b9431289f3102b124c09389c7111627c419689f915be23842fd8393056118ee3288dc91d7117ee1e586fd1dad0cb63268b1d104e0cb456c8e768187187c12885f90bf61b5c06184cf9d562a9a09ac13514d210942728b011cd110962d585f518ee113c3188e08826b16ac28984250bea31dc31d86310baa105c267405f8106017c57040c582620c54401869511de248c06285ff0c0e18345348929124e09442d58e5303c6030c72889aa818b35444938d6b0b421b7433e81350bd208d44018315026223bc491891f10d2219c48b891d0926) (ReplayFast.packedGroup 6 0x3af47778b590606024c1d8897b0c023ae4647863b10020b547784135801a31944be867d0dfa3bec4bc8ad7122a25ac4b888730d2a24cc1568ef708ba1594388866912f6180475c8c8f0c76200417382d50926213409a83c71be90ab64be867d12d625c443986fd064a1a542da8297111e0dfc0b083b11df20f6c31f82ad1c2e190433081ff12f639cc3008c8f100218ec1738ef1909a3bc2743cef510e20f7c37e8ad7064a1a5474387110aca3bf477b85b5052e18fc77c837e9de716bc7794e878dfa3bec7438eff95ae3bf61ce891e9df7157c3874ef9859a1a42743c69507be3be477b8661064a1bf42da86db0c823a1a77cc6fd1c613a1e56b8ef9095e3a1c1ce89269d0f0f7c743867d05ca180434f882715b2323c4908b7f12353a1e4948e8713ce27f44dc821b0e7b2dec30684930e793be64f889f30cfa248c1728c8e9def1bf4192801302ce15541c2871103ee0a4c181866e991f19446474ef59dee3bd44c14ef795ae0e744974c8f9d7218046474303844218941814ef593be0034632cc6515d63ada779c22115113bc62488df49ddf398c75e80909ddb140c59848718d2a21c2711cb7b0c1a201441484930d3921c62d9824b0c3e17e42fb83250dd238fc71184e10db61bfc76b82c1010621c2711c5b30496388a636cc6d1ce53bae5588b449a970d846a54e41940a0854494434b8c1e085c2088e4086870d2c35f83429dd3015427c840704e21e0c5188ad91afd3b9e3db8a829dcb015427c827114be04ea771c36112953b862998af09dbf1b9c28389f89db31b2435d83449daf1bfc3474be997d21c8a160c2c10d1d3ad6716896e9d4f38b44da4e9b81b6231a744c92b05d623ba73fcc6b0926308a735c8a91256246c63588ee9cd31a54728860d120d399e59885fc9cc339847338a050c12281a733c6050c1e2832730c907121618044844d4b860e352c5a44e5389ae05e426d4e519ca2183c30989b69ca3281c30889ba9c8319342e34e3f8a0e2cc2718c70d08ea1c3a713cacf067902860bf8183014201d24c7c3bf131d384e18c83388ad3113c2b44de98aa2158464a4d8b81b6131a69cc0d91a712ffe0678c508d2f0bb416c80668a9f1a5c34085910b16071403343798efe0912038c17300e224fc54680ff1b160ce418c8d27126200cc44385631c2501c60b9886d127a315c6c5854f06723a246b288f103e22b540fa8bff1c4e38c44a18e3f0dfe1c046f48c9506f20df40c0807115d50de61bc83e89c7f250c1c28167097a1b6c25d8baf1295389e4798177079a0df25ffc17318ae153c19c8d6515aa251474488f117fe252471f81df1c4e250a71fcbff02e6153c744840e8a9f05cc62b8d8b17fe0c6419a8d270056089471f894303be06140be854f02e2022c04081a306020f9271fc17318ae362c693822511e208ac718cbff12922514713c9391c4b101c56e4d8b867e0cdc18d8d6497ff21b449e8bff03ba38945758d8a9c4b2ffc436893d039e2cb41f34bff97fe0bf41f64e1f852e223a70cc6671929382629e84cc97ff21b449e8bff12622bac1f44bff87da24f44368e0917fe2cb41f481a3030200a403a84771d86384e1cc894c9c132ffc0bf8e0903460fa2704c86d127a2cb41f64dc98cbe1c4a5ffcbff1222372419c83191b15349e18d8d269c0b141c4a04de39462210c6f14dc99b9224445ffcbff075625326f4c54f0aba32526e9c4f30dcd2ec65188bb09b93032c299817301f603fc074881d17fe252c4a6831b127e2b5419b8e89128a07fc478865b1b92250c6ce89389b932ebc4a0488f8dfe223a5ffc5550aca2ffc6d68c9497ff11d45ff4dbd8e02059c1c047d18c6e1f426d3c1dd00de06126c5cd8b129a0e644984d8b9b16199c32f8c951b471bec6be4d8b8e263b0c2aa8c950df2300a6bec5550e1d300e387870d182a2ffe2aa865f19292f9632f870c94cf00fc1f683e9057e02a45ff46d5896e300a1c3c0e503b62f92087c3830eca043a0fdc31f095e2a545308c8d00822c9c3808a670a420e1c0fd86d49af3315c56b8e93105935ae5c08b7a902f311447648118b421b7c11f86050bd6205c40887a510a6356e5928b48932f18444cb4d51827a1e6c1a54bad86c208542d083070dc208fc1a4879d0f422b643a08779175a170a631c60518c5352e3d2880a98c71684370823f176e318c2f54d458fd6202c75384c899c308d46704d3f82ce060a69ec50f17ad34860b389869a3f01740a74ce78dbe339a230c03b08c11cc602787308a3b33c428e43f587ea347a68ec3f31a39321e1138c8695bb084456e4b8d86e22e321f5c3f307d519d630f8e52816f033c05b405980160162336c66d089e19d20cacced0329339e6768ce68d3311ec34c449b9cc235e2230c46109351cc624c87308a3b11fc28e4d1f8d8e368a2e6c6250b99347623f8d3c907f184c41f420186d2080268dc3691a3d1e9e18387a686630dbc1984bad8c162eb23f7c60f0fdd31be27c8c6e95bb184c56e4967806e259a687c6bd1a3531c623f8c70883b384c20e4ceb89023892604c47b1811178601d85e099b30fd46f4440b8dc2102a548c6dd152129161b28a4480cf11fc03343eb88fe0faa36ac6d51ab52e1627c8b8491b7236c69f4cd784c20082571ceab15c5320e30c8e50975700345d54c5985b2389a5dbc361176d02de18980b6907b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c51f87e905c2271c5098a09137a2f0427c840116c128fe10683ab142e1b74507836f0d7a1e5c3ca87e90e82271c50489bd09f231ac5b08a1308022f024efc6510c1e327a4edc4af13e9247e06580db123d275e5c08db693a70e2453849cf9702170a4e5c4710e25271e71689bc938730d450b49af873e23aa4c4c4f9137925ce71689e88fc71af406d84f90fc6362a4acc39f11c524f626c80311b09247e4f9895513cd1e4e3c9833291ff27ac4758563142d22e62b185510ac2237243fc31f06b113065b08333080213022f1c3a1073e0e2450b88eb154229c2244ca0f13e638dc5578a0513722ab44f34487941e189c5064085810a276c36e86df13a6122449e4085810a276a242c3171729112630f8a98855b194412ecb7f15b61a720fcc31f06fd02360fc83e2810b02340428485090e377c4e982ad12b2271c5308baf16d6270c71b86e5135e272c45c84f7139e17fc2498449077e24f412e863b123d114e56c8eb888930ab44ac8085011a377c4e9867d090a121c5308baf1386272c20384931d390ab62f189df011a11245a9870d010a1a5422982ac8f5700cc20d425d811a2b5c24284871da22c4412e8c788d67006452d46978e6e1f02339c225011d178e4ed8bef138e12142438a611386178c04289af0caa179624986070a7a28fa2f1c08d1bbe274a2dac5071a01023604688fe8913023447f82510c3e3002046c08d13b505660ac838088a3190415542ff81e22c42122ce291a060912109c4b307f9023e07a833e811b2d144e589c7010a26bc77a88b90912023c48f8213090a11440468453090e112453089c31786237462b812109e21b6419b8339005e1eac56a82fe89133bdc224845108a60984047891f0dca122446e8085168a272c1098485090e26bc5e185b48913021434a84850912315c5888c7901f61eac0f78ad503ea120e2fe862884272fbc109893d06d23bda23cc4070c9a1314590870688bb03c419f4213811e247c0428485090e271c5308ed1138626bc10982ff9c4a273a109cb1118f22b5412e408f811e0dbc77b408f9dee0bfc373845d011e2fd44e5408f927a0f14339893d010a1b7c18384f3131221fc2428479090e271c53089c3135e036c3d38e2d0426080c4e7808f13a619f411f8dd117720bb40e2883e88bb1b9c27982ff07620e744b98085090a121c4e38a61175e270c37289cb135e036c2ff849300aa38b44e7808f13a611741ab8355020e08d45328ee488bb021406d8485090e1b4c36c831f09e2256408383950276277c3b7870d0efa190458e41f783ee095a17fc6e7090a121c4e38a6113860e744b98b6b1172036c13084f30a0626bc4e580551c5a273c04789d305fe04ec09f8107035e13c4254845d10b221443d28a3110e23534263893d13be14cc40a445d810a19f42498613131221fc39281a50b0a1bc42638a730fce100c3be86971bad0bfe042867d0926184c4c4887f0ed21dbc426875f0efa1c940d2843d1bae1bc4201869683f336a4352408f8c2e1172042c9db17de275c4ed8489090607e404289730d5a189c47f8d4b139e1acc108861b13a616844d782cf0bfe1214243808f117213ec02a89c714c2270c2038e2d0b86247c400880b101221343c587c904da10e411a823f0bca178c49e83170eaa0d544ac83b10dea1c82047cef513b502164ed81f913ae120c24480850c4e1ab2042c3df03f2275c04780850906122417f86b29a97275c4ed8489090607e431086ac995b0c646f74c0783921ce2560c23f0685263e187898e8ce701544d7430381fe2c4214dcc791b2e2c420fcc1f913b5097601787aa83f3275c0fc8b43139d07e618181f90c82275c0468453089216e433986e50d52186c4e989af04ba2b0418b829b0dce13cc18b85b904c21214047808d090e31e419c802f046207bc1aa835907b2050c1f688b9193206bc02a8a6100be270c3b58acd95b22dfa14dc6fd05352b0648f839114e22b041e5839d12e52b0618f86fd06fd097630d89d31a9609744ac8ac10722247a560cacd05ba0f9c4b9425d84c2186c047825d127a26bc4e9808d180e16e4130891f045e32b41b08ac09a9724f430d89d3011a0ec46f88c07123e352c6564c078dfa0c6414dc70f05360e12566c93d159a25cc1b28bce959b24f4228808d07da0f9c5e7836911722b440ec816f159a37c25fac503138d2fbe4e58b45975e271a447c53d15e22dfa438c361180d16d677789c286070c0c47f445d890a12245f7430393ae28ec4ed429b96820ce20fcc9d708a2023c2298ef118ce0a6c14c8b2f03f207c4320887111fe08441818c0113a616d4405878b111e2fd41678755127a2d141b0845c911f023c042848309120bfc35a45b58b6a23fa181c8ff0c821aa418189d313b626bc4478d9f15830844405878b158225cc3aa893d160a015477bc8b91deb2dac4e34ac18f16084416e8b45127a0e7463c891e90e321c4241848915823bfc4b94ef188a611244ef867308a6023c14c83ab15aa247a777ca61138d367e6568d9e9d0f0c4c0848348911f23fc447893d06c2367e565891e911f114422984491cf625cc63c8d9e90e3189c4ed45b5995a117619b891e8607186c4ed41358d2a21c477a86fd1d0e04d422484530e1a0ab671b866e826b2b5c0068c65122a25ac4b8887312fa1bf477d8979064a1a5433e81350492) (ReplayFast.packedGroup 6 0x440098812927b155c25784fd0db624f46fb4ce5802200240098834845b00241164cdb882e105422d801100260fe2662c011002600243fe4c838b5e1b6a632c70f1c6215440354c3d84a6133a61ac0130f95177619085dc986725fc32f8d129857010402284ec97f7282c71689ec97ef0104021835a97df278c2af88de8323064409e425783de095a5eec93f0dc2279a2e7c5cf0e1516a62d484e8810b02146324a67810a299a5eac08517ed2f460428e849677021459d4133810a04ca08ac08502292ece0428eb695bf021456f4b83810a3832479c08511e52c0e0428b029667021459942fb810a0bea3eac0850fa900260428008802302140084013810a004a5a9c08517f52b960428ae495c702145714b45810a2f72596c085165928be0428a2e83a702140e94aeb810a2baa535c08514d5024604280908d2f1a5c2114b2382fa0614293817095b70e745f74a5b94e230cc66d4a358802137a4cec3b10e491afe30c86be89131d5451b4137946e122436f894b0dba283c09b890d04a21d5448fc39d130122ce26b803109b1190e2a8856100d5122624486df0dba251c09b8ddf11e1130651985be891304dc36e84c11212190c2448a108c87021436e83a1075a0e544be88e714e20c7c75588b289131b7426086e713e626e428189fd09fe279c4ce89d1026e242427986bd0d761b942ff84870c4a12242498a050fce1f94203875f14661fdc21a85bf0846190432786430f7a2ecc38944c18dce04dc26085031bbe240a260cddf098120561d089f88983130409b83ab121d13066ef84c08d7f16ac64181e31b81130609b89050d7e04dc373890311f613fc48084f30d7a1aec24986e50bfe13045568407170a1f9c4658a330b7e19046158ec30e1a155437c85888f2700c401681828ee713dc38bc4f913691afe62a890a8983187c30b890683f7187c47d418b8c2226f209bc3ab026e07ec509871706522c8c0c584bd06de1afc50b89bd06ee23fc2ab80d50ee628020fdc3ab06521c5c09b8b2313ee062c25e836f0d7e26f40fd84fd1402130447f80d50ee71e4c3b944c18dba062c09b89bd13ee07ec27e8a01092613cc13087170d2a18ac02a8a171412183c1948b23097a0c54507836f024e1aec35f84c10b861704200864109ba1c4406586cf0df20ccc63b8797083e1f2461e44c18d7e202c40487990f920ccc21e80cb08022f520fdc18b026e26f450b87171412183c1948b23097a0c544fb836f0d7e07ec29988ff0aae0354500833309f606f467241fb8d761afc26b81fb09b104de0c586dd026e2abc52d89f283f7032c2008a34826f04dc38b836f04c21b7419486bb0d721a540fd8e41140a398440a864d123e3b842e041fb95b60dbc1ce818b0e2e04dc5a282610dbe1aec35c8b531cd207ec4a28215098107ee1b7818b0e2e04dc1ce8b4515b637140fd4b539b8a1b7c49c81fb94d207ec3f14adb86de0e740c58717026e2d1436f894113e2183c56d805513652d1635d86b912ee25ec10a860f0983205432680cb0b823b844aa413783161b7426081370dca186c576caaf13e904de0c581370bf72abc6e289ee826f062c0938a6500aa13ec09b836f0e2e124c5768aaf0bf507ee27f8755079617c40fd45fb83161b7c093894113f2158c2fd88e1072629c2576c2611cd21afc57684ff12aa37dc06580310802106c21e84710f9a1e6419982150e26282a576c6df128227e42fd8a36826f1b7c130839d0316299424984fb0b021c5c734836f0d7e24cc4bb897b130612bc27f8215026e14cc2b188d301aa06f46c941378d7e04dc576895494cb2abc4d947178e2e28de1c88a708e2f1b7438b8a0f0b56062c25e83150dbe252c18f86db0dfa271e1d58a168e2f062c36e8a9d09832abc4f9418b8dbe1b744e38a6509821c5c4a389e701b635a44dc84f700aa184c0c58b450a66284438786d3041a2d4a38bc4c10dbe1c5c49f8a651362015451b89e51706202c4ef4bb38f7214cc6a94b83842a0dbc35f87990f160ccc5e880d5059e237c1f683e703ba073c1e88ac895b7085435d864d0b820e544058a710f162e0c3aa4a37953a271a38bc9c7153a1c5a3f1c39514e11c5e38b87e2902b1aec35f82150c1e193451b83328fc7271c56d87e31c5a2ebc4da47e395b6271c5d789fa8e2f036c1b786bf102a37520c5c49300aa13dc06d836f0dba1af46c587e30fc21fac3f387e5109a1d143af877d0fee01945b48b4d0b16062c60e871b0e2e0b646624b4580aa0dbc29e83951765205653284f70b02036c26086950dbe1af43cb879516aa1fa45198d4d1b1614cc06d836f04c2049c7288b45186a38b45b48945035e205261ac6bb136e085461585c0968b2d1450544c194ca271c1ce86dd12fa25dc4ba84c118033ad44bd44c18c2e1304371897897eb12d469044c18c2e16ac4ba80db0d2a0dbc35e86bf09ee25bc2128055083e2d343e687c50f3228c42604bef8756260a532c6dd14ca271a5d9c7e314e2041c5804b819bfe0d625a9c36f0d7e0ccc3cb879516aa1d045d9813a968b08541b786bd0d7e036c7168333137e26d43cb87e91a992b6e4d989e11c5a27c2532ca6513ce28345a18a051c5a26e2532c6e5153a186c4b9ca0712e626ea52dcc5513e9271e4e389ea93bf1aec4ef4a3f8c1e17024e3c3ab142e036c36e8a0f06de1af435f820d0666)) (q (ReplayFast.packedGroup 6 0x614388847700e9013602682631b060d127b6c4110b850ace2b7856d080e2b642e1877b0d82168c29d85850e421ee41f182b305d21d3a223c23b088d356e521884d1ab533ee11582230fb124c61da83b31261014e30589d9134a22744f58a091296101c2d085c31002202c5218a47109a1e2c5a4840b160a0c441898b250d0e01340298f6c87070e0c1748cfa9ebb08ac11188209ea70c64798c38b14e133f625b8f30948b08fc1f18a450f620c143c28cfd06793ab6756803309b50ab624982ac8427016c01f80f90676087c11382131d593d4607c81530676200c020821f1d5e0fe426d488f8cb6223a7a4c179070937c6387870d0fa237c25e5c0f317952fde0208043010e02245fb887f07b118fe2d6863e96370e3447041479636051c3734f478712248a7a1c11917052c6e58d89809e830c5c08c8ae31706397407280f507f52c6e58d8147141e3a744fb8f07862e04645718e5d1e9d3a8e29684ba9d3b0e744964cf98b4218146ba4b1b8bbe051c74e89f695c704640a98151014e2b8a4a9c09d0b1d0d3645c88de83af15b467c41cd8db2354c5be4147828e141c4f781471d46075c28381cd01ca03d40a18aef1025073628389771abe367c0888a7d169e09d413b814f039a3c1c1d28f5d13f1075e0a3850712ee051c75181d70a0e248c372850711c207047a141d7828e141c7a489f3028e3a8c2838f6f0dca26cc2ff86250c4e27c44fa84930cfa0974320864d163627e20e6c14f03ae3d040e6834d12a53d0e312862713e2141c2798f6f136623844fa853f1e862dd2783c19d1e0e0f6279fc38d07122332584c21f044a206a0a3c147062e3a8c7a98b089d33087c11288389b3f087c11288129613051c7518f49084e27dc18b8aef1e9e2c247a841479302051c7a3484587fa21120ebc05d03ae053a584c3231e7d254e5fb8d9f06b50d3618f834d07b20afc14141479e923a8c0a38f7112591c563908e990d06019a288c6c10e2a17a20a3c4bd0a2204640a380e301de17741ac82491041051e25e8511084e051c18f8c4a828f0464755835706b2051c79f82490592053c02d805d12a62c240484c9194fa32445a74ea39d463e04283831706720cdc07280f50286204c0f78b4e9f070e9c17f88ea9f033a8c7a489f7062e04645a78357059209640f783369ebb0c5c19c833702863d727bfc3a311c13d765a781ef1eb93df64c08f7b8a0e25da7bcc50713dd3dde2aa8ce4990b0c7c43f8c8506ad3dd6486850712053dce475850d11bd3dc61cf88eb0a0e23827b7c9f70a1a278258dc7130e1a15542b286f91a250b0e18f837f06aa0b0c58d4f6d8e5a15bc3a74f6b8a0e27827b4c3e10b193d9e1ce89229ecb0e747b1c3a311993d862aa817e9ebf2c8c0d1817c80c3018419d4f5d862e3aac37e8b1101bb039407a8cf481a314fc5188b730ef6034406e82050e5d3d6e2378f549eb315ec2784f57874a24ba625c39d1895254e4a9881880e701cc0c2477b880e2b64518877b16dd296e0db858c871f0e3c52d892e9eab2f04331841900662e4a7a9c11102863d4679e833a9e933a8c7a48f47062e12f42888119169e094c7a7833880c302040ce814f004a01827a7c0e501ea20827a6ca011302284c17586131b7619041d3838d142e29c47a5c6fd0e193d1e7a389ea9e930c5c19c850701ca03d40a18b4f04a6204a7a3c50113ed3d0e3f287f717113a8e7a18ea31245109630b8424828f051c7a04f4581c603bc4094f438a0e24b4283891e9e83075c5714f3f896e04740648b271da13cf610f822510413b9619d82251d592b7656b833915ba0cda626c6f9189936ae6d58ca71dc93cee07f8b0a9e732b5441fce2511811c660e3813711de0dc44958e8918a61c6441f4c3d801e30f279bc0ed020233d279ac97706e2240a799c13712453cc60b180c89e5f15847884f2d80621762788c00900263c42795cc1d08693ca601885da9cab09441ad40f7882e03da08ac25102292b760178820826f04dc56e88c71caa1b7c4a589f71e3a28da793c251022a0a0a790c1e103a2024256ec13715ba3ade75b8e6095bb04dc54e8f210dce141c4608aaf117622d42038503117e1b946ef861b114e2b744624f258dbe2522791c6df12993c8609b88bd149a2a7437286e71bbe186c28789ef13ea27844f889b31c4a240a78fc6dd14213c7608c8b009e370eac4fc4f198cca19740354f179be223aa78ac22904422082789c50116193c46008882a9e1f002400880130fb53c360778f0b81c62082265c6bd0d7616fc57484ca9deb227c1ac835b1dea17726f0c5631bc13c2605786ae9e0f020c0f54f0593c213d44d94f0385d6375a780c6bd080e13d42624eff8dba1b7c4a34efd8dbe24ca77cc6df12813bde36f88aa9deb016c72c815315ca00bc13e4ef18dd23bbe30f842698eb1aec63a4ee58df6336a1d0c3a1142d395672a891e98eb184463a4ee1969617c45be4eb796d63a1272ac6e71caa141c751c39d12ed395609b8e549d3b04642138b829d0b1b744f94e618dba230a72ac39d115d37fe2ee8833104123466ff839f07122342720c975074227b24a9c38912a538a64ba838912b538362aa8565192937fe4a7839311a537c62aa856500d5374633085da9b531b5c12885f91d46354a6cfc24d0121364e25b86da9aa70c8c72a4d4b89fa336c6fb4d138012) (ReplayFast.packedGroup 6 0x249a7b6c5071ecd2bde2d58af69ea716b433085d694b715bc52d41c983920f8c04e8590811f2b5c56888391d32023a7a6cad715a219cc40d4e05923e0004647c92d14432b5c7a7833f06720c7479e481d9b3e0cfa3cfc3a311d51446240847f0e49051e000814712663e4c3cf89110a22301c746479f9f2600040a38933127e38145eb879f1291200e33e8c8e8f3f340449c894504361cf632882e50e79144618c8ad70672200c072881c88670e744bc40f786ca0ed407b4001800225e41ce892507463e2c47140f78a2210ca000c79f000101a64aa842714c213b40d48a20800326040348f8900022abc07b4f2b9d5a0cfa713c5df084d01a6713800100d20e747bf8bcb0db237bc4914a9b86fe2a6c1c24ed988e219ba713c00100d2389c2578c2b01f2136c19f8a8d067200cc736c31b07f1389e0008069161a3d925f4c6f517d22c7a1d0c5b3064a29ea07bc9f700a6243400080690742051c58684af125a23ac07c84d90c8603dc5048e27141e16c41c18d869c4f23ac0e080f912960ed47a98a458c0a29126c3c38d14e1356e04183da81ef12bc07c84d90c861be407b8d5712d926be2a88cda874327dc1d0806900022c344d74d1d8aaa31de1d488d2964b185c2d582cb18ee198463f488385c220c4106888281bb2c9400780dc81c314fc0e08abb0d860382628c3a5121d287e2548a1e8ea31834203875108691c9e6758df30e410b5e17783e30f621f1c39341b78e4a1c8c3798cea81a7034c628404d89ea0d940e083e3036e0b5c39d874f183a013267ecdb51235064e20384f5032639b42624c8b81ca03d400a4c07871a0ac2592c6fd0632037419b81f503e21b6c1bf8385096a2a6e0d1816e94ff0bac27a8dd719162e22429c1f11039144628888530d8a2d22524c3a511d928761d289ec90a719f430481a50a2229fc205400180021e7e03486e68ec71c3c718870d0aaa197c3994689873a2482343cf8516291a0e55f84268b0f24a430b8587123514463cf88530f421de411f86090a2206922c3c613186d119649489a71255111e60a870f0e1a155432f859688670ed433e872510b221543d287791439091630786511d720912171c31912a10ace1d2894c800300044c04265847e263a068cd870689013630880d1080e1e743e2804d087100061d188eb13ee0004486410d83920b8c1f140018002014e1d28a168003051c7a98f9313d63a740788069024e10cc504868700a6177c4de889d134a276419483b509ea1844203810d0f3a1e84521879f00021d043af87ad10a616142c182b307c6099421e410d8c2213d42b5889d134a0ca41da8a9b067a07fc59284070c2213d42b783b505ba3b643d787830f8a0f8c13581c90b0e08ec79540538ade15b42b58a0913d622744d283b5141e08fc30285a100a604343ce87a115b21de42f485eb0d06107c22385c10b86119468e410d8b42181411f8b4915820c4c083810d09de1d8c20f8d830bd62924603405380a6109c223c1ff088d1a1e50481471ea627ac44e89a513b203c40938687137a0ed444e89a5065213d430886890f3a1e7c000885317db14cc39188110dea29c2344c61109ea22744d283290d122c964288001104714cc79888118dfa1c3a344c4070c2213d41da889d13b21c8c59287250d821b0c37a86f1068a29c411d83191a8a1edc16e8e2507c61a2405988228d0f0ed411f86050b42356c408880117da10843de87c1180e360c5a487a10ef217a434380b3148b0b745224c07842e3db25f6c60506520ed427a805316fe07fc320833d1c4e0c142998b4900021e72219cf3101e210cc18c8f5d06792a6e18286d917da0d1a543c22304561ff2223cea5067910ce0718cfc80d33e4403441bf85d62a6c708406980d23de40df40dd86321bf406e8338885f27fc3108b02837f01a450041b785d206fc1f1406980d23df20c9c7e10fca1fdc4268a430e46356c59287250b1635dc37886f3068a1234223406980d23dd2070c6f51bca0ac40658e1280d3038403485071efd02ce0db8c0680d303840348a17074e23aa034c0e111d627ac7ca8f93028e3d4c4de8f4d137a07044f5853f076a13cc0938f990f5a1ebc3d887b50f0a1fec54385911d9a15bc51889bd13d614fc16e80690166282430882110ef502ce4de89eb134a276433180b31f0210bc2198b93098a07fc25685e104d102ce331889f113a26944ec8193141e2e4c7aa81ff044608ac225826b016617827ccc1c11f2f0b741f14f95935e24b27c9c14712953e46280850d13ed3e3e3878ca70da21bec66d84dc9f1b00b420d4f8b81e20ce418c895f8716257a3b0c90306ca2502070c0e10a0e1d844bb4f89874a27e24a9c61712a51d862838f6701e21d827c3c90d1ea726041b2894a81c303844c04cfd864e33f2070c0e101e23d4c19c4cfd822633f23b0c33906320e2c4ae40e19d3a2602000c40714621dec5b784c5040a085c25680010ec203827c2c5651a0d3e065078f718c1626f27b0c1671ec10b2e2fc85f503de0b2a6b9c22b10691d962e8870c87070c6453d4193948e290c1da823f1692356c560840b06220c4c0c98687021a1d8c3b283830e592bf63878e310e1a155432f858889831f9c36084c092a716ac6b985f9000e07bc57e409b8136254a76cc40715b208447128d470ef6170c29d85350d823b64223872084c7))) (q (q (ReplayFast.packedGroup 6 0x3414122419586662ed43628919032a19ec3e9449b873a25d44bc832b0a7e234c2998105194a329c4bc83b1000222bc43986fd10fa19a4627816707020c7c7ba432b873a04140008979061625d445780db09ee0c343fa849b11ea16141d8830b115e2604209897b01b60cac3f587e70f3228cc1998bb5060a24cc1aa82511d7225f2209cca5058b189438286fd1b3604d440d85e30452104c1628710893725d4457897909ee0c2c4ba88af01b60c343c1820a87af19a4388420b915e0b847bc4105873a06dc48f839d12f20004185810512ea083447a8ca512f2082c29f88d30a6607fc382887d026a0f5a105c20b19490cae5b7896e8417000445789790616083447a84f701b621cc4b5897104161f843f587e5109a1d143fb832b11a606f429b813f0b22150400c849909260f5402b86f10e561d1a195c1ff0e0a04d4195887d07af14c4162c6250cc219a4627816700b2206c16286d70f261762162c6610cd2313c0b386fd070a289c1628380865707fc20985310c4a3d4a105c001115e25e4185820d11ea0cac27b80db198e131c2668bff0d861b1c200801f07ae215c42a87fb0416126c2c2c8d3037a1644249896e893725e4209887d0c82126c298c21b12f5126e3be81ff10e625ac4b886250bb216ac4be82a1053e081c33e86a30eb61cdc24887d68417007c20081ff10e625ac4b8862d102a25ec1058a2a87af13dc26386c3099a06943908c0107ae25f433b89330fe625bc5218407068a25ec11a8a76882715942aa8c4e861722bc194804b1cae39c451d8980836f06dc37e86fb0df223446198ec3189d06de387870d1a3a30ca082c39d12ea260408288f5036e28ec4bf41b791ea000445789791302036c18587910f2e1e54521884d16aa1fa43fd8a3307ae126c4998001115e21e4085897901b626041eb853f11a614ec29984f7198e1c144b5897112ee16144a786fd10fa04d4209897b194e19a46278167096a343c2988b610ad606dc39187bb0de21caa209cc5b12dd06de37e887312d625ec6538669189e059c02c84b50a62206c2b58017036e104c0e28e108b0b21cc4b586f50e460f542c2813f00a225ba24dc53f11a614cc426870509ee300437686c30dea1c444a7831f026a3af4513897b155a25ba1ebc4f7198e21cc4b58971098e1b0c39187210ade1a0433d8c0912de16440e2849a861723d400088af12f2260438284f701b621d4439896b06662ed418286c50d960c24499894f0dfa3af4600885910a21d145188ad9061a32245b0853311a621f41eb81350c8202440498a2712f61044739830b12fa04ec1288ccc944f1bf46538669144e313a600c721034a25dc33b867512f904161ce8001115e25d44c0810512fe2d0c6004105873a0004457897501b60ea41c882e111a6253c08283331be71e543a08f7887ab1c846f98722820b0e744ba8f77063e1bf41708001115e25e427b80db06521b247bd878d15b20c34299887d0c8228fc4bd8ca70cd2313c0b3805907020e141ea828705320aac0038063020a060a7bdc7831ef331ac4b74f77800222bc4bc88731eeb24cc3d3896e9edb0e9c47146858d0a1f4a7b4c049027d3d6e256881e9ea311bc0c147638dfa1d8a7a6cd191eb62f02795c70f1dd738c47754ea79d4e2412586c6fd16193bc6299830c9dd730142b347599462331c51286fd061a0ccc299853b060a1b1436489190e220dfc3e98641050e19ec3ac4ea5881a1332736c53b09221642702c61f04a209fa16dcceb0e4e0b6c0db45838cfa37d439282db85b6160c7004ccb9bf60f8c393856f199537ce2b78cea9ba315942aa8f1097633054387870d0aaa197c78847499be62aa467585a30eb10c365128bb086171b2c185830d155a1cb43a480568a3b1b0c378851c9a031bcc2b68f690e4533fe07a822b067d10ce7758b48811f1b5c19d4001811e00042198cff124910ce047843299ff2b5c3398ad110692c3638786d51c623dda40ac5ad1ba11b565f289fe8bc716b43308be6828b14344c0408f811e05144c08213955e25da0f5c6190bb105160478001028a07ac52689f683d703e428084af09b60cfc5468ad7044a30ac1fc4145811e07ac5578923011e07ac0a28aaf102907ae49685e3011d05160478001073a05142868deb124603e40f586d91a023caa0f5c0f904263d442598e6c828b023c0008cff1d3a27dc07c84af161a136c26c85511c0a3b9436a8ef106363a942758c2b07f2051411281eb04fa109c2f882849de3084c7a84ee5833e15ea736c33b044e3b92702c0f902ae054401f805b0426044c7364af78c3a2bda6f5cef1095e298454a8d01035215ec22685511b1b36346fb4cff9f22023a0f5c15719fe02ac0f54aa7908e0ab640287e51bd613120a3c0cb067d023e0a380011c0a3dac0478147000238145eb8e4b13ce27a449086e91a0226c42ff8aa713c9051e0a380011e9a24541568147000238145eb897f1c9625f43748d0112de17fc553897a855b051c7bd8e04828f3814000814709ea0ab41cf891b15ae2b4433987ca855b13d446c8f6d09ea0e7448d4147828e0ed47028001055a2b5c568867307f63db43f680e10ad6204c2838ea509de13a419b80411d5d3db65688ad701e23a4c19f87cb03fe089c51d87db0e7a0052156c0011c0a3db4725839d12522f5c495867d0dd2340448d85ff055a) (ReplayFast.packedGroup 6 0x300c46745a398f22fdc01781f119e91506074854085d3071c03282e90b0b1db432943ef91aa03a407d83ee8a8303ec00a42ef85de12643b883e280370fc400d82eb19d6100c02b453781d223a2298c8cf1c1a1c4a24ec56f14b62aec3fa849b94622eea22fc4f70b22075c3d687af0f622134518876d0511114601c803700763542144c4f719ee144409f84cd1776117c1f882888863360c68d42d385a630ea151c6fd06320dfc388828708a101b603683b3076a0ec405f894b14e20c5c15142e38dfa37c2169c3171c2602ec56e42a38dfa0e8c6f888ea80db01b43cf428988620f5417140e19b4a1f82036c0bf009a03844ec89a5113a284c036836706e2315c4a5810d85462432036c2e502e6071c1f1882309ee071c3da87fb1cda075c3d78a310f1a1eb442682e514b6164424c872707aa1bb436186f117fe1c3426387d70c8203643a5873700da0a2415540e1817e0134070810d06ce315c4a582a3862e2b72086c823009a071c44e84f7021a216442b87b70ff60f8c2c68591137a27dc4d2856b05a504364de804d038e227407084f7017e126c3ff87f50ff21edc51883e305460a94086838b14e20c6424e8abb0a6212342018756893701340e3889d01c213dc05f858d0b223b34246849b0f5e28c4798853193ee26942b586fd06320d9460a806b093a1c545078af7189a287c504449d8d86131c26280cb080e0cf41138a088937071c2c689f7134a16442b583e305a70e2c1698a7118e21bf41b2862d182a01aa070c90d009a071c1b880e1083b1ffc3db8f96824718443bd40e1809a03843d687b1109a1db43c2812313790b8e24e87df0fba1ee403e86f11a65048e0e384f706e2000402a8519027a041c0918bed0b19048e2b589f709de13ac21386d1182a3d5450482dd132d038602681c706e23e5a05fc0e1020a0b8c47789250002104c495849b07620ed41d9891105620c7c37e837f06ae3af45ac8381034202fc5938123083a05bc22c8298883b246c20e85308937041424d8f62888f14fc223449b820a249402684131256012c0e3849b020a246c0828925009a0b8c07084131256071c27b8e11097e14c639e8926897f248c2b5892b11de312c20ec6250e0a04d41b2841c8937380c3ff4447838e13dc5c4891a883b1bf465087110aca165c2d685e310320c9c6c9441383823d8a1e1c3e305de332a1b2c55517e90b8e070804d06e209840828925038e00041b288cd0a7e0b8c1b88b43124e32ac48d436581c201341b88261020a249427b891d122e219c0e08e8912560d94299853b0a6a0ad41d883b507660ee41db891105621bf443e831f0c821f441c0837f02ce0a1c5978ca106ba249c083860f0e6230fc3a4882686cb00040828925009a071c130837103820b8e4958e89123639ac65f8db4856b24ac629891a83831a1c22340e1820a24b2026c105000222a445f804d118e0b8c06580e1114e28ec12288c5114a22d40e0853f09ea36d43fa8a31099a2dcc200886f1181038600088bf1792000408288a9009a0d944558317118e098417182b5117e0cdc01783c1114a040c070800f017202f42b58a7d06b222f416484f104b217c437243c1917e2dc418588c51e7222d2171c2e306ca2c44455432b970e040a059c4271da101360008105115202cc46281b7009a064e51d88a6809b306c45f830b114a14fc02680cb0a7e2d0c46088b51b3a1904195404d856a22fc5888b431156230418588a5078222fc0e0885b116222dc45a86110ef6064c3d7856f00990f0618588a503822d0c4608b1111560ad4522432b9e96301a185cbb118820b5e2b282c58cce1c4a0e4c21f044a20aa059c001117e041445482b5039214fc4528245114e2f240594245858a34da059c001020a22a445f82b5039214fc452885b116222dc12280cb16e22b5446088b50c1e0bac29a853b0926101c72786810cfa19ec63987d301661efc0df806708460b5a122c001020a22a40db8245118222d471288be856b0ec41da88ab062e29f41aa8339066e02e40f7802f1055072600088bf179204140db8001117e22a442d88b1116e0ad406581c9114e0b1445281c101c215b42b788b517121fcc3ff87f5109a1edc51883e31bf6133417784030e4d0b1656b8b7083930ad406581b7000222fc42d88b1058a230445a8d9d0c9e0722162c001020a22a41628c79115603dc46186170b561764018841c858b00041118b710746229215ac001117e0ad416242e39a6e229a0e4c60f0ef61ebc3fa882710a2072452d8d0119d63c0a162c8c10e7a22d215ac105036e00044548245848a0b8c19e42458456088c55a882a836f0004463410595b60e7408281b6832b0ad42f44105832a04141ce891f048a234410688f50a620ec4209424598ee0ec410688f5058a14c20cac39d036e0e744ba800112f20c2c19589810a7e234c29981050762065447a841312f6329438288af01b604d443e8641048a1e545198cb8848b1bf41998bb5060a24cc1bf87d11d7a0a620cac39d12ea25e419585350a760414000830b115e13dc06d8971093625ec3078dcb097e06544a786f506120f041e183330f221e5c40f8b550fd2168c0328d24832b0004457897909ee183c6e58411061614d429d85330762036c439896b12e20dcc43e87590c821dac3c1882710a201943f781950f2a28cc5cd82e10efe)) (q (ReplayFast.packedGroup 6 0x2a2200dc3df000212f4082807d1152036406781c709ee04b41d280bf125e068415a8413125606dc3da87fb19fa1ecc3be82e50036233448e891710ce0bbc24c86a30b1e19ec25f8c73124e082439b42ef87be000425e810500fa22a40e384f7025a0e9405f892f0342104c49581b70f5a1ed43fd8cfd1cda075c426891d122e219c16d856f1c22246a00dc4f7038e247448b886701ae14fc223849d0fea126c00d42b580fa0f7c25e8105074a24bc00088a9017e068417788cd03820ad2177c1731ec9068645482ef076a24444778a3b12560ecc489831f07620d5412889290cfa0d5c5ac8ebd0dfa0ee41db88a9038e247448b886910ce0e041bf81a10122024c48d87390926181c17282990d4a18b44178c730ff636d2177c3b512220ecc489831f0dfa0ec427b81c707020b741088927168624ac1d188cd02ce328443e853307dd04b6096892c80fb02fc0ff833f0746119c03e890d11d62b5c62e41b7838e0a841f1407d817e1474233807d07be000427381ff067e032c0e381b70f621db472189bc836f0a84541407d88ce06da00dc4f7038e0bbc22f8dfb00fa1d1c1f18abb0ada0f0c3f987ff0fea21343a28a310e4204fc00d84cc8787071c27b82ef08be37ec6da8e6d078621643a286b3027d160e649876a88cf119c4a8453799de1e8a070c0e111d9119e23380be8a3b02fc1d9846714e1139e1b888c688cf0c64233443191920dc420eca3b121d0fbe48d8db5092629fc3fc867d0b0d00b60168418825b04b445442e998ba23aa0dbc3df036d0a265658a70817f0f7c25e8049074a02fc48781051eae35e4134c3a311d902fe1ef84bd017e25441ef84bd009202fc0828f57074a000446483ef086213dc0e389dd1352228418c82690a7e14d429d88ed08c20ce406582e905ba2a0c0978289020e21fc4a6426987be12f40828049017e3d5c1d2800111920fbc21881c7083a0f7c25e8105009202fc7ab8319074a000446483ef086213dc0e381d714b6164416e8a8314a209a2230c31919ba0cda218c3b312d20c641d883b5129a0d5411a8357020e13dc0e389bf00aa0b7453c43ef91920dc44878a3b137e285471b873d1415043e01c810e851313dc3d687b105121db4151c0d91ed10a264268a431a36193c362831306221c84397868484d31ec43b687af14621eb442681c709ee0ba414441c3874a2322096c04b06e224ac51d88ee825312dc08e84ea81c303ec41640c9880e2a9c38340bf80a601261d1804880db0ac4026c3170dfa30ec151837e8093032403680bf009a238c0708e95120a0dc402440e187620ed41d9894305620c5c58886fd1b36168c1bf404980da02fc064804d00020fbc38b895f1392265448282dd1286238c02481c3036604a43828b0d01ee27f4218823b0d02038442c87a50f160d0c096826881c31c8439286c501c21472218cb0d12862414446899513921cec3a784e713f6183c328853718d633241358201086212b43ce87a114621df423184608a6f1e043c18a431a7210c2273c6fd0b560e0c1eb89ef0c2e12d47058ce487af15941eb404987c61ec43c28537009e0124273453784e626d46358611085e27ea273c7b10f0a1eb452189951392311c1588b0d18d626d21f7c8e3062e2c4463c8c571a5a07c40f781f504460d6426789fb120a0b744af86fd161a0e141c186950c1e19440bc84e718da1c444fe82c70bf904be34d83e282530364067812f025217841a18ab104d103260368a00812b0c5c19d8225043e3cf46ff811d096e2e1c06482c91da901b602680bf000201b404a836706e211445888c79005e0fbc0b98103180e2c4405c8a7d062e0d6416480bd0176003c37e8385070618f414c43ef86ce0dc422883ef12a114c6162801287df2c4463c802f0dfa0fbc29b85e288a3228c47843ef9c260c6419b802f0dfa2fdc1f78ad7044e33d474780e90e7a23621f7ce13119603a467d83db920e1cf447d409580da013405f809507620ed41d982b107460a0a151cb110176168a141c3190dfa0dfc61d8e130176168c6b281f1066d02561d1809512a1068e2d689490df61be470c8530812b13dc37e83191c26032c04a82830bc60ba40d14283866e00bc29b41a3838e1bf416e83e308be14cc38740959c26032c1f7834106321bf40e384f705ca0f8c3d787b10f661e343b6877d027e011c22882ef05d2014404a853305461c443208b2b055617fc143838503460f6c16482bf050623ea228c1c709ee032c3d8876d0272042c3da87fb1cda075c3d6884d0a221ebc51884510dfa117c29987110c8233c416d43ef9c26032c37e84f707de16b463c802f0a6e178c17485828a6f2b5c51d85370029160e06586fd038e13dc2f182dd07c61ec422f876d0a6604e438881070d0d0fbe70980cb06321bf40e384f705ca0f8c3d787b10f1a1db409f8139020e0fbc177849905d2025429987110c823804155867d050e0e1405d858315ae35246b2825110fd160e34388f087df071c27b80cb0f621db409c81070f6a1fec7368cf70f5a213428883190dfa117c29987110c821c5456b83ef1d1a160c1ac82511a911c5637e85330e22041c34388f10d97314c49c468786321bf463c835917ee00bc0f7823119ea194e330866900b2004222fc7b50ff6071c27b849d08bd193e2888d1b08621b1473a45e392162bf446545ad9292) (q (ReplayFast.packedGroup 6 0x78c50d407387460a5400c868703c60f7c46388eb1d3a157c0ed86fd06320e1c078826306fe1c447b0833d00e607c473c42638dfa0c640788185067a05fc01581611ab6098a068c84d14861a0411d80d08eaf16ac6c98f5c8e9f01647ae474b921a323c463474991d60bfc496474785c207da3a1c4f50ef503de36e80f68cf31af433c454f8cf6153a030c1a700c11cf63008c6c84bb181c12e4731878a31822d2c4ff1bd50fde1fb85a48e57141c77040238452008a31dc6010c751c9e550876280370c5c00d4723864230f238bc60b175911466ac845083d716ac0f5471583c2347a34dc13710ed0e3e1ef838e8d2711cc7c642c7862e349a14ac3a303c60b1c47582ff1d390a4e020811f012101ce14982951e1a2084039806a8d0f078c02946859b060d1a22fc0f501ca20b21e1c1a50b4238ea15ac5450cb21c1a0f1c3c31c6e0ad2047c625044e370422f808f03c50ad615a868700310ad615a80190786377c6b342b58d0a00645d782b5136516de31985b6856b0ad44fa468594760f0a31ec4f9080e18346bf85bf019e03642d24623874a26fa15ac67d0c0e0ad21e1c3c319c600621e1c39d0032188c31e83c28c9f1bf4327463d92a2147637e863d0d090f0e1e181270032188c25e851d0d361a4c48d46b38022002461a469b8032188c34d89270d660ac40e08f3e8d67101c30884f90dfa18f446680d71ade1dac5188ad9099a2bd46bf469b824e12f4349c9510dfa0c6431e870f0e1a38c42a6865f00220024009823102060cf228ec51d00322ebc4d94583862e30f470982db0bde326a28ece510786188c0db8019065e074c35980190c4614744a8863d0746239228ec0190c46101c28e858312a1147620383b50682015427c81270032188c38281b7097a0bac6ae851d05621bd458b855f00421c4c0d7864107c6139c61887ad042e125c5218935188d161e37c86fb11b9147627c805505d6357420386fd06321c3c38685330c82139c61881ff042e081424b833d01963ba4266823b0fd61f9c3a28a33027614745dc458389f21bf431e870f11d214cc06b85831add074e02a84f91ca2049c34d8a07124e251450282eb0dca0c5c5d78587187a1ec434983e30376074a34dc6b30d36254431e83a3119d1ace62586a38c7a3d8a34dcbaf162231e406581ff0b4627d2349c3df17ee0c5c1d883b306aa0ac42f782da8d0f2ebc4f846858e1a1c3c71886610a9a0e8c46e464f8eca2b2a31ec55f1021188e00c846b874a11aa2d6c5870f61168e30784f9080e36dc726878281c323b407480e08b0f1db43c28c9c8a3b0fc41fb85be89cf35ac6db441980aa09c21f7c3a514290f864748c7915aa2c4462b802f002907de30481f687ab0ec41f083550e8604f20e9cebf162106de1f789bd03a60fbc20c8019036e09261af8a12836f0db4496836712960c5c19c8371121a0db44968367129612f425f8371121a0db4496836712960b94124825118ba283c475838d07aa0a240ff8227036e282225fc31706b202e456e449d84fe126e0968b8713ed119e5ac8dfe8833014c1f7c1d300320f7c1f78baf1cdd0fbe00c8baf07de28ec4fa801907de38dc6ef8a3b0dca17fc5d784671c261062233c3df03a60dc41b38451024e00645d783ef1c6e377c51d86e50bfe0c5c64d82771596106615889f3076631ec42a877d08310fbe00c83df07de074a22fce211b81111e2128eed157d0fbe5d78f3486bf0ddc2ad854d00d639146d641d383a60fbc16383c314420d7c4a542b5856a19445668826883327d433e82b513e10fbe0e983df1f0e00645d78760856b0b946d741d3856a0b1c0e98019088e09441f784191de90fbe00c83ef088f143c7254419823227da1eaca0f0bfe180c3038a091426198c1ea8a2f17ce1064227849f0d250f563118663145e17520e9c3c3084e0ad4163801907aa074c4fb442f9e1623aa0e9c89f02322df477a8aef096e0ff412681d31cb10f561e182c707de006215ac3d507860ad21eac2c707aa00642178a0f13ee1414783442f96ca0062209cad11eb90fce07a80e507f90f562ef842707aa0f0c18b82c700320f7c50b889f05fe0fbc4fb811901ba30445a783570aee38521f7c50513ed0f561638f83078700645b282c68773088c1158014876f0fcc1fb85e686d70bfc47042ef8bbe16e431442c7858e231a0a3c1ff028d0b1e163801885b70e0c5658e13017a00bc1fe42c7975e22f215ac90d06d624b2104c4590dfe30320fbc211036f1944636412d9e7a243203ec8cb044a1fb2024c22719f5006600c807d120a0f7c25e8105124a04b4501804903fe3a545658b16825b006403e890507be12f408289251d2a3db203ec0191402006403e821113f60f7c25e8105124a07fc63c894304c20e94501842f168603dc4fe8c7f0c2e16ac330866919ca04b44a841a1948621344c78ce10e4104b637d831907060b1c29685f718760e1416481f6817f0e34471407d87be006425e80491625015e1118b18803731e453e8b1106aa00bc05c81ef106900661ef84bd020a01f449683df000212f4082807d025a22a427b81c7123a245c43383a5125e02fc0ff81a1056a23bc209892b036e1eb43d887b5109a1db43fd81d71cda33f42998209003604fc00c805700a2246a02bc3d505b61bc42b7872b1c221d1c02b42098c82194438889270d9e) (ReplayFast.packedGroup 6 0x279c4f085071e810ace1ef86dd05072d9400041d3865201841d288bb118e074c4644249820203b441541db955e22f20e9c3171d563b2445e84af1e7622941c688ad1596384c53d86fd036707d479b40dd84560cea039c03d007617aa030c3df03661b7436f8073125a231c4fb889f141e252c08c83171d3e39745a783571e9e09547c18a1705fe0374030407383661b7c36e804d07be01cc4958c55125101ce0398bf703a6315475b41d3862e23144fa81db141906ce0f183a5142e078c00c804d0491051e32c85be80e73bdc4a58eff1df2252428389a6809b013415989d2809b013449681e30dba24a46ef804d125a078c0398695028e0a0c4924147809a23bc49681e30dba24a436f81b3028e01cc34a84bd088e074c48d42b3809a0acc09b86dd125a24a46ef8073056604dc02681b30dfa0e8c4668efb124a1a5414142b383c6013474e42838e32246a0a3c04d00e60f7c0db804b06da3ccc7508baf125902ce1b8836d11dd013602680b3028e0e8c0fbc8eb121a2b5c62b8c5d037704b419f4147809a01cc0f186bd0dbe3bfc77c88f10c3e3a3437186e9037624e44a184f3050502ce02683df028e243405986dd13ee0acc50740b380e6051c0d98317009a243410b88eb037607dc17283df036e0f8c4fb87ad109a02cc159c251097e384c04a40b3862e283c33e87250ad602cc56e421798ae2b720fbc3b107660b4c5384147862e0134039869503c61af436e81f7028e085c0b98c5718f22c4402481ff05660b0c30f82511c962e8c53542c387b62412159c90915ae352210bcc97042e377c47d8905119613e4141c493191214fc56942178746239a0fbcbaf028f1b94481861f1d0901b61ef83b1076601b2097c3b1076a24c461d83190dfa2b2c709837f005e02ec429404d809a01cc09780190dbe250c36581b3009a04bc00c86df1286051c1ef83b1050624c20a3c07309ee1af417580d7191237943f5871b1dcd04be026807306e20ca40d98695025e1b7436f8eff1df2252c371861703a624e2097c04d00e60dc417581b30e0a049c25e81e312960ed407b8a0f13ee04bc475855f028e0c6437e8acb0e221d5c32082c3141104be0f183b500e60dc41758364809b01cc026812f03ee280462989bc83ef04bc02689f700e606cc79882eb0dfa0aca097c12f009a1b7450789f7062e06cc03984bd07620ecc53886fd042e0b8c795412f83ee0064026807306e20bac0d98705024e12f4097838711d6157c0a3ccd7035e0f8c3d8876d0f0a26f45b4814718d50e1e6c3812f809a07dc00c82eb036601cc37e812f05670e1c475855f0e2219044de838f056628221c7c21109cd0e1e1b8836583760f8c3d8876d1ade26f2159ce470ae60d920fbc3b314e207dc1d88019009a01cc0d9812f042f1bf418b8127097a085c2d582b30eae0e0c19e84b7096a040c7238f28842f1bf4504821711d6157c38886410587084427389bc842f28244ec89a5113a26f406b860f09f2101c6b785a30ed6081410b8a3115b213246bf84ab1741031e0638ea283ef0ecc53883b10032013418b82c303ed0dae004801319e907de02682eb141e07dc50442c383661e7c159c6fd0abe36f41eb8ca700d50a5619e81c39e5a2902097c9f7009b06cc03981e30dba3cc41ef8bf7062e0dc417582611596384c0ff80cb03860a545d7804d076204bc2d58ad505b504be1b882eb0d2a394415989b5038e13dc541812f0f62041c3c28b7906b10ace62985a313f50a561ef8bf7024e160c37241c38dfa3a141618baf076227f40e384f7025e041c64281ef06b106ce34381370dba070c49689290366377c47742638c9a13e423c85450c7906ce0e1838f0d0e04dc36f81c312220c7c131891b00e60dc417582610d2a1a1c36e8137038624a4496892f0d7612f427c87190c2601544928447124e193420385bf1862202c4048805092e1edc3e4882907c610e434f81b30d023072131c687038604dc48d8687026e1b7c0e1891107620d5c083807306e20bac13141c383861a1c36f82b28387014c14a81c31bbe314214ac1c300e60a541b58c5718f22c440ff80fb0c46032c1b88695097a13e402a85a31b6e1e245aa813b020e39741fd84251d7d0dae0398a49052b0e9c62286e484c713e4309805507a9070e34383a51e3d01ce34a80730d761af409b86dd0dbe070c14a8263125a24444948f33070e04642838baf157e1ba45c1892512363944493841f0be213d424984070ea232bc5a585330c822b3a131c1c300e61b7c1318ef916d6252a131c295038601cc09b83df17ee0bfc13189f70e9203746c34295838601cc36f86dd026e0f044fb892d141e252c08c8b4f04a2243414a836a8783070c03983c116d63cca1e0c0730dbe0acc131c1c300e61b7413141c380e6398446383f300e61b7c45581371152231c45e81c3175e0f0473043f39bbe229a1e0c6bd07e629c41c688a507822c421f9c3df17ee1bf470983f31df60f021f9ce1301962b2c01784bd114a040c007811d170e02f416d85f30bde3b4427686e30ad613cc6f288be870f04dc49688ef1252371c799436b84c20f7c18b826313ee283c5b18119169e397412a8f4f00c301841ec426387be0c5c5fb83a304c603c41b5850715c50a5602983df17ee0c6465683a304c7238447381db8232141c72e86e915c60fcc395407380e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c09b8927124a070465588cc8347007455782a3017e01b402980610712068c79843899362078c36e8c551371068e37e870d0cbe1c3c1a681e309f2068a1a6c72707460d320d1c0550d2a1b7436f8389038e068c37285ff0741068e1d181a287430b741d9438998aa27f2101c1370dba11920dfc91b136204dc0f140bf80c20074036805305460e8453880bf0662080c0df82c38712246a0dfc4ff074a2c2c0658dc3074d02fe0df84ff1e7602fc1c688d8817f13fc79d80bf071a23a205fc05509fe3cec64b8371024e0bac1f187b10eda1e1405f84fb07de35ec20f8d70837f394405981bf13d2142c18b82c287430e845578202874b325c1b882eb07c61ed43fd83a509f60fbc708841f0b450e964ac89248407394405981bf04050e8637e812706320b0c27f84af070630ac1b681b383663ab21b6c4ff095e30ac18c86fd18f20cf46b88f370742109a161ce51016606fc50389ff13d2071c1b881e309f2142c20386bb0d7a2c446a280cb0e8a390a0dfc05506e2013417589e5110a26344f18a83038e13ec2498b8d0f6628e40df808d080a16f43be856f0ada2cac67542a3975e0072101c973125502ce4d8804d13750076036805300c202cc1d28a71120600741518b4313ea080c4d942a396860e3c28485571b7e03de36886f90df60b0a00ecb4313ea26cc1b6838f05462cc4309801d01fe2c4459280f712810db65a1836d071d0e9648183a513662d0c4fa851d0407248c175861300aa0dc44c8888913de071c24983ef171a370c51c808d003e0334101867d0d2d0e9637e831916862cc409383df071e0e94592894101ee27d20bac6610e6502ce036805300c202cc0ba8a70874f0e24492439f820a24820bac1751e8d0cc61c4892a82eb26cc19881751636158c54f8dc90e261bec3338d1282eb240c1cf82a306620dc402a8e51003a05d40ff83db074e28e20bac4bd07a9007602a8371192e0f6c51c83e308621eb43d887b5109a1db43c287fb0a2204fc6bd8271003a26444fa8941185a125c3a689ef11c205d42c843db85d627d21d9c3710b5a0f8a1cfc33106db2c6c2848efb0da22a92198c1270662144c1c789a70b1d0cc61c783db0b0502ce1b683b301660cc437e870d0e1e197c1cf88b886631bf4718870d0e1e197c2a8859681670db41d98461054626cc4fa89031cd202cc49183a700aa0bac1f183310f61118637e8dbe87670db437e83b3076b38c4386870f0cbe154468943b393661bf41b68dbf07be049c18c83a508a227bc4fa8e691206071c02a82eb1b8628e406581ff17a503de48180f713e50e9663c8b1117ee326c0f78f3686db0a040938585063231e45888ca319350bce55f84271ae101a625784ff0dfa0c7c53d85ab084e01a42ab85ea85271bf414981370dba2484494804d1e9a24aa036c053076601b4538429383c61a22097c3df025e04dc5d78104825f24840268a3b125501b6097806d076a0ec4557839d0dfa2444490831f009a24ac0e08b150d463baa097cf6700db01b409742819e66160a13fc10101da2082134c31703af2a3456e41b7809a284c130806106da06dc49686dd13ee0c5c5078e9f04a218740eb811d05e604b413f41d784c23a7c128861d023a0a4c096828080a7014c1d2846b03ae3e2479882691e46078c55789ec84d317cc30b826914d227b2134c5ab0c2e0c7c0f18137125e1ba45c0846104d117ce78f81e313da13fc03445f18cca17522f7c4af18562172034c4af18560c7c2138069152a298464680b90a421c046fb88b30db616bc1fc42a3854626ca2f5c4af166a25b46a545cb8c0e182447d41a18dbe0682228c3df06ce11422d1c56b14c1163e74285828b0b3be42c1c1e313c1142e0268f2503c5139e11a8752891b13fc4fc4037807a00dc21d448788f611f41e041d783ae2abc7c44447909a290c5f444318b0a04f21f9c8b31d010fbe175884f17162a0a1e0c58f1b7210ea1d3c1c713dd0b4e08080ed00290a8e27d89ee83af0f7c0eb813703c639020ebc1d7074e1b741d28ddf1421075e169806107820e9c35d86bd07de02cc4908867122e2474493892f123623bc492805509f2101c308853d038e3c0453987eb0fce1f94246874514661fdc72f82a318ea16fc0eb80cf0c910fbe50e86df0d7a1aec0308127074a282c487894d137e10c418b805509f2101c30882dd195235121eac33f066e0c6c5df43c1878201341f743c1936227b44f2890113d20f544f184931cd219341758c231b6d0b4e16983c107e60f6c0f143f38c4e1b8c4f043c185a60e9c36e838f0a061ba472589e7009a121a169c06107820b4c1edcc55175e3a12169c1e305a50f061e083d5009a281c108890a87ab2794108890087830e9c35d83ef009a26c44f689e5120219344eb8a3e874f078c50e438f93c201344fa43878cfa181c2f342b380660fe2030c2b300c23a721b2c4d70b961b6a161ccdb09ad0ace03082b307be0b0c37342e5955e248a161c5070a1e3ccc00042b380c20e7445442838b421b345a441d38cce3102030c32900c20f7c0e982c3050627ac4a580f90dbe000428583a5142e0acc7098c4285070b0c526832900c20b0c0e983df127e1b7c14142d3975e2782161c32900c222ec0ed88c6856703fc2b184d90db20ce20e9c317065201840e982b3174e27aa159c1d3065201841598b651c0e) (ReplayFast.packedGroup 6 0x43a295c60d0a3b030c4c045118a561e1a285c61d1b522e721afc37706be1be432144c387da0f9c0f08aea897f2934235cf6b0dcd116e72c8e5a88530d84214442799f2196c57843f7875a23a20a0c141017236421f0c45b0026002400883f907fa135a1cfc6d10df61be426e88d70012106a11ec67f047a17b207bc39f0aae03dc1f0439f8dd2185c3128427073e030c34a8b25155e2cc21cfc39f07ed109e21385ef12ed1196106826a88c3151c383884b01ae1fa426644518b42101c30889cf160904f602881c50279030e4bf8a3b0dce25bc230897d11ea25fc43989710dca18844bd8451000222bc4bb8aaf0a0625d44bc80c3126635641c684308187030c588445192fe1b94310897b08a225da230cc5512fd1146557897511ea24547168b6b115d10c602a84f7160a1e0c097c6111a722b6451881230e7e033c097441981b230a21f7c60b08310e9e68b856511a5030e4b7897f01862d0c4bd40c3842625d420385b907de25e4065897f0dca28ec2ff861b12fa16841c684310b86260c40487e901860e9a214cbb70f2a28cc3a08611042a16846318b050852170a218c53d0c4e188447a897b071a25bc32d8d9c880b228c6ac88f4873f00041cf43f7884e35c44bb43f3900e1c1a16cc2ed05b22aa2000c3f307de00044bb8efd0a0e0c5c57143f381ca03d440d831b07de000436e89771dfa25f41298b4a87df2ebc4bb43e38aa23cba064c65b0191013618b804d1935035606d80d512ea158c46943e18e1e1c3471885510cc2313a1edc44d08b219ba1e1c4ff1bed0ece37f8a9a874f1c4c38786fb18650e96523884d0ea62ea40d28cd1046a107c1d8856b1d750e8e5238a430cfa182411f8a56874303f4075881a873f000409b8914871f25544bb41718dfa1bec0b84153862e20ca092c12502a50e364bd821111e90e2e115822307f90e260c2819902e107ce0f781f306a906460c6819086db199435b436b8aa634fa1b3ccdb0be10d7e5f28c64869b278c198c4ff13dd0c562a98d0c85e70c6462b83d5174a3a62175c5550b2d04be29d8535098604ba171c7070d8228fa161c42709e1085e496890d11d60c5c10b42a39d4e27ea149c9b513f60a0610d8b7a840714ec75241e396da319c32f8a06809b013412c41d39c621c34318845b03a5075e25584c683a700441b541c7938a071a06ec0fb01b9071e4c88889155106fe1b384511295006e00d8942836f3a5448241a399da1bbc4ee412f87ee170a066c6630e1901a637f8068817f02341fb85c30c9216fa016c473005902d66ec85d6812b1be4787408d8a7234d2036c1d30e2501860f78c9a80a70c5c62b84ce809b0c5c64d808b0592326453e401d8c020f0a00cc01d00323a72010c0cd016a04e200ccf31003a008400c831903ad006601081a3025e00741ef89eb00321b7436f8095141e252c18c8251170e2b72010c01d00a60084026806114e20e3425e870511d623fc05f406186322a347ae8336809b0074504806100a600740d18a01038e023448689bd00aa1844036838b07460ec453888eb06320b8a010c01d011a068c029812f137a1c14030812713d61464026801914261aec35e86dd0dbe283c4a58317036e28243318bc11eaa2e4c226846f1eba1d5c09486fd1dca00820dbc317121a015450084fb038e18442038d450e8a1e2c5b480cb067e07fc16e8272811b01841b38371011a252c48681b713d5068e029812f003a227c030812706be284c02689eb062a155c27e83f309ae068c65380f70b5e336c49e857314ea20da0d1c01d025e014c1af8a13009a0c544f584fd154a23ac2ab84d71c9211c438886fd1b0d02361b8808d1219025636e86df141e252c12884bf012904be00e89f6817f03fc7c7408d86ce075c18b894a80db0b741088a38803b014c00e806d011a2ebc2d2408d9ece01b400e80531b8a169400e806d011a3cc2059c101102502365658a8d1b3d01b600e806d025e0a04036c01d00da023451d80b314e202fc61c81059d26315c56b8838817f0f7c02681e30a161b7418b8a0d0cea2e745e28e9e81672b5c70980b3177e0e8c46f40b3809a078c36e8ddf1419023600e8061024e144c5eb838e80db00745d78ddf0b1d01a631b8384803b014c0308127003a02fc03481a3120213fc0df8105040501a605f801d00da014c0308127011a13fc05981bf040601a42f78a71083e0b0c551833107de0e9a101c4ff05e506fe27f86e30aae37dc07b85ce8167007405f8053011a13fc03081271e7602cc58b41058d0617ba059cbaf095e01a41c18d710b56109a046c0bf003a014c030808d168606fc14983df01660e2402681e30e3227fa059c3df0a0602cc71489208167013410181e2811b02fc5a1806100a6007405f8baf06e201b4059810514e20a8c4f489e305d6184c24983ef038e023420f867d084a279a151c04d0a160e341f041b395aa1502082c05506e20c6408289e913c60bac3098dc3038e28b451c410587be01340f1850b0dba283456a8bf70b560b6a05fc01d07be02fc5d781b311de04dc5578104836702fc0308053003a2ebc4328127034624040d98a7109fe3cec1c688ca836712bc27f86fd06320db40d98382834701340f1890b0dba315448440bf803a2abc0d182a3017e014c030834d1e610e264908137073d0d360df86fd06e21c3c386865f069a)) (q (ReplayFast.packedGroup 6 0x3a38dce05001d07ae0f5800e8e333d3400742cb8596003a212c425001d1b8e4a9800e8d9b315400746cb9cba003a35fcc4d001d045608a800e8d771c8c00746ad8bbe2f72351cda9001d1a4672a800e8d1b3c9c007468b9cce003a0fdc1fb001d1126224800e8d13392c00746879702003a341c6bf001d19d657c800e8ce72acc00746659782003a32ece1b001d19666ef800e8c932afc007463d9666003a314c5df190d188e69d800e8c3f30dc007461d8bbe20f230dcb51001d095612a800e849f093c007424b8496003a129c253001d1866346800e8c2f1a2c00745b38b66003a128c251001d18562ef86288bfb185c00745f98c3a003a2fbc619001d17d630f800e84b3177c12c425f8bbe097a2f9c5fd001d17c62fb800e8bdf17e400745eb8bea003a2dec5df0d2116c62d8800e8b5716ac00745b79446003a2d6c615001d168e54e800e8b1f19f412e44c1880e13d429e8479098213122c2c89f175e222a1dec89f1116021c0228041175e2d1201fc00d0006002c01f83bc8b0717fc02280430c16184444b8db3112510c61088430807f227c3138043007e2b0a253c65d0d5911b623684a686bb015460b42c786ba0b1c1c88868858f21b400182c71d550d764368089010e01fc021800d000601040058beb063e0d741e583bd8032206a171c0bb0a210abe26183e905ee2baa007ca0f1ad2003c3118584801f003c31188c283f30f2c0fc41b190962024171400f8b06003c49481b10752239a0d8c58f14220abc29981b1141a003c49488970ac6279c27b80db0722258c042890905c2083418687830bdd01961de806507763074427458f801e0eac49442af855e258c00783911251161646181b1141a003c02542af801e24a440883ab142106c60078929055e258c0d8839311cd06c62c28a1105ae16b40d8870e8b0b003c49482af072a258a280c32d03ba23cc575861a865b0fa419683ec855f00644be8897055e1404575861b003225f415788970a022bac47983e88a030bf40ee83ec865b0bf457542af91ce003c1d4892883631c342aa832c82df12bc28084d8801f003c2c1414b863a2b1a0a0c655184903461e280d082731bd4555408f821606c409c400f811e003c5028b43141d023e506814b001e1614502816f13ce035c2d18947028227f40de808f03fe089c48482e106d226e412dcb6914be31aa047c00f140a2b5419f83370dae0c743fe80310bb217c40078a0515aa28340b7814113fa279c2c2814b0b46096c0478a0e82df2b545468a8702dd05062c0814083870cfc19b86d70385003e5078d69001e2834507814b0b46251c4e888950dca1b9c51d85ff09e624244dc8369042201544f98aaf13ce04bc3b587830f8a34c44cb826f18320b7c1578c1c865b197c662400f941e003c34a85b90659003e32885bd1422160450785b90296049c00785a30be6279c2c788e70b6e0cdc0ff89b91db63b722dbcad70da61b9c2db85128b1f315c2c745bd941e052c37785bd141a17ac51d89088bd7160410889f3155e279c4dc87730a7a03222dec5b90d2a0ebc4738c570b1e0cb22dbc70f0e1a38c42b385b70a42148c36d82c3063a36622d6c6fb0df233122d2c3191c262b2c1e78b4100d205620b7c5bd067d052e4618ad102de283c0a585b9065a225c00788c30b4a2b940ec84c30b5a239a2d2cad102de283c44b800f07da2cb417e81a70b4a116a0b7cad70ce61ff20a5c16f1409003e0a58a05001e230c0b7cad102dd003e507800f1ad1091e18c8b94801f052c2c2800f0b02049c0b98a0515aa0fa42d183e7015607a4045825f13ce2d0c506808f824e168c4a389b9011e24241b48bc28297003c4f383e9112e17ac0a588c307ce0be45ea8bb3141a075447389fd1a9e26e20a5c5eb07d2225c79082f10296089410f8ad10ff9052e19f80f501ca052c12387fc8bd705044848623118618f400789e70b46251c1b483e9112e0f9c17a88f30bd6239a31ec909001e279c5068e251371188e31186e7141d188e2d28a0e8c370bd41f3400f912e2a34007833f06721b6418d82b309b627cc27f8a0e801f2a34007810101fe1ff4473831b066e07c41bf85ac8be72a3456b87fd044a2a022f8c625141d161650288e70b0a315c543458f9d262b5c3fe416f950e2b542c7400f801e0fa20a0cd69141d003e2d1800f12c61b4c19c86d102820e6450886fb0be2239c0e781df0af605ba2f8c00f0b5917be63589b882df0b0c4f9400f8da60ce437f816f001e02ec1be817707cd17ae65589b882ef0aec14c416f8e021b4c19b8339005e1ff40f8837d02de05dc1f4416f82de06641f445cf87da0fa41e98bd48b7b04043fe45a3941e160c2de8317066e0ce401786e50dce168c2e78173020602e41ac82771921173e372831706720cdc44b88e71a922b7c0f98ad516a607743ea86288b7b0c5c19b8339005e2e9454688e70ffa07bc00c897d0eaa16b61cb89628b4b141c4f9420b900a082a2d1c317066e0ce4568802f02861ff456b8c908b1f0cfc07a87fc8b0b0cfc19b831b1a91160e00c897c8ae71b4c6f74553994e105c59c8008871f03cc0c2420b8c9a18342df40d584c2395c328860f01aa327c405878b041a082a06ac98115b60b841308e57115e08346f986c904c2395c457820d0666032c06a80db071e25d229dc31b043e2962087cc1d047e) (ReplayFast.packedGroup 6 0x28045018041124a22fc16285130dca17fc4da89e309e606dc299801b11c626544e48905066219ac19b8acb18f21b4c36c831d0562250c3868e31020619042b380170a4206e44fd85a31c4e35b416141b986d2015406b8407099a132c3f087eb0fce290c3a28a330776340c0dc466b917e0b144da8a010a261b944828331003606dc0178103017202f451e85a305861484772857b03560fa2198c055036e006c74889e3008224945008a0316220ce419f89430da607fc1b4870d1c6217444fd866f08a21b32162c331140106de00d88e31402280c40883970561048619b8339005e28f4118829b03de2abc267401b808224945008a0302e606dc62b837f03fe19ac38787130da61bec37c86e50ae6190419c8ba519ca174445f8d2d13c60b1423b89fb03de1b544a1801b1cc60f440b881208dab0b841b489b50d3737345bd466b8cd6250c501856313c615942aa8ce51402010449286f90e1a19844fd864102e606dc36a82e106fe07fc37389b516f6202c3c589ef0a0e22fc336c36918d519ae50185650aaa33945008041124a1be438686330ac605cc1bf8c571d2a1b9c58883170db634b425d84e30a161b2a151c2a30bdf07440e642c5858a27fa020c041140108ce37e8e7b079608cc1f482f10bdd15a61598eb088cb1a340aa43cf878a1a045f0869a837304fc09d81b917710ece2d983210db50d3604883808547115c1f383d10d19003e007805d07f50a86170846485270a9c150869e8083010450189e30526098c45f89b501b627ec20384f9054619642d08603056a14cc26687e71466086c2e142b590223aca149c2b5072229c437e8f4b1c621984672855505250ad638786fb0df233943348ec305270ea4471426396d627ba020c4bd069a1b9a006c4070c1a1934446899513921bbc3b9800d0b7e0a4c363884708f21f9429c8262801b1dcc377864d080e118400683ab1249003640487c911c61dcc203860d036e015460c843d083e125c3a3837f11c6315c0db8801148626544e4804116220ce44a1831906361b7c1b482b1001a005c6234041900a20a469685b303de17cc33b804085271dcc32687070a8e238c29c82b5080e22344ca89c90c1a2dfc2df8d410d8e1ee413187bd0fce1d7c149842308710dfe19f8337063634b2149c055036e0a4c492436b975e2492193cb671b72213a028c051178d0c561e58e7b05a70fa415e819b01560222090c5850301021e4b280870e9215a419283270029021e4bf8315010e116431a81f905a60e141be86d9079e001425e8a130e9a049c090836b1b8a27fa1b5c5810af62f644fa42d3862a021c16980051542116447483b306320ea449542d385a6105c33642d3942a0b4c495837f000a0dac2b486d91ca6173c50945698c6618d44fa83f7895e1b6a1b5c45907661b6444384db0ad214245094087862a25fc3a4836b05a624ac0438a1506ff03f41fb408786fa19ac04386d9110e235c2938d0c810f0dfc368808686d70b4c49580910ea223a407e806f1b4e0dac23a8d0c85a7001c002831905a60cf41dc866c8ea30eb450a474d942612fc46243158c6e0c543a4c8110ac2154468643158c6e1d243a6847506291d3607e86370cd6276c26e466b882e11c4335474991d20ebc50a45cf89fe27d2001c0030b9d0abe00182ae8a03000c280432d80060cb21c5c00307150ace00182b28987000c26142db80060b6a394c0031089045600181148d1b000c790465d80061a32042c003010918f60018bd48c73000c5e845ef80062cea2efc003176516a60018ade8b1b000c7574585800623ca2c1c0031b091306001863c85f7000c17d445780061f5222ac003126d0fe600183f88897000c22a44318006115a1fec00307f90ffe001844a87f7000c5a943f380062b92163c0030f9d07360018b2c831f000c59e409180062baa044c0030121021e46b8d0d0cd63014545407f839a046472c40458b5617f42ec40438ade063c2c6404185c21a7a01fcb7d023214147ac40358b5213b2006c0030dea0efc18783fd07fe0fec521884d131e2c7c5a48235020e17cc40984f10cee15ac394400b8a7a1834203864d09821b0c36383f2800700d444f800d0016000c0218585106a177c02087cb092618943ed803f058e0d04044808700fe011433e88131ae22b241dec65104b9010e006800300160ef2020c6e5113d00fe01a803f113e022402280430bea19742f786390d1d00d601a8003001a002c409889f008a010427f8a94806b0034001800b006a20ac1dec89f077a141c409403580fe02240438ac90006003400587d9113e0b1c01a85a30f961b8411f860b0862206406d82c7060e0154006800b0006006440d83690b0a20d42c182cf04e21e043c48a4316aa1a6c5cc8e428b070da41f683e7035e0ec45b4879b068910c6001800d00161f6444f80350f9601542d1860b058e08fc3708b43002a01fc04480871592006440d836906020b8413887810f12290c5aa83ed07ce06bc1d88b6913460d1201ac00d0016000c03f8089010e2b2416383690b0a20d444f8881006a1f6c3e58583002a10c436645838006002c0068585106a101c02a858309ee220401a8493087a1f14108812e8bbf00fc44d450b8bbe3242026c5df0099003e285800e8587177c16141a18342003a395c757001d1c9674f800e8e472e7400741318262))) (q (q (ReplayFast.packedGroup 6 0x13fc25789ad072a2474324847d08f6071c07c8a9902de136c2ff8533080237e469441c793b213fc0e3812313ba22dc24388fd0b361ba2243c9d909fe071c4d68055150a26b409189dd08fa11ec285843a838f26b44ec8395123a110c220843f00f601e403b8263116e1b740e384ff0d1223f402a858b135a19244ec8395123a098c45b84fb0886110421f807b00f201dc23f83170dd22e942ff88db037a121a2c5c6df127512062578d8c8247048c4e289d90783140c37341a38ab61c4a091c12303462714240847b13b228ec71b8aaf13aa26b44e683bd1381068e47e83c10346271423e89d90b1627545b588b7135a213c3e1884d024611fc668458b93b2048c4e289ad16861b9c55789cd09e6270436e86d48783048c30589ac8347276409186c10d7216dc4078a31138a1b0c37681230346247437a89570e1e384c55786e70a66032c4e084f3098d048e091858b123a11fc240847b13b20cdc63c8acb0dca1b34369893b12ae17fc4ea870d0dbe1bd43208d80824719c44d6847f08fa11ec0ff89d9003225c432c86e70dca1b3447e84f30bfe275435a81231382293445b80551aba0f0416781af07d9048e240847d08f6101c71184350c821c4c3e2853302451ad628189c48ce3110c03b807b087e110403c8d230b462762335c5570e1d16d604481cd0c321ad2223c6df088d0a0e3708282836319340d8410f88fa043a1aec60b06b9034636f80d086cf11341b3459b8eb617d20dcc6dd0371014627d8050871f07641c7423d8c1208f209ec4fb02790a063288280870f1b741c341398dbe04e22c0c55717dd14662c0851883d316040f445678b02159a28bc5810a2d144e2c08512894b160425244a38b02128a2bdc5810af515f62c0857c801b166c00645958b2a00322ccc599001916762ce800c83cf079c00641d583aa00322a6c54d0019152e2a5800c8b27164c00641e583ca003227ec4fd00191416282800c8943128400645778aee00322bac5750019127e24f800c8abb1574006455b8ab600322acc5590019157e2af800c8aaf155c006450f8a1e0032281c50300191426284800c83bf077c006458b872a276203fc07f1695142e23f84810eb10e561ca88fd0346168c4e68671116e26b4716866a872b19640d1c671072a27340d189d9026e0ca445b836f11fa28ec4ea89ad009600346e2875113810e560d189d9072a22dc1b78e3711f90e560d189d9072a23f41b0893b1c4e2d9428589c4872b16d44ec41a393b21d340d188fd072a16d44e643958b16120423e847b026e16841ca89d50c9a1804406439593b21d340d188fd026e34f4006862716ee2a644d68f050daa27020d1c01912e2162c4d6860b090211f409b81a310aa1de42f68235047e24ec3aa839512ad068e38281a28e9b1d3400688b70b1611fc240847d08f604dc3ab88fd135a13ec305805508761d663e1884d1d811d5e00689d9026e1d6c3ac847f090211ec09b84f70ead1d663ac89c08eb7120423e847b0bfe189c31289d5139a19342d0880c8eb329a44e247578a7a1bbc55e475189f21b523a4c7490019162e2c5874d93b21d265d789c48b1726b42c589d9001a13d4335c9c1155e27122c5c58b138219ac47e89d9026e26b4381c6d51c6e273236ac48108fa11ec2d08603080e37f22dac5b5138919c64ec8b6b138919ae4e289d908fa11ec09b89ad0c162dac45b80db00aa10ec3e187cd148e1e642db86c91ba9162e2c58649801a37144ec458b93ba04dc2c587f3109a19242c587f3148e14cc4ec847f090211ec09b8abd0d82379c2db458b8b162772324cced102219222c5c47f08f6162c29988110722255a324c6f512ad18d608b81ac8b6f11f424085e682e305c404480ab030106861df81a08a17141c7a1401b8d1a09345ad8ae6801f003c2db400d803624940068a0089972e1c1e8825884030804138804f0e75109e10f824b0bf22bea1bfc2bd04ad0d4e18b8ae70e2a1a341fd8353029d0cc62d0886102d9006e1d5801a836f16ac36d400d801a22fc00d8331036e37bc1d788e28663003445f801b01ea0ce418c82c587320ac2131cad101f2143419c833f0db20c6c15984da83731bbc304865505c219f465e400d801a27ec19885fd0372070c0dc89e306fe035c00d8547001a27ec00c897915aa0cc4377864909e62d0c2d585fd058a098c38281ff045606dc41a865505c20ce405e84611bc61b6c20087830cea26d431a80550c2631ac338826d06d2113411a89430eaa1c0a1bfc00d13f62b54471837f18ae35ca198c263084e0cc44ff4427801a2d0c4fd4331803600344fd8ad50662250c1b48a6d14e20c6419c83af1a590cc600689fb15aa098c1308b1118f2142c01780b9106900360dc89e3003225e4131800d00361bbc1988547084e238a242c36904c9109e00d83990e8e29c428089fe8663109c00d400d803606e44f182c50b7200344da42c58d9a27fa131c90504c627ec3128b95158a121401181b684c724140dc85b913c6006c4da8a3b001a27fa0dcc263063206e4158426380360ebc5d288e283730e6400d41b786360c7441a401b803600644bc401b9402098c00d40418422316a00dca010dce006c47188bf058a278c06b84f3036e14cc02089251402280c4da86e50bfe06e431285f513f6168420384cd0fce28cc5bf85c3058719040ff8dda8373) (ReplayFast.packedGroup 6 0x2d543e489df13c201941e04433820a0cbc4f542c788d627aa0a6c0ab0762041448082f313da27ac4f489e50dae0c14369831d062e0c6c373870d1c6224fc41c866f002e18c40a688bb065e38fc71e85f2829b183c1708211131a0da421989b118d61e043c1878914862b643e489df13c219c41a283c100a208d420f85f281571e344ad89e513d20414480860f05c200644ba82f313da27ac32883e707d2022c0d780ab058e0c0415e86f5029a1b5c36983170dce1c3c3868e31127e14cc2c9866f077e11646f685670be6076420f89b1064e22ea0a6c9eb003225d41f3810501160fa416380ab06020af40d7878d12b627944f489010c1e0b841088337067228f4065802f046207d43738b0f09e6053449f88bb020611fc3b181df0be61dbc20f89b10ebe213a3c6c01912ea0bcc4f683191e961bf43c6879f9c621f443374105803225d4179810512b61e340bb4793963a2a3c63d4105820a264a336c3b10ef50bce179839912b50bce33682f31d2d19b64f489eb003225d437289b10bfe2b2c18c8339005e07fc480823103de1d5449f866d09260f044f0466d85c205041d7883111be1e2c656866d11751e364f687878dfa1dfe7a585a50e1d05de18c83e707d218f441d81990dfe0df456b81768ef70f9c1f481d50c791dce05581e88ee319bc22c85668ec70da455c813e8eaf0cac3434733833627aa376c1d503ce022221dc43b1a31033621d80cc8a1708fc02a835d07de307c10782d105be142a2dac08309490cae36684bf0656066c2da893f077e256c28083a911bd16d60cd85b511be140423d45b583360f7c1c985b512b50cae1958a3b12010cae45d819b07be26c45a189e5042a0cac49f85b508f70e444ad432b86de11ec438419b8dda256c37289b10c4e240449086cd0dba066c1f383ed0762067425f88bb04b224fc605873313c207fc1e083d503d109661e883fb18f22c44373858503ce00bc12c832b0a251cce11f830f06d20d74558834483371bb44ad86e50c42279431389010bfe248436682cf039a08440cd8457127e12fc23f88ba83370b3c1f981d1033622ec53e847f127d1bb637289b10c4e240431089210d9a2b2c18c8501065a0ce40ff802f01961bb40e68a3d03a2040a376c1af07ce130c73d8091117624fc0f383691c86297c1ae4687803225d22dac975062b1d5418a8b00894f077c22b42a983ce07542da42a3862e1b6a14dc617094d05be05088f9030505660cf8ca707ae0042034c3190dfa01a4092c1591595039e0b780e7024908b6397852e833f10ec71b843b00320aa414d82a30df61be436886d3045a08ac111868711ea162419c86e70b462d0c713819e8d0f0a6c116843b00320aa40ff82a30da61b3c39986ed018600044b7869505c2184c457805509f21d5c2fe84250baa107c598840108721f343c58c6b04da356411a86870dd11d5e21d8019053608b4376896f000222bc061861305c21bf415881ff08fe24cc31489768ddb0a6c1168223045610ec15482a30df61be437686d10da60ce42d18b430dce1c4c713819f002234343e582e10eae159c28781028eaf19f42af817b1bae0fa46ee8824833f0ffc0d18ad10172144c278857b0356022c0cf83e48e670a6c116822304561bf421d82b105520a8c37d86f90e6620e47618ad10b462d0c45d81c713d224fc131c36914d908b6151822d04c624821b5c50f0dcd08b621d82a905361bec37c822d0eae23bc76188cd0dca246c2ff86210bfa24ac170836b0ec3110c454436b8cfa248c637836a8eb723143accb6b13e91d5e21d86fd1d651d4645a874d96d626ca100c019130101de03b820085b301dc16c412f80ee04ba2a4c0770a9102fe03b80be8e9301dc51441cb80ee072a33cc0770cf11cee03b89668e7301dc639470380ee39d236ac0771be9178603b85e08d7301dc66c46b580ee365233fc077187d065e03b81968ce301dc68d464980ee3412321c0771551187603b8b9a8ba301dc3dc45b780ee1f5a2cdc0770e71165e03b8c2c8b1701dc3e9452f80ee1cea296c077188d142e03b8bb8890f3a6c4f5425983de0962098c13104a22e1c598443b890e10ea04fc09f14e1136e0f383fa890f0a6c11186fd14e21b4c19c839705d111fe18783bf047e0da4624447b95620d72154c6f90df60a6c2e8866900220aa465086e51eb90aa633482a885370a6c23d447d9c6e24b223dc6fb0df21b3c5cb8ca1156e165a221cb6b124511061b58922854b124c33e8e1d054a1a92154c6fb0df21bf41c882a8887f290c11a898f12b9022e045899a85471bec37c86d30d9e336c15185db05360cdc650443b853624b2151c43b0ac20a8c2e8871288771be437d82a30ba21b4c14d85970e26190c19c839589a61b9a151c6f90df6336c36785d50dca391a14dc6fd146d098e37d86f90dfa1ccc4ad86691d860e4c46f422d802608b20e3cb110c3a0a6a091c2a308ad01ee296852f0db501e633f82d50d4901de4ec8dd300ee1b942ff89ad038e270409189dd08fa11ec13188fd0e9214f469487f70f8e271421d8b6b00aa22da03bc7490d7a1b944d68395123a048c4ee81c71382110c220843f00f601e403b847f08f614f427a8d29152e1fd42038a311a462ef42fe80cb0dc22c4449d4263838e27043818658838f27144d689d9072a247432481c709f6098c45b41c793b2)) (q (ReplayFast.packedGroup 6 0x5960798563071e1a4c4438ba712590576117856304421c4c54f81fd0df203fc33784710786248a050c08702ba0c9415e4013833e29bc2b18ca707ae03fc23f80130142336c2e9816514b20c6c3944325833e29bc1eb8563125a391c07f847f09622ce46ab8dab14b10bee27d88c6857b0af417d8e69092624b402e88c714120b8410883218ca2308c63542fb8ac609e613c892c857b08bc509427984f20bea117c563162a03fc0fe4087810e07f20accf1313ed004e2b18553194e2ce426e815900260ff205bc56308e211dc46b84df071e02da0fec56304421c4c1cf8a9e810f158c15a808682db158c54f87130df21bec009866708ee1b4c367822110221964117816d173e022c0fe82bd02e105b61f683e71c2e1612043c0eb01fa20840ae8087072205b20d5c6fd033e25820b6c563141229c40cf83d7194e16bc1928013096234846de81ab07ee15f2043ca370436032c1b986fd0e4e29bc19280870c82124c30683210f2a28cc0b685b306470fdc4fb432184360ccc5da86c90b82201441486a705c205be002894a81ab05bc48a832113020e84079832312f61c1406180d511ea04d465243238ac60882190c56306422a7c4e58d168643158c26e86d1153d05be2b1803381fe00cc4438ba4806703fc19083d5006605bc53784710ba6106a0b7c0330ac61b4437e8d17033e1bec0b78473147a0e22190cba501fe0c74584833e82bb00440ae8a9e85f703fc26e88870966163452c4189892e1a9a0aec5631a2e067c3898667028e14244c040118ac605cc0ef866b0b021b4437c86fb02ba004c00883e100121424410415d8ac61c4c23488d708ee16640758511030102de257851680431d242db80b70eee0dd4010818902b90b4e36785b10e1a0b1e718866e855f175c15742c3879a0e0213dc4af09fa136213cc0ff0a760cfc62b82b284eb0e2c19e41478cd61c4c36886f91db2135a05fc6c7095a051c05f426986263d6a126c1df07d908a638f8721078e15c2110c19f0e1d06de0cf81b683ab0fa40ea83e6842f0b4c1f341d583aa0732104c72309ce0d520ccc235079209420aac6090f51054e0d4857a829309640f9412d9dba1f9c5198ecf05862dfa090c19f0eca31e208ec317024104664088f4b022b11d43b8410d8abe204202ec90d151a2b5c096827f067d0016002890d04020554126805d0dda0ca40a4811504f1027e32d8b7f137901764fb80050652243408c805d118e027c53886f5042e04340de826902a627ac1d8853f118e27ac27b811d096e1b7455d856b0a3213aa04fc005062e243410083cb02a62b72002c90d029208040aa824d04ea285c1108639013e0c7c37e838107ca07e40cc8b2f041200141144275925a09ec1e5827484f71f8c496427987ca0f2c5384275875a0f942c288ea8453119c4fb415582aa0804244892c844324b41e58a3683c313f44fb4155893631e20a4c9bd0232017448682010c7a0f4c0aa892d02920d6c08f89f682930be431e827902921b5c36c85dd06a2284c71389f709da13c42bb84930a3218ec59b8a0882930f4c0a44155921a080431e83d3062e052660989f68233080448682c714e20e4408ac397042d04463cb87950fd228cc6bf40bb921a284c2fc825101760c5c73182fb093902ee486892d003226041638a3680bb2434001820080370c5c392400f803225da001c01b001e000c13d805d02921ba2007c01b001e04642838ae708c9003e00789b2803726f4007c00f02323c74573805d15de29c43468155029e141c7a78f0d199e24b2007c9f700360444001800f04520884409400f8176006c2878111000607fc0078f6f13e2367c20385a10c06248c2e188090fd22dd42d488e081771b9c4fb401b80360176001827500ba0fec1ad401b95ce1a340a78b0114e22bbc7a288e1000600bc40980bb0726248a001c0030bae006a01fc0310b05003e1288115001e1c6c13e805b00ba1774260400f822a003c02e827b0d461302007c251001e2d2c32e400f8d0a078404086d906460c840078119029e00bc6a9844b007d003e19083230dae1a140f08083022a003c128868b0ce20d3c347814f005e10c2342c3fb0ce31a4408c865d8cba17d44fb45ed89660ff22c0c6fd0b021c3a2ebc2f10d1911fe0808552886720447a58c0503c5102e685870c86a716ac2eb42f3922201c603888ce858f09443aa42c1863a364a11bcd830d0a0d1408482370e590aee2fe85ab0be1063e09b8bcc829b302c0f440e5849e2bfa05dc0e502220d4a055c68701560b1c05d88bb15a233fc41c40bb829a27a405589eb0b460bcc4808609058224fc11f82e1058e1ab41b4843312b60c64565833903fe08ac13588390f0202f405c80bb1486291c33e85ed0816107c1d889e107ce0fa41be84f10576063a219c2c1127e0bcc4808369029a27a405589eb0b4608fc17089b107de1e04521826485e727ac71b80aa858f2b5405542c193d611ac05582c10dca38dc2fe8c7916222b542e6822b009a12dc08142c196222b545df414d8d0e0ca439940ab815627aa082c55b0e1502ae3ab89e513d227ac00c897505e627b408289010f1a256c055814d066e0ce451e80cb005e08c40f781f50dce13cc16388bb020610cc4d8847f127e1aec36583fb09ca138c0ee85f30d7e0b041f6447f85c208441b48c6b0f021e0c3c48a4315b2) (q (ReplayFast.packedGroup 6 0x1e743e2898f07763064763810e81b3015458f8c270f3a1e8406c80cf025e1d7c1028697183104562208923155e248422188a900a224ac372862711de0454493891b019208440ac892e822b01445a1892a81ab067c38c405188821d8448d84930032245408a88cd00a204d447780d5125e19642ef860707621e4c320870d1d86341a06ac0510dea0b94490853d0caa1c1c42182e5124214f402886f51236049c09a88ef0016249c32a8707108218944138e1d0b560354488813104a21a0a09ac0510dea0b94490804b123613ec2498695122e219c02a8613026a14f40058927027a107c21286dd0cfa2af40ba843d0806102409d87f5104e355470e8c5902bd04ee29e849309f61b7433e8abd0ada15bc518884317fe1c1c32282d90e9208e409d41758a7a1bd43e187c50f8e213442187f719d234ac3838d5502bd04f629e84fb109e0c9c3e287c7036a210c3fb88291a561c1c6bb86450a9e15b416c8dd6826b0454466892f026a249c3b3819f044238c4175413592360b94712892080a3045446682e51242246c538813511de01444978f4b102215546508e25124d014653882e51242012c09e8911123604d4477861309f6124c48b88670a7a002c4938175027608fc2fe861f0f421fe43f380511aaa10642cb417594e204d417088ee82bf1914033413d80320c5448a413b8a7a1bbc309805509f609c43c187890f0a210c3fd88291a561c1c2a78dd6826b006448a8115010a233208ac2e51242012c48d849317862e14477847d124d01462208a711236006448a805111de38dc0428a3b124e23346a7892a80a3110448d84f9122e219c09a876b00a20844097405190ce245c48d8441026a1db43fb876f0ebe1d043b588430ed2291c02a826109f212f41a08927022a04ec24a80510c26182c49586e3083e10dc20086750cca190449786ef013714f4383405184c20d04028841f0dc62b0411f8a5707de1c7404d413b924e219c48b891b088204d43b58a310ed2213453884f9027a04ec20484191c1214cc408892e8277219c48b8a710882246c09a8769109a249c09e876f0ebe1dac518876d00aa13e436f815f078a0f1c09d859b095a3a1c3e08bbd047e108c4978b4d0dfa102a0afc6df068e0d0c35c823706260c4411d81971912331c397877502bd04f636f80d9019e04ec1a3834315821b1411a85e1057615bc715413b8dbe0f1c32485e11c5d04d602a84f90dbe04f409d8d3101b2033c2f08343026a0d2208ac91b09f2245c43385fd0c4224ac1d18769027a04520b6c4070dde193423c87070d8e082c42340bf8c2213e42038a3115b234e405f84c482cb19345f8415d80aa11420accecf10121fa476e81c11199020604081d10352116a0a2c6411e9504d66c18648822b08fc370834915820c441e283c70c921cec71c40f78f7e14ba03bc67d0c1208fc370865505c206e434f83c5078e20944188a430f163a1c03b40c98dde13d429e8211019103ce0f283e881ab012c0d0407d91d6039c06a80f311da03dc1308ad700f903de47288df00162362079c8eb11ca098456b865900fa02ac07987130e1a1b4c2c3867d066e156c0ff88d90ca2388a079c0e70c821964472869501e61c3c369867d066e07fc71188d881e7098456b807d0229035647588e511b20354073c3c111c1035632c8ae1119903162d08407081a19e205dc5fb11bd01f6546807d15021fb205bc56d185d028629a84c4813b0ae40ca40878176252a03aca170d12243a013cf090949004e1738b28800f001c4de80270026158c15a4027802605740098563125a2e941ea8d5701fe3b2a009c0071361004633e84210f821efc0088b1d0d3e0274248859b078e1b52008c6470cae0fac617858a800f001c03a8901002625d44f58027065627a417080ab1242083404388310f1631ac0084087865627a44f2865101560b84309892107220ac44088bf10abd01d64ba80ab010a11ec4904027833e08841eb870d0aaa05d2009c013120227ac055892106de0042009c9eb12ea16a40558e7d002311ac45d4007810e001c0088013004e07f455780f300ea16a44a08363117901d60fe80f3153e1b9437d86f90ac61c4c19480750cce31041b7858880eb07f407580fd153e1be42b182210e2619bc30a816d07fd009e013815900b70ca406288c6804f09840138005065200ce73288c6804f158c789838f03b203cc001817f13161c540a7805b00ea11cc05b84dd0da229ba009c56302ba09e4008815d0ac6009c0098b3909ba221c26f86d1095e2e94537851719420592013c0ff01e60314454401382ba004c5d2892c802700440ae86d314de02dc49680130f560f52003c563000e00cc48a4007810e158c28e8007004e05146f04027865222bc72b8a1913020f0c5d5804b0742142426f40078652158c013800701d612cc26c80a1115e26040258508814303ac2b184b3028a1362013ce57149a2602003c329000e206c0138a1913022abc5d54027804e1904328897b1de62602013c981026e1c1428680f7026a11245e5897b129e12a410d86f506120cc2003c401082e25ec29580a11002291c00380271e2625da013c137065228640cc867d04a1001e01380fd0652158c00380d5115e26044aa8e6e81ab158c0a280e71b62055c1f98354800f001c2b440a18a5619445a3408781aa021c0ae80a1064a) (ReplayFast.packedGroup 6 0xe6476f41c7861206ae17584c305fa0242006ca4d16d600344f8404780a21c1415881ab0efe071a006c695061208ec5b586cd001a0b7c11b8051120626cc10a83610e2e10a422881070196011a11bcb6b12061a5411d8b6b136608445b586cd1d9e20243f482370da615cc19c88e101962dca11bc2111d9e20243f4870f0e1a38c4299865f16de344c0658d7d1c262384040c39714e1003634a82370a1e079437583ed03ca0734355808100190c2634a823685ff251449c80c912990bae1f485ef09850b7e34a801901862dac091894083a72b2c7098a3d1b2d011e06f8047160e23820d9ca3b00090086010890a82e339cc39e8801059e213467983e682bb315c6b041439a9e25ba062c39b14e102fe20880c4811b101c02a84f90f061e245188ad9017e34e45aa808d1a0635042a280cf0e9104be1b4815c821f32dc373410b877e111a029c47108ea135a00bca13142a008411b814311d2014c00b88c503b232b420740d9933e0fb200bc0211216284c11b814311d2014c4a483690366281c1088c5713421b942ff80d90a82005419c8251002e1b4c387853313761d0c3ce87830213013c29640d9897a284c37282370dce050c47480531292008448581b3140e08446d18c5706360cdc0f781f501b21b4425d84e103a6120a06cc31b066e07d4010890b06d213dc503889913420e0c4b282df1376015409780d90212042c087405398ae0ae418b8b1105fe1b9c63c854103e607bc0fa83fb07a20f4c1ac805303ba138c1f686db01461c240b84143942600840b9830905d6252408e8b110dce00840a18c8b065e1b2a175ca130612281c3ad802105d6242a184c173097a284c11b8021121609c42d18221033e23140e480d709ee06f4291830912ca1b942e689bb129201541b4853709090c260cf870d044216e418c85a508650b964f48a1505ae0b940d983af11d106ce0d98c5707720cfa175c369195626ea172ca070042242c06489ba85bf008430a42d785de284a107ca3115b2131c3638c9e809f013c68a4191847e01541ae850b07de307c1078ac105be0b4439781910a5d033e0678bde80430214509401f81b61b0c37884c908c6007c0104085846e021415e88c4810b021471b8a06810b0bbc1758a150b72021449582e505ae23a432c89bb1dba1f9c5198bf316fd0bae042892b05ca0b5c474865905d60bbe1e089f485d704b44dd40858752021447442e595da08ea042c085146d0b5e62b8ad71d26005215ec75914250ae6761870d0df21bec68642b590161fac06f873e855f34243a94273803225dc124c2af098509163788d2e83b702ac49041c784e625820a6c06d1c62076c0e3814d0ece3c420edc06d0e1e15440ed41c780da1c3a0a6c06100da38c43868f110cbe18c431988c70dce053437281c709a62abc30a833f166217cc12b837f05920f9a0edc8c7029b22d403086e5029a2314036870d0e1e04c445d81db1ba20914330883f114d076e45a80610dca053403681310392076c327811883b7018445588ad077e04c446286e50bfe01b4386864109261e4c2d183da829b01b4386870f02620c2c35483e707da06742d2814c83931c3c7188566838f2b5c546824903920cfa036c06d114a1bf41cb88ac80db31041ef800700da0b5c462406d833e230403088ab0dfa22b41df81310ca2231c03688a71c4a22d2036c6590c02317c3c94061918e018436688c5116a0b942d188c1114e01b408fc1db117501b6712813080c30b9446380610dce047c37e8c41115a199c76188a500da0e4c454406d9882199c7618b1100da134c0e3411f80c2231c45a82e516860af44608131117a2abc45d82b910121fa45d888a5023a2dd4454406185ca229c46286091c4e018446088c70dca22d40cf86e705ca229c09882b504421d9c718870d1176144c6e88f110c82172445285230a420b846dd84f10db622bc08f834f07ce1dcc1f44061918e1b9417282ee809b018402642e5918e28ec46281310dce38dc32c88c10cfa22d424988bd09fe0ef445d42d985c236ba15ec1ff181e31e445442bb8ca23092098c131118d01b6036870e85732d0c4608ecf11690ad6110876707c50aa65058625121d08f6304867d09261244523884d016e08f438f86c10de2179c13cc5d11b4108f6304867d09261264248856f0d6a169c03383eb047909ce5058927063210ca138cad115aa0ee4645833e84df199421d89af01a909467098a7084770cac4f44239803225ea11bc0190185062e0c58a0884170ddc50b42058df22f920fec2a90d6e16642ba81cc83830e6453841b598d2284a0d4cf190cea19cc66d41a18456355a0cccad515a23d3c0cbcf5d067d06561748e1280cb0da40938341032a1b9437386cd019617fc4fa89b3166201540cb86cf0da61be437e8337056207fc0cc8ef909e60da43c087830f12290c5188ad916aa1f240328cb50a1227820ccc26f04e608d416785f319760f9a0cbc9b309e6032c2dc870f0a66134c0558513080e164c26683ed0fd60b3c3c58c8104e506564d9805516621b344fa85b906d20ce470986d70da638c4386866f05c2265c3188781087e17ca0bacaaf13f1057e1388c211bad0566108861105c2124c190413d936214f44df413b897a089c31281c2826b00044574131878222f208ac92d00a3014449581150d99043e20386df0c22))))) (q (q (q (ReplayFast.packedGroup 6 0x243c40886fd1e91055e10e8901159607fc56a89070232003401086ef02e21b940fd800b021905161d7890e8233003401086410caa19444878907033e1c32086c3c1120503de00c88f481eb1b1c2dd84c880232dac008825e813b00343ac401196d626cc13284bf00220274712836a813b2dac32c890280db0e4453883a9021a01f2008c36b04ca12fc25e85b9002201b437a8a71013a014437886f3028a03d410a8b6b04e6240a07ac67d0c021b747398e2310022014523882917520edc58e849104f102760068cad023101b625e8019024e027402881350ca22b440b881ff00da117419f86d3063603d422581c8813b02742298850813b02745b58888813b194433e86dd0e3e15bc3908eb90c02168436e8801100a291c4148ba9013a387458e8421093203da008c2651dbe12fc00881d282a32edc065815714ce0542008c01106d501d614e856f0d31004632880750dde026c424877d108e2014420884d0016293c0938019026a16e44c2887b13661ba42ff801103f60d2c17081411a8e340c16c89df07321264248868114e2019c78e8cad17c60bfc03e83c70c9219fc396815b0a3d00464d9887b130a213452386dd0b420e945d481a5013a004449c40758ca227e428389bf092638942c7807484cb1b9c28389f10dce0994568850715aa33fc40941e3801a0ae46d181e284cb0144373850704ca27c4283819f07521c3c718876700fa1554689426580a21b9c2838f1a84bf00344fa41c5875201f20d3c98b070a0df40d38d88812f071404b813e800f0e741d4800700f909662ac807c849b0b8c2cc423785c219545af41df83be01f20c8cb231ebe022c1f2407d80fa23aa094c4fd025104be09781d482cb0c6c641415d8b361fc208ec84315b235d432d8e3481cf16ac0cf8c7916220a8c05e838a81770b2412f407d801a01f408e86e50c2a02ec47686e709e61b940ae88df001a23a4073811d0cfa01f4465860911aa217c46c88e105c2375c28388251062229452187450f16033c467812100a2012c65840cf80aa0da40678190823b168c472811d11be236403e88cb001a23a471280e6823b168c472807d1196003447488d90bf604745268051114a0dbc0ac411d949a229419485fb11b2168c472807d11960034474801902b2234c1b4811d05e502ee05d88e50b46039c00688e90caa01f446582e10dde2a442b588e111b2389c2f28a6111bd02ee03e88cb0756084400688e905c2236411b88a500aa02ec6db899711a60da41798315058902ee03e88cb001a23a430782e10f061e1456c88290082059405d42378dce0034474836b00163dca117cc2104d501f671b800d00fa23a2107c6531e95074e1d580508337183447d4193801a0d7a0a4c5b50d6104b62ce8599039a15dc28a411f893e0db2023c3bf14e1003608f86950032030c023800c823f00340a4812d0a861a5400c80c3023e0cac0aecaaf11c104b6006815d0cb61b343778707108e201467c86950032030c096811f8d9a00340ae81490dde223c08f415d801a1a5400c80c316860e641588501075e23920a4c00d0d2a0064061839903aa0ac4097c09103ce0cb208fc00d0d2a006406183af11b2011e28081c0801b011c0068101878226ca04ac5930e1d003637380470a06003408f406d83fe086c19b8050801b025434a80190186011c284823b00da0034080812f00c22322097c2610b7238b40cd8050820301b434a80190186011c284823b0a06003409886cd042204bc4a040958d2a006406180470a1208ec04a86950032030c023806d0202003409886cd1c5a0bcc108812e820309842dc800d026238b402884a70239025602385031206011c34a80190186140c17c824d11c101b65a186e7008e140c4f8404780da2d0c0238a3b120d011e036810102922d0c34a801901860254472800d118208ec3668261136e0ea40288047033625141b484850f362e4204acda303c61c347618094829301b45a18a0a82032abc4fc806d0d2a0404389826703c5040603686950ac215440f18b431b5a3c3a036c06d02021a5400c80c3025b0cac557811f9476240a080c06d083a28ec34a806d0202047c02886cd097a16e40068cdf0292178c09688fa82931b4c37c86fb0e120ce419b8589147a00bc7618102823f1b3434a80190186086c51d88fb1d9e0e4440482b10fd2140476e88ca820301b4006819280db1a5400c80c3001a0404464806d17621b344528211116a047c76788090fd205345ba805082031a5400c80c30202083c557823b09ee074c46c850114e20e4434a8019018623642808a710d9a21ec11d8261001a01440f682f318f22c4422b814902b907b610886f50c0a168411f836904ca0efc187879d0f420a0c69c877907ea0a340f641d384c216e40068173075201440e98080841f04044d941c78c82083a0cdc173001a0472080c4fb038e04040cd89f9046e08bc4704237801a144c373419b80a2084434a801901861b3402a8261155e066c0978ecf05e6202c3a286950032030c366800d08ae06bc12c805f042e29f2080c6950032030c0e386cd00a205cc0808aaf0dca066c096881682031a5400c80c3038e1b3402882610b7227e4096832b076a1b4c37c86fb06720cdc373810109a614c411841c78d2a00640618e2d06562abc7168175000e0ea4470400d968628ec00681c714e2) (ReplayFast.packedGroup 6 0x4741d785c70a6603fc51a410787320ebc07f8250818712bc0298480803714240a340018002084c343400f82a613b2000c00f0d9e041c4bd8001122a2b6c37285c90e19003e087801b0002245400780111cad003e4b780c30002006c47a8915001a055c106813518d6003a09ac001122a04d4499896f09ea050c083897b033e1e0c5188391129e0c7c36d84a9001e362c2998220826b04d400d88f5047e000448a8361018625bc30482a10f0a20a4152414393060004769413b89f201546a18b68818f1b6c0638380826b041c2d1897a820f003c00d88f500023ad448a401b8022006c45740458ca2086c0888bb4803725bc71b897b0186043c32c800b1306124c33e825d170a190438683a70e25003e00888ae8003000409a80c3001a041c065800f062e31e4022897b00362b5c2d981f303de23d4731860f12de13e402a8041080e20243e487e9087226ac20f84a90be60a8c1668ed707b1006e0178231103602e400d4045820e003c63c802f062e000409d400f820e0004022802f066a003c4bd813b844604ec40d80bd075e06dc4c1400f820e01140ff800104f61a2456b813b0286140c0074143826a050c06140458002196409a81bf0186003447a8157008a25ec1c681e884f7030c09a81bf11ea00340ab81e8808b041c00084bd0bfa0d4c02284711d89041e19f8135162206fc061800d03fe041c47a8157156a0ce418d881b045625ec0f4c65103d104ee07d80e9103501365888c79062e0132083c339063a2c22000c96f000225ec08386e6800304ec0004107818619445bf88051052387465b4001801a0004374829d0c29000647a8cb7020e030c4b78001097a3894289827b12f50a7647a810712ee09ee3148c78820f25bc09a800d02ae030c33e86071c4e24cc0df823f07de25dc3c08785148e21341d1882904f6041c6eb86c10a06334c27741e98d3625ba0b9c17303d105f60b98566820705cc081407d82fa01f20c0c18100f9060e0c1807c82ff05fc03e429b8abe01f2148c55d00f9073e0e7807c80df01bc03e417982f201f2077c0ef00f903f607e807c81f703ec03e417b82f601f20eec1dd00f907660ec807c851b158c03e40e381c601f2075c0eb00f903a6074807c81e303c403e42858aca01f20b3c16700f905860b0807c82c7058c03e40cf89f2033a046c369011901de1b48076847b1b7411e42298dbe08a20a3c221028d085610a82b482d300340b440dd8dee0372105c00d04150a0e30782ba84fb183c16c40a18956028213dc6e114c509d636c827482ab1b740aa427986d20d72139c973004109be006837681cb17e4072426b89f2106212fc6f904bd06ce19481b284cf003478c40cd801a0332132c00d1c8906fe0df8264847708ec34340a5814a11b2042c00d01090996202898084bf198431f42578d4a1a7c2498655137d08764de800d1375085e44e800d113107f6463800d118907ee4d2800d1341078e18b8b0f042e0d5a0eac27b13ed0736320865b0e1a285a0c7c44f06cd00e601c803b031e21aa05dc28504fa02ec2fa41c5802228220dacdbd00f906160c2807c804f009c0c54169822a0c6450b88111e96301472240dd8c960a42013cde7004d026602a88c6804f06d47b880270bfe2c0c50b83af00fa2c0c50b8169022a07042d58319052a03747ae874f01d2058c78c8675016a02647a841699606271a0a5c413159504a62dc81e30389046e22b84db03a901ee181807c804f062c01381fb0b4606d2013c18b00f604541d5802680f7062c2ff800d1ee208741a985ab00321a5428e826104463d7413f807b0252152c13d81fd166212842f58619011205a40a5811b059504a633a83530b56003466d81a90c2e1abc2f581cd06fe2cc42bb812880f7062c0068f710bfe08741a9822304fe19d420b85ed1aae3d742d5826104ae097c36d807b059614940a58b3109ca136212fc27f1621095e0068353044609fc33a841519b606a430b8b1102930dfc0a48256843b062c0068f1909623dc42d58027043a062c7b885ab004e17fc369825f0bb2093c25c8f5c84bf062c01384171aae093e1d58114843b1b6c38081c083173944006818a83f7098430585cb1375009e01385ff03f6184c37289bc83f71b9450940278bfe00347b88a1703461994331826f082a185c013829a81db155403e40b381da02ca0fac0df13d5068e0d181f18df6153438740f582221e5c3ca87e9146603d42e241c98c321aba0d9c00d00b60dbc0d941a3840a003472281a300d506ce0d98e648323100c3a4417185e20f920abc2dd05c225fa08cc61902310516006820082331b5c12785f90be10436486800d004103fe07f807c81ef243407b821d1202043456a890706360ce4065833703de07d40ff814514e21bd408c800d0042218c47b81710dce1b9427985ff03f6316c203880110122014481884d0f921fa441483c1040613246638e2309261af4340867b0c3633041738642821b055c48781c9021a07c4372410d801a008400888a702ae243c0e4810d03fe051453886f5043a240408c8907147a08c40b8802f00560ce437286d303f61c3c6a78c5b0a6601f440481910ff606bc5b341f1833e1d920e4c337067e0c743ec80fb00fa05140404157838205167098acb005e055c3ec823118ae083c0a2807c82af2b2c70983190022087463e81f102ae)) (q (ReplayFast.packedGroup 6 0xca400b8aed03b5020e00a802101061c1405d82e481070ca40e7801703b607cc07f8b8e8043020c1d78020813b1d54709825304fd0086041800d002a008405d89ea804302740108082813b005400c851d01061bbc042865b001a043402e89eb0136211c402809d084e0ba455a81ba813b003402e89eb013e0212041c00d019207f410b81fb0032147400a8085039e064c043809d09ee03ac0de808304c218140f480fd0392071207ec085010e181419480eb01ae1b740068369047e07b453881690dfa0ec40e681bf179e1e743b582d1068a04fc047873a8107073c00c851d01d60034086800505f20fb41f38787033a0f74041817281d709bc00681f50df23c5a064c0c905790086042800d00410326064801903661472064c00d002a006428e8a21004901f61f383ed03ba0fea029c5d10c91005608a83a9022a0eac00a4021819226f200ac02104c2073c02981c500fa0274006823b149a07cc3728aaf051a1b4437c87130cde185446b86bb01fa03ac00a409d9426064c4f5407d80fa12f408a800d013a069a03ec07d039d014e10581cf03260a3450981f30e261b442e78052842708ec4f5420b8682006428e81cf0042098408a807d001a035437e8f4b1022064431b80a9034f09cc0fe40a996d6069c054407d80fa284a010c1150042053e1d581ce8043008403ec0d50dfa07d2015c8c7137a0da473f402583b203c419c8e13067e0c6c11880250056053c0c2807d0a4e2d5a0e7ca17001a285205ec1cf0179081607480fb086100ce08a816f0066121c5da41f58e1a09bc076826483e70a3438741e98b423b7420387e714663b3c15385be83cf1cdc39c40ef81de10ba0e2c94b001a25220dbc29b030a09340c041af875204520cdc70d1c6218c43374191858e3d2a029c0531b1d05f6125827e82f30da434d413580320002071c0cb030900060008980814f02140c5819b004102160538927010a0eac5054085847204d4504800d07b6071446080e30cb2021405389271332224406a83a9000e204411982850a660a6c4a28f0f06c618b437289b70cfa034c2ff82a481a713dc06d8137104a209c4268a31061a02dc06984cd04d6081c0c840e3814e038c754831501a9038e504800d140e241c053892713e22dac46080d5000e2fe41d482e11022036c299829b09ee0c343c18c6b136d02a600681d909860fa415f83010152053c07780e302f2387c218417b85361c4a09acdad02f63c3c0538927026a3d2c1c9896082f71bec3864161951a08c4159802f110e0ce2053c0a71411055e1a68161011102f60ee80888173079c52e40a783d2029c50580bd017202ee07f839904a102e64f280a7141602e4483800d17e6281c37780bb013502f605383af141502ee424877d046e26da05cc0a7141602e40ab8acb0732258205cc0a714160c7419c83af01d1029e0068a07036e25ec0f4817b038a06bc16782e107ce0fb4483819d02e62b5c05380bb02ae0c74546833902fa02f405c86fb0dca1b9c2bd8eef09e2144a05dcc79017506be0d78ad703e62a340ab8a810fb507ce0d78659038a23040bd81e9001a281c05586e50cfa17fc63789b682fb0034387870d1c620f6c0be41af838a05ec0f4800d03e60f6c0fa80df0da606ba0facaaf13e107ce38687130da60ce41ca80de835f1c3c718817c82f707a40db897b001a281c0bd86d3062e0c7418d86e50e1a251475f87db0c820cfc74581ff004a00ac48382e1035e23045b581d9029e262c03e41af8bfe003450383691cfe26da0bdc1b712f600345038339066e03c40748ebf02ae07bc48382e1035e03b4142817902f63c3c1f483ed0df2387c04582bf0e1a25843208de707621bd41ee8ded0dce326c1ac84e3076506be0068a07036e25ec19b833901d2055c48382e101fe02ac07888c103fe032c382881119ae06bc0e781dd011207cc4a283d103c507ce0068a0706d2096c4db41e9878227c204ac01b00221dec1f480df0da6025437341c9862e037a00dc00d0aae006a0e3c473030506de1ef823882af089410f87da82a7284c504860d1379030e27e80c2828f058c0bf414389aa3b12091c00d0d2a26240fe411983be0fb2088c00d121a00341b883691302046c4a540f58382285a072c2f50391037e19b8339147a00bc08140d594e20e4408a40878326055c0a380df010e0392056c45902ce01641a6838503ba0a6466a817e810f113400680d503461a54504890d010e0be407a8153094a02b41f640f585f2068c00689eb09ea101c1d480f5036e121a07ac21b0c8203d45da83910285039606f81570df6003408a890d000a1c3c38682f902320fb45ed83e7033a03942d283dc81bf051c0ab86fb01aa00340c580df03b6048c08880d7118e06ce0d5808082471c14076820a8223068c0ed853f034600345048211039a367206fc00d0346037c088812313d613d45048e2d042a06cc463412381be044400681f4822303b438940df8222032c00689eb090e037c0ec80ed02fe059c51b41118c82068c0068a0913d6101c27a8e2d0222048c46341bf8e1e1c3429981c6836f07641f6411985f22c4470983ed06720f9c08c819d07b9055e102815683671e64091cbb70246252a0abc00d00d6199c09a8f4b0101054e2fc8b5c828f1a5410e41438d2a29c40d581b303f904d61428712821f265c108878315b2) (ReplayFast.packedGroup 6 0xc5c10483b1034a196200ec085002a194400186ef0136212c3fd88470fca2104426898510f6006c07b80330dbe01d434484f30086293c45a8d5517fe0e645388acb1c2607fc06582ad177a080c0eb841119d6339c00e86c70c5d0076145828f0459000e019801b0032000400183c113f2013c06780948007006c01980f700062abc56b8a8d01662072001c01b01ee00cc00c80010156008400e8ad70dca24e463c80030dce089413b809f0a25008600a801b01ee00cc2498659010a0054328858e803b006c07b8033003200044df89851362196400e8a710f0e05da00dc115075600cc010805d003605d4019405d802a00cc0108115010a017448789bf092618ec246868880bb0264010c11500be008405380330782006400080150d2a0e4453886fd1e96064431b81f91281008608a802100fe26fa010c05f022a00cc00c8001002a0214010805d092618ec32c890105022ba45ba405d91f624e41198a36804300cc00c8001002a017c08a805d010a194401084930c76196448088f10502201441486a7059e01f202fc11500be0274053c0330143270c373409d8752013a040c0110261013e00c8001002a1a540ef829b02f6204438786f9009e19ba02fc11507520054019811500ba021401084930c7601fc02f80d480ff021400a84930c7600cc02e821b0ca226a44f684070502388c27a807e80bf006400080330682045400a86950dfa3d2c40886590322240431b80a9114e012c01c4021802a00cc02e88fb0042196202ec695010a180432c80a6806700640008015010a00cc02f805d0e8e0e645388081022a028404e894a8143005404286510d2a054c02f805d04220b841cc8a71010204540198319174e02844de88c700aa0da40f0810e81430064000802b12960f2c0f140818756017a02ec05f00660eac02e811480bf00cc50b805f0aae1c4c06189f680bf005405082e1006626f434a8153010a194424986a710621d1405c81150102252c18b8c7916222e9c07f827f118e0bec0f78055037a017a040c019000202e408a8085002a1a540a980a1042219441708261006600ac07c80251c26020205cc033142e12f400340a18066285c25e805d0075013e234804e813312f401dc007022900ce4de80150d2a054c44e89a500320004042865113d600cc377800b0756045401d82610e8e0b8402083990c562004404880514e20ebc42687c9108e20a40ef8d2b0e0e050413e8cc30a6614e424584970cee33ac2c585d1030e1efc04c80a112961d541e5862304aa0f94174808901460612050c6df0c922f8a04cc0850ad616544fb842309e6141404c8c18807700cc1d78033075607dc08a403393d6006400080150d2a285c01d803304c218ac05081150172252c63c8b1103c628f401780bf0c46208205cc01505c202144de8e250422098400c80010ca21a541a080b902f2231a05cc0bb0f0e03ca050c9eb0066285c04289bd002a389403640338032000448680a1006607dc05c877b01220202019c0190002001448689eb137a0054042811504360a044058799006502864f589bd002a0214050832903ee353c3a540a193d626f427a8015092600ec04284070d2a054c4d28651022a086c1408e2300ff202440286810cf61f243f487fb105210d40508013084630743de856f0e6a174201dc085137a27ac20380150d2a054c4d280190002194433e85a116fe20044048805148e1fa441483870ea6387411a89f7007609841708a4b0d42252c247842b0eaa29c406e807f16220c5c0658b4b1356133406f84ab0a9101fe4de808513d600543288b7f10161e2c17085a11002291c1c3869502a62014414867d0d4210b44cb8a4b129609844fb8753046a387400c8001022a06bc02d81df0a0a01fa01dc0190002285c04280150ca226f44f58b7f100a20a470e890d007607dc3bd80cf8f0e020201dc015010a27ac32889bd16fe001448680190002202c3cc8115043600ce019824901a900760428015077e0abc01d801c817f005434a819b059a1be434740bb83ca0364079401d810a005430085a1061e1bd436f865118f60abc00e885110aa09043ae8779017d023604280150c0219f440088250119025e5388251159603a474c408d852639da03ac6df10921df442388051082213452380150dde0214328867d0b42180473b8cd104861a7c34e80b700e9013e23b81b6808b0534464403981b613dc042821b002a19441a08bb5008a1e443cb879507e2290c4268b550fd228cc3be8039009d01ce10d86510f2e1e543f4874114661df466382a11a0609f430e82b706f1013e66385c1012e0f3c30e86c10e0500860428115043604dc00a86510c7619f42d08e7310061264248880105aa291c4268ba900e60edc05b84210f7a1f042e8859b0de215bc6684015802a008416b401581760ebc00a800d009e27ac010825901fe0752027c0bb075e021400a8021017603ac0a2821d024e048c0678407042e07ec32d811b01fa04440e280f70422062c02a85c7011a265c60f880b1012013c16887450f9230642118c1d0f7a38cc09d40cf842e07ec32d860316fe0ebc400880b023603f452187450f16071406780f681fb0be408c40eb828a0034463800d01761c140d580f48193044c41040bb8042073c0d182d6813f2e1c3e5408381e203fc45d402181060ebc01080151426))) (q (q (ReplayFast.packedGroup 6 0x284c05681c0817708dc32a8a92815b0c640008097011e020401c807d010a0ba402c81630dfe02e4035802b08de071a04cca1704c2010c06780c503ed010e1278a1680470cfc01f882c8043026c0218ad7009e008418e802307f20232039c701096a04ac0e881170af205ac0d64035815a059c161402f89da030401a401b8c2639fa000c09d0036028c04b8099005e0004191402f93ee028c04b84af07ee02ec6ab827f005e01cc59c805e8133026400dc01b142d038e1068dce80370eac00d407b82ce060200dc09d142e006c08a83af00f500060d0800081bf052c00040dd84be000206cc1290001033e1238000819b039c00040c3841e000205fc11f000102ee0b280008033006415440b984ce000205ac199000102ce1388000815f048400040a99e2a0002053c275000102963b380008147067c000409f819a000204ec5a30001026e2fb8000812f16ac00040958cea0002049c1c30001023e2d68000811b07ac000408b816a0002042c72b0001020614a800080ff0d94000407d9eba0002024c0490001015e02b800080eb294c000407382660002032cad50001017e72380008047008c000405d9c6e0002027cac5000101366538000808b2db40004043972a0002020c661000100fe11580008073088c00040338cd20002017c417000100ae2ea8000804f176c00040258c4a0002010c2270001006e00081150036231c0a580f4803b000456881968037285c00d8115075e03fc00e825903a900764a58127003a195407a82e101fe009c18c833d03fe00aa00ec0ff04c2284c07a80010b5a16ac0c78319067a3d7402c81a900d6099c30b81488037000409385ab022a24342fb8b37044e355c19d817d1b8100662dc8000802b344465980d1011e190a009c2ed0311003e6d8803f1bed002e5fe8003801e13a2000c085002a1a5400c80010066000c130801b0016004c08a83c10dce17ec27980ab075e077c08c83e901160afc18080a3015e00740b683990a6629c40c0859902ce15fa00ec03300160402009c3ab0035002e00d80190002002c00983af00e2006c00a808500060e6453883af00260064000874704c20c5c19c8c7901f61d5412982308027093c00d400b80360eac08a8107010a000c00a801b0756045413080190002004c005804311760ebc0124013803200040428003002a183c00d83ab022a1bbc38282e104220984328887b130a26c409e8399013606c408e8a711082211c3f4882710a2384c402801304ae032c6ba834b1a061a0436387031a9a187439688b50a3e056c012401b802a0214001860f05c2084413080330036008400e81150782004437381310a1202ac01780550082202c3c5826d046a00e44a683171936133c51e8d5e807300cc00e81150036000c13086e70a1200441e08021009e037c18b8940805f00cc00d800304c2007408a86e70a12004401089bf12720724027401d8066006c2fd80330036000c00e802f17f60202010c0330036005400182e1010a084432880210782004437381310a120da4055869b1365008600c80010066006c00a800305c202141088695022a0d8401c80110a1204c401083a918d6077c12c87830b3a289405280e3176d0086010803980320004019801b00060054042801d005e2fec4f6813100820794287880b0f320542017c01b0139007600d809d137d006e00a80850006183c17082110066006400086510036007401780110072124c14188251062209c414884d0f162b643e389df008a23244a68055109e09b411a8b0f0eaa0ec41fd8a7101261e4c6608ce9183901160428003002a124c14188310f1600cc00c80010022183c170821104c21a545578b31008a0b4c0a6805504da08d42f980bf03c62502022c04d128100e6019802f0022007400d801500060b84042821104c2194449c873d0dce2abc63c8b110d76134c0b0402f8066007400c80010036005400182e1010a084413086510d2a02ac39e8e25137e24e43738c7916220b4c0f1802f017e08c412986cb0be61394598401d802a000c0198085022a007425e80110072001c464804b02b100e60198a65003b00540018085022a007400a800305c2021408a88030036183c10880330032000434a89bf130a26c449c86e709e600e445a804b01b601cc19980d5060a1bf47a583cb0f3d00e63a680328037000c01980190002006c08a801100720114021c015010a0da40ac40398066006400080390022006c08a801500060b8404282110ca226fc45a873d155e019201cc019000200cc00d8115002a000c0428695015638944df887b130a1b9c2798039008a010c53886fd1e960c643c3879e80870da436f8015010a183c17086510dea0c3c1df8731197a19ec021828300261244033813910b221443d28d390a59010e1b48015010a183c10888251062209c521878b1a72042201cc015000602147128a4e8037005404280030c1e0b8410880330ca20d8400d84bd002200e473f8007119100e600d8021897a001c4df401b80060054042801b003b389400389ec8037000c1b08015010a183c01989b100721d42001c0330032000400a801b01ee000c377801d0cb20234426866d03490076001801b020e021400a8003003a002c00d80f707320ebc04b401d802a000c3778705003603dc01980850ca226c409e809b1082291c426801d1272) (ReplayFast.packedGroup 6 0x1400880df1296011c0dc4005800600141d78070800b0004003800b0c1219f4002800f002a07fc32a82e10d3e20c43c5827902610056003800b0002000c0dc83bf0511003e000898510f601dc45a400d802202d2005c0050e0a002c509812f01e9002e00682ee800b0ebc0008003000a001c19482f301e20ce419f803f167e0efc00a81b9001a02ca002c3af00020014003860b0dde1b74001800b0cfa195411b85e5104a291c03883b702aa00f405d80270a66231c45e88bb01062552005c00100061c14713800b001a0b9401489f4801701940ca80f4800f0ebc001801300ca012419f80ff01f6081404987d907fe112c012806a800b24e41d78003000a22d40788ad100ca0cfc01f87ca800b000400288fb10f6261403b821c800b000c0278ad70026358a001c00300220012001c00500a2000c003806d01420012003c1d30009000e000800500a2001c33e800b0c0e0eac00188c900ba018445388ab05c2083411f8361045e375a001c0070016000c002805107520004025800500a2181c1d58019114226a44fc800f01aa007c010890f0f021e14414802a803f3af405e83cb063e0f94609863c80330004025800500a2028c386870f014a38c432080ed1c3a20c43c5805d01c61622007c00109f6181c1d5867d026e22844d489ed129a00bc06d8307144a28c41998cc7054a0a7c0ff820d054e08641038825106200643a28075003e18bc13481e701a5002e002805107560ea44df80a30e1e029471880ed0d65001e002805101b2053a001c001000a014471384bd0062000c1d5800713f1000e53084af09fe29a4001800b0a52003c03f4031800a01441d48001000a389c0148051075627e405181f2805312bc27f800b1c1e1362002c005049e007600e8a168043243c49780e3137d001601d8043022a00c44fb800500423c7406a4021800226f427a84930c0e19f44a5802907520082017c0010c0e1f143fa882710a200da014c00105c23b8c11f88830d4900860008127137a124c303867d113a0f7c01085330052215c42a87fb0efa16446bb86a500f215bc17381ca8053000434a8021050a128c78b8533121a07644de89f70c0e269444e80a300360114538882f00521fec2de8d7701ba15ac14b80ef005e0bdc058806f01921c52017c1d90122055c044837b0c690086000890d03b226f44fb867d01461c44320805f1c3a12d4412884d003629c40b38073130e18f42b5899d07c90016018803b137a13d408a8043014612f4463848700960ea401780050042038c10687111de21e0a017c001137a00ec08a8031118e010c02583a90c0e19f44d2889d005e14cc78b862d01a60a92017c0011296010c4de803b022a00c446384bd00960ea428c89f70146389c388864100be387425a8825021629c401780348063045402183a9006100de00086dd0cfa02dc2498e1d006e1a9403c86570c8e0b9c36a864300ce0634708404580021b7433e80b70926387435280790cae191c17380530da900ee01d80428063028c387870d01da0112015c0010cfa00aa016c001099637fa010c05f00420352015c23d05c21a92013c0770001006e7418001813a0002009c31d01d20ce2000c0130002033450b800100260ebc63c8b1101d201f2000c043000206bc02640018402004c0218001004e0352000c00113d6231c27b811500260014130805b090e010c0438a1305c2083405189bd01c6006c3c1864115e60c32013c0a30002025c18f8f1d0796031a010c31f079606d2009c0270026007605181f100be1c32009c0430026037c07a401581e20072009c0f5118e00844868a170dde00044f582011296269444e8027002a26f427c802d0a8e035c015865500261c1c59081d68057009c00080971426023c05c808b0056039424f80bf08de1bb4096402d8042243446389bd002a0804021894b06d2285c377802703be00b45098acb05c219540ff807d18d600c452a8782805b0c640008097011e02e40408057005900561008043118e00844868a17129600044f589a5113a009c28d8063137a01a450986550027184c27c80d70a8e0da437786df0e0e11846f1884108061dac413885101a2004c00a40698632000404b808f0102016403e40638e02116418c81670249008601080428067028c0198104809b028c14d870e80472b44032845f0045010601f833e806303a40a3402d8002025c015808b056600b414881630301004e37784450c8a19ec122801304520f1c0ae4029879a05c2013c0990146252c00089eb012e08040438a13005202d401088c7121a13dc1b482e1137a1464249861300aa2f0c0188a7113ee0b0403e80270c82017c35384b502162092013c0a30e22009c1428401028610f4053810b0f8500c6100803100be059c034403190fa0a144fb83190146025c16080850706029c2688026805303544a58115013200c41d48201010e284c124890d05c204541b0820d03b23d2c019805f01da00a2018c9bd0002045404c8201010e284c4a589eb113a231c1d48031121a08343d34031813600c478b8041012900c605180010e22017c02c803502ce02a422a808d006200b40c1402981460134388806b0c82059c03d817f00c600a40658455176a0e143ca82870f1e0aaa04ac001012e0254237808a8133010c04c8a1713ee0ebc48686ef000227ac29e89bd0176)) (q (ReplayFast.packedGroup 3 0x8fc007813106d20b8400883ef0f02290c2428a7106320054051804d006619ac0f880c3067202940048102802b028450b4011937e00cc0f880a50d65003e0008609047e19f436e8003001e004417080651bae2094523884d0bd2006c2cf82db14e100460008609047e23241b4805505c2057a007c001000626fc45a80a3014a38c413180650d6629c402c844b007e2b2a005c005000603dc005805d0039002e00180f7019e29c4003801b10aa1df40008007000603dc00586070549002e02e89bc800f001400380030046027c0594007800200140018e27039e027c4fa8a130782005c0148212800b000400180070016) (q (ReplayFast.packedGroup 2 0x2aa003c0070005002e000831503810026000800318f227dc000834102de09840018039007e00b403e400780ca004c41680e1008100060008005801a000a000c001000e19f400280030012252c03889391156253430380a300ba1c3c0528e3111e237a464a82e1015631bc0f840098002001c00280030016) (ReplayFast.packedGroup 0 0x26a001400180010012002c37280af119227e40038aaf188a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  intro h22 h30 h43 h58 h60 h63 h64 h92 h100 h122 h123 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 Z865 22),(R Z4150 u60 60),(R u22 Z865 22),(R u22 Z865 22)⟩,Z1712,Z2648⟩,⟨⟨(R u71 Z320 71),Z3919,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1974 7) 37),(R u63 Z2815 63)⟩,⟨⟨Z486,Z3990,Z486,Z486⟩,(R Z1231 u86 86),Z2253,(R u121 Z3150 121)⟩,⟨⟨(R Z702 u94 94),(R Z4076 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1496 u94 94),Z2435,Z3508⟩⟩,⟨⟨⟨Z61,Z3823,Z61,Z61⟩,Z894,(R Z1787 u43 43),Z2684⟩,⟨⟨(R u71 Z362 71),Z3935,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 (R u22 Z1087 22) 30),Z2057,Z2882⟩,⟨⟨Z540,Z4025,Z540,Z540⟩,(R u121 Z1276 121),(R u101 Z2304 101),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4095,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1513 30),(R u57 Z2490 57),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u37 Z1879 37),Z2753⟩,⟨⟨(R u65 Z427 65),Z3954,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1165 71),Z2126,(R u57 Z2923 57)⟩,⟨⟨Z573,(R Z4042 u43 43),Z573,Z573⟩,Z1341,Z2344,Z3335⟩,⟨⟨Z774,Z4114,Z774,Z774⟩,(R u63 Z1568 63),(R Z2563 u58 58),Z3651⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3898,(R Z190 u100 100),(R Z190 u100 100)⟩,Z970,(R u37 Z1907 37),Z2784⟩,⟨⟨Z461,(R Z3972 u43 43),Z461,Z461⟩,(R u22 Z1195 22),Z2198,(R u57 Z3014 57)⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,Z1396,Z2372,Z3417⟩,⟨⟨Z801,(R Z4132 u43 43),Z801,Z801⟩,(R u30 Z1609 30),Z2606,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z871 22),(R Z4155 u60 60),(R u22 Z871 22),(R u22 Z871 22)⟩,Z1727,Z2654⟩,⟨⟨(R u71 Z328 71),(R Z3923 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1024 22),(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨Z496,Z3994,Z496,Z496⟩,(R u57 Z1242 57),Z2261,Z3192⟩,⟨⟨(R u7 Z707 7),Z4082,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 Z1501 30),Z2450,Z3514⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1822,(R Z2696 u100 100)⟩,⟨⟨(R u71 Z366 71),Z3942,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u22 Z1095 22),Z2064,Z2898⟩,⟨⟨Z547,Z4029,Z547,Z547⟩,Z1288,(R u101 Z2316 101),(R u63 Z3237 63)⟩,⟨⟨(R u71 Z749 71),Z4099,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 (R u22 Z1517 22) 30),(R u57 Z2503 57),Z3610⟩⟩,⟨⟨⟨Z155,Z3877,Z155,Z155⟩,Z945,(R u101 Z1889 101),Z2758⟩,⟨⟨Z436,Z3958,Z436,Z436⟩,(R u71 Z1172 71),(R Z2141 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z581,Z4046,Z581,Z581⟩,Z1365,Z2353,Z3352⟩,⟨⟨Z778,Z4118,Z778,Z778⟩,Z1574,Z2568,Z3656⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3904,(R u22 Z264 22),(R u22 Z264 22)⟩,Z991,(R u101 Z1933 101),Z2796⟩,⟨⟨Z472,Z3976,Z472,Z472⟩,Z1199,(R Z2217 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z638,Z4063,Z638,Z638⟩,Z1402,Z2379,Z3432⟩,⟨⟨Z806,Z4136,Z806,Z806⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2616,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z877 22),Z4160,(R u22 Z877 22),(R u22 Z877 22)⟩,Z1732,Z2663⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3927,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u22 Z1032 22),Z2025,(R Z2857 u127 127)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,(R u57 Z1250 57),(R Z2270 u100 100),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z722 7),(R Z4087 u43 43),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 (R u22 Z1505 22) 30),(R Z2461 u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z913 u86 86),Z1831,(R u101 Z2729 101)⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,(R u7 Z1137 7),(R u121 Z2096 121),Z2908⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,(R u30 Z1305 30),Z2325,Z3322⟩,⟨⟨Z759,(R Z4105 u100 100),Z759,Z759⟩,Z1553,(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,Z952,(R u101 Z1895 101),(R u22 Z2766 22)⟩,⟨⟨Z447,Z3964,Z447,Z447⟩,(R u22 Z1183 22),Z2152,(R u121 Z2940 121)⟩,⟨⟨(R Z595 u92 92),Z4051,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1381,Z2361,Z3385⟩,⟨⟨Z790,Z4122,Z790,Z790⟩,Z1584,Z2580,Z3663⟩⟩,⟨⟨⟨Z288,Z3908,Z288,Z288⟩,Z995,(R u101 Z1937 101),(R Z2803 u86 86)⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,Z1213,(R Z2222 u123 123),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z651 u69 69),Z4068,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1411,(R Z2404 u43 43),Z3437⟩,⟨⟨(R u65 Z843 65),(R Z4141 u43 43),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2630,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z881 22),(R Z1760 u100 100),Z2677⟩,⟨⟨(R u7 Z341 7),Z3931,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1072 u69 69) u86 86),Z2031,Z2869⟩,⟨⟨Z529,Z4021,Z529,Z529⟩,(R u121 Z1268 121),(R Z2275 u100 100),(R u63 Z3229 63)⟩,⟨⟨(R u71 Z733 71),Z4091,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 (R u22 Z1509 22) 30),(R Z2485 u128 128),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z921,Z1842,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z415 65),Z3950,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨Z569,(R Z4038 u100 100),Z569,Z569⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2335,Z3328⟩,⟨⟨Z769,(R Z4109 u100 100),Z769,Z769⟩,(R u63 Z1563 63),Z2541,Z3620⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,Z966,(R u101 Z1901 101),Z2770⟩,⟨⟨Z455,(R Z3968 u100 100),Z455,Z455⟩,Z1189,(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R (R Z1391 u92 92) u123 123),Z2368,Z3395⟩,⟨⟨Z796,(R Z4126 u60 60),Z796,Z796⟩,(R Z1603 u127 127),(R Z2591 u122 122),Z3674⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3914,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1003,Z1958,Z2807⟩,⟨⟨Z482,Z3986,Z482,Z482⟩,Z1226,Z2238,(R u121 Z3136 121)⟩,⟨⟨Z685,Z4072,Z685,Z685⟩,Z1489,Z2421,Z3463⟩,⟨⟨(R u65 Z854 65),(R Z4145 u43 43),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z866,Z4151,Z866,Z866⟩,Z1723,Z2650⟩,⟨⟨(R u71 Z321 71),Z3920,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u92 92),(R u101 (R u71 Z1988 71) 101),(R u63 Z2817 63)⟩,⟨⟨Z488,(R Z3991 u43 43),Z488,Z488⟩,(R Z1232 u86 86),Z2255,(R Z3155 u127 127)⟩,⟨⟨(R Z703 u94 94),Z4077,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1497 u94 94),Z2437,Z3509⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,(R Z1791 u43 43),Z2686⟩,⟨⟨(R u71 Z363 71),Z3936,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 (R u22 Z1090 22) 30),(R Z2058 u100 100),(R Z2883 u64 64)⟩,⟨⟨Z541,(R Z4026 u43 43),Z541,Z541⟩,(R u121 Z1277 121),(R u101 Z2307 101),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4096,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 (R u22 Z1514 22) 30),(R u57 Z2493 57),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u37 Z1880 37),Z2754⟩,⟨⟨(R u65 Z428 65),Z3955,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1167 71),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z576,Z4043,Z576,Z576⟩,Z1362,Z2345,Z3337⟩,⟨⟨Z775,Z4115,Z775,Z775⟩,(R u63 Z1569 63),(R Z2565 u58 58),Z3652⟩⟩,⟨⟨⟨Z247,Z3899,Z247,Z247⟩,Z976,(R u37 Z1910 37),Z2790⟩,⟨⟨Z467,Z3973,Z467,Z467⟩,(R u22 Z1196 22),Z2200,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,Z1397,Z2374,Z3424⟩,⟨⟨Z802,Z4133,Z802,Z802⟩,(R Z1631 u64 64),Z2613,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z4156,Z873,Z873⟩,Z1728,Z2657⟩,⟨⟨(R u71 Z330 71),(R Z3924 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1027 22),Z2011,Z2833⟩,⟨⟨Z499,Z3995,Z499,Z499⟩,(R u57 Z1244 57),Z2262,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4084,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u22 Z1502 22) 30),(R Z2456 u64 64),Z3515⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,Z1823,(R Z2699 u100 100)⟩,⟨⟨(R u71 Z368 71),Z3943,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u22 Z1099 22),(R u57 Z2070 57),Z2904⟩,⟨⟨Z548,Z4030,Z548,Z548⟩,(R u30 Z1293 30),(R u101 Z2317 101),Z3318⟩,⟨⟨(R u71 Z751 71),Z4100,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 (R u22 Z1518 22) 30),(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z156,Z3878,Z156,Z156⟩,Z947,(R u101 Z1890 101),(R u22 Z2760 22)⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,(R u71 Z1174 71),(R Z2142 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z583,(R Z4047 u60 60),Z583,Z583⟩,Z1366,Z2356,Z3380⟩,⟨⟨Z779,Z4119,Z779,Z779⟩,Z1580,Z2570,Z3658⟩⟩,⟨⟨⟨(R u22 Z266 22),Z3905,(R u22 Z266 22),(R u22 Z266 22)⟩,Z992,(R u101 Z1934 101),Z2800⟩,⟨⟨Z473,(R Z3977 u60 60),Z473,Z473⟩,Z1200,(R Z2219 u123 123),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z641,Z4065,Z641,Z641⟩,Z1405,Z2382,Z3433⟩,⟨⟨Z808,(R Z4137 u60 60),Z808,Z808⟩,(R (R Z1657 u92 92) u128 128),Z2618,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,(R Z4162 u60 60),Z878,Z878⟩,Z1735,Z2666⟩,⟨⟨Z334,Z3928,Z334,Z334⟩,Z1060,Z2028,(R Z2858 u127 127)⟩,⟨⟨Z523,Z4018,Z523,Z523⟩,(R u57 Z1251 57),(R Z2271 u100 100),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4088 u43 43),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1506 30),Z2474,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z916 u86 86),Z1837,(R u101 Z2732 101)⟩,⟨⟨Z387,Z3947,Z387,Z387⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R Z2909 u128 128)⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,(R Z1312 u58 58),Z2329,Z3323⟩,⟨⟨Z764,(R (R Z4106 u43 43) u100 100),Z764,Z764⟩,(R u63 Z1557 63),(R u121 Z2529 121),Z3617⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,Z958,(R u101 Z1896 101),Z2767⟩,⟨⟨Z450,Z3965,Z450,Z450⟩,(R u22 Z1184 22),Z2156,(R u121 Z2941 121)⟩,⟨⟨(R Z596 u92 92),Z4052,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1388 u92 92),Z2362,Z3386⟩,⟨⟨Z791,Z4123,Z791,Z791⟩,Z1585,Z2586,Z3665⟩⟩,⟨⟨⟨Z291,Z3909,Z291,Z291⟩,Z996,(R u101 Z1938 101),(R Z2804 u86 86)⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,Z1215,Z2223,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z652,Z4069,Z652,Z652⟩,Z1447,Z2409,Z3439⟩,⟨⟨(R u65 Z845 65),(R Z4142 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2636,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z882 22),(R Z1761 u100 100),Z2678⟩,⟨⟨(R u7 Z342 7),Z3932,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1073 u69 69) u86 86),Z2033,Z2875⟩,⟨⟨Z531,(R Z4022 u100 100),Z531,Z531⟩,(R u121 Z1270 121),Z2276,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z736 71),Z4092,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1510 30),(R Z2486 u128 128),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,Z1843,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z418 65),Z3951,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),Z2112,(R u57 Z2920 57)⟩,⟨⟨Z570,Z4039,Z570,Z570⟩,(R (R Z1338 u92 92) u122 122),Z2340,Z3330⟩,⟨⟨Z770,(R Z4110 u100 100),Z770,Z770⟩,Z1564,Z2544,Z3632⟩⟩,⟨⟨⟨Z181,Z3895,Z181,Z181⟩,Z967,(R u101 (R Z1904 u69 69) 101),(R u22 Z2771 22)⟩,⟨⟨Z456,Z3969,Z456,Z456⟩,Z1191,(R Z2167 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z606,Z4056,Z606,Z606⟩,(R (R Z1392 u92 92) u123 123),Z2369,Z3397⟩,⟨⟨Z797,(R Z4127 u60 60),Z797,Z797⟩,(R Z1604 u127 127),(R Z2592 u122 122),Z3675⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3915 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1012,(R u37 (R u7 Z1962 7) 37),(R u63 Z2808 63)⟩,⟨⟨Z483,(R Z3987 u100 100),Z483,Z483⟩,Z1227,Z2241,(R u121 Z3137 121)⟩,⟨⟨Z691,Z4073,Z691,Z691⟩,Z1490,(R Z2432 u127 127),Z3469⟩,⟨⟨(R u65 Z856 65),Z4147,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z4153,Z868,Z868⟩,Z1724,Z2651⟩,⟨⟨(R u71 Z322 71),Z3921,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1022 u92 92),(R u101 (R u71 Z1997 71) 101),(R u63 Z2821 63)⟩,⟨⟨Z490,Z3992,Z490,Z490⟩,Z1235,Z2256,Z3158⟩,⟨⟨(R Z704 u94 94),(R Z4079 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1498 u94 94),Z2439,Z3510⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,(R Z1813 u100 100),Z2688⟩,⟨⟨(R u71 Z364 71),Z3939,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 (R u22 Z1091 22) 30),(R Z2059 u100 100),(R Z2884 u64 64)⟩,⟨⟨Z545,Z4027,Z545,Z545⟩,(R u121 Z1279 121),(R u101 Z2310 101),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4097 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 (R u22 Z1515 22) 30),(R u57 Z2497 57),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,(R u37 Z1885 37),Z2755⟩,⟨⟨(R u65 Z430 65),Z3956,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1169 71),(R Z2138 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z577,Z4044,Z577,Z577⟩,Z1363,Z2346,Z3339⟩,⟨⟨Z776,(R Z4116 u43 43),Z776,Z776⟩,(R u63 Z1571 63),(R Z2566 u58 58),Z3653⟩⟩,⟨⟨⟨(R u22 Z259 22),Z3900,(R u22 Z259 22),(R u22 Z259 22)⟩,Z982,(R u37 Z1911 37),Z2791⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,(R u22 Z1197 22),Z2205,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z632,Z4061,Z632,Z632⟩,Z1399,Z2375,Z3427⟩,⟨⟨Z803,Z4134,Z803,Z803⟩,(R (R Z1653 u92 92) u94 94),Z2614,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z875 22),Z4158,(R u22 Z875 22),(R u22 Z875 22)⟩,Z1729,Z2659⟩,⟨⟨(R u71 Z331 71),Z3925,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u22 Z1028 22),Z2022,Z2839⟩,⟨⟨(R Z515 u43 43),(R Z3996 u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u57 Z1245 57),Z2265,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4085,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1503 30),(R Z2458 u64 64),Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z911 u86 86),Z1825,Z2700⟩,⟨⟨(R u71 Z369 71),Z3944,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R u57 Z2074 57),(R Z2906 u128 128)⟩,⟨⟨Z551,(R Z4031 u60 60),Z551,Z551⟩,(R u30 Z1299 30),(R u101 Z2320 101),Z3319⟩,⟨⟨Z754,(R Z4103 u100 100),Z754,Z754⟩,(R u30 Z1519 30),(R u121 Z2519 121),Z3614⟩⟩,⟨⟨⟨Z157,Z3880,Z157,Z157⟩,Z948,(R u101 Z1891 101),Z2764⟩,⟨⟨Z443,Z3962,Z443,Z443⟩,(R u71 Z1175 71),(R Z2143 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z585,Z4048,Z585,Z585⟩,Z1378,Z2358,Z3382⟩,⟨⟨Z785,Z4120,Z785,Z785⟩,Z1581,Z2571,Z3660⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3906,(R Z269 u5 5),(R Z269 u5 5)⟩,Z993,(R u101 Z1935 101),(R Z2801 u86 86)⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,Z1201,(R Z2220 u123 123),Z3105⟩,⟨⟨Z644,Z4066,Z644,Z644⟩,Z1406,(R u63 Z2385 63),Z3434⟩,⟨⟨Z833,Z4138,Z833,Z833⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2619,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z879,Z4163,Z879,Z879⟩,Z1755,Z2674⟩,⟨⟨(R u7 Z335 7),Z3929,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1064,Z2029,Z2859⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,(R u57 Z1254 57),(R Z2273 u100 100),(R u63 Z3225 63)⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1507 30),Z2483,Z3568⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z917,Z1839,(R u101 Z2734 101)⟩,⟨⟨(R u1 Z398 1),(R Z3948 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R Z2910 u128 128)⟩,⟨⟨Z563,Z4036,Z563,Z563⟩,Z1322,Z2330,Z3324⟩,⟨⟨Z765,(R Z4107 u100 100),Z765,Z765⟩,(R u63 Z1560 63),(R u121 Z2532 121),Z3618⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,Z961,(R u101 Z1898 101),(R u22 Z2768 22)⟩,⟨⟨Z452,Z3966,Z452,Z452⟩,(R u22 Z1186 22),Z2161,(R u121 Z2942 121)⟩,⟨⟨(R Z597 u92 92),(R Z4053 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2365,Z3390⟩,⟨⟨Z794,Z4124,Z794,Z794⟩,Z1590,(R Z2588 u122 122),Z3666⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z3910,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z999,(R u101 Z1939 101),(R Z2805 u86 86)⟩,⟨⟨Z480,Z3984,Z480,Z480⟩,Z1217,Z2234,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z670,Z4070,Z670,Z670⟩,(R u30 Z1457 30),Z2412,Z3445⟩,⟨⟨(R u65 Z847 65),(R Z4143 u43 43),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3806,(R u1 Z43 1),(R u1 Z43 1)⟩,Z884,(R Z1762 u100 100),Z2680⟩,⟨⟨(R u7 Z344 7),(R Z3933 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u22 Z1077 22),Z2034,(R Z2880 u64 64)⟩,⟨⟨Z535,Z4023,Z535,Z535⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z739 71),Z4093,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 (R u22 Z1511 22) 30),(R Z2487 u128 128),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,Z1844,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z422 65),(R Z3952 u43 43),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),Z2117,(R u57 Z2921 57)⟩,⟨⟨Z571,Z4040,Z571,Z571⟩,(R (R Z1339 u94 94) u122 122),Z2341,Z3331⟩,⟨⟨Z771,(R (R Z4111 u60 60) u100 100),Z771,Z771⟩,Z1565,Z2560,Z3644⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z968,Z1905,Z2780⟩,⟨⟨Z458,Z3970,Z458,Z458⟩,(R u22 Z1193 22),(R Z2168 u122 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z623 u5 5),(R Z4057 u43 43),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1393 u123 123),Z2370,Z3401⟩,⟨⟨Z798,Z4128,Z798,Z798⟩,(R Z1605 u127 127),(R Z2593 u122 122),Z3689⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3916 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1971 7) 37),(R u63 Z2811 63)⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,Z1228,Z2250,(R u121 Z3138 121)⟩,⟨⟨(R Z699 u94 94),Z4074,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1494 u94 94),(R Z2433 u127 127),Z3479⟩,⟨⟨Z859,Z4148,Z859,Z859⟩,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z869 22),Z4154,(R u22 Z869 22),(R u22 Z869 22)⟩,Z1726,Z2653⟩,⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u101 (R u71 Z1999 71) 101),(R u63 Z2824 63)⟩,⟨⟨Z493,Z3993,Z493,Z493⟩,(R u57 Z1239 57),Z2259,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z705,(R Z4080 u100 100),Z705,Z705⟩,Z1499,Z2444,Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,(R Z1814 u100 100),Z2691⟩,⟨⟨(R u71 Z365 71),Z3940,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 (R u22 Z1094 22) 30),(R Z2060 u100 100),(R Z2885 u64 64)⟩,⟨⟨Z546,Z4028,Z546,Z546⟩,(R u121 Z1280 121),(R u101 Z2311 101),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4098 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1516 30),(R u57 Z2499 57),Z3591⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R u22 Z2757 22)⟩,⟨⟨(R u65 Z431 65),(R Z3957 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1171 71),(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1364,Z2348,Z3351⟩,⟨⟨Z777,(R Z4117 u43 43),Z777,Z777⟩,(R u63 Z1572 63),(R Z2567 u58 58),Z3654⟩⟩,⟨⟨⟨(R u22 Z263 22),Z3903,(R u22 Z263 22),(R u22 Z263 22)⟩,Z986,Z1931,Z2793⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,(R u22 Z1198 22),Z2211,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z635,(R Z4062 u60 60),Z635,Z635⟩,Z1400,Z2377,Z3430⟩,⟨⟨Z804,Z4135,Z804,Z804⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2615,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z876 22),(R Z4159 u60 60),(R u22 Z876 22),(R u22 Z876 22)⟩,Z1730,Z2660⟩,⟨⟨(R u71 Z332 71),Z3926,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u22 Z1030 22),Z2023,(R Z2856 u127 127)⟩,⟨⟨(R Z519 u43 43),Z3997,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u57 Z1248 57),Z2268,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4086,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1504 30),(R Z2460 u64 64),Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z912 u86 86),Z1830,Z2722⟩,⟨⟨(R u71 Z370 71),Z3945,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R Z2907 u128 128)⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,Z1302,(R u101 Z2322 101),Z3321⟩,⟨⟨Z758,(R Z4104 u100 100),Z758,Z758⟩,(R u30 (R u22 Z1520 22) 30),(R u121 Z2523 121),Z3615⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z950,(R u101 Z1892 101),Z2765⟩,⟨⟨Z444,Z3963,Z444,Z444⟩,Z1182,Z2145,(R u121 Z2939 121)⟩,⟨⟨(R Z593 u92 92),Z4050,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1379,Z2359,Z3384⟩,⟨⟨Z787,Z4121,Z787,Z787⟩,Z1582,Z2579,Z3661⟩⟩,⟨⟨⟨Z284,Z3907,Z284,Z284⟩,Z994,(R u101 Z1936 101),(R Z2802 u86 86)⟩,⟨⟨Z477,Z3981,Z477,Z477⟩,Z1202,(R Z2221 u123 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z647 u69 69),(R Z4067 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1408,(R u63 Z2392 63),Z3436⟩,⟨⟨(R u65 Z840 65),(R Z4140 u43 43),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1659,Z2624,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨Z880,(R Z4165 u60 60),Z880,Z880⟩,Z1758,Z2675⟩,⟨⟨(R u7 Z340 7),Z3930,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1067,Z2030,Z2862⟩,⟨⟨Z526,Z4020,Z526,Z526⟩,(R u121 Z1265 121),(R Z2274 u100 100),(R u63 Z3228 63)⟩,⟨⟨Z728,Z4090,Z728,Z728⟩,(R u30 (R u22 Z1508 22) 30),(R Z2484 u128 128),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z919,Z1840,(R u101 Z2736 101)⟩,⟨⟨Z410,Z3949,Z410,Z410⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R Z2911 u128 128)⟩,⟨⟨Z568,Z4037,Z568,Z568⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2333,Z3327⟩,⟨⟨Z768,(R Z4108 u100 100),Z768,Z768⟩,(R u63 Z1562 63),Z2537,Z3619⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,Z964,(R u101 Z1899 101),(R u22 Z2769 22)⟩,⟨⟨Z453,Z3967,Z453,Z453⟩,Z1187,(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R Z598 u92 92),Z4054,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1390 u92 92) u123 123),Z2367,Z3392⟩,⟨⟨Z795,Z4125,Z795,Z795⟩,Z1591,(R Z2589 u122 122),Z3670⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3913,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1000,(R u101 Z1941 101),Z2806⟩,⟨⟨Z481,Z3985,Z481,Z481⟩,Z1225,Z2236,(R u57 Z3123 57)⟩,⟨⟨Z679,(R Z4071 u43 43),Z679,Z679⟩,Z1473,Z2415,Z3449⟩,⟨⟨(R u65 Z849 65),(R (R Z4144 u43 43) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,Z1765,Z2682⟩,⟨⟨Z360,(R Z3934 u60 60),Z360,Z360⟩,(R u30 (R u22 Z1081 22) 30),Z2051,(R Z2881 u64 64)⟩,⟨⟨Z538,Z4024,Z538,Z538⟩,(R u121 Z1274 121),Z2299,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4094,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1512 30),Z2488,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,(R u37 Z1873 37),Z2748⟩,⟨⟨(R u65 Z424 65),Z3953,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),Z2122,(R u57 Z2922 57)⟩,⟨⟨Z572,Z4041,Z572,Z572⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2342,Z3332⟩,⟨⟨Z772,(R Z4112 u100 100),Z772,Z772⟩,(R u63 Z1566 63),(R Z2562 u58 58),Z3645⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3897,(R Z189 u100 100),(R Z189 u100 100)⟩,Z969,(R u37 Z1906 37),Z2781⟩,⟨⟨Z459,Z3971,Z459,Z459⟩,(R u22 Z1194 22),(R Z2169 u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z624 u5 5),Z4058,(R Z624 u5 5),(R Z624 u5 5)⟩,Z1395,Z2371,Z3405⟩,⟨⟨Z800,Z4129,Z800,Z800⟩,Z1606,Z2594,Z3690⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3918,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1018 u92 92),(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨Z485,Z3989,Z485,Z485⟩,(R Z1229 u86 86),Z2252,(R u121 Z3149 121)⟩,⟨⟨(R Z701 u94 94),Z4075,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1495 u94 94),(R Z2434 u127 127),Z3500⟩,⟨⟨Z864,Z4149,Z864,Z864⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
