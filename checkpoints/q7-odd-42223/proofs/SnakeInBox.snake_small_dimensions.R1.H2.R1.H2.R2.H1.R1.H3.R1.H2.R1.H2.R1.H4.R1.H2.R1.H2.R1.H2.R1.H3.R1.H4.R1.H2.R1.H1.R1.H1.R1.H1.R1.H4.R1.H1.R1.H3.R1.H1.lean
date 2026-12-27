import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2449577 : Store4 := (node (node (node (node (node (lf 286725) (lf 125906229469349) (lf 3837319128084159954952) (lf 811059)) (node (lf 14026940557) (lf 486415151055323172) (lf 6510288983) (lf 17249067247)) (node (lf 18143619768329) (lf 12148170915) (lf 436900847076180000) (lf 3277139)) (node (lf 53330676293663) (lf 106115557073053) (lf 128108474212521) (lf 1835104))) (node (node (lf 11074117765) (lf 10847144907794660253730) (lf 6241787981) (lf 1859763)) (node (lf 10134659219) (lf 7449468967) (lf 1794139) (lf 3252619)) (node (lf 1269787) (lf 103915996881045) (lf 15369789603) (lf 3219847)) (node (lf 106113677910169) (lf 17114292399) (lf 7315742821) (lf 106113677910169))) (node (node (lf 92919001325701) (lf 3837138962656239321096) (lf 53331750395921) (lf 17114783975)) (node (lf 10182728842672787832836) (lf 35737416605713) (lf 6510321693) (lf 3277079)) (node (lf 51129505521685) (lf 100617327796375) (lf 9003074085041038983332) (lf 102265856147496)) (node (lf 11476967587) (lf 12953526433) (lf 69826438291503) (lf 11476967587))) (node (node (lf 918828891648401540) (lf 32438613270563) (lf 14698602707) (lf 17114816731)) (node (lf 47832446984211) (lf 106114751733905) (lf 12913288357382577635358) (lf 3244337)) (node (lf 2080595991) (lf 32438948806682) (lf 57731273498665) (lf 102266795671606)) (node (lf 55528088969221) (lf 125358017413317) (lf 17248919729) (lf 55528088969221)))) (node (node (node (lf 1335443) (lf 125905692565637) (lf 8560262142083443769540) (lf 2056437)) (node (lf 11879587985) (lf 130303739076749) (lf 5973401625) (lf 17114783967)) (node (lf 396334361072549896) (lf 12282388627) (lf 9445746397716005191888) (lf 3244383)) (node (lf 35736342732817) (lf 12953542839) (lf 7449976939) (lf 125358687682646))) (node (node (lf 13221798021) (lf 100617059377319) (lf 14027432133) (lf 16443539636)) (node (lf 12013723795) (lf 11745452199) (lf 6376087579) (lf 3350935)) (node (lf 102815008792731) (lf 9002839869819446395028) (lf 1053968771944571042) (lf 102264782405656)) (node (lf 106113677893785) (lf 864793395251757214) (lf 7315497005) (lf 106113677893785))) (node (node (lf 110512261177481) (lf 97318121824421) (lf 14027432137) (lf 16577781943)) (node (lf 99516339626131) (lf 97318524526761) (lf 123709890863261) (lf 3178785)) (node (lf 88521223348365) (lf 106115288719541) (lf 4353927054535982596134) (lf 117659019165736)) (node (lf 8338730055520019054755) (lf 106115557171377) (lf 17114718443) (lf 8338730055520019054755))) (node (node (lf 1433745) (lf 102816082665643) (lf 52232641372183) (lf 8255283293)) (node (lf 87421443301523) (lf 1466419) (lf 123710025162911) (lf 3178821)) (node (lf 10805829787) (lf 549471593488007194) (lf 7047258185) (lf 105565599039546)) (node (lf 55528894275589) (lf 56630687899719) (lf 1153052362330144944) (lf 55528894275589)))) (node (node (node (lf 2483101701) (lf 1368103) (lf 8560262142083443753096) (lf 2056439)) (node (lf 1204243) (lf 8707709976289488486540) (lf 5973286937) (lf 17249067201)) (node (lf 101715631349911) (lf 3557179428) (lf 9445746397715736690848) (lf 3309933)) (node (lf 53330676293657) (lf 12953510063) (lf 8255299691) (lf 53330676293657))) (node (node (lf 22541666164741) (lf 127005875364007) (lf 14832738501) (lf 974935)) (node (lf 1220629) (lf 16040452263) (lf 14967070931) (lf 3211535)) (node (lf 981871590655615122) (lf 30239992635415) (lf 486445941139456036) (lf 125354526933016)) (node (lf 106113677861009) (lf 532512) (lf 130307900350637) (lf 106113677861009))) (node (node (lf 9887797112474236461060) (lf 6789194545579406164104) (lf 123709085524113) (lf 1040507)) (node (lf 99516339626117) (lf 11879702697) (lf 123160135041180) (lf 3309863)) (node (lf 6936696433977169445004) (lf 106115288719513) (lf 9076870068535266394278) (lf 100067638165556)) (node (lf 55528088969251) (lf 9445602263833815416992) (lf 140203773485287) (lf 55528088969251))) (node (node (lf 2214731785) (lf 102816082649251) (lf 4353854988144777674774) (lf 884828)) (node (lf 118208171548823) (lf 3557187603) (lf 1008928926708973726) (lf 3342663)) (node (lf 1302683) (lf 106115557187765) (lf 15638257893) (lf 125356808634426)) (node (lf 125905424130211) (lf 127008023060679) (lf 1153051262549885104) (lf 125905424130211)))) (node (node (node (lf 9463472261) (lf 56628540153895) (lf 1925325) (lf 2056419)) (node (lf 5570207763) (lf 3288719399) (lf 123709622395033) (lf 3162371)) (node (lf 7969822190145161576596) (lf 3557064724) (lf 7181492323) (lf 3309935)) (node (lf 87046201075363972919820304) (lf 17114341535) (lf 15906726059) (lf 87046201075363972919820304))) (node (node (lf 40134926082057) (lf 1384489) (lf 14832738445) (lf 8523800631)) (node (lf 15944596496389) (lf 35737416622125) (lf 1810525) (lf 3326223)) (node (lf 18143888236565) (lf 531454995955236886) (lf 9003074085041039229092) (lf 117658213859356)) (node (lf 2617548835) (lf 12953559217) (lf 130307497500845) (lf 2617548835))) (node (node (lf 112711552868493) (lf 8560118009301034123400) (lf 1728595) (lf 8523833451)) (node (lf 47830433718291) (lf 11879686313) (lf 69825498701855) (lf 3244331)) (node (lf 8117414157133615890572) (lf 101716973658265) (lf 9076870067985174806694) (lf 1474612)) (node (lf 24741763391493) (lf 1459208065542299652) (lf 17248936113) (lf 24741763391493))) (node (node (lf 5436219409) (lf 59926672416811) (lf 9076770979996205891734) (lf 69827176611934)) (node (lf 819742003801809042) (lf 3959840803) (lf 1843297) (lf 3260747)) (node (lf 1318945) (lf 103916399665309) (lf 15638257833) (lf 126456722931776)) (node (lf 99517413531813) (lf 1646665) (lf 974899) (lf 99517413531813))))) (node (node (node (node (lf 141839281831940) (lf 125905424130181) (lf 114912455614661) (lf 679987)) (node (lf 10805715081) (lf 130303739125925) (lf 53332287348761) (lf 17114816751)) (node (lf 18143619751945) (lf 12148170899) (lf 436900846807679008) (lf 3342675)) (node (lf 18143888220177) (lf 103915996946589) (lf 15638012073) (lf 1867876))) (node (node (lf 13221601413) (lf 96218610196643) (lf 6241755205) (lf 1728691)) (node (lf 10403094675) (lf 11879702695) (lf 6376104027) (lf 3285391)) (node (lf 32437539397651) (lf 6936804533563976614036) (lf 15772475619) (lf 94568200896536)) (node (lf 123705863954585) (lf 17114292383) (lf 7315742765) (lf 123705863954585))) (node (node (lf 110512261111941) (lf 468396903785332744) (lf 53331750363153) (lf 17114783959)) (node (lf 10182836931262867980292) (lf 35737416572945) (lf 6241755165) (lf 3195163)) (node (lf 88521223397517) (lf 12282290327) (lf 1892455) (lf 105564391079976)) (node (lf 11476983971) (lf 17248559289) (lf 1648378493627318318) (lf 11476983971))) (node (node (lf 918828892453707908) (lf 58827831877675) (lf 14430134419) (lf 17114816699)) (node (lf 47832447049751) (lf 12953460905) (lf 140202833862875) (lf 3260721)) (node (lf 6375596059) (lf 67074169126954) (lf 7047274569) (lf 105565330604086)) (node (lf 29140078338053) (lf 112163609419908) (lf 15906513073) (lf 29140078338053)))) (node (node (node (lf 10872832132) (lf 125906229436549) (lf 8560226109437932765320) (lf 2007267)) (node (lf 14027071633) (lf 6936768500368374268044) (lf 6510288969) (lf 17114718431)) (node (lf 396334361072533512) (lf 12550824099) (lf 8302034753247350751392) (lf 3277151)) (node (lf 53330676293661) (lf 12953542831) (lf 7315742819) (lf 126458199326806))) (node (node (lf 7231862348606289805445) (lf 127005875314855) (lf 14832771277) (lf 2023543)) (node (lf 14161207443) (lf 1433771) (lf 14967087323) (lf 3178761)) (node (lf 102814874558611) (lf 9002857884217955877012) (lf 1876069) (lf 109961363914776)) (node (lf 106113677893777) (lf 1144019870683611294) (lf 13429720636300764741676) (lf 106113677893777))) (node (node (lf 110512261243017) (lf 128104447402149) (lf 15101206733) (lf 16577650871)) (node (lf 86321931657349) (lf 106114751783085) (lf 123160135155916) (lf 3277089)) (node (lf 103914386137229) (lf 101717107974313) (lf 4353900032388126785574) (lf 102266124582956)) (node (lf 1351717) (lf 106115557105825) (lf 17114718439) (lf 1351717))) (node (node (lf 1433759) (lf 102815948431523) (lf 4353854988144777773126) (lf 8188166236)) (node (lf 100615582834835) (lf 3691421747) (lf 140202833862815) (lf 3227973)) (node (lf 10805829783) (lf 549471593488007194) (lf 7047258153) (lf 109963645616186)) (node (lf 88255274378863047984037892) (lf 179226167279687) (lf 1071986469257216176) (lf 88255274378863047984037892)))) (node (node (node (lf 2483200005) (lf 30239321546787) (lf 876635) (lf 2023651)) (node (lf 1543675923) (lf 8707709974640019669132) (lf 123709622509769) (lf 141304358772929)) (node (lf 101715631349909) (lf 3557179412) (lf 9445746396616225063072) (lf 3211631)) (node (lf 53330676293649) (lf 12953510047) (lf 7449960491) (lf 53330676293649))) (node (node (lf 40134925950981) (lf 819750800968704162) (lf 15906480325) (lf 974903)) (node (lf 15944596496403) (lf 1958063) (lf 16846151899) (lf 3244303)) (node (lf 981886983952629915) (lf 30239925518358) (lf 468429893160960036) (lf 102265050841116)) (node (lf 123705863905425) (lf 4362469408) (lf 15906676941) (lf 123705863905425))) (node (node (lf 95117487743109) (lf 8560118009301034123428) (lf 14027399313) (lf 1007723)) (node (lf 810733704834072708) (lf 12953460911) (lf 1826911) (lf 3326247)) (node (lf 8117414157133615939732) (lf 101717107875993) (lf 8781695141208057757862) (lf 102266661453876)) (node (lf 29140078338083) (lf 1613893) (lf 1144045712696983726) (lf 29140078338083))) (node (node (lf 3288473609) (lf 1053937981860438178) (lf 9076798002144061571270) (lf 2089087)) (node (lf 118209782161559) (lf 3959873587) (lf 1144037465621479582) (lf 3162443)) (node (lf 1302679) (lf 106115557187757) (lf 128108608659657) (lf 1572928)) (node (lf 99517413499043) (lf 14362935495) (lf 1007735) (lf 99517413499043)))) (node (node (node (lf 10000343173) (lf 56628540137507) (lf 1925339) (lf 2056403)) (node (lf 1812127763) (lf 7449485359) (lf 123159866687688) (lf 3187075)) (node (lf 7969822186296669536392) (lf 101716973740197) (lf 6913024035) (lf 3342703)) (node (lf 88521357631641) (lf 12550856879) (lf 16040943787) (lf 88521357631641))) (node (node (lf 9740061028098951421956) (lf 26940786663433) (lf 15906480269) (lf 7986798679)) (node (lf 29139004497941) (lf 35737416622121) (lf 6510321755) (lf 3178773)) (node (lf 51129505521691) (lf 64874877337622) (lf 8707908163813707907236) (lf 125354795368476)) (node (lf 2885984291) (lf 12953559201) (lf 1067481769849749676) (lf 2885984291))) (node (node (lf 95118293049477) (lf 8560118009301034107016) (lf 6107619411) (lf 8523833435)) (node (lf 30238650343447) (lf 106114751766673) (lf 69825364451415) (lf 3309867)) (node (lf 2214846491) (lf 106115288604825) (lf 1908841) (lf 117659824472116)) (node (lf 55528357437477) (lf 1459221259950268420) (lf 16040730801) (lf 55528357437477))) (node (node (lf 9731940489) (lf 59926403964965) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 963870386419851410) (lf 3959840787) (lf 53332690051153) (lf 3342667)) (node (lf 35736342749213) (lf 103916399599773) (lf 128108608430249) (lf 1638472)) (node (lf 95119098552453) (lf 3837319128084159971396) (lf 1007715) (lf 95119098552453))))) (node (node (node (node (lf 1204357) (lf 99517413499013) (lf 110514274869385) (lf 549504032302579762)) (node (lf 11879456905) (lf 130303739125901) (lf 5973401673) (lf 17114816735)) (node (lf 396334361072549908) (lf 12550856883) (lf 436899747296051232) (lf 3277149)) (node (lf 35736342732825) (lf 864795044787617948) (lf 1049465172316979368) (lf 1884262))) (node (node (lf 11074183301) (lf 100616656707747) (lf 7315628109) (lf 9224480056518695862450)) (node (lf 14161191059) (lf 1450159) (lf 6241869907) (lf 3293443)) (node (lf 10404368998033204142098) (lf 9002857885867424759972) (lf 15504007331) (lf 98966247473176)) (node (lf 123708011454623) (lf 17114259631) (lf 7315693645) (lf 123708011454623))) (node (node (lf 92919001391241) (lf 468400752277372936) (lf 1513254010118275088) (lf 17114783927)) (node (lf 86321931657363) (lf 11215841098488869093392) (lf 12839366271999406604316) (lf 3244315)) (node (lf 121506572230805) (lf 16577388711) (lf 61029808136231) (lf 109962437656616)) (node (lf 12013854883) (lf 17248559281) (lf 1648386740300103726) (lf 12013854883))) (node (node (lf 148437157003280) (lf 10994736874783114616866) (lf 14698569875) (lf 16846250171)) (node (lf 10256777031044749778962) (lf 11879653521) (lf 123710025195679) (lf 3309873)) (node (lf 6375596055) (lf 67074169126938) (lf 7047274537) (lf 109963377180726)) (node (lf 55528894341157) (lf 125358017388676) (lf 17248886993) (lf 55528894341157)))) (node (node (node (lf 1089541) (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 2007251)) (node (lf 14027202705) (lf 8707709976289488486564) (lf 53332287234073) (lf 9445881521099734106334)) (node (lf 88520954929301) (lf 12550824083) (lf 9445746397716005191840) (lf 3318163)) (node (lf 35736342700049) (lf 12953542815) (lf 7315742763) (lf 139653278580836))) (node (node (lf 1122313) (lf 127005338427555) (lf 15906513101) (lf 1040503)) (node (lf 14161240211) (lf 16040452267) (lf 14832853203) (lf 3178765)) (node (lf 120409073885339) (lf 9002857885867424645268) (lf 59930162520101) (lf 1245208)) (node (lf 123705863938193) (lf 1581121) (lf 15906726117) (lf 123705863938193))) (node (node (lf 900803498022609028) (lf 128104984289445) (lf 14027432081) (lf 1144050110474928310)) (node (lf 99516339658901) (lf 11879702701) (lf 123160135155868) (lf 3178789)) (node (lf 121506572181645) (lf 101717107974297) (lf 131407277777063) (lf 105564659515436)) (node (lf 24741763391523) (lf 141300197695665) (lf 16040911023) (lf 24741763391523))) (node (node (lf 11678236816) (lf 129204227498147) (lf 4353854988144777773078) (lf 999532)) (node (lf 118207768879251) (lf 3959857203) (lf 140202699612375) (lf 3211591)) (node (lf 1319071) (lf 12550758555) (lf 57731139051561) (lf 1523770)) (node (lf 95119098552483) (lf 179227241021511) (lf 1153052362329948336) (lf 95119098552483)))) (node (node (node (lf 4630683653) (lf 56627600613411) (lf 181426532859980) (lf 2023635)) (node (lf 1812111379) (lf 8707709976289488437388) (lf 123709622509721) (lf 17248821441)) (node (lf 119309428007061) (lf 29140413874196) (lf 6913040483) (lf 3244399)) (node (lf 87045020344130017658339344) (lf 17114341559) (lf 16040960235) (lf 87045020344130017658339344))) (node (node (lf 22541666230281) (lf 1035923583082487970) (lf 13758931085) (lf 8523800679)) (node (lf 29138736029715) (lf 1450033) (lf 14967070875) (lf 3260687)) (node (lf 981886983952621714) (lf 64874877435942) (lf 134705812644005) (lf 109961632350236)) (node (lf 123708011454617) (lf 4362469408) (lf 15906676909) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 8560081976655523119240) (lf 15101206673) (lf 1007707)) (node (lf 1237015) (lf 106114751766697) (lf 69825498701915) (lf 3162411)) (node (lf 8117414157133615939724) (lf 106115288703145) (lf 9076843046387410583718) (lf 105565196386356)) (node (lf 55528894275619) (lf 55530505183301) (lf 17248936169) (lf 55528894275619))) (node (node (lf 5435957257) (lf 1053944579064422562) (lf 8191327264458147414166) (lf 572024230805094494)) (node (lf 100615985488019) (lf 3691405347) (lf 1144037465621446814) (lf 3195211)) (node (lf 14966579351) (lf 106115557187741) (lf 128108608659625) (lf 123158187999296)) (node (lf 125905692565667) (lf 15436677319) (lf 974947) (lf 125905692565667)))) (node (node (node (lf 11074084997) (lf 56628540203047) (lf 15705260236) (lf 2056371)) (node (lf 5570224147) (lf 3154468903) (lf 119311374549144) (lf 3195139)) (node (lf 7969822190145161576584) (lf 101716973625493) (lf 15504023779) (lf 3252619)) (node (lf 106113677910173) (lf 12550856863) (lf 9224444023324234498218) (lf 106113677910173))) (node (node (lf 84122371432581) (lf 26940786647049) (lf 1712209) (lf 7986798647)) (node (lf 29138736029701) (lf 35737416605737) (lf 6241869853) (lf 3326229)) (node (lf 51129237069845) (lf 16577405111) (lf 9003056068993060733092) (lf 98967321215016)) (node (lf 2886000675) (lf 17248559293) (lf 1957999) (lf 2886000675))) (node (node (lf 112711552966797) (lf 1400875) (lf 5839151123) (lf 8523833403)) (node (lf 47830836387863) (lf 12953460909) (lf 69825364418591) (lf 3178801)) (node (lf 2214846487) (lf 833265998702641304) (lf 7047274597) (lf 125356405981236)) (node (lf 29139809902597) (lf 125907840344261) (lf 17248919785) (lf 29139809902597))) (node (node (lf 10805715085) (lf 59926672416805) (lf 9076798001593970114710) (lf 69826908110942)) (node (lf 1253401) (lf 12282405043) (lf 53332690051105) (lf 3178833)) (node (lf 35736342749209) (lf 106115557138605) (lf 15638241481) (lf 139651399532616)) (node (lf 125905692598437) (lf 3837319124235667931144) (lf 1007699) (lf 125905692598437))))) (node (node (node (node (lf 1335429) (lf 125906229502117) (lf 128107668906183) (lf 2023669)) (node (lf 14026940553) (lf 103915460010125) (lf 48934106505241) (lf 17114783983)) (node (lf 396330512580509704) (lf 12282388643) (lf 123710025179297) (lf 3211615)) (node (lf 53328528777241) (lf 851282596235411612) (lf 1925227) (lf 2080894))) (node (node (lf 13221666949) (lf 127004935774371) (lf 7315496973) (lf 16443547829)) (node (lf 10403111059) (lf 16040468655) (lf 6241869851) (lf 3326211)) (node (lf 87421711769747) (lf 9002857885867424759956) (lf 15772442787) (lf 100065759117336)) (node (lf 88521223381137) (lf 17114259615) (lf 7315693613) (lf 88521223381137))) (node (node (lf 110511187435657) (lf 468400752277356552) (lf 1513262256791060496) (lf 16577781975)) (node (lf 99516071190675) (lf 11215908654132681342992) (lf 123709890977949) (lf 3326235)) (node (lf 121506572230797) (lf 9076626847213796245654) (lf 4353927054535982596166) (lf 1376296)) (node (lf 15235080355) (lf 17248559265) (lf 16040943847) (lf 15235080355))) (node (node (lf 1302673) (lf 96218878664867) (lf 1761367) (lf 16846119099)) (node (lf 10256777044239291965458) (lf 12953460881) (lf 140202833862871) (lf 3350935)) (node (lf 423355959239458838) (lf 67074169061402) (lf 57731273269289) (lf 1490998)) (node (lf 55528357404677) (lf 1630279) (lf 1153052362330144976) (lf 55528357404677)))) (node (node (node (lf 1409359877) (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 2007219)) (node (lf 7674638256168252833928) (lf 8707655931444491223180) (lf 6510288921) (lf 17249067233)) (node (lf 84122774184073) (lf 1482805) (lf 9445746397716005126304) (lf 3178861)) (node (lf 53328528744465) (lf 17114341563) (lf 7449960547) (lf 139653412798566))) (node (node (lf 22541129293829) (lf 127005875298467) (lf 14027432077) (lf 974951)) (node (lf 7748434236364146507923) (lf 1433767) (lf 14832853147) (lf 3162383)) (node (lf 120409073868947) (lf 1499191) (lf 486445941139456068) (lf 117657945423896)) (node (lf 123708011454621) (lf 532528) (lf 15906726061) (lf 123708011454621))) (node (node (lf 900812294115631236) (lf 128105521160357) (lf 15101206729) (lf 2056315)) (node (lf 99516071190661) (lf 106114751783081) (lf 121510666272924) (lf 3227943)) (node (lf 121508719730837) (lf 106115288719529) (lf 9076870068535266394310) (lf 1409068)) (node (lf 29139809902627) (lf 141300197695649) (lf 17114718383) (lf 29139809902627))) (node (node (lf 1187857) (lf 129205167038635) (lf 4353827965996922093590) (lf 999516)) (node (lf 100615985504407) (lf 3557187619) (lf 140202699579551) (lf 3227975)) (node (lf 10671579287) (lf 9224218816401005428890) (lf 7047028777) (lf 117660227125306)) (node (lf 99517145063587) (lf 179227241136199) (lf 1153052362061512880) (lf 99517145063587)))) (node (node (node (lf 4630814725) (lf 30239724216359) (lf 1794253) (lf 2023603)) (node (lf 3422724115) (lf 3288719403) (lf 119311441666201) (lf 141304291655872)) (node (lf 6789122479188201341064) (lf 29140413874196) (lf 6778806307) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 17114341551) (lf 15906726115) (lf 87046200935750735069642768))) (node (node (lf 40134926016521) (lf 1035927981531652258) (lf 15906611405) (lf 8523800663)) (node (lf 29139004465171) (lf 26941189365801) (lf 9224371956933029675162) (lf 3293455)) (node (lf 1286173) (lf 64874877435926) (lf 9003074085041039229124) (lf 1277980)) (node (lf 123708011454609) (lf 12953559225) (lf 15906480301) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 8560118005452542083208) (lf 1008921229187940496) (lf 1007675)) (node (lf 30238247673875) (lf 97318390276241) (lf 69825498701911) (lf 3195179)) (node (lf 8117414155484147122316) (lf 106115288703129) (lf 9076870068535266164902) (lf 109963242962996)) (node (lf 29140078370853) (lf 55530236715013) (lf 16040927441) (lf 29140078370853))) (node (node (lf 3288604689) (lf 1417261) (lf 9076798002144061571222) (lf 69827176611950)) (node (lf 118209782145171) (lf 3691405331) (lf 1144036915530088606) (lf 3244363)) (node (lf 1826975) (lf 103916399665325) (lf 15638257865) (lf 125357211287616)) (node (lf 125906229436579) (lf 15436792007) (lf 974931) (lf 125906229436579)))) (node (node (node (lf 10000375941) (lf 10846928735012546469922) (lf 1679437) (lf 1859795)) (node (lf 3025491222364862709779) (lf 7449468971) (lf 123159866572952) (lf 3227907)) (node (lf 7969822190145161560200) (lf 134702591025317) (lf 15772459235) (lf 3187075)) (node (lf 123705863954589) (lf 17114292407) (lf 1941613) (lf 123705863954589))) (node (node (lf 92918464454789) (lf 468400752277372964) (lf 53331750395977) (lf 7986667575)) (node (lf 29139004465157) (lf 26941055115281) (lf 6510321741) (lf 3211543)) (node (lf 51129237069837) (lf 12282388647) (lf 9003074083391570215076) (lf 100066832859176)) (node (lf 11208532131) (lf 12953526449) (lf 69826438324327) (lf 11208532131))) (node (node (lf 918820095555379332) (lf 32438747504683) (lf 1522266157846519826) (lf 17114816747)) (node (lf 47832447000599) (lf 11879686289) (lf 12913153249393756520478) (lf 3211569)) (node (lf 6375612447) (lf 864792845495894168) (lf 57731273498697) (lf 139650057355316)) (node (lf 55528894308389) (lf 125907571875973) (lf 17248919761) (lf 55528894308389))) (node (node (lf 11879456909) (lf 216197523944275980) (lf 1777753) (lf 141304358985967)) (node (lf 18143619768341) (lf 12550840499) (lf 436900847076180048) (lf 3227987)) (node (lf 53328528793625) (lf 106115557138589) (lf 15638241449) (lf 1753174)) (node (lf 99517145063557) (lf 3837319128084159971336) (lf 1007667) (lf 99517145063557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e462368603066d 0x1e4e2bc822b04b1 0x1e560f781ff0015 0x67e0d6819f00d9) (w 0x1e5e1bd836d0521 0xb14357871f0db9 0x195c33646dd80ca 0xc35486a68f33)) (q (w 0x1e6e15a83ae8d4f 0x17a43cec59f0cd9 0x1a7c38e86f68f3f 0xc4a3d0c003082a) (w 0xbb418847a385d6 0x1a7e350869e8f4b 0x1c8435846a18006 0x1e9e00180650d3a))) (q (q (w 0xb9412d80870be1 0x76c29847a98afe 0x119623286248f57 0x143a3d6c18b0761) (w 0x8043d447af88aa 0x1ec60c883b08f53 0xa5414881c104e9 0x1ed617683128f67)) (q (w 0x14e23dbc1df0621 0xad42f847b98b6a 0x16d410385388f77 0x1efe10c83348f7b) (w 0xc423e0c1c3046d 0x15404747c383ca 0x1f1e0eb83108f8b 0x1ae23e4c4c10a01)))) (q (q (q (w 0xa52354c0650d52 0x12e433846b980aa 0x17c23e6c59f0f97 0x16d416f82950102) (w 0x1f4610c85488f9f 0x3e23e9c1850769 0x1542053c16f014e 0x1bd20b7c51d0aea)) (q (w 0x19420a86b10e42 0x1f5e17185ee8fab 0x1f661ab83590e85 0x14ca3edc44f0a25) (w 0x1b5a3eec5150aba 0x160412a46d78e42 0xb8c3a647df83fa 0x31c193474d85b2))) (q (q (w 0x1c8436147e18606 0x190c23b46bf8d7e 0x1f8e18083248d87 0x1b23f2c1ef0649) (w 0x5b403642cf859e 0x1b23f4c2a50fcf 0xbac19a47eb871a 0xc523f7c6330fdb)) (q (w 0x1d3412d47f185d6 0x89418383468e9b 0x1fd632b866e8fe7 0x19443fbc5a70cd9) (w 0xfc432384788ff3 0x126624c87808ff7 0x96a3fec22b04ad 0x14da3ffc1f905b2))))) (q (q (q (q (w 0x7c412b48018a3a 0x2016155806c9007 0x96a403c26b0519 0x1b2404c259037e) (w 0x19c2405c3970732 0xb24036480d8b4e 0x5b60b688048593 0x135c33c480586de)) (q (w 0x1fae1c587ea901f 0x1b2408c26b06dd 0xca2409c3a10746 0xbcc1b248158402) (w 0x206637a8414902f 0x11f240dc5210a71 0xabc12c481d87e2 0xe6c1ce806c903f))) (q (q (w 0x208e2ff866e9043 0x962412c639066d 0x17ba413c2b1054e 0x2082414c5cf05a2) (w 0x17fc33c482b80aa 0x19741b1482d8bf2 0x19f42f9867a905f 0x6403d804c8cf7)) (q (w 0x66129825506a6 0x1ee2c4858f0a5d 0x19f603980710765 0x19b218bc2ed062d) (w 0x15ec1f948318ca2 0x1454298483387ee 0x3cc1f88478906b 0x1a6c3798414906f)))) (q (q (q (w 0x224153806c8d37 0x20ee229806c9073 0x20f617382d300d9 0x20fe2e5822b0aa1) (w 0x21062d6851f0a6d 0xec2421c2d100d9 0xe6441e484582f2 0x21262e585ef108f)) (q (w 0x30434c871f0d75 0xbfc19240c18006 0x12bc09846bb86e2 0x86411f40a38146) (w 0x17ec336484b8ac2 0x183c196484d8a62 0x18f43df43238646 0xfc42b98554865b))) (q (q (w 0xd1a3dfc51d0c8e 0xbb43e3484f81e6 0x214e1ef853c90a3 0x41e01c8491020d) (w 0x215615481c304e9 0xa5242bc2170669 0x1a8c37c485980ba 0x1be638286a3882a)) (q (w 0x17c242dc1d9048d 0x15d429c485d8b06 0x1e3e317878e90bf 0x61c430c0390215) (w 0x2196079847890c7 0x1052433c1850761 0x3dc1a346f78dee 0x21ae2b8853890d3)))))) (q (q (q (q (q (w 0xcaa436c2bd048d 0x62c1da486f840e 0x21ce22485f090e3 0x19243ac2bd0769) (w 0x123443146b18d62 0x218e2de85ec891b 0xb2e16d82cb00d9 0xcda43bc3e90a95)) (q (w 0x1e9a43cc0df0c7e 0xc4243dc0db01ae 0x146c3d0487d85d6 0x12c206487f8a32) (w 0x22061bf8322881b 0x1fda3c6c57f0f19 0xabc3f348838cae 0x110c1ff47e7868e))) (q (q (w 0x221617583388887 0x221e17f83770655 0x1052444c0bb0625 0xd5419146fb8df6) (w 0x2236260866e9117 0x172c2a7488f8cae 0x12c12c48918c82 0x1bae38e86ea9127)) (q (w 0x225638f86990005 0x208441581a702b1 0x225e32886789057 0x2266172804904b1) (w 0xa2a44dc26b0391 0x174a44ec1ed04d6 0xc4a44fc51d0a3e 0x147444848a19046)))) (q (q (q (w 0x2296328866e9147 0x1332453c5f90625 0x14da266c4d1082e 0x208c18844d18afa) (w 0x1504305853a9153 0x22ae022808e8a83 0x22b61d283a700d9 0x21f2167c2e1059d)) (q (w 0xe4403648af83ae 0x10ac20448b18726 0x18b43c748b38862 0x12b425584728f1f) (w 0x22de2de8676916b 0x22e60d481b50999 0x17c421b85950839 0x12e445248bb8bde))) (q (q (w 0x7f428e853a917b 0xbac31983368a77 0x21f2460c0d5117f 0xbac3db48c38396) (w 0x231e1ad83d0918b 0x17ba267c137099d 0x17b2464c5770b96 0x1540a848cb8b6e)) (q (w 0x1f1622987c4919b 0x1f12467c2eb0659 0x152a468c2dd0356 0x1c5c35a446988d2) (w 0x11d430a847a8d6b 0x11ee16d87ea88eb 0x234e33b85bd0bd1 0x23562da81fd0a81))))) (q (q (q (q (w 0x1b26357871f0d91 0x1920cac065032a 0x172c2f446c98d92 0x16bc14948d78d22) (w 0x137426d87d491b3 0x71c0e2862489b7 0x71e2da8540838b 0x236e21584370bd9)) (q (w 0x19ba46ec0f308e9 0x10e414848df8972 0x1c5c36548e1886e 0x1c8438946cb8dc6) (w 0x1b8e20a85c30dea 0x1b1237ac4d30cf1 0x1a7e09280030d3e 0x9d238bc0470f89))) (q (q (w 0xb34036459b8b36 0x1c3c2d547c585be 0x105620a86f30e3e 0x7ac34c871f0d99) (w 0x194433546998006 0x238e30085308de7 0x1542472c5b70521 0x2243f448e78c32)) (q (w 0x1fa6136828c8113 0x942474c2190485 0x134c44b48eb807e 0x1a7634e800291db) (w 0xbc417781dd0d41 0x1ad635a806491df 0x153a206c3f10819 0x1522478c64707e2)))) (q (q (q (w 0x51405148f38a2a 0x51615487c08147 0x20923dec6270f79 0x157441a47c185e6) (w 0x14ee2ba853a904b 0x212241ac5831131 0xdec41548498d26 0xe35280029057)) (q (w 0x192352c6b300c9 0x1adc03246af8d5e 0x1ace380845e80cb 0x117a35bc70308bd) (w 0x1c7c36a445f8dfe 0x1abe38f86ae8dab 0x206234ec7210d39 0x1c7437746ff8e42))) (q (q (w 0x1b3e38e86ce8ddf 0xa22fc71d08bd 0x1c3403240038e1a 0x1af637386bc80cb) (w 0x1b4a363c6e70d8d 0x16bc20e46d38dce 0x7aa380c2910dcf 0x1a8436686f70b4a)) (q (w 0x9bc20e41eb912a 0x1c0e097800a8d9b 0x154e2a986130aad 0xdba386c2eb066d) (w 0x194c37b471d8616 0x19c433684bd0986 0x1c8628b86048e3f 0x1bec35186b30d4e))))))) (q (q (q (q (q (q (w 0x23a351c4d509ae 0xbc435046b3807e 0xa0c015481985de 0x114c0474283850a) (w 0xc2c0054285808e 0x191c1fa4899861a 0x12da47ac47508ee 0x148c2ce48f78cce)) (q (w 0xdec35c48f98ba2 0xdec02a828a91f7 0x23fe31c833491fb 0xf8a480c1db048d) (w 0x240e29e85390866 0x241610981cd0485 0x492483c21310f5 0x85c48346c58d8a))) (q (q (w 0xbcc3e08335120f 0xaf41d749098c72 0x49435f80e49217 0x1b6c13240e58136) (w 0x1afe2c980038006 0xc9a486c3e708e9 0x170a487c3030192 0xa7c2c980650e32)) (q (w 0x244632e867706d6 0x42a489c0310485 0x1f5248ac035031e 0x152a48bc4d509b2) (w 0x18f410c85610a2a 0x1a9437783ec9233 0x203e31b880e9237 0xabc11a491d8cba)))) (q (q (q (w 0x2ae0558624923f 0x1a6e222869b0df9 0x11b2490c1d70631 0x15cc29b492389a6) (w 0xf74268492587ba 0x249e1c9883c89a3 0x1542494c2050645 0x136433c492b8b7a)) (q (w 0x26c34f492d8cba 0x6663648198925f 0x19e2498c15f0cf1 0x24ba499c65d02ca) (w 0x6341d9492f8952 0x24cc08249358586 0xeba49bc65d1262 0x5f41d849398576))) (q (q (w 0x244619689109277 0x1c2c22284e10a05 0x111635786b50dfa 0xcac19182fd06bd) (w 0xbf41a48326927b 0x146e28d854a927f 0x9124a0c0390485 0x1072008c23f0022)) (q (w 0x2a42cc1f310b2 0x744298494381a2 0x2516319875083a3 0x143a4a3c1910769) (w 0x8442a44949889e 0x19dc150823e9297 0x42a4a6c65d056e 0x143a0c1c0350306))))) (q (q (q (q (w 0x1f6c3c0494f8896 0x1a823edc48f0ef6 0x18b449b495185f6 0xc40f08246926f) (w 0x139c3d788ac92a7 0x9fc213805092ab 0x1460e682610502 0xcda140c57d07c5)) (q (w 0x216a213c335120e 0x249c1e8485b8062 0x25424abc349120f 0x191c40e495985f2) (w 0x14742b98538903b 0x74628b81d092b7 0x109a28bc03907fd 0x5841b2495d8062))) (q (q (w 0x1be637c84c492bf 0xff24b0c4910ef5 0x36c08443fd8072 0x154458496382fe) (w 0x60c49b86a892cb 0x259e3168676926f 0x24f631382071279 0xda2372c6e5058d)) (q (w 0x1e024b4c2f904c2 0x1e1c4b5c68f0f62 0x19b42c4896712db 0x225a4b7c7730cae) (w 0x25ce3c389718c5a 0x12ec25187810d1e 0x1aa4212896f0df6 0x24ec49a866d0cde)))) (q (q (q (w 0x25be32b87731272 0x1dec3b388d11161 0x4401680391212 0x13f4150829b0216) (w 0x245435486790cee 0xbcc19648d1925a 0x195c2c486769213 0x48440b876692eb)) (q (w 0x2c40ac815312ca 0xd8a40bc37f11a2 0x97c0e681d912a2 0x4c06148d1929a) (w 0xafc08482470126 0x1aa401a8915031e 0x1af440b874f11a2 0x1cdc4ba86fb0dee))) (q (q (w 0x19bc21284c10976 0x123c316892d0f32 0x1a5434887810f0e 0x30e32b830f12de) (w 0x1ac435ec1cf0d39 0xb0c15d893b0622 0xc4c1da80b5017a 0x20c215dc2ed0322)) (q (w 0x1a3c3c389670b12 0xaee32b82bb0f02 0x181435384d70d6d 0x2d405e81cf0cea) (w 0x1ed418885890b16 0x1e043c3862d1062 0xaec3b986950d22 0xaee17686570826)))))) (q (q (q (q (q (w 0x1bdc35bc4a706c9 0x2f40e784250d42 0xc443fa866d016a 0x205e17686570f6a) (w 0x30e06187590576 0x1cb215dc2f306d5 0xc044a140c38186 0x234619283230606)) (q (w 0x1924292822f0aa1 0x253615e89469287 0xda2061c0c30ed9 0x9941b3495185f2) (w 0x172432f868c86cf 0xbcc06d833692cb 0x215e179885692df 0xd924bac29b0dc5))) (q (q (w 0xa6c11f415b82b6 0x25543b349778542 0x18c431987870efe 0xbe439049558c5a) (w 0x129c3c0895506ce 0x169c3ea84bb094a 0x1b6c21286570b42 0x15243c2436780ca)) (q (w 0x1dec222895b0c62 0xed4085823b0072 0x256c3c244458322 0xe42a4877b0e43) (w 0x6143e9810b0476 0x11143c084c512aa 0x24ec49c86b50e0a 0x25443504445926a)))) (q (q (q (w 0x1cdc05c80b3027a 0x1114058893d0706 0x16242c5858d12ce 0x1d3c2d582070826) (w 0x1c442cf84250d4a 0x24ec49a893900ca 0x11163c186270ee6 0x131606880c90015)) (q (w 0x404382c27b048d 0x27e17d809f06d2 0x1c12028c0510d39 0xbec04f83690206) (w 0x1294253885b00a2 0xaf43ea83b50fa6 0x1ac41b384450b46 0x195c336866f084a))) (q (q (w 0x24d449c86af0d5a 0x1f6a028c7731276 0x14404fc47f0922 0x257408540518186) (w 0x16341b142fb85e6 0x1f54222c65706cf 0x215c33784250976 0x1d9c31982f312de)) (q (w 0x1ab63cc865712ae 0xdfc33784c10e6d 0x195c48a86ad0e0b 0x1f5425e81988d5b) (w 0x66642b896f05f6 0x6640c186b70df1 0xeb432b8425088a 0x255c3b3866f05e6))))) (q (q (q (q (w 0x73413f42fb8cae 0x216c091813f0d42 0x48e12f82b706d2 0x24dc09fc3950f0d) (w 0x48c42d895884bf 0x1bdc3b3825f056e 0x12f42d181990df6 0x1cdc3a784250306)) (q (w 0xbec1bf837d0cde 0x195c356878112aa 0x1cda091c799075a 0x48409e818382a6) (w 0x48c058865706ca 0x4864ab876705e6 0x66636b87130b85 0x48632b81210cdd))) (q (q (w 0x168c37d89690d4d 0x2e405984bd027a 0x19bc39b874f084a 0x48c090837f06fa) (w 0x14404f86570f32 0x56c1d840518186 0x146028872c813f 0xbb440b84450cd9)) (q (w 0x144059c6570eb2 0x1540ac40518e5a 0x48616d86b88187 0x1ef2028c0510ed9) (w 0xfc444841238a3a 0x56e20185e6827b 0x17a40fb82d30465 0x172c32085390aa2)))) (q (q (q (w 0x244212fc6270a3a 0x1d9c03082f300de 0x244092893f02b2 0x7dc00586c7098a) (w 0x256c26886fb0416 0x24b4336859f0b46 0x12fc26084bb0e6e 0x189c32b862d114a)) (q (w 0x18628e87bd0e9e 0x1a444ab879d04bd 0x25343b980610f0e 0x1ef43a7877b0cae) (w 0x1dca030c7850a3a 0x1e1a12fc74f1216 0x21244aa894911da 0x113c12f869504ff))) (q (q (w 0x14743de80610f02 0x1cb43c1877b0f0a 0x15942b7856b0ab6 0xf7420e406180a2) (w 0xbee44b878685b7 0x1e0434a844f04fd 0x97c1bf8737111a 0x1dec3c2851d0f7a)) (q (w 0x15ac2ad80610f06 0x195c02885650ade 0x186428874e80a3 0x1db402880b30e59) (w 0x2ce2c7860480a3 0x163409286c70df5 0x26c092c36306ca 0x14843de425f86ca)))))))) (q (q (q (q (q (q (q (w 0x100e10381c684ff 0x1eaa222c2b10465 0xdf41e8458f8b4e 0xafc43d46a785ba) (w 0xb7c22688ca857f 0xbd417b869c889b 0x37406c87a68d5b 0xc1c184800a81b3)) (q (w 0x1ade21e85ea81bb 0x1ae617e834d068d 0x42a363c5ff0ced 0x3ea05cc0310172) (w 0x5ac07c40a98152 0xbfc1bb83248daf 0xb94421471183f2 0x1eae0f483148e27))) (q (q (w 0x1ef634e86ed07d5 0x23d23e9c1810761 0xf423edc0d509a6 0xa41f1481785c2) (w 0x179c15385d29087 0x180c23642a78be2 0x120e06f848310f2 0x1f52424c5230c49)) (q (w 0xf5c40c485b8cb6 0x216e32c885a9123 0x3e2421c8430a6d 0x11cc0ba80f98142) (w 0x61c3e448cb88f2 0xa2c2cc82748f93 0x6c01282568b33 0xc6447783129223)))) (q (q (q (w 0xf6e1ed840091df 0x1bda49bc0b10631 0x6ac458493d8b42 0x238e4718310929b) (w 0x1a7440c80b50625 0x20624a8c6b10d4a 0xc641888955817a 0x256e05d831892b3)) (q (w 0xed24aec5fb0a5d 0x25a616189678326 0x19b421284bb0ded 0x195433749798cde) (w 0x23424bec4bb12f7 0x1ab419c48d18706 0x260635686b092ff 0x260e18083030015))) (q (q (w 0xfa423786030671 0x121e31e80df090e 0x85e10b82130f4d 0x261632985a30cd9) (w 0x42a4c3c2d90bd1 0x1c4281410b82f2 0x5dc346407180ea 0x1a3203ac5cb0c82)) (q (w 0x19b24c4c4e70d1e 0x15c4451495d92ba 0x231e0d488c69147 0x20ee46480751075) (w 0x8e011843507c5 0x14743df844511e1 0x262e0ce806c886b 0x15424c6c0e9022d))))) (q (q (q (q (w 0x94a4c7c5c70a46 0x23c24c8c2e306aa 0x262a4c9c5c70a46 0x166414a498b8356) (w 0x48e2b881228b33 0x1a824cac1e50589 0x77c4ca499783aa 0xc443008532932b)) (q (w 0x266605b83128a67 0x7540f488190d3a 0xa6c14c85489337 0x47c0b5811a933b) (w 0x1ff61a987fc933f 0xf62454c4c11151 0x19b244ac8950dd2 0x268e18889a18bfe))) (q (q (w 0x24f24d2c1e50b4e 0x24f633684bd0986 0x17fc17788230d42 0xc6418880b7017e) (w 0x208c40c893c934f 0x12f44bd493d8bfe 0x16942d086f712f7 0xc4c05b86a10e3e)) (q (w 0x269c0ea81e9127a 0x130405d88a08e3f 0x26a617088b0927b 0x238a3e1c2eb0f85) (w 0x19b24d5c5a703ca 0xc524d6c6530b42 0x26be0ef82f1016a 0x1f8a3f4c5af0fd1)))) (q (q (q (w 0x7223f1c62703ee 0x155a4d8c2ab055e 0x155e323857b07e2 0x26ce10181f10015) (w 0x2232434c30910d1 0x2ec39649b58ca2 0x94c0428256936f 0x46400d811c810b)) (q (w 0x26e6027811c8037 0x26ee183822f068d 0xd8c0dd82970f4d 0x12412d41938326) (w 0x26fe025825a937b 0xc8a2cac5950ba5 0xaac13949c18706 0x270e1bf893e8557))) (q (q (w 0x102c1f2c43307c9 0x271e1bc8326938b 0x96a3f2c3010fc9 0x272e02189c98406) (w 0x273631a85c10ced 0x102a4e7c1bd043d 0x962021c04307be 0x1412205c253003a)) (q (w 0x262a4e8c1870982 0x17a24e9c3d1072e 0x5cc1a349d58b3e 0xf541eb87a082e7) (w 0x27664d6897893af 0x21de2af851510ed 0x276e1bd812b02ad 0x277623180f708f9)))))) (q (q (q (q (q (w 0x8ac2a985d904a5 0xb8401f825a8bb3 0x277e3118472807f 0x101e23e840708ed) (w 0x26f2475c1fb11d5 0x181c29c49e185c2 0xaac1b749e38c26 0x4bc18680090836)) (q (w 0xdbc0e08272825f 0x157c29842ab8716 0x86424345318a2a 0xc4405f86bc8abf) (w 0x9bc1b746bd8626 0x33c0ff832893cb 0x279e25584f683ff 0x260601a80311301))) (q (q (w 0x264a47cc65f11f1 0x192c4ee49938aee 0x21a6325886893bb 0x1342090c3810241) (w 0x147449244d18b66 0x21ae28e886a924b 0x2622432c64b10c9 0x16044e549898c86)) (q (w 0x10e2c080429397 0x4ba475c2d711d5 0xbb4444412f8cce 0x10d62b984349113) (w 0x216241bc497106d 0x18fc24148598706 0x1e4631f87908907 0x197c4f4c6610839)))) (q (q (q (w 0x20de325883693d7 0x27b61ad8045022d 0x167247bc12d11ed 0x27be13785af0b8e) (w 0x17a2495c2111255 0x15b448049f18b9e 0x14940f6889a8adb 0x20b4196489b8616)) (q (w 0x1b2636481969203 0x14941ca83970465 0x27ce32085530a9e 0x27d60ee81cf0d41) (w 0x27624e3c0cd138d 0x255618c831112aa 0x16944fbc4bf0ce1 0x77c2ff831093f3))) (q (q (w 0x163a4fdc1df12aa 0x1b0407349fd8ac2 0xf8401540e78d6a 0xf862d685388057) (w 0xa02360c6650e39 0xa0629f85390862 0x1c62218c84707a1 0xd4084471980ca)) (q (w 0x167c418471d831e 0xc4413d866c908f 0x1b9a13dc2ed06d2 0x10b42f449ff8b6e) (w 0x167c3cc442d8bde 0x199c44c88109403 0x2062408c37b025a 0xbfc1934a03817e))))) (q (q (q (q (w 0x110e01b8442940b 0x1c022dcc5b90839 0x1672380c2910b6e 0xeac4d882b30512) (w 0x1b0433281711042 0x10743f588130a4e 0xdec185805d00aa 0xa2613580071022)) (q (w 0x16e21d5c3af0ee9 0x194440745278b62 0x20443e287008b63 0xdbc0b88289000e) (w 0x16e6185826b06f6 0x1dd60fa85270525 0x2274164c2d70591 0x226e113889a85af))) (q (q (w 0xcd244ec4230dc5 0x5522fac6010bea 0xa2438049b1886e 0x2044135847b140f) (w 0x902504c37b000e 0x1e0a120c2a10536 0x281a505c7470ad6 0x9ac1bd80071022)) (q (w 0x28361ce87c5140f 0x2240e5893702a1 0x107409485b70526 0x16e438086650f8a) (w 0x9ac003881106f6 0x17e419945b98512 0x204437343338676 0x1f14148433b800e)))) (q (q (q (w 0x107436081290676 0x1c408826b0512 0x212c3b1433b86f6 0x72c1d787770ef2) (w 0x204413582890eea 0x1b0615a837b000e 0x1b04373c5b70525 0xcec1bd826b0512)) (q (w 0x1f1447246c1940e 0x1dde13588e48ec7 0x1ddc15a83af0e85 0xdec144833b0d82) (w 0xa4c09489b08d83 0x22436081ed05ae 0xdec13582890eee 0x11ec47242d78676))) (q (q (w 0xdec135828905ae 0xe743b142d78676 0x9ac144833b05ae 0x7cc37342d786f6) (w 0xeac2d08916873b 0x19f425c84c90cd6 0x19dc123815512ee 0xad40e58089112e)) (q (w 0x194431c82930252 0x1d7c2db87630e02 0x1d443ae873d0eaa 0x1dd419d841f073a) (w 0x1c408826b0512 0x2834504889b06f6 0xc921d5c2d70b72 0x15ac39e441f86be))))))) (q (q (q (q (q (q (w 0x1dd41d5839d0eba 0x1c408826b0512 0x16e444d833b06f6 0xe8c3b142d785ae) (w 0x9ac144833b05ae 0xe6c036428986f6 0xbcc47f42d782e6 0xbdc06b83388677)) (q (w 0xe761a583248737 0xeae2bf82011321 0xce22dcc2c10fa9 0x86419d467d8126) (w 0x1b9e13b85ba8d83 0x222a380c0cd1385 0x7c14a474383f2 0x864199475583f6))) (q (q (w 0x1d7e4ce83ae8ebb 0x1d8e3138207110d 0xc9a3bac2c112cd 0xd1a3bbc2fd069a) (w 0xd34194477981d6 0x70c119481185fa 0x226e06688809117 0x1dda472c0cf0645)) (q (w 0x280c18c48ff819a 0x259e1e186ba926f 0x23fa437c62710dd 0x16c0ab49b18706) (w 0x6e43d34a0381a2 0x13602682508f4f 0x27ba503c46111ed 0x1892291c5230cca)))) (q (q (q (w 0x23412c44b38966 0x12bc09a49ef810e 0x223209ac15102b2 0x14743dc4a098be6) (w 0x167c29c47b983fa 0x141425184e0941b 0x283e2e5855089c3 0x8ca436c1d710d9)) (q (w 0x72c5064233837e 0x1d1c4fd8782941b 0x2846316878693f7 0x276209ec5770279) (w 0x228a4aac955132e 0xffa509c77f07e2 0x1d3c15a85b50d6e 0x15bc01c8875076a))) (q (q (w 0x15c450983e70ef6 0x28443c288a30b96 0x64424786310c5e 0x1e043b9874713f6) (w 0x172c2bb85e68323 0x17c441c85e68d6f 0xfcc451878a9073 0x1e263db87888f17)) (q (w 0x14224fdc6310efd 0x27ec273849311be 0x284e2f9868f089e 0x18bc2fc878b0f11) (w 0x113420e47898c62 0x197c33088ad0e9e 0x15bc01c898910da 0x1e143b3877b0b96))))) (q (q (q (q (w 0x1e2e34786330c5e 0x1e223dbc7b70f05 0x6445088a130f16 0x172c4c441918ee6) (w 0x6460c887468f13 0xfc42e5857713e5 0x6441ca87668f17 0x14420c8ca110c66)) (q (w 0x108c1fd486d8926 0x8ac20580dc93e7 0xc44506866c8817 0x1d9a506c5f30bf2) (w 0x14745074a138c66 0x25543c18a158aea 0x8ac45380bd016a 0x28440c885f30c56))) (q (q (w 0x1e0431787851426 0x239e4738988914f 0x25562bc85cb0aa5 0x20cc2a84a1787e6) (w 0x15e447348338ab2 0x64445389fb11cf 0x64411585cb0c56 0x172c47341919422)) (q (w 0x6460c88a12914f 0x644473c62f0f09 0x25d62c489748323 0x46c044802504a1) (w 0x45a509c0410036 0xd1c20589110112 0x102e02083530456 0x64a023c04700d9)))) (q (q (q (w 0xf408f41818302 0x89440141938196 0x8be11785549007 0x24462f3808d0bd1) (w 0xb7e16f81a70e2d 0x23e238bc7130f25 0x69c03648f984de 0x3c4022806c9433)) (q (w 0x281a50dc119023e 0x13b43464a0789da 0x15e44c34a1d8cc2 0x6c40d0806c930f) (w 0x288617385f0943f 0xf8a511c4531191 0x6443964a25800e 0x14742b88a0c944f))) (q (q (w 0x17ac21e83fa941b 0x167c0e387c507a6 0x1f1c33681cb0e9e 0x122c2e585710622) (w 0x1dec1f384ef0ade 0x183441b886508ee 0x1d9c3c080f3141a 0x17cc2fc862b13f6)) (q (w 0xfee5138a110c66 0xfec506c5f90f6d 0x1b0c30d878887f7 0x28444fd84e701e6) (w 0x18cc51383fb0ece 0x284409e849e87f7 0x4f628e89fb07f6 0x163441583690ed9)))))) (q (q (q (q (q (w 0x12ec25f8095082a 0x1d3c39b80c10972 0x19b433781dd039e 0x2c418887c71412) (w 0x17cc2fc87810626 0x1d9c09e852b0322 0x1cb209eca0d0c66 0xfec4fd813d092a)) (q (w 0x9c29e413d8322 0x60604a8180804f 0x1ff41fdc1cb0f49 0x1c5a361c04b0af6) (w 0x285a38bc00b0082 0x28441cf876f0d86 0x1d2411581910e5e 0x1d1a361c631027a))) (q (q (w 0x18ac50a413d827a 0x6414747899422 0x19b413a81cb0b3e 0xe7c1d282e50622) (w 0x15a44d588ad0e46 0x263c2ab89430e56 0x1e2439885cb0af2 0x6442f985f90c56)) (q (w 0x4f411586c31422 0xe9c18387168033 0x3cc1a98869068e 0x1b0c508862b0032) (w 0x18cc3b3813d0456 0x1494117401991ce 0x6464af825e827b 0x8be06280cb0015)))) (q (q (q (w 0x11f212fc6491375 0x16c005427589e6 0x155e49b8310851f 0x19da2f9c2f11331) (w 0x242c3a345f98ca2 0x16c62d8877e8c57 0x1cda361c845022d 0x1c8e1d887178316)) (q (w 0x1cae06380cf0015 0x1cc60fb820b0015 0x4d609a817102a1 0x177e2f085df011d) (w 0x1e2609588cd00d9 0x1b223fec2c10769 0x20ae1d783b10586 0x16d4473c7c50529))) (q (q (w 0x225c27e83b0926f 0x1ae24a1c781114a 0x1bd423e46b9923e 0x286248fc4590bfa) (w 0x69c08b495f8336 0x6041d7498f808a 0xbb432e83650762 0xbb418983110026)) (q (w 0x26662fe86788303 0x263c08b819b00d9 0x11aa065c0410196 0x33c194419b9332) (w 0x1dc15c86c89333 0x9424d5c3b1075e 0xd4c36149bb8e26 0x27ee1a182588d87))))) (q (q (q (q (w 0x28260f682c904a1 0x117622e809308dd 0x1d3a506c43d0a09 0x1e42814a119216) (w 0x285e0ef87a4942b 0x46c08c80830fcd 0x27f250cc64b01e6 0x114c20749fd8a2a)) (q (w 0x11c41f4877a944f 0x66e1f4819a88e3 0x28a617782f10181 0x11a250ac0771429) (w 0x1594480875d0bea 0x6fc22244698432 0xeca0dfc5550a9e 0x277a1d9c2c30312))) (q (q (w 0x7cc40344458c2e 0xa6c36383348c2f 0x86447946c78532 0x4ac4f2841c900f) (w 0xbfc4e348f3861a 0xc361868464938f 0x4c2232c0cf1251 0xf7c2a0413182e2)) (q (w 0x277e05887a29253 0x1b8c38d84410d51 0x4c41b744418b86 0x1c6e3ed86788263) (w 0x1f6e40c81d30621 0x28ae1ac82010649 0x1f84005879511c9 0xc8a472c3590fca)))) (q (q (q (w 0x266c2ab4a2d83f2 0xca24cdc6b10d4a 0x1e9a517c303018e 0xec43f680770532) (w 0x1dd435847a7875e 0x85a3bac1d30d3a 0x82c1914037806e 0x1e9a10bc00b019e)) (q (w 0x1c36009870d0126 0x1f4c4c285b9075d 0x1fb606689c08f4f 0x19e24e0c48f0e59) (w 0x105226ac65b09aa 0x16e2518c1df03ae 0xaf42b645b9930a 0x26ee0b989ba8adb))) (q (q (w 0x17b2156c2ad0f65 0x16843354a0d941a 0xe42b782469467 0x118c07b8476946b) (w 0x28de2da85f081ef 0xc9249bc209126d 0x206a51cc377040e 0x24ac33b481b83ee)) (q (w 0x634358492b8676 0x16e615c85b89477 0x1caa51ec1f90fd9 0x192c0798a190fe6) (w 0x2092395c2fd092a 0x11408f4a3f8b3e 0x29061128252823f 0x160c38989bd00d9))))))))) (q (q (q (q (q (q (q (q (w 0x3d409380ae937b 0x26f4114825281eb 0x20aa093c5830e26 0x20ae49c83b102be) (w 0x23ce47986650839 0x882521c0390489 0x76c4254a45837a 0x5f451d484b857a)) (q (w 0x23de26388f69477 0x19e2427c64b109d 0xd6451e482b9056 0x291e3568336947b) (w 0x942524c2f10625 0xaa44454a4b808a 0x222e1ab889a8553 0x4f23a1c37d0e85))) (q (q (w 0x190c50e413d8c92 0x206e313881a9137 0x27b207bc64b01ed 0xe0c50149ed8362) (w 0x1ee62b887b89407 0x23ca0ffc35903fd 0xddc30b48f386f6 0x21de31d88768c2f)) (q (w 0x28e250ec6271455 0xc2407a4a2b8c4e 0x10c6348843081eb 0x1032442c0191109) (w 0x190c453440d892e 0x15862b08806914f 0x1762028c23900a1 0xdec3c445d98af2)))) (q (q (q (w 0x11c631d84708f13 0x247a395c34d0e55 0x18dc23445f78bee 0x18de17f8a2a88d3) (w 0x1582206c57b0819 0xc1416b45618c7a 0xc16324840a85af 0x1dd213dc65704f5)) (q (w 0x20b419b440b83c6 0x240a3bac16302c2 0xca2013c32b004e 0x492403c0cf0416) (w 0x27344e74125884a 0xda48fc36310ee 0xa400540338066 0x21ac29b813d0053))) (q (q (w 0xf8201bc51d0ae2 0xa24262413d8a3e 0x128c22d846a87c3 0x197438d87c088b7) (w 0x25ec17881ea8a3f 0x7941898831135a 0x1d8a38dc1d503d2 0x23ba4e7c289098a)) (q (w 0x23be4ac89f5016a 0x151a495c6391255 0x111a28cc5890a32 0x1bea223c6af0dfa) (w 0x1be237ec5a90b46 0x20c44528985084a 0x28e625d86fc9457 0x229421284a312e9))))) (q (q (q (q (w 0x29c25b49759062 0xe42b640a788fa 0x120e26b84828adb 0xcdc10e821b10f5) (w 0x12c3ff421d866a 0x250e3168942949b 0x24c416286cb032d 0xebc1d8829b00ee)) (q (w 0x1b1c36e41978cee 0xebc1d8818902f6 0x5ec3ea41898c5a 0xec449c897b0b4a) (w 0xecc328866d135a 0x1fe43c142c58f06 0x21dc17c821e8d8f 0x261a10fc9cd123e))) (q (q (w 0x181c16b45d98bb2 0x8443b6806f0e22 0x273443b821f0d52 0x1dec1f985d90f0a) (w 0x1dfc3a381f90ece 0x1b4c31686770b7a 0x12f437d889709ba 0x22942cf85a50b42)) (q (w 0x1dfc328862d0cda 0xd642c18a4c843f 0x1d9c395821e89bb 0x1d1c1ac84dd0312) (w 0x50438d41898e9e 0x1d641d889a7114a 0xb143c186c70312 0x20aa0a0c72d1286)))) (q (q (q (w 0x250c0a084f90ca2 0x18b40cb41898c5a 0x5044a184f90d8e 0x1a820a0c6510312) (w 0x78c18c41898fb6 0x87e4218538832f 0xb1602d820511cd 0x17664ed805d11e5)) (q (w 0x49a365c66513c9 0x88c0e441278696 0x1b4e024808e8447 0x98617c8261105d) (w 0xcaa17cc5a90ce1 0x15bc52147118416 0x1cae2db82c48e37 0x1eba369c7130da5))) (q (q (w 0x10723edc19f0992 0x1ebc26387db0b92 0x13244a7419f833e 0x1a342e4841d0fb7) (w 0x252424e850c9057 0x247e46f80509087 0xe724a1c84500a1 0x1eba1cec2fd03f2)) (q (w 0x208a3d7c82b098e 0x139c436482b8972 0x29a436c68f089e 0x1d82053c46109da) (w 0xfd2276c2eb05da 0x11f2203c47d080e 0x217222cc0d508b2 0x27bc2f7494988a6)))))) (q (q (q (q (q (w 0x253e2e585790e26 0x55e0ab807d02a5 0x1b247bc4e311ed 0x28b24edc7b300aa) (w 0x7a44cb49e58696 0xc4c05a8188932f 0x17fc25f86f7145b 0x19544c2866d0ce2)) (q (w 0x268418980bd0cda 0x1bdc25d866e9343 0x9f418889590bfe 0x28b2526c5a90b46) (w 0x19544bc4a2d9032 0x169c3c14a4f8dee 0x2684526894694a3 0x255611589549343))) (q (q (w 0x1cda3d1c0bb0f45 0x1b40cf8a4d90ce 0x139c4c483a10746 0x134c3d7419f8cc6) (w 0xe841d1879100da 0x9a3d7c77f0cc6 0x15fc29e813d05b6 0x108c37c40278402)) (q (w 0x19c4336852f0caa 0x1e0c528855d0a2a 0x190447b8785004e 0x1e043d786130c2a) (w 0xde43a7898505fe 0x248c42140278e6e 0x19c433684b90bfa 0x614013862714a2)))) (q (q (q (w 0x37c24483b102f2 0x1d3c07e819f0efe 0x9e3c087670c66 0xfd433084c7014d) (w 0x5e43ed886d083a 0x259443383b10e6e 0x84432184e7114e 0xbcc43c83350efe)) (q (w 0x18cc07e80270eda 0x9e3d887810ece 0x29e2cf87a914a1 0xcdc1d880ff0625) (w 0x1d9c0cfc2eb0c66 0x19b2013c0270eb2 0xe7c3b68657014e 0x9c3a7834b115a))) (q (q (w 0x129c2d486f8814f 0x9ec3fa88890cda 0x1db216dc9850cae 0x13e416d8489873e) (w 0x26843c042db8e9e 0x9c053875905b6 0xeba013c96b0e9e 0x78c4ac40a78572)) (q (w 0x6343fe42db945a 0x1c6638c85c48c27 0x18c41f485630a95 0x1ea62be8a268c63) (w 0x1ebe100857f04b5 0xebc14b82790db9 0x195c3368363013e 0x1f6e32f884884f3))))) (q (q (q (q (w 0x195c3a5880d0ee1 0x169c426474b8cde 0x1ff62b5877183b6 0x6fa061c3830185) (w 0x12e43a548438c82 0x7c07d89ec9093 0x15e441f486d800a 0x15fc51b483f8c8a)) (q (w 0x229e1128a089113 0x11b423580e31235 0x83c063811688db 0x3a6002800901d2) (w 0x83e20b841b0b75 0x15e447bc641141d 0xd8c14f86769237 0x20d641a88ac853f))) (q (q (w 0x16c501816902b1 0x20520b4c383058a 0x262a40ac2fd0696 0x12fc37b49238716) (w 0x19e24b5c9850ce2 0x10524c4c36502c6 0x19b433784250a32 0x19dc4ba83ae8a33)) (q (w 0x25d6328862d112e 0x1cda4c5c4530bdd 0x194c51949a1898a 0x283e2b38a429413) (w 0x7960e581e50e99 0x19da3a6c6570c09 0x4c4a84a278cba 0x28b6276831092a3)))) (q (q (q (w 0x28608680a10dad 0x43600381f70501 0x19dc04981b90d7d 0x4c3e0833b105e) (w 0x2540014093853e 0xd9433b85930376 0x6e614f8013105e 0x26e2140c1b107a1)) (q (w 0x6c43f5429f8036 0x3b423c46bf87a2 0x80c01f40ed88c6 0xbb432e8604807f) (w 0x160449446d78032 0x217e28e885e905f 0x14b4252c4a50c09 0x24a633684250df2))) (q (q (w 0xbb400c87f5135a 0x15ec12b49b98cae 0x2d4524457b8096 0x73c1778310816b) (w 0x1f6e32087da9467 0x91a51bc5f50c61 0x63c01a850500f2 0x290e4bb8676806b)) (q (w 0x19b24acc99712b1 0x107251cc66f1472 0x992524c5ad0b66 0x4920ccc2130332) (w 0x19bc04d84a70276 0xd9404f83b10cda 0x195c1798633066e 0x89452588ac813f))))))) (q (q (q (q (q (q (w 0x3ac35c412586a6 0x169c4ae413b8012 0xe4450f81168d73 0x3ac063804b12bb) (w 0x26a41e84a4b8692 0x294e2cf86f294a3 0xefc2f6838b0ba5 0x295e32e867894ab)) (q (w 0x19aa047c01d011d 0xcaa52cc6550976 0x2f40cb4a5b819e 0x29761768368832f) (w 0x25224e4c0411391 0x1a42c185ef0b2a 0xb9c3f5459588a6 0x11ee23d83d094bf))) (q (q (w 0x96a530c9970ded 0x287a531c04b06b6 0x82429f4a658722 0x6e632e81b88413) (w 0x174a049c65d0125 0x26e41884a678566 0xb344f849b985da 0x36c0bf8104859b)) (q (w 0x1eae05e87aa820b 0x90a474c03911d1 0xec2039c23f00e6 0x15fc2f8415d82ba) (w 0x16b42f349f185c6 0x19362a1864c94d3 0x1e122b8c5710f09 0x150c1fa47938f26)))) (q (q (q (w 0x174e2a185d287eb 0x1e121fbc54307ed 0x150c294451d8a3a 0x172e2e587848a53) (w 0x1e122a7c54f0f09 0x15443c245558aaa 0x154e2a987848aa3 0x8da2acc5590f09)) (q (w 0x150c11a42378a86 0x5162a18144846b 0x1e122bbc5770f09 0x19243c245738ae6) (w 0x16162a185848c93 0x1e122bac5750f09 0x191c3c245798af2 0x190632087848c8f))) (q (q (w 0x1e12115c22b0f09 0x171c3c245258a4a 0x17462e887848b8f 0x1e122a6c54d0f09) (w 0xfc43c245cd8b9a 0x89e113878487e3 0x1e12118c2310f09 0x1fec3c2422d845a)) (q (w 0x1efe3df87848ff7 0x1e12464c8c90f09 0x235c3c2453b8a76 0x2496492878491af) (w 0x1e12451c8a30f09 0x21ac3c2407580ea 0x264e4c9878490d7 0x1e1221ac4350f09))))) (q (q (q (q (w 0x20ec3c248f191e2 0xa9e2a182a69077 0x1e12091c1230f09 0x20743c24837906e) (w 0x148e2918784903b 0x1e12419c8330f09 0x10343c24305860a 0x1e2e3c58784881b)) (q (w 0x1e1235bc6b70f09 0x150c3c748019002 0x1ee63dc87848f1f 0x1e124c3c9870f09) (w 0x23e43c24a239446 0x5be0b7878491f3 0x1e1212fc25f0f09 0xdc3c241bf837e))) (q (q (w 0x24ae4958784806f 0x1e124aac9550f09 0x150c203494f929e 0x23de47b8784880f) (w 0x1e1248dc91b0f09 0x15ec3c2483f907e 0x1f6e3ed87848af7 0x1e1242fc85f0f09)) (q (w 0x150c09d47859086 0x210e2a18a548277 0x299a2cac5430b29 0x16b42e945438a86) (w 0x3cc24a827494ab 0x140213ac64b10ca 0x2542280c4d91262 0x74c189893b014e)))) (q (q (q (w 0x184e30982ed0622 0x6a28dc3eb0a35 0x219606e80f306a2 0x19c24a8c1d71345) (w 0xa240984a678982 0x22aa098c00904d6 0x9c41114a6b85c2 0x68416542238616)) (q (w 0x1c320d0c47b0d7e 0x3bc036415d82ba 0x3cc340883284e3 0x19041158353068e) (w 0x241a340c60f0c16 0x114458470d86a2 0x1c36532870c9067 0x204c15288ad0751))) (q (q (w 0x1a342f4891102ee 0x241e2e585790753 0x1a32536c17b0761 0xbf44034a6f8b96) (w 0x33c3884807869a 0x29c6322813a8e23 0x296a539c3f101d9 0x3bc14f4a5b840a)) (q (w 0x15c428e88f694eb 0x224e1ad889291ef 0x96a53bc9ed1161 0x257c08b4a79808a) (w 0x14e4151823294f7 0x8ce47b851d11ae 0xe5c03a883d1075 0x1afa41dc6610547)))))) (q (q (q (q (q (w 0x6c44054a7d86e2 0x6c408f4a7f8862 0x2a06179874c823f 0x1562429c58110a5) (w 0x89c48d45598b7a 0x15e44c845258a4a 0x1d7248dc1ef044e 0x16f42fc4a8381be)) (q (w 0x26461088990950b 0x2a1e100884710bd 0x26fa3bcc3090ef1 0x57419b49bf8b06) (w 0xbac00c887d0626 0x23ee47d881282bb 0x55e0ab880502a5 0x20164a48a3f1445))) (q (q (w 0x11ea3c9c8330f25 0x11924a4c3731246 0x77c4d3446586ae 0x1ade22486b69447) (w 0x22520d0c3730341 0xc6400a82ef05e2 0x268c2d285330622 0x29865308414947f)) (q (w 0x10fe21f84bf0a09 0x224a28bc4910a2d 0x15bc28b489385c6 0x6be0d787808a2f) (w 0x1e02349c6930f01 0x6b43c046958d2a 0x1a3e3478780835b 0x1e02264c4c90f01)))) (q (q (q (w 0x139c3c0444b8896 0x138e271878089cf 0x1e02272c4e50f01 0x13a43c044eb89d6) (w 0x113e227878089d3 0x1e02228c4510f01 0x124c3c0445588aa 0x125624a87808927)) (q (w 0x1e02283c5070f01 0x131c3c041b5836a 0x6960d28780898f 0x1e020d1c1a30f01) (w 0x6cc3c041b7836e 0x144e28987808367 0x1e02284c5090f01 0x143c3c0450d8a1a))) (q (q (w 0x142e28587808a1f 0x1332288c5110f01 0x13e427a44cd89f2 0x13c627c84f089eb) (w 0x115a279c4f909e5 0x13e4265445789f2 0x127e27c849e8997 0x1a5a24dc4f90935)) (q (w 0x15fc46a44f989f2 0x1e061a78a508d2f 0x289a46ac63914ad 0x6c45354a278c72) (w 0x295e24b8a7294a3 0x224a08fc35b023d 0x19c36948938b06 0x1e4e1ad87928da7))))) (q (q (q (q (w 0x253a3bac6390ee9 0x159c474494f80ce 0x262632e898891d3 0x11b2119c5710465) (w 0x18d40cd446d8c7e 0x147e31c851e8337 0x24a10ec63d0439 0x6d428940938c72)) (q (w 0x17342f7463f8932 0x17c22e6c06d107a 0x20f445d4a6b889e 0x11c228840e94e7) (w 0x114624b84e900da 0x14f2544c201145d 0x124c204453d8ae2 0x284194440987e2))) (q (q (w 0x148448141118222 0xd5401f8085046e 0x189c4058397072a 0x1254239403f8402) (w 0x12c42594a8b89ce 0xe0c3f488588963 0xe4c16544b383e6 0x25364a6885987a2)) (q (w 0x152a285c4e50a15 0x22c2198c6010662 0x8ac0b74a8d836e 0x14004820c82df) (w 0x1d641008746800b 0x8363fa876c8013 0x2c0a3820511b1 0xa2447986cd0d96)))) (q (q (q (w 0x236617f8379083a 0x128c0af82c30fa9 0x57e44b83af0762 0xb0e1ec86eb0ded) (w 0x16cc1f9889b0839 0x1e142e583d98b5a 0x1bae28e86910466 0x29a23c2c64114dd)) (q (w 0xdfc48748f38b8e 0x6dc0d285cc921f 0x12d427945cd8d2a 0x29be031828494d3) (w 0x11c45a81a30a15 0x103c1ee822d083a 0xfc420487bf086a 0x126422789930c8e))) (q (q (w 0x19c53a422d8aee 0x436290810c8813 0xfc423a823108a1 0x8b424c80f30f7e) (w 0x8c60bb84f6845b 0x1a5428985110956 0x8b424c844f036a 0x140e08028845b)) (q (w 0x16b4332859d0a46 0x14742e3813d1082 0x7064ba8772800b 0x199c20e440f8aca) (w 0x4b40ab44518cca 0x1fe43a741578cce 0x10942c484148a17 0x167638a85c2882b)))))))) (q (q (q (q (q (q (q (w 0x54c0ac812b051d 0x22414541538512 0x1b2147c37b0d9a 0x10cc13482830106) (w 0xa3c04482950516 0x814501805b0252 0x55c0a985d90016 0xa241bd82ff098a)) (q (w 0x54e324816e8113 0xbc430280990625 0x55e00c89970a5a 0xdcc23d81b70fd5) (w 0x1a2c38985ee82df 0x6cc288426989d6 0x2224013872d0932 0x113c3a3871300da))) (q (q (w 0x1c4c315874e8507 0x12412a428f8f8a 0x9561b38a308093 0xd4c12d80451159) (w 0x11ee2c18a6a86cf 0x27a22e1c7990ed9 0x22b43468965089a 0x22340da45c78c8a)) (q (w 0x199622a85ec8bb3 0x1cda366c4551161 0x6d40d48841911e 0x1c443f1800a9407) (w 0xbfc1b883570fc2 0x76415b82be9463 0xe44748a0f120a 0x24243b642b78432)))) (q (q (q (w 0x115442142bf9462 0x2c4246838f0fd6 0x18dc443826f0e6e 0xa34484876d139e) (w 0xad43a7837d0b6a 0x23a450782b70396 0x8642b282bf0e5a 0xafe46787590ef6)) (q (w 0x2c419581cb11d1 0xdc4518872d020e 0xbac17987590eda 0x18bc15f833905d2) (w 0x1d62083c77b0432 0x41e0838627119e 0xce215fc4550a21 0x275c17b8605013a))) (q (q (w 0x226c3c386510b7e 0x27fc0e8852f0942 0x1d3c16e85e90b3e 0x18bc2b0858f0b7a) (w 0x16143bd82190aca 0x41c3c185150472 0x167c3f585c2820f 0x74622985830bd2)) (q (w 0x1afc46388410ed9 0x1ec4263448d86b6 0xec427e8a2a8b1f 0x13f631688a5112e) (w 0x19843c287b109c5 0xa4c21b88d88d7f 0x4ac02a800b040a 0x1992420c3770112))))) (q (q (q (q (w 0x1cdc3d6879b13fe 0xe3c1b687731082 0xddc33182ff0262 0x27fc4734665896a) (w 0x1a2c33288129083 0x210e26989728ccb 0x18e447646658cca 0xe3c3c383890ece)) (q (w 0x6940db806c918f 0x12ac044872291b3 0x2332473c77309e6 0x1f142f648cd898a) (w 0x204c4668722920b 0x239c331836f04d6 0x5dc3b982ff06ee 0x1dcc4228665118e))) (q (q (w 0x11344094845918e 0x210c34584e3083a 0xddc33286cb108a 0x163c396466585fe) (w 0xddc0fc8a3d1082 0x2241c787730746 0x23322c7c81300aa 0x23f41af836d12be)) (q (w 0xf8414483770646 0x21063d8872c86db 0x2c3c481ad034e 0xf842c7836d040a) (w 0xe7c40983a10512 0xe3c3b983a30f8a 0xcb4415850e86db 0xec40bc818b08aa)))) (q (q (q (w 0x28c0a2836e8b1f 0x114287832304a2 0x62c396845506b2 0xec417f8179030a) (w 0x1cdc2c7874703f2 0x1f143b9876706da 0xe8c409838f073e 0xddc33186650f0a)) (q (w 0x5041f08a4c8147 0xbfc19e8637064e 0x28c3c383770c0e 0x51605184670c9a) (w 0x23940c5c8670e59 0x44c08a850c867b 0x229425c833d06be 0xc941f08737136a))) (q (q (w 0xeb433282ff110e 0x5143bf864b06ee 0x44e05187870c0e 0x27340b289810485) (w 0x864480875d065a 0x7e40a08a0b0e8e 0x194408981cb040e 0x5143bf864b0ece)) (q (w 0x107a089c0a30f0e 0x4c4005820514b6 0x11f430d846108c6 0x1dfc19880d507ce) (w 0x1d9c234832d0eba 0x103c31682ff06ee 0x1cda08ac747075a 0xc941f0834d0316)))))) (q (q (q (q (q (w 0x51617f8377110e 0x3dc4ee849307e9 0x169426d89170efe 0x1e0c0a08825126a) (w 0x81410381f30016 0x16fc08a81450396 0x273431689710cee 0x1cda07bc6510e8e)) (q (w 0x7e444383e1067a 0x44c332837701ee 0x22207bc0a30f0e 0x44e0a08a4d117a) (w 0x28c3c380f70c4e 0x1e1c091811281ef 0x68207bc0f70146 0x1e24005411386ae))) (q (q (w 0x248c1c6838b058a 0xf8425c866b0b3e 0x19441bb82890112 0x3dc3b980a30f0e) (w 0x11542de8904822b 0x5161c687eb0cee 0x61c24785bd1419 0x130416e81450cee)) (q (w 0x18e42cf8651028a 0x28c3c383890ece 0x3dc3b981130e5a 0x1e1a07bc1150e6e) (w 0x28c07b81139062 0x253207bc5c30147 0x21ca08ac3830692 0x15a4505877b05b2)))) (q (q (q (w 0xf743bd41458a56 0x81c43584030ac6 0x5160a287830c4e 0x17a0b2c2ad0521) (w 0x1a9c00f807d0292 0x7e41aa8743052a 0x5b202fc2dd06fa 0x1f614a828d00fa)) (q (w 0x282a0b6c5cb130d 0x156c091814500be 0x1e1a02fc0f70b3e 0x17a446b85bd0cee) (w 0xd5c50186a6828b 0x5142bb89610e5a 0x195c07b859f05ba 0x10020c3c0a30eda))) (q (q (w 0x91c3bd807907ae 0x1e0c0a281e10aee 0x2914017812305ba 0x1b6436d86cf00ca) (w 0xa742c6800304ca 0xd940b0809b037a 0x195c2cf827706c6 0x17c0c38335066e)) (q (w 0x18cc07b809f0ee6 0xe051876d05e6 0x7e4017c32d0e8d 0xc051876d05e6) (w 0x1a9c1aa802e80bf 0xbcc07b859f00fa 0x17c00180a30eda 0x27c3b9400385ba))))) (q (q (q (q (w 0x28c3b6800300bf 0xdf402f40038ece 0x28c3b687670006 0x1144a582508007) (w 0x16f428a8787115a 0x22242f687830282 0x158c16c872d0c5e 0x1a5c40383e280bf)) (q (w 0x22b43c381410c4e 0x1cb426e844b08aa 0x22b43c3407990ce 0xfa426f867500fb) (w 0x1c2c4d685890a32 0x24e41d986b50faa 0x9dc22a80790e8e 0x25ec536888f0006))) (q (q (w 0x19bc21283830e6e 0x195c317877b0ac6 0x61e07b80a30eda 0x1cb411d80b907b5) (w 0x5e423f8495076a 0x1e1c273850f0a12 0xfa43bf84df0cea 0x16242c585190a92)) (q (w 0x1f5438586e9135a 0xecc35a86af088e 0x12e44bd8a6d1272 0x2e632b866f084a) (w 0x7e41a5886700bd 0x223c0c380b90e8e 0x1db413b877b0ac6 0xc07b859f0146)))) (q (q (q (w 0x2e61c187370c5e 0x1f120c3c2d910b9 0x15f42f882a7074e 0x1bec2c389ad0f06) (w 0x25ec33786a9084a 0x1d1c53689390766 0x195c07b859f030e 0x1cdc051876d0006)) (q (w 0x113a0c3c0b90706 0x1cdc05c8187111e 0x2e6051876d0706 0x94c03581c30b35) (w 0x160c093828d0bd2 0x28c0fc834b05b2 0x49e00180f70b3e 0x21bc2be827f0989))) (q (q (w 0x1f544d68783030f 0x25a425d87370fa6 0x19bc49c844f111e 0xd343f641bd8cae) (w 0x128415a84b28387 0x24d40bc87d5076a 0x70c39680511276 0x250a11dc93903e6)) (q (w 0x181c09d427f8972 0x5a4005827f11fe 0x1e0c2d0823b098a 0x109425c859f030e) (w 0x1d1c07b86570cde 0xc17e80b9024e 0xa9a0c3c0a30eda 0x81c2be87cf115a))))))) (q (q (q (q (q (q (w 0x1f542c389ad0f06 0x1cdc53683b312f6 0x19bc21281bd030e 0x167c09387471272) (w 0xc17e865701ee 0x49e05c80a30eda 0x81c192834d0315 0x1f544d687830c4e)) (q (w 0xbf453683b312f6 0x109449c80030172 0x28c3b686570cde 0xe4085418781ee) (w 0x2c4396805112c2 0xbf4313886f1362 0x364073410b8ef6 0x90c08483d7042a))) (q (q (w 0x24d401c81790fba 0x1440e5893b12c2 0xcbc3bb832b0e5a 0x24e43bd856305fa) (w 0x181c09d827e81b3 0x5a4005809101b2 0x1e0c2d0823b098a 0x10940c387370216)) (q (w 0x167c11c866f0972 0x1db4001865701ee 0x24609380b90146 0x131402a82250099) (w 0x1cb4526834b03f2 0x10bc22b8078809b 0x28f402f87370102 0x49c3bd804d01fa)))) (q (q (q (w 0xa544f287550696 0x7e405c800305b2 0x3dc2cf80910e8e 0x15e416c8252809b) (w 0x17e0fc834b0456 0x22b203cc9750f0d 0x13ac482809188aa 0x1e42e585c7111a)) (q (w 0x1db432b80f70b3e 0x1cdc02680030146 0x1adc4f583a88173 0x153a06cc5cb0aee) (w 0x1b430c84ef07e6 0x172c16683a91222 0x26c413f866e81cf 0x1d1c05c86570c12))) (q (q (w 0xc051876d00be 0x56202fc773009a 0x106c13684cb098a 0x115404589db0522) (w 0x24141d28081089a 0x17c03a87c5115a 0x167c05180790b96 0xe0c026800301ee)) (q (w 0x6da026c7730172 0x1cdc42c88b1111e 0x1341be81150692 0xe051876d0006) (w 0x13645881b70f01 0x11ba02fc8770f05 0x17f432a89d701c2 0x169c297866d135a))))) (q (q (q (q (w 0x12142ae85150c5e 0x1d3c02f821b07d2 0x17e3c187670006 0x66a03cc7f90f0d) (w 0x142a045c48509ae 0x1cb2051c7830006 0xd2c1a687470ada 0x58c13187188173)) (q (w 0x180c2fe836506c6 0x11c4237806f0542 0x1db406a88ad0a8e 0x21dc108839f068e) (w 0xfe42ae85150c5e 0x1e1c32283e9090a 0x1e0c001874f0172 0x2e602f80a305fa))) (q (q (w 0x1e1c05c83950ee5 0x1e1a02fc05f0146 0x195c24440b98146 0x169c3fc866d0f0e) (w 0x3de3c180030e9e 0x1d3c3fc80270f0d 0x44421585108213 0x111423a8795083a)) (q (w 0x139c07688b512ca 0x1d2a085c643092a 0x12e408584cd06f2 0x3f40a087870006) (w 0xf543d3410b91ca 0x169c0538a590a5e 0x44208ac55d0a2a 0x111423a850d0f2a)))) (q (q (q (w 0x45424a84e701da 0x1d3c42587470216 0x1d9c1fc83f50006 0x1e1c321878301ee) (w 0x17c3bf80fd0282 0xf543d38a8a81db 0x29c336852f0caa 0x190c076860d0b4e)) (q (w 0x145407e81410f0e 0x17c3bf80030e9e 0x1e0c2ae83f907ea 0x3b4084872c81db) (w 0xc3a7884b0e8e 0x3b607b87670f06 0x170a084c06f0439 0x169c41281cb0d76))) (q (q (w 0x1d1c1aa80030e9e 0xfe402f877f020e 0x1d9c3c180ed0ee6 0x141c23e410b81ee) (w 0xf4419188cb0142 0xbcc084880a8143 0xdc43fc876d0f0e 0xd5417183f50142)) (q (w 0x17c3bf81070e8e 0x181c076877307f2 0x14c40f381cb0c1a 0x1d9c396810b0b4e) (w 0xc3a7878301ee 0x22043e487368143 0x127c23988cb09a6 0x169c29881cb0142)))))) (q (q (q (q (q (w 0x124408586070c1a 0x1e0c001874f0e5a 0x41c3a3835507ea 0x17c3bf80f70ece) (w 0x286076877307f2 0x1db432b87050919 0x2841aa82e314fa 0x3b43b981070e8e)) (q (w 0x17c3bf80f70ece 0x139c17d410987f2 0x2124286410b89a6 0x12540da862f0216) (w 0xd540508a7d0212 0x1dcc083874705c6 0x1dfc07b876701da 0x17e00183f900be))) (q (q (w 0x2862c182e31175 0x1d1c00189fd0e9d 0x144c28884ab0142 0x1dec24c844f036a) (w 0x2032050c78300be 0xc3a785130972 0x1dec22784990f06 0x160c41440ed80be)) (q (w 0x3dc43a874681ef 0x5e40d181b300da 0x1dcc0a0878701da 0xc3a7844f0142) (w 0x28607e805f0ef6 0xc3a789fd0f05 0x1b40e5880481db 0x12c38980f704b6)))) (q (q (q (w 0x3b43a3858306b2 0x3de02f877b0f06 0x202412c83a7046d 0x12c1ac858300d6) (w 0x3a40bc83b48213 0xad402583590f2a 0x179a074c2e30ee6 0x152c2de83e7138a)) (q (w 0xe9c11b80070a92 0x42407482570422 0xc2c183590096 0x1e0c2ae85150c5e) (w 0x3dc035805f0ef6 0x426076874681ef 0x292c11b40f781ee 0x20242f78795104e))) (q (q (w 0x12c171889314c6 0xd5c07687470b06 0x3dc3c381410ee6 0x3de07e805f0ef6) (w 0x202411b85cf03a1 0x160c07b82e31126 0x17c3bd804b06b2 0x2752085c0a30f0e)) (q (w 0x72c11b88250b9e 0x160c4df880904b2 0x181c1d441118096 0x33418089eb0652) (w 0x21c412b8737046e 0x178c16885db01d2 0x1dcc08882b50e26 0x12c05187870216))))) (q (q (q (q (w 0x1e0c001858306b2 0x1dec07b84490142 0x1f2050c10900be 0x3dc22980a10146) (w 0x1dca050c05f0ef6 0x1cb400182e3004e 0x28e05c87470142 0x2843968003004d)) (q (w 0x202a050c0b90e8e 0x2e402f877b08a6 0x264205cc0a10ee6 0x16f441285490396) (w 0x2e42f885ef0b3e 0x1e0c2ae85150c5e 0x17c3bd87470b06 0x17e05087730146))) (q (q (w 0x2860d284e90a21 0x1d3a02fc0ed00bd 0x1d1a051c7830fee 0x195c05140b98ffa) (w 0x1e4001838f0eda 0x28e3c180030e9e 0x1c4c1f280cf133d 0x113c24c85ef0822)) (q (w 0x16ea067c3590096 0x3a620689930866 0x193c3c2807509e1 0x83c06780e90cda) (w 0x9c3bd872d01b2 0x169c2ad8a0b0ad2 0x1e1c2e586410f06 0x1d3c05187730d8e)))) (q (q (q (w 0x1b2067c05f0006 0x1db41d0871314f2 0x193c32b81cb00ea 0x15e41ac866d109a) (w 0x1e1c2d387710e8e 0x33c001874f0d8e 0x2e202fc05f0f06 0x1e1c02f872d004e)) (q (w 0x1e0c05187730d8e 0x107202fc0030e9e 0x36426885ad0d7e 0xeb402f851d0c4e) (w 0x1c6c3bd40a38c82 0x17c47b82110146 0x28e001874f057a 0xeb405181c10f0d))) (q (q (w 0x145c21a877a8147 0x13ec4e1877f07de 0x1bbc33c84c509ae 0x189c4da89790e6e) (w 0x1d1c45286510c5a 0x112c3dd40cf8f0e 0x72c3bd821f146a 0x15c4313851d0a72)) (q (w 0x297c02840e980be 0x3a422785cd0be2 0x167c25c881b019e 0x1d3c33688a5130a) (w 0x3f402f85710006 0x1e1c32880a30ee6 0x56c40040cf8e8e 0x3a62e588a30ae2)))))))))) (q (q (q (q (w 0x3a42d6883b0839 0x17c28e862709a2 0x8cc48888b081d3 0x3a41f9889b1492) (w 0x1dcc06788a30b96 0x17c2b886270146 0x10a410f40a38e8e 0x189c06c88010bce)) (q (w 0x172c02f851d0ae2 0x28c3138a86819f 0x3a41f940ed80be 0x172c013889b0ee6) (w 0xc07687871146 0x28c100885f1492 0x29ba051c05f0c4e 0x15c443589030b66))) (q (q (w 0x211c2f840ed8a3a 0x2c0758117010e 0x3b43c381f70642 0x201c17381b1072a) (w 0x189c458870d0e02 0x1cb41ab805f0ae2 0x512076c0030146 0x1bac3c388310b3e)) (q (w 0x28c43b686570ae2 0x18cc051872d0c4e 0x17c10080ed0ece 0x1e1c4da822c81db) (w 0x1cdc100857101d2 0x82c0fb800b121e 0x1cb41ab805f0c4e 0x13c4c640f78146)))) (q (w 0x3b417383cb107a 0x2c06387e101ee 0x189c0fb82010416 0x28c396835700be) (w 0x9f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17181352109),(2,604185772123488610947104571494),(4,125905154768936),(8,468400752277372933),(12,974901),(13,7969822190145161576581),(17,13423386765),(19,1148512474321395737),(20,108312969625746),(21,564562320510370052637876879493),(23,92365889396786),(25,22064925534484117701410825),(26,257520848017082000808675057681),(27,73753182891128349166551142),(31,631419546182591200490155221095),(33,8449545644995675234437),(35,905319193217540233),(36,70125113921492577663877265),(38,9445602263833748250720),(39,1153027619626983526),(40,990894183341555753),(47,17181737141),(48,94561959845929),(50,222654191878160),(56,436900846807162889),(57,468396903785332753),(58,1153061709117907046),(60,17046478893),(61,499958389490360388),(62,12282101886),(66,8560118005452542083217),(68,990894734506827933),(69,572013784035156041),(71,62870636617056572025176197),(72,140201759793248),(73,38385571736290644273176597),(79,4362559543),(80,77379222417164391754752096),(81,140749635895321),(83,4362461229),(84,963870387829194903),(85,75566940623001154357485715),(89,4501537039771236974642),(90,3556974611),(92,11275116589),(96,1254504710997364850692),(97,66497598579369994469146769),(101,55617007930405251917725829),(103,77380661402829122644123750),(108,77380661402829123248193638),(110,12282388612),(114,27204003916433218269806615),(115,42540468488704073620937953731910410342),(116,9445881494158141988966),(122,7748456757111532191891),(124,819742003801809045),(130,3579064697305511960596),(131,77379185456113997547233321),(134,9003074083391234547875),(137,2080876),(138,3800484196077745479725),(143,7969862727489610219665),(144,8707732492637753811089),(145,125906229502054),(146,77075773301490041740353689),(151,986391685037916307),(152,75565907353110007013286051),(154,56826376431345253139759244),(158,1099007517265797284),(159,12953510014),(160,125352848924696),(169,1071982617677865062),(171,14647264293610085326885),(174,4362526773),(175,314472437201293841562606092329),(178,591806674035692040015498813580),(182,9445881513398253199462),(183,9445602263284059578464),(185,9076626847213796245663),(192,572010483352559669),(193,8117414157133414563868),(196,1787958192144269316),(200,302090316134973524998745194519),(201,65288783381671362860032133),(202,19344510362924130330935312),(203,29140078239749),(204,2251609940123301666887350513639463),(207,35737819324441),(208,9445602263284059578521),(209,88521357598816),(214,88521223315552),(215,106113677893728),(217,88520954880096),(218,106113677860960),(219,106113677795424),(220,38387748470105740509749269),(223,609136625364764877852272533606),(224,12885942374),(225,6752323577629012893849),(226,9224480056517621768355),(227,1044961020786090148),(242,574459795051730762488013561893),(245,2211045117288815011800500217724932),(255,9002826357370692771973),(260,73753182891143743201976453),(262,1523804),(267,69217939977471083154710674),(270,3800277004653141557252),(271,73753182904656193365049544),(273,8338770590665645785251),(275,92919941062758),(277,100616656707686),(279,89070979195029),(280,139652943790294),(282,783718705347706983),(283,819750800901554279),(288,4095645584566042001416),(298,2474723869777703116791371377483813),(303,828762947690086502),(304,69822948155427),(308,77380661339771582108999776),(312,824254399589310608),(314,628939434347187993419564957849),(316,292766414727872528),(317,32439150157850),(320,77378373745326615895941265),(321,42540468446609879900947541135307841576),(322,7416383839136856023180),(324,102815948365981),(327,11879563329),(335,534850550051423522048869318800),(337,9445881521096713838694),(339,77380624464303882124263527),(340,100067035119783),(341,5071181815188910778404036479852698),(347,257522660704686531363129729047),(349,549471593823551514),(351,9445732883614561083488),(353,3911115109379162546180),(356,97318390276254),(357,106114751766686),(359,106114751733918),(363,9076640358562769715344),(365,218256615251993),(367,905318643394617489),(380,6174646317),(386,70124449807171929561407590),(390,75566940623001157109244051),(395,32439150084116),(401,846777897163456660),(406,56628540227625),(408,35667149065308140458106903),(409,3691298838),(413,69822948237350),(435,77077581113938311294255257),(461,531454995149824019),(462,9002857885317668905129),(468,633902378359595186579071369408),(469,1031430429688012966),(492,77380661366800877864157383),(504,118210990497894),(506,13423403111),(507,14362927207),(509,11073445941),(510,31435318265738591692202009),(515,74357535088955371765809255),(516,534850550051491080441796223129),(517,240180014621494573192085487634),(522,4095668131704727093292),(531,35665341045682191739256836),(534,1153052362061488304),(536,1148524020469530784),(538,69218936178212807294337126),(543,436897547534540832),(544,274854729019146898384798203934),(545,31435650374687562276347921),(549,14027432032),(550,1153052360249286801),(551,14027399264),(552,16845996219),(554,14026940512),(555,941364485729419361),(556,9076798001593163866135),(557,4353850486194484994118),(558,4353827965996116385811),(559,1787978535861379090),(562,7121289988699245977733),(566,2069038538899434169059723526389776),(573,9445795925764081000544),(577,572010484828921881),(579,3800421132487614578713),(585,119311441666144),(586,119311441272928),(588,119310501748832),(589,119311374549089),(591,119310434631777),(594,4501537032623471943730),(600,9076897086833958805682),(610,99516675235989),(611,121510732996704),(612,121509793472608),(613,121510666272865),(614,14832336993),(615,121510666272797),(616,1099004218328064201),(618,69826908004443),(621,38387305910397901178519568),(624,7099155351487940967603626408411166),(625,140202699612256),(626,122610244640864),(627,140202699579488),(629,140202699120736),(630,102266795630643),(632,1004422578033639521),(633,1144036915529629793),(634,1144036915261194337),(636,141304291393633),(638,572006635061747740),(640,38387896309796549945917471),(644,9445732885817342951520),(646,9445732885817342558304),(647,9445732885816805687392),(648,9445732883617782431840),(649,9445723876418527690848),(653,807172572763133256171920867363),(654,15369789542),(655,65289927305007551975219255),(657,129205167038566),(658,140199075274854),(659,130307497607341),(660,1053967672365301863),(665,468429891147571236),(669,8707894634869326946406),(670,9003042556542897651814),(672,1062977070777794724),(673,139654017663079),(678,131407277252710),(679,9076870068534930620518),(680,9076870068534930358374),(681,1071984267951915110),(682,9076843043636752203878),(683,218256615178269),(684,9076816006643677257830),(687,3800421132487614603289),(688,495452590638030889),(696,15638241382),(697,128108474212454),(698,128108473950310),(699,15638012006),(700,15637749862),(701,60755311598653848641806438),(706,1049464070926041191),(711,633892400847123000542756151325),(714,77380624306646005100716135),(716,465521676315952699018382164108),(718,1783486482448433198),(728,14362337377),(732,3320756242576816054302),(739,9445881514501053276333),(741,17114718310),(742,8560226105037402456160),(744,140203773485158),(745,1144045712696524903),(748,869283249037197341),(751,9482693894969058492552),(761,3557007379),(762,6644228134),(763,9076766467046702571603),(764,8523792494),(777,292766414929240089),(779,8707705475438841536675),(789,11274821677),(792,463924643527991334),(799,77379369959587935748825184),(800,17114783846),(803,16577650790),(804,16577388646),(829,8523726942),(830,4353679326865300561939),(832,77682892853200041708560486),(839,17249067104),(841,141304358510688),(842,17248559200),(843,125907236135081),(844,30224768984008544149979140),(845,3911115112128210075664),(846,216056316706820),(847,27202085455049552476389380),(848,218255339962372),(849,172883715516359266454637735780497504747524),(850,217706389553168),(851,9445602261634590810272),(852,224853215133712),(854,216057726263300),(855,213858098855952),(856,215507366297616),(857,62870636635070970534658181),(860,57181383196717),(861,9002880405515030405284),(862,14499379560206500601874),(863,9445881504047638781977),(864,572013781484757033),(865,55314591935999414864248897),(866,14610226646838981910546),(867,15301861421),(868,29015916919841163728584720),(869,8670816494189718904986),(870,114911918612576),(873,7674750851107746095244),(874,3186987),(875,572011034249224245),(878,1807988108998335512592),(881,4095654622005155168302),(882,14905257468874591666192),(883,1067481769849749549),(887,3252551),(889,8523710556),(890,122604070322294),(891,217710416576588),(892,3911142140323983622172),(893,224307486343244),(894,224307687669805),(895,216061149134924),(896,9002880403315805626521),(897,986391133604241540),(902,1153027620096893081),(904,73752924452054386326315141),(907,85768417058849),(910,3579064689608527888401),(911,6778429469),(912,9003074083389892231270),(913,10469777473),(917,61964385046268110909448325),(920,125906229436562),(929,869294245496037524),(934,531478637602889778),(942,56628540153878),(943,4353900032388126744623),(945,1031427131153162388),(954,69822679605275),(956,9076626847212990832787),(960,9445602263833748250784),(962,1153061709118423142),(964,463042169349179571497212215443),(965,9408807862025627959398),(966,1144042409799172196),(967,17046626407),(968,423386749323370518),(969,7121267467952061620326),(971,71333523232275341390340236),(972,884795),(973,1450049),(974,1941626),(975,1153052362061250682),(976,3911115109376611991556),(977,30240126771225),(978,3959857188),(979,3579073716051920666669),(980,8449581673792694001800),(981,454892702778204165),(982,6510092317),(983,8449437547608025669768),(984,6510092313),(985,584378427639960483573290868876),(986,3959857172),(987,125347882745897),(988,1099004214770999398),(990,3173164278886158188548),(991,1031442525658071142),(992,69822948237334),(993,55529028624429),(994,11879686302),(995,29140413947945),(996,436900846807261209),(997,1810540),(998,1941725),(999,77379812776014148785176721),(1000,35667370430758769427669033),(1001,6510092319),(1002,3911115109377417396240),(1003,9445804950007913652393),(1004,833265447134036008),(1005,9408938485107660308582),(1006,56631627382820),(1007,69218419556783805007446152),(1008,9002857885867424555155),(1009,1031427681110368419),(1010,9002857885867424686243),(1011,74355727132375418508853392),(1012,8670816488142069334179),(1013,12953542800),(1015,3691421734),(1016,30240126828564),(1017,9076626847213192241302),(1018,753723),(1021,7969961829224621981798),(1022,6778363945),(1023,8560118012050081652872),(1024,9003074085041038983270),(1025,70126146975197199200444552),(1027,9003042532902390931589),(1028,8560118009301034098824),(1029,17114341520),(1030,6778748973),(1031,69827176439895),(1032,9002835366218879410324),(1033,17114292368),(1034,9003042532902391062676),(1035,77378373745326615426236561),(1036,218256615301124),(1037,1062977070777671843),(1038,8191322758109136601190),(1039,8560118009301436801160),(1040,12550856848),(1041,753715),(1046,8523595827),(1047,8707894637617837539461),(1048,1040492),(1049,869295344739098761),(1050,9408744802284324855974),(1051,7933045818130055766118),(1052,9445795942808658649246),(1054,12953460894),(1055,1148542162075721830),(1056,10201342017),(1059,1941631),(1062,59380608049188),(1063,7932928714643804045465),(1064,32439150157865),(1065,73752924623202166678782085),(1066,128655344099495),(1067,531457195314110505),(1068,77378373745326616365867168),(1069,4686026979260921790480),(1071,9003074083387744747622),(1072,3246955742287815188500),(1073,1153051260939010159),(1074,65289927228437015951573145),(1075,4362313753),(1076,968375087236694163),(1077,1099008066819752038),(1078,4340913555048982131126227610738821),(1079,8449455562006669402260),(1080,53330676416541),(1082,35737148137504),(1083,463926292795432998),(1084,47832447205401),(1085,16624427273292065200537604),(1086,3691421732),(1087,3800475185030400983044),(1089,6778478637),(1090,30240126844950),(1092,9445764404414980137129),(1093,869294244891959449),(1094,8188076061),(1095,6510043165),(1096,14647169698224553762867),(1098,2804229396312455528452),(1099,8523792478),(1100,12550824068),(1101,1153061708313092311),(1102,33551602663467881345884206),(1103,1144045712361414830),(1104,6174449684),(1105,140203102093414),(1106,1040476),(1107,55617339989819574940057736),(1108,53329871011869),(1109,62870636635070971071570060),(1110,17114259600),(1111,30240126902313),(1112,12953510032),(1113,8560284664479895593158),(1115,131400163344502),(1116,121508988199065),(1118,1810559),(1119,3691421718),(1120,10133889077),(1121,11073413173),(1122,55529028624425),(1124,9445881498006969516134),(1127,56628540252201),(1128,9002839869819110850717),(1129,77379960363470937186582646),(1130,69825297080375),(1131,9408902454660233035878),(1132,106114550341728),(1133,1153052361323290800),(1134,8191327264457341984921),(1135,1810554),(1136,8154384221869138354346),(1137,486445941139087396),(1140,3800358072196287201305),(1141,6789181034780523896965),(1142,14966317174),(1143,218256615219225),(1144,8781695138458540515430),(1145,9445791439210440949862),(1146,8191327264458147430550),(1147,140203101831270),(1148,9408902456309097799782),(1149,77077728705905299748585629),(1153,73753035317191153793925252),(1154,9445804952206936744094),(1155,633902378359595185476606435430),(1156,56628808704041),(1157,4362444841),(1158,999917878961684551),(1159,9002880403865561440403),(1161,3837107435809445978117),(1162,3579064689608527872017),(1163,38387305919409498479771664),(1164,463926291654434857),(1165,869294245227552870),(1166,69825498636347),(1167,837757501822681129),(1168,29140078370836),(1170,9003074083390160969830),(1171,12953510065),(1172,2474746157535036035953698183356444),(1173,609136625364445089288950341687),(1174,572022030372134943),(1175,28713242729567838944813060),(1176,572024230804463647),(1177,572022027821768727),(1179,8449455557607280443525),(1180,4362461225),(1181,4362330137),(1182,53329870954521),(1183,9002880406064719110292),(1184,3837251552646923583513),(1185,990894182803972137),(1186,100067638698036),(1187,53330676416537),(1188,9445602263284059578525),(1191,77380661123569110362497126),(1192,59377185038377),(1193,3837377657284981891077),(1194,1148526768912932966),(1195,9445602263833748349088),(1196,1787984580960264210),(1197,29139474292761),(1198,58337460022467837310435464),(1199,95668317429913),(1200,13422501913),(1201,3579064697305511960584),(1202,1153061708850094302),(1203,9482725438311210852516),(1204,53330676359185),(1205,1783484832576913453),(1206,141295700418585),(1207,531457195313979417),(1208,1040478),(1209,2080862),(1210,8523661377),(1211,499956736397221924),(1212,217711490449505),(1213,745501),(1214,794715),(1215,14499672296930857369604),(1216,16624611794784794387357705),(1217,12148170884),(1218,876589),(1219,9445804952204587901030),(1220,572022027821924383),(1221,9445804950007443751057),(1223,55616823408919120069165201),(1226,91882088771732427979923472),(1227,1787984580960362514),(1228,73751264213560904868110469),(1229,3726481018960361005072),(1230,4353900032388126613551),(1231,7969822189595405746312),(1232,99516675170332),(1233,7248191524),(1234,6778429485),(1235,55528894267421),(1236,106115154452649),(1237,3542067620869038112792),(1238,876645),(1239,454892702174224403),(1241,125905424130194),(1242,8523620381),(1243,83566440718357),(1244,454916342882410524),(1245,609122116668419432823647404168),(1246,7416419875631530279070),(1247,7416419876731041906841),(1248,10201342041),(1251,9002853382267797217433),(1252,70126146975193350909665413),(1253,8449514110450958409861),(1254,69827176489007),(1255,1031427131153162397),(1256,436897547735506969),(1257,77380661164111953577509021),(1259,32040260867454665727688722),(1260,217711490408545),(1262,999917328065290387),(1263,9999671349),(1264,70125113998062017867710609),(1265,1112518865903722660),(1267,1144036915731415198),(1268,140204578783436),(1269,17114816716),(1270,7121204404911619604625),(1271,8560230603689764896913),(1272,9445795941159391469737),(1273,31435502800738821360656454),(1274,1787958191875989522),(1275,7248552013),(1276,6778789965),(1277,70124486763723117422633096),(1279,15906586797),(1280,1941563),(1282,9002857887516893552788),(1283,9408830389920846012573),(1284,7181475932),(1285,15302197353),(1287,3800358068347996520473),(1288,11543257129),(1289,65288783422208707308732549),(1290,436900846807425041),(1291,55529297059881),(1292,65289927187904619238072468),(1293,534855083523274103454310801556),(1294,8449455562006669369497),(1295,106114550341785),(1296,9445795942808658911377),(1297,55528894308381),(1298,112163609419939),(1299,69826370822199),(1300,1955584570788981940228),(1302,102266795630628),(1303,9002839869818506780819),(1304,9003042538400351953049),(1305,3557105699),(1306,328789163828871193),(1307,463918595274367014),(1308,224308560142381),(1309,1765446791144415257),(1310,815246651652546713),(1311,468429891416006692),(1312,70124486763723117422739619),(1313,38387896309800395216330788),(1315,1769979528433811460),(1316,15906676954),(1318,10469515289),(1319,217710416633932),(1320,7674714822310257369228),(1321,15905841244),(1322,9372022480062891016295),(1323,9076766468696171503718),(1325,73751411787513495148503173),(1326,549471593689333786),(1328,269902968419188923580549472274),(1329,70125113998057619821199513),(1330,106115154321561),(1331,7248551965),(1332,1144036911503073377),(1334,4362330141),(1336,77075773324007489383063655),(1337,77379812740001846789677214),(1339,7121267464102697156756),(1341,55617007876359857164681352),(1343,1148524020469530777),(1344,531478637602889783),(1345,463918594066292761),(1346,16040058998),(1348,73752924434039987212853395),(1350,106115154321504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2449577,get4 s2449577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2449577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ac2cf80e90225 0x3a602f8627009e 0x223c3c384e30f09 0x240c4cc861d1062) (w 0x167c524873701d2 0x1db4027886b1116 0x15c43138a3106ae 0x28c396805f0a3a)) (q (w 0x172c1ec80ce809f 0x13c02f88a30c82 0x1e1c02781c0819f 0x89c00540cf819e) (w 0xd64429857b145e 0x3a628e86270402 0x3b63b980031421 0x33c0748747009e))) (q (q (w 0x13e02f80a30e5a 0x1cb41d8818509f9 0xf8c20e81ff0942 0x14e415386210852) (w 0x8042bf8541027a 0x19cc31380030e9e 0x1dcc027805f108e 0x1dcc001874f0c56)) (q (w 0x1cb41ac8a2e8147 0x2c153844f0f62 0x1d1c004882f027a 0x13c3398627061e) (w 0x17c051857d1036 0x1d3c4858773108e 0x227a004c7730006 0x211c29c85e90562)))) (q (q (q (w 0x8042bf83ab05c6 0x17c00486270ce6 0x19cc2a1879e8147 0x189c09e804f0ca2) (w 0xefc19240cf80be 0x1db4360876681d3 0x3a41e4837102e6 0x278c40d8621046a)) (q (w 0x211c3a386270a72 0x17c06782d3107a 0x33e004804f0146 0x11542f88a550bdd) (w 0x249c1c9806d111a 0x189c48787370722 0x7dc00586730ca2 0x13c067805f0416))) (q (q (w 0x1faa074c0090692 0xad43bd85f108a6 0x1cb4524823f11d2 0x1db41b88a31025e) (w 0x3a43b382190d82 0x72c0fb820b0016 0x17c3138003019e 0x13c05187470aca)) (q (w 0x121c39640cf8012 0x41c3b6877f1462 0x1d1c31382190d82 0x1dec004804f0146) (w 0x3a602f80cf0afa 0x218405883bb064d 0x19bc25c805102f2 0xbf43bd872d12c2))))) (q (q (q (q (w 0x1bd428740f78692 0x19bc44684b908aa 0x176445881078ca2 0xe2407b87010e6e) (w 0x33c2be80e90ece 0x2432880a30e8e 0x13c02f86270c6a 0x1a6a051c13f0013)) (q (w 0x14142d48339056e 0x26144bd86711046 0x1cb43a385650432 0x1cdc4e084c10f5e) (w 0x6ac0db80830362 0x5e4317806f05ce 0xc3a7805f1016 0x1d9c02780090f0e))) (q (q (w 0xe644de40838146 0x8042bf8397007e 0xdc43b682f3005e 0x243c380830862) (w 0x28c3b3805f009e 0xfe32b891e805f 0x243c3838f0eda 0xbc1aa874706ae)) (q (w 0x2602017c02f0782 0x91419c80a71276 0x1d1c15e85650432 0x20e31e874f004e) (w 0x243c3804f0006 0x28e06f802f0ee6 0x126422781a30a21 0x240c53384e3137a)))) (q (q (q (w 0x14842cf8a490446 0x271c00587371036 0x243c382ff03fe 0x189c1008a2f0afe) (w 0x1db2067c35900be 0x1d1c06780e9813e 0x1cb4001874f1216 0x28e01787730146)) (q (w 0x195437d86fd13ed 0x261403786a91472 0x1db440980a70fa6 0x1d3c0048787013e) (w 0x33e01787730006 0x9c04182b70e8d 0x12543bd872d0ac6 0x14e2041c74f0926))) (q (q (w 0x11842318a490e62 0x20e207bc6270c3e 0x163c14141099492 0x131c2e7873700da) (w 0x14240b581091136 0x11dc1fa844f0a22 0x190c27380f708e6 0x1dfc067805f0106)) (q (w 0x1e1c01787730146 0x13e001804f0012 0x1d3c027857f0c55 0xbc3b9805f0006) (w 0x1d1c01780ec809f 0x1cb2041c05f0afe 0x22b41728367004e 0x1d3c48587470402)))))) (q (q (q (q (q (w 0x243c3805f0006 0x1d9c041802f0ee6 0x10a42f34003809e 0x1f8410b40098a6e) (w 0xd5c017c7e30c4e 0x1d3c16c8366809f 0x1a743a381d30afe 0x266c35887830d7a)) (q (w 0xa5c1b0405f8396 0xbb40ae876700be 0x2dc4db87a50026 0x17e00187590f6a) (w 0x17c3c3865d06c9 0xebc1d880770272 0x1d6453682ed0f6a 0xec202fc76d0006))) (q (q (w 0xf4c21e84010206 0x184c3a786971112 0xbb4189877b12c2 0x6e2041c0030eb2) (w 0x644c481811356 0x5743b340a385da 0x28c3c38367019f 0x1e940e580830e5a)) (q (w 0xbb43bd85630626 0x1e6c2bf80030eb2 0x8443f787668107 0x8a40758a7a8147) (w 0x272412c800b045e 0x12c06783531006 0x15fc00187590e5a 0x3b604187370f36)))) (q (q (q (w 0x3de00186130eb1 0x11ea084c1810f0d 0x3dc3a785b50f62 0x20e3cd808301da) (w 0x6406080990e99 0xc3ac876d05da 0x1e0c3d889b88133 0xc3ac87470106)) (q (w 0x1e9400981d50132 0x20c3c185150626 0x1d643b682ed0e8e 0x99202fc05f0006) (w 0x16ac52e870f0daa 0x109412a8413094e 0x73c32b87f50f32 0x24e43d287c7142e))) (q (q (w 0x1d643b682ed00be 0x13ac482405f8006 0x2662e489650107 0x8ac1a9894f1159) (w 0x1afc4ff802681db 0x3b430c872d120e 0x19041d68747107e 0x1d3c4ff85ec81ef)) (q (w 0x22b422a890b051e 0x171a085c5cb00ea 0x1072041c9ff0106 0x20c32f81118896) (w 0x1d3c2e384e30216 0x5743b380f710a2 0x1d644ba87870b96 0x15c43db40838006))))) (q (q (q (q (w 0xc3ac80d901ce 0x285c3c140d98c82 0xbb42e380d90b6a 0x172c0018759075a) (w 0x3b43a3806101b3 0x1d62030c0030eb2 0x3b600180e782ba 0x3644ff816d0e8d)) (q (w 0x1cb435f86130e9e 0x1d64076876700c2 0x1d6404181090006 0x17e3b6805f0006) (w 0x1f4c4b489390d49 0x189c1ac8a8880c3 0x5c00a83188107 0x263c07a806c802b))) (q (q (w 0x29da06cc0eb018a 0x8da076c0c701d6 0x2724403825705a2 0x189c1ac80070082) (w 0x1a5435340f58402 0x25ec2f98a6081ef 0x2252084c5a50b42 0x19c405b842313ae)) (q (w 0x194c32a83130a5e 0x42e33685ff0bf6 0x1a72089c1e11225 0x291c19a80d70426) (w 0x1bbc28d41278d5a 0x37c06d86a510f6 0x77405e87f0825f 0x14cc4488a4e817b)))) (q (q (q (w 0x4e64d185a10622 0x1002026c6950099 0x1bbc2ce413b913a 0x17f432c846b07da) (w 0x135c240880f0cf6 0x4f4038813a827b 0x16f41f385530ab6 0x151422084ff0422)) (q (w 0xcd415085fd08d6 0x19643c880e3105a 0x1204407865b0cf6 0x882038c4d70c66) (w 0x1004019803b0002 0x216c35586d10846 0x1c4357806508da 0x154c220855b09fe))) (q (q (w 0x84415083e70a8a 0x19642de833508d6 0x38c07085fd0cb6 0x1e44407867b105a) (w 0x120c26b84810c66 0xce28e85388003 0x143a01dc20310a5 0x1c620b844b0462)) (q (w 0xe841d181a70f11 0x42a070c0c51026 0xae435240e38212 0x74c35083af0582) (w 0x38a084c7a50fa6 0x38e4d381e903aa 0x42e0d981a300d9 0x168409c815712f1))))))) (q (q (q (q (q (q (w 0x19bc2b484bf0cda 0x4ee41982508273 0x26a43c9413d86a6 0xb8c19f8250828b) (w 0x26fa0adc3531066 0x12c20b1c35305c6 0x277413a841b0a52 0x126c314800b014a)) (q (w 0x3b400540a587ea 0x45c455801f014a 0xd0c1a2857f0bca 0x114128825b044a) (w 0xb8c53f88b10726 0x514532815b06a6 0x29634a8163077a 0x4ee1a983c50275))) (q (q (w 0xd4c08f82710231 0x17943594119943e 0x1b4005825b003e 0x3ac077810f059e) (w 0x46450f822506a6 0x7e052813b0452 0xd4c00f88330239 0x29409d8229143e)) (q (w 0x1e041dc813c803f 0xd0c052c01f14ca 0x11424d811c821f 0x43c53283531162) (w 0xee42ca411988ce 0x1e041ca81191162 0x4660a2801f14ca 0x47e02584990239)))) (q (q (q (w 0x1c6031843900e1 0x514458863b020d 0x294209dc01f14ca 0x464458814b0d9a) (w 0xd4c0878833022e 0x4f600f8a650f02 0x15fc09e813b0e75 0x29943c083b904b6)) (q (w 0x4ee4198353003e 0x4ec43b81070e69 0x47c458863b0422 0x514052810f0232) (w 0x4f41a9801f14ca 0x1df443b878c8277 0x47c1dc825b0276 0x1e041ca81450232))) (q (q (w 0x20cc0528211003e 0x466532810f06a6 0xc3b686d70eb1 0x126c3c185150bee) (w 0x41c39c413b87ea 0x22c43c78495045e 0x20cc08e81170232 0x29940528225021e)) (q (w 0xd4c0a28395003e 0x96c2bf83450276 0x47417189bf0712 0x2994052810f1066) (w 0x1e1c1a98145003e 0x52c038401f872a 0x1a5436688ab050e 0x20cc08b8025009a))))) (q (q (q (q (w 0x7c1c88a1f06a6 0x2572026c8b105c2 0x22c026407186a6 0x21a41ca877f0f0e) (w 0x1360a2835301d6 0x1d3c3c1839500f1 0x7c00581ed03e2 0x22c436688aa80f3)) (q (w 0x1e1c3bf808b036a 0x84038839501e6 0x1dec0268079004a 0x7c125824d028a) (w 0x26a4404404d8b06 0xb3c4fd407986a6 0xd4c012807101de 0x1db2012c04d003e))) (q (q (w 0x7c0e58389062e 0x3ac3ac80710162 0x1e4012800b01da 0x1154289401f809a) (w 0x7e419801e804b 0x1363d281b90f69 0x1db2038c0eb0d85 0x1c405880798f6a)) (q (w 0x1f43c38045073e 0x1f6447876c80e3 0x10e4e5808d0085 0x263a045ca290621) (w 0xe7c099408d845e 0x27740b884b514d2 0x3cc23180d9015e 0x2961a98a19092a)))) (q (q (q (w 0x1f9a057c01f0ee5 0x6c50981b3067e 0x125432580f306a6 0x6cc08e40d98efe) (w 0xfd446e40ed808a 0x1b408f80ef82ee 0x8a411580ed0fce 0x125406c80dd109e)) (q (w 0x1dfc32580f306a6 0x8ac077806c81b3 0x11406e884f0452 0xd4c08e801b0096) (w 0x2ba00dc77f01e6 0x6c0bc80dd8762 0x36439180ae8037 0x2c42782290196))) (q (q (w 0x192c1a980f30fe6 0x3b63bf862308c6 0x94410181410f0d 0x3f411483a5054a) (w 0x3be02080af06a6 0x3bc065871701b9 0x3cc06c80af06a6 0xd4c3f9800b0efe)) (q (w 0x32e3bf80f30c96 0x1d64038882d0625 0x3b423e84d3015e 0x31c05880f30c96) (w 0xd4c4348229014a 0x1c63bf80cb0612 0x21a400585790609 0xfd411583530fe6)))))) (q (q (q (q (q (w 0x192c00d849700e2 0x50200dc77f01e6 0xb644df40718c4e 0x2be22986d2814b) (w 0x117a065c58104b5 0x57a04ec09d01be 0x21206cc8a51272 0x8ac3bc82d71366)) (q (w 0x2161a986490aea 0x1d7a06ec68f1191 0x1a5423d40ed8a2a 0x41e2b7894081df) (w 0x43e31985650fa1 0x90a08cc2f70cf9 0x1bda08ec00f0026 0x14f208fc6530caa))) (q (q (w 0x24c3d241338a3a 0x4ee0bb84f08127 0x282433585a50df5 0x51632b8138827b) (w 0x109a0adc8c1022d 0x32a0afc7eb00de 0x59a065c3590096 0x36e06d877509b2)) (q (w 0x1bda059c5910165 0x22940ab852d094a 0x20c42d085a50622 0x49c37641638ca2) (w 0x49e319891907d6 0x36a0b3c1910f81 0x197449540db82fe 0x1d44000875a82d3)))) (q (q (q (w 0x12a40f1869e82d7 0x19e449683110136 0x643e0836504c2 0x1d9a04dc65d05d6) (w 0x5c63bf816d8002 0xc420bbc0010e5d 0x19b40c485ff03c6 0x20f41d4417f92d6)) (q (w 0x1d432085cb0bd2 0x4ee09d896480eb 0x60628284a30a05 0x9a059c0b30dfd) (w 0x16bc04c402784ee 0x6161b9874e8133 0x1d3a048c0910131 0x8243a7409985ba))) (q (q (w 0x62e0e3874e830f 0x29c3d384bf05f1 0x42c288419192fa 0x16a425185b88337) (w 0xebc45283b11262 0x18cc328883112e2 0x69645b81528347 0x21c0d8c809046d)) (q (w 0x10b422b89ef00d2 0x7f43a740698bde 0x6e60fa874e810f 0x14420dec44f0c7d) (w 0x12642e681bd0956 0x21f43ac41c1889e 0x73e34882a2838f 0x136424584430d51))))) (q (q (q (q (w 0x1e644be816683a3 0x22920b3c2f30cae 0x298a0b3c167097e 0x66a0e9c58103fa) (w 0x1f3c3a7419b889e 0x79e2da874e83bb 0x16842d2862d01b1 0x27340bd80770dba)) (q (w 0xebc33b83b1082a 0x20c4328862d12ea 0x27344ba40d9897a 0x81c3a7417b8ca2) (w 0x1a3c273878483eb 0x7fe226874e83fb 0x952004c5b30011 0x8442ac4207897e))) (q (q (w 0xcb2104c33b0cee 0x1ef2087c10f0c02 0x2452008ca0f0022 0x1bc434e86a9023a) (w 0x194372411d8dda 0x83e270850280cb 0x17c210ac0030eb1 0x1d3a10bc44f0afa)) (q (w 0x27405940f781ee 0x6043848707097e 0x2ce06f820f0a0a 0x1a3c3c380d91149) (w 0x3663a780890e6e 0x1fba0c0c28b0e9d 0x10a440042218542 0x89e30b874e8447)))) (q (q (q (w 0x8a62d48189023d 0x41c122827d0cd9 0xadc3ae41078072 0x152c06f83ea845b) (w 0x1a7437685f50666 0x8641cd81d9039a 0xc4097875c839b 0x734121807312ee)) (q (w 0x8642b2810f045a 0x243419841cd8c66 0x766196875d01aa 0x1d3a116c37d0e9d) (w 0xdec3a7422f8706 0x8ce1c0874e8463 0x1d3a0fcc1f90e9d 0xa1c3a7423585b2))) (q (q (w 0x816102874e8477 0x1d3a0f9c1f30e9d 0x7ec3a741ed83da 0x92e1bb874e83f7) (w 0x1d3a126c5b70e9d 0x9dc1c342558b5e 0x98613b838484af 0x1d3a131c7970e9d)) (q (w 0xa343a74265852a 0x16602c874e84db 0x1d3a02ec05d0e9d 0xa4c3a742718522) (w 0x9f63d9874e84eb 0x1d3a139c27704e5 0x9ac3a7427f85aa 0x16e02d874e84d7)))))))) (q (q (q (q (q (q (q (w 0x18a137c26f0e9d 0x99c3a7406384ee 0x14e029874e84cf 0x1d3a02ac0550e9d) (w 0x1ffc3a742838fbe 0xa2e3e2874e850f 0x1d3a146c8e10e9d 0x4843a7428f8596)) (q (w 0xa46468874e8243 0x1d3a149c5990e9d 0x9dc15542958fd2 0xa5e475874e84ef) (w 0x1d3a14ec86f0e9d 0x1d0c3a742a38ec6 0xa26144874e854b 0x1d3a153c7b90e9d))) (q (q (w 0x24dc3a742ab85be 0xade395874e855b 0x1d3a15cca3d0e9d 0xe743a742c58d96) (w 0xb36293874e8597 0x1d3a061c0c30e9d 0x261c3a742d1914e 0x48e091874e85a7)) (q (w 0x1d3a16ac5230e9d 0x14ec3a742d791f2 0xb7647d874e85b3 0x1d3a16fc8590e9d) (w 0x4c43a742c98592 0xb96232874e8263 0x1d3a17bca5b0e9d 0x25243a741a18342)))) (q (q (q (w 0x70e0e1874e85f3 0x1d3a0b2c1650e9d 0x3843a7416f82de 0xbee482874e81c3) (w 0x1d3a044c0890e9d 0x2943a74301939e 0x246048874e814b 0xc920e9c1d30e9d)) (q (w 0x98a182c2ff0496 0xb140a381290516 0x5743b0412985fe 0xec4276807704f2) (w 0x11540488813075e 0x17243cd82550bda 0x3b451d83b0828f 0x25c071869d0182))) (q (q (w 0xc64188801505de 0x642ae89a50fba 0x267403b8994802b 0x206437083af0762) (w 0x7a428a855d0032 0x25e20d813a80ef 0x47a071c1b104b1 0x256a076c9d913f2)) (q (w 0xbac3b3411f83ae 0x2d44ac80ec8277 0x1fd410387988363 0x81e17686570f4a) (w 0x8a44bc425992fa 0x5fe0bf89850312 0x15ac09382190225 0x2042be8456824f))))) (q (q (q (q (w 0x17b42f48265085e 0x79c3488099045a 0x1eb4399408183ea 0xd7c18287690522) (w 0x43c48485bd0102 0x3f4313812303ea 0x182040c32f0472 0x2043b9875911de)) (q (w 0x15c446b40618f0e 0x1dac17c87348313 0x2cc27687528453 0x1940c7871d071e) (w 0xe450789630536 0x10f42be89d10452 0x24242de85ed0bd2 0x2640c4810f0432))) (q (q (w 0xd7403083ad0d22 0x1e1c07e81e70102 0x123c319832f0472 0x4bc4bf86de80c3) (w 0x1cc11f8031058e 0x86431989770486 0x2a0c00840318aca 0x152c17a839b047a)) (q (w 0x1c72008c2190c02 0x47403283eb01be 0x444b182450536 0xe6c30082f50a96) (w 0x43c1d6832d0432 0x4624786330aca 0x17bc216806f08ad 0x16144b1829b00ca)))) (q (q (q (w 0x8e41fc8039141e 0xc201cc5bd0432 0x123c08780390022 0x2643c38691075a) (w 0x10b404b89e88023 0x1a442bb878b039e 0x1e12018c6410b96 0x27ac20e80510956)) (q (w 0xe3c0d5812104aa 0xe62e5869103fe 0x1ce39982f3084d 0x1f2426989eb0f09) (w 0x7840394081891e 0x7fc01c80810e76 0x3f40e5880b00de 0x172c348838f0c66))) (q (q (w 0x25bc42b806480e7 0x20439a8733146a 0x172c319806f03fe 0x1a441c783ad1016) (w 0xc611c80990062 0x12bc05687db0839 0xc7c0ac8151026a 0x15401c831d0636)) (q (w 0xd7440583c103fe 0x1cc018823313a6 0x26400885cb071e 0x8e43c380fd0d22) (w 0x19e2008c061065e 0x1bdc40c80190d46 0x6f2018c01909aa 0x18bc0ec40398d2a)))))) (q (q (q (q (q (w 0x1a5442385e880c3 0x1cc3168a8480e7 0x74a040c57900e7 0x79c435409784fe) (w 0xbc408180c0815b 0x1f1c43a8247001e 0x3e51981d71242 0x2ce36482db0d49)) (q (w 0x27ca007c2bd001d 0x30622d86f90842 0x19dc4b884a30829 0x28fa081c8310ca2) (w 0x2614161411d82ae 0x65c0bf41218846 0x55c076412f816a 0x4d63d286570cda))) (q (q (w 0x55e31682ed02c5 0x157422a85cb0bdd 0x1f6439e41898ab6 0x1d4a0c7c3ad06b6) (w 0x65e38f874106aa 0x1cda0d7c1af0e6d 0x1140ad41bd8176 0x8cc39b415b8fd6)) (q (w 0x1d144628764839f 0x144c4f3851083a7 0x786000874883b3 0x76206ec44f01b9) (w 0x25120ecc5cb0baa 0x22bc3a342298032 0x1f1c3a342338ece 0x17e02f8772847b)))) (q (q (q (w 0x42e08584951435 0x17b2121c0bb0eb1 0x61a122c45505ce 0x24c3da418787be) (w 0x1974104409385d6 0xda104c6150c3e 0x20dc30684611492 0xde32483f114ae)) (q (w 0x1db2123c2070ed9 0x21aa131c8510712 0x114c51042798f3a 0x1a5454689568517) (w 0xee422a85f08523 0x56439b429b9162 0x9d403f881282b3 0x91203fc26b044e))) (q (q (w 0x12e42de86f30b3e 0x6dc37a850f0cee 0x1944316869508aa 0x106420d84ca844f) (w 0x9d62738786848b 0xb0e4d689290cdd 0xb160ea81df03d5 0x67c3b588210ec9)) (q (w 0x1e6c34780dd0312 0x108c29785690aba 0x1e1c16286710df2 0xb0c2fd86510caa) (w 0x4dc4dc83110f56 0x644d689a5016a 0x1e6c08885ec81bb 0x1dc32085cb028e))))) (q (q (q (q (w 0x77c2cf89a50d1e 0x128c4b985ff0cda 0x77c0f481eb0942 0xbbc4d689a5016a) (w 0x1de2ff866d1046 0x107404882d509d9 0x172c3cd85ed0896 0x1e1c00a868f0c82)) (q (w 0x1be425084a312e2 0x169403b83190176 0x17fc411866d0b3e 0x6f200ac9ad134a) (w 0x6c400a831301ba 0x1de3478786802b 0x131c26481290839 0x1d64526824b0112))) (q (q (w 0x2c08680d88113 0x1c417b829d018e 0x1e1c044872d0282 0x92c17f82150d1e) (w 0x1e1c328879d0eb2 0x40a038c2150d1e 0x19bc31681410a56 0xeba044c76d0cba)) (q (w 0x5ec0c6817d0dba 0x3f44a180890762 0x197433784b90112 0x136c4b840898eda) (w 0x168c16087470036 0x19bc212817b057a 0xebc08186510cda 0x14ac328862d0cde)))) (q (q (q (w 0x13e403840918e5a 0x1db40ae81a3042a 0xeb40488767013e 0x178406540918ce6) (w 0x2c290881b1206 0x8040418627042a 0x178443540838eb2 0x80404180f51392)) (q (w 0x1d6410a862706b2 0x19bc0d181028107 0x293205dc6510c5a 0x2ec3b38815098a) (w 0x15fc336859f1036 0x189c048852b0ca2 0x1c404440bb8eb2 0xeb4339821509f2))) (q (q (w 0x2ec3a3890b00e3 0x219c0be80b28113 0x2440c683b08167 0x22405983b08177) (w 0x40c33740898122 0x2ec04486510c5a 0x5ec04887b10a56 0x5403886c70113)) (q (w 0x1c604487830282 0x1e0c00a821512da 0x2260b080e4802b 0x11414b82d10015) (w 0x8ac456877900ce 0x71a033c64106a6 0x15e412d82870396 0x1e1c0338767046a))))))) (q (q (q (q (q (q (w 0x92c3b6409180e2 0x1a3c39b8323111e 0x8540fc82b9018e 0x19c3b3815d0eb2) (w 0x2a059c0710f0e 0x10405980bb8a4a 0x24603887870122 0x1c43c38067019d)) (q (w 0x1cb404883590eb2 0x1c8c3474067802a 0x5743ac82150572 0x1dea048c0710f0e) (w 0x223443b87370556 0x1db402f868f0cae 0x1de41cf88ad0422 0x1d9c1a986450036))) (q (q (w 0x1c43c383ad0122 0x4940b982c88123 0xd4c0f68307044a 0x18c43bd40b38c8a) (w 0x7ec12880a50422 0x6c059800b0082 0x2ce11a851506a6 0x7ec12882af046d)) (q (w 0x32e11a800b0082 0x1a3a06cc7ad0215 0x34c00180dd8f5a 0x1c43c3873701b2) (w 0xae40734007800e 0xeb406e805e81a7 0x204a06cc0710f0e 0x21dc1088251008a)))) (q (q (q (w 0x1dfc1d0800681cb 0x34c39b80d901ca 0x32c0f680a50ef6 0x2440598767046a) (w 0x39a003c0710f0e 0x2cc3b3800706b2 0x1c43c380670122 0x1e3c180150e5a)) (q (w 0x81415582b70055 0x204c1d1803d00b6 0x33407082890016 0x30a015c759045e) (w 0x33445681a711be 0xf450b8758807b 0x1db404f86570ece 0xc6201ec0710f0e))) (q (q (w 0x2c0ef800d0116 0xf407082890056 0x1cb40388787026e 0x1c3a38783002a) (w 0x288c06e8214802b 0x1c43c380150e6e 0x1e00387470f06 0x85200ac0270e59)) (q (w 0xae3c3868f134a 0xf6003878300e2 0x20344be80170241 0x4542d386b9109a) (w 0x1e0c003855d007a 0x20d41a98014802f 0x5c115895507e6 0x1c038878708ce))))) (q (q (q (q (w 0x5c00d8014802f 0x5600380710f0e 0x1d9c00387c30f05 0x6443474015802a) (w 0x1e1c00a8215002f 0x1e0c05c800700e2 0x1a3c02f4007800e 0x1d1c2b7823e802b)) (q (w 0x10a42f582b50492 0xcc400877b0396 0x15c426885b30422 0x17c20e867f11ee) (w 0x182432f86630cc2 0x14740388787075a 0x16cc4354033800e 0xf6003823f0396))) (q (q (w 0x79c2b882230bd5 0x19e00382b5057a 0x1c43c3821111ed 0x15bc033803d000e) (w 0x19e2e58786807b 0x281c39b408b80e2 0x21c420e876d0972 0x16b43cc8671057a)) (q (w 0xfcc10f859f03ce 0x22c01e88a30ae2 0x1c28e80710f0e 0x1fbc041403d8ef6) (w 0x8443b380270e5a 0x1e1c47b82a7107e 0x1d1c2ba851d00e2 0xfca01ec007007a)))) (q (q (q (w 0xf4041c8a303fa 0xcc0388787000e 0x17440a980ce807b 0x22e00380710f0e) (w 0x19041cf80a30aa1 0x249416b841c8123 0x22c002409f859a 0x1c187803d0ae6)) (q (w 0x147401d80ba800b 0x12c400b87848117 0x1344002841d1132 0x1c28e8033007a) (w 0x28e03887870c82 0x2963c285df1025 0x5e4052819109c5 0x14dc00e8021076a))) (q (q (w 0xaf405183df0266 0x1074186808b0e8e 0x15cc0198641000a 0x1c01e851d09a2) (w 0xa2002c0710f0e 0x27c40081b9061a 0x190400281e7015a 0xcc28e80710f0e)) (q (w 0x16003803d0ae6 0x195c3d281cb04f1 0x1600380050eda 0x1c43c380170245) (w 0x1410a8759000e 0x5e1cf8766800b 0x1a3c22782690f09 0x1e1c2b980330322)))))) (q (q (q (q (q (w 0x1c485874700e2 0x9c340872c803b 0xeb402f80710f0e 0x189c3ac815d0ece) (w 0x3a010c007000a 0xaf4041800f90e2 0xcc03887870ade 0x1c00286270eb2)) (q (w 0x21f201ec01d0ef6 0x46405387d30816 0x23dc04182110626 0x2143b382eb0032) (w 0x1d1c01380210e5a 0x1c43c3801d007a 0x1431387590066 0x20fc3a3401d800e))) (q (q (w 0x14740ae82070ece 0xcc041802192fa 0x189c3ac80710f0e 0x1db201ec007000a) (w 0x147401e805f8122 0x1c43c385710b96 0x1c00286270eb2 0x189c0108758807b)) (q (w 0x79c03a868f000a 0x1c01e8573003a 0x17c03887870066 0x147403887870b96) (w 0x189c3ac803d0ae6 0x52002c007000a 0x560388787075a 0x1c43c3868f0429)))) (q (q (q (w 0x861188736803b 0x72019c8cf0009 0x1e1c00a801702ba 0x24f43ac401580e2) (w 0x9c3c340178e5a 0xe7c3c3401d80e2 0x64a01ec071004f 0x1eb424d873712be)) (q (w 0x6c23383f70086 0x1e1c4568353074a 0x1c002801500e2 0x8940f889ba8087) (w 0x22b402283530c8a 0x1eb4046873680bf 0x10c02f800b01d6 0x1c43c38007115a))) (q (q (w 0x942021c01506a6 0x11741a081090592 0x2c41f4811b133e 0xec189877b0936) (w 0x2c00682030082 0xbf418483070eb2 0x10c31082e90c1e 0xd4c00d84670902)) (q (w 0x54002862f000e 0x52006c03d0eda 0x1d62006c00d1082 0x142b28015001e) (w 0x334130400f857a 0x2c1cf81f71022 0xd344038a71005e 0x251c396800f0c4e))))) (q (q (q (q (w 0x1c43c383ad057a 0x343a38015000e 0xad41324005800a 0xcac3968149128e) (w 0x7d40e1822f00a2 0x1d6425c862705fa 0x79c39b82590cde 0x1c3b68657111e)) (q (w 0x140068747002a 0x160388787073e 0x1d9a006c7230029 0x3e3ac80051186) (w 0xb7200dc1910029 0x3c00d81e7046a 0x1c43c380330e8e 0x1d640028767000e))) (q (q (w 0xc0439b400d801a 0x287439687ad003a 0x3417f8015000e 0x31c388800a801f) (w 0x7d4151807f0e5a 0x1d1c48587b103ce 0x189c0388787001e 0x54006800705fe)) (q (w 0x1c1bc8722800f 0x1d9c0748015001a 0x640264005800a 0x2dc3d0400785da) (w 0x18b4521400d817e 0x138c3c3400f8cba 0x3ec05480aa802b 0x6e00287728033)))) (q (q (q (w 0x23ca00ec22d05c9 0x13c00d402f8ae2 0xee17180ee8067 0xc3201ec30b0261) (w 0x12640cd40418cce 0x13600f886c8087 0x702027c48f0209 0xef414d405f8d2a)) (q (w 0x1d62eb81d880e3 0x1e1a03fc62d02c5 0x197c3c340838c86 0x22e3308786810b) (w 0x1e1a046c6410f0d 0x1a0c3c340918d22 0x28e3458786813f 0x1e1a052c6870f0d))) (q (q (w 0x173c3c340a78b92 0x2ae34287868153 0x1e1a056c6890f0d 0xe5c3c340b3871e) (w 0x2ee1cc87868173 0x1e1a05fc6930f0d 0x1a343c340c389d6 0x32e33984f6818f)) (q (w 0x13d2067c6730ba5 0x19cc27940d38ce6 0x376095873681b3 0x1cda070c1430e6d) (w 0x17439b40e5825a 0x15e02b873680bb 0x1cda066c0cd0e6d 0x31439b40c98192))))))))) (q (q (q (q (q (q (q (q (w 0x39e1bf8736818b 0x1cda074c3750e6d 0x6ac39b40eb8352 0x3d60a7873681df) (w 0x1cda07dc14b0e6d 0x16c39b40d181a2 0x40e0a6873680b7 0x1cda02ac0550e6d)) (q (w 0x131c39b4105833a 0x42e26487368213 0x1cda086c1ad0e6d 0x55439b4111845e) (w 0x4660a88736822b 0x1332031c13700c5 0x4dc12b411b826e 0x48e12a82fa8243))) (q (q (w 0x43608681090a1d 0x362092c0dd0015 0xdba06cc47902ea 0x84135803d01ca) (w 0x134c06a881c8043 0x45602a81148253 0x19741b5892f0cf1 0x4b62bb898a8257)) (q (w 0x1ee150807b0dc5 0x4c630586070aa9 0x20f2099c0910005 0x21420e41378176) (w 0x39c14840858116 0x286426780f48117 0x144425580cb10ca 0x4fc458839308aa)))) (q (q (q (w 0x3d634a870d036a 0x160c22786950fad 0x2ec05c806c8283 0x6bc07383d08287) (w 0x38c0228142828f 0x31a0a4c2b3019e 0x1cb2041c2750106 0x1d2063c7670f46)) (q (w 0x236c2c2854d109e 0x102441e80f500e2 0x1d60da86950f9a 0x17b425580cb0145) (w 0x15c2065c7cd0a22 0x1c42f68419019e 0x20f422a80f5027e 0x102414f8075055e))) (q (q (w 0x1c340798865109e 0x6d434a87cd003e 0x33e06e818280eb 0x99207ac1ef1481) (w 0x14c21b842b011e 0x153c04183f280a7 0x52e0668322811f 0x5360da86950a21)) (q (w 0x1faa0a7c1b7102d 0x3bc458415181de 0x26d4073415385be 0x17bc22a814282ab) (w 0x37408c415d80ce 0x16f4087806682c3 0x143c3e685ec82c7 0x5d6051850e82e7))))) (q (q (q (q (w 0xa02065c0cb0a25 0x4543f54179907a 0x8208ac15101ca 0x3ac0ad40218616) (w 0x2c40c1415b86b6 0x5f605d828e82f7 0x9ac005418987a2 0x374265828d00a6)) (q (w 0x1540ac811901ca 0x15e405f815c80a7 0x30c02140dd85c6 0x46645e80388087) (w 0x4b6048812d0285 0x32021c06b0085 0x19c169400d92f6 0x446088814a80d7))) (q (q (w 0xafa0a5c1f906b2 0x15e42f7415d8366 0x48c20e418d80ce 0x5cc00a841c8323) (w 0x58c22a81ff0246 0x57413a80ca8247 0x6dc091415d88aa 0x2fc05d8143051e)) (q (w 0x50a0c9c7470036 0x6d405f80bb02ba 0x6d41ab818882bb 0x1e0a0c4c22d017e) (w 0x572015c1930056 0x1d9a0aec0bb107a 0x285c3a84193827e 0x624059813f0ec2)))) (q (q (q (w 0x1c9a0c4c01b0f06 0xac00d8189027e 0x66e09f873e8313 0x626015801b0312) (w 0xc09f88e30ea1 0x169c015801b017e 0x6240cec1db0ad6 0xac00d819b0f06)) (q (w 0x2fc09187668057 0x48e00d81b7051e 0x50a0c4c1ff0321 0x4fc00d80bb0246) (w 0x11540c441238036 0x30c05f81430146 0x1d22061c01b002a 0x17c42c288790926))) (q (q (w 0x14440b987cd00ce 0x6dc22a82f30a1e 0x4fc0a187410e7e 0x30c00d80bf0166) (w 0xac00d81230132 0xae3a38783033a 0x32a054c0a90281 0x2fc22a8141093a)) (q (w 0x50c0db80bb059e 0xac1ad82750146 0x165c00c41238036 0x15c07d86e713da) (w 0xb3c314849d1156 0x5042f680cb039e 0x9d40db813f08aa 0x51c05580a3015a)))))) (q (q (q (q (q (w 0x48c0a780bb059e 0x6c0a180bf0056 0x127422a80ca8033 0x18a02bc1b7059e) (w 0xb3c455804d0876 0x5042f680cb093a 0x28c00c80c308aa 0x2ec16780bf04ea)) (q (w 0x6c0a181b70056 0x136085841c8033 0x5cc287810d014e 0x2ec16780bf08aa) (w 0x6c0a181b70056 0xbcc3b340638032 0x195c136825d06c6 0x8e41db8197049e))) (q (q (w 0x8da051c7cd0f06 0x107412884ad038a 0x22ac31480590476 0xb3c02b81b7008a) (w 0x1c7c3a94045829e 0x2a0422c833680af 0x1143b3805705e6 0x17c41fa80a301ee)) (q (w 0x29405387cd0076 0x18bc28a850f013e 0x2fc06e845502e6 0x2e409f80b30f06) (w 0x6dc01580bb059e 0x18c00c801b0286 0x11543e5850e8057 0x6dc00c802b0b4e)))) (q (q (q (w 0x1e0c00d80bf0286 0xae33481388033 0x11617581e50621 0x38a02cc4b90a09) (w 0x169c5334063903e 0x2ec0bc8142813f 0x29605987528147 0x6c3c189a51106)) (q (w 0xf4407781428157 0x50a061c0e7015b 0x1d1c1aa80c305c2 0x6c00c8091013e) (w 0x48204fc7830156 0x9e04880a3004e 0x28e3a3801f0ecd 0x9a055c13b0621))) (q (q (w 0x1ff404f402786a2 0x1640ac409f8f06 0x16624780b101fe 0x83c1f7810107fd) (w 0x265c34e87090dda 0x22fc0ea80df01ae 0xbac3d587f1009e 0x5f4056404f891e)) (q (w 0x30e04880ad839e 0x1540a2828503a5 0x26405981430e82 0xd6c0c7835101d6) (w 0x6404f801b0f06 0x4d405987288197 0x6c3c180cb0e4a 0x27c00d80c30032))))) (q (q (q (q (w 0x35e38f818e8197 0x35c06ec71f0e49 0x35e065801b0f06 0x2440d0888f00ad) (w 0x6400d809f00af 0x32c06b80dd0f06 0x77c05540cb8f06 0x1e0c065801b06a2)) (q (w 0x30a055c72d0eb2 0x30a06bc1df1152 0x2ac06b872500ae 0x6c00c87830196) (w 0x1640274057813e 0x1dac0c68569087a 0x22fc3d580af043a 0x1d84276806f00aa))) (q (q (w 0x2cc09f81430e82 0xf0404c8091039e 0x2cc3b6404f826a 0x6c02781df0f4a) (w 0x6402b8783013e 0x13e04f801b0186 0x15c027893d0031 0x181404e8336809f)) (q (w 0x3b42cf806b0a2a 0x195c179897d0cda 0x8a43a880b30ea6 0x30c048873d069e) (w 0x164008819280b3 0x15c3c1809f0036 0x292008c019009e 0x64008804f111e)))) (q (q (q (w 0x52c3a340118036 0x4cc00d40198e5a 0xd543a340118022 0x9f41228158809f) (w 0x50c05c83c100aa 0x1c341c4812080af 0x20c400840598d2a 0x1b8a035c7830b4e)) (q (w 0x27e42b8a2709aa 0x23543e082090251 0x2ae066872c814b 0xa7a052c3f10149) (w 0xb8c0a34025804a 0x11ca057c69506aa 0x229400840b981b2 0x35e47689dc8197))) (q (q (w 0x1e0c2c1804b0089 0x1600d835b000a 0x1e0c00281390ef5 0x62002c0110ca2) (w 0x28c0028759111a 0x1d1c008865101fa 0x1fa002c06b0036 0x66008878305d6)) (q (w 0x5640c1805b0249 0x16e02a88b0808b 0x1fe31685c10bf1 0x14206cc5bd05f5) (w 0xa06ec389078e 0x24cc09540df8d2a 0x16c0ac40e38f82 0x3b60e780cd00b7))))))) (q (q (q (q (q (q (w 0x3be10280d10655 0xcec51381990575 0x1faa07bc06b0022 0x8540ab876d044e) (w 0x4400d87830d2a 0x3fe0ab875881f7 0x11600d81cf0089 0x602080c6950429)) (q (w 0x114435d805d079a 0x7cc13580210c12 0x8543ac801b039e 0x1744d0804480bb) (w 0x164c15d40458eb2 0x22626a808901ee 0x3de07d816d0021 0x264085c0530fd5))) (q (q (w 0x43603581cf01f6 0x1f02090c8c50f05 0x1db40078a270112 0xd5c088810d0396) (w 0x1ac09087590156 0x1944075856b0c5a 0x1d9c3c180fb0022 0x1543f5400f81ee)) (q (w 0x3e007872c8113 0x3c002c00501f5 0x55c3c1400f8e5a 0xf9c0e840f78022) (w 0xb406b813d0482 0x3b408b800b0972 0x3dc3ac80ab003a 0x72c44b84d50bf2)))) (q (q (q (w 0x3cc3bd825f0526 0x247402a877f050a 0x15ac04c83911162 0xe24328876d0c5a) (w 0x1cb405180eb06a2 0x73c07d80110f06 0x3e007832f00d6 0x1db404c80ab0215)) (q (w 0x1446789090eb2 0x3ec396876701d6 0x16007806b039e 0x6542df843f122d) (w 0x1fc49685f9112e 0x154142877b0916 0x1db404c88b100de 0x3c31a83ad01f6))) (q (q (w 0x1407583890022 0x112002c72d00d6 0x38a007c06b02a2 0x1dec109859307ae) (w 0x29419d809f00f6 0x3c3b682f3144e 0x32c25c84bb097e 0x43bf862d0242)) (q (w 0x3ec3c1856b0022 0x127c2698060803b 0xfe42e08065142a 0x8640938561141e) (w 0x1ac3c1856b003a 0x43bf848f075a 0x3f407d801101b6 0x167c132401d800a))))) (q (q (q (q (w 0x4425c81030de6 0x277c3b3402d80d6 0x1140a8810c808b 0x443c181570eda) (w 0xa9448d89a0808b 0x1d1c03580450eb2 0x1d9a022c767003a 0x101c12940198032)) (q (w 0x235410880d509a6 0x181c306833b0f82 0x2c00787e50eda 0x7e406880c9005a) (w 0x643ac804f054a 0x743a3827f008a 0x73c3b380010efe 0x607d801100d6))) (q (q (w 0x1bcc50485a50061 0x1e0c00880fb0ca2 0x6604e86c4801f 0x1684015811d0ded) (w 0x12ec00886510f06 0x77c47180fb097e 0x44a00ec7830ad6 0x13543ea89530532)) (q (w 0x140401a800f0b4a 0x9f2007c66b1412 0x72413385dd00aa 0x89407a88b1052a) (w 0x182c06880c90016 0xb2c17e82a503f2 0xd3c0a9838904fe 0x1db407f806b039e)))) (q (q (q (w 0x400887830712 0x3f425c80dc8057 0x40658215000a 0x3a000c02b0e8e) (w 0x40ef89af003a 0x194401587471416 0x123c008862d0f06 0x2a000c00501f6)) (q (w 0x400d400581de 0x3ec26080ca8003 0x3e29580018002 0x2008c5810001) (w 0x189c000401d87ba 0xb610080008057 0x2018c1dd0001 0x79c00040358afe))) (q (q (w 0x1862908000808b 0x2032c5410001 0x14dc000406b8a7e 0x1ee2d9800080df) (w 0x203fc57d0001 0x82c000409d8a6a 0x2962d68000813f 0x2055c2830001)) (q (w 0x1f8c00040cb8316 0x35640d800081a3 0x206bc7310001 0x87c00040db855a) (w 0x38e3d4800081bb 0x2076ca490001 0x15c400040ef90d6 0x3de3df800081eb)))))) (q (q (q (q (q (w 0x207dc4350001 0x147400040fd8e42 0x40e42f800081ff 0x2007c00f0d31) (w 0xcc000402f805e 0x2600480008067 0x2085c1a50001 0x85c000410d8372)) (q (w 0x44e16c80008223 0x208bc1f50001 0x25c000411d853a 0x21e0438000812f) (w 0x2090c9f10001 0x61c0004037806e 0x48e09d87c68003 0xff2092c97d025d))) (q (q (w 0x5dc39341278ade 0x4ae0f0873e8253 0x4be3a8851f0ea5 0x3f2081c0870205) (w 0x3fc2bb83f1037e 0x3d406e41358c8e 0x4e209ec0ff0273 0x40c20b80ff026a)) (q (w 0xa40208a2c8273 0x3f403781cb021a 0x34a014c0ff0aee 0x185438184b7071a) (w 0xa40e5810d145a 0x5ac09e800101fa 0x620b80ff0272 0x1fac01883c313c1)))) (q (q (q (w 0x73a018c087030a 0xc442a4041936a 0x994136802301ee 0x15e4043827f0226) (w 0x26413640318836 0xfc407b81bf0552 0x45207ec0ff0aee 0x8c1324141936a)) (q (w 0x28b2065c0cb028b 0x3d404c80cb0396 0x3f424f812f0082 0x183430380310282) (w 0x2aa097c0010082 0x45442a8131080a 0x9941368023136a 0x15e4043827f0226))) (q (q (w 0x2742a840238836 0x9940b282710552 0xa3c06984b701c2 0x26d408a8051020a) (w 0x10409780230256 0x3fc00086070c1a 0xa409e40018836 0x1824308813902d6)) (q (w 0x1cb2000c4170002 0x4011c759024a 0x14a000c023008a 0x2643f5838d01f2) (w 0xc407e849f11ea 0xa60a881cf0c8e 0x21c13f808904c9 0x2f40af4031839e))))) (q (q (q (q (w 0x4ac3b3813b0083 0xa4094816b0062 0x46c25584ad0c5a 0x12e410640298002) (w 0x8c01480010063 0x600084b914a6 0xa64da81850229 0x191c07f80f502d1)) (q (w 0x1b2044c7530ea2 0xac4078804701c6 0x23c41f880f70ff6 0x11e07f84970aee) (w 0x32c036c3fb0ed9 0x3d404c89b5039e 0x2c4029409d8112 0x32c0e587eb062a))) (q (q (w 0xbac0c280f50132 0x46c3ac876700a7 0x11c04e80291172 0xa60b8800108c2) (w 0xe2c0328a2504e5 0x374307827706de 0x26d407480e501ea 0x199c20d841701fe)) (q (w 0xc4c25c817a8157 0x3943b382eb0cde 0x19444da80eb01d2 0x118402380aa817b) (w 0x1d9c04d876c808f 0x11c04dc089136a 0x114000802902e2 0x26c05e87588053)))) (q (q (q (w 0x6000802902e2 0x1072014c1030269 0x44c136801d04de 0xf407d808704fe) (w 0xf60c280290c12 0x21c13f81450225 0x1d1c1758040808f 0x18b43ac87670e5a)) (q (w 0x401e8185008e 0x1d9c049876c8083 0x1060208089008f 0x22612682550839) (w 0x14a020c0010082 0x1d644da876701d6 0xf60208001007a 0xfc4014860d0171))) (q (q (w 0xf404e8647092e 0x2240b880410002 0xa601180018002 0x26d418980b102b5) (w 0xbac11e876705d6 0xa400087590ece 0x60b880010136 0x1d1c1f381270ef5)) (q (w 0xb40df80fb07a6 0x3d407780d500de 0x401580ff0e5a 0xca014c9c10c8e) (w 0xa6000802902aa 0x118433382ff0c49 0x2943cc841d0eda 0x401580ff00f6)))))))) (q (q (q (q (q (q (w 0x5c4014859f0c8e 0x28043b640018036 0x24417180b30bd2 0xa6000857900ce) (w 0xb60e7818500f9 0x24402280990bd1 0x22bc019c06701ea 0x401487590e8e)) (q (w 0x19c09b812c8053 0x7600e8064807b 0x4ca014c0290ecd 0x600d80290002) (w 0x6c00088470075 0x202014c01b007a 0x10600d800105c6 0x3fc0338077011d))) (q (q (w 0x240424053811a 0x182407f806700ee 0xa4020800980a6 0x17c2014c0010af2) (w 0x1a542278099008a 0x17c017804c8083 0x15dc34a8039089e 0x26402288d2805f)) (q (w 0x8a432880f50d2a 0xa43ac82330002 0xf400440298036 0x6c014800101ea) (w 0xa602280ca8013 0x6a026c0f50132 0x33a029c30f0202 0x4029405f8192)))) (q (q (q (w 0x32408e40018012 0x42428640098606 0x91c3a34053802a 0x2032c97d0eb2) (w 0x42a033c01b0712 0x18b400080650ca2 0x42c3a3406780ce 0x18b445284b900a2)) (q (w 0x40d783890ca2 0x1e2028c01b00ce 0x43ac8389136e 0x409f801b00a2) (w 0xdc2d840518036 0x14401780510002 0x1b4026402f807a 0xde0008389039e))) (q (q (w 0x419782630145 0x1d640178051006e 0xde428876c805f 0x1a5402280710e19) (w 0x44da805901ea 0xca01ec02f00a2 0x4017803d004e 0x2682013c01b00a2)) (q (w 0x39c193802f81a2 0xce17e802b0692 0xf600080270036 0x4fc00d89b501bd) (w 0x4013803d0036 0xc0c06483268003 0x1cf44848752804f 0x12201ec0010ea2))))) (q (q (q (q (w 0x233c0004049846e 0x44126801c809b 0x1243f5401d810e 0x21c13f80110716) (w 0x7422880210002 0x1cb4092804d0e8e 0xda200ec7670eb2 0x6ec54088850032)) (q (w 0x12fc007887f0436 0x25bc4be80b50026 0x195c3da87f51212 0xbac00e876d145a) (w 0x1cb43ac81250ece 0xe24007c0010c5e 0xd3c4f088b08027 0x81c3a340118022))) (q (q (w 0x1e944be81cb0022 0x1d6400780130eda 0x2402e8004801f 0x4617f802b061e) (w 0x199c072827712cd 0xbfc073802b0836 0xf3c02f800a8027 0x26841958a05013e)) (q (w 0xbfc00180e70056 0xc1e180d08033 0xf3c0b0800a803b 0x28142658439013e) (w 0xac4d080190656 0x39c008801305fe 0x46073801d0006 0x1db43b381670121)))) (q (q (q (w 0xd24017893e8027 0x39c00180110026 0x1cf2007c00f0056 0x43a88725039a) (w 0x188403080048023 0x1d1a002c0090056 0x25c3b38759119e 0x2c402d40098002)) (q (w 0x1db417683130062 0x73c3ac80090712 0xb8c031400981d6 0x403f835b0096) (w 0xcbc05140138e8e 0x22bc3ac40138026 0x1d6200cc0130ece 0x4c00ec389006e))) (q (q (w 0x2600780090032 0xc8c193809f1305 0xac07380cd06ae 0x2600780090027) (w 0x143c20e88310029 0x167c3e680a500f6 0x3e01d844f0d2a 0x10200ac747035e)) (q (w 0x2400a401980fe 0xe2401f8752802b 0x6411c81af0022 0x48a008c009002a) (w 0x5400c8011003a 0x2bc3a340118012 0x143c27280ec802b 0x179c2f787cd107a)))))) (q (q (q (q (q (w 0x1fc3b3810f0b7a 0x40d7844f0d2a 0x24008808b002a 0x1fc0218a728023) (w 0x14c05f8039089e 0x12640d78119017e 0x50a004c0090022 0x1fc338859f0516)) (q (w 0x2426088a50122 0x1bdc0f185568023 0x17cc2d182ef0f42 0x44200ac8310626) (w 0x5400c401d907a 0x1d6412180110012 0x2425e84c30e5a 0x23640074015914a))) (q (q (w 0x47c3a3400f8152 0x1cb43ac8019001e 0x3e00a80110012 0x5605087cd0039) (w 0x3e007801101bd 0xe422786950029 0x133a00ac0110932 0x1fc459814d0956)) (q (w 0x12640048039089e 0x400a83f70022 0x230c1294009801e 0xd6c3b387ef0422) (w 0xa2007c2e3006a 0x9fc008c087006a 0x244da81cf002b 0x6400780228033)))) (q (q (q (w 0x1343a3400f8eb2 0x3c3ac80198ece 0x4940168010801f 0x7c17187590e5a) (w 0x192008c00f0012 0x3e008800f0712 0x30c1ae80090029 0x4fc00b800f039e)) (q (w 0x2cc01e4011801e 0x5e04a827a802b 0x522008c0230021 0xd41718069014e) (w 0x4048800906b6 0x15a00ac015003b 0x36c086800b018a 0x2ec0a1805504ca))) (q (q (w 0x11404c80c30166 0x5c3a0400b839e 0x1f1c18981e302fe 0x74059831112fa) (w 0x2e00a800b0276 0x43c38a82210b89 0x1d843a0800113ea 0x2dc32983110166)) (q (w 0x223c450866f1046 0x2c00e800f0982 0x4fc0078011002a 0xd4039400b801e) (w 0x3e005874705c6 0x19dc2de86cd0bd9 0x11434a86510c5e 0x1d82008c0010132))))) (q (q (q (q (w 0x5bc00088cf000e 0x8e4005835d0d2a 0x362003c759001e 0x22c433b801588aa) (w 0x5e02286950726 0x1e003800b0021 0x19440d78389123d 0x16a4177813b001a)) (q (w 0x254418883190b46 0x2c3ac800703ae 0x540874007801e 0xf43a887eb071a) (w 0x402286950472 0x4328862f002e 0x115443185f88023 0x26434a862f0fd6))) (q (q (w 0x5c02340158002 0x167c328862f002a 0x4600880011062 0x125407980750049) (w 0x5634a81b50012 0x1dac1f484850181 0x1c3400a80e90ede 0x18bc004813b06a2)) (q (w 0x168c00680010d2a 0x229417788310b52 0x75c18888510632 0x159411c80110eb2) (w 0x1c007800b0002 0x36004877a800f 0x4842f787cd02e9 0xb8c05f814308aa)))) (q (q (w 0x31c01a81af001f 0x4fc00580070eb2 0x17b2008c747000e 0xad4042844b00f6) (w 0x58c507875b0106 0x1c943a882190abe 0xc4a00ac0010eae 0x2b40b784ed136e)) (w 0xd7400a8123017e 0x1c0088239017e 0x1c09f80090016 0x23)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102),(1,2097333),(2,1022420481653178396),(3,12953485439),(4,1646785),(5,12953485409),(6,1581128),(7,8560158537848785453152),(8,12953485464),(9,106115020038172),(12,12215189557),(13,192),(19,9002857885867424505884),(21,2007221),(25,106115154485276),(26,1908905),(34,1941548),(39,106115288703016),(53,1099008066618687652),(76,12953460780),(104,103366442524835),(107,12148056210),(115,106115557138460),(131,36876074749801035976720409),(139,12148056108),(153,12953493630),(159,12953510014),(162,71334002942205097625813036),(174,972883632652796000),(218,106113677860960),(401,846777897163456660),(586,119311441272928),(842,17248559200),(1094,8188076061),(1232,99516675170332),(1242,8523620381),(1307,463918595274367014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2449577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x3e0da8035001d 0x57200aca370001 0x86400a875b092a 0x243ab800f0e7a) (w 0x6200ac0010ea2 0x440038015001e 0x1e003813f0016 0xc8a005c14500d5)) (q (w 0x9c06880d71342 0x26d4003802b01ce 0x2a007c007009e 0xac00480450132) (w 0x1c0738005022e 0x1944083872c800b 0x1410c800d0ace 0x26d4000800f0ece))) (q (q (w 0x194444680070026 0xe00180068003 0x1a000c0010d2a 0xcc000c0010266) (w 0x4fc328888d000e 0x6c00186950002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h42 h56 h58 h60 h62 h64 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449577 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z905,(R Z1844 u164 164),(R u57 Z2927 57)⟩,⟨(R u71 Z364 71),(R (R Z1098 u30 30) u150 150),(R u60 Z2229 60),(R u95 Z3246 95)⟩,⟨Z551,(R u121 Z1270 121),(R (R Z2458 u64 64) u176 176),Z3703⟩,⟨Z768,Z1540,Z2689,(R (R Z4133 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z67 65),(R Z940 u3 3),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨(R u65 Z415 65),(R u7 Z1148 7),Z2276,Z3322⟩,⟨Z599,Z1331,(R u121 Z2523 121),Z3868⟩,⟨Z790,(R u95 Z1594 95),(R u62 Z2758 62),Z790⟩⟩,⟨⟨Z181,(R Z993 u148 148),Z2026,(R u121 Z3036 121)⟩,⟨(R Z462 u42 42),Z1196,(R u62 Z2345 62),Z3427⟩,⟨Z665,Z1381,Z2593,Z3983⟩,⟨(R u65 Z843 65),(R u95 Z1638 95),Z2824,(R u65 Z843 65)⟩⟩,⟨⟨(R Z296 u69 69),Z1028,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z509,Z1225,(R Z2408 u39 39),Z3547⟩,⟨(R u7 Z716 7),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2651,Z4034⟩,⟨Z880,(R (R Z1759 u97 97) u106 106),(R u120 Z2900 120),Z880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z909,Z1865,(R u121 Z2931 121)⟩,⟨(R u71 Z368 71),Z1121,(R u60 Z2233 60),(R u95 Z3256 95)⟩,⟨(R (R Z571 u28 28) u140 140),(R u121 Z1277 121),Z2482,Z3753⟩,⟨Z772,(R u95 Z1580 95),(R u37 Z2703 37),Z4141⟩⟩,⟨⟨(R u65 Z71 65),Z948,(R u101 Z1932 101),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨(R u65 Z427 65),(R u71 Z1167 71),(R u37 Z2291 37),Z3328⟩,⟨Z628,Z1338,(R Z2537 u97 97),Z3944⟩,⟨Z796,(R u95 Z1600 95),(R u62 Z2773 62),Z796⟩⟩,⟨⟨Z186,Z997,(R u120 Z2049 120),(R u121 Z3040 121)⟩,⟨Z472,Z1209,Z2370,Z3469⟩,⟨Z689,Z1421,(R Z2616 u179 179),Z3991⟩,⟨Z859,Z1643,(R u120 Z2834 120),Z859⟩⟩,⟨⟨(R u71 Z321 71),Z1051,Z2188,(R u62 Z3166 62)⟩,⟨Z520,Z1235,Z2415,Z3632⟩,⟨(R u71 Z733 71),(R (R Z1472 u30 30) u157 157),(R u60 Z2661 60),Z4050⟩,⟨Z884,Z1773,(R u120 Z2907 120),Z884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z917,Z1870,(R u121 Z2935 121)⟩,⟨Z387,Z1126,(R u60 Z2243 60),(R u120 Z3299 120)⟩,⟨Z578,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2486,Z3816⟩,⟨Z777,(R u95 Z1584 95),(R u37 Z2714 37),Z777⟩⟩,⟨⟨Z155,Z961,(R u101 Z1936 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z440,(R u71 Z1174 71),(R u101 Z2313 101),Z3384⟩,⟨(R Z647 u69 69),Z1355,(R (R Z2563 u58 58) u178 178),Z3954⟩,⟨Z801,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2786,Z801⟩⟩,⟨⟨(R Z269 u5 5),Z1017,Z2055,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z483,(R u120 Z1215 120),(R (R Z2381 u106 106) u126 126),Z3505⟩,⟨Z699,Z1426,Z2642,Z4017⟩,⟨Z868,Z1658,Z2843,Z868⟩⟩,⟨⟨(R u7 Z339 7),Z1060,(R Z2195 u171 171),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z526,(R u57 Z1245 57),(R Z2430 u103 103),Z3651⟩,⟨(R u95 (R u71 Z745 71) 95),Z1527,(R u120 Z2674 120),Z4059⟩,⟨Z894,Z1799,(R u120 Z2911 120),Z894⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z926,(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨(R u1 Z396 1),(R u7 Z1135 7),Z2267,Z3317⟩,⟨Z595,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z3824⟩,⟨Z782,(R u95 Z1589 95),(R u101 Z2736 101),Z782⟩⟩,⟨⟨Z161,Z970,(R u101 Z1940 101),(R u57 Z3012 57)⟩,⟨Z451,Z1184,Z2329,Z3390⟩,⟨Z653,(R (R Z1365 u28 28) u155 155),Z2589,Z3972⟩,⟨(R u1 Z814 1),(R u95 Z1634 95),Z2798,(R u1 Z814 1)⟩⟩,⟨⟨Z289,Z1021,Z2064,(R u57 Z3116 57)⟩,⟨Z497,(R u120 Z1221 120),Z2392,Z3521⟩,⟨Z704,Z1434,Z2646,(R (R Z4025 u42 42) u106 106)⟩,⟨Z876,(R (R Z1734 u33 33) u42 42),(R u120 Z2894 120),Z876⟩⟩,⟨⟨(R u7 Z344 7),Z1080,Z2220,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨(R Z540 u67 67),(R u57 Z1253 57),Z2435,Z3666⟩,⟨Z758,Z1532,(R u120 Z2680 120),Z4074⟩,⟨Z901,Z1818,(R u57 Z2922 57),Z901⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z906,Z1845,(R u57 Z2928 57)⟩,⟨(R u71 Z365 71),Z1109,Z2230,(R u95 Z3252 95)⟩,⟨Z557,(R u121 Z1271 121),(R (R Z2460 u64 64) u176 176),Z3706⟩,⟨Z769,Z1543,(R u120 Z2692 120),(R (R Z4134 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z68 65),Z944,(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨(R u65 Z418 65),(R u71 Z1161 71),(R u37 Z2278 37),Z3324⟩,⟨Z605,Z1335,(R u121 Z2525 121),Z3941⟩,⟨Z791,(R u95 Z1595 95),(R u62 Z2762 62),Z791⟩⟩,⟨⟨Z183,(R (R Z994 u28 28) u148 148),Z2029,(R u121 Z3037 121)⟩,⟨(R Z465 u42 42),Z1199,(R u62 Z2349 62),Z3443⟩,⟨Z680,(R u95 Z1384 95),Z2594,Z3984⟩,⟨(R u65 Z849 65),(R u95 Z1639 95),(R (R Z2829 u39 39) u56 56),(R u65 Z849 65)⟩⟩,⟨⟨(R Z298 u69 69),Z1032,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z512,(R u120 Z1226 120),Z2411,Z3548⟩,⟨(R u7 Z720 7),(R (R (R Z1469 u30 30) u31 31) u157 157),(R u60 Z2655 60),Z4035⟩,⟨Z881,(R (R Z1760 u97 97) u106 106),(R u120 Z2901 120),Z881⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z910,Z1867,(R u121 Z2932 121)⟩,⟨(R u71 Z369 71),Z1123,(R u60 Z2240 60),(R u95 Z3257 95)⟩,⟨(R (R Z572 u28 28) u140 140),(R u121 Z1279 121),Z2483,Z3754⟩,⟨Z774,(R u95 Z1581 95),(R u37 Z2706 37),Z4142⟩⟩,⟨⟨Z87,Z952,(R u101 Z1933 101),Z2999⟩,⟨(R u65 Z428 65),(R u95 (R u71 Z1169 71) 95),(R u101 Z2304 101),Z3351⟩,⟨Z631,Z1339,Z2541,Z3948⟩,⟨Z798,(R u95 Z1604 95),(R Z2776 u56 56),Z798⟩⟩,⟨⟨Z187,Z1000,(R u120 Z2051 120),(R u121 Z3041 121)⟩,⟨Z477,Z1210,(R (R Z2376 u106 106) u126 126),Z3472⟩,⟨Z695,Z1422,(R Z2618 u179 179),Z4001⟩,⟨Z864,Z1646,(R u120 Z2837 120),Z864⟩⟩,⟨⟨(R u71 Z330 71),Z1054,(R Z2191 u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z522,(R u57 Z1239 57),Z2418,Z3635⟩,⟨(R u71 Z736 71),(R (R Z1473 u31 31) u157 157),(R u60 Z2662 60),Z4053⟩,⟨Z887,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2908 120),Z887⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z919,(R u37 Z1885 37),(R u121 Z2936 121)⟩,⟨(R u1 Z389 1),Z1127,Z2254,Z3300⟩,⟨Z584,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2487,Z3820⟩,⟨Z778,(R u95 Z1585 95),(R u37 Z2716 37),Z778⟩⟩,⟨⟨Z157,(R Z964 u67 67),(R u101 Z1937 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z441,(R u95 (R u71 Z1175 71) 95),(R u101 Z2316 101),Z3385⟩,⟨(R Z649 u69 69),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R Z2565 u58 58) u178 178),Z3964⟩,⟨Z802,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u120 Z2791 120),Z802⟩⟩,⟨⟨Z285,Z1018,(R u120 Z2056 120),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R Z491 u106 106),(R u120 Z1217 120),Z2382,Z3506⟩,⟨Z701,Z1428,Z2643,Z4018⟩,⟨Z869,Z1712,(R Z2858 u103 103),Z869⟩⟩,⟨⟨(R u7 Z340 7),(R Z1072 u69 69),Z2217,Z3211⟩,⟨Z529,(R u57 Z1248 57),(R Z2432 u103 103),Z3661⟩,⟨(R u95 (R u71 Z748 71) 95),Z1528,Z2676,(R (R Z4070 u42 42) u106 106)⟩,⟨Z895,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2919 57),Z895⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z932,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨(R u1 Z398 1),(R u7 Z1139 7),(R (R Z2270 u106 106) u124 124),Z3318⟩,⟨Z596,Z1316,(R u57 Z2503 57),Z3825⟩,⟨Z785,(R u95 Z1590 95),(R u101 Z2742 101),Z785⟩⟩,⟨⟨(R Z162 u3 3),Z976,(R u101 Z1941 101),(R u57 Z3013 57)⟩,⟨Z452,Z1187,(R u62 Z2332 62),Z3412⟩,⟨Z656,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2590,Z3974⟩,⟨(R u1 Z817 1),(R u95 Z1635 95),(R Z2804 u126 126),(R u1 Z817 1)⟩⟩,⟨⟨Z290,Z1022,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨Z499,Z1222,Z2394,Z3524⟩,⟨(R u7 Z707 7),Z1437,Z2647,Z4026⟩,⟨Z877,(R (R Z1737 u33 33) u42 42),(R u120 Z2895 120),Z877⟩⟩,⟨⟨(R u71 Z361 71),Z1083,Z2221,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨(R Z545 u67 67),(R u57 Z1254 57),Z2437,Z3670⟩,⟨Z761,Z1534,Z2683,(R (R Z4105 u42 42) u106 106)⟩,⟨Z902,(R Z1839 u164 164),(R u57 Z2923 57),Z902⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z907,Z1848,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z366 71),Z1112,(R u60 Z2231 60),(R u95 Z3253 95)⟩,⟨(R (R Z569 u28 28) u140 140),(R u121 Z1274 121),(R (R Z2461 u64 64) u176 176),Z3746⟩,⟨Z770,(R Z1550 u126 126),(R Z2697 u124 124),(R (R Z4135 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z69 65),Z945,(R u37 Z1913 37),(R u121 Z2945 121)⟩,⟨(R u65 Z422 65),(R u95 (R u71 Z1163 71) 95),(R u37 Z2281 37),Z3325⟩,⟨(R Z621 u5 5),Z1336,(R u121 Z2529 121),Z3942⟩,⟨Z794,(R u95 Z1597 95),(R u62 Z2770 62),Z794⟩⟩,⟨⟨Z184,(R (R Z995 u28 28) u148 148),(R (R Z2034 u39 39) u56 56),(R u121 Z3038 121)⟩,⟨Z467,(R Z1205 u56 56),(R Z2351 u42 42),Z3445⟩,⟨Z685,(R u95 Z1385 95),Z2613,Z3987⟩,⟨(R u65 Z851 65),(R u95 Z1641 95),(R (R Z2830 u39 39) u56 56),(R u65 Z851 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1046 u5 5),(R u121 Z2109 121),(R u121 Z3149 121)⟩,⟨(R Z515 u3 3),(R u120 Z1227 120),Z2412,Z3550⟩,⟨(R u7 Z723 7),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u60 Z2656 60),Z4038⟩,⟨Z882,(R (R Z1763 u97 97) u106 106),(R u120 Z2902 120),Z882⟩⟩⟩,⟨⟨⟨Z35,Z911,Z1868,(R u121 Z2933 121)⟩,⟨(R u71 Z370 71),Z1124,Z2241,Z3258⟩,⟨Z573,(R u121 Z1280 121),Z2484,Z3756⟩,⟨Z775,(R u95 Z1582 95),(R u37 Z2710 37),Z4157⟩⟩,⟨⟨Z141,Z956,(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z431 65),(R u71 Z1171 71),(R u101 Z2307 101),Z3372⟩,⟨Z635,Z1340,Z2548,(R (R Z3951 u42 42) u106 106)⟩,⟨Z799,Z1606,(R u120 Z2780 120),Z799⟩⟩,⟨⟨(R Z189 u67 67),Z1009,(R u120 Z2053 120),(R Z3050 u124 124)⟩,⟨Z478,(R u120 Z1212 120),(R (R Z2378 u106 106) u126 126),Z3488⟩,⟨Z696,Z1423,Z2627,Z4002⟩,⟨Z865,Z1650,(R u120 Z2839 120),Z865⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1056,(R Z2193 u171 171),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z523,(R u57 Z1242 57),Z2420,Z3644⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1487 95),Z2663,(R (R Z4056 u42 42) u106 106)⟩,⟨Z891,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2909 120),Z891⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2937 121)⟩,⟨(R u1 Z392 1),Z1128,Z2256,(R u120 Z3310 120)⟩,⟨Z588,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3821⟩,⟨Z779,(R u95 Z1586 95),(R u101 Z2729 101),Z779⟩⟩,⟨⟨Z158,(R Z966 u67 67),(R u101 Z1938 101),(R u57 Z3010 57)⟩,⟨Z443,Z1182,(R u101 Z2317 101),Z3386⟩,⟨(R Z651 u69 69),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2582,Z3968⟩,⟨Z803,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2792 120),Z803⟩⟩,⟨⟨Z287,Z1019,(R u120 Z2057 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z493,Z1219,Z2385,Z3517⟩,⟨Z702,Z1431,Z2644,Z4019⟩,⟨Z873,Z1724,(R u120 Z2890 120),Z873⟩⟩,⟨⟨(R u7 Z341 7),(R Z1075 u69 69),Z2218,(R (R Z3232 u64 64) u191 191)⟩,⟨Z531,(R u57 Z1250 57),(R Z2433 u103 103),Z3663⟩,⟨(R u71 Z749 71),Z1529,Z2677,Z4072⟩,⟨Z897,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2920 57),Z897⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z935,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2941 121)⟩,⟨(R u1 Z402 1),(R u7 Z1141 7),(R (R Z2273 u106 106) u124 124),Z3319⟩,⟨Z597,Z1328,(R u121 Z2516 121),Z3854⟩,⟨Z787,(R u95 Z1591 95),Z2748,Z787⟩⟩,⟨⟨Z178,Z982,Z2011,(R u57 Z3014 57)⟩,⟨Z454,Z1193,(R u62 Z2339 62),Z3420⟩,⟨Z659,(R u95 Z1374 95),Z2591,Z3981⟩,⟨(R u1 Z823 1),(R u95 Z1636 95),Z2806,(R u1 Z823 1)⟩⟩,⟨⟨Z293,Z1023,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨Z500,(R u120 Z1223 120),Z2401,Z3545⟩,⟨(R u7 Z710 7),(R Z1444 u124 124),(R u60 Z2649 60),Z4028⟩,⟨Z878,Z1750,(R u120 Z2896 120),Z878⟩⟩,⟨⟨(R u71 Z362 71),Z1089,Z2222,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z546,(R u121 Z1265 121),Z2439,Z3689⟩,⟨Z764,Z1537,(R u120 Z2685 120),Z4113⟩,⟨Z903,(R Z1842 u164 164),(R u57 Z2924 57),Z903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z908,Z1852,(R u121 Z2930 121)⟩,⟨(R u71 Z367 71),Z1119,Z2232,(R u95 Z3255 95)⟩,⟨(R (R Z570 u28 28) u140 140),(R u121 Z1276 121),Z2468,Z3752⟩,⟨Z771,(R Z1551 u126 126),Z2700,(R (R Z4139 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z70 65),Z947,(R u37 Z1915 37),(R u121 Z2981 121)⟩,⟨(R u65 Z424 65),(R u71 Z1165 71),(R u37 Z2285 37),Z3327⟩,⟨Z626,Z1337,(R u121 Z2532 121),Z3943⟩,⟨Z795,(R u95 Z1598 95),(R u62 Z2771 62),Z795⟩⟩,⟨⟨Z185,(R (R Z996 u28 28) u148 148),(R (R Z2035 u39 39) u56 56),(R u121 Z3039 121)⟩,⟨Z469,(R Z1206 u56 56),Z2359,Z3449⟩,⟨Z687,Z1391,(R Z2615 u179 179),(R (R Z3990 u42 42) u106 106)⟩,⟨(R u65 Z853 65),(R u95 Z1642 95),(R u120 Z2833 120),(R u65 Z853 65)⟩⟩,⟨⟨(R u71 Z320 71),Z1050,Z2170,(R u121 Z3150 121)⟩,⟨(R Z519 u3 3),(R u120 Z1228 120),Z2414,Z3613⟩,⟨(R (R Z728 u31 31) u143 143),(R (R (R Z1471 u30 30) u31 31) u157 157),Z2657,(R (R Z4041 u42 42) u106 106)⟩,⟨Z883,Z1765,(R u120 Z2906 120),Z883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z915,Z1869,(R u121 Z2934 121)⟩,⟨Z386,Z1125,(R u60 Z2242 60),(R u120 Z3298 120)⟩,⟨Z574,Z1288,Z2485,Z3810⟩,⟨Z776,(R u95 Z1583 95),(R u37 Z2712 37),Z4161⟩⟩,⟨⟨Z153,Z958,(R u101 Z1935 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z436,(R u95 (R u71 Z1172 71) 95),(R u101 Z2311 101),Z3382⟩,⟨Z644,Z1341,(R (R Z2562 u58 58) u178 178),Z3952⟩,⟨Z800,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u120 Z2783 120),Z800⟩⟩,⟨⟨(R Z190 u67 67),Z1011,(R u120 Z2054 120),Z3105⟩,⟨Z480,Z1213,(R (R Z2380 u106 106) u126 126),Z3501⟩,⟨Z697,Z1425,Z2641,(R (R Z4008 u42 42) u106 106)⟩,⟨Z866,Z1651,(R u120 Z2841 120),Z866⟩⟩,⟨⟨Z334,Z1058,(R Z2194 u171 171),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z525,(R u57 Z1244 57),Z2427,Z3645⟩,⟨(R u71 Z742 71),Z1498,(R u60 Z2667 60),Z4057⟩,⟨Z892,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2910 120),Z892⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z922,(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨(R u1 Z395 1),(R u7 Z1132 7),Z2258,(R (R Z3313 u124 124) u126 126)⟩,⟨Z593,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2497 57),Z3823⟩,⟨Z780,(R u95 Z1588 95),(R u101 Z2732 101),Z780⟩⟩,⟨⟨Z160,(R Z969 u67 67),(R u101 Z1939 101),(R u57 Z3011 57)⟩,⟨Z446,Z1183,Z2325,Z3388⟩,⟨Z652,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2588,(R (R Z3971 u42 42) u106 106)⟩,⟨Z804,(R u95 Z1633 95),(R u120 Z2795 120),Z804⟩⟩,⟨⟨Z288,Z1020,(R Z2059 u103 103),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z496,Z1220,Z2388,Z3519⟩,⟨Z703,Z1432,Z2645,Z4022⟩,⟨Z875,Z1728,(R u120 Z2891 120),Z875⟩⟩,⟨⟨(R u7 Z342 7),Z1076,Z2219,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z535,(R u57 Z1251 57),(R Z2434 u103 103),Z3665⟩,⟨(R u95 (R u71 Z751 71) 95),Z1531,(R u120 Z2679 120),Z4073⟩,⟨Z899,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2921 57),Z899⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z938 u3 3),Z1905,(R u121 Z2942 121)⟩,⟨(R Z410 u137 137),(R u7 Z1145 7),(R (R Z2275 u106 106) u124 124),Z3321⟩,⟨Z598,Z1329,(R u121 Z2519 121),Z3866⟩,⟨Z788,(R u95 Z1592 95),Z2753,Z788⟩⟩,⟨⟨Z179,(R (R Z992 u28 28) u148 148),Z2022,(R u57 Z3015 57)⟩,⟨Z457,Z1194,(R u62 Z2343 62),Z3424⟩,⟨Z661,(R u95 Z1378 95),Z2592,Z3982⟩,⟨(R u65 Z840 65),(R u95 Z1637 95),Z2817,(R u65 Z840 65)⟩⟩,⟨⟨(R Z295 u69 69),Z1025,(R (R Z2086 u33 33) u42 42),(R u121 Z3142 121)⟩,⟨Z503,(R u120 Z1224 120),(R Z2404 u39 39),Z3546⟩,⟨(R u7 Z714 7),(R Z1445 u124 124),Z2650,Z4033⟩,⟨Z879,Z1754,(R u120 Z2899 120),Z879⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1097 u30 30) u150 150),Z2223,Z3239⟩,⟨Z547,(R u121 Z1268 121),(R (R Z2456 u64 64) u176 176),Z3701⟩,⟨Z765,Z1538,(R u120 Z2686 120),(R (R Z4132 u42 42) u106 106)⟩,⟨Z904,(R Z1843 u164 164),(R u57 Z2925 57),Z904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
