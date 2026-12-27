import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2451640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 10994736881380318609451) (lf 119311307448473) (lf 3187075)) (node (lf 1433735) (lf 8389091373) (lf 140202699579551) (lf 3244381)) (node (lf 17593863946260) (lf 117111478853765) (lf 132506789404873) (lf 139648178307096)) (node (lf 88521357631641) (lf 13758931085) (lf 132507192107217) (lf 12885549120))) (node (node (lf 2483200005) (lf 4228243495) (lf 68725987057755) (lf 3293455)) (node (lf 1543675923) (lf 69823350956087) (lf 123709890961617) (lf 10200743943)) (node (lf 7969822186296669536392) (lf 40136939708425) (lf 16040943787) (lf 138548935098396)) (node (lf 2617548835) (lf 123709085556937) (lf 811059) (lf 14362894422))) (node (node (lf 1122439) (lf 3691405347) (lf 139103053766869) (lf 3195179)) (node (lf 5704458261) (lf 864796144030826654) (lf 55531981545509) (lf 13422878792)) (node (lf 720662262378037388) (lf 119311039013001) (lf 139104396091621) (lf 138550008840236)) (node (lf 11611185285) (lf 6107586579) (lf 8389615725) (lf 125357748158536))) (node (node (lf 95118293082253) (lf 104465954168982) (lf 9298154428528259072156) (lf 3211591)) (node (lf 84023517438318590189256710) (lf 581699) (lf 495453140528414758) (lf 85772107743256)) (node (lf 14966595743) (lf 1925327) (lf 69826438324271) (lf 548922)) (node (lf 127005875364007) (lf 51682885648406) (lf 140754603065566) (lf 17046683727)))) (node (node (node (node (lf 1106053) (lf 16108011622) (lf 1106053) (lf 1106053)) (lf 128654404575394) (lf 977398781112287384) (lf 3260675)) (node (lf 3288473609) (lf 1024065) (lf 1843297) (lf 3318163)) (node (lf 88520954929301) (lf 8412670172895966150788) (lf 16175145189) (lf 105563585773596)) (node (lf 123705863954585) (lf 647239) (lf 141303419347153) (lf 123158187999296))) (node (node (lf 11074084997) (lf 12819226795) (lf 68725987057749) (lf 3277079)) (node (lf 10134659219) (lf 69823216705583) (lf 9445746397716005191888) (lf 11543085063)) (node (lf 10404369013426501156891) (lf 360328107062231048) (lf 59930565189677) (lf 105564659515436)) (node (lf 11476967587) (lf 132506252353737) (lf 2072789) (lf 15302418532))) (node (node (lf 1122313) (lf 303125) (lf 139103322218709) (lf 3326257)) (node (lf 86321931657363) (lf 4362592289) (lf 486445941139456068) (lf 14228185172)) (node (lf 990879889489035404) (lf 8560262138234951729288) (lf 139104396091565) (lf 12214362166)) (node (lf 1026915284114751620) (lf 46734814781461) (lf 17249050861) (lf 139651399532616))) (node (node (lf 918828891648401540) (lf 106115288719513) (lf 69825498701911) (lf 3162443)) (node (lf 100615985504407) (lf 1630403) (lf 130857454854310) (lf 105563317338136)) (node (lf 12819095703) (lf 1053962173398220994) (lf 132507192090855) (lf 1695802)) (node (lf 12416508041) (lf 999917878962077846) (lf 141304359002353) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (lf 130303739125925) (lf 6241869907) (lf 3350935)) (node (lf 5436219409) (lf 368669) (lf 53332622934096) (lf 3211631)) (node (lf 119307280507017) (lf 98531217785703672605851654) (lf 1925227) (lf 10469629980)) (node (lf 123705863938201) (lf 1695943) (lf 1085498367919587536) (lf 138551351017536))) (node (node (lf 13221601413) (lf 16040583343) (lf 68725718556749) (lf 3277083)) (node (lf 1220629) (lf 96111964126363120197550110) (lf 9445746397715736690848) (lf 475143)) (node (lf 119857371898002) (lf 110514274869385) (lf 13429720636300764741676) (lf 11543371820)) (node (lf 6778298403) (lf 8855446076609906966728) (lf 8389615723) (lf 16912449603))) (node (node (lf 9731907717) (lf 34638307581975) (lf 139103322218653) (lf 3326269)) (node (lf 117108257235077) (lf 141300197744801) (lf 486445941139210276) (lf 15033491552)) (node (lf 6375612447) (lf 745551) (lf 130307497500845) (lf 13893025846)) (node (lf 56628540203047) (lf 46734747664404) (lf 69827243663423) (lf 15033172047))) (node (node (lf 385055) (lf 4228341803) (lf 105785658223678075989245982) (lf 3293515)) (node (lf 118208171532435) (lf 55531042054213) (lf 1908841) (lf 10201194520)) (node (lf 53328528793625) (lf 6241755205) (lf 140203907735727) (lf 15301640250)) (node (lf 101166211170440) (lf 123709622509781) (lf 141304358904001) (lf 139652204838996)))) (node (node (node (lf 1597603) (lf 129753983254668) (lf 14967070875) (lf 3162383)) (node (lf 10805715081) (lf 11658900736126495326236) (lf 123710025212121) (lf 3342703)) (node (lf 119309428007049) (lf 8486430125394151096454) (lf 7449960491) (lf 123155772080156)) (node (lf 106113677861009) (lf 53331750395977) (lf 1007715) (lf 1695939))) (node (node (lf 73735) (lf 483379) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 5704425491) (lf 140200686117039) (lf 6778806307) (lf 1597447)) (node (lf 6241361941) (lf 128107132035269) (lf 132507057873069) (lf 123156845821996)) (node (lf 10773348923200854310916) (lf 5839167571) (lf 8523833403) (lf 13893173320))) (node (node (lf 110511187435657) (lf 34088551759894) (lf 139103053652125) (lf 3178821)) (node (lf 30238650343447) (lf 140750441922720) (lf 61029942616135) (lf 1966215)) (node (lf 6375596055) (lf 1679555) (lf 9298240007368015970476) (lf 16107618358)) (node (lf 15503515811) (lf 990910679573102740) (lf 69827176546366) (lf 1966159))) (node (node (lf 1187975) (lf 483373) (lf 140202833862871) (lf 3227987)) (node (lf 7896026205551422750854) (lf 97926090784102505085681668) (lf 7047258185) (lf 125354526933016)) (node (lf 53328528744465) (lf 14832771277) (lf 8855513644349823500462) (lf 17046683706)) (node (lf 127555698213000) (lf 123709622509721) (lf 141304224555201) (lf 125359358771296))))) (node (node (node (node (node (lf 286725) (lf 16107995236) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 123709622395033) (lf 3195139)) (node (lf 927837191354318982) (lf 8389091357) (lf 8265145767599913156766) (lf 3162463)) (node (lf 13745371906056) (lf 125907571875973) (lf 16175145191) (lf 94568469331996)) (node (lf 106113677910173) (lf 15906611405) (lf 141303419363561) (lf 13893107776))) (node (node (lf 4630683653) (lf 7449468967) (lf 68725718605909) (lf 3326223)) (node (lf 1812127763) (lf 69823350956063) (lf 141302345474265) (lf 10201653272)) (node (lf 7969822190145161576584) (lf 44535120453641) (lf 130857723322538) (lf 139648446742556)) (node (lf 2886000675) (lf 132505178579145) (lf 679987) (lf 15033172035))) (node (node (lf 1237127) (lf 3691405331) (lf 121510733455517) (lf 3244331)) (node (lf 46731190509573) (lf 1144019871287591070) (lf 59930430971941) (lf 1105999)) (node (lf 990879889489084564) (lf 8560262142083443769540) (lf 132507057823949) (lf 139649520484396)) (node (lf 15369347237) (lf 102157552558725185994768402) (lf 8389615709) (lf 126457259802696))) (node (node (lf 95118293049477) (lf 101167352037526) (lf 9298167940976408625308) (lf 3227975)) (node (lf 84023517546408279781031942) (lf 680003) (lf 468430992672604198) (lf 94568200896536)) (node (lf 10671579287) (lf 1794243) (lf 69826438291503) (lf 1597498)) (node (lf 8486322024707295297670) (lf 47834259308566) (lf 140754603065534) (lf 17047347326)))) (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 128654538793122) (lf 1008925627771322520) (lf 3285391)) (node (lf 5435957257) (lf 4362444829) (lf 53332690051105) (lf 3178861)) (node (lf 101715094462613) (lf 1630279) (lf 15638241481) (lf 10469531676)) (node (lf 123708011454623) (lf 778319) (lf 141303419314385) (lf 125357211287616))) (node (node (lf 13221568645) (lf 16040452267) (lf 53332555767837) (lf 3162395)) (node (lf 10403094675) (lf 69823216705567) (lf 8302034753247350751392) (lf 11543830572)) (node (lf 87421711769747) (lf 468414498119122952) (lf 68726792429645) (lf 11543273516)) (node (lf 11476983971) (lf 123709085524113) (lf 1876181) (lf 15436636262))) (node (node (lf 40133852274697) (lf 3355738132) (lf 123709890928797) (lf 3178813)) (node (lf 117108257235091) (lf 35738289045536) (lf 486445941139456036) (lf 14362001415)) (node (lf 2214846491) (lf 8560262142083443769480) (lf 132507057627309) (lf 13087719478)) (node (lf 1368103) (lf 51132995510293) (lf 140754468831452) (lf 14227767375))) (node (node (lf 918828892453707908) (lf 12416639129) (lf 53332690001951) (lf 3195211)) (node (lf 118208171548823) (lf 1613893) (lf 1071984270166769830) (lf 10201096216)) (node (lf 14966579351) (lf 5436448837) (lf 140203907735787) (lf 14227767354)) (node (lf 12416491657) (lf 122060287959190) (lf 141304359002337) (lf 126458065109076)))) (node (node (node (lf 1335431) (lf 95119165653132) (lf 6376087579) (lf 3178761)) (node (lf 9731940489) (lf 1024045) (lf 53332622934048) (lf 3244399)) (node (lf 119307280490633) (lf 98531217821735768159698950) (lf 7449976939) (lf 13892812828)) (node (lf 106113677893777) (lf 1827023) (lf 1153054011731837136) (lf 139650862661696))) (node (node (lf 11074183301) (lf 1071961176664260774) (lf 51132995575837) (lf 3326235)) (node (lf 1677893651) (lf 106115691372719) (lf 9445746396616225063072) (lf 1105978)) (node (lf 1286173) (lf 119311039013063) (lf 13429788191944845393964) (lf 13892943916)) (node (lf 6778363941) (lf 8265082710607389065360) (lf 8389615675) (lf 16913031292))) (node (node (lf 10268778629) (lf 34088551858214) (lf 139103053717709) (lf 3277119)) (node (lf 954846693886673028) (lf 141300197695649) (lf 130307497435301) (lf 15301927012)) (node (lf 2080595991) (lf 876623) (lf 139104127393965) (lf 116560447045686)) (node (lf 10846928735012479320070) (lf 50583239688212) (lf 69827243532351) (lf 15301640271))) (node (node (lf 647199) (lf 8254873627) (lf 123710025195735) (lf 3342667)) (node (lf 118209782145171) (lf 55530236715013) (lf 7047274597) (lf 116558433779736)) (node (lf 53330676293663) (lf 7315497029) (lf 140203773485231) (lf 15435874362)) (node (lf 127555698213028) (lf 119311441764553) (lf 141304358772929) (lf 125358687682646)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 122060556427418) (lf 3211535)) (node (lf 14027071633) (lf 1564735) (lf 123710025212113) (lf 3252619)) (node (lf 6789122479188201341064) (lf 8486466157489704943750) (lf 4501501009324950700074) (lf 125354795368476)) (node (lf 123705863905425) (lf 53331750395921) (lf 1007699) (lf 14227767363))) (node (node (lf 188423) (lf 417827) (lf 123709890978005) (lf 3227943)) (node (lf 1946361877) (lf 140200686117023) (lf 1876069) (lf 1105987)) (node (lf 121506572230797) (lf 114912455598217) (lf 139104127639781) (lf 125355869110316)) (node (lf 11611185315) (lf 6107603027) (lf 8255266875) (lf 116561655005256))) (node (node (lf 13490069641) (lf 105015642742935) (lf 9298167940976811344076) (lf 3195205)) (node (lf 47832447000599) (lf 1153027620231119008) (lf 61029808365639) (lf 16912449543)) (node (lf 3468267126628559306774) (lf 1794253) (lf 9298226494919463764140) (lf 138550679928886)) (node (lf 12282355879) (lf 1761367) (lf 69827176415294) (lf 1966287))) (node (node (lf 1302673) (lf 483357) (lf 140202833862815) (lf 3277139)) (node (lf 1253401) (lf 97926681079912863791333380) (lf 132506789404901) (lf 126454038577176)) (node (lf 53330676293657) (lf 15906513101) (lf 9372022478413690945710) (lf 12885450816)) (node (lf 127555698196616) (lf 119311441666201) (lf 141303419248833) (lf 16107962464))))) (node (node (node (node (node (lf 286739) (lf 138553766936676) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 1008925627905638600) (lf 3227907)) (node (lf 1187857) (lf 532525) (lf 9371954918371161129118) (lf 3211615)) (node (lf 17593863946248) (lf 7822338331541218279556) (lf 15638257865) (lf 100066027552796)) (node (lf 123705863954589) (lf 14832738445) (lf 141303419363537) (lf 116561118134336))) (node (node (lf 4630814725) (lf 7449600047) (lf 51133398294557) (lf 3211543)) (node (lf 5570224147) (lf 34638576148511) (lf 141302345441489) (lf 10469212167)) (node (lf 7969822190145161560200) (lf 44535120437257) (lf 1941613) (lf 100067101294636)) (node (lf 3615787041520735256611) (lf 132506252353741) (lf 67076786634802) (lf 15033983072))) (node (node (lf 1368199) (lf 3959840787) (lf 139103053766813) (lf 3309867)) (node (lf 5704491029) (lf 1144019320927797406) (lf 57731139018789) (lf 1695879)) (node (lf 990879889489084556) (lf 7969930299079227113608) (lf 132507057823917) (lf 12214288438)) (node (lf 15369281669) (lf 1744981) (lf 8389501021) (lf 16107765832))) (node (node (lf 112711552966797) (lf 855785096552431766) (lf 1826911) (lf 3260743)) (node (lf 100615582834835) (lf 811075) (lf 131407143297191) (lf 100065759117336)) (node (lf 12819095707) (lf 1925315) (lf 13503516619794991923246) (lf 13422362682)) (node (lf 11208532105) (lf 51682885550102) (lf 140754602934462) (lf 117661971955796)))) (node (node (node (node (lf 1335429) (lf 16913399932) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1794139) (lf 3293443)) (node (lf 3288604689) (lf 8389140525) (lf 53332689952801) (lf 3244397)) (node (lf 88520954929289) (lf 56630687899719) (lf 16175145161) (lf 13087506460)) (node (lf 88521223381137) (lf 909391) (lf 9445818464107210014928) (lf 126456722931776))) (node (node (lf 10000375941) (lf 12819226791) (lf 68725987057741) (lf 3195163)) (node (lf 10403111059) (lf 69823216672815) (lf 9445746397716005191840) (lf 12214255623)) (node (lf 120407194837147) (lf 468418346611163144) (lf 68726792429613) (lf 13087637548)) (node (lf 1351717) (lf 132505178546321) (lf 16913301716) (lf 1966147))) (node (node (lf 9739988966106397196292) (lf 1499191) (lf 139103322218701) (lf 3244349)) (node (lf 86321931657349) (lf 106115691389089) (lf 468429893160960036) (lf 14362402902)) (node (lf 2214846487) (lf 8560262142083443753096) (lf 139104127590605) (lf 109963377180726)) (node (lf 30239724199971) (lf 50583239802948) (lf 2089087) (lf 14228774996))) (node (node (lf 253969) (lf 12953526425) (lf 69825498701855) (lf 3244363)) (node (lf 118209782161559) (lf 46734412161093) (lf 127558852591782) (lf 13087473688)) (node (lf 14966841503) (lf 6241787981) (lf 140203907735783) (lf 14362001466)) (node (lf 15637880997) (lf 118761685827734) (lf 141304359002305) (lf 16107864148)))) (node (node (node (lf 1335443) (lf 129753983303844) (lf 14967087323) (lf 3211529)) (node (lf 10805715085) (lf 1024029) (lf 53332622835744) (lf 3285391)) (node (lf 119309428007061) (lf 127008023060679) (lf 8255283307) (lf 116558702215196)) (node (lf 123705863938193) (lf 1958095) (lf 1153054011731804368) (lf 13422362691))) (node (node (lf 13221798021) (lf 1369121227842879504) (lf 68725718556701) (lf 3178785)) (node (lf 46730922074131) (lf 106115691372703) (lf 6913040483) (lf 12885426183)) (node (lf 2214830101) (lf 114912455614601) (lf 132507057873125) (lf 116559775957036)) (node (lf 55528357404677) (lf 8855378520966094717072) (lf 8523833451) (lf 17047249022))) (node (node (lf 110511187370117) (lf 34088551858198) (lf 121510330736797) (lf 3326271)) (node (lf 1237015) (lf 106115624272032) (lf 1062977070777794724) (lf 15436144742)) (node (lf 6375596059) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 123157516910646)) (node (lf 10847144907794593103878) (lf 121510599237829) (lf 69826438225983) (lf 15302516836))) (node (node (lf 647215) (lf 4501284809600976371738) (lf 140202833862875) (lf 3178833)) (node (lf 118209782210711) (lf 55531042086981) (lf 57731273498697) (lf 117657945423896)) (node (lf 53328528777241) (lf 7315628109) (lf 140203773452463) (lf 1966138)) (node (lf 127554490237064) (lf 119311441764505) (lf 141304224686305) (lf 16107880534)))) (node (node (node (lf 2483101701) (lf 3154468903) (lf 1810525) (lf 3244303)) (node (lf 936836693155217544) (lf 69823350956091) (lf 123710025212065) (lf 3187075)) (node (lf 7969714099905612644488) (lf 1646665) (lf 16040960235) (lf 126454307012636)) (node (lf 123708011454617) (lf 53331750363153) (lf 1007667) (lf 14228676692))) (node (node (lf 319495) (lf 417811) (lf 139103322218715) (lf 3309863)) (node (lf 46731190542357) (lf 140200551833775) (lf 57731139264549) (lf 1597575)) (node (lf 121506840682637) (lf 119310502109321) (lf 130307900350637) (lf 126455380754476)) (node (lf 15369281699) (lf 5704933395) (lf 8255135803) (lf 117661166649416))) (node (node (lf 13490135177) (lf 855785096552431766) (lf 8265136760400524181660) (lf 3227973)) (node (lf 47832446984211) (lf 140750441873568) (lf 61029808136231) (lf 16912539772)) (node (lf 10805829783) (lf 1925325) (lf 1957999) (lf 139650191573046)) (node (lf 15503581351) (lf 47834326425623) (lf 69826371108926) (lf 16912449615))) (node (node (lf 1433745) (lf 1024059) (lf 140202699612375) (lf 3342675)) (node (lf 18143619768341) (lf 117111747322053) (lf 128108608659657) (lf 16107372568)) (node (lf 53330676293649) (lf 14027432077) (lf 132507192107241) (lf 13087801408)) (node (lf 1400875) (lf 123709622493385) (lf 1157564759124345056) (lf 138553498501216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653278580836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 1008925627905638552) (lf 3252619)) (node (lf 2214731785) (lf 532509) (lf 9371950412022486253726) (lf 3244383)) (node (lf 17593863929864) (lf 8412634141899923931268) (lf 132506789388489) (lf 10469457948)) (node (lf 106113677910169) (lf 663631) (lf 132507057856721) (lf 117660629778496))) (node (node (lf 10000343173) (lf 11745452199) (lf 53332555767885) (lf 3227927)) (node (lf 3025491222364862709779) (lf 69823216705591) (lf 123709622460577) (lf 10470088732)) (node (lf 10404368998033204142098) (lf 468418346611163204) (lf 68726792478821) (lf 11543199788)) (node (lf 11208532131) (lf 132505178579089) (lf 2072805) (lf 15301640259))) (node (node (lf 1630343) (lf 417829) (lf 123709890928845) (lf 3178801)) (node (lf 5704425477) (lf 1581121) (lf 59930162274341) (lf 14227767303)) (node (lf 990878240020267148) (lf 8560226109437932765320) (lf 139104396091597) (lf 105565330604086)) (node (lf 125905692565637) (lf 51132995625029) (lf 68727664902236) (lf 138551887888456))) (node (node (lf 918820095555379332) (lf 12953526455) (lf 69825498701915) (lf 3342663)) (node (lf 118207768879251) (lf 1614019) (lf 130857454854342) (lf 10201022488)) (node (lf 14966579355) (lf 1925339) (lf 13503584176538449985582) (lf 647226)) (node (lf 15637733541) (lf 122060287959238) (lf 1153061708313116862) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 17047617662) (lf 1597573) (lf 1597573)) (lf 7315234859) (lf 6376104027) (lf 3326211)) (node (lf 5436088337) (lf 8389140509) (lf 53332555735073) (lf 3309933)) (node (lf 119307817394327) (lf 98530627489893313900199942) (lf 1080992019110461640) (lf 109961632350236)) (node (lf 106113677893785) (lf 1712335) (lf 1153054011731837160) (lf 16107700288))) (node (node (lf 11074117765) (lf 16040452263) (lf 68725987057693) (lf 3244315)) (node (lf 84672462880915) (lf 69823216672799) (lf 9445746397716005126304) (lf 12214919222)) (node (lf 120407060603027) (lf 468418346611146760) (lf 59930162339885) (lf 109962706092076)) (node (lf 55528357404707) (lf 132506252353681) (lf 8523849851) (lf 1966275))) (node (node (lf 9740205138888510980100) (lf 34638307680279) (lf 123709890863261) (lf 3277117)) (node (lf 117108525703317) (lf 141300197744825) (lf 486444291670442020) (lf 15033171975)) (node (lf 4228128799) (lf 647245) (lf 139104127590573) (lf 12214460470)) (node (lf 56628540137507) (lf 50583239802900) (lf 69827243663455) (lf 14362001487))) (node (node (lf 647185) (lf 105565532897432) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 100615985488019) (lf 55530505183301) (lf 130857387475110) (lf 109961363914776)) (node (lf 1318945) (lf 7315529805) (lf 132507192058031) (lf 15033172026)) (node (lf 15637880969) (lf 122060220711062) (lf 141304358904033) (lf 138552693194836)))) (node (node (node (lf 1597587) (lf 129753983303820) (lf 14832853147) (lf 3326217)) (node (lf 14026940557) (lf 8388976669) (lf 53332488618016) (lf 3309935)) (node (lf 119309428072601) (lf 7896134315035445444742) (lf 7449960547) (lf 117658213859356)) (node (lf 123708011454621) (lf 1712209) (lf 1153054011597586640) (lf 13423370312))) (node (node (lf 1105927) (lf 450611) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 46731190509587) (lf 140200686117047) (lf 7181475939) (lf 12886007872)) (node (lf 6241394717) (lf 128107668906183) (lf 139104396091627) (lf 117659287601196)) (node (lf 6778298373) (lf 8855446076609906966672) (lf 8523833435) (lf 13422420040))) (node (node (lf 10268844169) (lf 30239925518358) (lf 139103053717661) (lf 3350935)) (node (lf 30238247673875) (lf 140750441922744) (lf 1892455) (lf 1966087)) (node (lf 4228112407) (lf 1695949) (lf 8855504637150434525356) (lf 125356540198966)) (node (lf 12282290339) (lf 121510330671253) (lf 69827176546398) (lf 15436734566))) (node (node (lf 9961593105864873607174) (lf 532539) (lf 123710025195679) (lf 3342673)) (node (lf 6715326495144419672198) (lf 55531042021381) (lf 7047274569) (lf 123155503644696)) (node (lf 53330676293661) (lf 14027432133) (lf 9372026984762366017742) (lf 16912449594)) (node (lf 1044936279761125512) (lf 123709622509769) (lf 141304224686273) (lf 138552827412566)))) (node (node (node (lf 4630585349) (lf 7449468971) (lf 53332555817045) (lf 3260687)) (node (lf 1204243) (lf 35738356211743) (lf 123710025179297) (lf 3219847)) (node (lf 7969822190145161576596) (lf 44535120453701) (lf 15906726059) (lf 16107405340)) (node (lf 123708011454609) (lf 12396576851988690042896) (lf 811091) (lf 14362001475))) (node (node (lf 581639) (lf 3959873587) (lf 123709890977949) (lf 3326247)) (node (lf 1677893637) (lf 140200551833759) (lf 59930162520133) (lf 13422362631)) (node (lf 121506572181645) (lf 128107668971721) (lf 139104127639725) (lf 16107536428)) (node (lf 125905692565667) (lf 5839151123) (lf 2072701) (lf 123158724870216))) (node (node (lf 7379382255801213173892) (lf 104465954168998) (lf 9298167940976811344028) (lf 3260741)) (node (lf 47832447049751) (lf 565315) (lf 495453140528414790) (lf 17046757502)) (node (lf 12819112095) (lf 1794255) (lf 69826438324327) (lf 12885426234)) (node (lf 15503646887) (lf 51682885648454) (lf 140203773386943) (lf 16913129596))) (node (node (lf 1302663) (lf 3959791645) (lf 122610245099679) (lf 3178845)) (node (lf 18143619768329) (lf 125907840344261) (lf 15638257893) (lf 138548666662936)) (node (lf 87045020344130017658339344) (lf 15906480325) (lf 141303419363565) (lf 109964048269376)) (node (lf 10994736874783114616866) (lf 123709622493337) (lf 3162371) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204e1f085a304a9 0x11ae06f846b053e 0x2056222845906d1 0x7e21b2c3650035) (w 0x2066281881783be 0x191a40dc5710bc5 0x1dc11a86190d3a 0x1c308860e903b)) (q (w 0x207e1b384608c1f 0xd54302869b0cd9 0x208e17a8821800e 0x209603d807d0581) (w 0x952413c2370495 0x181c302482981aa 0x186a416c0071057 0x1c03b86030d3e))) (q (q (w 0x16ec2de8354905f 0x1814303866d0eca 0x13240db82f5000e 0x1edc3ca86bf0996) (w 0x180434585328b7b 0x1c1e685ff06ea 0x18160d981b7098e 0x3142e588150e1d)) (q (w 0x149428a86050496 0x169406e81cf0b7a 0x1afc1dc825504a6 0x16fc3dc87970f2a) (w 0x8dc27984b50536 0x1ef441483ee8a2b 0xc642b582370a2a 0x1eec36087b90f2e)))) (q (q (q (w 0x15b43e1829b0b52 0x17942d387c10bc2 0x16f603082188a2b 0x1dfc302c2770ec9) (w 0x179428a874d056e 0x85c0d4820a8a2b 0x9f43e346078432 0x67c04145158a2a)) (q (w 0x6ac0f147b98316 0x145628a8764902b 0x184603b86110c45 0x13c30c869d0c25) (w 0x10d41e7462380ee 0x66c04144358772 0x113c21f83689063 0x20d60ef84ec9067))) (q (q (w 0x124a41bc4650bad 0x2b407b483988d2 0x13fc274483b82c6 0x10ac0bb8492907b) (w 0x186c34f866a82ef 0x176a41fc07706aa 0x17e42594841854e 0x100c0ce81229087)) (q (w 0x1d8c359801a908b 0x1b243e68082908f 0x12d427984cc9093 0x1e763ce801a9097) (w 0x1902426c26d03e1 0x10ac1e946418d3e 0x10040658120909f 0x70c28581f490a3))))) (q (q (q (q (w 0x189434f862c90a7 0xea42fd85968c5b 0xf4242bc54510ab 0xddc18448598772) (w 0x1dda42dc34b0692 0x7e213fc29704fe 0xacc12e485d83b6 0xc241a3485f83b6)) (q (w 0xd5c3cc838f0722 0x218611b82528f33 0x218e17382e90691 0xadc2f148658036) (w 0x21a60eb826290cf 0xb5a435c84b0f15 0xb72436c2dd02be 0x15bc2c8486f8bf2))) (q (q (w 0x21ce18a83ec90e3 0x178a332c6950cc9 0x15242cb48758ada 0x21e60e181fa90ef) (w 0x21ee14282890e81 0x7ea43ec1db0105 0x20a0d3c1f9034e 0x1c9a43fc2b90576)) (q (w 0x220e142888184ee 0x6441d484030965 0x11a42ed488588a2 0x22262fb8774910f) (w 0x1792445c1bb03e1 0x1c92446c5eb08f2 0x1fb2447c74504f2 0x14143c648918a1a)))) (q (q (q (w 0x225633583549127 0x7e244bc31507dd 0x226e16a8899845a 0x21ba44ec55f0bad) (w 0xa9c12a486f833a 0x22862ce85da913f 0x228e195808b064d 0x1212452c3b907c1)) (q (w 0x1322453c1670832 0xb2a28bc5130a2e 0xc5a044c089010e 0x180a454c31b0a0a) (w 0x73c41748ab8d3e 0x95412980dd03a2 0x22be25a84ca915b 0x1806300866906a9))) (q (q (w 0xb6a458c3ad0105 0x14342cb48b384da 0x1541808348916b 0x22e623a85e0916f) (w 0x139a45dc47307cd 0x14dc2c648bd8ad2 0x6a460c56b117f 0x194a0dfc1c7037e)) (q (w 0x22ca0e3c61f0d2a 0xf412b46538332 0x13f427648b38076 0x3b413144fd862a) (w 0x20c60c488309187 0x402462c5990995 0x6ac10548c781aa 0x19410c48c9844e)))))) (q (q (q (q (q (w 0xd54305866e9197 0x1ffc2fa880e8c17 0x1ffe0eb825e8cdf 0x92a466c10d03e1) (w 0x3041e848cf8182 0x234e14d825e91a3 0xf4a46ac0ed04c1 0x167c1e848d785e2)) (q (w 0x10ac46b48d9899a 0x40246ec0c511b7 0x122c08048df82f6 0x238e07683ec91c3) (w 0xf32472c4b50991 0x19b41aa48e78772 0x23a607982628cdb 0x203a475c29b04c1))) (q (q (w 0xee41e748ed8bee 0x23c60ef825e91df 0x137a0b3c1670261 0x186c03b48f3896a) (w 0x23d60ba84968c37 0x95247bc30d09c5 0x11941f748f981b6 0x92c2d183ce91f7)) (q (w 0x239617888e491fb 0x20be06c80d7105d 0x139a47fc59b079d 0x10a41e74901862a) (w 0x24160d681f09207 0x982483c0c1020d 0x98a484c08302be 0xcb2484c90903b6)))) (q (q (q (w 0x8dc12b490b873a 0x19ce3398354921b 0x217a487c38500cd 0x15b4273485f84ce) (w 0x244e18583de9223 0x240c2e382491189 0x1740fc48c58852 0x245e14d8252922b)) (q (w 0x1a32ec69b0cb9 0x5222ffc69d0bfe 0x176a48cc061031a 0x16c0fc491b8b5e) (w 0x7742b784e8923b 0x35423283ea923f 0x248e35980829243 0x117e231835b08bd))) (q (q (w 0x118e1ac836308b5 0x1652492c3b907c5 0x207a493c395071e 0x9b416e481f86ba) (w 0x24ae06288ee9253 0xda2496c0570139 0xc341f1492f8f5e 0x3b409149318772)) (q (w 0xaf415f80829267 0xb9c1748342926b 0xad41598082926f 0x24ee06a83e09273) (w 0x117a49ec41507cd 0xda249fc18f033a 0x16542cb83830a3a 0x250e0ed825e9283))))) (q (q (q (q (w 0x98412f80e910f9 0x25160e184d490fb 0x245a4a3c27d0ebd 0xf2426649178396) (w 0x12fc2d243c98b3e 0xf2446283cd0b82 0x166c2e345c18492 0x209c1e983cf098e)) (q (w 0x2ba2e0c2370b82 0x15c42f348c582d2 0x12740cf87b910fe 0x15ac29c85929293) (w 0x253628689409297 0x249a4a7c05b0139 0x5bc16c49518a1a 0x1ccc396894c92a7))) (q (q (w 0x16524a6c3a9087e 0x1c1a4aac5010ada 0xa544abc7631066 0xea44a5895984fa) (w 0x252e2fd89510bf6 0x252c4a682950e05 0x1974346494b8bf6 0x12fc063853105f6)) (q (w 0x239c2d283cf06e6 0xa6c16c44bf8772 0xfdc25884650bb6 0x171c28884bf0e6e) (w 0xa5438181971066 0xea42fd831d083a 0x16bc399872d0e56 0x252c3a18725046e)))) (q (q (q (w 0xc261738308897f 0xf1428688570b59 0x24dc4a0468d8b7e 0xa6c48d87789067) (w 0x12fe34684be926f 0x2b404180610281 0x6c064811b02d2 0x143443c81c10f32)) (q (w 0x1a3443087248d1b 0x11444d82d50536 0x7e40fd81a70396 0x118c22f850d04da) (w 0x1db2231c5bf127e 0x1a363b7877908d2 0x1e661ab835f08b5 0x1741e284bf08c5))) (q (q (w 0x86429285c688c7 0x23f41e781ad0b36 0x12fe20e80b1027e 0x149426384d50ee1) (w 0x6b42cd82eb0b8e 0x30441383cf07a6 0x107413e86e70e8a 0x3040d688fc9137)) (q (w 0x226e286889a9283 0x252e0d685250431 0x2052231c4631135 0x69c44582130a0a) (w 0x1aca44dc26d0376 0x1a5430f494d84fa 0x71e0e380768c3f 0x181a4a8c26d05a9))))))) (q (q (q (q (q (q (w 0x105c22d835d0706 0x64c03084bf0282 0x16fc1e2845f00fa 0x256e13e877488b7) (w 0x11824aec0d5023d 0x256a230c35706be 0x9f4383446388c6 0x304380495f852a)) (q (w 0x1f403d82c492c3 0xa4c231894692c7 0x25962ae858e88c7 0x18d24b3c5451289) (w 0x1dc0bf86190d3a 0x20c07880ae82ff 0x11941f440f18036 0x13e42e046358d9a))) (q (q (w 0x72c28481f28b83 0x116c43f82530bfa 0x70c16e82d50536 0x24fc11b879904da) (w 0xf7a4b4c5bf078a 0x25a218fc491063e 0x1d142e087710d66 0x107413e87650ede)) (q (w 0x256a4b4c463128e 0x171c29284d50a12 0x23f40d683cf0b36 0x1b9c06083d305d6) (w 0x17043b8896904fa 0x9f43b2876f0e8a 0x1c9a4b4c41d08c6 0x25a4149896b84fa)))) (q (q (q (w 0x25b61e483cc92d3 0x128c4aec95d04a9 0x9b416a82dd0536 0x16fc1e2893f097e) (w 0x251c4b4895f046e 0x25be13e87448947 0x18c07844a38946 0x81410380610276)) (q (w 0x149425f82150432 0x166c1dc85c70eda 0x30447e83cf035a 0x1acc3b186e712ae) (w 0x4cc20e827d0ed2 0x1354284871e81e3 0xbc42e3871b0a4a 0xf4c0d6859b05d6))) (q (q (w 0x1c3c06088fd079e 0x25a407882950dc2 0x3c620e84a308c6 0x46a231c5090b2d) (w 0x3c44b544a380ae 0x151426a40f18526 0x255e13382d4897f 0x24e24b4c0c111f9)) (q (w 0x16fc1e2879908b6 0x1b9c060810088b7 0x20c42f80d504fa 0x5bc49f81930306) (w 0xf142df826705aa 0xde41c18592927f 0x1e6422d893e92e3 0x3c44a385bf078a))))) (q (q (q (q (w 0x6b410a445b929a 0x24fe2fd895a8f33 0x65c133894d85ba 0x248e3b4892292e7) (w 0x25d6021804504b9 0x3c422d8973128d 0x116e2b8859281e3 0x118440f895908bd)) (q (w 0x85a22fc5bf078a 0x117a230c383070a 0x9a416a40f181e2 0x207e23283e688bf) (w 0x4941c2802d00d5 0x25aa4acc057125a 0x1a42078c29301e2 0xd542b2866b0d3e))) (q (q (w 0x1c415862e8d23 0x157c0ea482b824e 0x1a7c31d866b06aa 0x11bc34386850d36) (w 0x88c0d084230862 0xea41fb84a88847 0x1a2c298443188f2 0x11be1aa86690d3a)) (q (w 0x132a298c5af0b8d 0x10a447e46698b42 0x16242f983b08cd7 0x24b402b889b05ba) (w 0x181c00d807d04da 0x4c41ad836706c6 0xb140a280c9019a 0x1f403d80611232)))) (q (q (q (w 0x59411482c48763 0x1dc2342c145042e 0x131c0f9889b8a12 0x10a433583d3035a) (w 0x170444d859092e7 0x47c1fd87650766 0x1a1403289730162 0x72c06a868d0aba)) (q (w 0x94c12a89370bb2 0x8dc2d785310a4a 0x17f413e87450ef2 0xa6c2df84890852) (w 0x1dba2e0c26d05ba 0xb742e0893f04fa 0xec61d8887f04da 0xec22e0c2f1064d))) (q (q (w 0x171a1d8c94701e2 0x4bc00d46858852 0x24de102820306d2 0x6fc103c2070429) (w 0x4b409583690036 0x9540ac891a92e7 0x9f43bc4977855e 0x25cc49b808292f3)) (q (w 0x251c1d88950926f 0x17f42c4892c8763 0x181c15b82dd0b7e 0x2464064813106ce) (w 0xacc0788145056a 0x9a416a893900c2 0x222a2c4c9470762 0x6fc10981ab00ae)))))) (q (q (q (q (q (w 0x6c2c485fb0aaa 0xd6c1b383630c0e 0x51406480cd0262 0xad449c80611232) (w 0x9a416e82d50566 0x251c07885bf0762 0xec613e8768837f 0x226c2c741bf837e)) (q (w 0x162610582128aab 0x102c18c80a907d9 0x50c27f850b01a6 0x184031893709aa) (w 0x232c10c82150ee2 0x1a143b68525098e 0x6b42cd83b905d6 0x10a4335890307a6))) (q (q (w 0x1d8c373876f0182 0x6fc07883c504fa 0xbc429285548ec7 0x209c21183d30a62) (w 0x1d8437387650182 0x8dc4bb88b30912 0xf6c13e838d0aba 0x12b425783a90812)) (q (w 0x16bc2ec891b08ca 0x8dc1e2825312f2 0xa6c4a682cf12b6 0x340e08588859f) (w 0x2ac09880d306ce 0x108e03081450292 0xb3c43f82bb0572 0x180c00342cf878a)))) (q (q (q (w 0x16260ee82328aab 0xb3c4a3893f05b1 0x1d8c0df894701e2 0x24e2167c3b112de) (w 0x108e15982b50846 0x255a0e3c1c70561 0x251c07883c50846 0x6fe1d882cf037e)) (q (w 0xb3e00388ab0c49 0x18a41d8c61f00ed 0xee406d83e08847 0x1dcc27b87648c07) (w 0x1d8e25a84e08c3f 0x20ea0dfc1bf12bd 0xe4c453483b8086 0xc6617483189137))) (q (q (w 0xc5a2bdc3950af5 0xba418d431785d2 0x120e1c984828637 0x15da243c393090d) (w 0xb9c1834577872a 0xe4e1c98484860f 0x15e20f1c04503c5 0x89c40a4485872a)) (q (w 0x3de02180f6844f 0xeda07cc04301f1 0xe3c1d943b7871e 0xed61c783b48767) (w 0xc1202fc04100bd 0x140c48f430585ce 0x38601d80e08af3 0xc3a071c03b01c5))))) (q (q (q (q (w 0xfc188430f807e 0xc4e01f83128623 0x13a026c0390099 0xb7c17c404f8072) (w 0x11c61c5847085f3 0xbea2b2c38d0ac9 0xe1c1cf42fb85be 0x159e1c68566873f)) (q (w 0x7521e1c2e30785 0xf40e941d5807a 0x2056283885683a7 0x21e242bc26710b9) (w 0x8fc44f485d8a12 0x227e17488a890f3 0x2302453c4f3115d 0x100445b48a98bd2))) (q (q (w 0x22de27f89449157 0x188a460c50d1239 0x218c42d46238072 0x1a461c6869090b7) (w 0x20ba431c5fb1291 0x249c419482f8076 0x21f6135887c9067 0x1a304c609000d)) (q (w 0x187403b40078c1a 0x186630c80768c1b 0xd5203bc62100ed 0x19ec1e143558ce2) (w 0x188633e83c28c3b 0x1a0a1e1c6790785 0x1a7431546718d3a 0x186634e86188c57)))) (q (q (q (w 0x155232dc69f0cb5 0x1a7c44a45558d3e 0x198e34d86628cf3 0x18ea313c69b0c4d) (w 0x1a6c1e1463b8d36 0x197e34a865e8787 0x1a304c6950c11 0x1a2403b40078d12)) (q (w 0xd56344835480ef 0x18ca30bc6570c2d 0x195c31f46338cae 0x192632b86488c7f) (w 0x1952328c6570ca1 0xb9c00d46558cae 0xd661ac801a85cf 0x6a174c2e90035))) (q (q (w 0x1ae400d436386c6 0x19ee3cb801a8caf 0x6a33ec72d0035 0x1ea400d46838f6a) (w 0x1a56386801a8d13 0x6a34dc7ab0035 0x1df400d469d8f42 0x1ae63a5801a8d3f)) (q (w 0x6a376c6ed0035 0x1e9400d470d8f66 0x6e3d7801a8e5b 0xda200bc01706d1) (w 0x641b4400f801e 0xda635e83688033 0xc42187c2e1061d 0xb84189431185c2)))))))) (q (q (q (q (q (q (q (w 0xc3e1c4830e8627 0xc4a188c3890621 0xe4418c43138712 0xc5e1c883168633) (w 0x89a18dc3910635 0x11c1744227808a 0x195e01b865685d3 0x227a1b4c6c506d1)) (q (w 0x1b0433d46bd8722 0x19f6355867c8cf7 0x1a22341c6df0d05 0x1a9c34a46898da6) (w 0x1a6e36a869a8d2b 0x1e7234ec6cd0d39 0x1adc34f46a78d92 0x1ae635786b88d3f))) (q (q (w 0x1c32362c6a30dd9 0x1b4439646c98dba 0x6e36c801a8da3 0x95236ac0170d4d) (w 0xfd407c46df846e 0x169207cc1250236 0x182c30e860f0972 0x1bb623384690ce6)) (q (w 0x20b2028c0510139 0x272386c23b047a 0x1792396c059075a 0x23e4301829b08ca) (w 0x1b5600c86d48e97 0x1df600c80170d29 0x1e5e00c8017108d 0x28c093862d01c1)))) (q (q (q (w 0x5c00c867c8c5b 0x1c32281fe8f3b 0x15923d2c5190f43 0x1a7a3d4c0770d2e) (w 0x1eae00c8017001e 0x1a223d7c3bd079d 0x3c3ce47b3802e 0x1ccc39f85470f3b)) (q (w 0xef406b80a68f6b 0x119c236883e814f 0x227e2a485ca912b 0x23623cbc00f0f2d) (w 0x198c18848cb85e2 0xe6444a49198c1a 0x109c3394399873a 0x247e307891d883e))) (q (q (w 0xf3a49bc5b9110d 0x1ae249fc0bd0856 0x1d4400c800f002e 0x251606a81028d73) (w 0x25262dc829d110d 0x19d61cf86010ce9 0xe601d80390205 0x1eaa3bec00f0ef9)) (q (w 0x3c36a47ab8f06 0x253615585da8dab 0x25ce1dd841f079d 0x13a24bbc29d0bb5) (w 0x11b44a6497b8aba 0xb942d2494d8b72 0xe2c2eb497d85c6 0x28c415497f871a))))) (q (q (q (q (w 0x53c0a885da9303 0x260620989809307 0xef4167c2cf01c5 0x11a407149858772) (w 0x23b62f688ec930f 0x23b43c985e90f1d 0xb8c16f83d09313 0x4de09b83ce9317)) (q (w 0x26362fc85f70ff5 0xf4231cc5550c71 0x12524c7c3cf06e2 0x200a4c8c3870716) (w 0xdac1e949938a9e 0x17a43fd499586da 0x19be33789978bd6 0x1d224ccc41f0925))) (q (q (w 0x4023a4c97d047e 0xab430d499b82ae 0x150439d499d855e 0x15244c9499f8e7e) (w 0x6400787b29327 0x1ece40187d50a8e 0x1534497c7db125d 0x154c497454d8a82)) (q (w 0x151c3c745538a92 0x15343d949a18f56 0x1b563e686d48f67 0x1b223e6c4650bb5) (w 0x1f7c00c800f002e 0xa9615282549347 0x12b24d2c5bd1271 0x22cc35649a787ee)))) (q (q (q (w 0xb8c16f83cc9353 0xe1c1c584909357 0x26be15b8260935b 0x1a3a2b0c5610bb1) (w 0xa9c13a468f86aa 0x26ce15385d89363 0xb524dac23f1361 0x11e44d349a5934a)) (q (w 0x19b425c882c934f 0x26e62b585e0936f 0xa9611f80d90549 0x16924ddc4b70991) (w 0x91612289bd877a 0x5360a681590925 0x175a4dfc3bd07a1 0xa4c39349c18aba))) (q (q (w 0x13242cf83cc9387 0x271e23485d6938b 0x176a4e4c55d09bd 0x15cc2f149cb8542) (w 0x90412185548ae7 0x27361d4834c8483 0xc3c4e7c6630cd9 0x8dc150825493a3)) (q (w 0x27562dc877693a7 0x3824ebc1b70495 0x94c30481570c52 0x27664be88b304ae) (w 0x12124e4c9c90bc1 0x64c16e44858462 0x2776234849093b7 0xf824efc30d09bd)))))) (q (q (q (q (q (w 0x278606d88f90b46 0x20fa4f1c5b70bad 0x228412949e58b6e 0x77c3a282a113cf) (w 0xee41ef49e98396 0x27962da89e493d7 0xf9c0b580a901ed 0x16642e349ed87da)) (q (w 0x84c28f820a93df 0x147e0e080630432 0x27c61dc80c11205 0x27224f9c5111041) (w 0x5bc16a49c988ca 0xc341f249f58536 0x1374275877293ef 0xc2c2ae82570396))) (q (q (w 0xf841f289c70b46 0x16c1a349f981b6 0x27f6286859493f7 0x27fe04580870929) (w 0x15b42f0816d0bc5 0x11e42f785e09403 0x281622c87969407 0x2592503c18f1251)) (q (w 0x1d9428dc51b0a1a 0xbd4263860f0ce6 0x167c1de83bb05e2 0xf3c1e981fd0b36) (w 0x227c2a4841d042a 0x209c0d681b10eea 0x1ac43b0876713ae 0x8dc2d4876b017a)))) (q (q (q (w 0x282644f877492cb 0x28044584a0b8bf2 0x169c3b848b192aa 0xc12506c4f91403) (w 0x86401885ab0702 0x283e2a281c3116e 0x13e43b887751386 0x165230fc7650c3e)) (q (w 0x21c2508c5fb0752 0x64c24b8083072e 0x6fc214816f0306 0x1dbc2d5876b12be) (w 0x1acc4e188150a8a 0x89a40ac2c70ed2 0xcec0fa885d04ce 0x70c2c884bf042a))) (q (q (w 0xcec429485d8a8a 0x82c2f881ab0b2e 0x854290822b0af6 0x15140e1885d097e) (w 0x13c440a82930e4e 0x57444b48158c3e 0xeb416c868d0106 0x1da435985850752)) (q (w 0x1616232856d0ade 0x21761f383f30ed5 0x1dbc3468429062a 0xb6429287b90a62) (w 0x1de43b486b30b2e 0x5741f7487188ca 0x1da435980950106 0x28561f983e69427))))) (q (q (q (q (w 0xc5450981bf10b9 0x17ec2bf868d0c0e 0x119414d858510e2 0x1de42d785d70bb2) (w 0x15742b4856f0ada 0x1d122bfc2c70d66 0x254413386e713f2 0x1616443829b05aa)) (q (w 0x16240ee821103e5 0xb4c0c181930106 0x1a34443829b0b0a 0x10bc38389010eda) (w 0x14943bc85310b5e 0x1acc2ca85910be2 0x846508876f0ed2 0x11a42c2816f0929))) (q (q (w 0x21fc2f1442f8b5e 0x24043b645858be2 0xeb42c28779085e 0x28443b78211072e) (w 0x270c3b486b30afe 0x20543b884f30ee6 0x1d7a108c61f09e2 0x846108842f8512)) (q (w 0x1dd22bfc1830105 0xd0443942118422 0x17dc43b8a0d0eca 0x35406d876d0eea) (w 0x1b9c133874503ea 0xd0627881f304da 0x193c3b781790761 0x2ec16c82990bf2)))) (q (q (q (w 0x88414d816f029e 0x95c12a81050206 0x1d1437382370682 0x7d4133826d0092) (w 0x13c4358876703e6 0x1d7c10682110eee 0x181c22280668683 0x163c2b4856f0f2e)) (q (w 0x21dc1d183ad1412 0x1dd43b285f70a92 0x70c0e0877109f2 0x1ddc27887690682) (w 0x21ca1a0c75f0422 0x3043b6876b07e6 0x1d1436f882701b6 0xb64133829b02d2))) (q (q (w 0x281c373818305ba 0xeb42bc80828b0b 0x258a2c4c7690d66 0x64c46082d904ce) (w 0x16544aa856f1246 0x1d943ba85850b12 0x1dc22c2c4f1141a 0x22242d385850366)) (q (w 0xd0439382910e0e 0xd063af82110eee 0x17fc427864b0531 0x275c0d981b1098a) (w 0x131611b80c1104e 0x35c26285a90ed5 0x1ee4136876f0dce 0x1dd42fb82d905ae))))))) (q (q (q (q (q (q (w 0x1da435986b10ec2 0xa6c500875f0eee 0x1d1411b886104ae 0xd040e581dd03be) (w 0x28021a0c2110eee 0x1ddc1a0877309e6 0x169c3bb43418422 0xa843a244c58422)) (q (w 0x13b42ae81df0bb2 0xee43b683151202 0x111450245858b36 0x244c27645898ed2) (w 0x119423f89e90eda 0x4b43bc841b0b0a 0x172c3cb80830bd2 0x181c2c4806500c2))) (q (q (w 0x16162a487690d66 0x1db4346830b13d5 0x240427385f50bd2 0x15242c285690b1e) (w 0x1dac14388830e0e 0x1d943b985a90af2 0x1dc427c84f30eea 0x8443bb8341098a)) (q (w 0x15a4274421189e2 0x13162b489008683 0x20b22bfc1930afd 0x17d443b45858362) (w 0x193e28189108c3f 0x206240ac5a90eed 0x3a4091485d84d6 0xae42f1487184d6)))) (q (q (q (w 0x196417c49138aea 0xae445845ff8bfe 0x24fc3b5487590ea 0x2ec12585a90b46) (w 0x24fe20e85ca9163 0x1dac26583cf0a4a 0x92c2d485a10b46 0xa1c505875e92ab)) (q (w 0xeec17a89f29387 0xf3c1e98797077a 0x1d9c20e844d087a 0x270c3b486b10ec2) (w 0x6dc39385a90ed6 0x2ec4aa81b30362 0x1ac6143875f0bf2 0x1c9a437c26d10dd))) (q (q (w 0x21bc3af49558522 0x1ac437349c3850e 0x187c4aa46b19386 0x13e43b287750752) (w 0x1dda358c6b109e2 0x21d2358c6b1052a 0xfd41f649558be2 0x39442849c381da)) (q (w 0x1dac14a881493d3 0x9960748264902b 0x27624dbc4b7136d 0x166c1de81f10396) (w 0x6c43b283cf00ba 0x209c17882f7035a 0x314215884f11de 0x9b407d86b10ede))))) (q (q (q (q (w 0x205411b82870ebe 0x23743b548158e8a 0xa543bb87650b52 0xb5a4ecc6b10ede) (w 0x14342cb83ad1272 0x27ce3ba85f70a92 0x1acc136881513b2 0x1c9c14a87770ed2)) (q (w 0x2056143875f0522 0x1ddc3b486b313e5 0xa54148872704ce 0x98a359c2870ebe) (w 0x22c43bb49d983be 0x1b9c358876f052a 0x107424b48b1902a 0x17dc191889f13e7))) (q (q (w 0x7ec0e5850f09c6 0x12d445881ad03e2 0x1acc3b289d90ee6 0xa543bb84bb04ce) (w 0xa1c3af82910e4e 0x41c024810101aa 0x1dbc0ba80bb0422 0xc8e40a86e70d62)) (q (w 0x19b430e85b50b49 0x1d1444489648c3b 0x1c9c40a86e70646 0x1ddc143875f0522) (w 0x167c2644323852a 0x14e410346b187a2 0x1ace2fb8594840f 0x13b2389c7130ef9)))) (q (q (q (w 0x1df60e281bd05d2 0x205614a82870f21 0x222606280bb0de5 0x1792458c02b0611) (w 0x16c0fd496588ea 0x281602e81fa93f3 0x186c504c46d0bb5 0xae440d4a0b933a)) (q (w 0x28362ae84ea9037 0x124a1bfc37f0611 0x7140fd4a118856 0x9f413c87409427) (w 0x28660e081fa942f 0xaf60ed82bd04bd 0x286e021804504c5 0xb7416b82b90afd))) (q (q (w 0x287e2d785d6943b 0x288637f82890dd1 0x97a511c16d07dd 0xf7a512c26302d2) (w 0x289e23488870b36 0x23da514c39d065d 0x125a47bc4f5096a 0xfba515c39d02fa)) (q (w 0x11642e54a2d81e6 0xc5e0238316945f 0x13b2518c41d11ad 0x276c49c4a3389fe) (w 0x119c4e849db85ae 0xcdc1f549d188d2 0x153c10c433787de 0x28ce0ef8a328a9f)))))) (q (q (q (q (q (w 0x132a51ac53f0b95 0x1a0a51bc4b509ea 0x28e63f18019002e 0xbce17981b70999) (w 0x133251dc30d0f91 0x28f625a84f505e2 0x28e251fc415090d 0xc6251cc7e3001e)) (q (w 0x11c18d4319808e 0x1af602386bc8637 0x1e723cbc7690f2d 0x17dc44f479d8e66) (w 0x267e4c9899e9483 0x154a29dc53b0a99 0x1404262454d8a7e 0x154e2a687b4898b))) (q (q (w 0x23923dac5f11035 0x90c05344f589ea 0x1df627f877c814f 0x261240dca1b1211) (w 0x17a443a48e58076 0x147e006851e90eb 0x276a2ffc2df0bfd 0xe2c4e8490984ce)) (q (w 0x22561c58894930b 0x1bb21ccc38b0731 0xe5427546ed8716 0x2d405343918722) (w 0x239617188e4814f 0x1bb24c2c2e11309 0x9b425146ed92fa 0x152c29c89a28947)))) (q (q (q (w 0x25ee0e5897a93a3 0x150e2a185351345 0x11144edc5370d71 0x7b60f6858e9487) (w 0x1b92521c3831485 0x17dc5034a4592d2 0x115c3a98a45148f 0xeca522c41d0eb6)) (q (w 0x14842c9858f0a1a 0x6cc39282150b7a 0x169c3ab8a45035a 0x116452184450d72) (w 0x25bc3ad85f708a2 0x1d5e03b86968b7b 0x25be2ed82250bad 0x172a521c0630431))) (q (q (w 0xbc43584a458a6e 0x1d6a525c4f91493 0x16f44478a4104fa 0x1eba2dec7590e8a) (w 0x3041e740b5816a 0x2936334824a911f 0x1a2527c2a704a5 0x51e0a18147012a)) (q (w 0x1552528c23711f1 0x176a529c9ab0172 0x168412949219242 0x295607887848b43) (w 0x295e3f480c10df1 0x293a52cc27d0fbd 0x140c1c84a4f847e 0x29643b443918fae))))) (q (q (q (q (w 0x90c06b82568ed3 0x249e284892694b3 0x149452dc1b3114d 0x1f5a1c8c39114bb) (w 0xe443d94a5d94ba 0xe463ed835f06c2 0x1ccc52fc2930fbd 0x94a1c8c7330722)) (q (w 0x2972530c2370542 0x249c2ca87d50a06 0x1ccc3ed838f072a 0x1ccc2fb8a5e8fab) (w 0x1e0c1468732924f 0x94c11f879694bb 0xd841ab87510542 0x1d463f1878306be))) (q (q (w 0x77c0d988a70fad 0x1ecc2f481cb0ea2 0xd7c1b08a5d0fbe 0x1f5449387330a4a) (w 0x1e5a1c8c7db0722 0x27441b0835704fa 0x1f6c1c8835f0a9a 0x1cce17884d08723)) (q (w 0x11a444389f50925 0xf761ee84e28ea3 0x1da23eac1c11485 0xe543c185930bee) (w 0xe3e1c887db071e 0x8d21c8c17d0c21 0x1e5a1cac6010c8e 0x30446f464784ee)))) (q (q (q (w 0xd84323838e8ed3 0x172a1abc35706be 0x394131435f88a2 0xe3e06a83e486c3) (w 0x4da323c4b90349 0x11a44524137826a 0x1f5e0c782d48f07 0x4d609c81350925)) (q (w 0x40a09cc30d07bd 0x63c4a843218642 0x199e30786668fb7 0x23423efc6510531) (w 0x114c38947e385e2 0x268a229c4570882 0x1fbc39084550886 0x124c1b6849491bf))) (q (q (w 0x1d042a2880c86db 0x110446f4927933e 0xc2c195444186ce 0xac01383d88657) (w 0x1c22013c1c103ea 0xae40a87210512 0x21ec3c882930e51 0x52420b8130902b)) (q (w 0xa243c641418282 0xd5c04144179016 0x1ee61ab87b88107 0x206a418c3571061) (w 0xd5c43e481b86ae 0x218e1ab886290f7 0x24d243ec35710fd 0xd5c49c487f86ae))))))))) (q (q (q (q (q (q (q (q (w 0x661ab8018926b 0x3a00bc357002d 0xd5c43a400f86ae 0x15fe1ab857e90eb) (w 0x2552484c3571211 0xd5c4d2493986ae 0xd5e1ab8a1c92ab 0x269624b840f08e1)) (q (w 0x27d60e5829b04b9 0x28763f384510e29 0x290e021804707d9 0x29762a383a30b19) (w 0x26863c785371341 0xf6252fc0190cf5 0x14042c643018602 0x280a531c3a90ada))) (q (q (w 0x3c34d4a038ada 0x124234dc0170032 0x6434e4a65873e 0x12c2533c00f002e) (w 0x76c0414a6987ee 0xf1422988de94d7 0x1d7c13d870888a7 0x29b613b876a91bf)) (q (w 0x9dc4234a6f8f0a 0x29ce13b877694e3 0x1db253ac27d0ed5 0x1c1253bc7f704fa) (w 0x9dc38345bd8b7a 0x29ee46f8a79850e 0x10ba53eca730f21 0x29f653e842f84fa)))) (q (q (q (w 0x1af627786bd09d1 0x283253fc5eb0bc1 0x7c2506c1cb0616 0x2a0602981210066) (w 0x20a4ecc26b13b1 0x21fc43d405980b2 0x643444a839436 0x20a542c00f002e)) (q (w 0x15c0414a87831a 0x3ae08f812501d6 0x163a544c0170d89 0x61c0414a8b8a06) (w 0x120404141878332 0x2a3603081408903 0x2a2600780191511 0x28b2240c4810bc9))) (q (q (w 0x3ce07980af1136 0x1a9a516c18d1035 0x1b22547c0c9019a 0x28b2548c0c9019a) (w 0x140c2764a93821e 0x5cc2494a9583be 0xbc44b688d6952f 0x2a661c983ee92db)) (q (w 0x2a6e39b89490e4d 0x2a763fb89490eed 0x2a7e38b89490e0d 0x16dc188836b139d) (w 0x289c47384910b6a 0x1e7a550c469110e 0x2462513c2e1144e 0x11a44f549198712))))) (q (q (q (q (w 0x9ac0ef88c29547 0x17428281f8954b 0x9ac0ef83c5080a 0x29bc2d48a7c954f) (w 0x221a552caa5154e 0x98a553c1df11a6 0x24ee553859b1276 0x24ea554c3230ee1)) (q (w 0x24ee3c3846903be 0x2a6a555c42b1255 0x1fba54dca9d051a 0x1a5254ec7f70f06) (w 0x10402c4aad850e 0x2abe143871680b3 0x2ac601d803f07c9 0x2ace38e830d0e1d))) (q (q (w 0xf7a51cc4591471 0xb84171879f08d2 0x226e44d814285c3 0x260c55ac08f02fd) (w 0x4dc4b784930922 0x288c04141378926 0x2a4c116811b00ae 0x9ac50d826104c6)) (q (w 0x16e44bb422d81da 0x8b2511c77312ef 0x2ade1e284050632 0x33413181d714e1) (w 0x3b41358ab70192 0x124a55bc3c5080a 0x252c38148fb91f6 0xa14178884b09ea)))) (q (q (q (w 0x23ec21585a70e36 0x23ee143871c89eb 0x13d44a5c2870e1d 0x5bc40d809511f6) (w 0x2adc55680530236 0x75c552831901e6 0xf1420280ed04c6 0x173c27040f384d6)) (q (w 0x1f341f744f58b32 0x169c38d45cf8b36 0xf3c1e8842b05e2 0xa6c18c894b0b9e) (w 0x2c420280ed04c2 0x2a9455b826b01e6 0x33453840f3878a 0x1f36549811b0192))) (q (q (w 0x16d42db85630729 0x1774165836d050a 0x11a438587110bb6 0x11a40bb8a9e872b) (w 0x98c0eb87cd155e 0x5de1fd805d04d6 0x158e4ba8a6b04b9 0x1db20bbc17701e5)) (q (w 0x1db23e6c8a512ee 0x1f34234894b84ee 0x3cc0bb83fb01aa 0xa2454840f394fa) (w 0x1f360c08a8682ef 0xa243fb49758236 0x21a4547822c92ef 0x46a116c26b07ea)))))) (q (q (q (q (q (w 0x1012535c057031a 0x3cc1168a878b52 0x1c52116caa50632 0x1c5a547c3f5050e) (w 0x2a1a1cac287072a 0x8b6079822d151e 0x10043f289490ed5 0x8b6079822d07f6)) (q (w 0x166c2dc83e10ed9 0x1d944fb876c951f 0x288c54785db053a 0xa7413b868c853b) (w 0x21ec017872c853b 0x14340fd81a70d4e 0x166c2ed829b0fda 0x10043f2846907c2))) (q (q (w 0x3940878111150e 0x8b406a804301da 0x3ce53e80f304d6 0x1d7a116c2890f8d) (w 0x25d2346c5db0b72 0x1a32396c053019a 0x1d7a346c26b11d6 0x3cc346487b926e)) (q (w 0x176c4fa84e28d1b 0x23ae1ef859b0b3e 0x1dfa4bac8a50f0d 0x25d43c2840113ee) (w 0x1a3406a80ed0f0e 0x1a360798aa50f1a 0x3b41fd831907dd 0x1a3423284690f0e)))) (q (q (q (w 0x1dba079caa501e6 0x25d63c4868d84ee 0x76c0f840f381e6 0x24029872d0382) (w 0x27d613b87788e5b 0x3ce0798a878f26 0x2662547c2770ee1 0x24424a499988ce)) (q (w 0x47c04c881a9523 0x239a549c0ed0242 0xd2a54fc3b9063e 0xe3c4754aa5875a) (w 0x1c545598aa2871f 0x13dc186838e91d7 0x482559c469155b 0xba255bc0e50192))) (q (q (w 0x2a4c4718869019a 0x23aa55cc26b01da 0x138a475caaf050e 0x2aee47d84b509e6) (w 0x5bc042829b0729 0x354091881b04c2 0x23ec1438715114a 0x2192130caaf08d2)) (q (w 0x14345524395834e 0x1434455839491f7 0x32455c439580ba 0x2a3a552c26b1526) (w 0xc343b24aaf8b4e 0x288c13584f3071e 0xe3e4a48aaf08d2 0x1daa511ca2d0245))))) (q (q (q (q (w 0x17451180d5114a 0x16a41358949071e 0x3cc552894b08d2 0x2526143871a871f) (w 0x98c18581cb1575 0x982511c0ed11c6 0x252451188eb00ba 0x16a413580f3071e)) (q (w 0x2a0417442618b4e 0x3b447188e910d2 0xb0a1c7c1df04d6 0x1af4512825f0462) (w 0x984135838f03be 0x166c553426181e6 0x2842161c46907c2 0x16a41f5878508ca))) (q (q (w 0x1c2402e812302de 0x3b44718aa50632 0x1a7a475c26b01e6 0x2adc4348121019a) (w 0x16a43c2494984d6 0x1744a480d5114a 0x158c14d887a9293 0x174091818d0302)) (q (w 0x9ac2348aad0efe 0x2ab44a4877e8303 0x1a7a2b1c26b08d2 0x21a4090885101a2) (w 0x1e3a43dc05d04d6 0x21ec0728395872a 0x1dfc35b8aab0f0a 0x1c241358469155a)))) (q (q (q (w 0x23ac18d87870ac6 0x24ea2b1c0f30f1a 0x9842b1887b871e 0xba2130c26b01e6) (w 0xaa2b1c85101a2 0x482428c0f3154a 0x486135886902ee 0x48406a82891539)) (q (w 0x105c556822d00ba 0x4864bb846904d6 0x9ac08f8a6b1035 0x7045384177819e) (w 0x76c54d888b03e2 0x9ac092818d0106 0x5dc07480e5019e 0x63402e829c831b))) (q (q (w 0x286c090817701aa 0x984428826b01e6 0x1b22090c2610056 0x35416141778512) (w 0xe3c135897713b2 0x48613080f30242 0x16bc1dc8429026d 0xe543c2413788d2)) (q (w 0x2ab4072877f026e 0xc6c3c384690302 0x9ac07980fb154a 0x1e3435b86b50f02) (w 0x48443d87910056 0x25d413580f304c2 0x11a41358aac8057 0xae0158a8681e7))))))) (q (q (q (q (q (q (w 0x158a090ca3d100d 0x3b44e18a9310d2 0x13742ee413784d6 0x16942e884e08303) (w 0x1cec178872e831b 0x95405083ce845b 0x26ac2aa8241077a 0x26a41c687a88483)) (q (w 0x272c45085dd0b6a 0x1984213867884c3 0xc442da85b71542 0x289c55188870712) (w 0x18ec0ea429d87b6 0x168433685d90446 0x107c2cc84b70972 0x13444b684cd06ea))) (q (q (w 0x23454842c385e2 0x189c00080e0811b 0x53430d860d0482 0x199c18840019456) (w 0x124c55a84908483 0xe562d38790871f 0x247a20bc84b0585 0xc1a2b1c4b9096e)) (q (w 0xf412c43078062 0x5cc1c842598076 0x168634785328723 0x174642d80350691) (w 0xe52347c0911039 0x28342ee43958852 0x1b523d4c8611546 0x2e43d7481b8a6e)))) (q (q (q (w 0xee41de80e08f5f 0xc0e18184d4903b 0x18422d0c36f0b41 0x159434886990736) (w 0x125411184dd0737 0x94c23583df0bba 0x16742cd85b50b6e 0x1a6623482a11396)) (q (w 0x1d12428c9210dbd 0xac3a3885b84ee 0x105e27c841690f7 0x41f7841d1135) (w 0x35426b81d10632 0x140c0fa489b87b6 0x6c444d873d0e7e 0x1cec1168417035a))) (q (q (w 0x3ec1fd872f0b4e 0x29840e589d30542 0x1cac08a81170232 0x1c0c43d87310d52) (w 0xa7208bc729050e 0xc742348aa30302 0x247a08cc4050e6e 0xf442d280b90b6a)) (q (w 0x74418c80010b9e 0xa8411b84d7096a 0xf6c4e980d514c2 0x13b4024832a8003) (w 0x140c39f418183ee 0x6dc000873d0302 0x13e420b81ad0362 0x1cbc2d3873b045a))))) (q (q (q (q (w 0x72c08c83fb022e 0x1aa439882a114c2 0x21ec07d87290e56 0x6cc17884168003) (w 0x1dec3c085a70f16 0x14bc20f89b6822f 0x13344b680c70172 0x13e417888270e66)) (q (w 0x1dfc2d3878b0366 0x1ad43bd878107f6 0x1ea426e878c8233 0x60623488610bba) (w 0x6041568395071d 0x2a8c35a87810a16 0x11a445280df1556 0x60426e88928657))) (q (q (w 0xe5623488610bba 0x133c1888529139d 0x107c1e589b71096 0xe54156838f084e) (w 0x1e2c0d9824b018e 0x229406f80dd0656 0xc742348aab1546 0x1ad408c84050f0e)) (q (w 0x414287810ef6 0x643d823701f6 0x43c282850e69 0x1834044890a8003) (w 0x19940e681cf0626 0x189431486270aaa 0x192448e411981c2 0x272c16585b5046a)))) (q (q (q (w 0x1b42368173029a 0xa8412c811900e2 0xb9426687a68233 0x3ec108811905be) (w 0xe2c2ee4211841a 0x8443b2432b871a 0x9dc12580c70172 0x274c1fd83db046e)) (q (w 0x846150832b14c2 0x1c27c86370371 0xa8419582590232 0x6dc54740078342) (w 0x6e6124898a8233 0xef41e882f1151d 0x3ec0dc80070172 0x181453089d3041a))) (q (q (w 0x42d382110232 0x61fd83db10f6 0xa74235817d1159 0x31c003c94b0d32) (w 0x289c18e82371166 0x1a0dcc2a10656 0x169c0dc88270232 0x8dc4598a270656)) (q (w 0x101418e887b0542 0x158c26640018002 0x1e2c27c82f112da 0x92c06380b90b4e) (w 0x1e35a877b0f02 0x53450585b51239 0x18a4070807100da 0x1c630786090aaa)))))) (q (q (q (q (q (w 0x1d7a0dcc0b9137d 0x6dc0dc807110f2 0x169c3c582f10362 0xf6c1fd877f000e) (w 0x1dec3c0823701f6 0xa9c3af42118d6a 0x1e1c5518395082f 0x21ec0008211080a)) (q (w 0x1374129400194de 0xa7455185dd1142 0x275a108c2a108d2 0x464413429d818e) (w 0x24424b4119818e 0xec4048c17d0596 0x3840388629039a 0x9644d587af029a))) (q (q (w 0xa841958a6113a6 0xb2c04682348763 0xcac48e86490722 0x88c08c83b10ec2) (w 0x16e42da84650bba 0x169c42883eb050a 0x96400080fb07b6 0x274c06a8a610542)) (q (w 0x88c130408d90f6 0x2a8c2ee817d061a 0x11a434c821108d6 0x466150832b04b2) (w 0x29840468a271296 0xae43d82a10056 0x1c407081cd0845 0x84610d868e811b)))) (q (q (q (w 0x279a10dc46d152d 0x46615084690232 0x8461658211092d 0x1c40e788730f19) (w 0x6cc14e88270172 0x45c2d3877f0f16 0x1ad43bd878101f6 0x1b7c06a8861046e)) (q (w 0x21cc3bf41178f0e 0x6840e780070f1a 0x194448e4007846e 0x16942dc85b50532) (w 0x1ebc0dc88270982 0xa7403880b9077a 0x1e042df85a70f16 0x8d611b86b50ef6))) (q (q (w 0x209c427802500e1 0x8d421580c50f5e 0x3ec3c38117000e 0x218435a877b0f02) (w 0x752003c6df01aa 0x18fc16180718342 0xe3c27f891d0f16 0x88c3bf84f10f1a)) (q (w 0xe540c084dd0b6a 0x2a8c44380df0bba 0x1b7c00384691556 0x1dec3c080fb10c2) (w 0x13e44b640078d6a 0x60627988f2822f 0x21ec0008417000d 0x29ca000ca6f0056))))) (q (q (q (q (w 0x453e40078512 0x1882000ca7d0b52 0x44ba402b8c1e 0x16a43f84001950e) (w 0x1b1c3b486a0846b 0x234437542618076 0xb0e17182df0f36 0xb2e2db84670bb5)) (q (w 0xb8e00e81b111c9 0x6c4312865b05f5 0x23944ca80e3064a 0x125c00e88ef07a6) (w 0x30405a8969111e 0x1dac0bd89070ed2 0x410d82770dce 0x1be414e808c81c7))) (q (q (w 0x842046c237135a 0x232108c21b135a 0x1bcc3d781190b4e 0x274c048821102f6) (w 0x38c12682a114c2 0x416182610436 0x261c4ff408d850a 0x1894027806d0123)) (q (w 0x234417b85550c2a 0x168c11d823d0fc6 0x16942da867880db 0x234402784c10c2a) (w 0x282447240e38fc6 0x241c04480e30b36 0xa740bd89910ed2 0x226060824b0362)))) (q (q (q (w 0x13044ff85d30b49 0xa8c47288d101c6 0xa7412581b10112 0x3043b4890700da) (w 0x2412036c17b1322 0x2984413826f0396 0x169c3b8806d049a 0x5ec48380c10092)) (q (w 0x4213841f0dce 0x9840468a6f04ee 0x29f434680010586 0x22617a83d280db) (w 0x2364168681086d 0x38e1dd83bd024d 0x46638683c30b49 0xb3a108c9ff0209))) (q (q (w 0x122c4838101003e 0x228444388d108da 0x16742d1823b047a 0x1dec4b4824b104e) (w 0x1c3210dc0c10d6a 0x86c3c4423b85ee 0x1b43c280010dd2 0x8f60d888228437)) (q (w 0x6e2130c64d0531 0x19da137c2450982 0xc941cf804f0c2e 0x125c083808b132a) (w 0x18bc071404f87a6 0x7f40d88275105a 0x15242d382150f16 0x5d43af82790e52)))))))) (q (q (q (q (q (q (q (w 0x942ed846d009e 0xf4c05a82470b36 0x6b435a877b079e 0x1ba43c480c10f1e) (w 0x20ac13a40e38002 0x7f400e81b104de 0x169c10a81070f16 0x176c394848b0a92)) (q (w 0x1d7c2dc8279129a 0x6b435a877b048e 0x1ba406089730f1e 0x410d80e30856) (w 0x7603687890f0a 0x30412582390ebd 0x1b43c280010dd2 0x41c048810081c7))) (q (q (w 0x1554312861b02f2 0x1e2c0d881b704de 0xa9c15482ab0b4e 0x1dec3c0875f0b72) (w 0x1e1437480c10d6a 0x74000806d0f12 0x19dc532401d81c6 0x19aa048c611112a)) (q (w 0x1e2437487910182 0xc6440f40e38002 0x13ec2838a1f0816 0x1e2c23784d50a26) (w 0x1e1c17584c706e6 0x14944f8897307a6 0x3043bd87810d0a 0x1e1421482930b5e)))) (q (q (q (w 0x1e3c0d687890dd2 0x1e1400e879101c6 0x172a00ec00100da 0x7c027406d8a8e) (w 0x10ac427810701c7 0xcbc27b83128437 0x38c1e9426f8652 0x8ac30340e3820e)) (q (w 0xa8e230838512e2 0x165a154c5270b8d 0xc418242ab8a8a 0xca601283d2859f) (w 0x173416383c50039 0x293c4bd85d8871f 0xe561dc81388723 0x20a1cfc0570249))) (q (q (w 0x2ba1d8c50d13f2 0x7ca057c0ef0256 0x3be28683b103b6 0x4ae00b800f14bd) (w 0xc1a211c0c90035 0x15042a143078702 0x11862a489d0886f 0x249a220c3c50881)) (q (w 0x664251446b8976 0x13ee2f78a628947 0x2462293c05b11f5 0x17c416e4543807e) (w 0x16761358a828ac7 0x1682172c2e5136d 0x99c40b45a1870e 0xe6e1c6839a8b9f))))) (q (q (q (q (w 0x172a048c9ad0121 0x1cca2e9c37906f6 0x31c529460589f2 0x54c45082548c23) (w 0x1641a2415582aa 0x1d842dc874880b3 0x1fdc07686fe8c2b 0xfc01e84e28c2f)) (q (w 0x13dc27987c0807f 0x18a62a389da8c43 0xb9a1afc54906bd 0x3441804637806a) (w 0xc06286861e81a3 0x21e2183c30707b1 0x165a1ecc5b91242 0x20ec20d461f8a96))) (q (q (w 0x28c080464987de 0x11a44f040a38166 0x7440e7882e8ca3 0x1bca32dc25304aa) (w 0x17341638001071e 0x19ae2fa88848ccb 0x1b1233bc89f1105 0x1b8a347c0110012)) (q (w 0x1b84228889f050a 0x199437e85f5050e 0x9dc3ba4699800e 0x1c3c1af872e8d8f) (w 0x924358435f8bea 0xbc4375c4f90c0a 0xf3412483c88e67 0x14942e5841d07a6)))) (q (q (q (w 0x17d427c82f10e66 0x19ac18087028e67 0x1ccc142835f0752 0x1c33286c7050e) (w 0xa1439d43018d32 0xa1c38d8451113e 0x1c18088030bea 0x10f441943018cca)) (q (w 0xb1c1808a6e86bf 0xb3a332c5a70603 0x17d444f42cf8702 0x114413b87750e67) (w 0x1c53d87699106 0x1cca3d3c38f058e 0xb94266473388a2 0x25fc2d787dc8f53))) (q (q (w 0x80610086468fc7 0x1b2e3cf86cb107d 0x1e7e1c489eb0f9d 0x266a365c7cf0d95) (w 0xe2c3cf414f829e 0x187e1d3861e8f3f 0x1ff2044c4270111 0xf3a40bc721089e)) (q (w 0x2234346481f8776 0x24fa411c29b000e 0x11f42b584930aa6 0x17a42f285e308ca) (w 0x208c14282770eea 0xb244a580070536 0x21ee2f4889e9047 0x23bc20e88830eea)))))) (q (q (q (q (q (w 0x304411800704ee 0x208c3d389f49047 0xea423c8a689047 0x17bc21848858bde) (w 0x224e0af82c08863 0x14ec3d985371005 0x22561bd83b48a77 0x2252324c47d0c91)) (q (w 0x209453f84af0b02 0x20964468479134e 0x225611b82390e89 0x57c53f82310581) (w 0x20964468479104a 0x22363ac8a510fe9 0xfaa44dc3ad1169 0x14dc39f48ad88fa))) (q (q (w 0x38a2a6c54d0aa6 0xf2c3d440e38852 0x13a3d4c427083e 0x107402748b3853a) (w 0x22542f4889f053a 0x1dbc3ba87710182 0x1c44185a70ed2 0x225447c404f84ee)) (q (w 0x208c13b87450eda 0x114441285ca9047 0x5ec411868d0bd6 0x13e00382c7009e) (w 0x223c0a682e3120d 0x169c20e877112d2 0x3042f4889f0202 0x13c126876f0eea)))) (q (q (q (w 0x9dc00387691106 0x5ec3b4868c809f 0xb1c53d8007009e 0x5ee0db8584809f) (w 0x13e3d3804f13e9 0xb8e29681b3146d 0x147a296c0d50dbd 0x1d5c2b3451f80fa)) (q (w 0xdc42644585871a 0xc3427b84e28d1b 0x31c3d4896c8eaf 0xbc427c88d90172) (w 0xaae28482aa8ed3 0x150a3d3c1d71115 0x208e1f083df01be 0x22941ef80dd0481))) (q (q (w 0xd9c2ab42418772 0x115c384455786b6 0x209606080bb0f0a 0x2592445c47514fd) (w 0x16a45104485890a 0xf9234cc699058e 0xeb42ca488f88d2 0xaa62d882a8914b)) (q (w 0x209a2d8c01d0f25 0x6b40fd48d18182 0x12c0bc810491cb 0x23ae23289f6820b) (w 0xf62479c5b91365 0x9ec39348fb854e 0xa2436e49078e06 0x39c1f6490b8d6e))))) (q (q (q (q (w 0x8e42dc85a481cf 0xc41c083089233 0x59e20c81668063 0xfb2181c50b0605) (w 0x2085c1150216 0x4561f388bb08fa 0x4de02e83f5026d 0x7de02e850503ed)) (q (w 0x163a1c0c9ef0995 0x1dca45dc5010ad2 0x247e405891d84fa 0x9ac0728a6b0b39) (w 0x23d621588f49243 0x180423882ad0ac1 0xbec32c86710c32 0x22c06c801f06d6))) (q (q (w 0x23fc24988f5064a 0x41c080884f12e6 0x10c200fc42b017a 0x204a045c88510c6) (w 0x364080814f02a2 0x5462928530820f 0x1dca17dc5b91081 0x169c405432584ee)) (q (w 0x14c5094431923a 0x10c6218880088e3 0x15862f886530b39 0xc943c685f7123d) (w 0x120643e84808cb3 0x115c3f580c111ad 0x281c44f86fb083a 0x9e438e880b0e7a)))) (q (q (q (w 0x10c43b9827b04fa 0x10c6192878d0cb2 0x1a6c29089410429 0x111422c858f0fd6) (w 0x152437d841d08ae 0x202c39e8a07113e 0x9ec13e82790e3a 0x1434192878d0cb2)) (q (w 0xc963b984310f86 0x19b2218c3fb1265 0x9b40fd465982f6 0x43c42f467180ba) (w 0xfec092410f830e 0x1a6e0c7826d00ba 0x492192c3251011 0x61a1eac3d507ae))) (q (q (w 0x174076843110be 0x10c6463885e87af 0x207c3d781b70479 0x12ba11ec8fd07a6) (w 0x222c2b885811062 0x181237dc43d08ea 0x121445c471d8366 0x2ac0b34485925e)) (q (w 0x9b444686fc82cf 0x147443384790536 0x1b643dc82dc8e7b 0x178c2f082b90e7a) (w 0x82a242c4850a3a 0x204491473d8032 0x1a8a3b9c07f00f2 0x13c33246a384d6))))))) (q (q (q (q (q (q (w 0x1b723c6c6a70ccb 0x1dce2d4877304fa 0x1dcc353804f0d45 0x24008869f0d5e) (w 0x11402182630026 0x99c50d46a38d5e 0x1b72351c6a30d5e 0x1ee614a86af8b52)) (q (w 0x16a408e818f1215 0x16a448547c3819e 0x10402187c28fd7 0x1f0c3dc86948f87) (w 0x1ee600980090022 0x10c47786350925 0x21ec36c4635808e 0x4400482850cfa))) (q (q (w 0x1f0e34f80010026 0x10a434a86dd031e 0x1a9c368841d0856 0x4c00880090f72) (w 0x259c14286aa9003 0xbc436986d90a12 0x239c17583450d82 0xfa40c786cd0d3e)) (q (w 0x31423283970d2a 0x200431a8493092e 0x11c020804302de 0x243dc86a70da2) (w 0x1b321f4c0130022 0x1a9c02388ef0216 0x47405881230026 0x44020804307d2)))) (q (q (q (w 0x1f0a085c0090f72 0x107421486dd04da 0x1a9c1f481230216 0x1b4402080430f72) (w 0x42e00980090022 0x47606c81710201 0xfa630180db11c1 0x16ac369817b104d)) (q (w 0x183435186bb006e 0x168c1df82570442 0x21c24583e11026 0xfa408181011092) (w 0x1b0c01b80db020e 0x1a8c040807f00f2 0x1b7413e8922806f 0x304043c8490b52))) (q (q (w 0xdc040807f00f2 0x443688a430d9a 0x4c085868f0012 0x41e06088ee806f) (w 0x4c085868f006e 0x2fe05f89d6806f 0x20403f8037010d 0x290c366403780f2)) (q (w 0x942644037806e 0x5e41084087914e 0x10428681f48217 0x209c0d686d9008a) (w 0x1a9c20586a30182 0xdc00480110ee6 0x3e201bc0130d1e 0x1a54067818f04da))))) (q (q (q (q (w 0x93403f8041052a 0xdc00980090022 0x3e635787eb0d46 0x84602280411099) (w 0x46c0588905104d 0x63c02280410086 0xdc13680370d46 0x2400880130d2a)) (q (w 0x44538869e8083 0x10602080130012 0x1a7a021c1ad0421 0x440048041050e) (w 0x10c41342118026 0x10401b86a3018a 0x4400480f90d4e 0xed201bc2110026))) (q (q (w 0xbb4137404186fa 0x1adc43786dc8087 0xdc069827704fa 0x4c0048011108e) (w 0xcfc27640f98ee6 0x12b41628041090a 0x50c20c82d9095e 0x172c3998a3506d2)) (q (w 0x1b7433e806508a2 0x11413e82790282 0x20403f8079008e 0x4442386a3049a) (w 0x1060cb80130012 0x9f402085f90db9 0x240088847006e 0x29c201bc0f90026)))) (q (q (q (w 0x10600980090022 0x1adc01b827b0d29 0x2400888470082 0x6cc41340098026) (w 0xa6c16b40118182 0xde40c83248027 0x143a020c4d70631 0x135c2bd404589ae)) (q (w 0x1e626b831a808f 0x15da03fc56d0649 0x139c192408189ae 0x506276832481f3) (w 0xc92108c4e90649 0x13bc192426f89d6 0x78e26b81e285db 0xc92113c4d7044d))) (q (q (w 0x141419243198a02 0xda627f83248637 0xc921bec5030649 0x15a419241df83be) (w 0xfa62ba8324876b 0xc92242c56f0649 0x7641924315862a 0x135e272832483b3)) (q (w 0xc920eec1dd0649 0x21cc19241e183c2 0x139e27e832489cb 0xc92274c9110649) (w 0x22dc19244eb906a 0x13be2bc832489db 0xc9227ec8750649 0x131419243418682)))))) (q (q (q (q (q (w 0x13fe4808324898b 0xc92280ca0f0649 0x244c19245039272 0x143e3be83248a0b) (w 0xc922b4c8970649 0x173c192456d8d7a 0x15d650183248adf 0xc9227dc4fb0649)) (q (w 0x20f419245779516 0x15ee54a83248af3 0xc922e7ca330649 0x22f4192463591e2) (w 0x1a3e42e83248cfb 0xc921c8c3910649 0x193c19241f783ee 0xc9645d83248c9f))) (q (q (w 0x1a8e2b882b90bcd 0x1aae28683ad13f5 0x238c07683f91531 0x1a9c2d481768d5f) (w 0x16a43c64177809e 0x11b44c184928d6f 0x1af62de87468d77 0x20a360c5a71005)) (q (w 0x2443e40838012 0x1b36004887e8d87 0x6fa368c0091269 0x241ac41bf8012) (w 0xd96004836486b3 0xd8a369c00910c9 0x2417343638012 0x13f600484fc85cf)))) (q (q (q (w 0x24222bfc0090afd 0x2428146d98012 0x1b7600489548a07 0x3aa1abc00906ad) (w 0x240c340eb8012 0x3be00480ee830f 0x18da1d8c0090761 0x243e646378012)) (q (w 0x22e004808a8ee7 0x43a240c0090901 0x241eb410f8012 0x2600486fa87af) (w 0x1bee0dc80c705c9 0x2a323bec0db10f1 0xaf42ce877300f6 0x20a03dc26b1242))) (q (q (w 0x9ac31a459d81d2 0x1ff41c7866e8ee7 0x26343c4438f8fce 0xb721c7c7fd071e) (w 0xadc2b0466f84d2 0x1c6413d876e8ac3 0xb6a3c4ca070e33 0x15c368478d8da2)) (q (w 0xacc0c347b98c6a 0x19be136866f05ae 0x1bde1c787890ded 0xbc4263851b0f7d) (w 0xf4c47f81fd096e 0x152420e8215047a 0x1fe40d987391482 0x1f4441381ad0b4e))))) (q (q (q (q (w 0xb6211ec6cf0f46 0x57607b816902ba 0x25120b4c0c10479 0x77c01b82630092) (w 0x1d5436c8718847b 0xe3c3fe87fb02d2 0x23f20b4c6f70fce 0x1fc2bb438f927e)) (q (w 0xb0611482c0898f 0x131a0b4c16912e9 0x16a40b4451b932e 0x1044e141698ffa) (w 0x35c31c4137826e 0x18e6527887903aa 0x163a367c1870245 0x17dc37bc537076a))) (q (q (w 0xed4291471986fa 0x1d561f984e48e73 0x17823c4c37d04dd 0xc5407347a380fe) (w 0x1efe136891481cf 0xb6a3e1c7b50105 0x18d23e6c26d031e 0x77c13388c10da2)) (q (w 0x9a613483d68fa3 0x1b0a1ebc05d0add 0x158c2b7c2d70332 0xe7e0cc839e8ac7) (w 0x28120fbc1d903ed 0x9f40b447e78a1a 0x1ed424041698ede 0x1dbe3dc80368903)))) (q (q (q (w 0x61c0ed88cd10bd 0x158e2f885628f73 0x1c02237c65908dd 0x72000c0010d32) (w 0x402782350b52 0x2822000c42f14e6 0x16a42d8401d829e 0x621780010f22)) (q (w 0x137a0a7c2a70721 0x1f2a11ac389071a 0xa84195438d8b56 0x1f7433587108723) (w 0x19c22d8c289050e 0x16c43c0885509a6 0x1424201805d139a 0x1f74214838c89a7))) (q (q (w 0xe360b489ad0b4e 0x13c3cf808b0f01 0x134c37885ab0f96 0x1f8a045c7e1071a) (w 0x13dc3db808b0b4e 0x8d2045c7d9046a 0x22e04587d309e6 0x22c25a85a70fa5)) (q (w 0xe362d387dc846b 0x9f43b344d38526 0x196639985b18fba 0x196438882950719) (w 0x1f4c3ec84d30e62 0x1f4a269c08b096a 0x22e04584b50b56 0x8d43ee84290921)))))))))) (q (q (q (w 0xe2c1c3808b0f96 0x26b2045c4d302d2 0xe361c682358852 0xe343e984f90b81) (w 0x16c21c6c389070e 0xc5c27444d38b52 0xe3426987ca89d3 0x17dc14d8952871b)) (q (w 0xcae3f1832b1322 0xc9c17885a90f95 0xe1c2d387d309f2 0x13a21c3c7e30712) (w 0xdf41c387e10aea 0x5a418e808b0fb2 0x13f43ec4387871a 0xe1c3db87e10116))) (w 0x71b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047486656),(3,2064449),(4,633902378470253132472697708697),(7,128657491853445),(8,454910295299956761),(9,140750441873471),(11,128657491853459),(12,128657491853475),(13,131952268165252),(14,4686022487205159837716),(15,136129065402321976787519673158081850843142),(19,70125815077935553447248005),(21,1825629815405912092242252031639556),(24,125358554259597),(27,1085468677548081254),(28,1677885447),(31,57181517660167),(32,13423403111),(33,98530627521422909741015048),(34,1080992018976014439),(35,1144045712696524903),(38,1188963496839159812),(39,5704785945),(40,936836693155217541),(44,534852968530387177594783252633),(47,900803498022609028),(54,1153060609002799309),(56,1324114368627269669),(59,14942214005766452543494),(60,14362927207),(61,9408663731441973272724),(63,140203907735654),(64,1144046262788374631),(65,11678236816),(67,3984965150914137309189),(68,454916894383251476),(69,843855),(70,168796006615221842187011064880922290601988),(72,172881056634402425068398018199786461724678),(81,17593998188563),(83,382836206641291283),(87,824246153520513171),(90,50583239335955),(95,55528692850693),(104,8117540287063193231493),(112,10256777031044749778962),(113,4612122914322634711060),(115,7969961824273598406758),(117,65289927187899670227787924),(119,8892235968220457369758),(120,121504424173632),(121,55314001523069623900758089),(123,819742003801809042),(124,130857454583910),(130,436889297707253777),(131,50583374045209),(133,436900842579345425),(135,977387234293719193),(138,8080646800015084748953),(139,454914145604149284),(140,65965413987461547400737329299561955332),(142,436879402505281556),(144,76775201828336747751743524),(149,1053962173263970376),(154,53332622417941),(155,968391030155190375),(156,463922444504809545),(160,127556637737062),(163,66498447125092136012382340),(166,53332488216599),(167,8559861274430962884663),(168,130300651741276),(170,571991241227755547),(174,9445602260533132845202),(179,14966546581),(180,1835104),(187,729663412841750553),(189,14647169694374115295238),(191,1582186419313723367543556622385158),(192,60480052568134),(195,106114550341785),(198,314468205850267247214774861862),(211,127555698188424),(220,5704810515),(223,779210704854622272),(227,1582186424452580546205703156662278),(233,1324087980348203042),(234,1324114368627269666),(236,11208515686),(238,11745419366),(239,12282290278),(240,100617059360870),(241,819750800901554279),(246,9445818464107209629861),(251,7416419870133569396838),(256,49515893028487522547644576202355933219),(259,1085496714423730339),(264,130857454321766),(269,3579051173862111911956),(275,100067035111527),(278,8412616112100734443564),(282,68725986992207),(285,119989614221898740826267654),(286,8892159406471599300628),(288,16949563708187679802494784191038799876),(290,549493036313698323),(300,4161200135),(304,14610379787920023584796),(306,7010591510957521100953),(308,968384433756758169),(311,1071984267951915110),(319,16911802397),(334,55531041865733),(337,77380144848957964937699501),(338,32439284260889),(340,68726658211932),(341,1153054011127627949),(350,140200082071727),(352,864796144030802078),(353,14228324419),(357,69825498669118),(359,116561655931021),(368,117656267792451),(369,563006585048735789),(370,250093812170447533423001124868),(371,108312768168068),(372,109412279795844),(374,130855172620390),(377,468429893161000965),(380,11953868503918762827780),(381,69825297080375),(384,1026937271796375576),(385,1062975419631042693),(386,954875284611965060),(387,68916889258320926084333709),(388,1026937276964839556),(391,179226167279687),(392,179227241021511),(393,179227241136199),(394,118210990497894),(395,14362935495),(396,132506789159014),(397,15638012006),(399,29319919527919614859747397),(400,2693544428269966901268),(401,6778470429),(402,9445818463007631024230),(404,414377897445457925),(405,1085473621591990351),(411,1049460773398061206),(416,1085496718383169638),(426,14942340130748496445506),(427,1153061705292906653),(428,112710814679172),(431,5192923329041046965412630984523977),(432,828762947891437715),(433,120407396073604),(434,129203489095812),(436,15638241382),(438,53332622811168),(446,16175145062),(447,1067478470241067140),(448,4612172464368527310884),(451,647241),(454,139101173956687),(455,9445872506193091788820),(456,69824290496567),(457,1144037465621479582),(458,463922444504834121),(460,2576128492272047016320048250077190),(461,18445188629502782599727253331441336326),(463,7969862735735947427985),(472,8892235968219853389982),(473,1008921229187940496),(474,132507192090726),(475,1080987069898653840),(481,14647120165776485146642),(484,3837377677628765667349),(490,66801010733993954571919496),(491,8560194579841487675494),(492,7969961783585560551479),(494,31435871780660140518457367),(500,140203772993638),(523,864760951738982455),(529,8855166824842150453380),(535,1572989),(536,7121267467393110843412),(538,562997787881611284),(539,1085497817693896828),(544,995415928467324956),(553,1053963823134769180),(557,9445881516151260446895),(559,869299193969377433),(560,1085497816955330684),(561,1153054011597562064),(565,130307496837164),(567,18112881600840249774432605326702428166),(568,1044961019980619909),(576,9445881516149851037840),(577,1008928926708973726),(578,132507191599206),(579,1144036915530088606),(593,869278850789572753),(607,8892375604548789969060),(610,1085496717242605670),(611,1153061708514558054),(617,1744975),(619,131404995551334),(626,972895730502123622),(627,1031442525658071142),(629,127556637876326),(630,1062975419295572070),(631,16174669926),(634,4686026994657910317094),(637,9408924974859540832358),(638,9408979020802237669478),(639,1071984269093052518),(640,1085493417700860006),(641,1148550409621086310),(642,1153061705292832870),(647,1031415585207107686),(650,9445881516150320857160),(651,499958389490360388),(653,9408979020804585734240),(655,95118293082245),(659,1085486270942593169),(662,10133946423),(664,69827377856604),(669,139104127500388),(673,3763460089245669244944),(678,139104127500332),(679,1139536611417292940),(681,1139541013557887020),(682,14499438098204019703812),(683,1080994217999425708),(688,1148550409084133529),(689,1148550409084141721),(690,1648378493627318318),(691,1648386740300103726),(692,999917328266346598),(694,130856246362214),(695,9445881489759491334297),(697,1153061708111528111),(699,1153054011731837030),(700,130857252995174),(701,132504440201318),(703,106114550341789),(706,38085258972452033805811718),(708,1139539363417530426),(718,824254399589310608),(720,37480722275692617059024940),(734,106115086336028),(743,125907370434662),(744,574473094970082794893888233608),(745,140754468610253),(767,207996898847158477818741964804),(768,14352044320389790793794),(769,423386199433338905),(770,486444290798067748),(771,1062978166598246540),(772,14794586003383372529668),(773,14794766178158820032578),(774,14610172612439680614406),(775,15089733908562725355524),(776,14499555219832951709702),(778,12214853699),(779,9297983254902872915992),(780,14351918195407746891782),(781,14462598659850004201478),(782,4460688068078809726915169061851819083729092626),(783,9445818460806594273425),(784,125357748199527),(785,23576710020813959689478148),(787,3252503),(788,9335137999113988522038),(789,3186971),(790,27204003916433218269806615),(793,3350811),(794,104465954168934),(795,108312969625746),(796,21103563402291030823589724152878120964),(797,3252519),(799,3350823),(800,3219755),(803,3726467505962992566307),(804,77077138554231571273400472),(807,140203907399782),(808,4685909891718998056985),(809,1153027620230865041),(810,3350847),(811,89070240825351),(813,2089281327771814240621441486815236),(814,3252549),(815,3285317),(817,3252551),(818,1139527262480801857),(819,12064467880474358890500),(820,486445941139071012),(822,14610298737421724516418),(823,140750441865369),(824,1044945627421900953),(825,15053020595190753755202),(826,262470492148165809933201719312),(827,1153060609002799169),(828,14499618272979467206722),(829,900808995714924616),(830,1085496718383431782),(833,1144003375592931454),(834,563017030879158357),(836,1026909785281298532),(838,3984965149814424313933),(839,1085468125779001446),(840,33551602663466231138893870),(842,729668911339962396),(844,83571407069208),(845,7933005281333618090132),(846,963859390498111574),(847,864780198695960640),(849,9445881516150320799919),(851,954852191243370580),(853,1085478024404041873),(855,76774833294327873776369817),(856,3984965149813551693844),(857,9335137999664684073153),(859,9334782164709875376193),(860,1053962173263822902),(861,572024229395660831),(862,100059853537308),(864,16980508772),(865,140200686117008),(866,729666712316706840),(867,1966145),(868,1134996176338190460),(869,529870376669163829950157144080),(870,140200551833744),(871,65289115531160426537730184),(872,106115691372688),(873,70125667436400930001584260),(874,1053962173800874068),(876,140750441865373),(878,584366036002721968585752969373),(879,4161200150),(885,486444290798067780),(886,1416263395516071695166875080784786096824303620),(891,9445872508951938793574),(893,2048768509300564457257346401476614),(902,1787965339372404740),(905,1053962173263609884),(908,1139543212648046694),(910,486444290798067757),(918,55617339989812977199136901),(924,1085497268340342886),(926,1053962173263757483),(932,100063745957947),(933,77380660686673759569330201),(936,58337459770249212190228567),(938,968391031363125350),(939,463924643527991334),(945,495453140528439334),(948,30528955996468540493561862),(951,8892199939423438315622),(953,104465886814310),(958,572004985391734809),(961,572010484829167638),(964,1085498365368909926),(966,9445602261634724921488),(971,128657491853370),(972,129753983303717),(974,1053962173263740972),(976,2150098839976533167854894152990724),(977,1153061708514443366),(978,2251510887994791519974630409420804),(979,828762948361281672),(980,141574248110181199457729880137267545161732),(981,1053962173263904832),(983,6174711827),(985,1139541013557887076),(986,140203907358895),(988,7121271975399644209305),(991,1044945627421917337),(993,1148550409083928720),(998,1153027620230897817),(1000,1085478024068391014),(1002,129753983197317),(1003,869299194036461721),(1005,106115624050841),(1007,15089995133836471926812),(1009,16912474191),(1011,1085478023464255641),(1023,104465954168995),(1033,423386197889835030),(1034,16913006764),(1035,9298154421375527026716),(1037,76473450488741795987030100),(1038,10256772556582583205911),(1039,50583642480660),(1040,2150158270771006118228631549427716),(1041,252568180981081323446043262992),(1042,9335047902372093435925),(1043,3691282452),(1044,83017289097266),(1045,1825580282690812405835944039596036),(1046,14647012050793696116740),(1047,1582191373794443236556237485244420),(1049,633898146455031147736273125577),(1051,122604070322286),(1052,572010485164728352),(1053,100065961246871),(1055,2150158270771006118235229424582662),(1057,76472860116369143835926688),(1058,68009493813736415738118280),(1059,89070240825402),(1061,56631627382820),(1064,7969961783589587107895),(1065,1031434827197628552),(1067,1044941228704391304),(1068,47834460618772),(1069,12214345782),(1071,106115154436246),(1072,4161200166),(1076,101167352012950),(1077,8412580045369423429668),(1078,140750441873567),(1080,7969817686545936883848),(1083,9445872508951737270445),(1084,69822948237334),(1085,1148557009375428781),(1088,11543257132),(1089,1409089),(1091,572024229395619902),(1092,116558433329173),(1095,572010484829044758),(1096,128107333361748),(1097,864796144030826657),(1098,1490995),(1100,1044940129259872392),(1101,1153054011597332625),(1102,572024230066839646),(1103,1153060609002799277),(1104,69825297104947),(1105,468414498119122961),(1106,9445818464106941325457),(1107,59380540940324),(1108,9408979020804519690448),(1109,8560248627436069265541),(1110,1148538315999994006),(1111,486445941273698340),(1112,1026937276964839561),(1113,250093207781356213307932090388),(1114,1153054011597390025),(1119,77380587593335932066791632),(1120,1085478023464272017),(1121,968375087236694169),(1122,860274950338150547),(1124,15704875175),(1125,3837377677628094578708),(1127,46732599918617),(1128,46732935462937),(1129,101167352037439),(1130,968378385838825625),(1131,454914145604149268),(1132,3837377677627759034388),(1133,3726679198787327729684),(1134,454916894383218717),(1135,12886179904),(1136,3579096243393221804052),(1138,127555697967141),(1139,50583374045252),(1140,968375087236694163),(1141,1004359347591520278),(1142,141304224292990),(1143,50583374045204),(1145,69826370822199),(1147,463926292795432998),(1148,391847256133091353),(1149,972895725535322167),(1151,67626139820052),(1153,563003285440184340),(1155,11544002604),(1158,3691298838),(1159,995381289220677764),(1163,105014568083506),(1164,69825565704251),(1165,69827377741886),(1170,47834460635158),(1172,140750441676953),(1173,50583374045213),(1174,936836693692129420),(1175,131957100593356),(1176,463918596079820822),(1179,572010484828979259),(1182,995415928669397190),(1183,140754468831325),(1185,104465954169007),(1187,12885925952),(1189,14362001473),(1190,69825498406943),(1191,936859234150260876),(1192,106115624075417),(1195,106115624263840),(1196,4482947375374922244458048463773841),(1197,1966205),(1198,534845713462633787396524007474),(1199,1278077),(1200,1143997876692230165),(1201,139650796011665),(1203,1085495068914647213),(1204,50583239426073),(1205,11543748652),(1207,69827176415279),(1209,53332421550100),(1212,17046683773),(1214,8187830322),(1215,8523825231),(1216,1926992330709070757955680631570436),(1218,38387305919409498479984711),(1220,141304223744064),(1222,141304224292960),(1223,46734747738132),(1225,139104127131748),(1228,572010485097603104),(1230,118479416146543790589607942),(1231,139104126533676),(1232,1139541012483932224),(1233,1135035763589218428),(1234,866596112242180292797012377630),(1236,12214222855),(1237,6174711875),(1239,1148524020201087126),(1240,38387896044061079367925786),(1242,4686022466316049661978),(1244,1153061708514549982),(1245,486447590608248900),(1246,549493036313624595),(1248,131400163344478),(1249,968391031162069145),(1250,3984965149814021595204),(1251,572024230268117079),(1252,77380660763244851725328454),(1254,72846340934460285912645768),(1258,138546988941435),(1262,572010485164728400),(1263,4058752127208774099017),(1265,69826371108955),(1266,2576170576490284032236265043787782),(1268,64382716314359581811826824),(1269,51682885673030),(1270,7969961822626277163157),(1273,121502545084448),(1274,17046683713),(1276,1044945626817921169),(1278,1153054011731607753),(1279,53332622319625),(1280,16979361850),(1283,140750441652377),(1290,999917329072070854),(1291,16912842811),(1292,1044936280230658181),(1294,9335047913369357680668),(1295,69827377872990),(1300,3837359656632179630088),(1303,1153060608667132061),(1304,995351048690933780),(1308,76776124651994073097543806),(1309,9371846778646071795783),(1310,463926292661215268),(1311,1144036915731415198),(1312,1139543211641413805),(1314,1153060609002922204),(1315,1139543209829179545),(1316,3984965149813551734804),(1317,486444290798067732),(1318,486445941138948116),(1319,69822948237350),(1320,47832917008409),(1322,995412078767349824),(1323,1026937273474383893),(1324,30239120105491),(1325,59380540940333),(1326,77380587593335931865243849),(1331,1053962173935091798),(1333,6789108968389319229585),(1334,14227767361),(1335,14228652116),(1337,16912449601),(1338,14228103252),(1339,16913186902),(1340,1278017),(1341,1573020),(1342,2064576),(1346,1053967671761666148),(1347,17047224446),(1348,1053962173263577112),(1359,3579091739247999885385),(1361,572010484829167686),(1364,15301296157),(1365,53332153114653),(1368,6308945927),(1369,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451640,get4 s2451640 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451640 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242a3800f06fd 0x1f6427d89cd0a6e 0x13c378840300ba 0x22c18d838d0f02) (w 0x16a43e587e10bd6 0x502004c3870f6e 0x21e43b3438d862a 0xf5c3a7884501aa)) (q (w 0x1edc18d805d04da 0x1d9a1ebc08b070e 0x13a60cb871104f6 0x1f641d4835f1085) (w 0xe1c3db831b09d2 0x1f621afc5f90116 0xe1c3db808b0fa2 0x1f3c30187ca89d3))) (q (q (w 0x1d3c1af83f707fa 0xe2c1eb86f109d2 0xd7e00483870f6e 0x77c1ef838d0f9d) (w 0xe444bf874f0b36 0xe24004835f0f02 0xe1c3db831b0716 0x9dc3b340098116)) (q (w 0x13f419587e086bf 0xe1c3db808b0fb2 0x1e02004c00902d2 0x1f2a004c00906be) (w 0x169c004432b93d6 0x17a42fa80008013 0xd7e1da88be8003 0x5a21c8c3fd02d1)))) (q (q (q (w 0x17cc0b44197832e 0xff62fa816887af 0x5a2224c44902d1 0x17ec0b443ff87fe) (w 0x126624c816889d3 0x5a2228c45102d1 0x6440b44195832a 0x112e22581688323)) (q (w 0x5a227dc5ef02d1 0x11340b443a18742 0x113e2278168889b 0x5a2223c44702d1) (w 0x11e40b443a5874a 0x11d623a816888f3 0x5a223bc47702d1 0x126c0b4447b88f6))) (q (q (w 0x127624e81688937 0x5a21d4c3a902d1 0x12940b443ab8756 0xebe1d78168894b) (w 0x5a2253c4a702d1 0x100c0b444a18942 0xfde1fb81688807 0x5a21fcc3f902d1)) (q (w 0x127c0b443f187e2 0x6760ce8168893f 0x5a221dc43b02d1 0x10fc0b4443d887a) (w 0x11ce2398168887f 0x5a20c5c18b02d1 0x6140b441898312 0x67e0cf8168830b))))) (q (q (q (q (w 0x5a20cdc19b02d1 0x12a40b444b38966 0x12b625681688953 0x5a2257c4af02d1) (w 0x12c40b444ab8956 0x120e244848282d3 0xeda1c9c4890725 0x12241d943b78912)) (q (w 0x1176244845c8767 0x102a203c489080d 0x1224202440b8912 0x122624485fc880b) (w 0x2872000c5f70001 0x100406844b18892 0x15d6284896681a3 0xb722d8c5f10d45))) (q (q (w 0x66449645c184ce 0x39e1fd80e68bd3 0x1efa1cfc26d073d 0x9b43b745eb8a1a) (w 0x17ce13687b88bdf 0x1da22fac2c7037d 0x5d400f45f9870e 0x100c0ce84b2803f)) (q (w 0x17f624285948bf7 0x5840cf86598106 0x1782335c4a90966 0xddc00746a388f2) (w 0xe321a4c34b0692 0xf1433241d983b2 0xe361d4859686ef 0x26e2332c44d0b95)))) (q (q (q (w 0x26c25446f188f2 0xc5450a4711895a 0x1cce1d786c28e63 0x1f8a1c3c3870f6d) (w 0x67408f474f8012 0x134c11a87ca8ecf 0xcaa004c0090fba 0x8d61c4838b09a6)) (q (w 0x1d3c3f0847907cd 0x1b2c18a800907ee 0x1d4039806f046a 0xe1c1a98351069e) (w 0x3c35b40098116 0x1be3d580170032 0xc5a039c98d0cc9 0x1d62e781df11d2))) (q (q (w 0x1aba045c3a50965 0x188a11ac8d5056a 0x24417432b8012 0xd46004860c869f) (w 0x18621a9c0090cd9 0x2403b43878012 0xe26004861a80ef 0x19e21c5c0090ce5)) (q (w 0x2430544d38012 0x180600486008b9f 0x20fa1aac00906a9 0x244ce460b8012) (w 0x1866004861c8c1b 0x71a0bfc00902fd 0x2417241c78012 0x186e00489e485cb)))))) (q (q (q (q (q (w 0x208230ec0090cb5 0x243d446238012 0x199600486748cb7 0x1bea00fc009003d) (w 0x24237466d8012 0xbe432e83528013 0x24e04981f088df 0x13a40cf818b0cb1)) (q (w 0x1ba32ec3a90cb3 0x1592339c43d089a 0x16c0fa46758d26 0xe36286838c80b7) (w 0x1b5233cc2290105 0x1daa357c54b0a72 0xebc2c946b784f2 0xebc253878c8d97))) (q (q (w 0x1d3e0cb82d88df7 0xd2a3b4c3af02d1 0x14342c7476f8752 0x10e4300867e8f03) (w 0x1e362a3881a8cff 0x62e0c5819f0105 0x25433cc15f0cf1 0x170204ac219042a)) (q (w 0xf8a3cfc6d1033e 0x21430e40dd81ba 0x1ede36882d68f53 0x1ee621e844d0da9) (w 0x277a3dfc1950105 0x9ec09347cb89ee 0x20b44d8862f0826 0x49e2dc823f0f42)))) (q (q (q (w 0x104e06680c90d05 0x32453580af0105 0x6bc31140af81ca 0xef406183c9035f) (w 0x30e1e683d30776 0x18be1be81df0681 0x183c21284330715 0x12e401080b7079a)) (q (w 0x292426889bb0b3e 0x8627c82f10992 0x2de2978529035d 0x16120d7c1dd03f1) (w 0x228c0ac82230a2e 0xe5449288f709be 0x56618684b505e2 0x20a212c4e90df5))) (q (q (w 0x2344380443389de 0x111451c45178eba 0x1d0c13c87788b0b 0x16160008585113e) (w 0xea40c884030965 0x183e52285848323 0x1c042908799119d 0x8e42868a070b1e)) (q (w 0x183c22b87f10ef2 0x16163e485850a6e 0x6cc36c8a070a2d 0x169c40385850e86) (w 0x145e54385a90fe2 0x6cc2d486050fe1 0x15042a488070e86 0x235a2c2c5170a4a))))) (q (q (q (q (w 0x169c4038a0712c2 0x16a43f885cb083a 0x145c2c289f50f26 0x13a42c745178002) (w 0x163e274879e8b0b 0x99c2c784e905ad 0x13a40ce82da8b1f 0xc4433186748c1f)) (q (w 0x17742cd85b507be 0x1242188c469110e 0xdc4348408f811e 0x13c418889ff065e) (w 0x72c2ae830b04de 0xf7c26e839b0922 0x228412982230b36 0x17742da881301be))) (q (q (w 0x16dc12c83db05c2 0x752188c469110e 0xdc4197804d0006 0x208c30d86130c7a) (w 0x1244188838700ee 0x1374137839b09e2 0xf7c0e582230616 0x16dc2da855d04a6)) (q (w 0x177445080df0b36 0x9641708813110e 0x136328846907b6 0x37e02e84010249) (w 0x9663778a070e1d 0x1f3438383231401 0x1b9c3af87750bee 0x13415382a10536)))) (q (q (q (w 0x1dd4523870685c3 0x271a188c6e70ebe 0x632197c59909b6 0xcbc1ef418d87ba) (w 0x95a197c4690b3e 0x93c1f0418d831a 0x13744e3424f8b46 0xf841f282570b36)) (q (w 0x11a417080db049e 0xdf440142e1809a 0x159428984cb06d2 0x167c0ea81a109e2) (w 0x42c03b86970c7a 0x9bc15682af1562 0xf842cd89c70aba 0x93c12b81cb05c2))) (q (q (w 0x36c1f2830b009a 0x4d4413426f88d2 0x23e0478492826b 0x1d7c3ba85f705ad) (w 0x50c016814485c3 0xdc62d487ec86d3 0xee41e6831f1045 0x9b4170431f811e)) (q (w 0xa84153826f0dce 0xa9c3af804d0536 0x542137c04d0542 0x13740c64151883a) (w 0xabc2a1832f09b2 0xf94234824f055a 0x42e23480db0216 0x271c2ae84dd05d9))))))) (q (q (q (q (q (q (w 0xf940e5859b0616 0x1bfc06d890d07c2 0xbb20c6c26f08d2 0xf9418681cb0616) (w 0x13406d810b121a 0x11a40c68a1f0aba 0x42e02682a70dce 0x1e440c6c29b12a1)) (q (w 0x42c02682a104de 0xdf40ee81f2849f 0xb8640681ad04da 0xc343ab8251111d) (w 0xcbc13687e70f8e 0x4d40d6880d05c2 0x11a40c781870e42 0x13415087910216))) (q (q (w 0x42a09ac24f04de 0x9bc53e804d031a 0x1341508416831b 0x93c0c78706849f) (w 0x134153810b031a 0x1632026c135052a 0x67449441358752 0x93e27482d8831b)) (q (w 0x23e2150c7df0715 0x5b424342e1854e 0xbb61ad83a5095e 0xe44197c3a90965) (w 0x12b41d48408870f 0x8c4449439b895e 0xf762f085e50d9a 0x20a1efc3ab0105)))) (q (q (q (w 0xc9a0c4c19b0312 0x230a193c37306de 0x15b21b7c1df04d6 0x203c2dc85d90aba) (w 0xdbc3b9829b056e 0xdbe2f781df0eea 0xf86402827d0ee1 0xc343ab859f07c5)) (q (w 0x19ec559868287c7 0x136606584178d3a 0x136e3f68aab0e3d 0x1fc42098aab0e45) (w 0x24dc09983108827 0x12243fa841309b6 0xadc12d81d70946 0xb540f8829b0da2))) (q (q (w 0x43c163826b01f6 0x1f9c200826900ba 0x270c26c441384d6 0xb42d684a38082) (w 0x14242c5811b125a 0x7c40fd81d704b6 0x158c2fb86d100ae 0xdbc087826b12a2)) (q (w 0x169c02244d98826 0xadc02b848903f6 0x43c13582d50da2 0x7ee26c836f0826) (w 0x108c3f684350e3d 0x2c4016880d0fea 0x7c40eb825b0236 0xb543688057125a))))) (q (q (q (q (w 0x13a41ff898d094a 0x43c13581fb07f2 0x7ee36882d4805b 0x17cc0f8841380ae) (w 0x167408f442384d6 0x10d60c3826b073e 0x9ac01684130245 0xb621181db030e)) (q (w 0x61c26cc25b05a9 0x108c0ed802d04d6 0xb42f985c0805b 0x203c49b8774805b) (w 0x136e2cc84e08847 0xbb6035838505d9 0x79402b86d104b9 0x46a1c2c02d04d6))) (q (q (w 0x1376135885f030e 0x1f1a2a1c85f0d9d 0x70439782930b52 0x9e43974563805a) (w 0xd842b1867b0376 0xb40f3826b0eca 0x39406584dc86c3 0xd861b087ba8197)) (q (w 0x158e0ce83ff0249 0x1cdc14985a90c2d 0x270c13580fb1566 0xdbc01681c10082) (w 0x23b417188108adb 0xb8e40387430cde 0x1142b081c10ada 0x158c1b7802d038a)))) (q (q (q (w 0xb4135803309ba 0x3cc1b7456d86c2 0xebc4ac84b281e7 0x11430784e90da2) (w 0xdbc13581bb037a 0x1b422c5c19d005a 0x67430784e90ed2 0xd8c243801b0b1b)) (q (w 0x158c43880cf0b16 0x9ac079819d07fe 0x32c1b780411386 0x9e43b640f38b9a) (w 0x3cc34e81bb0e6e 0x1044e18361005a 0x3ce2b680cb06de 0x6f4022856105c5))) (q (q (w 0xb8e1b7802d0376 0x179416d84830339 0x6a16dc2b704d6 0x3cc17186830ac2) (w 0x3ce1b080cb0ada 0x1fc4559858f0fd9 0x39447489af0fca 0x17a2171c36f04d6)) (q (w 0x1b4436c83af05da 0x2acc0ce860f09d2 0x1143f285610fe2 0x1a9c0dd81bd1186) (w 0xb40f3836f04d6 0x1b44212892c85db 0x2acc0ce860f024a 0x158407687f10fca)))))) (q (q (q (q (q (w 0xcc017804509ba 0x3cc17182ed038a 0x79c1b7826b06c2 0xde41db40f3805a) (w 0x3442b1839f068a 0xd401987ed0802 0x224407940d180f2 0x20c040823285c7)) (q (w 0x121c2f483670da2 0x12cc255806b07ae 0x158c43883d5019e 0xbb61b7826b033a) (w 0x33c03585e903f5 0x271a1b0c26b01be 0x201c3f987710b72 0x1b44119855d1096))) (q (q (w 0x6b41b08199030e 0xd86134836f005a 0xbb41b082b70ffd 0xce417e81a90376) (w 0xb40f382eb0c6e 0x1004285850d04d2 0x150a176c26b13d2 0x1b4412f42fd84d6)) (q (w 0x10041a2826b0756 0x97e1b7826900f2 0x1b441db87ff06b1 0x1dd413d871e8673) (w 0xce41cf80cf06c3 0x27a4176834504be 0x1e406882e30802 0x79c07982690a1a)))) (q (q (q (w 0x3ce1b7802d04d6 0x100445581a70da5 0x4dc03c80cb04d6 0x72c1f141e786de) (w 0x69c0fc867b0d3a 0x4dc13582fd01aa 0x97e0f380cb06de 0x35426e89af0945)) (q (w 0x1a7433d826b07c6 0x72c065836f026e 0x97c1ff826b03f2 0xad413240cb83ce) (w 0x79e13581a6826f 0xcc26e84d903f1 0x61c016826b0196 0x342065c1e710ae))) (q (q (w 0x194c25284050d56 0x1e40fc805104b6 0x10d407480ed0106 0xd4019802f09ba) (w 0x61c016836f04d6 0xd607980cb10ae 0x32438a827b0ed5 0xd435380e509ba)) (q (w 0xd607981e70196 0x32e0ed818708bd 0x1c84068c27b0eed 0x3ce2fb836081d3) (w 0x3a6079895f01d1 0x24bc2c786ab0809 0xd941b18359046a 0x3a4064863705d2))))) (q (q (q (q (w 0x32c36882b70b82 0x9ac26e81230066 0x75c01a83c5005a 0x142065c1db030e) (w 0x61c16a4051805e 0x9ac065825b03b6 0x24dc2c7801a8197 0xa6c15b8683108e)) (q (w 0x3a634e826b04ba 0x6e33d850d0035 0x3a406a8925061a 0x9ac0fc803506de) (w 0x112074c69d0196 0x14419f8405075e 0xb407481fb038a 0x7e401a83c506de))) (q (q (w 0x14608780cb04d6 0xa6c15b84230fe9 0xdbc022840305aa 0x43c065826b03f2) (w 0x163a074c02d037a 0x3a4079c5eb080a 0x3a60658035078a 0x32c01a83c501e5)) (q (w 0x1374064836081e7 0x3cc074805101ca 0x142c498867a80a3 0x32c13581f906de) (w 0xb401980e501aa 0x28f400d40c9806a 0x6b434e80c90d12 0xdbc06581f9006a)))) (q (q (q (w 0x49401982fd01ca 0xb4028826b033a 0x203c48c87748037 0x26341eb83e1096a) (w 0x143401681bd06de 0xee4065826b03f2 0x6742e040c9806a 0x3a406487f481d3)) (q (w 0x32c00d81f90a1a 0xebc25940c984d6 0x13a424384150da2 0x1142b0858d0c1e) (w 0x67400d81bd0192 0x4dc0fc802d06de 0x6e02880cb04d6 0x482064c7830f91))) (q (q (w 0x8ca064c0c91566 0x1ef2074c18705a2 0x28ea079c7f31196 0x2c407989250f06) (w 0x19bc2c180e9024a 0xdbc0d680450ac2 0x32c13581f909e2 0x6c02882fd01aa)) (q (w 0xb40de81a9006a 0x203c3c187f481d3 0x35408482d5056e 0xd400d805105fa) (w 0x9ac0fc80e90a1a 0xedc1a240f38196 0x8cc040835d0612 0x10d41cf82b3057a)))))))) (q (q (q (q (q (q (q (w 0x6f4074850d01e6 0xf14016800d0352 0x32c13581f9006a 0x6c028836f00f2) (w 0x2041048232801b 0x10a439040818566 0xb6c2f684970856 0xd741ac81c10102)) (q (w 0xd141cb83b706b6 0x32c09b81f9008a 0xd400d836f00f2 0xbf4072800d0c6e) (w 0x63c0b78435005a 0x1441cf826b024a 0x1c5c1488736808b 0x158420b81c10192))) (q (q (w 0xb40d680450bd6 0x39406a80cb06de 0x3401a801b05fa 0x1441358125031e) (w 0x1a745558694808b 0x4940c78045038a 0xbf4072826b005a 0x3401a801b00a2)) (q (w 0x1b242f682da808b 0xee43c189030d06 0x2c401983630d3a 0x39400d800d008a) (w 0xb402882fd01aa 0x32c1358137006a 0x3613580cb1186 0x9ac1c2810d0825)))) (q (q (q (w 0x1b342f2400d801a 0xb60298a188037 0x9ac46181db015d 0x344a587868067) (w 0xcc3968846806b 0x3b4434888314f2 0x1a7a022c27704d6 0x29ec39480330e5a)) (q (w 0x3b4434800d04f2 0x343af804504d6 0x1dba019c035008a 0x12ba01ac05d0806) (w 0xd2022c475087a 0x58c20d40358a1a 0x14e288862280a3 0x2060e180930a9d))) (q (q (w 0x253a049c3f107d9 0x36c1e140af875a 0xffc3b340c9814a 0x23c35d817e8197) (w 0x119c2db899912de 0x3a618d81d881cb 0x74a079c8830e51 0x42626f84e30446)) (q (w 0x1d8c0ef410d861e 0x285c393410f8396 0x16c40c584ae8243 0x13a41c641378be2) (w 0x3cc36c890682c7 0x25ac3a0873f0002 0x5fe1be859481e7 0x93a0d4c2431379))))) (q (q (q (q (w 0x16a409041d78536 0x79e2a685ca83b3 0x684093855f0c71 0x8fc05f82a5104e) (w 0x293c111887901ae 0x7ee31d8350824f 0x14ac1c5407180e2 0x46a104c2a90b8e)) (q (w 0xa6c16a411b8a5a 0x28407042338dbe 0x123c246831f079e 0x13c18040a1903a) (w 0x554236815a846b 0x5ec10040d981b2 0xe241a886410aaa 0x8dc486886102ae))) (q (q (w 0x53414f825482ab 0x18441948826829b 0x1bc20abc7af0aaa 0x19741c3415b89f6) (w 0x1cfa100c5f70892 0xf7a121c4f309fa 0x62c25684b308f6 0x100c0ce812484b7)) (q (w 0x40405e870284bb 0x2204394816f032e 0x5c415780d884bf 0x5c62fb873e81b3) (w 0x90e44082430e51 0x1ca439f85f70241 0x153451742659102 0x1ca40c782dc84d3)))) (q (q (q (w 0x99414fc26d1102 0x1762159c8810e52 0x16d414c85db024e 0x6c40bd86230c9a) (w 0x92c044897301ae 0x30411b8255017e 0x21436182d8857b 0x233c0db84e50c3a)) (q (w 0x1cac35482bd0e86 0x1cd411b81330b7e 0x1ca42d3873b03b2 0x3cc39282651102) (w 0xb6c22881e685b7 0x79e15986e304ca 0xaf43a187b50e7d 0x1aa40f381970afe))) (q (q (w 0x1cec09985bf0e56 0x1c9444087290b4e 0x1cd415986e301e6 0x9443b141e783b2) (w 0x5bc2bf81010a0a 0x90c2f1855d05b2 0x1cec0ec87350182 0x99444087290b4e)) (q (w 0x94614d80f30e4a 0x25cc09480a702f5 0x1934325862b0496 0x1d0c15382af0532) (w 0x16fc39586a904a2 0x22042d3873b0266 0x3040798725046e 0xa6c3a781d90e6a)))))) (q (q (q (q (q (w 0x94613288810e52 0x1b8c128882903cd 0x3cc39282370566 0x2c054814683cf) (w 0x1ca4079883b02ba 0xaf423942af9102 0xabc45683eb0e86 0x1c9439586a901f6)) (q (w 0x4cc39a888101e6 0xa7c37142af86b6 0x1cec2df82af053f 0x1ca42d3844503b2) (w 0x79e0f382651102 0xa6c12887cd0dc5 0x994440872903ce 0x1d020f3c121120e))) (q (q (w 0x1c9a128c96b0a9a 0x9963a182bd054e 0x1aa42e5825108fa 0x220407987250e56) (w 0x188a128c96b0e82 0x6c440f80b50112 0xabe14e80c1119e 0x1074222879d0a22)) (q (w 0x8dc39586a904a2 0x1cec09980f30e4a 0x9464b587410b4e 0x1d04128835b04d1) (w 0x52c094425192d6 0x29c31982730146 0x1c9a051c6230716 0xf1c2d280a30b76)))) (q (q (q (w 0x172c29286b10982 0x1d0439586a9083a 0x6c40db80c112d6 0x3cc3928237119e) (w 0x21410e834e8297 0x1b0c430825504ea 0x87611b85e50536 0x1d0a134c2a70579)) (q (w 0xa944158269043a 0x23fc0bd864d0532 0x2244b9814b016a 0x1aa446781b70362) (w 0x25ac44087290e56 0x3040798725046e 0x52c12182648297 0x1aa42d3873b04a2))) (q (q (w 0x220407987250e56 0x1d041fd86e307ee 0x79c1f9873512d6 0x220439481710266) (w 0x7a0a5c96b0e82 0x10ac06082371166 0x52c381801f82ea 0x3cc392872b0d52)) (q (w 0xfec37183f707b6 0x52e0f383f30e6a 0x17b411b874b053d 0x1cdc3a18aab0e06) (w 0x1cd407987250296 0x79e44087290b52 0x172c2ab83a9026d 0x17b421e84750b4e))))) (q (q (q (q (w 0x79c44087290e86 0xae42b9879c843b 0x674259825b0742 0x1cdc3a586e30806) (w 0x3cc39282370296 0x1d0c2f685a90e6a 0x8740f388810e52 0x11444958702843b)) (q (w 0x1cd410e8243883a 0x79c0a587370b52 0x36c12f81d683cf 0x1c94440872914a2) (w 0x17ec37141d781e6 0x16a439a83a903ae 0x1344408729131a 0x1cdc079872503ce))) (q (q (w 0x134121873f0296 0x1c942d4873503ce 0x4840a5873701e6 0x132c21682e481e7) (w 0x52e12480b30702 0x292a029c1b100a5 0x92408b41d78182 0x14942e5841d11ae)) (q (w 0x169c39d822d0dd6 0x4840ec87350e5e 0x2204394817101e6 0x28c42e540f38242) (w 0x4862dc814e822f 0x1d120a7c1b309a1 0x16a435b4171809a 0x12bc0b682c483b3)))) (q (q (q (w 0x42e08586f483cf 0x6143df421d8e02 0xbc44d580c2830b 0x30e297852909f2) (w 0x188a116c22103a5 0x90e1e683bd0776 0xe22128c41f0799 0x12520bec17302fa)) (q (w 0x119c4f1425b881e 0x96e12d849684bf 0x2aa2132c3f107cd 0x1343c9427384f6) (w 0xb5a14fc7470f0e 0x15bc16e42b38572 0x25bc04842bd84da 0x187c0794091811e))) (q (q (w 0xc344e4839485b7 0xbb625f80f285c7 0xbf64b7808f0711 0xac61c586550561) (w 0xb0629f82c10a45 0x1c4a184c18902d1 0x205a18fc9a308a2 0x78a18fc31f089a)) (q (w 0x70c07941a7834e 0x1bd402787e483c7 0xce602786f88653 0x64007801705d1) (w 0xd161d485fa867f 0xd3e2a4809505ad 0x19c21b7c43f063d 0x3ca0e1c50b0386))))))) (q (q (q (q (q (q (w 0xea41844379913e 0xe062a280f28613 0x2a221c2c31909fd 0xc340c04389889a) (w 0xe2621e83888717 0xe240ad892b0de9 0x114437084490de6 0xe942c9415b883a)) (q (w 0xe3409c86ee873f 0x1bcc1dc839f00fe 0x1bd454485470b52 0xff4232847908ea) (w 0x17842be85ca8273 0x4e61fe815b0272 0x8a423d86cb0105 0x15ac29189b90bc6))) (q (q (w 0xff409c815b8a6e 0x8a61fe85ca8273 0x2a2423a8a5b0f45 0x151c2a4853701e6) (w 0x169c37c82290a4a 0x126c4dc422987fa 0x4e411483891152 0x222446b413987fa)) (q (w 0x1b8420e85a70df2 0x1bbc22486f308a2 0x235c37c42298752 0x165c1c685090dde) (w 0x14dc379841d07fa 0x112444482290712 0xb62114c4510dc2 0x163c277865903ce)))) (q (q (q (w 0x1c0434c86e906fa 0x229c1fe82290272 0x169c37c81b30a4a 0x1a643748a4101e6) (w 0x8a42e581390e02 0x181437741e787fa 0x16a437981e70752 0x169c29286f90366)) (q (w 0x8a452080f30b96 0x4e438086990dd2 0xc6432c413987fa 0x4e437e41e78752) (w 0x8a611f85a48273 0x1b821c4c2770dcd 0x1bf400086d904f6 0xe261c486e90dce))) (q (q (w 0x1aca1cfc6990dd1 0x157419b83ef0666 0x87443c85d901aa 0x1b9415385b90b9a) (w 0x119409c840b0712 0x173410e885105f6 0x1b9415385b90272 0x8762d486fd0712)) (q (w 0x492199c9a50929 0x1d1a054c1230152 0x84c07941238066 0x88c11288608427) (w 0xe862f682bc866f 0x8ca1d5c6c70f1d 0x343ac80d5031e 0x3ca119c6c70f1e))))) (q (q (q (q (w 0xf1e14983b78bea 0x1e3c0c78233023d 0x122406542338d8e 0x44402b87ed0d86) (w 0x281c14d811b0bea 0x16fc14980f30fb6 0x343ac818f0466 0xd52065c6c70f1e)) (q (w 0x190c32286630086 0x68c28c839903fe 0xbec111862d04ea 0x1dd42dc88f3129a) (w 0x1b7c43082cb0092 0x1b5c3ed829b0236 0x63c07d81330f5a 0x1f141fa87ed046e))) (q (q (w 0x203c13787f50d36 0x8cc065880d0742 0x1b1c3c7800d0eb2 0x10c13c87748087) (w 0x4464c68a068087 0x1e3c065880d0086 0x4443c740438d8e 0x256c40640cb8d8e)) (q (w 0x1e3a065c0cb0223 0x1dd20d1c6c70fae 0x72c0f8811307b2 0x6b40d1829b10c2) (w 0x203c13787f50496 0xf1c40680b10742 0x343ac82370196 0x1fb4363878f031e)))) (q (q (q (w 0xeaa021c043019e 0x442021c04304da 0x9405140cb8b52 0x166c2da83d1131e) (w 0x147c2ab40258182 0x52405580d30262 0x28e2e585a7028a 0x14442d382af1005)) (q (w 0x114422c8445125e 0x2ae3d686d7083a 0x28c030827901e5 0x8dc36182bb0156) (w 0x32c3f682670eb2 0x20343ba80430dfa 0x17b416c83ab12b6 0x28e1d5895b101a))) (q (q (w 0x23cc17d81270d81 0x1b5c13c80a3101e 0x30413387590f5a 0x10c37e80cb0fda) (w 0x256c40687750756 0x9e413486c08147 0xb1c3d686d7101e 0x180c3fa4113901a)) (q (w 0x6cc2a9846508fa 0x200c46785730bca 0x44c05585cb0b4e 0xb34169857f032e) (w 0x1dd44ad880d0146 0x1d6411b80cb0fda 0x1bf409983ab04ce 0xacc2bf40a38086)))))) (q (q (q (q (q (w 0x1734051878f1312 0x30407140ab8d8e 0x2ae055811081c7 0x173447683c71019) (w 0x1fb4027878f06ae 0x10c37e80ab0196 0x10c42bf40ab8146 0x172436e40cb82de)) (q (w 0x28c0d682490196 0x203413c80f30db2 0x32e02186fd12b6 0x92c088c0c106e1) (w 0x1bf44ad880d0196 0x209a065c2390086 0x1f5402f41118222 0x200c4c9850b0102))) (q (q (w 0x3cc09381f103e6 0x4440d682790492 0x293c47982fb0396 0x1eb436b80cb0eb2) (w 0x203c4ad880d0146 0x1dd402186fd0156 0x7a021c3610756 0x6ec079401f809a)) (q (w 0x2060e080f280bf 0x3ca051c54901e5 0x14e407940ab8a96 0x44610c80f28197) (w 0x722089c21501e5 0x15440794127841a 0x19603280f28263 0x3ca0d1c21701e5)))) (q (q (q (w 0x83403441bb8c0e 0x18e03180f280d3 0x3ca0e0c20d0ab5 0x8342ac41c98a7a) (w 0x1ae106806a83e3 0x3ca0ffc20301e5 0x1840794203840a 0x81642980f280c3)) (q (w 0x3ca10ac87701e5 0x290407941bf837e 0x81e10380f2842f 0x3ca10cc46101e5) (w 0x83440a4027804e 0x9be10688828467 0x3ca157c87b01e5 0xaac07942b38aea))) (q (q (w 0x51e10681468557 0x3ca106c7a701e5 0x13b407942d38a02 0x1ee03d80f286af) (w 0x3ca04ac09501e5 0xa8c07943618d5e 0xb601680f28547 0x3ca160c2c101e5)) (q (w 0x70c079434f869e 0x70e19c878a81e7 0x1b12171c4b505c5 0x5de00b800f02ee) (w 0xc2c18a8aa30f0d 0xdc60bc860c8673 0x5da0e1c1c30fd1 0x3435a41778032))))) (q (q (q (q (w 0x7e21ccc6a10d5a 0x13c3dd41a7834e 0x13c3f743ab8dde 0xf0c1a943d58dfe) (w 0xf6602084ee8787 0x11cc256818b07ce 0xf7e27483f10876 0x1de21f1c5210225)) (q (w 0x204428b872304f6 0xa4410b440192f2 0x104e1da8584880b 0x12cc25784730811) (w 0x107e133823c882f 0x9f41db818f0dcd 0x25a437644238526 0x1aec26982fd0012))) (q (q (w 0x1592212c3530e1a 0x71c34b8155039e 0xbf404780770aaa 0xb2c233825f044a) (w 0x243a03bc6bb084a 0x19e404a81a30102 0xb5c1d082dd12c6 0x9b413c80a3042e)) (q (w 0x20638385f7001a 0x6b44d881fd0225 0x2fc46782791056 0x73c1dd85b9047e) (w 0x1c8c2dc8a4f0b4a 0x8fc25a870b0d4a 0x107405a8707054a 0x1c7c04086e10e0a)))) (q (q (q (w 0x226c24040958e36 0x23bc17887170e1e 0x17dc04a80c107a6 0x1c6c38f80810dc2) (w 0x9e40514095883a 0x25638f8707012a 0x1c7c04a8279042d 0xd3c16e40958e0e)) (q (w 0x8e446781ad0366 0x1b8404a82670bee 0x1c7c38d87070102 0x257c39040958b4e) (w 0x1c1204aca7b012a 0x30421e841f04d2 0x131c37087130e46 0x28c04087190546))) (q (q (w 0x9e438f85f7042e 0x25438586a5058e 0x1c1c2d3871b0b7e 0x20413b87088103) (w 0x9f439040818e0e 0x6fa040c7070102 0x1b4a04ac0e302de 0xc6c02e80e901ce)) (q (w 0x1c542d4872081c7 0x206383827d0102 0x79c19740e7832e 0x100402141558722) (w 0x71e2258080837f 0x38a02bc0570235 0x33c040411b87f6 0x12cc51f8168819f))))))))) (q (q (q (q (q (q (q (q (w 0x9e4149877683cf 0x8fe0218001044b 0x19d212fc2910101 0x103c41685d712de) (w 0x19b42cc84b90486 0x1334294852f018e 0x6e451e814f11b2 0x8d435a877b0366)) (q (w 0xbc427c84bb078a 0x53c29285ca8487 0x6443bf82f109f2 0x8d43c7823308a2) (w 0x53e04084bb078a 0xf1411a89190621 0x48c07d83b90976 0x64625d83c5046a))) (q (q (w 0xc5407181150691 0xfec02e850d098a 0x188c0e7864681c7 0xbd4294820f01ca) (w 0x13cc42588a70cb6 0xa7c14e80b901c6 0x6441268237104e 0x1ad43bd81b301f6)) (q (w 0x90c3bf878f0466 0xf1411a823f029e 0x84208ac4bb037e 0xa7c23481df1382) (w 0x16640df80e30f0e 0x4543c784b50632 0x8fc0a782430efe 0x12ec0df83c5046a)))) (q (q (q (w 0x30c01041158522 0x30e099836e8043 0x164a0a7ca550f21 0x299a0c8c3fd0a8e) (w 0x1dfa119c43d089a 0xff40ad423f8756 0x10f422687aa82b7 0x9a61ee84ae8487)) (q (w 0xa7e1fe815b0486 0x8ca134c3fd04d1 0x107421e831f1256 0x13c09c83f904d2) (w 0x9a60ad85bf053e 0x9a414fc5a914dd 0x614145808084d3 0x151c0518177008a))) (q (q (w 0x9a403e83fd02b6 0x16a43dc85ca854b 0xa960ad83fd054a 0xffc0cd87b9095d) (w 0x9a40ad83fd054a 0xb8c2d38a84854b 0x113411982e389ee 0x66c28a84af008a)) (q (w 0x13c09c840307f2 0xff43d1815b054a 0x61446f419b84d2 0x1f40cd8243095e) (w 0x66e1fe815b04d2 0x129c121c5a90735 0x19240cd83fd0942 0x12841d2815b02ee))))) (q (q (q (q (w 0x1e8c0cd83a90082 0x19243c3426987fa 0x1eac3bf84b50f96 0xe940ad82690f16) (w 0x169c3d183a90082 0x9a61fe819b0942 0x9a42ae86a30485 0xff40cd84a1094e)) (q (w 0x299c1c58a848487 0x15c404181650836 0x14542f285e10aba 0x169c00d824307f2) (w 0xe941d783a90942 0x56c1fe87a30336 0x6c24c85ca8037 0xa144d0416587fa))) (q (q (w 0x6c23a81650146 0x5c174864e8037 0x1e8c23a8019001e 0x5962a3815b07fa) (w 0x66e256871107b9 0x2a14121c475087a 0x150400d815b07fa 0x149445382698a8e)) (q (w 0x9a405181b302ca 0x6c1fe824282cb 0x6c1fe819a8487 0xc24171812a8337) (w 0x17841f385710466 0xba43d581770036 0x1b540078019002e 0x1e8c0ad82430b52)))) (q (q (q (w 0x146a119c19b07fa 0x116c02c426982ca 0xe5413440598752 0x11ec53380590256) (w 0xba4119846508f2 0x5c0bb86d505ce 0xff43d58019001e 0x5942d4801b02b6)) (q (w 0x1f2c19440598486 0x1e140ac87868467 0x12d42e682330d6a 0x149c27881c3047e) (w 0x624041859700f2 0x58423c855d00fe 0x22c0cd819108b6 0x16422685a7074a))) (q (q (w 0xff400d81650b52 0x12cc23c84088037 0x11ec3e14059826e 0xebc36183fd0bca) (w 0x9ec191408b8036 0x113418f8463150a 0x62c022815b0b7e 0x22c1fe801b08b6)) (q (w 0x1140b18058808b 0xff4045845b0316 0xaf2022c01b0b52 0x11600d804507fa) (w 0x10f42df8291063d 0x16602280a302b6 0x13e427985030255 0x1792045c5470f66)))))) (q (q (q (q (q (w 0x6c1fe81370e66 0x233c0ec413780b2 0x5960d9866902b3 0xd14095860503b1) (w 0x22c0d981650272 0x16409b84750f66 0x11429285470146 0x6e1fe815b0036)) (q (w 0xea418c84030685 0x6cc30288af0256 0xba43d980a30a4a 0x64007801705ce) (w 0x1162a385a90f1a 0x28c29281b3115d 0xba42bd40598f66 0x151c0078019002e))) (q (q (w 0x6cc11b81588117 0x1640458629026f 0x28c3d980450272 0x2a1405e88d6808b) (w 0x107418f84490f72 0x4ac2df85cb0b4e 0x63409c83fd071a 0x11403983fd008a)) (q (w 0x166060838e808b 0x1ce1fe84511489 0x169c03982730101 0x169c3e04045808a) (w 0x13dc279853b071a 0x4aa039c04507fa 0xe94542808b89f2 0xff41c685970b4e)))) (q (q (q (w 0x1cc38c804509e2 0x18a4008813882b3 0x13e433d857b006a 0x3c00b82e90146) (w 0x151c3d9878d0032 0x114039871902b2 0x151c04587b2806b 0x13c438c82010b96)) (q (w 0xff401a8449008a 0x14ec1c687c0806b 0x169c01a84f709e6 0x1fa201ac04507fa) (w 0x4e2022c78b046a 0x1ce08a81b300b2 0x1e1414384b10b95 0xff422883788117))) (q (q (w 0x172c20e83d282b3 0x1cc0ac8081018a 0x1dfc00d82f107fa 0x16a4022808b046a) (w 0x6c0df83fd0a6e 0x1bc339806c80e7 0x6fc01a83fd00e6 0x151c45a406d8036)) (q (w 0x6fc01a83fd00de 0xd603683a90036 0x14dc1fe838d00d9 0x6d405b4035806a) (w 0xd62d3803480db 0x1e12037c37d0b2d 0x1ce0228301022a 0x10f4040829106f1))))) (q (q (q (q (w 0x842045c3fd006a 0x12140f085cb0b0e 0xf9c0c283a90082 0x11cc1fe84ad0952) (w 0x75a05bc035087a 0x172c3bf81598a4a 0xfdc0228a6f04de 0x22c1bc80b707e2)) (q (w 0x6c0df83fd0b4e 0xfaa045c035087a 0x22c09c80ed07f2 0x172a045c03508e6) (w 0x2de1fe8035087a 0x28c2d48073037d 0x4e400d85a7016e 0x8d40eb877e80e7))) (q (q (w 0x13e40b240ed808a 0x56e02280ed0f76 0x62627884f30bf9 0xea40f3818502ca) (w 0x114039808b02b6 0x6c0df83fd0b4e 0x12a412f803508ee 0x2dc292815b0752)) (q (w 0xff401a843d0b4e 0xde4039801b037e 0x16a41fe8035087a 0xe6c0c2825e80e7) (w 0x1cc20483a90312 0x22c05b852502ca 0x1143c281150272 0xd421e85a70b52)))) (q (q (q (w 0x56e00d81bf07fa 0x1ac00a80d3028d 0x253c02d802f024e 0x11dc20c849f0106) (w 0x62427981df02b6 0xea4292816509e2 0x45409c8409016e 0x169c022807306b6)) (q (w 0x6fc1fe8035087a 0x22c2d487850036 0x5405180b6802b 0x2dc14280a2802b) (w 0x8d45364015802a 0x2dc00880a280b7 0x1d1c3c280450272 0x6c0df85a700b6))) (q (q (w 0x4541bc4015802a 0x11402d8785002a 0x10f42d3801b037e 0x562d483fd006a) (w 0x1160a2836900d1 0x9b400a83fd05b9 0xfba034c015033a 0xe6c16280f707b2)) (q (w 0x1064096812f0da2 0x105c1d7804505b2 0x16a410b835b0036 0x10f400a819700d2) (w 0x258a034c3fd006a 0x106402282d90b1e 0x65c03483a9095e 0x10f400a821706b6))))))) (q (q (q (q (q (q (w 0x6e00d803507fa 0x10f400d84050101 0x20200ac015006a 0x543e3401b8886) (w 0x1160618080806b 0x1d6a034c4450101 0x2032035c7f7009a 0x1642039c53b086e)) (q (w 0x13a40aa408b8676 0x3ec211895e816f 0xfdc23981688187 0x3de0a4808081a7) (w 0x6fa08ac4e90319 0x8e44be412788f2 0x13ec0df412d8b66 0x52600a8042828f))) (q (q (w 0x10a0a9c1530c59 0xdf4016415586fa 0x56e1bb81be805b 0x44dc85890ced) (w 0xa1c040815b0086 0x29cc13b846514da 0xabc02141658512 0x56a0c4c41d030b)) (q (w 0x1ea0c2ca6d030a 0x61420e88ef0162 0xe2414380810066 0xa14536804f02b6) (w 0x8ec1a94033800e 0x1ee4b9824b11b2 0x616536818902b5 0x73c1a886270141)))) (q (q (q (w 0x2a7c12040a1839a 0x18940be80e103a2 0x218436f80a102ae 0x23c248814d0592) (w 0x8dc02781850926 0x1d8453680b9018e 0x1d1411b88271352 0x1c0b28277050a)) (q (w 0x6244d5408f8066 0x1a050ca6d02b6 0x55c31240c7830a 0x218436f881d0342) (w 0x13c12482c9079e 0x124c0b982371352 0x59405080c710b6 0x23c0198a6d000e))) (q (q (w 0xf448686ac8067 0xa14019403b8076 0xcc00a86c68067 0x2032003c0070b52) (w 0x11d40df403d8432 0x23e10f87a4809f 0xc0a050c1490f21 0x14dc39c40c7838a)) (q (w 0x1ce25d807281c3 0x6ba0a6c0071049 0xeec128415786fa 0x596201830882b7) (w 0xa8a0b9c2df08dd 0x12d4043417d86ba 0x61635d82fc810f 0x6fa0c4c3f307d5))))) (q (q (q (q (w 0x177c0df41918be2 0x1fe03f81be832f 0x6fa0cdc56b037d 0xadc0df419d8ae2) (w 0x70e1f481be835f 0x6fa0e2c47d037d 0xae40df41cd857e 0x79e15d81be83c3)) (q (w 0x6fa100c3d7037d 0x178c0df42118bce 0x6fe2f081be843f 0x11a119c5cd090d) (w 0x17341c940478b9a 0x8ee2e682c4846b 0x20211fc5cd0911 0x4ec040412f825e))) (q (q (w 0x90622c80808277 0x202121c4550101 0x115c040406580ca 0x63e0c7808084a3) (w 0x2020c9c1930101 0x18c04040cd819a 0x4fe09f808080c7 0x20209ec13d0101)) (q (w 0x60c040406180c2 0x97e21f80808307 0x202134c44f0101 0x50c0404195832a) (w 0x2060a280808287 0x1172033c13300cd 0x67410f41338266 0x9be0658592828b)))) (q (q (q (w 0x12ba13bc37d01f1 0x1eaa0cac19504be 0x334092428780d2 0x904143405580aa) (w 0x8d60b58234819b 0x9e43af428787da 0x4d618c81348513 0x15a2151c06101ed)) (q (w 0x202152c46501aa 0xfec03c408180c2 0x9d44c085da855f 0x99c31a42758b72) (w 0xae618c88a4856f 0x2374120c2410b95 0xaee00a85f70a8e 0x85408880970765))) (q (q (w 0x17e40d681b30146 0x5c007865706fa 0x542fb82bb0032 0x174c2fb806e842b) (w 0x85429d8a850577 0xe2210ac5f70b4e 0x1e3415d42bd801a 0x8562fb82150daa)) (q (w 0x85409585470575 0xb7210ac7190bee 0x96215dc26d031e 0x1eec2fb80c50182) (w 0x209c0d08024818b 0x1ef400f885110c2 0x9b402686ef0816 0xb6416e874d0536)))))) (q (q (q (q (q (w 0x1e5435f840d0b82 0x6cc10b42598f76 0x1bbc00f8069104e 0x1afc133826d0e9a) (w 0x10ca15fc0150f2a 0x23944b442c58326 0x61c04186ef0132 0x8c41d986b28133)) (q (w 0xb14215809900fa 0xd6c12c82d702be 0x31415f837d002a 0x169c10a87c10f76) (w 0x1a42e5407d8bee 0xb7413686f28133 0xecc24b809b02ea 0x17dc46d806f072e))) (q (q (w 0x26e10b841d002a 0x444062c1ad071d 0x1fa403783b3012e 0x542fb85a70136) (w 0x13bc0c382dc812f 0x17dc04b888904da 0xd6c2fb80990522 0x1dc204bc07d042a)) (q (w 0x76438e809b84f2 0x1f404b85250146 0x1ae203ec5a90b4e 0x25e533804d0af6) (w 0x8563aa82350e61 0xb6204bc0970029 0x5741f7816d02c2 0x15ec355811b0106)))) (q (q (q (w 0xd6404b8385090a 0x17dc1b282e905ce 0x151c037409780fa 0x3a11ac3a302c3) (w 0xc642fb835f02c2 0xe8c37b800e82c3 0x25c18c85f702c2 0x8d400c400f80fa)) (q (w 0x1f42fb83b5012f 0x58603e831901f2 0x135c0708a5d0031 0x25a00cc3190356) (w 0xc640b080190682 0x5a00cc07d0bee 0x17dc1a08017846a 0x64007807d0632))) (q (q (w 0xcfc29b8324812f 0x17dc04b84d714ba 0x5a04bc07d0632 0x6400780970cfa) (w 0x3e03e83190bee 0x5d400bc21d0dcd 0x22c41a54019892e 0xe5c00c40978686)) (q (w 0x2642e5806f083a 0x6600785f7002a 0x12541b685b50cc9 0x2740b786150bae) (w 0x119423f8083010a 0xc4005815d07de 0x103418e834706fe 0x101c2bd84850aba))))) (q (q (q (q (w 0x3e400c8581012e 0x17dc2d3800f06b6 0x16a400a807d0632 0x79443683b08017) (w 0x5042fb800b03d2 0x1f418c80f9090a 0x61c2fb82dc8017 0xc6407c84850016)) (q (w 0x2e005826d00fa 0x1d12007c27b0ed9 0x3e007804d04f6 0x661d6886d0105) (w 0x121426b88c10105 0xcd40ab80188063 0x57c18c80310b2a 0x1f42fb82dd05ae))) (q (q (w 0x1db200cc2670016 0x3c35e804d0242 0xc5418c8015058e 0x2e00c807d0016) (w 0x164a007c16b00a1 0x9da00cc547074e 0x20c00c8719067e 0x1fc10f81e703c2)) (q (w 0x9da00cc5f70016 0x6fc00c81c5062e 0x79c0f080830572 0x17dc005807f043e) (w 0xc60ce82108033 0x1461be81df03e5 0x1652037c147037d 0x1f61be81bf0936)))) (q (q (q (w 0x14341d484e90b29 0x79c0f08082812f 0x1274018818a81c3 0x51c03e403189d2) (w 0x55e093826481f3 0x20b40e983bf01b9 0x159c0da86930c76 0x1f2c45381a10446)) (q (w 0x55c3fb88f7061a 0x1f1c03e8041096a 0x149400a86db0f62 0x144428e8297028e) (w 0x71c00a83830382 0x37414b880481bb 0x1f206ec1c7002a 0xa5410c407d80fe))) (q (q (w 0x3760e3843b01ba 0x27120abc127037d 0x20143f784f905e2 0xa5412f415d8f8e) (w 0x6cc0b0c36102bf 0x149420e89c509a2 0xbc4149816082d7 0x149406e815d02d6)) (q (w 0x4aa0b0c015083a 0x5741c1851d02be 0x58400a841d0a4a 0x10540df416b81ba) (w 0x51c1c1816b0256 0xa34078412b82c2 0x1eec09580cb02d7 0x149406e815d02c2)))))))) (q (q (q (q (q (q (q (w 0x1f2095c015083a 0x1f60a3812b0c42 0x3e41ca846500dd 0x1f040a381570fe6) (w 0x1be03e80dd0fd2 0x1bc28e815f1509 0x5406e815d00fa 0x1be1c18525083a)) (q (w 0x1f6037816b0701 0x376039829104bd 0xe0c0af85ab0da9 0xe0406e807d0a6a) (w 0xea42ca406f80de 0x1f603781470a1a 0xc60c581e10061 0x100c36a817701e1))) (q (q (w 0x544d188330722 0x1bc1d481470706 0x37603e851d0afa 0x3c43fb81070dfd) (w 0xa543f740f9883a 0x53c01880d301f2 0x97c21d80150752 0x1bc06e841502ca)) (q (w 0xc60a3807d033a 0x594018828f07a9 0x37420a843b04be 0x51c037807d033a) (w 0x540684031802a 0x149420e853104be 0x544018406f8062 0x3761be834080fb)))) (q (q (q (w 0x57407cc291038d 0x1cc10c8525083a 0x4ae00a806f00fa 0x1f44d1851d012d) (w 0x4ac00a838300de 0x16c14581c68257 0x1cc10c812b0f22 0x54018806f00fa)) (q (w 0x239c0ab87f68063 0x51c09a87c705e2 0x3e43f78031083a 0x1b41e4406f802a) (w 0xf341e983bb077a 0x1f1c0ae84f905e2 0x16c3c884e9026a 0x1b6c018841d00de))) (q (q (w 0x3e43f784bb0f62 0x58c3e3406d802a 0x16c3c880450042 0x1fbc036807f076a) (w 0x1b6c018841d01f2 0x8600a84bb0f62 0x164c20a8233032d 0x1862022c03102d2)) (q (w 0xb2c514806d85de 0x95402580d50126 0xbcc18e80410c3a 0x1be1ed8237096a) (w 0x39c039c30701ed 0x1b2049c1c707e2 0x5e41ce8a2904b6 0x1bc306804b0126))))) (q (q (q (q (w 0x8dc25a831d07b6 0x2032025c0bb0162 0x8e43bb406d822a 0x138c026830e80df) (w 0x3bc0ee875b096a 0x2ee0e587c70762 0xa6c15a88610eb5 0x72c05d818305aa)) (q (w 0x1f1c11f850d03e6 0x3440c740bb835a 0x1343fb83fb024a 0x2c4136805d04ba) (w 0x3e6006875b104e 0x1343f783f50fed 0x35408f806d0bf2 0x9b436d829b04aa))) (q (q (w 0x1d6c41380b1046e 0x254407c87c7001a 0x87a036c0d1031e 0x87a08fc07f0322) (w 0xc3c0c0412580fe 0x47e070811e8257 0x19a048c6bb0121 0xbe0d18113005e)) (q (w 0x1e4429b80010aed 0x4d600383b5128e 0x20a0a7c19f05b9 0x64c3db41518326) (w 0x36c12b415d85ba 0x23e047827482bf 0x196121806501ed 0x16bc21084670121)))) (q (q (q (w 0x12bc03e859282c3 0x11602284b280fb 0x1dc20b2c0151005 0x26604c816984f6) (w 0x26454281690481 0xb6446283648133 0x4ec03080630106 0x444101813d027e)) (q (w 0x31409dc2070226 0xd9c1ae82170266 0x543f48a570132 0xaea062c09b1006) (w 0xd9c1ae85cb0266 0x16a40b280c50132 0x200a04cc09b133e 0xca04cc0990bee))) (q (q (w 0x1e2c0b2809b8b52 0x38204cc3e10132 0x62a02bc29b00ae 0x17040d782671286) (w 0x64415c811e818b 0x292c33684c88267 0x1bfa09fc2f109f2 0x66c0ab41398272)) (q (w 0x91c2e185a482af 0x5a603f857682cb 0x72c10888eb0f11 0x23e40af80db0536) (w 0x10bc050415f846e 0xea403f89fc82d7 0x5ae003816a82ef 0x5da0bfc07f02fd)))))) (q (q (q (q (q (w 0x73c3114147828e 0x61e07382d882ef 0x184040816701ed 0x59c0e385ac82cf) (w 0x5ac070819f0526 0x65e14183228317 0x10220c5c0990316 0x2bc02284af038e)) (q (w 0x1840cf8043075e 0xc40dd4045831a 0x10c1d78157095e 0x7841008061008a) (w 0x5ac070819f03ce 0xa043cb40458316 0x12bc0ca819b04d2 0x11402183af00fa))) (q (q (w 0x5ac070819f0402 0x65c04c40458316 0xa540c34045808a 0x116022816b0402) (w 0x55c16d81951345 0x2743fb81ef024e 0x18402183af11f2 0x8dc13686ff0402)) (q (w 0xb34070829b008a 0x9e43bb407d82d6 0x274139807c813b 0x8040c3407d808a) (w 0x1d6c03e812784e6 0x382022c16b008a 0x1140b58201029e 0x114093816a808b)))) (q (q (q (w 0x5240b58201018a 0x1f606685ca808b 0x87c0df81cd0905 0x5b416040c58336) (w 0x1e1a093c21f037e 0x52c526414f81c6 0x694138825282af 0x12d411b81b1039e)) (q (w 0xbdc0db884a82d7 0x3340cd812682db 0x49e05189890b96 0x934093827b0ebd) (w 0x1a406241278086 0x1a605185cb019a 0xf6c0348aab053d 0x262409387470246))) (q (q (w 0x2d402940698086 0x233c0b689730112 0x10740a680cd0472 0x16a42e5875f14de) (w 0x9cc374877b0d6a 0x2624051816900d2 0x29f402280990086 0x2714213813e80a7)) (q (w 0x14a034c2f102b6 0x14e0228a7d0136 0x14a04dc14f0efd 0x14e0298289050a) (w 0x166453852500b1 0xd1a05ac899034d 0x692062c34d055e 0x33c06f4127839e))))) (q (q (q (q (w 0x64414882ba81bf 0x51209fc0530086 0x1b9a0a6c8ed03c2 0x1640ec414f84f2) (w 0x14c47681b3029e 0x4fe112813f0132 0xb5c16e819301c1 0x62e00c8042829f)) (q (w 0x1d4a09fc13f00a6 0x64c08f4195801a 0x4fe09f8224823f 0x4ce03f81330f8d) (w 0x7b20a8c18302a1 0x4ee0a7813b0336 0x18409e80e105b1 0x85c0a6813b0376))) (q (q (w 0x4fc47680430146 0x1ea4070413b80a6 0x514041413d8536 0x4f416c81830326) (w 0x1ec446781b7027b 0x1d6c11b87ef0dfe 0x4cc0ac8168828b 0x53c1338043028a)) (q (w 0x9820a2c6ff0fde 0x5120a6c2390e1a 0x64440641458576 0x26409d814502b3) (w 0x10a09dc27300a6 0x4c52841458fa2 0x254402b875a8027 0x33c0c7800d04da)))) (q (q (q (w 0x15e029813b0b52 0x8dc3d880bf0279 0x1bfc0a782670eb6 0x59c0df413d901a) (w 0x86408f83b30882 0x5fc0b4831d06f6 0x3da099c13300fe 0x3de05880fd13e6)) (q (w 0x26409e81331019 0x4ec2d48057008a 0xcb202bc053027e 0x1984199831301fe) (w 0x35c0bd85550d0e 0x1c207ec1b101b6 0x243436f81050442 0x2fc413811d01fa))) (q (q (w 0x5640294071846e 0x34409d85a900ae 0x10a02bc13b0b52 0x14a068c14f0322) (w 0x9f437340fd84da 0x34402b80fd01ff 0x3f602b829500a6 0x1c208ec2670075)) (q (w 0x5fc27c839701ee 0x2fc057861d0eca 0x225404280610dbe 0x6bc07087610e8a) (w 0x1c60c882d90536 0x1e43b2815f0ed9 0x1e5c08f89fd038a 0xb3410882c70d7a))))))) (q (q (w 0x6442c980ab04de 0x64c0c18083033a 0x119424a839704ce 0xb34041819d0422) (w 0x1c40b781830326 0x10c0c8811d04fa 0x3f404c813f00a6 0x14c068804500ae)) (w 0x22c057052a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17249050865),(3,65),(4,2211045117289995720518656432685062),(5,1139543209828933734),(6,12953510041),(7,120960977199255),(8,454910295299956761),(9,9445602261628281610265),(10,16980516960),(11,1139516818798403608),(12,139104395731046),(13,121510733455388),(14,4686022487205159837716),(15,314466089565856004926410530822),(16,72845934651164423063601197),(18,172883881101899266605574381552244751540230),(19,70125815077935552977215532),(21,1825629815405912092242252031639556),(22,8892159389981005889580),(23,8707782030583044341789),(24,132507057758304),(25,14227873857),(26,1085477469681352776),(27,1085468677548081254),(28,1677885447),(29,1490951),(30,1135037412856004652),(31,57181517660167),(32,13423403111),(33,240),(34,1867902),(35,1076488965479981159),(37,11044128833495823385714551131795180901698107757288590776159529215549652998),(38,69825498636343),(39,122610244370528),(40,1085468677548310630),(42,65289410679057909309022236),(44,77380586971763856875225113),(45,125358553686081),(47,11074297900),(48,79724055724060),(49,77524495597596),(50,7859236301294742634524),(51,918813498284212253),(52,32644834507279213687021574),(53,9298122883533953269857),(54,76169447768054660191789092),(55,16912449587),(57,564567156804165026483667107868),(58,8449509606851800621158),(59,6378283302549977160650065590097951841106433479172587509563396),(60,14362927207),(61,17614380564842122612760806738561761286),(62,77380587570815732019626012),(63,132507191197798),(64,8117288053044708474908),(65,11678236816),(67,486445941273698309),(68,454916894383251476),(69,72846562344937562421371017),(70,168796006615221842187011064880922290601988),(71,95042822369422605874849095378625755881316057891258372),(72,21103969149529793234168190492096348166),(73,564565645536151493110689169436),(74,4612122914324782350361),(75,1085498365570457696),(76,1867876),(77,72844864870612536096522304),(78,16912449581),(80,105561438552128),(81,139104396091436),(83,382836206641291283),(84,7969822190145161552008),(85,132507057627180),(90,8560149538897344397415),(91,72845898158551074480111712),(93,29780961849411855357455889395331340810342891823132),(95,55528692850693),(97,106113140760661),(98,70125372288514442816192615),(99,129757741654149),(100,119989208389033215431745559),(101,132507057872940),(102,9335106465118758109212),(103,117108257234972),(105,77379333097628834548940896),(108,572010482681241625),(110,132506923090022),(111,7859218300091178885148),(113,8892299027961693282406),(114,2576106207840035049013672077885446),(115,106113677393948),(116,118210990202982),(117,65289927187899670227787924),(118,564564738362135371138772672537),(119,8892235968220457369758),(120,121504424173632),(121,1031434828539699244),(124,76169743096118118492110884),(127,10201571352),(130,436889297707253777),(131,50583374045209),(132,88859885128367218314625058),(133,7895891080516546781208),(134,6612793470969416142468034628861986),(135,824250548412547173),(136,129753379078188),(137,129753781927980),(138,132504104411232),(139,77380587570742607315804180),(140,65965413987461547400737329299561955332),(141,968384431071985766),(144,1044904939383906359),(145,864775246866546742),(146,1153054008509710438),(147,31133455664640618435739683),(149,12027772588649265938504),(150,8389156923),(151,120406926319644),(152,130307497500716),(154,132506923303014),(155,1139466234753294361),(156,83571205996568),(160,127556637737062),(161,990879889287708700),(162,110513872101478),(163,1085478019571433568),(164,2072672),(165,20771378191898562021905826197119483908),(166,307029079380210898763318870020),(168,106114550341660),(169,3320801258230648078359),(170,1908838),(171,20771378191898562021905832244701872132),(173,53332421550148),(174,1153027619828457500),(176,2576175536713696786917350842056710),(177,1085497266058829920),(178,563003835732869157),(181,463926290916237347),(182,56631627522053),(184,819724957680066618),(185,32039855012065095822385156),(187,17614360255191490535188174702609743876),(189,14647169694374115295238),(190,9445818463006691532844),(192,60480052568134),(194,118479416344720868509450246),(195,1153027620230397980),(196,999917329072070806),(197,16980123750),(198,140750441619552),(199,106113677860892),(200,141303418986622),(202,954869234142969910),(207,106113677795424),(212,549493036313665555),(220,5704810515),(225,131403384602726),(227,121510329843740),(228,130307900350508),(234,1324114368627269666),(235,486444290798067737),(236,16979230765),(238,11745419366),(239,12282290278),(241,15369281580),(248,9298240007368015970349),(251,7416419870133569396838),(253,1328587180855132166),(255,96218744381484),(258,1031434826727620652),(260,123315045836205289259089986),(262,828762947689971756),(265,93469495361580),(266,65894390228326215200850017),(267,1139543211641413676),(268,1085497816954929196),(269,3579051173862111911956),(274,2064429),(275,100067035111527),(276,549493036112371767),(278,1324092928687398946),(285,860287596064129151),(286,8892159406471599300628),(287,1157563658806485089),(289,121510330736668),(290,549493036313698323),(295,1085473625820364896),(296,139103053717532),(313,1867805),(319,16911802397),(323,67405658196827444154982497),(334,55531041865733),(335,16980115540),(336,2515281261344770776888861727752220),(337,8117288049746173591580),(338,968384427649130519),(340,68726658211932),(341,1153054011127627820),(344,17614096549201299575182042068188250142),(345,132506520682540),(347,106115624263782),(349,140750441619484),(350,139101174423576),(353,14228324419),(357,69825498669118),(359,116561655931021),(361,1085493417700278316),(368,4685864840329091760153),(370,30529029805961730265759748),(374,8892375604548789895212),(377,468429893161000965),(380,11953868503918762827780),(381,69825297080375),(386,954875284611965060),(397,15638012006),(400,2693544428269966901268),(403,490949539156009030),(405,2656538328690782707716),(411,7449534511),(412,497712046936370435849636716608),(415,128657491853511),(425,1783483732595408962),(426,1824016129241743426),(427,1062975419294990380),(433,120407396073604),(440,970583377773463007312172228614),(446,16175145062),(448,132507057823788),(451,77380144776888824685133920),(452,139100503080984),(455,9445872506193091788820),(456,119311307448416),(460,35187996164103),(463,105563317854232),(466,132505178579040),(468,132505178546272),(475,869282697402032172),(481,262470492332660276116620591122),(483,106113610522709),(484,3837377677628765667349),(495,72845861274076723856023648),(497,1076490069085552684),(504,119311441764448),(507,119311441666144),(513,119310501748832),(517,977397680794959969),(521,72846488553457667418144864),(527,8892199938868245635092),(535,1572989),(539,1085497817693896828),(547,121510330736736),(553,1053963823134769180),(565,130307496837164),(568,1044961019980619909),(569,122610245099616),(571,122610244640864),(596,9445732885817342951520),(598,9445732885817342558304),(599,9445732885816805687392),(601,9445723876418527690848),(617,1769972933713297474),(621,554003234286264358),(627,1031442525658071142),(628,141303418986592),(629,127556637876326),(631,16174669926),(634,4686026994657910317094),(639,1071984269093052518),(647,1031415585207107686),(664,69827377856604),(682,14499438098204019703812),(700,130857252995174),(711,132504104656992),(720,37480722275692617059024940),(734,106115086336028),(736,140750441865376),(743,1806001730732261442),(744,574473094970082794893888233608),(764,3726679198787327787014),(767,207996898847158477818741964804),(768,1751958535203815490),(772,14794586003383372529668),(773,262470491963644309505084358662),(780,544517586435401577992574348369483201396754),(785,262470491963644302907209203716),(791,132506923229286),(794,104465954168934),(796,21103563402291030823589724152878120964),(797,3252519),(799,3350823),(815,3285317),(817,3252551),(819,12064467880474358890500),(821,5192893615759578259755803716927584),(828,105014837387408),(831,307041169708493863709141647388),(834,563017030879158357),(838,3984965149814424313933),(839,1085468125779001446),(862,100059853537308),(866,729666712316706840),(872,106115691372688),(873,70125667436400930001584260),(874,1053962173800874068),(879,4161200150),(886,1416263395516071695166875080784786096824303620),(902,1787965339372404740),(920,999917329072070758),(926,1053962173263757483),(932,100063745957947),(936,58337459770249212190228567),(958,572004985391734809),(960,1153054011731837129),(971,128657491853370),(997,495452590436966473),(1000,1085478024068391014),(1043,3691282452),(1045,1825580282690812405835944039596036),(1046,14647012050793696116740),(1049,633898146455031147736273125577),(1051,122604070322286),(1052,572010485164728352),(1059,89070240825402),(1061,56631627382820),(1068,47834460618772),(1077,8412580045369423429668),(1084,69822948237334),(1102,572024230066839646),(1107,59380540940324),(1114,1153054011597390025),(1124,15704875175),(1125,3837377677628094578708),(1127,46732599918617),(1129,101167352037439),(1131,454914145604149268),(1134,454916894383218717),(1136,3579096243393221804052),(1138,127555697967141),(1139,50583374045252),(1145,69826370822199),(1148,391847256133091353),(1149,972895725535322167),(1163,105014568083506),(1164,69825565704251),(1165,69827377741886),(1179,572010484828979259),(1182,995415928669397190),(1183,140754468831325),(1187,12885925952),(1190,69825498406943),(1192,106115624075417),(1195,106115624263840),(1198,534845713462633787396524007474),(1207,69827176415279),(1209,53332421550100),(1218,38387305919409498479984711),(1233,1135035763589218428),(1242,4686022466316049661978),(1251,572024230268117079),(1258,138546988941435),(1262,572010485164728400),(1270,7969961822626277163157),(1276,1044945626817921169),(1295,69827377872990),(1310,463926292661215268),(1319,69822948237350),(1320,47832917008409),(1324,30239120105491),(1335,14228652116),(1338,14228103252),(1339,16913186902),(1342,2064576),(1348,1053962173263577112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451640 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14e00d84190285 0x13d202bc2ad0655 0x169424880e502ee 0x209c05c83c90796) (w 0x13cc0b684b5046e 0x2772038c099008a 0xe5c0388123127e 0x1dfc286805d018a)) (q (w 0x14a44358a3d05d6 0x6cc45385250a5e 0x1dec35a809901f6 0xa7c02280150002) (w 0x188a038c0070f22 0xf2c10780e5024e 0x14bc11b88270172 0x12d401f88a70a52))) (q (q (w 0x13cc42582df02da 0x21604c81b3008a 0x6cc04281d900d9 0x26407d8045000e) (w 0x2be27482ba80db 0x1c400686bd00da 0x762036c043000e 0x1e1c071877f0bf2)) (q (w 0x2640d98045009a 0xa6c49b40718d6a 0x48c135875f0c6a 0x1c3c880710e8e) (w 0x3e43e34071808a 0x1b6c02280990bf2 0xfd427780ea8173 0x1fdc05c87ef019e)))) (q (q (q (w 0x2c35e804d04da 0x6cc038818f001a 0x10c02280070132 0x2bc3c8406d80da) (w 0x10c003806d002a 0x402c829e80db 0x2640038791073e 0x233c0424071808a)) (q (w 0x21611b80990366 0x1554304882d0095 0x1fbc05981270bfe 0x2140ec86ff0fee) (w 0x8c16f803b041e 0x229c413884b0a5e 0x6cc1268237009a 0x26427984b5000e))) (q (q (w 0x1641c44023808a 0x30403d404b8bee 0xfc161804b0dfe 0xf14453852f0a52) (w 0x12e27984b50366 0x1af402581d90139 0x1c0d980710046 0x8e04c806d0086)) (q (w 0x10c01180150139 0x1e4409b839e8047 0x12e02280070132 0x12c038c00b0139) (w 0x3b2025c0450086 0x149453784eb0672 0xdf406685cb0b52 0x4d41cf87470002))))) (q (q (q (q (w 0x1c402280070f22 0x1b402180450096 0x4404c404b8046 0x2c404987f68023) (w 0x93c14d882711f2 0x6cc00887ef016e 0x1c3c8806f01ce 0x4604c8021002a)) (q (w 0x1e44008858f0eb5 0x8c02580150272 0x46003804300da 0x8610a80530e61) (w 0x4aa008c2930021 0x155431186610abe 0x4140fd40238352 0x12e52c80d703aa))) (q (q (w 0x42029c0a50201 0x4a405340118522 0x1b62e786230c62 0x1be17d82a510f1) (w 0x1c605e81750435 0xaa03dc5b90451 0x71c1c3408581ae 0x37a053c4e901ce)) (q (w 0xba057c26d031e 0xb5c16e81990cf2 0x85c2fb817d0576 0x72c2e881f4805f) (w 0x15740c084e10616 0x17428683fb0f02 0x1dfc3c380a30002 0x11402d80110f22)))) (q (q (q (w 0x2f604c84f3096a 0x239416b80010171 0x1d9402e850d016a 0x23a05cc26d049a) (w 0x91443c894d039e 0x293c47982a70e92 0x2f405c85b904f6 0xec0268011096a)) (q (w 0x264022829d049a 0x46c3e3408f846e 0x9b400c802d0fee 0x16c008808f0136) (w 0xf8a016c045009a 0x23e2e580cd035a 0x400f80590f02 0x1e443bf839f0146))) (q (q (w 0x11401d80110132 0x5c37f4059849a 0x940114017808a 0x233c04489730362) (w 0x16400b80c1003e 0x93401d804d096a 0x8dc04c8045053a 0x400f807c8047)) (q (w 0x1e441cf81350146 0x934022803b0022 0x12dc0d4817a80b3 0xa6403680250c9a) (w 0x2244b9806f0362 0x30400f80d9104e 0x6400b87f70f8e 0xb4161802300b2)))))) (q (q (q (q (q (w 0xec026801100b6 0x264022829d049a 0x92446b401f846e 0x1e4400085cb083a) (w 0x264126803b0bf2 0x1ddc2dc89b48047 0xa6c0fe86df02a6 0xaec16a81130002)) (q (w 0x44011826d031e 0xbc40ad88dd009a 0x11401d85f9035a 0xb607d8099049a) (w 0x16604c84f900d1 0x9414c882b1369 0x7f4326801701b2 0xb41618113105a))) (q (q (w 0x6c402c85250046 0x17e40ad81b9035a 0xa7400f82f111ba 0x26412682370076) (w 0x44022805b0086 0x72c26d85d6803f 0x1a3c0fc855d09e6 0x143413584690f02)) (q (w 0x48c051800100ba 0x443c8877f0e8e 0x2d2011c0450132 0x2c16b805d0a1a) (w 0x343ad874d0bee 0x8e022802304da 0x1c43c0808f071d 0xe7c05180010182)))) (q (q (q (w 0x10c02287910efe 0x16e415040258022 0xb600880450b6a 0x6c405d83bd0ccd) (w 0xb40a6824b0b4a 0x57425a84f30002 0xb0c044897302da 0x1af4133841f0072)) (q (w 0x9400b80c100e2 0x16c02180990046 0x5e00f8011008a 0x48c000893f11cd) (w 0x3435e40238f22 0xe6402c85250046 0x2374178804301f6 0x30408b40238132))) (q (q (w 0x1e441cf80a30002 0x9600880450132 0x242af883707cd 0x22401687f70082) (w 0x30442c823d1196 0x436d86ff00b2 0x9435e826702ba 0x6e4011840b0586)) (q (w 0x13e417888dd02b6 0x4400f8017063a 0x10c022809900b6 0x9b4051802e8003) (w 0x5bc2e087528013 0x1dac24b88f3002f 0x1e0445a855d072e 0x85c20e80a3008a))))) (q (q (q (q (w 0x7e53785f70022 0x8e49e828707cd 0x1f9402680171071 0x7c020840b0046) (w 0x17dc005841d0012 0x43f78a6f042e 0x602180450022 0x30c0004009885e)) (q (w 0x25407f40098012 0x16c00480110017 0x2004c001008a 0x95200bc00914ea) (w 0x261406481810baa 0x14ac0b0809106a6 0x12d42d285310552 0x8dc02285af0132))) (q (q (w 0x35c4708a1e803f 0x6c40b985ff0abe 0x1714453814b0992 0x13cc00f8421085a) (w 0x26411b80bf096a 0x7ac109401f808a 0x9c009834b00ce 0x8bc11587f700f2)) (q (w 0x12a4023819f08e6 0x2ac06580b70966 0x58c04b80310432 0xea405383910a1a) (w 0x1d6c00884e9008a 0x24a009c0150b1e 0xfc4020827313da 0x23e42ea83e4804b)))) (q (q (q (w 0x1fdc06d830d0f96 0x1f1c11b84b5004a 0x5437f875b008a 0xf7c4d140258132) (w 0xe943354027802a 0x104a016c4e9088e 0xb41ef80270432 0x9e1be801107e2)) (q (w 0x9c3fb877d0eed 0x163c3ad8013004a 0x45400a80450dfe 0x4e02180070142) (w 0x119425683f10ed9 0x9f414d891b14a2 0xa540e3818701ce 0x1af2012c04509d2))) (q (q (w 0xb1c012858f052a 0x454009804301fe 0x4e009842f0086 0x1b42012c0350f89) (w 0x543f6402780c2 0xeec1de808c805b 0x232c1e881b1036e 0x58c3e384f905e2)) (q (w 0x1ec436d852506ea 0x11dc11d402f802a 0x58c25782310432 0x75c01283a9012e) (w 0x11404c841d005e 0x30407385c105b2 0x9cc274818d0272 0x34c419402f8022))))))) (q (q (q (q (q (q (w 0xfdc1d4850d0966 0x41c46b87f7004a 0x4e401780c1002a 0x26402184e9031a) (w 0xeda00ac27301ce 0x5413980e70022 0x4c02d80a1002b 0x544a34025808a)) (q (w 0x114012801300b6 0x96009802d002b 0x94016ca750fdd 0x24009c0150026) (w 0x6c5444009878a 0x5c00940158486 0x9b40ee80ea804b 0x8c19f804301ba))) (q (q (w 0xfd401080730036 0x33c0328013008a 0x9453b8011031e 0x1af40228013009a) (w 0x3fc37f4021858e 0x1fb2010c0210047 0x16a401080190012 0x65437940198042)) (q (w 0x8600c824d0012 0x1b1413180ad0101 0x17c00a86d105a2 0x14431782b70052) (w 0x77c0ae823f006e 0x114010800d04ce 0xaf400c80110026 0x2941e140158032)))) (q (q (q (w 0x254414d82550596 0x107429882a90a56 0x114026818f0012 0x29da00cc0990026) (w 0x64057807307ea 0x12d402682370b4a 0x264009818f019e 0x257200cc0450b5e)) (q (w 0x9b44a883f50536 0x13400c82370fee 0x4c0c780cf0b7a 0x8c00a8025008a) (w 0x4c2d48016802b 0x8c0068015802a 0x132200ac015057a 0x2404c82e50bfe))) (q (q (w 0x40c0bc8056802f 0x6606b81010dbe 0x5e0098045002e 0x5a010c6090c31) (w 0xdc436f40178362 0x2cc06b84d30202 0xaa4295807702c2 0x9f42d780110a62)) (q (w 0x1140098237017e 0x5c0ab40238132 0x108421685c50296 0x4c05f80d90046) (w 0x5e11b80450132 0x35c02582ad0dbd 0x8e0098045000a 0x14c4154852b00ed))))) (q (q (q (q (w 0x4c13e85af0022 0x82012c099008a 0x55c17281b102f6 0x94210842d0b8a) (w 0x13400480170046 0x4c11b80bf01b2 0x209a00bc099008a 0x14c401284c30166)) (q (w 0x2640228237017e 0x186432f82f88043 0x2cc1728119099e 0x2fc0268009104e) (w 0x2640228013046e 0x169400c802a8047 0x8c0d88249097a 0x36402685af0012))) (q (q (w 0x1140098237017e 0x10b42e2809909f2 0x4c00b80210842 0x4140e8860a802f) (w 0x14ac06b8a590782 0x36429882a9004a 0x1694004801f017e 0x16bc04c8013096a)) (q (w 0x182a00cc237008a 0x4140e8848b113a 0xac06b8a590202 0x1714453814b0362) (w 0x169400c8421085a 0x5c25a84f3003e 0x13406c8237017e 0x4c2d780990012)))) (q (q (q (w 0xb1c01d86bd008a 0x144c1a94017802a 0xc2c2658119064e 0xfbc27c84b90342) (w 0x35c23287c70c72 0x1bc165833701aa 0x23cc527887905f6 0x243bb85b9054e)) (q (w 0x2fc02687f70db6 0x1d6c0228013046e 0x6600a8099002e 0x1ec0b582cb0109) (w 0x4c02282a710f2 0x1ddc04c84b50012 0x2fc02686db0032 0x1d6c0228013046e))) (q (q (w 0x5e00a8099002e 0x124c14d816f12ad 0x4c02284670596 0xb4405882a28033) (w 0x8fc15b841f0da2 0x4c008826702ba 0x14c015401f808a 0x11400484690916)) (q (w 0x6c3cb40218026 0x10c00f862f0486 0x6e00a801704fa 0x246c4b7855f0561) (w 0x59400e80210bae 0x229c043814b0362 0x16bc210842d0b8a 0x12d4279803f04fa)))))) (q (q (q (q (q (w 0x7604c80450026 0x12d400182f30219 0x18c10688468007 0x6b408181110092) (w 0x2cc2d2824b014a 0xc012870d013e 0x8241a9863f0cc6 0x9f413380190ea2)) (q (w 0x4425a84f3007e 0x171c29585250552 0x16bc163824d003a 0x2640228013002a) (w 0x2453a80170036 0x6e1ba868c8007 0x271c11680050231 0x157c31d84e10bb2))) (q (q (w 0x6c21c867f0d02 0x12d427989190822 0x1b6c126841d003e 0x1ddc11c80bf0b72) (w 0x5c00480450026 0x6e00a80990006 0x132408480a50641 0x12d427980bb1232)) (q (w 0x14059823d0496 0x198c0c285330dda 0xd4c269868b0c7a 0x1b6c126860106aa) (w 0x99c0ae823f0b72 0x2643bb8239017e 0xc004801b0032 0x5c0228013002a)))) (q (q (q (w 0x1f443e340058022 0x114a00ec4f309f2 0x243f7801f0c5e 0x114133815d047e) (w 0x9c088401f8026 0x212c0b781ad12ae 0x14942d08373092e 0x8600880130132)) (q (w 0x11940c480f501dd 0xdac17784910f8e 0x8445384c9035a 0x1d443fb8019000a) (w 0x16e400487ef0036 0x57411f801d0eee 0x12d4009804504ce 0x5400b8003003e))) (q (q (w 0x43c46940058132 0x7c002855f0bb2 0x1ddc11f85b9003a 0x5c04c826702ba) (w 0x11400980150006 0x10c12882168007 0x4c0088001000b 0x1d82000c0030b7e)) (q (w 0x43d88001025a 0x43cd8011000a 0x16a453e80018012 0x9cc004800114de) (w 0x1dda001c5ab0003 0x142c00040058242 0x4617f80008013 0x2009c5a70001))))) (q (q (q (q (w 0xe0400040158a12 0x6626a8000802f 0x200dc1310001 0x6f4000401d8a0e) (w 0x860e48000803f 0x2011c5350001 0xbb40004025840a 0xa62878000804f)) (q (w 0x2015c4370001 0xacc000402f88d6 0xde1558000806b 0x201cc0c70001) (w 0x139c000403b85a6 0x1062bc8000807f 0x2022c0750001 0xd5c000404988e2))) (q (q (w 0x13607980008097 0x10a000c1e30001 0x42c3724015802a 0x14e0ee804080a3) (w 0x44c16788c9007d 0xc000804b0222 0xb3c088405786ce 0xfaa013c02700b3)) (q (w 0x92007c47f001e 0xb3c46481410662 0x402581110226 0x16e1b3800302aa) (w 0x11942eb8a1f13a9 0xa4c035405f8836 0xd8c097805e80c7 0x13fc01c80e90aba)))) (q (q (q (w 0x23ec3bb403982aa 0xe420582930eb6 0xc02d806304fe 0xe400b80428073) (w 0x16002875a80b7 0x16c0f8837d0526 0xe61b3835b0072 0x1fda02dc0f114e9)) (q (w 0x14402d87ef020e 0x107400182c700ae 0x55400240518072 0xba002c0510526) (w 0x142928531013a 0xc12002c039083a 0x554136804b0092 0x141ad804d0006))) (q (q (w 0x1a143f64005844a 0x1494001802f0b5e 0x161128005002e 0xc00080590095) (w 0x44290873c805f 0x8bc000804b0226 0x1418d84ff007e 0x10a436a402f805e)) (q (w 0x6c010803d0a62 0x14001802f0a4a 0x9f40b88a76800b 0x29f4112800500d6) (w 0xec02140058026 0xa540a883b68043 0x10448b8124805f 0x8dc021807f0322)))))))) (q (q (q (q (q (w 0xfe0e180528073 0xba01cc0050071 0xe43a9875b0526 0x160018005007e) (w 0x12008c0110031 0x251c3c840058316 0x4c00280030066 0x4e41708776800b)) (q (w 0x19ac1fb82930fee 0xea40b180370062 0x8dc0aa804309d2 0x1b4c00f81f6805f) (w 0x100c02e80a900aa 0x7e073815504da 0xbc3a983c70eb5 0xc00280e7003e))) (q (q (w 0x51c021401f94fa 0x8200fc005003e 0x9e401d402f8526 0x7c01787770086) (w 0xea400b8596803f 0xce021802f89d2 0xba01bc295003d 0x840aa80430522)) (q (w 0xdc14880070f22 0x9a003c01f000a 0x524003401f802e 0x29f40a28005800a) (w 0x11401481f2800f 0x1c0ef815504ce 0x16009800514fa 0x4004801b0021)))) (q (q (q (w 0x46001802c800f 0x22a005c2c70015 0x89c10580250456 0x2401a80170226) (w 0xd9c02180050002 0x20c19e800e8037 0x1843fb841d004a 0x21641e9822703fe)) (q (w 0x5c17581130222 0x10c0028001006a 0x10a007c0c10036 0x89c012833b0b22) (w 0x268c08980190a42 0x2c37f800f007a 0x140048001000e 0x255a003c2250022))) (q (q (w 0x27e40ed86d102a2 0x24000826703e6 0x2741498007800e 0x2d44a84007800e) (w 0x1400e826d00ba 0x1c0068043031e 0x260048032800f 0x22005c01702c5)) (q (w 0x93a004c0070526 0x12bc02780470462 0x25c018802b0046 0x141d484e902c6) (w 0x1c00480e7101a 0x1fba003c295000b 0x1bfc002800300e2 0xa440264009800e))))) (q (q (w 0x2a004c009000a 0x203400280090522 0x7a002c013000e 0x140008043002a) (w 0xc3f782930003 0xf1400040038026 0x600982250006 0x801314f9)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h88 h93 h94 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2451640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1047 u5 5),Z2264,Z3318⟩,⟨(R u71 Z328 71),(R u30 Z1509 30),Z2427,Z3745⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1753,Z2679,Z3959⟩,⟨Z785,(R u101 Z1938 101),Z2888,Z4068⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1146 7),Z2332,Z3388⟩,⟨(R u1 Z389 1),Z1560,Z2472,Z3895⟩,⟨Z596,Z1822,(R u101 Z2742 101),Z3978⟩,⟨(R u1 Z814 1),Z2048,(R u57 Z2927 57),Z4088⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1250 57),Z2361,Z3519⟩,⟨(R u26 Z456 26),(R Z1600 u93 93),Z2551,Z3916⟩,⟨(R Z699 u94 94),Z1862,Z2790,Z4015⟩,⟨(R u84 Z902 84),(R u57 Z2083 57),(R u30 Z3167 30),Z4108⟩⟩,⟨⟨Z287,(R (R Z1390 u89 89) u123 123),Z2380,Z3644⟩,⟨Z515,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u59 59) u179 179),Z3939⟩,⟨(R u71 Z740 71),(R u101 Z1896 101),Z2821,(R Z4051 u93 93)⟩,⟨Z961,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1074 u69 69) u93 93),(R Z2273 u124 124),Z3323⟩,⟨(R u7 Z340 7),(R u30 (R u26 Z1513 26) 30),Z2435,Z3756⟩,⟨Z573,Z1763,(R u84 Z2686 84),Z3965⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),Z2899,Z4072⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1169 71),Z2341,Z3427⟩,⟨(R u65 Z415 65),Z1568,Z2482,Z3901⟩,⟨(R Z623 u5 5),(R (R Z1840 u44 44) u164 164),Z2760,Z4002⟩,⟨(R u65 Z843 65),Z2054,(R u122 (R u121 Z2978 121) 122),Z4092⟩⟩,⟨⟨Z141,(R u30 (R u26 Z1305 26) 30),Z2367,Z3551⟩,⟨Z467,(R u30 Z1609 30),(R (R Z2562 u58 58) u178 178),Z3922⟩,⟨(R Z704 u94 94),Z1868,Z2794,Z4036⟩,⟨(R Z915 u90 90),Z2126,(R u122 Z3195 122),Z4113⟩⟩,⟨⟨(R Z296 u69 69),Z1426,Z2388,Z3661⟩,⟨Z525,(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123),Z3945⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),Z2833,(R Z4055 u93 93)⟩,⟨(R u84 Z1004 84),(R Z2218 u105 105),Z3292,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1109,(R u37 Z2281 37),Z3328⟩,⟨(R u7 Z344 7),(R u30 (R u26 Z1517 26) 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨Z581,Z1788,Z2700,Z3969⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R Z2908 u88 88),Z4077⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1175 71),Z2346,Z3446⟩,⟨Z440,Z1574,Z2486,(R Z3907 u93 93)⟩,⟨(R (R Z651 u69 69) u93 93),Z1848,(R Z2776 u56 56),Z4006⟩,⟨(R u26 Z873 26),Z2058,(R u57 Z3110 57),Z4099⟩⟩,⟨⟨(R u84 Z179 84),Z1358,Z2371,Z3604⟩,⟨Z481,Z1642,(R (R Z2567 u58 58) u178 178),Z3926⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),Z2798,Z4040⟩,⟨Z935,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3226,Z4118⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1449 30),Z2408,Z3668⟩,⟨Z532,Z1726,Z2647,Z3949⟩,⟨Z765,(R u37 Z1910 37),Z2841,(R Z4059 u93 93)⟩,⟨(R (R u84 Z1017 84) u88 88),Z2250,Z3299,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1128 u88 88) u94 94),(R u101 Z2317 101),Z3382⟩,⟨(R u71 Z365 71),(R u30 Z1524 30),Z2462,Z3825⟩,⟨Z592,Z1814,(R u37 Z2716 37),Z3973⟩,⟨Z801,Z2022,(R u57 Z2923 57),Z4084⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u26 Z1242 26) 57),Z2354,Z3500⟩,⟨(R u26 Z450 26),Z1588,(R u57 Z2497 57),Z3912⟩,⟨(R u30 Z671 30),Z1856,Z2783,Z4010⟩,⟨(R Z887 u20 20),(R u57 Z2067 57),(R u57 Z3118 57),Z4104⟩⟩,⟨⟨Z185,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2375,Z3632⟩,⟨Z499,(R (R Z1656 u88 88) u94 94),Z2600,(R Z3932 u56 56)⟩,⟨(R u7 Z723 7),(R u101 Z1890 101),Z2803,(R Z4046 u56 56)⟩,⟨(R u84 Z947 84),(R Z2165 u105 105),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4124 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R u30 (R u26 Z1505 26) 30),Z2414,Z3701⟩,⟨Z545,Z1734,(R u60 Z2661 60),Z3954⟩,⟨Z776,(R u101 Z1933 101),Z2855,(R Z4064 u93 93)⟩,⟨(R (R u84 Z1021 84) u88 88),Z2256,Z3306,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4154 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1050,Z2267,Z3319⟩,⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1510 30),Z2430,Z3750⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1754,(R u84 Z2680 84),Z3961⟩,⟨Z787,(R u101 Z1939 101),Z2890,Z4069⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1148 7),Z2335,Z3390⟩,⟨(R u1 Z398 1),Z1563,Z2473,Z3896⟩,⟨Z597,Z1825,(R (R Z2748 u113 113) u125 125),Z3979⟩,⟨(R u1 Z823 1),Z2049,(R u57 Z2928 57),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1251 57),Z2362,Z3521⟩,⟨Z458,(R Z1603 u93 93),Z2554,Z3919⟩,⟨(R Z701 u94 94),Z1865,Z2791,Z4016⟩,⟨(R u84 Z903 84),Z2086,(R u30 Z3168 30),Z4109⟩⟩,⟨⟨Z290,(R (R Z1391 u89 89) u123 123),Z2381,Z3645⟩,⟨Z519,(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u59 59) u179 179),Z3941⟩,⟨(R u71 Z742 71),(R u101 Z1898 101),Z2824,(R Z4052 u93 93)⟩,⟨Z969,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u125 125),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1075 u69 69) u93 93),(R Z2275 u124 124),Z3324⟩,⟨(R u7 Z341 7),(R u30 Z1514 30),Z2439,Z3810⟩,⟨Z575,Z1765,(R u84 Z2689 84),Z3966⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),Z2902,Z4073⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1171 71),Z2342,Z3441⟩,⟨(R u65 Z418 65),Z1569,Z2483,Z3902⟩,⟨Z626,(R (R Z1842 u44 44) u164 164),Z2770,Z4003⟩,⟨(R u65 Z849 65),Z2055,(R u122 (R u121 Z2980 121) 122),Z4094⟩⟩,⟨⟨Z159,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2368,Z3598⟩,⟨Z470,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3923⟩,⟨(R u7 Z707 7),Z1869,Z2795,Z4037⟩,⟨Z917,Z2135,(R (R Z3208 u94 94) u125 125),Z4114⟩⟩,⟨⟨(R Z298 u69 69),(R u84 Z1428 84),Z2389,Z3663⟩,⟨Z526,Z1712,(R Z2643 u113 113),Z3946⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),Z2834,(R Z4056 u93 93)⟩,⟨(R u84 Z1010 84),(R (R Z2219 u105 105) u123 123),Z3293,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1123 u88 88) u94 94),(R u37 Z2291 37),Z3351⟩,⟨(R u71 Z361 71),(R u30 (R u26 Z1518 26) 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨Z587,Z1791,(R u37 Z2703 37),Z3970⟩,⟨Z798,(R u101 (R u71 Z1999 71) 101),(R Z2909 u88 88),Z4078⟩⟩,⟨⟨(R u65 Z69 65),(R Z1177 u88 88),Z2347,Z3449⟩,⟨(R u26 Z443 26),Z1584,Z2487,(R Z3908 u93 93)⟩,⟨Z652,Z1849,(R Z2777 u56 56),Z4007⟩,⟨(R u26 Z882 26),Z2059,(R u57 Z3112 57),Z4100⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2372,Z3610⟩,⟨(R Z490 u90 90),Z1651,Z2586,Z3928⟩,⟨(R u7 Z716 7),(R u37 Z1880 37),Z2799,Z4041⟩,⟨(R Z938 u20 20),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3227,Z4120⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1457 30),Z2409,Z3670⟩,⟨Z535,Z1728,(R u60 Z2649 60),Z3951⟩,⟨Z768,(R u37 Z1911 37),Z2847,(R Z4060 u93 93)⟩,⟨(R (R u84 Z1018 84) u88 88),Z2251,Z3300,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1135 7),(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨(R u71 Z369 71),Z1553,Z2463,Z3854⟩,⟨Z593,Z1817,(R Z2722 u181 181),Z3974⟩,⟨Z802,Z2026,(R u57 Z2924 57),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u26 Z1244 26) 57),Z2356,Z3501⟩,⟨(R u26 Z452 26),Z1589,Z2541,Z3913⟩,⟨Z687,Z1857,Z2784,Z4011⟩,⟨(R u84 Z891 84),(R u57 Z2070 57),(R u57 Z3123 57),Z4105⟩⟩,⟨⟨(R u84 Z186 84),Z1384,Z2376,Z3633⟩,⟨Z503,(R Z1657 u88 88),Z2606,Z3935⟩,⟨(R Z728 u143 143),(R u101 Z1891 101),Z2804,Z4048⟩,⟨(R u84 Z948 84),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4125 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 (R u26 Z1506 26) 30),Z2418,Z3703⟩,⟨Z546,Z1735,Z2674,Z3955⟩,⟨Z777,(R u101 Z1934 101),Z2858,Z4065⟩,⟨(R (R u84 Z1022 84) u88 88),Z2258,Z3310,(R Z4149 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4156,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1053,(R Z2270 u124 124),Z3321⟩,⟨Z334,(R u30 (R u26 Z1511 26) 30),Z2432,Z3752⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1760,(R u84 Z2683 84),Z3963⟩,⟨Z788,(R u101 Z1940 101),Z2893,Z4070⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1149 7),Z2336,Z3424⟩,⟨(R u1 Z402 1),Z1565,Z2478,Z3897⟩,⟨Z598,Z1831,Z2753,Z4000⟩,⟨(R Z833 u145 145),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4090⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1254 57),Z2365,Z3524⟩,⟨(R u26 Z459 26),(R Z1605 u93 93),Z2557,Z3920⟩,⟨(R Z702 u94 94),Z1866,Z2792,(R Z4034 u93 93)⟩,⟨(R u84 Z906 84),Z2117,(R u30 Z3178 30),(R Z4110 u56 56)⟩⟩,⟨⟨Z293,(R Z1392 u123 123),Z2382,Z3647⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),Z2639,Z3943⟩,⟨(R u71 Z745 71),(R u101 Z1899 101),(R Z2829 u56 56),(R Z4053 u93 93)⟩,⟨(R u84 Z999 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3260 u123 123) u125 125),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4163 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2276,Z3325⟩,⟨(R u7 Z342 7),(R u30 Z1515 30),Z2444,Z3813⟩,⟨Z577,Z1773,(R u84 Z2692 84),Z3967⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),Z2906,Z4074⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1172 71),Z2343,Z3443⟩,⟨(R u65 Z424 65),Z1571,Z2484,Z3905⟩,⟨Z629,(R (R Z1843 u44 44) u164 164),Z2771,Z4004⟩,⟨Z864,Z2056,(R (R u122 (R Z2998 u90 90) 122) u124 124),(R Z4095 u56 56)⟩⟩,⟨⟨(R Z162 u20 20),Z1341,Z2369,Z3601⟩,⟨Z477,Z1638,(R (R Z2565 u58 58) u178 178),Z3924⟩,⟨(R u7 Z710 7),Z1870,Z2796,Z4038⟩,⟨Z928,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211,Z4115⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1437 84),Z2392,Z3665⟩,⟨Z529,Z1723,(R (R Z2644 u113 113) u123 123),Z3947⟩,⟨(R u71 Z751 71),(R u37 Z1907 37),Z2837,(R Z4057 u93 93)⟩,⟨(R u84 Z1011 84),(R (R Z2220 u105 105) u123 123),Z3294,(R Z4136 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1124 u88 88) u94 94),(R u101 Z2304 101),Z3352⟩,⟨(R u71 Z362 71),(R u30 (R u26 Z1519 26) 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨Z588,Z1799,(R u37 Z2708 37),Z3971⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),(R Z2910 u88 88),Z4079⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1205 u20 20) u56 56),Z2348,Z3469⟩,⟨Z444,Z1585,(R u57 Z2490 57),Z3909⟩,⟨(R u30 Z664 30),Z1851,Z2780,Z4008⟩,⟨Z883,Z2060,(R u57 Z3116 57),Z4102⟩⟩,⟨⟨Z182,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2373,Z3612⟩,⟨Z493,(R (R Z1653 u88 88) u94 94),(R Z2590 u113 113),Z3930⟩,⟨(R u7 Z720 7),(R u37 (R Z1888 u5 5) 37),Z2800,Z4043⟩,⟨(R Z940 u20 20),Z2154,Z3231,Z4121⟩⟩,⟨⟨(R u7 Z316 7),(R Z1473 u157 157),Z2411,Z3689⟩,⟨Z538,Z1729,Z2650,Z3952⟩,⟨Z771,(R u37 Z1913 37),Z2850,(R (R Z4061 u56 56) u93 93)⟩,⟨(R (R u84 Z1019 84) u88 88),Z2253,Z3304,(R Z4143 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1141 7),Z2329,Z3385⟩,⟨(R Z386 u88 88),Z1557,Z2465,Z3866⟩,⟨Z594,Z1818,(R u101 Z2729 101),Z3975⟩,⟨Z803,Z2029,(R u57 Z2925 57),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u26 Z1245 26) 57),Z2358,Z3505⟩,⟨Z453,Z1597,Z2545,Z3914⟩,⟨Z693,Z1859,Z2786,Z4012⟩,⟨(R u84 Z894 84),(R u57 Z2074 57),(R u57 Z3124 57),Z4106⟩⟩,⟨⟨(R u84 Z187 84),(R Z1388 u89 89),Z2377,Z3635⟩,⟨Z509,(R (R Z1658 u88 88) u94 94),Z2613,Z3936⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),Z2806,Z4049⟩,⟨(R u84 Z950 84),Z2185,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4128⟩⟩,⟨⟨(R u71 Z321 71),(R u30 (R u26 Z1507 26) 30),Z2420,Z3706⟩,⟨Z547,Z1749,Z2676,(R Z3956 u56 56)⟩,⟨Z778,(R u101 Z1935 101),Z2886,Z4066⟩,⟨Z1023,Z2260,(R Z3311 u124 124),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,(R Z2272 u124 124),Z3322⟩,⟨(R u7 Z339 7),(R u30 (R u26 Z1512 26) 30),Z2434,Z3753⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1761,Z2685,(R Z3964 u93 93)⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),Z2897,Z4071⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1167 71),Z2340,Z3425⟩,⟨(R Z410 u137 137),Z1566,Z2479,Z3898⟩,⟨(R Z621 u5 5),(R (R Z1839 u44 44) u164 164),Z2758,(R Z4001 u93 93)⟩,⟨(R u65 Z840 65),Z2053,(R u122 (R u121 Z2977 121) 122),Z4091⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 (R u26 Z1293 26) 30),Z2366,Z3545⟩,⟨(R u26 Z460 26),Z1606,Z2560,Z3921⟩,⟨(R Z703 u94 94),Z1867,Z2793,Z4035⟩,⟨Z909,Z2122,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4112⟩⟩,⟨⟨(R Z295 u69 69),(R u84 Z1425 84),Z2385,Z3651⟩,⟨Z523,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123),(R Z3944 u93 93)⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),(R Z2830 u56 56),(R Z4054 u93 93)⟩,⟨(R u84 Z1000 84),(R (R Z2217 u105 105) u123 123),(R Z3262 u123 123),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4164 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1085 30),(R u37 Z2278 37),Z3327⟩,⟨(R u7 Z343 7),(R u30 Z1516 30),Z2450,Z3816⟩,⟨Z579,Z1787,(R Z2694 u124 124),Z3968⟩,⟨Z796,(R u101 (R u71 Z1988 71) 101),(R Z2907 u88 88),(R Z4075 u56 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1174 71),Z2345,Z3445⟩,⟨(R (R Z436 u89 89) u105 105),Z1572,Z2485,Z3906⟩,⟨Z632,(R (R Z1844 u44 44) u164 164),Z2772,Z4005⟩,⟨Z871,Z2057,(R u57 Z3106 57),(R Z4096 u56 56)⟩⟩,⟨⟨(R Z164 u20 20),Z1353,Z2370,Z3602⟩,⟨Z479,Z1639,(R (R Z2566 u58 58) u178 178),Z3925⟩,⟨(R u7 Z713 7),(R u37 Z1873 37),Z2797,Z4039⟩,⟨Z932,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3225,Z4116⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1443 u90 90) u124 124),Z2404,Z3666⟩,⟨Z531,Z1724,(R (R Z2646 u113 113) u123 123),Z3948⟩,⟨Z758,(R u37 Z1908 37),Z2839,(R Z4058 u93 93)⟩,⟨(R u84 Z1016 84),(R (R Z2222 u105 105) u123 123),Z3298,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1126 u88 88) u94 94),(R u101 Z2311 101),Z3359⟩,⟨(R u71 Z364 71),(R u30 Z1520 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨Z591,Z1813,(R u37 Z2712 37),Z3972⟩,⟨Z800,Z2011,(R Z2911 u88 88),Z4080⟩⟩,⟨⟨Z88,(R u57 (R u26 Z1239 26) 57),Z2353,Z3495⟩,⟨Z447,Z1586,(R u57 Z2493 57),Z3910⟩,⟨(R u30 Z668 30),Z1852,Z2781,Z4009⟩,⟨(R u26 Z884 26),Z2061,(R u57 Z3117 57),Z4103⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2374,Z3613⟩,⟨Z496,(R (R Z1654 u88 88) u94 94),Z2594,(R Z3931 u56 56)⟩,⟨(R u7 Z722 7),(R u101 Z1889 101),Z2802,Z4044⟩,⟨(R u84 Z945 84),Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 (R u26 Z1501 26) 30),Z2412,Z3696⟩,⟨Z540,Z1732,(R u60 Z2655 60),Z3953⟩,⟨Z774,(R u101 Z1932 101),Z2853,(R Z4063 u93 93)⟩,⟨(R u84 Z1020 84),Z2254,Z3305,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1145 7),Z2330,Z3386⟩,⟨Z387,Z1559,Z2468,Z3868⟩,⟨Z595,Z1819,(R u101 Z2736 101),(R Z3976 u56 56)⟩,⟨Z804,(R Z2034 u56 56),(R u57 Z2926 57),Z4087⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1248 57),Z2359,Z3506⟩,⟨(R u26 Z454 26),Z1598,Z2547,Z3915⟩,⟨Z696,Z1861,Z2788,(R Z4013 u56 56)⟩,⟨Z897,(R u57 Z2080 57),Z3158,Z4107⟩⟩,⟨⟨Z189,(R (R Z1389 u89 89) u123 123),Z2378,Z3637⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u59 59) u179 179),Z3938⟩,⟨(R u71 Z739 71),(R u101 Z1895 101),Z2817,(R Z4050 u93 93)⟩,⟨(R u84 Z952 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3257,Z4129⟩⟩,⟨⟨(R u71 Z327 71),(R u30 Z1508 30),Z2421,Z3742⟩,⟨Z551,Z1750,(R u84 Z2677 84),Z3958⟩,⟨Z779,(R u101 Z1937 101),Z2887,Z4067⟩,⟨(R Z1046 u5 5),Z2262,Z3317,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
