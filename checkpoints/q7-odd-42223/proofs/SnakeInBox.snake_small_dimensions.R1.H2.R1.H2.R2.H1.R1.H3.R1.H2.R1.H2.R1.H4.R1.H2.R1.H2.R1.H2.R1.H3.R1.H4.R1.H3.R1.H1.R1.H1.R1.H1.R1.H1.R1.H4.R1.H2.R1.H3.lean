import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449600047) (lf 140202833862815) (lf 12482723892)) (node (lf 1187857) (lf 35738356244527) (lf 68726792478765) (lf 1966275)) (node (lf 119307280490633) (lf 8486466157489704943750) (lf 141304358904033) (lf 119307280490633)) (node (lf 2617548835) (lf 8855446076609906966672) (lf 3187075) (lf 2617548835))) (node (node (lf 2483101701) (lf 12953460909) (lf 123709890896033) (lf 12214362166)) (node (lf 1543675923) (lf 106115691405471) (lf 140203907735783) (lf 819279)) (node (lf 2214813717) (lf 1695949) (lf 3211529) (lf 2214813717)) (node (lf 11611185315) (lf 122060287959238) (lf 1105987) (lf 11611185315))) (node (node (lf 1122439) (lf 3557179428) (lf 61029808365607) (lf 13893058618)) (node (lf 10268876947) (lf 9371806279240076607646) (lf 1007667) (lf 15033204832)) (node (lf 6375858207) (lf 7315628109) (lf 3211559) (lf 6375858207)) (node (lf 15637815461) (lf 6241869907) (lf 1106044) (lf 15637815461))) (node (node (lf 13490135177) (lf 12282282134) (lf 132506789404873) (lf 16107700288)) (node (lf 118209782161559) (lf 1614019) (lf 68727664902236) (lf 118209782161559)) (node (lf 4362346513) (lf 1827023) (lf 3342667) (lf 4362346513)) (node (lf 59926672416805) (lf 1826911) (lf 100067101294636) (lf 59926672416805)))) (node (node (node (lf 1106053) (lf 16040452263) (lf 9371954918371161129118) (lf 13422362676)) (node (lf 3288604689) (lf 35738356211743) (lf 68726792233005) (lf 17047249022)) (node (lf 972865490711134356) (lf 468414498119122952) (lf 141304291786976) (lf 972865490711134356)) (node (lf 11208532131) (lf 1810649) (lf 11543085063) (lf 11208532131))) (node (node (lf 10000343173) (lf 132503030833297) (lf 9445746397716005126304) (lf 13893025846)) (node (lf 3422740499) (lf 140200686117047) (lf 8855513644349823500462) (lf 1966159)) (node (lf 50579682574356) (lf 1794255) (lf 3162383) (lf 50579682574356)) (node (lf 56628540137507) (lf 122060220711062) (lf 1105999) (lf 56628540137507))) (node (node (lf 1122313) (lf 3557064724) (lf 468430992672604198) (lf 126456320278586)) (node (lf 47830433718291) (lf 35738289045536) (lf 67076786634802) (lf 139653010145376)) (node (lf 10671579287) (lf 15906513101) (lf 3309867) (lf 10671579287)) (node (lf 127554490237064) (lf 14967070875) (lf 10200973336) (lf 127554490237064))) (node (node (lf 95117487743109) (lf 279255615845777434) (lf 131957033582792) (lf 13423370312)) (node (lf 7896026205551422750854) (lf 55530236715013) (lf 69826438225983) (lf 7896026205551422750854)) (node (lf 53330676293657) (lf 53331750395921) (lf 3211615) (lf 53330676293657)) (node (lf 11611185293) (lf 69825498701911) (lf 13087637548) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 35737416622125) (lf 53332622934048) (lf 15033172020)) (node (lf 10805715081) (lf 69823216705591) (lf 130307833036972) (lf 13422592072)) (node (lf 1269787) (lf 8560262142083443769540) (lf 3195139) (lf 1269787)) (node (lf 29140078338083) (lf 52232641470487) (lf 12214255623) (lf 29140078338083))) (node (node (lf 11074183301) (lf 132504104607889) (lf 7181475939) (lf 16107618358)) (node (lf 84672462880915) (lf 105015911309471) (lf 141303419314385) (lf 17046683727)) (node (lf 2214846487) (lf 1925339) (lf 3293455) (lf 2214846487)) (node (lf 12282290339) (lf 123709622509769) (lf 15033491552) (lf 12282290339))) (node (node (lf 84122371432581) (lf 34088551858214) (lf 1071984270166769830) (lf 12885450816)) (node (lf 47832447049751) (lf 141300197744817) (lf 8389615675) (lf 17046683748)) (node (lf 14966841503) (lf 8707854109071898083468) (lf 3277119) (lf 14966841503)) (node (lf 10994736874783114616866) (lf 6510321755) (lf 10201194520) (lf 10994736874783114616866))) (node (node (lf 9961593105864873607174) (lf 549471593488007194) (lf 7449960547) (lf 14362894422)) (node (lf 17593863946248) (lf 918844288368394372) (lf 69826371108926) (lf 17593863946248)) (node (lf 123708011454623) (lf 132506252353741) (lf 3178861) (lf 123708011454623)) (node (lf 1433647) (lf 52232909938719) (lf 117659287601196) (lf 1433647)))) (node (node (node (lf 1597603) (lf 132503030849709) (lf 123710025179345) (lf 1015860)) (node (lf 14027071633) (lf 96111964126363120197550110) (lf 13503516619794991923246) (lf 139651399532616)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 3293443) (lf 120407194820755)) (node (lf 55528894341157) (lf 47834259308566) (lf 12885426183) (lf 55528894341157))) (node (node (lf 73735) (lf 3557187603) (lf 486445941139456068) (lf 12482797626)) (node (lf 3556941843) (lf 140200551833775) (lf 9445818464106941382832) (lf 126458199326806)) (node (lf 4228112411) (lf 7315529805) (lf 3277079) (lf 4228112411)) (node (lf 15503646887) (lf 15101272217) (lf 15436144742) (lf 15503646887))) (node (node (lf 110511187370117) (lf 105015642742935) (lf 7047274597) (lf 117660629778496)) (node (lf 87421443301523) (lf 565315) (lf 8255266875) (lf 1966204)) (node (lf 35736342749209) (lf 778319) (lf 3227975) (lf 35736342749209)) (node (lf 1417261) (lf 8389402717) (lf 16107372568) (lf 1417261))) (node (node (lf 1302663) (lf 1523884) (lf 130857723322538) (lf 1597540)) (node (lf 119307280507029) (lf 98531217785703672605851654) (lf 140754603065534) (lf 119307280507029)) (node (lf 123708011454609) (lf 132505178546321) (lf 3285391) (lf 123708011454609)) (node (lf 7449485359) (lf 123710025195735) (lf 16107536428) (lf 7449485359))))) (node (node (node (node (lf 548869) (lf 12819243183) (lf 140202699612375) (lf 12885426228)) (node (lf 2214731785) (lf 35738356244511) (lf 68726792429645) (lf 1015875)) (node (lf 119307817394313) (lf 1646665) (lf 141304358904001) (lf 119307817394313)) (node (lf 2885984291) (lf 6107619411) (lf 3219847) (lf 2885984291))) (node (node (lf 2483200005) (lf 11879686289) (lf 9445746397716005191888) (lf 13087719478)) (node (lf 1812111379) (lf 140200686117051) (lf 132507192058031) (lf 1695844)) (node (lf 6241345557) (lf 1679555) (lf 3227913) (lf 6241345557)) (node (lf 11611185285) (lf 999917878962077846) (lf 13422362631) (lf 11611185285))) (node (node (lf 1237127) (lf 3557179412) (lf 61029808136231) (lf 117660227125306)) (node (lf 10268876933) (lf 1581121) (lf 811091) (lf 126458870415456)) (node (lf 10805829783) (lf 3984911095072614285324) (lf 3227943) (lf 10805829783)) (node (lf 96768164659336) (lf 8255152219) (lf 17046683655) (lf 96768164659336))) (node (node (lf 7379382255801213173892) (lf 104465886920854) (lf 16175145191) (lf 12885917760)) (node (lf 118209782145171) (lf 1630403) (lf 8389492828) (lf 118209782145171)) (node (lf 6509830161) (lf 1958095) (lf 3178833) (lf 6509830161)) (node (lf 486413501586505740) (lf 53332690034775) (lf 102266124582956) (lf 486413501586505740)))) (node (node (node (lf 1204357) (lf 16040583343) (lf 9371950412022486253726) (lf 647220)) (node (lf 5436088337) (lf 69823350956087) (lf 13429720636300764741676) (lf 13422420040)) (node (lf 972861642219094152) (lf 468418346611163144) (lf 141303352131776) (lf 972861642219094152)) (node (lf 11476967587) (lf 14832672917) (lf 11543830572) (lf 11476967587))) (node (node (lf 13221568645) (lf 12953460881) (lf 9445746397715736690848) (lf 123157516910646)) (node (lf 5570256915) (lf 140200686117039) (lf 132507192107241) (lf 1966287)) (node (lf 50579682574348) (lf 1925327) (lf 3211535) (lf 50579682574348)) (node (lf 56628540203047) (lf 15101272279) (lf 14362001415) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 1499191) (lf 495453140528185382) (lf 16107651130)) (node (lf 47830836387863) (lf 4362469408) (lf 8523849851) (lf 15435874404)) (node (lf 12819095707) (lf 14832738501) (lf 3178801) (lf 12819095707)) (node (lf 127555161342088) (lf 122060556427418) (lf 100065759117336) (lf 127555161342088))) (node (node (lf 112159850864772) (lf 549473243359494186) (lf 1925227) (lf 1695811)) (node (lf 1253401) (lf 11953832472922519257092) (lf 69827176546398) (lf 1253401)) (node (lf 53330676293649) (lf 53331750363153) (lf 3277151) (lf 53330676293649)) (node (lf 15906218149) (lf 53332690001951) (lf 109962706092076) (lf 15906218149)))) (node (node (node (lf 1335431) (lf 35737416605713) (lf 53332622835744) (lf 819252)) (node (lf 11879456905) (lf 69823216705583) (lf 1957999) (lf 126457259802696)) (node (lf 3959644179) (lf 7969930299079227113608) (lf 3227907) (lf 3959644179)) (node (lf 55528357404707) (lf 47834326425623) (lf 12214919222) (lf 55528357404707))) (node (node (lf 13221798021) (lf 3691421747) (lf 7181492323) (lf 12214829110)) (node (lf 1220629) (lf 140200551866551) (lf 9445818464107210014896) (lf 17047347326)) (node (lf 4228128799) (lf 1053962173398220994) (lf 3326223) (lf 4228128799)) (node (lf 15503515811) (lf 123709622509721) (lf 819207) (lf 15503515811))) (node (node (lf 9731907717) (lf 34088551858198) (lf 127558852591782) (lf 13087801408)) (node (lf 84022336846697872777953286) (lf 17248559281) (lf 8523833451) (lf 16108011622)) (node (lf 1318945) (lf 1695823) (lf 3350935) (lf 1318945)) (node (lf 96218878664867) (lf 8389369947) (lf 123155503644696) (lf 96218878664867))) (node (node (lf 1187975) (lf 104466155389082) (lf 8255299691) (lf 15033172035)) (node (lf 17593863929864) (lf 1630279) (lf 141304358756543) (lf 17593863929864)) (node (lf 106113677861009) (lf 132505178579089) (lf 3162479) (lf 106113677861009)) (node (lf 3288719403) (lf 69825364418591) (lf 123156845821996) (lf 3288719403)))) (node (node (node (lf 873787397950718084) (lf 12953460911) (lf 141302345490649) (lf 17046683700)) (node (lf 14027202705) (lf 96114251522628260181950494) (lf 13503584176538449985582) (lf 14362001487)) (node (lf 120409073868947) (lf 8560262142083443753096) (lf 3326211) (lf 120409073868947)) (node (lf 55528357404677) (lf 51682885550102) (lf 12886007872) (lf 55528357404677))) (node (node (lf 188423) (lf 3959873587) (lf 486445941139456036) (lf 13087752250)) (node (lf 3556974613) (lf 140200551833759) (lf 9445818463007429755056) (lf 16107880534)) (node (lf 6375596059) (lf 5436448781) (lf 3326231) (lf 6375596059)) (node (lf 127005875298467) (lf 14564270233) (lf 1966087) (lf 127005875298467))) (node (node (lf 10268844169) (lf 104465886920854) (lf 57731273498697) (lf 123158187999296)) (node (lf 100615582834835) (lf 581699) (lf 68727664902236) (lf 17047617662)) (node (lf 53330676293663) (lf 909391) (lf 3162443) (lf 53330676293663)) (node (lf 59926672416811) (lf 8389369933) (lf 10201563160) (lf 59926672416811))) (node (node (lf 1433735) (lf 1573036) (lf 1941613) (lf 15435874371)) (node (lf 88520954929289) (lf 127008023060679) (lf 140754602934462) (lf 88520954929289)) (node (lf 864779649745617040) (lf 132506252353681) (lf 3309935) (lf 864779649745617040)) (node (lf 7449468971) (lf 140202833862875) (lf 11543740460) (lf 7449468971))))) (node (node (node (node (lf 548899) (lf 12819226795) (lf 140202699612319) (lf 548916)) (node (lf 3288473609) (lf 69823350956091) (lf 68726792429613) (lf 1597564)) (node (lf 720660063086346376) (lf 44535120453701) (lf 141304358772929) (lf 720660063086346376)) (node (lf 2886000675) (lf 5839151123) (lf 10200743943) (lf 2886000675))) (node (node (lf 4630683653) (lf 16174686381) (lf 8302034753247350751392) (lf 109963377180726)) (node (lf 3422724115) (lf 106115691372719) (lf 140203907735727) (lf 15435874383)) (node (lf 6241394709) (lf 1794253) (lf 3293449) (lf 6241394709)) (node (lf 94569074278532) (lf 122060287959190) (lf 13422878792) (lf 94569074278532))) (node (node (lf 1368199) (lf 29140413874196) (lf 495453140528414790) (lf 123157785346106)) (node (lf 83572884127876) (lf 4362584112) (lf 811059) (lf 16107962464)) (node (lf 12819112095) (lf 14027432133) (lf 3309863) (lf 12819112095)) (node (lf 127555161342116) (lf 6241869851) (lf 17046757502) (lf 127555161342116))) (node (node (lf 5167751181) (lf 104465886920854) (lf 15638257865) (lf 139650862661696)) (node (lf 118209782210711) (lf 1613893) (lf 2089087) (lf 118209782210711)) (node (lf 6510092321) (lf 1712209) (lf 3211601) (lf 6510092321)) (node (lf 11611234445) (lf 69825498701915) (lf 105564659515436) (lf 11611234445)))) (node (node (node (lf 1335429) (lf 8781505959783715651750) (lf 1843297) (lf 1695796)) (node (lf 5436219409) (lf 69823350956079) (lf 132507057873069) (lf 117661166649416)) (node (lf 972865490711134344) (lf 468418346611146760) (lf 3162371) (lf 972865490711134344)) (node (lf 93469629776035) (lf 120960776175764) (lf 425991) (lf 93469629776035))) (node (node (lf 10000375941) (lf 16174817457) (lf 9445746396616225063072) (lf 12214632502)) (node (lf 10134659219) (lf 140200686117023) (lf 132507192107185) (lf 1015887)) (node (lf 50579682525196) (lf 1794243) (lf 3244303) (lf 50579682525196)) (node (lf 10846928735012479320070) (lf 14564384969) (lf 14362402902) (lf 10846928735012479320070))) (node (node (lf 9739988966106397196292) (lf 30239992635415) (lf 130857454854342) (lf 12483264570)) (node (lf 47832447000599) (lf 12953575601) (lf 8389615723) (lf 1966180)) (node (lf 12819095703) (lf 15906611405) (lf 3309873) (lf 12819095703)) (node (lf 127555161325704) (lf 1810525) (lf 10201096216) (lf 127555161325704))) (node (node (lf 112161729912964) (lf 549473243359494170) (lf 7449976939) (lf 1597519)) (node (lf 17593863946260) (lf 13758963909) (lf 69827176546366) (lf 17593863946260)) (node (lf 106113677910169) (lf 12396576851988690042896) (lf 3318163) (lf 106113677910169)) (node (lf 15906218125) (lf 69825498701855) (lf 11543371820) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 1369121227842879504) (lf 53332488618016) (lf 15435874356)) (node (lf 14026940553) (lf 69823216705567) (lf 69826438324327) (lf 16107765832)) (node (lf 10404369013426501148690) (lf 8560226109437932765320) (lf 3252619) (lf 10404369013426501148690)) (node (lf 55528894275619) (lf 51682885648454) (lf 12482723847) (lf 55528894275619))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 6913024035) (lf 139650191573046)) (node (lf 1677893651) (lf 140200551866543) (lf 8892402629997261095088) (lf 123159664394326)) (node (lf 6375612447) (lf 5436448837) (lf 3211543) (lf 6375612447)) (node (lf 12282355879) (lf 119311441666201) (lf 1106020) (lf 12282355879))) (node (node (lf 110510650499205) (lf 30239925518358) (lf 130857387475110) (lf 109964048269376)) (node (lf 84023517438318590189256710) (lf 1153027620231053472) (lf 8523833435) (lf 15436054630)) (node (lf 4362346527) (lf 663631) (lf 3178821) (lf 4362346527)) (node (lf 102815948431523) (lf 68725987057741) (lf 10201366552) (lf 102815948431523))) (node (node (lf 1302673) (lf 12953542829) (lf 7449960491) (lf 15033983072)) (node (lf 88520954929301) (lf 56630687899719) (lf 140203773386943) (lf 88520954929301)) (node (lf 123705863905425) (lf 132506252353737) (lf 3211631) (lf 123705863905425)) (node (lf 3288719399) (lf 105785658228184424664121374) (lf 11543543852) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 16174686383) (lf 141302345490641) (lf 102266795671606)) (node (lf 7674638256168252833928) (lf 106115691405495) (lf 132507192090855) (lf 15033172047)) (node (lf 119857371898002) (lf 876635) (lf 3350935) (lf 119857371898002)) (node (lf 55528894275589) (lf 122610110881991) (lf 548871) (lf 55528894275589))) (node (node (lf 319495) (lf 3691405347) (lf 468429893160960036) (lf 109963645616186)) (node (lf 29138736029701) (lf 9371810785588751483038) (lf 1007715) (lf 14362312790)) (node (lf 4228112407) (lf 6241755205) (lf 3277083) (lf 4228112407)) (node (lf 15637733541) (lf 123709622395033) (lf 1966215) (lf 15637733541))) (node (node (lf 110511187435657) (lf 12752183462) (lf 7047274569) (lf 12885721152)) (node (lf 118207768879251) (lf 680003) (lf 8389607532) (lf 17046683772)) (node (lf 4362346521) (lf 1712335) (lf 3195211) (lf 4362346521)) (node (lf 59926403964965) (lf 15101305051) (lf 139648178307096) (lf 59926403964965))) (node (node (lf 1433759) (lf 1564735) (lf 68726792478821) (lf 15436636262)) (node (lf 119307817394327) (lf 7896134315035445444742) (lf 1153061708313116862) (lf 119307817394327)) (node (lf 1008911880453079184) (lf 8855446076609906966728) (lf 3342703) (lf 1008911880453079184)) (node (lf 4228243495) (lf 140202833862871) (lf 139649520484396) (lf 4228243495))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 8265145767599913156766) (lf 1597492)) (node (lf 5435957257) (lf 35738356211759) (lf 59930162339885) (lf 17046683715)) (node (lf 7969714099905612644488) (lf 468418346611163204) (lf 141303419248833) (lf 7969714099905612644488)) (node (lf 3422871587) (lf 14832836805) (lf 10201653272) (lf 3422871587))) (node (node (lf 4630814725) (lf 132504104607917) (lf 9445746397716005191840) (lf 12214460470)) (node (lf 5570207763) (lf 106115691372703) (lf 9372026984762366017742) (lf 15436734566)) (node (lf 17593931038732) (lf 1925325) (lf 3178765) (lf 17593931038732)) (node (lf 1368103) (lf 118761685827734) (lf 1695751) (lf 1368103))) (node (node (lf 1630343) (lf 29140413874196) (lf 495453140528414758) (lf 12483067962)) (node (lf 1237015) (lf 4362584096) (lf 679987) (lf 15033401440)) (node (lf 14966595743) (lf 14832771277) (lf 3326247) (lf 14966595743)) (node (lf 1044931881714614408) (lf 14967087323) (lf 94568200896536) (lf 1044931881714614408))) (node (node (lf 9887797121270329483268) (lf 1531963) (lf 16175145161) (lf 13422362691)) (node (lf 7895918115861830975622) (lf 55530505183301) (lf 69827243663423) (lf 7895918115861830975622)) (node (lf 35736342700049) (lf 53331750395977) (lf 3342673) (lf 35736342700049)) (node (lf 15906218155) (lf 53332690034719) (lf 11543273516) (lf 15906218155)))) (node (node (node (lf 1597573) (lf 1450033) (lf 53332622934096) (lf 14362001460)) (node (lf 10805715085) (lf 69823350956063) (lf 132507057627309) (lf 123158724870216)) (node (lf 972865490711117960) (lf 128107132035269) (lf 3187075) (lf 972865490711117960)) (node (lf 1351717) (lf 1761367) (lf 1105972) (lf 1351717))) (node (node (lf 11074117765) (lf 16174686353) (lf 6913040483) (lf 126456051843126)) (node (lf 10403111059) (lf 105015911309487) (lf 132507057856721) (lf 1695868)) (node (lf 2214846491) (lf 1925315) (lf 3260687) (lf 2214846491)) (node (lf 10847144907794593103878) (lf 14564384921) (lf 15033171975) (lf 10847144907794593103878))) (node (node (lf 9740205138888510980100) (lf 34638307581975) (lf 130857454854310) (lf 139650460008506)) (node (lf 47832446984211) (lf 17248559295) (lf 8389615707) (lf 1015908)) (node (lf 14966579351) (lf 14832738445) (lf 3326257) (lf 14966579351)) (node (lf 1400875) (lf 68725987057755) (lf 13087473688) (lf 1400875))) (node (node (lf 139271) (lf 549473243359428634) (lf 7315742819) (lf 14362001475)) (node (lf 13745371906056) (lf 13490495621) (lf 69827176415294) (lf 13745371906056)) (node (lf 123705863954585) (lf 12396644407632502292496) (lf 3342687) (lf 123705863954585)) (node (lf 8707655931444491223180) (lf 69825364451415) (lf 13892943916) (lf 8707655931444491223180)))) (node (node (node (lf 1597587) (lf 11879702701) (lf 123710025212113) (lf 1966132)) (node (lf 11879587985) (lf 69823216672815) (lf 69826438291503) (lf 13422788680)) (node (lf 102815008776339) (lf 8560262138234951729288) (lf 3260675) (lf 102815008776339)) (node (lf 29140078338053) (lf 51682885648406) (lf 12483354682) (lf 29140078338053))) (node (node (lf 1105927) (lf 3557187619) (lf 59930162520101) (lf 105565599039546)) (node (lf 29138736029715) (lf 140200551866527) (lf 9445818464107209818288) (lf 14362116182)) (node (lf 2080595991) (lf 6241787981) (lf 3227927) (lf 2080595991)) (node (lf 15503581351) (lf 15101272265) (lf 15435874311) (lf 15503581351))) (node (node (lf 10268778629) (lf 34088551759894) (lf 1908841) (lf 13893107776)) (node (lf 84023517546408279781031942) (lf 1597507) (lf 8523833403) (lf 139653412798566)) (node (lf 6509830175) (lf 647239) (lf 3227973) (lf 6509830175)) (node (lf 129205167038635) (lf 6510321741) (lf 126454038577176) (lf 129205167038635))) (node (node (lf 1433745) (lf 12886425772) (lf 16040960235) (lf 819267)) (node (lf 84122774184073) (lf 98530627489893313900199942) (lf 140754603065566) (lf 84122774184073)) (node (lf 123708011454617) (lf 123709085524113) (lf 3244399) (lf 123708011454617)) (node (lf 4228259887) (lf 105785658223678075989245982) (lf 126455380754476) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 132504104607919) (lf 123710025113761) (lf 105565330604086)) (node (lf 1204243) (lf 106115691405487) (lf 140203907735787) (lf 15034081376)) (node (lf 119859250970779) (lf 12175328519692063703106) (lf 3178761) (lf 119859250970779)) (node (lf 10773348923200854310916) (lf 122609976533143) (lf 1597447) (lf 10773348923200854310916))) (node (node (lf 581639) (lf 3691405331) (lf 1892455) (lf 12482895930)) (node (lf 3556941829) (lf 9371810785588483047582) (lf 1007699) (lf 139652339056726)) (node (lf 6375596055) (lf 7315497029) (lf 3178789) (lf 6375596055)) (node (lf 11879637129) (lf 6376104027) (lf 1015815) (lf 11879637129))) (node (node (lf 13490069641) (lf 12752183446) (lf 7047258185) (lf 126456722931776)) (node (lf 100615985504407) (lf 811075) (lf 8389607516) (lf 100615985504407)) (node (lf 6509830169) (lf 1695943) (lf 3244363) (lf 6509830169)) (node (lf 26941055082509) (lf 15101305037) (lf 11543150636) (lf 26941055082509))) (node (node (lf 927837191354318982) (lf 35738356244535) (lf 59930565189677) (lf 1966147)) (node (lf 119307280507017) (lf 8486430125394151096454) (lf 140203706269886) (lf 119307280507017)) (node (lf 1335331) (lf 8265082710607389065360) (lf 3252619) (lf 1335331)) (node (lf 7449468967) (lf 123710025162911) (lf 12214255668) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7e36684590da5 0x1b861e883e30821 0x1b8e1cb84c704a5 0x1b9606883eb0512) (w 0x6a373c0cd0731 0x6e40e5432f865e 0xf6420746e988c6 0x14a42c0854a8dd7)) (q (w 0x12ca376c071042a 0x134426e46ef844a 0x1c28e851a8de3 0x1bce10782c48a37) (w 0xc7c289857f0abd 0x59416346f5800e 0x1be611982428def 0x144a37dc2350481))) (q (q (w 0x14aa289c0070a2a 0x1c03885110b06 0x1bf60ae82c68a2b 0x90a37fc169058d) (w 0x16c0e54701846a 0x6641204703845e 0x1c1e0c782408e0b 0x14ca384c3d90821)) (q (w 0x138a299c0710a3a 0x147a385c47b079a 0x1c402785290b02 0x1c360ae82ca809f) (w 0x1c3e116816d05a9 0x13aa388c17500fd 0xa2c162471387c2 0x14ac2c1855c8e2b)))) (q (q (q (w 0x13ba38bc071063e 0x8b425c47198522 0x19740bb86c08e37 0x18ec2cb801a8e3b) (w 0x10bc22c843c8c77 0x1c861ba83188e3f 0x1c8e1dd80c10215 0x1c962f2822d0bf1)) (q (w 0x1c9411082250cc1 0x1c9e23386168e4b 0x7340e581890349 0x1cae10d807e8e53) (w 0x72a396c4670bf1 0x96a397c21b036a 0x51403f4731854a 0x96a101c203028b))) (q (q (w 0x6d439847338362 0x1cd6150807e8e63 0xc5a39bc23304a1 0x1ce600d82e105c6) (w 0x70a39dc2a909f1 0x1c940e6473d8362 0x1d060d882608e7f 0x13723a1c4d109bd)) (q (w 0x1d1e2658745890a 0x18223a4c2fb074d 0x6e40e4474b8e4e 0x1d3e15d825e8e9b) (w 0x97a3a8c1b500fd 0x6240e64753853a 0xab403f47558396 0xabc12d47578556))))) (q (q (q (q (w 0xacc12f4759836a 0x1d761f484ee8eb7 0x158214fc29f0e69 0x147629d831f0a3a) (w 0x13ea29dc0850595 0x8d4123473587fa 0xad415b807e8ebf 0x1d8e2ae831e8ec3)) (q (w 0x94a3b2c4c109bd 0x130427747678522 0x1dae26b826a8ed3 0xc1e1848087060d) (w 0x1db623684710871 0xbf23b7c4cb09b9 0x14423b8c30108ca 0x10bc21d47738b06))) (q (q (w 0x143c2ad831e8eeb 0x8c410f807e8a1f 0x8c623384ba843f 0x16602c82ef062d) (w 0x1fa3bbc1b908a5 0x54c163421d843a 0x141c0bb842c8ef3 0x1df61fc83a08ef7)) (q (w 0x154629785790aa1 0xb5214dc0710536 0x13723bfc1730456 0x9523c0c43b097a) (w 0x9823c1c03b007a 0x5bc388478581c2 0x1e1e0d384488e23 0x70a3c4c1b104b9)))) (q (q (q (w 0x54c16540fb81f6 0x1e36070825e8f17 0xe9a3c7c27d04b9 0x10bc21c479181c2) (w 0x157e2af831e8f27 0x1b6a3cac0e304c1 0x594165479788ce 0x1e6e0d382508f33)) (q (w 0x1e7611d827f04a1 0x14a23cfc0dd0161 0xdb403885630b02 0x1e8e05d82428f43) (w 0x66437d47a5846a 0x1ea621784448f4f 0x1122295c52b00e1 0x33412947ab85ea))) (q (q (w 0x1ebe11982408f5b 0x1ec621984350de9 0x1d123d9c4c109c1 0x81c0a2474589a2) (w 0x9520a2c26104be 0x11dc25c47b58466 0x15862b0831e8f6f 0x13443dcc3d909bd)) (q (w 0x1ef6250844c8f77 0x72a291c57f0a45 0x15fc2ab47bf80c2 0x160428680068aaf) (w 0x1f0e26584ee8f83 0x1f161c183e30729 0x1f1e117805f0395 0x1f260db84a3089d)))))) (q (q (q (q (q (w 0xe923e5c1d50319 0x90a3e6c0c707c2 0x165c03f47cf8eca 0x1f4626584de8b2f) (w 0x12e23e9c4850d99 0x2723eac36306ba 0x1a0419947d780b6 0x1f6e070810c8fb3)) (q (w 0xaee15c82bb00fd 0xc42395c22b0e55 0x9023eec2e105c6 0xa9403f47b38f66) (w 0x124c38942a5854e 0xd3423b83328e27 0x9723efc4b90976 0x37c3a847e1836a))) (q (q (w 0x1f423a8c25f04ba 0x128425c47e3879a 0x1f743ef47e588c2 0x1f7e24784b68fbb) (w 0x14ba3f3c24f0731 0x1544038452f8af2 0xfcc1f787168aa3 0x1fae02d81048fd3)) (q (w 0x1fb61a3834d096d 0xe8a2cbc6410b2d 0x39412f43a381c2 0xd3c016806c8fdf) (w 0xd3e02d87d7021e 0x12642ae85830ae9 0x364058455d863e 0x8a410c807e8fe3)))) (q (q (q (w 0xdd41d884228433 0x15c424543b187fa 0xc7e18f855b0b02 0x67c28685810a7d) (w 0x38c12f448b800e 0x156e26584da8a1b 0x80a2b8c4c50875 0xf8427f4097812e)) (q (w 0x144628880068407 0x14d214cc5510531 0x1c22a8c0070ee6 0xbec226452f8a5e) (w 0xaa428182d48ee7 0xbfe17182fe8fe7 0xc0217ec2e305f9 0xd84203430185c6))) (q (q (w 0x102e1b0840a880f 0xbc2253c363094d 0xd8420442f185c2 0x12a61b184a88813) (w 0x39a074c04301d1 0xd741be40e78086 0xe061ae838086fb 0x18a1bfc35d06fd)) (q (w 0xacc27f40638082 0x1f2623187c88feb 0x35a06ac03b01a9 0xd541b740d78076) (w 0xbde01f82f686df 0x13217cc03f05f1 0xb64175404d8072 0xfd61ac83f485d7))))) (q (q (q (q (w 0x12621fbc35907ed 0xd541b6449986b6 0x126e1ad849a86db 0x34a0d7c03d035d) (w 0xf40d640d38076 0x1d9e11d8766835b 0x1dd23b8c2e30ee1 0xeec02c477588b2)) (q (w 0x1f1e23387c680b3 0x1ec2027c039009d 0xd6c2ae47b185be 0x1f563ea87dc8abb) (w 0x1a28bc517000d 0x14b403840078a32 0x14a629480708a33 0x15ca038c53100e1))) (q (q (w 0x1604294452d8b02 0x14462c185108a53 0x1562298c5830ec5 0x15fc29b45598afe) (w 0x150e2bf85428a6f 0x149228bc5790a2d 0x15b400345258ada 0x1c62b68070800f)) (q (w 0x153a2a3c5530a8d 0xb8400d454f8aa6 0xc8e191801a85c3 0x6a16bc2d70035) (w 0xcb400d42e385c6 0x154e2cf801a865b 0x6a2b6c66d0035 0x17a400d45738cd2)))) (q (q (q (w 0x15fe344801a8af3 0x6a2c0c6790035 0x19c400d45838cfa 0x17a6303801a8b3f) (w 0x6a303c6530035 0x173c00d46238c46 0x194e342801a8b9f 0x6a334c6750035)) (q (w 0x5c199401b8d02 0x3e0078332802f 0xbda00cc0190665 0xb6c17c42f785b6) (w 0xbde1ab82f685f3 0xbfa17cc35705f1 0xd7c17e42ff86be 0xc061af830085fb))) (q (q (w 0xb8a16bc5a105ad 0xdc2a942e3808e 0x154e2d4856c8667 0x15ca2b6c35f0ee1) (w 0x162c2bc45738b4a 0x15fe2e2857e8af3 0x160a2c0c5b50b01 0x16b42cf45838b72)) (q (w 0x167e2c785e88b17 0x188a2cdc59b0c0d 0x161c2e745a58b26 0x17a62e086528b9f) (w 0x6a303c5b10cd1 0x120c0cf401b8b7a 0x1f04289853f0abe 0x46e08d832c833f))))))) (q (q (q (q (q (q (w 0x157a29fc23304a5 0x13741e983db099a 0x45c05845bd89c6 0x14c04e40d981b2) (w 0x8dc11c851280a7 0x194e060879e8c47 0x19a602e83790139 0x4143ac805b00fd)) (q (w 0x19b606080db01b2 0x7540d081b10319 0x1a742d7851483ab 0x2bc07446718ce6) (w 0xf8427d40af8292 0x6400b863a8ceb 0x5c00c85788c77 0x1c2a481d08cf3))) (q (q (w 0x1c42bd8498800f 0x136413541d188ea 0x5c007859a89b3 0x3c2cf45498032) (w 0x19e233ec019002e 0xfb438b4679801e 0x3c31d468187ca 0x1a1621784488c77)) (q (w 0x1a2628c855905f1 0x1a061b583670d01 0x16923b1c4d70eb9 0x18a400c800f002e) (w 0x19f6306867c8b4b 0x1dc626b82850eb9 0x143e1b6850f0ac5 0x1e7e146828f0a31)))) (q (q (q (w 0x3be01d803901dd 0xf2a2a4c6570a91 0x13ba3eec11107c2 0xb7c26447f7850a) (w 0xd6427547f985ba 0x4d427747fb86b6 0x154406b41358266 0x56414182c681af)) (q (w 0xd541ac84128ffb 0xec01c80f08fff 0x200e11a826c9003 0xb2a402c13d01d9) (w 0x1aac3ec480782d2 0x20261f084ee8fb3 0x6400780170bd1 0x564163480b8d5e))) (q (q (w 0x203e0b38518901b 0x1b42408c2a904bd 0x204e36686c10a02 0x113a40ac1670595) (w 0x13da40bc4610376 0x130c2244819893e 0x20760fc855c9037 0xa0c163812f04d9)) (q (w 0x11c623884c8825f 0x13ba40fc3e909d5 0xff41d048218516 0x8a41b987de9047) (w 0x8f411f85108453 0x32c0648514847b 0x157c1f88518847f 0xe0c1c286f486e7))))) (q (q (q (q (w 0x209626084ec8fbf 0x91210ec22f0439 0x54c0874245833a 0x56c16348278166) (w 0x9ca415c2891053 0x1344319411d823a 0x57c076482d8c3a 0x20c617a8444905f)) (q (w 0x3343d684c7072d 0x20d626184449067 0x1c5a41bc20f0385 0x115241cc4d309aa) (w 0xfac14d483b8942 0x284069483d87d2 0x112e0d3844a907f 0x1c5a420c15f0e11))) (q (q (w 0x21161468843851e 0x157a423c0990625 0x15c4120484988fa 0x188c05b82428ae3) (w 0x212e29585190a22 0x92412080bd0c45 0xfac1f18716909b 0x213e0b582ca87c7)) (q (w 0x20ac143816b0e2d 0x157a428c2c50596 0x13741a08853879e 0x133c26f485589be) (w 0x3c242cc3cf10af 0x131c1cc485b819a 0xf3c1ea853090bb 0x15a62b483f490bf)))) (q (q (q (w 0x144a430c2f50735 0x852431c55f0302 0x133426787170912 0x14a42a584df09c6) (w 0x133424084dc90cb 0xf542b0821510cf 0x14a42a58865079e 0x152e14382890a66)) (q (w 0xc52432c1911095 0x119c25c431580be 0x21c041841290d3 0x13dc0a884f8810f) (w 0x140427b486b8942 0x1274227486d87fa 0x1dce24e877290df 0x10f2438c1950a25))) (q (q (w 0x21d61208873898a 0x144443bc0b90485 0x21e60ca819d0c46 0x97243dc0610399) (w 0x7d4223487d8372 0x2e4289487f83f2 0x220e2a185189103 0x104404681410a31)) (q (w 0x872442c1f7082a 0x72c087810b0286 0x50c08548878372 0x37c0864889821e) (w 0x1f042aa82ea9117 0x90426084dc8aab 0x21223e0c199090a 0x212626e83d307b6)))))) (q (q (q (q (q (w 0x130411b87650a26 0x92412080b9017e 0x1d943118848911b 0xf4c42b48498982) (w 0x120c23e855f10af 0x90c05c85130b7a 0x22340ca819d1092 0x165431c863f0c9a)) (q (w 0xf6405d87ce8b7b 0x67405c819e9093 0xe9a447c7cf032a 0x1c8a448c0e1075e) (w 0x37c131489381b6 0x86c152807f04c7 0xf9420848958456 0x8cc382489787a2))) (q (q (w 0x226e0cc85709133 0x11f426e489d890a 0x12f4275489f899a 0x228617a83e9088a) (w 0x722451c4cb0f71 0x432049c1c50126 0x982452c1090052 0x17c0e648a78376)) (q (w 0xd8c1b084f680bf 0x22ae1f684ee9153 0x22b615584a509f1 0x13b2457c54f0ac1) (w 0x144a458c28d092e 0x206c1cc48b38322 0x22d60d181cc9037 0x22de0da82b904b9)))) (q (q (q (w 0x98245cc3d90829 0x20da45dc043008a 0xacc27c4837831e 0x22fe26584ea917b) (w 0x2306130814d04b9 0xfa43ae84bf0729 0xb9c17486f49187 0x116c21787aa918b)) (q (w 0x231e1b584128f57 0x23261b5816b0829 0x1a12465c0e30751 0x6cc227468588b6) (w 0x6d4157825c919b 0xa943f7807e919f 0xbf602382fc8fdf 0xe62468c29d04b9))) (q (q (w 0x52408e4835906a 0x116c21d411d84e6 0x67421e48d3885e 0xf7c00c48d585d2) (w 0x3a408648d787ba 0x20ba46cc07500b6 0x5ac28c48db819a 0x237616282cb0502)) (q (w 0xc0217fc04705fd 0x11c2b64301808e 0x36606080d88adb 0x19e231dc6410c75) (w 0x11843b946418bde 0x1dce28188ac8cf3 0x1f7a0a2c8bb0289 0xb642aa47df85ba))))) (q (q (q (q (w 0x1fa61ac87e88aab 0x8fa1b9c35906e5 0xd641f1423f8076 0x20f61ac883c87c7) (w 0x2312340c3590d01 0x118c44348ad85b2 0x22163ff8884910f 0xd7e1af836308a1)) (q (w 0x11e2336c0110cd9 0x23160eb848d093a 0x237e247848d1015 0x15ea3e5c1a10f95) (w 0x804275457b80e2 0x66412448e189de 0x9040ee84dc91c7 0x188a0eec23504e2))) (q (q (w 0xa4412848e5817e 0x23a611987ac91cf 0x1f2a475c4cb0eb9 0x154441f47cb8366) (w 0x1f363e684ee8aa3 0x23b646088cf00fd 0x239a477c76f0d65 0x118c1af48e78476)) (q (w 0x23c613e82c486bf 0x1dd215fc4e5057d 0x84c29548f3831e 0x124247ac5310422) (w 0x94247bc32b0642 0xb1247cc2330516 0x84c38b48fb84fe 0x23fe109854a91fb)))) (q (q (q (w 0x146c31480a104a9 0x15840ca819d0fea 0xf5412082430c76 0x227c26084d1099e) (w 0x140434f84dd09c6 0xcac1b0832106c6 0x19ac2d383530652 0xca446f847b11de)) (q (w 0x69c35588f70d46 0x22a435948ef8c1a 0x11ec47784dd0996 0x1aac47b832911be) (w 0x18ec3fa86b29153 0xc841b184d10996 0xc86194832b06c2 0x157a195c47b09ba))) (q (q (w 0x10e4271833d1102 0x67426784cd0df2 0x18343ba84dd032a 0x10bc33585a706a6) (w 0x1a9c195862908b2 0x237c23d88a906be 0x1aac47b86a30652 0xcae1d783a08653)) (q (w 0x1acc34f88a30d5d 0x8b425b85030a0e 0x1aac1ae83630cae 0x83c478435f8652) (w 0x140425b84fd0c77 0x1aac1ae836106c6 0x11f435143298652 0x604050819e86bb)))))))) (q (q (q (q (q (q (q (w 0x169c1a987370a7e 0x13fa32bc0230cd6 0x904314865704fa 0x133c26683210d66) (w 0x138c26f87d10eca 0xc861b083630f9e 0x76419083d90d3d 0x65437a43618c1a)) (q (w 0xd7418f80b906c7 0xd0433585a706a6 0xd761ae855e8c53 0xd4c31482410c46) (w 0x215c1a0866b0b4e 0xca4359876f03b2 0x19ac1a9835c8c53 0x18a4121862310ae))) (q (q (w 0x1dbc1a0866b0b4e 0x1a8a194c3290d66 0x2fc1244353833a 0xc841b0832906a6) (w 0xc861af860d03b2 0xc842f787c10d45 0x84c42743218c1a 0xd4e04687168653)) (q (w 0x1aba1aec28b0ded 0x36c13043218642 0xd86063839a86bf 0x138a2d3c8e50491) (w 0x60428a45ef87b6 0x183617a83948a2b 0x104a314c285058d 0x72a19bc411066e)))) (q (q (q (w 0xe3204ac0950136 0x68c0e3802b0052 0xae0ca819e8053 0xa7a03fc32100fd) (w 0xc84388409b8642 0x87e190821e853f 0x8620a2c3210289 0xc843a842198642)) (q (w 0x19ae19087568caf 0xaea34fc3210ec1 0xc8404b42bb8642 0xa9619082a4812f) (w 0x19b200cc3210031 0xc8400b466d8642 0x3e190800e802f 0x221a10ec3210439))) (q (q (w 0xc843f746a38642 0x1aae19088948d4f 0x1caa357c32111ad 0xc8447646b38642) (w 0x1c4637383f68643 0x96a395c27d0e69 0x212a39ac1a704fa 0x11412d475183ee)) (q (w 0x642b947578086 0x1fbe177838c8ec3 0x213e00b801905c1 0x3c00b80190b15) (w 0x5c17183a09103 0xf7c1d586af001e 0x99615982648d5f 0x221e366845f0d29))))) (q (q (q (q (w 0x113a357c3dd0d5d 0x21b22b6c4550ada 0x11b440e486d8942 0x25c01881c2903b) (w 0x225602b88a50216 0x43a454c05d00fd 0xaec32b405180a2 0x6ec22948d79176)) (q (w 0x23b610e86e891cb 0x3c00b80190b01 0x23c600b85ce91df 0x1bba47bc40309ed) (w 0x3843a946ef88c6 0x5cc0b6807e8ea7 0x24060dc86aa82db 0x23c2481c1b904b5))) (q (q (w 0x17ca478c00f0032 0x23b433049058332 0xc24183804c920f 0x30c3a085829213) (w 0xbfc03087230216 0x160e07083af1122 0x13aa485c5010da5 0x114a486c8e10aba)) (q (w 0x1932487c1b908c6 0x902488c6bd0ee2 0xd5c34445a78b4e 0x34c05482428d13) (w 0xa3c41440a9907e 0x21de11c8876907f 0x244e0aa81610a31 0xb120b1c163118d)))) (q (q (q (w 0x11940e5820f0f1e 0x191a463c1b900c2 0x1e3c16349158b7a 0x245e0dc81650f1f) (w 0x1b1248cc7710c1d 0x231c1d782fd121e 0x3fc48348c7922e 0x6e413088bb1182)) (q (w 0x82c2b648c7918e 0x22a602088a8920f 0xe6a487c2130595 0x34a48dc03b007e) (w 0xfa41ca491d8a72 0x247e16d82dd0cde 0x248632484d70fed 0x230a491c7790209))) (q (q (w 0x2464300492585ea 0x15cc492858a9233 0x16c03f82b10e66 0x248c3ac804100ae) (w 0x58c19b8842924b 0x125424b88c30f8a 0xbd422e81651142 0x181430586090c1e)) (q (w 0x12542b048438b1a 0x20e4299889709d6 0x225e19b87ff0b56 0x14dc1b680d310c1) (w 0x246c299879f0ace 0xb1c147828d112e 0x1ffc0408413066e 0x19b406c815300fe)))))) (q (q (q (q (q (w 0x92c0758011013e 0xf5c3d84567923e 0x90c34080bf082a 0x69c22384c50866) (w 0x9f414684e904b6 0x11740b28877058e 0x183c2d5866f0d1a 0xf941ac83af0d72)) (q (w 0xe5c321468187d2 0x190a450c4bf09ae 0x13bc142863d10c2 0x225a450c9211142) (w 0x58c41f82c7051a 0xd4a44bc68d02ca 0x12541658413066e 0x13ac4588165051e))) (q (q (w 0x12fc1c1835709de 0x225c48d83970736 0x22cc10a4353923e 0x90c120854d017e) (w 0x131c146879f00e2 0xe5c41f82c702c6 0x1ae40b288770596 0x16dc33d86a50d26)) (q (w 0x14721a9c3530c2a 0xd041e787fb092a 0x1f4426588bf0152 0x247c488883f0ede) (w 0x147645089211232 0x24942a6c27d04bd 0xbd442a86969143 0x207c3fd8395092a)))) (q (q (q (w 0x2cc12184c1098e 0x225c05485371142 0x210c2b3891f107e 0x2a63ac824b01d6) (w 0xd4c05488a30da9 0x2a612580eb0a3a 0x147646383af0d02 0xfa429bc8a30d79)) (q (w 0x147406380e106a6 0x112228ec8c70776 0x12fc26184ef0e6a 0x117417a8567872a) (w 0xebc32c83bb0caa 0x1a0628e88c70cbe 0x19641dd88610ca9 0x197c34080c701c2))) (q (q (w 0x1962340c51d118e 0x147434083e9075e 0x1a060d387aa8a3b 0x1cd628885410359) (w 0x131411b88b10892 0x92412080bf0982 0x112c12d484390ee 0x19c2225c27d09d2)) (q (w 0x1ec4224887f0302 0xc2c1848335004e 0x54c0b081050092 0x210c22582c7058a) (w 0x21dc2b383ef07e6 0x92c347845d05ea 0x1ad42d786730d3a 0x20dc16241618776))))) (q (q (q (q (w 0x181c22588430362 0xbd406180c10ace 0x19cc125868f08ba 0x58408086b50b5e) (w 0x1fc3e386c48203 0x16c40d887330562 0xeec08041618eb2 0x70a080c6c3075e)) (q (w 0x1b140d3821d0e0e 0xe6426384c30892 0x16c4347845d05ea 0x3fc1dd86b50c22) (w 0x40406380e101be 0x196c46386c30c22 0x6d40e141018a3a 0x20de10e86da8a3b))) (q (q (w 0x70c10b822300fd 0x2841cc48618342 0xfac2a84897870a 0x90c1ca8399017e) (w 0x112426284c3086a 0xb1c13e825b034e 0x92c075816510ee 0xbd422e86870b86)) (q (w 0x171441b81c28aa3 0x130c22481a70e0e 0x37c07f8399098e 0x1a6417a845d018e) (w 0x1a642a886d70776 0xebc35f86d70776 0x40433286c9118e 0x17162ba849a8aa3)))) (q (q (q (w 0x40608085510c35 0x15522a8c08d0825 0xfa41cb4707867e 0x4240488144906f) (w 0xe5a450c0e10216 0xd842b348bf827a 0xfa41b0c45d05ea 0x230e3aa87388acf)) (q (w 0x230a463c0c10b15 0x184233821d00b2 0x1d0444a82e29187 0x3843c887951206) (w 0x30c2cd48958372 0x246645186189223 0x248639180c305c5 0x1e443a082ff00c2))) (q (q (w 0x249608080e11142 0x1e82493c54d0ded 0x5f420983370102 0x90c059810f02a6) (w 0xe6c18184c706ae 0x31c06f8353072e 0x1bdc146828f124e 0x14dc1f489191236)) (q (w 0x2a406383528f43 0x14dc1f487a100c2 0x2a648b8101124a 0x2a41a9c8a30cc5) (w 0x1c040b086448153 0x1e86430890482c3 0x112c3bcc7790219 0x90c41382c68897))))))) (q (q (q (q (q (q (w 0xe6441a84c709d2 0xbd422e844b018e 0x1254431444b86c2 0x9c3d884450892) (w 0x124184830b066a 0xd8442183ef0896 0x21dc125845d05ea 0x30c0b08606866b)) (q (w 0x18408587230166 0x112e46186c482c3 0xbfc19a88910d69 0x16bc339869d0d1e) (w 0xc0422543358d86 0x58407080db01be 0x196c2d88101066a 0x1e220b0c0a90c22))) (q (q (w 0x37c303807f120e 0x15c02d826101b6 0x181a19ac1b90b62 0x2cc06182490f42) (w 0x37c3c78153021e 0x196c360826101b6 0x16c444a83350372 0x404054861102c2)) (q (w 0x137c42f852a8153 0x66443a416190ce 0x97434086d0866b 0x224435f82c704fa) (w 0x1b5c0b2869905fe 0x22843a089208897 0x184340c0e11122 0x2643cb83188e47)))) (q (q (q (w 0x184087888902fa 0x15fc0c7873c82fb 0x2cc06080c30492 0xc04165820f02fa) (w 0x59422580610e46 0x1994080861b0d92 0x6e43c741018152 0x199436481650202)) (q (w 0x69c22840a98152 0x2242a841018926 0xec01e825682fb 0x7e441282508897) (w 0xda4299455183ea 0xda624c855d0afa 0x1c8e34184cb0ff1 0x244239ec7cd0a7d))) (q (q (w 0x644120478f8182 0xca429547978c46 0x23420a43298a22 0x1ea622c87a88f43) (w 0x19a3d8c0570215 0x4ac05f833b03be 0x14f429381150252 0x2342d3852f0a52)) (q (w 0x169a033c415110a 0x456295851910f2 0x18ca094c28b058d 0x2a41ae833b9146) (w 0x2fc338435386a6 0x6040fa81550112 0xb1416382430142 0xa2c3d7853f11f2))))) (q (q (q (q (w 0x63c3d7435d8466 0x2a41ae862a8a4f 0x71a1aec3530cb6 0x13b229ec1a10366) (w 0xa2c26488f90882 0xe443e144418466 0x132c14584410a7e 0xd4c1ae86108883)) (q (w 0x2240fa851486a7 0xd7616282c70e6e 0xd72194c1910651 0x286011853f0142) (w 0x59443b80670595 0x219c47e885086bb 0xa1c1ae45159056 0x1d0c26f80a1099e))) (q (q (w 0x170c121882b0f5e 0x1b2411986b10d0e 0x18d436486dd07b2 0x186c1a986650152) (w 0x23d442840a986a6 0x8442543539056 0x219c47e435d810a 0x19c60fe84468ccb)) (q (w 0x1b26460821d0385 0xe92413c47d09b5 0x844332484381c6 0x16c0ba810e8ccb) (w 0x1112428c7570cae 0x1c8216fc2db05be 0x214185472188ce 0x1c8639086d290bf)))) (q (q (q (w 0x1fa431c05b021d 0x17e233821d00be 0x87402f81b50389 0x6140d7405f88ce) (w 0x203a44ac26b10f3 0x3c3b0480f82b2 0x85c03f4761802e 0x23d611e82529187)) (q (w 0x70a47ec2390485 0x5cc3f5490580b6 0x1a2601f86888fd7 0xc82430c01310c1) (w 0x22ec36443219176 0xda61ad83688d93 0x772033c1f700cd 0x65c19441dd89a2))) (q (q (w 0x135c44a88e68653 0x20943d648958476 0x1af407085da904b 0x241e24184389177) (w 0x225424c85470af9 0x1dac27681ff08ea 0x112244ac23b11ce 0x21ca01fc03f007a)) (q (w 0x142439c24105ca 0x30c00d40518186 0x245e28b891c91cf 0x1fba48dc03305c1) (w 0x40412b47ef8186 0xe52080c0cd104a 0x1eb2412c3bf0706 0x1f343b3485d90ba)))))) (q (q (q (q (q (w 0x33442e47cd89ae 0x11b4219844490bb 0x95e0d382568867 0x2476294856306dd) (w 0x120624484810ac1 0x1f441a083bf1039 0x12c185481d8ede 0x20ce1f488329243)) (q (w 0x173a492c5bd0c01 0x144a493c0110012 0x21437647978f2e 0x1fec26586ac9253) (w 0x8542ce88ae8ff7 0x24a407948af8dda 0x24ae24184e29253 0x1c5a496c48909c5))) (q (q (w 0x19964338665102a 0x22fa099c1331009 0x128427f48058282 0x13e042804e902b) (w 0x18c2497c27f0c65 0xacc12e49318a02 0xec628083b09267 0x8c249ac40509f5)) (q (w 0x674438423186f2 0x1ebc0cb884a90e3 0x208e1d58822926f 0x24de3d78191126d) (w 0x234e242819911a5 0x19fc35485bb11fd 0x2dc3cb4939900e 0x14fa311c6230486)))) (q (q (q (w 0x6e441d453f818e 0x31c1f0839a9277 0x24c46181c4927b 0x230e05d86f88127) (w 0xb2c109854b0dfd 0x1ff40b0493f82d2 0xec443682fe82c3 0xff441188190d5e)) (q (w 0x57439582c68763 0x1cae10882c48d5f 0xfd41cb486d850e 0xe5a1fac4bf099e) (w 0x13742408383077e 0x14cc2b583f509be 0x250606683f58a5e 0x21414382890dd9))) (q (q (w 0x250e07882cb058e 0x19fc35489410d75 0xb1c10982890b76 0x574318886d0596) (w 0x24da4a0c40d09ca 0x84c10882c70512 0x19bc30789458596 0xe624a3c5ab0d36)) (q (w 0xe6a4a4c2db05ba 0xfd61fa835706b2 0xb1c40082891292 0x33416582130422) (w 0x251e20684e5128e 0x19bc307886d126d 0x1e0a4a5c5ab0d36 0x21b41fa858d0466))))) (q (q (q (q (w 0x59c4a580cd1292 0x1034272894702b2 0x188c0cb884c8f07 0x17fc3e0862c8c47) (w 0x59c4a147838f06 0xa1c14481811096 0x2f447482550f5e 0x17c411980cd0486)) (q (w 0x179c2f685e10bbe 0x1abe35787830b12 0x6a41cc83850a25 0x69c41d86d505ea) (w 0x8f4181825505fa 0xa2428c852b009e 0x1b641098211003e 0xb2c07880ed058e))) (q (q (w 0x3342df86830d5a 0xec436c404f8d7a 0x1ebc14388648353 0x59c12180bd11d2) (w 0x6a435e804f02b2 0x17ec31986190466 0x1abc35686830b7e 0x19ec352893e809f)) (q (w 0x19d40be41598d86 0x1bfc403827d0a96 0x17cc2f685e70b12 0x1aa447f86c48353) (w 0x19d640082cb0cfe 0x1844339869d1289 0x11741b646af9002 0x152c29482df0ac6)))) (q (q (q (w 0x1abc3ff83370826 0x200416581590426 0x24da0acc28910da 0x1844339869d0b5e) (w 0x5640b382df82d2 0x13ec24984a107c2 0x21b413e828909f2 0xdb6311880e82b3)) (q (w 0xb1c30886730d3a 0x188e43686ff0896 0xdb20acc1a902b2 0x1844339869d0b5e) (w 0x188c14389390cea 0x56602781590352 0xfd20b3c167121d 0x19cc2d786b5019a))) (q (q (w 0xb74373866e8353 0x1ffc400893f05b6 0xa2440642dd82d2 0x59c16e81a886db) (w 0x250a0d4c36d10da 0x17c42f980cd02d2 0xb760d485890bda 0x99c14d81410e11)) (q (w 0xfd6313859109ca 0xfd430e882d02c1 0x5a431385910c42 0x1bfc40382110426) (w 0x5642f081618c56 0xca43d74159809e 0x90c10880b706da 0x1ab430c82330596))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c0b485bf0d06 0x13c0ac85fb0c66 0x60403281e2809f 0x19942408255030a) (w 0x14cc42b823d0a22 0x1aa400f80b50a56 0x200407880ed0cfe 0x5741b6886d02ce)) (q (w 0xeac1fe83a5018e 0x15ec24d401f8a02 0x205417f415986b6 0x21243024185873a) (w 0x1abc40087ff127e 0x188c143828905be 0x7e027801f02ce 0x17e20f1c33d0871))) (q (q (w 0xeb40c242df8a02 0x5f41f083a50752 0x250c13e854b018e 0x17cc0b482cb0dfe) (w 0x179c2f682df0a16 0x13c161801f0b12 0x6a42808940803f 0x61600f804f09ca)) (q (w 0x61427282df05b9 0x58200fc04f003e 0x13c00f85e11262 0xbd422e8448803f) (w 0x5d40b680a8809f 0x7cc0ed86ec82c3 0x1374135812f058a 0x50c073418589a2)))) (q (q (q (w 0x191c24284e281cf 0x6a626f84d10bc6 0x76e44f88670be9 0xb761bd88090855) (w 0xa6c16d856b0e21 0x50404687170a5e 0x1ffc19c84bf099a 0x138c26f8841082a)) (q (w 0x7dc40087bb10ae 0x5a41ec87d1100e 0xca60d8886085bf 0x1a220f2c1e504e5) (w 0xe761cb839501a2 0xea619283310921 0xa4c13581fb09d9 0x9743e382ba83f7))) (q (q (w 0xfd61ea855e8527 0x13ba285c86709c6 0x4ee14a826d0276 0x137c1a08433063d) (w 0xfa41cd429589ba 0x13b440e82c48867 0xa142b5c4cb0f86 0x188e26688268af7)) (q (w 0x19960c781990e7d 0x1f3233ac0bb11b5 0x8c42546898522 0xbbc176884e8d5f) (w 0x60c05180068dcf 0x1dac13684ed08ea 0x352003c1fb0046 0x35612a8251027a))))) (q (q (q (q (w 0xe0c3ef88ad120d 0x60e26488d5070a 0x2a206ec0dd074d 0x9561d0877d0806) (w 0x1a0603083af0d01 0x137c2668857111d 0x132237fc4e3090a 0x2dc47e47118782)) (q (w 0x45429d80f2816f 0x213229dc0bb02ba 0xd74079473f90e2 0xa3c14682370492) (w 0x2ec37e82430596 0x220c43c435d82ba 0x9ac09781f50112 0x8ec47d82c704a2))) (q (q (w 0x16dc3bec4d104fe 0x241446b47838d4a 0xb7c37b47c78362 0x192415186d685bf) (w 0x156a3e6c4d10996 0x135c38c455b88f6 0x133c1e784da8e33 0x21dc42b8066900f)) (q (w 0x1e640b286f707b2 0x19ec2db86d50f06 0x19e30a882b0d4a 0x4f404280210ea1) (w 0x3b407982c70596 0x90c11b824902d2 0x20f438486d482d3 0x235c2c180810d72)))) (q (q (q (w 0x19c31782670b6e 0x1e6437b81f702ca 0x99e3dd86d480cf 0x5a2033c0670c92) (w 0x1b5c03385d70176 0x1854352867b0b6e 0x2a41ae85d680cf 0x19ec2db806709ca)) (q (w 0x1854161840d0d4a 0x2434182876c80cf 0x104c37083370866 0x238414c8157027a) (w 0xfa40b1875d103e 0x55c26586d482af 0x16dc2c186b904ce 0x19c12586a50cf6))) (q (q (w 0x55e365869308be 0x58e281877f11ad 0x5a60f4802f0349 0x19a403f83bb1115) (w 0x1d54397816d02d2 0x8b40308467039a 0x55c2dc80670cbe 0x19c32f81630dae)) (q (w 0x5a6059824682af 0x7ec09d81d109d9 0x9f435285b704d6 0x8d42dc82a50102) (w 0xa7432484d70c2a 0x197c0ab82a90dae 0x212430a413b80ce 0x4ee36a813b0bae)))))) (q (q (q (q (q (w 0x17dc3dd82750c91 0x19c32f86cb0e0a 0x4ec31786150466 0xf8438c40678daa) (w 0x55e1da87da8277 0x1cc20e8c8710abd 0x235a07ec16d01fa 0x19c36941e980b6)) (q (w 0x20e041830a80cf 0x7ee1c3838b021d 0x5b2003c4d7000d 0x18407081570e62) (w 0x91e26e86d482af 0x67437a83d30f9d 0x2dc1218249046e 0x99e05d847d0906))) (q (q (w 0x1a9433d85b7048e 0x91e36a86150bae 0x175c12384c10f45 0x14ea123c6cb0c2a) (w 0x1bf40fb84c7100a 0x9ae05d870d0486 0x1b5433d856b0dad 0x9f403386c31216)) (q (w 0x1f3c0598850866f 0x1b5412380670d86 0x227c0e843878c2a 0x215c1ed86cb111a) (w 0x16dc43b83b9070e 0x19c36186a50cf6 0xe1e30a86d5048e 0x1bfc0ca83db0de9)))) (q (q (q (w 0x1be43d780bf0172 0x16dc1c5c89f10ae 0x1b5430a86a50cf6 0xe1c31784338d96) (w 0xee416e86d2870f 0xa7c03f84cb066e 0xacc15782b10dae 0xe1c13e84330c5e)) (q (w 0x91c03386c30b72 0xc04390429f8daa 0x1843c1862f0d02 0xee436a829f0c92) (w 0xb7612380670d86 0x1bec0ca84370305 0x13742c1847d0d72 0x16dc3c1845f0c5e))) (q (q (w 0x185411a82470d4a 0x1b5414f864909a2 0x60e36582dd0d26 0x91c03383b90d85) (w 0x18bc44a86d6853f 0xb5413e82a50cd6 0x60c32f81770b72 0xb7603386c3048e)) (q (w 0x8b416a87cd09bd 0x141c36a824702ee 0xf340c1865f0da6 0x192219bc0670d86) (w 0xb543e6809b05ba 0xdec36a85b9045a 0x141c19b829f0ef6 0x1b0c0c1865f02ee))))) (q (q (q (q (w 0x19e369824700ce 0x1de20c1c7570b25 0x91e02080430772 0x91c14fc6fd124d) (w 0x2a414f42478026 0x44004859b048e 0x60c13e829d0026 0x1cc03d859704ca)) (q (w 0x164c021804500f2 0x70c31d825a80e7 0x1cc02086fb031e 0x1142c980430b1e) (w 0x1d740bb85b080f3 0x10c12180b3020a 0x1e42cd40418082 0x1e600980110012))) (q (q (w 0x161c44880410b59 0x9f42c780470f46 0x164c021804504b6 0x135c03c858f046a) (w 0xaa43ab404180e6 0x4403c80410afe 0x262c980130012 0x10e2008c0bd0489)) (q (w 0xb1a009c775004e 0xe2c2da40418262 0x16842d480370b82 0x12da004c0090b1e) (w 0x1ba40334037845a 0x11621f82fe8087 0xc02023c43f08d1 0x12840334073887e)))) (q (q (q (w 0x1ee21f86de80f3 0x19a05ec43f094d 0x114c0334131889a 0x91622780668307) (w 0x19a123c45100cd 0x10fc254429f88aa 0xbfe230806685bb 0x19a180c46500cd)) (q (w 0x6e4033433788c6 0xe1e24e80668373 0x19a219c4a300cd 0x6ec03342fb85f6) (w 0x6ce0d980668377 0x19a0dbc1b700cd 0x1ef4033443f8e92 0x113e3bb8066889b))) (q (q (w 0x19a228c7e500cd 0x205c03344538f92 0x1186435806688ab 0x19a231c74d00cd) (w 0x19e4033446590de 0x1276351806688d3 0x19a250c7cb00cd 0x15b403344a3918a)) (q (w 0x12a64728066894f 0x19a29dc90300cd 0x1bbc033456d91da 0x161e48080668b07) (w 0x19a2c7c8a700cd 0x21f4033453d8a7a 0x165e46680668b27 0x19a080c10100cd))))))) (q (q (q (q (q (q (w 0xcdc22740679276 0x119c1bc8314889f 0x1604133876e862b 0xccc16b85e90b3e) (w 0x133c01543798aa6 0x137c27182410022 0x227c05b87c10eca 0xae07580c48023)) (q (w 0x181c411826b0b15 0x154c19982d705c6 0xfd41bc85810afe 0x160439f889f0aa6) (w 0x31616b8333016e 0x13dc10c8419096d 0x209417a807908c2 0xedc280858b0ae6))) (q (q (w 0x181c23d801b1046 0x31426783cf09ba 0xe342c087c10af2 0xb8c1bc857f0056) (w 0xae00483cd05c2 0xccc16b80110b01 0x17a42cf802b0aa6 0xae05d882e8023)) (q (w 0x1042062c3ad0741 0x35a09ac3ed026a 0xa0439540d78076 0x64412187fd0d5e) (w 0x59e0b382350482 0x1aca135c3d909c5 0x2403f42818012 0x26e004809a80ff)))) (q (q (q (w 0x86210fc009043d 0x2432b42198012 0xde6004866a8667 0xaea1e7c0090d3d) (w 0x2404b42bb8012 0xa9600482a4812f 0xcba191c0090645 0x2439c432f8012)) (q (w 0xcb6004832c87db 0x46a170c00905c1 0x2410e411b8012 0xfd6004849c843b) (w 0x1aaa20cc0090d4d 0x242b644618012 0x5b6004816c893b 0x17a2b6c0090b0d))) (q (q (w 0x24049405f8012 0x161e004891a8127 0x1b9a149c0090525 0x240b045a18012) (w 0x3f600480fc82c3 0x1f5a004c00902ad 0x3343b341578456 0x10602080a08457)) (q (w 0xa02050c0df00fd 0x58a131c2d104c6 0xa9416a41638552 0x164c02d82a485a3) (w 0xa0c0aa82c68b53 0x16c63d7862a8b5b 0x16d634080451121 0x4322dbc16d0219))))) (q (q (q (q (w 0x24d403f45b980b6 0xcdc12345c186f2 0x17de03c84f68baf 0x13e206ec2fb01b9) (w 0xd1c18d461580f2 0x80424d434b8696 0x17cc3e086c08c5f 0x11643c045f38d8e)) (q (w 0xbf231dc4850332 0x1926033849d00c2 0x218a32bc05b0399 0x17cc308465f82e6) (w 0x19a6145856a8be7 0x90c260826709b9 0x4f4494466b8176 0x76416582c703ee))) (q (q (w 0x16bc34e80ed0be6 0x4f60ae86110176 0x90c12080b910e1 0x157c30886730b5e) (w 0xd0434e8673113e 0x215c26884df09ba 0x184233cc6450d8e 0x19143608679046a)) (q (w 0x19ee233887a8cf3 0x16c4349c0db0eb5 0x63c0d081a30c0e 0x174c05486790be6) (w 0xe2a2d8c2c3027a 0x1b1c34e86730b5e 0x69c3d586b48c0f 0xacc499878d0b26)))) (q (q (q (w 0x19ec34786070c56 0x17cc11286790b62 0xb0c09e85d30152 0x10412940a98d82) (w 0x10611987af0486 0x2a636280a90c21 0x17cc05482750cb5 0x1bec42b83628153)) (q (w 0x120c23e80bf0172 0x8d426884dd0486 0x1b1c34e86730b5e 0x1b0430880a90c8a) (w 0x4f62d480428153 0x5b40da80fb0e61 0x88c10b807e81f7 0x7460e8831e8447))) (q (q (w 0xa621b1c1331155 0xfa43ae808711c2 0x8dc010836301ae 0x3cc12486f90982) (w 0x1e9405d815f0486 0xf8a010c0b70056 0xae20a8411011a 0x1ffc44283d510a5)) (q (w 0xd5c1ad8444816f 0xa66350845902bf 0xa6614c842f0d41 0x57a092c1250485) (w 0x103a1adc3950986 0x1ffc1ac8355024a 0x1fd41cf8264824b 0x189c34d81b900ce)))))) (q (q (q (q (q (w 0x8d411983950c7e 0x1e41ac8357098e 0x1aa435881250532 0x14041d841258ff6) (w 0x99417e844c84cb 0x1aa419b87fb0d62 0x49405483030532 0x60e17d8182824b)) (q (w 0x6400b800f0aa5 0xd8e1db80a884cb 0x2a21cfc5050151 0x141c05443b18772) (w 0xee620d80a8876f 0x2a21f1c5010151 0xdc405443df87be 0xff61fe80a886e3))) (q (q (w 0x2a21fdc3fb0151 0x107405444018802 0xffe1ff80a88837 0x2a220bc4170151) (w 0xddc054437586ea 0x107620f80a886ef 0x2a21bdc37b0151 0xef4054441f8842)) (q (w 0xece1d980a8877b 0x2a21d5c3ab0151 0xf74054417782ee 0xfe61fc80a887bb) (w 0x2a20b8c1710151 0x5e4054416f82de 0x5d60ba80a882f3 0x2a2210c42d0151)))) (q (q (q (w 0x109c05444238846 0x10a621480a8884f 0x2a2212c4250151 0x103420340a98856) (w 0x10262068408880f 0xe021bec40d06f9 0x10341bf4381881a 0x1036206850886ff)) (q (w 0x582215c3bb0fdd 0x5cc0ab416180ee 0x3761da80dc82af 0x1082216c03d0e69) (w 0x12e2226c3bd02ee 0x10ce03f821f0866 0x108c210814702f2 0xc5c1a2800e8a03))) (q (q (w 0x6cc0c145058632 0x141e1ba84ba8367 0xd6e1ac835706b5 0x108a284c3fd1031) (w 0x1ac204cc4270132 0x117c1ad45538ff6 0x1ac4033862686b7 0xd6c1cd87fb019a)) (q (w 0x174434582fd0d42 0xeac1d883630d36 0x19e354835906ae 0xd5e1b883df0845) (w 0xd6e34581250c15 0xe1c04b84fd0aa5 0x2a41ee82650faa 0xd6c17f83750846))))) (q (q (q (q (w 0x19e354806706ae 0x19c22c842f02bd 0x5dc08440678d42 0x11a42d0831082bf) (w 0xdd41b183f905f6 0x10043a386b084cb 0x8942f686ad043a 0xd6c228855286b7)) (q (w 0xa6434586a906ea 0x1a84033860b024a 0x1ac41f186a880cf 0x1baa033c0670ff6) (w 0x1ab4033835906aa 0x1314126804e80cf 0xec09b8916824b 0x9361b88420826f))) (q (q (w 0x67a14cc0670535 0x19c28c419f80ce 0xd56033855e8537 0x1c21acc0670a51) (w 0x19c295407180ce 0x1146033852e86b7 0x158228cc0670a65 0x19c298452980ce)) (q (w 0xc7e033831e8a57 0x1e7a297c0670e2d 0x19c11f453180ce 0x14ce03387de847f) (w 0x21522a5c0670a95 0x19c446455380ce 0x158603388ac8abf 0x244a2d4c06711b9)))) (q (q (q (w 0x19c41c45af80ce 0x145603385148b63 0x1bb21a9c06706a5 0x19c08a45d180ce) (w 0x174e0338844822b 0x22ba2f6c0671239 0x19c37a45f380ce 0x120603384808c0f)) (q (w 0x143a0c2c0670309 0x19c14a450f80ce 0x142e033850a852b 0x1df20b3c06702cd) (w 0x19c1ae460b80ce 0x99e033826686bb 0xe2a308c0670cd5 0x19c020438b80ce))) (q (q (w 0x74603381d08083 0xd52010c0670041 0x992033c2eb0aae 0x31617d80c505fe) (w 0xedc0bc81710865 0xbae1e4840884cb 0x43402e82a50f19 0xc7a02ec0e102ee)) (q (w 0x1262204c34108da 0x29c12144338aee 0x21c421b82390992 0x155e10e84b88933) (w 0x141a313c3fd09f5 0x2240c2450788ce 0x8ec13f88fb058e 0x18ae26884e0830b)))))))) (q (q (q (q (q (q (q (w 0xc6231fc37b0151 0x12143ba464586ea 0x5c40bc807e8cb7 0x86610c84b682e3) (w 0xe62141c2831051 0x195c03f40cf819e 0x17de1fd85f68caf 0x10a2335c28b0df9)) (q (w 0x1ee41e6837b1012 0x20c2339c4cb09be 0x87425b467988ba 0x1a3e0cb87968d17) (w 0x9e01380250491 0x1712315c4850c55 0x7fc0ac45c58a56 0xcdc0dc84648d37))) (q (q (w 0x1a760b0807e88cb 0x1a7e23383750635 0x106615287e10831 0xae26f84cd0055) (w 0x11be237846d0cf1 0x17741dd806107e9 0x8cc05980bb0c6a 0x117c34c82410492)) (q (w 0x18d636d87810eea 0x1b42350c0610d31 0x1840e6818f0abe 0x89423386870b86) (w 0x99c26e46a38bfa 0x2ec12184c10da2 0x1a1c2e186a30bba 0x664242863484cf)))) (q (q (q (w 0x1b740ec82668bbb 0x10e405c856084cf 0x12f426684cf0486 0x1a8e22f84dd0982) (w 0x1a8c34c82670db5 0x1b742e18635032a 0x215c43b81d084cf 0x157c0e8c48308fa)) (q (w 0x17742fe82670c6b 0x99e36e86870b86 0x2e419e85610aa9 0x133c121843909c6) (w 0x137426084bd099a 0x17760dc88d08ac3 0xb52351c28b0081 0x10ca352c3b702ee))) (q (q (w 0x134c1ca82f90ab2 0xfa43ae84f1097e 0x10ce045840e85f3 0x21c186833d0ab9) (w 0xbcc123845705f2 0xda420781a70926 0x7fc25f83950886 0x1b8c068876904a2)) (q (w 0xe3c48f84f109a6 0xfa43ae84d50896 0x13400081ae810f 0x147c2a2833d061a) (w 0xd64038839d0b62 0xda422b840f010e 0x7fc1798443048e 0x124c1288395034e))))) (q (q (q (q (w 0x34425f84d509a6 0x1b8c3ae84f10ed2 0xfa41c7844b123e 0xeec08740019066) (w 0x10cc208408780c2 0x9461e6855a835f 0x1b3a10dc21b02d9 0x193413a85fb0e0a)) (q (w 0x4148828b0cc6 0x645189190466 0xbe61b183750841 0x239a186c5130b5d) (w 0x1ec25043598182 0x1ed21b4c10706b2 0x10fc0638183034e 0xeb422b807b110e))) (q (q (w 0x7d42e84183910e 0xd8c33a85d8872b 0x60c35d88870776 0x3a40a68272873b) (w 0x1f641b481d7015e 0x1a41c083dd083e 0xbbc1a580350636 0xd622b800b0856)) (q (w 0x1cdc06882870535 0x6dc03f80810f6a 0x36411181c7034e 0x63c43880350036) (w 0x1be412080b30172 0x128446185d900c2 0x8cc33f85bb0496 0x1ec22b86cd0bf2)))) (q (q (q (w 0xe740c186bb110e 0x1e2c29f8106806b 0x1e6c0e340af841e 0x115c1198061015e) (w 0x63c38080b304fe 0x23a42ec40af8df6 0xd4325827f015e 0x221c0c186bb073a)) (q (w 0x6740e88560806b 0x1b6412080af832a 0x19fc2dd86cd006a 0x84414d40358466) (w 0xf3c31341078426 0x7460ba807e8307 0x64428981070b51 0x9ea139c6fb0506))) (q (q (w 0xd601a82c303b2 0x224c0d181a10035 0x115c03d806108c6 0x2be057855e80f7) (w 0x16ec2fc807b0d9a 0x1ee01a86310cfe 0x1b6c0dc89330c95 0x1f4c3a3863b0de2)) (q (w 0xd4318807b0d9a 0x221c44e80ae806b 0xd433f85bb0d9a 0x1ee0b7807e806b) (w 0x65c303427b82ea 0x1844366427f90ce 0x16ec33f80350bb2 0xa0e0998298806b)))))) (q (q (q (q (q (w 0x1e1201ac0350db1 0x124c253434b8372 0xaa436d84d709da 0x192c1a5859304fa) (w 0xb421a5c1b90bba 0xda60e180fb00b6 0x4f62b6813d0695 0xd2e35283bd008d)) (q (w 0xe621cec0c30bd1 0x103e17a804f0986 0x107e06388bb0d2e 0x162c2b985670afd) (w 0x10fe167825e8867 0x1afa221c0c10865 0x159c368444b9146 0x1d1c2f544a78f56))) (q (q (w 0x112c25386910d32 0x1f5c2198069083e 0x11c03f87f30962 0x69c0da81b10696) (w 0x37c07f81c3039a 0x3f4075843f01b6 0xb3c3c682d3027a 0x224422140698776)) (q (w 0x3fe06180fd808a 0x1a5c2b383b70db1 0x16c152833285a7 0x98e13181c30667) (w 0x5b432f80a10211 0x14c25886ba8697 0x1fc2c581cd005a 0x37c07080f70502)))) (q (q (q (w 0xd2c0b681b101b6 0x107e0348263036a 0x229402d8419118d 0x5b40d8841f021a) (w 0x1a413181b50696 0x10fe061858a883f 0x6c42b383b706b1 0x1a420f813d0696)) (q (w 0x15ca221c263036a 0x229403084430182 0xd2c0b681b1021a 0x110e0348263036a) (w 0xc8c2b983150fb1 0x1cc170832f065a 0x6c409e80c3071e 0x1a41a580db083e))) (q (q (w 0x6d422180df00fe 0xbd440d432f84c6 0x73422b832f0897 0x31c06f80f70502) (w 0xd2c0d3841f0886 0x4f40348263036a 0x2294060857e839b 0x69c20780c71022)) (q (w 0x6d41a5816d0362 0x73409e806904c6 0x2044350810c865f 0x6c433d8358883f) (w 0xcbc20f80df0502 0x6d41a5816d039a 0x15ca1acc06904c6 0x107c06d83590186))))) (q (q (q (q (w 0xd2c0b681b1065e 0x7340348263036a 0x140c3c886ba865f 0x3842dc84188697) (w 0xcbc1a586be86b3 0x5b41ac8073039a 0x4f40348263036a 0x736445828080d3)) (q (w 0x1a446b82a90efd 0x7360e682d484c7 0x1faa07dc21b01f5 0x6c4152825901fe) (w 0x1b6c116836905aa 0x3ec1318069027a 0x8b43f582d08437 0x159c219869501b6))) (q (q (w 0x3ec1318069027a 0x1fa10dc38f0436 0xcbe06f82590efe 0x3fc10d8057020a) (w 0x98c09e81b50362 0xda210dc06901f6 0xcba1a5c06908c2 0xcbe1a581b500d2)) (q (w 0x43210dc21b0695 0x3ec10d80610776 0xef4086421b865e 0x6fc168435980c2) (w 0xd2c07d806900b6 0x43410d83b0837f 0x86e07d832f037e 0x9f41d986730d79)))) (q (q (q (w 0x86c11682d5054a 0x3ec19781bf021a 0x8b433d80ff00d2 0x6c419781bf020a) (w 0x4f413180fb0696 0x1a42da86be80d3 0x1a610d8263027a 0x10fa07dc5b50279)) (q (w 0x3ec35d40ff8182 0x412034c0690436 0x16da07dc73102da 0x1d1c34b41bf8e62) (w 0x1a6434881a30bd6 0x1a409e804702c6 0x98e3b183b08437 0xa9413181690cbd))) (q (q (w 0x86c2b9878904fa 0x234431e823506be 0x1a3403481bd031e 0x58c34c80451122) (w 0x3ea0b4c13d008e 0x182210dc0db0182 0xec4087416982d2 0x1d1c45d426382ee)) (q (w 0x3ac2b386b70be2 0x1a40d180451122 0x1a6c41a42d1827a 0x234c36e432f9036) (w 0x68c16886d10bfa 0x4f4034804702c6 0x183c2b3861a85a3 0x3ec0b1826305a2))))))) (q (q (q (q (q (q (w 0x5a40348031008e 0xb4609e80451122 0x10821a5c5670279 0xa941bd8369869e) (w 0x68402386a5076e 0x5dc03481c1027a 0xedc31f82a4883f 0x102c00d81770d4a)) (q (w 0xec4445841f065a 0x1a40e0834b02ee 0x86c09e80451122 0x1d1c35e432d89ca) (w 0x6841a5c5f10d6e 0x5a4034832d0b16 0x86c09e80451122 0x6f4468416985a2))) (q (q (w 0x1bec32742d180d2 0x11c0b1861b05a2 0x5a409e8069031e 0xc4c1a3838082d3) (w 0xeec21582630cbe 0xce03980330062 0xa9403f80bd0419 0xe7c20581570662)) (q (w 0x7ec210842500da 0x7ee09e81771116 0x55c152840d0399 0x207a0e6c3bb00da) (w 0x1b4435b864709ae 0x2f4198811d0e3e 0xa94398820d0926 0x63c0e6817302da)))) (q (q (q (w 0x224c004813d00d2 0x2f41548788817b 0xbb40c581a103f6 0x7041728587061e) (w 0x119c0048069037a 0x97205ec8930776 0xeec1898377054a 0x47609e800900e6)) (q (w 0xa941c087890645 0x185c3af864a82e7 0x1e2414e8069031e 0x5cc00d865f0166) (w 0x224c05e8313023a 0x119c03980330776 0x1a40de81690012 0xa043aa4009827a))) (q (q (w 0xeec02c888b07da 0x1cc10d872f02da 0x103a019c13d0b6a 0x72c2b9858b034e) (w 0x222c06382810eaa 0x16d4397816d037e 0x2f6019821b027a 0x31c07d881101f9)) (q (w 0x16d42c58573081e 0x72c0d3821b027a 0x2f601980bd0762 0x86c05e822d0035) (w 0x62423087548037 0x1d1c16940bd80d2 0x103c2f586910d32 0x3f41a586be81fb))))) (q (q (q (q (w 0x101c16e84fe81fb 0x58c1be8325064e 0x69c12c877f01fa 0xa0403f81cb00a6) (w 0x3ec13180c701be 0x6c018802f0346 0x1a409e85b50066 0x2405e872f02da)) (q (w 0x6e1bd80468013 0x1a42004c3330011 0x1c1a017c45d08b2 0x22d2019c237014a) (w 0x18ec34b404780ae 0x8e412040698bd6 0x1c7c012833f0aaa 0x6842f588e30eea))) (q (q (w 0x960c785a302fe 0x942b981a300d1 0x1c02012c6090d22 0xa14003c6fb000e) (w 0xcc3ba4069846a 0x6644718705066a 0xcc05786968067 0x199c2d1802f003a)) (q (w 0x1a62019c6090d22 0x7543e3863d00d2 0x168c31d85eb044a 0x1a600486550cce) (w 0x2f63e3822f11ad 0xcc2b980690d2d 0x1a543488609004a 0xce10b851c804b)))) (q (q (q (w 0x4140a9854d058d 0x45c3ac807e80d3 0x135c142880281f7 0x19b40b080fa81fb) (w 0x195427280fd0c7a 0x36c05881110012 0x9f449141178182 0x1a6446b825f00b6)) (q (w 0x182406d80c1022e 0x9601280090caa 0x16c06080db00d1 0x235c3d386d080d3) (w 0x3ec058411780d2 0x36c08b864f01f7 0x45e060806911ae 0x13c3d584350915))) (q (q (w 0x52c0f882bc823b 0x69c0c0825b085a 0x16d405886bf023a 0x27c004824b017e) (w 0x1bec34385c301b6 0x30407d864f0e02 0x36c03488d7022e 0xac403f4069804a)) (q (w 0x7fc21641178eb2 0x43c0da81d0827b 0x2f42c580570386 0x2f61d88035043a) (w 0x14a0b1c7b90d79 0xee420d810f005a 0xb2c107816302ea 0x5941f18034805b)))))) (q (q (q (q (q (w 0x124c27f88bd005a 0x69c2c584470566 0x190c15989330f12 0x1304262823511ae) (w 0x58c05e402d83d2 0x1742029c75b01be 0x9cc3cc86f703ee 0x20403a80bd0b5a)) (q (w 0x2e405f866f0b56 0x9040c780530c86 0x1a446b82430166 0x222405e405389ca) (w 0x1af205ec1e90762 0x124c27f83e10e12 0x12f40e181a7088e 0x1bdc029820f04fa))) (q (q (w 0x63c05e879902ca 0xbc12180b30482 0xb4272806903d2 0x16d42728069005e) (w 0x162c07f87b0805b 0x1c0408b864280a7 0x434084805b0166 0x1ccc13e82c702a6)) (q (w 0x484380405380a6 0x1fa034c62901fa 0x2f608788cf00b6 0x8e40cb88b10619) (w 0x2cc12182490982 0x2f60bf8153017a 0x84414781150d6d 0x2f416582c70426)))) (q (q (q (w 0x19bc2d581d50be2 0x1fa05ec0690c86 0x15c0878161119e 0x37c05e858b01fe) (w 0x1afc034864300a6 0x42c04880fa80a7 0x14c06d80c10cda 0x14e35f80690c86)) (q (w 0x2463ad85370d7d 0x42c084805b00f5 0x1ee3ac80910762 0x58408680910761) (w 0x1ccc158807f00b6 0x1d6c3ac807b01fe 0x24029865880f7 0x24424e80348123))) (q (q (w 0x3dc30781b11266 0x2432c80ff01f2 0x113a03dc07b01be 0x196403082fd00a6) (w 0x14c1fa40918012 0x14e00486590122 0x2cc03d87010c85 0x2432c803500a6)) (q (w 0x14c29b83b080a7 0x1962029c60f0d7e 0x183c0298009005a 0x1ee37d860e805b) (w 0xa4c18a80730371 0x24635d805311ae 0x235c03a86490d75 0x246048802d00a6))))) (q (q (q (q (w 0x2f6005889305e1 0x2c203dc18f00f5 0x17c35d40f98182 0xc9408f80f881f7) (w 0x235c3a7805b017a 0x24402980db0d26 0x2f42c380fa817b 0x14c46b80750122)) (q (w 0x1aea016c1b9005a 0xd7c0f485870d92 0xb60488053005a 0x190c35d807b0d91) (w 0xb40d881e91266 0x1d6c08f402d80a6 0x232c0a583c905d6 0x22841d980e10162))) (q (q (w 0x15c1d7810a80a7 0x114029407b81c2 0x143445081b9076a 0x2403d859b0f2a) (w 0x304029c0e10e82 0x240298911005a 0x14e01680e10e82 0x43203dc78d0059)) (q (w 0xe8a048c05b02ea 0x1fc1ac8151008a 0x6d40dc8091028a 0xb407083b30f0a) (w 0x1bdc029402d80f6 0x14e016807b04fa 0x14c30d87710c01 0xaf40b0866c80f7)))) (q (q (q (w 0x304058814b00fe 0x3e61af859e817b 0x30c158869d0209 0x6d42cf807b00ae) (w 0x2405e82610362 0x186203dc261036a 0x130413740bd8e12 0x114416481f304d2)) (q (w 0x2f41f580d30a72 0x224c0888609081e 0x92c04f80c10162 0x69c13e858d01d6) (w 0x1d6c30080530372 0xaec0b2805b0102 0x9b2058c26100f6 0x2f602784c5097a))) (q (q (w 0x44c09b8435009d 0xeec304840f017a 0x167c00e80c30216 0x14c075824b0162) (w 0x6e40d3827d0c0a 0xaec02d875b0c02 0x97c13081b100f6 0x70c23688f2803b)) (q (w 0x235c040805b065e 0x69c41a839b07d6 0x192410e87ab05ea 0x16341c786090c2e) (w 0x184c00e80df018e 0x1c9c029845709ca 0xf7 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825498636343),(3,314456719542172237864173404166),(4,12953510041),(7,128657491853445),(8,729663412841750553),(9,3984965150914137309189),(11,128657491853459),(12,128657491853475),(13,8597124100631665893472),(14,6752197464190565752884),(15,9408659227290441883673),(16,38386973738387539285450758),(18,900820541056540744),(19,4630945797),(20,70125815077915212482134149),(21,20771155055678128895442060686624292870),(22,100615582384214),(23,13422633063),(25,824254950687408264),(26,16106659893),(27,9445818464107209818305),(31,57181517660167),(32,2435262985793991778310),(33,1085468127322505318),(34,13423403111),(35,1044931882184286341),(38,1188963496839159812),(39,463924643527991334),(40,972865490711093381),(41,12282175574),(44,1044945627757355141),(46,65289927264471310797054048),(47,1085478023397146782),(49,900803498022609028),(51,32039854976034099578814468),(52,69823350923317),(56,1823983139865886726),(57,14362927207),(60,140203907735654),(61,77077618007413809496989748),(63,11678236816),(65,3837283095438648680465),(67,110511657263252),(72,972861642219069536),(73,1044930232447172766),(74,127557375934609),(75,12819243169),(76,9445732885817342435424),(77,106115691405456),(80,824254399589310608),(84,9445732883617782431840),(87,37782769240624343101571078),(91,8032143720095996018362022384369670),(98,1085485721185992800),(103,391858252256043027),(106,84023517550922875531362322),(107,212945636025510547506212257796),(108,102815008759955),(110,968384431072108646),(115,963858841145106578),(116,963870386419851410),(119,1677885447),(124,6752256017586549981236),(128,574464024742419781414476505113),(131,14610114067294798987270),(141,986391133604241540),(142,17115575196125504194137196443079852036),(146,3800421132487614685207),(148,69823350890528),(151,549474892626935839),(152,130857454583910),(153,34636696854548),(154,572024229395660831),(157,122604069806135),(158,33550126707739511895506948),(171,936854835633987724),(172,38085258972452033805811718),(175,7969862718693315870816),(179,19949674366112481717460998),(182,106114550341785),(183,88521357598816),(184,106114550341728),(186,88520954880096),(187,106113677860960),(188,106113677795424),(190,53332622581777),(193,9445881501854320427104),(194,562985691509088262),(207,170159296342070068353503555246717845684228),(212,102266125131868),(214,1324087980348203042),(215,53332622934033),(217,1044953324540158054),(219,11745419366),(220,12282290278),(221,100616522457190),(234,102816619536547),(237,11543748715),(238,562982392571469850),(241,3984965149814424313933),(242,855786745148686477),(257,140203706007647),(268,77380144857966262831390878),(270,16174686366),(271,132504104607902),(273,11879686302),(276,9445818464105129156753),(277,572004985391734809),(280,9445818463005349118097),(286,14499438109751106387972),(287,215421515808933400127878594564),(290,130857454321766),(291,1071984267951915110),(294,77380144776890474221011040),(296,130306959990909),(298,8080646800015084748953),(299,91813382119446),(306,72846340857886445178503264),(307,139646433271861),(309,8389492833),(317,95668317397088),(319,20771013039190474367419137875236765702),(320,12953460894),(321,2555739608036477271283402713202694),(330,2535603289261916225449469965516844),(332,311979932621640291905047756806),(333,1783450743219552262),(335,130855172620390),(338,106115691372688),(351,7084410011900531949695),(363,89070240825411),(367,68725986828313),(368,108312768168068),(369,109412279795844),(376,112163609419908),(379,179226167279687),(380,9445818454209255964768),(381,118210990497894),(382,14362935495),(383,132506789159014),(384,15638012006),(387,468414498119122961),(390,163427731927492529322532585476),(399,32947139744651717296799788),(400,102816619479184),(404,824253850504642696),(405,122060220711065),(411,16175145062),(413,100064081748022),(423,547234787033035534247176380561),(425,2150175605558333572413412574863366),(426,1783483732595408962),(427,9445818455309774594144),(429,1765436344710070278),(430,4685770268035317440518),(431,100616455266451),(432,6752080344761529720905),(433,14564270176),(436,5192831711502435561391022704566368),(438,35737819144217),(439,1513262256791060496),(440,132505178579040),(441,8032096675049588280127517135863814),(442,132505178546272),(443,114912455172192),(444,140200686117008),(445,132505178087520),(447,941364485729419361),(451,132507192090726),(453,4612140918277327462406),(458,1807979099049630498822),(462,729667262273962108),(463,141304358510688),(468,15906594988),(469,14564384864),(472,14563876960),(473,119311441272928),(475,141303418986592),(478,119310501748832),(487,140200551866512),(494,14832853088),(495,14832738400),(497,141304358903904),(502,70125667436400930001584260),(507,12913288357382577635358),(508,122610245099616),(509,140202699612256),(510,140202699579488),(511,122609976205408),(512,140202699120736),(516,33551713334925124348428332),(517,1144036915530088606),(523,122610379268192),(524,118210453495952),(526,122609573568608),(528,9445723876418527690848),(529,9445732885817342951520),(530,8191345279406278180960),(531,9445732885817342558304),(532,9445732885816805687392),(534,19949268479188367631859716),(544,38388006922701498422321205),(549,3837386685926860963862),(550,77379369959587935748825184),(551,132504440201318),(553,16174669926),(554,8892402610752518905958),(561,1044935729870864486),(562,132506923229286),(564,1085496717242605670),(567,490951190168395849),(568,549500184615862322),(576,15053106174029839482925),(588,982961267451935292378220634118),(589,1648386740300103726),(590,1085468126114545766),(592,102815948365926),(593,1085496715363328102),(596,1044943977483362406),(620,481919248948936746),(640,5192893615759578259755803716927584),(642,579426064126848921316006887557),(643,9445818463005349118048),(644,9445881516151193395296),(645,119688268314308807794114605),(647,32039854998554296940249104),(648,14499438098204019703812),(649,14647012050793696116740),(650,20771155050723043823357217581513940998),(651,14794586003383372529668),(652,1841997538375368710),(653,15089733908562725355524),(657,3252489),(658,3318025),(659,11073413173),(660,1837526928123854914),(661,1769972933713297474),(662,3187055),(663,262470491963644309505084358662),(664,14610393299268996825094),(665,32039744327097051387052036),(669,104465886789734),(670,8560081978854344818790),(671,83017289097269),(673,3252519),(675,3350823),(676,1053962173263904832),(677,2535541380773754550894716847783942),(679,3350833),(680,571991241227903023),(681,14610384323408709820482),(682,22972247214591635689095172),(683,9445818464106941382814),(684,3252551),(687,4612140918277193105414),(688,309517654655852323745789165572),(691,6752080344761731047497),(692,14462814860124271362078),(693,4686036000755170156606),(696,486445941139087396),(700,774708206148550700),(701,4686036000755170156603),(704,89070240825444),(705,9445818464107209531494),(707,108312969625746),(709,963859390498111574),(711,100616253915238),(713,12752183398),(715,130857454297190),(719,89070240825396),(720,128657491828933),(722,1053962173263822902),(723,1787965339506868230),(734,102261359853621),(736,9445881504053746581648),(738,38085258972476226149040174),(743,729666712316706840),(744,1807988108997664309254),(745,2576128490155725788161253572739078),(747,1085498365368909926),(750,106115422937190),(756,89070240825468),(758,29017208385589903601303558),(759,8389492813),(761,262470491963567748312358699024),(763,9445881516150118727776),(771,262470491963644302907209203716),(773,4612145421327467470854),(774,463922444504809545),(778,1153061708514181222),(785,68726658211932),(787,1153061706769350752),(788,69823350923296),(789,563005484933013549),(791,1648386740300103743),(794,37782953708065080197087238),(797,563006585048571949),(800,1053962173263740972),(802,72846340893919642727284832),(804,77077913294947074067079270),(809,118207836004499),(811,8560081979404167921817),(813,563006585048506404),(815,972883632652976273),(818,8559901795280186941477),(820,4686036000755170156599),(821,69823350890521),(822,842273746370896019),(824,4058752127208773902383),(828,495452590436966473),(829,1085478022927384729),(830,128657491853364),(832,118210990366873),(834,463926291855884326),(836,972895725535322167),(837,9445818464107209818270),(839,119988322805685196995837958),(847,8892303531561588949088),(849,4685770268035451887622),(850,8892199942721503436896),(882,436896996973273119),(888,8389492795),(889,11878801470),(891,6510092350),(892,3691421716),(893,3959857188),(894,4362584089),(896,3959857172),(897,1085495064686436497),(898,55528894382125),(899,32945885226412326380421124),(900,68725987065888),(901,15906611325),(902,4362469401),(903,9445818439365110784153),(904,549493036850831410),(905,131406605836410),(906,69823350890544),(908,69825297080375),(909,9445818464106941382849),(910,725163659357847616),(911,56631627382820),(913,8523374642),(914,11878793260),(916,1044931882117038212),(918,128106594926636),(923,34088551882790),(925,1153061708312879287),(926,65289926931165897587875893),(929,8389361723),(930,68726255214637),(931,69827377799213),(933,15636955188),(937,968380035307593881),(938,127555161317512),(940,102816619552918),(942,572024229395619902),(944,1053962173263970376),(945,572010484828979259),(946,8389361715),(947,69822948237334),(949,571991241496346666),(951,8523849836),(952,572010484829003835),(953,140203907358895),(954,59380540940324),(959,1153027620230865041),(962,118209782268057),(963,752158319288533062),(964,12752183459),(967,864780199165861952),(968,972895730301067417),(969,486445941273698372),(971,119988322805685195720671236),(972,6510092336),(974,35738087776294),(976,436899744678412305),(978,3959857177),(979,55529297059885),(980,60480052568134),(981,463926292795432998),(982,391847256133091353),(983,3691421732),(985,563009333223661604),(986,30240126844950),(987,77380144853462115059105968),(989,8389402683),(991,1044945626281066649),(992,68726255165485),(993,69827377741886),(994,53332421566534),(999,68725651185684),(1000,8523849820),(1002,5192893615759615162255549444726960),(1006,120960976674843),(1008,12752183471),(1009,14832099453),(1011,3210102802482041643047),(1012,2576128491667288936085706539925510),(1014,9445818464106203160752),(1016,716157013416116371),(1019,572024229194113083),(1020,8187830322),(1024,2147688455),(1026,47834259251231),(1027,68726725288027),(1028,122604070322238),(1029,128657491853436),(1033,141295700705376),(1036,1153061708514549982),(1040,572024229194113079),(1045,53330676473887),(1051,572010484829143062),(1055,69825498456095),(1057,999917878961954963),(1059,65289410742128095838478472),(1060,68725986730009),(1067,1024091),(1068,8389402715),(1069,391843406298685448),(1070,391851654649405465),(1071,3837283095438648811537),(1072,779214005940240520),(1075,8389484589),(1076,9445818464105330712752),(1078,35737819275309),(1080,119989614136321549866778630),(1081,887266307975061540),(1082,468429891147571236),(1083,434195),(1085,1044945626281050265),(1087,468430992672432175),(1088,1053962173935091798),(1091,16107765865),(1092,972864940955304072),(1093,7969817686545936883848),(1097,905324140684271752),(1099,47833453600787),(1100,55529028624429),(1101,486445941139087405),(1102,563007134804385837),(1103,8389484645),(1105,8523849825),(1108,905319193217540233),(1112,572024229798092847),(1113,982944340424173133789904551940),(1115,17114259631),(1116,68725986951200),(1119,423386199232077855),(1120,12282282143),(1121,3691421721),(1124,436899746289295377),(1127,12550856879),(1130,3837377684774920298501),(1131,140200014717072),(1132,65289890285396626502729873),(1135,1085497816955330684),(1136,69827176415279),(1137,55528894341140),(1140,391847256133115929),(1141,572025878663061566),(1143,128657491853412),(1144,1053962173263577112),(1146,118779397026608461018873860),(1147,1153061708313092311),(1148,571992890495377446),(1150,3556933651),(1156,79792941346134117385961476),(1162,12482723893),(1168,3837283095438648614929),(1170,12483076154),(1173,68726255485005),(1174,68725651382317),(1175,819723306264944699),(1182,122605680648262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292856 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc642cf81b10129 0x20602d83bb00b2 0x72c04ac22f0c2d 0x18243d581a70163) (w 0x36c1c780730102 0x16c3098053003a 0x20432486168103 0x14c00e80df071e)) (q (w 0x185a03dc8d700f6 0x2f60da81cb043a 0x18242cf85670951 0x2f4030805705fa) (w 0x1d2a05ec053071e 0xabc069c5930ace 0x36c05e87710c02 0x1ec30d801d01be))) (q (q (w 0x9f406940bd80a6 0x31c1cb84bf09de 0x1ec30d83e9003a 0x127430b407b80a6) (w 0x16c03d808101a7 0x7406f80bd00fe 0x1841de8644803b 0x206295856880f7)) (q (w 0x186446b87470c35 0x184c01980bd8bbe 0x2224087817500fe 0x186207dc01d0762) (w 0x233c1e686010c56 0x161c0d1838d0bbe 0x36c309800d01f6 0x43c0ba807f0216)))) (q (q (q (w 0x3600e83b11112 0x186207dc8cf04ed 0xca405e40fd8e8e 0x36c0ba800d0b3e) (w 0x184c0858889021e 0x184a006c01d0762 0x177c45b861b01fa 0x6840e9818c817b)) (q (w 0x6d405e80f9036a 0x42205ec00d00ae 0x2f403f80df02de 0x741d8800d00b6) (w 0x2f62a38528801b 0x125c24a82e7035a 0xfbc34284450612 0x10bc22d82f506c2))) (q (q (w 0x182446b858f0c36 0x124030805b01ee 0x184c30280530496 0x30c060859f02fe) (w 0x1d6413b4049801a 0x4340b7807f0652 0x741d880090122 0x3406180c10b3e)) (q (w 0x2407d40db8092 0x36c06f832900fe 0x3406180c10b3e 0x37c06940f78092) (w 0x2c2069c04901b6 0x30c060859f0362 0x2c607b8049001a 0x102a00dc3770035))))) (q (q (q (q (w 0x1b4212832509e6 0x25404e834f06d2 0x2c43c4801b0762 0x3d419480f701a6) (w 0x167c02480db01be 0xe3c00680c30182 0xda2006c01d00a6 0xbf414f401b82ea)) (q (w 0x126112867a803b 0xeec177884700a1 0x1ee233807a80db 0x18a04ac1490795) (w 0x540d281c300be 0x39c0bc81430016 0xb5200ac25b05aa 0x57a02fc3b702e2))) (q (q (w 0x242e340638762 0x30e1f186268163 0x70a069c3010365 0xc8413e805b0de6) (w 0x9dc2f281b90b26 0x19e444b813c81b7 0x36c21787ab05ea 0x904011818f032a)) (q (w 0x14c12585e70486 0x4f433c40db8bbe 0x12742fc40e78f56 0x6e419088c100b6) (w 0x8dc11c88d501ce 0x92c2f380db098a 0x177c029845f04ee 0x17e4233805881b7)))) (q (q (q (w 0xe3c03981b10af2 0x166030889300a6 0x72418b818f10e5 0x8e4013870681cf) (w 0x90443a8571046e 0x16439680e6804f 0x177c22c80730776 0x17ac0308053071e)) (q (w 0x1c0c2fc405981b6 0x1640dc83010642 0x17d413b80db0bd6 0x11240ff81ac80b3) (w 0x7e416240db888a 0x7dc37e40e78402 0x21411f40f58e1a 0xb2c11b819d01ae))) (q (q (w 0x92407680f30266 0x57443b86fd0486 0x17d407a85e70176 0x16412585e50b8e) (w 0x39c24d40598bbe 0x19e411885ea81af 0x87c1d485f5085e 0x10142e084930be2)) (q (w 0x18543b9873b0806 0x16428182a909f6 0x17c433c85ea81cf 0x189c0b883df05f2) (w 0x2c207ac5030c2a 0x190407a80b19092 0x17d4249849f085e 0xaa430a87730e76)))))) (q (q (q (q (q (w 0x39c2fd80590a06 0xedc28340e78bf2 0x2c6058805881eb 0x2c402f88cf04f1) (w 0x164161872500b2 0x1a058c5fb0bf2 0x1e11a85e70b12 0x1a07bc3370971)) (q (w 0x16414e85e304fa 0x177c07380b10bfa 0x13342678354800f 0xd5c47b864080b3) (w 0xff41f1881900f2 0x39e1ee86408163 0x177c2f38589015d 0x3e62fa845f0bf6))) (q (q (w 0x188c26d84830a51 0x3fe46485d081f7 0x11c2085c28904a5 0xf8c284411188e6) (w 0x2be05785de8227 0xb2c24182870055 0xae0b2826b0dee 0x7c039807b0b8d)) (q (w 0xa2c2fe83e30c2a 0x17842fd85f904fa 0x1cdc2ef4115800e 0x2240aa85d103ea) (w 0xac08a82c5058e 0x1c2f085f50bce 0x3e42f585fb0b12 0x1f0c2fe402b8be2)))) (q (q (q (w 0xbe421283e307c2 0xd8c1e682c702a6 0x17ec2fc83d906ea 0x185422c80ae822b) (w 0x9f414585fd07c6 0x17e401583d9022a 0x17842fa85fb0bce 0x3e42f58589000e)) (q (w 0xd5c07384228057 0xdd41f183fd0226 0x23428740af875a 0x105427182cb0672) (w 0xc0c05783d902ca 0x215c01585e70bf2 0x1e62057c5fb03b6 0xa1c06183d901fe))) (q (q (w 0xe82061c27d0512 0x2c41fe80e7808a 0x17ac06186f70756 0xac2c485f9015e) (w 0xae00385e10bf6 0xf6c04481550a5d 0x1f442b582c71162 0x17f414584cb0e2a)) (q (w 0x162442b81db0056 0x17ec00385e10bce 0x108427984248057 0x10dc3888354815f) (w 0x120c12087d10932 0x2c6265876f08fa 0x17aa061c0bb0b8d 0x21ec06140f981f2))))) (q (q (q (q (w 0x3e4015872508ce 0x8cc120818f0486 0x177c2fc80070bc2 0x9b43ee8718800f) (w 0xae11d829109ae 0x72061c1b70f7d 0x90200ec1bb08aa 0x13743cb84c1032e)) (q (w 0xeac34440f98a16 0x2424292854481ff 0x7f40d6411381b6 0x10f40f082ca822b) (w 0x45e217845f0872 0x45a090c2010ce1 0x4fc306411782ca 0x15141c280710732))) (q (q (w 0x7fc01f80db085a 0x442038c2f5088a 0xd6c288823d070a 0xfc03886e506a6) (w 0xbd422281ff0f8a 0x104c18280da826f 0x104a0a1c1410512 0x23241b58145877e)) (q (w 0x15dc298849a8293 0x13240c386848297 0x104c1e183c1060a 0x10bc1f381430822) (w 0x61c06d414388be 0xf0418284c90d0a 0x139c14584110826 0x150c0a1815909d2)))) (q (q (q (w 0xc74217803f0296 0xb1c06dc45f0292 0x8f40d64143822e 0x51420a4149830e) (w 0x52e1828444828b 0x50c20984e907ed 0x1a143d58447060a 0x14642b78165022e)) (q (w 0xfc3cc82130422 0x49a0a1c42f08be 0x111408880a70156 0xa2c1fb8413060a) (w 0x77c0d68513026e 0x14bc23f87750326 0x52428c856f05ce 0x150c1ad81650286))) (q (q (w 0x1e6410882130536 0xfc08b82d905d2 0x52a055c42f08be 0x117c217814501b6) (w 0x29c088852a81b7 0x10b40938541014a 0x2960c981df035a 0x11fc29585750c5d)) (q (w 0x1a1422280a50eea 0x50409c8413060a 0x36c055883f1056 0xba417382d9085e) (w 0x8440b2845f022e 0x14aa052c6f70f32 0x1732053c47f090e 0xe82016c621005a))))))) (q (q (q (q (q (q (w 0xa3c27740ab8756 0x29c24d83f109aa 0x11143ba85ed08fe 0xbd4217845f007e) (w 0x14b42b282d90422 0x294173836f0ac6 0xdcc1c1860c81b7 0xb642908523014e)) (q (w 0x14ba08bc47f05ce 0x18341cd83830196 0xfc405340cb85ea 0x1fa406b81590aea) (w 0x11fc08b804d0196 0xfc22287750616 0x84417a842f08be 0x36c17482e705b2))) (q (q (w 0x3241cc40a78e3e 0xe42918513009a 0x1341b9860c809b 0xb9c16c82f50a66) (w 0x34414d404d8072 0x18341cd83850a26 0xa2414d40cb85ea 0xe141c8851304a6)) (q (w 0x4941cc40d7898e 0x13406580d70222 0x1c417a84450072 0x117c21782d90f56) (w 0x4fc47a85648073 0x17b4065836f0282 0xb9c03880390616 0xfc3d582f505b2)))) (q (q (q (w 0x78421c842f08be 0x844053819b0326 0xe6052842f08be 0x2452026c0bb11c5) (w 0x9d400340718f4a 0x32e1138006814f 0x35e47081af06b5 0x133c06dc3d50a29)) (q (w 0x138c30d84dd07fa 0x1c3a3848510da 0x45e302858d0c32 0x49633c84c30c19) (w 0x7c2e4807b0c12 0x185427c80730926 0x7641fe83e30c1e 0x7e30b83e10496))) (q (q (w 0x1454093c3d51259 0x138a09bc85910da 0x1214436880701b6 0x36e302858d0c26) (w 0xf341f180990305 0x138c30d83ab0c02 0x121408b87470de2 0x180c30980db03b2)) (q (w 0x17241d880ae822f 0xb1c3d6837b02a6 0x13ea057c27d079e 0x13041f180af003e) (w 0x137430d8601079a 0x12143a386f109c6 0x36c08b860f0c26 0x2a200fc6170c06))))) (q (q (q (q (w 0x1f9c02740af84f6 0x36e17a84bd097e 0x14a2041c08b0105 0x146442b84810bde) (w 0x22e162821310ce 0xb8a08bc3eb117d 0x4e600c800f002e 0x9b20a1c3750899)) (q (w 0x51614884cb0466 0x5260d585c50cf1 0x2ba0a5c00d0bfd 0x1d1c2ea40af86ea) (w 0x18d42e441558bb6 0x176c0aa876f0baa 0x15aa0aac5cd0b0a 0x56626588b1051a))) (q (q (w 0x1ea20afc229000d 0x664013416185ea 0x17420b1c459014a 0xbfc132416983e6) (w 0x69c123416f86ea 0x5d61ef880a82e7 0x43a0bfc27b0499 0x187a056c10d015a)) (q (w 0x1c04325410d80a6 0x185c01a86608307 0x6263dd86d8830f 0x1b6c3a181230289) (w 0x9e411082d506f2 0x1b641d8865f0c96 0x2cc05d85d902ee 0x1b6a0a2c1870df2)))) (q (q (q (w 0x31c0a2839f0ece 0x2cc05d85d900c6 0x185c32581870df2 0x176405d818280c7) (w 0x18c430b81870012 0xebc39e406380c6 0x18c0c4864a828b 0x2ec47180a680c7)) (q (w 0x185c01a86610d9a 0x1e5c02c406380c6 0x18433240598912 0x115c01a86cd110e) (w 0x6260cf85608307 0x60c44c8195113e 0x21dc33f85bb0d9a 0x8cc12086f9017e))) (q (q (w 0x1984004863110ae 0xd630b86d9006a 0x60e42e82f30201 0xd601a80630bb1) (w 0x1a031c225000d 0x7ac003418b8342 0x65e2478006831b 0x9e20cfc48d000d)) (q (w 0x7bc00341a183b2 0x69611080068347 0x1a0d7c1d90921 0x7b400341b383ce) (w 0x6f60eb8006836b 0x1a0dfc1d90e51 0x237c00341c183aa 0xa601480068393)))))) (q (q (q (q (q (w 0x1a0e5c861000d 0x79400340938126 0x6a60ec81a8839b 0x1a0e8c583000d) (w 0x128400341d38946 0x75e29e800683ab 0x1a0edc223000d 0x76400a41e18432)) (q (w 0x1260248006802b 0x6a019c033000d 0x11c003401b83b2 0x3c00885ce800f) (w 0xd4a008c019002e 0x3440854047824e 0x42e249817281a3 0x5c41d0804508a5))) (q (q (w 0xeac1ee83f9084e 0x29c0384127876e 0x1e5c02c855282e7 0x2da02cc0f910ce) (w 0x3b205bc8670f2e 0x50a05ac0c9016a 0x4fc04040c9876e 0x3b603185068103)) (q (w 0x18406980dd07d9 0x2041cc40d38602 0x66c0c985548103 0x2c206ec43b0872) (w 0x16c05040f9846a 0x28613d810f0212 0x164a09fc2670c35 0x4fc368414384fa)))) (q (q (q (w 0x16c05688d8827f 0x766217844e815b 0xbec06982550a09 0xed4030846708d2) (w 0x7962fb813e81a7 0x3720f3c21f0d49 0x54c0b780b5085e 0x13841e683db05f2)) (q (w 0x7c30c40b5890a 0x11fc21d40dd8bfe 0xec40bf416f8862 0x109c04c817a82ff) (w 0x7a637d85bc8133 0x12ea0f5c4cb0fed 0x7b615282cd06f6 0x4fa0f7c4d10c8d))) (q (q (w 0x2142e841f187fa 0x3cc09981f703e7 0x2ec0ae86fd0596 0x7ee1f1813e83eb) (w 0x1a0dec1bd08f1 0x102003c063066e 0x2e418641fd84fa 0x6460118191050e)) (q (w 0x1642083c8b3020d 0xf601d803d0f6a 0x80605f80b90c0d 0x7ca10bc3dd0021) (w 0x238c079813301de 0x57405d86fd03ee 0xd72077c15d0596 0x3ce07786770b66))))) (q (q (q (q (w 0x84c10882330505 0xb2c37e824302ce 0x16cc079815d0176 0x7d2079c0ef0cee) (w 0x3be07780f30b66 0x39607283ff0749 0x4fa079c3fb027d 0xf7c00841338406)) (q (w 0x1761de805c82cf 0x13b207ac22d01e9 0x15403641f38996 0x1b61de80ae80ab) (w 0xe2033c2d900cd 0xb3c0f640398426 0x860778020815f 0x4a0f6c2970aa1))) (q (q (w 0x4d406b4013885e 0x4d6281813e81af 0x4fa0fac2b3027d 0x1e409f420389ea) (w 0x86624f813e80f3 0x4fa10dc4a5027d 0xa8c09f42218552 0x89615c813e8447)) (q (w 0x4fa113c2ab027d 0xadc09f4229855a 0x8c615a813e845f 0x4fa11ec39f027d) (w 0x13f409f423f8802 0x94e27c813e848f 0x4fa12ac4fb027d 0x13fc09f425989ee)))) (q (q (q (w 0x98e272840a827f 0x1682132c4e50581 0x51c079821d0f6e 0xdd417c84670846) (w 0x124c0b0807884cf 0x9a610d825282c3 0x21a2136c19f03c1 0x12642af421d843a)) (q (w 0x137c26e83db06aa 0x227c42b86510b32 0x6540c4426f8c06 0x227c44e855f10ee) (w 0x215c13784bd11aa 0x180c328859908be 0x9be0fa85928313 0x24c0ed81b70cad))) (q (q (w 0x94a049c18f0332 0x7c41d241b783ea 0x1e42eb41db8756 0x222c04b825a84e7) (w 0x1840e581c301be 0xd0a0d8c1b10776 0x121c1eb806505ce 0x5c08c87f080cb)) (q (w 0x2560a780948233 0xb8a0a7c22104a9 0x1e1432980450376 0x2a4131805d0f22) (w 0xa741bd8051023e 0xedc11082a5054e 0x2a41e383b102ee 0xedc0bb82a506f6)))))))) (q (q (q (q (q (q (q (w 0x46008854880a3 0x17619b81b90389 0x94c20b81510aad 0x3a208fc33704b2) (w 0xc408781050766 0x2e00580570386 0x119c1ba83b70e35 0x8a4113807e81d3)) (q (w 0xdec0da8156820b 0x55e11181050342 0x33a055c1f10155 0x150c28981ad070a) (w 0x7fc24d819b0aee 0xbd433c87750302 0x10bc05586bd0f56 0x1a0c34b811f008a))) (q (q (w 0x33e0fd847b0b7e 0xbd417380810c19 0x11dc38580ce8103 0x33e1a681af08d6) (w 0xf3406784e30d9d 0x1e408f40cf88f6 0x133426784390102 0x117c27084bd097e)) (q (w 0x1d8405582d70b16 0x4e40078019002e 0x33c0cf81c911de 0x7ec1a6847b079a) (w 0x7c412c400f87ba 0x661128252802f 0x2a2040c467001d 0x8fc123809706c6)))) (q (q (q (w 0x12e41ba81fb043a 0x204007837503f6 0x7ec1b187d48103 0x12b4255800f06ea) (w 0x944007c3dd0102 0x26c1bd801a8103 0x186204bc6a50342 0x11ec34b845f1136)) (q (w 0xf7404086cf0392 0x202c23b80e8819f 0x33c1a683dd0102 0x186444c8632823f) (w 0x11643c941ad88ca 0x18418d82e5035a 0xd8c1ba834d1016 0xf740e486cf08ce))) (q (q (w 0x33e067808108f6 0x4ac09680a30a25 0xa3c10981df0536 0xb2c0c9819b051a) (w 0x18ca051c775058e 0x57405184650252 0x47c33180cf02aa 0x1a0c40581c90d9e)) (q (w 0x3c1ee80810b7e 0x28e1e6847b069a 0x1b3c067c8990c31 0x186429381a2823f) (w 0x92c005811f00d6 0x1fc102820706e2 0xedc0bb82d506f6 0x80a08fc21f0146))))) (q (q (q (q (w 0x2a425b83c704c6 0x14431941298146 0x87c16a8129023e 0x29a028c177076e) (w 0x82c03f82650036 0x28c05484b703e2 0x79c10f8177076e 0x12cc07383368037)) (q (w 0x105c1bd807f0416 0xb5405180f50036 0x240bb83b7045a 0x5440a683a48037) (w 0xedc11682d50036 0x90c30c401b82ee 0x1934084823b0166 0x6c02882a1029a))) (q (q (w 0x5dc1db822d05aa 0x6e1d880090c66 0x17fa028c6a30c59 0x28e13e828b0a76) (w 0x1c143b5808902d1 0xa1431482c5025e 0x1862073c23509ae 0x22642e8406980d2)) (q (w 0x18cc11980d103da 0xb1410780890086 0x1af403085bf058e 0x176c22f869701a6) (w 0x1164161818701de 0x164c31940d38c32 0x34c07ac27d0516 0x10c0c340d388b2)))) (q (q (q (w 0xb0c0dc832100b6 0x1742021c2c5041e 0xe601c836107e6 0x63c0cc81b10739) (w 0xe434b8027010e 0x19b4021842f10fe 0xb1c16281530112 0x18cc02980690c9a)) (q (w 0x16fc34180d30d46 0xe630c80ef0bb6 0x17a4444805500fd 0x224c01981c1073a) (w 0xeec030818f0332 0xce2df8697004e 0xcc1b084e90cf1 0xe407a842f00e6))) (q (q (w 0x1a8c3198053071e 0x176c034864d01a6 0x1a0c367861901de 0x177431940338b7e) (w 0xe611a82330c9a 0xb52021c0c302d9 0x94a02ac221047a 0x183a034c079026a)) (q (w 0x1ea2043c65901de 0x24bc32640c385ee 0x3d61ee817481a7 0x1742032c36700c9) (w 0x594084c2cb02fa 0x18cc144832b07c2 0x47e35e85bf00a6 0x4a612d893d027d)))))) (q (q (q (q (q (w 0xa6c3cc836b10bd 0x18641c287af10e2 0x18cc144824f0732 0x69c3d484930252) (w 0x16fc08f87ab05ea 0x294019827d0d06 0x10bc0908303008a 0x3bc30c40a588b2)) (q (w 0x296052811f8bb6 0xd2034c10500d1 0xe3c039875d00f6 0x120c0f180fa8243) (w 0xfcc1f787e90a32 0xedc3f1842681f7 0xec4163860302ee 0x184c21780fb0106))) (q (q (w 0x13bc24a849707c2 0x117417a88eb03e6 0x163430281210c12 0xda041c0350c32) (w 0x1724025830b06ca 0xe6a01bc45d076e 0x3ee2ff85c9019a 0x182417a87a90c25)) (q (w 0x1f040e986368243 0x198c328859901f2 0x119430e40f98cba 0x39e07386390d46) (w 0x39c2ce857b0b29 0x11ec1c38747037a 0x119402840e78ede 0xcc07385b30cee)))) (q (q (q (w 0x9f4129405181f2 0x4dc06881fb0116 0xc7a045c23310da 0x73c1a08271078a) (w 0x1d0c11a86f109a2 0x74c0cf864708f2 0x39e33b838708d6 0x8cc323826f0c59)) (q (w 0x11c31640f9846a 0x27c2c0805708c6 0x19dc2d9885900b2 0x11e43380ef0baa) (w 0x16cc00b808b0d6d 0x165c02381fb0cee 0x8c0c7833700f2 0x15e07c82410486))) (q (q (w 0x15c31680190141 0x165c02383b103f6 0x2cc011818f066e 0x1e407c82430482) (w 0x1fa011c0ef0baa 0x8fc023c8ef02be 0x39c12c81e50032 0x50c2b5401983f6)) (q (w 0x11a00cc6770032 0x94c0f2822f0462 0x182c0fd864703a6 0x16cc00c862d0cd2) (w 0xe5416240198cee 0x152c3cc40478e6e 0xb2c04688b880af 0x16cc33b805702d6))))) (q (q (q (q (w 0xb1c044804680af 0x16cc4158057058a 0x1660fa825e80af 0x1a2044c7bb0c8d) (w 0x22e03c84b906f6 0x1eba04fc3b70d99 0xb2c02086f90322 0x2e405f81068143)) (q (w 0x10437c87af0512 0x19dc2d981fc81cf 0x8f404540f98c26 0x41e11683370117) (w 0x19dc2d986a30cb9 0x69c22541298c26 0x7d402c825d018e 0x184c03c801880b3))) (q (q (w 0x3840ed40198d9e 0x1b611f806c81c3 0x124c03c81250d6d 0x95412983e103e2) (w 0x3e6366869101f2 0x18404082670d3d 0x1b3407c812581da 0x3bc2ea83b10d9e)) (q (w 0x39c05040f98c26 0x19dc30985b301f2 0x20604084228143 0x412050c8130141) (w 0x1c741d882d50cbe 0x184c05980bb0baa 0x8b437c865d047a 0x28432e86130d9a)))) (q (q (q (w 0x7bc14a40a18c5a 0x6401782f500b2 0x1a4436688570cee 0x184c07785d500a6) (w 0x77200cc0a10d9e 0x191c0d487010246 0x64011802f00b2 0x3bc2ea80530d9a)) (q (w 0x1a4405086cf0c26 0x17540b986128033 0x28400c865d0012 0x17c46781a08047) (w 0x88401186cd045a 0x6605080190cba 0x1602011c1f504b9 0x1cc177807908aa))) (q (q (w 0x224c366807b0d3e 0x14c03083bd071e 0x28430980ef0baa 0x1f840b840198032) (w 0x8fc0a7402f8442 0xbe01780550502 0x6432e8055847a 0x4ec21340198142)) (q (w 0xf341d882c30e3a 0x4a405386470e86 0x27c31686cf0032 0x16631680190252) (w 0x16404fc8c30ba9 0x25a02cc62d0c26 0x1b341db822d0762 0x18b400c812900b2))))))) (q (q (q (q (q (q (w 0x1663168613013e 0xc7c0f9846f0285 0x1a3c2d340978812 0x1dbc04b886706aa) (w 0x1f4443b83db07a6 0x16cc07785d500a6 0x6436786130cee 0x29a04bc69100b2)) (q (w 0x8dc323824904fe 0x90c1ed83d3046a 0x175405d87d110ee 0x16cc04b865d0012) (w 0x6436786130cee 0x37c130401980b2 0x1ec03981b9093a 0x175403086810d9a))) (q (q (w 0x164309865d01de 0x1c430940978032 0x16404b80090baa 0x1dc20c8014813f) (w 0xedc074805f0412 0xa7405386cd045a 0x6404b8009013e 0x8c4134401580b2)) (q (w 0x1b3c02b862c8033 0x4dc309865d002a 0x16cc33b86cf0c5a 0x17ca02bc65d002a) (w 0x23405b81f7022e 0x12fc26680bf0672 0x1f3c20a82cb0dee 0x9ac42c887709be)))) (q (q (q (w 0x5942ea805700a6 0x19dc2d9865d01de 0x1b3c00a83d90c26 0x54053808880af) (w 0x6403f40598d9e 0x4d4111877f0e1e 0x175402c86cd0342 0x5436786131092)) (q (w 0x1b3c00a88a300ae 0x15e03e806c802b 0x86411f841704d9 0x9b40af801080b3) (w 0x1de10c801680db 0x441ee80950131 0x76c1d5835700ee 0x65c1a8408983e2))) (q (q (w 0x1b410c80110b42 0x51c0bd80f3011e 0x108a008c2f906ea 0x3e00781c901e6) (w 0xf7c0bf406d83c2 0x7940e980190cfa 0x23e1ed892a8033 0x2560fd81b703d1)) (q (w 0x9ec34b80f505f1 0x7ec10c821b02c2 0x26623a849a812f 0x27e07981670021) (w 0x27c1ab82170845 0x23f204fc36306ea 0x215c44f86070402 0x23c2af8195033a))))) (q (q (q (q (w 0x2de03c81d08143 0x9ca05dc1fb0069 0x28430140df8372 0x542cc80e78ca2) (w 0x87207cc66301eb 0x3c283405780ae 0x3e03183bd06ea 0x2061ba80810a0d)) (q (w 0x15a07bc07901ed 0x9406f405786ea 0x226406e402585fa 0x27c0cf80ec81bf) (w 0x19bc2d5838a81db 0x36c1838046822f 0xb6c16c86670ff2 0x116401e80d10142))) (q (q (w 0x4c201ec2330496 0x45c01e8079066e 0x49201ec03505fa 0x79409c40478762) (w 0x2ac03b8357008a 0xd4023803d03e2 0xf607c83b1002a 0x13c44f88570291)) (q (w 0x10bc02280ab0c1e 0x18043048019011e 0x163401a8185008e 0x3e400a803d0c0a) (w 0x7ec12940198176 0x1fc1bd806c807b 0x7ec01e8231045e 0x126c04c84d8807b)))) (q (q (q (w 0x9cc21781ab0cf2 0x1934069879d034e 0x2e428d857d007a 0x1ebc0ca819d0486) (w 0x92c35e82fd02c2 0x16fc34180350466 0x11403c403d8d2e 0x3c01e80ab002e)) (q (w 0x6430c803503f6 0x5e1d880f9002a 0x5a00cc8990029 0x5e125801501be) (w 0x1416c81130ccd 0xfc05082db0006 0x1692001c459085e 0xd240cf81b903ca))) (q (q (w 0xc05b80f704e6 0x160fd806305fa 0xb401ec5910141 0x11c002838f01c2) (w 0x1600a803503f6 0x13c33c80b90279 0x6540ce805d0e02 0x7642de8095031e)) (q (w 0x25c34b82fd036e 0xd403181fb001e 0x1a0c319805301c2 0x5c0a58015000a) (w 0x384012400581f2 0x117c03c80570c4a 0x7ec0cc889d0cb6 0x1e9c2de400f806a)))))) (q (q (q (q (q (w 0x18cc0298097036e 0x1401a81fb001e 0x3e400a80170296 0x3e0508014800b) (w 0x176c00bc5850b9a 0x1600285c9000a 0x17242c285cd0141 0x12c42d860e804b)) (q (w 0xd42e881fb0112 0x200407780eb0c12 0xdb4165828702ba 0x42016c15d0dfa) (w 0x7ec040809f00b2 0xb41b1803500c6 0x14077801f01d6 0x14077861901f2))) (q (q (w 0x584129401181f2 0x3b430780350c12 0x9f401a81fb0112 0x7e07780eb0dfa) (w 0x183c14c84bf1009 0x22437e874509ba 0x844109803503f6 0x3bc075858d0e1a)) (q (w 0x3e4008801f090a 0x3bc30c8005002a 0x932002c0f9000a 0x9b42d2401187be) (w 0xdec079820302be 0x115c22c808a803f 0x9b40ab88f0805b 0x8f41bd84b702be)))) (q (q (q (w 0x11e1148281020a 0xd2027c3b10159 0x19f2023c005008e 0x57c136888111d2) (w 0x11c01a837b003e 0x7c4114822104fa 0x41411e820301e6 0x5e4027401f800a)) (q (w 0x88c0d0801e808f 0xe24214401f800a 0x8f401a837b0152 0x7c002810502f2) (w 0x12fc05a8608803f 0x33407d839705ea 0x8f41f081f10c1e 0x6642e485ff0b1a))) (q (q (w 0x86c12384850eea 0x8f4053805f0d4a 0xb6116802d020e 0x19f447888c30b49) (w 0x91c079826d032e 0x68411e822d096e 0x1f410d8247083a 0xb402f86a505aa)) (q (w 0x8f400a8035045a 0x1402a801f000a 0x23a402385da803f 0x242016c6330d7a) (w 0x176a023c3b30a7e 0xb4023804f80e2 0x88c13e86330c32 0x156002801f020a))))) (q (q (q (q (w 0xb5430c8177009d 0x7c11e81a5014e 0x18cc0678055000a 0x8f40178015003e) (w 0x22a404e4005800a 0x1d542c3401f80fe 0x19442cc80a0805f 0x7dc0a085f2809f)) (q (w 0x1bdc38488c910b2 0x120c1ec81650f32 0x85202ac26b08fa 0x14a4050854f00de) (w 0x15c024866680af 0x21643b28241031e 0x1bdc0fb83d9006a 0x17ca02bc1650596))) (q (q (w 0xf6441588590f42 0x59416586f703ee 0x120c23e80570296 0x96012805504d6) (w 0x5202ac1d30cf9 0x9607c8005004a 0x9f414481330211 0x16fc3cc804103ee)) (q (w 0x1e430c81650d06 0xe4c088849a80af 0x1ed406a8449088e 0x18423381c7034e) (w 0x145c34b85770a72 0x2e414380a50a26 0x1040c7819d032a 0x16fc11987af0df2)))) (q (q (q (w 0x10bc01a85db0d06 0x18c02b861908b2 0xd7c2f44041806a 0x1e400e81b9000e) (w 0x1742003c053071e 0xb140fc816b02b6 0x16fc0528679058e 0x63c024401d885e)) (q (w 0x116400e8697004e 0x18cc0298619000e 0x16fc2ed80350082 0x3e40028015004a) (w 0x1c16f8004800f 0x1c077861901f2 0x12c297400781f2 0x3600680dc803b))) (q (q (w 0x8c32640259132 0x9431981b90df6 0x6643e085bf02c6 0x1f042e4400d801a) (w 0x3bc2ff402385be 0x8c08f40258b96 0x1c0028015001a 0x8e242826a801b)) (q (w 0x1c00280150cc6 0x8c3194007801a 0x1862006c0091132 0x5400680238046) (w 0x176a006c007000a 0x54011863b009a 0x10a006c00d000a 0x902020c8890502))))))))) (q (q (q (q (q (q (q (w 0xf643d940398072 0x66401c8199090a 0x340038005002a 0x140118014801b) (w 0x104087400d801a 0x1b62011c0610602 0x1bec3264039826a 0x1864003800d014e)) (q (w 0x10e02486d88083 0xdfc1a287ed0719 0x86c10681b3096e 0x41416a816d0206) (w 0x12e0d281c300b6 0x12c0d3811d01a9 0x2cc05c85110a6a 0x10c34b80350df2))) (q (q (w 0x18cc11986830b7e 0x6540ce818f0012 0x1a2021c6190bb6 0x1b6419b809300ea) (w 0xe430c85db0086 0x3400a80050082 0x340038173000e 0x1eec49240398c32)) (q (w 0x14003800d014e 0x1802002c039002a 0x9f43b14007814e 0x1c0c19086370b26) (w 0x6430f810d0372 0x11640028033066e 0xf4406b400d802a 0xd5400cc51107ca)))) (q (q (q (w 0x5bc2608237017e 0x21dc12082490b4e 0x1664006802700ca 0x540cc86610ca2) (w 0x19ea006c0050066 0x8b401181bf0062 0x117c34b80610776 0x8e00a845708b2)) (q (w 0x6605f80190401 0x6401d88370b55 0xb6424386330ea6 0x8cc11b8239124a) (w 0x5bc2b884c1098e 0x1c1412486fb10ea 0x1400a81990046 0x176a006c035001a))) (q (q (w 0x662df86830042 0x12006c005001a 0x186400680219146 0x3600280150e8e) (w 0x9f404d80470059 0x8b431981a10d4a 0xcc33180350012 0x143a3800d000a)) (q (w 0x13400a400d802a 0x143a3800d0bb6 0x1400a80fd002a 0x8e11980b0801b) (w 0x9e00681730c31 0xedc1ef83710a01 0x9e01385da805b 0x62c0e284af0345))))) (q (q (q (q (w 0xbc41c680c10bd2 0x81c102800b00d6 0x3240a8837b00fe 0x4421382d50842) (w 0xec40bb80090036 0x198c06583b7004e 0xd400680050066 0x4600681728017)) (q (w 0x164c02e818d015d 0xb5200dc063066e 0x5a013c68b083a 0x152008c00b0022) (w 0x3fc0168601024e 0xcdc00680050756 0x183c1158006802f 0x5e0068005002e))) (q (q (w 0x1400680ff000d 0xe6c274885c800f 0x33417a8121005b 0x182400b80070c1e) (w 0x9a003c5ff000a 0x13ac277849304fa 0xeac1d080e507c2 0x5e0228005076e)) (q (w 0x124c0ff80370fd1 0xbd43d5812106c2 0x227c23d80170c1e 0x1c00d808f09ba) (w 0x18142c680630996 0x1400a800d0c12 0x2c01a80110b92 0x3a43898080800f)))) (q (q (q (w 0x2c265800706c6 0xedc0068063000a 0x20242134007806a 0xec426584df079a) (w 0x18c0bb82d504fa 0x1c1db800d000a 0x2482003c0350016 0x215c16585d3011a)) (q (w 0x10bc01f82c7011e 0x46002801508b2 0x5e07786510141 0x19e424a815d0021) (w 0x180c302860905ea 0x54002842f010e 0x202200dc0170023 0x9e07188430146))) (q (q (w 0x113a018c0ef009d 0x215c00e403785fa 0xfc0ae808f01e2 0x18241478459085e) (w 0x55400a86030c0a 0x238424a8017000a 0x31c1f084eb0f86 0x132c1d583a70742)) (q (w 0x10bc0aa803f008a 0x6c00a8459000a 0x542178459007e 0x167a00bc00502aa) (w 0x7543f18029004e 0x180c302857b0c02 0x6e400284cb001a 0x18c00a80310756)))))) (q (q (q (q (q (w 0x3419b800502aa 0x2c01a8017006e 0x3340164017800e 0x196430f82f50cf2) (w 0x230c30f401b8caa 0x7600281550c06 0x74012828b0201 0xbf40028155010e)) (q (w 0x39c00a4027866e 0xa433580248053 0x140aa842f007e 0x912014c01508b2) (w 0xe9424980c704ae 0x208414583e103e6 0x14265801d004a 0x7601483370756))) (q (q (w 0x10bc00d80ef0021 0x9c0028155002a 0x2c01a8017003a 0x124c0614011800e) (w 0x11ec1aa84b50ab2 0x1dbc42b889f011e 0x3bc3028005002a 0x554006806301ea)) (q (w 0x119c1ba8303000a 0x45200bc0c5071e 0x13ac0c083ef017a 0x12d424981f3088e) (w 0x10e423d847d0906 0x1cc18882e50e3e 0x132c00a842f08b2 0x1c07a401b800a)))) (q (q (q (w 0x214078401d8016 0x28c14785d1018e 0x57437e870d02b2 0x1814002858d001a) (w 0x183c302801b01de 0x92c00b801d01de 0x55400680630016 0xd8c1ba8005000e)) (q (w 0x5e01a801108ce 0x14217803f0045 0x187c328801508b2 0x8e06286030037) (w 0x4c1df833d00cd 0x12d423d84db0872 0xa2c0f98493092a 0x10bc26580251042))) (q (q (w 0x4e002801508b2 0x3403180c50046 0x8e23383750606 0x21c012828b0305) (w 0x8c07a801302aa 0xc0c1ba8467002e 0x3401a80630022 0x460058005000e)) (q (w 0x4e32a81890029 0x92c07580030029 0xbf4009814b089e 0x92c00380350016) (w 0xe0088053071e 0x124449802f0d3d 0x18c001846700c2 0x441d8800d006a))))) (q (q (q (q (w 0x188405085fe8007 0xcac1f087c30516 0x10bc22c8045007e 0x19a2009c005002a) (w 0x5e002814b0c0a 0x8e00a86210079 0x5c011828b0e79 0x141d884cb0026)) (q (w 0x183c14580828027 0x19bc35140258296 0xfc01280230882 0x132c00a842f08b2) (w 0x42c0f94025800a 0x5c011828b11f2 0x4c17e8025066e 0xd4005801d000a))) (q (q (w 0x732009c0030022 0xafc00f86370236 0x114c08c802b04f6 0x1e3c170854907ba) (w 0x180c00d81d700a2 0x3400280630c3e 0xbbc176846706ea 0x5e1d880610d3e)) (q (w 0x1c7c0c78787038d 0x7a00dc42f08b2 0x114c13d82bf039a 0x74c06c867d0236) (w 0x52c2c681850c02 0x75c17082ed06ea 0xb9400180170036 0x14003807b05e6)))) (q (q (q (w 0x18c23380150016 0x18434f82ef001a 0x4400980350762 0x7ac0e685bc803b) (w 0x109400f83e10792 0x114c08c827b057e 0x74028813907ba 0x6c0eb82e10182)) (q (w 0xb9417682ef002e 0x18403d869f05e6 0xc009837508ce 0x18c00380110762) (w 0xd40068005002a 0xcc33140038016 0x840014007800a 0x228c00c400b8c32))) (q (q (w 0x4600580050006 0x1af2009c1450009 0xa4400980030f76 0x5405385bd09ae) (w 0x140018001001a 0x4400180050676 0x166400740018016 0x600580010cc6)) (q (w 0x600080090021 0x1400188a3000d 0x228c01940018002 0x1c8a003c003000a) (w 0x1431086050466 0x1a0a002c0070002 0x430280031092 0x242e64003800e))))))) (w 0x432880050006 0xe 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1149 7),Z2418,(R Z4018 u90 90)⟩,⟨Z334,Z1555,Z2762,(R Z4096 u56 56)⟩,⟨Z587,Z1817,Z3298,Z587⟩,⟨(R u1 Z814 1),Z2061,Z3866,(R u1 Z814 1)⟩⟩,⟨⟨(R u1 Z38 1),(R u84 Z1219 84),Z2476,Z4036⟩,⟨(R u1 Z389 1),Z1582,Z2837,(R Z4120 u114 114)⟩,⟨(R u14 Z653 14),(R u101 Z1889 101),Z3352,(R u14 Z653 14)⟩,⟨(R u84 Z891 84),(R (R Z2217 u105 105) u123 123),Z3913,(R u84 Z891 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2607,Z4055⟩,⟨(R u106 Z470 106),Z1605,(R u57 Z2925 57),(R Z4147 u114 114)⟩,⟨(R u7 Z725 7),(R u37 Z1913 37),Z3500,(R u7 Z725 7)⟩,⟨(R u84 Z1009 84),(R u37 Z2281 37),(R Z3936 u126 126),(R u84 Z1009 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2679,(R Z4075 u56 56)⟩,⟨Z529,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z529⟩,⟨(R u14 Z772 14),(R u101 (R u71 Z1999 71) 101),Z3670,(R u14 Z772 14)⟩,⟨Z1089,Z2382,Z4000,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u71 Z1174 71),Z2432,(R Z4022 u90 90)⟩,⟨(R u7 Z342 7),Z1559,Z2773,Z4102⟩,⟨(R Z595 u92 92),(R (R Z1842 u44 44) u164 164),(R (R Z3311 u124 124) u126 126),(R Z595 u92 92)⟩,⟨(R u65 Z840 65),(R u122 (R u106 Z2155 106) 122),Z3901,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z63 65),Z1224,Z2485,Z4040⟩,⟨(R u1 Z401 1),Z1586,Z2855,(R Z4124 u56 56)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R u101 Z1895 101),Z3382,(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨Z932,(R (R Z2222 u105 105) u123 123),Z3919,Z932⟩⟩,⟨⟨Z141,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),Z4060⟩,⟨Z497,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4152⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),Z3524,(R u71 Z742 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z2317 101),(R Z3942 u90 90),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨Z285,(R (R Z1468 u30 30) u157 157),(R (R Z2694 u114 114) u124 124),Z4080⟩,⟨Z545,Z1728,Z3231,Z545⟩,⟨Z777,Z2026,Z3752,Z777⟩,⟨(R u94 Z1119 94),Z2388,Z4004,(R u94 Z1119 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1184,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4027 u90 90)⟩,⟨(R u71 Z365 71),Z1566,(R (R Z2804 u114 114) u126 126),(R Z4108 u114 114)⟩,⟨Z599,Z1865,Z3319,Z599⟩,⟨Z869,Z2183,Z3905,Z869⟩⟩,⟨⟨(R u65 Z69 65),Z1228,(R u57 Z2493 57),(R Z4046 u56 56)⟩,⟨(R (R Z436 u89 89) u105 105),Z1591,Z2902,Z4130⟩,⟨(R u7 Z710 7),(R u101 Z1901 101),Z3388,(R u7 Z710 7)⟩,⟨(R u84 Z945 84),Z2254,Z3926,(R u84 Z945 84)⟩⟩,⟨⟨Z178,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2643 u113 113),Z4065⟩,⟨Z512,Z1641,(R u57 Z3112 57),(R Z4157 u114 114)⟩,⟨(R u71 Z751 71),Z1957,Z3610,(R u71 Z751 71)⟩,⟨(R Z1046 u5 5),(R u14 Z2333 14),Z3949,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1472 u30 30) u157 157),(R u37 Z2712 37),Z4088⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1761 u114 114),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z794,Z2051,Z3810,Z794⟩,⟨Z1129,Z2395,Z4009,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1212,Z2466,(R (R Z4032 u90 90) u126 126)⟩,⟨(R u71 Z369 71),Z1574,(R Z2829 u56 56),Z4113⟩,⟨Z638,Z1869,Z3325,Z638⟩,⟨Z882,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3909,Z882⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1245 57),(R (R Z2562 u58 58) u178 178),Z4051⟩,⟨(R u14 Z446 14),Z1597,Z2910,Z4142⟩,⟨(R u7 Z719 7),(R u37 Z1908 37),Z3427,(R u7 Z719 7)⟩,⟨(R u84 Z952 84),(R u106 Z2262 106),Z3930,(R u84 Z952 84)⟩⟩,⟨⟨Z182,Z1384,(R u60 Z2649 60),Z4071⟩,⟨Z520,(R u37 (R u1 Z1666 1) 37),(R u57 Z3123 57),(R (R Z4163 u56 56) u126 126)⟩,⟨Z764,(R u37 (R u7 Z1973 7) 37),Z3645,Z764⟩,⟨Z1076,(R u14 Z2345 14),(R Z3956 u56 56),Z1076⟩⟩,⟨⟨(R u71 Z327 71),(R (R u94 (R (R Z1551 u78 78) u90 90) 94) u126 126),(R (R Z2748 u113 113) u125 125),(R Z4092 u114 114)⟩,⟨Z576,Z1788,(R (R Z3259 u123 123) u125 125),Z576⟩,⟨Z804,Z2056,Z3823,Z804⟩,⟨(R u7 Z1139 7),Z2409,(R Z4013 u56 56),(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1163 71),Z2420,(R Z4019 u90 90)⟩,⟨(R u7 Z339 7),Z1556,Z2770,(R Z4099 u126 126)⟩,⟨Z590,Z1818,Z3299,Z590⟩,⟨(R u1 Z817 1),(R u57 Z2076 57),Z3868,(R u1 Z817 1)⟩⟩,⟨⟨(R u1 Z43 1),(R u84 Z1220 84),Z2482,Z4037⟩,⟨(R u1 Z392 1),Z1583,Z2839,(R Z4121 u114 114)⟩,⟨(R u14 Z659 14),(R u101 Z1890 101),Z3353,(R u14 Z659 14)⟩,⟨(R u84 Z902 84),(R Z2218 u105 105),Z3915,(R u84 Z902 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2613,Z4057⟩,⟨(R u106 Z481 106),Z1606,(R u57 Z2926 57),Z4148⟩,⟨(R u71 Z736 71),(R Z1931 u166 166),Z3501,(R u71 Z736 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z2284 37),Z3937,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z189,(R (R Z1392 u92 92) u123 123),(R u84 Z2680 84),(R Z4077 u126 126)⟩,⟨Z535,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z535⟩,⟨(R u14 Z773 14),(R u101 (R u71 Z2000 71) 101),Z3689,(R u14 Z773 14)⟩,⟨(R (R Z1101 u30 30) u150 150),Z2383,Z4001,(R (R Z1101 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1175 71),Z2434,(R Z4023 u90 90)⟩,⟨(R u7 Z343 7),Z1560,(R Z2776 u56 56),Z4103⟩,⟨(R Z596 u92 92),(R (R Z1843 u44 44) u164 164),(R (R Z3316 u124 124) u126 126),(R Z596 u92 92)⟩,⟨(R u65 Z843 65),(R u106 Z2161 106),Z3902,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z1225 84),Z2486,Z4043⟩,⟨(R u1 Z405 1),Z1588,Z2886,(R Z4125 u56 56)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u101 Z1896 101),Z3384,(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨Z935,(R u106 Z2250 106),Z3923,Z935⟩⟩,⟨⟨Z159,Z1341,(R (R Z2619 u59 59) u179 179),(R Z4061 u56 56)⟩,⟨Z500,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3106 57),(R Z4153 u114 114)⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),Z3545,(R u71 Z745 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2325 u105 105) u125 125),Z3943,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z1469 u30 30) u157 157),Z2700,Z4082⟩,⟨Z546,(R Z1734 u42 42),(R (R (R Z3232 u59 59) u64 64) u191 191),Z546⟩,⟨Z778,Z2029,Z3754,Z778⟩,⟨(R u94 Z1120 94),Z2389,Z4005,(R u94 Z1120 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1196,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4028 u90 90) u114 114)⟩,⟨(R u71 Z366 71),Z1568,Z2806,Z4109⟩,⟨(R u14 Z605 14),Z1866,Z3321,(R u14 Z605 14)⟩,⟨Z871,Z2185,Z3906,Z871⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),(R u57 Z2499 57),(R Z4048 u126 126)⟩,⟨Z440,Z1592,Z2907,Z4131⟩,⟨(R u7 Z713 7),(R u101 (R Z1904 u69 69) 101),Z3390,(R u7 Z713 7)⟩,⟨(R u84 Z947 84),Z2256,(R Z3927 u114 114),(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2644 u113 113) u123 123),Z4066⟩,⟨Z514,(R u94 Z1647 94),(R u57 Z3116 57),(R Z4158 u56 56)⟩,⟨Z758,Z1958,Z3613,Z758⟩,⟨Z1050,(R u14 Z2339 14),Z3953,Z1050⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1499 u89 89) u125 125),(R u37 Z2714 37),Z4089⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1765,Z3247,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z801,Z2053,Z3818,Z801⟩,⟨(R u7 Z1132 7),Z2401,Z4010,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1213 84),Z2467,(R Z4033 u90 90)⟩,⟨(R u71 Z370 71),Z1579,(R Z2830 u56 56),Z4116⟩,⟨Z644,Z1870,Z3327,Z644⟩,⟨Z883,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3910,Z883⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1248 57),(R (R Z2563 u58 58) u178 178),Z4052⟩,⟨(R u14 Z452 14),Z1598,Z2911,(R Z4143 u56 56)⟩,⟨(R u7 Z720 7),(R u37 Z1909 37),Z3430,(R u7 Z720 7)⟩,⟨Z958,(R u106 Z2264 106),(R Z3931 u56 56),Z958⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1388 u89 89) u92 92),Z2650,Z4072⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4164 u56 56)⟩,⟨Z768,(R u37 (R u7 Z1974 7) 37),Z3661,Z768⟩,⟨Z1080,(R u14 Z2349 14),(R Z3958 u126 126),Z1080⟩⟩,⟨⟨(R u71 Z328 71),(R (R u94 (R (R Z1552 u78 78) u90 90) 94) u126 126),Z2753,Z4093⟩,⟨Z577,Z1799,(R (R Z3260 u123 123) u125 125),Z577⟩,⟨(R Z805 u78 78),Z2057,Z3824,(R Z805 u78 78)⟩,⟨(R u7 Z1145 7),Z2411,(R Z4015 u126 126),(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1169 71),Z2424,(R Z4020 u90 90)⟩,⟨(R u7 Z340 7),Z1557,Z2771,(R Z4100 u126 126)⟩,⟨(R Z593 u92 92),Z1819,Z3300,(R Z593 u92 92)⟩,⟨(R u1 Z823 1),(R u57 Z2080 57),Z3895,(R u1 Z823 1)⟩⟩,⟨⟨(R u1 Z44 1),(R u84 Z1221 84),Z2483,Z4038⟩,⟨(R u1 Z395 1),Z1584,Z2841,Z4122⟩,⟨(R u14 Z665 14),(R u101 Z1891 101),Z3357,(R u14 Z665 14)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z2219 u105 105) u123 123),Z3916,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),Z4058⟩,⟨(R (R Z487 u78 78) u90 90),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2927 57),(R Z4149 u56 56)⟩,⟨(R u71 Z739 71),(R u101 Z1932 101),Z3505,(R u71 Z739 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 Z2285 37),Z3938,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z1393 u89 89) u123 123),(R u84 Z2683 84),Z4078⟩,⟨Z538,Z1712,Z3211,Z538⟩,⟨(R u14 Z774 14),Z2011,Z3690,(R u14 Z774 14)⟩,⟨(R u94 Z1110 94),Z2385,Z4002,(R u94 Z1110 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1177,Z2435,(R Z4024 u90 90)⟩,⟨(R u7 Z344 7),Z1562,Z2783,Z4106⟩,⟨(R Z597 u92 92),(R (R Z1844 u44 44) u164 164),Z3317,(R Z597 u92 92)⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 (R Z2165 u105 105) 106),(R Z3903 u90 90),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1226 84),Z2487,(R Z4044 u114 114)⟩,⟨(R u65 Z415 65),Z1589,Z2889,(R Z4128 u126 126)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u101 Z1898 101),Z3385,(R (R (R u14 Z678 14) u30 30) u142 142)⟩,⟨(R Z938 u20 20),(R u106 Z2251 106),Z3924,(R Z938 u20 20)⟩⟩,⟨⟨(R Z162 u20 20),Z1355,(R (R Z2641 u113 113) u123 123),(R Z4063 u126 126)⟩,⟨Z503,(R u94 Z1634 94),(R u57 Z3110 57),(R (R Z4154 u56 56) u114 114)⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),Z3550,(R u71 Z748 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2329,Z3946,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1470 u30 30) u157 157),(R u37 Z2703 37),Z4083⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u106 Z1749 106),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z790,(R Z2034 u56 56),Z3756,Z790⟩,⟨(R u94 Z1122 94),Z2392,Z4006,(R u94 Z1122 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1205 u20 20) u56 56),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4029 u90 90)⟩,⟨(R u71 Z367 71),Z1569,Z2817,(R Z4110 u56 56)⟩,⟨(R Z625 u5 5),Z1867,Z3322,(R Z625 u5 5)⟩,⟨Z873,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3907,Z873⟩⟩,⟨⟨Z87,(R u57 Z1242 57),(R u57 Z2503 57),Z4049⟩,⟨(R u14 Z441 14),Z1594,Z2908,Z4140⟩,⟨(R u7 Z714 7),(R u37 Z1906 37),Z3424,(R u7 Z714 7)⟩,⟨(R u84 Z948 84),Z2258,(R Z3928 u114 114),(R u84 Z948 84)⟩⟩,⟨⟨Z180,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2646 u113 113) u123 123),Z4067⟩,⟨Z515,(R Z1657 u92 92),(R u57 Z3117 57),(R Z4160 u126 126)⟩,⟨(R u14 Z761 14),(R u37 (R u7 Z1962 7) 37),Z3632,(R u14 Z761 14)⟩,⟨Z1054,Z2343,(R Z3954 u114 114),Z1054⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1528 94),(R u37 Z2716 37),Z4090⟩,⟨Z573,Z1773,Z3257,Z573⟩,⟨Z802,Z2054,Z3820,Z802⟩,⟨(R u7 Z1135 7),Z2406,(R Z4011 u114 114),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1215 84),Z2469,Z4034⟩,⟨Z386,Z1580,Z2833,Z4118⟩,⟨(R (R Z647 u69 69) u78 78),(R u37 Z1885 37),Z3328,(R (R Z647 u69 69) u78 78)⟩,⟨Z884,Z2201,Z3911,Z884⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1250 57),(R (R Z2565 u58 58) u178 178),Z4053⟩,⟨Z454,Z1603,(R u57 Z2923 57),(R Z4145 u126 126)⟩,⟨(R u7 Z722 7),(R u37 Z1910 37),Z3446,(R u7 Z722 7)⟩,⟨(R u84 Z1000 84),Z2267,(R Z3932 u56 56),(R u84 Z1000 84)⟩⟩,⟨⟨Z185,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u60 Z2655 60),(R Z4073 u114 114)⟩,⟨Z523,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z4167 u126 126)⟩,⟨(R u14 Z770 14),(R u101 (R u71 Z1988 71) 101),Z3663,(R u14 Z770 14)⟩,⟨Z1083,(R u106 Z2356 106),Z3959,Z1083⟩⟩,⟨⟨(R u71 Z330 71),Z1553,Z2758,Z4094⟩,⟨Z579,Z1813,(R Z3262 u123 123),Z579⟩,⟨(R Z808 u78 78),Z2058,Z3825,(R Z808 u78 78)⟩,⟨(R u7 Z1146 7),Z2414,Z4016,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1172 71),Z2430,(R Z4021 u90 90)⟩,⟨(R u7 Z341 7),Z1558,Z2772,Z4101⟩,⟨Z594,(R (R Z1839 u44 44) u164 164),Z3310,Z594⟩,⟨(R u1 Z825 1),(R u106 Z2154 106),Z3896,(R u1 Z825 1)⟩⟩,⟨⟨(R u1 Z45 1),Z1223,Z2484,Z4039⟩,⟨(R u1 Z396 1),Z1585,Z2853,Z4123⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R u101 Z1892 101),Z3372,(R (R (R u14 Z673 14) u30 30) u142 142)⟩,⟨Z917,(R (R Z2220 u105 105) u123 123),Z3918,Z917⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R Z4059 u114 114)⟩,⟨Z493,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2928 57),(R Z4151 u126 126)⟩,⟨(R u71 Z740 71),(R u101 Z1933 101),Z3506,(R u71 Z740 71)⟩,⟨(R u84 Z1019 84),(R u101 Z2304 101),Z3941,(R u84 Z1019 84)⟩⟩,⟨⟨(R Z270 u5 5),Z1447,(R u84 Z2692 84),Z4079⟩,⟨Z541,Z1724,Z3226,Z541⟩,⟨Z775,Z2022,Z3696,Z775⟩,⟨(R u94 Z1111 94),Z2386,Z4003,(R u94 Z1111 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4026 u90 90)⟩,⟨(R u71 Z362 71),Z1563,Z2795,Z4107⟩,⟨(R Z598 u92 92),Z1856,Z3318,(R Z598 u92 92)⟩,⟨Z864,Z2170,(R Z3904 u90 90),Z864⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1227 84),(R u57 Z2490 57),Z4045⟩,⟨(R u65 Z424 65),Z1590,Z2897,(R Z4129 u126 126)⟩,⟨(R u7 Z707 7),(R u101 Z1899 101),Z3386,(R u7 Z707 7)⟩,⟨(R Z940 u20 20),(R u106 Z2253 106),Z3925,(R Z940 u20 20)⟩⟩,⟨⟨(R Z164 u20 20),Z1358,(R (R Z2642 u113 113) u123 123),Z4064⟩,⟨Z509,(R u94 Z1636 94),(R u57 Z3111 57),(R (R Z4156 u114 114) u126 126)⟩,⟨(R u71 Z749 71),(R u101 Z1940 101),Z3551,(R u71 Z749 71)⟩,⟨Z1023,Z2332,Z3947,Z1023⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1471 u30 30) u157 157),(R u37 Z2706 37),Z4087⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u106 Z1753 106),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z791,(R Z2035 u56 56),Z3757,Z791⟩,⟨Z1125,Z2394,Z4007,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1209 84),Z2463,(R (R Z4030 u56 56) u90 90)⟩,⟨(R u71 Z368 71),Z1571,Z2824,(R Z4112 u126 126)⟩,⟨Z637,Z1868,Z3323,Z637⟩,⟨Z881,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3908,Z881⟩⟩,⟨⟨Z88,(R u57 Z1244 57),Z2548,Z4050⟩,⟨Z443,Z1595,Z2909,(R Z4141 u114 114)⟩,⟨(R u7 Z716 7),(R u37 Z1907 37),Z3425,(R u7 Z716 7)⟩,⟨(R u84 Z950 84),(R u106 Z2260 106),Z3929,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2647,Z4069⟩,⟨Z519,Z1659,(R u57 Z3118 57),Z4161⟩,⟨(R u14 Z762 14),(R u37 (R u7 Z1971 7) 37),Z3635,(R u14 Z762 14)⟩,⟨Z1058,(R u14 Z2344 14),Z3955,Z1058⟩⟩,⟨⟨(R u71 Z321 71),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R u101 Z2729 101),(R Z4091 u114 114)⟩,⟨Z574,Z1787,(R (R Z3258 u123 123) u125 125),Z574⟩,⟨Z803,Z2055,Z3821,Z803⟩,⟨(R u7 Z1137 7),Z2408,Z4012,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1217,Z2470,Z4035⟩,⟨Z387,Z1581,Z2834,Z4119⟩,⟨(R (R Z649 u69 69) u78 78),(R u37 (R Z1888 u5 5) 37),Z3351,(R (R Z649 u69 69) u78 78)⟩,⟨(R Z887 u20 20),Z2214,Z3912,(R Z887 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1251 57),Z2594,Z4054⟩,⟨(R u14 Z457 14),Z1604,(R u57 Z2924 57),Z4146⟩,⟨(R u7 Z723 7),(R u37 Z1911 37),Z3488,(R u7 Z723 7)⟩,⟨(R u84 Z1002 84),(R u37 Z2278 37),(R Z3935 u126 126),(R u84 Z1002 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u60 Z2661 60),Z4074⟩,⟨Z525,(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z525⟩,⟨(R u14 Z771 14),(R u101 (R u71 Z1997 71) 101),Z3665,(R u14 Z771 14)⟩,⟨Z1088,(R u106 Z2366 106),(R Z3999 u90 90),Z1088⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1554,Z2760,(R Z4095 u56 56)⟩,⟨Z581,Z1814,(R (R Z3263 u123 123) u125 125),Z581⟩,⟨Z811,Z2059,Z3854,Z811⟩,⟨(R u7 Z1148 7),Z2415,(R Z4017 u90 90),(R u7 Z1148 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
