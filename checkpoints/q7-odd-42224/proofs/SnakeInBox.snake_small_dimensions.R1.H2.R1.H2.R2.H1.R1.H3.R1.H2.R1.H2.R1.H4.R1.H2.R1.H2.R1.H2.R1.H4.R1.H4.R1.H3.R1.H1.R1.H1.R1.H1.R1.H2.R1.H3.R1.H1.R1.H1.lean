import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 29140078338083) (lf 114912455614661) (lf 62129856897071)) (node (lf 3288473609) (lf 1044928033423917192) (lf 990910679573217428) (lf 3350935)) (node (lf 47832446984211) (lf 132503030833297) (lf 51132995575837) (lf 3506491)) (node (lf 990879889489084556) (lf 95509714816837451367415836) (lf 129757540286628) (lf 3375485))) (node (node (lf 11074183301) (lf 11342749829) (lf 7315529805) (lf 13577312604388730732592)) (node (lf 1543675923) (lf 1053937981860438178) (lf 48934106603593) (lf 3375377)) (node (lf 963870386419851410) (lf 1396149973103861798) (lf 139103053717661) (lf 3195211)) (node (lf 10671579287) (lf 106115691405471) (lf 62129454243881) (lf 1245208))) (node (node (lf 110512261111941) (lf 10847144912193109418018) (lf 44535388905489) (lf 696373)) (node (lf 46731190542357) (lf 7449468971) (lf 123709622493337) (lf 3277083)) (node (lf 720660063086346376) (lf 35737953558553) (lf 123160269340830) (lf 3277151)) (node (lf 53330676293661) (lf 141300197744817) (lf 7449960491) (lf 102266661453876))) (node (node (lf 86321394720901) (lf 57728185999399) (lf 14698586323) (lf 25636487230)) (node (lf 99516071190661) (lf 26941055115281) (lf 16846151899) (lf 3391789)) (node (lf 102815008776339) (lf 35738222026797) (lf 1892579) (lf 3178857)) (node (lf 123708011454617) (lf 14295801989) (lf 16980484331) (lf 1884262)))) (node (node (node (lf 10872832132) (lf 29140078338053) (lf 8560262142083443769540) (lf 7449927727)) (node (lf 9731940489) (lf 32438747504683) (lf 1761367) (lf 3482023)) (node (lf 87421443301523) (lf 132504104607889) (lf 123709890977949) (lf 3375425)) (node (lf 2214846491) (lf 4362592315) (lf 1612349146718330918) (lf 3539325))) (node (node (lf 1122313) (lf 12148056197) (lf 14027432133) (lf 141303419314385)) (node (lf 10403094675) (lf 59926672416805) (lf 48934106505241) (lf 3227927)) (node (lf 84626873552489231146975240) (lf 1396149973036613654) (lf 1826911) (lf 3178833)) (node (lf 14966579351) (lf 105015911309471) (lf 16175145191) (lf 105563585773596))) (node (node (lf 110512261243017) (lf 100617059377319) (lf 62127843385361) (lf 16846250171)) (node (lf 29139004465157) (lf 11745452199) (lf 1008925627905638552) (lf 3211559)) (node (lf 972865490711134344) (lf 31339638497305) (lf 12986944728738600517712) (lf 3375457)) (node (lf 53330676293649) (lf 140750441922720) (lf 16846282987) (lf 105565599039546))) (node (node (lf 918820095555379332) (lf 89464347826477860678582308) (lf 14698569875) (lf 141304224686305)) (node (lf 117108525670533) (lf 35737416572945) (lf 9224371956933029675162) (lf 3391797)) (node (lf 981886983952621714) (lf 33539064504349) (lf 15504007331) (lf 3285391)) (node (lf 1335331) (lf 179226167279687) (lf 16175177933) (lf 1335331)))) (node (node (node (lf 4630618117) (lf 99517413499043) (lf 8560262142083443753096) (lf 131957436268718)) (node (lf 10805715081) (lf 102816082665643) (lf 12617996333166656798742) (lf 3326217)) (node (lf 118208171548823) (lf 11363464596172608667668) (lf 123709890928845) (lf 3506497)) (node (lf 4228112411) (lf 34638576148511) (lf 131407143297191) (lf 3441023))) (node (node (lf 22541666230281) (lf 56627600613411) (lf 15906480325) (lf 9445818464106941382832)) (node (lf 945840594210685075) (lf 90673421238059478307602444) (lf 53332287234073) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 12752183446) (lf 6510338079) (lf 3539285)) (node (lf 35736342749213) (lf 1581121) (lf 132506789404841) (lf 1277980))) (node (node (lf 1155085) (lf 127005875298467) (lf 132506252353737) (lf 141304224768237)) (node (lf 99516071190675) (lf 16040452263) (lf 1794139) (lf 3408169)) (node (lf 32437539397651) (lf 1414164371881811994) (lf 141302345490653) (lf 3490145)) (node (lf 123708011454623) (lf 46734143692805) (lf 62129722712109) (lf 116561655005256))) (node (node (lf 1302673) (lf 89464347826477860678565896) (lf 12544200349672429617172) (lf 141304157438144)) (node (lf 7822122132367603810436) (lf 106114751783081) (lf 53332555816989) (lf 3359031)) (node (lf 51129237069845) (lf 35738221977645) (lf 15235326117) (lf 3457393)) (node (lf 11208532131) (lf 14362935495) (lf 16980484301) (lf 11208532131)))) (node (node (node (lf 11074084997) (lf 95119098552453) (lf 15705260236) (lf 13577312605488510992464)) (node (lf 14027071633) (lf 102816082649251) (lf 999917878962077846) (lf 3211535)) (node (lf 118209782210711) (lf 12148048020) (lf 123709890863261) (lf 3342663)) (node (lf 10805829787) (lf 4228309039) (lf 1071984270166769830) (lf 92369177608216))) (node (node (lf 9740205152083120300036) (lf 56628540137507) (lf 15906480269) (lf 1859795)) (node (lf 46730922074131) (lf 1062946280693907596) (lf 123709622509769) (lf 3490073)) (node (lf 119307280507029) (lf 35737953558581) (lf 123710025195735) (lf 3539287)) (node (lf 35736342732825) (lf 11806208975238779568160) (lf 15638012073) (lf 1376296))) (node (node (lf 24740957888517) (lf 1035927981531652258) (lf 1008921229187940496) (lf 139105000063196)) (node (lf 117110136283283) (lf 62125695688749) (lf 14832853203) (lf 3522857)) (node (lf 102815008792731) (lf 137451705688234) (lf 9445746397716005191840) (lf 3424615)) (node (lf 123705863938193) (lf 14295834821) (lf 68726792233005) (lf 123159530176596))) (node (node (lf 1187857) (lf 97318121824393) (lf 121510599237829) (lf 3252619)) (node (lf 47830433718291) (lf 97318390276241) (lf 53332555767837) (lf 3506487)) (node (lf 85837127663781805736230924) (lf 68723839311917) (lf 15906414757) (lf 3252619)) (node (lf 1017906985415508131) (lf 44535120437257) (lf 9298240007368015970476) (lf 1017906985415508131))))) (node (node (node (node (lf 1204357) (lf 29140078370853) (lf 110514274869385) (lf 7584210991)) (node (lf 5435957257) (lf 1044931881915957384) (lf 972894631594852500) (lf 3391749)) (node (lf 10256632915856673923090) (lf 106114751733905) (lf 68725718491165) (lf 3522875)) (node (lf 990878240020267148) (lf 1564735) (lf 129757942939812) (lf 3391869))) (node (node (lf 13221666949) (lf 99517413499013) (lf 5436448781) (lf 141303419363565)) (node (lf 1812111379) (lf 1053944579064422562) (lf 48934106603545) (lf 3457297)) (node (lf 1253401) (lf 1396149973103861782) (lf 139103053652125) (lf 3244363)) (node (lf 12819095707) (lf 106115691372719) (lf 57731273269289) (lf 138548666662936))) (node (node (lf 92919001391241) (lf 96218610196643) (lf 62128917192781) (lf 16980599019)) (node (lf 29138736029701) (lf 11879702699) (lf 119311307448473) (lf 3326235)) (node (lf 7969714099905612644488) (lf 31339772715033) (lf 122610177982622) (lf 3293535)) (node (lf 35736342700049) (lf 141300197744801) (lf 16040960235) (lf 1474612))) (node (node (lf 95118293082253) (lf 57727112241161) (lf 14295916691) (lf 25636356158)) (node (lf 117108257235077) (lf 62125695672361) (lf 14967070875) (lf 3522861)) (node (lf 120409073901723) (lf 35738222026781) (lf 1925347) (lf 3228009)) (node (lf 123708011454609) (lf 954875284611965060) (lf 15906726061) (lf 1966192)))) (node (node (node (lf 2483101701) (lf 95119098552483) (lf 8560226109437932765320) (lf 13503521126143666995246)) (node (lf 10805715085) (lf 32438613270563) (lf 1540282755513507910) (lf 3547567)) (node (lf 100615582834835) (lf 8855234388183685070992) (lf 139103053766869) (lf 3408193)) (node (lf 4228128799) (lf 4362592311) (lf 1612345848116068390) (lf 3359103))) (node (node (lf 22541666164741) (lf 6641602578041397330052) (lf 14832771277) (lf 9445818464107210014928)) (node (lf 14161191059) (lf 90671650296583557193433100) (lf 53332287332425) (lf 3277079)) (node (lf 84628054144109948558278664) (lf 105015642742935) (lf 53332690034775) (lf 3211601)) (node (lf 14966841503) (lf 864796144299262110) (lf 15638257865) (lf 116558702215196))) (node (node (lf 756688309946753156) (lf 127005338443943) (lf 62128917192721) (lf 16846119099)) (node (lf 46731190509573) (lf 12819226795) (lf 977398781112287384) (lf 3227943)) (node (lf 972865490711117960) (lf 35737953443865) (lf 12986944728738600517664) (lf 3408225)) (node (lf 106113677910173) (lf 1153027620231053472) (lf 16040943787) (lf 109963645616186))) (node (node (lf 918828891648401540) (lf 89464347790445215167578120) (lf 981902380739747986) (lf 141304224686273)) (node (lf 117110136348821) (lf 62126769446953) (lf 1810525) (lf 3473717)) (node (lf 1286173) (lf 68723570860085) (lf 15772442787) (lf 3375473)) (node (lf 2617548835) (lf 179227241021511) (lf 16175177901) (lf 2617548835)))) (node (node (node (lf 2483200005) (lf 11611185315) (lf 181426532859980) (lf 131957436235950)) (node (lf 11879456905) (lf 102815948431523) (lf 999917878962176198) (lf 3178765)) (node (lf 118209782161559) (lf 1482916) (lf 139103322218709) (lf 3522881)) (node (lf 6375596059) (lf 4228341815) (lf 1071984270166999238) (lf 3473791))) (node (node (lf 40133852274697) (lf 30239724216359) (lf 13758931085) (lf 9445818463007429755056)) (node (lf 1220629) (lf 130303739076749) (lf 123709622509781) (lf 3408153)) (node (lf 84628054252200188107194376) (lf 12282282134) (lf 6376087639) (lf 3359063)) (node (lf 35736342749209) (lf 35738356260913) (lf 128108608430249) (lf 100066832859176))) (node (node (lf 24740152582149) (lf 127005875364007) (lf 123709085524113) (lf 1153060609606910172)) (node (lf 117108257235091) (lf 16040583343) (lf 6376087579) (lf 3424553)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 141302345441489) (lf 3514795)) (node (lf 88521223381137) (lf 46734412128261) (lf 68726792478765) (lf 117661166649416))) (node (node (lf 1433745) (lf 97318121824421) (lf 121510599237843) (lf 141303352131776)) (node (lf 7822230220957683957892) (lf 132503030849705) (lf 51133398294557) (lf 3408183)) (node (lf 51129237020685) (lf 35738221977629) (lf 15906709701) (lf 3482023)) (node (lf 11476967587) (lf 15436677319) (lf 16980484269) (lf 11476967587)))) (node (node (node (lf 13221568645) (lf 11611218085) (lf 1679437) (lf 13577312605488510992432)) (node (lf 14027202705) (lf 129205167055019) (lf 999917328870719638) (lf 3244303)) (node (lf 819742003801809042) (lf 12148048020) (lf 139103322218653) (lf 3375433)) (node (lf 10805829783) (lf 4228309023) (lf 1071983720075411622) (lf 102264782405656))) (node (node (lf 84122371432581) (lf 56628540203047) (lf 8707854109071898083468) (lf 16779067602)) (node (lf 29139004465171) (lf 1062944631225090188) (lf 123709622509721) (lf 3522841)) (node (lf 88520954929289) (lf 31339772813353) (lf 123710025195679) (lf 3391835)) (node (lf 53328528777241) (lf 11806208975238779502624) (lf 132506789159081) (lf 102266124582956))) (node (node (lf 42334217674757) (lf 1384489) (lf 1080978823225868432) (lf 140754468831452)) (node (lf 86321931657349) (lf 35737416622121) (lf 16846135515) (lf 3244331)) (node (lf 102814874558611) (lf 137451705688218) (lf 9445746397716005126304) (lf 3457383)) (node (lf 123708011454621) (lf 117111478853765) (lf 16175177963) (lf 1736788))) (node (node (lf 1140957193) (lf 128104984289447) (lf 119311307415701) (lf 3293443)) (node (lf 30238650343447) (lf 132503030833321) (lf 68725987057741) (lf 3522871)) (node (lf 121506572230805) (lf 68723839311901) (lf 129757943185604) (lf 3449251)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 1957999) (lf 1351717))))) (node (node (node (node (lf 1335429) (lf 24741763391493) (lf 128107668906183) (lf 7449960551)) (node (lf 5436219409) (lf 1044931881915941000) (lf 990909030104334484) (lf 3424517)) (node (lf 10256777031044749778962) (lf 132504104607913) (lf 123709890978005) (lf 3195197)) (node (lf 990879889489035404) (lf 35738356244535) (lf 1892455) (lf 3416479))) (node (node (lf 13221798021) (lf 12148121765) (lf 5167947789) (lf 132507192107217)) (node (lf 1812127763) (lf 1417261) (lf 53332287348809) (lf 3490065)) (node (lf 18143619768341) (lf 1396146674501730326) (lf 8265136760400524181660) (lf 3342667)) (node (lf 14966579355) (lf 106115691372703) (lf 62129453998121) (lf 94568469331996))) (node (node (lf 110511187435657) (lf 100616656707747) (lf 62128917192777) (lf 16980599003)) (node (lf 46730922074117) (lf 12819243183) (lf 123709622395033) (lf 3391773)) (node (lf 972865490711134356) (lf 35737953542185) (lf 1843297) (lf 3318163)) (node (lf 53328528744465) (lf 106115624206496) (lf 16846266603) (lf 105565330604086))) (node (node (lf 112710479126669) (lf 57727112224777) (lf 14698602707) (lf 210014103650366)) (node (lf 117110136316053) (lf 62126769446957) (lf 14698569883) (lf 3178801)) (node (lf 120409073868947) (lf 68723839311931) (lf 1859747) (lf 3211631)) (node (lf 8265006124671624773776) (lf 1630279) (lf 139104127639725) (lf 2064508)))) (node (node (node (lf 4630585349) (lf 99517145063587) (lf 8560262138234951729288) (lf 132507192090855)) (node (lf 11879456909) (lf 58827831877675) (lf 1540282755513507862) (lf 3383707)) (node (lf 118207768879251) (lf 8855301943827497287824) (lf 121510733455517) (lf 3440961)) (node (lf 6375612447) (lf 4362592303) (lf 13208364209916567142438) (lf 3383707))) (node (node (lf 40133852209157) (lf 1368103) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 10403111059) (lf 90673421238059478307651620) (lf 53332287332377) (lf 3293463)) (node (lf 84628054252200188107210772) (lf 104465886920854) (lf 6510338139) (lf 3342673)) (node (lf 8191210140627843104918) (lf 864796144030826654) (lf 15638257833) (lf 123155772080156))) (node (node (lf 900803498022609028) (lf 127005875314855) (lf 12396716465226405969936) (lf 2072701)) (node (lf 46732801187861) (lf 16040452267) (lf 1008925627905540248) (lf 3309863)) (node (lf 1269787) (lf 1531963) (lf 12986944728738332016672) (lf 3440993)) (node (lf 123705863954589) (lf 140750441808032) (lf 9224444023324234498218) (lf 1523770))) (node (node (lf 918828892453707908) (lf 89464347826474012186542088) (lf 1744981) (lf 141304224555201)) (node (lf 117110136283269) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3506485)) (node (lf 18143888236565) (lf 33539064438813) (lf 15906709731) (lf 3408241)) (node (lf 2885984291) (lf 179227241136199) (lf 139104396091597) (lf 2885984291)))) (node (node (node (lf 78582687194285503361908741) (lf 12148056227) (lf 1794253) (lf 131407344877742)) (node (lf 14026940553) (lf 129204227498147) (lf 999917878962176150) (lf 3195149)) (node (lf 100615985488019) (lf 1482900) (lf 123709890928797) (lf 3547567)) (node (lf 6375596055) (lf 4228341807) (lf 1071984270166999206) (lf 3506559))) (node (node (lf 40134926016521) (lf 56628003282983) (lf 15906611405) (lf 2056419)) (node (lf 15944596496403) (lf 792728653582860428) (lf 119311441764553) (lf 3424537)) (node (lf 88520954929301) (lf 104465886920854) (lf 6376054815) (lf 3424599)) (node (lf 53330676293663) (lf 96716463925156082222497824) (lf 16175145161) (lf 105564391079976))) (node (node (lf 24740957921293) (lf 819750800968704162) (lf 132505178546321) (lf 140754468946156)) (node (lf 99516339626131) (lf 1450033) (lf 1558297154291458074) (lf 3457321)) (node (lf 10404368998033204142098) (lf 1414164371814563866) (lf 123709622460577) (lf 3539297)) (node (lf 106113677893785) (lf 117111747322053) (lf 68727060930605) (lf 1638472))) (node (node (lf 1433759) (lf 92919941079177) (lf 119311307530437) (lf 3195139)) (node (lf 1237015) (lf 132504104607919) (lf 53332555767885) (lf 3424567)) (node (lf 85837127537679366701088780) (lf 68723839311925) (lf 15906709669) (lf 3506545)) (node (lf 11476983971) (lf 15436792007) (lf 15906480301) (lf 11476983971)))) (node (node (node (lf 10000375941) (lf 99517145063557) (lf 5436448837) (lf 13577312605488510795824)) (node (lf 7674638256168252833928) (lf 129205167022243) (lf 1777753) (lf 3260687)) (node (lf 963857191877664914) (lf 1499191) (lf 139103053717709) (lf 3424585)) (node (lf 12819112095) (lf 106115691405495) (lf 1908841) (lf 109961363914776))) (node (node (lf 92918464454789) (lf 10846928735012546469922) (lf 1712209) (lf 1024085)) (node (lf 15944596496389) (lf 1062946280693858444) (lf 119311441666201) (lf 3195163)) (node (lf 119307817394327) (lf 31339772813337) (lf 122610245099679) (lf 3490139)) (node (lf 35736342732817) (lf 11806208975238511067168) (lf 1080992019110232232) (lf 109962706092076))) (node (node (lf 42334217805837) (lf 57727112241189) (lf 1080987069898653840) (lf 7449862207)) (node (lf 99516339658901) (lf 62126769446959) (lf 14832853147) (lf 3309867)) (node (lf 120407060603027) (lf 137451504222362) (lf 9445746397715736690848) (lf 3506535)) (node (lf 106113677861009) (lf 13490495621) (lf 139104396091627) (lf 1753174))) (node (node (lf 5435957261) (lf 792726454291169416) (lf 121510330671253) (lf 3318163)) (node (lf 47830836387863) (lf 106114751766673) (lf 53332555702301) (lf 3359035)) (node (lf 720662262378037388) (lf 33538661785629) (lf 129757943185572) (lf 3187075)) (node (lf 24741763391523) (lf 99135754527527676485877768) (lf 7584211051) (lf 24741763391523))))) (node (node (node (node (lf 1335443) (lf 29139809902597) (lf 128107668971721) (lf 7449960495)) (node (lf 82209907429036952849055752) (lf 1400875) (lf 990910679573102740) (lf 3449251)) (node (lf 10256777044239291965458) (lf 132503030800529) (lf 139103322218715) (lf 3350935)) (node (lf 1302559) (lf 35738356244511) (lf 1612349146718330950) (lf 3506557))) (node (node (lf 7231862348606289805445) (lf 11611185285) (lf 100344827939109294114897932) (lf 132507192107185)) (node (lf 10134659219) (lf 26941055131685) (lf 53332287348761) (lf 3211543)) (node (lf 13745439023113) (lf 11437260579666835849238) (lf 9298167940976811278492) (lf 3440973)) (node (lf 12819095703) (lf 105015911309487) (lf 1621357445551800392) (lf 102265050841116))) (node (node (lf 110512261177481) (lf 127004935774371) (lf 53331750363153) (lf 16980598971)) (node (lf 46732801155093) (lf 16040468655) (lf 1008925627905638600) (lf 3522845)) (node (lf 972861642219094152) (lf 35737953542169) (lf 53332689952801) (lf 3342687)) (node (lf 53330676293657) (lf 140750441922736) (lf 15906726059) (lf 1490998))) (node (node (lf 112711552966797) (lf 89462576903014139050622984) (lf 14430134419) (lf 210014103650366)) (node (lf 99516339626117) (lf 62125695672337) (lf 16846119067) (lf 3375413)) (node (lf 981871590655615122) (lf 33539064504365) (lf 15772475619) (lf 3260783)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 16980517101) (lf 8265006124671624741008)))) (node (node (node (lf 1409392645) (lf 11342749859) (lf 8560262142083443769480) (lf 132507192058031)) (node (lf 14026940557) (lf 10994736874783114616866) (lf 1540279456911376406) (lf 3178761)) (node (lf 100615985504407) (lf 1482805) (lf 139103053766813) (lf 3473729)) (node (lf 2080595991) (lf 4362592287) (lf 1612349146650951718) (lf 3408255))) (node (node (lf 40134925950981) (lf 30239321546787) (lf 14832738501) (lf 8892402629997261095088)) (node (lf 14161240211) (lf 90673421238059478307651596) (lf 48933972287513) (lf 3326231)) (node (lf 84628054252196339615170568) (lf 12752183462) (lf 6510338135) (lf 3391829)) (node (lf 1318945) (lf 860289795624386718) (lf 132506789404873) (lf 131951865233436))) (node (node (lf 900812294652502148) (lf 127005338427555) (lf 132505178579145) (lf 1711436585126035516)) (node (lf 86321931657363) (lf 12819226791) (lf 1008925627771322520) (lf 3375401)) (node (lf 32437673631771) (lf 1414164371881812010) (lf 12986944727638820388896) (lf 3473761)) (node (lf 106113677910169) (lf 1613893) (lf 1941613) (lf 1572928))) (node (node (lf 148437157003280) (lf 89464347826477860678582280) (lf 51132995510293) (lf 141303419248833)) (node (lf 6641530511650192507012) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3522869)) (node (lf 15944730714125) (lf 68723570860077) (lf 15906660517) (lf 3441009)) (node (lf 2886000675) (lf 127008023060679) (lf 139104396091565) (lf 2886000675)))) (node (node (node (lf 10000343173) (lf 99517413531813) (lf 1925339) (lf 1974385)) (node (lf 11879587985) (lf 129205167038635) (lf 972895731106496662) (lf 3162383)) (node (lf 118209782145171) (lf 12148048020) (lf 139103322218701) (lf 3162439)) (node (lf 6375858207) (lf 4228341791) (lf 1044962122311188646) (lf 3539327))) (node (node (lf 40134926082057) (lf 56628540153895) (lf 14832738445) (lf 2056403)) (node (lf 29138736029715) (lf 1062946280693907620) (lf 119311441764505) (lf 3473689)) (node (lf 84122774184073) (lf 104465886920854) (lf 12913153249393756520478) (lf 3490135)) (node (lf 18143888220177) (lf 11806208975238779568176) (lf 16175145129) (lf 109962437656616))) (node (node (lf 42334217707533) (lf 1035923583082487970) (lf 1080987069898653896) (lf 140754468946140)) (node (lf 117108525670547) (lf 26941189365801) (lf 14967087323) (lf 3506473)) (node (lf 10404369013426501148690) (lf 104466155389082) (lf 8302034753247350751392) (lf 3359079)) (node (lf 106113677893777) (lf 13758963909) (lf 62129722466349) (lf 117661971955796))) (node (node (lf 11678236816) (lf 128104447402149) (lf 121510330785989) (lf 3227907)) (node (lf 30238247673875) (lf 106114751766697) (lf 68725987057749) (lf 3473719)) (node (lf 85837127663781805736280084) (lf 35738221912093) (lf 15637979301) (lf 3539313)) (node (lf 15235080355) (lf 1646665) (lf 139104127393965) (lf 15235080355)))) (node (node (node (lf 13221601413) (lf 12148088997) (lf 6241787981) (lf 13577312605488242360368)) (node (lf 1204243) (lf 837765199746654370) (lf 53332287348821) (lf 3326223)) (node (lf 963870386419859607) (lf 34638307581975) (lf 121510330736797) (lf 3457353)) (node (lf 14966595743) (lf 106115691405487) (lf 62129454243913) (lf 131951596797976))) (node (node (lf 92919001325701) (lf 10847144907794660253730) (lf 53331750395977) (lf 1024053)) (node (lf 29139004497941) (lf 7449485359) (lf 123709622493385) (lf 3244315)) (node (lf 119307280507017) (lf 35737953558569) (lf 123160269373598) (lf 3211615)) (node (lf 53328528777233) (lf 11806208974138999439392) (lf 1925227) (lf 1409068))) (node (node (lf 9887797121270329483268) (lf 57727649128487) (lf 14430150867) (lf 25636487262)) (node (lf 117108525703317) (lf 35737416605737) (lf 14967070931) (lf 3375405)) (node (lf 120409073885339) (lf 35738222026805) (lf 9445746396616225063072) (lf 3539303)) (node (lf 123705863905425) (lf 14295867589) (lf 132507057873069) (lf 1835104))) (node (node (lf 2214731785) (lf 1044931881915957412) (lf 990910679573217476) (lf 3326211)) (node (lf 47832447000599) (lf 132504104607917) (lf 68725987057693) (lf 3391803)) (node (lf 990879889489084564) (lf 68723570745373) (lf 127558517031076) (lf 3219847)) (node (lf 29139809902627) (lf 99135754527527676485861384) (lf 7584211047) (lf 29139809902627))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f24c2c6ff0f0a1e3a44dc23704d91e362d485928e071c5438146fd8f1a1bf204bc0971135260e2b281f88ecb045c198472185260d6235fc64906b10a5614a81f88cef055400086770d7d104e209860b0e421dfc3b2498182320cc24bfc649052e0d624bec5eb0b0525ee0b3835a92f315842cd49778bf6166a1d7c07300e20eba4bac22d064125ce1f784988d3b1da434e497189b613741ad496f87060d624b6c10d092925ae0898494918b0cc4197810f118925a6124832e92cf17ec330496589b2135c249496381ea12324b0c3a5074601da448c3031121257e2da857a92bb03d4294849492b70a4c0fc452b8a56122a39ac0ff025d1a1e2a586870e6925662f6865292af125c24c84650a7d255621b806892a71214243845f09991c96392841292a304c448c83be929f173c32c494d8a42120244cc33306620b3c44c432d865a09d418b490f8c92243a4a5c74d0a9d0ed61a08385076a25264028946912b03ec07b87fc8dab225436a4861848a21824a3c0ff064507660ec806e8d6b1ad43bd874d125f12c449d4787896224ba35cc7870d711aee3bd86b48d171a2c35d46998d3201ba374c3110dd204ca4a2c0eb06291fd60d281688d1b1a3407f87f48d131a2436a4943849a0cba401c007014e200c19982cf06612506216842b0cb51b4e3bd86d2927f16a42be493d818224ba400c8010e3924ee222854e9273045c199493786c624da391c723082524de0dc83b8926b1b543b986b6926712b40e3812c923f02b448f492f837624ba498c4af125f00dc099492d82260cc2495c5ad0af901960328180827704ec13e4929848a0cba493c3df0b012496102827092470d841db492180ce0af248fc1a102d124763a986b88ff318d42b187f90ca5246e1ee857e9233200435a48f98ac216b447c49178b4a11141fe49158ac20fbc2d58596922708dc190485786e2215a488c0810caa10bc46349078a16241a399c78d0e65243e1ce835a921b02a4485c4dd02cd24261ef847e920f118424249058ac20f642d5857e920708841f0857e920314e4232849291ff043c03b48fd87160eda47dc46108fd23e6107857c8f171e2c3c686e685e70bcc03b48f78bb623d62b1857a91e7038c24148f187aa11fa477c30905ea01da476c77f0ce923ae1fa85b307e1219e2e1861105a60b341ac40818cb6195c2ee85ed10cd01fe040807f077923a60d284e30a7d239e1c9832285230a4403b88d982b20ea41ad429185222362472c3d90af5238e2ff861891c318d432c48df87de126a46ec5650af9236e390841291b30e9c1ac48d791060efa46ac29306b9234e06f852108be1202468c3a9066122861cf88a0919f14bc33148cd84920e9c19648cb87b2121a464c6390901231e32188678c8a10623abc8670ead23161248076918722b43e148c1841e0a0245fc5ff0b1122f62b0857a9177084418c48b9844a22de2f9857c916b084418946c58f0a1b12459c5e70af922c6218842f0ca522be1268280915b19043ed48ab87de125a454c4630905229e1ec857e914b091419948a3848a09f2450c3a100ed227e12483a306692276122832c8f0f1d4c3c3489b858a22660ce8076912f0bc41248282912b1a243754893841e0a12363c68b0d8d22461788076911f083418946ad88c2120233ec67d0d591a1e343874c911b18e42b2887b0905222e35386bd8efe1af2370c7850dc122260688314910f191c442c5f30ca9220e18887f30e15220626180d3028d203640686c490ff16e43ea44c5898a1f7a43ec4c30fb521ee069800890f3118c0584877843e0c6a43ac4bd0fb921ce26187ec908f211c1db4807846e201a404c385101121c632f886f907a1d22436c52f091921ae37886ce90d320d435848678f1a1daa432c3930cc5218e03784130d321dfc3904861865e0ccc0d3811c88eb18e423a857e90bf089418b485d8a2a120242dc6470a42195a42cc5130901215e1c58807900e0eda42ac7110ea31d4c3a8485388be125a419c59d10651db63c1876c90a3186c32f884f907a1daa426c0d90629212e10f8312909317fc1dd8847903a1982422c3bd103b20743c5482d8a5e1c4e389882d0cc51d663bd87588df71a2c37d484389f207042a5484181ca0c5241fc3e10b0120f63c6878a90770d2c1de4825904a198241cc6470c7520de2b085ad0b2920d6297868d0e661232419c5ff0c3520c6297854a905f06e41df482d8d161e5a415c5210cb120a629780ff0cc60c8c413c7910deb1dec37a4825891a208e3c888218ef61cd240fc4610c7520763c687088ddf1a2c377481b88be124a374c6e90f0a1aca40cc0d308c61202347c06f00721a5c3be868e8e3303ac18c469f8e321a0603786810d3d205e27f854a902b07d412c48138bd608942be481181660c52407c2bd057207cc151480d8f0a1c2a3c1c7850f05202e3c6875690130cfc16f8237076a201e19088058e121bc63c686f09007002412b80a7066520063bd870c8fff05e40bb805902a2053c3fec00100de19d43bf86988cf3000433bc6790ced1fee34587128e5f1e1439747f98a0e145c20c47f78002104c33b87790e451fd637883228fe71e1437441d98d2e1df437241cd83b2073403b45b18b62093414147f1846e16223f7c44309fa153a3f6c3d908fd1fae3e687bf0fc60d841c287e985ca0eda3f3c3390f85) (ReplayFast.packedGroup 6 0x26563a88774908b21142134993800e001407843ff8e221d44386871d0d760d2c1ff4917844a0c4a42bc5930b2e208e16886108fff197c3e5c82309151e161c4871b876e1a1640e84268cf7111c21f80868a8f1dd43a8854e884f17fc3304015802a1f921c2c5d7010d00563e683850726005409343ed8c8a195a1e9c1a3035613a2132c5ef0cb5049e32b865b024b190c32280578be2106200ac7db0c821f6c3d087cf0cda1f7c256866b0fc60d0c3e582e300ae1ec400a85cf0ba2175c32c8637024a1bc441e89471226239c19086630fba1f8407a822d0a5224542678494824b0d0c358871b024a00c40e2844b00b61a140598051030904961a1860b010e198c3cb86fb128e244c47383210f0a1f743f080fb045a00ac1f68915122e1f52043c52d0a62218a02dc031038a04ca02bc4ad06860db406081bb09f219ec3ff8994802b0b8c1a1860b095a0994378883d11ce0c84331866101ee08bc29685fd002a02cc0628125024e06143c2867f00a2112c392808709ea1d3c2a740158686239c07b84ad00ae1e14102801480af0b8c01881c5089604cc35b808700ae014c3fb40158686239c07d87850d0200ac392844309ea016c1e98015084d099617183430c16099405980b9018a06140bf8051029a215c37986ff06aa0a2c146867f0cf2151a42bc34311ce1e14092812708961a122a3c6f70dea1e44331852d0a621c9434184430062071404342658ed61ac417183430c1612b442b820503fa1e640e28785112a1bd44c9879104ca198c2a3862090af1b3c1a1860b095a215c3cb86fb128e244c19087dd0fc208b448a87d5129700dc2d2827090af1dac36786b10686198c330852f0bf617fc3ee87e10ac2215c13482710c4208bc01585470f31215e2ce85a50b260fbc3ea47cb8f9e1f0c33587e30cda1f7c1a187bf0f76196431b89a10f62252c3ea867b0de220f44a3891311ce198c3ee87e101ea14a446f467b89f206ec1a1860b095a1ac43a4867b0fde152c2a786f50a5a1e4433085fd0a62112c43147bb8be61efa3ccc343026604b401888948ef70b8402a82b08cf712b41a181bb0cf5182e11986030642209c33043858fb619043e683850f421f6c3cc88570f7e0d8449187090e1a1bc441e86bb128e244c3ee87e10c161eec3d881b901821dec3e5812d07de03d44c8849890af1f0c4d0885704460c4a4d1c5f30cb1268645a80e7862a035607380d50011267e06a83148dbb000436e828e8c170e144918709107a1bf4378860b0e1d0ffe0e383fe8c170e143bc8913128e239c330866301ee03ec305499d83f60c4a39bc3ef0b2611be31c849287ff12b401b85a5088a24c41ff846f0a9d182e0b582df06c226741a7814d09a60a340c0815500a21b0435e87370d3a1cfc30580310386021c2258536933b0b7c1b083b706a21bfc385492385be248a4a5c1bb09f212b44a5893c9337195c32d86430c8a26662fb841891b7244c43582688f0b0e4c1a1878511cd215e3cc8857093a1f6c3d087cd0f621f0c1c280c1037222d449b80090e121c3438886f10d761d4418a8947122624c405580a70fba1f843ea84b907de1f7c24d84f911b5215e3cc87db0f421f343d887c3070a03040dc88b5126e0024384870d0de21aec18a8947122624c405580a70fba1f8445587d48cf7030442b43d1806e12c448b40cb819601641e8802f040a19ea46dc5290a951eee1a1849d0f760b7c3e687b1070a03040dc88db076d2656099899502591ffe35886b30de21b14190877902f208bc02a87fe932f0a243fe4995806200ac37887848df31be438f848e9297111435d894a932704bc35886f111cd1dbe31086d30edd202611781fd04d90fb634f83ec8ef70b7c0dc83bf0e1220f437884a3095e0e1440487d50fba1f841f789910ef612624c8c5290cc51e6619f83410f311eee3dd87a506c21e9a3ddc36306ee1eea4b8c28b069d1f2e4b883850f761f2c16f8037077e263e48c813292e30ee446dc7090e1a1bc435d8857825a04cc01580310f0b1de444a822f06411dfe038830a8efb015422386968ef703d4473477984660c82056c1a1015a04823b9c63709011d1e34087468ee3082c1228333065e043c1d3807700860be413e476985261afc20c476792e2147c0ad84190c920d6a3b1c64b09d11d6e32581650a7213a23a9c5630c751d1621a843109091d0e325873d06b50d5e01e809c8213118c084816101610566450807702b20d5a39ec16500111c1e19c88568cff1c1c33f46c38e0e1b0a357c7070d5d1a46383869080031d14000473b8e8a1d0a39bc7690ecd1c9e3bc87628d971de436546a98ef21aa238bc77f11b519d63bf86748e0b1dfc38246958efe1a52037c77d00dd1c563be87168db31c5436c46e38e2a1b8a00ac77b00291c763bd871c8d371e1434d467b8f0a19ea37fc7850dfd13563a984d48d2f1d4c34b471f8ea61cda043c773010d1a963b987708d471dcc3ad46a18ee61c7a26ac73d09a91a6e39d84d4884f1c9c21340878d46021a34bc6a5010d1a16350808680df1a5c03746838d3601ba00ac685002919ee3418014800319ec000467f8cfe00023ffc36d0ffd26362b0863a927b12ac49e480986c220224c4c4a3131120561648814921b05ec486498b87de164a4c4c0ff09191a7634e806e91db000447686a68ceb19d40004987807a)) (q (ReplayFast.packedGroup 6 0x299e30685670b29072e0e5807694cb071c1df4a638c0a218a530c81d13911ff6119822f0ff9297e0fd857e94bb1fec39c4a5b8df6251a52cc66310de152a42ec0eb10b919d605c80c50ce9295e059812894ab17fc41e89f494a720f42134a51871e218a301c6030bfa218a527c3b9123204c200dc01b004a0a02526c1bb102d292e16983aa9493117c3f64a4783f62862522c49506660b3c0d583aa9487039442f4a4186f20eda51fc251066d28f6222854c8237125c24981a9014e046a4abc49912ae06ac4c04825865e0ccc1c180f5104928b6516857a94770e3416e83bc9473117c23f4a3781ea0c8a51ac0dd062928ce2b3863a9463142c2404a2f8eb21e4432f48f387b623ca3c3c0bf0f0d28b601283e28eaf1d5c30f485590aa0ef2515c4450b4a187a514c4450956153a41dc1c710751d5e3ab8586944f161c3ae871f0915289632186548dab1b544a54807867e0bac1c588068e9f13e422284ab03821d3a511c215062528862b28215114d287e0dd812c943b0e2c21349ff87ce27fa488c5e70caa244431a857a9437244c40283bc932b1c7c3ae4391867e0e2c1c8474f8a9e265431046a18d421d3a50cc34b05d6252a50bc213044e002250ac5610b2d284e24285790cb122ce2db88b29423130c2414a0f836a0ee2005c0c311ae0efc005898e860f0b241834a0d82b60d6a183c1f505410bce18382f294170e2c191469f842e0c4a34ac5ff0b0d0fa640588be832305dc0bc819100be1a5434c42358b12161c11a869f07d1282601580bd0265281e4b0832f0662094c47f4a058226214a501c29d03f1280607e80f90ff927fe2d18237067e162c3af86fb122527f6072831893f70f642bf89f98c72120a3b6c76d0c3527de35d874c93eb14bc32f49b98e6620f424589b90cbd27ce1a189ec92fb08944be49f1869603040dc89308df31be4192487190e215224f7c11708ce22aa417c2eb105d27b61c9882893d7209c4a349e987260e464898827084d0e1e2b0881283130e1c1dc818906a103ee07d839093cf05340bf49e585b60e341db45af8b5e278e2b482510b292786294855693bf17ec128859a93bb0e4c33046078c0e19824edc2e903860efa4ecc733091d24964eb8679005624924ebc1fd045e09a24eac1c30d0526ee4dd813093a715942c049d18b6a0f8a4e7c3f707c507ae13881eb04dd2736120826e937726ec137439187220c8a4e5c0b90fed27260e383b8938b0e24175835f076d06de01881b70265270e1b189a583820ee2490c211124210624d0c4ed0a9524ce20f841d08e11b2633a86c891db23b4083418d832a24ca0c5c18b031a198a4bbc5311265259e1ca86030cc123864708580802b00543dc495f845a25da2a3c389084d005600a87e480cb06ec27c84450a8d005600a806511851bae35286ea927b17fc32f4933872e198a48fc0810fc51dee1eb895e861b179c329406580ca049a151c5f10cb501963e387a10fb60a8c3e7866d0cd60c5418987df0fc607ec01084ad122e1efc171830d0c6a190c3228651083201943d880f1037613e40538803066608b43bd88510faa00dc222826b0a9e1d4436b485187ae16ac2bd477b8b3a16942bd83d70fa9019606a81f1065e0ccc4b0891f00c90c361898315061a196238ec5a10bfe2142186c021061a03c4055856f0c750c3610a80d485471f1c3e687a10fb60d2c15187e30cd21f7c1c4871d0f7e0c34384870b0e1a1c4441e86c50d761d444d787dd0ef61ec449986350c6e190c3228651083224f42d485b507e6133c4d2493d8afa15ec10a843301aa0612499c5e70cb11dee1b084ad038e0d2c06084f9127a24cc02d817702f2153c0a7815100ba113408386af0e591c7625681c70f9a17bc32c86430c8a10644d087b106c6030427c89370e161c44362872f0ea205e4238854f00a20f3c21e843a85470a8c3e343ff92ce16521fdc5ff084e213c30d42a38c2e1e841d887cd0fb60a8c3df8361061a1dec0fd89c30b3a1e841a582eb0e1a1c7436986bb0c2e1f6c18c80b3138e0ffc32c86350c8a160420c8785079e0f5c3f087d5006e12bc1fd826f025e0f9411680f5066e166c169861087ff167438786a505d61e841a585cf0ca217c42b686210c76106421e846509be27143d087db0faa132c1ff85570fbd271e32185e10cb1270e3ed87a10ef607ec1a582eb06c20c3438586e113860c642b0857f0afa10c401185cf0ca2178431d84190156139400480f10302094402881f9050e0aba3bdc34b05d60d84186870d0da6252c3ea877b138b16ac4e1477b86960bac186870d0da6252c3ea877b0cb218d432186450af60f5c20c477b85d60c3438686bb0e161b841b0834b0b9e19442f885e105620ab420c8289051a1dec31d856113871e143f0477b89a201441a5846509ca1f740c084a30f6206e4060877b00ba04b439280fd0d010c361a589c0854708942f983190cb218d432186450b021064011843305760af416182a3061a001c0388169030203c24e0c389124526fe1c48936937b0e0c21349bb845a03d419b49a5934a125a4dcc3e50bf6164a1c2c5d1070926de10188d6936b0e341c7868293671c2441e89ae936317c42f08418935f0e2446749ad845a26ae1978333034e029c08e47ad838e06e43d649a98e661ac24d3c2cf03e2095a4d2c1190a7e124a2a3c5470c3d) (q (ReplayFast.packedGroup 6 0x1bc441e8a0b0ed3257433142c7858e1842159c8d500ce0acc3b44aef8fca249e31f87c28577084c53c82ba8beb084c2fa89268edf252c222876e94f3178c58342b3852623540338063083222842b58aef0c92068c14883ad14f20b4c15985cc960f17d420c484f884e213c47148d7817e06e446b4b058716211a581c655086a195a580c17f0306022c0354aff87260c8257ec5f30c8a196246ac15f0c96235257dc7cb119d2be6112871895ef0a745774af582be0602579c1c5006204c2578c649073f0e7c14d835893a316042be842f13a12bbe324835c95db176c2be4aeb8c96057c1ad46bf8b8e1afa574c5dd0ca925b6233896c8d571a74355810695cf1c4c4e44ae189fe070429784a514b1081e0d3832f03f20b2c1d541ff840e07fc33c495b8ad2082c4ad45df852e177c30685cc8ec7057c3b149f993f215ea56ec50b0ca52b660218140938b0d144e2485988be2162501c56b140524961a1892480cb12bc032400b868e002a50dc33f14352a261108a889587096c00a477d837e1df254ec5b91539276e1a589da9007000c401403d8c9600f217cc2f915c101062dc8040954716e4551493f8ac224fa428c56110a11dee2f4877a8eb7119c3ad4897912e1ee2535c5e714d526662f2899884cb19ac132410981a60422546c1f504ad28162d082eb04d1150e26b8542805303d401480b3028d276614b835c930f0f64241490b8bca1952430c0ff094e287a417c91902591d0e0d1890c8dd71bac310412180e2010c090814889930f9c254812d13b21ac21c2c34b105d0dae214845a82cb1f6c22f87dc82b30e7c1ae81f30541013624e84b1094a12ac3d087dd140a1f6a01ec165000e000c20b8743151a0d7200dc61702462afc44b87b90f860d1c3e7803d0f9a0e74026801b130224a4197833102b22b3c3f08077045a045c00482211582163c2ce87d506d62a84323835b121619621b5c4450bfe0daa026cabf0f8600f43e683470f9e225c3dc85450c2e261c56e83f50b720e741c28861041e08840048ac30606011c2058099078900f63e18abf112e1ee41a387cf0a8a185c091803d009a1f7425389870b722b743f083f50bfe24f43ca8751070a083c110800910c22b64023840d0816132421e846310e2153427581bb090a2b9606b87b095b308841078009068e2b0c3e7486187b2230a1c2c5b902460e14544886100122b0e4b0832f04921ae2550c63f0fc92a262dc83dd00822a842c149878fba1f541f88abd0dcb1f84176c24d1429013601e87c3157e225c3dc83470f9e151430b812300361f8402685ff127a08b412482450f261a8c176858f0faa167c2c4458f8b722b441c2c30315110bb61108009022e230c2c4858f0b3e0f943ea84b512ad00f63e18abf112e1ee41a387cf0c2e048c294852f0fba006c0268245007a0884004811708ce2adc24a83f3096a230a01ec8970f722afc3e183470f9e14bc3ee81230c2e006c026824915a2225c3dc8abf0f860d1c3e7852f0fba048c30b801b009a091411687e10bfe14c42948079060600f4142859d0b721f54222858910161d643b5879111c6187c4b3806f0dca0e14176436b8b9e2b0c471403d808e00f41f98ab7001101363f0804d1252083c2b2838312c207e42138303050e1e5c13e870301120d3c1b583670fca243e3df82bd8be60af2026c939001208840268961065d01361818986803709342b0890f0b5a2b6449c804d0b2a002454086110036170c2c14ae381d20022570c219130d2b7e4a7861a95bb09342d9832f15b7258402383030505243e487830305e22b4256cc929041e024c4b0490f849a16cc48748f587b216e447a4ad787c22b562c088e10ac62b4e285851d083128562d68a14912f0d243e1404d912e0924178804d003209fa026c073009a225a568c961130201da140c093009a0a02567c249074e0cba566c6470cb12b2e3a88a3c959315a40044ac787c211fa562ca2b15871dac405858895830c0c01e8284957f1f0c19e87c6957b167c2ff8a26957715a41238594957303ac43b4861800e218255bc467022e126a55ac4470392153a559c4470a992ac60ad8182834f0ccc0d3832e955f11ac31d4aab92060f845558563155b147c28684189557240c074863909092aa623180a70909010602083dd08152a9e0318180921f0cbc141804712c105661ce8331065e09241228a9305ee0c0c03b81590342243c1504aa5871a18243304aa3808208841424aa1885a117252aca550e912a7e1c988ce953b087c4534a9b8c8e0d6a54cc4f9152f152c54aca5912c70e0c3a483310e66258a549c1cb07892a461c98426951f120406c8008951b0b2c1504a8b8b8e0a82194c0ff07260ca441388ce8d732584545807682571ae4095432987260ca2545c11506612a26023828494f7071c1a58a7a880b1654202859a950f037c2618486950b030c016813290b312cc42c47c584a20cca3dac145002e05223d9c7c50f6a0ce43d947c5868a0cec3e2409384fe024c1404a83868e0ee2540c22114ff083c0044a7d85d60d141db4a2787ce12942978a268bdb17b42ee841894f700dc258813294f30b2c16781f894ef0db41a84a7589e214b42a54549888a1522539c10f066929c6085888094df044c25b885294db052c0cd814694d716a445e43878b520e1a534c5230bda19620e5c1d70395) (ReplayFast.packedGroup 6 0x1efc14986470e420d741d4890d1715100e252888a833f193434a8b688287214c22f83f3092a120424184d7080614fc0cf81428f4b14b44d0469586e21e921d5c59f0d29079646887cc833b06740f283aa8207040c3ef402787ba009c54482f31545040e081881d153221d2474c63d0fb521d6081881d10ea23a402485b9043e018449d831691d30fcc4748841098d269e072887691d3229449d88e913cd040e3e78875093a2ddc3e187e10fb621f425b87d50fba0f9c297810301ea12444108791135e1f3420f87b1151a2a8220fc3e70a5e124441087910e661d240e08a75037a107c4fa8663154a181452841038fb612dc3ee852f10ea1f8443e87d507ce127408187b10382122c3ff87331042181430487490f2229d40de841f14a2198a468c52f07ce269a445c52f07ce1f2c29783e71116122a466c6c70ea9222e0e0852f0e721ccc3fd87490772283c53a81bd083e0e34431860513e9040e297881d093a0c74091816b119a1f341c489af06be1e5c3ca87030e3e0d44248852b014a063c0aa888b0205233606f8b8d119a234403b4b8d8086074c0a04b7788da230a52ec661154a181404349a78f9626ba40ec81d10ea0c5418981390666269c198481d8f9e1f7c3e18aa1103a0d143dc481d8f7221d45bb86410f620dcc0e0887d093a1f843ed87d5096e1f7429783e714ba2de43e689af103a2c6a52ec52f06e6070416f8a5d077d2de63268b7896ef0a445bb86410fba2e343e68389135e1e5c3fd870316360d440d7814d10fa05ac32684c7163e037c0bf4b8d90fa2a3642d84c686030d6419782c915190a46148867306012e2e32c86570bce19ca5bfcb7f0cad1f062f989d28f4f07044e183b90f4e1f02559c50f02fd256e1b882df076d0b4e16987c88f4b0b7c1df42f9845200220b6c16d06a106fe126837306e21e9c3d2833312b62c1c08582f9001106f60df8ab2836306c40de868289db152c20f84ed0e2d283e1c78a0e971310bc1f14b878a1614742398a1308312e1632b865916ff17bc33941b5836a152a1f1ca6b0bce0f8c012893e9533042c09c89e7843a0c5a43ac49d0fbe1f3c5bf87b10382279c43a887d0a5e2a624f3c9e7170a21043ed4b8588da131c089833304a22e0e18a893b81a20384004474f8fbe13e43e781c10fc619cc17585a512761d3c3aa85cf0ff60eec1bd83630fca1f345c0c6470ca92dfe51a89e696fb18f43f249e793ce093446184b709860fc450a49e78fbe2ddc3ee852f0f861f3c3dc8345093a279c3d883730382230c26187d50c7e26e45bc87cd16f70e244d9c9b3138526e60e083730a5e0d1416f83bf0e121c443a88561147a26e42d487e296f32da438887510a9628f42758b1c96d31efc3f283b9077e0e0c175897f15a62c724f3c9e702722da24f3c7c30f9e1ee41a287df16ee1f7431f87e51186148442d87cd06be0e244d787970ff61c0c58d8351035e279a42dc52110b6191c33988d90cb215042f684610ec52dde25b88c296d3033c06d8b68936f0b7c4db4b698f8a0022474c467022e02c44748ab6843b083410e80089673119c08b8b39016128ce447831516d20c4a509c6431465221e50989c7110d2c8e2b48b2296eb0064012840a96e70364076800896e3056c0584b6f804616025b6c5690b35178e2f1858096d7093419a4b698042002202ec5d700ba0ac25b3c8d500112d961f082270b012d8e0ee81cf00ed2d862f485db08312d7e29187b0916f086c45b4b5d896e234a5adc14502960444021807696b3119c0044b5783a605045aac0db019e00222d8c2f30b6118b604d862c96a7144420c4b518be61602591c2510b2d23062618b3c80c3091446040278442018401341e580e607923ebc75316911f463e8849f09561f4a3e8c7d7094a1f4201dc03b02952b8e02281d3029523ae12683328f6b00fc3da8147012e008413e48878c8a2d22180c37106be1efc44387cc85230dcc1b8835f0f621efc3e685ef0c8e0a44180806305720a5c2918b228ecb1d9400447c98b3623ac2ca47a981ae2b8a3d3c7a906e60d7c3d347a98f920da43d44b27831e2c9a291c50f0a4610621aac5e10b010ad61aa828705692d3e233863a969b12cc5a48a389697117c31d4b4987be10625a3c5650c752d163bd84189687195c581850b0831292625c851314910906366824096830f6c2434b3f8c9a0dcc58f8b22967b16ac2b088e51362118428587ec8fb30fcc24947ab8fb2146c3d54b3b83e20952596c45f16592ce64748494966f0da43e64b358ac20f7c31d86491667192c20c4acb88ca26c2376cacb0dd92cc6323898c965f025404d828289c3138431d45df8ace19242ef4b2d896a1fb2595c4650ec52ca64cd85170a0e1064485c64312152c9e05281551116041a592c3dd00112c8e1af83710f9a1efc590c647134524563f087dd122a1f5258fc7db0f6214843f2441f8a96107c2a64b1d8fca1efc3f186470bde196258dc38906be0ee252dca5b0e711a3e006868e8fd30dc43f4415982b20d6a58cc1d507892c5e10a8229162b118c00441f583ea0952589c34506e2211a588c203062126961b989a488df11bc2cd4b0f8656166a52eca5d09152c363238358961703dc1924b098a4617c432c4b0586722c12583c1a7159e01da557c3ef155d2356128832e85770cec3e342b391aa0a4c15982ba92bb)))) (q (q (ReplayFast.packedGroup 6 0x152c33d854e82cf234c22f87c301ca1204569816714261f820b3c50b0f6207043e3838b0f9208dc3d987bf1332286c16a816702132b4c32180e513fa0a5c389822306b20ae4084895500e60eb23d9c2df14351d3e2858b4889af2a843dc874f004e1ecc03884bd08da009c3e3838b167e1f7446787970ff6256c1dc87bf0382135c3d8474f9542009c3d98071097a234c3e3838b08be11b43d88b3f03820ee44ae870889570f742c143ff845a0ffa0d1c6030cc1059e3e68805138503860d1816680e301c43e7407d8a9e01f40ba40cf846e2bfa038c7b900e2009c3e488410716230c3ed863d0fca033c38487110de220f43a880dd0cc20c8448985fb045a1f8448a856109561d3c2d4859481bb14bc4b540cf8382270c44083bd0f9a1efc175864710be08942f987e31716038449d856513a101c63d887b9004e033c46180dd108201c43ee48af8cb221562f6867280e30e2c46787970ff60c643e48215044a08a43df82df076e0ef40d78070819f1ee442080cf11851c4e45d82230011033e01387c90716037425e87130a52033c3e6885f0f7e248c38486f111ce03d418c8495042a08a45ac47138716009c3e480dd019e217c3e687bf0e26248a41ac6f1146e25ca067c0dd019e19961dd8318821b14a431c866512be0c82067c0cf021912f63ef87cf0f72009c41a84bd096e130c3d887c7071621543ee87d515c21f9242ac027097a12dc26188350f621f1c3e487d507161f744ff87e1093a07041c5852f10aa20b432689c311021f345c38b1c90ab0bac42a8a3c900b201457f44bd897a1f7a44cc5ab0ac222e2440c2df06ee0eda25ec4bd0f9d21d60f98008897b1ee441a849d10820e2c3ed87b109f2070425e88750fb912f641a87b103821f6c46188410716009c3e4849d097a1f543a7888110b61efa440c38b05be0ddc1de8a1b108e1c243f085fb0de216a42b089750b29216e18a88b51275210601387c6906b1f7c41a87ce885315ec2148458906b1ed401388410f721f2406f8aef0f8e0e2c41a87e5119e1e5c3fd8853886e06fa420c7b501be14844124835896e1f72412cb8b1043271c31b8645169212123e8c64717091f263e7833f0f8d1ed651a88c2821b043416945b18fc215c62d187d4886f0b7c520441f82be2aca207c22d0b3105f60ad8a0d0c6e02c2038c0090f7e0de41b087e50f9a056c323817d02fe0d6c1ae8437059601ac03883ac877708a4179c21500110b4e2338b7083ef0b7c0dfc85f0f7d050e24f87da804f050c4258026820703440858146804f1f7c0138aee81b7220402640278f9e036c0818143004e07dc3e187dd0f6206fc0e088c305a6129446087d485a71f74297824d066603d441a87090e920cbc2a584eb049a0ccc087838307760b541798043026e01dc46482d285e709342d882830fc616cc51e87d483a716b454088ae81b7040c0a1802703ee0934326816b06661f7407a810b021e036c3ed8b1f01be216c46487c914960cba06dc52f049a127c24688210f2226bc3e68b07104a010c0e985fb02961f2406d8ac883ef0934089893916d622943da800883cb01241ec85b90819067632b86550d7e148a079c5b9081a0184592409781be2532026c0e30011009e0a18103004e013404b83f5009216e4030840f081a0f74004810b0292026444c40978206214c0248113029224b40ce809701e62a8c44081f681e716e402481130292191c4968899012e02645518285082203cc2b880ab0c75013608183f310821f7429783f30fc21f543d8804d07ce107c07a833107062bea013c1430206079402487d10b72018400482f301b60fd453680268fa3042c067814685e72d5442941e58206050c1f98841148a283c1f9884105e6079406f852115561204464846314fe22ca0f2c7e10fba1f440f287d4948b040c0a183f3108216dc507c7dd0fc21f8c55e87d485e716dc567864711b201dc179804303a6224c14281490442042c00449b98ac617324b5c49f10851e9e06f87a692af0bac3c248418226255a0a1c7df02861f3a34ac28703f1135e06f85210f4e1dcc5bf41438286040c3f084d710821a543ee852f0fb628d43d881c109f2127c54b46958226214c3e2893a88d7139423544d782861f843dc81030f860d14461846d09ae1ec40e0863f0fca1a543e6838916361c2441e89af0cc61f740b2852912d51a56236869502ca2cc234ac7c306e607041a2852f167a1f5425289b916f1135e23687c3068a040c0b580df09ae1f3434a8aa089af040c55088d310b50a461a283710406220c4ad41438fbe1f3c08189e705221ee43e683890286039406f87c30f62135c1a289b30fb9050e18a81030b0a11b43e1834502862bba26bc11308be2914198429193ce0a4407280df01c6034c3dc87c30f6200241a281c106e6135c55041f78226117c199800903ee20e2148c2910fca0c54493440387b216d420442918206214c3ee852f0f72279c18a885b0f861ec41a282910382100c0cf87d50e1220f449e87e307b2179c2da89f893cf222c46189a1944624ea468cb7d0fb5222e45683150f8521d62978a5890a7044c0a3881d828a024444c47a78a421dcc32c41438f9a0e243ed869502d61e9c384883d135e1f7408981428d2b1f6c32687b1163e234c3b984810fba11844d787970ff627043df89990cb1135e3e180b3136e) (ReplayFast.packedGroup 6 0x29a414d841880df0c540548a3280b7191c1ac8a9b029a071c02d805f0f620674506815f0ce629a42f684190cb20a740bd88410011017e1bb83bf101a05da02dc6990c8e02cc060867506321ec40f48a0d05f100460068389002213ac0e440118d22071c006838d071e0e241c184ad11861f343df897f0c8e2a6c5c2814d09ba148c29287b108362c0c06086730c2e1a7c3dc801100b606dc35986bb0d8a1d3403e405b8d0201bc3968693089a017c44740118182071c2568a7b00b60ecc008405f8d161b1c504805f02e9016e1fb80c1006e29ec35b8689070e16c4138400d8d22230c0068053869600e642587b8801b014c3d884f90d2203040e384ad001a0ddc0e087090e161c34388883d0d8a1cbc35d875102f211c409987a5036a153c212805507f222d40f3400d80a61ec427c86910182071c256800d0fc600e43cb878f0f2a1fec345872f0ea20ef451d813308e206d40428a2905d61a3a01cc00d0fc61efc02987b109f21a4406081c7095a230c01c870d0e221aec3a881330f4a06d42a784430cc2020c3014039838e0ef4175869f0f71003602987b109f21a4406081c7095a185c02d87970f1e1e543fd868b0e5e1d441de813308e206d42a78085001a24cc1fc844d00721ca416d806e80b7185c02987b109f21a4406081c7095a01fc385870d0e221cbc35d875108e204cc3d281b50a9e020c499805a80ff185c3df80530f6213e434880c1038e12b446183bd137e1f343238b8501721d543a5868b0e5e04cc238807f079e29643308531057e076401b87d50b6a25f205cc7b1137e071c27c80c1095a1e9442180dd036a153c04285290fba02e420d843f084624cc29287d50e62136434586c7025a05d407a80a502ae237c36087e1154a1a7205cc4ad038e13e42a7843d010a210c1de87bf0bde0b54491405b87f2079a029c8c30d22016c33987e301721efc029834b01cf267c062ca330f71014e17281c7095a0ef4384870b0e1a1c4441e86e10d761d443d28443018a13ac469865b0f9a173c45a836100a5031625681c70e221d4422187a50e1220f40da854f0896068a05cc99b1216148a02dc8c300b601ee4cf8a3280a70ac4156805300f60a3414589cb0265016e3dc8691038e0d2c02d87490eaa20f43fd83bd05be02e446180270cc614a4297818681731a440e3834b00b61d543fd83bd0d16230c0fb8a7a80b71a4407387090e1a20f435d81310faa016c2758b8b138e18d43228b4480b71a4446180e70e1220f438686bb0262071c25680270a9614a4297805b05be061a02dc6910696039c38684ad038e152c297854f036a230c38486f1107a1aec36981310e161cbc3d286170702079c02d803115e6031405c8267045a2454489823111d90e06408893283cf113439587290e2e181c03741878faa16d43df81e71026158c2914131838e12b41a5802707ee00dc267813101ea198c1fb85290a5e1f7424c849507e618dc53483e281cf1a440e384ad069605ac46188ad004e27241de82d505be0b6c174841d09d613d421481870f7e021c2f78b850b7e191449080e683cf2e2c4e386350c6e19145a284cf0f7a1f4c1c387d8830f185c326854d089a1cac394870500de0e040c3834d1586079c039808b0f7e13b42f785bf101d10a634888c3083a13d4275802707ee00dc0e3834b077a19342f38b8b129a196c31a86470cc625545618629013210a220ec1c706960ef417482db095a185c0da854b0a9e01bc21e872912b6113420e82d50bce1f542da862f0bf619843c7872f03ee11c24adc43d006e10fc4aac1c706960ef417482d50bce248c4a6c34b038e12b43cb868b026607de05981f6924719842fd862f0b5229743f041918a1e2caa008c0c106961acc35d86c50e5e1c340bc8471077e0ee44f289db0022109416f81908d23009c3d04039895a11c42a78133010624cc1fc844d00721a4439648d38c8e195a45ac661116a198a464c30d171229aa45cc5e5052e0ada177c50f15e907660ec82ee888713d4221854e916b14c430148af8bee1962447c7550a9d2106114831a905b0f644828b1709052016071888c8ee708dc5024769806a1ff21aac985069d059e2b18354804f009c3ef407188c228c2013c7cf105a009c4d387c315421da4447884106720e2c41680710fba059c326846d0f622c7c06f8773100901c619c838b08be234c03887b0911f2104326882d08da12dc3ee888f0f622c7c06f8824911f0ce41c58166839307243df488189d6135a429c0b306351f462a48b7683931f443e641b58a6206d2042c1c9077a02142a7482d915a1da601387c30a93223c5c141c183820ddc1dc4027804e1f7a26bc52f094a1522013c0270f9d12f61f8859882cf20b44d24109938e1062038c9a500e21c22070c35901c20d7204bc76911cd01c61c5895c804f01c401384d702ce025c3dc87c90f8e1f943ee87c30716233c3cb87fb071610dc52187be812f1ee4420838b02ce135c03884bd004e1f243ee87c3012e1ec44d987cd012e1ec40e08027071620b40844805900a1202084c6470f621f2444083bd0f7e0b541758b85021217bc3f14097812e148431b880588c222bc32b41678f72059c038845f09ae12f401387c90f8e0e2c3f287c301ca1ecc38488528f671bc441e876906451c4e51b88aa82cf1ee403884bd09ae009c0b343ad954a)) (q (ReplayFast.packedGroup 6 0x3431e82db0fc9016e02d8b7680bf1f0c3dc83450f7d016e02f80e701c21614057848900b61f1c0068545071603341a0805f01e21f3449b83630e121bc437e883d01f60d444b3866302a6020c11f40f181c202bc02f87b916fa15842d6821f10722b2c2be40e180be0384073c0e70f61038606681b900b61f843e3838b0682017c3dc80e10f2e1fec1de82e50261038602d8a1d0f8d02be02d87c7001a0e2c066834100be1ee45be86170fba03fc05780e10f62146c07887cd11ce1bc438481b50fd503c63d886170c8e196443380f10632085c10e820d02b628341ae82cb151503c63d887dd01fe128c06a824701e216cc2cc83e514b6123a078c3f10b5a1662070c0cd01fe128c1c5834109321a3435840af8fba016c3e380cd06820e2c21487e080b703345be805f0f7201ec3d881b900b61a7c3df82e504460ef4384883d011e09341c08314811f109c3f0405b87060e2402d87cc80bf003402f80cd06960bac5be864d024611b43e3838b07221f8404787dd015e1ec428d80f10f9a2b0c0d783bd0e121c34378883d0d761b4c57f86630cc208b407040f18c8e17b418940af87221f841c580cd06960bac0dc83bd0e121c34378883d0d7627c43ea83ef097220d40868712811f0334175834b00be1f1c1c584a301fe06cc037c7b1133e0ab202fc05f001a03341a582eb16fa1934091846d070a023c03780af0f62146c56181af039a0ef412987090e1a20f435d86d30cc61984070c5290bf603843ea893103ee252a070c3ef097211ba057c05f070a023c03787cd001a03341a5893708461c243ea883d0972198c33085290bf616ac39b406f8f9a0034066834b05d62df4326812308da1f7403787b10a362b0c0d781cd077a094c384883d0cc217ec2b0859b099e1652037c0cd09460d2c17581b9126e0d8c060806f0e121c2c38680fd107a1b1439786bb0cc619840db85330346180c238842502f1023e1c2805f001a0bac5be80cd0c2e191c04780f1015e1ec428d862f0cb102be1d38647069605ac0dc83bd0e1a1aec4f887d507de12e44f7890101c202bc32a86590a2e154420c89730ace172c58740af8c8e219c2e384190bee0c1c5b682a0811f2df4323838500be003406681230c2e11b43ee80af07520e9c03b8079079e1ec428d81cd0cb2219c2b089b11072107c17784df01aa023c2ab8251080a132a1e7c0cd09462df41a582eb037203041de806f0e121c2c38680fd107a1cbc35d89f10faa22642d58501079e068c23840af96fa191c1c2846d015d0e1602f800d019a0d2c1758b7d0c9a048c23687e1070a1f342a387850f2e0d8c3fd87b1077a146c0d78ac28c5f26c429c8190870b2df432387e10b42017c00682eb070a1ec428d846b8cb2173c1fd4385819a0d2c17581b91089017e1c487cd00be0e0c00680cd16fa03c41c2441d863a0d2c4dd841b0d961072078c647024611b42b086290bda20e418c846708ca03c44d88b6e870b017c5be864708da0e0c057ca9b131a02bc235405f87121f341c18b7d153605340068b7d0c8e03341a582eb0fc217fc2d086290f6206e41c280c10cb213ac28b850700be10644bf87be870b0bac2e785f30c361efc3bb83770ff60e12314c6470a362bac084cb0902111856108831885a7045c169418d91ce259c11f818d0d9a19f41a880a5020908fe11f8afe8c171bc43bc45ed8ac22d3c1dd45018ac222f42bf89b109e700f41dd41a389e614040d141b58b5a06d2250c5ff15bd033606684a0868b0d142f6450f868e143a303c66b122117d610987c08bdf0e6430545ed86e226da291c2df1625143e1b988d685b719a416d433f867e1dca27ac4c311e513b62878afc86730ce450544dd83ba2b62164c5650be907d616481f4894312843d044cf8b560fc2250c46d0f6a1ec20dac561116d03360da87a10fa2033423687bf10b6230a066c2b30f721f0c0668290893306e4060812c889b0dec221c7c30f7e1f34042885e885327ac21341b383720304037417b836605ea211c9f1123226fa20ec1b313a9106e0f589cc847f0d3c0f7823e87ff00dc13741c3838600cc4a843f985d61c6a1f1c6310c66177430a422384460ece1a587b9068e212c3e1438787120d8c42443818666029c51942f992521d9216dc0810a2e141c20c85ed14490a2e334828a857f010c0a54223857e2dda108c2230422002215fc7a10567268418a42ad87760c4a14dc5a30f710a2e2f387f9116507de0fd8852836b06d45bb41f387ce0eaa0f3c7b9068a1f0a0e4c4170c9225ea0dac63d07120e0c18981b50f9a0c543f2893b0c8e07cc1ac41b58f361e8c18a8647153600841ac80a910e9067625083e7091e26542c64187918a010c0ef814a82f7070c34c41758de220f41ff8afe82af085446e400d88da22b400687c282631a7c3df400d933a003206ec0d50f6102163df80850f6100361d8846d001902e623381170929021615980d4801b00345be40838a6e1cec366407f891e01f64d4812e80df20bc1de400d801a1f7a008c7470a6d00364618691001a0e0c1c4801106961f343dc805b80de2a6a008c00d07120e0c00884eb09f21f343d886471536067432c815f10a900460088691038e00341c6838f07120e2c1c188c30f8e1f3454d814d00de1ee416f805b00f201f43d880c100bd01f63238359033a23640af867300ee) (q (ReplayFast.packedGroup 6 0x1b4c33186610a6617ec0428173036725143d8417385be0d2c0dc8a0912a204cc07c867f021a193c28181730e4a1704157410d8bb2174c392408583fa07ac133859d081e16c2014c7b90fca2344493838d071e0e0c3ea8027006e0d2c18e87e5024607fc3df82df010a0de43ef81c7096229944a887090e1a1c4441e86bb0da61d4453d80b3014200a4244845f0d5626ec55a85b109d62cd44a940298faa1f741f8852f005227d451e87e10bf61f8c2b0878c810b0e0c0ff87bf0fca02140be87b1021a040e22f810300c219243a941038966117c51c81b3020507fe42f80ed01b225fc00482c916661c820bec51501d61c6457583bb02fa2aa450686491691043616f87d5004e1f7425483f1071a0e0c01b834b037225441df80f50e121c34399880b0d761b4c08685850ac2107419b859d0b4a08b42c987e304ce183452f8b4908c22cd2086c7d50fc216c41f3810c833f2134519408586f20dec3df87b1010a25fc5758419063214640338ab10421040e081819e83e717a42bd41318c962d22014c52f07ce168c0988029144e10fc2238a62836314bc4fa886f1499067e22f89010ea62d320c6c59f0b421eda0c4ca57062d0436086848a830f0e341a38a01099105b61a381b9017e220c1dc4097907a1bc404b4137958e2a3a09ac2eb07a2200441d41318a5613bc34340298a9a1a841fe402787621e8401380290fc60b6c10b40838ac62bb2030c50516a50136069804c805300a40fd87a101060ec401381310982018410b85131032038c0048135019a1ee209ac7c304060f64082c5f50f7d03361ec85b9114e20144fd40618f42020c3e183b1004e04c4260846d0faa085c2898b3f019a159409b87b902da1f3409a83890f8e1f9c03081b50be61f843d385470f0a1ec43cb879305ba1fec37d87030d460ee40c488e706a206c40a886a903e60412030c083026211b43e18217167e04dc3dc87a10762009c2608513019a15940b681350f8e1f9c3e6838903d2185c01487bf0fd6082417287090f0a1bc437e883d031a239c4b3806082db04dc3dc87a10262020c3e183b1004e130410b8513019a15942368b3f0c2e00a40fd8b210f7e0b940b681870f8e1f9c383822d140607e414c8611033e1f842d68aba833f1a1447e41878a26191c3ea820d07e20bb43f0859f08d505b609b87b90f4204c41d880270982085c28980cd07060e2c49487c6826f1e8409880830f860ec401384c1042e144c06681e908da2cfc01482030f7e17cc59087a70f9a1ec41c489c50e121bf441e834f06a2259c33085c1051e05440ff86da826b00a40fd83b1048a081a066c1f710320022030c23f02021b22014c02901061f0c03087c70fce0e2c3d081310762009c10b8513098220642368b3f03ee0024107828b0fc603343df81b50be62c843f087a70f9a151c3d887970ff61bbc38183b902da0c42066c029042e020c3e183b10f42009c0988513098220640fb8009041e0a2c3f1846d167e01843e387e707161fa4172870b160a1fcc2ff83110fc202cc47c8071136100a603087c70262020c3e183b10f42009c10b8513098211b43dc802911821fb459f87e10c6e201c10e87e2805301841d880830f721f1c3f381310f861e840138217098211b43ea8b3f019a0e2c17585a514fa1c24385870d0de21fcc3698339062200a413840618f4204c41d88027042e144c2608819033e04d40718049001216e40304135833e1e8409880830f860ec401382170a26130440c846d0faa08343ee83f1167e07dc17680090fc20914107856507ce0a2c0fc87e3050e167c09a81370f9a0d542a34137833e085c1d887a1004e04c428984c1103207dc004820f05161f8c3ea820d0fba0fc417687e107ce167c122856503f204d4529876b0c8e1dc43df82e5094104d62ff824503d21e8412d831d02620ec4013851309820e0c1c4838d030e22743e6810f026e04d414c827d00ee026c03c8557136a14a4365823d145e16320cfc7a102620ec401382170a2613040cf87ed0c6e079e23081cd93621962071c0e31681067e10b83b10f42009c16d87e3042e067c0e687cd0f4204c404187c30762009c28984c1103207dc004856508da2cfc0f387b905d6255c4e288470fc21c2c2fd82510fe6166c18883f1016621620e6c7a10262020c3e183b1004e144c260881903ee00242b2846d167e079c3dc8647039a08741f887e305d60fe442389df0fc1067e3d0813101061f0c1d88027042e144c260881903ee00242368b3f0faa079c3dc838307121f3432381cd0fba23543f085b107ce08743f182eb0bfe0eac3ab875f0eb210f43fd8791033e24f40d789e0843b19a418641f787c207da10bc08315dd0836537811311d60fca0fbc0e3090d061e2608186839b117c5378a3903672cd41f941a38ac216a449f857b164605e601280088263020c461410d8cba161a081c6370c92192c07ecb4908fd03ee01787688077038c01d40f18ac6176c472408381060ec43d087db01ca009c26080f10fca144c40c866481e31e8404187db01ca03c443b87b881e31e8404187db01ca0ec407887c7004e13041c587c9062e290c1dd87bf08c610dc241870907b215dc378883d0cc217ec48983210f661f8411684bc81e3020c1d887a1004e1f6c072831709820eec085881d0205038602d80cd85b61f8a041c05b0fc6) (ReplayFast.packedGroup 6 0x2de0138123001e00040058085015e1f7c0e3864708da1f0c32683b1054a0dc45c5850b15a62c7c4d88563017e195402f8673116616dc0fd8221041e15ec0b6800908f211f41c58b390f8d02be323845f0a2612cc42c8659158e26c429c875b032203ba052c0b7014a04b2042c8c30017016c005407b88da193407c405b909a0ab2029c053004d002e005800d0fb5002e007800109120b6c3f1805b0fb6059428984b3026e03f42b28b4a80031f5400780270fba002c3e6807b015e1f0c1af80a30fbe0b6c3f1805b00021f6c04287bf0a261ec42f98b2909da271c4d18419169203f403385530875028e1c480a2810b02fc0dc835f071212a40b689370e121c3437e883d0d760d3c3308a85026604b416081ed00662802000c00100161f3405787c306be01ec1c483f10fba009c3f482e50f0a1c243f0868d05da1f1a000c00b0f9a02bc3e1835f00f60e241f887dd0faa009c3dc803713820b7c10182910a461c2438680b7018617ec37886fd0da602144a3834f04e2099c000828905360902057c07b00161f343ee800f0c9a0ec405787df001a2dec3ed80f98f622c7c0758824815f003c16d87e3015e1f6c28980f90f7e17cc11289a30632238423d80fc81f3003c16d87e3015e1f6c03d800b0f9a0e243ea802706c20b941db870d0da603e43d880eb033e1ee4523831a81f3003c16d87e300161f341b080af0fb6023c00587cd0712009c0dc807b07721c2441e86610bf61c3436986bb001e1f543ee84a907e200dc16f89f1141202145278133076a1f6c07c80b30a26000436681290fc6208410e4129884e259c2d2841a80f7002c3e6800f07e2009c1a0834b068e088c3e387b90f861f6c10f82ed0d3e01ec18b87e10f7e1ec407680d9037200242b288b30fc60b941c3400b8faa009c3ee84a9001e19341d886470252002c3ef800d038e14bc3ed8b8b09d62b4c58f854b0eaa1fec09a89a5077a07043e182d50f7e089445c4135804e071c297854b0eaa1b1c3fd838312fe0d6c3df814d06ee05dc1df80bf05be1f0c047c19f0f71002e094800f0c8e04d43e182db0fc6016c3ed8b3f0a262c8432c87bf13621184005808f0fd21ec43848763107a2642005c00f05b61f8c02d87db0c8e144c32c89b108c22c843df81350f862cfc09487dd0faa009c1c186290f62263400587e0811f1f0c01380bf03720fc43ee800f00be2a0c0b6870903f620f4346828b0f8e1f8c176808e801702fc0dc84a905ca143c1df800b04021c440c380330892015434b4135801e191c16d87e3015e1f6c2898b210cb226c4097c03d055904a61d98026820f0d1c3e141038b8e0d7207ec6370c86191407e40a394c226ba050c0bf0dd1004e3778310801f1f94493800f0f8e004c24480a116fa1f6c0b2838b004e0d043f2801101461c24378883d0cc6198429485fb06460c8407a822d106e0fcc24d40a3804e27241dc87df0372028a050c7e5124e028401440a38f6212cc42e40a1804e1ee40098489001e1f1c1c583410fca10dc3848b7d0fb6059400787c7071620f433085fb0de2004c01383410faa244c19087b30fc208b4259856112f216543ef83e50b5204d43f14013801e1f1c1c5802706821f9400887dd0c7e1f0c009821f16fa1f6c4a386f10e120ee40dc87190f61004e01387e50f8e18fc3e187b9002600a648b87be80270e2c1a08949086d003e3f289271096003a008c36506ea07f2007c31d0fca1ee401487cd11a2003c00887bf0146117c24487e506ca0e243ea8027006e0d2c0dc89370e121c2c38687110dfa20f43c186bb0cc619841a8834f0a5205440a7815305821704009849d0962125429b80f50e7e1d0409487170d3a05bc22082e90d2d004e0dc834b149e04cc355810702e205bc17486970d4e193c210871680232344007845f09121f9401487cd06ca0e243ea80270f7200dc1a5831d05be2704384863f0dfa20f43e180130f62198c1a8834f09a62c9c0c9828900221274258885d0fbd004652781c3038e0042009c0270fca00a43e687b90696270431f87c30e1a1aec384883d11a2003c22f836507121f5401b831d0372028424e86630a5202e424a83bb01ea0622007c8d10fca00a43e687d5004e1ee401b87dd07e212a400787bf0026028e3d88af9124d004e3df802709520d941c48037069606e449b8a4f0e121c3431f80f501f21bf441e86bb0da61f0c3308a09026602cc1a8834f029a0b042e088790dba07a40f681ef0012286413683e10fc616744be400f86ca0e241a582df13821c24385870d0dfa20f437087830d761b4c33186610a6a14cc2fd808502e60d441a78289001e05ec35e815501f2028c097400f949e04cc07c81550cee1b0c009800f021a0ac2014c7b90fca00a44688927069a009c1a587e50faa0c3c0fe81eb02061f7c10389c90f7e1c3442f86bb016629ea103c0270faa1f941a6830f03fa07ac08187df09620d2c18e84370e1a1aec53d80a101661ec416983bb0e31028601381b906961f9421b87110ea21c3435d870b0f061c2441e845f09121f5401b8a4f026603d405086630a52065424a810709661abc3ef84ff14ea043432741fd86f211320f5c7d5004e1f74254830f069a00dc1a581eb0f7e110c42f81b90166263c1dc41eb8faa009c3ee84a907e200dc1a587e505be10dc384870b0e1a20f437087830d76))))) (q (q (q (ReplayFast.packedGroup 6 0xb9648287e085bf22ac3f0424f849e1f82129c2530fc1092e12587e085bb16443f04247848e1f82128c2510fc10b6e1f787e085a7183c3f042cb8c1a1f82160c5690fc1093612687e0857316b43f042af8b661f82156c5ab0fc10a862c2881484af161412b42598b0a096214dc59b0fc10a5e2cc87e0852316543f0428f8b2e1f82145c5930fc109b62c2861284d315843f042678b0a0fd2121c58507e509062d487e0847f16142de423d8bb618aa11dc037113508e611285630bc507160e2854e815302a40d84223873a0d6210ec92f13ee1e1a10bc21b16a1084610788a2827b2d8c09e889e83cb130c0f241ed879a0f2417e88a0839708340eb81cb114207b2106c3c9079a0c244504207873a2c62100c45f096e12020ffc52103fb179c335865a814312c401b80a083f30e6430541f381fe21b20f7c931126a252a00bc31506260e84486801702b107b617a83c683d70f341e483a5112107a64e383e103cf241c20c41d981be06120e3ca7913a5070e0dd80a08383147c1ea8a86828f158449540db809212dc08988a501b6051a0dcc5b9095506c627187f4833f088456040a38102028c3218ad2832b0d441a7814f02a2265a0c8c7cb0ccd062606685b9120629fa04bc393012d061e1018268830702fc430417d8b6a24420bdc6f1064905ce2d183fe82631924098417189b618ea0b6c5d506fe193a0b4c52f092104d638186fb06420d3c116869482530a741ac4107800e15a4557401181520042081c0d905e503e6231846102d103c60f8832e81c3065419140c38436059a052cb4903e5028e5748b42810710d42fc407b8306022c0bf4033808e102a016c033005a014a02fc8b10be222f2025c5e70ca9009e12181f8802f192408140118c922762006ca2d0af9002e10483108003009c00080110c9a0034236800b0f8e0e2c1ec807b0f7e017c3e18b3f00962b4c58f801702cd01ee006800107b2002c3e3838b004e0d0423680110c9a012c2858ad30a26148458f89b10ac6059c47a87ad06ee23940fd87b9077216d42d5870d0fc61f84369833e809700340008011165a1f7403d804b0fbd01ee00587c70716009c1a08828809712fc02581e70fd9014e1908323047608e444a400b801a11b40088001004e048c1d883d90106014c3df85f300be1f0c0838b3f0016147456988c70ac6221447285b50ce5017e2f9822515a9014e01381230002004400680830fbe071c236864d054a014c3e1810706e2002c2858ad3163e26c405f88f500bd014e1d8802702460004008800d01061f7c0e3846d00f6014c0cf83770f720b7c1df87110ea2002c275851d15a6018446381650ea5002e1d8802702460004008800d01061f7c5968b8b0fba191c005408387b2144c52484bf01861fb4243846308c226c42c08021001207c44d54061894e20c2025c4bf0a2618dc47888c6801b1f6c006801101c21f6a008caef11a200041ec87e5002201843ef846d004e028c02587b90696020c4e487090e1620f43c188cf0fba0594596848309d603b406c864f077600242e789d28107009c00088d10146012c3dc834b07b21f9400880610fbe0e0c1c487cd03fe1efc16f8a650e161c3c3c186a5014a1f8c2da80830f6213fc32785cf010a03644fc40a391a21f94008802700c21f7c0e38001093a12d43ee852f01462b9c52c834b09fe1ee455c87b08147234400083d907060e243e681ff0f7e028c3d880eb0e320eec23187670909028e03087df11a2000425a87dd0a5e12741ec87e50022009c0e383b10ce213fc40b81b10e921d2c2fd87330f06123432780f50b9e17543f185b50b0602140ab857b0c5608a406c88790ac6113c39e841880c32a843e187e50022000446884bf004e012c05187b9069601843f183f901ab1f84482882d015f03641dd4061818612fc22885b50806239405785db00c1030e25f86390ac601843f640a387121f341c187e50022000446884bf004e028c0be87bf0f6206e402587b906960b7c1df870b0e1e1e0c35280a50fc611442da8403015e03c403040af965a1fb41fa846307762412052c5d50c9e13ac3f6863908c60eec48288a710661f82025c3d90b72087c2bf804b13f5028e00084bf07060e243e6897f00c2028c39086370c960062051c13708c62dcc30a408582ae0eec255800881072bac04180d506360eec50686350c922d12041c5b50aca08543bd80830831012e2b28b72803311fc1ea8418802f07ec0b6400f87b2103420480950096006400b89fa8017028c3e64001804e0ec400787d500161f0c1a38085015e1f341c4835f00021f7c0e384b113921c24385870d0e221bf441e87f30d761d441a8834f12ee19843318a85014a1704160852d0cf6153c27580c303da0c440598824818719dc33c84fd0e45000600780850002144c25980c30f7e03f44d140c3801e021416d87e3000212cc289800b0f8602bc3e6835f08be009c1a382e50f0a03f405bc98d0fc102be007808508da002c3e180010faa193401381230762191c05787df038e12c405b87bf170a13ac5698b1f0b7e179405f8b810ce6177c3f080c314f61ac435d883d0e9a0eb2061c3b1004e048c00780010016021405780b70f7e191c5c28ad30bca2e0433986170f8619342368b1f06e60a5c290851d0f720bec15b82b903f60864034816d0a1e01e41c7838d03b1) (ReplayFast.packedGroup 6 0x1b94126893907e1001602b8067000a00542ce8019044a085410f81fb0c8e1f341dd87b90f7e22243d0803701fa1f1c1a180cb047609c412082e30fc5032e44487a10686191c3e68393062a1b5c48e86cf0dfa1b4425780b301ba06dc06540fd8f7222243d080370b3a0c5405382eb01ba0cc419982410706258411687e300f20b8c13586cf0da21bf4065c0cb0679019e00a859d0032089410f81fb0c8e1f341dd87b90f7e1f5444482ad0b6a1e843f182e301fa019c3e340fd872608dc1a188da800b00143ed406785d60c5200ac019044a085410f812503f6001432286430c8e18d4326857b0c0e05e420c8889085e0f5c32d8015035e0f0c18a80b3014e0cc43ed87d50f721efc3f187a10f8e0b8c1a181ee803300641878057800a230a016c33102160d1a00cc3130f85004e03a877e800b19143218635169200643218645169218dc01688c70a3a121408180050f86000400987ce805b191432186370042106428e8484800b001443f86430c8a2d2424c40058c8619145a48635000a26c42bd40058c8619145a48635000a006602b8580800b0ae43218645169218d410b8221041e09dc10f800515a60062002c64315a607ec3218645169218dc24280b301fa127432387c300021f343e787a100121efc00280a706da0ccc55f87c706220e4c37386f108b200b43ee81c3081900663218645169218dc43d84848027001432186451692126c009801900cd00163218645169218d409c87b10c8619145a4863715a6121406f830f0246126c00980050166191c0fd87cd0f721e843d488970bea1efc1b381ff85c61b5418841238f62190c3228b490c6e2b4c2428635024604e64d885808247083c3d440058c8619145a4863715a6121431a80570b0215ec01080050b6e083c3d780d70011001609c81230fc607fc00241398c8619145a4863500ae15ec31b8ad3090a11b424882410f3e037c3d7406788da124403387b90c8619145a486370f42099415d8ad301fa121409c83550099099632387cd0c8619145a486370c6a0da456989b101fa12142c084b7027202cc02681fb0fba0d5418887c70dce20f454f401980ce00643dc40678c8619141ea83cf0546106200cc6430c8a2d243238635037604942c081fb166e0282002c6430c8a2d2423686370c6a0c3c2f38581091612141328021000a08aa009c6430c8a2d2431b801315a61212009c0b30c86191420c851d01fa1f5431a86430c8a2d241878013024a16040fd846d0c8e18dc15685b90b6a006425a8491112e1f343f187dd06d217fc4fa878b0621004e32289b10faa18d43218645169216040fd863715a6121405980fd08da191c18782ad0b7216d400c8b2d080e124444b88c708761f343f187b10fba17fc03389f50f7e1e5c1b3801289570d2417182030daa0e02250c4530145124632186451692124424dc6450c86126631a80570af512463218ad30c8a190c02b865b0cd608fc3ed80fd09861e82245c8c70a3a1f6a244c4df09c111fe27284e70c750b6630082d90c3d11d60e8807688e307840a240d5877e0352237c2ad04d223921dcc3b908d70f5432b445d80ee23bc1698630867b0db40ca40a18692028211dc5a30475029620a80a4819b130c0664019877e00620c1c33d030507660ea81d888b30cf44a343b9877e0ee2071c4c301c5115e1ea87aa88a719ac1da44518a8a131a227c5450a4d11362a285248893151426644438a8a1162220c54508b910fe2a28456886f151429f44298a8a1502213c55d0fbd10962ad87de884715643ef44218abe1f7a0efc1df0fbd078e0f187de83a307443ef441f8a721f7a20ec5090fbd106e28387de881f14143ef41e183c21f7a206c4b30fbd102625d87de880b15543ef43ff88a61f7a1fec4510fbd0fee29d87de87f314443ef43f58a2e1f7a1f9c51b0fbd0fbe33787de87c713043ef43d58a261f7a1e8c6690fbd076e0ed87de879f19b43ef43bf897e1f7a1dec5e111c90bce2f882f2877318dc3218645003105a638f8168876f0a2c19b85c306450ed600087ce876710fc27d854e81f303e42424135872604d20bac39302e903be1ec84c311190016003800501dd04ee5b182490276227a08dc2db0235095e49c83a304ad09be492826f00621a0a196c5b912350afe0ee82be83cb227c26e8b6312c20cb40a040cd87b203340f2820f0442099c004845f01a6120a1d6c56500110eae1ec89fb08ea12121d4c5a10baa0b8c1fd40cf8686033a1d3c463077611d21c8c47b062d0e3e2f3830880332b4c00c438d8bc223d20cac971032906262618188871719ac4ac4389858218ea06dc0db048629ba1c3c8a106b5061e1718186870b0f0453988908533039410040278532009a0cac36d03290e061be8b1086f7091c14b43798a62062c2a54377817e287a019c5bb08aa00ca0a3c1470fc1041e08387e080bf017c3f04375906e1f820bac1750fc10dce2c283e28347068c3f0436595761f820dac1b50fc10d8e41687e086c323243f043018b0a0c020e9c1d30fc10d7e44c87e086ab1f143f0434b92861f821a3cb670fc10d1659187e0868323ac3f0433f942a1f8219cc98b0fc10cde42b87e0864722f43f0431b947e1f82186ca670fc10c2649f87e085f729ac3f042f5940e1f82179c8510fc10bbe2d787e085db278c3f042eb8b0a200a174c8f90fc1)) (q (ReplayFast.packedGroup 6 0xdd40ba85fb0ed61862094c59d07ee12843f185a50b3e1ee4123820f0501046e00587c682331f3c08ac16b079e076c04583210c6e190c32284190a42196c4a087450872109406b81b10301044e22f8448821f1924094410b80ae195207eca090f31015622f811b00e20152079c3cf0771036e1ed80ed090503161df81388137172c14d409988a60202049c057016d02461f783c901220f1a022c1e1098a01141e483cd074a258404d81df0a861082048c1d111dd015622f84b500a9022e1e7846a80f70cb424340638aca079202cc3fd077e0354133840280ab0b6c16f881b008306a421b4039846222fa019c50b11f5006e1f18470802b016402a8194801700e43dc801500820ed400d8b770fb61f0c12480030b6e00cc031800b00f62a84229808106e61474221407b8b6e2a8422983cb01320dca031cb770b6e1f6c3e1824512c2067c00484631542114c02b8081008f1d4c56940338b6e2ddc3ed83d900c6258402384550066104425a826680c70914551800916ee1f6c1ec824905f2099c01986b880170fbc10283ca80071ee406d801500820ed400d8b770fb61e843f189270fca000c10b800b078a018c17c87dd157a1f5402b85f3134623d456940638f720ed410b804100c61f7410c815b01160af2031c7b90082005455e8aa30fa9000e1248b77124e1f9413687db0f42018c0058a930f7e2ddc3ed87c3048a1e843d880bf06fa000c03d863908c611840048a81136220fa001c7b10376191c1ad83c5044605340cc830703921afc001865905f213ac3ee8177119a018203dcb770fb60914124829f00ae0f14044807b0ada18ea044c0570cb226e4569407b80ae18ec198856f03360244142406384920f3c1ea8063040a0e0c4b080c500ae194c4d884610c7615b42b7828480c70f3c03184750795006e01c801b118501e610d80fd0579006e01c87b9076a010400a80db0f42024c00d832e80c7078c1e783ca80371f944b080f30016114c2db85e7165e18ca005c7c3073a1f344b083830fca11b43f1801b137a1e5c377870300161efc03d83690f622c7c0eb8063030a01e43d4814d04160ad203dc34f06a20a1c0a680790f6202fc18881fb0be60ada03cc52103ae2a9a005c39d0f9a258403c838308da0d9c1a8814d00161ec458f81d7030201ec04482110f51002e1b380bf00160cf2079c9610706078c1e780c504fa0a0c02b857504c903161ea8095008e108421287d5093a103429487dd123e0f9c2ff8190812700e44934041876a024c3ea80150f720c1444882f106060104062824504f209cc13d80f30d720022079c3a50b1e015c1ee81b90442099c20585f1136218e422083fb0662106c0d084e8818b1ee40d388908083224402083a5066101063f283050fc617fc17b87bf0baa224416a811502321f7413381a7048a09e400480f3008210f430e876b107a27d41df88e8812700543dc83b51122024c3e181a7060a0c0c448822d04e609ec3f1859f074a0fdc4c087dd15422af42ff83cf03a203141b5845b0be2160a062c9810fba0cc407a81a9033a10941ea87da81271ee41da8891012609cc18940938456031200ac3b50f72024c00a87d4812709341578adb069500563dc83f7049a0d2c15c801512c22a0404940db80461ee2068c3f1053501260a9814f10c5008e00087cf003b007454080230faa01240688a711185008e0e9810b01b6044c44f810f114a2d8c011410b803a04ec0858a808277227c5b1810f029204ec1f1801d043e230a09dc01d113e2d8c087814107ee1144107804c821f007413a804312c20cd200ec01d03d60b5c09d401d803a043c1228249027a0c4c3e18641068104f65b182bf11fe0512087c38504fa010c4b088c4803b0074024810f070a09f2087c01d0986012409e8245027e042c087800911222a8a09fc2450047050449d88c2803b04f424e81d306aa008c4b083c1008609f4122832b16ae13743d8804d068213e42288b7d0faa090c33587e3088a17fc00e8871001214a455b402386aa074c4968023045a0cc407a810f027e1f5424e87dd07ce0d5c0b4875c86af224414287dd07ce16742c5435587c60f3c4684023870a0cd409f827c803b008c00e8357087e10b421588e0868301343ed41d383a6010c17a43338b720eaa0efc1df07fe109a196c46307b600220e5c3ef03950c8632384570cad0bae0d2842485c30f8c1ea88188203040424642d785e22d8a151c2690572240c1bd800884430884196427784d215f2025c66b00950426069852103aa05fc0ae8108842f0f3c0f5821703a222441e3426b93ee28f20dbc0bd036d05861c3816100ed027604e807683cb16e4453415b92c225a4568411f82b628340ac835d01620e842e58339023d0346068810b03c909961ea865283a70d0408581d2847b22841ac422b874a045419a405380f2014a10bc96103c607aa0a8c15102a61fda102c1d103c601da025c057009507be11b8037047605cc404820505ae0b8444a41ed846e0d0c11d886b0641070e253818301fe21a20d7c1ed078e078c4504091812201da022c11303c205240228961125906961f781e303a2117209cc461081e1fb2092c0bf0955048e165823c8213015c0844103814a10640ae850d160103f6044827c81970d0c4f44067822e2adc05881a5086d015e00283b48033000c003822a802b) (q (ReplayFast.packedGroup 6 0xbdc3df414b854a0c2a0a4c2a5053d051615b87be8287089c3df413f85fa1efa09ec39d0601038e57980e281f303e419340538706014c450413b8812108a097c56b0529049e09d87be823f01d40e78b5a821b12dc22f8819158e0022070c19701c1029e0a480a7029503be31c84f501dd042e0e387be8207039433240d585b60cda04fc751110102762e785d50b02020e11287be80ff08a4156891a80fb0efc3f6406d84721efa031c9a30f7d014622f8463162a0fc45408062809f17ac3df403d8bfe202c41e865f0b4217fc222844b0a5e14c411a402585f602043a78126804314bc24f87fe802b02cc075807f0fb500362ce823704d2020c20a8417007a193400687e30b4a1f5400a82a50bf2239447440158f7e245c493400d807a020c11b80010f9e08b412d802507de00343e680150f7e0bfc0d740158f9a00043e7859d054a00544748269018a103c230804f07c215fc0108484809f103c32583ef082a2d2c1f881cb052e01b416986270c4a0814210842507c60fec027809c802b0a9400a401b87de0694319842507f623ba00ac92709e609da006c025007a020c130800d0de2239c00087cf0036249a006c393004a185c01e808309a2105411b826900021f3c12f825d04c2167435886df0c7e1f0c40987bf06de006c47386f30dea1bfc3c8834f06a20a340a6807d002a0ac42e785d902ae09dc39183bb0e4e11a42d383f7001a103c09b4015872600043e7801500a202160ed87b080fb00f41c9823704d2167440987bf06de0d440a6834f051a009430b808309a2105400087cf04be0974130822f046601f41588051080a069203ec49d04d216742e7810d0bb209dc361872308260eec3938667013e169c0c981550cfe0fdc340800d036e0f8c3d040518726014400a87b1083a060200dc0f500361f74232841f092a1034474401b81ea03fc3d0807d003623a203ec0e511d1009630b803d0106134420b8415046e09a4131825f04ba09842ce8233124e204c3df812f0f9a0dbc03e87b1004a05d43c0864f09ee25143ed40258f6209a42ce88130f7e185c2e785d30bb2055c19182770e46037401283bb0e4e040c4e785a680fb0e4c27f807d021a174c2ec872308261c9c33087970f2a1bec38185a70efa239c53b818f0d0101f61b783930c9e1e043c486fd0dc60054158403d80021f3c2ce87e50c0e1f94041826304c208dc11687e30b4a24543ea80850fb60354297814311860d7c159803d0f420c6407f8989016601f206ac7e500ae00043e78089879e106c32b403d85660eec3d0803d027902163f185a50faa1f9402b841704d200042ce846d018a118456988a707b2268c24288730f7e004c05987a101121ec41c0813e8107167411b822d010a05143f180830b4a1f943ea89b108dd020e06a808504c208dc11687e30b4a24543ea892708de29e41ec82690b3a229c326846d00021f3c18e821504520eec58a8b7306c612143a2887d0106113c3d085c513da047a042c7db0c7a00043e7859d0fca021430387e2810b1f944d8859d046e015c06a8261045a169448a87d505e6230c15980850cb21e84226882913da0e0c50687cc81ab03543ed814f00021f3c31e87e5079e042a0a7c9b116f9047e08f87cc81ab167411b822d01aa1f8c0a2cb6106460c345a440d58b4a1f5406a846f0f8626c4550414184261efa09fc0af0f8501fe251807e827b27b43e6413b80ae221209cc21b0f7d02562218b2f00e60254449825882530e4c1a7412780ae0d8208ac269076d042619b85c3051503e61cd80e38ffa0c9206bc51d071503462ff85a1046e175417183a90c360e641cd876b0eee1bc436c8b0b04dd026e0f083cf07910236316844280d718e422f846308c20eec2be858116920f641f0800907e208fc128809b130500fe160825105de034200fc20f00c5004e3ed80030f7e007c01f87cf0faa004c3d0806b0a42015c1ec8b09138e04a420c87a908c20e22044c4a70dce1ccc0f9406b89421f8c2ff87d501e6148403587cd06ce015c1ec8b09165a04a43ee80b313ea27b43cb87c70dde2c44005406b8faa191c41583d9161226c40948461168e1ea201fc03f0fb5007e3ed801f007f25143e1401f8026049c12d813a80271f6c06f852100061f3c3ea81d910fa07040718ae300d5000e3ed80030f9e045409c803f0276037c06b866b0a4207540bf814d03b201440848b5d0f7e1f8c3dc87dd0576080c1718abd003e1f341b380130f2e1e4c38186e30d4a0d4c1588a2b050e173c2fd8088803f191c1038223011a0b0c185401381be07540bf834d119e0e0c58c83470026007c07c413b861e225c3d0403f87ee096c01f812780160c3c056cabf0f4100fe2908b5d03b2075406f801d02fe02b426e8141007e01ac2198127090a18dc4154003800604e602b882b0a421f0c4d880eb08c2241c4438718823312c43d04113890a044c24340038f9e0464001813900ae20aa09cc52107ee035c09381e91602271c0948b4902ba00242308651168d04a629089c703cd049e290843108721d1424381d90225035e29081268007035c074800902321efc00185210f9a015c58489c70aca1064230876315d606ac5a58428800703a406f80b3061e0d9c25081290fc6015c2b284451056173c09d87b900061f1c1c9884f048e04e209dc20305c61bac18841398572) (ReplayFast.packedGroup 6 0x4943ea40fb81f609c209bc41b03c204ea09ac0e50cb504ae3228adc802f191c46980171701048e23b87d6823b0e4c0244115826e1f9202ac4b500a90236335817d0119028e33580a2811b19ac012405f84a60522012c08100ae00942f3824100be0232084c0df0401041e20786ac820712a439a40f98e6603fc29784a7091901c603884368083010424b40f582d6113a034c16b00d103a60c087b081cb0fcc3d840e381d21ec206ac5210f6103460af87b080930db402440c986860342063c33b029d02ae2d181ee80f3053403c40a580ae069204cc141020501761be805c811311b4190407f868608ea006c349001901d62b183bc80e72c54547404f8c86013a010c41b0041013e2f089b8807f03bc09f40318a3a063a015c0c901761fda010c3cf07d9006e5b184b7009a2d6a00ac0c5077e0f642da88f70832029431c81a0800702fc06380030f61003605f8380800f06143d84005800a013c3ed81a9000203943e74005809e00042ce80e30fb600143e3800d0132008432087c30f9e1f1c3d08343003601cc134807f0fb6001c1dd80090632264c00a83e50515005607f84a30686123c00a8739006200ac37d8b0b01f1001e3d087c701fe128c1a1825b000e00fc12a8074807f09a43d0803f059e0a4201fc7c701fe128c1a1825b007e07d403ac29707ca1be201fc34316fa015c01f8b0d13621f344f9808880e71e843e387db0bf601cc1668b7d00ae00fc43387cd15fe209c4ee40738f421f1c3ed86110b92170c2e58b7d007f19541e78329105225bc3e6401b84d20fdc3ee891506720b4400d4021809e279a00dc6110b86096c59d8276800b038c00087cf009e167405580050042035413b832302f20d14176801b0c22105c2e48106804302ac2ce80e3009e09a401082ed001201fc46140218b3a038c1348005021200043e782dd0b8618441d1832e80370e8c03a807305ea0472002c0ab0b3a038c06a80010f9e09a41fb804f0c2e169c3b0871507d600141458345034618940048b7512350016134877b0fba1f6c01f800509b203d413b832302f21004177801b0bf6008201fcb61083209dc19182cb007e05e2002c7db04d2001431d40f58bce2df2002c00516f902ae02780010f9e02ac00288d08157038c134804f0c7602ac44540d584d20b6c19c834501ea00242338ab70c7612242e48b4501a903d6134833905b60f7408a83230afe18945ba40e580962df2071c5a10fc6026600087cf00961f9402788e880b30e7c0b0404f8002167402787cf01c616843f183d911ee01643f28ad30131016649383d911ee096c072804b14421e843f28b730316099c3ee8059001e0e9c24284eb01ea046655687b081eb129c29781bb016a293452c89630f8d03ae072892681c7038c3f2804f01d60f64172846f02562d82075c0e30fca013c172846f01d618dc2e280f5082a0554041892681eb10640d5874481d7013c07187e505ca09a431d84630776249a071c04f017b09a42378057103e26c205ac4ff0a5e129c1a180ff032220a452680bd016a0e6c3a487550de21a2c071404f8352013c49381228173045c22f847f091202c423d80b8809f15c42ce804f04ee08545b98314809f15c413481230b3a173c0278b6101ea067c3118135124e065408c8b4b01d6192c09bc36f0f99046613483f1051503ae23087d51696122426d82990f42046401b80ea826b15e4095c92708c209a410a8b7302e2121207acb6108c2013c2e7857104d21f5400087cf0246167409a83f10c76122432584db0f9a0dbc0d7892705321e8401b813702320654075c481092a02cc07580f50f6213fc0dd812b0c9d04de175840d0c4a04dc2118291049e08120d7c579090a06ae0578926826b2d84134828f026a15e40f884610c76136c2428b73124d04d6134828b05a617ec1478b61009e15fc1f08135068a002449380d9062d04d6230825b0f8e095431d864b0f9a0dbc0d581350f2e27720d5c7c705760d0c3e189fd0f41048e09181a98fc616943ea4123800216743e785710fca19ac04082fb0bce00941ef808d8596023409141a78a1a1ec20d2c9b104c900ee01d81dd05e900ee01d82f483430fe4484411d800e047418d419f87de0ed209dc41f027502060cf83d1083602020cfc3d1033e1774512419f88320f441fa808080930d3c53b82890091064e07587b08317117c25a898682170f64062810a81c303840c58a3c82430b1c13f40a78086029c090418980520b8c562414f846e061c367880b0fe1037e06f87b080c7015c031401386e2004a09fc3d90312034c2318a1080270df400987b080a31b9415c8269016e240c02840a98152109202ec2e304060172098c3cf04c902461f781930121040e4e9814f026208f409f814481cb0f6426180e51152040a0cecb151421066e134805706260c5431d80ab077506662db8606826712c435a813282170504085419781b206fa0cac3910afd064e45081e30419028610181bb06fa02820c8c1bb00c227dc430407b80f612020a5c3cd075e0b140a5407980f21efa001c2a50005004e1528012831f22bc3df417f96ca1efa00cc2a50031005e1528016802300443df412f825e1efa061c0c30f7d05de0da87be82eb22e43df4159854a05620b4c2c90f7d057650b87be82b7266c3df415791761efa0aac2a50bf1053e14987be829b)))) (q (q (ReplayFast.packedGroup 6 0x443f185ff0fba1e843e187c70f7208dc2d080c707d2023435881828023000400f801907b2003c596818b0fc617fc016859d15a61e843e187c70f72059c06580c70f9a00440ae402d965a147428580750831007e1ec800f0b6a007a00cc00f071a00b412d87dd0f421f0c08d81c3003100b61c68ad31659007e02b866b0bce035c2bd812b0055003e3f2803b001d0056026819c801f23a4000806b00be099c01b83bf124e007c007859d002a03141ec802d00a213ac1fc87e30bfe01542ea805880a3000401b806b00be099c1df8927003e003c2ce83d900fa232c03986390216014404e82e30bfe186c3b587a10192202c3e389ad0b1101ae493801f0f71017e0008037077e03141ec802d08be2cb40c581a109d6249c06d80d9075a2a743dc80510bfe168404e805500b305b4171876c80ab01b420c4051802a1f8a01fc9f510de018201bc7e5006e00ee07588e8806f1f9401d8037005a1f743d087b9016a1f1c25381bb09fe01842978a9480772bbc474801f843e007c5b98316806f1f94016892711d20f6422f8b2d031612d406d80d9075a18ec26d80f516e610d405789d2806b2a44000402d96fa00b2017c001068608dc0bd8780805b00b43ed4023882e192c011402d83662bba015c5630831006600f80e902320f64199848508c62a02000c00103360062012c3cf0043015c01089b10ca9008e06881590625006e1e7812680030004461401980022342003c64b08ca0f4c0e781110a7a058c0d6400181da015c02a89b1000204c41da400181da001c05e87d5004601ac01b8057027e0fc402a89b100321f8c22287dd094a09a41da852f0002006c275812315a621c404d85810bf60e0c078805e803703b402b805503990006076800700ae01544d88001073a024c016865908e600ea003c00101da00ac00d83d507c607dc03887c3004a0b8401b87c7076a0f3c0f08007014a04dc4698423020e0fc43e68529016602643dc833b010a0e02015c2b30001006e03887d501da1f0c01287e3088a00dc23680130f8e015c134801b1362022c02887b9000a080c19d82e3005e1f7429780a9145618842fd85fd0bae19642758ad309ae17343aa874b050e1bbc37186d905560e044eb816f0d3600aa017c03701da01c43e180250fc60b8c19d8203000a1f5400084b708be00fc3e680970bde1b3c36f86e70ed6275c138805d070228ac01a802f017617f408e87f702a2021c38084f109a9014607683b51362022c03880250fc61f5401b82b9028e0c8c5408b4900b216fc3ee80510a5e12943e68393153e026c3cb879509fa1c0c3a881bd0091006e07680710f8600943f187d5088a1f1c01b80570a16029c3ee801b0f72001417180a9129e1882054c2e30676080c252852f0ed61ddc3ba86f10e6620f436c87510202038407d8186803701c41f88417076a03b4012833f1046006a053c0f901d901ae0768055136201aa02fc5cd00be0a6a04fc0d50211026615c841700120a8c123820f024101c605e80ec80b3000406984b712da047c038405184d20ae4481805700020ba432c857b0a1611e40048b49014e016201fc45f007d00de07682690f7605fc02880370125023606a806280a301441da402588a60092028c26901da1eec2378057011a018c09884eb0f8e1f8c3ea80510f9a0e4c04d814880a303b43dd826902fe026458a803f84d220e200dc2b9000200fc134828b05220d941f8824b0035008e011800080330c2400c81a2806f118458a816904a205040978418800300dc18e846d01da015c3d08051023600041da80bd033602343ea87c3112e1f8c03d80030026080c0ff407b8c9a1eec031810f011613ac03d408b80ae035432c406b80ae014405b846300d60eec1c7406788be022c033408f87c2038c089408b8012069c57280b9022501562308092806f03b402b83b5011603b41da808d0fc61e843e3813300ae09a402a808f000a0d0c17180a90faa00dc0fd80e512962d2c4a786d7013e1f7201bc3b5011e02a43ea803709620d0c04687e301f21f7429783190166064c08181bb04d503e602b813e81530f6423782ad144226c45b9890680ab03b41da808d0f4200043e3813300ae04ec2368269015a1f0c00980550faa000c07f80a903f60c4437380f902932d2c3ee40ff8f861f8c3d0805708da1ee4092800504060b8c58f894f01c902a62588057028e26c409f87dd01f203fc41489ed0d620ddc1c180a90f9904fe1348b4a80ab04cc23687c3002602b43d087c707b211bc1728055136207ec3ee890701f202cc3738310826704ec23687bb02ee11bc09f8083015a0ed43d0810f0f721f543e18063006e04cc051413f84d21eec0bf846f02ee04ec1c78581027e02b43e183b50f42043c3dc87d50fc6018c01b813389d603540dd80bf026504fe3dd8057032e1964004847d02ad04ee32680ec826b16dc3f140ed9542016c3e1407b83760872039c07301da01ea087c7e5079e0f540ad40e995ca03a2020c9650082124a054c0d106b5022657b8743021d0216373883d10c9001e1e7846d010a04d40548089118e2504003409b919e21bc26b4017879e04ec00b809a82770f3c0f0814b0135001e21c800681471f8c05187da81d3038c00440e58f421f541a1876e8153193458f8656814f00740ee80a6800f039400380a901d104963dc87e30f86) (ReplayFast.packedGroup 5 0x1e843e187d502360d2412d80a309422af403d87dd02ca04945a380d501d2000422f8243011e044c00483df00ce045c55b802b09c602c2001c7db00022bbc00187c3000e0014121800b031a17fc3ea87c70f722af406387dd02ca018c25b80408017028c57740078002001400685ff0faa1f6c3e3859f157a111400587dd02ca027c00387cd072600d442787970f26175c2e887030d4a0474173861e800f003c069804d1502001c0448ad2800f12dc02b8659138e001c51c8303008615cc449400f800212dc002824300820802006c001000a1f8c09a866b0bce07f4182863308560252005c00100ae1eec0468031029a04e44878ad7028a01a4150807880072bbc00280ad00061f0c3d087d50fb61f1c3dc800b014201ec051400b8fb61934002808d094203fa001c001015a2bbc00280030f861e843ea87db0f8e12c405f81bb006e17fc55e84450b3e05940058013001a238c30f82d90bae174417382a9010e1bb4188400d80021dac3bb880b107a1a2c2c48661063e0dda005c001000a1f5455e87dd00c6053409c84eb15a624bc0ba80c30e921f3423c8096800700040568aef00ae00141d880370f421f0c3ea87db0f8e167c222808d0116004c00185cf1362238c3b587770de220f4377803506221f3410480d10021001e25b810d147215940138b49000e01da002c00f001a0014040801b079e002c2a48045002d002e0118005801a0acc4618001003e1f8c2ff8005001616843e1800d001e0f642618019005a00743ee87cd0a5e27d43cb87950f261c0c37186a5002a0b8c02e861b0c3e17442258049072e0e5443184f102a6135200ac3d9098600cc4d880ef02fe041400a401f8f86007c45640058f861f1c4568001001a003c1ec80cd098603bc00f87b900661f8c00289b10bfe160406381430282005200ec001003a015c09e402d81be0354243400d801e00340124023918603cc007400d801a1e84000805b0fb6003c02587e30bfe008c425831300de288c11483bb037613e4016803f0fb900b600082570ec9008e000800f00961f8c2ff805b0fb612b43e38023037613e4060802910961ee42d08343005a0b8c35886cf0e921dac504812d13ae29d43f7861b01ee17443fb40238002012c3f180e701961f34014802313622b345af8af104da013c14e80dd062900de0cc87e2801b0034461402d800216840dd880b007a07e401c854f13ee03f2008c05306b50036000800f003e004400c87e30fba1e843e1800b0a5e129c01681bb006e01842a684eb007a018c373800c806f2954000402d8002002c046808b05c6173c38e401980ae117c0238b2c8023000400f8019001e)) (q (ReplayFast.packedGroup 3 0x4001800500161e72003c00305660044003864d000a1f543e387a1001e1f8c0488012800f001c00ac2b30005001e000801509fe0044006800f06fe1f1c3d082370686001c03f817301560aa4017864e800f000425884ff0b461b3c36b880b107a1d441bc87f10002181430484ff0376001c1d98a7510c500560378002802700041a182370f9a045406783930de61bdc0f686ff0d1204a4153817280231ee44258002801f00a4001400d800a1f52005c0c90051000e0018927001300943f2400396ee000a003c4470389000e3ed800115de000c0028243000e29bc3ea87dd157a028a003c00115de015c001831d000a) (q (ReplayFast.packedGroup 2 0x46c2b887d50f42000c037802900161f9402580090fc61f6c2ff82e300c9002e474800980b6000a003c7c70016001c00880090002168411b85ff00060624006400b800e1f9402587e2800f000c15987c70002004400385a10bfe000c005800f03f6020c2ea82e30c361ddc36c807f0f41003e18980028017) (ReplayFast.packedGroup 1 0x76a002c00187e500020082001c00100160f3c3f24001802a00040028007063a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h89 h92 h94 h114 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z869,Z1845,Z2813⟩,⟨(R u7 Z340 7),(R Z1020 u92 92),(R Z2166 u122 122),Z3328⟩,⟨Z509,Z1224,Z2347,Z3595⟩,⟨(R Z702 u94 94),Z1525,(R (R u114 Z2592 114) u122 122),Z3873⟩⟩,⟨⟨(R u65 Z69 65),(R u114 Z906 114),(R u37 Z1908 37),(R Z2885 u64 64)⟩,⟨(R u1 Z389 1),(R Z1072 u69 69),Z2225,Z3392⟩,⟨(R Z545 u67 67),(R (R Z1363 u25 25) u59 59),Z2374,Z3663⟩,⟨(R u71 Z742 71),Z1582,Z2654,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨Z183,(R Z943 u3 3),Z2024,(R u58 (R u57 Z2956 57) 58)⟩,⟨Z453,(R u7 Z1145 7),Z2262,Z3446⟩,⟨(R Z593 u92 92),Z1400,(R (R Z2433 u103 103) u127 127),Z3754⟩,⟨Z774,Z1641,(R u37 Z2716 37),Z4018⟩⟩,⟨⟨Z284,Z979,(R u121 Z2096 121),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z480,Z1194,(R u101 Z2316 101),Z3528⟩,⟨Z637,Z1502,(R u121 (R u114 Z2516 114) 121),Z3793⟩,⟨Z803,(R u114 Z1758 114),(R u114 Z2784 114),(R (R Z4159 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z881,Z1865,(R u63 Z2824 63)⟩,⟨(R u71 Z361 71),Z1025,Z2170,Z3335⟩,⟨Z520,Z1228,Z2359,Z3614⟩,⟨(R u7 Z707 7),(R u63 Z1557 63),(R (R Z2616 u49 49) u59 59),Z3879⟩⟩,⟨⟨Z141,(R u114 Z910 114),(R u101 Z1932 101),Z2902⟩,⟨(R u65 Z418 65),Z1089,Z2232,Z3425⟩,⟨Z567,(R (R Z1367 u25 25) u59 59),Z2382,Z3689⟩,⟨(R u71 Z749 71),Z1591,(R u114 Z2674 114),Z3965⟩⟩,⟨⟨Z187,Z948,Z2030,(R u121 Z3149 121)⟩,⟨Z457,(R u71 Z1167 71),(R Z2272 u124 124),Z3500⟩,⟨(R Z597 u92 92),Z1408,(R Z2456 u64 64),Z3758⟩,⟨Z778,(R (R Z1655 u92 92) u94 94),(R u101 Z2740 101),Z4050⟩⟩,⟨⟨(R Z295 u69 69),Z992,(R u121 Z2109 121),Z3304⟩,⟨Z484,Z1199,Z2325,Z3564⟩,⟨(R Z651 u69 69),Z1506,(R u121 Z2529 121),Z3823⟩,⟨Z811,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u114 Z2791 114),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z895,Z1870,(R (R Z2856 u103 103) u127 127)⟩,⟨(R u71 Z365 71),Z1051,(R Z2195 u59 59),Z3359⟩,⟨Z526,(R Z1309 u25 25),Z2366,Z3618⟩,⟨(R u7 Z719 7),Z1565,Z2639,Z3883⟩⟩,⟨⟨Z158,Z921,(R u101 Z1937 101),Z2910⟩,⟨(R Z436 u89 89),Z1102,Z2241,Z3432⟩,⟨Z571,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u63 Z2392 63),Z3715⟩,⟨Z761,Z1606,Z2680,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z247,Z958,Z2054,Z3186⟩,⟨Z469,(R u71 Z1174 71),Z2276,Z3509⟩,⟨Z605,(R (R Z1470 u25 25) u61 61),Z2464,Z3762⟩,⟨Z794,Z1727,Z2757,Z4105⟩⟩,⟨⟨(R u71 Z320 71),Z996,(R Z2139 u41 41),(R (R Z3313 u124 124) u127 127)⟩,⟨Z488,Z1213,Z2333,Z3572⟩,⟨Z659,Z1511,(R u114 Z2577 114),Z3829⟩,⟨(R u65 Z840 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u114 Z2796 114),(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2880 u64 64)⟩,⟨(R u71 Z369 71),Z1060,(R Z2221 u123 123),Z3384⟩,⟨Z538,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2370,Z3651⟩,⟨(R u71 Z733 71),(R u63 Z1571 63),(R Z2645 u123 123),Z3940⟩⟩,⟨⟨(R Z164 u3 3),Z932,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨Z444,(R Z1126 u94 94),Z2254,Z3437⟩,⟨Z576,Z1395,Z2409,Z3724⟩,⟨Z770,(R Z1629 u64 64),(R u114 Z2689 114),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z264,(R Z969 u67 67),(R Z2059 u103 103),(R (R Z3209 u94 94) u122 122)⟩,⟨Z476,Z1186,(R u101 Z2307 101),Z3515⟩,⟨Z628,(R (R Z1495 u89 89) u94 94),Z2484,Z3787⟩,⟨Z799,(R u114 Z1752 114),Z2773,Z4133⟩⟩,⟨⟨Z334,Z1002,Z2154,Z3322⟩,⟨Z497,Z1220,Z2342,Z3578⟩,⟨Z678,Z1515,(R u114 Z2586 114),Z3854⟩,⟨(R Z859 u89 89),Z1831,Z2803,(R Z859 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z875,Z1848,(R u63 Z2815 63)⟩,⟨(R u7 Z341 7),(R Z1021 u92 92),(R Z2167 u122 122),Z3330⟩,⟨(R Z514 u3 3),Z1225,Z2349,Z3596⟩,⟨(R Z703 u94 94),Z1553,(R (R u114 Z2593 114) u122 122),Z3874⟩⟩,⟨⟨(R u65 Z70 65),Z907,(R u37 Z1909 37),Z2887⟩,⟨(R u1 Z392 1),(R Z1075 u69 69),Z2227,Z3395⟩,⟨Z546,(R (R Z1364 u25 25) u59 59),Z2375,Z3665⟩,⟨(R u71 Z745 71),Z1584,Z2657,Z3958⟩⟩,⟨⟨Z184,Z944,Z2025,(R u121 Z3136 121)⟩,⟨Z454,(R u71 Z1158 71),Z2264,Z3449⟩,⟨Z594,Z1402,(R (R Z2434 u103 103) u127 127),Z3755⟩,⟨Z775,Z1642,(R u101 Z2729 101),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z287,Z980,(R u121 Z2100 121),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z481,Z1195,(R u101 Z2317 101),Z3534⟩,⟨Z641,Z1503,(R u121 (R u114 Z2519 114) 121),Z3795⟩,⟨Z804,(R Z1760 u97 97),(R u114 Z2786 114),(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z891,Z1867,(R Z2829 u39 39)⟩,⟨(R u71 Z362 71),Z1028,(R (R Z2191 u41 41) u59 59),Z3339⟩,⟨Z522,Z1231,Z2361,Z3615⟩,⟨(R u7 Z713 7),(R u63 Z1560 63),(R (R Z2618 u49 49) u59 59),Z3880⟩⟩,⟨⟨Z155,Z911,(R u101 Z1933 101),Z2906⟩,⟨(R u65 Z422 65),Z1097,Z2234,Z3427⟩,⟨Z568,Z1384,Z2383,Z3690⟩,⟨(R u71 Z751 71),(R Z1603 u127 127),(R u114 Z2676 114),Z3971⟩⟩,⟨⟨(R Z188 u67 67),Z950,Z2031,(R u121 Z3150 121)⟩,⟨Z458,(R u71 Z1169 71),(R Z2273 u124 124),Z3501⟩,⟨(R Z598 u92 92),Z1411,(R Z2458 u64 64),Z3759⟩,⟨Z787,(R Z1657 u92 92),(R u101 Z2742 101),Z4053⟩⟩,⟨⟨(R Z296 u69 69),Z993,(R Z2112 u97 97),Z3305⟩,⟨Z485,Z1200,Z2329,Z3568⟩,⟨Z652,Z1507,(R u121 Z2532 121),Z3826⟩,⟨(R u1 Z814 1),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u114 Z2792 114),(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u114 Z897 114),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2857 u103 103) u127 127)⟩,⟨(R u71 Z366 71),Z1054,(R Z2217 u123 123),Z3372⟩,⟨Z529,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2367,Z3619⟩,⟨(R u7 Z720 7),(R u63 Z1566 63),(R Z2641 u123 123),Z3884⟩⟩,⟨⟨Z159,Z922,(R u101 Z1938 101),Z2911⟩,⟨Z440,Z1121,Z2250,Z3433⟩,⟨Z572,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z2394 63),Z3716⟩,⟨Z764,Z1608,Z2683,Z3982⟩⟩,⟨⟨Z259,Z961,Z2055,(R Z3205 u122 122)⟩,⟨Z470,(R u71 Z1175 71),(R u37 Z2291 37),Z3510⟩,⟨Z609,(R (R Z1472 u25 25) u61 61),Z2478,Z3763⟩,⟨Z795,Z1730,Z2762,Z4106⟩⟩,⟨⟨(R u71 Z321 71),Z997,Z2144,(R (R Z3315 u124 124) u127 127)⟩,⟨Z491,Z1215,Z2336,Z3574⟩,⟨Z670,Z1512,(R u114 Z2579 114),Z3830⟩,⟨(R u65 Z843 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u114 Z2797 114),(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u114 Z903 114),Z1905,(R Z2881 u64 64)⟩,⟨(R u71 Z370 71),Z1064,(R Z2222 u123 123),Z3385⟩,⟨(R Z540 u67 67),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2371,Z3652⟩,⟨(R u71 Z736 71),(R u63 Z1572 63),(R Z2646 u123 123),Z3944⟩⟩,⟨⟨Z178,Z935,Z1957,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨Z446,(R Z1127 u94 94),Z2256,Z3439⟩,⟨Z577,Z1396,Z2412,Z3735⟩,⟨Z771,(R Z1630 u64 64),Z2692,Z4001⟩⟩,⟨⟨Z266,Z970,(R Z2060 u103 103),(R (R Z3210 u94 94) u122 122)⟩,⟨Z477,Z1187,(R u101 Z2310 101),Z3521⟩,⟨Z631,(R (R Z1496 u89 89) u94 94),Z2485,Z3789⟩,⟨Z800,Z1753,(R u114 Z2780 114),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),Z1003,Z2158,Z3325⟩,⟨Z499,Z1221,Z2343,Z3579⟩,⟨Z685,Z1516,(R (R u114 Z2588 114) u122 122),Z3861⟩,⟨Z864,Z1842,Z2806,Z864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z876,Z1852,(R u63 Z2817 63)⟩,⟨(R u7 Z344 7),(R Z1022 u92 92),(R Z2168 u122 122),Z3332⟩,⟨(R Z515 u3 3),Z1226,Z2356,Z3599⟩,⟨(R Z704 u94 94),Z1554,Z2594,Z3875⟩⟩,⟨⟨(R u65 Z71 65),(R u114 Z908 114),(R u37 Z1912 37),Z2888⟩,⟨(R u1 Z398 1),Z1076,Z2228,Z3397⟩,⟨Z547,(R (R Z1365 u25 25) u59 59),Z2377,Z3670⟩,⟨(R u71 Z746 71),Z1585,Z2666,Z3961⟩⟩,⟨⟨Z185,Z945,Z2028,(R u121 Z3137 121)⟩,⟨Z455,(R u71 Z1163 71),Z2267,Z3452⟩,⟨(R Z595 u92 92),Z1405,Z2435,Z3756⟩,⟨Z776,(R (R Z1653 u92 92) u94 94),(R u101 Z2734 101),Z4035⟩⟩,⟨⟨Z288,Z986,(R u121 Z2102 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z482,Z1197,(R u101 Z2320 101),Z3545⟩,⟨Z644,Z1504,(R u121 (R u114 Z2523 114) 121),Z3820⟩,⟨Z808,Z1765,Z2788,(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z892,Z1868,Z2833⟩,⟨(R u71 Z363 71),Z1032,(R (R Z2193 u41 41) u59 59),Z3341⟩,⟨Z523,Z1233,Z2362,Z3616⟩,⟨(R u7 Z714 7),(R u63 Z1562 63),(R Z2619 u59 59),Z3881⟩⟩,⟨⟨Z156,Z917,(R u101 Z1934 101),Z2907⟩,⟨(R u65 Z424 65),Z1098,Z2236,Z3428⟩,⟨Z569,(R (R Z1388 u89 89) u92 92),(R u63 Z2385 63),Z3696⟩,⟨Z754,(R Z1604 u127 127),(R u114 Z2677 114),Z3973⟩⟩,⟨⟨(R Z189 u67 67),Z952,(R Z2034 u39 39),Z3158⟩,⟨Z459,(R u71 Z1171 71),(R Z2274 u124 124),Z3505⟩,⟨Z599,Z1447,(R Z2460 u64 64),Z3760⟩,⟨Z788,(R (R Z1658 u92 92) u94 94),Z2748,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R Z298 u69 69),Z994,Z2117,Z3306⟩,⟨Z486,Z1203,Z2330,Z3569⟩,⟨Z653,Z1508,(R u114 Z2568 114),Z3827⟩,⟨(R u1 Z817 1),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2793,(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨Z61,(R u114 Z899 114),(R u101 Z1891 101),(R (R Z2858 u103 103) u127 127)⟩,⟨(R u71 Z367 71),Z1056,(R Z2219 u123 123),Z3373⟩,⟨Z531,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2368,Z3620⟩,⟨(R u7 Z723 7),(R u63 Z1568 63),(R Z2642 u123 123),Z3885⟩⟩,⟨⟨Z160,Z924,(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨Z441,(R Z1123 u94 94),Z2251,Z3434⟩,⟨Z573,(R (R Z1392 u92 92) u123 123),(R u63 Z2401 63),Z3719⟩,⟨Z768,Z1627,(R u114 Z2685 114),Z3984⟩⟩,⟨⟨Z261,(R Z964 u67 67),Z2056,(R (R Z3206 u94 94) u122 122)⟩,⟨Z472,Z1182,(R (R Z2299 u41 41) u61 61),Z3512⟩,⟨(R Z621 u5 5),(R (R Z1473 u25 25) u61 61),Z2479,Z3764⟩,⟨Z796,Z1749,Z2768,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),Z999,Z2145,Z3319⟩,⟨Z493,Z1217,Z2340,Z3575⟩,⟨Z674,Z1513,(R u114 Z2580 114),Z3831⟩,⟨(R u65 Z849 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u114 Z2798 114),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z904,(R u37 Z1906 37),(R Z2883 u64 64)⟩,⟨Z386,Z1067,Z2223,Z3386⟩,⟨(R Z541 u67 67),Z1341,Z2372,Z3654⟩,⟨(R u71 Z739 71),Z1580,Z2647,Z3948⟩⟩,⟨⟨Z179,(R Z938 u3 3),Z2011,(R u58 (R u57 Z2952 57) 58)⟩,⟨Z451,(R Z1128 u94 94),Z2258,Z3443⟩,⟨Z579,Z1397,Z2421,Z3739⟩,⟨Z772,(R Z1631 u64 64),(R Z2698 u124 124),Z4005⟩⟩,⟨⟨Z267,Z974,(R Z2061 u103 103),(R u63 Z3231 63)⟩,⟨Z478,Z1191,(R u101 Z2311 101),Z3524⟩,⟨Z632,(R (R Z1498 u89 89) u94 94),Z2486,Z3791⟩,⟨Z801,(R u114 Z1754 114),Z2781,(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1017 u92 92),Z2161,Z3326⟩,⟨Z500,Z1222,Z2344,Z3589⟩,⟨(R Z699 u94 94),Z1517,(R (R u114 Z2589 114) u122 122),Z3866⟩,⟨Z865,Z1843,(R u63 Z2808 63),Z865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z878,Z1861,(R u63 Z2821 63)⟩,⟨Z360,Z1023,(R Z2169 u122 122),Z3333⟩,⟨(R Z519 u3 3),Z1227,Z2358,Z3613⟩,⟨Z705,Z1556,(R (R Z2615 u49 49) u59 59),Z3878⟩⟩,⟨⟨Z87,(R u114 Z909 114),Z1931,Z2889⟩,⟨(R u65 Z415 65),Z1077,Z2230,Z3424⟩,⟨Z548,(R Z1366 u59 59),Z2379,Z3674⟩,⟨(R u71 Z748 71),Z1590,(R (R Z2668 u50 50) u60 60),Z3964⟩⟩,⟨⟨Z186,Z947,Z2029,(R u121 Z3138 121)⟩,⟨Z456,(R u71 Z1165 71),(R Z2270 u124 124),Z3458⟩,⟨(R Z596 u92 92),Z1406,Z2444,Z3757⟩,⟨Z777,(R (R Z1654 u92 92) u94 94),(R u101 Z2736 101),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z293,Z991,(R u121 Z2106 121),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z483,Z1198,(R u101 Z2322 101),Z3563⟩,⟨(R Z647 u69 69),Z1505,(R u121 Z2525 121),Z3822⟩,⟨Z809,Z1773,(R u114 Z2790 114),Z809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u114 Z894 114),Z1869,Z2839⟩,⟨(R u71 Z364 71),(R Z1046 u5 5),(R (R Z2194 u41 41) u59 59),Z3351⟩,⟨Z525,Z1288,Z2365,Z3617⟩,⟨(R u7 Z716 7),(R u63 Z1563 63),(R (R Z2620 u49 49) u59 59),Z3882⟩⟩,⟨⟨Z157,Z919,(R u101 Z1936 101),Z2908⟩,⟨(R u65 Z431 65),Z1100,Z2238,Z3430⟩,⟨Z570,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u63 Z2388 63),Z3708⟩,⟨Z758,(R Z1605 u127 127),Z2679,Z3976⟩⟩,⟨⟨(R Z191 u67 67),Z956,Z2049,(R (R Z3182 u61 61) u64 64)⟩,⟨Z467,(R u71 Z1172 71),(R Z2275 u124 124),Z3508⟩,⟨Z602,(R (R Z1469 u25 25) u61 61),(R Z2461 u64 64),Z3761⟩,⟨Z790,Z1712,Z2753,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z995,Z2135,Z3310⟩,⟨Z487,Z1205,Z2332,Z3570⟩,⟨Z657,Z1509,(R u114 Z2574 114),Z3828⟩,⟨(R u1 Z823 1),Z1799,Z2794,(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z901,(R u101 Z1901 101),Z2859⟩,⟨(R u71 Z368 71),Z1058,(R Z2220 u123 123),Z3382⟩,⟨Z535,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2369,Z3642⟩,⟨(R u7 Z725 7),(R u63 Z1569 63),(R Z2644 u123 123),Z3886⟩⟩,⟨⟨Z161,Z926,(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨Z443,(R Z1124 u94 94),Z2253,Z3436⟩,⟨Z574,(R (R Z1393 u89 89) u123 123),(R Z2404 u39 39),Z3722⟩,⟨Z769,(R Z1628 u64 64),(R u114 Z2686 114),Z3987⟩⟩,⟨⟨Z263,(R Z966 u67 67),(R Z2058 u103 103),(R (R Z3207 u94 94) u122 122)⟩,⟨Z473,Z1183,(R u101 Z2304 101),Z3514⟩,⟨(R Z625 u5 5),(R (R Z1494 u89 89) u94 94),Z2483,Z3784⟩,⟨Z798,(R u114 Z1750 114),Z2769,Z4132⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1000,Z2148,Z3321⟩,⟨Z496,Z1219,Z2341,Z3577⟩,⟨Z675,Z1514,(R u114 Z2583 114),Z3832⟩,⟨(R u65 Z853 65),Z1818,Z2799,(R u65 Z853 65)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u114 Z905 114),(R u37 Z1907 37),(R Z2884 u64 64)⟩,⟨Z387,(R Z1070 u69 69),Z2224,Z3390⟩,⟨(R Z544 u67 67),Z1358,Z2373,Z3656⟩,⟨(R u71 Z740 71),Z1581,Z2653,Z3956⟩⟩,⟨⟨Z181,(R Z940 u3 3),Z2022,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z452,(R u7 Z1139 7),Z2260,Z3445⟩,⟨Z581,Z1399,(R (R Z2432 u103 103) u127 127),Z3752⟩,⟨Z773,(R Z1632 u64 64),Z2700,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),Z977,(R u121 Z2093 121),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z479,Z1193,(R u101 Z2313 101),Z3527⟩,⟨Z635,Z1501,Z2487,Z3792⟩,⟨Z802,(R u114 Z1755 114),Z2783,(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1018 u92 92),(R Z2164 u122 122),Z3327⟩,⟨Z503,Z1223,Z2345,Z3591⟩,⟨(R Z701 u94 94),Z1520,(R (R u114 Z2591 114) u122 122),Z3868⟩,⟨Z866,Z1844,(R u63 Z2811 63),Z866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
