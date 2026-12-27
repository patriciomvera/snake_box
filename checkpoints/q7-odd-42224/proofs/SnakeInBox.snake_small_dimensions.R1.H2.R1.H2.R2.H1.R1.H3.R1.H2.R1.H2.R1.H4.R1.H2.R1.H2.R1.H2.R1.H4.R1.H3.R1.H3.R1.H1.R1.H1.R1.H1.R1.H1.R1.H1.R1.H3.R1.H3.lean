import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109961363914776) (lf 286725) (lf 286725)) (lf 11068532859376786292772) (lf 14698586323) (lf 13577312605488510795824)) (node (node (lf 14026940553) (lf 15302344804) (lf 14026940553) (lf 14026940553)) (lf 1396149973103861798) (lf 9150562459341049888920) (lf 141304358904033)) (node (node (lf 12550643867) (lf 136353804124246) (lf 12550643867) (lf 12550643867)) (lf 1441187619047669792) (lf 123709622460577) (lf 3326251)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 136904835915977) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 1243039678521843716) (lf 17047224384) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 105016045559979) (lf 51132995575837) (lf 3285391)) (node (node (lf 121506572181645) (lf 17047683192) (lf 121506572181645) (lf 121506572181645)) (lf 1613893) (lf 1603340847951945764) (lf 3408193)) (node (lf 2886000675) (lf 7315529805) (lf 15906726059) (lf 3375473))) (node (node (node (lf 112161729937549) (lf 11543371820) (lf 112161729937549) (lf 112161729937549)) (lf 35737416605713) (lf 122610110881943) (lf 16577650871)) (node (node (lf 10256632915856673923078) (lf 125357748158536) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 864795044787617948) (lf 1576312652513787934) (lf 3162383)) (node (lf 10805829787) (lf 125358554316997) (lf 1612345848116068390) (lf 3162443)) (node (lf 12282355879) (lf 8707854109071898083468) (lf 132507057873125) (lf 3219847))) (node (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 10330320810210796666888) (lf 16107823216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015911309471) (lf 12986944728738600452128) (lf 3522841)) (node (lf 35736342732825) (lf 57729259970569) (lf 66527500755045) (lf 3408215)) (node (lf 127555161342088) (lf 62127843385361) (lf 132507192058031) (lf 13422362631)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 130304812884133) (lf 1794259) (lf 141303419363565)) (node (node (lf 7674638256168252833928) (lf 2080954) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642742935) (lf 14832853147) (lf 141303956250817)) (node (node (lf 14698373275) (lf 131956428636256) (lf 14698373275) (lf 14698373275)) (lf 106115691421857) (lf 9445746397716005126304) (lf 3178801)) (node (lf 123705863938193) (lf 647245) (lf 132506789388489) (lf 3424613))) (node (node (node (lf 13490069641) (lf 117658213859356) (lf 13490069641) (lf 13490069641)) (lf 11879702695) (lf 972894631594852500) (lf 2023635)) (node (node (lf 1286293) (lf 14362001475) (lf 1286293) (lf 1286293)) (lf 104466222637210) (lf 123709890978005) (lf 3416479)) (node (lf 8117288054694580748428) (lf 55530236715013) (lf 125909316706469) (lf 3522881)) (node (lf 55528357404677) (lf 5167947789) (lf 1071986469458690218) (lf 3482023))) (node (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (lf 11216124826914795126800) (lf 8191327264458147414166) (lf 206716307046456)) (node (node (lf 100615985504407) (lf 17047289928) (lf 100615985504407) (lf 100615985504407)) (lf 1432179870104141854) (lf 140202833862871) (lf 3293455)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 131407143526567) (lf 3293515)) (node (lf 11879637157) (lf 778319) (lf 132507057627309) (lf 3441021))) (node (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 132504104607889) (lf 136904298930389) (lf 141304358887615)) (node (node (lf 10330428900450345582600) (lf 2080975) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 140200551833775) (lf 1585320401323032608) (lf 3440925)) (node (lf 53330676293661) (lf 12101532530700077006856) (lf 66527500755017) (lf 3539287)) (node (lf 163830319898658) (lf 101553901350691461298487312) (lf 140203773452463) (lf 15033171975)))) (node (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 186923151433748) (lf 141303419363505)) (node (node (lf 1269911) (lf 13893107776) (lf 1269911) (lf 1269911)) (lf 135252682399894) (lf 999920078253867162) (lf 1157564758855909568)) (node (node (lf 51129237020685) (lf 131956697071716) (lf 51129237020685) (lf 51129237020685)) (lf 869299194305052832) (lf 15772459235) (lf 3506487)) (node (lf 123708011454617) (lf 1925325) (lf 15638241481) (lf 3359079))) (node (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 188022797295686) (lf 16712130791)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 106115557187757) (lf 123709890928797) (lf 3547567)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3211591)) (node (lf 1876133) (lf 14832771277) (lf 62129722662957) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 136350985551916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460911) (lf 9076798001593970114710) (lf 141303956300009)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 106115691405471) (lf 8265145767599913156766) (lf 3227925)) (node (lf 14966579351) (lf 126458200178887) (lf 135805189808295) (lf 3342673)) (node (lf 15637815463) (lf 1827023) (lf 1080994217999302828) (lf 3383707))) (node (node (node (lf 5436219409) (lf 12886425664) (lf 5436219409) (lf 5436219409)) (lf 1540260) (lf 136903762026649) (lf 1153061708850118878)) (node (node (lf 972865490711134356) (lf 126458065109076) (lf 972865490711134356) (lf 972865490711134356)) (lf 9371806279240076607646) (lf 123710025212065) (lf 3359011)) (node (lf 53330676293649) (lf 119311039013063) (lf 66528037642313) (lf 3211615)) (node (lf 128654538801323) (lf 132506252353737) (lf 1974385) (lf 16643981319)))) (node (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 4228259887) (lf 121510330785989) (lf 141303419117745)) (node (node (lf 15944596496389) (lf 125357211287616) (lf 15944596496389) (lf 15944596496389)) (lf 66524816023607) (lf 6510321741) (lf 3187075)) (node (node (lf 103914654638235) (lf 136354877866086) (lf 103914654638235) (lf 103914654638235)) (lf 1153027620231053472) (lf 59930430971973) (lf 3277119)) (node (lf 8265006124671624773776) (lf 128657491869900) (lf 16712016073) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 12483657772) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 1540282755446259734) (lf 17114783959)) (node (node (lf 30238650343447) (lf 13893173320) (lf 30238650343447) (lf 30238650343447)) (lf 103916399599773) (lf 1008927827197264028) (lf 3326217)) (node (lf 6375596059) (lf 125908377215173) (lf 1892455) (lf 3424585)) (node (lf 56628540203047) (lf 13758931085) (lf 7315693613) (lf 3473785))) (node (node (node (lf 1433759) (lf 12214362166) (lf 1433759) (lf 1433759)) (lf 11879686289) (lf 119311441764505) (lf 1153058410315186392)) (node (node (lf 13745439023113) (lf 15302516836) (lf 13745439023113) (lf 13745439023113)) (lf 140200686117047) (lf 53332690051105) (lf 3408153)) (node (lf 35736342749213) (lf 57729796874311) (lf 9076843046387410583718) (lf 3473749)) (node (lf 96768164659336) (lf 62127843418185) (lf 1648378493358686254) (lf 12214255623))) (node (node (node (lf 11879456909) (lf 1695930) (lf 11879456909) (lf 11879456909)) (lf 1499191) (lf 136903761928345) (lf 1148553160883421374)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 141302345474265) (lf 3227943)) (node (lf 123705863954589) (lf 119310502109321) (lf 15638257893) (lf 3375457)) (node (lf 26941055082509) (lf 8265082710607389065360) (lf 62129722695761) (lf 100065759117336))))) (node (node (node (node (node (lf 1161964990027055108) (lf 10201194520) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 11068532859376786292748) (lf 1745107) (lf 13577312605488242360368)) (node (node (lf 11879587985) (lf 15436562534) (lf 11879587985) (lf 11879587985)) (lf 1396149973103861782) (lf 9150593986187843141784) (lf 141304358904001)) (node (node (lf 14698127515) (lf 17047404630) (lf 14698127515) (lf 14698127515)) (lf 1441187619047604256) (lf 9445746397716005191888) (lf 3375405)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 16712016103) (lf 3539297))) (node (node (node (lf 9740205138888510980100) (lf 10469629980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449468967) (lf 121510330671253) (lf 9445818464106941382832)) (node (node (lf 10537345173) (lf 13422362691) (lf 10537345173) (lf 10537345173)) (lf 105016045559963) (lf 6241820701) (lf 3293443)) (node (lf 121508719730837) (lf 46734412161093) (lf 1603338648727093284) (lf 3440961)) (node (lf 1306066984232058915) (lf 5436448781) (lf 16040943843) (lf 3408241))) (node (node (node (lf 112161730035853) (lf 13892943916) (lf 112161730035853) (lf 112161730035853)) (lf 62126769446957) (lf 119311441649815) (lf 9372063017957162926262)) (node (node (lf 10671562903) (lf 126457259802696) (lf 10671562903) (lf 10671562903)) (lf 1564735) (lf 1576312102153994270) (lf 3211535)) (node (lf 10805829783) (lf 1630279) (lf 13208364209916567142438) (lf 3195211)) (node (lf 15503581351) (lf 1695823) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 1140957193) (lf 117659958689846) (lf 1140957193) (lf 1140957193)) (lf 12953460881) (lf 119311441666201) (lf 893021)) (node (node (lf 10330428900450345598996) (lf 16643981391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 140200551866551) (lf 1585320401457348640) (lf 3326235)) (node (lf 53328528777241) (lf 12101532530700077023300) (lf 57731273498697) (lf 3424599)) (node (lf 127555161325704) (lf 62128917192721) (lf 140203907735727) (lf 1695751)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 6936768500368374268044) (lf 1744981) (lf 132507192107217)) (node (node (lf 1237141) (lf 12885450816) (lf 1237141) (lf 1237141)) (lf 135802505322647) (lf 14967070931) (lf 141303956119745)) (node (node (lf 981886983952629915) (lf 136354475212896) (lf 981886983952629915) (lf 981886983952629915)) (lf 141300197744829) (lf 9445746397715736690848) (lf 3359031)) (node (lf 123708011454621) (lf 181424653697090) (lf 16175145189) (lf 3457381))) (node (node (node (lf 13490135177) (lf 123155772080156) (lf 13490135177) (lf 13490135177)) (lf 12819243183) (lf 990909030104334484) (lf 1859795)) (node (node (lf 14295474325) (lf 15033172035) (lf 14295474325) (lf 14295474325)) (lf 103366643761306) (lf 123709890977949) (lf 3449251)) (node (lf 8117414157133615939732) (lf 55531042086981) (lf 128108474179749) (lf 3547567)) (node (lf 1315075282931302404) (lf 6241755149) (lf 1941613) (lf 3506545))) (node (node (node (lf 253959) (lf 125355869110316) (lf 253959) (lf 253959)) (lf 11879702701) (lf 9076798002144061571222) (lf 25233924152)) (node (node (lf 118209782161559) (lf 14227767375) (lf 118209782161559) (lf 118209782161559)) (lf 1432179319744348190) (lf 140202833862815) (lf 3326223)) (node (lf 12819095707) (lf 127008023060679) (lf 127008828350631) (lf 3342667)) (node (lf 11208532105) (lf 909391) (lf 1080994218402152620) (lf 3473789))) (node (node (node (lf 5435957257) (lf 131953610063926) (lf 5435957257) (lf 5435957257)) (lf 8855301943827497320592) (lf 123709622493337) (lf 141304358756543)) (node (node (lf 88520954912905) (lf 117661971955796) (lf 88520954912905) (lf 88520954912905)) (lf 140200551833759) (lf 123710025212121) (lf 3522845)) (node (lf 35736342700049) (lf 114912455614661) (lf 66528037642341) (lf 3244381)) (node (lf 102816082665643) (lf 132505178579145) (lf 8855513644349823500462) (lf 15301640199)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136349643374616) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433647) (lf 186922681532436) (lf 141303419347177)) (node (node (lf 1728663) (lf 116561118134336) (lf 1728663) (lf 1728663)) (lf 135252212498582) (lf 1810525) (lf 1157564758855778496)) (node (node (lf 10478164982626875818004) (lf 136354743648356) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1153027620231151792) (lf 15772475619) (lf 3522871)) (node (lf 123708011454609) (lf 1794255) (lf 136905372803273) (lf 3408231))) (node (node (node (lf 24740957888517) (lf 136349911810076) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 1540282755446259734) (lf 16712130775)) (node (node (lf 14295441557) (lf 16643981379) (lf 14295441557) (lf 14295441557)) (lf 106115557187741) (lf 123709890863261) (lf 3383707)) (node (lf 4228128799) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3227975)) (node (lf 15369347237) (lf 15906513101) (lf 7584194637) (lf 3408249))) (node (node (node (lf 1302673) (lf 17047060524) (lf 1302673) (lf 1302673)) (lf 16174686383) (lf 123709622509781) (lf 141303956299993)) (node (node (lf 963870386419859607) (lf 15033172047) (lf 963870386419859607) (lf 963870386419859607)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3211543)) (node (lf 14966841503) (lf 1646665) (lf 9076870068535266394310) (lf 3375445)) (node (lf 15637733513) (lf 1958095) (lf 1957999) (lf 10200743943))) (node (node (node (lf 82209907429036952849055752) (lf 1523779) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1540244) (lf 136904298930377) (lf 1153061708850118846)) (node (node (lf 972861642219094152) (lf 131955623329876) (lf 972861642219094152) (lf 972861642219094152)) (lf 1581121) (lf 123710025179297) (lf 3457315)) (node (lf 87046200935750735069642768) (lf 119310502125705) (lf 132506789404901) (lf 3277151)) (node (lf 128655344124075) (lf 123709085524113) (lf 62129856946257) (lf 2080775)))) (node (node (node (node (lf 581639) (lf 12483526684) (lf 581639) (lf 581639)) (lf 7449485359) (lf 117112149942421) (lf 9445818464107210014928)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 53332555702301) (lf 3195139)) (node (node (lf 103914386186381) (lf 17047535718) (lf 103914386186381) (lf 103914386186381)) (lf 1153027620096835744) (lf 57731139018789) (lf 3326271)) (node (lf 8265006124671624741008) (lf 1679437) (lf 9150666052579048063176) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 105564659515436) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 1540282755446259734) (lf 17114783927)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 12953559213) (lf 995415378645057692) (lf 3178765)) (node (lf 4228112407) (lf 125908377247941) (lf 57731273252903) (lf 3457353)) (node (lf 10846928735012479320070) (lf 15906611405) (lf 59930162339885) (lf 3506553))) (node (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 123709622509769) (lf 140754200477928)) (node (node (lf 31337759301653) (lf 15435874383) (lf 31337759301653) (lf 31337759301653)) (lf 140200686117039) (lf 53332689952801) (lf 3424537)) (node (lf 35736342749209) (lf 44535120453641) (lf 9076870068535266164902) (lf 3490133)) (node (lf 127555161342116) (lf 62128917192781) (lf 132507192090855) (lf 1523719))) (node (node (node (lf 14026940557) (lf 14228602964) (lf 14026940557) (lf 14026940557)) (lf 34638441930775) (lf 9150593986187843240136) (lf 141304358969585)) (node (node (lf 18924945435) (lf 125358687682646) (lf 18924945435) (lf 18924945435)) (lf 35737953509409) (lf 123709890961569) (lf 3309863)) (node (lf 106113677910169) (lf 119311039013001) (lf 136905372803303) (lf 3408225)) (node (lf 59926672416805) (lf 8855378520966094717072) (lf 62129722499121) (lf 12483493912))))) (node (node (node (node (node (lf 872488965) (lf 13892780056) (lf 872488965) (lf 872488965)) (lf 11068532857727317475340) (lf 14698602707) (lf 13577312604388730732592)) (node (node (lf 14027071633) (lf 16107651184) (lf 14027071633) (lf 14027071633)) (lf 1396146674501730326) (lf 14967087323) (lf 141304358772929)) (node (node (lf 120409073885339) (lf 125359358771296) (lf 120409073885339) (lf 120409073885339)) (lf 1441187618644951072) (lf 8302034753247350751392) (lf 3391789)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 15638257865) (lf 3375461))) (node (node (node (lf 10268844169) (lf 13892812828) (lf 10268844169) (lf 10268844169)) (lf 7449600047) (lf 990910679573217476) (lf 9445818463007429755056)) (node (node (lf 1253525) (lf 1695811) (lf 1253525) (lf 1253525)) (lf 855787295844155546) (lf 6241755165) (lf 3326211)) (node (lf 121508719730829) (lf 55530505183301) (lf 1603340847750348836) (lf 3473729)) (node (lf 1351717) (lf 6241755205) (lf 16040943787) (lf 3441009))) (node (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (lf 62125695672337) (lf 135804653068487) (lf 2039929)) (node (node (lf 12282175639) (lf 131954818023496) (lf 12282175639) (lf 12282175639)) (lf 35738356211759) (lf 140202833862875) (lf 3244303)) (node (lf 12819112095) (lf 56630687899719) (lf 128108608413863) (lf 3244363)) (node (lf 15503646887) (lf 663631) (lf 132507057823949) (lf 3391869))) (node (node (node (lf 2214731789) (lf 123157516910646) (lf 2214731789) (lf 2214731789)) (lf 16174817457) (lf 136903762043033) (lf 25502253148)) (node (node (lf 10330428896601853558792) (lf 16644694136) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 140200551866543) (lf 12986944728738600452128) (lf 3375389)) (node (lf 35736342732817) (lf 12101532526851584983048) (lf 66528037642343) (lf 3473751)) (node (lf 1400875) (lf 101553310987325458780586000) (lf 140203773485287) (lf 14227767303)))) (node (node (node (node (lf 2483134469) (lf 125354526933016) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486564) (lf 51132995510293) (lf 132507192107185)) (node (node (lf 1269909) (lf 109964048269376) (lf 1269909) (lf 1269909)) (lf 104465886920854) (lf 14967070875) (lf 141303419248833)) (node (node (lf 1286173) (lf 17047486560) (lf 1286173) (lf 1286173)) (lf 141300197728433) (lf 9445746396616225063072) (lf 3408183)) (node (lf 106113677861009) (lf 1695949) (lf 136904835899593) (lf 3506533))) (node (node (node (lf 109961364504713) (lf 125354795368476) (lf 109961364504713) (lf 109961364504713)) (lf 16040468655) (lf 990910679573102740) (lf 16510632146)) (node (node (lf 1745045) (lf 15301640259) (lf 1745045) (lf 1745045)) (lf 104466155389082) (lf 121510733455517) (lf 3514795)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 130307497435301) (lf 3195205)) (node (lf 1417381) (lf 7315496973) (lf 7584194661) (lf 3539313))) (node (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 9076770979996205891734) (lf 206716307046456)) (node (node (lf 12282224791) (lf 14228774996) (lf 12282224791) (lf 12282224791)) (lf 106115691405495) (lf 140202699612375) (lf 3490065)) (node (lf 14966579355) (lf 117661570236615) (lf 135805726941383) (lf 3178833)) (node (lf 15637733541) (lf 1712335) (lf 1080994218401956012) (lf 3506557))) (node (node (node (lf 3288604689) (lf 136351656640566) (lf 3288604689) (lf 3288604689)) (lf 12684927125) (lf 136903762026697) (lf 140204310388927)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (lf 7084410014100092207262) (lf 123710025212113) (lf 3178785)) (node (lf 53328528744465) (lf 119310502125765) (lf 62129454227529) (lf 3277149)) (node (lf 129205167038635) (lf 132506252353741) (lf 9372026984762365821102) (lf 15435874311)))) (node (node (node (node (lf 73735) (lf 17046896664) (lf 73735) (lf 73735)) (lf 3288719403) (lf 1531274456545656852) (lf 132507057856721)) (node (node (lf 115459056910484) (lf 117660629778496) (lf 115459056910484) (lf 115459056910484)) (lf 1107989974220062870) (lf 6510321749) (lf 1157564758318907584)) (node (node (lf 10478164982626875817996) (lf 17047519332) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1153027620231151776) (lf 128658297356515) (lf 3211577)) (node (lf 7084274890716363292816) (lf 1925327) (lf 16712081641) (lf 3457383))) (node (node (node (lf 42334217805837) (lf 17046929436) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 188022797295638) (lf 16712130743)) (node (node (lf 14295474325) (lf 2080835) (lf 14295474325) (lf 14295474325)) (lf 12685107373) (lf 121510330736797) (lf 3178761)) (node (lf 6375612447) (lf 117111747322053) (lf 1062975421309026468) (lf 3375433)) (node (lf 1368103) (lf 14832738501) (lf 7584194605) (lf 3424633))) (node (node (node (lf 1433745) (lf 12483739702) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 119311441764553) (lf 136905775456473)) (node (node (lf 1253401) (lf 15034081376) (lf 1253401) (lf 1253401)) (lf 106115691372719) (lf 1843297) (lf 3227927)) (node (lf 8191210140627843104918) (lf 44535120453701) (lf 9076870068535266394278) (lf 3391829)) (node (lf 11879620745) (lf 1712209) (lf 62129856897071) (lf 10469212167))) (node (node (node (lf 9731940489) (lf 13423296584) (lf 9731940489) (lf 9731940489)) (lf 1343636) (lf 123709622395033) (lf 1153061708849987774)) (node (node (lf 972865490711134344) (lf 136353669906516) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356228145) (lf 123710025113761) (lf 3227941)) (node (lf 88521357631641) (lf 119311039013061) (lf 136904835916005) (lf 3318163)) (node (lf 1417261) (lf 132505178546321) (lf 62129856946225) (lf 85772107743256)))) (node (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 121510599237829) (lf 9445818464107210014896)) (node (node (lf 46730922074117) (lf 131954281152576) (lf 46730922074117) (lf 46730922074117)) (lf 66524816023577) (lf 6510321693) (lf 3227907)) (node (node (lf 121508719730843) (lf 136355548954736) (lf 121508719730843) (lf 121508719730843)) (lf 565315) (lf 59930162274341) (lf 3350935)) (node (lf 2617548835) (lf 5436448837) (lf 16040960235) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 11543273516) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 119311441748119) (lf 16577781975)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 12953559197) (lf 1826911) (lf 3195149)) (node (lf 6375596055) (lf 116561924391109) (lf 1612349146718330950) (lf 3490121)) (node (lf 10847144907794593103878) (lf 14832738445) (lf 7315497005) (lf 3539321))) (node (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 106114751766673) (lf 136904298930391) (lf 140754200477912)) (node (node (lf 18143619768329) (lf 15436734566) (lf 18143619768329) (lf 18143619768329)) (lf 140200686117023) (lf 53332555735073) (lf 3473689)) (node (lf 53328528793625) (lf 57729796874309) (lf 1908841) (lf 3539285)) (node (lf 1044931881714614408) (lf 62128917192777) (lf 140203907735787) (lf 12885426183))) (node (node (node (lf 10805715081) (lf 14362820694) (lf 10805715081) (lf 10805715081)) (lf 31339772698647) (lf 8265118743802991411352) (lf 141304358969569)) (node (node (lf 10671595675) (lf 126458199326806) (lf 10671595675) (lf 10671595675)) (lf 11806208975238511067168) (lf 123709890896033) (lf 3195179)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 132506789404873) (lf 3440993)) (node (lf 59926672416781) (lf 8855446076609906966672) (lf 13577312605488510992464) (lf 105563317338136))))) (node (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 11068532859376786243596) (lf 1761491) (lf 132507192107241)) (node (node (lf 14027202705) (lf 16644522104) (lf 14027202705) (lf 14027202705)) (lf 1396149973036613654) (lf 14832853203) (lf 141303956250849)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 106115691421873) (lf 9445746397716005191840) (lf 3522861)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 136905372803301) (lf 3391845))) (node (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 990910679573217428) (lf 2023651)) (node (node (lf 14295441557) (lf 14227767363) (lf 14295441557) (lf 14295441557)) (lf 104466222637226) (lf 12839366271999003951132) (lf 3350935)) (node (lf 6936696433977169445004) (lf 55531042054213) (lf 13134568226422339960868) (lf 3506497)) (node (lf 55528357404707) (lf 7315497029) (lf 15772442795) (lf 3457393))) (node (node (node (lf 385041) (lf 117659287601196) (lf 385041) (lf 385041)) (lf 62126769446929) (lf 9076798002144061571270) (lf 25233924200)) (node (node (lf 14429659287) (lf 136352864600136) (lf 14429659287) (lf 14429659287)) (lf 35738356211743) (lf 123710025195679) (lf 3260687)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 131407143526599) (lf 3260747)) (node (lf 126456052433063) (lf 647239) (lf 132507057823917) (lf 3416479))) (node (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (lf 16174686353) (lf 123709622493385) (lf 141304358887647)) (node (node (lf 10330428900450345598984) (lf 2080847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 140200551866527) (lf 1585320401457250336) (lf 3391773)) (node (lf 53328528777233) (lf 12101532530700077023240) (lf 62129454243913) (lf 3490135)) (node (lf 25841543503907) (lf 101553901283135817486237712) (lf 140203773485231) (lf 14362001415)))) (node (node (node (node (lf 4630618117) (lf 126454038577176) (lf 4630618117) (lf 4630618117)) (lf 8707655931444491223180) (lf 186923151433796) (lf 141303419363561)) (node (node (lf 1728661) (lf 12885549120) (lf 1728661) (lf 1728661)) (lf 135252682399910) (lf 14698569883) (lf 1157564758855909600)) (node (node (lf 18143888187405) (lf 126459138850916) (lf 18143888187405) (lf 18143888187405)) (lf 141300197630113) (lf 15504023779) (lf 3424567)) (node (lf 123705863905425) (lf 1794253) (lf 16712016101) (lf 3539301))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 1761367) (lf 17114800375)) (node (node (lf 10537345173) (lf 15435874371) (lf 10537345173) (lf 10537345173)) (lf 12953559227) (lf 123709890928845) (lf 3522821)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3227973)) (node (lf 15369347237) (lf 14027432133) (lf 62129722662989) (lf 3252619))) (node (node (node (lf 647215) (lf 131952938975276) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 9076798002144061472918) (lf 206716307046456)) (node (node (lf 14429905047) (lf 14362001487) (lf 14429905047) (lf 14429905047)) (lf 106115691405487) (lf 140202699579551) (lf 3195157)) (node (lf 12819095703) (lf 126457663258823) (lf 131407143297191) (lf 3211601)) (node (lf 11879637129) (lf 1695943) (lf 1067481769849749676) (lf 3539325))) (node (node (node (lf 5436088337) (lf 17047142454) (lf 5436088337) (lf 5436088337)) (lf 12617810068) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 125358553464916) (lf 720660063086346376) (lf 720660063086346376)) (lf 9371810785588751483038) (lf 141302345490653) (lf 3277089)) (node (lf 53330676293657) (lf 110514274869385) (lf 66527500738633) (lf 3162463)) (node (lf 102266259734699) (lf 132505178579089) (lf 9372022478413690945710) (lf 16107044871)))) (node (node (node (node (lf 188423) (lf 94568469331996) (lf 188423) (lf 188423)) (lf 3288719399) (lf 1531274456545656852) (lf 141303419347121)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 35737953558553) (lf 53332555767837) (lf 1157561459784024256)) (node (node (lf 10478164982626875768844) (lf 131956831289446) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9445602264933595480224) (lf 1876069) (lf 3211583)) (node (lf 8264866511433774596240) (lf 1925339) (lf 16175145161) (lf 3506535))) (node (node (node (lf 9887797112474236461060) (lf 100067101294636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 188022327394326) (lf 17114783975)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 12685107357) (lf 1008927827197329612) (lf 3211529)) (node (lf 4228112411) (lf 125907840344261) (lf 1062977070777794724) (lf 3408201)) (node (lf 56628540137507) (lf 15906480325) (lf 7315693645) (lf 3449251))) (node (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (lf 12953460909) (lf 136903762043093) (lf 141303956185305)) (node (node (lf 18143619768341) (lf 15301640271) (lf 18143619768341) (lf 18143619768341)) (lf 106115691372703) (lf 53332690051153) (lf 3375385)) (node (lf 1318945) (lf 40136939708425) (lf 8781695141208057757862) (lf 3424597)) (node (lf 15637717129) (lf 53331750395977) (lf 1648379043718479918) (lf 11543085063))) (node (node (node (lf 10805715085) (lf 1523791) (lf 10805715085) (lf 10805715085)) (lf 12617810068) (lf 136904298930329) (lf 1153061708313116862)) (node (node (lf 972865490711117960) (lf 17047388244) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356228129) (lf 123709890961617) (lf 3211559)) (node (lf 106113677910173) (lf 128107668906181) (lf 128108608659657) (lf 3342687)) (node (lf 59926672416811) (lf 132506252353681) (lf 62129856913489) (lf 94568200896536)))) (node (node (node (node (lf 40133852209157) (lf 10469531676) (lf 40133852209157) (lf 40133852209157)) (lf 7449468971) (lf 121510599237781) (lf 8892402629997261095088)) (node (node (lf 1243008891927830532) (lf 136352327729216) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 1405189058262908952) (lf 6241820749) (lf 3252619)) (node (node (lf 121508719763613) (lf 17047617648) (lf 121508719763613) (lf 121508719763613)) (lf 581699) (lf 1603340847951945796) (lf 3375425)) (node (lf 2885984291) (lf 6241787981) (lf 15906726115) (lf 3309935))) (node (node (node (lf 112711552868493) (lf 109962706092076) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446959) (lf 122610110881991) (lf 16577781943)) (node (node (lf 47832447049751) (lf 123158724870216) (lf 47832447049751) (lf 47832447049751)) (lf 12684992669) (lf 53332690001951) (lf 3326221)) (node (lf 6375858207) (lf 125358017413317) (lf 1612349146718330918) (lf 3539273)) (node (lf 10847144912193109417990) (lf 15906480269) (lf 13429734148748914294828) (lf 3187075))) (node (node (node (lf 113261375897744) (lf 13893025846) (lf 113261375897744) (lf 113261375897744)) (lf 132504104607917) (lf 123709622509721) (lf 136905708339416)) (node (node (lf 31337759301641) (lf 16107044943) (lf 31337759301641) (lf 31337759301641)) (lf 105015911309487) (lf 1585320401457348688) (lf 3490073)) (node (lf 53330676293663) (lf 44535120437257) (lf 62129454243941) (lf 3359063)) (node (lf 127554490237064) (lf 53331750363153) (lf 140203907735783) (lf 548871))) (node (node (node (lf 11879456905) (lf 15033909344) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 9150593986187843240088) (lf 141304358969537)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 1441187619047669808) (lf 141302345474209) (lf 3309867)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 16175145191) (lf 3490145)) (node (lf 11068262641749675245580) (lf 14430150867) (lf 13577312605488510992432) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8a598c0b504e52cbe2c08658965b01443a687bf0d812cae4a98302965305845334b27811609d2592c1a513492c8e0b487289643191c58fc93f0a412c763268b1b943e104258cc5b1123d2c5e0458272962b281c48a4b13836609da588c5730a612c3e1ee84e8961b025c13a4b0b819e0a4a584c1a504e91d163a2838a960f058418049af935e1d52582c363081e135c2184b038b322c0623c865e95ff13640714afd864e15b42934afb88ca197a57cc49715e92bde193841295eb0c9c20b4af388ca1972578c4770cb92bbe065829095db15e4298476d8ad219323a3c76d0d430e2c350874695d706d42a04ae9845e07ca573c64f0dbf038c3dd87810dbd255e4ab86da934705f44d14ae581960a4a571c01700320a123afc7d10ebd2b8616682a895bf0634131831895bb0abc1384adb80a20b2c56cc6c70f3a1c6256bc14715ab020c02f4ad3815a10aa568c1b110592b3e28783390aee14ca566c5db0a26154a565c407088d2b26129805e958f1704562c5110a5d2b0e0e285589583177c0e28554957f0b643394abd8b2e189212ac26904aa017a55dc3f500bd1d06063844a8d331a643a0838a9573091c55bc3e30c092ad61a8858506992ace0a6848d09a52ac61b2806b06c52abe2f182530c452ab611b822d03c126064c083028eaf1edc3ab4aab892610aa554c23503c12a9e19c852e954b02341394aa38c820a42550c1b1153d1d0e3a1838a953f02a413b4a9d856a0aa254dc29914cd2a6617282e700bd2a5e2648a958c7219d2168c2cf05a12a4e0a08a7f85520aac0a28a7e952318d41484a8f85c60a42546c59915012a2e05482728d531aa4544c7b30c952a1e16d82dd00bd27c624a84e88f2327c43c84a858382017a541c25303c12a0623c866094ff08c402f46e78f8e1b9a53ec1e50b5129ee281850d028e065253cc1ad04b6078a355c7a50d561ed43234a778c760bac14847878f0e29d63548a738f66191a538c34b0c7a1132537c7b912aa295a536c0a7080610a2535c7050f6529a605280ee92db25b42a04a67860a29963918a638d561ed432547298e520c12530c2c30559297e318863306a12976313853094b71ea43e54a59867214ca52bc5610a45295615d827085a30b4402f4a538f161ea43ac4a51835a078a524c1c11491293e3c087cc949b08ac525c14500bd292616a828c8dd71ac4375493f927e1e1a523c25100bd29163e3878694870b4c1544a418d521dec2744a3f8802109a51ec38507060ebc1a04a3b867214d251cc4e9146f1aac3be4a358c56029c2144a338992264631c844a8e531ca44c8864894630d2c2ac47058f8e1c12517c0ad1411276627489d90ea9260e4c18786945b28b412b825b113928b641d8265109d28ae12b81ad03b128a63c386a9144f1ecc3264a258b1a197a37ec7c10df9288e2638490944302b413b4a1f92a21eca50ec1ad1095286e4e3880694331e1c35487a30c09285e2b08648942b0fc41c24a1384da248a508c47908de23d2507c5650c912836466805e941702cc504c40301291e263db8788940f06c41384a05816611bc0794a0391da23dc33e88f4940311e4231890093ff16440d881de93fb099431149fb8c6a19724fcc58f0cc127de2c7865a93eb02cc13949f38c66115c32e49f18fa21e824f7c5d513db01441c586c30f821d0a4f5c397097127a6258842693cf18c42ba865a93cb06c446049e393020c124f0c7270eff1e043bf49df8cae14ac21449dd88e2197a4edc7c513b31f1c3bd49d787fe11324eac97f0f45274e0d889d1815a09d24e7c273011a0aa24e6c0c50521272e2c7865e8e271ac438949c9892e05a427149c7815a09ca4e2c5a70a29270e3db87b49383143c2bc8554937f14fc4dec96b0f611ace359875f086926ee1ff844a8e1f1edc38749b9838a0a3c2ac855b0a2608e42f649b78f6e1d8a4dac4010c5926ce25984ab073126c61ff8446935f1f1c36c49ad8ac2269c46049ab814e26a62018426934f06c44d2c0a504e9268e0c7805e928b0b644a249a1877a010a4cfc4a308212676132817b06311ad602880230d821efc35a499b816a09da4ccc40708a1265e24986648d9700ec10846a780a21a9c3654995893a138a4c9c17f0326017a4c8c6b10f79251616e826500be00944a2498f8c5e257a4c6c3210825262e2e38989836614c24c3c62f0cb5261623288bc8d5b1ab43ad49838f8e1c824c0c72112ff1f1c3e2497d88e219724bdc1b104e925e61fb850892ef1c2c3d8497582d22572204c4090c5925ce248809108a125c628a862c92df14fc4b6c78512d71f443c849698e3e1c2e3e8870a92cf06c44b1496581160a4a4b1c58b04ce078c040862492c30314149495f8b2a196a4aec64d12b70c044acc7b512af1edc391469f8006014434d87c10d851a76001869f0d3925563d4878a92a71ac439449518f8e1d524a7c33d0a5d2536029805505d9252e19f842492930e5c25d4947810225160e381e092870fdc13386228d4b0e2c3a580030d4e1a924a0c7c5127f1f1c3d9493d80a2092436087bf0e1124ee15d8939835a09c249bc18902f2017a49ac561038a230a499c57f038a0782498c875110221ec193840e925f02f421b492d8372175429f449b87b6126c274492b8aca21aa494c3390849249e492890f0aca2442492c56b0ac2245a491c0a504e5) (ReplayFast.packedGroup 6 0x21043eb883d13d9263604b898c989b235c45687eb13d925664ac82fe9897101431646df8dbe192a624c75f086d311e0b586a29843056c18045af984216bc39d4c458f361762621c63b18830b641474c3f8c760b641484c3d82de0c0261dc8cd073130e61f68508986f06d429f4c3587e21422619c0b7052130c60b384e8985f05a41804015802e00540734c2d878a0f2c3014c2b873e0e7420b4c29878a0f242734c27874e105a612c411074a104a611c31d08253086293832b0e752d0e3198b42962f11cc610430b851e0a4c1858b169843160432f4c1f902e300c424444388860a4a14ac0b70529307641b8c1b8c6a196a60cc62f0c6a21ba60bc017002a039260ac3e70d321d32609ca450e6d304622e8461112e223424b8af5064e1d644aa8522981f1e3c2914c0d82de05844154c0b90be0e62604c75f0dad301e5228520980b1dfc3d54c038136125c2084c018a1e15d42984bff8aa6156411b85ec97fb1a8c399834897f71ce43d24bf991220e625fbc5b115f92fc6224844d0cce2fc25fac4610cb12fce36286dc97e318ac2a94bef8af6196a5f6c4bd09c52fae25e867497d3090c3024be78c6218cc47e4ab58aea143c52fc5330a62288e1db833c937315ec32c407380620f7c03949458c6e17942a947d19156234c3f4869e8f8308fc4f647bf87ee1a0431246cb85721b2a3dbc401098a12423d7c449089618f41a747a98a2218b23d3c2e305591e561dc842a8f030eec1db842a8eeb0424154476f8802041c2548a228ecf199425287448aaf155c313855a8e930b6c4a247438c7e26e239ec3cf15691c761e78a5e86a30f3c1a8434d879e0d321a7c3cf069d0d261e38348868f0f1c1a34349863e0d221a3c31f068d1c6e38e871a8e031c7438046e38e3a1b8a35fc71d0d7d1ae638e86b887171dd41c540518eea0142001c77500051be63d786f88deb1ebc37a46d58f5e1b52368c7af0da11cce3d787328e771f043a1469b8f821a6a396c7c10e591b3e3e086ce8d7b1f0435e46af8f7e1aba395c7bf0edd004e39580128e0f1cac38347398f6e1ce2039c78100e51bce3c087668de31e0439e46c18f521b02366c7a90f4d1b263d487948d8b1ea439d41a38fa2068a1c5c7490715068e37881a28d831bcc0d140738d9a01ca028c6c900a11abe36080508d471b1402840138d5e004a001c6a300052e863e38ba096a3005c5a84a9380b62a4a35ac0150d692e262cb8b88972718dc5c949b390f226ca5f2c5610a4127fe01589fe926b15bc49a41bb803206ea060c017018106f600c81bc837f00640df45d78796175a1f3c3c507cd0cc618e83308bb30f2c2ec44c38792130a260c3c909810cce18e8332865f0c741974023802a008a1a4c01b06910d1e00d834687cb0f141f243e9878a0fa25f1c2e317b12d4e3438b5295af0f4456b43fb879a0fea1fcc3cd07f10ff61e683fc97c308bc0e345eb87a617aa269c3d109a517b61e985ec89a30f4426845ef87a617ba5c6c23317192ace1e88ab297bf0b64342831897bb18f41a5855297b702f421a4b5786962d5a363c6c700a12f6631d867897af02f443e469b8d36000a5eac4bd0cf129360418a4c97a7033c1484bd18ad2191a5e7c4c907e2116c281424f84c2093c02f49a19342293a068c64101a20a425e6c4c90cf12f2e0658448979321e402f4bc7805603da5e2c5dd0ce52f0e2b28646978315bc3264bbf85a619da5dec1b503c12b6634185df0c391bb602886c10f7e1bb23cec5c7035e14da227c05500a60bc2224c4490c52113a164c2c915b20142363c79d0d8d2eee2ef8672977306940ee4bb78076049a5dac5c90c412ece15882d3062d26ce4d9881a976315f45d7c5df0c4512ee08684ba975b2dec3254bab864214da53ac3d3079e156a3e2ca750f892a16148828f01922a125d4c58b0a6d2e9e06280ee974b0b541474ba383820a3a5d0c6230c4a0eec2ce8398890f121c242844685ab0b5c16a805e948f098c5234b9f8c7619d25cec2e905d6017a5cdc75f0f61293e012808892930e444a447c787a60f34311475b8eb6293c33247558f8e1d542074b9984c6017a5cbc343086d2e562dc85b512212e4e0e185e90aa92e462878552971f143c5bc4b8d8b4a07c25c5c10102552e261338b8780520782397c7af0e5d2e162b58646970719a41474b81805607823dac7b50f6e1e925bfc0b7086d2df623c859900560e1a5bdca1f081d2de631b85df0aa52dde2b38345146f0d8c218875f0e691d8e51b876296eb1134227840509a5290652087c481d701f4075802c96e70c9c48a474b8e960e2a5b8c0ad08512dbe15b8a8a96db16743114b6b856a09da5b4c0e712ae0c125b3c62908492d961ff8455084d292e1498291046a292a354c6a90f892d8e14681cb04e928e651c87b496c30af41374b5f864e104c5aeca530a3d2d6e15b827096b311e42cc8b5780560e0a5aac495082125a64b48b3c96a7164c239866096a302e434f4b4f836214ca5a6c1b505252d2e0d9885296930c9c28f4b47857e09c229ac3210b5614d25a2c68b1687117432e4b418d12257a59fc5950b1e2cec48f49d593aa181259ec0bd05052cee2d6891496730d142a0424d84ba093402f4b3787ba296e0b184e88f17296c3c546db8f6e1b6a370c0ad084d1ac635886e0966b11a432e46c38d860142599c29d0486)) (q (ReplayFast.packedGroup 6 0x1cf41798635051e033404582c304ea06940d681b110722204177855b11062224699c5b90cf619f4442887f0486157c0b785211307260c181455b8b06156a177c66904720bba39ec63510f20d441a6873d038a2c5c65b8373051e0a4c0f081df10fe11b4161814f047606b40d8816f10f62b241818839172a1254697c7211a5b25fc33245f593b610bc31a8093052617d4691c1c506a117d62fa8b45968a21fa2fac40310f611243fd816f0c6a0a4c0e2888305220b0c0da8879092a222433d8b9d110a17d443a85990052348c27483d507020c84207875d0eae254c3e483030bf61992691c16f0f061dec4a989510606300c1218d17903633f6644883893b7276c673c88519ab19ec4444999819e2662668c1b50a85332e671877a958716d441c85ab0ace2b0a4edc87d13b61b525d5c461196d276e66589db19a221fa4edc9db1102332c22487fb191605bc230845710ea21ec1ee849513e21dec4a8897f0cca16ac2da8839081e06bc5d549db999611243fd85ad19aa21fc0b78c8b08c2115c43a887b07ba12544f889db0cc933566658cd188ba322a665c4490ff618d432b88890cfa21fc0b7858316eb15742cc858f10ea0d3c44085ad16ea21ec4d883ff097a34443bd8a4512fe147c3328321092610925bac5ad07ba2d244f8877f0f1911262248b458cfa2222224c4490dab21c433f8888889321fc224847110f61254232887d08f20d3443a865701aa18d43ed887310ee222433d888507ba1b543e4877d0cca137c27485ab0b5a16cc2da84bf02e222043a588390d4e1f044db8ac399fa220a4dbc567068a175467346d590ea125413c887310ee1d5c4db8ccd081e0c8c3a286d51586220c1a28431086e12fc0604ac38a1e2b0a2a2c567068a0d9a224c63510f2197c66580cb0b061124442867b0b260d3c5ba44498c6a197c66585450b0617c434a8cf5019634b42244545819618d443c867f16ea2d142a28292999718d432f8cd110fa34cc44286350cbe21fc66586350cbe15741a983dd068a348c43d8d1706c60c9c66a47638ec610c2691c34507ba222431a865f0aba21e43ed887310ee34bc6918493093212743a5881b016210b41908b771a0212f425f85d30baa19e435380611739348e69186649a5f18d4697865e9a471f0c3e487cd0ebe1ce43bf843706ce13a405b801d1a4534ce31a85950cbd34c6249849d084e02c440d4d2f8b5a3352696c66b052134ae2d688809a5318d465b4d2784ea0694290878b8f161992692c4bf15b5348e0ab80f49a4306944e84d1f8532192268ec37f1a370c8428f4d198c0a1f6c43988770e461f2433284d709ba10d4642813b0605345e43d84950e6e25442c78930968b119431a887913f62d1433f8cf516e9345631b85df0d0219ca689ccc1087134461ee84e69a1f022c2264d0d876a0d02685c9e109cd2dd62248b7502a60342684c35108c20d3a683c1c50525341635786bb006d340e07a808b01ed34061b1853d19ff25ac39a4cfd835e300267dc3ff084933e62c1865e99ef144c3164cf58b320d3a679c63512bd33c6317888899df25ac29e4bef8c622fba676c5990cb533ae5468bdb0ff533a631885830cb5339e3c8860299cb16c42ff4b2f8c6211b45974ce392a210423c8c7910a7927661ee809b02c6125c4ec4ce1830e337e131831a99bb07344b24bf58c662fd266dc411086233664a8876099a721d4668856319a60c9c249851f19af294c2074cd58b1e2202669c345064e2d7c28f87850f1a1d7c378843708620d8c1b284bd07aa036428184770ff533462c18882999f058420889af01c5333620589309997166443a4cc9868a21f2602c49707ba05a46024c09886a30240714cc7925a2d42662c3ff0c59330e0b180e299831bcc3cb4c0589d230143024cbf8b06306a65ec427076a0cfa64ccc990ce115662878558997711bc2144cb9858e057c1804cb78b32197a65ac2430b6a0c0c3028cb38d9a1c922fac49502de22141ee856709d21de43c1877b12d6254c4bf853f060617d43324cb18c66115c4d84caf846a08dc3394cad8cfa2d0a117c22f03e132ae08082a89593099c5644ca98c6611742648aca994f0c9c1a28b5f08261d4c3ac896b0d8a14f42f98362994b06b415a8270976b044c08b813700721af436149d993b22bd2396c32f0e5a1ada130c26107de2ed2651c0b316d5328619c8c9d0a65327e26489b0978b1a04171863b17893276315842893c7278c3324c9b857a206a64cc5d30a79325e0d98b46992b097c15d831a99271f243ab84950822300c41a809719230af41394c8f935e0392371c6e30e952d1631a8b44991b2a2c40b4c8b8c6a197a538c0cf080e29c2644c2bf1515321e1ee816313e1321630285ff07c60f6c4f74c838cfe261a640c7c918ff1d5c2074c6791a6319a63ec0a9105d31ee0b7849509d2103c1ce83e698f308741014c77826204f42714c75893a209a639c5dd0ce131c60da828e98df0f2c1e3850f0a7a236a636c7d5103e27b23ccc1b314a916fe2df838b0f3131ae3f988b513d931a63f788b113d9319e3f488ab13d931960b5830498c724444828681122931860ae80b901cd1d1e3a384a698bf0af415d881698bb02a44154c5b80de181262cc3c50792137a62bc31d081d315657187d898a70f141e585fc98a3143c2bb8530982f305c61189ec989f) (ReplayFast.packedGroup 6 0x355e2d987c094db29b443f8d631aae21f4230887508ae21ec017885503e602e40ae80e70db61df424a84e907ba359e4448d6595e222126b1c1f314da21fc0ae8d5710fa358643f86330cbe2dd62c1859516ea2212536cd5714d9357e317867d0cb9357615e831a9aaf00bc42a81f3017233ac36b8d57167a1c4437980e71ab704d421a4d598d1619826abc02f10aa07cc05c813301cd33ae017885503e602e4385875f167a0b1c09f8871111219fc675887519d2220c1a284389aab1dc42604d5385b6264a6a8c68b1685353e15e8a8a9a9b02f41a28d4b886e1da4389828497e30d2c5f84d4782de350624a84e2965b31ec25f8b2c9a7b0ffc22b86331962275c6878151084e12142694d37817a30da698c0b513d1345e04b80e89a23291428f4cd5813a1a6a666c3e113d933261ce89ec98031c8c6a141f38ff607cc43a859919e22c024c4c633175507ce3fd898903e529b643e8a53995a22224c4c98910fe2b0c444498994a6220c2c18a6d13ce34fc2878471111221ec33d8495110a06c44c485330cca0c846404a6d8c62335432f4a5394a6163c536887d068a294c2c7802f10aa33344428567111218bc664843704fa34f42a0865b19fe3002664c7610eca25444bf86c5199133362c78889196b18bc33d865a94a700bc42a83531102158c5298a6d10fa0d1465a887b092a3334688875304fa312265ac471182733c432f4a6d8c662bea529c5630b2a34ac44283dd14a621f41a2832306420c9c43d847114d9294e23283dd0ac60d4c29c834f126221ec6588d41097a19944ea87cd11121dfc69b84e505f621c20f9c7fb1a6207ca191c51f18260d8a0f9c8890c5e0d4c561887f15e222141918871190634dc0f9867f0aba163c43d8cb51102294c5a44af18c5e19ec4af4ac38c5e19f457843238646222401788550fb621cc43b8cb91a2e0b146a38305048e2b0c695866509321f026a3c02f10aa0b141ee87db10e621dc17c81711586157469587ac95870f7431787db10e621dc32d865f13ba3004232887b0e7221f424a877d09be19942d98d32864722243178353005e21543ed887310ee1f243e687390eae1e243bf8cb50cfa19ec43f888507ba2b0c68b82c51a92197c4ee8d4708ca21ec0b8887d092a137c20783231a6535262ae858f11022d242908d2110f5351e4ee89f110f5345e17f8301048605a468b49898b5616d42d6883913122202695c5950b1e34ac4424d318ff61c84391895112fe1ce44448cc986a618bc6008cb58cba351c65a4c018c5e19f433d887f110a0f745618665092a21ec23884031a612b0e2d585ad110206c42c78ac30a6e300432f8321110611946648362996b11dc238887f196a21ea6a3c58f19e2196a6a2c62908511eb630289d50f5a12644a98d42937318c44dc4d4385fe0c1465c82c502e227b26a0c49510f60ffc6984cd5910218c423b847110fe21ec49888850af6335432d4d3f8c6215d432f4d3d868a1f0c69dc96b0a8134e634385870cc134de317867f12f934d6317867f0cb91d8e3b184de9a6712fc4f64d118a2e333467ec54116bb1b243ac402f8c6a00bc4af8b5c993312f464c4b5d96ba2212673ca530825334e24e89d4996b12546664b5d805e33a44418c1b0b3221d44ed88810b5a15745ae887b16921e3435687850ebe0c9c31a8413012e09d40e68293016e033c43e8c37868a10da5aec02f1836166443a855d0c6a19745ae84690ff621fc1ee8889015a09d40e681ad051e20e41618c3705b221c261bc16f19692d7631a897c968b17fc2e9867295d7050c14849db8c6a27da4eac9d50cc924c6193856d06a616b428b840b092a2d7449846d58b0e196a301c441052117e64b58aeb052517d62e98c3688931664669402f805e2d12055c0970136324440d402f8daa339c2fc849510f634d422487fb0bea276c3ed887310ee00bc39187250e721b3467e80ab097e135c30189ed0c6a071468c888310ea00842a24603892a21ec31a81c51a32220c43a85670baa180a055c02f0e4e1dfc2fc849510f611243fd816f015533f601787270efe17e424a887b08921fec0b78d3513b61f6c4398877048e1f0425f80aa805f17e424e881b08921fec0b7802f060a090c67e45f988921fec0b78d35005e276c13c87db10e621dc66a88850bf21de43c1875f12a60c1412387c11a2202ec21a45f99a66199466a888508921fec0b785f5036a00bc4ed82790fb621dc27484e307c617e42f98d110e3e25ac29f81c5110534ce66a888508921fec0b7802f0f9e1f344a9877f060a091c6994d3588921fec24c8cd5110a16cc1ed86650f9a1dfc274888902de19fc4384d198b32255a688c3011a320c12055c4e31a2221d423680aa9a673354442802f13b611243fd82790fb621dc0b78301060a138c68cc23f1a4902ae249849d103602ac4d4495788da197a39ec30112ae039a2fac635111219fc438873d052500be01786d485eb058c4ca41f38b6a16b441c8799110100be22487fb0c6a0bcc2fa8d1905260a440e082f5058609c413a8097015a02a443d881b0582128c0b084110eba1d5c4a986eb0f920c0c08b8665047600bc2d5862d041e169c0f94d198e7a2c9c17ac4490ff6071444189db034a06b40d88839110216e4444867b0cfa34cc442887f05ea157c29087850f121d7c3d28d188e7b11243fd89db085e))) (q (q (ReplayFast.packedGroup 6 0x53c56480cf19d2160c3a1834d162e1a52625c8250731304e3188cf895ab050456a4c018c72312a5dec68305b20c4a5c7c0c514092dde31b85e905b619ca5bac1b503b92d1e06480f4968b03dc0a180f2966f132431c8446842f086c10b853e9577071431f828e9453061c5144a538bb6144c5ee4a4184ca076a2aac5db0a261552514c17700bd24c60958127077a01023d0cbb108922aea39fc18306351cf62b98b8e8e1b132434086708e131ef44a987090f6625fc4e186650b7a3002384c4991a8511262ef86370ce2054c33941f38b2e188a050ca2917c900e60148380805f1c24017885503e600e414b887108920af440d88891906166443a8d2b15e2221469a80a10ef619943e48789126221ec2348b3710fd1c26017885503e600e414b887108920af440d88891a6a1274251887f08d221ea050c02f10aa07cc01c829710e2112415e881b1112320c6958d35148a25fc498866510f612740504449805e21540f98039052e21c44448c830b3221d46958af1110a19fc43c8d4906260c6c16d8a8702ae264c670887f103612741ee81d994821992055c4570cbd0286234887e80732224317803910e219fc0508d3515e2196c67488850aba163c69585991106220443a81d910f602ac39e832719cd076601788550cfe07cc4f9846910fa21fc05e834507ba181462487a08143222401c88710cfe18bc050887d195a323a050c8890c5e21c433f865b0b1e22046748883005e21542cc88751a56157411d8449003a07cc6a681b503b2069429087850e16112403481f3005e21543ed887719d62cf410c82c8807318bc529887710e61f6c01788550e7e112403481f302de1c2411d801d01421c3416282c704921b0c3e787cd0d7a1bac3bf8af1110a090c41c81ad168e078c40d8599093a21d408b801f093600e2386c1f302de1354017885506022cf4390887d14da358443d47098e1a1c2c4bf871f04920c02050c449000e07cc0b7873f00d200bc42a87db10ee1c243e787cd12a61dfc65c8301058a1b0c35a80a109d20f746b240a18d9e11240038495093a0282384c1f308920364034802f10aa1f6c43988770506092616282c70d4e092424c874a84931abc38486651aae27b42de82488f5b2ef4142473f889207cc017885510ee2d1438f87210e4e1c2c4a8877f0e7e21fc0b787ad10f6125453684e9013a0364141806b081e0b14163835f0d691eb639f887f03e605bc5a287270efe1c8c36d8449005e2154439887708161eb422b846d10fa21d405e801f01c635940b783dd09d2127424c87450da31b4405047ad8e7e21fc3d6862f0cbd1eb601788550fb621cc43b855d0b2a34ac2cc88850f5a0f7443a473f968a1c943668721148a112439f887b08d213642ae85950b1e34ac2cc8885110221d4302835f0a3d2d1631781f313d2294e43f867d0e7e34f24f4c16f06091cfe656873f10f91126224887d14a62dd236ec58319e91366317867d0cb11126017885503e602f45ba844910e213645b4815702c2206c36e80e5012e2d1443d8469096227a421686290642222433e86590a0e14342c185950b3212f41ea8883110a2ddc43a4b4596ea1cfc44446dd96ea112443884d90dba1b6c366872305fe0b0c4448b450e7e21ea5a2c67d0c5e11a432c855d0b2a34ac5a2888496eb112443884d903e600bc42a887f02de0c1439186db17ae1124438887f03e605bc67884d9005e21544398877085e32a443d845716ea21dc439802f10aa07cc26c844910e221fc2178ca910f6115c6094ca982de0c14393877f0e461b6c24a8d4118c213a44f183a117f71a843b984c288932224317867f17f635742c1858f1a5616641a78881195221f42248d3d966a21ea5fdc8890cfe18bc26c887f191e21f432d855d0b06165469585991106221443a834507ba0d9c5fd8604991f21fc69e887b0cb62eac64788749abb07cc01788550d16356422e846908e621f443d8875017a02ac67480e511061b5c6a8c75f1a6d2f5e5eb80e69a93098c128862f0cfe2a1c18a8ad70ce924c62c788810e7b15746958599169221d239bc8390b72220226cc73710fa18cc26c8bab0e7a025c529887f126225ec440493190ea24c46b34c8f8b2a163c442893111011cf60f984d90e6e21f439e8871191e1b64074816f14a621fa647c633175621d45228a6d10fe117432f8d2b1a911cf60f984d90e6e21f46a8887f0e7a03a436c8a6d92a22d5239ec1f302c6353c40d473789b208ec0f9802f10aa02f439b88710156323c055841116aa128c43f881b0d16062c6ae40ab815607ca39bcd6703e600bc42a80bd048620e439b81ad168e206c0b0873c8e7f18bc33e865b0b1e34ac22488808e6f090c41c81f3005e215405e823b05f2039c44486d70e161d7c0d6873710ea34dc536888310fe19f46744737805e21540f980bd0b32076c0da828489b321ec26c887f08d2357c44444d989aa35a44388d3d09b21664641888889b307cc43e802f10aa02f443a88890cfe2bc46418ce9110a34ac44183dd068a151439a873f0e6e1d7c358897f0872039c26c86649ad701540164d3d8c66115c4f98d190cbe19fc2c1834f1a7935a626a81f302de29b443e8d6188ae3582536c1f302de29b401788550fb621cc43b80bd01ce1b6436d897f0e460c04162888915e222141238d570cca12644f64d63848e) (ReplayFast.packedGroup 6 0x1c7c3af802f194a0b8c42282910b6a02dc3328435097a135c5f18b178ba618021b9c5990cb6346446682f30be207141b9828f162e31ee171802e983f33e468c88ea965b022c14849878116323c54849839306261c317829700ce2cb460f85ad1a560a5c41b884b036231ea6c9cca51919307e0338297130e18bc2cc865b13062cb424a867d0cca1f243ab8b55012e00bc6528273056e307a596c4950b6a324c33287c90eae1e245aa8097005e09d40d281b1165a35be15b8272965b2064177882f1ade20b24c1c9870b3218bc32d867d052e019c0318983165a16d4649882b19d70adc0174c9381363176251875b08212cb66958848930732dc239886504e209cc0d281b1035a31744828849021a058404585b105de2a4448382c3130635ba4c3c29705e6019c2f88599183235ea1bdc0a91059019e2cc80670cb6306c317837b05e614ec2cc8067130d0dee03382cf8b32196c317866119d2306c450891f11d235a4132831306f60b4416781c71711019e0338d8c85c31f243c4852480cf0b84031806710221fbc46f891f052e18bc33e886b1a322424479816f092a31ec0d281b1035a2444596884e98f709d45d5c02f05c6022c548406785e60b84031835316a62bc440a853b11ce22d4486863502de346447b8495175609d41388097005e29b45aa82b70ef61d7441a84e90dd6045c1d1806718292eae24a816f0fe6239c0d281b1035a24544298b2d8b7219943e787c90f9a254c38387570efe0c0c103820116aa300c2078d4109d20874033809d065612fc68242e1931231ea031c2e119d6018c64986351756364c5968c7b91fe2bc44814b2d83622cb44888af112292cb62cc8c8b08e606b431a8d1906a636746c682fb165a2bc447987ef11be213c24a85b9047a09043328da10f921f3425f87570efe1abc3a68c7a965b214c47387f311ee16e411e8241092a19943e487cd0eae1dfc5968d409b43138c3bc877b0ebe254421a80db0821367e1db83409b3b2424578890c9b37224c12188449b2708ec0318c930be20dcc2cc8c8b08e618d417081ad036234640d28d930cfe245433f823b0be20dcc2cc8c8b08e618d468c8d9511ee365c24a84a3105631746484d978abe16b46cb8d909b2b19fc48d4d939b2636546ccc89b048621326cac5ad0abe35d43c687890d5a1f246ca8893112e12545aa8d97812e349a6cac5ad0486199442484951089364e44c8243109536466ba878d0d5a10425d2c1e100522e921b9c5990c6a197c0e281e106e6363e22185569b1b3604450867b1139362666c8434992733ac17081ad19260bcc6ab8af10a75324e64982e1035a06c4031859919d606946c4846d112619fc47b4d898cbe18a4317863111ee1b84249853b122a214c48d8d810b721e2c6ba4c9385c2018c67585991b12197c3178d8d0a7624340d681b1192536366ac853a9b130b840318ceb08e6194c0d68d851b12219414b8d8b9ad2225a6c4c1ad036235a424a802f056e14ec5788d57113220ec40e85b90eb6300a6abc2971aad14ee29d88a09b0f19fc4864d8584e600bc046808f05520aac31685a71b0708c40f84c938cfe1a2464984950cca2e54429406380c61ace5b7802e8a770a5c43742878d661de2031c59900c6306432d40638b3233ac17082971b061664330846108e611b40d281b1035a33a4641890d190623dc41a8495052e026c0b18c030ea61d743ac870b0ebe1ac4375895511ce1fcc481891b122a214c05e892f0b720384290811700c614ec1434d838cb618bc4504ceb902a33ac57888109aef178c3394ceb85c22054317859919d61ff433f865a9aeb16b46b7c55f0a4133ae12181ad0fed0dee189831b089e051402f8235047207841bd86229997332c27142e18b320b846758987930e2052675c2e119d620446b787fd048634f26b7c67f102933ae17085990476078c0ed8ceb0cf62052675c5990cc20dec4af862f0c62359a170cd751ade166411d81db19d6196c6c08d770cf623a4450829710de070413a805f01162a44170802e9aef2274470891f052e35dc4354d818cfe1a2448f4d7f98ba09d26bdc65f1af6196a6b9c2d51ae535d66b7859919da35d46b685f10cbe35ee23986949aeb35bc2cc823b03b633ac33e867f1a3235d46bd8893112e125413a80971afb10443ab87c9005e199465285b510750a1e05e828717b6086409f82c89af70a5c1218d771a5620da6bcc2bf04dd35de0e08b9d00be03345484d7587a60f44448829710be2f8c0174d739abe017a6b8c3d307a219c26b7c62f18320a5c4508d6d84e235a6157802e9acf189431182370b3a17ba6b2c197063135862af853e9abf03341484d5d815a21826abc837048621aa69ec7f71a5732940174cf98c6a18cc4318297101133d601581e299d71664673c02903c532a631d892094eb02c4237842c8bdb131433a407f83b601fc0ef4443851e08e414980930c5a144c14786690bd90c2e0e284430ab50bbe0e2828f0526053c2c1865f19d229d404580cf04ea09cc18581ad191e2c5c0f08ce70ab632a41774ce786e60d32654c583038a0a4c53a8ce9018a033c185828f011609d40d68273191e2c5c0f081b1034a053c16f805f00520d343a18687106a2054486891510a623240b1849d0b72349c33287c90f9a1e243bf852506ba13a2647c2e305812c5e0e2828f0526)) (q (ReplayFast.packedGroup 6 0x33a42f8829f001e136c55c84d917be301c63d8c8e89b718bc32d80ad164e09d206dc5ad11a218bc0f3865b0aba33a414f800f190e036c45d8cbd192633ac41040db801e0a7c0f38ce90c5e196c2ae88d10b5a321c4fb80db11d623c41a284db036a024e1498093155532f6317865b04e2337413940db8b5a036c64986b31051036e2d6862f0cb6157467480db192620bc6758c7d98fa09ca643c4d9197a2e6406d889b052e21a2468c62f03ce197432d855d19d20a7c0078cc10b5a34ac2348b431ad234f464388dd119a036c4684d3d9172321a06dcb49194e0d143c280db189134ae6608d2b1172332a695cd2b11aa332e01782af05a6332a695cd690b5a31ec6958a8b104934ae6a4831305a600ba689c31b06260b6c5144d0985a635c4665cd490625330631789f71182236449d884b0b6a35a46a4831b06260b6c4c98a29120a31ec4164cbd912a0a5c4314bdf90ca0a5c44b4b9990c20a5c44940df81be10e2575c6f30f1926d628a89b4957f0d1405e8d130a79074616c862f0d9e2e7c1e8865b15d62afc51481d106312bae317865d0d9e0b645cf83d109e6132c5cc8bde957f0b645758b9f07a22afa575c05500b209446b24abf85b218bc32d8b9f157e074613181d100be05441464abf8c5e0b6418c8aeb173e33a432e8abf0bd60e5c26884411521321e6a483131aa60c6a4f7c09704e51e463c885fc853f079c317895f102227dc40685ad19d2203c32e865b0aba003c400829f10160f8440389f310120d1401789ef0cea19cc25e85d30862330429e49ef8c5e079c4fb880d05a6321c3fe43e1892a0f663c58b48853f16b43ff87d3100611a45a1880710120c9c5a483450f0a0c8c3af896b07b20f8421b84310a7a04f44f741e7801e19fc33d867d053e20043fe88111016321c40681b103ce2e0c3fa41e787ba12740b484e90ef625fc0f34c87801e20041ee856d0b5a0bec40381d90fea02d46758272982332943fb49f18806261a0ecc49d02d2076217dc3dd092a275433282fb0f9a1dfc4f849878852109c19084930f16147a185ccbd08510a7e14f830b1822261a63dc3dd1619307e05688ec930f34ac13a82710cfe2e0c4c34c118c5e2c9e0e68c7b051d2bd60178ca5109d0c2e14f85830b1e19f433d867f0616363414b886a8617003c26c8ab906160a5c4328c0710cd0c2e00784d9112e22641ee85ad164e09c214fc67d0cf619fc317800f06160a7c26c8af51822225c13a8097015a224c536877b190e2e0c40e4c11852e21941ee8275012e35740b789f114da1dea603c5ad07ba0a5c5868819170702a413a4af5801e13640d281b1035a2bd414b8d5710ca219c1ee85ad0ada181460387a295eb197c44b889907ba16b457a8b27991e2c360b1849d03b12bd62b682731516271c04b881d08fa30444494ab9835a06c40d2800f09b22bd444b889b1572226257ac2971aae2194433886907ba16b42b68a191ae92ae60d28d750f121f242d68665093a00bc5b7881c89b3223414b885a853f18bc32f84d903622ae414980cf01260d3414f8aaa957319f431781c51a122ae423e80cf080e2a4433584509573100c0e281b1155718bc316802f0a2a0b8c2d38a91130702443d344d98c5e197c26c82748e2b076c03f826a8d9f0704174828e89b319f431780ad011e022c054847d15220bbc3358d0908a10c2e317865f0cfa19ec0078d8d12120a5c435830b122206c413a8097015a11f44798a6d0ef6351c25e80cf080e02a422882ef1a110c2e33d862f0cbe0c2c4798457069a0a7c26c44db805e0b8c54880b70879136633d88c5122e158c28b862f015a100c13a862d035a145442783910b720cfc5558d26861719ec462867d12123634317840b08fa136448b81c517060c2a26cc4950cf618bc29c84d90efa351c25e821f005d13662b183270eae1e2457a8523012e2c2221ec5410f2e1bcc21b429f8cf618bc0e28d8e843f0b8c5f1828f0522070421e85eb0b4618b204fc47309b1019e1db862480c705a424b8cca801f0dcc40a898906e6202403380630b320d4c3178c831a32196c3fe88070cfa202c24a829f0ff2003c04f87570f92079e33285b51a79027e5868b54801f12543ff87d3100606940d881ad101a1fdc2d686650f861f3c3e487cb0f9a1d7c4a987070eae1e24366877f040e08045aa840f1aea003c195809f0e620d2421b843104f602fc181816909b605c4300821f1a09027e367869b013e079c0b48995006234ca14fc64504f20a7c38a86b3092a1ffc40187f505de05a4407898304ea025c5aa873b0eae1df424d4983834a06c46cb880c86e7019c2cc8373130618d46458d1908e62ae431a8b271125260e1b980670b32260c55c8893114218bc32d867d164f225c5938c1f0136323e675881c983f12546be4b27964e09c255cc5991906135c47b890d092a35a455c8d6d164f06b46c24ab98c6209c41398a071236069404b8d911229260e68c862f0a7635a44e344d78b3211cc6ac437380ce262403182971306307c60c8d19196e218423988ed02de32dc2398d1906e623c447687e51196229c26b82c305220a3c05b81b5191e23bc2d6855f164e06946ba87850f12022c3af896b0f4a349c6b08ab909320894699843499f32e3433c4c8f83622c9a26bc5990cb632dc23982f30be21a5468c88ed06061c94366872112fe) (q (ReplayFast.packedGroup 6 0xf825f8c3c91a492f7e1e48d32977718dc5f84b738ace329a5aec8e718d52d2646f8c68962b208c636407382ce01ca588c63717752c2e2b18b488d9f18ec3674b0581aa2f7a386c6390e192be62878b108ab718c42ad47b789521eda549c0531525294e31a8ca89333190458549478c8226624a2c57d14a5221e28989448cab210c1cc452d90f20e6226bc8e507311056017888686e72c143178af91142195429688f70c66240c20a80d50c62246c60c84d706e623244a389af96962c5226bc62f15f2228432a852d11ee18cc4818415183218c448d8b4b1a9e281c41a8915128e232426b890d198626bc6014b058c5e2be445084150a5a23dc04b809b04e60af441a4af99832105414b862f0a5a23dc3198903017a2be441a86538136194a57cca8b056e222232ac41501aa18d43178af911422f7c32a4af98c5e06945f946558c5e14b447b8c190c66240c20a81a504ea025c05e8653106a2d6c44446538946333a328cb731191105631788150a5a23dc31989030c62246c32984150ca219540d289f90b32245457c88c88cab105432886530c5e18cc481852d11ee18c448d8275012e19523adc345064e15045ae84128cab15744fc85990b2a24544648ca7123d1056329862f102a14b438e865519e209d404b80af106a2c14317852d11ee189c2998531064216ac251875b082933c632a862f102a194c296871d03622c160158a3c8cab18bc40a86530c66240c29688f70c62246c4648655034a354c57cc3450ac60c9c29187850f1a1d7c37886ad086e0d9420980b7003a025c07946558c5e18cc481852d11ee2324318891b068a09d404b8d59122a158c19384130ea61d644b586c5136a0d940da801d03bd194e31788150a5a23dc31989030c62246c32a865308f211dc464890d068a2c1413a8097015e03b441a8d59122a2be43a9896b19e135663138a5e99e3232451181df122a06d44da4b058c5e18c448d86331206205423c88c9068a11dc486852d11ee06940d889150ac60c9c29187850f1a1d7c37886ad16092fce56e888887bf1654330416d87be05b41b38bf301cd2dbe313858d14b114b62968b6f19e1330e05e8cc29aaf096c30f4a7d87ba159c1b1452d938e18bc53e8853015a09d46ab862f106a14b448680ad04ea069424e8d530c5e18cc4818631123630643148d59064210a42368471119220541a28ccb0f0a1d7c4974d598f1614926abc5b91aa706c448a4d3d91422d2e157888894fb18bc15a88888a5b14b43178631123624542348629015a09d418581ad16a6214c48f85b10abe27c2296c62f08d2163c6ac88a10c62246c47486290cc21a1c69e891f10a6354c5a58243102a029c214842706720cec24984a9119219941cc85670f9e1f2c38386cd0bfe174c13a8627034a14b453e82009aa7163c2348d590c6a03545ef81b101aa163c313862f0c66240c318891b183229644648d4d036a136a69ec62f194a222269ac6a70eee13025a5c6270b5616d45a585309a5723d41ff89009997158c2904cc183e20aaa65ec109072e1dd46c182aa97ff0d146244ba580de01b43004559838a18fc2ac4a3184c6339a166c2cd051d094631f8a3104c6094465e4a31838a16145188627038a16145d24ac58b222b122acc5790ab1253e287855317fe0e442ce894e997b0b54068805e85bf070416f828e991f0c4c18a825114512f7e049853a9447163c4fc89f7036225ec31385330a6210845114af581362be2301c1a51ae9036e04980db15ea180c29d40ab8c6602aa4dac5630a8118460e285570c22076a301cbdf0c061a1c2ca800f191611f434380ad04ea09cc0d88ceb1369321e2b18d26980f100c21549b58c6a0bbc20189b5190e10ac603833e990f301c25c49b5872e26d2603c39112e12f7e31a8595012602ac47b863515ea180c34380db0126003c450890d080e033c14981c5069e266425e8ab31a8e02543bd809714d9136e03f84da9757101c3164b3987be05c42744b278ac62ce257ac09310292ae619283290d49251e2b183271a6e2bac29148d19122201414b885e8c07036c67980930a7620522fcc3270a45136e01681de853f0a4c0a7828e843f16ac30e41e78ac60c8a06dc5950126003c34482650cc233a467980db03ce187431183b307f201544a341e7843e18940f385ef0722251c1fc421f8b3a17bc0f3c055005a2ab20e8c61d0c460ecc04283f881b7099406d81e1005a01544a183f70bde167431240db84ca359c2808319046a071a049c093053e18bc0f389f7001e074410f80db15e2227448488c5052e196c435855d15ea16e41f088f3015a32f4693849d19d620c210fc09303ce2bc44708cca83a3024c14f862f03ce27dc007821f15e2196c69a8ce91686074446289110aba11a448b88ff10d624ec4798d37109e0c9c3b084d98b72344210fc62f03ce27dc14f809301b6003c578865b0cba33a45a1889d118a1574234891711fe0a5c479834510d60c9c10f8275012e104c3a9808b0bf1087e2ae81a5039a148c1498785016e312206dcaf11221024e14f862f03ce27dc32d8ce911a2036c44c829710ce2eac13a81cd0125036e468862f03ce197432d855d19d217c414f800f01b6117422b84d9005e087c171860289b316b426c8b9907c22f7a06dc0db09b6271a555c2e30ce5136e468862f03ce197406d84690b5a) (ReplayFast.packedGroup 6 0xdcc6e84057879e0f4c1798dbf10be016c47288e906e6238433e8db30726235404b805711ba156c02e81b50e3e1c84385895105022d5446880b31199015e02d88e506e623a46d9887911c2085c3e388430486015c46c85ad0abe09ac17f8db51b960adc412426b80b623946df82f311c223a433e88d506e60e4c10b805711b216b41e6838d11a202cc1a088cd16fa0bea02ec2170f8e210c121805b11ca36fc17986310726312c05288d080b736fc42f805711b2085c2d688a50fc60f0c2b582991bba1ef43d987b912a629144bf86cd0a3e377c33283a5058a0b1c3e089ed18b60c1202bc05b0c4e085c17985f1114a1f8c1e1805d00ae0e541c68dbf10be06c41e888e505321f1c42185cd04d616d412185311b7215742bc85910f621ef43d987b911ba22e44b5895312fe1b3417f83050cca18144968133073e33321e8c37300b70bcc10b85f100ba016c02b83d107a626042c78dbf072606c432f8715194a0bb46b881df01da00b433c8d7a9ae336c46de47159b62163c10b85f100ba071c38a498190f226046df885e930323944c082171a3e1ef44a982991896090c652884298970bfc6d988e89303085c1e783d30aba15945c888dc872721e410b8393072a0e344748d711b6625ec46c85ad1bbe2394652867d108609cc46a8243056e312c24e8169130219926efc2170b5a36fc42f88a50fc60f0c14c856b1bba1ec43de87b30e16254c522897f05060bfc180851f0cca04c4123823f074a27b26eec56b1a3d0bee17d88b89bb70d142184db9842e19242ae85711b7222e26ecc5b30cc9375e0ce82849bab16cc6e9c4a50cc937461ca8393071a14b41e883d305a619e26e7c1830621277e05989de9b971c844bf8665093a235433e88e893bf277413a840313bd36d610b85ad07260e541c688e91b6619f417f88d50e4225fc332849d092a312c59888cc96c302bc5b04db18aea36d2470c8e906e635c2308c75f016e10e210bcdb1042d0c36059897a842f239430888e1079a0f4c10b861f061a20146e7829d1b95373e186880507a60f3430888e1042e187c4728dcf11aa372c11d816f14cd373e1e983cd0c22238410b8dcf0c350c361e983cd0c22238410b861b061a373e34088e89aaf0314079470983aa09d2186c3d3079a184447082170c36187c472830d10be355c3848dcb84ca2242384c84311aa08ec45287e307860a64384864a9aaf238410b8611079a0f4c6ab4db387a20f4c6d9430d87a20f4c491830d0d2618ec5f1830d04b60b040578275039225826d1ca6505fd2bbe3208aee96d706b45b54a21835a288210bc8e51b46157410b88d51b7e217c14c8d1f0f7a254c6e54dcd83662daa6e5c8e90c2223841e683d107a61a04310867704762f4616182fe842f239410b8da28a5710ac213852b06ee0cfa10bc8e10aba162c2bf859711b2237445c8bd10f621ef43d987bb12d6254c4bf877f1b7e217c14c88a50fc60f0c65c8dcb0932350c3a5873b042e1dc43cd86a70bae05c4038853d09ce0d142614dcb997222943f183c30cca2ce42db89ed042e350a6e4c4951b8f0c9c5bd4da38c2223841e683d3112209946d186209b8b06b41374dc3834a09ba648c0b5192137060578c9092db0d144b68b0a9b7f0e4c1ca83d1071a0f4c2968be311d136f602e81c68c231f1c3084da18a72071a3e3cca510f1185e12082488c2323846d08db10f8e368c0da88910c26185c47288430b5622943f183c307260e541e8838d07a6173c30887b10f7a1ecc385895312fe199447486810a5a23545f1849910be0a641408cb91a860b146ddc24113d918460d8889111ca36e445c81b1079e191c3258569053218426dcccf5100a36b614e864a9b471a0c474461191ba184442f47c791c20e541c687c71122368c2e747c791c236846d888e51b7223642c587c7039236b414e89a5100936b62c587c7047636b26dcc395071a145c2e740a18ac202826dbc29d165136c66d888e09b6b0f3c1e98631172136c657888e89b4323841ca838d0b9e06c41ca838d0b9e36842c58db11ae223a26d9c2c30cf136c630b81da9b5f05bc4adc95b0c9536962c581b1148136866d281b11b4136ae39d823d04821b0a6d2c58b1b461f1c448823b1b4a23946d58dad8c960f441e987bd12a60bfc161867711d136ae14e8805036227fc13a80b31ab136962c58627036236942994da98ac22c826d3c63315e536962c381db03be185c511837913f1368e2c582650f8d368630b861303b52f465e888b8977f0f441e98bbe943315b41ee8a1892af02ac4ab834c9b3b11cc22e834c9b2f12544f14d91834a1482293c5ad0a4d363e3f9867d0fd13616450867d112d360e490890b0d0224726bec9150cf624426b7c12b025a01dc02049eb872227aa6b4c2d3054d0ece31183b30c39359e2b086469acb1a246a94baf8ae62eba6b0c495082d0146028879e9abb0c6c18a8269150d354e132831a9a6717042984105820a0aa23a0c4070e8134962db8d0f89321992678c0af1add333e2c989568ddb1bb40b94ca9897a2f8a653c2c30ce919662ca8658990b0ffc687830a8cb318cc32c4c6d8de20d8a635c105092131a61b98658929f009407745d18c62253a0b6c02102d90b3e6c682ce85df18fc17745cb8b960e442e847c1848e1f02616cc2d19092ae618e8ab8888718fc2214c198ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x171c3124e4f880e033c2254bd38c822f4a724c2b704dd391e04882aa9c6b040415549e193c20c02702c2210a7d30ae20b84e901d201ac615835f07ce008c35c875087df0fbc30f46518e5e0cba0e9c1d312420dcc71a865096fb32e4723465183a6248447b890d092a228472487c90f9a1d5c3bf8b55081e025c1908e05106a05a4274827507aa06c45be86509c9b0afc4914d79815e35e2724c4950cca222465288530b72269c48a4e479b56350a0e9c90d03a61274702883483a7228472380b303a621bc72489150532192c3d9897f0cca16e444488531c970ad44914e4985322434325829911ce22d43f987bd0f66254c4bf86651112373442985bd1a8608f46ddc299197236ec6a14e479142074c437890d11ee248c14c88890c961ecc4bf87bd12a6125447388b50fe60adc15a87550cca20d442983a7185e185c6a14e4587360f9a721c6f106cd39061208a9a9c7f128c4154e3592fa38d44ee4e3d84ea06c41854e3b90660a644ad43fd805616645ac8385066a0ff271cc33f19f538de3198cb69c6b165434a43fd87fa01540e387c697d315b42d883dd17d138ce4108989105138c603884e89c5f1ecc716c56f0c8d2ee611d8bb8943316c41218a1917ed38ae3198407018e197c36e844c9c53029420380c701e600ac3d74e278b022c02712c0a3018e378a037c06f0dd9388e0d2852299ff01b467f4e2190960c9c41f4a57864e295a6f1c4071bc5387e1218a669c3b355c70dc02b1c3302cc70ac27503620a020e9ce15004a074c70c8629014a031404a80f104e6050408c81989c33385401281d3014a031442f80f09c2f1b143dc4e1583a6355a709c1b10b16297a6abc0a51aad38466fd86469c13165c7044e0f937a191a706c02b0b220e1406280f5010a217a705c3dd117538261fa83849c0704ec21a4de58c82032c07980f100fa217a67fc07109cd33461ea84e8956725ac66841d39bce2434450891b1566240c70180a508e223dc23c88c904ea06940d889150ac6335c0e984971069074e062863508f223241a2847111ee06046f2801d052606d40e081cb03a6017c07e80950c56297c48a8563064e2c9c67f83649bcb18d46f24e03814a03144908de712362284559890d1c0611bc47b802b06a6239c45a80ef02ae381441a84971c1218a413a81a5035a06c44298915012a158407c81410c8e06643de87b30f7601843758a450efe04545f284e9074616c460a4e09921a379c48d88a115662484701846f11ee00ac7028835092e0d4442f8083010a38241c081e3064206c45bd8d67122938262ae85970b22191c48f89151c0f1ecc2d68d2c9c0b33c44444e039242240c47388b5119211ec2b48345016609d40d281ad0362214c48a86470f621ecc4b58a45164e14f42918be504460c942d8873b1b0b1e6c2eb4ab392362434232845908c6248447b834f119215a432387bb0efe2acc41a8d85139137966f280ee9c030c0417f806d047a1bb26ffc69b0dee06ea6fec5610f8937ee3bf87ba9bf3269c41649e593ca230c2b7890e93cb15a42b089e49b0b12f44a34ab3815e2aca0c0c025030203ba0bac1751b0937de21a8df59736192a5cecb9d0519335e1938cd70a4537ce1a28820976f04045db805e9be31ec43234def93862e125fec3c717f937b600b801b086e1f9a6f5c56f0a4137a619387549bcf071431f89608ba315d42e84c6b880231aa6f2c18110bd2ace20380cf012a2acc4a34de382020252538c46314e137860e2828c9bbf0fd45d84a77819229da6e8c3b309ad372e26686789b7f06340bd805e80f301e40944dbd90a217242e184d69b7317142e084d69b6b13343384db3818e03ca5ddc57908c6031c5dd4db1804a017a6c3c2c5047e0bfa6c2c18100bd35ee33d867d1211000e001879e926723444994d738c36021c30e4d71895e135a6aec8b910f135263d4833a9a27032402f4d0b804e017a666cb8900bd31060e28c40970712a45c14c8f8afe177c2ab4c5b8b8a135a625cc31122215bc4624c318ae215ac4604bbf8bba19e25cec1c100bd2e0e257839895ab1014248433b86760e62564c5df0e192a662be8b78950f178c02f4a858b32232253fc9051616241a526c68b1b09292e48a867d120928a61908a288d171a2c6c34a47848627a2514c4930859268e0b78d0b0601264e3bb84c28e2b24bc261425187fe1c5202bc05704a1260602b8a46926f015c68948e980ae3572472c05715a9238602b8c8e91bb015c6b948d980ae35223d0c0570f41235602b8a2891a3015c564439980ae0e62126c05704990b5602b82d4919b015c52648b980ae2e72452c0571531224602b8a8690f3015c542424f80ae093a42fc0571495095602b82549087015c4d1482580ae264a402c05714fd0b4602b82d08e93015c3a4474380ae1d0a02fc05700bd1f8e02b89368f8f020404381e08e2b115449446598b2619821e9c6870cb10f4648c8595122d0f3e2c1863113b90f361a28a7c878705c41238304872b0f8c618439385362cf202dc0910551015e02d88cd00ae224443c838d855e271a02dc8e900ae22446e88057112221e402d8805042f0abc491405b80b6239447482170c6e23742b286470f66254402b889110f22efc34288d505a6300c41282b319550bee1ab853c8503100c185426b83622e0a02ec1af04e1016e02b889111d2) (ReplayFast.packedGroup 6 0x324c3a9875d0b6a16f43af86eb022603e409b82ad139e2a4405b8ef30869273e4908d830c760d865c68672866307d416183310b6a324a198c3310c762a3c14783610eee024415647778b4a08ba1b0c36117990f964e783ad856e20d4049883285f70a7414b8ea510d907f602382251cf1012e02382250c0217fc1ae83e4808b0114251809b075a0114002821900961ddc329813b1db9012e0028219008a128c02582fb0276194a025c4a301361f3c375811703fa324a022c0050586012c77483050e3e1c843af87051dde3b7c2da8d970e363bd402282b7106a20ac40c88330c762a4433e80b70cea12f421a404585860aa4153809103ca3bb410182010e9600340224ef5858e2f6c05e8ef3898210dc3b8831f0e753b5e45988ab1dae22d238dc2c31de2273a022c6bf0e36011401b4bcd9216240431c8bcc9de30adc75f883510563b544194eef893e16f44f14045808e01141654eed91662a4442c4a6b9b062a5c48043d386621bec1538b8d07a629aa775c6fb139d3ba600282431dbf012c37d82c305520234768c6fb04e529ae655883285f70bec3efc5bd0cc91bee15b883510622bc441946df8cf218e40d1c1a311fd0f4e1b983619af619ca198c903121a247c1e9892085f709041218b5d169206fc6d581f795e21fc20dfcaf11165068e578890080973b7c5338005048609043bb86a90dbe19942de85b903f607dc32587df0f621ef45bd804b027625ac358831d01ce038c1c58745000e068c37d879f0e5e0cc40df85d706c20bea36fc2c3093e1f7c09d813f1bee1b7c24f8495012e02747738ec90cc6192c5358ed09d9322ac45a88a91d9222c2768c6990d7600dc7684ee7856e3afc41a88311d9220aa768c2a703ca370c10247df85962b6c3ef87168eef0b0c163864b0f621ef43d9875f0d6225444bf80150eee2dec62b8665074e36aa3bbc2410d4e1ddc1218495093e319c2608b5d1b562d245ed8ec91151001606a8d931da20014772cca51dc7214c0498850800b364c7708721000a08641824ee18946026c6714005800a364a5dac373196d0016251809b000a0eb6182801799c61c82002c653002e128c04d83ad0f9e1f2435886eb0eae03a408b841700d200141d48bb4875b194c00b84a301361994208875d0d621bac074811700d200141d68bb49da30a747688edf8432299a768c29d0ca604ec2518ed105963b7438c83051d9a1c8276ec4a301360b2c38c8ecd0db2005407480690d8d3b4614e809b058e3b4276dca6d0ef6350276cc9ed093e16dc3324ed791523b5633e8a969da7376460b4d939d66364a768ca9b0c961ef43d986b112a225fc00a80e9184601a449e8ecf9bb21f020d1c1a30d49363e3f887f30fd2363c54b87e69d9b25fc4a886650eaa315c1d386a09d97214c424884f108e3b263408a969bb3127c6ec4b8b856e2e2a763c02901111f7e3ef873a9d8b17041cc4337866e3aaa761c597005629e2760cabb11053afe43e82b7105133be67787b09d7b10043704ebb88ce3282553cebd08ce16245538ebb0b8235c275ec4670c5614446b889289d77100c4944ca18b2206c40568ca09d730ad44e34eb7866a0e6275ac62b0dc129ee1f88e0914f52dbe65b81b116dd3ace15b82b5102d3ac64e388f49d5f02d45c54ead90c233cc4794eab8b8a14da5adc1b116b53aa62de874a933706b44e8452f856e266a1f4c6af0e9a0fa21fdc5c50a5d020604083fa9d4f1c2c59e4ea585e62c122c3c58718353a8e0568e3c9d430adc5984e9f815a385274ecd311061321622b8633190934ce2888d329ae312a46b84e9780560c2a69ccd391d2e2d4c74dc62906153a662388e1c9d2f1a1c59a4e958ad21584460401b803600642a04d07814a03c23a1c63f1a0d1bb63a1869519d101b618082ff00da1bb2009c0990025335e2b18cd69d2718ec6ae4b578b0a2d5a009c329002501be1e2806e8887397c2214e6988f239a25dbc2b9176d25b62b1896c8e87397c3a14c418c7631025abc46316ad23a634188e89c5711947154bfd80362ff2704c0291c113a4631d862c87a711741e9494f831a253a727c6411c9d372e31c8dca9b6b18e46da4a8f8c762a3a4abc2bb1b891c7638e89569d1f0ee419f4e8d82ca0c12125c24b00bd3a2e3eb883d189e1f040b58a669d1333c4652881695cb19045724e878d0e2d4c51144db8b1e06c426d4e858c66117432f4e838b3e1452711c3270c6a3a045a680970f0a388c13a4e8195ee2d343a94e7f8d0e257a5a6c3450ebe2dfc5a64443888632fa73ec4731a51394e0ad8e528ddb04d43764d3988ee34e2623c15b188d39ee18e851e9cf30f943004c0f82d600845b44013806606a400f8013181d39de2cb88d119ce07040ed4e75819a03f404a4ce78b2e2344673805e9ce70adc6554e71994a1052737c22b0c4539b64348299123139ae42d8299118d39a62cc8cb700561c7451e4d598362163c6ac4ce5848633925a6c96b169a26d2595cb2b0f79399e2d58be489431284732c32b081d398e0b28241060528562cb8a149cc300ac6ab4d9d893e1cea2adc31f0a79110e0e28c131b3a110c2ad47438b06304c6ce87429cbf1a1c2bd8c1a8eb7158c3ad4d599ab2272a72ec5ad1615396e2da88309cb30b0c0628a909caf1fec15a87f6982330443fd4e55981a0c02729c16b0d85017615a805c9ca3)) (q (ReplayFast.packedGroup 6 0x25fc18082ff02ae056c76788850d021c342968a970472052c4a68bc88a5b18e426486711036177438c89b315aa14b223fc00108fd1c9e1218da28e3719c42ee83990e3312cc61c447f82de1254180871f0e421c9c3858ecd0efe0a0c3b98d470172130a0fec7e312f212ac0fe847e8e070bfc37dc09d1b551ba6536890a8dab222465288528227058404d81128d7f01a435a46bb8b322fd235cc1f517191a66245862c8b4b02f46fb42338b4a08cc2f5465382d6091c5334037806e2a42260c497022511fe2ee8398886718ec06a8093052202dc048865305523acc12185b513c5104e2ef867887cb0f2410e43d395ee33646ed409f8b32027a06bc8cf01ad0ea605e8c0884272d4c72f86870daa232448d8c1b168624542ae8212849f093c31041fd8fc612cc4bc40378cfa07f460d4001800200dc44443319912214a17bc0691a2d08761e3803d8862233a01bc2f704f2087400087db10ee00f443f816f053a0ea410c8331027e00dc6a043a982de0a745334331892a05bc14e8adb05961c6476687210ef638c44f4403d85ee0b0c10e800107520cc410c84d510e621dc31d829d007a22145e9887d0c961ecc4bf8dd90e761dc42608c331bed00f614e868106b62a5c33a86730bda014c1fb887d097a177c2ee8db7000a220c2968a6710360d1401e8157001a21d21d4c2f7043a0a7400082c3027604fc6fb8bd310f90cc600088770fb60bdc31d82c304f2087456d806106b6221443988770fb60cc45e18ec086b71a0433a867309962a1a17bc2f7043a0a7400087db10ee21cc42a887f058a0b1c325816f092a1eec3bf84e90f7a254c14e89e916f601c46644359853a36ac63289ec85ef087417b829d0c961ec43af8ded00020b0c43b887310aa21f416282c7017a194c1ac833111090d6640d8bdb097a1a0433a86770c6e178c2ee8883136634dc43a8c3502f206245e442f7843a0b0c54b868105ed0cc614e87bd0f66254c4bf8dd905f327b43e08c6485ef00043ed888510ee21cc42a82c5058e0a7432587b312fe37643e089ed02d62a6a10ec0010829084e711890283fb022c0fe420195e221aa0fec1cd04e907de48c863b08162f4c148890108fe0d4405b8437081e0d14190837d118d00364688ec680030b0c00083c9001a238c0fb88d302de39cc411809b1db507de47383c9078e3b544678e731046026c2518cda801b0004161829d001a234c09bc16f185200de531877c801b239c1e383c9053a00144678389009e013402483cb078a2a5c34088df001a313c7398a9d104603e40b0809b0946044c37487570821003612185b50c02298c3d240059bea10c2000c2c3000a058401b8eb3001a0b0c0028161006e3acc1548001012207f45478818800300dc000800505ee05bc0b5815b05860b1432587b10ebe07dc217813683ef192c3d9897f12a21ef4358816102de3acc0b5815b03ee07f4606881f0faa20a476c8a97105a1a045898831012e3b4a0feceb3195507de32587b312fe3b2c6ec8e8a806f000400282f705f205bc0b5815b02c20b0c01b842f0c961ec43d9875f12fe37b404e8ef515b6084c10e81f7056e20d440f88190e761dc42608df7016e2a3a0fbc161001a0a9c32587b312fe02743de870703ea05ac0b08cab181a207c40c874b0d7e07c40228bc51cb500de000800505ee0be40b7816b02b60584161803703ee0adc773881f0faa192c2da8adb0f7a1ecc10e870712fe02740fe41f7800a0584161800d05860a9c0f28001000a0bdc17c816b02c207dc606881f1052192c54b87bd0f661a04383897f106202742da81fd8e961afc02241f7858632aa01bc1f50002001417b816f02d6056c0b082c3058a192c3d9897f013a319c58a8b5d01ae0adc01b82a681af22a43f389ec813b127c3ef40378c72132467c4001800a05840008d92801b32ac41a4001800a0be40b7816b02b6058416180011dd616d438d809d15b600346ec80371ce6207a01bc21d044a1d2c34c86a10d7e1d343b9804509821c0c382875f0f4610c430085ff06b207f2006c21d044a16d43e187cf0f921f2c3af87070eae1b3410182010c0217fc00683a3006e1aec35e872b0e9e012c0fe841306b2130406b8432813b39cc3ea4045840608040068036800300140b082f705f205bc0b5815b05860b1400080450b6a07dc6ec8b151dea0adc3b48761054e1ac4389870712a2079460b8ae30406027468241f7885e0b140b7816b02b61f0c3af813797b637b469a406b8ee61302022c2c3000a0be417b82c5000202f4217816102de05ac0ad86fb037e0a9c0f280450b7a16e44f68b4918ce313474387f0808b06fc0b5815b008a199424f89ed169207dc5ae40458f861f3c385875f0e0e37b41008c471bae0112000c16102de05ac0ad8d8f188e394c6c781370b6a3bc476b82a703ca01ac0008dd90e75000600085b50f861f3c3e4870b0e0e1d5c10182011a0a067424f83a9050a035c20b413783ea0f4a035c0451b3a1992022c7cf0e0e1a74101800d0401001616180d5000a011414e82fb07ca026c09b8edb027e294c14880b700d622cc04988b480d7128c04d8a6d0ef613a436c80e100d61d8476d83310822324c3ae8ea90dd610dc35c811706b600cc0114331992616f45fd41bf916a06fc458413781aa0b0c0028045053a0bec1f284a3013607d416183310822) (ReplayFast.packedGroup 6 0xcec056874516fa09dc38f872305821c2c36d8109141202dc0718285013206dc34e41dd90a20584436800111ea22cc47187f103ba090c182872112fe199424e890b0662268c16282c71d76231c088c161060a1c8c36d87210e0a1c7c3858b6901c6303c00f81110d861a6c6eb820683bb06c40b0886d000223d4471891d0b16071c24e86650f861f3c3e689530d621dfc617830519720b0c162823b082a076427184bd06b6182c31c86371202246405e8cc301ce026400e81dd036a353435f460b9a6619e45c68609055a14dc084833a86b70f5400088f5175e329c48c86270c7229644808d51118d071e48e890b1b06000447a8aa7118e06c42c58d331ae221b419889bd1232071c313863914ba14cc480833b068a1054262876f06b6250c452867686b723442f1860b00be142403e81dd036a352a0e3c00111ea2a9c4de89190362162c1ad82c3038d26f639e8ac90699071e000886d066223d429c834f09b6240475386d70e3e039c17e801d038d268e2198300933f16e447747bf948e32cc5f44037806e0a3a3b8c39f0e8d1bb64f483c304911ba615b8403195604043d482e519811a56430844b10c9067e2da866505f20eac1018207033e07a2307c1a103d1136e2298c9e88ff0adc75741c78476077465781c686b719cc2f6835b0bba099c62d87be88970dcc33e8b3488870dcc6bd88f3166a2422202c2c3194e19cc1f7c4bd0ba62afa1d6c243072716d42ff433191ea02dc05e89011a56114c519426b87de017a109c64d12ee0e4a00bc405099a112a000c01700020a7449080d5001e036c17d82f304d6084c48a426b802e000414e892101aa036c48f85ad1926222441a83ad1515084e464891f0dda246c2b3837301aa288c26d89cb04d61a540da845d106a240c070834519f9000600b821313c220d445a88e70fe6000432589a30f7a1ecc0ad895312fe0bfc37d83308427005c221890d02de084c00083010e4225fc4908017121a0dcc17984950d2a199459f865a8887005c490847f1206084c48f88b511ce1fcc30786e910de110c73e891b11920d143b88e5d12291dc600b88c90426247c2b3892101aa136c0da87711a761c7a3b8c0170426247c000830105fe05841218835192e214a374c0170002273c36a447f802e084c48f8921116a239c3f9860f08ba0dcc2058cb71d0a356460988c9167e2454585891a8427005c4908213121a05bc2f8800106021c84536809701363b44444421388fe005c1b9821288ff005c43786e908fe2432374c3731cfd1b9e02f88a51aed183e000878f0f12254c3e487708bf70b8c5e944338e3e1c2c14141f7937a193200bc0d5002e024c37341139dc21b62070c09b133d005e2198161002e0a744d140178bf610cc589890b092e044c00b809b02c2000417986970dd23b6c39087610db21dec25e830309d20f5420a82e317c62aec307890b0136058476d84970c7622cc47187f101aa0a440fb8bd3016e1d5c48080e10f9212fc00e86fb14f23b8a589c4330bf6005c26a8d8301aa324c20a85b51dc92b564a8899e8227026c0b0800105f60c043908ad50226247256ac6810dd117ee373829d05f62c4c2fd4abd87ea2af22fdc6e7053a10cc56a890b092e026c0b080010dd21c843bd830309d22c5448e85fb19252c5621986e7053a2b54485849702c2026c374877b09d20f540008721060608ec48c8b150c4a16ac6494b1581aa165c2c588c71226306473885b91dc52c4e54e8aba95ab1b9c14e82fb0866026c2518a9d0c760a445cf80b7097a13244808d8908212a761718414950f234431046e78866005e04d81610002128c00b83008dc70c842ae8380822705844d18161000221b447188b309460c0438f87210e161b9c4bf82830226376405c80fb8dc603ea4f0c161134700044ad471987da177c2bf83b30cee186c4668718886710cc06a809308660a744d9883292e7101426689728fcf2bc4418472b98e60e622bdc57b19691ace3408bce8a5b1124176447f8e56000423f83c50792268a219c52d06e61acc57888310fce2784543882b181a125401782e308652a1e177882f0cfa39f460d89f710421574711882c94c70b8c14749e195e220c400088291c6632b44158c0d092a278458747e78d6614b457888310c8a000440c87e7139e39c440b47e78d66206441188290fce11fc41549cf848625a64b482fe8d671acc29649b3939e2a2a3f3ccad0a5b1f9c296800114c626cc40f87d51046192c3de87b312a625fc18082ff02b61bec529ceb3103526ce15f82b714c600044d9842f0c961ec43de87b30ebe254c4bf8ded06020bfc0ad887310ee1bec41c49b3857e0adc5318001150e298c15b8a530c7621fc75f8681099226cc33a47038b8a162430d452d94c600042968819103e1f54411864b1c761ef43d9815b1036254c4bf87031d6514b600082bf0a5a10bc32587b10f7a1ecc3af895312fe37b418082ff02b63a9c42c885d0df620da296c2b70a592a1e41c87271109298e41989cf856e10523f3c9cf0fcd294e0008dae939f0004545881f0faa208c32587bd0f66254c4bf830105fe056c37d8939102d26ce174863b11721f8c38dc97909561c6a3f3ca8b10651dc618082ff02b63b3a395c00102de25a4180471987761422296c00105e6105443e88730fb621dc42a864b08fe1ef43d9887f12a6))) (q (q (ReplayFast.packedGroup 6 0x30f41618291016e2fc421a4361800217ec43d435b80020a8c01b8845114e1f9446582f309aa1a044798d9b0b6a36dc3258e1f0ca61c9c3de87b302b61c1c4bf86650e8e2b6c1d58c78854700dc0008845114e1f9446582f303fa23b434088f31b360be415188ea85f3273c54d864b058a0b1c22b42a38b6a18e426482f9054619e217cc001114e1f9446585d306b61ef43d987b912a625fc3668d87060a1994300815b073e0be21adc6390002347c6ee856511de23c42878baa838f00dc000864b0f7a254c0e3863b108a1394476835b11e60d8439344e58c76000461e836185860a44048887b0c760d843d3435b8d9e000443d8a8f01222f140f887a6838f00dc0008845114e1f9446582f310c207f447681c71b36387c0ad835b11d6273c32582c508af1ef43d98e5312a61c1c4bf86fd033d0d6e54b82a385861c9a0e3c00110f6000447988ed10c221140e388eb017a0a8c0ab8161104e0adc422864b0f6625fc52287b10ebe23b445388cb06b618dc4788aa111de267c2b086650a3e0e943a3435b91d632ac17282e7086a283425e871a85470004475864b0f7a1ac44a987b1017a23cc4658a9b0602038c073823d05860b1c00386bf1a2a2ffc47841fd82de2a6c32582410f7a1ecc4a9897f049230f20e3c00109922a5c38682c305ca0b9c50681fd104e05844ad41119ac6374a04fc373086500de738835b013e18ec4d98037038e115c68c82ef0cfa30344e9860b0222139433e863b04860a8c18288f9117e241c525871f068a25ac4da8a9d18e1182e33d8d7b1062213c48b88c51afa02b45ca852d893a321a22bc63b0867346422b83fb87fe3a8a0e3c9b306b600dc04f844b181a18ec32d8d1913b633cc17783fb086604440e384e59096212441f84438b5a31ea0e3c2a3048618ec68c844b11f222fc4838345060a2a7438f8a91173e1d7c0e34111822220aa219c55d006e0d6c4d98001088620c44278911172a1274202c0ad1a4d0fee1ad89f3006f0d6c4d98001108a209c1fd8036838f02dc25e8438806f027c1ad81c701aa18ec32d89fb0b3211f454e8036838f26cc0008827108a0d6c0e383fb8cf6280c47982a3893a0a8a0e3c00106b6027c42282790002071c756435b9366000447a809f05e618ec4e382c105be2a3c04887a7080607c42d38e9086630cec1fd4201838a323a0e3c0010d7622ec5118b4311de1efc476409f9366071c1b98201013e044424e82a3106e12741518841107a1f5c000884502de346441f8b0f0f061dec4a9897f0dda30ba151c5b51a5e291a088c001104e205c2da8243148e1c943668d1910420f745f486050c0220b42ae85670ba61c745c8882e813f000415180010d2a000404f88450896212204fc09f0b6a058412183050e4225fc332871f0ebe0dcc68c844b117e22ac46987e9066202ac47c80bd13460b141638110866322fc2c786dd0b0632144838d3711f1027e0008a0311da0dcc32d8ce91686027c2ae88f111d622ec20289ce8547209c225882a8403071c1008af1109d08060e382a306620d6c100849d06e600042198af1172a23cc3f788b111be19943e789530cbe11b458688c507ae2df2219c00115e20f464e988f286b716542cc858f0b0621ac45888df122223141ad83d0866326cc3f342a3800235ec1b9865b0b2a110a0eec37313ed071e4d9885110da20cc0e3891303ba16e40b088b311c61fc40008243060a278c390849d094a1c1448583310e9610cc38082c5058e1a9c018820703d3080c0d381e883bb071c48988510b7226cc419891d03ba127433287cf0f9a254c3bf8c2f05860a8c48c86370bbe19e41f7c4bd05e90a8e43689b310a2071c48981dd106616e424e86650f9e254c617816113c608f412087f111c632e4357874d05861a8c3e6877f0f921e24358823b123a22cc000853905460d6c1f780bd1986039c04c86be87df24744808d2b0c7218b41f784e50dbe177428a44e5897a199c27283d507ce187c1cd859f0b9d0fbe31c891d0cea19cc25e84cd0bba139472284d686b716e424e86650f921e243e786b102c2278c11e82410ac6332c00981d90a3e069c1af8b5101cd0a8e45987f10aba165c28f8521118e0ca40d3869c83bb2474419886d05e6242c6c182a303ba24642ef894306b60fbc1a683f1155e112402f43ef8bbe18dc5888557114a32bc296435b8bbe18dc2648db518e61c6426b41dd90660a8c6c1890b123a000447a82f301aa14e40ee88c707e2119c1ad835114f628541be84a908461c245d0435b8c7213243598c731ae1077629c800112160cc42dc816106a6158c1a7801306b607746a681b51d4e1b5c38f878501ce0bf4665801d17710a8e000890b123a15fc2cb84151232231c1a7835b0aba35340db81b900260774000890b0662360c48e88f50b72058445988e30fe23a9c36b86e50e3e1e1407180e705fa332c28f8097004206940fc832104ee1a6c3cd86c3025e182c25e8139022a0a8c249862908550a8e2ae86e707ee0fbc15187b718e619c46b884d70c0e25e403b83c08c17175c55f43ef8ce60fbc33a435b91ea24046958453166d0776000890b0662058445988e30fe20b0c16282c714d60d146a681b70d3e00840738c490dad071e4d9800111ea2144419816110da22cc47187f105e606c40ee85ab0b6a16f448e81c70b1634cc57c85371232) (ReplayFast.packedGroup 6 0x2824062802f0905049605a8403085612d425683990c7618b42d184b1085232440cd845508da1344338869707ea2cc4092800c833f29bc325419b816a324431d8ea104e61b3c08c811f02ea1f8c20184270856282473a802f019e066c241808300fa0ddc19a81e1051207140b5819d09222efc1cc419d8d2e2e7a0b5c4d1072e25c2094c63b025202441488293117207240e5808882b706c42c581e28223063c6df81d280d70d142b4854080d307dc59340178546071c01b8007106e17ec340815b10d60ffc22982431a622ca440c40078546001c00b8037108e192c3de89530f621d7c05e88410fae17ac2f684d50d02213c3298d8700d5005e00380370546071c1cf868102b5001e0e383ff0c7200dc151864505e6001c3eb883d1082005c34b88490be205bc3258a670f7a1ecc3dd89530d6225fc3bf8c3d00d20b0c12480b719fe12f44c8845108aa09aa00bc3ff0d02114c427864b0f7a254c2f68d87002e34c440b40178c961ecc4bf8653108220f43eb816114ce04446274007838e00dc151864505e6067434b8037033a18e432587bd0f66254c4bf8007187a395418080b502ae136c43f4007806e0674161800702de3034739887e800f0b0c01b864b0f7a254c2f684570d6205ac2f8819d07fe18e4533801504760d6c3168051002e11541ac819f04d6001c0488441055a19e42d385e303e109ae31c843f08260d3a003c0370c961ef4358801506b6254c22b87bb0efe1ec44b583ff0c72114425e8667099a133c00382f504d630a40fe426b903e02d46f14007806e00541ff8007075615fc4438557015a0e640e1878104d5001e29f827f036e039c07180070fa10d6645f88a3116e07f20cfc5690ade0eac2878905115a235c0fe40178c720ffc31680370c961ef43588017016e024407182ad012e169c2138c9d171a0ed46e58398802f17c401b816b0c961ef44a984570bda1ac400a80510c721ec44b589d7002e0d0c1d5834f033e14f2028c3cb00a2175a0cfcca1006e192c3de86b1002a1eec3bf87b312fe156c2b08c29115a07f200bc639002e275c1ff862d0afe152c2aa8eb5015a0e641da8c9c833b1a0422983ff0992264405b864b0f7a254c2f684570f6625fc383816b1a6206740b088311046207c3ea86c30dfa090c0cf419d8c961ef44a985ed08ae1c1c35887b10e1605ac00a8e1f01ce038c45888df1d3a001c36186a70d360d6475482850342067401a8204854700dc1518361106e17ee4328daf14ca192c4f4823d048205bc3dd877f10aa0b0c42e87d915b604fc4ca8e7310310d8601b82a306c217ae32587b312fe1ef44a9839f0bd61f5c41e884110921bb461e45eb8c961ef43588953073e1f5c4208847109202f40b78068873f192c3de89530bda1ec43af845702d617ac1cf45ed858e30822f5c64b0f761dfc3de86b10f621d7c0b78c29002a07f418f84e5925e22a21cfc7e9073e23e20b5c16b1c810d8615183610c72139401b864b0f7a254c2fd85eb0bda05bc43f45fb987a1c9c48445ed806e0b0c2f58e73181917ae32587b312fe1ef43588e1f002a2a6c45888df0c2e24221b0c2a306c1156e1ff86390c5a328448285b90cca124c75a4361838e18e41b084e59092210441e87d7006e192c3dd877f0f6625fc3de8953187a27a4161824917d633fa1b0c0370c961ecc4bf863906c2055c0b78c0d10fe02d426dc2b70dd2241408085b9132e04aa1b0c0370c961ef44a984570d621ec44b5863915360054180824105860b1c33985d30bbe0eac26d80e701c6001c1b0853f0ab614f40db83c70d3d136e31c82c30ce6174c13f83610a7d0eae48388af11b607f21b0c6390ce6177433a84cd0732177c1ff862d0aba14540d88d491d550d6e43f887310ee07f217cc8a519550a8e01b81c7054613541d5815b106e213c42380bd0ca6136c32587bd12a6361c3d8875f10821f5c18082c700d5056e26a835b02c2056c43588190e4e0b0c739885482b705ac0ad816102ae135417c864b0f621ef43af895308ae13941b0435b86b6387c435435b8c961ec43de875f12a6115c18283010486090416387ef11be0d6c47f42f990fa221443987db10ee090c17c43ab8be200dc1d587d7108220dc42380bd0c961ef44a986b100d2136e0ab8161102e12c423f883880d3039c54d830100d20b14163893c875700dc1d5815702c2056c0b584db10aa139440c44db89aa136c32587b10f7a1d7c4a9845709ca21f43ed887706b51396258847e89b7192c3d887bd0ebe254c1b08457858a08f417f43618faa0d821d5c03708ae0eac3ec885d10c6192c53387b10f7a090411e875f12a60c0456d813b027e10d222bc2c312b50eae01b86a90002115c43e87db10ee02f454d864b048208f43de89530d620c0407180e7058e0eac00386a3021a1b4222bce731c82256c1d5c2c5058e13541d585ab0b7216f462681b10b1634cc52e85370bda0cea1d5c6650c961ec43af87bd0e2631541b084a501ae0e7e05e8437086a0f1c69a43619052208c1adc0bd00d71b1c035843485470bcc151845309920ffc4c8863909b60d6c54b8671129a053c11c805e86b7132431c8a970ce218b417285a30a8e17aa151c4c90c72136c6398b830d662b241a741c7806e00043f28845038e0a8c430863b06b623b40b7836111d6192c53387b10f7a090411e875f12a6)) (q (ReplayFast.packedGroup 6 0x2b0c483897b0e31018e187889b0c8a246c28a88f10002203c561890711061bb4678882f11b622bc3f68097142609c415a884d08ca130403182a1097a19d433c867b04651196426830f1136220c32286ed123614544788001101e2b0c4838cf1105e23f43f184650cf6197c48b855d1b3216d460288c30b1a39a2260c169092e2d540318ce30eba1d5c25f87210dd61f2426086fb01f2298418145158806145236fc9df12f91456187889b123614543f386e08a2b0c3c44d891b0a2a241c56186de8a2b274c44186450dda135431689c50a2a27ac15b8e348fcf11c436f43fd88e202cc1fe82808dd302e43de86b10f621d7c6ad80e2861f1ba418747e391fa2f9c579474984ca1d24341899d15be0c6402f815719a22aba3e8c9c711e10c3e187888305a6246a3dfc4970536026c3dbcb1b0c950c3e3df87d1061e246446c891a861f1edc3e8830f11c220bc4e388f1130205fc48384971246203c04d826501b621a414d892516391f46491880f138e23c43db815701b621a418987d111aa209441789070136125c49c884d1b2a246414d864b0f7a1ecc3dd86b112a225fc3bf8417065a04e461547d18626248c3db8a8b00b201540cb868512351f1631c86728f6f271c3db87bf940e243a3dbc8f1062a0c4463e8d951232128c1328257122e249442687a98f8a04e23c1c29b0c95036e06d88830f030abc57082af15491dc618d831505ae26023b7cdbf01dd1d360d6890f0b722132225c5b90a3d036e44d844b11e20004407891b01b6241c3678e9310861cde012871d814a2e9a37ec0c5151d112e48d871d13a1036e48d889b01b62464225880f00020a74478816b005e20ba225c44b0c76036c48c889b093a3a4c01289a5034a06c40d6871d121e213447885b9018a355c33281d905261f241ea81cd0f1231fc290832113ca1bf41c04727853a05ae0b58a65185d1c7601781b1035a271c20182c1151e3a4404889c50f4d1c6e0628713951e0b02225c82f015e1c3206dc0db089623c4389889b0002248c40747139b2a036c13882730c6a337432d444b938e036e06d89070e2623c4225891a8e27036c48386350e361c4c32e471b8cfa246a389c0db120e11dc40780010dd2226a06dc0db11e21c4c374c2af1105036e322871b105e18d468c88c31d32203c4e9890f0886245c5a080db0dd2226a38dc02f12351c4e44d891b0002203c3898719921e12542058e6915e2230c48b8715864e16b433287c90f121b72389c001134e203a372c49d02d2278c2d685b5121e1b94426470d818a060474947098532192a380c7b10c9d1bf6231835089bb19243dc86cd0f6625fc2da86650c0a13743b846ed86e62462374c03712351b9602e88828dbf19144078093812600da36ec5ad0ada147a36bc9410cc91b4631b8cf68d8f00ac2c281de8d7f143c57646bb8ade15b4359c52b113d1abe04e87448d3f0ee41a0444d880e031c2264695893a04e2333c2d91399164e18d8313031a0b42227c59315010ff61e784711a520ff20e8c3b303a2188c18c844f07f1194e2388e188c2f361c6ea860b058e0e7a305cdd513da1f0474646019096067c42645fb8486193c3da86048bd724fc28f45a3800200dc47b890313e624822adc5df155510fe21f834c8a57363444e85298b2a0dd61b9865a8227044c1ba44cf856e2072186c52b112602cc23884cf061a34e444e430d861a14a444c430d8a560c344494529899e14ac4498471016616b429489dd0aba27c2267c52b1126074c201862f0a56224c4be89df113236342d684cf0f921e244ee855d08e202cc2148321164a149a295c9a7081639a444c80a50a562b0c450452b911a0c9c44b81d3092a14ac44d840f0eae1f2426785ad0af62272295c4951612335a294c62908ee133c3e48789016609d421481a506420c34292889889b7265c21344cf899e22845618896899f199424e83a390e233c440e41638c62389a09cc5b50cc903ee0b184a30136223c4458ce30ef613a44ca80e10eba1bac260811702720e8c07d44cd87ea188a25ac7f71cae2882228c63d1989110631d8a62882714bc3fa43ab8cca12643a2439f85fe0c040ac87c086f305a418243778c760a3c5c488b886eb026c661436188ca18cc4e5435b8ad619221acc38f072e173a151c0c314d106762c58e50833718ec2bf8ac082d705bc14e849d14ca27a410c8dad0f621ef43d987bb0ebe1ac44bf877f002a199417a84e918520e8409f807113da1b1c56d831f0ee61c52094c4711a320c2a092c57f16f104762dc852082370244077407990ca0a6444b402f816a00bc603863b016a09d403c8529080618b203cc0b504ea00bc08e80790c76346203cc0b504ea09cc31d802f1922049419a86cf0336100c73a84270a56017c22a837908ce0dd403c81c5039205ac044811b141212441448399177e067203cc29303c2024403c4125816a09d4017811d9d1e0cfc1d7819b0251033e323894104d500be2018b31023a12d425684b10c7602d41518e750732282467b80cf0c5a05ac2d18679005e107419f8d2902490a8e25a84ad0c761ea41cc426b8e6e1992092c0b51662047425a84ad096218ec648830b1cea0e6450486cf019e017c316835102d6382434b85a30ce100be17580b5080622e42158429024a00bc0678a09023a09ca017c0b504e612c405a82e3023a) (q (ReplayFast.packedGroup 6 0x2432432c86510fd0b3631f82cc90cb219404687e3121928860da8a4093d31a0c28a48659a9e20ac13a89e911da128c42484db10160744510890b034a06c448285b90cca1f243c489c318fe2f9419388649467111c33b834f0bbd27a605689e890cb22fc325878b05362192510ca21034a07444858909109216d40d88905144b15ac5904a21921221242da84db101635fc4e88c9311d9285604d84a31639284e2518bac941b15ac32487b3148a25fc28f85210cca37543b380110946194226dc0a5109225ec48285b913d2136a4f5ca451b21136e0e8890b03a601e435481d112161994544887f148a09cc15b882b094623b426d81d1121611bc13a88bf034a37aa0c6c8e9062606344484593855e164a26dc97f0806136a3d0c2550f4127a643f89e7855e09ca4f0c4a50fbd275e23189d688b3116470c49df815e0b020e9c91703a61bf443f4945804a078a48bc0c5014a29244a78dbf05aa2d8c07748f98402241c015834c88f311e4512478b838a2e2416a8918876b08942eb43b1876a0ec41c3471398020cea333c3b30731113e31b85df0ce50ff6497878b1615074648b880b1246245c40589a5122e202c0d281b1120a07442d683fd02c622fc1e788ed15fa0c9c3c686ad081e33ac71f43fd83620744486837307fa21941368917101606b406286670e1a1c4a1fec905034a35d43c487c90f1a1bc43c2896b0ebe157c2d685f1122e202c4968e2b11f20d441fe88ed1cd222fc1a283271bb62ac44b8813d1bb2319a0e8c1b1120a07442dc81ad1091074648b880b13be369c47c8909128a113c45f83450ac60694290878512d614f42e981d119e621920e8c917101624244ef844f04f22bc42ca81d3055e09940e849df9af6243248bc9df11da000448b8a4d110d245e48b890513be23b40008897036235b248bc90d0a2e277c4768001112e320c5788599121222fc2d68327122e1e3435689e1151620ac4f2c4a30136105a4f0c9df11da00046c549df93be362c4e349df81aa1914049890c93b70ce45b8417b82f609524ebc34b0899273e22c8de4938b177c33849c184862cac32349bd8afe155a178ccbd05e126e631d8aaa933f19cc338861d1ae6054c452822b11720bb24cec2d10551265e2ae85611085265616a831892f3071436340638166018a4b8c345086e2bac58545cb83ea172a4adc2330c6d253624e84648073165c1fa80388a73178c16d867687c315b42d683e0883b14e420e47498a721d222adc539138908ce29c8232800f156c003494597de001a092c125000d058e0b180068d7f1afc003445188a2001a368c6d1000d1b1e36380068337066c003494399ee001a300c5390c01080610080068af715ec0034941959a001a49fc9b9000d24e66f38006926714e474147438e86001a497cc13000d15662ac80068ba3174400349279776001a492ca71000d246e4e0800692332aec00349178a7229fa487cddf000d241e499800691fb378400348f19882001a46dca99000d23565ab8006879f0f3c003405780ae001a469cb77000d230e55a800685df0bbc00347a18f42001a457cbdd000d22ae4a280068aab1554003489b965e001a443cce9000d220e65f80068893112400348699a7e001a39ec73d000d2136628800690872b640034841910e001a417cb93000d20965d88006901f2b3c00341c38386001a2a7c54f000d0d2e1a580068bc3178400345e98bd2001a2f2c5e5000d176e2ed80068a8f151c00341c5838a001a2bac575000d15462a880068c6f18dc003463d8c7a001a318c631000d15fe2bf80068af315e400345838b06001a2c2c585000d18fe31f80068b03160400345778aee001a2bec57d000d1fb629c8be08aaf155c00345538aa6001a3f4c539124d177e2ef80068a9b1534003454b8a96001a2a4c549000d144e28980068a1f143c00343518a720d422cdc5390b350d3e29c834e8ae715cc00347e793ce001a321c5390c851f8e1578a428fa3170430d475d84ca162c312474d8142004428f47198b5a17f237dc6830ce91bb65ed80bd15fd02e614d80b902ba2b9a372c5710c8d17be13182d080df0b1c03745158ce62e34153441d847217ba187c41d084603da150c66509321cec622425d86360c5412e82d081b70c5418d826905a1018e1ff8459084d001e4418515061e226c031891901b639b400388f10946192c3d9897f19c6199404b827503621d32003c30f11361b9448b82a1120e018c06d8e6d110621a4376880f12363ae400346ed88d602cc70c8e1b142a36cc1a846e5861e226c031891901b621a473688db115e1fb437286170c951b9628a88828c2f1ecc4bf87bd12a6185a2c6c2c305050a86441830f11360a8442682b50b1a203c00087d08b1b0a8442681ad11060ad4187889b00c6246406d8e6d1af2328c137882f11e2025c24e87b685430a8448b8063061e226c06d8e6d1106090c37285148543018c48c830f1136036c4348e6d1106236c45787ed0542163442681fd101e1bb447880b319e209d441781b1093a243c2dc84648ddb192c3de87b312a625fc65c86fa8b1b018c48c830f1136036c7368883056a01744e3890f11e20004325880f1b923b0c46142a191060a8428ac82f056e31f2260c49508cb1b5c32542a180c62464187889b01b621a40b48a9a80c7018c187889b123614544788001101e) (ReplayFast.packedGroup 6 0x1e2c42e49fb87920f1c3af8439016e02f447389f9987e21724c5c3f101660644078850d02a212a412a8ba090ff274c46b865987960f142d686ab0bf914d60d8848b87960f1c1e286470f621eec3dc896b0de21b3463783630a6a17f20f7c48509161092040c08110fe24fc0f789f9073107be32c808103de239a115c1b11a6507be28885c10bba19dc2d4858b0c3a35cc4c5822b114a07ba4fcc40109521b824edc4a9073123c63c888b68cb321fc04088f113b6238c32c89fb10ba235c1e483cb116e0d3c2b18cb1119e2afc401897d01663a6a4edc8d711e2276c45b8561082e25ac3d88e2c93b7239c040887f127e0fc4281807909520e642ee8677119a07ca478c08110fe24fc478857d07e2140c03c84a907322e842ed88cd0cee239a4c8c5df1b6a0e62478c8b711ae21fc040893f0712013c026804911e2035c31e8e39010221fc49f84a9073231cc473493f87da12bc28148f190fe020449f88e31137226c716487f81020f241e3846908a611ac23388e3119e200c45b834d11e2235c06fc0df1c5a1ec43af8439017a239c100885c81bf15bc1e483c7078a219443f87350f621e5c1b38bc10de6037a478c3c7078a23c42b488650e6a1ec41b3876d0b1606c400e829d03c6099444748f18e7a239a44dc8650f61020646f8081113623c447188cf101e202a44dc8df101e235c4c888e30b1a226a4c8c8df0b5a203c530489b88d224ba407c80f11ae15ac2b6855f11c6226c45b480f901e159447188f188d227e2407c791116e15c444388e28f2306c44074081810218e4473408191be2a0422983ff0712013c026804913622a5c040834f0b1a276c626458d87960f1c1e287908103237c5408a9708a60ffc1a588b711ce02045b883211485020646f858d111e2a04229808110060a6c478885c81030644059850700f203dc25780808b1b239c54084530c7226c454b83ff132202dc5358a7f1006032c42e8d1f0f621c2c2c68674952f15942b8834b116d29fe2298a7f150229ac54b895c9533141c0428502952f18e46534a8193e6238a53fc15702c2141c258882294f718e42648c7294870f1c1e28a430c9d18ce3198a7988ba19723cec79d189929ae14c829d14d521961e483c710c929c61f8862494db0f1c1e2856f064e0d8c70b864694d7217470e880294d30f241e3800494c711bc2338803026f0a7409b4a6198a637bc3d24a0d8b5a28320fec29703f9012e10c804a803300646ff4331871e0cc2476c8ed0b0527a616989e894b319fc68440698ac601a22f6c2970bd90036029800c89b7165c26d409381aa024a381c3eb0e051e762368b6e8a731a0c29c4697895a31aa088c05502211a3e2c5879c89ab1354347469389aa1a4a23dc4d508f5065e26a8196833313540cc44b989aa12e225bc4d5096d120e26a848288fb135423e450b89aa1a5a1fcc4d507f1134e26a84d289a3135426840798a1601e2282c50500f1142628480788a0f141c03c45038a0601e2286c50d00f1063e0c780788327064c03c417982f201e20bec17d00f105fe0bf8078895712ac03c44ff89fe01e2254c4a900f113ee27d80788323064403c44f389e601e2229c45300f1117e22f807888b7116c03c447588ea01e227ec4fd00f113de27b80788a03140403c43f787ee01e227ac4f500f10fce1f9807887e30fc403c44f189e201e2276c4ed00f1132e2658078898f131c03c44c5898a01e2264c4c900f113be277807887db0fb403c44af895e01e2259c4b300f11a063408078896312c403c4185830a01e20c4c18900f113ae27580788d1b1a3403c44f989f201e2343c68700f111ae235807888ef11dc03c46858d0a01e222ec45d00f111a623480788317062c03c467d8cfa01e2233c46700f1292e3258dfb18b1292604b8cda9487385c1b149058336217245fc49518b11ce632288bf00f21ce43be890488e711cc03c40ab8156242446540ab8b0618c41e483c70156233c4858439016e02f442e81c50525242e32288bf00f21d7c3bc8905985205bc482490980022416447867f11cd23b61e583c7078a15742ca858f11be235c3c8c5ad0f2122fe471867d11cd225e1e583c7078a158c1938d0090ff158c20b48658ebe10c2415cddb17361db2405c3c9078e191c5cd843089b709945c04417878e0f2c29e43d79b3623ca1b8c4e909c601c45ef424b87ae126427441d386e20dac214418d8d06063203cc87f101601e4521882a83a309641254079912e074c44b886509b60744485807904ae255c0d68097016623b42518799120a105c45f8ec319ea16144848b1b1785105e2b78327082e2544539489790fe202e405886509b60a7449d889690ff0744485486590ca21fa487cabd1cce243a523c25705760c4a432c865112e136c0d68adc9487393426d48659486242443f88651016136c0d681d11946393448588ed1056017425189051c0e192a521c87f10ca202c26d81ad03a2328c7268ec3121623b4415805d117e128c48286cb9b8e192a15cc2b90d960be2486c59719e9083e574820e90cb0004476899b09b5212616089c689b721fc26d880b10ca225c4248a4303a2242c14e890d0c6e298c00b4a439486212626d880b10ca225c0e8890b053a2124523897b120a16e458480a0948f219444b84db1016000460f4a4389b6202c432889703a2242c14e81c5002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15342b081f68453015c44780d7007a232c0008803005608740d8859113fe078c1148da080af116c02b834b06ea2244473437580ae2a54473434b87e6064c03c433591ce18e4565421d88b6393a06bc08111c6035c46b871311ce0f1404088e301ae235c1a588b70ade00f44658327078e0d8c39a875f07ca18f410e833507da177c02b84c91b6a1caa1a5c21d00ae00f446583eb07e222fc3bc875f07ca22ac4c888e6843b087445b88e700ae209422488d0843b035c10e88d6866b00f44658495117e1d543bd43078102238c01e88cb1c2222fa10ec08111c600f453688ca81af035c287803d03a715e40d88a5e826f15e409b40d78102238c01e88cb0aee269c4018001111e035c14d885d026f06c45038919038a0c1c0ed40d78712013c026804903a6035c31e834b026e116c47384c91595074e0408a6911c504de04088e3007a232c24a8a4a81bf13243a040ab8c7a275a02bc0570a6a223c04088e3015622dc02b80df11be1a4409b885d0532192c3d8896b0092013c0268389007a232c53480d70002200c32c8c4d07960f1c49385650a8606d44ff4137807a232c00088030092013c1c4804d0102238c32c8c4d079204dc10e875f0f622f0c0e289fe826f18ec04088e307960f1c06589250aca2f0c3d88ab30525015e05588b70102238c01e88cb092a22fc52587790ebe0f944738057111e04dc14c880310ba2bbc231866b1c9d015e04088e3007a232c45f877911ce1df44e1875f07ca125452580ab116e0e24027804d00921a0c46f865917863134493805710060a6c42e419b88be1d02055c0ab0102238c01e88cb0712013c026804914da313406f88df0362037206fc68111cd037604088e30ae2122a055c08111c600f44658389009e013402488bf0efa270c323864b14da1b942b48c4d11ce237c28786830336223c14c885c810323b401e88cb0c8a0dd419a84950712013c026804907920f1c1e2890910061d8c1b98afb01ad00f601e88e306e6037c45b803d11c6105c219865b0102200c01e88e30156274c2b188d681030f241e3808101be22dc0e988cf007a238c20b88030866196c48584390e720f141b380dd185221943bc4433807a23b447144178102037c45b81d3119e00f447183c9078e0f1423880b313ba157451b8a290ec50dbe05984710615074e01e843311c5037e01e88e301be200c0b181d311ae105c1b789dc882f00f41b988e283a702cc23683391a8a1b7a06fc03d11c60e24027804d00921e7401e88e308da037c31885810cbd037e0e988cf007a238c23683c9078e163442e80bd08721d9448586c901be157420b458d807a238c236863519160dbe667855d0b1a237a0e9c03d11c611b471b403d878e0f144e988d703a622dc2b78647007a1eec1908c6c83a7074c4e988d701021e2c467880b06de25ac2a685131d6e1844401813713f6223a1b7c08103a618ac1e483c50ef20dbc26f461181020f241e3846f014e26ac249848918b228243088778901702043c588cf03a618ac1b780ad18b210a43bc8a6308de223c4fd88028f17074c315845516e2074c4e988d70cb2237c38c85611c1e153238cc455090e3ad20e9c9d311ae074c389c65911bd121e31e834b1156121c75b41d393a6235c0e985610806239c34cc6370c590dbe0408493093a208c05a8c91084e298c44741d383a60c844e988d7078e0f1432387b10f7625ac378854d06c6239c45b85df0afa22bc40588ce83a7274c46b836f11be074c45b856f00790dbe4e9865911ad074e34c880306de11bc47389d311ae020462c877912d615342be88db00560e1c059840303a51a664e988d70cb2237c34c8561007919662b586588d33239c1e483c70afa177c45788cf0e261ec43dd875f0efe1a6421c47138c960a6c482469981020f2417a8823017a00bc42e454d8ac2105a1b7c0810926127453a8822807b02041e483c7078a191c3d887bb0ebe1dfc26f8493093a208c05a842b07fe00f2040c08106de14d634288e6898f0ffc368850f0e250dbe04088e70d02237c29a888f066a0dbc53584c70c9114d604083350712013c02680490ad6153462644c78102239c34088df066a0e24027804d00920f2c1e287b10f7225ac36684c7189a15342fe8c6f0b5614d40d88a3b116d153604083350aca15c447844c787960f142d6856b0bf90dbe04088e70d02237c447833507960f142358467100622dc14e85710c921ee429a86cd0e32235a19ac8e30cfa239a040c08111c607be23481cf86e6197206fc66111c5020604089d311ae037c2ae880f0ade158446f88b707e2073c2ed862311a2132c47341cf839e0fc42338081066a188c4688253098e07bc75b8386866b073c1f88467010215342f0854703de0e1c34c8eb683df119c040802906de017c0f78147073212bc28641cf87e2119c0408e0906fa0e1419a81cf0bc2176c02f84c70731073e31181cf0aad037e04080df087f132447340df90fe237c04089d311ae0f241e388cf0f1611ac233843f1006037c45b478b919e274c46b878b113622da3c5c87f11be02041f8878b111e29ac32487b111ce25ac265841711a220923c5c87f11be02041e583c70f1614f43cb86f311ce132c12a898b100602cc0c880f70632009c448498b87920f1c21c80b7017a27e23c5c87f11be02042be898b100627ec3d8864d0536) (ReplayFast.packedGroup 6 0x77a432c265112608ec01581c905460ddc0ab8a9b10c11f16015859700b20784226ca771b4101ae03488bb0f2e23d44778561020a165c01588d100d6188c0f081e300be174c0da81a512de243a035c597155d01a608280691126219403588610f2e23d4403829b11de01a4449879d108a16e405081a5087b2b7443d406980d621843cb88f50f3a0a64034843d100d01a603488eb11ee18e4477879711ea1584035886105320d4c1a7879d108a19343d98a450f7a254c22682990ac21f9445385b908ae147c192854c889b117c226443d802e23da035c06911d623bc3cb88f50f3a21142dc8dfd0cca23dc43d82e3137211043a28777093a0a9c15b882680d31e5c47a88ef0ac20d143e288f70c7601a44498c3f05b202dc14781b5087901a63e288f70c7623bc3cb88f500d20a744038961036a01aa034c8f700d206d4220887a8f8b23bc3cb88f510c21e7442287e50f8a06dc43b876d0f662914447432983520ca4291488f8ac216e429ac5350a3d21de430879711ea041414c829b1126201c432c2650b2621ea3e2c8ef0f2e23d4035c5611c1e01aa3cbc79702091a462cc84730cc1041647b86911126041447a862f10f60abc52c478b97be376a348c8ef020a21ec47a83730f3a211447985b10f160adc41387c5100e19743488a111c1607623e2c8f70f83024c47a478b91ee23d404987c0820b23bc43d8865020a23da2ffc877062504164798861113615ac3ce88450b62225c08288930fc60b4c3c58313029a2602082c8f310c21e7442282431a3e0a643de87b912a61b341bc888f0bfe209c3c582a90ba604140a687c509a1226e3f288a7056e0abc41388930ef70a643bd489791e621842b5879d108a1f94453887f11260f5c68f829909bb1ef44a984dd05fd223e430829917a121fe15782d3101d21de18a8a931301219643d886505c623da432c91911ee21764dc8a8f0466260a426c79d104b0a740e3482385ba22444c0819306351dc616a81930ee1203e189831502fe2602405c5df0afa267a0d9c1b31099200e0d681c50afe096c0ed423186360836108820d00ee051411847d19d26201a3e0c923100d1e76652887a8f2f2bc447b479581d60c6a3c5c675054e256c33b477d82fe064c02f477b8c2e37723b3c2c5087d0fae14e8dae862f2c7c68f42a587ea0fac0fa85170b2e33d430e81a50b9e16ac1528da911a623da152c87b0b42017c16882af054a050418b47658b7202823a5c3f1070914061fb850113291a2647b8689131d1d263468c94846308c402f47478b2e29c23a2c639099219d239dc63b03c600946ae46698c4a19a430f4739899619bc396c8d10c450ac62e085c518750976158825d0626064c168472b88e611741a640d78c7e035a389c339096229d2269c48d09a51b7e20084a912511b26234865c87fb232448a888919e220d41fe865311ed0ff6364891f048615b42d88c0508ee128c1fe46c9864e1a1c24b86c38b721ad664086648bb7176c3e846af8c6e2712353cd6f0f2a04b2352c32f0d471cbc1c4452f8a5e2152350c72d0045114675a845089bb0c1409985b50f661ee44bf86cd0bfe1374112860a8d2323d45018373075500de121803710a515161a283dd0de21bcc2a28439003e12fc335c69d06e90eae23b865c807b00f41d5465f807a283230bc03d0c2d0a8601e82a089bb00f426e4659807a1aba31ec03d1829182e01e860a873f00f41cf41fd807a07f231ac03d1d51184601e86a48b7f00f476c43e9807a0fa2036c03d00d916be01e8daa8b1b00f449e4581807a2df22a6c03d1b75150e01e8e008a6b00f455c44df807a1f02247c03d1a85092601e8248859300f4164448b807a331a21fc03d13d910ce01e85be886300f43a34417807a16ba1c5c03d07150f9601e86a0879700f439d43c9807a1d2a1e3c03d0d4d0f1601e86c2871300f43a24375807a1a8a19ac03d1ac50c1e01e876684d700f45a84229807a2b6a10ec03d0d69035e0e2891a819f0fcc1bf4081891e18b203fc7f7000220ea026c1b111220b6c16c8da100fd012602482d905a62152024c04d00920202026c04d05b2012450387e90c8e1ecc027c95113de2d52026c92b0099012615d82af009222145e187b3009e20e2024c2af057a0aec341826500920c640ad807d019e18ec36788dc819f0abc42a4049892a09ac02487c90f9a15742b087570efe20b460187491019020634182650625015e0d88a1c809f25fc24a8138809b353c40c86470f6625fc42a82af140e219c24b804d0cca025c2dc8957106d013624a8b1b0c8d012624a80ce807b0f141e48049009a013c1c4803d1196020447180d700ae125418384df0ac21dec6268951036209d406ec0970821015e06e888f01ae01240278389009a020447183c70792015c46784310eca1b242a68c4d03622b7443b41f782fe017a06ec08111c6035c1e383c9007a232c02b88cf0862239c024804f071201343b286c90a9a31343af87b106a20004325864710060a642b4885d116e18ec23a8e0c80af10fc02b88b703ee223c024804f0712013401e88cb0102238c06b8897189a15a41e583c7078a06c406e88df1b4a09940da815b0a860074721879683ef035c01e88cb00ae0d3c000880308be0cd202bc08111c60e24027804d0092087442e8057111e0a640fb8229189907de04088e301ae)) (q (ReplayFast.packedGroup 6 0x269c09482f10b0a18fc51e886f0aa21b1c0f0826d04762d1407b898102ae2a6c45042f1833e0bc401582a51aae190a178c5bb134e2454178891f088a1374592852089bb0a94320886f1246067c4908a450f66347c26e88a104da2fca222c9a7167510f61ea85f31a390bc6152802b134e04a42cb8a3d088a38a2152c3fd119200ac0cf8921134e245409488f7054a1d5c4a887c90f6610f423a8647170a192c2ae8561123e15542c38ec310de214c14c88a11b7e029407785b90e76024417888348e77125c332443d833e24842dd8646854b0ff4464802b025223dc21e8797054a20d4251873a854b02bc152473b87fa232421e85bb0e751e762cb83f1070d1e5e1fe88c9087a16ec09488f7134e2454015819f124212dc41a84970c8e1ecc4bf80a5168a03dc33281110b7206644ab8852887b0ff44648475087a04a447b84b7106a125c39dc19f1242269c48a86470f6625fc33285b90b5a214c761891e896f067c49089a7122a02bc26d8b2111120694724443d87fa232423a843d064200ac0cf8921025223dc4d389150aba15ac2b08519123e3b0c2aa858710de15dc41a80af02ea03bc04882f1077b228414c84c085e305d40578129057a0994095812706220ef40a782f1096d15de09488f708c6240c23a802b033e248424b8411012e253433282990f8622843af8dbf01de0a8c05b805f086e0d0c01c443d87fa232409488f7087a15dc2ddc02b0aba269c48a819f124215842b5891f0b0e02945a280f70222017a2c3c1c3150515de23a8495081d15560e2829f120d10f621e89a7122a147c0cf87871241137601584dc887b04a447b84db106a10f420744dd88c636ca26dc9a7122a39342dc8852887b04a425188f687fb0ff43d98a45033e248409488f7134e24542b7832716f6128c41a8e4d0896214a1fec19f1242269c716891487d315fc0e2855487af069c308436b827a088c1f4419f934a248c69e81ad10a6069409489a71cd223241b988f7122a0ff432e895f08ee286448f4129934e02cc201819f12420dcc094419f934a06b442981a50166269c48a88b5033e245c70e89cf018a2284235846f12061d0c4648561068a38b43d887b30f7225ac52286cd164e14f45f28be9044616ec0fbc3cb1b09067e4d38915134a06b442981a510de0dac4508299033e23242b7864d0f66291408e419f90de0dac4508299134e24544d281ad10a6069449180b3080622d43f9802b140a11bc06189ab085203dc249832102ae047c0888835033212a427e84ff03ee1dec11d891f033e15fc5d0436b9696248a051c0c50146060473a805e85630dcc23b89ca820b15a43b6834519dd01a63f288a70f3a2114034810511e60ac41b5856509b6224c1eb844d053a10f4403897b13be248a226c4dd0c9110f608284db11260ac41b588f705322174430436b80d20dac5ad887a86db062402f436b80d20dac0e9c50f03a50dae47b806903621afc28785770a660edc4d38807087a0ac4082879d0c6e20bc2e689490b3a210406b867106da0dac43084cb0a1a0a6c02f81c70326224a21ec2b1020a01a4287879d108a1f9445381b10af21afc29983b7134e201c2e6859d01ae21840fe843d11250ac647a81dd00d10416034879710c204142c388f4820b1e5c43084db112623dc0348105053a201c0d8858b1d26099c39d410580d21e5c43084db112623dc082879d056215a445d81b1038e39dc53b8806856301a4226879d056216ac47b879710c218ec32487b310f625fc17185150cca19d415b8c7509891136034858b00d2136c449879710c2306c47a844d11ee1e740e389670fa11e5e3cb8807134e01a23cbc27909b62e6444988f70f3a09e400b406b88b601aa026c58b04ca013418c44db80d206c421e428d85a20a9a066c2d7019a0a32226c29d0695041603481050697269c40342a5830a03da09bc4c50d5d0416034888711ea041414e829b112604dc430410580d206c435f82b10f3a23dc39e85df038e36d4449834d0892234c3d040698f3a04143cb88f500d20d2c44982a511ee11340e38806889b01a4477879711ea0d2c449844d0f3a211408282a511ee16e42bf86490f66291429081a5089e112443d82e511a2251402f444d820a01a43ce87970696224c47a82a511ee18dc477855d0ade071c45d880710160d6422684db0d5e112426844db91aa22ac1db85ce889b00ac1f884751b3e0e1a1a5c8f700d204143ce863710f60abc4f442a5853a0a64403886111ee087e53b8743019623e20fbc5b913c501ae1f884c9069614e40fb807880d301ac403879711ea041447b821f054a224c034829b10c22ef4157887a80d30a94449821f020a01a445d85970f2e23d447785610c921ec44b5844d0c4a188c2d585d3014214fc0d28a20889b0a94449821f11ee01ac403806911760414477879d108a0f541fa83f111220c4c2dc82bd161a209a152c8f700d6201c3cb884d11e9087e47b806b100e1e5c47a81050f3a0994412889280d701a445d810500d60fd410f8e9311ed087e430810500d222ec3cb88f511de165c01588f7054a224c14c821f11a2094c4328da103bd087e0158597121a07840d28da10142178c10f42a591ee01a445d810500d61e5c47a88ef0f3a211413284db1b42178c152406b91ee01ac02c806911761e5c47a81050b2e00ac3e28865089a) (ReplayFast.packedGroup 6 0x9410783af076e18ec0628291038a06d401f81f511f6245c44a81cd039219a40408b0111fe24042af82430b6204645e1403f810e269c481863b108e1bf44b08e93004a096410781ad007d083e19f8b8f068100fe1c883b7007e083a0d1ce93004a105a08cc35311521ec43d987b912d6291436685410a3e18141a3839d07961cc2088c63b12c1021e04389030c7625840e689a4814f029c14040879206021c74980250102096452840818222240c45e89a711f618ec04089010232068a040c9031d26014c47d88470e3a23fc4688645004a18ec06286fd1aae0294148870d01de063c042847b0cd22824499808102151c7601288bd122e22541c18417831e1c721c1cbc30f6a2fa208cc9dd11d60f8423b867d0cc10446481863b0231021e4818e93022223fc4d388fb120618ec0438119838a2582043c02b06a622a41a8855f16b20e0c1c0890108de021c3e38bc311d6078c0da87b10f6606944b58a450a820d1c20b87308223240c74983771a4600e2079c0f3004a3a4c46440f38f4203cc4648e9311760314322834f1aae0294077870d0c8e055c0c788210f7611ec24b877f17da251a079c0c5122e029c50480ef01e6050423589c7023206643d581108f5b08cc5ec47ab951e21d23d0c56913591e5e4d0850c8bf3158c2fc4781940226144634771937e191a3adc8c511e61d6c488473b805611d407a46db989237c236ac8f311de209c2d686c7893a1992353c48509a11a4e1d383a106c51a1e0c7817d00bd190e0c785f387e601e22ddc5090a0e0fc424045a588ce15de1f8850c8a8b11ac4d5453b88ea2f1a298c3f10c3514b61578a068a030a6c2d244dd900e1fec75087f48827104c40344cf89ba0abc26744dd993621c223fc50f0a611116015846f01ed0ff62dc882c877b248c406433d8d1a064418c42f78fea11ac70e42ef84ca0bbc346831285df1a343b842cd9a9e206211fc23f136d0a960e282cc80f70fb419e407580f601d41c0425d8d1609720b6c54f0c3d04a63dd877f06e1028605686e10856119c19f4037825220540b6800111ee271c050892119d605b40508921006e04a440a800111ee0a9420183731a323a8c23488c9036224540d688530b72271c13688350a5a0bba050c2a5036224540d688530b720694094881502da000447b8037053a028448c82c30c961ef444489531d422c1c41a42a5825220540b6800113a223da0b6c8a111121e0401b40e38d1a140204fc1c5133100de15288f7088a027c0b682f3006e191434982a511ee12c444483fd05ed027e01b8645054a23dc41a8889077a3ae442940378252205417d847f02da0a9447b886f116a1fcc490809f120602f44448ea1194a20d442980e308ae17b4182823b006e090448f83c70b2a1a1c24e84dd0f9218d433244dd8db61c3c073801d0f59038e094881510de0a9447b809f120602f41b98d1908fe1c84391897f0db6038c04b84031c7a09d423481b1093a245426dc5b90cc911fe15288f7025220540ab84db106a353c450816f096211fc44444db854a23dc094881502c2111622288a0896f0fc45d0416d82da0a9447b84459696271a1fec2b5056e0ff217bc2a511ee0bdc41a80b516d6100c08086a685ef24844378129102a0a6c450864b0f7a1ac44a988b50fe6058458383bd0c2e299c2f682c510a6163417b8dc482db05b445043fd906a214c1dec86f02522054490829b14ca21bc09488151242058414d83050bda115c12086a90fe60f1c45a83bc82db21bc094881502da248414d82a511ee22d43f988891d42329441a88530c961ef43d98db712a6115c2f6897f04820f1c1dec6351ba62d720b6c2a511ee21bc0948815116a1fcc1b989f3110e19741fe89f712be196c4818469122a247c2ae8345017a0ef4450853b1a9a05b40db81b90a8a1eac5f486d4877b353c41a837312be247c4fb89150cba11a41fe812908862052152c129102a000445082a5135d0bc63d98782854b04a440a886f054a0c9c17883bd07fb0dcc542865a85e304a440a886f054a0c9c46482f1077b24843c187b30252205400088a11a9e3b8441a42f18252205400088a11a9e29340078989106a044c48142a585e21d5c3e483bd0f6621bc0948815054a20d41fe8445096e1e0c49044b78252205400088a106e62d0432d891f07c22a12222c129102a000445088890f0624846c08ca50d2a214a1fec3bd0f6604a440a8001114221bc1fe868d0d16247c490829b06b50ff61de87b30ec204a440a886f07fa24843488633110e232469b890287fb1e0c43742f182520bc440a43bd825220544a882f1854a279441a42a5825220540008d4f114104a609483fd1191067e1a283270f621ecc3dd875f12d629143788ddb086e2c9c29e8b0b15620d8c09e82230be60142094c2a5033e24844d38915025223dc01582f108ea118c1de856106a2190c25b8647122e20d43d987bb1142125c4a88a450efe05a4208840f09d2025c19083d504ea0e040d281ad0b2e148458c8852877b0bc423a82a50c7e21bc1de844510690ef60cf8921025223dc6e084db07791116152863f10de111448f8ec310a600ac2c2858705e211d409488f7134e245424b85b90e761f243ab8c7f064215da222c2f108ea067c490812911ee269c48a856b170a111425b87b3106a25fc39d42f180560a94491819f1242))) (q (q (ReplayFast.packedGroup 6 0x20dc41e87d700ae06ac41d86171d1220e2178c2d50b5a212c07180090fee16ac0038837053220ec02b80cf16c22f0c40b82d995aa1eca16ac84f00121fdc0718007106e214c16a89510f66192c14c883b145a1a0c2c9883885ab2d5442982d905aa198c20842d9909e1a04003883701c60a6441d887f10710b564a887b30c96038a004c85301aa01fc004884f0b5a015c0d5cadd1071033e02b86be8013033c41e838901aa01fc2d585f104ca10cc004857f108500260718007106e0a6c06a807f04ca265c32687b312a21a0c004859715ee20fa004c0e3000e20dc14d864d0f761bc43d98a450f7a1ac43d8896b0ebe035403f82650dea1ccc30e86250ba60f5429f853d036e0b541938a5706d200240d542d5800e20dc071829b107e0d1c1f886ed1639033e003883701c6033c4a882f08597015c5d440cf893e309a003c37701c6101c067800704f224640248852819f001c16c8bd3019e1ecc1e782d5000e05fc42780e30596191a067c0cf0fee0ddc4a883df01c23232203c2d9000d0f7e4a88377000e038462f417f8d1a0c540bf8312819f245c003402788ea015401380cf131a03da16cc2d910a505fe0bf8254879f0b5c0034377908a001c4e382d7855e20e216ac00701c6191c16a883f069a15bc2b4855910950b562ae82d505ae28c42b0805685af07142c282d686631a343a342cb81c6159448c4289868a1a4a123c589067211bc4948ac7146a10041988654847f06d429f81c48433114c67d41dd8a7a150411181ba810b038c14e8b07005f3a8440b4007810a211400389d31095001e41d823f0fee038c14e8085108a214c017881702d605840ee883f0ade193c39487bd12a62c1c10c88490586214c01788170c7620fc003884707fe114c2648e910cf2111c1a78546800f0b0c071856f0c9e1ecc4bf87b10ebe20f40038665094a02ec48c400790a618ec13c883d0b6e16b41e5884f0e2e1a04165800702762ffa11fc085108a02cc1398853005e1c6a0eec0e31076021442281110fee0a744e388391d6605ac05684671942038c13a8403034a109c21484a906423adc300863f1285073e23389a882271a043a2411188de3872042c0e300fe044c4298a77039e0ba445c8d0b02220a2405289a51aae25ec07781a508c6212c04281c5039a0d442b083810c8e0c84537411180fe044442941cf90a618ec4e6807e831f1a04227411380fe102c0718645010e10bc42986cf1d26009449189a504da355c062847b0d0e03ba071c851047e038c429867f048d038e071884f0a522142071c1cf107e063c41d823f01aa21442cc800f0cc211b42308845108e038c40b8c5f11c23384448885281c7038c11f8851022630720e7c18f1076038c11f8851039e212c2d6885303ba236449b8c7b102d07760e7884b047e038c0c7883b0886317a0e7c1dd10a1063e0c7823e81c721441bb868b039e214423983770d16288c428845d108e11a44228473107e038c1bb868b047e212c2d683cf106e02f44b88886879f214422e884708d22114239883f06ee1a2c11f888316e6025c04d8c5f04e5038e42883770d16213c071884708ba0f7a071c84f10a20ddc34582650b2a1a4441f83cf110e21441bb868b0cc208fc1a284371a6e02dc41b8a9101c60b6420b43cf90a216541bb868b0cc211a4422823f0ec2254407088170316317c6b24377847e091e0c7883a81770d1421b8ddb079602ec6aa423f8fee21441e784070aba16542cc858f109e20fc425885306ee11e433e865710760f8442280b307c221142d683dd130e0ffc423834506460c8419283dd107a1f5c214842d07fe124c42389d5068a08fc1238bdf0ec511e633f8376880f11e428b8851080e214c1b983770cf62774427884507c239a441f4479934e212a1e7c8510af6212c3188479079e015c461457b90a215ec0b1883e8af721441e788450b06101c1f0884f0af6214a203c85108ee198433e885286ef18bc4fb884b151a20fc4be884515e2197442783e108ed063e428809310a503d649080f505b22f4c334837700a603d461f818f080e070416c84d3012213443f1839715d21902334c0f5080e070431d88dc86ef03d416c863b0df603d41bb82d90f5a190620a8983151d134e34284d28ab71a34269c77d063111461fa800c883b13e427d8318882f188c312859d0839101e07a8c43124103d607a8813113e000447a80ad04ea06b407a8813113e000447a89c7124200bc1bb81b108060b045478e910122156c3d34149829212420c7c18f130203340e483af95ba10520c7c0f51026227c00088f5031e07244e8418f924218ec14f81d1113e248407a8813088200040c788f486ef03d41bb8813113e000447a89c712420714220802f13360b021c8c45308a10b5e16b82d513022e1a1bbc2a508290806100837706990d0648c829385b200da0c7c02f1091028e2cb80a281eb248437e8414819f017c685818f019e03d41a18b7e85032f7c4e44121831e009404480f70f2e0484286420f984a032e1e58d54814700ac23a874a807f028c01f86410196117c57281c1038a046442f805f0e76054c1a78bca823300940c780f481472bbc01f4087807e020632080cb0e860a4c55180a503823794231834f1bca117c0658407014602544a3814b091a134c547810a807f240c31d8961134a021c4d389031d26) (ReplayFast.packedGroup 6 0x1dec427863900c620fc03a8c2f08a60484264834f136101d63bd829905860b1c16281130ade192c3dd877f093a2c8c59c858c80c7205c01780e3000e20dc14c864b0f6625fc3dd877f06d2015c3eb884b107a1dec427835300c612740b484e90cca299c1d0807180e218f2031c45507e21a042648063127e06ac281405786d2001c41b80e30532299440b884700ae20fc3eb8007106e038c017884b107a1dec42782f300ea124c24e84a508ce0fc403f82c7058a214c34085a50a06051c21f80611356065203fc007106e038c14c808480eb211c02b883f0fae001c41b80e3005e212c41e829900ea01fc042c301160e055c1b887f680ff1f5c003883701c600bc425883d0ef6213c14c82c310a61a04227801706a2028c3fb4075853205a4325894d185e299c2db807480af00bc42580e3000e20dc14c883d0fae15bc71687bd0f76254c3bf8057093a05a45918c2f049601d6162812880af038c0038837005e212c71687bd12a61f5c41e885310721ec41a9877b109e015c161808503aa1fda02bc353000e20dc340844f00ea354470c87f6805f038c0038837053220f43eb80cf00ae1fdc017883f0c961ec43de895300fe205c30b8b07109e0b0c42986810e8a031c227407f85e6015c03f82511089091e1ff8453084d015e02b836880c71a0453d4057819e018c28b80e3000e20dc14c883d0fae0a2441f80570c96124c25884af0f661eec40b865512fe1bc442986170cca213c219868114f6211c1a682470e790a26067846b0e26205c4d58339019e018c2578655158a018c06784af0caa038c0038837053220f43eb85c1109e185c1a38648819f002442280e3000e20dc14c802f107e033c02b87f702d6205c128cea11071033e0718007106e0a6432587b312fe1ef44a9883d0fae124c65c8665019e213c19a85b3091d033e2f88493005e20fc0718007106e0a6432587bb0efe1bc43d9897f001221140318517107220f4332885308660e6c1258655097205bc3fb80cf083238943688847048f15a414440cf8b162b1a017c0e3000e20dc14c864b0f6625fc004884500c6145c41e8339019e124c017884f0b122b1c32a839b08661992017c009108a038c00388370532192c41c883d0fae185c01740cf8012211419c80e3000e20dc14c864b107a1f5c42980cf109e185c40b8a7505e1033e0718007106e002442288530532091c178406381c620e4003883705320e5c067884f079e002442282cb0b56192c3d887b30ebe25fc3328493093a018c40b883f0d2e091c12884bd0fee2f6c42342cb87521eec3bf87b312fe0f3c06783970a2e20f4165883f00c6124c2568665102e05a412584328597033c427851706720b2a1e7c397001221142548063107e119c36f43a981c6001c3848836819f0e5c1c785f10b9a145c0718839000e20dc14c883d0fae0ea47598617141e033a1d4ccbd10710e9e4b5892c86ef0b1c1414371816611121b4c00910890d1e071856b0aca1e4442542f1802e1fda031c06308062b4a031c33b10a6018c2108ebc85ab007c3354063947e018c20084c50922042441c406381c6015c1a98645090618e44b9834f098d015e0718063108e015c42785710c8e02cc3dd86f105aa212c02b884f01660bc42d680e30ae2191c3d98a451b861482178c0e300ae213c2b886470f6625fc52280b305e2212c2d686650dba20e4190842d08d6127475942f180ae213c07185710c8e1eec37880b300c6211c16ac2d506420bc419d8401147e11ac1ee885306c60d14287869885e30d4c031834d05e2214c2bc884085e3018c4238057109e0b5419080e30ae2191c3dd86f1068a29f42a242d58166301a092c6370aa5015e42980b301c6015c425856f00c6211c1a98007106e20f43eb82d50c8e1ec43d987bb0ebe25ac52286f1024a2c9c1a281b9080610ac190851f156216dc3c54125869a038c42586470f662914059812508560c845928522824b18ac09242d586a607562358e1880af02cc28b805704e906ae2548654824318e4264868118e6177c49f8db50ca9031e6a8884680eb001c41b845308d6211c6a887f68013038c0038837107a1f5c004883b00fe0a6432587bd0f661eec4a9897f0efe01d430b84a3109e19945bd83a7064210cc28b85191c4200ac06384750f39031e1f28773053225d44e48b23197205a41628371098501d640b8a8b1d6620e2006c56f1b8e191a004c009012e279c41c400981c6001c41b8009092a338c3b087b30c96191c3c182990fee269c41d855d0816038c425856b0ade1584427883f0056161c6df80a5054603bc02f80b7018e0fd400688470d3e2e5c03a406b93020754151400980123174004806b109e06ac090881718be2a7a0d5c0e3034a289402b406b90a6038c003883700d6211c09081ab02ae1df40c885390fee12f414d83a883570484132868106320b4c41c412181c6001c41b883b00fe0a6432587b319c6124c2518817030a06aa035c68101c6001c41b84c900d620ec03f82990c96117c3d98ce30926128c2838185102d01ae3408a7b0992001c41b80e304ca01ac29c877d05aa0a6c18c87f71122117c1fb812085ab20fc13280e305aa19343b6855d0bbe36d41d9865485ab20fc3d9895115ee1044251805718be09c20d5c817015e20e45c5881680130b5407185ad00121fdc178864b000e)) (q (ReplayFast.packedGroup 6 0xb5c0c0c181000d0b5e071881103ba24744d389110fd201ac41882d703ba247445887ef0c921d943d981a9034e25fc34e830685af038c4088181000e269c5ca41819c9622120bac93b000d038e16b81811222077448e87e9110a01ac41888b105f2227400086490f6629144bf8175056a001c3b280e3172a06a428f83070cca0e9432840179d72005a17cc2d703ba24740c087e9110a0abc0ee891d00d620c44e38a1511e50b5e0ee891d03021fa44888885053a227456e81a5035a001c15ecb951641060644281810a5a22720c0c00107a105d6000817481bf18e406f406b80d620446a7889d000223cc750888482eb271c479406b815e07740ba889d03060af45b0806b1b9e1cfc0c0839b123d060626a82d3110905d60ee891d11621fbc726800702ea0604125c86b04630a640fb417582ea21ac0c0c70d123d05d60ee891d053205d423588f308be23fc726800701aa043445887ef0c961ec43de87b3123e1d7c4a9897f08ae02740368435016e22140c082b705f101b6036813f019505d60ba89a7122105d60ba818501ee00940788e4d079e0adc44241758a2e05d447984030852109c74b830f023e271a0bac51703ba24740ba80f70056312c462832703ba247472681ab000d05d60ee891d11621fbc0c18175113a247c72680070d9e21ac0fdc29903f50776118889d0c8a247c04988110c5e2c0c0ee88f313ba163c12541dd8c8a08c448f862f113a024c4088b03118a077433e89a704622274322891f0126204448883270c8a125420787570f9219945ca8415059f392c00341dd84622274322891f012620443178887151a369c4fb865b0cba231447f89110aba11dc1938495081e07743a942319b020b5c1188d4f1062128c4088645110e2a344628a231222335c0d283ae84630b5c32280d5079208c448882cf144508c632282d701aa353c41883c9110e026c20587ef0a2e128c11886330d2223fc46284110eb60f4c1a283270ac61d4c3ac8b5f0ebe25ac36285b7086e14f4558836b06c508c628b864505ae03546a788310792221c17982cf118a2bd43ac89550bf22c2c0d285ab172a001c5168a47057608c2167c2f3059d0b5e32282d707bf0e3420a43cf812224c21e4c91d102200046c0889c878f329400341eb83d6001a105c20b000d0ed60c883a98e92001a1d3c3c70ea10e6e342839a8743090c2b587288737208c40743838ad61e1c5fb436f87e612021b6cb0b03ba1e12130c261000d0da62be88ae86ab32ac1738bb6868f25447324339815a2dac00343359336001a199c3dd0b5a0762194c5c7000d0bc62368bb48437181410d85fc83ff0fc40ff42d78d1223ca0d9c1b3000d0b2e000880c8513202400088ea835f06bc003425f8c460ecc1fc87c700aa3682128c1a50825092e201836e848b0c343fe41718d0a134c0b88674826b12fc7014131826a04c421a422385fe09042a183c70c6a374c1e4422186020c1416385ae83ff1a1c03c41fb8982192c2de87bd12a616020fbc64b0f7a1ecc4a9897f08ae153424c87de83bb0d143af896b1932376a0ddc2d30ce5049628785750249068612f800682e3132c4c041299b0e0e9c38f4073893a05a44f1403f863a1a8c1994019807e38b43d98a4500e61ec44b58b270ade1ca43b281a703f639ec00c40e39c5a1ec44b587b3148a15bc00d85b90a42069c447403f8ade00fc32387b3148a16e4585403f807a15bc1a986470f6225ac01f872912ba090c071812911fe240c161803d0ade07d40b8863b002d05c634086730ba614fc0da81f5051e005a094c03d06a60d3c0fa80370c7213240e3811388a626c2071c34f01c60b0c01b811303aa23aa089c45f0c7213244d8811311e5038e1618807101205c440883ff102a18e42648681146500fe14c829d0252038c01f8171900e114c40441298ff2218c22c886081c700fc40383fb101101ce2b78328807b15bc323803d02d208843dd877f0f6225ac039853d06aa1274274407380e608f40b84073807a05a42b786470f7a254c11087b112d6006c3dd877f0606048407189b5164e0d541ab84e700e604fc0ee40e38ade191c3d8896b007a05a43de89530606048454d8221063a1ecc4bf80e30a3a069c0dd86f9060d038e2b786470f6225ac01e81690f7a254c181812115360884192831d00361eec3bf870707060f2c37b879b01c606840ff8031087e04fc1da84e706aa14f201ec56f0c8e1ef44a98221064e00f40fb823d0f6225ac090830302de1ecc52285b90a420bfc0d2812905322184297881883ef0884192831d0ade191c3d8896b00361ecc52287bd12a605c429f81f70dee16e4290854d034e06ea0fbc221064a0c741e541718706088418e832503ed057e0af8171078907761e38992807b0884192831d0ade191c3d8896b00361ecc4bf8a450f7a254c1a28b270a7a088c2dc854d17ca00f40d386f903b9089634e876a80330d1429e8223003108862b781ab8c8e053626c87b28253021c26e4121844a3812071c2210375033e0bc836c80f70fc403d40c7848a2ada03fc42b00fe10b2042c0f510d901fe1ff8482800f001c1b44075814a14ea031c49d14b5001e4e3800705ae20ea02bc2af0bfd00be246814d09a100261ad85ad0ad617aa003c009108a094442980e3000e20dc14c864b0f7a254c1b480570fae00bc425883d102e) (q (ReplayFast.packedGroup 6 0x124419413d808e0cd44134133874a10c206fc04713a6209a024c29900922062065c565009f090c226404d82f610da024c047104e0494419829d05ed005e0238827103a0494419881f0faa271c529804d0092206414c80cb0c961ef43d9895312fe20d400b87f5015a0d8c4bd882d1a4a1602024c049009b011c41389c7056a294a024c2bd1069011e09288330092011c40d804d103a0a6441a82bd1031013640d804d042e1fd2026c81b008e0124092883300020a6c0b9881c808f20d4023804d08262072026c81b008e317c0248637024a20cc32587b312fe037c6b481eb009e1254026404f85a61a143be8675027a0be2023c0491036011c000881d099e013c41a8637026505ce152881882670b4c34283f8809f0494419864b0f66011c00084cf009d011e09288330c961ee436687b312fe1ef44a980df0092207c3fa8047032e2072023c5b50486376417f830509820f941c581330dde1e7c0b980470bb22e920cbc2171035063604b840d04de0694293413d8996093206fc049106215fc41a863701be1a0440d86af0892113c37383f70e71037e092883301be207400087f5009220c440f87d5043e20640fd819681bf012441888350c6e177c34181bb1035032e31b8834817f074c3a340278f6625443d8875f004e017a024c125106602fc24a818d0092207400087f50cca130441a87c90532270c40c8bc30c8e29dc41885610f422b4473b40bf831a04944198049103a00043fa881f0faa037c4148351036a206414c87090f621ecc385875f12fe04f4332849f017e032c21a80b701461cec418815709be299a0dac0df06a220a4024881d00021fd40928833106a18ec09e8475036a1584706882c836b20d409288330c8e1ec43af881b08822a3c0da80b70ee210d42e98ca8827b0494419818d103e20846f985690c8e1ec43d9875f12fe376c21b8665027a127c06540df8092207400087f508be037c41a418d8092207400087f5031a065e744881a831b012440e80010fea16e46fc417b827a032a024c04901bb0bcc267404980921fd441a80dd106223a40bd818c81bb04944198835056212545e187b313de338a026c6650b5a0dac4164049824a20cc41a82b1009203540928833106a0ac413c829b01ba13042d585b50b7220c44168683009a06c46d28963032e01646d040dd824a20cc41a82b10f061ecc4a8849501ba0eba158c68510fe206a12ec2351b4105c623d867d08e611a439585d0824b05c440e8645106a024c3fa8373024a34643294125824a20b40b8881d04ba191441a80930fea209c1588e6910410ac623d83e1106109760b8881d0c8a20d404987f5045b0dcc33e83aa82e30494416847b10620ac43458691104215b440d883506e60b4c0b882d70e8a1b240dd822d1052209c12e85b106d90ac6179812508f620c41588821105a0f844138361899e271a158c59905610496092858f0563320c41a41258b1e11ec4188645103a20d41b980930fea0d841588b0313ba20841a6882707ba125420b82430b6a19944ea87cb0ace1b3458b812485a3133c13841e7864e16e40f340db85a2064c06d40bf817e0dda23dcaf1006d11e6043886288ef201c24a86b488c3200400088ba88b336840f04039957a367c01c444788463432109c29b042511162b0856b041a01aa221c24b01c621c2209c001082602943fa443390ae218400087f8884b0b2c4774421835a269220cc0010a5622342d68afd15161e3440e86ad01c10b2e1658898882f19141e38414882706b413a4355876e0eec212400786aa001a127c24f000d097612e8006880f3224003420d9006001a0fac20d000d071e0fa81c683a3074400342b98572001a1fdca47000d0fe60fa851486b307d41ac419d833a001a1e9cdc5000d0f463478006879f07d43bb43c99d86001a02ec05d000d0ebe4ab800687373734003438d94aa001a117c1f5045d0dae3cc8006849b093400342f99766001a160ca2b000d00ee01d8006808707d402141ed83da001a15fc1f50b990aee0fa85ce84af095c003404183ea01020f8c1f503e108461088006856b07d4160425b8b86001a12cc5c9000d0826104800684970ad400341dd84b2001a0e9c25b000d06b60d6800683030afc00340e38576001a035c1dd123a01ac418888501c6060440881d3113a0a94435824b11e6026c2518b1b0f05092e0e9889d071a22120e9c0e3110a074c43582bd123d074e0c08811000223cc0ee891d053a221413c8017123d060644280e303ba247445887ef05f2227412588f3123e0af443581d303f606020e9c1d3118a11d41b542bd85c62462125c1d3118a0be444e81dd123a221445887ef08de329470e836b0496001a0e9c88503ba24741a981d311e602cc652827512f6001c0d2891118960af20e9c35300d620c407181dd123a102c251800d03a624421b5c88505f2227448f81dd123a3294003836b0c560e6c4d389a50dfa24445ca8c4b034a0c5c435439b81c61614015882f0d0e340a1b5c885194a001c035883101c60be444e891f0c6e0d8c47984a303ba2474316850f0dfa2e54435866505321aa21b1c0b308d6100c2148e19084e250c2548eb6860f0abc2c985ef0bfd0be610b888485af18dc34288d302e1038e0ee891d01c6204444282d712460abc44e829910d6247c07188110dfa221216bc0e31022) (ReplayFast.packedGroup 6 0x2ff421b4171848a03644438171125d091606c888706ca133c44c80d9048a22341868473125d0916122852b13b229321b2c27301b209141b2889910d21f9c05480fb02e10d961398271034a091406c892f01520c342398418861b03ec12240d9848a036418680fb074d0c3612284cb01b303642398bb481b303641868a4d14450c3606c840b06ca0dcc186847d13950d9606c824503620d9413884cb81f6133a06cc245111a105c295889901b222541f0836586e6293453c40d98b622c2c3c686f1064e159c1a28b73099603641b244d3894e017a05dc75f0175133636b8b84899716c44b844c985ce21c20f9c8d103e5093e12d824e898f113425844c58ba6041422044b9889a017a15ac3f10b4a165c2818147012623445b68eb6821b043415a4199821a06620cac10d0971049e086819480870434021410b821a042a00bc127002d04b60968016825704ac00b41818302005a0bcc179002d06260c48016896712cc00b44ab8956005a0bbc177002d00ee01d8016823f047c00b41238246005a0c3c187002d060e0c1801685670acc00b40a98152005a057c0af002d03fe07f801681fb03f400b41038206005a080c101002d00de33c8036898719c401b44b78cea00da258c673006d12b633b8036894f132c01b449f8d0a00da247c67d006d12362f28036890f179c01b42e585ca00da173c2e7006d0b7616e803685b70b6c01b42e985d200da175c2eb006d113e2f4803685a70b4c01b444d8bc600da224c5dd006d11062ef8036887b19b401b44318cde00da171c2e3006d104e3418036881b19fc01b44078c6e00da1fec639006d0fe631d803687db11544dd420f9846083a133c5f7087900e6133803887d311ec2dd4347893e0d1a07dc00101f50f9e18e86a483ff11d40ff400b80161a82050c40301410f9622a8486841706b4105404984ce0122198c26506610eae23a8642873715cc2ed422b8b1608aa1a5c57f0b0d07d646681f4833b074c0ce433784ce2af215cc47b1b790ade2c48336845b08b401b424b88f636e2117c63f07d1080617d8200844f001c449420190ae2c1414d889e83db22543ee86b31132223474a819f1c59079e23d8913118e204c1a281e70841071e14c824312b237720d7c0870ab210bc1a64197918e11ec46240cf819e005a0b5c7f108f61fba065c5d317aa00da049c4c5006d023e409847b1021019e1f6806680bb1b8475184a9096d00464528036800f21ec00888f5011e218414c805d000e024c15b801702d60d2a049ca07000d023e43d801105e6023c02e850b00d1023e01b808f03a6099c74980cb100d023e0498007006e017400888f5011e171437e8807053a032c0b581af0572005a049c03705c618ec02e8007072e14442e085dd0b522f8c0f680cb100e21e4577805309a1023e01b8c3b0126042404740cb802223d40cb803681270b8c1258774811f08bc01b405d90f6004447a808f000e00dc45387e500d21a04035809301960172049c01111ea00dc14c829d10c21bf4403408f800e00dc43d8093011d068e15b8016811f143c31b862d011e0e6a049c037000e024c00888f505320a744308939100d024e0e3834a8023001c01b864501260d2a003c03711de001c00888f508f623cc034867d034622ec5f487a312fe26cc36a41a3802223d401b862f01262c0c40340118022218414c81a300d61914003803700d2089c3404011800e00dc0088087100e065e14e81c68023068c0358037085e00440e28200802323bc00388a70ac2191c3d983ab007a25fc52285b90896148426d8011032d0eae0d1806b006e1a0403441a38c8a001c477803705e617c42b580690a160eac14c829d10c2068c40343ab8486229c3f2844c800f001c2108806800f00dc3e088ef075621ec322806905e6142c035800704960aa404683d2800f092c01b88a70fca229417182e510c21dec00b80a90312001a1d5c069053a00dc340816b07490e9e5458016874b101c00b439f8d0200da1bbc4c9006d0646132868d0321082e071825704150db60558900845f110411787a686d70e9c1f343638a6609d419080971ac1011e157804686470b0412b8ae904150be625482f7895e0e620c7c0370586063a16bc47b0be2360a158c9131202231c1a282b0857b0fc4311419183220c6a158c563064e0c8a152c461111909362768a86844f23d443087e5114e07da05ac0b5002d04763d9897f148a16e426d811d094a06a4352851e844b1ef43d9821712a625fc163830513c216ba111c4950cc9087e3ab89c3081e1b8c323421d806e18ec74042178f7a1ecc4a9897f08ae0c045838159044504de09b8036830b061400b41bb844e017a0dac0251a05062e6e0801682ff11ec035417b93122302058c0b1002d05ce2d98d0e827b1c8c3e48d871baa182c163839e81cb0874072402788ea00ac5a38026824b12c400b40df8d0e03dc07880251a25036e0c580168093165c26640478d1a036c0bf4017808e209c00b82f306c1005e00b813d01be20b40bd87b312fe136a00bc173036a04f4092883301be20b400b8561103a011c40f87d502f61ecc52280490a42147c3a681a7074a089425341b5827a049441980df105a005c2b0881d008e207c01e817b0f662914290851f0352065e1d286a482f7049441980df105a359c00b4173827a037c1fe4049824a))))) (q (q (q (ReplayFast.packedGroup 6 0xb61bb83fd0225000e00b83bb08f617c445987f105ae010415c84d7049616742d08913005a105402e886d0112231c06484c3097a13c427583771202037c09280d71c32158c04780131a9a2afc0db81b90006175a06fc47b11ea12ec01281a3015e391c07840c988f6022446382d70776010426b859d082a0174436824b122616843f880170b56124c2f8840707fa158c48080c90586037c1ec88f481bf158c076846b01bd03b62b18e1901bf023c6a68ea7036e1e1429a40c98c5212b415682a709d602340d1830b0975022623d82d70776010426b859d082a0fc406480890959032617381f28113129c0f9405d87f21062020c48505ae011c25684c308f612a447a8485087a0104064805d076a0222064c4210049010616b847b072e0eec15d8041095223d40128485008e12b426186271c260fc40ff85891cdd010602e824b090a12a402380410111029e34684f101921df2020c68d077609940758041097603b42e089da80830e5c020405d82fa011e2498017008e16ac23240478b3a0eec304847b09ae12a4034802d004a1674020c0a7134900b60238414804b11ec2f8808f0002227a00bc0170c0e18341dd859d014e076c11b80251b42110200bc39f0776005c016804101be0ed2020c3bb002e009423d8041095a121402e84d680830eec00b802d0082074c06fc9a70575010602080df0776005c053802504ba076a053c1b1057606b2020c02d002e0eec2c582bb084100b600b8025077611ec0a9868d04ca00b43be84fd0c46162c02082bb046a0fea016c17d04ca1a341d482bb0b1606c401640898d1a11ec25684c305b606bc1fe877d07ee120403c4017804a0eec23d839704b6005c0a9868d04ca03ac02184bb014e13ec27b841d083e188c13a81d7011206ba075c0db01ba0c6a053c0250b8203f474f40178b820eec01280fd072e005c0c284fb01d5005e1dd83970b82009407e80170246029c23584bb015e09ca053c0a7097602bc07b81d704dd048e1dd83970b82009407e80df002e1574309861501da11ec091807902a216ac0c8c493058105461dd85ab118e244c1bb81511c3224040788227016e25c2091c55d077616ac249846b08be089c25d812304ea075c07780b70582231c4898971120103b60c880dd01da11ac25d41af85ba0b6c02f4017804a170407e83970776005c34682650322188c27b80ed81ba03ae05384ba802f0e7c01285c104b603541dd80fd072e037c23d80eb01da0f5427683f709ee029474f8e2901e2089c25d8091002e068c0d781e7120106be11385f103da0a6442a41519c3212ec05740ed81d60e5c1dd862311a20544275846b097612b4261814f029618a407680af01dd03b6076809482a301e40a88d0681fb11ec2cb817d02a603f40aa417d8b2e0fc434689fc82ab11d4015853b088e1e720a9c2010ffa1fe414c881281d705f407540fd82fa13fc075c4fd0e59037e1cf80d78afe101c26184b109da054c39640cd873e04dc1cc405d98160a645fc402587760174012822f01be074c30680d70575009607e80cd00ba0eec01283290b820e6424484ab04e2043407583290d720b8c156402588f603d407e8025019a01741dd85ab023215840aa8399057612a40e9822701d6174c303860903b608fc3c983f9148a12dc58582eb1cee0a920aac59d01d50466406829d113103ae1cf80ea805b188c0f183f7005903f61dd84ef090a13b41cc859d01fa188c25388d081fb16ac249855d08f60b0407a40cd84ca033206fc57f038a076a066c68d05260c642ad84f101931134256405d81be0bbc10483bb00ba06c415d405d81be0bbc1dd839700ba12ec06e405d81be0bbc2e0859f0b3a0e5c132868d008e100c136862d0192185427b805c81930494132868d0192188c066859702160c2c04a828b0839037e1dd80df09520e641fc839f0b3a12c426182eb09da13ac0f98e9e81bf0694012847b01ea0eec2d581ad03620aec2128da9045d03260e681c90c4500961dd80fd019200940d681b106b212ec05280c5030a03c2064c0fd1c39009607e80c9122e0eec2498227004a08344bc822f035e0aea012c08708f603d42178351014603cc1a2839f05d2009406f84bd149103f606483bb09d613e407e802587f20ba4175805f11a200940f18607098503f60d681b105761674075c3f90985032606480eb09f61cdc0628b9c81d7032407580b71232021c23d80f5085e0d4405180f3068a1e8436d40eb82322e72064c47b01ea021c48b849300b205f406488fd0e7603cc1a280eb024a089c07e8155097a13ac66d809701bd03ae064817d07760ebc275846b01d605521d7c0c902fa016406f808d094e0552160cd2d14e503ae24484ba8083165c6d282bb075e03ac16040178082005a0a4c151029114562f0854f1999144651c864a89cf15ac67244df81b2191c44f44d59132036444f856f14e60c9c06c889f0b5a132e2b78d1088fb11044de44738ad6084a1f6c3ff08a60ff41bb83ed0f5d118e231835088e315f429840b188d602c4092842688db12a451f441985c612c206cc41901b2089c1b98cb71d3d106629580d9044e11a4236888d07ba11c43fe841708321f343bf806306c1106634a836086cb0624122c02907e600ec044417186e62c0a06cc52b082e036412285750a1e05c42da82230f921d5c0d88362861b) (ReplayFast.packedGroup 6 0xfc41e486230ffa110404d85611639011e165856f0946011a1cec22706f70e9400384d50596222c32f4379864e132a1b3c185015e14ea17bc46707e20bdc49f89db0a050bde04982f7049d0cfe233846d07323adc257842c864b123c6c143118ba60172185c4a50b6e044a180c2eb00bd0966251825885df0fe402e82e3064a0ab2130c5b907b109662d682c0849f16941f88147024e024c03b824f08920e6475b8259078105261bb83ed07fe114c49f8261073212a40a485071532049a130c4490111093e127826107310b6e22484a709da093a0ddc05903750b3e23a857684bb101c12e42cb81b2227a0a6c327029a193a0f5c18103d60bbc02f423984720a3e173805e84931c8c3e48379185e0904124428d85ca131a126c29307f22e8c3be41ff8006140a0e4c2b50f3906ee25381fe807f0e5c05b8bfe803f127c0dd4007800e226401f801e81930324286401f803e0ef20c1c41301ba060c6a9417b886214220b8c4ad054e12dc1198406803f001c44c817b093e007c13a817110ce0fe4003889905262cb200fc17110ce05ec0d6801f1226001c44c841305260fe4488828f123207040e48bc311ba1ecc4bf869501ba07ee0c3831082e307ec003889911020abc126801f12260dec3df8170849b001c44c89e7110108c64ce80ff00bd07ee0038899093e05ea0e6c29b017a19344bb828482f7001c44c803f02f506ee220862307ee08220bdc007113205ec18983150106220454981bb051905ee003889905a622020b8c9c711dd03160c98cde803f001c44c801f007f0abc440401f88f6248c4068417172a271c13988ef192602a2003c2cf000e244c23d891104860b6c00f803f101a058417d83050e4225fc0b880c50b4505c623d89110d2a123a062c00705b60b3c489803f101a007c43382fb05e6109405e816108f6244412183050e4a1b34390897f06e61a542348c690aba0eb42e984b10586268a01fc2cf000e244c16d822d02d211ec488849d0d2a1f343bf8b0f02e2230200fc00705b60b3c00f88fb010e244c23d891105e6203421289f3091e2e5463d817a803f001c48982cf08f62444121837305b60bcc00f803f101a10940b083050e4225fc062848f0d91031616d82cf000e244c23d8695122100fe003891308f6244416d82cf045a0314390897f0d29007e003891308f6244416d82cf003e1c844bf803f0d2a08b201fc007122611ec48882db059e0bcc212800f080602b4185869508d1007e0038913059e11ec488824305b60bcc062880d084a0b2c0b083030586003c48c8403152223040568567061602dc1a2846917fe0f7439a877906ce0f3424d801f007d03160038913059e11ec488824305b608b40b48e590605001e16782db05e603142128007029704344914007818a1fac45682cf05b6001c0a58867013b0a640fd864b14ca1ecc112845712fe05940ac809d087d052e17980c5073a109208cc2e31231031616d80c5101a058408c8231059e22b43f5814b1222192c3938a6707521ef41128c630476254c433830108060b0c056828f014210ac13a81cd00cd052e16d80c5101a058408c8e1f059d031611880b302320b6c16788ad0fd6100c215842708de11ac06281f710cd03161fc80c4823308c416d82f30532046443380b3080604441fc842b018b0cfc1c780c514160e5c0a582908463093411883af08d60a6470e8866849b08c41d7846b049a0ff41bb8740849b0ebc249840b059e22b43f5824d048616d40278c3113c6055c1b8424d846212bc1d7846b09520e64167825b1222318c224824d080e0d440518e18849b130c253824c875f08c425484af07320b3c16d82f3115a1fac406811902c2192c70f82251222318c4338881089201721d4c80d02c20bcc08c88ad0fd60fe443382250c9508c616d82310e4e2032118c2db059e0bcc059823110ce09cc086839d818a0e5e1fc82e3052108c616788ad0fd608c20a5c14b021504b621580a102020ee409642db85e60b6c13981a311010ba6174828e864b0f3c14742cf866a220417982cf08490bbe173828a83d70b940f542db815e02d421242d788820ae6203803685173acc07f82a88413101c0d7820884d302bc137425d8882130a12dc0030b950956625806b122615b44634237888212c211ac50f080e11fc15f848d045f154c044834c8413110420984b083db0a4c24f831883d707ac15341e782020aa20f1c39d07cd076e05a8272824702d409141d7816a05460d182728257068c13b412388ce04944d440ed820204aa064c00300f210c431040479bd2289a00bc001000d000e023839f0112013400180170b56124c064848501da03f4089411d9cae0f4a07ec39f095a0b0c1f8855d0c4608ec6d184c903e503b60be804c8193032402683f1073e03b431180fd04d209540d784a70959044e36b864881fb0e7c06b804d07e20e7c31180030b56124c1a880a307e20e7c0f984a7095a233403c8467084a158416040ed8b2e013206fc11d0c91029e3be82db014d03261dd8ec4809b0eec02685c10732000c0648047009a0e7c00b85ab0926121426186270cca1f243ab89c3081e1934190855d169d03261dd804d0b820e641cf84a900d10136023804c81130ddc1fe84c2808315bc32687b10ebe0102026c39f01ae000c00b84931d2a19342d586d680830d14192804d1055)) (q (ReplayFast.packedGroup 6 0x1b439981a5000a1d941a440cf8ade0c9c0d540bf8b72191400082430ad609640c280af0a7602fc42d87e11cd6071c54d806f8bf60b1403740bf8ad605341c1829910aa0694095407580ea08b407a4075800e01d4035817f064a02fc25180cf0146065a067c35304c203b41a6855d0ac6129c0498407088225044688dd0817f240400385b9030a02bc29d88c7069a033c05f80ed092614241ea82b104b903b6130856304b902fe27580be81a311042bf8622819f03dc07880b712e211044de81cb134901d600880070b72090c116890110da033c25184db0e2a1f0c3e787c9118e1d7c4a9878908ea00ac068807502ae1a1c18182c301da15742af8aad057103b600384db0f961b343e48789048616e44ea83ad0ba600dc203835104cd03460158475097a01d40ab84f513c60c0c13d843b06860e141bf855d1a35033e11685f1000e0614057853b118e09541308493017f10540d180ec811300441138007017e0ddc0cd81270112050c035839f035a03440338ce700be11841fb800d0926128c06785088287066c0088227000e049c12c83a48113089c00081270c8a1f4c3ff837707fa1fe40a9814b00d60e7c3fd8239011212dc03085d308820b0c2b086490f621ecc4b5897f0a7e06e40a1895d02b216fa093c127044d066e0038011017e06361bb83fd033506261f881ff0e8d02fe1138001017e123c1cf806b0842204c2d68b850f660de423087fb02960b8c12c828b03d607441b2414b80021f4c3ff87f90ef6050a05fc227000210843e98289017e0fe401f814b00d6074c0d68445041a191c0cf87b108c239dc4b5859707e20a7c31185d3047d052e1fc80010ad62e143d8875f12d61fec171805d096e174c25e823f052a10d201fc00101ea023c2d6869108c2220c5858785007e105205fc22700021f4c3ff87f9024e0a6432587b312fe050c251877b001a199403584610b5602fa0a1c0010ff20a6432587b3035a050c03581d30ff63acc0f581890076114410884610b560de20a1c0010ff20a6432587b30b5a0de43fd846103d606240ee8244824f000420b8812804f1a1c0138086808f06b40c082688023001c1658047024e00441cf806b0b7215ac1ce8227059615ac2dc8d2116410106020810c80230044023804110e1049e008887105c6133c02dc05b072d034617580d080cf0fe40a1404b82f2129c1f44041872e0244177401180ce1ff402380d9000e215c0a980110296012c1cf804100d5012e0a5801101b2019c0a988570ffa011c0038041113a05240c684670b2e0fc402585a50a06129c093802903920cda025c047095e12a410940418b720b2c445856b06b6197c004830b02261ee41908b210712124c36682190796069c37c88950e9e11cc02081cd009606f20a5c1cf073e052c03541cf8022049406c806702a6215c3fe80070296227405a8247039e063644a80bd059622341a68bc1098a1ec43af818d095a0b0c753418d897a129c049843911a20d141da414b800e004409282cb10ae019c3fe80b510e2091c267889508e60b0c0f3401180ce1ff406c81530596089c008809b09461eda008c007008e16e403387fd01b2054c1658857044e0af4446814b073e192c03587b30f7221c42b58951148a34b436681a30926063400888950a021ba4107401183460ddc22d80110a0a0624080880480230ddc1fe83d507e617f42e98011006d05c61a38a450b723444290832d07ad052e003804700ce1ff406c815310ae089c15e888d029622540b8889d0b2e0fc40ea821d07d205e40c484b903e5087602384ab0966084e12d8bf90892186a0b8c2cb0be215ac2808871099e12f40b882c30425075616584bd094e2f6c468875f043a1c020a5c37708b6052c11c8870829706242f9406780ce11ac023814b03aa0dc427f89aa83ab0d9c2358371124626ac086868705f206ee27882e5090e12b20a5c1d500cf089c0038067073e01ac26a888d059609641b34067800e011c2dc822700ce021c1d782cb085e0fe4003888d069a15bc26a8327113a147c3c28b4d06f5019e11380470596001c03383670296096444e80a387e2028c1a881bb0a2a07ca0a5c36706ee0eac0a5823986ee0ff40448239096d019e11380470596001c446856f00ce070e251826080cf089c44684d5113a019c42b8007008e16e41748895069a0ee4203857f0882155c0e18923098612c40d184a705d90ee64b8827d12d90ed6203857f088225041d98bf885d30b2c0c2888d000e15bc02385b906ee117c0c8850680cf089c1748066875f11d473042e9808e0b2c003839f00d613541ad888d0f6625fc1b384a30271019e11380470596222c00382e909461b2c446865f08ea00ac44e859707e206ec3ce81f311a2019c22482bb0e8d0ba6174836711190ba600382bd8b720b2c2b783270bd61932023c1ad13a2011a10ec39f059615742b086bb08820af4446414383820ba2023c0d9000e0e9402381ad075e22741cf83b502a60fe410e888d07e202fc73b8003094e0bac14881430a11087610682270ffa026c1a9821d069e22541bb8946876b0ebc44e8a2d000e089c1d281ad09460b2c486800d11190ebe0038227074a128c16583a98b5a133212cc56b04b10e7625182c086f7071423e4047844e011c1cf837b00d5011e11383a509460b2c003839d113a28b4023888d0b2e) (ReplayFast.packedGroup 6 0x54a044c075002101e600280070b5a00442b581ad13a201d6113806f892a0b02032c0b504e901761e3887080a3101c11b404b87de00da018c4e903c6147a013c1a3054d007e003856b00d50016002801f049a07b412b826500ba01aa00fc031004e001424f800700ca01ac132801f00a2156c19e8319089a00e406d80a7095a13cc27a86210b56012c03787fb0536216c0e1806900ea18a4258407586aa252a037c0070c9a1ecc4a88a450a3e0c843fd80e100d22d9c25840658062009c002849f000e019402883fb0b5a15ac1d48b21094a069c0d488730fb6184202ec007004e15ac0188005093e0c6411d8981094e12b42e986ab0725014624f80568063009c0038005093e0b740d78981032601bc01885b900a201ac00f83f703221422028c0510062001c2dc806f000a06bc0c982dd05260b4c013849f0ad6017403a8453073a01a202ec0070326191402e809102160e3c244808d0142141c284894f06dd01d61fe8a9900f2124c1ea86650f961b342fe85d3098501be00281af03260b744c0829305a6009c3228007093e0ddc049843100a2042c018805d00d60fdc0be8621019201bc0698a2f090101be4c08a4f077e010a02ec5b900ea01a402e819300dd01d62b5839c80df11ac0da406d855e1052032c49f01b6037418a4051800a127c16e898101d5009e002802700a101760698a2e80a3127c02b84148097127c1fd4039889a05f2018c005035e127c07180c4804f00141698414803f15742b0801e8033101c24684b0802b02dc05e83ed1201004620b84211025001601c802701aa0014003801100620a740b0804b066a01441cf8149002a119c0448d210ec900561cf8161053a0d34533864b047608f412087b10f7a1d7c4a986b1160e0054114813f027601bc21a8019117900e60258027006200142058011000e00e403a806b00ba0e7c05a812500d901761cf829d0c961ecc03285610ade110442d805d10e901d614e80070ad60194544403980720012028c3a100d5012e0188011004e0a7406a8007000a102c02585b900ea05841d0806b073e0524028835308ce02242b08d1f01be1ecc5228e7a81130fc41cf844108e207cc12d84a70a050146035839f02c20a741a6864b15361ef411d823d0482254c3588b070bda0054161822500a2228c764810500dd01d60028123000a0044003803100960a74205864b0f6601942b781d710e901962dc897f09b6291473d81330895012e14e80d500960d4c233803900ca01ac0e9839f03120bdc16d824e80cb002418e865e80970a7406a864b0f7a254c358803902c22c1c2f68305002a0b1419c887510e6185c035858d073e05240108bd6804f00c40028007004e012c3fc83350b72100c032846700ea271c08682e3123202b42b0898680eb049405a842680cb009c003800500620cd42dc88010ade38b4027c0ad0f6627ac13a404b804e1f4c3ff80070062001420580110532012c027806b073e019403a835301be158404487fa80eb0a643e987ff100215bc716830b044a085c0b281590ecd019620587ff0fa60a64027806b073e049405a806500db0fc42d2833f02f211240f940658b7220042b7831704a21fea027c56b009d012e01384b5000900c6002803100b60212018c04b004e0014008800704f2016c40981530b7200c421783fd06ee0fb42d180b701220e7c6c18243082a01940b089a313c60b0c2498037055a08cc1c8403184f2009c00280110096016c0a98813120200c41928011000a012c003802700b6204c13c8153120200c4035806d00ea119c2cb83f101460d441be8415013a186c3a3844911a20cfc75b84a70836108c0838490813b119c04e40a38112105204ec003056902261f884070882034414680d709862b5c2d2407580b6240413c81530fe222cc40988c7069a01d40b080bd031e0b1416383450ac6353400981b7086e1da435880e70d3600841e2407582c202f459e87110e161bcc38f82fd047630dc037c137080e11042bf89410ccd01b60028065082900c605e80070b721fc44598243082a019409e81610e1e268c4f18305058a0b1c25287210e0a10fc1c580310dfe0a14307820280cb068c09280b5080604b202dc48f03dd012e002803f8672105201cc181016a0f4a013c00508d6108405989230806109c21480b11d2e0be4187810d0d0e13fc0dd40058022089c0038089004e00fc0678461000a0ddc22d8e4f000219142dc87d30ffe1fe40a9803900d60e7c1f8818900f2140c11d81570926278a01cc5b9000215ac0e3877b00de0e82002c011004e001c1138089000200fc06784610b720a24002806700b601ac1cf83f100ca15841a882c10072124c251804b00bd01961fc81c508820a7c0f9405b84b21fec17181a300b5001600080cf0c8a16e43e987ff0ff2054c04e87090f621ef43d9875f12a61c1c4bf834708ae1964110838b0e6601b409886ff000a16bc2df834900ca07a43b2403f800216e4409808f091e0dcc4438ced04861974230845d16160a243c7803f12da25c44a987f904fe09f417f40278112089c0c680750022001c05180cf00ce1a1c013806b073e02fc0aa82ce817f0d34079837a804f019c5c2802701e6046443a40a3817e01ac1cf80a3019e191400088bd10b61f844518e6b0c9602743de87b3015e21d44a9897f068e068c22b865904de))) (q (q (ReplayFast.packedGroup 6 0x11640b6402580560354035859702d2125c012840701561554260829910b211e436381d90f861f243e683d50d86087c3af877f06560d0c01f843701820f2c36940258ac2191c3d987bb1a221dfc19084e907aa0172009c027001a00140b48007004a004c2d88243005200cc03f82270d8e127403987cf0f96254c366830317d20b0c40082fb1232157c20240338066194c1134033848616c40b48497006624bc49c80710f02216c363807303b21f0c3e787cd07c61d7c4a9877f060600fc13d82c5061900ce24b82430b6205a42af8c050fc2228c36389d50f9e1f2c3e683e307b6254c366877f060633942ea803310b60a04043403384860b1c02240298be2095446383dd19a5004e0b4806b02fe06fc0cb808501ea16e4363849d0f9e1f243e689530d621e243bf8029011e054c58381d905ea2ce422b82c3097a0b5c2b18ccb0a3e004c0d3835f04d6039a014c5b90d8e1f243c481970052089c0598275034a0764290835d0a4900a62dc86c70f9212741938c7e804b009c0028169001a001c01480250b62090c007822705e20214409829700e5003e0008813001e365a012c35302d201ac0bf81bf02d6023c012808501ea08042dc86c7093a01cc12487cf0f961f3411e8241082a1e244a986eb0efe2c1c2f682c306ea00cc2038441009500ce3978033022a045c07c8099055a1a740f281a7036e1b02019c033006a07e419785248053009c0068005000e00a42d88049044e02cc2018cbb064209d436381a505c1012600680290486001400385b10be2009c0b4840b1cd2021445987f10a161b1c3e787cb0f9a254c366877f06060b0c1638045080e12dc25e89c8808b16c42af8c2c805300ac013800d000a01ac2cb8029044e2844059892306e226ac5a2810d03320ec44688b891c120654022854b0aa21022014c005000e00340bf85b9004e1b1c3e6877f0f921d5c3e789530f861d7c24e806b02d60d4c0b480a5082a00a4024840708820db44e481d9007e128425e803705860c0c731823d06d5012603585970056011430c805d0642103a022c17f01ea01ac2cb802b03c2116402287ed00aa01641568199023500a620a802b00d60124014892280931104028834b00920a3a014c027000a05a40bf8415005601ac05280f5009e094c468802900ca1fb4156809111ca03ba027c17f01ea01ac2cb802b008a013a03fc40b08c201c62b68c0480cb053c0a280ee80bb0e1c23183808053030c014404f892e165c01580f5121a1164136805500b211340cc81f3095a340c07783d5097a280405b828709c101165548458805300ac2cb81e103be234413682a30282051c0a280950c5212da011c92d091600a466a86b7078a008c630402981720392013c00d000a001c013804500d601940278028808f0fe403f40298b72011c02e83530102102c0148071053a1372038c5610b721d9450b811303521ecc24c83e709b100a605a840b0c8a101c22080710112054c2aa891900ce00a2044c4dd02de0fac3258a6705861ec411e824112321d7c3ec8863026a08a2040c227086612541fc82c100ce158403fc555123200a6014830080bb191402e80b500fe200442d829d04ea38540d284830eca027a03fc05d0c8a15bc7178a4512fe136c2258493064201fa02ec227019e1182023c5b90532130411380b5008e017404083ff08aa2d94214849307ca158408940818532192c3d887bd0f661c2c3af895312fe34945718581063e13943ff407187fe11541b487190851017640087e1114607f2023c5b90ade011a027c007000a0034013804500d601940578071044e100c02e804f000e0034013804500d602bc2dc80790ade2c24590404f800e00140068027008a01ac0328071044e02041b8846f009e26aa040c007001a009c03280af02a216e443a856f16120c5a038c5b9019e125426d87c913861c246b389c30eae125403886470a36103a03cc85b010202fa038c4070f1202bc2908071005615540a8885480e3216c49a8ae5017d0196022806b004e0034002800707460d843fe85b9044e125433287c913861e0c42b83f900ce01d42b086bb0aaa07144468029053e017a023c317034a0192022c005004e003400385b1008e011202ec37108de109c027c11f13e9011e003856b009e2e12022c2270ad616c40374027801a009c035817f01ea01740128227016a10540d184030202282402282a907fa0b9c0694045820218b415482ab05ca169c0f84027859600340028007004e021402e8045048616c4113843304460f843e787c908c2254c3c4800f05fe0b0c05489190c0609d2013c027008b02d40238272804f0b2c0068243000e16c400282270002017440987d304460f843e7846112a61c1c0078d8707860bfc182847702be0b0c20a832b0d7a009c0f2804480bb248c023c1a3082900fe63b84bf0869003602e800d00020cd4113403b800200fc113400d80ba00140038079066a004403581d302fe089c24a80890b5616dc006803b0aba15842b784410c3e0f54023880107ea14443fd816903d5011e02381690a2100360d6800d00e2054c40083f91cee0bac6af4071879239ac079820c801b1254006403b835a01ac0e9864f1b9201c402381810ff6084401d81ea80e3125432787b312a2315c0b48b2300e21442044c011044e05fc03580890ade11142608e6b0792) (ReplayFast.packedGroup 6 0x4007800480030124000400f800211ec009805100d6058c0198227082e006406c82430c8a05a400740518002160c318840d0cb500ce00080330093123c4434033800211ec009806b0012089c00084170b6a125433287c90eae160c02c802300e90006000863f038a259402b400d8152015a002c01300b2017c011804880030004002889f002601f447a4005801a001200cc5ab0b6a0192000c01b00260034002822700be016401180330642054c5098013000a089c054802304ee068c26780010ff5001602e805f00b2008c01983b700a2127c00380051462006415f4051888215fc1cf807907e2014403680cc803306bc00c40278d1a0fc40d080270c4901e6203805908820e7c117400d801a004c47a8079113e01f6000801b102501e6006803780e21052006c00d00be008c00d81530026089c02c864b143e01d2006c01b00be0164011803701ba017400985ab00e2127403e866500f2003203ec4c110f501e63e4875700e90176011805c804b00940354005846a001203bc2b7000901d61b1800480e71d7400240718a5a0012037c24b000901b61cd800480cf08ac002406583660012030c9f70009017e2bc800480bb1afc00240598a1e001202bc97b000901560ad800480a7067400240518e060012027c3d10009012e65080048093297c002404786760012022cda5000900f652e8004806f281c00240338a660012017c589000900ae2e28004805314dc002402786520012012c58b0009008e0d88004803f1644002401b934e0012009c9d300090036403829b10c1002606e83a6800f06b412b80e307f60c6c16981af03ea01dc03e820b0b420c8a002c00502ea0032002c0070026008c00f8009004a0012005c7830dca2002004c00d00160d040038023000a0374018841300d6007c2d8801b059a01bc023829b0f061ecc3dc8a4512fe1b3473d802700120f7410d82a10bf9009e0ed87e48047002c0068007002601ac2d88023004e00ac2068028805716c444380299026324c01540278046004c035800d004e1034014802b87be23d2014c0050d2a1f243ab800d0016101c00383e1118e10541b6802b05a60abc154842f012200bc5aa8037012e113c3b74027804e0032011c0450019006e0c5800c802700340058407000a104c220857f04ca18741d9835905760824261851300a62eac26840098c9e1ecc0b8897f002606a4004817307cd004e2dc8b20801700f40038561000a0094002803d000e0034014803300d616c42b08bc300261ee40d281a703521b34063800b01ba09bc03782cd016a008c43d400b800e1584002806b001a011c5e187b3148a39ec3d8896b00361eec3bf87bd0d621c2c14d800a808f03740378a1a807f099452085f504bd00ce2098033006100f6014800d000a00fc0358045007a103440986950f921d5c20a82af18063ac2022c0dd082a0b4c0f3403181ba00c41318981035e05dc18a403f801a104c01ec41505a6015a018c0dd06260c6c0c381ae80470acc16983f905be2b8407f8231130207ea005c06b000e158428f80050c8a0034179892d0916008c018812f02ba31844c0800b003a0d4c1ab859b16ea26d2018c2c90505002e01880e70932002a011c56107c2008a014c005005200f403580070b621584012800d000e03740238268807b00340038561000a00940c14029801a01b44914027860e1052009c5b91b5100360028013059600a444680070ade009c012800c8053004c1658027001a001400380290ad61a543e489c309bd00d63d98bc28053001c00982cb01b2009c006800500d600a401a80450b722532014c06b06a6001c00982cb1116009c0068005005600d4203844101560d2c44a80a50052089c2dc849d0cca0b043e187cf0f921f343af87070eae1dfc01f8411081e128428d803d09d2138c25e803700ca017c030863c807b055c0b3810f01de081c10280b7042a0c3201ac0130596009c0068005000e00ce2b080258b7200ca009c027001a00140038013004a00d42b58b33007a0ccc400403d8ad605a401e80490532012c42d8be90f4a270c372404b92320b0c4e04049848615ac591403d8c8a00f40798e6b074100d601280050026009c006800700d600d402485b9009501263938800806b00940028013000e009c0068049009e16e401a404f880e155448c806705d636c201ac007000a00340138013004a191401a8e6b009715bc0194035809615bc01a404b8fc2228c0fb80788093191401e856101e639ac2dc8035893a044a012c0050026001c3228027001a00942f885b10ad62ccc01a87ff0fa6142c363877b00ea1f2c3fc86cd138e139c188810c806b00942f880130c8a009c0068005000e00ac2858035080e1614024822701660dc423780ab168a26ac1d886a703320654041840903c215242614049809200d62b585b1006a089c059846f13e101262038169092e15ac4e0864705861eec3dc877f0d9a138c06584e6808f06946d440358ad616c40b48497178627046d487b10f661eec0d381a912d625443bf801b0242315c1ca84e30d3a04fc1ba4025800a004c0038027001a01ac01285b90c8a00d44a6804582a6019c02340358ac200ce24e82c0804b001c002800d004e004c0358029044e16e401240298056165c0598371022211bc5a289ab076223440cc819503c201541fa8e0906b2)) (q (ReplayFast.packedGroup 4 0x1ff444e80030402008c138800d002600241cf8041009e01ec0294003800a000444e80d9113e1ff400982270012003404d8003054a0b643b64003800a0fc43fe822701360e7c06c889f00ce008c03b83990126002c0018ad50a121b643d981570c9a03a407e801d0c1a0152005c005005e0e7c3a3803d11a2132425b4009800a1ff400982270012001407d400980460b42002c00507f20a4c148808b00ad001e2548490800b00dc00d800500e22152002c01f0012001403887fa800b000424f8bc30f6625fc01487b1000a0d3c03888730062001c09c8dd5094601a405d80268013001400580290f661eec1ee897f0efe002403186951821007e035802b000a00941328055003e35ac2ad401f8826099402a80330612007a019c0050f2a09ca015c00100d600a42b486470f6225ac0008413000a008c012803e805300140388874804f00b443e401f84ca127c00281af07ee01cc311804d02f5003e03780470051001600980370002003c24f8069000a00d400484a312fe04e40ba400580d6003c1988003001e0fc4002849f001200e4198877d0056010c284845109a5003e00d8071082a01c43fd80090026007c0118a3100e21274007838d004e01ac02281c107f22372013c0010aca1ea200cc5ab0051003e43d87bf10a9001601780268003) (q (ReplayFast.packedGroup 3 0x140058023004a2474033800f0802004c0498007001a09dc00c8109021900660058023004a2474033800f0802004c0498103000d00260048013800a004c113800b0006005c047800d0b6a088c3e4875700ae025c5aa4011800a002c07a8152801b001400580110076000a005c00500321914005802302a609c402b800d021a022c1cb40198016008c1388003053a395a005c0050016192c3d9897f0026089c011800d094604e43aa8665004a0c8400c400b8c961ecc00983a5000a000c00b822715aa025c08e4003800a036444f80030026089c005800d000215942da839c8017008c22182708013119c0254003800a) (ReplayFast.packedGroup 2 0x6c001800b0026000400b881306e6123c03040018026002c000805b10250006009805b015a00040058009118e00142b38003001a090c009834f005a240400888b30fe2021401180151a9a04a413b81b7000e0b1c20a81a302c22da401082d4800f25a40014005815a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h59 h61 h62 h64 h73 h84 h90 h92 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3948,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1098 u30 30),(R u121 Z2096 121),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4059 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1363 u25 25) u59 59),Z2273,Z3298⟩,⟨⟨(R u73 Z631 73),Z4144,(R u73 Z631 73),(R u73 Z631 73)⟩,(R (R Z1629 u30 30) u64 64),Z2479,Z3525⟩,⟨Z795,Z1867,Z2681,Z3763⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,(R u7 Z1146 7),Z2158,Z2909⟩,⟨⟨(R (R Z465 u9 9) u26 26),(R Z4078 u63 63),(R (R Z465 u9 9) u26 26),(R (R Z465 u9 9) u26 26)⟩,Z1475,Z2347,Z3324⟩,⟨⟨Z696,(R Z4166 u63 63),Z696,Z696⟩,Z1712,(R (R Z2563 u49 49) u58 58),Z3615⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R u101 Z2736 101),Z3826⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4006,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1196,Z2203,(R u121 Z3041 121)⟩,⟨⟨(R Z514 u9 9),Z4108,(R Z514 u9 9),(R Z514 u9 9)⟩,(R Z1550 u126 126),(R (R Z2406 u45 45) u63 63),Z3382⟩,⟨(R u71 Z733 71),(R (R Z1763 u66 66) u97 97),(R (R Z2618 u49 49) u59 59),Z3661⟩,⟨(R u84 Z948 84),Z1957,Z2780,Z3868⟩⟩,⟨⟨⟨Z334,Z4041,Z334,Z334⟩,Z1224,Z2257,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z568 u44 44),Z4125,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1591,(R Z2457 u44 44),Z3439⟩,⟨Z770,Z1834,Z2649,Z3718⟩,⟨(R (R u84 Z1021 84) u92 92),Z2030,Z2839,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1120,(R u121 (R u73 Z2109 73) 121),Z2887⟩,⟨⟨Z386,(R (R Z4064 u29 29) u63 63),Z386,Z386⟩,Z1384,(R u101 Z2311 101),Z3308⟩,⟨⟨(R u73 Z644 73),Z4149,(R u73 Z644 73),(R u73 Z644 73)⟩,Z1635,Z2485,Z3545⟩,⟨Z799,(R u37 Z1873 37),Z2685,Z3778⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3972,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1161 71),(R Z2167 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4087,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R (R Z1496 u89 89) u125 125),Z2356,Z3331⟩,⟨Z700,Z1728,Z2577,Z3619⟩,⟨Z883,(R u37 Z1912 37),(R Z2748 u125 125),Z3830⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4010,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1205 u20 20),Z2218,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z525,(R Z4113 u63 63),Z525,Z525⟩,(R (R Z1577 u29 29) u63 63),Z2414,Z3388⟩,⟨(R u71 Z742 71),Z1788,Z2633,Z3668⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1973 7) 37),Z2795,Z3876⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1228,Z2261,Z3246⟩,⟨⟨(R Z572 u44 44),(R Z4131 u63 63),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1597,(R (R Z2461 u44 44) u64 64),Z3454⟩,⟨Z774,(R Z1844 u44 44),Z2655,Z3724⟩,⟨(R (R (R Z1049 u5 5) u29 29) u53 53),Z2035,Z2850,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2894⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4069,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R Z1390 u89 89) u92 92),(R Z2325 u125 125),(R Z3312 u126 126)⟩,⟨⟨Z670,Z4154,Z670,Z670⟩,(R Z1653 u92 92),(R u121 Z2519 121),Z3578⟩,⟨Z803,(R u101 Z1892 101),(R u84 Z2689 84),Z3784⟩⟩,⟨⟨⟨Z261,Z3976,Z261,Z261⟩,(R u71 Z1169 71),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,Z1528,Z2368,Z3339⟩,⟨(R u7 Z710 7),Z1735,(R Z2589 u122 122),Z3644⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 Z1933 101),Z2766,Z3858⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4014,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1213 84),Z2222,Z3083⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,Z1582,Z2430,Z3415⟩,⟨(R u71 Z749 71),(R (R Z1817 u67 67) u97 97),Z2640,Z3696⟩,⟨(R u84 Z1003 84),(R u101 (R u71 Z1999 71) 101),(R Z2805 u126 126),Z3881⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4050 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2265,(R Z3258 u125 125)⟩,⟨⟨(R Z595 u92 92),Z4135,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1605,Z2465,Z3477⟩,⟨Z778,Z1849,Z2664,Z3752⟩,⟨(R (R Z1072 u69 69) u81 81),Z2054,Z2859,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2148,Z2905⟩,⟨⟨Z451,Z4073,Z451,Z451⟩,Z1401,(R u62 Z2343 62),Z3318⟩,⟨⟨Z681,Z4159,Z681,Z681⟩,(R Z1657 u92 92),Z2553,Z3610⟩,⟨Z808,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u84 Z2693 84),Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4001 u29 29),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1175 71),(R (R Z2195 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,Z1534,(R Z2379 u126 126),Z3359⟩,⟨(R u7 Z720 7),Z1752,Z2594,Z3654⟩,⟨Z935,(R u101 Z1938 101),(R u62 Z2771 62),Z3862⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4036,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1220 84),Z2253,(R Z3099 u122 122)⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,Z1586,Z2439,Z3433⟩,⟨Z761,Z1824,Z2644,Z3712⟩,⟨(R (R u84 Z1017 84) u92 92),Z2023,(R (R Z2832 u53 53) u63 63),Z3905⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4055 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1341,Z2269,(R Z3263 u125 125)⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,Z1614,Z2473,Z3501⟩,⟨Z788,Z1859,(R u84 Z2677 84),Z3758⟩,⟨Z1088,Z2059,Z2871,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3949,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R Z1100 u30 30),(R u121 (R u73 Z2100 73) 121),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4060 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1364 u25 25) u59 59),Z2274,Z3299⟩,⟨⟨(R u73 Z632 73),(R Z4146 u63 63),(R u73 Z632 73),(R u73 Z632 73)⟩,(R (R Z1630 u30 30) u64 64),Z2482,Z3527⟩,⟨Z796,Z1868,(R u84 Z2682 84),Z3764⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3969,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1148 7),Z2161,Z2910⟩,⟨⟨(R u73 Z467 73),Z4079,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1476,(R u62 Z2348 62),Z3325⟩,⟨Z697,Z1723,(R (R Z2565 u49 49) u58 58),Z3616⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1909 37),(R u101 Z2738 101),Z3827⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4007,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1197,Z2205,Z3050⟩,⟨⟨(R u73 Z520 73),Z4109,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1553,(R (R Z2408 u45 45) u63 63),Z3384⟩,⟨(R u71 Z736 71),Z1765,(R Z2619 u59 59),Z3663⟩,⟨(R u84 Z950 84),Z1958,Z2783,Z3873⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1225 84),Z2258,(R u62 (R u61 Z3166 61) 62)⟩,⟨⟨(R Z569 u44 44),Z4126,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1592,(R (R Z2458 u44 44) u64 64),Z3449⟩,⟨Z771,(R Z1839 u44 44),Z2650,Z3719⟩,⟨(R (R u84 Z1022 84) u92 92),Z2031,Z2841,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1123,Z2117,Z2888⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z4065,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1386,(R u101 Z2313 101),Z3309⟩,⟨⟨(R Z649 u69 69),Z4150,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1636,Z2486,Z3572⟩,⟨Z800,(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),(R u84 Z2686 84),Z3780⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3973,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1163 71),(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u73 Z473 73),Z4089,(R u73 Z473 73),(R u73 Z473 73)⟩,(R (R Z1498 u89 89) u125 125),Z2359,Z3333⟩,⟨Z701,Z1729,Z2583,Z3620⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1914 37),Z2753,Z3831⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4011,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u84 Z1209 84),Z2219,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R (R Z1579 u29 29) u63 63),Z2418,Z3390⟩,⟨(R u71 Z745 71),Z1799,Z2636,Z3670⟩,⟨(R u84 Z999 84),(R u37 (R u7 Z1974 7) 37),(R Z2801 u126 126),Z3877⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4046,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1232,Z2262,Z3247⟩,⟨⟨Z583,Z4132,Z583,Z583⟩,Z1598,Z2462,Z3458⟩,⟨Z775,Z1845,Z2658,Z3745⟩,⟨Z1051,Z2049,Z2855,Z3927⟩⟩⟩,⟨⟨⟨⟨Z61,Z3957,Z61,Z61⟩,Z1129,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2896⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4070,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R (R Z1391 u89 89) u92 92),Z2329,(R Z3313 u126 126)⟩,⟨⟨(R Z675 u30 30),Z4155,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1654 u92 92),(R u121 Z2525 121),Z3579⟩,⟨Z804,(R u101 Z1895 101),Z2690,Z3786⟩⟩,⟨⟨⟨Z264,Z3977,Z264,Z264⟩,(R u71 Z1171 71),(R (R Z2192 u41 41) u44 44),(R u121 Z3028 121)⟩,⟨⟨(R u90 Z482 90),Z4097,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1529,Z2370,Z3341⟩,⟨(R u7 Z713 7),Z1737,(R Z2591 u122 122),Z3645⟩,⟨(R u90 Z908 90),(R u101 Z1934 101),(R u62 Z2767 62),Z3859⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4016 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1215 84),Z2250,Z3084⟩,⟨⟨(R Z544 u67 67),Z4118,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1583,Z2432,Z3424⟩,⟨(R u71 Z751 71),Z1818,Z2641,Z3707⟩,⟨(R u84 Z1006 84),(R u101 (R u71 Z2000 71) 101),Z2806,Z3895⟩⟩,⟨⟨⟨Z360,(R Z4051 u29 29),Z360,Z360⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2266,(R Z3259 u125 125)⟩,⟨⟨(R Z596 u92 92),Z4136,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1606,Z2468,Z3483⟩,⟨Z780,Z1853,Z2674,Z3754⟩,⟨(R (R Z1075 u69 69) u81 81),Z2055,Z2862,(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3964 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2152,Z2906⟩,⟨⟨Z453,Z4074,Z453,Z453⟩,Z1404,Z2344,Z3319⟩,⟨⟨Z686,(R Z4161 u63 63),Z686,Z686⟩,(R Z1658 u92 92),Z2557,Z3612⟩,⟨Z809,Z1905,Z2694,Z3820⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,Z1182,(R (R Z2196 u41 41) u59 59),(R u121 Z3038 121)⟩,⟨⟨Z500,Z4105,Z500,Z500⟩,(R u90 Z1537 90),(R Z2380 u126 126),Z3372⟩,⟨(R u7 Z722 7),Z1755,Z2604,Z3656⟩,⟨(R Z938 u20 20),(R u101 Z1939 101),Z2772,Z3863⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4038,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1221 84),Z2254,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z549,Z4122,Z549,Z549⟩,Z1588,Z2444,Z3434⟩,⟨Z764,Z1825,Z2645,Z3713⟩,⟨(R (R u84 Z1018 84) u92 92),Z2025,Z2833,(R Z3907 u29 29)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4056 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1347,Z2270,Z3295⟩,⟨⟨(R (R (R (R Z625 u5 5) u9 9) u29 29) u45 45),Z4141,(R (R (R (R Z625 u5 5) u9 9) u29 29) u45 45),(R (R (R (R Z625 u5 5) u9 9) u29 29) u45 45)⟩,Z1623,Z2474,Z3505⟩,⟨Z790,Z1862,Z2678,Z3759⟩,⟨Z1089,Z2060,Z2875,(R Z3944 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1101 u30 30),(R u121 Z2102 121),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4061 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2304 101),Z3300⟩,⟨⟨Z635,Z4147,Z635,Z635⟩,(R (R Z1632 u30 30) u64 64),Z2483,Z3528⟩,⟨Z797,Z1869,(R u84 Z2683 84),Z3775⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3970,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1149 7),(R Z2164 u122 122),Z2911⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4082,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R Z1494 u89 89),(R u62 Z2349 62),Z3327⟩,⟨Z698,Z1724,(R (R Z2566 u49 49) u58 58),Z3617⟩,⟨Z864,(R u37 Z1910 37),(R u101 Z2742 101),Z3828⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4008,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1198,Z2213,Z3052⟩,⟨⟨(R u73 Z522 73),Z4110,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1558,Z2411,Z3385⟩,⟨(R u71 Z739 71),Z1773,Z2630,Z3665⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1962 7) 37),Z2791,Z3874⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4043,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1226 84),Z2259,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z570 u44 44),Z4127,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1594,(R Z2459 u64 64),Z3451⟩,⟨Z772,(R Z1842 u44 44),Z2652,Z3721⟩,⟨Z1023,Z2033,Z2843,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3954,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1124,Z2135,Z2889⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4067,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2317 101),Z3310⟩,⟨⟨Z652,(R Z4152 u63 63),Z652,Z652⟩,Z1647,Z2487,Z3574⟩,⟨Z801,(R u101 Z1889 101),Z2687,Z3782⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3974,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1165 71),(R Z2169 u122 122),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4091,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R (R Z1499 u89 89) u125 125),Z2362,Z3337⟩,⟨Z703,Z1732,Z2586,Z3633⟩,⟨(R u90 (R u84 Z901 84) 90),(R u37 Z1915 37),(R u62 Z2764 62),Z3832⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4012,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1210,Z2220,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u73 Z531 73),Z4115,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1580,Z2420,Z3397⟩,⟨(R u71 Z746 71),(R (R Z1813 u67 67) u97 97),Z2637,Z3689⟩,⟨(R u84 Z1000 84),(R u101 (R u71 Z1988 71) 101),(R Z2803 u126 126),Z3878⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4047,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 Z1331 90),Z2263,Z3255⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,Z1600,Z2463,Z3469⟩,⟨Z776,Z1846,Z2659,Z3746⟩,⟨Z1058,Z2051,Z2856,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3959 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),(R (R Z2142 u41 41) u58 58),Z2897⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4071,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R Z1393 u89 89),(R u62 Z2341 62),(R Z3314 u126 126)⟩,⟨⟨(R Z676 u30 30),(R Z4157 u63 63),(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1655 u92 92),(R (R Z2537 u81 81) u97 97),Z3582⟩,⟨Z805,(R u101 Z1896 101),(R u84 Z2691 84),Z3789⟩⟩,⟨⟨⟨Z267,(R Z3979 u63 63),Z267,Z267⟩,(R u71 Z1172 71),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3029 121)⟩,⟨⟨(R u90 Z485 90),(R Z4101 u63 63),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1531 90),Z2373,Z3351⟩,⟨(R u7 Z714 7),Z1749,(R Z2592 u122 122),Z3652⟩,⟨Z917,(R u101 Z1936 101),(R u62 Z2768 62),Z3860⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4034 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,Z2251,Z3086⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,Z1584,Z2435,Z3425⟩,⟨Z754,Z1819,Z2642,Z3708⟩,⟨(R u84 Z1008 84),Z2011,Z2813,Z3897⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4053 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2267,(R Z3260 u125 125)⟩,⟨⟨(R Z597 u92 92),Z4137,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1611,Z2470,Z3491⟩,⟨Z785,Z1855,Z2675,Z3756⟩,⟨Z1076,Z2056,Z2863,Z3939⟩⟩⟩,⟨⟨⟨⟨Z141,Z3965,Z141,Z141⟩,(R u7 Z1143 7),Z2154,Z2907⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1413,(R u62 Z2345 62),Z3321⟩,⟨⟨Z688,Z4162,Z688,Z688⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3613⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨Z288,Z4003,Z288,Z288⟩,Z1184,Z2200,(R u121 Z3039 121)⟩,⟨⟨Z503,Z4106,Z503,Z503⟩,(R u90 Z1538 90),Z2382,Z3373⟩,⟨(R u7 Z723 7),(R (R Z1760 u66 66) u97 97),(R (R Z2615 u49 49) u59 59),Z3658⟩,⟨(R Z940 u20 20),(R u101 Z1940 101),(R u62 Z2773 62),Z3864⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1222,Z2255,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,Z1589,Z2450,Z3436⟩,⟨Z765,Z1830,Z2647,Z3715⟩,⟨(R u84 Z1019 84),Z2028,Z2834,Z3909⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4057 u29 29),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1349,Z2271,Z3296⟩,⟨⟨(R u73 Z626 73),Z4142,(R u73 Z626 73),(R u73 Z626 73)⟩,(R Z1627 u30 30),Z2476,Z3519⟩,⟨Z791,Z1865,Z2679,Z3760⟩,⟨Z1092,Z2061,(R Z2880 u64 64),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1102 u30 30),(R u121 (R u73 Z2106 73) 121),Z2886⟩,⟨⟨(R u71 Z370 71),(R Z4062 u29 29),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2307 101),Z3307⟩,⟨⟨Z641,Z4148,Z641,Z641⟩,Z1634,Z2484,Z3534⟩,⟨Z798,Z1870,Z2684,Z3776⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u71 Z1158 71),(R Z2166 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u73 Z470 73),Z4085,(R u73 Z470 73),(R u73 Z470 73)⟩,(R (R Z1495 u89 89) u125 125),(R Z2351 u45 45),Z3328⟩,⟨Z699,Z1726,(R Z2567 u58 58),Z3618⟩,⟨Z871,(R u37 Z1911 37),(R u101 Z2745 101),Z3829⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4009,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1202,Z2217,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u73 Z523 73),Z4111,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1559,Z2412,Z3386⟩,⟨(R u71 Z740 71),Z1787,Z2632,Z3666⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 (R u7 Z1971 7) 37),Z2792,Z3875⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4044,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1227 84),Z2260,Z3245⟩,⟨⟨(R Z571 u44 44),(R Z4130 u63 63),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1595,(R (R Z2460 u44 44) u64 64),Z3452⟩,⟨Z773,(R Z1843 u44 44),Z2653,Z3722⟩,⟨Z1024,Z2034,Z2847,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3955,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1125,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2890⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z4068,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R (R Z1389 u89 89) u92 92),(R u101 Z2320 101),(R Z3311 u126 126)⟩,⟨⟨Z663,Z4153,Z663,Z663⟩,Z1652,(R u121 Z2516 121),Z3575⟩,⟨Z802,(R u101 Z1891 101),(R u84 Z2688 84),Z3783⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,(R u71 Z1167 71),Z2170,(R u121 Z3026 121)⟩,⟨⟨(R u90 Z478 90),Z4093,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1527 90),Z2366,Z3338⟩,⟨Z705,Z1734,(R Z2588 u122 122),Z3635⟩,⟨(R u84 Z903 84),(R u101 Z1932 101),Z2765,Z3854⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4013,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1212,Z2221,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u73 Z535 73),Z4116,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1581,Z2427,Z3413⟩,⟨(R u71 Z748 71),(R (R Z1814 u67 67) u97 97),Z2639,Z3690⟩,⟨(R u84 Z1002 84),(R u101 (R u71 Z1997 71) 101),(R Z2804 u126 126),Z3879⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4049 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2264,Z3257⟩,⟨⟨(R Z593 u92 92),Z4134,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1603,Z2464,Z3472⟩,⟨Z777,Z1848,Z2661,Z3750⟩,⟨(R (R Z1070 u69 69) u81 81),Z2053,Z2858,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),Z2900⟩,⟨⟨Z440,Z4072,Z440,Z440⟩,Z1400,Z2342,(R Z3316 u126 126)⟩,⟨⟨(R Z678 u30 30),Z4158,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1656,Z2541,Z3608⟩,⟨Z806,(R u101 Z1901 101),(R u84 Z2692 84),Z3791⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4000,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R u90 Z1532 90),(R Z2376 u126 126),Z3352⟩,⟨(R u7 Z719 7),Z1750,(R Z2593 u122 122),Z3653⟩,⟨Z932,(R u101 Z1937 101),(R u62 Z2770 62),Z3861⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4035,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1219 84),Z2252,Z3095⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,Z1585,Z2437,Z3432⟩,⟨Z758,Z1822,Z2643,Z3710⟩,⟨(R u84 Z1012 84),Z2022,(R (R Z2830 u53 53) u63 63),Z3901⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4054 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2268,(R Z3261 u125 125)⟩,⟨⟨(R Z598 u92 92),(R Z4139 u63 63),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1612,Z2472,Z3500⟩,⟨Z787,Z1858,Z2676,Z3757⟩,⟨Z1080,Z2057,Z2865,Z3941⟩⟩⟩,⟨⟨⟨⟨Z156,Z3966,Z156,Z156⟩,(R u7 Z1145 7),Z2156,Z2908⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z4076,(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,(R (R Z1418 u20 20) u26 26),(R u62 Z2346 62),Z3322⟩,⟨⟨Z694,(R Z4164 u63 63),Z694,Z694⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u49 49) u58 58),Z3614⟩,⟨(R u1 Z817 1),(R u37 Z1907 37),(R u101 Z2732 101),Z3824⟩⟩,⟨⟨⟨Z289,Z4005,Z289,Z289⟩,Z1191,Z2201,(R u121 Z3040 121)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u90 Z1543 90),Z2389,Z3380⟩,⟨(R u7 Z725 7),(R (R Z1761 u66 66) u97 97),(R (R Z2616 u49 49) u59 59),Z3660⟩,⟨(R Z942 u20 20),(R u101 Z1941 101),(R Z2776 u53 53),Z3866⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4040,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1223,Z2256,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1590,(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨Z768,Z1831,Z2648,Z3716⟩,⟨(R (R u84 Z1020 84) u92 92),Z2029,Z2837,Z3911⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4058 u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1358,Z2272,Z3297⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,(R (R Z1628 u30 30) u64 64),Z2477,Z3524⟩,⟨Z794,Z1866,(R u84 Z2680 84),Z3762⟩,⟨(R Z1097 u30 30),(R u121 Z2093 121),(R Z2881 u64 64),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
