import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2373647 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244381) (lf 286725) (lf 286725)) (lf 29140078338083) (lf 4362592315) (lf 15638241449)) (node (node (lf 86321394720901) (lf 11543830572) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 1044953874766020744) (lf 679987)) (node (node (lf 46731190509573) (lf 102266661453876) (lf 46731190509573) (lf 46731190509573)) (lf 3288719401) (lf 118761551708308) (lf 141304157438144)) (node (node (lf 1302559) (lf 16644833376) (lf 1302559) (lf 1302559)) (lf 16644571304) (lf 1843297) (lf 3424553))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 106115691405471) (lf 7315742765)) (node (node (lf 1302663) (lf 1884167) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 6241755205) (lf 17249018103)) (node (node (lf 2080563219) (lf 13893058618) (lf 2080563219) (lf 2080563219)) (lf 106114751766697) (lf 6510288981) (lf 3514795)) (node (lf 12819095707) (lf 35738222026805) (lf 1859683) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (lf 8412526037914533249156) (lf 9445602264933595480224) (lf 139104127590573)) (node (node (lf 9731940489) (lf 123155772080156) (lf 9731940489) (lf 9731940489)) (lf 130304007577765) (lf 1827023) (lf 16980599003)) (node (node (lf 1261056276323008520) (lf 138551351017536) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 12148170899) (lf 104576584825608357357961242) (lf 3375377)) (node (lf 6509830161) (lf 33538661785629) (lf 57731139018789) (lf 3277117))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 22542605918217) (lf 14295867589) (lf 7449976881)) (node (node (lf 10403111059) (lf 15436415016) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 1794259) (lf 1153060609606910140)) (node (node (lf 981871590655615122) (lf 15033172047) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685058197) (lf 68725987057693) (lf 3391773)) (node (lf 6644080675) (lf 139100906021021) (lf 9076870068535266394278) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3244383) (lf 548899) (lf 548899)) (lf 55528357437477) (lf 4362592287) (lf 7315742763)) (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 1695949) (lf 2023635)) (node (node (lf 117108525670547) (lf 12080242740) (lf 117108525670547) (lf 117108525670547)) (lf 3288703017) (lf 14564352199) (lf 3195139)) (node (node (lf 2080595991) (lf 138553766936676) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665754) (lf 12986944728738600517712) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 1441187619047702576) (lf 7315693645)) (node (node (lf 1695919) (lf 16912449543) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 7315496973) (lf 16712016089)) (node (node (lf 86871553228934) (lf 15436562490) (lf 86871553228934) (lf 86871553228934)) (lf 1466419) (lf 1843417) (lf 3227913)) (node (lf 14966841503) (lf 33539064504365) (lf 13060772240729089523746) (lf 3408183))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (lf 2751782947) (lf 811075) (lf 1135037413930598572)) (node (node (lf 14026940553) (lf 138548935098396) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 6510223377) (lf 1135045110511911098)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 1126021967331868826) (lf 3391763)) (node (lf 123705863954589) (lf 95509714830349899919687724) (lf 13134550210374361710628) (lf 3375425))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 57727112224777) (lf 14295801989) (lf 7315529777)) (node (node (lf 3556941843) (lf 102266124582956) (lf 3556941843) (lf 3556941843)) (lf 12819243183) (lf 51133264076883) (lf 8255299679)) (node (node (lf 85837127663781805736280084) (lf 1884239) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3422871575) (lf 105180088500219139439820828) (lf 3440927)) (node (lf 87650737709102135901454371) (lf 106115557073053) (lf 9076870067985174806694) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 4228341807) (lf 16040960235)) (node (node (lf 253969) (lf 1597575) (lf 253969) (lf 253969)) (lf 58827831861283) (lf 1925315) (lf 2056371)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 35737416572945) (lf 14966907031) (lf 3285391)) (node (lf 6375596055) (lf 138001260044443) (lf 141302345490641) (lf 3391789))) (node (node (node (lf 78582687194285503361908741) (lf 3359083) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130181) (lf 12953575601) (lf 7315497005)) (node (node (lf 5435957261) (lf 98966515908636) (lf 5435957261) (lf 5435957261)) (lf 90673421238059478307651620) (lf 15906480325) (lf 8389615723)) (node (node (lf 5972959255) (lf 13087801408) (lf 5972959255) (lf 5972959255)) (lf 3557187603) (lf 136904298930389) (lf 3260685)) (node (lf 6509830175) (lf 68723570860077) (lf 15504007331) (lf 3522871))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 1859779) (lf 909419)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 1008921229322190992) (lf 1711436586065559612)) (node (node (lf 10404369013426501156891) (lf 1884227) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387141674136125460) (lf 68725718605909) (lf 3424537)) (node (lf 123708011454621) (lf 106115557187757) (lf 1062977070778040484) (lf 3506497))) (node (node (node (lf 24740957888517) (lf 3473791) (lf 24740957888517) (lf 24740957888517)) (lf 10920940888539839889416) (lf 125908377182341) (lf 1657385143260282928)) (node (node (lf 46732801122323) (lf 11543371820) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 51133264076821) (lf 210014909087806)) (node (node (lf 86322065875085) (lf 16913129596) (lf 86322065875085) (lf 86322065875085)) (lf 170427658059798) (lf 6510338079) (lf 3178789)) (node (lf 15235063971) (lf 139100905971885) (lf 136904835916005) (lf 3277139)))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 4228341791) (lf 9224444023324234498218)) (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (lf 10994736881380318601250) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 954862087519248530) (lf 105565599039546) (lf 954862087519248530) (lf 954862087519248530)) (lf 91880723694654925561987088) (lf 1108004269683425430) (lf 3416479)) (node (lf 10805829783) (lf 9224227824150619963546) (lf 1153045214564909216) (lf 3244337))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 17248559293) (lf 139104127639781)) (node (node (lf 3288604689) (lf 13087506460) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 778319) (lf 1007707)) (node (node (lf 1261025489326342152) (lf 123158187999296) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 3959840803) (lf 6376104027) (lf 3244303)) (node (lf 6509830173) (lf 68723839311925) (lf 57731139264581) (lf 3506491))) (node (node (node (lf 1140924421) (lf 3219847) (lf 1140924421) (lf 1140924421)) (lf 1035920284480454790) (lf 55530505150469) (lf 131407344877774)) (node (node (lf 82814444134824463330082835) (lf 13892911144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3154468903) (lf 12470404363979179180050) (lf 141304224768189)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 12148170917) (lf 68725987057749) (lf 3195163)) (node (lf 1008911880453062800) (lf 103916399665309) (lf 128108608643271) (lf 3342661))) (node (node (node (lf 9887652997286160605188) (lf 10470088732) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11879653543) (lf 1044953874766020804) (lf 1007699)) (node (node (lf 3556941829) (lf 125355869110316) (lf 3556941829) (lf 3556941829)) (lf 8781505959783715651750) (lf 12544182333624451366932) (lf 141304224751809)) (node (node (lf 846764701413228692) (lf 16644735060) (lf 846764701413228692) (lf 846764701413228692)) (lf 16711590057) (lf 123710025195679) (lf 3260711)) (node (lf 1351717) (lf 9298023808194401697964) (lf 136904835915945) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (lf 55528894275619) (lf 35738356244511) (lf 16712016041)) (node (node (lf 95118293082253) (lf 12080021511) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 1044953874766004360) (lf 1666398938913718322)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 4362477615) (lf 972894631594852500) (lf 141303889002688)) (node (node (lf 2214846487) (lf 138553498501216) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 53332690051153) (lf 3457321))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (lf 125905692565667) (lf 105565935485086) (lf 68726792478821)) (node (node (lf 1433735) (lf 1884295) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 7315497029) (lf 141303956185305)) (node (node (lf 188435) (lf 116560715481146) (lf 188435) (lf 188435)) (lf 97318390276241) (lf 15101272277) (lf 3547567)) (node (lf 14966579355) (lf 35738222026797) (lf 7181475939) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 1597507) (lf 130307497500845)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (lf 130304812884133) (lf 1958095) (lf 16980598971)) (node (node (lf 1269787) (lf 1695939) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 14967070931) (lf 3457297)) (node (lf 6510092321) (lf 68723570810925) (lf 59930162274341) (lf 3309885))) (node (node (node (lf 11342520453) (lf 3473789) (lf 11342520453) (lf 11342520453)) (lf 57727112241189) (lf 15369609413) (lf 7449944145)) (node (node (lf 12013723795) (lf 16644374568) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 1728659) (lf 140754468946108)) (node (node (lf 981886983952621714) (lf 15034081376) (lf 981886983952621714) (lf 981886983952621714)) (lf 12148056213) (lf 68725718556749) (lf 3440925)) (node (lf 2886000675) (lf 106115557138605) (lf 8781695141208057757862) (lf 3293515)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277151) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 532543) (lf 7449960547)) (node (node (lf 918820095555379332) (lf 12885426183) (lf 918820095555379332) (lf 918820095555379332)) (lf 58826892337187) (lf 1794253) (lf 2023603)) (node (node (lf 117110136283283) (lf 13893009460) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 14967005383) (lf 3227907)) (node (node (lf 4228112411) (lf 2031846) (lf 4228112411) (lf 4228112411)) (lf 94905178124557991190806554) (lf 12986944728738600517664) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3506533) (lf 4630618117) (lf 4630618117)) (lf 125905692598437) (lf 1441187619047702560) (lf 7315693613)) (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 100344827939109294114897932) (lf 1153058410315186392)) (node (node (lf 2214780949) (lf 16644522042) (lf 2214780949) (lf 2214780949)) (lf 434227) (lf 16711950553) (lf 3326217)) (node (lf 1318945) (lf 33539064504349) (lf 15504023779) (lf 3424567))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (lf 3154452519) (lf 1614019) (lf 1067481769849749676)) (node (node (lf 11879587985) (lf 94569274638376) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486540) (lf 12396644407632502292496) (lf 2072701)) (node (node (lf 32437673615379) (lf 15033983072) (lf 32437673615379) (lf 32437673615379)) (lf 33538661720085) (lf 53332555817045) (lf 3490067)) (node (lf 123708011454623) (lf 95509714830349899919622172) (lf 13134568224772871192612) (lf 3408193))) (node (node (node (lf 24740152582149) (lf 3383707) (lf 24740152582149) (lf 24740152582149)) (lf 10920688686960707141640) (lf 15369543813) (lf 7047094321)) (node (node (lf 5704425491) (lf 105564659515436) (lf 5704425491) (lf 5704425491)) (lf 16040468655) (lf 51132995625029) (lf 8255299647)) (node (node (lf 85837127663781805736230924) (lf 2031695) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228177943) (lf 105181121531399715726917660) (lf 3522847)) (node (lf 11208532131) (lf 139101174472877) (lf 1908841) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 4228341791) (lf 15906726115)) (node (node (lf 385041) (lf 1695879) (lf 385041) (lf 385041)) (lf 10994520702001000833058) (lf 1925339) (lf 1859795)) (node (node (lf 117110136283269) (lf 15436513332) (lf 117110136283269) (lf 117110136283269)) (lf 4362477609) (lf 1108007568621060294) (lf 3293443)) (node (lf 6375858207) (lf 7010609527555859234970) (lf 141302345490593) (lf 3440941))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 12953575585) (lf 68726792429645)) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651596) (lf 13758931085) (lf 8389615707)) (node (node (lf 5972877321) (lf 12885549120) (lf 5972877321) (lf 5972877321)) (lf 483379) (lf 16711885013) (lf 3326221)) (node (lf 53330676293663) (lf 68723570860061) (lf 15772442787) (lf 3359035))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 1613893) (lf 7449960495)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 1728595) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148690) (lf 1884355) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387137825643986964) (lf 51133398294557) (lf 3473689)) (node (lf 123708011454609) (lf 106115557187741) (lf 1044961022799544484) (lf 3522881))) (node (node (node (lf 42333143932933) (lf 3506559) (lf 42333143932933) (lf 42333143932933)) (lf 10920940892388331929608) (lf 8412670172895966150788) (lf 1657385142991847472)) (node (node (lf 1946329093) (lf 13892943916) (lf 1946329093) (lf 1946329093)) (lf 12819226791) (lf 51132995510293) (lf 210014908956734)) (node (node (lf 103914386186389) (lf 123159530176596) (lf 103914386186389) (lf 103914386186389)) (lf 170428463366166) (lf 6376087583) (lf 3309861)) (node (lf 11476983971) (lf 139100905971869) (lf 15638257893) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 516143) (lf 1941613)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 6241787981) (lf 16712130791)) (node (node (lf 954862087049461892) (lf 12482797626) (lf 954862087049461892) (lf 954862087049461892)) (lf 97318524526761) (lf 1108007568620961942) (lf 3424517)) (node (lf 12819112095) (lf 9224218816401005428890) (lf 1153045214564843680) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 17248559281) (lf 130307900350637)) (node (node (lf 5436088337) (lf 10469629980) (lf 5436088337) (lf 5436088337)) (lf 95119232770189) (lf 909391) (lf 1007675)) (node (node (lf 1261056276323024916) (lf 125357211287616) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 3959840787) (lf 6241869851) (lf 3260687)) (node (lf 53328528777233) (lf 35738221912093) (lf 55531981545509) (lf 3522875))) (node (node (node (lf 22541129293829) (lf 3375485) (lf 22541129293829) (lf 22541129293829)) (lf 1035923583082487942) (lf 55531042021381) (lf 131407344681134)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 1745107) (lf 139105067180221)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 12148170901) (lf 53332555767837) (lf 3244315)) (node (lf 1335331) (lf 139100906021045) (lf 131407143526567) (lf 3162443))) (node (node (node (lf 9887797112474236461060) (lf 11274616839) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11342766217) (lf 972891882010476680) (lf 1007667)) (node (node (lf 5704425477) (lf 15436447788) (lf 5704425477) (lf 5704425477)) (lf 1450033) (lf 12544200348022960848916) (lf 141304224555201)) (node (node (lf 846764701413228684) (lf 138552693194836) (lf 846764701413228684) (lf 846764701413228684)) (lf 16711688361) (lf 15101321375) (lf 3309863)) (node (lf 24741763391523) (lf 9298023808194401632412) (lf 15638257833) (lf 3490133))))) (node (node (node (node (node (lf 286739) (lf 3342685) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 4362592315) (lf 1925227)) (node (node (lf 95118293049477) (lf 12080701492) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 745549) (lf 2056439)) (node (node (lf 46732801122309) (lf 12080144436) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 117112082825364) (lf 3162371)) (node (node (lf 4228128799) (lf 15436906596) (lf 4228128799) (lf 4228128799)) (lf 94902964506261946789871642) (lf 53332690051105) (lf 3522857))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 1581121) (lf 59930565189677)) (node (node (lf 1433759) (lf 2031623) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 5167947789) (lf 17249018089)) (node (node (lf 253975) (lf 123157785346106) (lf 253975) (lf 253975)) (lf 106114751766673) (lf 1777877) (lf 3178761)) (node (lf 12819095703) (lf 35738222026781) (lf 6778806307) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855876) (lf 565315) (lf 139104127393965)) (node (node (lf 10805715081) (lf 15436316700) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 1712209) (lf 16846250171)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 12550824083) (lf 14967070875) (lf 3490065)) (node (lf 87046201075363972919820304) (lf 68723570810909) (lf 13134568226422340206660) (lf 3326269))) (node (node (node (lf 11342585993) (lf 3506557) (lf 11342585993) (lf 11342585993)) (lf 57727112241161) (lf 13758931077) (lf 7449944113)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 14698569875) (lf 139105000063164)) (node (node (lf 1286173) (lf 15301640271) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 51132995575837) (lf 3490077)) (node (lf 6644097059) (lf 106115557138589) (lf 9076843046387410583718) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 4362592303) (lf 7449960491)) (node (node (lf 918828891648401540) (lf 12886007872) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 1925325) (lf 2056419)) (node (node (lf 99516339626117) (lf 116560312827956) (lf 99516339626117) (lf 99516339626117)) (lf 4362477613) (lf 14967005335) (lf 3252619)) (node (node (lf 6375596059) (lf 16913318012) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 12986944728738332016672) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 1441187619047604256) (lf 8389501005)) (node (node (lf 1187857) (lf 92369446043676) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 14027432133) (lf 2056315)) (node (node (lf 1543675913) (lf 138550948364346) (lf 1543675913) (lf 1543675913)) (lf 3959857203) (lf 2040025) (lf 3178765)) (node (lf 2214846493) (lf 68723570860085) (lf 15369789603) (lf 3473719))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (lf 3154436131) (lf 1630403) (lf 1135037413527748780)) (node (node (lf 14027202705) (lf 98967321215016) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 15101206733) (lf 1711436586065690716)) (node (node (lf 50029859659795) (lf 15301640259) (lf 50029859659795) (lf 50029859659795)) (lf 11363464594523139899412) (lf 68725987057755) (lf 3375385)) (node (lf 106113677893777) (lf 95509714816837451367415836) (lf 13134568226422339960868) (lf 3440961))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929636) (lf 125908377247941) (lf 1657385143260479568)) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 51132995624981) (lf 7449862207)) (node (node (lf 88521223397525) (lf 2031823) (lf 88521223397525) (lf 88521223397525)) (lf 170428463464486) (lf 1826911) (lf 3178785)) (node (lf 11476967587) (lf 139101174472861) (lf 7047258153) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 516155) (lf 16040943787)) (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 810733704834072708) (lf 16644472884) (lf 810733704834072708) (lf 810733704834072708)) (lf 3288670225) (lf 999917878626533526) (lf 3326211)) (node (lf 86441664369572614550798358) (lf 9224227824150620029098) (lf 141302345375905) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 17248559295) (lf 68726792429613)) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (lf 90673421238057828838834188) (lf 15906480269) (lf 8389615675)) (node (node (lf 2214764553) (lf 13893107776) (lf 2214764553) (lf 2214764553)) (lf 417827) (lf 16711950553) (lf 3162383)) (node (lf 2214830097) (lf 35738221977645) (lf 8634112179769926238370) (lf 3391803))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 127005338427555) (lf 55531042086981) (lf 909359)) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 6107603027) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 2031683) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 68725718605853) (lf 3490073)) (node (lf 1008911880453079196) (lf 139101174472891) (lf 1062975421309026468) (lf 3547567))) (node (node (node (lf 42334217674757) (lf 3539327) (lf 42334217674757) (lf 42334217674757)) (lf 10920940892388331913224) (lf 1892551) (lf 1657384043480219696)) (node (node (lf 3557007381) (lf 116559775957036) (lf 3557007381) (lf 3557007381)) (lf 16040452263) (lf 12544200349672429731908) (lf 210014103650366)) (node (node (lf 88521223348365) (lf 125358553464916) (lf 88521223348365) (lf 88521223348365)) (lf 12953493673) (lf 12913153249393756454942) (lf 3211559)) (node (lf 15235113123) (lf 139100905906333) (lf 128108608659625) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 99517145063587) (lf 516127) (lf 7315742821)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 7315529805) (lf 2040055)) (node (node (lf 954862087519248516) (lf 13087752250) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751783085) (lf 1108007568218308758) (lf 3449251)) (node (lf 14966595743) (lf 9224227823600260169882) (lf 9445746397715736690848) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855906) (lf 17248559265) (lf 139104127639725)) (node (node (lf 5436219409) (lf 13892812828) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 1712335) (lf 8255266875)) (node (node (lf 1261056275651919880) (lf 15436611648) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 12550840499) (lf 6376087579) (lf 3293455)) (node (lf 53330676293661) (lf 68723839311917) (lf 59930430971973) (lf 3195197))) (node (node (node (lf 2751537157) (lf 3391869) (lf 2751537157) (lf 2751537157)) (lf 1384489) (lf 11953868503918561476612) (lf 7449976937)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 14698586323) (lf 141304224653501)) (node (node (lf 120409073901723) (lf 14227767375) (lf 120409073901723) (lf 120409073901723)) (lf 103915996995733) (lf 68725987057741) (lf 3277083)) (node (lf 2617548835) (lf 103916399599773) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 9887797121270329483268) (lf 11275395112) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15637749925) (lf 1044949476048404616) (lf 811091)) (node (node (lf 5704687637) (lf 16644407340) (lf 5704687637) (lf 5704687637)) (lf 3288719405) (lf 12544200349672429617172) (lf 141303956119745)) (node (node (lf 846763051944411276) (lf 125359358771296) (lf 846763051944411276) (lf 846763051944411276)) (lf 12886376616) (lf 14967070879) (lf 3375401)) (node (lf 29139809902627) (lf 9298023808193998979228) (lf 16712016101) (lf 3539285))))) (node (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (lf 24741763391493) (lf 4362592303) (lf 7449976939)) (node (node (lf 112710479093893) (lf 12482723847) (lf 112710479093893) (lf 112710479093893)) (lf 58827026571307) (lf 12175328519692063703106) (lf 2023651)) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (lf 26941055115281) (lf 118761551593620) (lf 3187075)) (node (node (lf 6375612447) (lf 16644866148) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665770) (lf 53332689952801) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 11806208975238779502624) (lf 8389501029)) (node (node (lf 1695903) (lf 2031751) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 7315628109) (lf 17249018073)) (node (node (lf 2080563219) (lf 125356808634426) (lf 2080563219) (lf 2080563219)) (lf 864788446912512144) (lf 16711885013) (lf 3211529)) (node (lf 14966579351) (lf 68723839311931) (lf 7181459491) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 680003) (lf 1135037413930598604)) (node (node (lf 11879456905) (lf 16644276252) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 6510223437) (lf 16846119099)) (node (node (lf 32437539397651) (lf 14228676692) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 14698569883) (lf 3358995)) (node (lf 106113677910173) (lf 68723570745373) (lf 13134568226422340206628) (lf 3350935))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 756683911430455428) (lf 756683911430455428)) (lf 26940786647049) (lf 15369674949) (lf 7449747505)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1744981) (lf 140754468831420)) (node (node (lf 85835946946058649289785356) (lf 15302516836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 846776247694688404) (lf 68725718556701) (lf 3522845)) (node (lf 6644129827) (lf 139101174472885) (lf 9076870068535266164902) (lf 3440973)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 4362592287) (lf 109412288176133265261609002)) (node (node (lf 139271) (lf 1105987) (lf 139271) (lf 139271)) (lf 58827831894059) (lf 1794243) (lf 2056403)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 3288702993) (lf 14161600663) (lf 3260675)) (node (node (lf 4228112407) (lf 16913465468) (lf 4228112407) (lf 4228112407)) (lf 138001528610971) (lf 12986944727638820388896) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 1441187618913386528) (lf 8389500973)) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (lf 33538393350181) (lf 15906513101) (lf 1024123)) (node (node (lf 2214780937) (lf 12885450816) (lf 2214780937) (lf 2214780937)) (lf 3557187619) (lf 15101272277) (lf 3244301)) (node (lf 4362346527) (lf 33539064438813) (lf 15772475619) (lf 3506487))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (lf 10846892702916925472774) (lf 1728707) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 102265856147496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 15101206673) (lf 1711436586065690684)) (node (node (lf 10404368998033204142098) (lf 15302418532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136125476) (lf 53332555816989) (lf 3408153)) (node (lf 123705863938193) (lf 106115557187765) (lf 1062977070778040516) (lf 3473729))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (lf 89464347790445215167578120) (lf 117111747289221) (lf 1657385143260479536)) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 51133264076869) (lf 210014909087838)) (node (node (lf 88521223397517) (lf 16912449615) (lf 88521223397517) (lf 88521223397517)) (lf 170428463464470) (lf 6510338139) (lf 3506467)) (node (lf 12013838499) (lf 103915996946589) (lf 197919140249640) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 88253503491431971867082756) (lf 4228341807) (lf 15772442795)) (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318609451) (lf 1679437) (lf 1728691)) (node (node (lf 954848892909928580) (lf 138550545711156) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362477585) (lf 1108007568621060246) (lf 3350935)) (node (lf 10805829787) (lf 9224227824150620029082) (lf 1013431976446263456) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 141300197744801) (lf 59930162339885)) (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307602444) (lf 663631) (lf 1007723)) (node (node (lf 5972959241) (lf 116561118134336) (lf 5972959241) (lf 5972959241)) (lf 417811) (lf 1794139) (lf 3211535)) (node (lf 4362346525) (lf 35738221977629) (lf 1876069) (lf 3440955))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 783718705347707014) (lf 46734412128261) (lf 131407411994799)) (node (node (lf 1812127763) (lf 11274936360) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 5704933395) (lf 141304224768237)) (node (node (lf 102814874558611) (lf 2031811) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136010772) (lf 53332555767885) (lf 3522841)) (node (lf 1008911880453079184) (lf 103916399665325) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 10469212167) (lf 42334217805837) (lf 42334217805837)) (lf 11342766245) (lf 15637995717) (lf 1007715)) (node (node (lf 5704491029) (lf 123156845821996) (lf 5704491029) (lf 5704491029)) (lf 16040583343) (lf 12544200349672429731860) (lf 141304224751841)) (node (node (lf 6936696433977169445004) (lf 15436775508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16711688373) (lf 15101321435) (lf 3227943)) (node (lf 8338730055520019054755) (lf 7084401006900703232156) (lf 16712016103) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 106115691405487) (lf 8389501035)) (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 5436448781) (lf 2023655)) (node (node (lf 1237015) (lf 12482895930) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 1777753) (lf 3482023)) (node (lf 10671579287) (lf 1548349) (lf 1153045214162190496) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 141300197630113) (lf 139104127590605)) (node (node (lf 82209907429036952849055752) (lf 116558702215196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125901) (lf 1695943) (lf 16980599019)) (node (node (lf 1261056276323024904) (lf 16644571200) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 12148170915) (lf 8255135771) (lf 3326223)) (node (lf 4362346513) (lf 68723839311901) (lf 59930430971941) (lf 3244349))) (node (node (node (lf 2751602697) (lf 3416479) (lf 2751602697) (lf 2751602697)) (lf 26940786663461) (lf 11953940561512599404548) (lf 7449976913)) (node (node (lf 14161191059) (lf 125355600674856) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 14295916691) (lf 140754468946156)) (node (node (lf 120409073868947) (lf 14228774996) (lf 120409073868947) (lf 120409073868947)) (lf 12685058213) (lf 53332555702301) (lf 3326235)) (node (lf 2885984291) (lf 139100906021037) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 9887797121271134789636) (lf 11543085063) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15637815465) (lf 1044953874094915720) (lf 811059)) (node (node (lf 29139004465157) (lf 138550008840236) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 118761551708356) (lf 141304157634784)) (node (node (lf 846764701413179532) (lf 15436873824) (lf 846764701413179532) (lf 846764701413179532)) (lf 16644473000) (lf 1008928926708908190) (lf 3408169)) (node (lf 55528088969251) (lf 1564735) (lf 136904835899561) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p2373647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c3c1826c966f0ffc1ca479f8d5e1e7a574c3d315d127ae32789ea966b114c23c4b338426081446f4b3186562742597c0e706a12cb63cf83509503047c28b479f8f3e2a043684b2b823e15b428b4b298c2a0aaa593c21b053e0b1a592c29f03ed2c8e0ab8178964321843664b1f8d5e1bca382c8570e0a002a58ec2d30cdd1ca64298728963716c434c4b198a56145a58bc9d909ed1f963f2848693bb0d444ee8138962b148407e8b1096270cf41eb836693b708342f682748f3b148407e85590282276c3ce4b11828227741a84b0f865a0e841a84b0d86560dc2585c4db0a4a1402584c52f0a0d28de1d68a36960f140c582c69706cd2c0e34985e89603205c2c74aff899202d433a4afd8cf619fc3698afb9052171a57cc55909ed2bde33c84f695eb0cac54d4af3824a048c4d84aa7874e2a9a4e3c20d14a51fd61d689c68f3b1e743fa8af186a62bbe34084f6944f15b428e4783944e1e0a576c52d0a2d2bae36789f70ce92ba6210815507252b9e192831d015528d60dc858e905328d441447578c4e1b3a3a8c8550ea11c8e39187568e6f1cdc04b4ae593ba0502571c1a302c52b862fb86aa95bf0224166471f8e3e1e0a56ec0970fd6215c39a4adb895e1b9a4dac9b504e91e0642a878095b308d41b34ad793fe163a56ac275085a26d64da878095a70e9456947df8fbe121a569c1b708552b4629081c30275067e070819e959f172433e84f8959b114c27e4acb8d0a2b2629a8ac78bfa1aaa562c3eb0df21b9a561c5f50ba12b06073817e957f03f427c4abd8c7e174255dc20704e92ae61d184288fc3200c388c4870e221f8255bc089059d067e0cf81628eab20743aa4ab588d6174a559c9b50ea11c763cf87a10e3a1c7c43088290da619dc2e34aaf87522aba558c3df05460b32557c32d13a12ab62d5869f08ea17cc2f24aab8d3617dc0ec4a5b8d6a105452d86ce955317ac2e68213041a23ec2fc88ca954f1ad420086cf154b26fc2144aa3809601341b84aa18b8e19dc3674a138cf6284a54fc64f118a17c42f04a0186560ed45004a038386280c3674a9d8a62141a122c0fd06ad08f611e801104892a6e1e1834e9533032c0554a9789ba141254ac5ab08ce17cc2e94a93846211c42e94a918aee13842894a8f881610a2546c9c915092a2e26e84fe8fb7118427f47078e0e1f6c2434a89865a0e841a74a87862e132433a4a858d5e1b3a541c9c90d9d2a0642a886094ff184432d82f705e20e520ecc47514761a4c2f241d583aa026c0ec4a7d816a02cc2164a7b834615142bf4a798d760e1a53bc67b0de529d633b867b0b9226b64d6834e94e72454106898694e321843fbc8550fed29be20a836e94db19ec3684a6b88ce173a534c4750a39299e2d685d08fbb1f74243476587ae0e5a390c7210ec9299614f839a94c7136c2804a2b883e28aa530c197149b0e5c1cd819b1499297e18d80aa94bb13342cf4a5b8de629664f9885a94af15642c74a5593b213e2529c32b06a5294614f82c8949f0ed41dc88fe949b0bbc0554a4b8b56173a524c3f1148f08841b34a45846a290e32085d08ec3217c3b04a4189621b7a51fc42f0e331f2c1958718947b289423f848108c6134251dc4750d3e146251cc6af0c6a1b3a51bc6b50da128c651884ac94470adc51186ce946b21144314a3388ce174a518c48108fe11842684a2f8896113423f4a2d858e0b2425a808a945710840554a2985d2066c055421f843e174a513c71f0f41289625e84bf09011d8e2ad816b0ec61c743cf87f706aa1a0427d47678e461d9a511c8630f2b21143ca4a21907e209642f8824943f137428044ad890211fc2568472943b21643ac479190be1e424fec9fd0fe9270e4e188249437266c3e54a1990b21e1a2bcc5790a91285e34886e4928f251c00f482790aa209a48ec91d1112007a3c5c83b0f15285648189170df224523bcc83b0ef1284e434842894231a6c2f886aa941f27cc4094a0d936e1df2505c4150de5282609d87a78f4e21ac3a64a07812e121c39b88590fb9281636186e2940726fc2174a01881626ee4dd842893ff1f4440dc81d103527f642f881493f7136c28c49f9881610aa4fbc85d107d278e4f9883c90d31bc44f188688f631c8c3d849f58ab606f42c549f390d621a24f8c6c30d3127be0cf80e1025127b60db842e8e331c643ce834c93d715b437749e990de1eae42a87aa93cf137434c49e5838610b24f1c86b0f91278639187a493bf136c28949dd8f3a276e42f874e93b31fec3d149d78ace1b42424c8490d05275604b80610e6a215c392473f82220d9a38bc0970e2e1cfa4e9c5610b152746102834e939f0f0c109834e939b08341a749cb865a1b4c1a889c9934621823fdc7210ff5271e19683509383070c4e049c5937e10aa4e1c85f0f95270621586d1137f1f2c42ec85f10b926f6272869893770db44dcc7c9136f21ac3d3423f801e006411f49b590aa1f324d9c16b02d201c40a381451363002c04b870910b21cda386c00b0e171c3438549af8b8e26b63d089ab908a20a24d4c32b06a11f4e39187d2934f217c3fa49a58016121c38588530fbd268e38e879e93431ad4367499f82b60e6a4cec7a706dd266e42f879c9333073c0e480aa8923124400f49978cfe0db22afc4c70abe163a4cac46709fd264e49588fd074610044c8c30d0851) (q (ReplayFast.packedGroup 6 0x100456980f7036e1f243e587cd0f9e26dc3d98761134e20943a887e702760504092869d0aca29841c289d5049a0db2530c071004a009c0b5855b11ba1bdc3558ac70bd62b3c46f4565861601b405b816b0ab6237437b86ab158e17ac53088de8aa703dc0db855311fa23a42008ad30f9a1d440a0813b11f61a7402b811f0bee28ec23a8aab0d26138c22784ad03d609542ef8a310ba1154e0db80f7060a10bc3e487cb0f9a1ecc4d38751028204ec024805d00be047c143895512d624ac20083851316076c51d84e310650a1e20581b701ee0c1421787cd0ea2050402f805d009204ec3e589a70f921ecc4db828712b225bc496838506662bca143c0f7036e0c1421787cd0ea204ec0a0805f00ba01243e589a70f221f244db8b47050e0cd45794287923e246c091830501ee29fc386870504961f5c1b6868109ee13e42b2855308be1f7c10482870c4a0ac25a3c1b701ee0c1421787cd0ea2050402f805d02761f4440d87cb134e1f244db833312962bcc34e812502462ca446a86f70d5617dc4b4895114fd2ca607b855b0b1e13f425b844514fd1af61d283bb11d114fe1448a78870b048c07b83330e2a29fc1428385070e14fc33c86bd09ee15943f24af384920db2530c62b0ce9253e491890d12f214b44a74a3d8666100456987c9136e25dc517ca6f06da256e08f8957848e2aaa4a7c8bf129e255c1bb893692af100456987c9136e25dc2718a3b12a7047c537494f917e0ccc41b8377126e100456987c9136e25dc34d85b10bee11d459e85e492970ccc4a3c24b06d9250e46b88d3136124c61ee8083058d241e347850091df25f410188d59292258444c89b091730c0c30f8a06913f11c40218647059d225e14f8b4f0039224e1a28b4700352246195885106a222364cd87a890fb1b1c2a4486b8d8e057c2bb854890bf0d141a1848e90970cbc198870c8af31b1c425839682bb1374363815d0af10c761e8831d064a215a26cc56f0fca1c4426c87150b4a208242cc62711bd215e51580ab02aa0e4a426c84d10ab0d0c1cd48538d2e1412428c32b06dd213e195836c909b1b1c247884b068a0e6a2f1c5e30d0e179a425c15f091d211600d883690871a5c1a187c7889614123b8c29d053e1f1c05542198e0a1c343b887df0c66086241dc01b106120e651e8a2e81430284530401f9136007a41ac8ab106920ce453883290632234418482f910a20ba41bc897128d2076451881c901f21e4407480d913e20323ffc87d0ffd1fc644087f0892b224c24a444d80aa1132221c88f08851f1e44987c6892b224424a401d803a1252009c0130929006e00d8494803f252c00f483592b6007a419c957003d20c6498801e905f241c00f481d92a6007a407c8b9003d20364a7801e8fff235400f47f191de007a3e3c943003d123e247801e889b113400f44438886007a227c44f003d112e225801e88a3114400f47158f8e1c523e2c7c70f891e3e3e3878e8ebf1f1c3af47338f8e1cca395c7c70e55121e4078486812f203c04b400b901e002a3f7c80f0fdd1fa6407880c8e1f20ec387473190761cc23eec853105d1dde42987768fab21643ee470990b21c223dec8590f791c6e42b871a832b1f540ca47858faa1e123cbc7d50f2d1dbe42a876e80632154018476b90be1daa3a3c85f0e8d1cf642f873c8f6b217c3da4741903a1d0239cc81d0e711d2642287488e8b21143a240bf908a02fa3f3c84510851d2e435874a8a8321ac2a040d990d60362341c84f0d051f8e42886828edf2134341476b90961a0a307c8350c1d1da641c860e8e9720c43074749906e183a3a3c8330c1d15063ff854089b31fc426c44ab8fce12aa3a2c7e90955121e3f1848683d31dbc0f441958ed606523a1c769032903663a380d88e831d2c06c473d8e92036205fc743017d1ce63a280be8e6b1d0405f40978e7a025a38dc735012d1c4e39c809680631c6c018400b8e26002a387c70f00151c5638a800a9463184432d49b3875e26ca517ca2f146129fe0258af28ec7040c3b144c3898629fa530c0a714c112b651784ac93ab01244ea41d98d3e076258cc69d16312aae2968aaa956318f45584a49867e2922537c33314dd093e026824e89b3111c26c445f888a117a2bac4b90ae91176222845c80c3012403044cb896e132a033c04f00cd134625e84d082530144094425b80a6096a12bc05304ad15fe260857e8cb3130c32c465b8986196a2dac4510b690966029825885e30bc45944a7b898229ea4f7c05113dd2d8657b86d096bf1a7c5aec4750bbd0e661cc80968b3b159c2ce4b5b86620cbc105870c8e131c240054b598cda19d43288315140d1eee3ea87ba96af1e6c3d9c86b0f6528a60658a2896ab19fc2e34b538cfe0d4a424c4af019d208643588488b53002c2d487150f8e20825a8c29f07292d3e36283948f0f0a840fb470b829e002c385875a8eb30e34163400590b21d643c3814f000a0a525a6caef06a12d2e4e4835696930f745a3c6c505460e525a2c47512792d0e1e283ad11651db63b680969683193c2f4476d8e6a215c3b64b2d8456175a4cec86b133916761e281031659146e26084bd0b39145628a86890a352cfe35786d0967b091c1b6473b8d3e11d428d439990761cea1c9c3990d220e4a59dc20d11f11e963ea832b0f4a0d42239c44b08e52ce623a85128f07) (ReplayFast.packedGroup 6 0x5e44f78516947b053c06a8a2f824604ea242c4bb0d76100444c845f86261954328842d035e06fc38d809707321f5c3c6880b0aea0ccc24285390a7a0e2c14a80010492077c135826d026e04d42f6845f09f9252e4a78972870b100437b86bb14de047c1c2894f066610045174565955625fa1c2c69d0f9227cc379856d070a1b943478516870b1a7431e8645070912f62638a06870b145428b805509c2138c00e844e833f1b8c373868d0d1e1a1435686bf0d82186c3228641097a021c0cf8384897b100426084bd097e166c1898963038610b43e489b714de047c28e419f8802006c00e880d062617b40cf844d066629bc1b6811f103a091c295851d0bd215fc052865a870b1094355837d0bd60e1426084bf0a250e16200801b003a0c4c5c9819f8f5a26dc3d587e70f9221bc33a842d0de613140e1856d0b36007a040c03b010222cc4908923120206dc07b8a3d07e2021c37b89250ab614842058313085a1f243e587cd0fa226dc4d3875110362bbc5cc40818076020437b840106660ab40cf8a3d004215945cd83848acb10041998895128a257445f83a515a61aec3e489b70f6627cc5378b9706da29e43788123012609242a9c60d0a37002c3c68294833f257c5cd88bc810314b401d8425010228f404383f106f9021e37186e70d7e1b0432280128103257c45e851b12c614845ca403b833e154c040890107e604340bf803b06ce1a4437186f70d4e2eba040c56511ce0fcc086817f0102021c01d8033007a0d9c34886e30dee1a9c35284d109051596010840110f21f244f987b3136e1f3c1d1833302ca252c5378aa307e6048c0928905170d154e2a98565116623a44918b8b169e0a1a2b2c19f0042159437b855314ba22bc47a8b950a5a2d3a52ec40106661bdc52e87c9136e27cc3d9855314de2a8c1b6811f02460494123824d17362aac4bb4b638d362b822b2c5650a5a1a745b14565880221e43e489f3136e1aec53786f1097614b420088790f921a743e68781060a1aac2fb856512a22dda126c8b7170d067e0cf824c957305fc0bd810702c5067e296819e929710044a583330d7629bc55186f10de6048c0928ab89747006c00e87f0833f067c37b8baf066610045d18a5d0f9226dc537836d1763256c4894baf91d2249418281c3081610b43e489b713e624a434d85f7174a19ec53b86f1175b15b43278bab88ea2ea62ef8ba78d26144a5d2c36d12b60dba5d1c3f3080229743e487cf136e27cc20083330d7629bc551836d0de21bcc08f8123024a091c1258ab9168f2aac47d4ab989761aec0b283051112050c29e817b029e01a43ae8a1d0732201c02f81bf017e13242ba4a5d90f223dc4a7c1c3062610b2444c305074610a41c487b50f95067e212837d07e61b8c373868f0d0a1afc3608ac70c96297425a817b033e220653d851690f30c1455c424d929e21e4296824c90f3154c440888910f210045c586bd168d2e8637186e70d7e1b043228b82973f28341364b97882a0ccc5cb8a6e947b109451e852d07012e562008333036e2b4c3e487cb0f9a1f444db89a70ea2206c5cc4a3d884a28f41c08b95116624b448080f7036e0fc448e86f7124a14842ad840b062610b43e587cd0fa2269c3a8881b09fa05042c7892908a6015c2628b9d88ea11ea48ec6e30dce1afc3608645003a006c48e4b95866610045ca88b111920fc45ce86f7070b23040e18313070a10b25cec6e30dce1afc3608645101f007400d880e972b10041998ad30f9226dc5ca8a61173706dc2008ad30f9a1d4419987c9136e1f4440d87cb134e1bdc5cc8521145f28bc4bf4b9981ee050409d805d00be2e642ad858f09fa12dc2228b96973325244b08b9796ea0db25cac69d084a1aac1be8b930bee26325c9c3f10dc61b9c34786bf0d821914537801d0036047c2268518947b248c4bc8a3d117d2e4637186e70d7e1b043228845803a21125bac24b16e92e3e20a83af066626dc3d989f312960e24379839902922e364058574882310444a54b8b8a3e154c182852d12aa25ac49588c7080203dc0db84290f921f343a88b8982822ddc09d4b8786661aec53c83890de60a2429e870a970b1d6c0a74b83803a006c4194b818df21bdc49c4b7f86ee238a5bec37711d526ce199874d0e9e26dc3b0836d129605ac124806d13652dee14289b096f31fcc40984fd0b1e114c262848296ef017c02e8333136e0db44a58b75849229fa4abc36d12ae24f25b9c69d0d5617dc49e837712252dc648c837712012dbe4a08377122d2c063a88b0096db04f43a68b6b936e29ba5b4c3090ce92d9e3c0884096cb0ddc49c424d929e154c1268b65118e232429088c10d3a1bdc35585f711892d965a788cb119e2394471840115a614843e788dd0fce1a7437b86ab158e167c2f588df098a18ac1868674969f2d3c47e88ff0a4223dc34e86f716c71aac2fb88fa969f148435e892b125a249434e86f70d562bce2fb89288d7b0c140db842f0f9a1e043e489f3136e100435e898b08ea2bcc4a9c9530a292bce2b686bb0de51af619986bd14c328bc4c646bd86661484537869d023e04cc2b286ab0dee25fc59e81d88acb17ac2fb85fd04ea08244c245538d7a22bc1d188b2849b093445788b3118e22b41828333080210a41c2c7c9136e28bc462424d8aa6232c46788d710f6234c47288e30666))) (q (q (ReplayFast.packedGroup 6 0x2e5c1038819041601cc22b83ab03721d8a4d9c315099201d43a7875313361f9c1a982630ce9206604b83990f1a1d7414a8735829e0e2a255c0fd068e148435d896b12aa0ccc3a6879b0fe601d41a981f903fa082c5398b97168e19043d586e510de1a3437985d50b0a2b32134c979127e1bec4c0852112d622944aa8333122a0f9c581830900de231c018862b0c4218c44c38269136e2d72134c74d04d2017c0e084c900ea1cd4073806902fd09a619986bb171625ac4528955040e2dcc37942078ade15c4503407580be07040a0406f8a421aec19983af01ee06e42ad8b2913662e22018c30906661aec5c5852112d622944aa8269136e27cc537836d0de61bc409182490ade194401880e701f604ac096817f172e1c5403484c90fca02fc2ab88190b1d00c653781230a4201bc5cb8207006101be184805f038213240a08753017e01bc03589a4806329bc0928b970e2e01743f284c70aae01d422b8031095509a618483330d762e2c4b588a512aa09a407380eb01f605fc0bc806902862d643d487b507160a2414687150e1a2a7a5acca6f172e04ac09684c90e692a7e3d687ab10de1bcc2b785710fca1c4c263805f038202fa134c83d0e9a0c2419986bb171614844b58955153e081c0fd8b4703822e5c53f87ab16da21bc13486f30b0e19d254fc3330d762e2c290896b114a255454f898716b22dce43a87b116bb0db44c5824715592d6641e877d0e9a25ac4aa86f30de2193c4c585ab163609b413a8675049201742c38b4696371a7c2f58b5c960724fc48a83e70d761bec4c0896b114a255419988fd16061b9434786851636231c59489b713e629bc379898b023e15b45344b298ab606e45c585210e9a1fcc4098b990abe162c2c787ab0ade21bc37886510ae213245034b1b87ce1b9436086bf0d2225b421d8b1b06c608cc0bf808917052c6e4b68367156e00745304b0391fa24fc35d86fb130225ac45289550666186c320898716362ca44db89f314de0db437986f11316047c123856d0c9e1a7c23a8b030a392ca60dc80f706661aec5c585210e9a1fcc4098a9f028204ec0ff820f00be2ca258dc8fd0c8a18f436b893f122a0f9c4b688c716b229841ad801d13161a7c2708b1a96b3191431e896d149205fc0bc8085170605644194b47828204ec02f8a7e953f20f441187f30efa17b419986bb171614845d985cd0b8e1eac22a867d10de13dc379854b0ae2160c5ac424d80762dcc20a824c869b017413840d989ae048c06c424d972a09341434307860e01b415b424d866609344b388f5040a0d343d48a6f109e256c4bb434d92ce23d41d4895f068e266c3da834d169e03d445f496792be0fac0438b90849b1aec199896717461e6c4f986f3097226dc427824914de049409186f115461e843ca871f0f46206c3fd87550f662e2c3288a9f073e0fb453c83890a7a09342ba88071016287450c8399029e0a54183805f00da081413a865d056d093635d86f306660e2429e84b914de04940918aa3173222bc0a7824d0eba01741cc81c116292a7e35d833317461e6c4f986f3097226dc427824714de049408f869d0de22a8c3d089ab0f2a1c7c3d1881b0ff61d543d986e70dc6186c3468b4707520814184838917660adc0a1806902f62a7c0368b99171d2a7e54f88c2973314842c081b917312e8e07e8081155e0d4c1cf88f3041a1b9c37188f90d7e1b0431f80131745259e07e86bb06660fac562861b0c7a19143208967041a0d4c3cd87a1136e27cc38f89ab0de612e45d9c5ed0b9a111422d8b9700be0c5413a49678dc61b044b38087003a006c4064baf89ae13da5b9c41516e52ea600e801b002620ba5b9cb950a5a2dca5cdc01d0036004c4184b9586661be435d8b950f5621bc37986f10ada193c34e893d0a5a11d42fb8ba890771b8c36086e70c8a18f449a8087003a20ea5caca6f06da256c49e4b938aae163a5c5c24b0caa0db45c3c9e90de12d3e1f686e70dc61ab435f86c10712050c0bc817b007212d400d811a807700ec577c425070129860868107106500ee22f803a924314ac355491d93361f2c54748898f9627e235ec9211239117e2128287868e0df2040c0fd06a100ee01d897b125a245c04088ff0746117c4648b8b0d7a0a1a22fc52d02ca1a744c68ae108020ccc43c87c9136e27cc22f86bb14de22243798123024a14f40a785750ebe2042040c97b010229764c68a3d8d3a254e2fb84858a5a1aaa040c401066602044648ad30f9226dc530408187de121435383ef055a0204200894b8666298222fc425033f160438040818f5621bc4db87c90f5a1c7c3d489a70f6a10044b788a90d761bc4379845f0f5621bc20086bb0de615b437889b70f921ebc3aa87a90f6a0594199896f1152070c29085710ade10b418882ff0d3a025c1cc878d0eba28f41c5860d052a076c52e8834807700ec04083f5033e24844a5891d810e24724a5c6f7124a070c2058313085a1f244db89f312521a6c5d285f70cf629dc378856d0c9e14b45d54485810a0e16086817e833f10041fa819f0dee0e14010808502fe039c08689051212243448781c30a420c4c21687c90f9a26dc3a88b9700be05021c2c6a70dee0fd41568485070a130425f8952890b10043d487ad136e1eac3da89a70e3e1f24437894b08021aec37886f3129e121252ec10709c6) (ReplayFast.packedGroup 6 0x18742e187e50e2a135c07584f897db19bc33a82e115bb2b74265497192e20074009801b10692fae2b686f297d3193c5af4be7838610aa4afc40506260e84214484592be21125f2c6bf0d8224d20dac05f036a050241dc83b11d52f8e196808097c30c2418988ea97bf107420d873697bb07fc2e34bdb80be06fc0a041bb8376163a5ecc24703f209b201dc6750076132439b4bd7837a10aa5eac221156e00725dacbb509ee2f0c40146538ca61f7a5e9c33315b52f462a5858a979f012c024813e979b0f9c1f988b4979712dc25d86728937126c24c84fc97930fc41f988ae978f113c228869885bf0c0416f82e304da170c33747c380161f0a5e2c4b7097216325e1c4f7094213e2401c711100615aa5e0c7090ee92efe5da8574977b111c22284f897771a7c2f984a8880706bc201842a97731904372476d8d76061c3b6813a976b135429c84f6976703f4587473983821ce25c7c4d50a9615bc2a0476d8d7606445c74187830a061c37941c58eda07125abc0d70e152d3e25d84b90ddd2b6e223844910411ce602f831509921ce22ccc6bb0ae22e3a01dc6750cde131c01d44018d76105c0acc6550de100ce5d085cd08aa1f52018c031119e236c47288e302b2100401986bb169e2b6c5ab852d15a61f243e589b713e6269c53786f3023e15b434e859896af22b41f986e70dc61afc36088d90c8a232c1d1877895b7070c0db88dd115a0fcc37186bf0d82236456d852b0b3d236646c8bb4969f10941be4159919e23441bb86bb082a236c0198333119a03f40ac88ad07560d44448879b0f46047c4f987fb0de61a742b6852d0b33145c2cc84d3129623720acc8db119a03f446c83ed0dce1b8c35f86c102b20ea446580870c8a2eca0acc35116ae2d3a019c8d310f6235c37c86f711a223740e18bb7119a2ee4456877907e60e8c35086a70d4a232c0ac80e7006505661f988d902f205fc5248089010a1ffc1a0815906ce006c16286bf0dc900ce46b887b11a62ee445681c3176e23342908385023e00ca5a0c64f0bc100ce01984d3147623821c2ca6f0f4e2b42019c6bb08020ccc47084750066114c27c87f3136e27cc410836d0de216841238b40806711fc23c80c900ce00cc1c24bb98d76070c290840106660e9407b855b15a61f243e587d1136e1ecc4f9876110360db453c86f30de205ac2af858f05c2183405882068ef31aec200833308561f244db87b313e629bc1b68a7907121bcc3788123024a0b840f1853d029e093c3bc875c976f03f4594c3a116512ed60098bb3803a006c3ff4ba981ba046a5d1c58d0cce1bd25d0c61d0b46171a5cdc11f02752e6626a854b09ed2e5633985870de92e46328861d0cdd2e3e20c86f29713118c2f985ce9707171c13685a1048e1782052c0a501360c9a5bbc9e30cdd2dce17b865a96e3015c0a04b6f8d7e18e437242b385060aca5b6c40510f12116009884496bb1014569407380e625d25acc3f30dc52cee2e4882d105627843fd83530d022afa49ac93517352ca6587899b0f961014215480f8026203a58dc20516752c0e025804902792b3650d842a9597193c2ef4aaf881a103c3894a9f8c7e18e4539c90b1751284610485c693b7070c0db88c09367269c27e494b8a4203dc2ad84f68ec716ac2f885d0822f006400881168ea7177c2f2862185ea196a255c26d04ea091c02b85e508fe168422985c8895311d42d58aad0bbe0bd432d82570c2207ac2e8424d87420c4c12642658a96155c3f2424d9512266c3e58405085101ce2d585f1148500ee32887d4806300ec018897b125a263c0398b6f01fa0994126898284cb105435d83330a5616642b686f310ea27841a9898d041a28444c44073931e250437e898300e609364b78959115209943d4824d13362aba132c4151295093607e8333082a1aec5c585210f521ebc4db87ab13361ed44d38755165221bc1a980750de61bc40fe820b0ae215bc3288b47103216145d74073931e25041bb8a14806300ec01889191256248c37c807316e223a419580fd040a0d4c3cd87a30f4226dc3aa872110361c7c3f3824d0df201cc474891f110e107420d8265073e0fb445984a9124a12ac30d862b0dbe2b2c49344ab86121a7429586ab0b3e17ac26286748953148403a81b90ab60e6409d858b02d21d74091856f02a509961ff86f90dce1b8c220861b0d1a1a1417d84a91252099428f8ae089530dac13685eb090909961b8813d048e0994494866f0c9e115e2fb85e0849b1be403988e9040a0cac07e83530f3626dc05fcba5125101ce1f586bc806300ec1268415127e01cc35d896b12f2255405f88fd061200c448a80fd0752081455788910f361e844f98b770e3e1bc44ed82751316193c4c385ab163500c64bc8031130225b41f386e30dce1afc3608269095e14a42cf426980262e0a05fc3eb00df25b405f403192d622944aa826900de231c1f680310c361b9a134c96d11fa0fac05fc087174101ce4b588a512f2255449f83330df6260435d8521171609a407e807300de2abc463879b0f460fb401889f30eaa188431886f300ea081a039c0fd06661aec5c5852112d622944aa88fd07d612ac4db87b313e629bc42786f30de2048c124856f0ca201cc02f83150382132403a89b30e9e1d4c4cd80bf06a612a401489a480e715bc427824914de049409186bb0666)) (q (ReplayFast.packedGroup 6 0x33861398a0d06e5337e09e8cdd81d603ec3844cdb81d604f266cc551140d335e1f78b0582222c142804cd598ae0dc2668c32b0fa627843d88cd108512e1e2f285df048e193c5c3884e99a71acc3684cd186da097c1a74ccf8816213a666c6270b992b9657283569997039c2804cc986ae0d3c07c884a998f1cdc3898709109603a41a84b5596aa0d3a580cb010281313633b86cc94db03f4536886710c227843fb8b4c94db03f453686d101022c5e33c8b1694eb08342e68a751899331607383569987114c2824cbf8c3e32fa660c3031172281c65fc6b10d9d32ee32a8651140d327e4f98b1e9917188c5424b5b86a22d6c1ab4c218d5e2a143688c0d0c3e15446104acb8de22b2c4944c618ac22cfa5d2ca85081627125cfc3bd08512e5634d86aa94131b9434685d094032824428472d8a32144c0d384ab81b604a2242cc9f17cd047607380fd14c6248a05fc0bf119e0de4480832b023a121448c840b191624940e186a10d4e247c255892712522e9423a87a90f5e26dc3d5872d13361d5440d87c910de248c2168cb101fa148418b8ba318ca23a60a0857113a912ae49480bf119e0de44808485123232cc55688e9048e0c3450040bf817e047435086a504ba17b449484a9124d02fe08e86a10d4e1a94242891919162494443891b123e02fc4808379119e0c4c0e1840b085a1f243e587cd0f9e26dc4f989a7104a1e043f3866d12521cb42548ba51246249c33d8a77066a14842558bf50de215c42b78bef0caa00ea05fc4851232102c2428919023a02fc35086a70d4a322c492831304ba0cac630866d1976210443789290952249c1068b950c9e178c1238b9f06d93186189842d12521f3423a8cba817f047435384851232322c49288871236247c0e1840b065632fc491852101fa02fc3e487cb0f9a26dc4cd8751109e214433683530282047c0ee80250a2a15b463040bf8816070c2168cb1062e02fa65fc11d0d421a9c336872d89b6146463381a70252036c280466d88ea24a205fc8871236247c05f881f108e21d45d1856d0ae215bc65e858f0cda1944494820708ea155c396466d8de219b435b84a7040d32f633384bd0d6e1bc205fc32b0f6202fa65dc40b06261e043d58827109e091c49485e50b56249c10684aa9973081413a472d98ce248a03dc71b0e5a01ea65bc813103e27cc3e986f50cca10b2659c641196532d62168c6d0ce132b635b8cac996708ac3b14cb1881a0c0c2164caf89b613fa656c6b9140d1ef639b87bd079932ae35c86ee897b132425e4ca98cfa172a653c42d194b26e44284ca38c06324a650c6110cb1327e50d8350993b18ac33749cd8656273264dc53313292b8634d853315c132662fe8c92823b28f449441198232003c08e4c978a4e298a242caf30909325633085c68d7b1af447444858df224a434d848499271a7424247c38f860f2a648c37b119d323e2f88920991b03f44484c8b95e631f2644c20d0626321e195891d069d2cee07e8b3a990b0cac1a74c8390421e6a640c1ab006131fe2fe85ce98fb1bdc4904c7b837204ea63cc6f70dc531de1bc88ce936b26d42174c758d2e1402639c409036610aa638c3b9074e2402637c9d906a131b63f387ce98d710ac50d8be298d326dc1b64c678d3a149c4ef4a5581f229540a0874f1336269c1a9802f157d319610a835294ab00940138a5496a30d0c5a84c63868a055c1cb4c618386048c384872718c210b43e687d10ea2206c0a0858d016e0182630c2d3062e29fa62fc32b08160dba59dc20d167619fc33e8a5594aa0d4a59dc20d167531763aa881b02762cac2c540f380ba03cc0a04c5b8cf61bc2619c6251865316615481f698af0cd419b870898ab119c2e986930a05314e4f08a5298a30f9445949f7950a27dc3374c4f988a18d4626c9ab10c61b3a625c627041a1b3c624c9c9069d311e1d68be3139228da622c63514212ae634d85e50bbe2a4617a825692431a7449046098712035c2bdc387071218240a7875f0fc9030629484750b2e11e454884810af62ae401b80c095d718bc1848aea98871bf45644c37918a043461b4c4187de041c1b34c398a42156461c86cc93db0c4c4f64c3f86820cfc4194a578a4213240e08a56987b182c4104c3b8bee244a57cc52115f127062ac89c094070c4c5014c3990c21fdc27e40c18182019a61bc8c5020e207261ac4d709f1308660a8c209867168c5084c318ada2c7a617c1830322162a616c10d020e20da615c3390b4a1daa19dc33b09ae1daa614c6b50766275a613c5a30b891cd6306873488270ccc0928412984b1f7c2d2870c984721dc45b8a069843308450381af081e10aa610c2ff081a10a260fc825134e116c1078ace98330ccc60c4c1d874e0eb44814c1b882a1bc260cc4150715305e26a84f4982b0c440df842e982706c4092813e8fc3194437845698fc215a2608c1890711303e4608107021a007a0f3c82103ce0e2a606c5630c5a1b32605c315181302ec33a4c07896e12e42c44c05888e111427a4bdd8b4a2f72601c5ab0be61742600cb03177a281a5ffc6c111b129a634f8a68957707ec386805d157507ee0fd824904d92ff61b68b7506dd2fee0df871297f316b42284bf78b5a17525fac05d041e09d25f9c60d05292f665ec85e08827104c1b74033974200cc31487d497e303ac4d24bef8c52) (ReplayFast.packedGroup 6 0xa7c1ee8343002e30941638d5f863a108a42bc1a1084509560f581f304aa24c442b4d5d88d2043c2814a3f81ea06dc51f4d5b8852286c4e64a17942e0d9a6acc17902fa030c0464d57882a0db26aac0ff1095354e1fa86410d821b92532c3dd02b61b1c42f8a648b8703f463285c306a5354607e84f6983f03ec60f4d4f81d62eba6a6c6b90ade1bbc32f85889a97107c1c94d498ab2311a624cc49150933de4d18cf69a8f056c0bd4d458ab213f26a1ca8d06ad288e31a820914453506112836685c71bcc17186ee9a7f070402f813e95e7269c42e8af29a7b269c57848558d8a215269dc29d058d34e6363815b072d327e5f38c9f0f9133261dc8cc883fb082c0fe870c9a6f19445da4b25868616c410d8b249a6b04fc3d3837299cf136c6734d338d3a1aaa698c3dd072d34be03384ac9a5b091c5a04d2b82b621f2675c6930b9d136656d84d8997b12dc65e4bed809a2fb25dacbbd1769227e237889e81b303ac06c4579802a15e2665c4db199531662d98c588c9b014c02a85e28c931924246864c89b312e426c4bed97962fb24f5c69f13d52ed625c8bb485bf17b416f489f807a227a65dc04919d529d61dc8a7497ab12ec65d44bd896e12f24a9c04d12a528961f78bd4840f12e41034839944a20e2382c4450e09308e45d8c229a530974018485787a6215a4a1c87b1285225e1a18896823b17cc08e40d9866e0362421c345108515e6363857898b30d0c62c4c41868231025c7c6b9171d2e262d58b8890d7138c43540a181360282616c111185909a64b6826898e71b146394ceb80be33aa693c13d17b633ae02e8cea8fc71ec43f14d2585460e6a691c0c900cd2ace559813a94db14842ac83b914d934863e6842c94eb189c53a4d1f89b625e2679c3f50c7a1b9a2a1c1a90a8615fa2bcc15f068a006400784930af233cc1cd4d1d821e20ca4b3c96711e9170e10185c29a370fb43734d198e9221c268bc5b104a2178268ac3dd02ae05f2684c8c3021a3422685c39f07b2342a689c3f511d5267e238899e9a17342c3674a93876622d24cfca93021e1a4c28242ab8556267a688c62f1509343e22984c500ae11f24f5c47516be27ac2894d0d895e1342685c6b5017d342640681071185341e361833d07b60e5a682c3bd1471340e25884729a0324dc18688f499ff24f418688fa99fb11d423f4cfb926e1be44bd4cf98a0213fc085844a99ef218451c4cf59702260a679c2ef055533c65ef873719df15c43794ced8c82175a495c3db07ce24ac202893e99a71f7c14787129997148c2804c6b874231aa660c00f0032090245ec3c5076e25023b2c33d0ec9203e45e880e994b0ee4648c313085131de4b686390c7e09a254cc1971531179e34f85fb08ea179a5f5c4d30cf22fac2a44c738d861b1c4b84c2585de0bcc0fb4b53875e0e2258cc4e501ba1522583c469160d22ce459837095e72bdc366473f87de1cfa566c20d066203a41a94acb89f2277633e85c48b87170c5f784d509f1153e2a7856f0b15247e2d18c24923b155466947d789fe140422980e716a61722382c7050fae11720a9c16b0a76054a48dc203042a212c38480ed06a1233e101870c917308342e64887839a221a444c0bf1255221e0e380aa823b16ac5568a9116bd030605a80b70ce902fe06088cf017e24b408e837b06f224644808c7108160cac4438c8d10a22bcc4db87c917cd221e096812f159a0d42336c1c3085d047606088cf017e24b408e8b1912321b54336892315962404195891d010119b645c80bf125a047458c89190182233c36a8925110e248c29384db038610bc3e5899b06f22404195866c910f070c21787cb10ba156459f411d8182233c05f892d023a277436ac37918e10476444811d0182233c05f892d110e246c48f8acb12020cac040879b134627cc430837b12321b54357840b0cc21bc236ac3170daa158c2a88cc09863189c5424c218ab214845364b1981823242444c92311122bce4918925117314c406088cf017e24b41bd837912322404638840b0656136c665889106a2047c3cd8b1913e630c2444c52709b60304467837b12320de405f892d18e224040e188890656266c3364409862e18b445c411d8182233c05f892d024a0474492837b06f22464480840918e23294639411d8182233c08e81af13bb0dec48c411d824a14ac06088cf017e24b41bd837912322404638832b023a2772565c0c118ed254e1258249136122ce130813c8953069c09440c192521a6c060891904ba02fc4968377120217dc4a984750dfa12a44928ce9124e1abc49186270ab203f436689c9138d19b666583508183102c3368af30a5a22cc67480c0916702fc49686af0d3a21b43788b1f0c9e15b428986930bbe24a2060c923017e24b4357825d0d3a2bcc29686ab104a030428985190ada047c379887510e61ec440d836f19da19fc49289290b2212a423c892708a6189c2f685c48183217449180bf125a1abc12e869d15e6109429686ab110e246c48f837d159615b4379887510e61f4c40d8ced124a16442c98c21073e0efc49480c1116533b60e18cec95971a4c05f892d0d5e1a74579852d0a2a047c565887512521ec42f2824706e533b629085590b1533ae62b8736941f1bcc507858a99d3136c293869d19cf1cb42804ce58c4607fc4d24ce3822214025bbcb770de1)))) (q (q (ReplayFast.packedGroup 6 0x31c1bc80110c7218646818a650846027468686030a5a0282532c4250022299230cca5f112e0d0c36185b30c312996046809d0845297e06383e10d861b8c37b86e5096a12c4257842506f21a9435380a10a0e039c47d891312fe102c1da80c586561212050c3430022006408d817f0142075c0628482912f031c1f086c306f20d0c0088019003a056c1cd8d5903ea279c08d4659931a0bde2d88b250d3609442fc85e106f60de417b88ff1282245c18683b50686321c0fc82a583ee3164152865a85ef1a6c2d883430d861a641f086c30686130c34786e484ab0ef45cf89bf147107c62fb8b5e818f096c12a80c703e1095612d8255164a0e02174c18f02750b0607e897484b70ba42468d6507ba005c008829f05ee006412d831d058e088432c82c11456073459542c1853e0f7417b8017063a0b1c11081eb1aca004400c82f9110e2caa12dc3dd002e0bdc12d82c1112e28a45328a5f184b05540bd4a6584b623824ddca1b1351225e59388e08583096c1ee829f05ee0e4c0aa8a5f11c1096e12e83dd002e0a7c17b8343112e088416380a504b607dc34682c084b70b9c12d489787ba005c0088a65053e0bdc6b88d87127a03341ee801705ee0044532829f1ae2102c6ba862713090ba644b829f07ba005c0088a65003a21540aa82e8912f0f7417b829f002e0044532801d10aa055452f8c25112e234412a88e0912f0a7c00b801114ca00742d989bb04420f7444b82f710aa05546b049bb87ba0bdc14f80170022299400e885502aa297c6128d7b1ae235cc4dd4d7b87ba005c0088a65053e0bdc6b88d630bda095449d4d7387ba07e4163831d1276083448149bb984a35cc48189bb127935ce00b801114ca186c1ee82f7053e225c1ff8d651ae20c7412a8a2b130a07340568d731af617344b4891312ee254433f845b1afa1ea45fe4d73905a27845608d72984b005c0088a65003a0f7417b829f10aa055452f88970b66309447089bb119a08846b04c25802e0044532801d07ba0bdc14f885502aa297c44b85b30686031c6c28c249b0f261410689129b0b0f7417b829f002e00445328d71018e033430d889707fe07e41108d75930a35d44894c2583ee309412d44578bda083c22d8ccc818f095459285b105ee0a7c1ee8343018e115c5cec2c703ee0b9c19340c780220f7400b8a65053e0bdc6b88d651a060954592809d0136108c44b84af1b0e031c5ce4d7f8caa0e625cecb9d070126ee12a85b1019a0f7400b801114ca0a7c17b8d71068635fc6c281f9041a24ec1dc832b081626ea6c2cd7f019a36141dc832b069e268c3e6840b1949273654689cc95431e844d189ab10c22a820f8c69b05ee0a7c1ee82cd03d607c26c2c3dd053e0bdc6c282fb1b0f115c1634d8587ba005c0088a65053e0bdc6b88255127635fc2f6832b164a16c41a18457058e07dc12382e70f060c9c07380cb02fd360e29a85f70905115e12a84569aff095459283dd002e0044532829f05ee35c406688d1164a076c42c8d7e93770b1c0fb82fb048e26ea6bfc32b07721abc2058ba5150a216c43389b713e61f4c4f08c5f06da1bc40c3842913520d3c06982e1062e00b44a148698d5e21a4652425584aa005c6b2801100320a7c1ee82f7063a0b1c1108b2a9abf21b4378425587ba005c0088a65053e0c7459282f7058e08846b88d650596340c12a85b1019a074444381cd1a1a019c20f8b510d0a1ab46af8d7f1301357e16381f90596186c6af8b9d1229357e5748b9d12f12ba607e85590a421b34433886113c21fdc57844578442086c1be42e9853e0bdc1ee82cb002e00445328d5f112d0b066af839483e30a7c00b82f707ba0b2c18e821b014a07c46af8b510d8a0bac22b40cd87ba005c0088a65053e0bdc1a1801905d235ac4c780cd058e07ac1608ae902522aac4c642c187ba0d0c14f82c105ee033416381f103d6005c0088a6505d235ac4c784c3131a31ce34d84568583004414f83dd05ee033416382211aca00641608b2b823605fa160c3dd05ee359400b801114ca0ba46b5898f053e0334163822118e60b041c78155095e1b1459381f103d635c46818b2b1332073c29a82f900ce11ec23a865896571a140eb809d1656115c4c642c18022006408d817c819b00441ee801714ca0a7c17b8d711aca0ba46818d6b131e0c7416080cd11ca297c0aa8393145205ea066c29f068609744c685b103ee0b9c19380c70b6207dc1738327019a2e726c0c247109d0ba6174898d07ba0bdc14f82cd05d2263c0f881eb0d3635fa595c6c50cb5215e59586f285d70bac32d42e987ba0a7c00b82f705960c743618343072a0ba442b839a973b14b45ce4d7f88ea17dc2f24d7d93362b044e34d75877217b464887cb104a21745504d659aea2c946b242f7802e004453283dd01120bdc44b4b2584a22c9252fc017164e0c8c52f4d7b85960b1c30d81f90b8d35e612e837e9acb0d0c6b48d6506fd35de4c38627131d35d66b2898a9ae726144e389129ae3088c6b382cc9adf0c4c4664d6d862623726b2c4db0a4e35926b3c63b1acd186626d869885ef0a7c00b801114ca0f741a180890106007451585b310aa1b140d08423184a0bdc16286189ad7191431e801c9ad3088439f4d678c8600726b2c017002229941a187db003a16cc362869d0d31357e1748d5e9ac723842f689849ac3) (q (ReplayFast.packedGroup 6 0x2f542d187469c5719143724e298aae382a0cdc15b152205f404182bf03ae066c1c94d3d933634f2711c9791c462604536898e9aa303f45cc81c31aa206cc33c8e1e9c4f26dc127836c85a7102c3cd87a3134626dc4f987550f9a0db40a0842d05a629f47054e2392f226040e18bb711121b0c711855b118e0f846e74e258e121c9c0304e23930225e429080fd1c462d343e5840b17cd388e4bc839f1302070c5db8e2191121b0c6e747698eaa1da2629cc530ff9387e4ec86f0976b19e435b8bb49c3b00946f5c1dd14fd2fe635c856f0de5111e2238445157e2512250c4a1094e1732235c5fd0bae17442358bf896571a3c36386c51bd526c6016885101a626c2281c467152a2cac2814e158bf216c470a49b1885210ac42780b905a626c267bc6351749273e67b89ce92371cdc389891b17ad32a641387f7195213d270dcdf3122506ce2b881b293b310b42c782d719790416082845b1c32276427e4e19820a319261ac8e7037a22c2078c0f11869385e25d84b90de92a461f08a909c2b09442f24d65863634ea0dec1bd077610aa538c31314e1143e4f989b7023e143c4b14857936e27cc42b885088df35941ee86970d1e137426f844f072a11bc15180129c2725643578ada82c30e540b0839a9c2312c43254e0f90ae29ba706c8b1037a35bc2164b6d837a15844e24a7b947611d453d492d9bca2db44964e0b97aa32b43784e098dea1bcc35c8bd4999f317c4ad8cce975f03c45d7416183420582703c6bb11e627a43794e0581ae146a701c3f307ea239a700c34502ae349400d4ce1809601240268ce09bff02145584c5b98b60db2528c22114a137f61db81031bf726ec2154df98d162a026fbc85d1aee1b326fac4ad008611fa6f1c20f1bc537ce4f989b71be52a06194869715020dba6f9c4750e7629ee08f89638d3e0dcc1b782470cf629dc378856d0c9e258a2a1c73b147629ec34b8542816f02dc2c74a458be616ac5224df1860a0eec21449c5877e27126f7c103135127164e28b3e9bdb012c02683729bd711b42824cd1877233426f4c6af181a2f526f3c19b084537961828b9e9523056c0bc41eb8bca177c0f58a9093e30cf44f84de388b617226f0c239044a1ffa6e9cdd306cd377e11c82251065371e2718dc69bbb0b4405549af8cf619dc4d74ddb841a09326ecc7fb10e5225e1da82050e32225a6ebc3d711fd150e2a1839697a315bc5e8496d943625b23e3c44f0f8d357e3b58d5e8dc31b0c3704dd5965222225a6c99b134e2d326e9c225047220c26e8c3df17712f5e5eb834e9b9f1c0c3714dcd949e245c1de88e6836706cc2c54c7198e2307448b4a1b94362a22608c21d045a20ca304cc110c11372e0888a629b93042c0898bc69b8f055c07246318c6201dc15b4dc595f61b3a521c22b1485370e321863b04d1101e203830308513706009801b003a2032370c3df0dc12a2e2ea86430c762a2c1344dbf880a22226dec1bd165136ee07881fc9b7314a42fd8475174e179268ec1091a3936d631e8268983b0d1c6da8c1d077224626dacdb5128136de00a800d103936d61d0892c9b6724dc1dc897a924724dc1d089229b630e2c14182c69b5f05e40be81990186075a6d6c3e1072d36ae00d8013003a007a6d4c013047511b6238846d1b4f125400d801d0895369600d801d00262072550caa1069d368e5dc88ea898315642604da180a2015428c448184f6120246cc63d11b136560738d949b3f16ac11585d29b3b0c343364b3381ce325a58dcb331636232a6c5c345003d12a6254851299d7119c6758c9a818f136c6c540a7814e031a12dc0a704b535ae0538d6a9acf029c6b340cd814e03326b2c0a71ac92a660538a98910f029c4434a25814e2892009c0a70025006e053801a810f029c0434893814e224a573c0a715cd0c76053831c803b029c00e4a29814e28a2526c0a7149928ae0538a2a8157029c0554999814e26624d7c9af069d33f64c683b912791196031846519f9366e4f788809b3300fc0bf4d97949e25041e188ea88df043c2378506917b22f446483b91169365622985069b27138463b4d9187c228126c7c4ff0082140201ec041007a05f257cc5ab16de1d4a260c4c115f136361ef8d588f3f1e7c1a74d8b8a4a26526c4c6bf0d8209a26c2c5771afb13846954d7b93b20d4a6bac5ed0b8d35ce07380fd1aad35c664b897698cf26344bd847518cd3586296873a9ab31b0c3724d57992e25ea4b6c405074210aa053c96d0d3a14b405344bf897e10b26aac02713a926461da89909a1b19443a44d03862e10ba0ddc4c903751dce01289d4842f002c3b98216936307744d84c87821a02140be4c6d8c5e1b3a5ebcd5506ad2cae112823909be113a538c6270911130653886cc83e707cc12b44bf98da19ca053c4bf014e1304289851509c604a2560c68703ed29961db8bd694bf08d45894963974e17a215dc2bb02ed242e1148039059d23ce1998d56912f0c141da842890ab0834138465987722a1230cc5ab170d122654782f7937e2a12054c33702460dc204fc2f7013e02861bd893c813f196417b809f07c21b0c35086e2813f1b0c1f086e50d860f8463c80a10d860f8463c896306f2242c05480a7013e122421280110846102c1958b5111e602341da81d715821212050c3430d860f842128a5f112e0aa41ca885502aa) (ReplayFast.packedGroup 6 0x2ee41cd82ab05de36b23e1c93910fa234429080fd09ee13f46a784d308a600bc34e860710e61f0c477c8b5037214b462e47c387061b2c445892f02ca23bc49d820304261f0a477c1f90bfe174c2d5893c90fb07e41068205127623ac320876312792136001893e900b2cf44024059800624dc02c879b136e0cac428811f12ae24fa402c6bb0de224f432785e68c0f148434e860685571b0c5b7863f055624d23eec6f11c661bca303c4f709a619e4379852d0ada2ce449e457d84ba0a1a062c81b0ff6148427b858b09a615b457640039c46000c06289731b6625ec20586af12ba251444a8be7193e1f243e5856f13e6266c42e86f10cb22cfc30384a70fbe33240fc861b0c4e25dc3b189748ad723044ed824d8ace27120c0c05d028103162058003018a03f44c186af077226a43cd89a313e61f3443086f10852198432c40c59c46000c07e870114da14840e1895912de03141958a01030221d43e989e10e461ec470e8a52830329b419580fd038614845008125024625bc45489590302294c64c898918ca080c384898d049a1f24169c9b7199d09363ba81c319621f7439b418181fa070c2908a01024a0cac3d189a30ff6206c3e68b991aa2155c16940c594da22a44ac852101fa0c4c4f287c90f961f344f9899b134e1d4403a8e35041a32644c4407388160312001c00312e6388c039824d017e06046de88be830325cc20281c3073e05941fa88f51a020602126c3e1049901ce001807312e6093620588bf14ca1f2c4cd83b701ea26a2039c56b02ca000c4b981c31c4615f405f89230ef225dc12681f9041a01ca2bece23000615ac3618e2b0d3a14b4372863d108a056c270887d0afa2014396847512ed20160ad8a9102fa020c0eb48018a2e1a4c5214181830209743bc456b800623d44b98e23076a36743e489b7199e25da0c0c3b511b6225c6ad897717760b02001ce23000615ac0c0472789aa135c0a7456b8e4e0f7c1fa8925080a15aa393c8f7092202fc1f0840b0ad512465d9840513461f344c841818816000c44c8961030215ac2488925176631ac35d832d0f3606fc0d787b313e60e2420086f30a7a1c5c40885748ad723044ed8dfc8923124428889a30f9a10ac0988c8c8a2303f44d4449182ca1b0c365851111ee38ac2b587cb0f5221b4248456b82ca03f444c89490d96266c4d38b4d01020914340832f066207e455f8bc314fa00bc29b870d100215aa288c0fd061a26443e487cb13e6266c4d380810d0229dc69b8a128303000c71183b7076a0e8447b80bf0d8606043e587a910da124428f8c5f023e26e2248c8c10d8638ac44d832b18be048c0928727035606fc248815b1a8e213437244918d86029c44d894912c236ac7008511092223740108bfc8e4f0cac36180fd113225244b08cb1085a35b418b85110a6e056c5f58e0b17722f0c52a88ef18a5144636180a7113636ac7008a7d045212420c0ce2300060ed447b83b711820e8405f86c31c5603f44cd88050a3e1a7452989b903f21c9c53e8d2b023e06040d58a910a221cb253ec6c3014e226c6d58e011562021424849b98a8625fa0c0cc5f0f4e0602393c0a711361384271844f1bfe36aa0c0c6c3113225244b08ca702720c4c1818317004a01844ea872703022ee44be82030e1225fc06881290a85235631e82a3059120164cd8e2300060ed447b83b711820e8405f86c31c5603f444d894912c20cac529880510ea1f4c39187b118be0db4091812503ba26e40d581bf0dca2ee431e897d1b5608546a384e11a562354041857d1bb926e6658842d02820c5c0128a7e900b03f446086c31c56226c4028a0103561b9431e8dab02b6351c426c085057e2132402c0fd1336294c4d388c10d8638ac44c89490d96047c09189b90dca2ee431e897d1b56080c29b815b17d62f0c2b582150e2a20124dcc9a70d86029c27b89b90cf20214379801f0ada0d147008b191b8d26e64d38d3d09ee07e4269867915621bcc6d5856d1a55000e205800291d3269c5cc899b0d8634f41a98557065219ec33f884b0dca0e543ef861b050619443a3400391d20e7c00148e981fa03123eec0930386148453e81411c4e1d322f7c45509f9000e0e1852101fa000c43a886d10e61f4c4f087230f62269c40d8cb1085a2b440a08447178a02d402c8349004a37ac1b6405981fa294a001c0fd0a42070c4dc8e23176e02fc70b8003062e132421687cb0f9a1f3c3e8899b134e1d443f3881b088e2e640a080750b1e01642ab8d590c3632d433a86510fbe1f7442585ef06a6080c2e080f10e19000e70b80fd0a42070c4dc800311d126e60258a008007070c29080fd00062ef41958a01024a1fcc3fe89b70fa62784391836d196210b4529814104be2752474ce17038614845c981c30a4203f44cd89a71c6a0d244dc8a010246049447487c90f9a26dc3a8836d028207740128e2491d3148407e8b991c2e070c6588e29038632c470b852101fa354427b84fd103e19e4017872311d21bca4dcce170626082c4f289b917f92e4e3e58815172538e62ab84c70b1d3876658842d02820db405a8e1c9c6f2f547058e090606160c65a4ba3996210b4705857117452e4e658842d17a22e8c2b88e0b197a2e4a71acb9906a62bc433d8a770aae1bc4719c57117a936f607a8dbc9c632644717c7cb13363212716ccad140e))) (q (q (ReplayFast.packedGroup 6 0x242448288830d962f440d9858b0b1e38e42b684c90c0614b434e8e1b0f92208c2168cb1097e15f4335830d0e6e21d419988e700661ec41b78911023e20022bec1c317ce10b4658830d0f7912fe216831717450f2e001890f0386097417883cb073e35bc21787c913e6157c1f084be8abf02fc35d84050d3a14b437889130de630ec5d644bf9162156c205834980060d2448743cb85e2000c48783cb081609746b781c313ca1f243e689f30f02244c61d869b08ea2be448885ed04da091c2f1864f097e160c37a43cb8006243c178840b069309746b781c30a42241444189e50f921f2c3e889f3134e206c5e8858f098a131c26487dd122630ec33c852d08ea2cd427a42f1800624520c7c6c3017d03264f78dae801712340054079895a002e2398067019211e2001c003126e002c03c8701127e063c155cca311a1063e1068c99127503c607e85210ab234f440a81c1016e1e72062ca0718a62e6203cc0fd127214844a085591a7a21b440a86af15d2222c49789330c3e18b452b8d4d0fba1f545ef400b818a002c001884d00f224e449b852101fa222c4978933070603c445a81b90ab60aac1e5893b04060854109818f13362d341a4855e831f24cc3a78815027605042c7818f05e1157e29080fd134e2e6427b84fd1a9e170c33c867d08aa1c343c487df0ca21d1c16dc2db05250f2e2ad81b90d86148407e83cb169a0e7c1e08da2879724cc3a78815027605042c7818f004a0bc6264841b13a90aae361820d040a24ec6e888ea81e31b0c1c1893907fe1b2c49b852101fa222c497893302ca0f8463180f111a20aac04f893b1062080c10a82131ab223ac31e8645010a24d429b815b1a8e0cac20e841b072e06ac34b8d2b033a075c056873714fe2874384813b02a2135c39e874e85bf191449a40c580160ffc0018939126e03142ad88b5127e0b7c468807907c2157a16fc003126e24e41e582450f421f9c4d5871f0f46031449f855b116a152c2ab800b00f203f449c85210eaa01d43fd888b125e24cc1f08d5905e2186c49d85ed1aea2cec5d08bdd0cfe19f422d82df18021f7c386818b031e1d021e5c003126e24e4062893f0ab622d400583ff073e0f2c46880790abf1b2c3618c63013e20c449e85f900c614b423a854308fe27bc0208dae8797000c49b8939018a152c2ab800b0a4203f449983cb127617b459d84eb0abe246435d832d082e10641a9879b0f4620843aa87fb0b4601d4600455f927214842f68b3b08b60e7c2a583ff01fa222c497893311d21d3c03a8a530f4226ac0198bde87970e7c00189371272031449f855b116a002c03c82f196de0ffc3618d59177218fc49a815b072e0e4c34a834305e207c449e40c5800624e400589370a4203f449f80c5048a1e8c3fd84f709a61a742be88d111de0ffc365841512321b0c1f08c63013e0f2c41842ab87c20aaa062c939126e24fc07e85211a7a1d3c2be88d10abe22d40dc813b023e1a7406287a314a5157e1ff8079127e0e7c07e86cb0d86318c04f883118a60f2e29084fd08a6180c031852d168a11fa18cc22b0abd0aae36586c318c6027c418823105561b9203cc4151231016612e837c8017000c49c8059126e213400580790ab622d407888d1063224641968be30f3626dc4f988048633234403c855b116a07e436580fd0d860f8404f86e50c360aac49d8203042a084c4758e2b0c7a24d40ad83cb0cf631bc18c43cb8a96155c445892f12661c1c43a887113c20204194867f10960e6c3ef82831a190c6610988eb042a080c2ad88b507c2148407e888b125e24cc33d86790d6e0d4455f82650f42170439587150fce034441880851a8e06ac5888aff00c103c61028d13063101e629080fd169a21b430387a50ff9002e4268003127201640fc8937073e01e42ad88b5063223441e589190d760ea4475855f1276080c10a870710da269c35d8203042a1c1c43688750f6221c42a585570a42222c497893317de03c438a800b123e09943bd86510e920a3c127884e81e30cec2dd80f08e0f148407e888b125e24cc37886f30ca216141328a0102461c522afc5ff0c8228221e5c93900f2156c45a854b0aae0d241cf81f90d96222c49789330706356404f82ab1276080c10a821307961efc3e0870d0e22135c35b85a30ca2357a18cc1f90d9609741068205127623ac5dc864116de354c36189351a522b7c55b82e501960c9a03cc34912721484445892f126621f403c89190d760ea41d583190fe61fdc4db87b313e6205c2cc84010de21bcc328856f097a29bc1b681230b1e07740e08818863323ac35d88d103f2148407e888b125e24cc5cc84f709fa353c30384d30cfa114c017886d10e621c434e87e70abe24ec1018bef08aa170438a870d0fca1e6429686510e8e2e4462e828f03820c622afc5ff19d901e649c887d11a2148407e888b125e24cc3e187f30ffa1fdc4f98723102e01e445a81b90a9e05042c7855f004a1324341c7dd00c21adc383872480f31fec361838306920e7c49c81f90d96222c497893302ca027c6ac861b055624ec1018215042623ac1e58e2b0c7a1efc3e087c5126a1c3439880790a6e135c3f286b70b461a0a03cc7f7102e1fe429084c708aa163c3a281c100f10aae36185ff0c722ee431f893502b615e441882ab0d2a00f42e942ab8c7218fc49a815b0d86) (ReplayFast.packedGroup 6 0x2fc361833d0dca130c36186e50c36070c2908317099210b465a87c90f9a1f3c3e887510f021f9c40d86750b1a17ac2b686e90d3a01fc03a83790c9b23840f2c52d1be501fe36186e5067a155c2ad852101ce03ec075837906ce01fc47088ad119619340538233058a34545e3407f811e017c39c8d3f04d601fc1b482490e5e2b6c386400980060bc403581a10a96155c2ad81e50cd2001e35d8521000e00243e487cb0f9a27cc4d387511c2e16643788401070b1944600400983861b2c2168cb105f60c4c1bc8008852322dc083810d0885002635d8383006221ec45688cb11a6235c0ba8333070a04940918107021a1f741cc87ff10ea1d7411087bb029e36c2003c6bb038614841bc82910f921f343d989f30ea2385c2cc86f108022f3c7058651000e0024199881885231aec0e1842d19620c4c43d88cb11a6235c1998385024a048c52487dd023e281c1cc871310ea1a743ae87bb029e0e2c148870d00421ffc1a084e301ca14b44404669817e1b0c372861b0386148424e842d0f921f344f98751179e04ec08f8e170a96155c0e181251c6e2544333c52d0a85127605f855b093a0c4c1bc85a7915a232c0538107021a1ffa0f2c00305e201ac0d0854b0aae070c29080e703ca10b43e487cb0f9a26dc4f988250ea22f3c2d386bb17a61f722d3ce170a96155c0e180bf0d861b9430d866706de049471b84490b4d199e33d867f0fba169e4768a5f0e5512e61b78bfd023e150c4a841e581ce0de427680fb0a96155c24e86bb06060c4c46b887b11a60ccc3ee887510da1ec43b58a6f06da079453f449d86f2156c05f86c3067a1b941b38313115a232c05382c5046634543ff41a1893a068205bc7cd0fa21d4440d80b70281127629081c305af0c5c2648ad7085906860e185211002068405f81c3109a10b429086bb141e15c425c8667093a204c40f881513e61c8c4d386f1028213f416b87130e52009e013831300c112761bc81c30342199c05f884d0d962d740e1842d17ce148435d8a0f0ade12e41898e3911a612741c2887510da048c39189a70b4e050401384fc8ccf02fc0e1884d16ba10b429086bb141e15c42b784b901f603ac1bc8667102626dc3d989f30de20b5c1cc83130eba250c0a7833311e6078c1c546678a42070c07580fb017e21345ae8be70d96169e2c7842d0d76283c2b8856f09720c0c1898e390cce19a438b894311a612743f285a710da0a443a3484d8a421f243e587cd0fa227cc4d3875110362f3c3e1c6bb141e15bc71c8c050fb906860e1852103421f0c43e88e9109a02f405a8b0091d30de4189887a90fb15c40d98a0f102a21ce4d38af6909b06843e18379038614844398813103e20544db89f30e46269c70b814109fa2bdc222884c90e7070c2908bc517a2163c18988d3060632f443a886d0e46269c0a08d5509f9213601386f105ae1c4c39b87290f3a0182402c5210b1e2f443e487cb0f9a27cc4d3875105751f0e0e185210f8a200418b87c29003012c024804d1a691f160e185710366049450788130cf626723e1c0f707061b2c3e18813103e27cc3e98e170af91f0e19e80e706f20d9c07b86c3038614842c5856d0626232c4568a49046638ac6be8e010ffd06860e18521085a1f243e587cd0fa226dc4f989a70ea21e0440d81b30b1e1324290858f17a22f3c70b833d0d860aec07380f701f606841b38c051a0e0e541bc89ef03da1efc3ce87a50e6d1efe19e88cb115a08cc6e387fe8f7b385c70542bb8a422f3c27e8af7093611143ee41a18a422f4470b833d01ce03dc1b38379180a068471c8e0a8343039c36182d10846379c0d0839b0f4a232c15d88ac8f4b092c135812d06e51e7662b8bfc80d7102c0354799804601ea35ec6e30d861af2035c06b118e156c07b88a512aa070c2908799077606f43e487cb0fa227cc3b089a7103605ac27e8af717a2129403687dc8f331c0c3a2c06f11f90a2663487f280d70bc4381896b12aa229403788fd061a070c290842d0f921f2c3e687d113e61e443a8881b17a238e45ac8d910dce1ab4444861b0fba0e8c15b82b100d602bc146828917e20502398c4490e5711142e5894c8b070cf46e38c1106cd12760d989d90de2126635d86b70d720f343e287e48797126424e8ca885e3000c48783cb05e2160c2058707873e23340e187071162181c4ff842a8e0f0e7c0e1816507c21de405f45838816000c48783cb119a0bc40e18521120a220c2c188b101ee156c3038813103e20544f987d3134e10b461a84fd062e114c383891112962e6422a86790fb91c1e2ff86411659181e2ad80f7038614844fa856d0a5a180c70d874d16e22de22c1c003121e0f2c46682f10386242448288830b06155c2a586071026207c40a89f30fa620942168cb1061a0c5c70588e70fba15c418c8677196e1bd464a89108c0f000c48783cb119a0bc42c1854b0aae059430389110e0e02fc2af88750f6229bc5d888f28e0f243c2908909120a220c36583830d861c1c3e489130a1f27cc4db852d0a86143c53d470783862f9c21684bf061a0c5c43683cd0afa20943e085710e2216343358ba08c0f233430189130d3611d457c458382ca070c290890911061b2c2c18813103e20544f987d3104a10b4186831711ce157c1c1857d0ae21bd45078cb70cc219dc48985c7196624422c1c1c30a42)) (q (ReplayFast.packedGroup 6 0x254133809313c902d621284e70dd2102c21284e7000600240ac84090d5e27041d38889067a14842ac81c3141e15c41cf813316da0de40d085a7115a232c1b380a704661efc3ff811f01a206cc409881f136e27cc3e9872306de0dcc378842d027e2b4419a82e1016a03ec4a141b3884a139c0ac8003001210241bc85210ab21abc0e181a113820e9c444813311962db419e839f0b4e2b6446f88d3100206ca0d0c521038620042ac81a1102a1cac4d38c0483431094273800902b2000c20483790a4215640e1858f0d5e283c2b7831313ca068415d46e982b200243748a5c87330fbc1cc472b83861484409881f136e27cc3e9872313ca06042b246e980121c02334c41313d21662251c5210f921f3425187510301194e3d4874f03022e5a2b2c31105fe07921ccc0a70732029c19e8b13046620d40ab8daf1b8d060607d8180894727cc4db8bfd03ca19ec19b83350de21c3432942bb8f9a1d443e589a70f9227cc0e18521012a0aea204c40b122e156435781c30a42283c2b785710e020a2614489170d5e24244828883103e20543e9885d13ca10243664289922e14842ac81c3120a220c71c8289193224421e5c0a714c105660018009122a102c0ac4399820e0bc6086883482b3056429081c3114a263c3578559138227141d388fd1112231c0538a6114be261c1788df710290bc64aa85590d5e06ce2c781b305131abc507856f05ae189c3ee8a590d9906ce31983cb164105664c781338d5e0ef44e0407f8366387a004c2f1001201fc0ac840b06f204ca135c149049e15d43f4877a826723740db826b11ee0eec1828427036e03dc3e687510f96269c3e489f3136e22644a4896102662f6c07985730f3a2ff40928807177e29da135c8dd036e35b421681330945056603f82f108160de400482f100fe000c1cc88dd060a056428f8133085a04c409b82890efa09d44bf85ed177625f2099c51f0f921f343c08289023e04cc2b2826a851327cc4db897f08ea258a0acc961129223741828159037e06bc25c86cb12fe19a41258655051221d43d8878506e604bc13542898de21bd433d8289176919a646e8899129225843898737177625f42f6862b0cbe2fd41368abb0f3a135c3d487ad134e1f9c5e18bec8cbf1df43bf89b7183e1e720acc94912c210b43e487cd136e27cc3a887810cd2017c02e8bfd0cbe19ec0ac4669827e09ac333c11f0acb091c2b2465f8f9227cc4db894912c22ff419a8a7f12fe11d429689628ae72acc216439991ba23dc6b6897f0732147c23a8a4512fa17b42b9842d026204dc13a877d136e27cc4b145738a3e1f243e689b713e61e044b1813304e90e6646e88f712fe35b44a48961094606ac0df81af0972199c1cc84290f921f2c3e689b70f02197a1ccc8dd113225244b086cb0ae61bc432a83990f820f341c180308ccf25244b0887510da1ec43c2865f948a25f42f68c1f0c9b09b413a8bfd049632ea2b9c67b0cf21aec24c83cd17861f043f98399136e251a25cc0fb01d604d4095895306e6283413544a392fe22644a48961085a1f243e587cd136e27cc41287510f0229144be85ed183e09b413a8ba10496092402f8b4719ba2ff407587370cfe29dc38685731aea172425187de80ff2604004c2f100120f6c03f80bf016e06f62ad80f7080a070c290838515a502de1f98877116e22ec5e483db017e101435d839f0386148421587c90fa226dc3d989f3103616643788bd1066629bc479812314f20e2417081e3051a053c3ad875d0ebe1c341cc826501f602da03fc2f100120fcc46383f111fa24ac035c55b01ee070c29081bc801301ac17880090816070c290807f01ee156c0dec1bd070b02dc049407f80fe02fc0e18521074610ac3e8881b17a21f343a886bb0f9227cc37885991c2e1f2c4d384011c72194425c8385012a1de225cc52103860e8c21587d1103638e418687cd0ea22f3c3e587910f9203ec0f382d70b1e01ec32f82b680ff01fc07386c303861484186842d0f9a1d4409d811f097202541bc85a98cce238225cc0e706d1024e3e8881b0386201203fc07f0a42070c4008379067a0d9c361830d085a1f243e687cf0fa227cc3a887e71036385c09d8bd1023e04941b48093012a234c45686e51b8e14b42a1861b1bc2358c01d4369838614843e68751027604943e8881b1c722f443e489f31c2e1f2c4d388010d862014372861b177a38da0f2ce1717fa1e7433d8cf080ff03ac07d83790d86070c290830d085a1f243e687cf0fa21d443f3881b179e068427686e50dc6186c353807f09922a1c65a858d0ca215b437481e51be623820f2c7810ea2017c69f85ed04d60da41248adb0b521dba03fc1a10a42070c21687d1103638e45e887cd0ea22f3c3e489f31c2e26dc03f88d30fba38dc33d812506dd01fe29081c3085a1f4440d8e3917a21f343a88bcf0f9227cc70b8781136e03ec25c8a770ada15c403f41a18a42070c21687d1103638e45e887cd0ea22f3c3e4878105ae06cc2c5856d0c9a01fe4f98e17136e1e9470581e512a10026205806b05e2000c0d08009011e01fa04ac1c300ea0c443a88d20811f1aec0488095011e070c2908317085a1f243e689f30ea21bc437986510ada079c09d8075023e0de46b088e083cf1ecc2a585570ab603ec07584ed17a609943ef870d0ebe0ce40a781e680ff) (ReplayFast.packedGroup 6 0x244c186af0ad6059401080bf074e024c49687c90f9626dc3d9885d167e1b3c2b18551011f0ccc0474093800e109427380091306008405f83a7081615ac0b286af129222644b0807f866601fc035c85b00d626dc12488f280ff2cfc36785630aa201fc3e489b70f66023e3048a6e80ff0e9c12e8d6d085101ae19983a70d5e216c43389b70f6627cc3e98a6f0822104c53c8389163e1bc460a802781ae183429e881880431094003840b09ce00244c186af004237941de87cb10ba31b2012c22514cd008621284e70006001c487833d081600244c1856b02ca23dc0538c0f06ce08cc00f81571b5e345407280890d1e13947004007884a139c0018007122a10942738003000e04cc48b80b508160084383802503c21f244f989130abe1b0c2874025800e10942738003004202d4205852112122414441807f00d602fc35d80270a96155c04786bb038624244828883085a32c418b87dd10ea1c8c3d88141004a104c4ea40278a42070c43e802680d701fc003842509ce000c47380b50266245c2058021119a1c1c03588b10a42070c484890511060e0c3618e2b0126152c2ab8d590632186c31e891114e6056c04a87c90f961f343e789f3134e1d443f38beb028213e401285c1150e1a0a04ac1c317ce10b465883cd09320c5c3e087dd0f161c4443686510b461d1c0ef8292812714840e1887d03ce0b5c2be407f800e1094273800311ce02d4099891708160084466870700d614840e18909120a220c07380eb01f6024c05f86bb00fe152c2ab84ed0632244410b8c2b0f96205443684be80ff14840e182d700fe1f243e587d113e6269c40d87c280ff1aec29081c3141e15bc2b882d701d632c439b8a1d19ba053c19c81df07161ee43da881b10da01fa049c007084a139c00180b50266245c20580210e0e01ac45886c31c56356431e819b14e501ae466852103862424482888301ee156c303887d102a21cc0134021884a139c00180b5000e04cc48b840b004222c40358e0307c20784047c7c913e6157a035c007084a139c0018133122e02d4205825d0a42070c4848905110635bc4f2891318761f243e687cf06921a6c4f987510fce152c2ab84750abe06046ac8af90c3624440ff85ed17222a1c1328e370e2a03ac090857280430974290816501ee156c70680950125001e099840b000e263c03580b503f2023c21281330816001c4c78367067a0ca40e188a50a42255461f888900421aec0de8669027e23f40f083a30f921f444db87b310360dbc1b6838917a207745ab408f8266102c003898f016e023c1f98889037a231a05bc0b701ce109405a81330816001c4c781c3114a14844aa896b118e29840ed813f11fa07843e487cd03ce27cc3a8854b0aae04ec0a08123004a1c343ef825f8d6e1f820f3c52103860e120f0c1c317ce0abc216413f8e0601ba05bc4250266001c0de8e21131d01ae1f883f311fa01ac463402f884a09741c04007881604cc1bc802f11ca001c04783f3017e06f44564007805e0de434e813311ca070c05a81f9016e02fc0de88ad000e0d9c34b8341067e1ffc3bc83a31196021c64386a71b35001e0178379016e02fc0de86690d76235c469887b026623940e1840b016a139c0738779004e0e8c00340b788160de4017813311ca14840e180b503f20cf4361836701ce02dc2d3830d0ae6047c2d440b791ae234c43d85210ab61f1401386b915ee27f405b40278a42070c16b809319621c6c392842d141e15bc05b881f102a1c8c4d38141004e13f205bc1c30a420b5c0498cb11c7212fc43a87230ee60502017c5210386102c09980b5005e0e7c5f387cd0fa21d4440d8bcf03022f4404780bf037a02da047c3db07ae0f6447f806b119100be29081c3081602d40fc802f017e1aec0de808f06ce0ca44008669027e1f243e687d1136e1ecc4f98751103629bc20888f3169e1bc40c08bd102460924130814117a607842c784ed187a079a0f0c70f097a1d7439a413f8816253a047c02f017e14840e1840b016a039c4a787c90f9a26dc3a888f304c20502017c08f0a42102c05a81f9067a0d9c0738095005e0da41c18be713ca0abc24e402f8a42070c400813f005e050422289b30e9d023e29081c3081604cc05a81f9115225644b7872b011e02fc35d83330cd2097c073836704c613b40f089e50f9227cc0f388210c161bc20f0c3330d760bfc18887370ca633740f0876a84c71a5405f86bb0d3a070c2c5856d129e1f244db89f311e62a0437882470d522d044c6425f838614843958bd1012a00bc2ab84a313ca099c12f81410f4e23ca047c1330816070c290895911521cac5e8896f016a07e4212833d06ce039c04a802f0ab6155c46484a307322f9c4f282af11fd00be2908095038604fc049814113ca1d343a789b713e6269c2b2802f09f9001e047854b0aae001a05bc0b7073e2f9c3e489f30b321f343c087b3136e1aec4ac88c90aca0fbc1998a6f11e623fc1c4812304c62aec5c241a185e22322099c42509ce000c0998915084a1b2c3808133084a139c00185590d5e070c290840b141e15bc2b886cb051104ce35780b503f206842058b6d138204cc1cf83a711120cf40ac83668367298446341a18a42156435781f906f2102c5b689c102660e7c1d380bf067a0d9c07385a7012a024c4a7415991fa0f2c463413f8a42))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4441287810fce1bcc15b8a1104ea19d424f867f043a06341c441a18dee1b0c0d086e283cf376c4c241a187b6066e61d8b951225063e01881ab176d053e5b786e70d8218fc6d241378d860f6c37141358c8a1b9a098c3a1031e1bdc1cf86e2825f215c3cd40cd86e60cd4127409584662c4a047c33d118a079c47d4009884a0a1c0044021835e2fea004c009029e04d4004814f11ca102c189808f004210b2047c00911ca02541cf891708160c4c4b789591152139c0d581b7035e06fc06687a90f5a1ebc4d388250e3e04bc0478030825f17b41898bf50eaa06fc0d784b904ea09b409781370496254c693873709ae353c3a0853b006503362f6896f12b222a406680bf082229bc5cb87370262197c5fa40cd8bda0e7c48b896f12b222a41c1808f019a1df43bf89f3104a066c314862b09320f343788d7f0f81066e2f68d750b9a19fc22d8bfc819b2fd4326408f867a23240fc820906ce23fc066808e812b00240a788e50816025409acbbb1311025618980210851023e4648107034100863e787e7062617b45c887cd0f022fd43e489b712de256445480070a6a0084314808f0cf61ae41b7836d0fbe048c124870c811f1f244f986f30ada37ca010c5ed0f9e1f9c3e489f3136e19bc3278a7b0d2607c2004c14f084a023c1be840b026622b4004839f077a0e9c46580bf067a169c09a819b004100262058133012a002430d862f0ec608d446540098b5617c4357869b0d9e122442d830d136e27cc46586f1046a193c09a85e1001202fa04ac13311ae21ec357885911be1b3c42d886710c226dc3d989f30fa6209c378842908561954332830d062e06bc04b877b012a04d405f88f3066609861c381e3049d04d646585a7162502560fc80210b8e173406885a508b6250a047c6af029e0c4c04784b709762d3c10b887510da21c42f585ed13c221743f38965016e19c42d588f10c3617440fc823512120ee4122408f88be053c205808f073e0ef41d380bf17760c4c3578095120a220c48886270bda09845bb842d0caa06bc0df81351bd2154436640958d5e0254133862704c5099e19e88c311f2029c6848b130466066c40642638d5e025418985ed16ee194432a8267026a3034366855104c210b40d581af037e308c1318ce11bd1098e0538291162605e41198157088509862f687c90f9626dc41282891bda0c4c2f686af16ee195409a86cd0aa2303432882630fbd04d62f68313000e1604433886110c61f4c3c287f7104e1f9c2168675035e04d4139804d04c20a2622284490b89099e2f6831311da21fc1308c0d0d9a15443ef87e504c610b40d781bf0e2d098e2f687c90f9626dc412845717ba1c34091833706dd098642d8867136e1f4c3c2842d17ea06bc0df879d0e6d023e3578095062610a43e487cb0f9a26dc3d989f310ba1e0437880b7181a32fc54286d10c9e197430d86270aa209544a6891111f21f7c04788c3129a22740538d09162607e4119826d04ea2034124805d01a21c3209ac049026e04d424d821c84b7029c0bf8179010a055c41742558d3617c42d58bd90ec50936222894d0bda29d20a7c98d029e23820f0c6af181a102c547840708561b4465f8317035e33620cdc01503c1053e0cd814e845b0b3c166829d064d087602f8adc842f2d3c4f18bca83371abc04a88c503360e7c1de83a711f602fc19e81e784b636dc61b8b13046620740f0c1571a2a05e40448083149a1b1c0dece010d8a006a0cdc40b12a225a418986af14e22a3c24489850f921f2c316862f136e1ecc42e88fb0da215440cd808f811e02fa0cdc8c504b630dc52f414f8d5e109418988a112d22544489840b065633f46688ca510d2122443387cb0ca218b4368899b0aa232141a88dbb0fbd04fe3178488826706dc1264095877e27b44df8094824311cc23d40e593ba13ea06bc233044220ca05bc3bd1a2102561df89d680d70f6c6eb40218042089c10e822d0fe10086465823304421ffa004c24711e5001e0038981084a139c0018007121e00241bc88dc8013001c4c08007084a139c001890f0816002401088f7060a0e7c035898307b60fcc05f89db084e1f244db8a6f0cce23ca035c42509ce000c003890f0816002401088f7060a15ac5cf82550f9625f442e8d0b0c360d7c0354093837e1cda010c3f107de15ac4c14009800e26040038009004208244be842509ce000c48781f908160974049898312fe1a6c3b185f10b5618e431f8dab012a02fc35d88790f9202d64db89f311e634b437840958d820cf44f884c30a8e1784683839b05e607ca049c305000e0ef4244861b00d71d8c4bf4021800e008447b842509ce000c487800903f2102c12e806b16260d9c05f86950d161aec6b6897f1a5206ac21687c9136e27cc47986f30de2091c2b6864f0bc21aa46fc406b80d6001c01084e70816097405f8d6d12fe34a40d5842d0f9226dc03fca6f12b623ca035c0070042260c47b842509ce000c487825d0d8635b44bf806b02ca0334607406b8d36102c4ed842d0f9211d42968df30a8614343964021800e23dc21284e70006243c00481f90816226444d89610d5e15ac0b28c410042303c00f8b13010a02fc1d3806b0d9e186c643817f059a0b3c1728a988043001c205856b02ca1abc47b89491132258405380bf074e01fa004c42509ce001c205894912c2) (q (ReplayFast.packedGroup 6 0xbac512406f804e002418c88e3000e0ca403088c707e601b444486bb0d3e102c20086f10de6193c2b6818f11fa01bc10b86d70c7a191413484e10a9227bc5344217844e0fcc3728a170d7e1b04530827f1a2d063e444840b12d6229415683a313261de43e48021136e1ecc03bc77704c101b646383f3114e0cf436182630dca0ab4261806d039e29344f7816d0b0501b61f9806d18220d8c591406d87e61b0c3728077067a1a7c1b38a610b6209444f885e918b2142c284864b095e165a030c0070b02102c18c806111120ccc35d8ad3074a085a030c1b706520024003840b0632238c013806d085a1f244db89f300c2147c2fd81679be629ec2b6869317d21bd203bc69f0b5617d411789f11b261742036c2fb061a23f411382af16262c941ed86c30d3e229c372864504d221ac2bb84e10a92123c4f889ef006a14742ee85d90501018601383db0d861b94004840b031e047c1948007004e018447e863d0c8a09a42bb84e114d1018600481b701ee102c21687cd0ea205043e589a70f221d840c78125004e0f6c19e80070b02255445283190776059c036807700e238245df88090e520182194c009131509fe13f8a2484c7098c47e431984ba0202188c013003a2f1a06bc0d71625060e0c181870cf60dba130c3330d76098447942b393e626dc32a824b18b506264f989b7031a062453b836e82cf1b0c0b381430dca0e6c30d82b281cb115431480e485ff0d2c4d842458bfa0912176c04905d909161ee824485e7106c5c5425b87ba096a178c4151c0d0bb6057879885cb112448f42e1876e28fa16bc3dd16450b4e34f8db885a317ec23242bb87c2351a157c3df11a90a461eb8a50837b0f740de42898bfa33aa143c5f51b3d09e634d8e1484d70cfc6b441f385da07ca133c67d09f5079e4f0876717ae0d440b380291095009e004898f004e0ee40048955114a25ac0f34131865e04c20f0c1bf062e10b2013c40b0266021c040825d00122554452896b04ce22241d383330ef206bc0df81e1136e1ecc01388f303c629e20f0c7c910b60782013c3330d5e26dc3d989f314de0e2453c8b1f0de2100401342678816021c00488fd122a04cc0408263844e0564589413f90b6219c4f987d30de219942144087877a0c3455280b681030024577403d877e245447e888902b2297a004c009010217fc0038c7d001202042ff8007084a00f409f898d010e293c45e8c1d0456367c3b184b10c7636144b84087827e2634043803c827f00f407e86af0772102c19589a911221e6c4d1804b13e6384c3e68861169e078201ec009010217fc20583791226245c34d85ab026622c409f839f0daa3734592822b1b3e1d8c258863b14e6056c01e86c7110a20bc42f89bc827f0024003808106f2245c48985ff0b02098c11588e7061a04fa131c5ab1212220c20587630ba6186c2588a8509122e9442d830d062e0c0c0d789f311ce1c5c58f863b102229cc29b8574848b175c2358463037902060408009000e08763018c7c831f06dc07b8572825f0fcc63c40cd881604bc4d4408781fa26a4169879a8103021c21280cd18e202fc35d84050102262444e894d12220cb45db8be3035e06fc3cd89a30f6627cc43083890de22c7c29e8de88103101435d8081122e063c4c640cd810e03344c4889d129a259448883b903cf03f44d489a30f9a21840f040cd8012001c06689170816263434d85f90a6a2d8c10e824503ce1bd2122c0070ada11d45d5873b1b72176c08f827704f21d4c64686110c2a0e7c1648a4e843b193c23a8bab0bce1644240418f801217e434d80070a6a063c0f3c8750f62333a0c7c6f1175a1bca066c3830012097400386af0c4e02041dc83bd120a220c48489130816063c43a886d10e21f4c3d8885d0fce3034366855103ce0c5c18180cd043a04941b783730cfe0cd4127877514321f541498748843b025c716878d05260cd40f1836c819b19445ea87d5024a1dd4066836e83cf1abc606840b0bf2242444189050c4e160421681af037e37a433884c5099614d43f687eb0faa1c6c30282d10cb6179c23a8480831f02041dc840b0012244c2fc869b0d5e001c3788b1f0c9e15b42958baa812706bc04940818c4e1abc0038a8510b6219c4f987d313c22d3c20586f1163e10ac32a856d035e020429a8df2810322844a88913048a020410a82030263212c66380211a05021e1bc8009810e001c00481310dee323c4704131810e001c00481e7119a04c437b86cb09ce06840c780be834336440d088ad11962c6c1868a3e83cf021c00380090dee04dc05f81e7073e0e941d188ad119631e409a8cf317fd079e00380090dee021c09b80bf080a1aec2c084e70666079c56982178f9226dc3d989f3082623cc53c838908021bcc0f1826a83cf1b2c640877883431b0c1ef86e2810f001c00486f71932001c00486f70a6a2d8c04381a103ce02fa0d0c0070012021c37b853516c6001c37b8d9102620d1c1898d87147e2312043c009000e1bdc29a8b631ac6068405f8217073e0e8c63c86e70d7e1b0447d8135010e35ac00d881c842f001c37b853516c6261410b84050d760c4c21488a112a21f243e687cf066626dc3d987810fce2e2c53c838911e629bc5fa8b9103c6381210bc0070b02082418284050d7618ac43c821711422ddc3e487cb0f9a1f3c32a87b313e6) (ReplayFast.packedGroup 6 0x1f4c207840d0042232c1ee88ad036e03d4217835706a20c5c1988131155e1cdc01481e7143a054a010c5fd073e0c3421780211936332434981f91465011e3e9839f00de32444af89ed07fe22240fe8465008e21fc1a4887683fb223c45b834911d9078632c812f8c360a22037c39f016e0814433827f161101b6035839f000e262464488e4800f0d1c1cf84250d5e01b444483f9080a0cb4156806f11ae21ec46f8859000e1d5c201842903c2216c09f83030e6e1ecc4f98aa1143229e4378820317e501be037895f12ca001a036c39f00da235c43d88d311be04bc45683dd11960e64043412f8d5e1d5c43389e10fa606dc10c842f1962103c18b891a80db0e7c126806f113a259403688670cb202dc31688f9019a0f744614077801225ec357806b00120e7c03b89750bfa102c34e812b92ee11d430c40cd997e27b448e87cb03fa1f7a03bc6af0eae189c42d8867136e27842058851174a04ac4d4406d8fa61194648406b819a01ac37b8ae11226033403586f715c20a0429a8379025e0fc420588fb130a2384462838b00d901ae1cf80cd00d6031c03b407f88ce2a541618a4a80ef245c48886af110624243ab885b10ce26dc3d987d300fe0974205825b080e0c6403b888880ff244453888cc80d701ac1af85fd0a6a0d8462a406b85ee01ac44486bb080a139c03f88ff07de23245ae87c913e61bcc2b68c6680ff0de403f43fb8d761f2c42e8757130901fe35d8405073e01fc1fd831308521f2c42e875711f20fbc46143fb915a0fbc465407f8d762d743e487cb136e21743ab807f13090bde0358889080a0e7c21282ad07f60444584845306f20c3421487cb104a217405b898911ca18ac2f682090b9901ae1cf83d900d6126c46188c90c6a0c34244406b87ae0e7c0db82f700d623e43138ba485ef0de417b434b9472261217bc30d085e1f3c3f387cb10ba209405b898911ca18ac2f68209069619d42e68057098a114c6c1898c819b14d406681338dee00245b18976819b0bec1cf8009026625ec0668498826704cc4448405073e0bdc004897b117e0fbc04388f485ef00241bc82f6826704cc1ed82fa82671124099849b11620f74473449b87b20f5c457413385f6112403583d711ea102c099444988920bec1ec8491801222fa224c491055a10940b283fd001225ec224849986f2236a248c00912f624344ba83d905de06dc45f42f792f6236c17b8974891f10141098a1b13210c16182820915a9085e34786bf0d82085a242c0031219024e2988b2912da039c0498b1a825f14c4097868f19c5120607a8ae48747102c108c087131d00f61d383b9007908061088201074500f61de803c8887102c0e186af07720cac2158443174a327c24287c9042a18cc31180e909b111ee1df8d77174908661dc821906d10e66206840f07723414109886707321f4c4f0842f199200820fec99b03f90d2e104834a800f11ec19686af0f922b6c00341fd877207f2194c531065111ee0db80f51651001e196840507721abc3e487cb0f6627cc4cd885d07122c7c3fa8659146e063429e80e9000d096e2058a8f08560c340db88e711620f7412d446f8d3a27ea232c3b90fa6278460a8aaf03fb33240fe80e916b5117e00488da8893002448680cd077a0efc47a88bf014e30b452f40cd862603344bb4443881638bc5f341bf8ef206fc221879b136e27cc428840114fd110e6b98b0e885b22ac21388c9014e136c19b4427836e03d41db8dfa879b14c41e68889080a1aec544879b09b61a7442b43cd8a6222ac1e688c909b6102604f8336879b102c1db83688797043c0bf43b587fe10141a4888887470ee4207840d198d0e66682830b10ce1c4c4f08cc88717114c65742198406085410983b9036e03d421587cb133621741a88659191624741988218869311bc1a443858212043c00f4369836e03d438c842a86970c144da425b814e2214298833709be11bc417810f0452021412d817d14521d621a4c0a7066d0d066c78cf8866f140427f8d8f0212112a197c1b711590bde31382f713d90ca634e8ce68633189c2448ba50606008217dc00912190bbe1de8cf685d70ed471842d38086112a15dc00512f10a0637b8ac90d12326a13fc9e11989095634786c50d8e085e23684fe819b1abc2058a8f0f921f344f987810de2193c244861b0cba0952049c6f7143e2a744838a4111b21b7a037c20d00dd020634e86af0772136c64b80e7019901be35783b90bda312c313867f15f61962036c5ed041218ac6f889c30b9901866b586e4804f12c427f4007894e15ea002c0610012009c0038889114a25ac5d98bb70d760e84248832d0f3606dc0d787b313e629e41c484010de21bcc29e80930ca20012030c06100d9009e6df8007881601bc0308027084a001c0048915118e03f4040821711fa26441da89ba842f0f8445386c3014e098c4198085042e0c8c18d80ab13323092131c8a7068a055c631839b05de0a8c4cc842302f60b5c0d48089163209a210bc3e1114e08a404282af058e0b3c14e864513320aec134418f82ae0e3408d803f126101be07b806100da0edc4dd806100da0edc0db89f880db002448a4061804e002418c88e3000e0ca403088c700da222434f806f10ea1f4c3d8899311e6091c0c7863d0c8a09a42bb82d2831f089c1f986e5142e085c35f86c114c2))) (q (q (ReplayFast.packedGroup 6 0x8401e802f000e00a4372852f0816139c03988fd0c7a191413484dd19c6231c0db806b085501ce01780070a5e102c273830d151e01ae3e48069936e27cc4c58d1f14f500f60038069122a102c01e8427118d01a6003802107b6222419986bb073e102c01784e7114e01a44c08be71a3e1f242928501068226dc3d989f306ca0d7453788f314f21bcc08f8247050615b40fb86870a2d01a6017852f000e00841ed888906661aec1f988c7073e102c27388a716ba1f244db87b313e629bc4798a790de6047c1238d1f050615b466583411bf2145c1b28ac0807b008400383e107ea222424788fc805314bc34787db1b11008601780c7000e00844c0802f09ce263c45289870052110c48a4029800e263c0108981038600bc27384250052102c1778b6d11fa231c68f8d5d187e1cfc1138380805314940174021800e00a448a802f004214bc0344029800e00bc010807308ce263c01e852f114e00a403588fd151608dc11181f910660da426f8337118d01ae0148007042100a6003802f004201cc233852f005201ac47e88e304562a2a039c52f0d262652035c007005e14bc4538021005223f41da88c7131e00f44b588a512aa11944338659167e129c0664029800e00bc0108467131e00f4297896b114a255401488670fa6278423288e30c0201ac4638b09132a3474349821e80d7001c4b588a512aa06dc07a842f06ae0c2c1004069932a137c6ef8a95131500a600380b7131d0086003898f130e00a40108914808f14bc45380a707ba3474584890708d2098c2254029800e263c017852f008e23f401488e3044e335c46381b708f5019e45383410d121a3c26f8dc901ad011e00383a2805f001c15d4029805e001e003852d0052011c674847506f2244c033806907420edc44486cb0d3a136c6d08409118901a603980e714c5019e0038029008e0874674847512fd011e0038047084a180c0354047800e00a42968379065211d44898081131900a600383790c061094014800918fa1212014c0070d3a0de430182fb001225ec3578029081604aa014c00706f20bec004897b12ea0086195840b0d5e189c1dc875700522e9442d8867027e06bc4db8e130fa627845508ded05fe26a2003c04719d211d4470842506fa011c0638021008e14cc6e589db19d211d44bf84db0d3a001c205831300ce279444487c90d7626dc4f98e0e80cf358c212831313ca1f243e687cf0fa226dc4f987810fce2544450898517ea0acc0f280ad00be1ce4543830515aa01a430d88fb03f208b2023c0210a5a117c004804712e617dc205831313ca1f244db89f302cd0086010800700ce14d463c808f8d1e1afc36080879b1e13fc2308da680cf008429a813280430084004897b19d211d44c64021884a0df4010806719d211d404380670222325a043c8c508162db44bf4067884a14b4010869d000e019c1d383bf11120cf402385f708ea124404386930d1e138c2f28543025207cc0d28394810f11d451d872d0191019e2968021001225cc0e1840b0856327c3e4856d1be625da010c42506fa001c03383a7077a0efc4448021010e023a033c02100ce021e23a832880cf00840638066804300244bb8bbb004101fe34985b10681019e4708a711309008629a800911b625dc5b18313081625d4043862714e223d455383bf111222fc0538c2d162608cc41b82d71a2a16540e7808900ce11cc6c14007884a0084003869d0a5a01fc30183791926002436c86dd090a0a2464b8caf09b633a4073846908ea25fc0e189131baa0f8408a8019068a037406d86990a2e16d424986170afe06a41ce407f884a0df4296869d000e0e7c1ed8889080a1aec03f8be70f9226dc4f9809f09b6383a04fc4250042001c1f981d507b6024e365803080ff1094010800707e607541ed86cb11ba0d8464b8d2880ef1b74144406d98c203d45a54007804210943808c99000e180c010842500d71c04649400780421094380839f00d62b840368007131901b601084250e020e7c0358ae10a6601b4444807703360fbc4c683fb12fe33fc3364077880a0e7c4ed842b07f62632036c06d07b2244a036c39f13b6244c1eb840b08561f2c42e898d069630c447c406b800a25ec4ba897311b61abc3138a028043008437b8c9900420874036853500421bdc5b1806b00fe222404f83f500ee0cbc0494077862626141068076813f261424788fa80ff0e7c1ef83e103422c6c189807785c22312036c53502660082023c00912ed00860358347084a01dc010806d008e180c1fc822b146601be3498c9a808f011c212807700d60d1c010806d1156102c29a806f085a0ff2037c4670c06267c584809f19360424227406d808e2624035807700420f3410988ff04060854205895912de097429a839f085a109c0df8888808f01dc0358535010100a63578b4f12ca21b442e8756804301b42fe807700d60d1c212802111ca011c64d82890d2628cc01482c307f100a664d86890d2e119c58480e711560f7447f889707fe00a2023c347084a0ff403f898c8053119c2fe85351612326c12a810f02e60424349839d178e07b4519402180ee01b423385fd00d614d435781e110b6219c4f98b4f008e00a42028021111100a604388cb00fe2382010c3830a6a01ac03b806d08ce0e7c0f088670d5e216c4f98b4f008e234c43d876713c2) (ReplayFast.packedGroup 6 0x4663898119140d00e601c898a823304cc5d0403d87aa281201cc329007a25dc073891312d200e408c80210a42059449e81c3131a36440a783ed036e24a44c286e30dce0cb45f186bb0616186c3cd87a30f42125c32287b313e61d543fd879511f6079c0c68b99042607d41768b15038230042d181de83eb0adc15a830f051a30020e1c03d12ee008449e8329023200e448988a318420eb41e1839f125223ec0b882ef010602140448a2b05d6046a0b8c119038603740aa817102362b9c01f87590881070e0b681c2836f0ca4489839f0dc62814373830b125219141d488fa81e31abc0d44039807a25dc1948119004224f437c898d1226039c2ac813f125206dc61083c311f60e7c357852112d22544450837b086a238419582f3007207e469e80f115d22054436862d0c3e35343ea8cf08073228c01c83451a7207d41224039814e228c40e846b00720104174815b05dd06de19489130d5e008449e89850c4e2ba46c3825a807b00f4494898b036e0ca4489839f07420eac1d683a9127a23144c688fb0df2043c08481e5103906de4c58329122600f4494832d01ce008449e83510f4226ac0db433788ee1cb20dbc32912260cb435d81b704b70dec47041b7836e114c194891304ba031c23089851ac6312c45c898d0c361be418586de829f0fb437c814f0dc500f61948913007a23ec19b898d078618bc073825a866f262c17b82ff8d860f5437c86e2807b0bdc01e88c5055a0e0c07383d1066e263417f86bc866f0ca448983c5043900f60878109007901b61e2806c8663020c042808914562074175c2eb18c50cbe44381c3053a05bc165432985ee0ddc4c543198d1e0e5218bc6b30a9a1b32189c62f16d10ace20d82b286231aec505430d824a06b409d430b8d821afc6d243058ab628d2181c6cb1a510bfe37c898a85af26341cf83c3078a0eb467e88fb118a24a40e880a705f6207408482d685f702141e542f7804224f2177c3dd038605ea175c6c70d8a3692174c6430c760b8400981f51039062e0c580b703260364277854113490b866b38bf685bf06e424040bd8382017c2c780bd04e90b762d58ac283bf1aec1468d0c83bb151457140d58d760e2453c8145028e2dea016c1e7005a29e41c486f10c1a077c06a851a81a7079c016841514de23cc53c86f101a607742a942c3922e0ecc45842bb88ba0a643c787d88553125400e80130036112c22784fe819b1a2406642838c6e0adc25285cc84e72a844d7867f1b8901de18a827280df17f40378467146601dc28342818d76306a13fc32b0786273a13cc63d05bd098e375882084b72a344d4421d9352268c10e4255867e291a126c2191169090e2298c38847b0f6445a422d83f22c4c0cc4227862a0c04503421f8d62188c366421984321fdc10ec86118c1086607b85210ace08644a5893f0372148440a89d30ada1d3c07b8b9b0d3a134c5764219934e21745b04211814e0224041808514561f1c42182019a72224a0c6c4190712063437941fd865a084c1d4834e83870f74443829d1a95059e37b8002822b0aa41ca4077927e01dc08a8167127501de07381c3073e0d8c48181f906ae268c4308115127601dc4a0812f1509059e299869d158d04560b381c306c600fc0fc85b7047a33041cf890301ce04541ab83f5134625040f7c8611861059e49f81fd007e20c408481c3073e0d8c48180e703f20d5c4d1886102ce25041fe822b186224ea0b3c1c303de0f7c48c81c3073e0d8c48181f901ce0d5c3cd893d082a059a0f7c93f06c600fc41880df1936090a0f3c417070e0b7437841e18786350a0e1c1e7038617f449f41c383ce08040f785ad14d6186c0f081c30c7218fc3718935127e1a844f341e186c6240c07381f9128207846a1420183ce00fc41880df193624fa0fac6430c76006a0f3c363007e079c0fa824283cf079c49f81fd927a11d413c41f583ce00fc10d883101b6037c49f8533147624f20f3c36306f9079637386e30d8235aa0f0c363120600fc45e8d970212088c41841c38d1a1afc360846d126a18fc10b85cf0dce1a8c49f41bf86aa209c0dec67f1ae906de2938cae835f148c65740c9861203220d4c32b0b39069637786f505aa32b20d0c86713c22bd20cdc02111fa1be44754199927623ac10488d082ef2a541128239089905ce0c8885082cf27cc4db84db0a4a29ea022c3dd010a011444f82a3058d04a64f78129033205da0aec6451b69054e0738cc2827f28dc4e487f48267085446740738aae152c27980728263134c51340c382fa030c0bc412b989a171a06bc5570bdd011e35a8046819b125400d8310819317b4104826c816f061417440ad9b8623f204fc1f50d3102065a786af12dd01ce17285c880d70ce429f402980520b942e48ce50b8901a63628d2480cf345404481bc808f0cb464187f4807b029c40e402f88ea244a014c551182d008601780070042031c4c34021800e00bc0148525084a008401e8caf08c236246e74029807a001c2058021005e139c212852f00521b9403389150656109c463806b11fa18f4322804704d2222450f83a101ce0d44034879a80d7084c1754067804200bc01e800700521b94297842500d601cc46383bb074a23f4444863d0c8a0cf41348067070205740088221053e2d44211809d063628b2039cb0519c60e0426f8c1080d7)) (q (ReplayFast.packedGroup 6 0xf141d688c1124a029c1c28121029e063c00683fd0482007c10082a3164500360a782fb038e0f640068037053a214c18c8504825f103c46e8009042204bc4be42118c4e2732097c009042223044c080f51352268c430812f150908461448925004224e4090c1770142029c1c283d104222cac0bf8121046e0a8a144c00902ee103c46e86b5065a312c4be82c513462184367861b05122602097c12f02ed0b164c0800902ee2ccc3fa42a387a2071c1ec83cb1a75080605083d1011208020bbc98102ee243c2148925014225cc002893907a2002435781a91182029c2158435087a10ec21682a307fa007c69c81571126022417742a38852249405083d1058a021416382a3053a028404283d102fe0bbc01a815502b601144248daa858b02842148925014e0af4162839302ae366400f442d92e6001449c842b087610f421a8981001205dc48786af03522304214892501420f44216842f010a3662217c0a1014e0ff400f8b491a72055c6d5808902f510b605083d1059e2adc04283fd040110ae19c89808853108c4b980090d6a25844a4832d075a311c5f185630aa21e6c4d187b313e621840c68cbf0faa201c1dec5750621080605080a7010a020c00f80ab0401006634e82f706ca006400a432395fa0ef218dc32306360112213c2b505ee1cb2207c021081e24e2069c32d075a1ad451b813f0f3e216c4db87b313e6034a090c0a107ba029c1fe801f02ae030e061812102f102860508423921e05dc4c044198c9e07d220bc60115690e9612d83a487f7091c0f340a191ee0cac1fd89a310c2028400443fb930200241e189d107f62372207c37b130110360518698831f23040558083014e07341e9817f05de303c1c2818e829f053c1e582b902aa0bba205c3ad13410ef638e835482ef00845b2410b82ee042c1de44098a4a0c2a004c0091301101e20d8655163a213a127c8f314de093c0918bc0880b0cb41d5834e87fb0d0c6c5400993060ff44b9833900122e02201c46318fd0ff60108cf506d10fee010837b1271046e008801906ee046a0b0c019053e029c0b0421d878a03d410e432f89b60ad434c400d801a0cba177c00d05dd0846006821085a70034169407f801a01fa1a0c00d06810ef600683bc87f3003423543f5801a1f1a1f0c00d1b910f7e0068cf887b3003444343cd801a2f1a1e5c00d15cd0c76006877085bb003422541af801a11420c3c00d089d053e006831c8243003452640ab801a28aa022c00d015500de006810f08e2010c01b864915ce011206ac3af01a9026616b85d280f315c40c3858a80ab1494289405381ea31ea028c14307fe341a027c0f5078a26a200ac4a90a31003600688a700aa0144293846e801b229c2968053002a026426888a700aa013c00688390bfa048200ac8a70a560054453814f0dfa00340298055035e09641b48078835f229c0d7814e80730b7401c417782ee00e205ac0b5007101fe03f8038877f2d8c01c43bd8a0600e20f5c1eb00710a1e143803885a30b4401c41f183e200e21ddc73b00710ee66398038876f29a401c43b5964a00e21d2c9eb00710e8e2f3803887432e1c01c439d96be00e21ccc75300710e2e5258038823b047401c436995c200e21b2cab900710d7e5c4803886bb300c01c43578ec600e21a5cb8300710d265dd8038867328f401c4337952a00e20ecc1d900710cc6555803886532ab401c430b947600e2129c25300710946128803885ef11d401c42eb8cae00e2174c5b100710b5e2f88038856b1a7c01c42738bf200e212dc5fb007109662fb8038848b17cc01c41f58bd200e20f3c5e50071077e2ef8038826b16bc01c40a38b5600e2029c48d114e028c02a80530cb604d4451869b0bd21a4c6d086a9114d04d6051848d0cb6015402980178bc600e200ac017001a005409a837b114d070e1d58dee831716846ba417181f231920a7c017002a003409ac0211061037606e81dc807300e44c540a18786344201cc0390142238201cc18b026a263401c897f0652244c451814f073e0b5c1e283ad078633f4462892911f607440e1817f02e20bba0a7c135131a0bdc12e803912fe053c4c281af8d3a310a0c5c03912fe1bf417b413585ee1a7409a803912fe25dc37b85310d5600e44bf89770a6235c40d784db066d04d601c897f0dee0ca41bd88e10d3a248464c81df0bd626146c3830b03160fac09a41df807225fc1bd86f70a6a23841948c430d5626146b18d8703160fac371418b8652244c07e89c70f4226ac5d087e70e3e1e8c3aa879b136e0cac01c896912a2228447d81df0c560324184845508b628445ee82750cee19f402f8bfd03162fb20efc329122623ec3158aa8805b0d3c35d802c836f132418a8674832f189c4e38b1715d100e601c898b036e26341948913032e30846b84197836e26344c580390652244c451839f19fa0f141d683c3118a24a447d80a703860bbc0bf8197039a221c5738a2b053a0cbc1bd825919420be20e1c0a711460cc20a7c627029d06de4c5852d036d028601080a0836f262c0e18329122625a44a888a103be25dc01080fd127a1be417f81b712522f8c3cd87a30f421a744db87550ff626ac355841317320dec2f588e100ea104439b85fd130a361c01941df931600e42738d708387262c01c85211ae1053e2db8329122623846b18d8704e5) (ReplayFast.packedGroup 6 0x30820e5c20f069901de0b18cdf03b5017e02f8076830b304c13a827106020c54124816319b60b9a007c00f002200540a3c69306c9016e18a805b04e902c6123811f03b101ee2d081f4805727cc3d983b10d5e18ac10483090bda2bac6278a2318662f7414185cd13ee19fc33e80b1080200ac0c28bd500f603540a385550dda15020a3c14702920f620cec23506b9032e24584930c8d02fe01080bf126d030e0e581d3008902fe1bb89788167008449b40a58d6a272a04fc6c702b6030a04cc1ed05a501f62a2838a80df06c413c40078702001c4684055856a136c02a40238046127c03e40598402063c355401b803624dc293806e8037240c273816700b20aaa009c0b303890016365868d0d0a1ab436186bf0d82029404c81f9000a004c00380bf003608ac117837b0bfe06740658937125e23ac2e7832d02ce125c1d484530d561b9c1a7851f07ee1e6c3d18415191a03f40b287b30ff604941c38389157e13f414684d50e4e0fe43af82648037026404f82250035027e1be809f00260014562401b8026001404c86c10d7e1a342fe84030b9e006c169409f8d7e1b0404c809f0807004c002868d0805004e0098119804224fa001c0030231089e0018226834b000c0d240d5800603521fcc003100501ce00180728053000c01443d980062692062c00301890bb600182ec86bf000c65642e580060b92193c0030b850c0e0018cd284cb000c13242fb800633c2173c00312a501ee001807a85c3000c30442df80062fba01dc0030075071600181c48593000c5fe42a180062f7a14dc003140d09f600185688067000c019427980063002130c003090d08ee0018710842f000c3ea41e580061f920edc0030e6d025e001809683af000c5ba41c980062d1a0bac003172d058e0018a7e803b000c4ea401382ea058c0528005013207e43618031002600740e480f501fa22fa0e4c003111225e44aa88c70a420eac2ad82df1a7a017c02e87a9172d0076361801c835703f44bc4013802624520bac16304ba004c00280990d821afc1f5835f013d058e6c4809911c609f4002868d08c6173a018c1770dcd00760ba8d1a80270f9c04c822f000a029436186cb0dce10f401840058d7e1b0404c863f0036004c00e80a5108a00144188163153e0ddc6ef416381321b0435f863f0036004c00e80a5108a00144188641068e08ec1bd8c7681331b0435f868d0356058c31f801b003a004c16e809882c702940b181ab02ce072437341678df2059a0e4c1ab0db60d5a0d5cd890d1a1b0463b84630ba9058e01086c10d7e1a340b1819d06ea24fc49a85ff15790676481837b1229058e3608163153e0d5c48a4163814a1b04361816307ce0ddc63b88e30dce05d621e830282c7008436086bf127e24d431f83568197008449a40a58a4a085a04fc01d1b51024e11c8021081e000c4688107021a20c405389190442076c497888b01ce139c193809f0196024c4a086b5014a14842ac84c115e630e436684d70f521d3c22988610826104403a82e1104e1cdc49d84570e1102961f78107021a20c411080cb013e24fc19f816305d2029415082e70591029605383ef003a289404480a482c7029c0b1801d096a12bc0bd81dd070a1a9c00441638b6618440f840a5814a058c0bd40cb813e0c9c083810d106208841f780cb0a4206ac053891901ce098413c89410d6a1564260893f0d9a134c432852d0d3a3172065c107021a20c419f822107de0ba40e4409f864e041c0868831067e08841f784e1053605b404f82fb0a921a340e4409f82da05d4270849309160fe40f286c10a9206740eb83d901961a7404f82c687f314840d580a71232039c4a086b50ab224fc34e826118721b34323845310ca16b42e986a918b90a6e001832711a2041c0868831014e246411081db125e222c07384e70536148404989410d6a156449f84c109ae30e43668af308a621843d4874f104e104c20880750e6e1c2422b893b0b5a0262049c0a701250a6e270893f025e109a0e4c1750392073c022829b173909860ba82cf04c20b32193c4e70c36041c086883108462504313893b04420fe41c042e78f0e0a8417382cd01060c9a211c8d1020e043441880a704420fbc37286bf0d820c0c5f28a2515be098605280cb04c1103e0108379127d098614d804484730084475410b848a04840858467066e11fc23c822f0472348a05ac245014629aa02ac2f700a9000e05a800312120ddc4b5408f811e1b8a0c6c41504c1006612c8018830b1aec0c64183830a060a047c121011d0ff62c086fe83af16040eb43d98b021c0a0eac58103a90e2e2c0857e8013165c00443858b36002218cc59f0011074e0e980088393072400441cb8396002217dc57700110bbe2948008858b133c00442a38b260022144c4cd0011073e0e7800884831bf400442018a6200220e8c1d10011063e37b800882ef1bec00441218a5e0022040c2b505ee079a001c00312d500e6115803880070ce4090800312de02044ae814f85ee33a2040c12101020022097c53500110206290812100121b2c2ac8c07102627cc040412192d61bf405ac0211265000e37c800281430f0c541409583be0e64308838a8007008449f8003168a33a201bc0b719dd007e20a80b480130024211400d82260252004c021127205dc20780a100121b2c1a3812f073e)))) (q (q (q (ReplayFast.packedGroup 6 0x841bb809f02d620ec35080610d820ba44f340618226018434780868227124c35f8060813f0ddc00f819f06d101fe0898233160d003634783d7001a0584132406784aa0d9c1198264803f09d40c78241003e222419e80211282019c49b820104d61a8415484db00fe1a62033c18f048200844a086af003e22241bc88d107ae0cf435286a70d4204a42328449045a095421582330c4e17b441880670d9a218441385c70b420bdc0f540678ace22d404f80668253139c1bc8093022e042e17b8147084d007e010818f04822504357801f0252062c059826b055a1d5c085842a831730a404988b482531054199885b136e29bc1b6811f048e0cc200fc379048200841998415031e2504357888b125e234434e812903f202bc1198221085620c431385ed01a21a9400f87570d9a0ab41358937181a15440c5882317422f7422b83d8831726dc4f98190803f216c430801f104e062a094c24100420e0c34e818f12821a9c169839f055a0d9c12a84510d2e20c404281290a2e0a8c0ee42d38d4e1a9434e818f048200844a086af069e10ac313875714b6216c169856d003e047c3498516869f1a7435780a306ae007c30d885b0d9d0b4e5b5885a855b0e9c549426b84020f8c156811104d61a5c26f850705a60d9a156c11104021402154c241004222d449b8201021610ac356868f0d1a14041b1834f05521b14156434f8d5a1a3436382ad911209641d9837118610aa634784ff06820aa436484b109660f5c14f82cc83370ab41a7406780ce066a006c00d033505860b0819a86370c6c0cd40398072066a143c28703350ed61da819a88db34c40cd423f855a08fa030c0610335095612a819a83330ab40cc446b9aca066a0aec15d033501a6034819a88d336340cd42af855e066a053c0a70335119652f819a88c7242c0cd426b84d6066a22fc2ad0af111763b2819a88a331040cd444f855a2f821e5c3cb03350c7618e819a88972c9c0cd44499626066a041c08303350afe15f819a85730ae40cd44438c7a066a20cc63b03350af615e819a810b02140cd429f853e066a190c32103350236156808c859b0b340cd42cb8596066a044c08903350fc6321819a87df19140cd42cf859e066a1ebc3d7033508a6114819a8437086c0cd42218442066a119c233033508de11b819a864b0c940cd43e987d2066a1eec3dd03350f8e1f7819a86e70f8c0cd432f934e209427b867d142100be69f802e858f0b0c1b942918522066a14ec9e10a21064e14e819a82e7064c0b94235858e066a05fc0bf1219089e208822683cb0cfc6a04195936e27cc47986f1048e10620b5c3f1033505a61848c9c815f08d40cd402383721d54390881b028205ac0b4858b0b1e02bc011849f0a7a07920c4c6850d161a1c197418393e626dc2b8841d185e06240c1819488770bdc0fa442f86ee002a216c5ed0857008449d44298bda261a170c9a310c21e6c3d989b706561abc20a83ad146e102c537855d05c1028631780a1153506760ce819a8447088c0cd44239392102a0d7c2e9035d105e4f08be2845708ac0cd43d1801624521ccc333082a29e2171c4db0812109c4f7890718ea0e5a047c3d5011d02ee17180bb03b50dc600f885a812b028c04a436b8d3a0b5c1b743178ab21b32161c41d05420b9c66a402f85ce0dcc0178370801714b400541ed87a2066a0e5c36b00be072c0b1400b8016008448141e58e660792070c61b0c561b840cd402f98ae0a82007c559134e209442e8d4f062e07b2005c69d18760dec0058911005e0dba005cc3b0b6e1a741bd8425005e0ce400786f9142a10e421e84350c4e038434984db0732002c25640e18d3a005400c830b0e5a144c070868d0d2a15b41cb890102f20b0c52d43eb87d6066a208c56f1955103e27a84d709aa0f62206c08f080714941ca40878a66021a1fcc6bb003d0fde5cc83d8822b1b141a1811487631a3437141258362107409240f381e607221cac4db084e287c0d3408f82ee023a0d3c2b5034d0e06051833714d607e430d8c488347136c15a8856824b04940c485710329054e4e38153117101f60d1807c869f1b8c373868f0d7e384427f40b981723022004c56d00110d3637786f1083a15d2146c0050dc50946002840c834f136c29281a682e3189c0b8423984b609420d3c2f70616069c4ef40998a02241c28384df01320e520cdc8fd069e08e4473819b11fe0a3447e837b11960d3447a8197069223e21a6c8fd069a1a8435382f719cd0dbe05181df073207ac3088356834f069c1c54171959a17b44128d750b9a2f74382867f02e10d3e0108b7c83371b2c0cd834d867223f2155c24104e90a3647e812f11fa096447e8239048234ca0cdc19b11fd09d609783be80570ec4618885b10ce21843cb8827005501ae199806a84cf0dd447141458f461e843fd89ab159503560a48145053501ae03580d484cb137c0c3425185d209440404263974e02041dd8247023e2c320eec1dd02f108f64db82490b4a098c1b6423184620f3c11e423198a22462117c231082d02ee05d858a843f028c2e840bb81761622009c13b002604f20c8c6af163e1bc41b78651032208ec5c6420b841603e452941018202116c1338de283db087c5ee86cd0cee17146f1845507b10766290855901fa2ba433d8d7b15ed065e290855901fa08340cb41d38786) (ReplayFast.packedGroup 6 0x3c48180fd008e037c078805f02ae019410d8229106101960aa831b02b6055c0e18065020e0584418808502e201140e782c5019d041e0ad81c30d8a0e4449a808904690196031806504f620c418e816106861a340fb40f19a66003c48184e702ce03c44a040df801e240c1098129032a2502023c00f120603f40978919008e168434e812912821fd41fc879a808f2464007890301fa139c69981671282307431380df008d017e0e1812f0c061a7464983b500be1a5c27184e1030e01a4168893480bf0bdc2138513054605e2012c29d10cd006e04482ce802f003c481801b128203f400b80a30bfe087c19481f104a628c200bc1f9032a08aa007c1d5001e005c5e6893b128208c4000892f11160de401588d0802f24ec007839f0d3a000412c801702520de44a088d103321abc5a2805f0b42043200bc00f073e139c100816512820f6c694815e801f0de400b88d1004a24ec12c810704ea2d1449d80170d3a0004086800f07622502083c8d10002113c31582590bda039c34e892f168a04342d082e91422041c0858823105a25043918785031e07ec29081b903bf0acc079410b80021a744688259021a0ba4007812f021504360f381df048e193c0648b6702d1003e2f6862b125e222c290800f04661dfc08380c905d20fea00bc01706f20d9c34a833f04b22d141b2401786b204341bc8dd312762344000869d0c56096411b80c9048e17b45a281eb002e16843278a11144205a211bc8d10bda18ac468877f104a0bdc50885a103d504361bc800103aa08fa083c10d020e20c2119c3c7040107561bc802585ee028c16b869d03ce077c1b282f50cb61844012417b951a14420b2c16503a9022e0b2808a80c305ec030417d82fa01820bcc17900c108b61f18060839f073c03041c7838e0182041c08300c102160428060821f043c030410d821a01820b6c16d00c107360e68060844f0f4c030422387e6018210cc3ed00c108161f28060821304240304107820e0182044c08900c1056e0ad806082ab0554030416f82de01820abc15700c1021e106808681ab0ebc06a40bb80f202ea01ac197006901ae1d7806a80272c0c009409998ea02620cdc28d033500662968018814b0eb4052420180420862068c3c101a105a62f6816883c3148418241dd92ce02ca0b0c34302c10566000815883a309941ef400d867a00320afc37902bd01360108cfa805b27cc3d9832d075a00b43fa404b8096013458641c387ba01820c4c6b5065a2b6a0bfc049009a09c2033c50118ea019a053c69106cd02560bf8060805f00bc2144073868e0dfa017c1c30556062404a85ed12ea07441e881c304ba1a742f5852d06720bdc37c8439086a26246a481d3005e222403080a700e60d944f7868d0d2a11b20e8c3770387062421640a981520b1a0cfc8f3111a070a0cac62f03c1064621187f4831309741a4401b868e006a04ac14f031217ac2f6898708ce0bdc04a41498d121a4c35d819482270e1c1c482950292044a0c5c5a30c4a171a06ac38716a60a1406a40a1840a1abc0504185922e32e44724171845211aa088c11100c1057e1bb8006827b2dfc0034129831e09d208bc67d0b7213e2089c2610f1903ee1f4806081df0704060814081bf1a0433c8a8306a1037606e838481b70f142b381030645034618482050c6102d60e88060815f2224106840480c30184463400d89ba003204fc4db081101f642e8825188a18d4626407b841203240b48d75048e193c03d40738a32145434b868f09c201f41cb84210715018601088b506ee002c03988bf00c22324049c6f90671018603088ad0126065c17b836b1185024e01082ab1169021e4cd882506a6365445c40738d3a008445a837700160cac030836904b210d437c8439119201cc461836f07020cdc05a8b430786088c11b841907e20af4226880f02be0e4a039c061115a0da401088b50df22324299821105c62d0a030c37b004222d202fc6270eae20a46ba4035841a05c2017c3c51841007e26b80ef09ed000619c806106ee1a9c3528001004202cc0498117003e20c406d80df0615007e020803505ee11fa000c3770042018400f892f111624dc043825506f2234404f81f9015e08cc21588310bda044c4a080010fe61ff43fc89b713e61c8c3c289ab17420494039802f0b9a2fd43148661044d00060308937015e10ac119801f010e03442f6893703f21484445892f00be208c41689b713e60acc09287230f0a00bc000805d01f6016c5cc80d7027a072c3de402f81a21484445892f005d01ce0688521111624bc22d802f805e047c29684e30615017e2f6893703f21484445892f174205ac0948817108221bc0398455030a09245ee833500be062c019854b1a99062e2f6888b125e0a8416487ad0a5a1c7c12c82f704e2015c256405f866a09242f68521062a13240e0805f0ce6163c3be84eb04790616290870907b22fe45e881c1054101ce5d085cd159e172431480730b4a103a0b5c45b01f62b3a094c7810ea217b40fc89370a4224bc0c2805704b220ec35382f71be9044e00f852d02261a941df41138d96067c649409f803e018449b808706f209541b3869504b20bdc1b24087873e05ac1f1824d12810186010809f02d60ddc41d86a700c20d6c63a406186ee027c010816b10761a84353806106821a3c1f0806680c3)) (q (ReplayFast.packedGroup 6 0x62c263867d0caa081c29084c119ba02ea02cc021004e099c02c40618502222202cc0110c5600ec3578979062e219c4f086cb00220f4410980dc807700ec02c80210556009a02cc021004e00ec05a898f043205dc0a2811b1af2016409b8d89051212d4030411b8042009c4c7803b02ee051410c88e304b60ec403dc39d03ee1884040403b8042009c01d837700f500ee01d8021004e00441e8807b024a0da437c84390236073c444412580760084013807b01230da41bd86f911c901ee01d84e700df066c585403b8042009c037837700220084013806f02ca263c4bc8155114a2554008862b05ee0ad401d877d104620f403d403b80220bdc184862b0566042c4448051012220b44138125108200ea048c2b3002208243158a1117ba17340c5867708b61154048405193e62e3c0288bf8812327cc008803302a2024417d41658bda0552037c06f034a05940d8c04d0671059603783d1008f03f42908011042618ac52980470f361e8c3d08445136e27cc3aa87fb13561f9c0258164830b148459d845b0656271c3c1879b0f461e841258249136e1d543fd89ab030a06c40e441a592f214841e881ab114a255400882130c5601dc3cd87a30f4226dc4f987550ff626ac3f381659732171c0778407006619dc17d406f8042009c00885ed003a01bc08bc37b11b501be1e880fd0022007408b85eb042618ac529879b0f461e844db89f30eaa1fec40d87e70096035c223806f0ada1a7417b852d04c5045e28f8521002e25ea00ec0110bda17ac1e882130c5625544528979035601dc47185210f361e8c3d089a3136e27cc3aa87fb103626ac3f382f701ae045c2e5845308b601bc00e81d50ce213142c3816480df14840d2806f0cc6132437786f50d6e106c20e80c480df14845cc86710b1a195432881c100dd075632786ed1b020e8a00ec5710a420bf41878665040e00741af828b0c1d0696187866b0cca16340d881a482930bdc085c9f3136e10541888a6f0292042a0a8c23b07b21d740a880d880d701ac00841cf89b60ad417b8525034e117c00a41c3802209fc1e8419b92f2347c292842682df05bc1c94199821e20ca0cac6270bda083441e8847107e26dc4f0812b0096157401a412b90ba2094095418580ea035c5cc827902c622cc5d0416d81ee14842f687fd105a04046a780d705ca35d20aac3750279051e269810a827f03ec371411b8bda0c2431583a904ba084c0fe81670f361e843c989b70e3e26ac15b82b105060614142841305d904562ad80f7003e0fda06ec3d115ea263a03bc3d10356294a00ec01d00ed033654b8853019a1412030c09501ba018206dc10d17520252050c0b501f61102046c20d0bda189c06d404382420c6463a8507058a0a241b380430119027631383ad0422102c46d841710cd026e104826d0efa1dfc4db8825132e3112032c021004d016611186e2804f03c449f40118022073c4c481951222087410040118022009c01081d51275009e0ca89110656073c4c480a111bd00460108987039e26240ca89110022026c493401180b224ec21e80590402073c1fe80590022009c10d809c804f004449d80fb06860a7c032868f0d8e1b146e0808900c205541e582cb0d4e009a04ec011127603ec0cd821f038605e408a815b1b8101664c3809d127601640e681c7008a0f2c00880fb032a02ac0c9839302ae05bc0b68c9706fe05c4225880c80b3261c02c809d924e073c4c481951222026e1d6832d002208044a6889d01a615341708b2f192d016649d80590386004202cc93b01f6110404d83cb053e016204dc21f0023073c4c4820112ea156449d80fb032a24444c38339058204fc4448011086e10fc0e681c7008a064c1c9816f046a07e416540118d3a026c1bd86a50d4e0bdc008872d0236051a008c2f70022066204dc0fb013a026c1bd822d0236095c2558330845b020c04a422b836215c450741f98c3607e40ec421f8332086e084810f1019070e07d80ab04360e3c086410782aa041a0ccc1c302f202540ab81988437020c086809502b6055c0878161101908064c382ab0855073e21581cf0df2261a0fbc6130c220e720f8c34300c9006e1f7801a83df056c08680610156079e15f839283ab0dec4c341cf8672261a0cac195130d019e090806680d30ad419e839308ba01a40c981f30d1a196c21d419b811202520ccc085101906560ca837712750656212842a831f138c117818681ab0d140ab8396813f047c04f4067822208b4033406b882a01ac22c80d482cf268c4138b5482cb2dc423e4011802234ba0afc9e1138d051610c86e6801f0bfc007403d807a0462086c08300c1042e2b6811f076d041e03082b90725033e4d181ee816708344d688b880cb070c14f816102b60e6a02cc1550725003e00780b30d3a0194067805881e3003c0a780b281bf1c7c4d5834a80cb0194139837c80cb01940c780cf801e02cc299839480cb000400780b30a4e066c1b08c96802f059c1df400f801e005c1be401382c6214420e8012808f18ac109814514a5005e301800f1206139c00b894102ce324a00bc047002e24ec0078903125e222c2ac86270d5e1b3442d886710c2218c43289b713e627843fb88270fce206c07e852115e201e45cc8a571872035c6a785c10007101c001405f90b6219c4f0802c808f04bc30180171276) (ReplayFast.packedGroup 6 0xf4403881210d96005c00681ed00fe017c27f8221053e11840408291059a0c940454081802e032c033864680fb01c41e280798022001c1088071802e0aac4c783eb00d705dc3a240678d8a058202cc01700cd001e02c806b000d018e48381f100c501ae02c82ab11c5016602c806480bf01fc0e840598242005c008837b12aa229413383d100b2189c02780b500d62224205841500bd01ae19081ed006e011c031404f80220f14067804e80b301644c74063812a141c0bc808502ae0b7202cc3eb02ee0dec3a2405786f6263a029c109021e20d2024c00104cd011e0848198806f07c422586c70d8a022413440038022006c3578003027a234c43d88db0c4e0f4418b852101fa216c433886303b230e426089f30e461f9c10a82030b82115426a84d7006e03bc1ec894304be0b545c840038042009c1bd8021004e006c357801112f215642908627062e216c43289f3103601e401d89790c4e0c5c432881b14ae14842ac88610fee353c43187e7104e216c4db88a512aa06ac19580d71732000c2908047187235142df8d7a808f17042de81d880370084013801b11c6024c472401b8042009c1bd898f0042009c00d803b86ea0f4200dc25b12f214844528955002203f419582f70036156c02c8047020a00ec101805301ae0124328811480a706e43fe87f70e46205c02981410376048c712404993e610440088203065614842ad810501fa005c4a580d7003e2bdc16f867d022a04cc378874b0f120b6a01dc55b037203f42908a531a7a1e8c3a788150ff6014c2c581471295006e010802704b600ec00d8888807725e4452801112aa0bdc15a832b01fa0d1c29086bb082a042c1d0874d0f361fcc41e85a100ee035c5cc8327040600ec70c80490622097c2c28a2f07b1012635d887510da1ec43dd833b0826093c38583d9051e306201dc011040603f429080d70d7604141158baf09fa04cc2e083d901de194412f83031a31006e11c801707d60c84361801b045209dc419803b01a9010e02281930725006e1f5801b1b120abc13484690dc610f40f7403b84b602041d1813516e500ae12d82ef05ee08e41d2847f09c6018c0c3401d863e094c15382eb05f1005e01080270022007400b86af02a1005e015801709ce007401d8021004e0da437c83771152256404c83d08057007400b80210122009a00bc01d0076004431580170d5e0f1c3ab885b10ce2184431886513e61e5c3c288270fce206c12c804304120c242f68aeb060e31145ee8c3302d20ac439882830b9a13142d0864f0caa114c1dc824704de012402b802b09060a6428f812f1432158410380ba8087005c357801d0042009c008837b0085005e00b803b00e2251444a80bf01ea01aa038c01d0042009c217803b003a005c008862b061217b412c869d07820824081807d108219bc32782091662037c3d04017803a00840138377003a008401383d106f623942968016803b00ec008862b12aa229400e86af078e1d5c433886110c61e5c41387e7012e139c0478209061217b40158bdd02d2288c1588c330b9a0a0c32a80710575025e00e86af002200ec1e3875710c61f9c430882710ce1e5c42d88a512aa18ac4bc808f04120c242f6802b15d60c1c22b8bdd02d20ac4141818b0caa0a643c4878d0e1a1fbc04b8261029a2e3c265408f823600760108027131e023c1f3840d131e0084013809b02ee023c1f3801d04ba0bbc17b82b50dc61a3c3968015047e029a04dc011003a25e401d89550ab606e407b85210bda18ac197874f0efe01d409d818103ae0322047c01d114a255401d83d1011e139c04cc3c1002217b418482090c562cc4195806b02ce02cc3d080ff01da1e4c38f80d103f61c12047c03b07a20074452895512f2040c035c0110c5608241e0830900fa1e4c15b807105620c1c06887b70bda2cc41958783135e02cc3cd87a1049609244db89ab186601ac14c87890f1a2864386809704c20a84093814d035a05cc3a1407d934606fa00ec021004e099c00e898f0076008401383d10782100c0478889082a03d404f8890803b238c010802706ea007202cc2f70216011e29081b90ab603dc3a687f31026050427e8d0f03c100764c788e300220f4401d83c10656084c4bc810306aa096c3cd89b70042009c00e817705de011c44483d5076201ec3734047833e02c4537401d87a225e400e8046807700840138059055600ea021c13d028a0f4201dc021004e016405a803b00222554452807d02420494015813711120f44113833d02220d9c04a8099086a010a03ec021004e25e406e803b12aa229400881250056222419e85ed0612097410280590d5e0bbc17b82b503360d9c11f80150d261a3c04d81f50c9e05a441e883f13e601f42a881648337004415a8021004e2554452802b11120cf42f68309040a06cc1b1872d05d21a3c04d82a503e9026e12e824703e62cdc04d4165802217b41048169069a20fc40388250065037601d86af00220f441e1875710ce27841e882130d96037202cc03b0d5e0044010802700b20546217814584260f0c0d0875680b300ec0088021004e25544528059024a00ac4448227039d04de1e18210824b00ec08dc021004e099c0e14059807622944aa86af002218ac4bc8559062e216c430886310ca27cc41387e71036016410485ed062631145ee81b702d2))) (q (q (ReplayFast.packedGroup 6 0x1e8c3d089b713e61d543fd89ab009610042cc807517322e8414d40238042009c37c801701f61af2009c011000e14842738009003617b400b801f0002002c59d845b08aa111407e820d11520cac0c289c706020c54009401f805e004400384e70012006c0dc80f70ab6148445289550052007c35d833305e60bdc085874d006e07fc079401f800e139c004801b005e156c0dc80f7002200cc1e88521114a25544c788890076008c0ff803d15ee007a01ec7f30ffa1c8c0ef401f802207fc10780f7000e06e42ad8521002e007c06b84f7022a0b7c172870d0d0219443c482f305261da40794033800e0ad417b803c804700fc0198dd9004500fe00885ed174203dc003855b0a4219dc57b8d750fe61ff4314872300b500f6290882d10561c8c3fd881b027613dc2c5811f026100ce00885ed01ee001c290803300461fcc3fe82b30e4601d417d4023802217b45d080f7000e156c29080090042005c080801f01ae13dc08a82e50476098434082490f821e3417983c9052e008c0f4403b800e2e6402887f2805f005c2738021004e00244c783eb000e006c01483d1005e34a421e8744806f001c29086bb082a08ac19982f3002217b43be87f31026208c05e8d4f02d6076c17380330ade0bc2017c3eb0d8600ec21e813e8053001c2738009003600442f68521114a255410681ab0656061459d89c706020c5422a845b00271e6c3d187a1136e1d544d582c9174202dc0624009800e005c0088009002600040cb800a8027001c35786cb1aee0c5c003886710b61484432881b001215640c1801110c21fdc6a788630fce209c4db88a512aa1b2c6bb85ed0566115c0db8bdd05ce058c054400989ce000c003c017000e0084013800912f2090400981dd12f5004e004800712f200840138117000e00244bc80170002002c01080270482004412e809d042222241e280288013001c0108013004e090400b8009000200bc014c0b501f600a421880ab0106043406d8095071a00fc11a4029816a00a4050402f800e0084013801306f600bc44480170002002c04e801080571abc00886270d9a219c43089e1104e06f41a9402981f6041c1e5401392aa00bc35786cb001200440108027002e35dc014803d07a203f401585ed138e1e6c3d187a1134626dc3aa89ab0fce218422b88b917ba1b342778012805700bc3658009005235dc35788e300821b3442d89f3002e008401380fb064200dc05a802b0061010600b80090042009c07d802911c60c8401b80b50062010428f801704b6109c15a86930d2e1a3c271807b08c60f32020c0170012001c010802701f602d40148031007a0f44195802f0d9635dc4aa86af002201043a6879b0fe6208c41e80771c32013c2e08abf09a60bbc213404f84060cac07e8acb002613ac2dd87e28083005c0048021004e03ec05a8029006227cc00b80090042009c07d802911c60c8401b802f0d5e00ae17782f7056a1cb434986970d1e138c0158041079900f605a80fb007500a601786cb1aee222401483d101fa0642014c889066600bc3658d77114a25543578011007a17b40a4874d0fe6208c41e885b17ba115c3668c0d0aa200a427784e909e2309c11d83d91016048c53787a90f561cf4437814b077900a60108011005e115c2f686cb1aee2f7419986af05e622944aa8009009e03ac2798028809f07246058175038a1eac437876c807b0084133802680770564018c09502f20224042815702b609a40338832805f0084013802f048204a452e402f802e0084013800901f60172004c03d002e004401d8009000202340054009807609741bf803b007a00bc01880f7114a255412e85670d5e0084013801703da00442f686cd10b6218443189f30fee209c3f3810101ca2f74177804f00d2107c0618008809f00444f985ed028627bc06c83bb061601642b684d30a8100261ff80ab163e0b14004403b807a1abc00b803b000206a4005403b8042009c471804f007500f600b8021004e00bc01e825d00aa09040078a5c80ab01cc031403d8042009c01e837b001e239201ec021004e263c0bb803c805f222401783b30ace1aec02a86d30292216a02ac02f0063189c008402f911200c435d80110042009c00b8063041a02bc1d5832d0f361e843d98adb1356017c01780b30b8e11542d1805480bf005c010802700c60cb435d8adb0f66005c010802700be018e1e8800106e60176035898e80630044018856700ba0f4408187f5014a1e6c31186330f66062402a405d8042055401340318042009c02e803100ad017e00886290c3a015619683ab0d76005c20a819f07320b6402a4031802e008401383eb07562f8c3d089ab065a1aec008879b15b61ecc4db80310c36067c1cc8aa305b2078c0c6824f0eea085422d8a190b96168c14a405780ae239202ec15507a1004e2038013018202e40a0405b836a2c0c159830d0535016600883d90e12097c5c883150541001e003806480ab078c089400d8d1e13740b04007801a01641e880b5002e03ec0908071084a01e41d6888900c6039c00380110c4e17b410686af0d96139c19589c7010e0bcc3cd87a30f42268c3d4874f0efe21b470989ab10c2012c5d08ccd1aea2f74366867d094209f429d8539163e10740e587410e0a016c02e81c50271003600880710c4e003444483b314b615b402a400d80fa) (ReplayFast.packedGroup 5 0x20ca003c119005a006c4c7800312f2156400b8009078e2cfc42d89f300220034003839d079e193c0304009840a001e00686af000625e4008800b001e001c011861b0012039c1214017804e005a016c37f00370dd44c783d1000625e40e983d1131e1abc00189790ab2007430d86cd10c21fdc0d585211a8a114c00d4019868a0062015c027001d00a60ad81ef039a071c0558042804f0044006807a802b14640718014801f0ad4008800d05ee07ac0074021804203c2000c18f0001008e0f28000803f02b4000401d8072000200dc287000100661288000800b00140004017833a0002009c22f000100460518000801f0d74000400d848a0002005c11d000100262e98000800f08940004003818e00060048019001a005c4bc80010016001c0018011041a01b40d8400d80ca00344aa8009029e2512006c00d003a005c009800f01f6004400f83d10046186c1f78443029217b43cd8823138e006c45c80e70d1e114c0664023800e1b9436081a6803f00a4009401d801a004c3658009012201ba00cc403000d003e07d842511121af4361800f08d207c40ae804703de056c21b81e702f900360068057004e00340a780110c4e005c02483d1000e2294471801911121054069840b0a9a216c170802c8033005c07d83b5008e00640e381cd004610cc02280cb003a064c13483930112055c0b883f48033005c07d8030801b009c00f8011002e263c000800b041a17b400686bb082a149c26d81a30f36208c3eb400d802e263c07d80091112355c00b825d021e042402981af001a006200fc027003e0f44014c1111615007e013801f0051008e07d81c7039a0f2c0558045032605bc165401f800e004431385ed032a06dc10686af06560bcc00f854d0aba008c59989c680471abc3cd8023136e012a00fc0110bda189c106801f02561dfc0bf4029868e35e2013c009000e005c008889512f625e400186af0002002c313820d0bda0cac0ca82f3036e007c2a6855d004600d410589c7159a1ea43bf886d00b20b241618249025a2152011c00700221e6c3d089f313560bec5d08216803f1abc19582f3002217b4106862700561b3409580e901f221843d4877f104e0b241618bdd0395006e2f6815280271b2c004801712f201340ee40098022001c27380090036005c00f8001001608342f680230ab6040c2908b3b1a7a111422d87a90e9e01d40ba801309ce0084013801f0df2004400385210012006c00b80010016008c0dc820d0ab6040c69e88150a9e1d3c581888901c2057c0b64023800e139c004801b002217b400b801f0002002c106852101fa2cec22284550026008c19683530f36)) (q (ReplayFast.packedGroup 2 0x2c31783c3004a1b3a005c01f003900264c783d10d5e046400189790016002444483ad17c605243cd400b87a2000c4bc898f0c5e0f0c0bd400987a20cac001897903da1674014801c800f046400383750055001e1e88011001a001c44484150d760ad417b83a0800f00ac003801100260ad411c80010032) (ReplayFast.packedGroup 1 0x802100560dec000c0070006001400882b5005608e417b82ef0002005434c40038056000c1ba811880070dfc004898f0d5e263c1e8800312f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2373647 : (runProg 6 (evenMask 217) (s2373647,get4 s2373647 0) p2373647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h12 h27 h43 h51 h56 h58 h60 h63 h64 h92 h100 h107 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2373647 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R u1 Z6 1),(R u1 Z6 1)⟩,Z869,(R u27 Z1554 27),(R u100 Z2689 100)⟩,⟨⟨Z284,Z3902,Z284,Z284⟩,Z1019,(R u100 Z1869 100),(R u57 Z2928 57)⟩,⟨⟨Z458,Z4018,Z458,Z458⟩,(R u56 Z1189 56),(R (R Z2166 u110 110) u122 122),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z705,(R Z4150 u60 60),Z705,Z705⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2435,Z3510⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,Z895,Z1582,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z327 71),(R Z3929 u51 51),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R u37 Z1910 37),(R u92 Z3085 92)⟩,⟨⟨(R u12 Z494 12),Z4055,(R u12 Z494 12),(R u12 Z494 12)⟩,Z1219,(R u12 Z2236 12),Z3337⟩,⟨(R u71 Z745 71),Z1501,Z2488,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,Z914,Z1656,Z2797⟩,⟨⟨(R u71 Z361 71),Z3973,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1115,(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4077,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u121 Z1271 121),Z2299,Z3392⟩,⟨(R u12 Z776 12),Z1517,Z2557,Z3602⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3876,(R Z164 u36 36),(R Z164 u36 36)⟩,Z973,(R u100 Z1749 100),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z424 65),(R Z3994 u51 51),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),(R u121 (R u107 Z2102 107) 121),(R Z3206 u122 122)⟩,⟨⟨(R Z647 u69 69),Z4118,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1326 92),Z2345,Z3452⟩,⟨(R u1 Z821 1),Z1536,Z2642,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R u1 Z17 1),(R u1 Z17 1)⟩,Z877,(R u27 Z1559 27),(R u37 Z2710 37)⟩,⟨⟨Z293,Z3908,Z293,Z293⟩,Z1028,(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨⟨Z473,Z4023,Z473,Z473⟩,(R u56 Z1195 56),(R u107 Z2198 107),Z3319⟩,⟨⟨(R u7 Z716 7),Z4156,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1470,(R Z2456 u64 64),Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,Z902,(R (R Z1628 u28 28) u64 64),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z332 71),Z3935,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u37 Z1915 37),(R u92 Z3098 92)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4060 u51 51),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1235,(R u107 (R u100 Z2254 100) 107),Z3353⟩,⟨(R u71 Z751 71),Z1505,(R Z2511 u51 51),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z919 27),(R u37 (R u1 Z1678 1) 37),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z367 71),Z3978,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,(R u56 Z2031 56),(R Z3155 u127 127)⟩,⟨⟨Z609,Z4089,Z609,Z609⟩,Z1293,(R Z2325 u110 110),Z3403⟩,⟨Z788,Z1522,(R Z2565 u58 58),Z3614⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,Z986,(R u100 Z1753 100),(R u56 Z2875 56)⟩,⟨⟨(R u12 Z443 12),Z4001,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u71 Z1163 71),Z2118,(R u63 Z3225 63)⟩,⟨⟨Z675,(R Z4122 u51 51),Z675,Z675⟩,(R u27 Z1355 27),Z2351,Z3463⟩,⟨Z833,Z1540,Z2646,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,(R u27 Z1564 27),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z304 7),Z3914,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1041,(R u101 Z1899 101),(R u121 Z2941 121)⟩,⟨⟨Z485,Z4028,Z485,Z485⟩,Z1199,(R u107 Z2214 107),Z3324⟩,⟨(R u7 Z723 7),Z1493,Z2469,Z3528⟩⟩,⟨⟨⟨Z61,Z3801,Z61,Z61⟩,Z906,(R u92 Z1637 92),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z338 7),Z3962,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1098,(R u101 Z1937 101),(R u57 Z3110 57)⟩,⟨⟨(R u12 Z553 12),Z4066,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u57 Z1245 57),Z2261,Z3376⟩,⟨(R u12 Z765 12),Z1509,(R u121 Z2529 121),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u101 (R u65 Z1704 65) 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z387,Z3984,Z387,Z387⟩,Z1129,(R Z2061 u120 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z623 u5 5),(R Z4093 u51 51),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1311 u28 28) u58 58),Z2335,Z3434⟩,⟨Z800,Z1528,(R Z2589 u122 122),Z3618⟩⟩,⟨⟨⟨Z264,Z3884,Z264,Z264⟩,(R Z994 u28 28),Z1758,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R u71 Z1171 71),Z2130,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z683,Z4129,Z683,Z683⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u63 Z2392 63),Z3488⟩,⟨(R u65 Z847 65),Z1544,Z2675,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,(R u63 Z1569 63),Z2748⟩,⟨⟨(R u71 Z319 71),Z3925,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1049 u5 5),(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z489 u76 76),Z4050,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1203,(R u107 Z2220 107),Z3331⟩,⟨(R u71 Z736 71),Z1497,(R Z2484 u110 110),Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,Z910,(R u92 Z1645 92),Z2784⟩,⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4072,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,(R u57 Z1253 57),(R u37 Z2278 37),Z3385⟩,⟨(R u12 Z771 12),Z1513,Z2544,Z3595⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3868,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z967 u91 91),Z1731,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z410,Z3989,Z410,Z410⟩,(R u7 Z1141 7),(R Z2086 u43 43),Z3188⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,(R u92 Z1316 92),Z2341,Z3443⟩,⟨(R Z810 u76 76),Z1532,Z2623,Z3641⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3898,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u92 Z1001 92),(R u100 Z1865 100),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z454 12),Z4011,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1177,(R Z2141 u58 58),Z3303⟩,⟨⟨(R Z701 u110 110),(R Z4137 u60 60),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u92 Z1435 92),Z2412,Z3503⟩,⟨Z864,Z1548,Z2682,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,Z873,Z1556,(R u100 Z2693 100)⟩,⟨⟨Z287,Z3903,Z287,Z287⟩,Z1023,(R u100 Z1870 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,(R u56 Z1191 56),(R Z2167 u122 122),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z710 7),Z4151,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2437,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,(R (R Z1604 u91 91) u127 127),Z2758⟩,⟨⟨(R u71 Z328 71),(R Z3930 u51 51),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u37 Z1911 37),Z3095⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4056,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,Z1220,(R u107 Z2250 107),Z3339⟩,⟨(R u71 Z746 71),Z1502,(R u57 Z2493 57),Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,Z915,Z1659,Z2798⟩,⟨⟨(R u71 Z362 71),Z3974,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1120,(R u101 (R u71 Z2000 71) 101),(R u121 Z3138 121)⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,(R u121 Z1279 121),(R u101 Z2313 101),Z3395⟩,⟨(R u12 Z777 12),Z1518,Z2560,Z3603⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3877,(R u100 Z183 100),(R u100 Z183 100)⟩,Z974,(R u100 Z1750 100),(R u56 Z2865 56)⟩,⟨⟨(R u65 Z427 65),(R Z3996 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1149 7),(R u121 (R u107 Z2106 107) 121),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z651 u69 69),Z4119,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1328 92),Z2346,Z3454⟩,⟨(R u1 Z823 1),Z1537,Z2643,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3754,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,(R u63 (R u27 Z1560 27) 63),(R u37 Z2712 37)⟩,⟨⟨(R Z295 u69 69),Z3909,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1030,(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨Z476,Z4024,Z476,Z476⟩,Z1196,(R u107 Z2207 107),Z3321⟩,⟨⟨(R u7 Z719 7),(R (R Z4159 u51 51) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1473,(R Z2458 u64 64),Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,(R u1 Z42 1),(R u1 Z42 1)⟩,Z903,(R (R Z1629 u28 28) u64 64),(R u56 Z2766 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),Z1931,(R Z3099 u122 122)⟩,⟨⟨(R u12 Z547 12),(R Z4062 u60 60),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u57 (R u27 Z1239 27) 57),(R u107 Z2255 107),Z3359⟩,⟨Z758,Z1506,(R u121 Z2516 121),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u27 Z922 27),(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z368 71),Z3980,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1126,(R Z2033 u36 36),Z3158⟩,⟨⟨Z611,Z4090,Z611,Z611⟩,Z1305,Z2330,Z3408⟩,⟨Z794,Z1524,(R Z2566 u58 58),Z3615⟩⟩,⟨⟨⟨Z259,Z3881,Z259,Z259⟩,(R Z991 u28 28),(R u100 Z1754 100),(R u56 Z2878 56)⟩,⟨⟨(R u12 Z444 12),Z4002,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u71 Z1165 71),Z2122,(R u63 Z3226 63)⟩,⟨⟨Z678,(R Z4126 u60 60),Z678,Z678⟩,(R u27 Z1358 27),Z2353,Z3467⟩,⟨(R u65 Z840 65),Z1541,Z2647,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z882,(R u27 Z1565 27),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z305 7),Z3920,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1044 u5 5),(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z486,(R Z4029 u51 51),Z486,Z486⟩,(R u56 Z1200 56),(R u107 Z2217 107),Z3325⟩,⟨(R u7 Z725 7),Z1494,Z2471,Z3530⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,Z907,(R u92 Z1638 92),Z2770⟩,⟨⟨(R u7 Z339 7),Z3964,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1100,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z555 12),Z4068,(R u12 Z555 12),(R u12 Z555 12)⟩,(R u57 (R u27 Z1248 27) 57),(R u100 Z2263 100),Z3380⟩,⟨Z768,Z1510,(R u121 Z2532 121),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,Z1712,(R u56 Z2810 56)⟩,⟨⟨(R u1 Z389 1),Z3985,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2064,(R Z3183 u58 58)⟩,⟨⟨(R Z625 u5 5),(R Z4094 u51 51),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3436⟩,⟨Z804,Z1529,(R Z2591 u122 122),Z3619⟩⟩,⟨⟨⟨Z265,Z3885,Z265,Z265⟩,(R Z995 u28 28),Z1763,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u12 Z451 12),Z4007,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u71 Z1172 71),Z2135,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z684,Z4133,Z684,Z684⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u63 Z2398 63),Z3495⟩,⟨(R u65 Z849 65),Z1545,(R u100 Z2676 100),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u63 (R u27 Z1571 27) 63),Z2753⟩,⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,(R u37 Z1907 37),(R u121 Z3027 121)⟩,⟨⟨(R Z490 u76 76),Z4051,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1209,(R u107 Z2221 107),Z3332⟩,⟨(R u71 Z739 71),Z1498,(R Z2485 u110 110),Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z911,(R u92 Z1650 92),Z2786⟩,⟨⟨(R u7 Z343 7),Z3969,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1108,(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4073,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u57 Z1254 57),(R u37 Z2285 37),Z3386⟩,⟨Z773,Z1514,Z2551,Z3596⟩⟩,⟨⟨⟨Z153,Z3873,Z153,Z153⟩,(R Z968 u91 91),Z1732,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u65 Z415 65),Z3990,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1143 7),(R u121 (R u107 Z2093 107) 121),Z3193⟩,⟨⟨Z635,Z4100,Z635,Z635⟩,(R u92 Z1317 92),Z2342,Z3445⟩,⟨Z811,Z1533,Z2633,Z3661⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3899,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 Z1004 92),(R u100 Z1866 100),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z455 12),(R Z4012 u51 51),(R u12 Z455 12),(R u12 Z455 12)⟩,Z1182,(R Z2142 u58 58),Z3306⟩,⟨⟨(R Z702 u110 110),Z4138,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u92 Z1438 92),(R u107 Z2415 107),Z3505⟩,⟨Z865,Z1550,(R u100 Z2683 100),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R u1 Z15 1),(R u1 Z15 1)⟩,Z875,(R u63 Z1557 63),Z2700⟩,⟨⟨Z290,Z3904,Z290,Z290⟩,Z1025,(R u37 Z1875 37),(R u121 Z2935 121)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,Z1193,(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨⟨(R u7 Z713 7),(R Z4153 u51 51),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1468,Z2439,Z3515⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1606,Z2760⟩,⟨⟨(R u71 Z330 71),(R Z3933 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,(R u37 Z1912 37),(R u92 Z3096 92)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4058,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,Z1222,(R u107 (R u100 Z2251 100) 107),Z3351⟩,⟨(R u71 Z748 71),Z1503,(R u57 Z2497 57),Z3570⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,Z916,(R u37 (R u1 Z1666 1) 37),Z2799⟩,⟨⟨(R u71 Z365 71),(R Z3975 u51 51),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,Z2011,(R u121 Z3149 121)⟩,⟨⟨Z602,Z4085,Z602,Z602⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3397⟩,⟨Z782,Z1519,(R Z2562 u58 58),Z3604⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3878,(R u100 Z186 100),(R u100 Z186 100)⟩,Z980,(R u100 Z1751 100),(R u56 Z2866 56)⟩,⟨⟨Z436,Z3997,Z436,Z436⟩,(R u71 Z1158 71),(R u121 Z2109 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,Z1331,Z2347,Z3456⟩,⟨(R u1 Z827 1),Z1538,Z2644,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,Z879,(R u63 Z1562 63),(R u37 Z2716 37)⟩,⟨⟨(R Z296 u69 69),Z3910,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨⟨Z483,Z4025,Z483,Z483⟩,(R u56 Z1197 56),(R u107 Z2209 107),Z3322⟩,⟨⟨(R u7 Z720 7),(R Z4160 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1487,(R Z2460 u64 64),Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,(R (R Z1631 u28 28) u64 64),(R u56 Z2767 56)⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,Z1076,(R u101 Z1932 101),Z3105⟩,⟨⟨(R u12 Z548 12),Z4063,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u57 Z1242 57),(R u107 (R u100 Z2257 100) 107),Z3372⟩,⟨(R u12 Z759 12),Z1507,(R u121 Z2523 121),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u27 Z928 27),(R u101 (R u65 Z1698 65) 101),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z370 71),Z3981,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R u100 Z2048 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z612,Z4091,Z612,Z612⟩,(R Z1309 u28 28),Z2332,Z3432⟩,⟨Z798,Z1525,(R Z2567 u58 58),Z3616⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,(R Z992 u28 28),Z1755,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z446,Z4003,Z446,Z446⟩,(R u71 Z1167 71),Z2124,(R u63 Z3231 63)⟩,⟨⟨Z679,(R Z4127 u60 60),Z679,Z679⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2382,Z3469⟩,⟨(R u65 Z843 65),Z1542,(R u56 Z2660 56),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,(R u63 (R u27 Z1566 27) 63),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z306 7),Z3921,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R Z487 u76 76),(R Z4031 u60 60),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u56 Z1201 56),(R u107 Z2218 107),Z3327⟩,⟨Z728,Z1495,Z2481,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u92 Z1639 92),Z2771⟩,⟨⟨(R u7 Z340 7),Z3965,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1101,(R u101 Z1941 101),(R u57 Z3112 57)⟩,⟨⟨(R u12 Z557 12),Z4069,(R u12 Z557 12),(R u12 Z557 12)⟩,(R u57 (R u27 Z1250 27) 57),(R u100 Z2266 100),Z3382⟩,⟨(R u12 Z769 12),Z1511,Z2537,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z956,Z1729,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u1 Z392 1),Z3986,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z628,(R Z4097 u60 60),Z628,Z628⟩,(R Z1313 u58 58),Z2339,Z3437⟩,⟨(R Z807 u76 76),Z1530,(R Z2592 u122 122),Z3620⟩⟩,⟨⟨⟨Z266,Z3886,Z266,Z266⟩,(R Z996 u28 28),(R u107 (R u100 Z1799 100) 107),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u12 Z452 12),Z4008,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u71 Z1174 71),(R Z2138 u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,(R u92 Z1431 92),(R Z2404 u43 43),Z3500⟩,⟨(R u65 Z856 65),Z1546,Z2677,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,(R u63 (R u27 Z1572 27) 63),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u37 Z1908 37),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R Z492 u76 76),Z4052,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1210,(R u107 Z2222 107),Z3333⟩,⟨(R u71 Z740 71),Z1499,Z2486,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,Z912,(R u92 Z1651 92),Z2788⟩,⟨⟨(R u7 Z344 7),Z3970,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4074 u51 51),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,(R u121 Z1268 121),(R u37 Z2291 37),Z3388⟩,⟨Z774,Z1515,Z2553,Z3599⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3874,(R u12 Z155 12),(R u12 Z155 12)⟩,Z970,(R Z1734 u36 36),(R u56 Z2860 56)⟩,⟨⟨(R u65 Z418 65),Z3992,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),(R u121 Z2096 121),Z3199⟩,⟨⟨Z641,Z4114,Z641,Z641⟩,Z1320,Z2343,Z3446⟩,⟨(R u1 Z814 1),Z1534,Z2636,Z3663⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3900,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1011 92),(R u100 Z1867 100),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z456 12),(R Z4014 u60 60),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u56 Z1186 56),(R Z2143 u58 58),Z3309⟩,⟨⟨(R Z703 u110 110),Z4147,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u107 Z2421 107),Z3508⟩,⟨Z866,Z1552,(R u100 Z2687 100),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,Z876,(R u27 Z1558 27),(R u37 Z2703 37)⟩,⟨⟨Z291,Z3907,Z291,Z291⟩,Z1027,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121)⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,Z1194,(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨⟨(R u7 Z714 7),(R Z4155 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1469,Z2444,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,(R Z1627 u28 28),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z331 71),(R Z3934 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u37 Z1913 37),(R u92 Z3097 92)⟩,⟨⟨(R u27 Z505 27),Z4059,(R u27 Z505 27),(R u27 Z505 27)⟩,(R Z1233 u120 120),(R u107 Z2252 107),Z3352⟩,⟨(R u71 Z749 71),Z1504,(R u57 Z2506 57),Z3572⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,Z917,(R u37 (R u1 Z1677 1) 37),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z3977 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,(R u56 Z2025 56),(R u121 Z3150 121)⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,Z1288,(R u101 Z2320 101),Z3401⟩,⟨Z787,Z1520,(R Z2563 u58 58),Z3613⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3879,(R Z188 u76 76),(R Z188 u76 76)⟩,Z982,(R u100 Z1752 100),(R u56 Z2869 56)⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,(R u71 Z1161 71),Z2117,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z673,Z4121,Z673,Z673⟩,(R Z1339 u122 122),Z2348,Z3458⟩,⟨(R u1 Z830 1),Z1539,Z2645,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,(R u63 Z1563 63),Z2722⟩,⟨⟨(R u7 Z303 7),Z3913,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1038,(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,(R u56 Z1198 56),(R u107 Z2211 107),Z3323⟩,⟨⟨(R u7 Z722 7),(R Z4165 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1489,(R Z2461 u64 64),Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,Z905,(R (R Z1632 u28 28) u64 64),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z335 7),Z3961,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1087,(R u101 Z1934 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z551 12),Z4065,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u57 Z1244 57),(R u100 Z2260 100),Z3375⟩,⟨(R u12 Z764 12),Z1508,(R u121 Z2525 121),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z940 u51 51),(R u101 (R u65 Z1703 65) 101),Z2806⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,Z1128,(R u100 Z2055 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4092,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1310 u28 28) u58 58),Z2333,Z3433⟩,⟨Z799,Z1527,(R Z2588 u122 122),Z3617⟩⟩,⟨⟨⟨Z263,Z3883,Z263,Z263⟩,Z993,Z1756,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z447,Z4004,Z447,Z447⟩,(R u71 Z1169 71),Z2128,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z680,Z4128,Z680,Z680⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u63 Z2385 63),Z3485⟩,⟨(R u65 Z845 65),Z1543,(R (R (R Z2671 u36 36) u51 51) u60 60),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,Z885,(R u63 Z1568 63),(R u101 Z2745 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3922,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1047 u5 5),Z1905,(R u121 Z2944 121)⟩,⟨⟨(R Z488 u76 76),Z4032,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u56 Z1202 56),(R u107 Z2219 107),Z3328⟩,⟨(R u71 Z733 71),Z1496,(R Z2483 u110 110),Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,Z1642,Z2772⟩,⟨⟨(R u7 Z341 7),Z3966,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1102,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u12 Z564 12),Z4070,(R u12 Z564 12),(R u12 Z564 12)⟩,(R u57 (R u27 Z1251 27) 57),Z2276,Z3384⟩,⟨(R u12 Z770 12),Z1512,Z2541,Z3593⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R Z964 u91 91),Z1730,Z2845⟩,⟨⟨(R u1 Z398 1),Z3988,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),(R u57 Z2074 57),Z3186⟩,⟨⟨Z631,(R Z4098 u60 60),Z631,Z631⟩,(R (R Z1314 u28 28) u58 58),Z2340,Z3439⟩,⟨(R Z809 u76 76),Z1531,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨⟨Z267,Z3897,Z267,Z267⟩,(R u92 Z998 92),(R u100 Z1847 100),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z453 12),Z4010,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u71 Z1175 71),(R Z2140 u58 58),Z3302⟩,⟨⟨Z699,(R Z4135 u51 51),Z699,Z699⟩,(R u92 Z1433 92),(R u107 Z2409 107),Z3501⟩,⟨Z859,Z1547,(R u100 Z2681 100),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1581,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z322 71),Z3928,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R u37 Z1909 37),(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,Z1213,Z2223,Z3335⟩,⟨(R u71 Z742 71),Z1500,(R Z2487 u110 110),Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,Z913,Z1652,Z2796⟩,⟨⟨Z360,Z3971,Z360,Z360⟩,Z1112,(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4076 u60 60),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R u121 Z1270 121),(R u37 Z2296 37),Z3390⟩,⟨(R u12 Z775 12),Z1516,Z2554,Z3601⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3875,(R u12 Z158 12),(R u12 Z158 12)⟩,Z971,(R Z1735 u36 36),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z422 65),Z3993,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z644,Z4115,Z644,Z644⟩,(R u92 Z1325 92),Z2344,Z3449⟩,⟨(R u1 Z817 1),Z1535,Z2641,Z3665⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3901,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 Z1014 92),(R u100 Z1868 100),(R u57 Z2927 57)⟩,⟨⟨Z457,Z4015,Z457,Z457⟩,Z1187,(R (R Z2164 u110 110) u122 122),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R Z704 u110 110),(R Z4148 u51 51),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R Z2432 u127 127),Z3509⟩,⟨Z868,Z1553,Z2688,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2373647 ok2373647)
