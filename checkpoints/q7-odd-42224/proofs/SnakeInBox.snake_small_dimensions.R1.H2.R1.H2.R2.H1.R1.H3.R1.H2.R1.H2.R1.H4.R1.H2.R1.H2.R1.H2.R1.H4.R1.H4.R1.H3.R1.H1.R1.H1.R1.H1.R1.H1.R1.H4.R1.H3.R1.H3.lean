import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16913129596) (lf 155655) (lf 155655)) (lf 128104447385737) (lf 48933972287513) (lf 3211577)) (node (lf 1695919) (lf 12550824099) (lf 15772459235) (lf 3424627)) (node (lf 1253401) (lf 4362477601) (lf 1135037413930401964) (lf 16644243480)) (node (lf 123705863954585) (lf 5436448781) (lf 17249050845) (lf 109963377180726))) (node (node (lf 10000343173) (lf 129204227498147) (lf 6241869851) (lf 3342663)) (node (lf 1812127763) (lf 1107989974220161190) (lf 1044961022799544484) (lf 3473791)) (node (lf 32437539397651) (lf 117111747322053) (lf 1007667) (lf 138548935098396)) (node (lf 1351717) (lf 5436448841) (lf 3293443) (lf 123157785346106))) (node (node (lf 1122313) (lf 11745452199) (lf 68725718556701) (lf 3408215)) (node (lf 46732801187861) (lf 1531963) (lf 128108608659625) (lf 1105984)) (node (lf 10478164982626875818004) (lf 44535120453701) (lf 16712130791) (lf 138549740404776)) (node (lf 125906229436579) (lf 14295916691) (lf 3326223) (lf 13422362691))) (node (node (lf 7379454313395251101828) (lf 4362477585) (lf 778331) (lf 3375461)) (node (lf 117110136283269) (lf 138550948757660) (lf 9224444023324234498218) (lf 85772107743256)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 8255266875) (lf 12080119860)) (node (lf 96218610196643) (lf 990910679573102740) (lf 3244331) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 16644735060) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 136904298930389) (lf 3391803)) (node (lf 5435957261) (lf 3557187605) (lf 15772442787) (lf 3219847)) (node (lf 88520954929301) (lf 811075) (lf 909359) (lf 98966515908636)) (node (lf 1008894837821505680) (lf 14832738501) (lf 210014909087838) (lf 123157516910646))) (node (node (lf 11074183301) (lf 11068532859376786243596) (lf 53332555817045) (lf 3162443)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 9076870068535266394310) (lf 10201653272)) (node (lf 10404369013426501148690) (lf 125908377247941) (lf 1666398938913718322) (lf 102265856147496)) (node (lf 55528357437477) (lf 6510223377) (lf 3514795) (lf 138550948364346))) (node (node (lf 79791760533807327459983364) (lf 16040583343) (lf 121510733455517) (lf 3227993)) (node (lf 117108257235091) (lf 12819325099) (lf 136904835899593) (lf 1695879)) (node (lf 14832345237) (lf 48933703852101) (lf 1153058410315186392) (lf 11543248940)) (node (lf 125906229469349) (lf 12544200349672429731860) (lf 3326231) (lf 14228676692))) (node (node (lf 42334217805837) (lf 1466419) (lf 12986944728738600517712) (lf 3506533)) (node (lf 2080579607) (lf 4362592311) (lf 68726792478765) (lf 100065759117336)) (node (lf 53330676293663) (lf 1695949) (lf 16846119099) (lf 12080242740)) (node (lf 127005338443943) (lf 1540282755513466902) (lf 3522861) (lf 16644636744)))) (node (node (node (node (lf 1335443) (lf 16644833376) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 136903762026649) (lf 3375425)) (node (lf 10805715081) (lf 12148170901) (lf 13134550210374361710628) (lf 3441021)) (node (lf 119307280490633) (lf 1859779) (lf 7449747505) (lf 13087506460)) (node (lf 6644129827) (lf 647239) (lf 141304224751841) (lf 138550679928886))) (node (node (lf 73735) (lf 1433647) (lf 51133398294557) (lf 3342673)) (node (lf 29139004465171) (lf 4362526761) (lf 9076870068535266164902) (lf 11543830572)) (node (lf 981871590655615122) (lf 8412634141899923931268) (lf 2023603) (lf 109962437656616)) (node (lf 55528357404677) (lf 123709085524113) (lf 3178765) (lf 647232))) (node (node (lf 110511187370117) (lf 35737416605737) (lf 139103053717709) (lf 3318163)) (node (lf 99516339658901) (lf 16980074677) (lf 1049465172316979368) (lf 15033491552)) (node (lf 6375612447) (lf 119310502125765) (lf 140754200363224) (lf 116559775957036)) (node (lf 125905692565637) (lf 121510599237843) (lf 3522845) (lf 15302418532))) (node (node (lf 253969) (lf 3959840787) (lf 141302345474209) (lf 3408241)) (node (lf 3691241495) (lf 4228341807) (lf 8389500973) (lf 13087473688)) (node (lf 53330676293661) (lf 1794255) (lf 208915598884972) (lf 125356405981236)) (node (lf 127005875364007) (lf 6510288981) (lf 3473717) (lf 15033172047)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 10994736881380318601250) (lf 136903761928345) (lf 3547567)) (node (lf 14027071633) (lf 1499191) (lf 128108474179749) (lf 3359103)) (node (lf 972865490711134344) (lf 55531042054213) (lf 1657385142991847472) (lf 123155772080156)) (node (lf 11476983971) (lf 1695943) (lf 3187075) (lf 109963645616186))) (node (node (lf 1122439) (lf 7449600047) (lf 53332555767837) (lf 3473749)) (node (lf 46730922074117) (lf 4362510361) (lf 7047258153) (lf 12214919222)) (node (lf 18143888187405) (lf 927851487757353094) (lf 1859795) (lf 123156577386536)) (node (lf 99517145063587) (lf 6107603027) (lf 3162383) (lf 15301640256))) (node (node (lf 110512261177481) (lf 4362477613) (lf 1826911) (lf 3473761)) (node (lf 117110136316053) (lf 12148121757) (lf 7181459499) (lf 1884295)) (node (lf 4228112407) (lf 128106595147913) (lf 8389615675) (lf 16644407340)) (node (lf 8412526040113556504708) (lf 990910679573217476) (lf 3227943) (lf 2031811))) (node (node (lf 1433745) (lf 12148170899) (lf 1859683) (lf 3506545)) (node (lf 100615985504407) (lf 105015911309471) (lf 130307900350637) (lf 116558433779736)) (node (lf 53330676293649) (lf 1925339) (lf 141304224768221) (lf 102266795671606)) (node (lf 89464347790445215167578120) (lf 6510288921) (lf 3424567) (lf 1884367))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 53332287234073) (lf 3227961)) (node (lf 927837191354318982) (lf 12550824083) (lf 15369789603) (lf 3252619)) (node (lf 18143619768341) (lf 1441187619047604256) (lf 1135037413527748780) (lf 138548666662936)) (node (lf 88521223381137) (lf 5167947789) (lf 1153060609606910172) (lf 12214460470))) (node (node (lf 11074084997) (lf 1053937981860438178) (lf 6107586587) (lf 3408201)) (node (lf 3422773267) (lf 1107989974220161174) (lf 1062975421309026468) (lf 3506559)) (node (lf 50029725442067) (lf 125907840344261) (lf 811091) (lf 94569274638376)) (node (lf 55528088969251) (lf 6510223437) (lf 3350935) (lf 125356808634426))) (node (node (lf 40134926016521) (lf 12819226795) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 46732801122309) (lf 11585104751532957909034) (lf 136904835915977) (lf 1597575)) (node (lf 10478164982626875768844) (lf 57729259987013) (lf 16712130743) (lf 98967589650476)) (node (lf 99517413531813) (lf 1744981) (lf 3162391) (lf 13423370312))) (node (node (lf 1155085) (lf 97318524526761) (lf 778271) (lf 3391845)) (node (lf 7822122132367603810436) (lf 138550546104476) (lf 1941613) (lf 92369177608216)) (node (lf 1318945) (lf 8560262142083443769480) (lf 16980599019) (lf 12080144436)) (node (lf 100616656707747) (lf 6376071239) (lf 3309867) (lf 123158724870216)))) (node (node (node (node (lf 1597573) (lf 138552693194836) (lf 1597573) (lf 1597573)) (lf 1044931881915941000) (lf 123709622493337) (lf 3522875)) (node (lf 3288604689) (lf 3557072917) (lf 1876069) (lf 3375485)) (node (lf 84122774184073) (lf 1614019) (lf 131407344681134) (lf 100066027552796)) (node (lf 1335331) (lf 15906480325) (lf 210014909087806) (lf 125356540198966))) (node (node (lf 13221666949) (lf 11879686309) (lf 68725987057755) (lf 3195211)) (node (lf 7748434236364146507923) (lf 4362526773) (lf 9076870068535266394278) (lf 10470088732)) (node (lf 87421711769747) (lf 125907840311429) (lf 2056439) (lf 11274813480)) (node (lf 55528894308389) (lf 101553310987325458780586000) (lf 3547567) (lf 548928))) (node (node (lf 84122371432581) (lf 1450033) (lf 123709890928845) (lf 3359067)) (node (lf 99516339626131) (lf 9224227823600260169882) (lf 136904835899561) (lf 14227767303)) (node (lf 8117288054694580748428) (lf 44535120437257) (lf 140754200477928) (lf 13087637548)) (node (lf 125905424130181) (lf 12544182333624451366932) (lf 3195163) (lf 15033172035))) (node (node (lf 9887797112474236461060) (lf 3959857203) (lf 12986944728738600517664) (lf 3539301)) (node (lf 3691192343) (lf 4362592303) (lf 8389501029) (lf 102264782405656)) (node (lf 35736342732825) (lf 1679555) (lf 1135045110511911098) (lf 13893009460)) (node (lf 127005875314855) (lf 1540279456575832086) (lf 3375413) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 58826892337187) (lf 136904298930377) (lf 3408193)) (node (lf 11879456905) (lf 99517816152213) (lf 13134568224772871192612) (lf 3473789)) (node (lf 720660063086346376) (lf 1613893) (lf 7315529777) (lf 109961632350236)) (node (lf 87650737709102135901454371) (lf 778319) (lf 17249042680) (lf 12482773050))) (node (node (lf 188423) (lf 7449485359) (lf 68725718605853) (lf 3375445)) (node (lf 46731190509587) (lf 4362526745) (lf 9076870067985174806694) (lf 12080021511)) (node (lf 1286173) (lf 8412670172895966150788) (lf 2056419) (lf 11274936360)) (node (lf 55528894275589) (lf 1008921229322190992) (lf 3195149) (lf 1695808))) (node (node (lf 110512261111941) (lf 26941055115281) (lf 121510330736797) (lf 3375457)) (node (lf 117108525703317) (lf 12550774941) (lf 1925227) (lf 15301640199)) (node (lf 2080595991) (lf 128106595147973) (lf 2056315) (lf 123156845821996)) (node (lf 125906229436549) (lf 119311307530437) (lf 3178785) (lf 1884227))) (node (node (lf 385055) (lf 12282405043) (lf 141302345375905) (lf 3441009)) (node (lf 84022336846697872777953286) (lf 4228341791) (lf 68726792429613) (lf 109961363914776)) (node (lf 35736342700049) (lf 1925327) (lf 208915598884956) (lf 15436513332)) (node (lf 6715398561535624495238) (lf 5973385289) (lf 3522869) (lf 15034081376)))) (node (node (node (node (lf 1409392645) (lf 2031846) (lf 1409392645) (lf 1409392645)) (lf 96218878664867) (lf 1117015867454554312) (lf 3211591)) (node (lf 14027202705) (lf 4228309015) (lf 130307497435301) (lf 3383707)) (node (lf 972865490711117960) (lf 55530236715013) (lf 1657384043480219696) (lf 125354795368476)) (node (lf 12013854883) (lf 1827023) (lf 3195139) (lf 12482895930))) (node (node (lf 1237127) (lf 11879702695) (lf 68725987057741) (lf 3490133)) (node (lf 46732801155093) (lf 3557105689) (lf 57731139051561) (lf 12482723847)) (node (lf 51129505521685) (lf 8486430125394151096454) (lf 1859763) (lf 125355600674856)) (node (lf 125905424130211) (lf 5704933395) (lf 3211535) (lf 1884224))) (node (node (lf 110512261243017) (lf 35737416572945) (lf 6510338139) (lf 3490145)) (node (lf 99516339626117) (lf 16980025517) (lf 16040960235) (lf 2031623)) (node (lf 10805829783) (lf 128106595131529) (lf 1007723) (lf 138550008840236)) (node (lf 8412526040113757855876) (lf 990910679573217428) (lf 3408169) (lf 16912449603))) (node (node (lf 1302663) (lf 12550856883) (lf 7181475939) (lf 3539313)) (node (lf 100615985488019) (lf 105015844126878) (lf 139104127590605) (lf 123155503644696)) (node (lf 87045020344130017658339344) (lf 1053962173398220994) (lf 17249050875) (lf 12214337590)) (node (lf 92919941079177) (lf 5973286937) (lf 3506487) (lf 2031695))))) (node (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 12691792317210304249880) (lf 3277113)) (node (lf 1187857) (lf 1482805) (lf 15772475619) (lf 3449251)) (node (lf 1677910037) (lf 565315) (lf 1957999) (lf 92369446043676)) (node (lf 123705863938201) (lf 7315628109) (lf 8255299679) (lf 13893025846))) (node (node (lf 13221568645) (lf 1417261) (lf 104576584825608357357961242) (lf 3424585)) (node (lf 10134659219) (lf 1107986125593821334) (lf 1062977070777794724) (lf 3539327)) (node (lf 50031738724379) (lf 125908377215173) (lf 811059) (lf 98967321215016)) (node (lf 55528894275619) (lf 6510223433) (lf 3416479) (lf 15436562490))) (node (node (lf 40134926082057) (lf 12819226791) (lf 123709890978005) (lf 3490135)) (node (lf 86321931657363) (lf 11585104751532957909018) (lf 136904835915945) (lf 13422362631)) (node (lf 10537361557) (lf 40136939708425) (lf 16577781943) (lf 100067101294636)) (node (lf 95119098552453) (lf 46734814781461) (lf 3227927) (lf 1695939))) (node (node (lf 24740957921293) (lf 97318390276241) (lf 122610177917086) (lf 3424613)) (node (lf 7822230220957683957892) (lf 1564735) (lf 7315742821) (lf 94568200896536)) (node (lf 35736342749213) (lf 8560262142083443753096) (lf 16980598971) (lf 13087703092)) (node (lf 127004935774371) (lf 1540282755513466950) (lf 3391789) (lf 125357748158536)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 136903762026697) (lf 3244351)) (node (lf 5436088337) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3391869)) (node (lf 119307280507029) (lf 1630403) (lf 7449976913) (lf 102265050841116)) (node (lf 2886000675) (lf 15906611405) (lf 210014908956734) (lf 15436529718))) (node (node (lf 13221798021) (lf 15906250925) (lf 53332555816989) (lf 3244363)) (node (lf 1220629) (lf 3691421737) (lf 8781695141208057757862) (lf 11274616839)) (node (lf 102815008792731) (lf 125908377182341) (lf 2023651) (lf 11274838056)) (node (lf 55528088969221) (lf 123709085556937) (lf 3211529) (lf 1597504))) (node (node (lf 92918464454789) (lf 35737416622125) (lf 139103322218709) (lf 3490139)) (node (lf 117110136283283) (lf 12550840493) (lf 128108474212521) (lf 14228185172)) (node (lf 1302559) (lf 99135754491495030974873608) (lf 140754200477912) (lf 109962706092076)) (node (lf 99517413499013) (lf 12544200348022960848916) (lf 3277083) (lf 15033983072))) (node (node (lf 9887797121270329483268) (lf 3959873587) (lf 12986944728738332016672) (lf 3285391)) (node (lf 2080563219) (lf 4362592287) (lf 7315693645) (lf 10201071640)) (node (lf 53328528777241) (lf 1794253) (lf 2072701) (lf 116560312827956)) (node (lf 100617059360931) (lf 1540282755110715414) (lf 3391797) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 15436906596) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 123709622395033) (lf 3473729)) (node (lf 14026940553) (lf 12148056213) (lf 13134568226422339960868) (lf 3506557)) (node (lf 972865490711134356) (lf 46734412161093) (lf 1657385143260479568) (lf 13892812828)) (node (lf 11208532131) (lf 909391) (lf 17249042656) (lf 12482797626))) (node (node (lf 319495) (lf 3154468903) (lf 53332555767885) (lf 3391829)) (node (lf 46732801122323) (lf 3691323417) (lf 1908841) (lf 12080701492)) (node (lf 18143888236557) (lf 1630279) (lf 2056403) (lf 13892911144)) (node (lf 88253503491431971867082756) (lf 1728595) (lf 3244301) (lf 14227767360))) (node (node (lf 92919001391241) (lf 3288703017) (lf 139103053717661) (lf 3408225)) (node (lf 99516071190661) (lf 16980074669) (lf 7315742763) (lf 15301927012)) (node (lf 4228112411) (lf 110514274869385) (lf 1024123) (lf 125355869110316)) (node (lf 8412526040113757855906) (lf 119311307415701) (lf 3359011) (lf 1884355))) (node (node (lf 9961593105864873607174) (lf 12550840499) (lf 8302034753247350751392) (lf 3457393)) (node (lf 87421443301523) (lf 96111964126363120197550110) (lf 59930162339885) (lf 10201194520)) (node (lf 53328528744465) (lf 1794243) (lf 1711436586065690716) (lf 16644472884)) (node (lf 8486322024707295297670) (lf 5973385241) (lf 3359031) (lf 15302516836)))) (node (node (node (node (lf 4630618117) (lf 16913318012) (lf 4630618117) (lf 4630618117)) (lf 102816082665643) (lf 1008925627771322520) (lf 3227975)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 1062977070778040516) (lf 3408255)) (node (lf 1269787) (lf 55531042086981) (lf 1007715) (lf 15436316700)) (node (lf 15235080355) (lf 1958095) (lf 3227907) (lf 13893058618))) (node (node (lf 1368199) (lf 12819243183) (lf 68725987057693) (lf 3539285)) (node (lf 29139004465157) (lf 4362412057) (lf 7047028777) (lf 12483354682)) (node (lf 51129505521677) (lf 1035941177349128326) (lf 1728691) (lf 15436415016)) (node (lf 99517413499043) (lf 745555) (lf 3244303) (lf 2031680))) (node (node (lf 6198790635083801870468) (lf 4362477609) (lf 794719) (lf 3514795)) (node (lf 117108525670533) (lf 16980025501) (lf 16846282987) (lf 2031751)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 1007707) (lf 100067638165556)) (node (lf 1368103) (lf 972894631594852500) (lf 3522857) (lf 16913031292))) (node (node (lf 1433735) (lf 12282388643) (lf 6778806307) (lf 3359091)) (node (lf 711652314142883974) (lf 4362592305) (lf 130307497500845) (lf 125354526933016)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 141304224653533) (lf 12214362166)) (node (lf 128104447402149) (lf 53332287332425) (lf 3522871) (lf 2031823))))) (node (node (node (node (node (lf 1204357) (lf 15436775508) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 123709622493385) (lf 3359035)) (node (lf 2214731789) (lf 3557187621) (lf 15504007331) (lf 3187075)) (node (lf 2214797333) (lf 581699) (lf 909419) (lf 94568469331996)) (node (lf 123705863905425) (lf 14027432133) (lf 7449862207) (lf 116560447045686))) (node (node (lf 10000375941) (lf 11068532859376786292772) (lf 1810525) (lf 3490121)) (node (lf 12013723795) (lf 1107989974220062870) (lf 128108608643239) (lf 10200743943)) (node (lf 10404368998033204142098) (lf 117111478853765) (lf 679987) (lf 100066832859176)) (node (lf 29140078370853) (lf 5436416017) (lf 3449251) (lf 16644522042))) (node (node (lf 79790579942186610048679940) (lf 16040452263) (lf 139103053766869) (lf 3539287)) (node (lf 99516071190675) (lf 11585104749883086422042) (lf 128108608430249) (lf 13422878792)) (node (lf 14832378013) (lf 48933703852103) (lf 141303956185305) (lf 102266124582956)) (node (lf 99517145063557) (lf 12544200349672429731908) (lf 3277079) (lf 14227767363))) (node (node (lf 24740957888517) (lf 97318457409680) (lf 1843297) (lf 3457381)) (node (lf 1237015) (lf 4362592315) (lf 59930565189677) (lf 98966247473176)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 16846250171) (lf 109963242962996)) (node (lf 100617059377319) (lf 12617996333166321254422) (lf 3457325) (lf 15436677192)))) (node (node (node (node (lf 1335431) (lf 15436873824) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 119311307448473) (lf 3350935)) (node (lf 9731940489) (lf 12148170917) (lf 13134568226422340206628) (lf 3416479)) (node (lf 119307280507017) (lf 1728707) (lf 7449976881) (lf 10469507100)) (node (lf 3422904355) (lf 663631) (lf 210014103650366) (lf 16644489270))) (node (node (lf 7231862348606289805445) (lf 15906218149) (lf 68725718605909) (lf 3342667)) (node (lf 46730922074131) (lf 3691421721) (lf 9076843046387410583718) (lf 11275395112)) (node (lf 102815008776339) (lf 7822338331541218279556) (lf 2023635) (lf 13087604776)) (node (lf 55528894341157) (lf 123709085556881) (lf 3227913) (lf 13422362688))) (node (node (lf 92919001325701) (lf 4362477615) (lf 123709890928797) (lf 3195229)) (node (lf 86321931657349) (lf 12550840477) (lf 136904835670185) (lf 15033171975)) (node (lf 4228128799) (lf 99135754527527676485861384) (lf 136905708339416) (lf 13892943916)) (node (lf 125906229502117) (lf 12544200349672429617172) (lf 3326235) (lf 15301640259))) (node (node (lf 918828891648401540) (lf 3959840803) (lf 12986944727638820388896) (lf 3375473)) (node (lf 3691175955) (lf 4228341815) (lf 7315693613) (lf 10201096216)) (node (lf 35736342732817) (lf 1925325) (lf 1711436586065690716) (lf 123157382692916)) (node (lf 127005875298467) (lf 1777753) (lf 3424565) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 16644866148) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 136904298930329) (lf 3522881)) (node (lf 11879587985) (lf 99517749035156) (lf 130307766132901) (lf 3539325)) (node (lf 972861642219094152) (lf 55530505183301) (lf 1657385143260479536) (lf 116558702215196)) (node (lf 11476967587) (lf 1712335) (lf 3162371) (lf 13087752250))) (node (node (lf 581639) (lf 7449468971) (lf 68725987057749) (lf 3424597)) (node (lf 46731190542357) (lf 4362510377) (lf 7047258185) (lf 12214255623)) (node (lf 51129237069845) (lf 12027628456416746422278) (lf 2056371) (lf 116559507521576)) (node (lf 95119098552483) (lf 696403) (lf 3293453) (lf 15033172032))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 9298167940976811278492) (lf 3440993)) (node (lf 117108257235077) (lf 16980074653) (lf 7449960491) (lf 1884167)) (node (lf 6375596059) (lf 119310502125705) (lf 8389615723) (lf 15436447788)) (node (lf 8412490009117514285188) (lf 121510330671253) (lf 3309861) (lf 2031683))) (node (node (lf 1302673) (lf 12148170915) (lf 9445746397715736690848) (lf 3482023)) (node (lf 100615582834835) (lf 105015911309487) (lf 139104127639781) (lf 13892780056)) (node (lf 53330676293657) (lf 1925315) (lf 208915598770268) (lf 138550545711156)) (node (lf 1384489) (lf 6510288969) (lf 3408183) (lf 1884239)))) (node (node (node (node (lf 2483200005) (lf 16913465468) (lf 2483200005) (lf 2483200005)) (lf 102815948431523) (lf 1117015867454455960) (lf 3260743)) (node (lf 1204243) (lf 855784546461073558) (lf 1062977070778040484) (lf 3441023)) (node (lf 32437673631771) (lf 55531042021381) (lf 1007699) (lf 16644276252)) (node (lf 8338730055520019054755) (lf 1712209) (lf 3252619) (lf 116560715481146))) (node (node (lf 1630343) (lf 16040468655) (lf 68725718556749) (lf 3359063)) (node (lf 46731190509573) (lf 1405152774043533336) (lf 136904835916005) (lf 524295)) (node (lf 51129237020685) (lf 1646665) (lf 1126035161941164210) (lf 16644374568)) (node (lf 125905692565667) (lf 14698586323) (lf 3260687) (lf 16912449600))) (node (node (lf 7379382255801213173892) (lf 3288670225) (lf 6510338079) (lf 3539297)) (node (lf 117110136348821) (lf 16979959965) (lf 16846250155) (lf 16912539772)) (node (lf 10671579287) (lf 7969930299079227113608) (lf 1007675) (lf 102266661453876)) (node (lf 10846892702916925472774) (lf 990909030104334484) (lf 3195179) (lf 13893173320))) (node (node (lf 1695903) (lf 12282388627) (lf 15504023779) (lf 3391859)) (node (lf 819742003734659206) (lf 4362592289) (lf 1135037413930598572) (lf 15436283928)) (node (lf 88521357631641) (lf 6241787981) (lf 17249050861) (lf 13087719478)) (node (lf 128104447402121) (lf 53332287332377) (lf 3178809) (lf 16912449615))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d634380748bbb18642ee45e98c3217a2294c6850a51189634286248b7b1a3c2de46098d1e18222dcc65d0b71191632e86448c4f197431345d58cee19d2212c69b0849064e34d81928a531a0429445bd8cfe14a2212c64b084916e63268424832717540c940758b7201d22d0c5bd00e9000e2d08002917f136c23248a187ee24e2449c00b11cd22064498880913f0fd44a0489b861a228243ac30d11b90eae13d88be8133026444d41df80b621d2079c03301e500d601a81de809300c402440478062011a19bc037066d0e3e1c783aa90a7150c4294629873a18a2285c30d113d0cbe185832e80c300e4030405d8072017202fc03900bd0ece1cb83b281fb00ec07e40ff807603fa0f9c03d03e507d601e81f486630c2c1984465873a142a1cdc39b08c90cf6186833c86730c3419c433b861a0cea4a0c3b701d60fa22dfc5bf00e9166e2cd8002911b0134101425f8a2a146c283825f08ad182e30c860a8c0f1a6c3034097812e223249fc525091d24f613280828c431a6c31042218442067a488c9110ae5149e293808304f600ec01e829e8a4f1e7429346638d1e198c24a493b88c6118422b493392660f1a2e9c5d300e924e6234834107c924de28284b282f701d40bd85d38b721a1c2e9466d8aaa15ca2dfc66d0b7d24d622e87a092570b94317433392560ccc1b249338a460f142484931873a0e6425848af85460a8407c88ae925f06bc0d3873a925b00f401f84b092570c2c186835c813b015404e4929876e0faa493c023022524961d2851a924711fc25448e180a62382293c6bd01050a2629382890795190e0e5849e8c5f15542c645978d0e165c00145af8d0616ba2d3c0eb02da0fa423585a70c850d9e3178366924316542a6491f88aa0f6a445c2a505460914445491d922a23442b9491b852e14f41ee4919876e0fcc18c83cb1122123248bc419099e016c1b04915886e0f22489c575122323441e4490f8ae2211428d490d83c621a244cc48d0ccf2264333490188062402485c4eb0ae116ee2dd80749213130c2a449078c7a241630b8302920707ac1504901874a11ba47fc335095d23b644883ca8c5b18b41b3485990b223ca2b1c5630a6614ac25488ed095d23f626788fb8832153a47cc319096e125247bc4910a460f2a479c3fd11e523d618c887e91e70c641e748f189921522477c4170a9923b6123850a91d7078c15048e791be072c47348e984e60a92473c207093e12841c58025065d20fe0c0883e9173156417788b90ae1239616482e08c7f155422e84370b1a22dc2b9415f891e14742b841318a7e0b2c1df815f0261076e34d863e83ab075400481da91c7132c470c1cb040d237e0e5832d0941137626e853e8c53025c11f80828b331664314836691bb0cf4263833891b715542b8463b84d60a3431d857091b30edc1f448d78abe0b0a290c5210b1923563ba81ab102d234e123823f0411234634886378d0a18da44dc15b1135233e2908572919b0c9424e48cb877210bc1e648c989e6179a315c62b06cd231e45686e8918b10342a748c3836e080a460c45d0b1922fe0f382f7053d22f6267887c912b22543db48bb8a720f6a45cc58d116f215434548b58412065410548b3886e11ba458c4cf115922be0f38082915b150c2a748a1807e2282455c47f093922a61c583890b05229e0f5820690f3105c43c43238ba20d841b183230765187e336861e914b15542798570914711042ac85729143153c44fc54106792276296849e913711cc0c445e78452179c2b848998cee1a4a44bc1e304fa0a9244ac8790f7d224e185830d06c1224633386770c710a9e29882a6911f078c13e829e911b08f4445c15d010517461cb839906c516ae2d585d08bcf1a4c33b85e69113146c24a88878ce22216347866291070efc1ed488186c60d841c383328b4f169c32b487f876e0f2a2e5c6890b95179634785e490b311bc31ac8590c6920de41b86628bbf1a242ef45a58cc61694338851a90fb10642a847c98f92005a43dc41310f316442a848778832103c40446658d0a19923cbc7970d7a005a43ac4cd0392081a439c5430a9921c62a084bf0a9121be26585508d331a6418145c38d0e170a436c58910d72154329445780ea0d9c2dd86890c550de61bc845690d30a84152816101f9219e298829690cb14e41e984a090c7113c1ed4861881211341ed485f8a8212fc2a5465b8cba196a24cc54709320f7242ec4110a9d216e235868d8d1a21663478654908b20cc338466f90aa19ba34cc8450d3117f62d585fc90af10e40b8846a90ab1a6c34c485384e60a8a428c5650a7d213e22e846a8bf31a142fc484d84e607ac15084af09621214124850a90970fa4424c69f108f1a1432148458d3618422f9c5ab0be519f629485730cfa1a6c345484381920f041ed4841888215ca41fc1870105188633e85288b8318842d1c0750b46170241ec43d08d518ee2f786908b5316a431d483b87de20e61db83c8906f1a3c30948358c2620ce347868c906310442a645f58d3617d22dac00300ea166c34485ba8b3f16d42cec0030b3e1672417c6770ccd185e2d58616905b1a3c31a482b80060d9c2ce86830c5917be2d385ee905315642b845ed8d1e17b2413c7990f461e7c18c83c686ef0ddc00b442d885a116c2354825864a0f62411c2ab0ee9208615582b30dcd) (ReplayFast.packedGroup 6 0x211428b49ab8f4612fc3d249a5934a13cc4d4c82f0d2615c24d3c571108a14524a8c1db10aa0f944a88588879f02dc22083cf11452696279894a82071a5432d86910c6e1a2c0ed83ff0205268e2a084af095207ce12381f289ab123429183c686cf0b1405082c3058a135409385cf06cd26861dc842f132215ca4cfc4f104aa243a4cec4c9082622b24cdc89b0716128228cc66f0a3121b6436846893331a2c348869503b618dc32d8102931f1c7406d898e90ff0fd443f499784e60a5a4cac2b5057a1dea48ac27904ee1a0a459c3f5107105d61ff83a902ea22ca081c437076e117448a83e9020611aa476c8ed0ecd264e05683ca879f1a4431b83ce93231a4431b83c6931f1c740658674931b11ec4a5426f84de11f42de498b88f612324c4c62d08fa16724c3c5df0b7526162a2848703de12aa4c1c1ef0965260613b868492ff0ee41e3497b8e320b643a9415382a60b124b6c47d12f513b6272896d09da18aa4bec25504ba1d224bdc1a3091d25e616d82dd0e0d25de18783110a7d0e8e1d1843508d105460a781510b1925d61ca83930b1125762af845f12b90bc62af82f10a12162a4b6c4e5092a0c74315413f827e1d0439f896d0e561b2439349698e6a25a24b9c505095525c6294869e92db1ca44b387250e6e1b8c4ba872b05ba1c140b589670e4a150c2a683ef0a961b8c39b896b12da1cc41db82e712e61cec18c83cb12e218f24b6c5430a9a0fbc209873902ee25b24bac7290b221cac39c817707fe25b24b9c4bf0e7925c630b896f8606096416d872292d702dc4b5496d929a1174351865b08d610e44b5c2dd0e09259e4b386e292d3002c00a80130c9d259e15c872a827f04fc4b1870292cb250c28c4963857a1efa426c41310992586172885292b711742c44925897a249209fc13f12b5257e23685110b1d1396272847b091d2576179858c92b71ef415e870092b30c7422b49578cde145a3ecc24908c91bc62a2881a827f04fc37c82bd0f6904fe3ec813f0de11666114822700d608542cc85b0827f0aec09f495589861e924a9c5430a951f263d987c88ecb002c3b245eb8bd6076c42a86210f760f942c4847912a30cd428284a892830bac17685a0917f18e441784908de325043ec88bf0de21d82476c4c30ee51bc645f877b027e0b7438780b705b61d242a1854d07de152c1db895108261ebc4a986f10f7206a418c88ed11f1254e42f87ba92a31c4420e494f8c2221544a6c55f05ce23023e6c76b0f99252e0d4848e92930a841528161128f029407e49418fb204fc4a08945857a1e4a4a0c7d9027e22fc3bd87610abe25024a1c65b0cf1250639783ff076e11744a088c105ca214c073893987d224e432049418e5e0edc34e8939905a239c47bc2dd0e1d239e1ff80b708720f2246ec5410a861e3245fc2bd027d226e23f84bf093d0d461a8849c91130b6c3a94245895212bc1238464827f091409f4875816a030c415461f8b1221241f245c784aa13bc1d288888b8b10a421a8366848b0adc376413f8dd21b9c12285430a9a21d437d84130de60edc1f785c5027e1bf442f86fe827f0c642e3861f11f219ac33485e90b520f2c1e382db05ba1b94370813f045121d62a5854d08ce107426186fe8b8b09542e2461f835217122e3c4ef0b8b0b6c37242458dd209cc2a186eb0b221bb437d855f05ce0edc1f8845d0b1a1a9435186a10c16191432d85d511b20f9407382a3054a091417d814d04ba0b9c2af86f50d4e21d407985c70b8a187c18384bd074a11b428c81790a12168243ac27101420b12426c4c30a9d18762d0861d060d1f7625d831911ed1f6636482b50dd9094e129806504511f561dd83c88fa319bc28d47cd802a004c00586768f930054009800b0cfd1f162fc869f11811f0e27788f8842f000c2f182168f5b0b743af477f8abe23023b2c015002619723a5c70f08720edc22e85a68e5f16443db45b5841e16d2388c4c30f751bc627787b88dab095428d46d184b2146a366c3f10df51b2615882b30dc5135e26b84568d8f128424f838b87160cba361c7330e5a16d2293c26504c6149a10fc27b043e06dc0f1819f0a5a0a9415080f905ee020c02a8265040504be06480f7025e044c1d5805501050a0e275873a825f0a0c1e080f5025e02aa358c53507b912b6256852d09611aae22e862e8d371514426463b8ab218ea347c3991135005e36880168d0f1b7c34346858d521a12341c6dd0d051a0635c86808cff1b0433f46778d6a19da344c6cd0f9119d636c86748cbb1aac32e46518daa1942327c6af0c9d1936358864c8c971b1c325460f873221d21bdc6c906f50c3601f830c8a17092445f43918732142a19ec39906790ce61cc833886770e6419d43378d92183a183c391060e0cda1bdc6c306f5005600a837a8017002c1bd401380260dea00bc7cd002d1a1e3ee80168d0b1bc400b46838fb2005a340c77f002d19fe3d680168cef1d9400b46758faa005a32ec711002d19463e880168c9f1cbc00b464d8e96005a325c7c3002d183e3e2801686eb0dd400b430d861a005a187c30f002d0dae1b5801686170c2c00b43118622005a2e7c60f0b9d172630785c88007194400145b78ca216da324c6830c91180e34186028bb31a0c2ec45c58d06171230ec6830c3918ae344862a8b371a242cd46198d12193a2d9c6890b65)) (q (ReplayFast.packedGroup 6 0x53c4f349658a8620c24afc54312a3132c2a54827863212dc19f84eb09160f0c21b88270c7218dc4178691091a14742b7493585d60bb422b491d899e231242dc5090a0e115a41ec3b7086e247241bc85b0ae512c625784b10fb312142324795804200a4103414f829e1e4a35ec16d1079053e0a786eb0a860ae43af82730d7a1e5415246bd829e1bac15e872905721d7c35e8795829e1bac15e89650e511af60a786eb0f2a09cc2a186bd10d20a8407d87970f361e923d1c83706051e6e26284b08f2f092417d479584e601c43d485430d7a0cf419c860f03d621344dd83570542082410387a1081a0b9412581c302ee1e7c181874709e210dc30988330aed1aee4ee86548d1b13ac25b890e8a8f1a342bb44fb9066236a154c8b711b5053e3d2814f0f26150c20b854f0fb21e6425a80710f5215543cb86bb0f2a1e6c25f84c50f461ca4275825d11b626b4487868b0d22142428383a70742076c42a8665127618bc17282ed08ae0ef41f283e90682039c4d08495055213ec3cf414f8f2e150c03887a90f42053c20c854708221e643cf8437076e24d42aa83a508d2194c32a882d0f4a275c23f89508d270edc3d08437126a15542b9868b0d221a540ed863704bf196c45083c6829f150c2a784b50f2e01c43d487a5098612fc26287990f461ca4275895f029d08ce2b7868d08d1053e3d083a500e21ea435d87950f3615c44d3890f0d161a4c34a823310aa175432d89351182158c234814f087610ac12f495f80e215543d447978f2e1e843ec879912be0fcc3cf495f8f261e5c3d0854307de153c3ec879900e21ea435e8339136226ac03887a911b61a4433284b50aaa150c3d284c50e5209744d6890f0a0a0d2424a848d09f611e44c147d98a8621343d2479780e218d623385948bf713242fcc4130a9d16c621e866c89f706840d5875f13a6265a154c27d0a8a07bc154432f8906128424f84fb065d158e1d2846c89a7076c42386530d3e257a1e9c5fb0bf2191434f89ea80e326fc03887a48753239c31a846a81d30a8415282e501ce212c2c740718f2601c43cc84c30a9e106437582bd05660ae43cb87290ef21d7c1ab827303d6082415082a5047a058417d407180e2276c3c989d50f421e7435d87950f360cfc1d280e907de151c4f4856307a61e8c25b87970dd6104449a879f076e14641d185b10952091428284d30752115c2ae842910d916c63c989db01d2151c19f89e90f3a158c1e987a30b621d1c29d848505b61d7c15582b70ef21ca40f584ad0fb20a823cbc2b913de1d7a1e9c47f13b6151c3c984af0952091426d89cb11361274208832d032a0f4c37587970a7e0acc13f87788b6312dc2d849ef8f3a0af415987290d361de24f4c6bd0671272e23f836f09ee1eb644d89e9093916c63c9825913aa1e841d284ef0a3619c433c88850cb616c43cf89cb11f21c340d787ac8b630fbc3d084110dd624d40bb846c81d31e4c4ea87a10a9e12d425f84c50f461ca415e82b705621bac3af877905b61d1c0d485c706260c643cf80d9138e0f8203ac07500e716c4035407193b61e4c4ea87a100e601c4176845f02d227bc329865f03b6215430b87a50a8203a44f9854f098a27e24f9c45f0f260bb42c787a50a0a0fbc2a389f507de0cfc22f879305da163c3d285410a0a230428f814d0d7a0ce41f484a901ce03c429d877903e20bec15140e98f4a15043cc84c30a9e0fbc07449ef8f2627544f789bf0f4205a422f854f13e61e924fcc72913ef097418149f389861e641d283f708d927be3c989d50f4205a422f83ef08da11ac1d2879908321034375879f057210e43d6870c8a330bac284824f0a32163a1d1c435062a0e8c2e0c635078d03a63cc840d0f3e106437586bb0f3627cc46c830701d217022adc55b13dd27d635e84ad066a0ce44f9c40d0f3e27c61db83e492cb07ac3d243a9875205e4130896508d927be2ae845693db21ac23649eb87d2147c4604875885210d443a49e9805a0cba4edc9db0e52279e4f187a493cb133c2a549e38a8213142a549e189de145a4edc79313b6277e158877892131504206890893b7150c4ed84b50a95276e2a1879313b6152c15b875f05b61d1c27789aa93bb20b41e449db8a86152c2a1879304ba27543d089db0e8e2514375854d106210643cf879913960b7c38649db92aa1e643c9825d13aa1e841d2851b0ce222144d58543035223e43cf82bd10621baa4e7c9cf0f45276626287a490b3100c1d280b702da10e442c49d593aa16443c987a50a8213142a68729082e0af437549d7876e0f0c3cc83f3104d27562c889bf0a95274e06680e10f2d272e21c83a507fa05c44e549d184ee24324e7c85f0f4927360e484cb052e14c42a543d18a5e0f444e249cb88de250c28d49c9899e16042a849c78a8627162c0854c83a306fc0e88376937b0a5c48d827904ee26f24e1c47f095d27062a789bf8a821e924dec32d061526ee267854e92d30c0c28d85d50c2920d612c84f1060620d42b8496385b21d222d9c7cd056e25a2120c2410332088a23bc9630e82131440e406d8282050c0aa806d0b6616ea22cc45908ed26e621c816d07fe213c21c80b70caa20b4459498d80560cc2053c0a701fd139e273898c936f09f413f830a936b0c9425089b38a720f724d8c4eb135526be2c4866f8cde14524d6c8db108b) (q (ReplayFast.packedGroup 6 0x133c2d3854f0a820ea43dd45a780a6070c081819b07de104c44f83a9133228741db877b08ba287c2d3870e93331cbc409489f913e244e3c482b30f6d227e21b8555133215ca1d4c2b31411040e267819b0aa2103420983a90206227c489807113ca1dec3db87b505de18fa4f2c2fd05661e1c31f878892270b3c50548cf807200f4104489f899e254a081c4cf12a6040a3a5c2b90f69040e1d484cf0aa2104c20683ef0336014c08187870f121c2c21b83b7016e227c0e481c30f161d2c3a2489f899e15442098789075210343c3819b076e239c31b86910c7a17cc05b843700a606843ae88cf0519040e1d484cf0aa2104c206819b00a60abc081876d0ede1c241db88e70c66076c22e889e8207133c2a88413081a0fbc0e481c30206200c38c880d0ea615541db80b7088213cc48941038aa20fbc4f283b70205279638b855508ba281a081c43713ca1c6c383855509e6040a4f2c8e70c661554507474b89e6155448943a9899e1544209840d07de066c51083a905661edc3a587b4875328840cd84cf0aa2103420989e50a860fbc3c387890e160edc22e843902da0ea2510c19b13ca150c50e8a1f85ba282a50ec79105661efa500c6f9140224720cdc0530336287437443c58ade1a443328493078a19f250ec6ed104209640e186e48337150c48e86f90a26014c267819b0e0616442a786ed0df60fbc17e830104b20edc22e84d30dca0fa40e281b701ce1a1413f82a5142f07ac37f419b8a86247437c84cf0a9e0fbc209819b0df51aee35d846a916b22d40fa4a0f88ba076c42a88d905362302289c9e30dfd01662aa845d00b1066e2aa845d086e016602c895b0a22143c11940598d3a1a8c419865b0ade144c23440538336283c20986fb081a1be4267824b0416016402982050dda096437286ff03d607943748685104209e4166829705b601c405687030ab220f2507c19b1407133c50149618abe260a0cdca0f123a0164267824b0416014c10281dd0a9e152c5098413142e0d5c0cd829705b60b4416e807101c6157c0528a1d0f6a1cbc47b845d0f8a05b421c877b12c2260a50ec2fd060209643a887530e0e286e22e8a198872260a50bc4cf0496081450581eb142b1dcc15c87ba9427153c509854a8f8b03ac17787c50d99066e01e853b033609e41bb82450ce9284e209859494231dac15c87b29417282c127877a94170ae45054a0f918e283615988dc940f10f40b68836940b20cc45245a78872169a081c1030add0166267805907de153c463c5410f751b3613682ef053919263da83f50dd9101620283f507f2200a202c6cd0df1093e3b082af0dd9016626783ef118e28142a785310a861504505829700b20786159878c80b3133c1f785510496082c0298205007a016419f86f50d4e1bdc37c80cd0d0a0784041814d140e098412785950b42119c3248404940f0b6c5034a0b90421d72504c2590e89281e12c86e4940b133c1f783f51407153c500c5410dfd231e26782b90556231a2e6c4cf00b6082a02cc4cf00b2082a2b0c5bf0b9a115c093856105891e9e16887a705ce1ef24ffc115004204624fec85503b61554230842507da18bc0aa80f2927f199449f828c92cf259c4fdc2b713f30aec37649f593d21cac155872693d30adc4f3c2ad0ef5277e39b83f10e71142e39882b70f5d0d4623f84af0956142c1a88338927b1104459430d84fa0c32498c39b08e9024e1028093040d213601f89e710d2081c1048007002209940ec40fd83d613142a7884d125a24c4150829f0a7609f401d84af061a0ce44f38419040e082446989df01f924c6262854f125a07ac12487d9095e00fc19c89e70832081c10489e910d124b60f584c50f3612ac49683390a761064434484d909a13142a781eb1262001c006801104fe0a94150816113ea1e6c25589e708fe081c10481d9047a24f24fac1eb015127ce0b8845d13df155421e8836815309fc1508249054a02a43ec84dd89ba11924f4c27d04f60c343cb89df838a072e03b8266837711fc0e581bb061a12ba026c03903d61314498879b095e14cc29d8487054a0a844bb816104920134041484d83d609cc15082a502c200ec262854f1262213410489e70f36277c3cb49e786ae0ce24efc4c503d609cc152803b12620a84426820902c20bdc041805906721a6a426c27303d60a841528161047a278c262869b05f60ce4168884d0b291d9638a876493bb170423449db805a0c3a4ecc55509d612dc4aa85070a1215c4346868b07420e9c42a893b0b19275e2a082a7898a153a14fc2a7053d27561e589d38a4612324e7c3a508d1262623d8988939703e408c415b8236056c08b49c1835612520a7c7a700e3053c3bc807105661e4a45bc8b70b15155e125820889d3155c2748570937f13ac46d49ab82ee26aa4d8c479091926ae1ff843708d5269e2a0884c93071634435846a92af037c431495592ae162a3ccc0af0172166a349c0d307c101c6038879912aa1bac0388799137e23ea038c6eb13061ca403886928c5b132c2a7407180e218b43d4469393b22702316c3ef0d250e162b98571070a10ac316479f905a0f1a349c41708221a4c3cf49838f26053c4ef49458a8212fc2a748278342265a0a7c14f0dd6260c4a28728829f150c0a7854d07de01c43d488310832105c3cf87990f420edc41389ce9307) (ReplayFast.packedGroup 6 0x237e41b82b311ed17d626285410a9e08142ba80710abe12dc2b684eb1216165434586910812239c2fa86650a8e0ce43bd831901d60bbc136848d053a11e40ee84ae8aeb12dc0e38275052e0b4416780e1143a1d2c2a3855509d6242c20085750d210e261088007040a237c3bd892d143a165447585f909d6243403882ef11fe19fc49c84eb07de10242a38319079e1d2c127838903421a4433288f891ff15542b8868b10aa23fc2c5490d91d617e450e8211000e081413a890d0cfe06e4167829701c6102449cc939098a078249cc54f0a820782486c2cd0e9209d427584b7114a1a44332890d034223e40f08547098a1504204854e921b0a5c12780cd0e96151c200857491d7084400384cb0392084449c86a911d610244de80cd0cfe0844008827709060a5c25080e307aa243249cc24f0cfe09dc24182970942127c06f838a925b001c10888df12592376329885511b924b600382050e5e0e94201877b04220b4447b807102da157c177845d13da230246ec8dd0ef523fe0f08505098a150424381e50955237e10282b311be23fc2ca8913125a17e425b82db07521d142778895096124b62bf889b03c123fe1028591143a239c2fc88ff0a8e1024486c94503c123fe26583c311d7078423f899a91cf1554159877d0d6e1e0c25b84eb11b61a443c686370cca13142a0854f07de10242a388f90632275400f89a11316123424080af08fa10fc41548df856606840e481c30bf20ea43a284b709de237c4898591143a2294348878d0cca13142a088f90a9e10242a348df88ce12c42ca889585ce15861688070841f083c2b0484d940a1a723a5c70b05661c3a06ec01101b91ae618b831b10551aa636086b905661aa2324c7b30dee0acc3c2461f88ba0acc0bb870b140e27bc50e4161854a05841504211941608422fcc7b905661e2a2f5c71b01b627221c4c2cf071107860f087ba8aeb199431b8319016e27522a3c78705661ed226ac2df0e9112c60bb83a512d108ae20183a5045512062ba86910c6e199426a446f896e0c6431b866513aa0a2c47c44538782112429e8296889306e40e3830e809b237c196804d0902114c224800a871319242b8435187ba0f6c1c48330853700ec01e82a4849f09e40658296845705b421e854708dd08163d782b30f0107660d0829682071ebc15c876681f70814011820881bb09f4486405384fa23aa026c8df01ba14e41ef4007849e014c505824f009a014c26780070aaa1ddc43d876f07f211742af80710a8624743b6876102ee23fc081404d800e155412784cf0572187c2a1891d0f6a01343db84131129013612780070aaa157c03882b90a3e014c267854304f628443df86c10a9e117402682f905ee020c50a81eb09620d44426404d84f60fd415180e711b2190416b882d11ce1c3a003c24f00a6282c12785f900a603ec2a1891d0e960ffc267845d076e001c2f58770800f014c12785f90a8624743a583ff099e153c1db845d009a122c50a8543099e07ac14d8505125a2614256800706ae081c11581d881f7014c12785f90a8624743a583ff1422133c15c86c10a9e11741db80fb00e209ec49c87bb03d60a6c150850505f20bdc256884d010524e61db845d07fe17aa07dc543123a1d2c1db845d05720ffc26780fb0f7217ae50a81eb08fe25cc14d40fb8a8624743a5804d076e0ae436080bb07fe284426785eb0e92098c1328083127209fc07d87bb13cb07ac15245eb84d611740d785eb051924e615c8543123a1d2c1ff84cf0a9e11741db87bb03d624b4282829a809b013450a48ff88720b5c384474b8e961db22fcc61f0a86133c2fc8820919f07ac25582a1054a05843cb48218a86284a30fc24f00a6282a127c24f0b3f150c07e86fe853703a430f853b11fd093e02982118dd22084127410580d608442cf4053820a014c267829b0e0621ec46786fa8d7705c421c86ba919f1bb431fc2dd140e05c4370429b820a0a6c37d841314050a6e0828a0108ba0fc4286884711b2039c31f82e50536214c374450d87e210dc22e85550d22195c34f856f08d214344ad46498ab201c2082c649020a150c07e87ba8c9319242b68105099e2792324c105099e1dec49c891d0a9626ec32487b50826266446787be9273041446348dd85de1dfa467c0eb076e117449c410580a60acc08288dd119d287e27589ac919f24744dd8413100605dc4678a071015221e443848e941b02dc2208910820b0acc0828a0d1376104c3c48a1381fa203a504c5410f1904160bb8053099e04142a18a13140f0b44038894d05ce1a624e4c65101961c6a082c45d020a05dc1fa82b313921e424b8c55f129a09b44b849c9820610e441bc2dd0e15169e2af82e71431135e11b84d689a70bfc41b410582ee0fe421b810388d6194c32a81db105a236408288b280a7040c2d380530386092c026819b8f7609643ab41038b4e040c0cd80530496134c15c87bb009b133c2a1854f03d608241ab84ad01520132269c543123a1db426789c90eee1d842c882fd060209642a7876f0e860fbc0e281b708ba0edc33b84d307d209fc07382a503d61dca4e4c543119f15b42678a128b4f066c505819b00a6070c1d485a700a6071c0dc84cf0496233c50387b5081a133c2a7852f113e27243df4a078ada27964638a12913f0f6c1ec80cd0615169e02981c30336)))) (q (q (ReplayFast.packedGroup 6 0x1e6a3cec07f107d1a6e03f869a810701fc041471589821c523c2c3d900560f6a3b5c3d907b622a44c64735905e123238ac47f037617d430f46f7812a026c1044649898a12fc39d45d18e7a24743f344998e7a18b440a43d3898a130c398439d8972123a1ccc8090e3e115440f437f88d60dfc23641b584f60a9203fc7fd036a200403f87f30b22192203fc7b3036a200403f8399073a11743fc89230932150426284a90fea1e1423c83d30dee17442eb854f0fbe1fbc1f783a506320edc4ee897108721e7416b871487a71fe424c878507f203ac1e945d7898a150442e43d38f661fe424c878505d201fc1cc839d0c1e07741e985d70d9a1e721e9c45d07a5174603f84cf08321742324c07f13c61fe22ebc785036a20043d982ab05a21daa18ac315078d0e5e2c8854c836b01fc3fe83970ada28ac32440038006175c0da407f80fe1cd2324c7f9098a278c2a78595082e19223b2c25914611d3e25984b508f2076424745038a8616544a8449980fe1cd40f584c50a050e5e03f873507320e743fc81eb0c1e1ff203fc07f0ff90dce278857086e30b5c0a74369876a0fa203fc07f145a1daa03fc07f0ff10cde06c841110ba26f424c81c103a602061e0830e80ff1ecc12e8a2b010201fc49187f509720da43a782db059a20043ce84eb146a15642b8890f0f0a1a4433282bd0dee0dc43ef83a50fe6120417d899710a603dc19b437192461fd41cc8397073a130c20c886e86d31ecc12e8a2906e20dcc1b48a3710020b742c88a250ec928de49187f5035213bc25c87b304ba28ac1cc839d0aaa15c44d2899f0d2e1a4423c85dd0cca12cc254849503ba130c0fc834b0fbd28c627889ac945328c451487f311de1ecc2a182b10f0928a65148785146b0ac43d94a33863213ac1e38a2f91a215ba514c953145e28a43ef4a2f945a1dac5178a318dee0af43d949438a36250c2b14a2f8ff2248c3fa83a508ba150c2a683ef06e20dcc1b489650fde0edc18c89dd087210dc3b282dd100128b615b87b2832711f40c94a2b8a821fe2514c4c30ff1248e25f8922944f03dc1524337837a073419b425b84b60c0a2e8c05b0ba1248e1cc839d0a82248a512c7f302e2281a511c2d71445169625b83a50b49288e40e82d71445231646286a8944707942a08487098a12bc2f88a130a9d28860b086430105284e20986a88be316544f1431f897206b418f89728bdf17c42f7882f0d22057a508c545141f07bc1504a0b8a0a25524f4c9e90ec22816158875c9407105c23a4a01847e11924fec81709d6207a4f6c8550d550d7e1b2835f09860cf24e8c25d0e492736268854e93930e9434649c384ba1ce2434c8690dcd26c64cd84b70e7526be35484b2934323043c4499b897212f43f2497389d612524b4c4190d510de61b78378927702bc3ea45178ce6145a49cc3190b8d244622e898291cb13cc0d485e68473163411c858891430ba43c5488b887a05c422e83f71305194622083b707e62442240c543082e153c25a829501b2035406880c704e60a6c4a28481059a174c0f7848704870584150819f04860bea2e9c97706ee0dd42b544818ba61a1c32e86890c961944326855509e2110418c83f30901174e0f78487054223940cf417d8ba605f224ec53909391ad62a086b48b8f06a42e3412f801a04ba30ec00f1115087e007821e81fb151407e450387320e742564159886e15542b9868b10aa256c1f881db076e11741f286910c6e0f1c34a865b1142230411c88d902b20e54019846b08d2023430e44ff89fe0dbc281492d877a27f22e3c4bd0b8d1ae618286b8921b0fc450740a98a8a02a242dc39510b50e8e1fe83a291270e4c49d43a98a720ea23e2c55f0f8920f61f8883c865f0024197488b80222742361c6ad0d851e6e14d888a8beb17d444941bb898206ea06ec00f01b90cae4af832a838b09940e241e182020782307c5410f3500fe01f860e872300fc1c8433d807e0cf219dc03f0675238e29686c683eb013c471820b047607d247fc88111d70354473c1c7052d026602d811b06c6026408b48e180ee015407f811890df0d7425483131361040e081886f10d1237e13f868286731b7419c88dd903622360f58545071119be337858e838b0714446486f85721ef2434c1030ee917d626688e0871313044e141038bea040c1c44233874a100c2aa84eb046508162aa84eb087610ac42d89ae8207040c19f8205020228543548543098a07ac25784ad0a7602a43d6c29b10d11ad623f84a9048a0dbc26d87ac8d5300fc19c461f8126017c10345f58bea040c10281010c3e1c92321c27b03ce0bdc150461f8d6a0cfc2a183390ee613140f584ad095e02a429d88688beb0af42bfc2bb0ec115d624383108467117411943a987b20f6c01580a506210e2e22e85628207040c1c48725057a1d821c4c10112cd040e080800702050816080821083c308144f181e08657132c43789510392273429684a50942127c1ea838a840b08443548007071200240e382050bf2132c1d484a5052e14ec29884a111260094195820b067208ec0fa84a9093e08b426d8500894b002401087950056082c250823b08fe07d21d4c57f038e190c252853b00560a5a102c2110712001c10286a90aea01c40f084c50a82153c1f785f5143a164448983a511be04cc0b6845d05b611b446e83a90c3d) (ReplayFast.packedGroup 6 0x20aa096ca5704f60eac09682f90536020a14fc1b9038e19fa120c7a7103d05fe39088190d7607240568296825b09ec52b888f0fe60a7c19482a302fe04b4295811305960b4c02783770481295e02a818302250dc6423869f129a0dc2194c7f306520a7a52ac43902e2260c28f8a2a8f4b1e9433a804f0abe0b9c08981631305291602c87bb148a01644074a45948a01645298411100e293c1f782dd05a2053c2af82e708ba1c7450cc1711431294e02c881a8d330b7438f81710d31294605686ba948b01643dd8059148a1dca527c1591039291602c8a43856e1cf251fc71f08221c5a51ec45d076e28ac38e49ff847211ac2348151011a05ea4f8c03913fd239e24388e7062127be2a281eb11d203dc139816105420a6c14b82d10372071c17d89ed862227ae1248800938729043a048398872030441c499b88ba07ac2a288c10b120b9428282a10a7620020b2c16502de1682499c45d13e100ce019803712511c364a6870c91e725343d442058632221441681ab040921d62a2827b036a159414d81ef12ed081624882050fba11ec23e8874840b0c64442882d126623ca02cc54500b209cc10281eb0fb223a407b810d06ce0a5a3e8c46b0ca6076c42a88d9129a039c0a782a305ca1aac168881e840b016410288110f7a1f4438f81710e7e0fbc22e869913de207a34cc7a705b60b443ac814f04a21a644a6492780ee0574089802300c121de06380d50d051f4602c82050e7e1f443de450d81a20b3c14b82fb004614323e8c2dd103e204412e892710ee1fa41d284bd059e0b640a78759129a13c43e849279022222e16e884982b2207a2e0c45d076e056439087eb103205c421c83190b8211aa20dc5551115081620d841112d210641f786b5040a1edc3da87af0e1e1ee422e85a7876e10e418c83a513b9081620c896908221ad420d83ef040a1f8c4018719101a270c1db85a7132e068436788130aaa110451946cf86320b4416d80710ea60b9c09cc4ef0f8619ac33486170bd216a4181822902720f2a2d3c545018e0354086801703de23a2102c41108320fbc10287e10e621c4c22e81710872097423586551066281c33687ea840b10644b484110d6a0fbc1028737100a1c5c22e899b04ba0e940b885630ca6196442a85d5129a146c03884ef059a1d42102c41912d2104435a83ef0d9e1f2c22e820502b20b34390807102e2169a3e5c2d100e20b9c3e580e70fe311743bf884911b11f2e16882db132e1514474885303e207bc17d81d702ba249a367c54504e60a6c1f780c701aa0434474885303de0b944bb865d0aa610e422e825f1181106e208896908320b7416782d9148a106c03846678cce1252286c07700c1106e35a841b0fe21f2c36787e3101a204c4e182e713b1106e173841b0fc205643f5441b840a1fb43e386cb0e6e202c402897d13b108160ac87410eb624e440c40598a8a0fbc51e81eb0fb220443de841b081e1aa43f4845d0712016438f81710ac6194c0ed8855129a053c13d81b50542039c17289ea80b3205c408845d0f7a1b6c3eb87fb074a12dc28685550d1a13ac130805911b6081434582ed13d9143640b881f05be0b5c3ac814f04b213bc3e8894c88371f6440883ef08361c7c22e8a3888371f64404881103d6106c02d84c704121f641db845d03d615141f78a01066a0f94423869f0a1a25341b8881e940312bc256848514011f660f5854512d213143ec4a3d8a8a0fbc51e8411147e290c3b787610eda1c2422e8171087211ac329865f03b6215430b88d9129a039c3af827b05460b944e88302948728fc208841907de290c3db87b50f5e0f26387845d076e030421c83c90c6e195c4e74a4b82b21efa521ca4b148529362aa865094970fbc20882b714931cdc3828a4788ba28da51fc41112d210645228a3f0ede1c943b3876d02b21ddc16f87430d6a24e43b84a458e561edc3da87af02b21efc16f87490d6a24e43dc4a3f947e290e15b8738947f28fc15b8a4182b21cda51fc2b7125f1cc439b874105be0b5c39180710d6a24bc4a6873b0d3a22143e1479f86321e7a12fc3b70d3a1a8c416864504bd1ad625f86b4947b1dd43de82b70e7d28ee15b877494731dd44048a37876e28aa1b3c1b9038e1a0a0a9c15306cd28d614b81c706a128c60f58273090e06e41214a25890e28923fec0110ff928b606680e112ed0dee29d81eb131a0dea515c0c10d75283e3fa8a0f0d0528a60128350924702b4277891891871b74152829f12461fd2349c1c504ca230c341432780a60a84341853d0f2a0c9c1ee445588aa1a4a512c1ef095d062603c818894430fc41fb87e09333012c08d405780ae26624ffc057010526660c1811a908b21142b8498d898217d2491c04f13fe045c04b802904050cee26284cf06751f6625784ad0a760a8412487d891bf181c46b48af884e10f41ed80d30e3d22a6419866c90df11bc348483f8e561ed44cc87af0f7224e43a44801896600fc255430d8a7607ac25780fb06190dee0f5830d07110ca60f38082861b09fc1864013865a0ca41bd8013002a0c2a3fec1ef0f591fe619383e08feb09f446f47f3807600f414f47ef86260d3a3efc3fb0fcd01fe03f8a20809b01fc026400b80fe002a009c07f002504be03f812e8a4f01fc293421f80fe087a00ac07f0029025e03f80968f6701fc457479b80fe)) (q (ReplayFast.packedGroup 6 0x10c40d854500f607ac2b681331186039c07b80f901d220241cc80d3025a0b5c45d853d10021e5c15040e988ba07ac2a283b707e20fa4423869f129a053c13d807f01d201540c18505023620040678574825b034c48f410d90120fc4086407d84b20c0a03dc03b007a01ec03e87f3036a0bea095c0f7018a045a043c08702f9010e021812b0a860164490404380861edc39c812b0a8601642a7812d01da200c4078945098620343f183b707e6222416e871904ba06a4367412d80861edc39c82b70edd010e095854300b21534021859480df0b340e681bd06a20f042e940438256016402188ad05ba03b4037870f0f6a10e438887af0f760ff41d289450f720c6422e83b713b903b616e854304e60a6c45680d9138e0b4414b83e107b600b41e0830f032a058415082fb02ba01e408d835b00c101be095805900860b7445682d100e2157c173806f0986117446086a50d46185c32d871d02e20c0c05e825d0e6d02f61f8885680df04ac02c804305a201c4173855f05ba02f44a28a2108ba230434e86a3105a196c0378a2105ba1c5c38d8713076e1f2c18c8992817b0b9c2af8a2108ba2304351865b0e3a01be0b8885708da0e943f040438256010c037859512c901be0378043011f1efc0ac87b4808701bc3b0872b0256150c02c854d0a9e12d4021845d011e251426187b90f5e1aa40d583f701da1e4c13581310e1e04f4096857d017904f635286a30be6196c14689cf0276158a096c14b0abe11742a1895d05e21dfc2c482e50a0e0a8c150812d01ee07bc29a813c829714f413f827d027b1e1433f412d8a86153c26187af07ee1b0435f87ab0f620a8c15080e701ee03e40f881ef094e19fc041853f01ae021402583b502360fa40b181db0ca6053205ec26b0abe0e940d586bf0f561ec4213844708a215e44e7886d0f92194c32f86570a0a142428384850c0e21542f9862509c212cc4ae828d041a077405880bd058e064c2cd81250d7204b42dd41318f5e1ee422a83130b8e1352076c5430a9e130c3d783f7128a1ee422e84b505ae1c3c0d582d5074a1d244be84ef0a3619ec33c85e90cb608a44e7813d0ac5023e03787ba808704ac2a180590a9e12d403787610e561afc3d587b102021ed404787930f76251426187b90f5e0c641fe83a5040a188c32a869d069e2574178845d0086158c234843902f5023e037812b0a8601642a7856d0a9a1eec4a284c305aa20fa037c12b065225942ca812b0a860ca442e84b5078601642b681310e661ab4392845d04460f4c1fb83a50a3203b4038855f05ce09ac3bf86a50d46182c32d82c50ac6273c08e842102c605a40bc8171084e16ec382861901a61154221811b02960b7c1be8025011e01ba076c12b08ba150c42e84b507a60e9428c83f70c921ab4396873304f6159416b870502e2158c329865f0caa076c42a8617110a03b417282a10546129c07383690a7d03b62c7858d0606141c28e851f0aba143c13083e9091a123c18b81a508ae03b435c42238e7a04c602c812b0652150c42e84b50262251415b88ed13a21dc422e83f7074a088c13186a30d42196c2ea85630a3605c4277870907570b7c3a142238a86217447683a507ee25143b884b505ae1c240b885630cb2175428d84ef04450dfe17b808286f309744e4432980b204ac19483718a862482194c12b0a8601642b6854f06521c9439b873d09860f4c1fe86a9125e2922194c12b0a8601642a78131128a0adc3b688ed0ee20c641fe8939074a1d0c22e83b713ba10e416f870884470b543a14131856e1dca095c81102561ef2096c043069d04ae02c881b0e7e0994139832901b20a5c34c881f0256053c173877f0d4a1a7430b8833025a1d6416c85b10e3d04ae13980d90d32207c14b8545059e0b3438f875902e210f4128812b06060b9415182a101ee07c40f78683005a0f844d986b106f2088c098412b8c2620cc095432988ba09cc2a2880911161c7c0b8843907e21f42132ca3b0e7d098e4a6875e836f0b343ad414d86fe10b422b412d84a22294181881702c6074c0e0811501ee1a0a095c4f10aed024608a80910f35002e2b4800a821b28e438f40a1836e080c13182650105016602c880f14a6291402c80a10f761174208841907de04344cb81b90386071c0e488070cea04ac2e080f70e3a0b444298171087201c41728960821b150c139829b08220fbc06380d101aa0434429889705ca1a244bb865d0aa62862095c2dd059e293c0388751100a202c079c84d129902865298543148a0164050810d112e1eec20883ef0ee6201c1db845d14561c7406780ab818a19d2050c0590f76294c208805907de0ca405080e714a6104402c83ef100e0edc527845d06e20fa2050c0590f76294c2088543148a01641f780a104fe0a8c17280ab0ee6201c096871c8157150c13f82a305ca0a940f3809f001a104420c83ef0532040452b8083029a0be409580710156157c1da87730fa61fdc40387e704d61fc422e894d01e61a9434e825f0b92182c2de85c509b20b0a050ca53082201641f780a106531dcc0c8ca3d100d062633b8689148e19720aec15d03120bea096c45d14a902865228a530a86225c208805907de04b4038855f05ce1dcc36b87d30fee201c33a826b076e1fc422e894d00321e94352869d086a10a430585bd058a0b0c26c81910142) (q (ReplayFast.packedGroup 6 0x1d8406c83db0f7615044e243d183fe1eea0c8c52f0a7a07fc047848500721dec16484490ec20364168885d03220a5c3c984b50f720b6c1e881a105de1dfc3a483e10d3a13bc18986628323129c35481910f75129e297853911e20c9426488cd0afa0f82242c1ff0f79115635484ac83ff023c242803913ea1c9406c872708aa07fc164874105d21aac34e88330aaa15cc21383db0a5e2482242c45503fe0b2401c82b114122482236c59510e111560ff803908aa1c9c17489f50e4a0b44038894d0d4a185c16e870502e225ba22ac1ff00720ac44f482d100e2016416e894d0e161a940b8861713ed108616f870a87ef184442a89a08503121c14042c7928a1e32140c28110a106960d2873e848b0b7c3ac408f858e0fdc0474191897e11fc2a08191048a13dc44d43f783fe0b1c3da82c9084211243b080390ef60fc43dd85410a9e130c1fb87ae88430b1c22488f70ec10b1e0ff803908421c9c16389f50e4a270c22e873705d2277c1adc43902e20d6c4c142c788420b1c4e1445190b6156c2c542c788421c141638449807227d205ac0b50fa900be028802e88430ac421081ff00721e1c22e80390592088c4fa875d08920b4402c4449887205c43c68541128a153c3c584c30f020ff41d283191306147c4ee44478a822482210c2b10841110e26188fa87570b741d5443581a20452216c6a90d6a1f9a210c0390f0e1c2c22e803913d20b743c8843707e20da62aa84d30c5e0c9e454869c817b117405e430b910200b41b042c9864e00e4164830a86ab0ac43c44137826e0f1a164c2c907de00e41aa877b0f6a1c3c3de84190f5e0da43b083f78712117421c817904be1efc3bf839985a21e4a1c4c2ef0f260b44525436993ce1caa1aac2c907de00e41aa87270e6e1c14174843902e21cfc20c8a490e621c9422e817913061d041adc55f0ac10d5616483ef00720d5420c835b06d20ac44f9879086d30fbc3858a3f0e421c4c174817886b70ac44f487870e16117405e865310aa25342b04355807207ca194c0390f1d0b261648327882207fa164c03905920c2e3c4873905621eda164c13307de00e408081ff083227d416487b10d7e1dec3da87af0ec2117416e87bf0aaa10dc486825f0ca627fa164c03913ea0b24520872505ba1d02164c9e905621e1c16e8222858f0b74392422382b21e42102c6b50f1907fe01c873f03e71ef40d2c2b10f1d064e18e8892832312bc254819503e5062613a885082f3117421b825f0d5505a631c851d0e6900d62ec803482bb074c0e0864e80b30ba417387788087074c0e08682807f0d4401683dc80730164021803f021a00e42a189bb0c5a275c2a68595102a0b744078a2108ba1c7440385a70fcd04361398081012e04aa01cc7bd007e09cc021810d0072013c02a881b0a8a07ac3d988e902c201fc07b8083146227b2040c05b009e00e406c8297037207240408350827b03dc096c79b0229043601f82730086016404b810d0257036408b829711d600ec0dc844906160f72086c059008600fc4088097021a117413983671012222c38f8297076e2942086c3f1101103a60f18053090602ae12182c9033d025e06380f7022d00fe0218059007e025c050c9d70f75025e02c8043007e275c4078773008600fc2a1807b00b218b4050804f00aa016c04b885d03fe080405580f701f2042c04183510c8614e429e8243061d02ae44b812b0549025e02c803f0086028402d8055009e025c2a1807b144202ac07380f701f2062404180530c860b9408680708157016c510804f0a86225c0c4827f054a07fc2a740a1812e010c01f854300b2028409685430c5a0cf40748a208143025c021803f0a8601ec02c81f7015625942ca813d01ee03e422e815d0ba21c7433a83a502e2078c029846d01420b9432f819b120905762a1813d08ba039c4b281f701ae046c0b185d10ac6194c0ed83e9076a052e2c083da827b045c44b81318192035c33a40e9917a133c48b809900562202055c191012f00fc0218059012e013c02a805b01d2288405540e980b60154027854300f618b442e80d301d20d440ff820101ee14e429e830f00fe090a055c059008600fc2a1807b0156039c07c8131010502ae2a18897015604543cd812b84fe19d204bc059008600fc2a18097025604b648e83f70fcd04ae2a189bb1441025e02c8043007e150c03d809712ca034c074815b0236039c2ca8183025a020c1da864300e21174425894c812f0164021803f0a8601ec04b80f901ce04ac09e80830306046c0678675100e014c0ac8a2305f504f62a181318c8601c4173810d8fe2201a04bc12b0a86045c44b80cf0ce900fe40880970086016436e881f0aaa206c2a281eb118603e40ac899b10121a7441988db0cda16c4213871f01a60f8445d8801021a00fc3548355041218a408d410d871227f2074c0d3022e045452b804f0f3614f44db83dc812f1ef407480590086206c2a2807b03d61dd4461871f01ee11740b8810d02620fdc3f4805b098e0c9c453820905ca068412580970606046c3088613015a21542f68521051904c622e854503d6230c07b80e702621844329846b084e04f41508a0f0a7a1e1209ec46b084e15140f588c301f20b94181824b027a01540858083117627aa09ec1eb0412131c2b187e8826311740ed885507d2147c4cd40e980b2) (ReplayFast.packedGroup 6 0x150c4298417054203dc45681dd096a06e44cb81a102fe07e4020811b0f3a07c43ab41b9876e03e407b8417088215cc3488637015a03540858651079a19343a6831303da0d7c1d88082831b1bac16686e482ff05fc0e181b9038e19320bfc723039a06f43274103820605fc39c80170df6244c4108810830705ac41a417f8206005c15e86fa829b083446f412b90d6158a093c5950255040e1e18103024e005c0a68703143a150c2ca84770a95049e1e1812702fe10dc4548654824f040c00b812682ff11744d5414d9092040e0a6810302fe244c15e88210e7105fe4088103820605341ff817705a205fc038855f05ce286c16e82bd0e961c1407e871c82ff040c16882dd029a05dc1ff871f08721e9c1ad415383c21c9a081c103029b005c20280170e02022c37388950df60b7410286e0829711fc1bd88ce8117005c04581478dda0a14081412b93c62072093c1590e050286443851481170ae40458285002e08442cf89668117005c15c870080af13142438448806b24a430d8306802f015c01a801710261edc01c808f1022022c3b782c90f120ba42aa880301421a2c42a858b0a0a1a4431b83b707de10644b487e3101e13142a084a908f211fc294880d04da0c643d081ff078d028633688db088213c44bd40998a760a5a00bc01700af00d404780570bae203a00bc035011e005c02b89d7101d005e01a87b700721e240478057083225a4045876f05a21e8416d8753002e20343f18803076e157c13680a106320ba4407854104b212dc27789550a0a12a423c86210cc2123200bc4cb03921ad41978099002e03be13c80c7052d0286262880e8133132c0fa408b807200d43c482ab0f6d015e4088035806a015c047808b0bae1eea045c7bd006b015c04780390116028406c80350822175c19e80ef0a6214bc078809907b503be2ca8830813322f402d84cf0132051c08d40358f1e00d4077881e823307244de40ef85d2036436e84530d5622bc1934035881e207c2aa83ef05d207dc3fd87d70fd2117420d86ab06d21c7c352869d087610ac16782d90bfa182c419814f0eb2236c136815309d2235c14e8385046a063401a40a180ae023c05080ef0bae1dca077c2ab011e015c05085d700721e32050c03901371dd4155878e8117015c0478039011603bc20885d70142026c3b980d9010214c429e814b1061020606c808102560f0407840ef807203bc3c782e905a20b7438f814f02e20b6c4a687590d4a185c03e40f1852e072451a40ef8eea022e02b808f0072022c2eb80bd85561e3204dc41100b6133c48b83630642026a045c2ab0651015e0478057017a202404580bd0f6a00e43c382e900ae202c047880901de1db4355869d10661f8420d871705b21d4445288050b2a0caa077c0bd0f6a00e41558786817b015c525808f017a015c04580bd00ae053451081590232023c3bb83b708ba1fac3ff87db05d205fc03888f30abe09b43f889710d4a097c07780f10c1610e421488d7058a136409385cf0b8905fe1db845d059e09d42e0848b02fd053602b82ab023300e411140bd80ae2122045c5951179015e04783930116015c1f780c280af015c04587b5017a0e4a061c9d7100d02f617487ed0f8e1b2c22e82ab0eda0b7416882db0e2e01c43a881710abe09b44a68a070d4a1a8c12b824d0c16196c46b82c5042a047c0a640a186761a3a045c0a1017a023c1c9805702020fbc20c89690f5e1174045876105a223dc3c984390712097c3bf408b8f5e0f243d787ab0f6207dc16b82df0f261d2417787bb098a150435a87b909de022a050c0bd011e02841c9409b876601e404d88b50ded022e22e83a5076e0c644ee8429096e0e8c33785050a0e12a4315847908de16b448c848d0cae19cc06186690ac6146c313808b008e0d3a05ec3f100ae0ba4047839302320aac05e89d7040a1dca05ec2e90556081405e411980ae0ba404783930756275c19e82ab0e3a0b7416b826300e2016c26789170fe20d8c07383870766060c08c43ab883225a4155826305ba0b444bc87130e1a1a842ea871d0d6a0f4438d42638e121d9c1d582d704c61a842ea87730d6a1dc41e8c4b709de0e9436840bd887210644b487670ee60edc05e86b50caa1e7c3b84395896e12321c9c8090f7a015c1c982dd0e3e0b440a783f10abe10e40b882e912210e4e411805686b7053c2af8910822304440278915052d0c8e1ca83930b1d015e01c877b0652015c3ae82d1106e01c402c832304b20b6c3a243238abe05c41fb8302840b11741ad40578652023c01c877b0f0e0f443a2848508421c2c02b878b035e111c3c084cf018b28242a740578c5a132c1c8820500b60c8c0c18057018a2382242c787083225a43c082050f1606bc223c4ef04b216943e143d180721e1c3bd83d10e16108622e83f1146d0f4601c808f06520f443c3877b0ada10842238681144601c402c855f04d626841f883b70d3a1a8c2de864508f224cc3c68335098a1504224c1e5095d111e02780cf02b7056c07f8116884300e4047877b05ae031403880590abe268422e83f10fe21a8c073865b022e045402d81630ac61e021e8c7870ef60fbc22e83b7145610821aac1b9038e1a02164c447101d07fe2208191859e1c62047c08f0f6e1ce401c8354811f0b24242808f088e0f42047c08f090a07fc16481910892))))) (q (q (q (ReplayFast.packedGroup 6 0x10438183c305a204fa020c00102060f0c37f89a704ba1bcc37a86ef0d4e1aa44ec86b50df9009e1db889307e60c52005c6e505b21b82000c10305d20004005802704221d743c889f50f1e018c43c402780160b9c000814f05ca09ec042809d004e0b94173814f04f6010404ec1030a86105c15083970eee0adc3a081eb1039021608186e70e06259c38085910a25002e00082e90206002c108875d13ea1e3c20b8063018901b6471862c80c713143c6404180920992005c0010082002c17382e504ca012e017804983d6206a017c14f04f6009e37882a080170b9c0a7827b05ca1fcc0818543082e002c15182a101ee03e40ca802f0052008c094811b0f3a07c4013873c805f0ddc1b58375024616ca005c2e700e209ec1728543054603e407b82a10206105c3f9855505fe0bac025800b0252009c39187250d5a1ccc16983b70e0a11040608573149a1a5c348850b0b5618dc0a183cd00c60c4c00e838300da021404181ed005e193a013c103082e0adc0a4811b019e1e72005c2e505ce01c413d854305420a8c07c80f70206105c3f985550ada0bf417f83c3015a0424085804905c60394013802b028a002c3d981eb0a4e173404e839f09321a343f3400b8e0a1c9422086510ae6142c34b835f0b560eb41d881410106047410e82cb0ace002a0a2c555056e1c24328876706be0ec40a2404b85ce01c413d82e50a860a8c07c80f70542040c20b87f30ada08941718185009204a408d81490096193c0f7873c8097012c04181f10e79052615b81490cee07bc3b941498096051604180cf83e21dca024c18505ce01c413d82e50a860a8c07c80f70542105c067814502920124029812383d619d2024c7f302460adc13d864f033207b416580830ace15a402485b2824709ec33b819903da0b2c04185670ad21f34024c39b075e11d2020c00105ce0b9437386eb12ce09ec3808543142e0a82000c2e900020634000817f044a0b9c17281030092010412080378fe609cc2a18853082e0a84477839701ee22b40ca81fd0d0e03540e98023023611cc3ce81f1006d012600082e705ca0104120827300e2214c4cb82d101ee03543438a111039010637582d10e0500060bf82fd05d21554024800100b21adc3c1877d02461c9c02081a103920d543c5809f114a13cc34b85e70bd2089c0ae82cf0e1505762aa82ed05d61104033806900ca25042ce847d0426063c22b83b90cf9010617482ff0f1e016413a8041052d048e02c82750aaa0bfc174810303e60b3c38584410ae61a5c34885e90cca010414b81a11412028e174805903e60b3c38584170f061adc17e82ed05d60b9c2a784b509e226b412982270f1a141c2dd84bf0bbe07d43c540418aaa0ba402c82cf0e1611042b986970b56040c20b877d0f061adc17682eb015a0354063814102861a04033806900ca062c4a0859d0776048c05184570cfa11ec16388a080630d9c39f4001809215540bf82fd05da0bac17482e705ca040c0008295006201040ae41878e520b3c382415d83420a140a7873f057e0b3c36d87fb0e3e072430288170b7e01944644041834209cc14280710a86214c20b82cf057e03dc09486050e0a1ab4399815d0b7e0a0c03285e680630a542aa82fd05da0bac17382e50206053c16780410e3e11042b986970d2217a42ee86650de21fec13982a3054203dc0ee81950d06074c40b88e509e6019425c803080831fcc13982250a86214c15080f706e6105c45684b50a8623bc0ca81dd03ee068434b85dd03f2010408d84730f3a07c401b81d30ce900de0eb84d1005a0d7a000c2e7029e0b3c0008273006e0122094c7f30f6601540c3811a806f0a5c13982e510ee284440d400184e601242aa817f050a0bfc17682e905ce0b94429899701ee02b406a8205088207fc2b982bf0d161a5c30085ff0c0621542d585cb0b8625d40a1814100ca250401b8001125a04a2102c2e50cba284438e41ff8206012420b88ad096a150c1728273054207742aa817f05fa0bfc17682eb05ce119c22085730d161a5c42a85ab12ea050c034806503fe26742aa83c30ca210b20ffc4410ae61a4433286970bba17a427880310da6168c4cf86510c620e3a018c1a909ce25b40fc8227043200c44c3404980921c020dcc545120501260dc81a10aaa0b9c375817f059e1b8422085730d22199413a82e90dd20bf417f82e50a860a840ee819500921b8c00381c90de61f0c37e404985ca0ba4374885301ce06842aa84410ae61a4431b86970bba1a2c0ed8225020607dc02481d7133a1bcc1db83f3078e0fac1a1834503f101260d08555088215cc34886370d2e17742f485ab05d21ba437a86ef0d4e0bb417582e70032074c37e88e509e6019411389410b7616bc2e580490166167423e818f078901260a0883b03fe22b41e684b5063201240fc41b98aaa0b9c375817f059e1b8422085730d22199431b86970bd216ac08181b90e0107fe21183bb025106e622082e90dd21bd4353828505fa0bfc17682eb05ce265c056814300ca25042dd86030bbe0afc0dc86fd035213cc113883b115a12d427381f592da08620dcc99d149a1bca0bfc2e702fe06dc3d482db0e8d06de16881b6831b0164168879082ff0ba4173818d02fe0164166874482ff0b9c0a782fd05ca040c16682cf0e0e1d642aa84410ae61a5c2ee87f304e6) (ReplayFast.packedGroup 6 0xcca085c05b03d6131c10485451002261429d831105421e5411e817e818307ac104824b0a8a01ec2aa84eb11b61a2c34b88550c2e162c181850502c620044c2811b0f2a0c4204ec10301561dd42a2807b03d60cfc08788c301ee1aa41db83f3111a205c18c84b7013a207c060810b0a3a157c0a7827b0c8601fc3ce80550d26046c4918758821f0cfc08180ab0eea151403d81eb07de1aa41db888d102e0c6425b809d103e03040ed810b0abe053c13d81b500fe039c07b810f11b21a4c2c2875904b213bc237851681830cfc354888d102e18cc33088f501820a2c38f87c30489042e42a858b0a0a200423c8621050e22fc144409d89d60272055c41713ad00ae049804102060f0c055881b0a8601ec19e87e70216105c267805b122e0c2c44085cd040e00ac11d817e8157206c02081030a86105c1cb881d004e040c0208093082e150c0fb8773093213ac055409d90de236a049c0270082000408182650126027409a89a70e6104d604e810304ca0adc4d38766813b040c1328417027e150c1cb8087013a1c9439d82830157236c34883f308dd02760818265082e04fc2a18397010e0adc3b887690ec61acc4e889d88127009c5218772810f1ddc15b8740804f01040008103004e021c13980ab0a8a07ac03d82a1054a058407b809d1002092404180630fd20d9c26380928157206c3f384171161021e0008041004e040c04381350a8a01ec09f87e9028a05bc0554145827e1514139817f052e07c45138042815704fc0638043015504fe20b8944826b206c4ce87e6810f00040208087004e09cc081813f0a8a01ec0a483b7028a1f5c36d87fb102e1fa440f841505b61d6412881a9026a0b74168817f0e3e053c11881f10abe0a84152824901ce03dc0c786830316121c4c284b3066a0d64277811b00ce058c323866b06060fb4309846108c617940ae418f83520944081841500a2046c0b183030c22184c42a85e5110a1634230846302ba12ac23c84ef073905760d487fb0db61f5c25a84ef09da094c2dd41358a8a21dc0f78487052a0572033c6170c1617a4181822902ca04d4033859d04e20b120aec27302b9051620b89a7072e1faa09fc81b103a150c062c59111dd021e0008041004e04fc08185450292051403d85550ada09cc2338297018a1b6c3fd88170fd205fc11881f105420a9417b80f7031a1d6417088a504a22394099868b0d2e215430b862f0606118c043418d839a06f4341417f882a1e7408a811b01f227c2062c273052e06842a285550ada040c20b854f134e12d43e086c50fca048c12e84eb135a141c28487130ae21a2c34b869110aa185c332862f018a064c24a41498e7e0f4c20b854e828b034408185550ada02ac0d08145134e1f5c36d87fb102e21dc38f81bd10821d64345869709e6094447288550bd201a4032862f0b16089c230846309ad051606380d50a8a1fa43f286a90c96105c2a781ef090e12d4259825d0a0a287a055c0c701aa15141398145134e21dc50781ef090e02aa0a2c0e50fd104fe2aa81030e7a206c36b87f70fa620542a184170a9e12d412e84eb12aa141c284813f132e06842b8890f0d161a5c34888550c2e19943178303092a1184231808d12b104fe1db87d30dae155405680d10e3a1104420868b0d2e1a4442a86170c6e18bc062819307990276299848711d625da013c33f0206009c354809d11ba042e2a184170c590276139809d1036205c2a281eb06320a84152816101ee042c40f89ef05a228c443b410b87e60edc36e8555028204fc38f88e7059e1e5c400409d8a86105c45689d7072e12d440a881d0aaa042c413811c804f0cfc1398103004e02740a4881b103e15140b782d1052e010c07b88e9028a0a8a0b7c47f0a8a09cc0638877008607bc0aec2d1048505262a18417072e251440e409d804e040c04e873f102e207c16d87590352094416e871f09760c643fd86db0fae0edc1f9813b0922139c24a85250a3a13d4168814f029218cc31e860710aa185c46b858b0b1a031411b8892829312ec18c84910fba0f1c05f80b30862262204ec543082e0e5c40e8819067e150c20b839701ca06843a0825d06320edc1f9809d02461c8409d87c30eb606dc0e681bd0d0e03dc42988e9028b249c0f882fa827719ac33486170b520c0c1e5813b078d027619f8543082e0e5c2404027813a051440d85450e7e1b6c3eb8555067e09cc09f8297008603dc47482a3124e07c417d82cf004e1c7a0a2c103082e251439e8103082e25143e986d70aaa042c4cb81c103a6009c33a871d01ee061408a410b815a0344328871c813b1554085873f102e0c6425d8143076e0fcc0a0809c8287229427981a90ccd04fe05680d10ca21c7a085c103067e15b420b88ad09a203940d084b50aaa042c091811d027e19220a0c4411322210209fc555023a1b4c3e780270e35048e072854300f6105c13982cf030a10d408d80f7004601842e9807903de143415040278aaa1104420868b0d2e1a4442a86170c6e18bc2c580c50a0e1424013411d863213ac4d48972821702b406886510e360fcc18c88f5112225ca072c481132d033e0b78257060503160b7825a813b1d6416c871e80831c0408180410dce259c37f808583d613142a189d71426183c50080a9061a1eb2020c10300821bfc031c4c513ae284c34d40418dc6)) (q (ReplayFast.packedGroup 6 0x124378806480930af439f82b300921e3a032c27305420a940b080a506ce0b4416e82fb01c608f4010820280070004080802705661e3c15c877504e60af439f800303920a5c40d854503d62522001c0270002000c3f4881f05661e3c15c877504e60af439f89fd103615140f584c7054a1a6c073833507ea24a427d86408007000415980270f1e0ae43ba8273057a1cfc080833f103615140f582a500061c540e480a5052d000e00082b3004e1e3c40d854505721dd413982bd0e7e07ac15082e50802207c2aa87fb0db61f5c40b89fd096e01ec28480030e3e0b640348759020e20d2013c0270002040415e82b90e4a0acc0a98103010a009c50a8000804f000415e82b302a6040c013859100ca278c2a1839708261f9c00082bd0566054c08180270b2201944af89e305b6150c1cb83ef0166265c16881a100e20b7417388150eae066c38e8319076e04e2059c001057a0acc0a985430202040c013859100ca03744af89e305b60e5c1f780ad05a201c41738815131e066c47a816b120d019600082bd02060acc0a98543004e0e5c20987310b220fbc4b589530e7a192447a863d0c2e0b4403882e705b60b74391870504b205ac181402780020af415981530202040c013800700c61f9c0008103004e019415e82b302a6018c059881c817f1e5430f40b380020af415981530392265c05681030a8609cc07480630aaa19444c740658206000401382bd0566054c0318065132e068440e8555102a029e25b811c80cb00040818027057a0acc0a9806300c901a627583190ae21a4431b866513a9019608082bd0566054c2a180dd103a02b42aa80650ca217aa032c55500ab13ac18c857111a221fa013c2bd0566054c1e187410aaa009c4d387310802015435a8a1312890156398873b050626c418c811d0ae2068434889970c6e199405689d4804f0af439e401f852e04dc101400b83e207bc3ce81d70046046a000c1030002009c067800b003e026c0d286dd02060f0c02a806501ea077a032c1c9098211fc24f86c701aa013c4c688eb041607a4116879d0226072c05340558f1e1b6c3eb81a503e61b7408183c3102e02cc40f82dd0e3e0b4416d814f0eb2157c13680c70fd21054263805b01ea081c10481a100620c2c14a824b066a015408b811b0462039c05f83b70c22184c27781db0c42179411483ed08f601a4032889281eb016c20a81e903ca1e7443b811a80ab1e7408d811500aa03d404140c7867e1e3c059881f034a0b440a7826d0abe0b6c3ac82dd0e3e205c36d87d7020612dc12c84ef12aa141408881350606058c0638295023608040fd8454826f013c48a41358abe255430886150c0e21542ea82c50b1a146c0928157074e0e8442d40c786320cfc0d286dd0d520edc1f9813b091a11e406382970a622454259804f03d21e7408d4111896e0c6419f826d0abe069436e83ef0d520edc09d88f9091a068423c8111018e0a5c29884b303ba07a43ce811301ce1b342fb8609105a04d2063c0ad10ee0a4447a81e5033e053431940b3834a1b74081855501661fa420a84c700b604dc38f88410d2e185c05f811b018e21dc1b381e5040d02fe0b1879d060607a42ab40b38f1e15542b688170ff61b6c3eb828503e6040c275859300f614240a180030e3e061416c8759059e09640a7868d11720e7c22c4003896e13ac18c884108821a4408e86370cca1234291847d079a02fc05980030b3a059441a41438aaa0c640b7871f0ff61b6c3eb82d90eb2050612c89d8826f0614068811a826b12344ea85250a4604dc162401f8206000401380cf0016105c2a082a7003d043e34886370cca274c1e6407b8aaa0aa42c5401f8206033c2a08001004e002c20b8397027e043c04989a70a9e051425a8001004e01ec158872d0d5a0c642aa84eb02ba27d446d811d0d2218dc332848d0a4611f40a0872305b204d422083cd003e02cc00141418aaa13ac46d868b10aa162c28486910c6e1ccc39686ad0632040c2338259106a06c43468151074e0e84361817d10b602cc465407b8632155427586b70f061df4393825d028625543a2850904ba0c642aa84eb02ba0b6446d811d026a1a5c34881a3035a110430b86370cca0c0c24681650a46167405983cc80170f0c35386ef0dea084403d87010a82131400389e30a9e1bcc2c88a130e061ad42aa86fd13b20c6412c81410015033e067881a82830edc1f9814082df0fbc1db8140819f1bfc0b780270002033c0c5c0bd0ee5033e08184170786033c0c587e7099e26ec02d8531072223fa0c5c4170392132c316806d0b9a22741c8805b03be08ec1b1822d0762099a067c103082e0f0c19f83b707e601b436b87d3102a12dc18c818b103a0e5c29882dd05b61c743ab819b09de04ec2468495131614740d08955052e142405688f50c6618f431c88550c2e17542c680cf0a360e84449418b86321f4c3fb86d707e60edc2aa81410e3a276416c819a80db0724265862d00da1294433406d8392132c036416f804e02720aec9f513d21c920a2c78105621cc209ac70b05621c12087c78b05621cea04ec78d05621cf2049c74105621e4203dc6c90dd1010602a811a805709644f040278126009c020800102060f0c015854503d601ec055809d0fd21054263805b1186229c07b80f90376042c469846502fe020c1b787950762) (q (ReplayFast.packedGroup 6 0x9ec15180e707da0d1c1f4402b803e00ac0008017006e02ac01640378002201a016c2b70e6d00ae00a80010ed9009620b8016803f0054012801f00561b8a012c01f0dc6000437c8211081a1aa42a180dd0dfe13140f5860f140202a407d8684803f0adc373401580020054016802510121b7406c80170816007c40f844d07b6114c0d2401f805a00040128809002a1e3c00b840b05d2036436e80370e7e046400b840b01b21b7439f845307b6109c2aa8067023615cc0b1879d0d2e185c181824b0e7e155441a881b0eb207a40e1801e806f009400a81f2804b00b400a8037007e009400b841101b2010c36f874108a601640344025802e03642b68411004a051439e80598c5a0724433402580b201bc012873a80df104406c85d70db2114c034c3db00ce046c23888ef117a14c4040406780b6013c1a8402581b215b420886af0e7a15040a489a71062019c012872280cf1cb4356855509d615c434588550646050202cc2e90e4e175c3c6403f805a00dc00a81f7007e023c0fb80d90086024a012c0250099010e062852f10c100fe0fb802d011e00b401b856d03ee005401f81450139009629e83db07ba0d442388024807f036401f825d0562010a026c06f052d010e3c1877d0d6e1e2c3c689a713b21e02012c025023500fe2aa805905d2228413a878d09d60a5c2a08571059a068434b86910e8a17a433280a2806f00040168015002e105c01b80c30e6d00de1588786805b005400086f90e0200b4371802b005a1b8c37482e907de102420686fb0de6117401b870305ba1b840b882d10dd600e6095894c806f102437d840d0de61aac20d869d0dc220cc06f82d90dca229437e81c90996013414b824f130100b615886e8802b000400a802d006e202439f810d081600e201bc02d002a000401b803f082204343a0806501d900fe2a1880b018a00e201bc2730a860a6c000802d002a15b42aa803701b22594208885d052e0cdc08684b503421cec14185950ae21a4439e86650986123c03786a908f21c8c00589370ec900de39b814b100d00b600a87010b3e1b8a015c9d70dfd0056139800103ee0054033802b10121b7440f80d905b60a5c1688051103600dc00b844d10860f8445d8043005a002c088816105f6092425984ab06a61aa201bc40b011d00ae03381f70a8600ac062808e80570a14000801500ce09cc2a1829b03ee202c40e80d912ca21742088337052e165425a84c310320974354806f007e00dc3ad800b0a7213bc259850500562554338851d110a252a033c001002a1be4380870304ba019431f86fa80cb10240334015802a01462a186f0802b01a40fb808f00d215b41398001002a014440480d90816024414b405184e60a6c0328145066e201a00ac273053601a42aa856d03ee000400a87d710121b6c40d813d102e097406c840b0eb212e414b89a5114a23943b2899f001611ec3458381011214241508855112624aa00ac273053615542b681f7082e22b425a809701b20a5c00a881504ba269c01f806f0d5214e43aa800b09e20a8425982e514150056139841701b20a5c14d85550ada07dc00a89a7024600fc03786a90a720efc00582e10542058425982e505ee020c1cd85050f3a046c04a8a03084e22dc2b9401584e6036414b81a1082e22b425a829b0aaa15b40fb89cd04ba13ac0bf8a1f121e15c403c8505073e1a44096866501ee12541ce831308f20d7c1ee83e10d6201441df844b0cea065c00a81bd09fe138204bc417115a12d42aa856d100a201c12e8a1f09d6269c282890f0ae21f8407286970d2206842ee866512e60e741a5847903f207744d7406980021be438086ff0a8215542b6806912421bec2ca840d10be1bcc1bc86fc80d3097437786a70aaa15b413989a708121bcc4a284bd0dfa287c34680690a0e14241d083a70d161a440ed8665012e0a5c01f81a1076a25cc1a4834111260f9204bc0e1019a041c3424091808603dc0488096827b09cc14d80d9052e102c037818d02fe01e409e4165857a0ae439241538a8a27920a6c2dd0e3d02be2758401146610fc057414b8fb2275a0a2c85f027e1652031c0630be1050e16d875880830104041406f839e01ba09bc545026d01fe13d807e82770fc441c41078a8a041a037c28f00dd04e61918450826f13040a5411d86122622089c545146104462a28a0e80ff0a6c03f410784fa1ff2081c99502a500ee01d83a880af150402b40ff8a8a289207ac391118903a6173814f05d21e3c063c27b018d035613d80cf85ca031e0dc881a817f1644059832a8133132c0e4861f017e02642fa40b3899e21ea057c401063212dc4ea848d015e02e44c440a5882622c203dc6e701561dca038c3f311e901a6485870280cf150c1cb40658a8623ba024c07701fd00de3bb89a705ca0b9c17480710f2203941668036804f0c14184848c800715044a285fb14261ad2000c027000201243f482bd0e7e0ae43ba82b30f1e000c16d875904e61fec36d87d702020f0c12c881b0a8a07ac263869b05420a940b08065066a0b9407382d1052e0edc1fa814f05f60b740d081c91252157c118871f102e191c32084ef04de019a024c001004e000c15e873f05721dd4159878f05b61d642b6827304b2012414b824105ba06840e4871f102e05ac3d187c280930af439f82b90eea0acc3c781010786) (ReplayFast.packedGroup 6 0x13cc452868b0d222154332858b0a0a206c02881eb12921d3c2564059805a035201dc02d005f00ec39f402d805e00b4093802f00761d02017c02f002a00b402c850303c1016e26588ad0392265c1ea80e1019a0c442504059805a00bc00a805900b6053c031806e80b711b4036805a80c70fec1fc87e280b7016c1fc806900c61dca02dc7e300b60fec0344059805a00bc00a83ef00b2053c037c2bd0e6200e639c817708ba00e202cc06705720162036c2bb0e7901662a186a900da12fc23f84a90a0a0b041f7806f00b2155422e895b10d61af2036c06d059e1dca037c2bd030e0592036c3ef00d20af4382406993e6016615e8738805b00b4017801500b2102426588ad03c1019e159810280b300b4017801508120162031c2cf0e39016615e89450e7900b602c808b00b200bc00a802d00021db408084cb00c61074036406382021074456405b83221dba02cc02f0002000c403402f805e013e15c8014805f00bc00a8a1d005e1ddc01d874100c62072017c02f0ee200542fc803b0e76018c40a40418f0a227a01fc45d02ee0fec25d84eb04ba0e944a1402f805e00ec00a81e105661c9a017c03b005e1cc407e87e6805f00ec0178015007e0fec020804f07f613ac2ca88db13c61a5439c865b02ee0e2a027c7730e3a203c16782d9029e03cc3ab4041808203f44f98738808327cc407403f82021024020816b009e021439286af007e1c12027c4090e7a1dcc36c871d0097037c2298956808310242a181010096021439286af0d5a09cc1fd8041020e1c8c02680e1019a193a025c54302021f7c39e87730dae1b6406e827300821d5c02680e1019a19d2020c4b709d6236c3488665004e1a2c0ed855504b21d9441a868d05ca0bb42c383a1074e214c42d80e70081011e22980f080830ef41f4403f820e037c2278863132e0f841e089da80770af400a402f802a04040178001056e1cdc403803b010a022a01dc2af0f0d00be016801500021db42a3800100c6201a016c015003f000415e8736802b00b401781a1003e1c0400a803b0e7e016c40d8823098e229c3c7402d803e005404d8069005900ee00a801f147500b601781a1003e1c0400a8775002e00b4205881711aa06bc39f8759008e113442182d501361b74354881b00a207ac46180f90096002402781c50076080c041823f100100be017801f002a026a017c02f007e010400f870100b600b400b844d0816210c02c806f0dba019c40d810b0f2e0442037c1811395019e00f8701005a005c226840b1086016434181e30fea1b7440d80510502190c0b0807f077e1e741d88930808300fc00f86a911ba00bc01f801f0e0200b400b840b0d52113442186dd0082206c02881eb118603e40258009009e035c3c2803b023614f4259879d049206e2025c6830222121c17d82490965010600f8701007e00b400b802f089a102c36e827b0096019c17c82f70f3a0102025c27b003e1fa440b84b7005e00fc0258701005a005c20586a9089a210c06b868303c6087c3ac84ef04b2206c0288487050221d42598161077e0424282839b12aa11d428e839f0141016606b87f8805f005400f809b003e1c0403c803f00b6207c2aa80150eea005c016840b0dba01bc02c8325099a0d941d8802f029e09ac04088db0ae6138c213849d104900be01782f906fd01be00f803f00f200543ba881f102e012c03d806f0096007c380805b002e00b420586dd05ee1e74097881b098e030203dc01f103e00fc02580150eea01ec037c14f04d601bc040c01f0e0200fc03c805b103e155400a8775002e00b420586dd0d161a5c42a85f30b160a3428280ad022e03dc085881a80f7007c063404b803e0b94173804a80f3007c00a809b008e01a601f801f067100be20582c1005d011e00f80150136007c40f806f003e00543ba803f0d52205c03481f70fd2207c2aa87fb0db61f5c345869110aa1894332858b0a0a206c0f584ad096a011a037c9fd11b501a600f82e501d200fa033c40b025214bc1ed4059803e1c04174878f05ce053c1728017005a102c36e802f80ce0164017406783c600ba02cc1e70f3a04bc0338682807f007c00a8264805b007c015c0011011007e00a801f004a00ac016803f0bae132c456818a807f00b400a801f007e005c09f8a42807f005c09f8772805b00b400f802b002e009401f85d7103a014e2c8844d016601641cb403f802a007c015802d02ba005c4b28591010d00b600f802b007e175c40a8015003e00ac016803f0bae02f4015801f0bae005c27588db0d221994312868b10aa1f4c3fb86d703ee00942a180a5115a1f9c25a804705ca0b9c029814f04f604c40944067809e035c08d403f802a007c015802d007e0adc39d403f802a007c015802d004a019c141873d11b61a2c34888550c4a19940ae85410e5a1ab439986af002e269c42e8731096a011c17282e70e5209ec15182a101f203dc0f781f1007e193a023c5550c5e162c4ec846308c2142428882610272168418b85af12e606cc023834d07c60d3a033c2b7005900fe3ce808301ae2662016c0250ee2005c01687770b22113401f80b310620166297852b0ed500fe00b802d0eee16444b2815c805b01ec3928a050a8621744e884b511da13ac2aa87690ec61acc50f8571121e276428385870d160e841d382e505ce076c49a875f077a)))) (q (q (ReplayFast.packedGroup 6 0x1bb40ae8543014e1eec22187ae809b1e4c2ac89650f6a029c3dd87af098621f2001c9450812000a016c6570059012602f870e804303d40104043859e1c3a01cc77b056a07843954019913215ba005c01900161ee200cc0190f6a1044011c9450f75002e00b80430f7e002c00c87b5137e1a44463866511de217425a87bb0916104406c85d700ca008c1898973034203bc14b815b0a7a28a2011c0d912360f841ee8471078200e408a802300920182005c01700861efc00c87b50822036436086bf0f621eac139854312ca265c08683370e561ee403687bb0f5e0134005897d05420b944ec404380321ed406c8043002d006600b8069003201bc09f87ba80df05643db4019803201b603287ba8033005c00c806980d21efa00cc7b90f5e01b400b841706321afc3d588c70aaa153c25a80a709d626fc0d0868b0d220a5c4cb80ef0c0e2154332826904ea09dc3bd867f091a262c3c982ef00321eec23e82f105860b144eb872b007a06a416c821702421c3a036c01701a21c3c05687b90632105c03487bf118e11042a784b50cda13ac0874069882e231c1cb40658a82110a02fc02b0c6e1a442d8405b8972211202bc2f3058a055c2c6404f8b22022a014c7bd00ca1ee402c8029009e017c06480d30cfe06fc171404f80ae01643b0896700d201943dc80570822023c02d849b092e013c2a4406980ca1ee402b80590052017c06480d30cfe06fc1718591011d017e02b805900bd019e2068021072223c2032c0570e5601643b080ad0342122c0ea822f00be005c02d87bf0972018a02dc467089a1cbc02d858280c71554275890b0bde24fc348405f92ce1d8202bc05700be1ef202bc7bd00c603d402b87ba80c701643b080290cfe03240a3405f898a1eea02ec591002d016e29580c5002d016606c80590052033433f8293032a1cac37687bd132a150c4a44059819a0a7a029c89100e1013e297844d07b1012e0008748808f1ee43df87490f2613cc414403f89e6057a01ec7b90e9206a4395403b83a60704187403981b2102c08d40378386265a018c4eb045500be1c68500805702dc49e401f8566019c3c74015885e25fa000c01f00de007c023801f005e053400a8001005600da016c3f9109d00ae00f8811005e00c400a816b005e007c3d382d10606253c0a74001803e005403480010056101c017844d002a05ac00f86dd007600c415e873f05a20c0c0a786110abe21542c5881b00a2141401681eb100100c612c8142805f007c00a806d007200ac000803f003e1b7400a8273007a00bc018403d84e600ac01f801f103e005401e881102ee15541f7845d0096260c15e843d0e7e1c7c0e480df052d00fe00a801f102e01a400f801500da013c00f875904e600ac00a82bd059a00fc39f404f803e207c01e8811114a1a2c42a86ab0097007c00a881f007a2044173814f059e1c7c1fc89f2805f0c9426681c9094226d42968533005d00f600f803d008f013c3ba403d8056007c00a82b3057a1e3c39f8273007a1d64166803f83860a5c07080cd0d06044c40d403d803e1b740158001080e005415e873f00960894170801f103e005401d8555059e060c38f403b803e0054159878f04e60af4067873e8057007c015402f890628b2010c40d09920c941b0835d012a01740118021136900b629c84870081007e00080150202001c00f802d002a0af40b2873905b605dc3918259140d007e000801f099e00b42ca803f081a154200fc02d0002005400f840d06e2019a016c001002a040415e8007134e1cf2000c0010d5200b400a82b3057a1e3c46e873e800300b400a80690076053c01682e70fd2205c40d84b7000200bc36d87d7002a040416d82dd0eb21c7c12c84ef02d60acc18181350f1e184c134852500a207ac442848f12920762017c02d005d00ee1688000805b00b401cc015006f040415c8868805b00e401b8015020200b404c803d03c2150c30e805a805b000401c8037007600b400a82d1029e011c3f1894d02ee1a9430b82db00fa1d32023c03b03c21aa416d8047098a1a6a023c8150eae12dc27782590962203a01dc0bf007500de0238039002a040420e89d7006d011e01c80010b2200fe4f180368073000400a803f029e00e415e87308073011c03182bd0071011e00f806500cd00fe1688164805b000400a82e7005a053a01dc40900a500b61728067112a09ec0b281b914290006016806f005a000419c803a80630af439f4001805a0054036802d103e01640a782e7006200543f480011022100c36e8101083e27cc15c81790e3e1dd4404827301be011a018c02d0e7e00b400a881f102e0004408803f0fd10006016881f102e00540808079029e0b9c01d800110120acc3c782b90eea017c3ac84f3114a1a44332827305c2113c06f86dd08a60f7c18982970342124c29281c706620df40fb8031013e1a5c2f4868b10aa181c3fd86db0fae01dc0b5816702e60c04317822708c2083a03bc02d0076205c03c814f0002202400a82b90eea0acc3c7881f05ce1554080805f106a1d6202fc7e90ff61b6c3eb805f0496276202fc27303860a5c07080cd0d0603740f1852d0406067c02f821b00ee0bec4a3888e80f300b402c806f802a01b6159878e80b300ec0168817002a00b402c806985721dd202cc05904f600b440f8555002a040435482cd0eb2) (q (ReplayFast.packedGroup 6 0x199431b868b10aa076c00c8437009603fc1e1803300ca12d40318097004e1b14510831f12da117405a805b0b36015a019c00102020fbc019805b08ba04ec11c806880cb01e42a7405d80021efc001801309d6037c02580ff000226fc348866500ce1cac0d588f9018a142a026c0010f7d012e000800a8027013400183c30192042a001c00300021efc083807900ba20c2001c001000610443da40038ada0004032800b0f6a1d8403a80e501a6210c1ed83e1110614bc189806b0216004c316872b0006012c059808080d70004005876109d626fc348866500d612e44e040758002002c3b086bf0f56155401880850f7213ac4df868b0d2e1a4442a85f30cca01ac0d584b9055a0e744b9896d01da149429183130f5e0a3418b831b015a02c41f080fd0b3a109c23084250c1a18bc11c812502aa0bd2035c001012a1caa032c0650ada18d2033c0df0125017e12a84f11249012606b80dd02060272020c01d008500c6000870e805b10e40b6802d116500ae0008031005603d43da811101de01243df4031822200c40758001005603d43df810b0c6a010421e807e8083022c11987ae8063044c0188001008209cc02c404181ea033c020829680630004015827701de031c3df863501ea033c38780310e56254448e8109021500c631a80f500be042c018808b0f5d017e241843d03ee03d431a816d00ce1ebc2018045120212f411583a50cae043431287ee8083038406680bc807711e400b402b807600ac00080f502221efc2aa80410ef621cc4b180dd0e1e03040834041800201d201dc02b00d6042a01bc441015100ae02f8001006e036400580f50f7e01d43bd89630e1e00ec45186910c6e00aa01dc54304e60364083803b019a038402080ab0a7e06744a4407f81de1c3a03ac29900b100de03f8037132e06840758117023203bc08580010e1e03d439584b901b21efc2758555137e1a44332839d12e6148c189807507de037450687b480eb155406287af014e041c03a83dc80ff000402cc03901e9010629e804100b201d408b829680b314f408c8296808314f405f800101ea026c01c403b8aa614d429b8533000203d43da80dd01261cac08e810b09d612e40208427007603a42b787c90d22137c332811507ba016406680e10cfe01fc0cf41158a6e0c4c1eb81d90929010600080930e5603d429a853707b601041ec878500b2048408f811500ff01fc4ca412186da0314198411f822615aa08ec0dd0109017e089814e805f0894017404b80be012a08ac1150095011e1128046807b089401e4037806e012a059c0b30095046e112897c823306f40254117839a012a08ac4890441044e166804a82230b6c025410f89de1b52086c4e309e2128c075c1cf009500d607587990069042e00087b8821300c43d740f580161bb202bc23900ae03d207fc0010ec103ee21b856e8187006c33840a9876e0c641e380c31465028e07687ae811f01ec047408d81ba153200ec9bf0d161a5c34885e90cca0072044c273014501d61e080a880d3015c07d846a8087010c3c9405788d60234234401d90aa181c2aa84ef0352095425c899f134a2394273896d00c212544d685250a460224178801d00ae216c03a806901fe10cc2c3842481ff048409280fe820f00043da410381ae1aa2068c27300a214fa034c0d100d103fe068882a815f034405740fd81a2047207dc0d102f503e606889d880eb034403a40f781a2166207ac0d10b75028635480a081e700043de40f180021ef42bd806a81df0b6402540ed881a031603c80c480af157c02b403b888a00ea074c44b00750396227803a81bf105c01d40dd881200ea06cc5910075035e209803a81ab013c2a540d180021ec2067c5430071032604e89690109021e0488086818718e428e80c2818f036414b40c580c6153a060c4eb0181030e417801681831104517802a800b0f040028864807700043db4005800a00ea020c005008102fe0028a2c817b00142e940b3800a0742055c00512ed02a6002830e814b01b403d84a080b7117c0a8846a803310dc25b831909d6016c28f85230031019603c854c809b019402640a382a60132050c88d0099027e09b804c813b1ad4026409b820e013204cc0ff0099025e1e9804c812b175c026409393ae0132048c0a90099023e455804c8117242402640878c1e0132042c9450099020e4d1804c8103226c026407f83de013203ec1eb009901ee25f804c80f315040264077895e0132037c4a9009901b623f804c80d7217c02640638986013202dc31907fa10dc5198169078d014e262804c801f12b4026400d93c60132002c00f000a0034000867e809b00043dd403f80a61f0a016c6370059006e4198885035200fa00bc4eb0729000e3df855503ee1afc3d581a704aa13c42b885e712ce1a5c34880170bd2199411380030f7212e4031805b09ca25b4030804d133e006c28482c1011208642f085e30b3a16dc058806a8007000c3dd40698abe0b1446b811f024216d2030c4f504520e0c24a405f89fa13e43e4404d80be1ed427584b90f2615642b681ab050a07dc35f87b100c21ebc2b8863b0d221a540ae8967015a1994026841109ca25cc4b6848f0626148c1f084270b2a113c38780b10d72049423085b880c3017c3da81f7050a05744b385430e22217202fc7930ab206ac14281f70576) (ReplayFast.packedGroup 5 0x142bf401180f601e40038107081a1aa4036806f00ee091c00883c1010609fc26e4013800e041c20680dd0012009c006c00d0e5500160158079081a1aa403d806d000a023c03783df09b600ba007c007020e002406e800d8c6a0032004c079001e1d8406a800f0ec2014c004400f800e041c07a800f004603c420680dd0d5201e403d806d000a01dc0c480d103ba1e4c3e2877a801f004c19f800b0d52003c395805904e601f40438024801f01e4009800f0f71004e00380a3020d003e07a83fb0056001c083800f074a117401c86790cb6158c0b6804e801f036404640098006259a003c01300121d8400382bb0e55001e00380090ec20abc00940078ef6004c2a1800f0f72001c3d7831900121d8405d86a900e218e4029807d105e035403b803b0f7d001e0018006801f01e400788fd000d003e007801380061bb2007c0a1003d002607a8009002a012c007809f003d003e00780f5002a23dc3df802b09e2004c34a865b02ea0ffc21b86910c6e24ec34b85e90086156400487ab0d7e1cac08d83b7107a0f1c05c8313014a06842f382270706041200ac02d001f0124004c0f500561ee4004800d007a003c05b803f01ea00240318953003d003e3dc87ab0d7e00ac004800d0e5623dc02087be80131ee407a802b0f561afc01888f70086012c3df8559008e1a4431b86650012100418c8017002a148c0574009806223dc3dc802b0096011c34a865b0d22199431b86970bd21efc021855909de03d43d586bf0f5e00741ff843702ea24ec004811b097206a418f896d11ca01842cb8072801300c447b87b90056012c02386950cb603d43df80430f5e00740ba843707fe018c34886370d2e17a434581db0ab20024277800b0f561afc3958093076e20f41e380b9063a00cc3bd8273132e022403e802501ce0244007833506ae0f9c104845b0496068407b4033876e00cc23e8034803b00ac3d586bf01ae024c00e872a80631ee401b87af005a035c062402d937203d2004c7b901ea02b4004803100a200dc3d780c5005a035a01bc0f5080201341cc80370f7d0146056802b0f7201e4006854b007a018c01fc03f0f5d0026056800b07860044004805111ee010c3df855900aa1ebc062883d01ad01563dc805501e9013618c8859079e03643df40318062013433f404980f201ec024854e80a304cc071403181b600c2027c2dd006101360658030807312e4087401f803e00e43de404b859e00c2019c26d0a51009e25e87ae804b01f402887ac80331ebc02f87be802710dc2bb40038002000c009804f001603fa009c079004a1532001c05d0026013427580030aaa03ec34a865b0d22))) (q (ReplayFast.packedGroup 2 0x11400d85db03f2077415082e501f10016003810701ba002400680090f7e00143dc8013000e041c06e840d001e03fc01580c30031003e0038107082227e2002c00f0e56005400280110cfd00160038107065a001401480a4802b001c083840d0d5201ec20886ed0132007a002c007020e10443768009065a) (q (ReplayFast.packedGroup 1 0x24a003c07903ee002c0038107001212d401384b900421ee2004c02b023607dc00487bf01ea001400381070f561afc00f80ed010a09cc3d787b9007a) (ReplayFast.packedGroup 0 0x798001000a001c3b08009000627ea004c0930e55001e003872b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h28 h43 h51 h56 h58 h60 h63 h64 h92 h94 h96 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4129,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1012,Z2238,Z3582⟩,⟨(R u71 Z332 71),(R u121 Z1279 121),(R u121 Z2519 121),Z3837⟩,⟨Z546,(R u28 Z1623 28),(R Z2803 u120 120),(R Z3957 u60 60)⟩,⟨Z791,(R u37 Z1909 37),(R u94 Z3200 94),Z4038⟩⟩,⟨⟨(R u65 Z63 65),Z1056,(R u37 Z2285 37),Z3651⟩,⟨(R u1 Z398 1),(R Z1389 u92 92),(R Z2591 u122 122),Z3884⟩,⟨Z605,Z1749,(R u57 Z2925 57),Z3978⟩,⟨Z864,(R u56 Z2023 56),Z3325,Z4058⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2348,Z3718⟩,⟨Z459,Z1447,Z2677,(R Z3910 u96 96)⟩,⟨(R Z675 u30 30),Z1819,(R u121 Z3027 121),Z3997⟩,⟨Z899,(R u121 Z2100 121),Z3390,Z4079⟩⟩,⟨⟨Z190,(R u56 Z1202 56),(R u63 (R u43 Z2394 43) 63),Z3775⟩,⟨Z486,(R (R u94 Z1550 94) u96 96),Z2748,Z3939⟩,⟨(R u71 Z748 71),Z1868,(R u57 Z3123 57),(R Z4019 u96 96)⟩,⟨Z944,(R Z2169 u122 122),Z3521,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4137 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1021 u92 92),Z2261,Z3591⟩,⟨(R u7 Z338 7),(R u28 Z1291 28),(R u121 Z2532 121),Z3868⟩,⟨Z573,(R u37 (R u1 Z1678 1) 37),(R u63 (R u56 Z2815 56) 63),Z3962⟩,⟨(R Z808 u96 96),(R u101 Z1936 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R Z1102 u30 30),Z2330,Z3661⟩,⟨(R u65 Z428 65),Z1393,Z2641,Z3896⟩,⟨(R Z625 u5 5),Z1755,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3983⟩,⟨Z877,(R u56 Z2031 56),Z3337,Z4063⟩⟩,⟨⟨Z163,(R u71 Z1175 71),Z2362,Z3727⟩,⟨Z470,(R u94 Z1475 94),Z2687,Z3920⟩,⟨(R u94 Z697 94),Z1829,(R Z3099 u122 122),(R Z4002 u96 96)⟩,⟨Z905,(R Z2140 u58 58),Z3430,Z4086⟩⟩,⟨⟨Z267,Z1235,(R Z2456 u64 64),Z3782⟩,⟨(R u43 Z500 43),(R u63 Z1560 63),Z2762,Z3943⟩,⟨Z768,(R u101 Z1889 101),(R u121 Z3150 121),Z4023⟩,⟨Z950,(R (R u43 Z2193 43) u59 59),Z3534,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,Z2265,Z3614⟩,⟨(R u71 Z365 71),(R u94 Z1320 94),(R Z2565 u58 58),Z3876⟩,⟨Z587,(R u101 (R u65 Z1704 65) 101),(R u56 Z2869 56),Z3967⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1971 7) 37),Z3302,Z4048⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1129,Z2336,Z3696⟩,⟨Z446,(R u28 Z1399 28),Z2645,Z3902⟩,⟨(R Z647 u69 69),Z1761,(R u121 Z2938 121),Z3987⟩,⟨Z883,Z2055,Z3372,(R Z4068 u96 96)⟩⟩,⟨⟨Z182,Z1193,Z2372,Z3756⟩,⟨Z478,(R u94 Z1533 94),(R Z2696 u120 120),Z3926⟩,⟨(R u7 Z714 7),Z1846,(R (R Z3104 u92 92) u122 122),Z4008⟩,⟨Z909,Z2144,Z3458,Z4092⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1254 57),Z2477,Z3827⟩,⟨(R u43 Z512 43),(R u63 Z1568 63),(R u56 Z2768 56),Z3947⟩,⟨Z774,(R u101 Z1895 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4028⟩,⟨Z961,(R u43 Z2224 43),Z3568,Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,(R Z1049 u5 5),Z2269,Z3620⟩,⟨(R u71 Z369 71),Z1341,Z2583,Z3880⟩,⟨(R Z597 u92 92),Z1726,(R (R u56 Z2884 56) u64 64),Z3973⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3318,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),Z2342,Z3712⟩,⟨Z455,(R u28 Z1406 28),(R u56 Z2660 56),Z3906⟩,⟨Z663,(R Z1813 u107 107),(R u121 Z2942 121),Z3992⟩,⟨Z892,(R u57 Z2070 57),Z3382,(R Z4073 u96 96)⟩⟩,⟨⟨Z186,(R u56 Z1197 56),Z2382,Z3761⟩,⟨Z482,(R u94 Z1543 94),(R u37 Z2719 37),(R Z3930 u51 51)⟩,⟨(R u7 Z722 7),Z1854,(R u57 Z3112 57),(R Z4014 u60 60)⟩,⟨Z915,(R Z2164 u122 122),Z3501,(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1271 121),Z2488,Z3831⟩,⟨Z525,Z1591,Z2786,Z3951⟩,⟨Z778,(R u101 Z1901 101),Z3187,Z4034⟩,⟨Z993,(R u43 Z2230 43),Z3575,(R Z4123 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4133,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u92 92),Z2241,Z3583⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1280 121),(R u121 Z2523 121),Z3854⟩,⟨Z547,(R (R Z1630 u30 30) u64 64),(R Z2805 u120 120),Z3958⟩,⟨Z795,(R u37 Z1912 37),(R Z3205 u122 122),Z4039⟩⟩,⟨⟨(R u65 Z64 65),(R Z1072 u69 69),(R u37 Z2294 37),Z3653⟩,⟨(R u1 Z404 1),(R Z1390 u92 92),(R Z2592 u122 122),Z3885⟩,⟨Z606,Z1750,(R u57 Z2926 57),Z3980⟩,⟨Z868,(R u56 Z2025 56),Z3328,Z4059⟩⟩,⟨⟨Z160,(R u71 Z1169 71),Z2354,Z3719⟩,⟨Z460,(R Z1469 u30 30),Z2681,Z3914⟩,⟨(R Z678 u30 30),Z1821,(R u121 Z3029 121),Z3999⟩,⟨Z901,Z2117,Z3422,Z4080⟩⟩,⟨⟨Z247,Z1209,(R u63 (R u43 Z2401 43) 63),Z3776⟩,⟨Z488,(R (R u94 Z1552 94) u96 96),Z2753,Z3940⟩,⟨Z758,Z1869,(R u121 Z3136 121),Z4020⟩,⟨Z945,(R u43 Z2175 43),Z3524,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1022 u92 92),Z2262,Z3596⟩,⟨(R u7 Z342 7),(R u28 Z1302 28),Z2541,Z3873⟩,⟨Z574,(R u101 (R u65 Z1692 65) 101),(R (R Z2856 u120 120) u127 127),Z3963⟩,⟨Z811,(R u101 Z1937 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1113 94),Z2332,Z3663⟩,⟨Z436,(R u28 Z1395 28),Z2642,Z3898⟩,⟨Z626,Z1757,(R u121 Z2935 121),(R Z3984 u96 96)⟩,⟨Z879,Z2033,Z3339,(R Z4065 u96 96)⟩⟩,⟨⟨Z178,Z1182,Z2366,Z3733⟩,⟨Z472,Z1499,Z2688,Z3921⟩,⟨Z700,Z1831,(R (R Z3100 u92 92) u122 122),Z4004⟩,⟨Z906,(R Z2141 u58 58),Z3443,Z4089⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1242 57),(R Z2458 u64 64),Z3783⟩,⟨(R u43 Z503 43),(R u63 Z1562 63),(R u56 Z2764 56),Z3944⟩,⟨Z770,(R u101 Z1890 101),(R Z3155 u127 127),Z4024⟩,⟨Z952,(R (R u43 Z2194 43) u59 59),Z3563,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,Z2266,Z3615⟩,⟨(R u71 Z366 71),Z1322,(R Z2566 u58 58),Z3877⟩,⟨(R Z593 u92 92),Z1712,(R u56 Z2875 56),Z3968⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4050 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1139 7),Z2339,Z3707⟩,⟨Z447,(R u28 Z1400 28),Z2646,Z3903⟩,⟨Z652,Z1763,(R u121 Z2939 121),Z3988⟩,⟨Z884,(R Z2061 u120 120),Z3373,(R Z4069 u96 96)⟩⟩,⟨⟨Z183,Z1194,Z2373,Z3758⟩,⟨Z479,(R u94 Z1534 94),Z2700,Z3927⟩,⟨(R u7 Z716 7),Z1847,Z3105,Z4010⟩,⟨Z910,Z2145,Z3469,(R Z4093 u51 51)⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1265 121),Z2481,Z3828⟩,⟨Z514,(R u63 Z1569 63),Z2771,Z3948⟩,⟨Z775,(R u101 Z1896 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4029 u51 51)⟩,⟨Z964,(R u43 Z2225 43),Z3570,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4159 u51 51) u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1050,(R Z2270 u107 107),Z3644⟩,⟨(R u71 Z370 71),(R u28 Z1347 28),Z2586,Z3881⟩,⟨(R Z598 u92 92),Z1728,(R (R u56 Z2885 56) u64 64),Z3974⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1999 71) 101),Z3319,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),Z2343,Z3713⟩,⟨Z456,(R u28 Z1408 28),Z2663,Z3907⟩,⟨Z665,Z1814,(R u121 Z2943 121),Z3993⟩,⟨Z894,(R u57 Z2074 57),Z3384,(R (R Z4074 u51 51) u96 96)⟩⟩,⟨⟨Z187,Z1199,(R u43 Z2383 43),Z3762⟩,⟨Z483,(R u94 Z1544 94),(R u101 Z2729 101),(R Z3933 u60 60)⟩,⟨(R u71 Z736 71),Z1860,(R u63 (R u57 Z3116 57) 63),Z4015⟩,⟨Z916,(R Z2166 u122 122),Z3509,Z4099⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1274 121),(R u57 Z2493 57),Z3832⟩,⟨Z531,(R (R Z1603 u96 96) u127 127),Z2796,Z3953⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),(R u94 Z3188 94),(R Z4035 u96 96)⟩,⟨Z999,(R u43 Z2232 43),Z3578,(R Z4126 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1018 u92 92),(R Z2249 u60 60),Z3585⟩,⟨Z334,Z1288,(R u121 Z2525 121),Z3861⟩,⟨(R u28 Z549 28),(R u37 (R u1 Z1666 1) 37),Z2806,Z3960⟩,⟨Z797,(R u37 Z1913 37),(R u63 Z3225 63),Z4040⟩⟩,⟨⟨(R u65 Z65 65),Z1076,Z2299,Z3654⟩,⟨(R u65 Z415 65),(R Z1391 u92 92),(R Z2593 u122 122),Z3886⟩,⟨Z609,Z1752,(R u57 Z2927 57),Z3981⟩,⟨Z873,(R u56 Z2028 56),Z3331,(R Z4060 u51 51)⟩⟩,⟨⟨Z161,(R u71 Z1172 71),Z2356,Z3722⟩,⟨Z467,(R Z1470 u30 30),Z2682,Z3915⟩,⟨(R u94 Z684 94),Z1822,(R u121 Z3040 121),Z4000⟩,⟨Z902,Z2126,Z3425,Z4084⟩⟩,⟨⟨Z261,Z1220,(R (R Z2434 u107 107) u127 127),Z3778⟩,⟨Z491,Z1553,(R u56 Z2754 56),Z3941⟩,⟨Z761,Z1870,(R u121 Z3138 121),Z4021⟩,⟨Z947,(R (R u43 Z2191 43) u59 59),Z3528,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2263,Z3609⟩,⟨(R u7 Z343 7),(R (R Z1313 u30 30) u58 58),(R Z2562 u58 58),Z3874⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),(R u56 Z2862 56),Z3964⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4045 u51 51)⟩⟩,⟨⟨(R u65 Z71 65),(R u94 Z1117 94),Z2333,Z3665⟩,⟨Z440,(R u28 Z1396 28),Z2643,Z3899⟩,⟨Z628,Z1758,(R u121 Z2936 121),Z3985⟩,⟨Z880,Z2048,Z3352,(R Z4066 u96 96)⟩⟩,⟨⟨Z179,Z1184,Z2367,Z3739⟩,⟨Z476,(R u94 Z1531 94),Z2689,Z3922⟩,⟨Z705,Z1841,(R (R Z3101 u92 92) u122 122),Z4005⟩,⟨Z907,(R Z2142 u58 58),Z3446,Z4090⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1248 57),(R Z2460 u64 64),Z3823⟩,⟨(R u43 Z506 43),(R u63 Z1563 63),(R u56 Z2765 56),(R Z3945 u96 96)⟩,⟨Z771,(R u101 Z1891 101),Z3158,Z4025⟩,⟨Z954,(R (R u43 Z2196 43) u59 59),Z3564,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4153 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z2267,Z3617⟩,⟨(R u71 Z367 71),(R u94 Z1331 94),(R Z2567 u58 58),Z3878⟩,⟨(R Z595 u92 92),Z1723,(R (R u56 Z2880 56) u64 64),Z3970⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4051⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1141 7),Z2340,Z3708⟩,⟨Z450,(R u28 Z1402 28),Z2647,Z3904⟩,⟨Z654,Z1765,(R u121 Z2940 121),Z3989⟩,⟨Z885,Z2064,Z3375,(R Z4070 u96 96)⟩⟩,⟨⟨Z184,(R u56 Z1195 56),Z2374,Z3759⟩,⟨Z480,(R u94 Z1535 94),(R u37 Z2710 37),Z3928⟩,⟨(R u7 Z719 7),Z1848,(R u63 (R u57 Z3106 57) 63),Z4011⟩,⟨Z912,Z2158,Z3477,(R Z4094 u51 51)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1268 121),Z2483,Z3829⟩,⟨Z520,Z1574,Z2772,Z3949⟩,⟨Z776,(R u101 Z1898 101),(R (R Z3183 u30 30) u58 58),(R Z4031 u60 60)⟩,⟨Z969,(R u43 Z2227 43),Z3572,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4160 u51 51),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1051,(R Z2271 u107 107),Z3645⟩,⟨Z386,(R Z1367 u59 59),(R Z2588 u122 122),Z3882⟩,⟨Z599,Z1729,(R u57 Z2923 57),(R Z3975 u51 51)⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z2000 71) 101),Z3321,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),Z2345,Z3715⟩,⟨Z457,(R u28 Z1411 28),(R u56 Z2666 56),Z3908⟩,⟨Z667,(R Z1817 u107 107),(R u121 Z2944 121),(R Z3994 u51 51)⟩,⟨Z895,(R u57 (R u43 Z2076 43) 57),Z3385,(R (R Z4076 u60 60) u96 96)⟩⟩,⟨⟨Z188,(R u56 Z1200 56),(R u63 (R u43 Z2388 43) 63),Z3763⟩,⟨Z484,(R u94 Z1545 94),(R u101 Z2740 101),(R Z3934 u60 60)⟩,⟨(R u71 Z739 71),Z1865,(R u63 (R u57 Z3117 57) 63),Z4017⟩,⟨Z917,(R Z2167 u122 122),Z3515,Z4100⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1276 121),(R u57 Z2497 57),Z3833⟩,⟨(R Z541 u107 107),(R u28 Z1611 28),Z2798,Z3954⟩,⟨Z780,Z1905,Z3198,Z4036⟩,⟨Z1000,Z2234,Z3579,(R Z4127 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4135 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1020 u92 92),Z2260,Z3589⟩,⟨(R u7 Z336 7),(R u28 Z1290 28),(R u121 Z2529 121),Z3866⟩,⟨(R u28 Z558 28),(R u37 (R u1 Z1672 1) 37),(R u63 (R u56 Z2808 56) 63),Z3961⟩,⟨Z802,(R u101 Z1932 101),(R u63 Z3231 63),Z4041⟩⟩,⟨⟨(R u65 Z66 65),(R Z1098 u30 30),Z2329,Z3658⟩,⟨(R u65 Z427 65),(R Z1392 u92 92),Z2624,Z3895⟩,⟨(R Z621 u5 5),Z1753,(R u57 Z2928 57),Z3982⟩,⟨Z875,(R u56 Z2030 56),Z3333,(R Z4062 u60 60)⟩⟩,⟨⟨Z162,(R u71 Z1174 71),Z2361,Z3724⟩,⟨Z469,(R Z1472 u30 30),Z2683,Z3916⟩,⟨(R u94 Z694 94),Z1823,Z3095,Z4001⟩,⟨Z904,(R Z2138 u58 58),Z3427,Z4085⟩⟩,⟨⟨Z264,(R (R Z1232 u96 96) u120 120),Z2435,Z3780⟩,⟨Z493,(R u63 Z1557 63),Z2760,Z3942⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),(R u121 Z3149 121),Z4022⟩,⟨Z948,(R u43 Z2192 43),Z3531,(R Z4109 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,Z2264,Z3613⟩,⟨(R u71 Z361 71),(R u94 Z1319 94),(R Z2563 u58 58),Z3875⟩,⟨Z581,(R u101 (R u65 Z1703 65) 101),(R u56 Z2863 56),(R Z3965 u96 96)⟩,⟨(R u1 Z828 1),(R u37 (R u7 Z1962 7) 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨Z87,(R u94 Z1120 94),Z2335,Z3670⟩,⟨Z444,(R u28 Z1397 28),Z2644,Z3900⟩,⟨Z637,Z1760,(R u121 Z2937 121),Z3986⟩,⟨Z882,Z2052,Z3353,(R Z4067 u96 96)⟩⟩,⟨⟨Z181,(R u56 Z1191 56),Z2368,Z3743⟩,⟨Z477,(R u94 Z1532 94),Z2693,Z3925⟩,⟨(R u7 Z713 7),Z1844,(R (R Z3102 u92 92) u122 122),Z4007⟩,⟨Z908,(R Z2143 u58 58),Z3449,Z4091⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1253 57),(R Z2461 u64 64),Z3826⟩,⟨(R u43 Z509 43),(R u63 Z1566 63),(R u56 Z2766 56),Z3946⟩,⟨Z772,(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64),Z4027⟩,⟨Z958,Z2223,Z3566,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4155 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),Z2268,Z3619⟩,⟨(R u71 Z368 71),(R (R Z1338 u92 92) u122 122),Z2580,Z3879⟩,⟨(R Z596 u92 92),Z1724,(R (R u56 Z2881 56) u64 64),Z3971⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),Z3317,Z4052⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1145 7),Z2341,Z3710⟩,⟨Z453,(R u28 Z1405 28),(R u56 Z2659 56),Z3905⟩,⟨Z659,(R Z1788 u51 51),(R u121 Z2941 121),Z3990⟩,⟨Z891,(R u57 (R u43 Z2067 43) 57),Z3378,(R Z4072 u96 96)⟩⟩,⟨⟨Z185,Z1196,Z2379,Z3760⟩,⟨Z481,(R u94 Z1536 94),(R u37 Z2716 37),(R Z3929 u51 51)⟩,⟨(R u7 Z720 7),Z1853,(R u57 Z3110 57),(R Z4012 u51 51)⟩,⟨Z913,Z2161,Z3495,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1270 121),Z2486,Z3830⟩,⟨Z522,Z1590,Z2784,Z3950⟩,⟨Z777,(R u101 Z1899 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4032⟩,⟨Z970,(R u43 Z2228 43),Z3574,(R Z4122 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4165 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1054,(R Z2274 u107 107),Z3647⟩,⟨Z387,(R Z1388 u92 92),(R Z2589 u122 122),Z3883⟩,⟨Z602,Z1732,(R u57 Z2924 57),(R Z3977 u60 60)⟩,⟨Z859,Z2011,Z3322,Z4056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),Z2346,Z3716⟩,⟨Z458,(R (R u28 Z1418 28) u60 60),Z2675,(R Z3909 u96 96)⟩,⟨Z670,Z1818,(R (R u121 Z2945 121) u122 122),(R Z3996 u60 60)⟩,⟨Z897,(R u121 Z2096 121),Z3386,(R Z4077 u96 96)⟩⟩,⟨⟨Z189,(R u56 Z1201 56),(R u63 Z2392 63),Z3764⟩,⟨Z485,(R u94 Z1546 94),(R u101 Z2746 101),Z3936⟩,⟨(R u71 Z742 71),Z1866,(R u63 (R u57 Z3118 57) 63),Z4018⟩,⟨(R Z940 u51 51),(R Z2168 u122 122),Z3519,Z4104⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1277 121),(R u121 Z2516 121),Z3835⟩,⟨(R Z545 u107 107),(R u28 Z1612 28),(R Z2801 u120 120),(R Z3955 u51 51)⟩,⟨Z785,(R u37 Z1907 37),(R u94 Z3199 94),Z4037⟩,⟨Z1006,Z2236,Z3581,Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
