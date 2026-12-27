import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2245446 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (lf 10994736874783114616866) (lf 1728595) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 10469629980) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550840499) (lf 1008925627905638600) (lf 1024123)) (node (node (lf 5972959253) (lf 1597622) (lf 5972959253) (lf 5972959253)) (lf 4362592287) (lf 105784551419033653416149022) (lf 3195149)) (node (node (lf 4362346525) (lf 123159530176596) (lf 4362346525) (lf 4362346525)) (lf 8560262142083443769480) (lf 57731273269289) (lf 3375433))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (lf 1062952877965025450) (lf 12544200349672429731860) (lf 141303419363565)) (node (node (lf 14027071633) (lf 13087604776) (lf 14027071633) (lf 14027071633)) (lf 105015642742935) (lf 14698569883) (lf 208915598884972)) (node (node (lf 102814874558611) (lf 16644522042) (lf 102814874558611) (lf 102814874558611)) (lf 9445602264933595480224) (lf 141302345490649) (lf 3522841)) (node (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 6241787981) (lf 1080992019110232232) (lf 3375445))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 52232641372183) (lf 679987)) (node (node (lf 5704425491) (lf 11543273516) (lf 5704425491) (lf 5704425491)) (lf 11585104751532957909018) (lf 51132995575837) (lf 7449862207)) (node (node (lf 121506572230797) (lf 15033983072) (lf 121506572230797) (lf 121506572230797)) (lf 97926681079912863791333380) (lf 7181475939) (lf 3457321)) (node (lf 6778429481) (lf 8707854109071898083468) (lf 1941613) (lf 3211615))) (node (node (node (lf 1155085) (lf 819207) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 6510288983) (lf 7986798679)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 139100906021037) (lf 139103322218701) (lf 3195139)) (node (node (lf 10805829787) (lf 16644636744) (lf 10805829787) (lf 10805829787)) (lf 8486466157489704943750) (lf 108203214782563297027211302) (lf 3359035)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 139104396091627) (lf 3539301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 6107619411) (lf 1080995317645164718)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 12282388643) (lf 1794139) (lf 1007723)) (node (node (lf 1261056275651919880) (lf 14228570196) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 106115691405471) (lf 1008928926708908190) (lf 3260687)) (node (node (lf 4362346513) (lf 16644735060) (lf 4362346513) (lf 4362346513)) (lf 876635) (lf 62129453998121) (lf 3490121))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (lf 1062952877965025420) (lf 119311307530437) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 16711606453) (lf 68725987057755) (lf 141304224768189)) (node (node (lf 120409073868947) (lf 116561118134336) (lf 120409073868947) (lf 120409073868947)) (lf 811075) (lf 141302345474257) (lf 3326235)) (node (node (lf 15235080355) (lf 16912449636) (lf 15235080355) (lf 15235080355)) (lf 5167947789) (lf 7449976939) (lf 3490133))) (node (node (node (lf 2751537157) (lf 1490951) (lf 2751537157) (lf 2751537157)) (lf 16040452263) (lf 103367511432038939215052822) (lf 2023635)) (node (node (lf 3557007381) (lf 13892943916) (lf 3557007381) (lf 3557007381)) (lf 138001260044443) (lf 105181121531399715726983196) (lf 1720442135247568958)) (node (node (lf 8117414157133615939724) (lf 16107044931) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747289221) (lf 15504007331) (lf 3309867)) (node (lf 6778429445) (lf 909391) (lf 59930565189677) (lf 3342687))) (node (node (node (lf 9887797121270329483268) (lf 16107233392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 5973385289) (lf 16577781975)) (node (node (lf 1237015) (lf 13893009460) (lf 1237015) (lf 1237015)) (lf 103915996946589) (lf 121510330736797) (lf 3285391)) (node (node (lf 10671579287) (lf 14362001487) (lf 10671579287) (lf 10671579287)) (lf 44535120453641) (lf 9076870068535266394310) (lf 3375425)) (node (lf 2751782921) (lf 101553901283135817486237712) (lf 139104396091565) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 14295916691) (lf 62129856913457)) (node (node (lf 5436088337) (lf 16644276252) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 104576584825608357357961242) (lf 16980599019)) (node (node (lf 32437673631771) (lf 15436529766) (lf 32437673631771) (lf 32437673631771)) (lf 864796144030826654) (lf 53332690051161) (lf 3211543)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 1925325) (lf 136904835915977) (lf 3244363))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 990910679573217476) (lf 974947)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711688373) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 51129237069845) (lf 126456722931776) (lf 51129237069845) (lf 51129237069845)) (lf 1859779) (lf 9445746397716005191888) (lf 3522845)) (node (node (lf 3557105699) (lf 16644964464) (lf 3557105699) (lf 3557105699)) (lf 14832771277) (lf 109412288176133265261609002) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 1597575) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 9076770979996205891734) (lf 2056371)) (node (node (lf 5704687637) (lf 11543543852) (lf 5704687637) (lf 5704687637)) (lf 9224227824150619963546) (lf 139103322218715) (lf 141304224751841)) (node (node (lf 4228128799) (lf 16912449603) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 6778806341) (lf 3195187)) (node (lf 56628003282983) (lf 1958095) (lf 62129722662957) (lf 3473761))) (node (node (node (lf 918820095555379332) (lf 16912539772) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466419) (lf 136903762043093) (lf 141303956299993)) (node (node (lf 10256777031044682629126) (lf 12080414772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 3449251)) (node (node (lf 14966579351) (lf 15435874383) (lf 14966579351) (lf 14966579351)) (lf 99135754527527676485877768) (lf 9076870068535266164902) (lf 3506497)) (node (lf 11879653543) (lf 132506252353741) (lf 1957999) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 130304007577771) (lf 8043744303020015894674) (lf 13577312605488510992432)) (node (node (lf 10805715081) (lf 12215189544) (lf 10805715081) (lf 10805715081)) (lf 12282388647) (lf 14832853147) (lf 16846119099)) (node (node (lf 10404224882845128286226) (lf 13087752250) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 175926223028256) (lf 12986944728738600452128) (lf 3408153)) (node (node (lf 1008911880453079184) (lf 15033204832) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1925339) (lf 136905372803241) (lf 3440973))) (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (lf 91277957943850287122169894) (lf 990910679573102740) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136352328237224) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 10478164982626875768844) (lf 14228676692) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 55531042054213) (lf 9445746397715736690848) (lf 3326247)) (node (lf 3557138473) (lf 13758931085) (lf 16040943843) (lf 3359067))) (node (node (node (lf 110510650499205) (lf 14362001415) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 53332287348821) (lf 1126035161941164210)) (node (node (lf 117110136283283) (lf 138550008840236) (lf 117110136283283) (lf 117110136283283)) (lf 103916399665325) (lf 139103053766813) (lf 1157563658807279808)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (lf 98531217821735768159698950) (lf 108203214782563847118798918) (lf 3424565)) (node (lf 127005875314855) (lf 44535388905489) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 1433745) (lf 12215091228) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 123709622493385) (lf 17249018073)) (node (node (lf 963857191810515078) (lf 138550545711156) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738356244527) (lf 6510338135) (lf 3383707)) (node (node (lf 35736342749213) (lf 2031823) (lf 35736342749213) (lf 35736342749213)) (lf 8560262142083443769540) (lf 57731273498697) (lf 3227973)) (node (lf 1400875) (lf 132506252353681) (lf 7449960551) (lf 3211631))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (lf 10994736881380184383522) (lf 5839167571) (lf 132507192058031)) (node (node (lf 1187857) (lf 13892812828) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 1117015867454570708) (lf 8389615723)) (node (node (lf 5972959241) (lf 13423263816) (lf 5972959241) (lf 5972959241)) (lf 4228341807) (lf 123710025195735) (lf 3162383)) (node (node (lf 6509830173) (lf 14227898452) (lf 6509830173) (lf 6509830173)) (lf 8560262142083443753096) (lf 62129454227529) (lf 3408201))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907596) (lf 12544182333624451366932) (lf 141303419347121)) (node (node (lf 14027202705) (lf 109962437656616) (lf 14027202705) (lf 14027202705)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 208915598884956)) (node (node (lf 120407060603027) (lf 13087801408) (lf 120407060603027) (lf 120407060603027)) (lf 565315) (lf 141302345490641) (lf 3195163)) (node (node (lf 2886000675) (lf 15435874404) (lf 2886000675) (lf 2886000675)) (lf 7315529805) (lf 1117020816129196200) (lf 3391829))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 103367511432038939215151174) (lf 13651140118577370775602)) (node (node (lf 29139004465171) (lf 13087637548) (lf 29139004465171) (lf 29139004465171)) (lf 11585104751532957843482) (lf 68725718556701) (lf 1720442135784570974)) (node (node (lf 103914654638229) (lf 819267) (lf 103914654638229) (lf 103914654638229)) (lf 117111747322053) (lf 6778806307) (lf 3522857)) (node (lf 6778331141) (lf 663631) (lf 62129722712165) (lf 3244383))) (node (node (node (lf 24740957921293) (lf 1106020) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783085) (lf 5973401673) (lf 16712130791)) (node (node (lf 810733704834072708) (lf 13087703092) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100906021021) (lf 123709890863261) (lf 3227907)) (node (node (lf 10805829783) (lf 138551887888456) (lf 10805829783) (lf 10805829783)) (lf 1646665) (lf 128108608643271) (lf 3391803)) (node (lf 8486322024707362447494) (lf 62127843385361) (lf 132507057873069) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 5839151123) (lf 1076488969238724782)) (node (node (lf 3288473609) (lf 10469802012) (lf 3288473609) (lf 3288473609)) (lf 12282388627) (lf 6376104027) (lf 1007707)) (node (node (lf 1261056276323024904) (lf 14362787926) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 105015911309487) (lf 1008928926440472734) (lf 3293455)) (node (node (lf 6509830161) (lf 138552693194836) (lf 6509830161) (lf 6509830161)) (lf 12175328519692063703106) (lf 136905372803303) (lf 3539273))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 121510330785989) (lf 9445818464106941382832)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 12953510057) (lf 53332555816989) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 117660629778496) (lf 981871590655615122) (lf 981871590655615122)) (lf 1614019) (lf 141302345441489) (lf 3391773)) (node (node (lf 15235113123) (lf 131956831289446) (lf 15235113123) (lf 15235113123)) (lf 7315628109) (lf 7315742763) (lf 3539285))) (node (node (node (lf 4899020805) (lf 1491079) (lf 4899020805) (lf 4899020805)) (lf 16040583343) (lf 9076798002144061571270) (lf 2023603)) (node (node (lf 5704491029) (lf 116559775957036) (lf 5704491029) (lf 5704491029)) (lf 7010609527555859234970) (lf 105181121531399715726917660) (lf 1720439936224313406)) (node (node (lf 8117414155484147122316) (lf 16107724912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 918844288368394372) (lf 15772442787) (lf 3326251)) (node (lf 10773348923201055637508) (lf 1712335) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 2031623) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 6510288969) (lf 16577781943)) (node (node (lf 2080563219) (lf 116560312827956) (lf 2080563219) (lf 2080563219)) (lf 139100905971885) (lf 139103053717661) (lf 3293443)) (node (node (lf 12819095707) (lf 15033172047) (lf 12819095707) (lf 12819095707)) (lf 44535120437257) (lf 9076870068535266394278) (lf 3408193)) (node (lf 26940786663433) (lf 101553901350691461298487312) (lf 132507057627309) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14698602707) (lf 62129856716849)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 169328347856916) (lf 14967087323) (lf 16980599003)) (node (node (lf 32437539397651) (lf 16107618416) (lf 32437539397651) (lf 32437539397651)) (lf 1581121) (lf 53332690051153) (lf 3227927)) (node (node (lf 123705863938193) (lf 131955757547606) (lf 123705863938193) (lf 123705863938193)) (lf 1794255) (lf 136904835915945) (lf 3260747))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 990910679573217428) (lf 974931)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 16711590057) (lf 53332555767885) (lf 1153060609606910140)) (node (node (lf 10477894764999764770828) (lf 131954281152576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1613893) (lf 8302034753247350751392) (lf 3178789)) (node (node (lf 6778331171) (lf 138554572243056) (lf 6778331171) (lf 6778331171)) (lf 15906513101) (lf 16040960235) (lf 3473751))) (node (node (node (lf 4899282953) (lf 1695879) (lf 4899282953) (lf 4899282953)) (lf 62126769446959) (lf 9076798002144061472918) (lf 1859795)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (lf 9224218816401005428890) (lf 123709890977949) (lf 141304224751809)) (node (node (lf 6375612447) (lf 16913031292) (lf 6375612447) (lf 6375612447)) (lf 56630687899719) (lf 7315693637) (lf 3227955)) (node (lf 10846892702916925472774) (lf 1712209) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 918828891648401540) (lf 92369446043676) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 123709622509769) (lf 17249018103)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (lf 9298023808194401697964) (lf 1826911) (lf 3482023)) (node (node (lf 14966841503) (lf 16107044943) (lf 14966841503) (lf 14966841503)) (lf 99135754527527676485861384) (lf 9076870067985174806694) (lf 3522881)) (node (lf 11879653513) (lf 132506252353737) (lf 7584211051) (lf 3539307)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 130303739125901) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 12819292327) (lf 14967070931) (lf 1135045110511911098)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1441187619047604256) (lf 12986944728738332016672) (lf 3424537)) (node (node (lf 1008911880453062800) (lf 126458870415456) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1053962173398220994) (lf 132506789159081) (lf 3178833))) (node (node (node (lf 319495) (lf 10470088732) (lf 319495) (lf 319495)) (lf 11879702695) (lf 1761367) (lf 1007667)) (node (node (lf 1220629) (lf 12215222316) (lf 1220629) (lf 1220629)) (lf 136352328220840) (lf 53332555702301) (lf 7986864223)) (node (node (lf 88521223397525) (lf 14362001475) (lf 88521223397525) (lf 88521223397525)) (lf 55530236715013) (lf 9445746396616225063072) (lf 3375401)) (node (lf 3020234757) (lf 15906611405) (lf 16040943787) (lf 3178845))) (node (node (node (lf 110512261111941) (lf 14362402902) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446953) (lf 48934106603593) (lf 2023543)) (node (node (lf 99516339626117) (lf 12215287860) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 123709890928845) (lf 1157561459784024256)) (node (node (lf 4228112407) (lf 13422592072) (lf 4228112407) (lf 4228112407)) (lf 127008023060679) (lf 108203214782563847118798886) (lf 3473717)) (node (lf 127005875298467) (lf 62128917192781) (lf 110016382146554406048989228) (lf 3424613))) (node (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 136904298930389) (lf 16712016089)) (node (node (lf 2214780949) (lf 12483739706) (lf 2214780949) (lf 2214780949)) (lf 35738356244511) (lf 6510338079) (lf 3178761)) (node (node (lf 4362346527) (lf 16912449615) (lf 4362346527) (lf 4362346527)) (lf 7969930299079227113608) (lf 57731273498665) (lf 3162439)) (node (lf 32438747504683) (lf 8855446076609906966728) (lf 7449960495) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 6107603027) (lf 131407411994799)) (node (node (lf 3288473613) (lf 116558702215196) (lf 3288473613) (lf 3288473613)) (lf 12148170899) (lf 1117012018962530504) (lf 8389615707)) (node (node (lf 1261025489326342152) (lf 1491023) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 4228341791) (lf 123710025195679) (lf 3211535)) (node (node (lf 35736342732817) (lf 126458065109076) (lf 35736342732817) (lf 35736342732817)) (lf 745549) (lf 62129454227497) (lf 3424585))) (node (node (node (lf 106501) (lf 3473789) (lf 106501) (lf 106501)) (lf 8707709976289488486540) (lf 12544200348022960848916) (lf 141303419314353)) (node (node (lf 7674638256168252833928) (lf 11274936360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953510069) (lf 1810525) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 109964048269376) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 141302345490593) (lf 3244315)) (node (node (lf 3422871587) (lf 16107044964) (lf 3422871587) (lf 3422871587)) (lf 5436448781) (lf 1117024664621220008) (lf 3424597))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 103367511432038939215151126) (lf 2056439)) (node (node (lf 46732801122323) (lf 109962706092076) (lf 46732801122323) (lf 46732801122323)) (lf 105015911211163) (lf 68725718491165) (lf 1720442135784570942)) (node (node (lf 6936696433977169445004) (lf 1597540) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 112713432342661) (lf 7181492323) (lf 3195179)) (node (lf 3557138437) (lf 647239) (lf 68727060930667) (lf 3277151))) (node (node (node (lf 42334217805837) (lf 15435874311) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849709) (lf 53332287332425) (lf 16712130775)) (node (node (lf 954848892909928580) (lf 109963242962996) (lf 954848892909928580) (lf 954848892909928580)) (lf 139101174472885) (lf 139103322218653) (lf 3252619)) (node (node (lf 12819112095) (lf 14227767375) (lf 12819112095) (lf 12819112095)) (lf 44535120453701) (lf 128108608413863) (lf 3440955)) (node (lf 1384489) (lf 62128917192721) (lf 139104127639725) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 14430150867) (lf 1974385)) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (lf 12550824099) (lf 6241869851) (lf 1007675)) (node (node (lf 1261056276323008520) (lf 15033876576) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 105015911309471) (lf 1004422578034032798) (lf 3326223)) (node (node (lf 6510092321) (lf 123159664394326) (lf 6510092321) (lf 6510092321)) (lf 1695949) (lf 132506789404873) (lf 3162443))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 3288719403) (lf 117112149942421) (lf 9445818463007429755056)) (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (lf 16711688375) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 981886983952621714) (lf 123158187999296) (lf 981886983952621714) (lf 981886983952621714)) (lf 1630403) (lf 141302345441441) (lf 3440925)) (node (node (lf 1017911383730471075) (lf 16644882534) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 100344827939109294114897932) (lf 7449960547) (lf 3359063))) (node (node (node (lf 2751602697) (lf 12483354682) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 8191327264458147414166) (lf 2056419)) (node (node (lf 3556941829) (lf 117659287601196) (lf 3556941829) (lf 3556941829)) (lf 9224227824150620029098) (lf 105181121517887267174711324) (lf 14093861976347205419070)) (node (node (lf 8117414157133615890572) (lf 2031683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 954873085387358340) (lf 1053968771877191842) (lf 3457327)) (node (lf 1368103) (lf 1695943) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 95118293049477) (lf 2031751) (lf 95118293049477) (lf 95118293049477)) (lf 132503030833297) (lf 123709622509781) (lf 16577650871)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (lf 139100905971869) (lf 139103053652125) (lf 3326211)) (node (node (lf 14966579355) (lf 819279) (lf 14966579355) (lf 14966579355)) (lf 99135754527527676485877828) (lf 8781695141208057757862) (lf 3440961)) (node (lf 3288670217) (lf 123709085556937) (lf 139104127393965) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 14430134419) (lf 62129722499121)) (node (node (lf 10805715085) (lf 94569274638376) (lf 10805715085) (lf 10805715085)) (lf 12685058197) (lf 14832853203) (lf 16980598971)) (node (node (lf 50031738724379) (lf 2031798) (lf 50031738724379) (lf 50031738724379)) (lf 1441187619047604256) (lf 12986944728738600517712) (lf 3277079)) (node (node (lf 864779649745649808) (lf 16644751446) (lf 864779649745649808) (lf 864779649745649808)) (lf 1925327) (lf 128108608430249) (lf 3293515))) (node (node (node (lf 882786900221427845) (lf 3506559) (lf 882786900221427845) (lf 882786900221427845)) (lf 7449468967) (lf 972894631594852500) (lf 974899)) (node (node (lf 10403094675) (lf 16644374568) (lf 10403094675) (lf 10403094675)) (lf 16711688361) (lf 68725987057749) (lf 1153060609606779068)) (node (node (lf 85837127537679366701088780) (lf 16644571200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 46734412161093) (lf 9445746397716005191840) (lf 3211559)) (node (node (lf 3557138467) (lf 16913465468) (lf 3557138467) (lf 3557138467)) (lf 14832738501) (lf 15906726115) (lf 3490135))) (node (node (node (lf 79791760605864921497911300) (lf 14227767303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416605737) (lf 9076798001593970114710) (lf 1859763)) (node (node (lf 99516339626131) (lf 131952938975276) (lf 99516339626131) (lf 99516339626131)) (lf 9224227823600260169882) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 2080595991) (lf 116561655005256) (lf 2080595991) (lf 2080595991)) (lf 98530627489893313900199942) (lf 13134568226422340206660) (lf 3375413)) (node (lf 10847144907794593103878) (lf 53331750395977) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 94568469331996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 136904298930391) (lf 16712130777)) (node (node (lf 118209782210711) (lf 131953475846196) (lf 118209782210711) (lf 118209782210711)) (lf 9298023808194401697948) (lf 53332690034775) (lf 3514795)) (node (node (lf 1318945) (lf 16107823216) (lf 1318945) (lf 1318945)) (lf 119310502125765) (lf 1908841) (lf 3547567)) (node (lf 15637815465) (lf 123709085524113) (lf 7584211047) (lf 3195245)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915728511117) (lf 51132995510293) (lf 13577312605488242360368)) (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (lf 12819292311) (lf 16846151899) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 12483067962) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1441187619047604256) (lf 12986944727638820388896) (lf 3473689)) (node (node (lf 319523) (lf 131956428636256) (lf 319523) (lf 319523)) (lf 1679437) (lf 136904835670185) (lf 3211601))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 12819243183) (lf 52232641470487) (lf 811091)) (node (node (lf 1946329107) (lf 102266124582956) (lf 1946329107) (lf 1946329107)) (lf 1531963) (lf 68725987057693) (lf 7986864191)) (node (node (lf 86322065875085) (lf 14362894422) (lf 86322065875085) (lf 86322065875085)) (lf 55531042086981) (lf 1859683) (lf 3408169)) (node (lf 6778363945) (lf 14832738445) (lf 15772442795) (lf 3195229))) (node (node (node (lf 110512261177481) (lf 15033171975) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 5973401685) (lf 974951)) (node (node (lf 117108525670533) (lf 102266661453876) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021045) (lf 139103322218709) (lf 3162371)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 7896134315035445444742) (lf 108203214755541699262988326) (lf 3506485)) (node (lf 127005875364007) (lf 62127843418129) (lf 110016824881924623630434348) (lf 3457381))) (node (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 11289668610479358230546) (lf 136903762026697) (lf 1153058410315186392)) (node (node (lf 1543675913) (lf 12886392896) (lf 1543675913) (lf 1543675913)) (lf 4362592315) (lf 6376087639) (lf 3227913)) (node (node (lf 53330676293663) (lf 16913129596) (lf 53330676293663) (lf 53330676293663)) (lf 8560226109437932765320) (lf 62129454243913) (lf 3227975)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 7449927727) (lf 3309935))))) (node (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 5704933395) (lf 1080995317913600174)) (node (node (lf 5435957261) (lf 117658213859356) (lf 5435957261) (lf 5435957261)) (lf 12550856883) (lf 1117015867454570696) (lf 8389615675)) (node (node (lf 1261056276323024916) (lf 1695926) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 106115691405487) (lf 123710025162911) (lf 3244303)) (node (node (lf 53330676293661) (lf 131955623329876) (lf 53330676293661) (lf 53330676293661)) (lf 876621) (lf 57731139051561) (lf 3457353))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (lf 1062952877763674252) (lf 12544200349672429617172) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 13892911144) (lf 1204243) (lf 1204243)) (lf 12282405033) (lf 53332555817045) (lf 141304224768237)) (node (node (lf 120409073901723) (lf 13893107776) (lf 120409073901723) (lf 120409073901723)) (lf 680003) (lf 123709890961617) (lf 3277083)) (node (node (lf 11476983971) (lf 2031716) (lf 11476983971) (lf 11476983971)) (lf 6241755205) (lf 1925227) (lf 3473749))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 103367511405016791359471638) (lf 2023651)) (node (node (lf 1946329093) (lf 11543371820) (lf 1946329093) (lf 1946329093)) (lf 138001528610971) (lf 105180088500219139439820828) (lf 1720442135784439870)) (node (node (lf 8117414157133615939732) (lf 15435874371) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 117111478853765) (lf 15772475619) (lf 3244331)) (node (lf 6778429485) (lf 778319) (lf 68726792478821) (lf 3318163))) (node (node (node (lf 9887652997286160605188) (lf 16107044871) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 97318390276241) (lf 6510288981) (lf 16712130743)) (node (node (lf 954862087049461892) (lf 12080242740) (lf 954862087049461892) (lf 954862087049461892)) (lf 139101174472877) (lf 139103053717709) (lf 3260675)) (node (node (lf 14966595743) (lf 14228774996) (lf 14966595743) (lf 14966595743)) (lf 40136939708425) (lf 127008828350631) (lf 3350935)) (node (lf 3288670247) (lf 101553310987325458780586000) (lf 139104396091597) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 14698586323) (lf 62129856946225)) (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (lf 12550824083) (lf 6376087579) (lf 8255135803)) (node (node (lf 1269787) (lf 1491044) (lf 1269787) (lf 1269787)) (lf 864796144299262110) (lf 1843297) (lf 3358995)) (node (node (lf 53330676293649) (lf 14362116182) (lf 53330676293649) (lf 53330676293649)) (lf 1794253) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 121510599237781) (lf 1007735)) (node (node (lf 3422773267) (lf 11275108392) (lf 3422773267) (lf 3422773267)) (lf 16711606441) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 1286173) (lf 12885721152) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 141302345375905) (lf 3490077)) (node (node (lf 3020234787) (lf 138553901154406) (lf 3020234787) (lf 3020234787)) (lf 14027432133) (lf 7449960491) (lf 3408215))) (node (node (node (lf 4899086345) (lf 12886007872) (lf 4899086345) (lf 4899086345)) (lf 35737416622121) (lf 9076798002144061571222) (lf 2056403)) (node (node (lf 5704425477) (lf 123156845821996) (lf 5704425477) (lf 5704425477)) (lf 9224227824150620029082) (lf 123709890978005) (lf 141304224751857)) (node (node (lf 2214846487) (lf 2031811) (lf 2214846487) (lf 2214846487)) (lf 954875284410613892) (lf 7315693667) (lf 3178801)) (node (lf 56627600613411) (lf 1827023) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 16912449543) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497287824) (lf 119311441764553) (lf 141303956300009)) (node (node (lf 5838725143) (lf 123157382692916) (lf 5838725143) (lf 5838725143)) (lf 139100905906333) (lf 9298167940976811344076) (lf 3350935)) (node (node (lf 12819095703) (lf 1695844) (lf 12819095703) (lf 12819095703)) (lf 99135754527523827993837576) (lf 9076843046387410583718) (lf 3473729)) (node (lf 10920940892388331929608) (lf 132505178579145) (lf 1080994218401956012) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 103915728511147) (lf 14698569875) (lf 13577312605488510992464)) (node (node (lf 11879456909) (lf 98967321215016) (lf 11879456909) (lf 11879456909)) (lf 103366241173652) (lf 16846135515) (lf 16846250171)) (node (node (lf 50031738707987) (lf 16912924796) (lf 50031738707987) (lf 50031738707987)) (lf 175926223028272) (lf 12986944728738600517664) (lf 3375385)) (node (node (lf 1008911880453079196) (lf 138552827412566) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1794243) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 7449600047) (lf 990909030104334484) (lf 1007715)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 105565331554472) (lf 53332555767837) (lf 1139548160517701820)) (node (node (lf 10478164982626875818004) (lf 14227767363) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 55530505183301) (lf 9445746397716005126304) (lf 3227943)) (node (lf 6778429475) (lf 15906480325) (lf 15906726059) (lf 3539287))) (node (node (node (lf 92918464454789) (lf 14228185172) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446957) (lf 1777753) (lf 1728691)) (node (node (lf 117108525670547) (lf 16644407340) (lf 117108525670547) (lf 117108525670547)) (lf 106115557187757) (lf 121510733455517) (lf 141303956250849)) (node (node (lf 4228112411) (lf 117661166649416) (lf 4228112411) (lf 4228112411)) (lf 98531217785703672605851654) (lf 1892455) (lf 3391797)) (node (lf 127004935774371) (lf 62127843418185) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 136903762043081) (lf 17249018089)) (node (node (lf 819742003734659206) (lf 16644472884) (lf 819742003734659206) (lf 819742003734659206)) (lf 1564735) (lf 6510338139) (lf 3547567)) (node (node (lf 2214846493) (lf 2031695) (lf 2214846493) (lf 2214846493)) (lf 128107668906183) (lf 62129454243941) (lf 3178821)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 7584210991) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 846773498580123788) (lf 12544200349672429731908) (lf 13577312604388730732592)) (node (node (lf 11879587985) (lf 11274838056) (lf 11879587985) (lf 11879587985)) (lf 12282290327) (lf 14967070875) (lf 1711436586065690716)) (node (node (lf 102815008792731) (lf 131953878499386) (lf 102815008792731) (lf 102815008792731)) (lf 175926222913568) (lf 141302345490653) (lf 3490073)) (node (node (lf 352291) (lf 16644833376) (lf 352291) (lf 352291)) (lf 5436448837) (lf 1117024664621465768) (lf 3342673))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 47834326425623) (lf 811059)) (node (node (lf 3556941843) (lf 105564659515436) (lf 3556941843) (lf 3556941843)) (lf 11585104751532957909034) (lf 68725718556749) (lf 7986733119)) (node (node (lf 121506572230805) (lf 15033172035) (lf 121506572230805) (lf 121506572230805)) (lf 55531042021381) (lf 6913040483) (lf 3424553)) (node (lf 3557105669) (lf 15906480269) (lf 9224444023324234498218) (lf 3277149))) (node (node (node (lf 756683911430455428) (lf 15033491552) (lf 756683911430455428) (lf 756683911430455428)) (lf 91882494582086001678942224) (lf 53332287348809) (lf 974935)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 103916399599773) (lf 123709890928797) (lf 3187075)) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (lf 8486430125394151096454) (lf 108203214782563847118569510) (lf 3522869)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 110016824868412175078228012) (lf 3506533))) (node (node (node (lf 1695903) (lf 109961632350236) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 136904298930377) (lf 2056315)) (node (node (lf 2214764553) (lf 1491011) (lf 2214764553) (lf 2214764553)) (lf 4362592303) (lf 6376054815) (lf 3178765)) (node (node (lf 2214830097) (lf 117661971955796) (lf 2214830097) (lf 2214830097)) (lf 8560262138234951729288) (lf 62129454243881) (lf 3342663)) (node (lf 10994520702001000833058) (lf 8855446076609906966672) (lf 110620845065368920025317422) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p2245446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2437187248e470e2c2ff878f10361fe2002c81b0e461d1408d800504012cde201899295cb2b9414943bd87760ef41124a7f94fe1a8a59ac01f0dc92cce14382df165d2cc61438b2f8d2e082c1664b2d83822692595c4ff09fa28aa1b2c51506ca110a594c5f10ae5114e0698758889b11343248452964f1a0435147098cd20d6c22942d18ff61c22165c2d10ca20b2a590c1c111a1125e24b8499059d2c6658c8b20869f0cac1a74b2586b6112a591c40308412c86315862d077616cc1cd4b1f876a0ec41bc4b1d86660de258dc1c7037222ba58cc32b065a0de258bc3d1079618aa58ac6a30c72107a589c403088d2a4631a8633160d1d66149875915221a8a588c0e909e6113a587c209043d2c3610481ac89eb102427a844296171a0436346dd90321b740044779902a1de237ec8150df91ec62a486588de3145c37887b096130264015805e8e77274439d4b0785262c164f484209607272418c4b0189d610dc21c840d090d2bfe25e86a28f2f1e5c1c54afd88ce034457a4afb85020b6414b4af982162bde559831e95eb04343abc75705252bce2e086b695e313542514aef87c20dc2576c657052d2bae3e7851c95d3100c22d833908462936526855495c30e042b8804715c12b9e31c84208f471e8c1b788210f052b2e19c8aca95cb19042104a7f94fe1082571c1cf0ab92b860e681ee95bf1a84505861e94a30d4c2ae4a4b84d6098c040474f8e9e01d23eec55514a21f7238fca4b0e3d1c862e686a08e37205c38d46f78dee1c82382c70500e92b761a98adb8a7e156256cc64f0a760ebc2184ad78b2219f23a0c06f044d1bce379874095ab01d43cd88190e051cfe40b873e9583032c56049cf939e1cfa569c3df031a0dcc18e8ad1939e1e12567c4a5084d1e463c8838a959b060418c430f80f20c3a507ca0f158927ae4f587a2959714fc2aa4ac988ce06340834ab7816e2ada562c46515892b1e19c8a3e958b0ce42134ac183062b02561c4691583014c0864abf85ce1b4c35c4abd81a2108a3c9c7bf0dd30e2c3748792957701bc1144ab98c9e0d0c2378430956f05a40964ab58faa1c7a559c9cf0e352ac6170820b044d2abe2c483df06e1066e331859103352ab64ea8316946318ec31a8a3095570b34165869902d204aa554c18d142a1a82553c4dd08f610e23d6c82d0f592a9605a8aa3893204aa550c6010a8e15a254fc5030826112a54ec17506312a6e4ef8a92905720ac41687548f1b0d0c21846df8dbe1e341c54a998bea13e43644a9790361b8254ac25d07ca187a549c6810d412a4640b8822951f16cc303824b048a0b320cdc35b14b2194c2b74197832e01dc0cd4a8d8b5216b42aa449f82da127c2844a8b88061112544c36f011a0db2365c0d108d20a4c32084228d931b2c31786c8950f1a3415f4a858c6a18ec3634a8391ee2a060e089a694ff208c3d2c8170f4929f636a8a4494f718ec3514a798e5e020453bc11f061a0b3a397c2070e5d109620284ad084929d62fa861694e71e3c1c5472f86160b3237ac6f50e5d1be637c8761058129c610482d28e5b13ac206843286131cb40994307860e0c22533c4f90d8d05960b082cf05a605945334a6f84c20202536c2e30d691cb64df872c94d7165c33e4a2d940620723f1ca2d0fc529a6104822094cf090c0404a6594720c7a531c2eb052d1cae410872a94c3170425286b094bf09a42f4862c94bb14c429d81670329296e1db83b50d6129661ad866908a1295e34085d90d411a1e34386a294ab198c332836094a719141674a5190122092527c32b065a0dfa184c309010129363ee88090f4d292e3ea8826949308f40b280808e631bdc3984a4790061f6641087d8948b17a43594a4387020dfc1d7834e8de31bc43e74a41897a04e251fc403084528f63888a3b90361c8a507c51d141e1e8a51cc9bd0ed528de40d87448a0b141425149d993b21caa49cc939003928d61f9838092330fcc29d47db902e1f6a426c919109a0072519c8df11f21b4c47b4a31940e0c5a517ca030f9528b64168800945701d41c587051453206c3c74a278552240a512c9c9063d288e19984349443137c2194a1f876e1ae250ec47b142d286e34a8a1989d61ad250bc4dd086528564ea831e94271dc43e9c7d50fa5284628b881f903e283e41087cc941b10342284a0b93a6200a504ca031001281e4f786c493ef0c744f7c9ef10551dce3b989f70d8d1f9e40b87e6940b12dc0c38516940720b44154a018fce205c41849ff8d2a19624fec169016e03da4fdc5f50c3127e60c0831e93ef1bdc41b49f59062205c3d849f3881e19624f8c18d063927be41687688ebf1bdc3af49ed881a112a3abc75713d7208438c480f8c861a8c407882d103927a63d4875c93cf130c35149e5901e190a37dc07500aa1c0c40c86fa93c7037c14b49e180d608a2386c77f0ddf01d4377870c93bf26fc41147a98dea1ea24eec2730525275e0c689d693b7275418c49d990421daa4ebc3190d4627563b589d39042207a4e8c82d0fc5273e40b876c939b002403a86e110361c12372c0090dc71b9437149cb90121f724e4c6f70ee5271e41087a2938b02ec14b49c380120e2c37188150f21270626e86b0937f1bc43ac49bd90421d5a3a7c70310321d3a4ddc193032202024dcc3db09761472255c4ab09ea145a4dbc257062d) (q (ReplayFast.packedGroup 6 0x1dac3b6876f138e1cfc3a98ae10b82154c5bd86b705de21dc06584b7084d2dee326864f0ade0a7c2284b7985fa2dde368831d031a2dc25bac2a911c92dc615488ee883b096c36888db121a063434682fd063a1da43b6876f0ee2280c38d873f0f0a1d4c3e98b5f083a24444818b7116e7299c4854b718b221b3c23b835b121e16140de88bb05d62b842e086b70c9a1a445b7c5690ade09243034ae18c32187c2f883d315c127d636189f508852db625384b30f2d2dae4de876b16d30bf418b4b678d1a0bf45b2c31713de2d7a5b1c3e107aa2d425b0c5f30f31299e32f8a6696bf19742fa86c496bb1bac3be835696b71e144024b598f0a20c25abc5910ad52d564bc86b90bc2179c49c86930d692d4e2f486b89273004449c494f92f229e44a74b5189ee13ec5154b4f809a062c086450992f20a5c55d801b165d048e2f685e512f214240a6814700da24e409187f08ecf00443b34b4d80321ee25a5c40708412d2647486b90d6a17842f38693168f006c00c80110fa9249e00d80190fa91fa635a86930d7217b42f2892714f2006c3f44b45896614725a1c31305712cbe06d80d50fe1251623a867c9237246c4a24b1986260a4415b4b1781a20a4a578c59115b311dc33e4ad380a6096c2c48ad2928b29e44a24ac187b628aa557c0090e92080253cc6b50d721a4434985ed002129ce3c287d3083929563318ad694a7063420e47678032006c3b349e18ca6112a20ec46700a616241ef8ac306e6107428e495384aa0c5a4a7c6b50d721a4434985ed1271252e1ad837a928b1ad435c86910d2617b400d801910991ef600d80190f792506029846b155d201e00d8806927b0ac447e4939803600643f84923878a1c341ac4901837a243a471c5911119230e559810c9143198c367887d8b1619f2438c8a5113e2732434c2df00d6087a42fc64f0865216e12985c51455215e16f89e090a71bbc3e4485184121d1400d484f851e2cbc00c48438d32128a41dc44d089e19a41af4397851e0a341cb481786860fb426d83c08a0b09d413b86e4877b0b5c1de8225077210da16bc3bb076e10da135c11f061a0b2a02bc0570149049e2078699024e133c282426385ae098c1358816905b15043fc48218c96294a40dc5430ff1206645785cd1165205e1838081023e0b2a40ac28d05a5204e32784349023195c21b457190e60704445456d8ada191c2b8480982520e5a403c019100d1cce195843680e300c403841cb8dba1b9439987910bae072a3f4c0190fd101fe16f8a7880f701ec03f401d90d200723fac85f0fe91fce43887f28fe321b43f847ef90961fba3f4c84f0fd11f5642387d4900f215c49c47c790b61f1a3dec83b0f791ee643187b88f6b20fc3da476790861d9a3fdc69314a90e6e429839a865b011419645b3849616ca02fc3cd00bd0d861e6836086bb0f341ae435f879a0d7a1acc3c506b10d5e1e2835686ab0f141aa4359864a0d621abc32506ad0d561928354873721441cd401b80360e6a008c0110735006600c839a803b252c00e47f5928200723f9c95300391fc64a7801c8fdf240400e47e9924600723eac8e300391f1e49e801c8f7b21f400e47b9928a00723dac8a100391d9e461801c872f0e5c00e432d865a0072197c32f00390cae195801c86630cc400e46218ece18823a5c7670e951ce63b387388e531d9c394438b8f8e0e2a03ac7c700e900263e380088dcf1fec373427d902a09f239bc8150e6d1c4e40a87128efb20543be470390361c0a3ccc81b14e51b8640d86e08f2b206c3fa477b90361ef2380c81b0e011bb640c86ec8eeb20643bd47438eea1d0a321c8170c851e1640b87848e1f2084387470790421c1a3c4c7d50f691e1e3ea87888473202411c47539012201a3a8c8090fd11d3640487868b6320b42d84491905a1242058c82d0161190e40986428e1f204432145b18fde16c2385c7f30b611c1e3f885b089231ee424843ad8f320eb21c5c795071509f63a9827c8e071d4413e42398e9a08e2058c70f016101d638580748ddb1c0c03a46eb8e0e01d2004c6eb00111b9e37380088c431bb400445b38b661884303436588be0d92547cb17163129e61438a788e470f243914a4f88ca2b020b2c3d1151d01fe03f81649487293c52146fb806e1bea558c4db15b129562078af0833711dc0cd472f8bca2ac22ffc2870e5d14261418a6283ab00ec0ea41d38076074a1f4c3c307d10d0619183408a030f242ff43fd878e140202ac03700a90d6601e835886af00f41ab4355807a0d521f3c3c307cd0fae1e183ea81e300e4078405f865a295201fc03f00bd0f2e1e583fc87ff0f2c1ff43fb87960fea07cc04101f103de02080f683c7010c0f141e1808607820efc04303bd0f3e1e7850888330cbc20c434b86560d2a1a6c32b0699181e1e886068c130f44304454d86621532286c3cf0a19142e1e7850a86c30cb41b0435d865a0d72305c3d10c150d7e196835e961300fc5844aa5827e2a9224fc3cf093d27f602089fc968317d429f855a967f19a41ad8568967b16a436142d185a201d254bc009152e1c42229c4c308a52cee13b8275037e1b92514c501071628a43e046e18dc200223b1c763104220ba3b0c82d0ec1292604f8a489673099c04049e58d320b3a3fcc82d13c90996136826501011e3e10482cc8e8b1a5c16646e38236) (ReplayFast.packedGroup 6 0xbe437d467b81a20ab444e8baf13ba1d541398667113e20f44528bb111462e9c456867b0a6a13cc23480d113ba26f43b5875d0f521d54501876104e61a3417e8b9d062e1b1c36482c102f606241298633152217cc246870508460cd43cc467b907e19ec23a88ab06ba100c501868d05fa2ecc32f87f90d8a22c429e8b8697630344156889d175e27743aa8a030cce2ec433e859111622ece17e8b7c976303444ee8755140611dc23f88ab171a22b25d7c6d1173222b204bc097122e26d45d48bad855223e25d4c1c113512e9e0688b98974b2b8430e42358e6e075204bc235012e2a0a5d0c5f50cba1b0a5c9c51b0c261b2255bc0e9020d1d2e20284a708410c162f985c30c3104b618286c6812f04b404b894f091104b61758488812f245404b82a51269025e48a89211312025c4d886d5133e0bf4096848991ae0dde0de89a6825b119c0c6897905d617a435b86910d2624e40968891019612dc566876b0ee21cac4e387d30272109c28e806106660f4c1e0412d85d61adc34889790d2624e4322827f00de05340a48b2f01aa2adc096874102d6069c1514097922a269c04b8123837a235a04bc9a704b61834189827f124225e44c482eb024622440c080cb174a0c7c3b4876d14061c6c561896109121934327867f0d221a4c35386db12720bf41f68ba1012e1d2c1bb85730be21b14364865f09e62654239844a86ef0ddc1ad8533132a13cc5c9409783ba076c1088221044e025c137474b8ad615bc2f8835b0d8a142632f89948913096c0c0831f0ede1d4c3b6871b0ed61f644e387690ec2032c109858512f225dc435894d0d6e17042f285ed0c3224e424482fd0d1a17cc2fb85090cb214f42aa81b303860cf43cb874b0c42080413d82be8a1312244bb886b129a1004209899508ba04340838423009a03bc19e8a2a82470bac4d3858504b61834189827f1242142435b85c1024619ac5d389ac824709fc189860d0a1224840918ba88a130bac4bc86910d261a9c49c806f029a052406a812d0a122eae03e807704dd2ea64d389ad05d6161412d86b70b822e9e17e85f516fa1286504861882470bac13f897902461a44349893900de05340a48b2f01aa2adc09681db02d60a8a091c2eb04fe25e435b85e50bda048c49c8b2f0a92076c0d68659043612840a44ba58cd62e825d1c25b16cd2e865b389ac846b08d448482a912eb0b9c47548bf85fa254a403c011100d1b4e17e8acc85cf07044c1423585ce08d220ec2ad121d0b9e20e82e703721b4a3f4c1cd01d20a8a369c8bf055a22ea173c6d30fd20b9c5ca47e98d721fa435a85e50bda1a4c1568b80883b1b4c20e897516412dae0dc88d492eb03444ba8b9d16d525d60c089750d720bbc2b84b9f81a22e764ee89bd0ed62e6e17e83188f7b00443de4975973617a42f285ed0d6a25d43498a790032006c00e4b2183722c825cdc2ef0bd2223a5cbc039006e0422532c46908ba255a48fca6513b91b4e06886d30da21b3c5cb891f126626745ccc2fd13ba063451c8318972f10745cb4b7996f211425cbc6d3172b07044974b878be215a220ec0d104b610745b54b858ed2280c3644b6b83822472578c4fb01e114de17f83010dd510765b589dc846b107411a853711ba236c57888f50cce2e14476845d08062e1c2ba85970b16239447888f300a60ce429f866106a60dbc3c0878b0f061eb44e889c9138e111c2ae842301f62e460f3831e970f23b447a86670cfa23c45c38a4e97131da45018b8c970f2d2417788770302032c17e83190ed21db4501871b171a2b0c477847f11c92e165a48b850b2e239447881bd117217a417786b110ee1a44349893d168e23bc1f88b88970b2d2433e847508ee23bc47288f1127a21dc1778a4f837a22e249ec0cb096e24f45274ac58fb21e0a29bc2a90a6d24f638c89c7158914de4898b870d721ad42f085e70d262e0211ac41d046a14dc49e8af1855a237a49ec235055214de49e88da846b29cc12d8b850cce2bc415488ed16d21da43b6876f14061cfc3a98b9111de2e5423f88e500a616240f7819d11ce238434682fd16ce197c36286c7046a17cc27984fd03aa14dc39a83d311e21e642e7861e972b19f429d85350aea0f4c279861f0b821ac433f82fd1727197c3634b9196d21da45018af1171f23b45c6c68d05fa299a5b4c25b16d12d1e4748b4695e3199c12d82a916d21db43c2825b05fa2d9c4798af111ca014c234858914a623bc23a853b07a623c419c8372971706340c08888971311d429d492791d21ad434986910d7229e42f68926970b236c5c28b8785d62e0a5c2c6b90d6a1a443498b810bda2e0e48088ba9703241c00d801100321fba529c25b031a294c18e441d8d9e10745bfc913055223d220ec41d14e723ec15488dc94671eb438b480b87be1874406880510161bdc539441d8da6107447e82a914652de607a83cf08952b863e9880a8ee7119c06584b708411076368825b083a198c3338911121a063417e89f716f9107612d841d15c20aa43b94b77931e06f446647738da223bc476868d05fa197c27c877316ed2b8657082a916f12df63468b5e96f3096c479865d0bea1a3417e86c513de2dda570c25b0da22dc45bc8a5316ea16445704a538ee21f4c3b687850e36294a570c25b0da211dc1ad82a911de23c40c6846705fa16140de831d1172))) (q (q (ReplayFast.packedGroup 6 0x209a591cb2306e532e61c783910a921a6c32c4c87990e1f3265bc5cd0b062b7a65acb3b0525301654986a317ee17142568c0483a317d417f81d116be28042af481f8d3e207c28a4adb8aee19742fa8ada968315dc5a04add8cbe17d456e41518a6e07bc5f38234820320744148a0313921d7c5fd8c03037e06c408082930c6a1414375853702a20c62080c0bf02021b9429b8318996712f45934c798b2e31e2658c2890cd6076c1514c7598ea1122657c6630cf932b61ef851a995711442258171016603da654ca3917b5329e5af86370ab1289651287d69427284c28d4ca58f961f5c50189c90d92184418e4ca3863a318c30d4c2785fe17dc1298c270d9132663448c989943100c2214c9f93a21e0264ec2ff04a60c725d2c3e5031e09745d2851a993710342184c998d1628aa64bc4f916a2248c19b836c992b03a42264c938a8e1962648c4d508652b061f28ac0991f27442ac4c8d8b2e2b62645c9ef13e11ece2bc853f0f651d5e3ab81069913284c18e4a3994720a4a56bc5d10c31246e331847d15ad22f648d88bc990f271c21047b38f661d343a8836f03d21572642c5590fd61f9c3c48831088618e461a4a0f8196060c25b8a0e99071a443594c7d88e21cb256cc66515b129ce51c8b168423050c52e80e305e201e404f80170422088a48ec91d14e6070463e4c818a62059c2864c7f8ff21d5263ec89b055e23ea57bc25b03022bda63dc46b031a096c02983df0b12043438e871b0ea61db43e7861d063a1b0428d4c7988fe19f263bc6d1128931d63c487ea95ef2bdc6154c738eda0c52638c4dd0da21ad2569c46b15a531be3a687d0939f273c0f74c6d81d213cc41d4c6b93922f6a634c6910cb11a963528a0b0c35319e0be831898cb27a4149431b8636187c631c7530edd3186332847113d9317e1f783c09187033418f8021118531661208c5898bb0334010810d0e32271c0148abc8f1f0a343c74c5b851e04841674c59834e083a62bc6d70cfa162c2cb835e98ab22dc629c2af122d31464de89c70d95055e09b813902ae01a43808704989f23e4626c2a9122d312e3be8790989306cc5ee470d8ab615640e8870c96232ad43e981071622145a623c6330ee51c363868354988b10c4621c433188300cc1a54c3f89b60fc429d481390260ed442f40c78092031c0864c3d8812102c4e14c3b841a06b261cc28905160caa4e6c0ef01da27325e8cbd1162d30de5498a0b0c3130d632f84f90d8530ce3508a0b0c2d30c623284b50d46208c3ed87a5067230c4614841f0bae171c20387970366070c31042498cc615bc2b4824903bd2516332894493d7108c4f5810898630ce42c385550c7a107a617c6d707e611fc29d4c2d858202ac394c2bf058216ac08d87290f2d30ae0658181158530a620284ad18321a8a613ca090c39309643c80db0fdd308e079841514b128fe22e8a3e8f4711a41928327064623843d18abc96471d343d349f984b627e20bbc45d164504460888177026d30863c28822983f23942c888f293af12d44eb4c1d84b62aa260dc0651455306641187a5083d305e12a8aa8982b101c2114c0597f63012609c06b0299304605d8bc6829f053c0ae8516981f09e42a1870e981b0f4c29d4c0b84f6101c3874c0984621c8a603c7910a861b92602cc03145605ec18083189807093c17f8316980328dc3824bff8b1a19ac2a481db0ad52b5656a82be8bb7176c3fbc38b0fed2ff62fd86c497f709643c9c189063d131e3c984c697f305541604bf7897e174c34f4bf580520d025f9c79b07cd2e5e5cb8bb7145523064638841118228aa5f8c25711292fbe027810c97db06243754beb8fd2042a5f4c3a70f2d2f9e0ce81ee97cb16bc1004be3809a2f860ea81ee97bf01bc1e047e98fd207ba5eec5cf0b86154c3cb8621080e03042114ad584f61b924becad507cd1fce4be801b002200643f94bdb831a0c624b3c25b062d201e4b3880682ff01340bf810c97b326944b785e7003600445a64bd78bd226925eac6910d262d1a5e9c5050f212f4613a8277037e1b9429b4bcf809a062408643038c3e0c0c1f28704979b061c18c44cb976210841d384ca9797129c28b4bc9807200dc0854bc7852e09fc15c4bc587860f2430e4bc387420e7c2134bc185d60bb443a4bbf865e0cc432c425184a2154c30f481b8f2e1b7c310877704f2206c1a04bbd87860f1c28d43a788420e9c21144cb8dd21efc2654bbb880a04542578bb109212ee65d883fc976f0c9c191842285f705ec17d8318976b05ec0ae8106976310142458420975f03444ee4ba7880a129c27b8490952f2a5c0784b618dda1c143bb86e1080e108421183a7068105460a881530d8d2bf61e483c70d85247e19383290ff104b634684fb02590c0e30f861907b62d8217cc68d060617dc3624097812e22dc17c88b48cf7229c48f42f99132226c17c82a9112d0be633388a9107e0344156889d13ba1d543ae8a030f522ebc33d88b305f2228c2348afd11420d7c4578339157a10043198639080622ac22584f3170f0bf43634afd915203445d782f9114611a44ee875d0f522bf445684751156100c2118339115d2bf65d388a8923f004400d80190f690be606889dd137a1dac3ae87a9156a09cc45283630b2e19f422b847708fe22ac4568403031a2b24211891f15fa0c6407780230116) (ReplayFast.packedGroup 6 0xc0417f867f0c8a193c3518a11103a20a441384f309ee1afc36089d113921f4c225851d06a20d6c488853f0ab215ec2b0809319fd204e25284b5157224221d8c2fd11f61a5448b86970d322e04482884906020bfc287845708c211ac23389151216240c4848cef06862ae41ad881306a2129427483b1122202ec43c890f08c2115c0c6867f0d46207441489d113921bdc3988adb026e04e46a48383008e33fc08280850156356e1688d4b8e2a03c2660cbdb19821da26a4c5970b3a33264d288b312260aa40e088f4820325b44a18861135222bc08086a298770a1c336840d141a31845bc8041093e1a644f9849305aa06ac6a84c298d0232f454986a30bae12a45154bb7837e3322586c28d0a922c320b8c4331a92351207bc40d13da32ac0b88d45001a03da545c09903ed285e0e08c4e938b1eac4e284228c03082c2f186010b7d132e092884287a32edc26543cd80be30a21cfc40d142d0d962a58c3a82b70f341e8856c812312d434086a3103a280c61a84590f5a100c32f84f90886208c3d2841f104e1f4c1b28a67046e2a2c0ad83c90072145c28a80910dd61df41ab839f0dda1e6c2fa83e890370c8c40d4cc784ba331a5b0cbb716c1132e1e384ca90171624405415f977a057a0e8c65d03a109462c2825086770c8c19d4b63878e2d8a661c65f1a952eee1e48cc295830f0c56049cd80722732595c3c716551a3e3478bba93eb197c4fa4b51878e2d426a8c6531ab5283e2348a0e987b0c9c61e4d0783ca025a5bcc66d16f12dee3368b7a90e320f44384851851a214256ec57715b9315e2f58d068a73165c29c4c29808a315a342c68518512b2e2bc8aca98f31b5c63c4c3b851a30ea5d3c68b174d248e01e892280f701dc03d4d2d8cce34b2686c66d1aa12f5e2c68d0c91932f5c468476791921d9a49cc9791271346e34b8d1a850b0a041424071877201c202fc04500bd0d86022836086bf01141af4a458d9e291266ac53f08060d4c22d83390aba33542114a238176288a6b4c20b05a5359e2f286b29acb2acc083475788c61d5a6b1c8e51aaa23b26a1c95b1aaa263a0b7c44b089a194c32b864f082a03dc4fe8b3f16de05bc6a14d61931210344ca4d5f85de179435c449b82e6126c1e74c9781ba1fc240fc58307be11ac34085cd0d3e207c4118825104e13ec3c287530fa6185c28e85f30bee062c64b435d808a0d726aec7d31959356e2188433006602cc1984b239646107a6acc4f91959355e2e6890e9aab15f42fa8c849aa715240eb856a9aa3105407984549a9f0b7c090814a94a315e429f8a509a9b32f466d433b866e0cec4e14d4b89f2299c31c8442863706341ef831a962b271c4e98b149a9313a426b80109a8f0d2401a4d45886a10cc1da834a8fc71f8c30c4d438b760b520b4c5d5152502de05b81689417173425a861914161a7a2b0c53f0cba27443408a2b0dd6171c2fc85b10e6e15840d181d29a83197417f85fd0d8934fe2e0861a87ff0ecc1ff434f869e0edc3164c87830e12dc6434cfd8d02173467e4d3d8b9a30da69dc0cb098629fa69cc69505020b741674d37876e0d3a69ac92904ae232a699c93104ae234a698c92f04ae2342697c433086203641954c87990e145a490c65d1681156e29f85770ab50b9616e82e512420bf449a4d2d8cda13e44ca4d2b831a34720b4c16901f134a6066804b0219285e2368a169a4f00b41a74d25915a348e0e08998967308f459c4883897a28423dec8830f791fae340865f0b9a160c25085f30bee1a8465b881d07ae0f8c5018b2b0d8d1e263f388310fd61e2432f84430c721b0a642c3530cbe117c27c8c850c6e18f44fa4d21881a11b426e8c449a3f25e42f385e112713476029846b0219346e34a86990fe5091e12182470359346620b80b50945345e00c801101c5246623c89189a2b0ba44f14cdd884618f42aa4c078a82301a117c4b119b9057e117851d0a2e024c0af86ea9a271cdc3754d11836e072428286e10187030c1494d0f89da179c35b4d0d8c02151c59f4d0b8c02151c2b54d09923a2482683c26915751dd63ba879a81130234044851a9a0b0f7c37d4d03945a1b12680c75f199d1a0e20684710865172e34185cb0d4133fe0c6831e99fb15dc66f4cfb8b9a2a4a67cc4b508ce2c12668c9ef17b5216e12e85d310b521361498cd10d450a161418285109933de655851f086533d60c68467096a145a29cc47f0dae0fcc1bc8381005a00fc04c809b185e14e42498a8e99e70634533810b0dee20da678c6c7145e145a677c40d08e219946308a0d195605c42198493079d33b62e381b3138533ae36b894499d3037c51044a189421b12673c82f0fb21552672c0c1019e1b82671c4ad14552d6e30f8b5b06e502f608280bd0dc933861748aed81be2bb45104cdf96be17d42504ac58aaa2b141b64cd78d0a13d466b86a299bb1a143514cdb8d461a841d584a90f2121f6331887c99b309640c7831e99af274c3d74cd58ea21e9a669c301199d334605d84a5086529ae23e8a6a999f1c1437586e10a0a02fc1494b0581a22c1441488230ebe1e945724b0581a229ec3518b170c722c12666c8231525332e17f8301145533260d886e4998b17146624cc784a6216c5158cc58d061a82661c5f70be628aa508ca110d4533065018b0a997f0c64559810a997b171c5494cbb9622)) (q (ReplayFast.packedGroup 6 0x9ac2d9839704c608ec0518b3902760bdc3c7864d051a005c113826f0776027c073814c85af03444c1426384ca17ac112413b85be0c1c10481e304d616cc49f80151b1604ec10f8227055209342e089b10d02337c4d6413b85be10b410f813b05ae098a0f1c2df002a08241838b0d072e0b7c00a8209060e1b7c5878a4903c616cc113811f1295078e0f188988dbf078c16f8209060e0b2c08f85b3113104ee1268265027508ee16f8209060e087a0f1c1e3072e0b7c1048307044e17ac48941e383ca0b7c00a8209060e0a34306821f1756078c0d6864d142d078e11d81e2872f0a341048015001e0e5c00d854b035a0b7c4288307102a047c14d8d8884c70b7c10f8263125e070446f42d785ae364a03bcb39077a1524183820905be0a3403b826f843e06b411d826e80ef003c16f8015072e082418380a31a6e24fc68d8b5716720ef4146807900ee0c443c788510cfe0eec1d9821f0b9a096c2c28549013e026c0d6814d039a02ec48482b90dbe240c39ec05308d20ce40f7873d138e1f6466e46df8dbe33f40a08c8b121935163a181ee9a372d5c4874bf396ae35cc5f94cfd88fe16441c14bf3877a2d5c44c4a078d02281c4b34b57851a08242a481db03592ce61838209002a0b7c586c263043d29be3318b569497197c4764a179a8a0b3249fc20905be0c1c10f800f05be00541cb8209060e24b46c789b5051a24fc45b85b3023e0b2c1698a491a36252e1dd8148927f285c4d4492d85be08241838226847f08fc30346df88ee252a11ac2350a6d143636f8bf2860f0054007839705be01bc1838850877b075c58640a38146082400a800f072e0b7c1de8851059601bc08f850d0b6622d2495c5f51a7916ce00a8b0f04ce29ba286c0a3051a345454143bd860e0b7c00a83bd1b3e05ac2868b39161d14361468d1501462a0c45a442d86ca22ca215c9a7136217344da43bd85be005410483071492087a0f8c591123616cc2b5413d93920c5a09dc8af116633f445840a385be028c23e813d0ca60a34104864f059a0c1c09d8d15002a087c0d6826303e108f6216842b029907c614d82b6827708241468b0f03e206b2051c2df002a003c1cb8209051a04ec23d813f0c9e0b3418384df1b4e0a3410482cd05a605ac00a850d161e292411e8533014602021b2cb2d11e90b5e4b3876914061a045af42c791ea096c44b413b84120054007839705be0b1c42882cb00de047c09d8265043d04ee16f8015001e0e5c16388510f1e0a3468a8da704120b2c05b864f023e04f409d806f0cfe364416b8365077a243448789171226240c492c3df196d0ef665882af1afa089c2e083bd10bb266433ac1c111dd0ef65548963136636544cb4365858e0b7c1048015001e0e5c428806f049a087a190c8ad04b6267216bc92b124a32c447e413b94960ef409d867906410b1e10482df060e089c6cb8015060e29246cf816b04ca08f40408267058e0824131824d05ee369c6c88675051a003c1cb82df0b8224b449f8d8b1b36249414d885d035a0d9405d865305ae006a49fc28d0a92076c6cc485d90ba0c5c3b5876d13a61c6c54988b71a56258a42ec85d127e25ac4ac89a1133226743f5898c925b00542e08d97060e29246cf816b04ca08f404082670412098c12682f71b3a02ec4968da5121924b66d1892c9b4f1034238813c9b4b0c5c3b6876f0e361d4c6d2890307be368430f4da5916634ac4af4da39226240c1ef8da10c3e20344e4831711f936863068d870b0622ba6cfc209002a003c1cb82df02922054274801a9b3b082400a8d9714920c1c16f814502d635126cdc98d1326255c18d892a9b3319640b28573081a0d72183c209002a003c1cb82df051a01bc035801b060e152c40a869702d601fc123c2470621365e1048015001e0e5c16f828d161e21a4037801b0a962054123816b010136566aa89ae9b2723cc499c1c1134524c627c8cc0924b24b449989251aaa24c26c8c015001e0e5c16f869509d61adc6c7c5ed0bca006a33ac6490cea04f26bec8ad114622ac6be88b0827b082400a800f072e0b7c146813f1b0a006c428854b102a1a5c0b586590cce04f46c44d8d91ea2d7c4794b73940605065b9890c827b050409e84329a8b08f46a24d8b9b1636344d1857f134936362bd85851355362e45788b30aee22c26c4c20905be0a3400a8247043e35161318310827f082400a800f072e0b7c6a28d89086213a409f88150035362610482df001e0d2c1db87409b0f361c2c2858912b5361e4d2858712bd36161a184e90861360e1a380dd086936064e681069aff1acc1dd86b495df18bc350405180a22bba6becd55116535ee0a3814b012a01ca53dc9bd13a629ec1494a7189aa139c5c0439785be049434c839714e135e60688420969703045a541c5838a14126bbc5e7170135d60928148846f1b1c11b86c28317062c026810a8df3043c37c4d738382243a6b8c1c7121d205634b88149adf13a426b8b809adb1a6409282ce8e8b16dc3a24d6b856224526a4c6b31a1e13642f08b809027178435943b185fa23ec34a89170d2e1a645c0864f0762129425a89090686352421843b185fa23ec34a8917102613e41d8818d0cfe28426a4c47d1229204e487890b1026245255cc0a901e1204e23b82fd11f61a5448b86970d322e0440983b1031a0e74482884911fe) (ReplayFast.packedGroup 6 0x1e4c4b143a5831a18d40648ca90d7e0a4c17f81b9037e1d744df8ab50dea1f4c3b681390a320c7c5fd83a5078607b40ab803902092056428888d110e21fc3c9c35b16f119de32d865d0cbe143c0f4845708d6119c24e818d0f2619dc3f9c1c112b51e4e32f840d0e2919de32f865d086602ec5ce8d09126619dc38ac1c1131d19de52c835b19de0a7461d449d935a265448a8d611312258452c835b0c0a01044f68b79093a124c32c8431086600cc61c410185222a0c0f4846708d6115c0c6850f0cbe197408084a505ae26fc3b68b9b17b6342417b81c10ced1aee34180d701ba1fbc1968c3a8cef243c4d1898f1306256c1ad8c3a85af18d414981c105ad040634e81e50c5e070408041e9831a197c31a81c103d219dc540831f0ed626f416b82928cef07a40e0865f03da19dc4d382d781760b5c341898e8cef063431a8af4840706343198d790f561e944e487cf0fe507a60c68633094a080c0f480d11af21eac3d289c90dee1f3c086851703da1e4a101c18d0c6a032410141e9831a12941c381b1037e07040f4825b031a129440a83870cbe18d418f82930eda1dc405d80bf0e361f4c33b8bc9177a147428b862107b613dc4d489830f2e169c33743878c5e284435186bf13b507a6252818d0c6a07a4101caf5052607b440a41e9837e06c4453818d0cbe02ec05f867703d22f6c18f83010d7e07b428b87d70dee2f2454b810a83d306c40df81b90cbe1dac3b6876f0ee226f438d87d317922ef428e85170dba002437386bf0d7613ec3cd87490e2a03c40c5810b199e014c0f481ed07d208e41c38202914f063432f862f0c6a2e7417e8b9b017602fc3b4876d0ee219dc3b0871b0fa60b045e48517091e1b9c27d8727023521ee367888e90a3245c48484eb10f120563ae89bf0fa61db43f9c5170f271afc18e473d9312224427589b48743145c1d0851a8dbf1a5435b4677929a24ec43d893718fa2542338c98b112613a426b87f28cdf13ac26a84e70f79191e4da88d713621a542f486b68bbf177c30c460997f6300c18081bf0362333a302c5490ca60d6c2378a5913da2de402084931aa1175619c8abc8ba32b2c523861684df09bc18e45cf8e6e14da2d9c1b7199d156e12e8792892b063c226c25d063d10a6560851a87ff15dc495439384ae0e4a1fdc35308850efe1d08a2a83ab344c0ea437b96120dea1d9c18d072f096c5128cac872b2edc3c843938baa30da1c6c61f15c232b2150c1a703bd09be631861c82b7173c3cb405f82b6229c4bc805f038225ba125c1cd139d091e4f08572847b00bc114420d854215ca0adc23d12f1017e02f88e881cf27545494073979e360202fc2a9120d005600a82af056a23f200acc5302b600543338907002a017c1718695051a20841668125041a006c3398d7e80bf01dc00a805f0cca199c324864706261a54171807b05660a34306800f01ce1adc35a866f0ce2091c21883b700e617ba123c60d047609bc2268494847734dc1bc8a43013a0ffa073c0150cce191c18982e3051a13b426c801b00e7083440a811f048d005634a82e3051a183400a86b709da1364073823b0a9608342df80730599039e1ca80e6802b1a54171807b002a08f61c98395071a039e1578b8080f71b4427286b480e7092c3044015851a1a54171860d0626005411d820d059a205408f854b0cb20e6403b82b3001e005c2e080e7083234dc03982af062201e41ff890f0ab6167456c84770d5601ea039c313001e01ca073c313002a08ec10682e3102a047c1468695059a152c32c839900ee003c2758a1901ce01ce0398079055e0c42073c40d06c2183407383ff07f60174050859d08fa08f41bf40e7881a0d8403b8313001e0e5c1a5823d085216741c0805d0331005603b82e30d2a0acc146838f1afe13b436886b70b820efc1db83b3072e19640d481ab059a0b4c08f80150cf210c200ac2f7062600542ad8d31134626644ad857d0635005600a800f002e1674073814d03322924545455b862612542bb85f50ab6095c69a88c515961f6c40288cf07be29d22adc5770c32200c3ec855b038e232c56588c48ab723ac56588e4892b234c0e388f2889b113447781c7119d11366b181c7089a23321cbc31305660abc33b867900f610341b0837904de0e5c488444d9aaa23121cbc3071ac623ba183c1c7117509be4d18d43133101ee146800f002e039c20c814d029601ec0cc849f13fa0264226838306bd08ee03b82e30d2a0acc146800f002e006c09284d905a635ec0d589f301cd075e2e8825713f5056e30685490cc6075c2c9815b0ad60ad415789170cc6152414686950cb20b8c34a828d02ca08ea135c47f08ea0d7211dc549051a193c35b849509da006c10688150b7e1814166811f0621078e18b89d514ad026e2c88b3e80ef04ec1de8b57113204ec5f98b5711b604ec59c8b5711fa078c57d80bb051a0b7c1048307043e04ec2a483bd16720e5c11d892d0bd609bc04d81ad039a09341d9800f014634dc2e08b571212244c2c280770e7a0bdc481878f19fa0ec4486423b9a3604ea0f1c13b16ae2ce41de82b882770b7c00a8209060e0e5c14681e304d616cc1318d8b02760bdc3c7864d0476093436f8227055206b42e081cd136224fc428880113a226b44d3865d0ab524fe30c88518bea26b236fc01504120b7c007830703c6)))) (q (q (ReplayFast.packedGroup 6 0x1a5417186b70b8205bc481890f0b06060a0b7c2e306b605bc24f823b00b60dfc01980310295010e009865d0eb20abc021865b0cbe004c33b800d0c6618d4454819b114611a40a740438086004c00682af116622a445688a119f222da0c1c5d506722932021c65b0cbe004c33b80430336003415788a9114611a43198635029f22bc09fc30f0ba9010e009800d055e229445488ad0086129404d82ad1139026e23386331af21e943e787ab0dee27240688013031a3274564820318ba043428e814f04ba3412021c013055e22b400688a908ce034430686330c62010c2ba86f50b2222342ea83390f4e272c2aa8b1b0b82206444a88b7157e026c44e8b991135010e00982af115a003445480d10c1a196c32f86770cfa0ab444e86d9031a2e7444d86950086026e45183df0d2a119c3198631115e36842ea8339141e1e9c43989cb05c62bcc2aa4043850e0d6c02186530a8e2964225829f053a127c2b682d5048a181a021c35b050e026c5b7856f0b760a7c14d82d5093e1c22006c0130cbe197431a8677081a0034021890511fe212448888991226164c67588a1121a33bc15a891706b623f4481818d08d60e1c25284bd097212a4341843110f202ec01980d7173a2bd465482930fde342402782ff060226fc1de8a2b1046172c45d4043802619743ac805f0cb61974009865f0cee010c1b1800d081a18d415788a5113e20f4459858b19d6228415688ad116e22740c6846b070e129425e84b909521a0c2188873017600cc06b8b9d15ea32a414987b51136013c17f8301137e04fc51588230b962252006c62f0c6a003425281830f26137426f891707da21e23c9c1830026226432e865f0cee24442c982b511fa196c33e800d094a1834206841b0c6a243467786d9031a0d6c34e890310a211ac06487928307003425280130c5e18d4157818309ba137c45b83ed10e5060e157865b0cba004c32f86770086003440a84a5081a004c32e86350cb6229444f883d115a11ac40f88b709d621cc06481830f272c443ae8292801b197432f80130cee103431a865b0d0610c405d8793001a244444c85930cfa23a436889171aae241a474c01311320ad447e83630d0600cc05d860d121a1b640c68b9d1a12243c1a583b70dbe21fe0e382e11175003632e80130eb223a432d865d0026197c33b86830f260d8c05d829110fe003431a892d0b2624aa006c2ad081a10c4368800c925b18d432d867d055e1b44495c8b70b9a241e54d829291d3197400987590cba197c00986770d06103421880330cb61e4c1b1860d10fe0d2c1c78b79008a30e41a883b70b060ccc05d8631038e23a42c98563115a196423583df06da2b143c588190ebe22dc34a89dd113523a632f80130cee1a0c05d865b0cfa0abc15686d9113a22b444a818d173a226c471c2e10dbd22362c988ae90ff004c40ac2af115d1e4e20680431222240c1ad8caa80871d6437a87930cfa0abc02188a28f271bd4157810111451d6615788b08deb164c2c888a28cef22ac300c2af121516e65eb858d06b627b458f84931271004e1488013150512764da841b1ac224544ca89ad12c211bc24e84dd0cee10c21d2c5470d2e1802080c60506b60e92009c1011ae50036006801282030ab40808b948a470d4450645198d221a4c49c43ed81921d621d2ca0d053e15ba198c41309950b5e4a784e109a224e40f4c6911acd0546055811b147a03c2080c1e505220c4c15d8523020207a42c581511a4507a6198865b03d211ec33e86d702a30cc432f8151137e0b5c26f851882a30fb41b18d8700a60e9432f865d0eda208c6018bfb164e129416b875b0de607044d2896d10c2096c0a8896686630404691865f0382263c291896d10c2250c4c183310dea2692291c65d12650fb632e89330cbe07044c781010382266418981e50522196c15b819b12b50cc61d2862f0c6a2c5c4df876d104630120cdc591128a010e23a8c2303361644021419b80be11d41ad8a9f0b2215b40cd856f0b7201042a4833100220a661a283ed06f1010e02f835b16f6308c02181db0532077414f8bbf0e12141c291808100b20e0237ac6d70ce3162c4a2456586b614e21d2cba90ce2197437a89330202348c02f865f0202159445086d1038226941d2888b16420bbc6af8a7900f61ae43498d8f0bda2d322b2c71508ea348a187c7ab0ebe2c5a009c39f1a4200cc1db8a5b1562038c0a186b8801b105407984511846004c41d828b001a1b4428389450aca158c1a6834b054619641cf83af0d2a035c1878a5c8deb0c4c0f28291057519de1cf803318460d6c1a187f1153e24e4144854918d119c6080865f0c6618d4252867108ae19dc3c9899f09ba1bd44c4479388ae1294080865f0c6618d43c9898d08e21bd44c0479388ae1294319863508f611d44bf86f581a22c1a33bc9b5134211d44cb467183d22ea425284e109a21374272865f0cba19c44d68995131224e444880d1074a2a444d8846917ae2582338c65b0da219f43388677074a238c43f46778da219f433b895d18f226aa33bc8a10b22257a338c671130a03442348a908ce3228428cc1e5052215c421683a58c6a032451c89f883d3348c080c1e908ce0b9c08081e908ce11ac22b850f0cbe197433b84a5074a19c428c840d132e13ac443467187321354338451990a220542758997135e) (q (ReplayFast.packedGroup 6 0x9040f04aeb89f2220e0c3888295c330041004ac584b214da0c2c179030a1baa55fc5170742129c3cc4ab78602319a54dc4f919412a461e28b5c9517280c3d68325198624ea540c039007a2c4c42c4a798dd614dc127831c94eb1ad435b85e90db529360be851693ef0b9417582dd11ae342412a89f71719292e0c389a0846f08dc39186c294930bf45c48bcc948f2cc409f864693431a04441445388062682069c0d30d02114c3208a7e94870b7c6844a3d8cd6077418582a29473193c2098a259a3e1ada50dc41501e602e424f8d0c94332fe46164a17831a18bc23384b513ae1afc50842898516105407982890171285626b84e9168d283e3d283d315d527ee3488c9283b715240ed480b81be1cb235ec18d001a225c47a82c714a61af440549f38cbe25fa4f4c65f12ad038606c80e1177d273e0068a4a9377048405c49a181a6321a4cbc4d1170113be2a4857283ab00ec0ea421587360852196c18306590ed61da84ee92f3197c4c9496f8cbe265a03bc187142a01da3dcc0110032006c3dc456f85c21aca26dc4db1271076e0ed856e88cb18cc19c8465083d258e32e891092bb197c485494b8b2616741af493f85fa3422379c6f303dd24b660c8b26925732f460449078cba197c4c84349881a0d22474c4cf151d229e0bd8cce9137035c64b488d89b213b45c0415182aa0542427c4d909da24e240fc5ed127110de62d87ee86eb10cc1ba8436812b051c0a58163012a06623fac2e3059d1f76206846f1b091f1e008801900361f1a3ddc0190022006c3fa47a98736006400d832a8f270d1c19547278fe208ee274823a8deb1ad46bf84d512711b9e268893888730d1c06e8438808b010402284508cef2ea445b466f8c5e1c82311c9e90b95181e2f2867a8bab095c67f45cb88d217522cac4dd0085127624e88a30af222c224ec5870af62572246c40f0cf50fb60c68a13063103de20680f708a10e1e58d8b2111290d2617784eb0d6e060c21885ed069501de3178afe80bf017c03b413b80be04ea131c05f04c505c602f81708147017c051430f80be345a008c05f0021006602f80188037017c00d426580be099203fc05f00fd020602f80808533017c4dd4289893e113a11dc0dd069210e210ac05f1662213c0088bbe83ef13ac337820b10e905be1fc853a829f32f40db81ca82370344564402d83ee00b4009c02b08710036006865b002622d432e89ad0cbe265448a814f048a25843198635023611a4144411b801a046c4da8013116a245415589350cb619744d6865f132a053c122886b129a25dc317863513123584236821505261d544df816f0ec21db44118d0917360bec5938a9305fa06241d582bf05820c5c2d5848d045a28aa10ac0bb01922884448416f922a0a1c4da865d135a076432f89950cb61d544df8a0310462c9c54984a50b8210c40c189a7069610ac52b83af0b1e235c1de82690fe2189c07985f1089e0a8c27982f70d91053e006811b136a267c48a865f132a19744d6886b129a25dc00988b50c5e18d432d82ab126a33e40c68989029e0e1c254823b1a1205bc17e8b9b019a02fc3b4876b0ec2274c15f8a93033e16ac10a81ca8477003408d89b5002622d448a82ab126a06341c384bd1122129432f8cf91ac2262432e89ad03b22654143823b017610cc21b846f066625844d382991362163c0e388d705be09a40fb8c57005a0d2a14cc9a7136a18c4306842b0b061f74549414f933e115c23589610b2a040208dc00d002622d448a811b0cb619744d6865f132a053c122896108d218cc31a8289962e1d743d485d5134d09160ec859508e6308c1ad8a9f0ade151c2a4893905321fc20a7c11b001a267c23380d1122a004c45a816f1a120a1c11d411b801a004c45a8915055624d44c4865f1ac2265408d846d09ba060c0a7839f0cb6197434e849d135a07643178635048a342417e89dd173a1d540c0876111220afc06b81f90fe20a242a481ac848b11b426e843106c61a5469089a7076e1adc0cdc1c705c2235a08dc65b0cba197c34e800d131212744cf846b122a21ac4a68013116a18bc31a82ab126a06340cd8d0902de0bf45cd80cd019202fc3b487710ec21f4c15f82c1033e229c36e86e7091a1eec39384cd023613ec1d0419b801a004c45a89150cb6197432f869d131212744cf846b06c626b40ec82870d2a066c4d8858f047602ec06488910e7a0b8c6878b010d6e2d541a5802d0c4607da11dc00d002622d448a82ab126a063432e89ad03b218d432d8ca905260bdc3ae82a3156a2ada0cdc00d002622d448a82ab133e196c32e865f0d3a127430686db03360324448820385c6286a0cdc00d002622d448a82ab126a0634235863519520a4c35f8d5d0eb9060e2188033086505be1558b991269053e05d80c90e5a224209fc4d509ce24e2021c4310866296c620400d8086003432f890b08e2242423b890308ae18cc31a813f121d026e15788aa80870abc00684570026197c3198635115611c423b88a9029e228a006c0130cbe197431a800d0086244448588991212164c04d8c77122e2c5c4df88231526355c675891281370034021890901a218cc317890d08ce026c48b84b514fd026e006804312122434233865d1222004c44c85930cbe242c48286330c62196c45082b5122623f40c6809b173e129425b8d0910f2) (ReplayFast.packedGroup 6 0x6345cf891d0d2a119c0688007064e114c572876b0e321f3418f811b02bd114e25284b710f61ad2193c69508ce0344192821303720c9c38c8ac901d21cbc34a8667050e0a8c1668c59055e1d1461688b2864f1a5406889bd15ca2c5c2528271038e1adc3fa8745024a2f62003ca9706020bdc3df818d173e247423380d1000e0c9c3b587190f9a33fc24a811b15922ef412d85370e260d9c3a7887886cf114c25b8776864f1a5423380d1137a271c5728b17064e1d2c25284b7096609c431d863f0c821adc41c8881059a2af42e081f9005214140b3cb930f21001e54b82ff06020bdc3df818d173e247434a846701a2316c0b3876b0f5e1c643e6880319fe12542ea811b1592043459c8bbd049a096c29b80e90e26001c420805f042a1fbc00f806d0df6243c11483df195a160c2e086c10c2d059e0c6846701a226f44e38ae502ce2c5c19384b30baa071c3b4876d0ee21eb438d87d302362b241b3810c8ecf2bfc43a43258d2a0c94397cb0712250c9634a8287042a1fd446a81250d9e343c40987668607125c2784007864a001c54d80f081130f94044872f0a39056e37788c106060c140ad48c18b06161437d484188ce22ec333828705460b341578c59112a169c02688c115822d12397c4a50d8234fc35b4167952e0bdc3df818d173e24740b38849042a21020b3c7bf031a2e7c48e8a9705ee1a5462d8467138e0c9c4638083140a017c27682150fde01b4397888d170204943fa81490cae06640b384ca972717cc3834a0591760abc1c348c7831a2e7c48e82f70d2a316c23380d1138e1d2c17f8301118e017c10a87ef003e243c0db8905138e0bfc18084670a6e1c1451b8bdd03fe1b945c984b31695085634a84ed00be199c1438b330fea049410a48c7938e231c45d8ca308ce034463d81c1037e281254bc18d08ce034418c8ca90ed21dac3b6863b0c8209d413b8a03138e1c6c53386c7157a0c9c08d8ac909f600a454b474f855e21ca12fc74f04bd34c615788b29a370abc48942398bee08e268bc4b307b61472689c2af1079322665188ba8a272eec64585131911328e15788948a27094c2898ca29a1b13ec5dd4b93993228ac5dd85410e0d13b627685ed0d6d2d863eb851c8f7f26243df899f19f226d2502c1b116c11efe4cf8989031a2e7c68487bf094a12dc44889a7038e281446b4af18ed2280c5424ab78e2e1c6c501876d0f9e2e4a502c69505c629d23dfc99f1312119c068818d10d62b943b587190f9a2adc5ed831f02bf2b2428b815f09f21c4c3bbc0f10e2309dc50246dd976a0ff2266cd0d099a1efc37486890d8e1b1427d85fb05a10d9e320827504ee2af401186e10dba1c443bb834106d60d9c28d8a9b15e1344627d8a849a1b1a2c27b86c6864f0c9c1918abd126d046e01c811b10a93416392811c98cb03146328c148ec71d8c543417982f2337a653c5f513a2280c6534c91881e3242621cc43193533f63a28b8099bf1c1468886ea925324a417182ef123a34d45b34a4d89f62932502c0c5140930560628c1488b30f241e386c888a713e422c84528f7b217c53a40a381460b7c32b864f081e104419782cd0476082c00841f785c21a5432b840f082205ac0fb820b0d6e17b43de416b859a05ac1694ca1948a244a64fc3b70bdd2dce5b98768992f2f3443b4c938a920a3614689fe830f061c25e89da8bbb0e8c2ee4c8b977632643624c898d921b1c3458bba97272e4c18e416b82d604aa31bc5f504b613e427d831d04de1da41ef83e507b62744501870d0c6e2c425c2c25b0bea2e1418e4c7d8d6a35fc35984d90bc2201a602cc69117223d43678a45169330145a44c7591e6228447a4c6985da0bbc45c4c678d9e343c35a86b309b217845a34c5d851e04846b48018988b06e445d4b078d9e352435a4a05880e2c1a043c51d010e04d2209c41302551fde27c8a0489371c2452c849f0cae126a046c08d0a3917763fb85dc9883096c6448cac826304c420f4aeb8d022baa4edc9db164d00c6018834a987709540f14c2d8d9e1aca604c68117ee2eea4ddc28f137530162768bd481270a044ff408f811e024a600c5f1039a15b21dac06d029a051401a8499076923ee17e88fa937710544dd4a4b90ee292c47c4bf985c61ad43598745109d1bd646b82e10ade179437a43f78b360fda39dc4c3158a20a4593455f8e76157a502c45914092fce2078c4496bb26a44b6886112862d744454bcb94a2117c1a98c7497330b8445c4b8f8a0a3532492c25b12492e2653d882e87ef0fdc1c04b5d996620a4562c9c90ebe2b125abc9af16ae2d725b7cb8f11b9236616c88d896bb20a46594b578ebe2724432894712e22b1224dc49b059d2b160c280c3976e09dc06141859806061418c8ac5063d2d361d084ab1455024e049851a83c30a1c0f04b3989ee2f2a3b2c6430ec92c7e64f836e94371b8439a81d28e670cbc399428b8516286a588c6c51a8217e45a840d38986034a587c99d06422d9a586c2ef0d9e29142f486910d261ae427687ba8a2b23ac478818f86721eca0bec68109f22c9c5088cd7104e05f40c787d314560f5428a456f8d2a15ba584cd09171a27be4f78b9a96032e746844ae5937a271c5724aff948a223a3e3c6910f8d2bce1928327127613e422141e195e60782224c039007a1122579c2a3034e0b320f0c2a3059a))) (q (q (ReplayFast.packedGroup 6 0x12dc46d866706020bfc233818d11ce23844228b390fee345c28e88ed07ca2b0423b85370e0a2b9c3bc87010faa145c00f87ab101a109c1a085850609021e04684d9011a021c04889b503fa0bb4526889083fb0c4c20d8091010e02344da818d10d607942338bc70176289412484a5094e12cc19a8d07032e2f6c3b4876d0ee21d84501871b0fa634744a681fd1a1226c4346874e866b021c0468313012226d40f28bc70176092425984b7094a119c512818d10d61a5435a86db17b61da43b687710ec2280c38d87d31a3a07f4448424988ce28941b58bda811b27ec15480870122092419a891d011a0e7219ac2dd05b62934449424985520acc0438497066a2474346808d09e20a5c32a8283031a241442488ff111a2f6c52987770ed2240c4888a030b2209241ad814089e30cd448e808d0d1a125c15480870176119c512884911fe223412d89f10ed20dac50184a709661d3a19ac467010e0a0414b80bb144a125c1548bdb06d612dc19a888c892f0aa40488916877728bc656439d954a245a043c2fd1a1202440f684d901220bdc17f830103da21ac14089b505ba0a5c04384b706ee2bfa043c18d0626122414082dd052e34e405a810f0d2a079420d821314ea1e3c57284970fe213c4017839d0776183404349018fa62ef2043c0bb08ce25dc57f89a7127a021a0f6c2fd05ee247414082b30552245c44c82dd1a721a5414b81ed120221e425b89d692030b7417b812f120228e24ebc8991226096c05d810f031a1bfc43c41ed8c1a240445e40918d02275c189841b064e07b447b81ed0626106c19388db06020bfc47382af0122225a0f6c68103da275a583c2a7116907b618082ff03da24544bb82a7012222d20f6c68105660aa44eb82ff0602241444c809188ce063425a8091164e20a441189c90dee1e945fd8cff169607b4516810a95ff235c5728890945b00e46ad462b8d0218ac31685f10b8228b43624049819e0122573c41501e6113a572c05f165d28b6516869e941712d434085cd0b0a1a7c50588270d821f4c67a4991854619ac33689909593359418e4abf85522432429c85307f9023625b80cb05fa0232552c2ed1479293625b80cb011b06342338bcd011a0daa446ca4d12261a4c3488d77111927661548898866b063423380bb0eda1c6c08387710fa6345c59c8bc90ed2280c1b582b30d2a129435b85c101d211640c682a911fe22643bb851314a624440778903066a242a1b5c7710fa6063423389d906d529364898b0710f10eee24b8aa509e22eac1dd822894731a5469c8a39016a0aa445d878f184928f6154887894730a0414b4a25831a2d3c12c871b18e527ee15489e18566226219ac477093502363b687710e361f4c046810c80ab0c8c011825b17760cd402a488d90f2244c44686cf0d71276627d8a4d19e21f344e38ae686d7119c28e8b390ed21dac3b68a03138e1c6c2338bc908b204342138ae717860c8c1b548bd994222ea37fc31f13b204da1f4c6b50d2a22f2043c3e902fe1c6438d872b0f9e021a1f4c6ef0dda1e7c37f83e916c2145e37b8731018e01a409a436b86d61d3c28b44d9894622d20f4c94f03d2213a198c69506622892251c2a7122907f64b0894d0c1a278427984f9132a28e426c86b714ea347c46b833109463424087868d05861b140fe823316a1136627c8995129a193433f86c5162217c426c89ac93c32ef428d86c707d21a2455f879c8a2f0fa43ce879b0f321bb43448bfc89b3163459f44cd912e107e15788da86631364198415791ca23d448e8b6f0d1a0bf45be866508ee1b146c686c7183e17c41ad8b3f09e62782013c0cb0e321c6c39589c70eda04e4213831f0632300c5fd8027075209540ab43db864e0f6c4774419850e106405b89fb196228f410743db91ea0794163818d08ce239c470884513e2294c3b4876b0ee2239450189c70fa62ce428e851707a60f6c1f284f9099a1d3c47688f3183e18e423b835b163a107a54dc6cf1692319a144c66d051129b62f98790864f0c9c53687bf972a1efa536c3271269227634a8a6c8f7f227415788fc8e9f1b1468686c6864f1efc193874e952f01040f04a05836e0724463c1cb0a0a02fc65446fb838206e42ed43278f7e1bec19348c18d021da43b58a0313a629ec3628a93095a12fc2fc85db039220e2440c4c313b5215e03f826d10ad204e3408755137e280c3b688230d8a0c646018bfb15262c9c0bd8705075616a425687988df71efc37d8cf9122e204c67c8ba880930124086487b836206fc4208a93105227243af8bfb199d210606885d30b8a20e43b58bfb199e28ac4df84ad10462c9a41cc9bd14f60a4c2568bd290270abc45b48038d2a0b8c63e4777899a2e123a7c2e70e971cbc45446fb8df6001c3df872f855e242237dc0070c6f0b9c45444cd8afe18da229c7710fa61da450183a1099a145a1b3cbaf05fa26fc3b689b686071ad46bf830282cf034439589bd15ca04cc58b84a5095e1304012863b0c7e09d413b86b70dca17040b341c5838a2c5a003c0070f7e0c9e48682af1a49057e2f2820b0441046e26c8d7481170abc45640078f7e0344233818d173e247454b8301000e0b84171815f0ed61c643e6831f02362b240868bbd011614dc389836710f221d40dc874e82bf119c0688ae5096e21d40e3888a800f2a5c18082f70f7e) (ReplayFast.packedGroup 6 0x1e043608c8e8943243c481890b10f20ce419a41d582f62fb2000c1d5000219da212cbe717c1075662780018002332208cc9c90231009e0c084c3004e30aa000c00113b2225c0ea88a5113e20f43408819115e2a4c40e8829140627243af86c506322c5c2fb817b031209d41cac1c9199d075618082ff103222bc549882913921d7c58b827504ee07242ad887080031a0412d80010abe16144b640018d02000404681d501a2109450389670be61dac4de89d314f62c5c5fb84ad04ee07041c28861072910962ab850f02060e14430867e83ab10942a240ff89420c742fb817b031203fc60484ad0d3d03ae12d85850ede1d4c30f81b303861db439f8681094217dc07f869f095a2fdc2f9808d0a1e03ac3cb87990e721e745f183e681ff161412d808d0a1e20a4411882513921d0c3d28753063a06cc30f817b031203fc0ea81ee87af0c8c194855481d71a0412d8585094217dc2f9846900a60ce45ad81b307ae0f8c2be869f095a1e4451586e502f603aa2bec81d1052208c50189c90f0a2c2c18e836f165605ec491454584b60c5c3b589d315261734289c8f1094f0aa44874425884a000206ac05f01a910962ab808d0a1e040c487808d0a1e155c081842489230a640a441038b9a040a212c2a911e1040e12d86810d4220a44e4831f17f6208c3d2874306020bfc2c281b315be03fc0f7803b046903fe01b810301fe2f0c2e7440780be05340a3806d02421f521eec1210a26051a1c2c1c11285000600088b710de25444bd89b3135e096c48b866705522d9c47c891d00430a1c2fa825b00420c5c5188a72804303442fa857f04b60bdc17f8301027614dc0ff875b0ea6186430e83a3193200820ffcb3b162d04ee0c48bfb009a1db438d873f0fd20412010c25b0afe17d417f8301036206fc0e081b90a6e1c143ca8bb70a0a333c20387550eb61fe43a985450bbd0006046850f0d0204ec41e889f114a22cc45885f513b2225c068800116be20dc41789c90ebe274c53d831706322ebc5fb84ad04a605ec01040018bea1a0417e82ff0602000412e85370dde1f24212885b00422a4c25f881d160a280c22e83fd1741008642d825d0e0a28dc12b8cc70f32207441485450b621d7c0ff8275162d000618082ff01a217d43408001070a12fc2e98b0514f61a9422e882f07ba214c5d04001860203442488189063e1dac3b689d3094e29ec38d8cc50002230c01084ad0dd211746a5810489230c0417f85f50d0214dc377879f084a332c2e28cc5186e20942be875307ce186a212c0d1095a1a8c41488230ebe1e9458b8425005300a4282413b8276219c4b989491356116c47a80d1015f02bc40981b9162e09d40df88c10632300c5fd88a6815f1a0417f8301092212fc25680af04b21c7a057c491095a12fc18082ff0d0202bc37f81890e3f14dc6658545037e06c45db8505199e101c63f46ff892212b418082ff01a21a04046850f063e1da43b5876d037e06c450189bd0e36333c3618b17179e141422e87c307f902be24884bf0bf21b04057449181a21a043518a7b10521dac08cc75f17f62f42057c30105fe0bf4068873b0d021bfc0c48ccb0e0a12b42028a3b0d46207441484910ebe04640578b168dff0c7c3b581bf1071116e154891282771a0409d845b10ca25c44a388f301a219fc50389670be61dac0df89d317ee20e233fc2ff060221ea22dc13b08b5173e026805312f9116e340825b0afe116c2afcafd14122f1228bc03d006e00ec2af81ee88b7096c1ff857f0bea30dc34083db05fe0c0447888611286116a09dc2a902762442289c4d309c613c662e8697003104ee340857f0bea0e4c20b813b1175035606a8878827721e45d1891d0276035657d80d51849133638f81068967225c45888b30bea22dc34088a5113e20f46c58819115e30dc54981c9036e0974129881d1052280c3af8cd316bd129e4e98cc51071125e0c0888088b706fc0d88840882f27e44ea89e687f7138c0a641d38b9e074a1edc25b16c90e765aa84e109a224e468f8c828263155466e863f0c7a04c416043358806116c19a436b94ae176441187db15950d0612b8ad6866b130c60c89e684931b5433f868d1a120b745aa86b309a2347a0fec59b146906ee35088230fb62b2c4d341af8806116c1fd41578af2335205cc2dd11b102560c487048123048404a8d4f017201bc327841718b90236189841b064e021c477890d0552267a043c31308360c9c04388f70626106c1938087099a0c4c20d8327010e024447c808d035e21dc0ab813518d1055e043831308360c9c04888f9011a06bc43b81e508ce063447388e1108a2a6c47a82c714a627c43b4876d0ede0f6c501871b0ea6129425384b302ae012436f85c111e206cc2c28305152a2db4289862101d703040758ac8835f119c09780cb096e325c512836a811b236c046815b855e225a046c2fd11ba0c0417f8467031a239c4708845011a0b8c17088771172032c25b8027037609540d786ff169e041c05589cd1459023646d82fd11ba0a1c34a82f7059e127c0468135837a23c2046c2f705fa237434a88db050e0b3c08781e506020bfc233818d11ce238442288b9042a1e3c522887711ea0b1c06584b718f602343e587d70f9a1f445d386f70e62271c3a98049169e043409a84270a6e056c1d4877917e902360658c7b11ca)) (q (ReplayFast.packedGroup 6 0xa04169816b016a0a5a20ac2dd05c2293c47841df983e32bc47940218cce0082098c1df0fe604c20efc08d000204c4068805308d21b440e082f10836077c48e827315ea05d434e81810782222a0efc69503be101e170838685e31b4417843c189ca025a178c69d08362cb457b81b9070e15c4272889d05de0fa404b8175173d04c61e083c5011a000420388f1011a1b4420a891d05fa1a3447388e10c1a1a740de8c05117221dc0988a7d06d62f52098c3390b0e014c2348313025e032c61582f10e2e1c6438e82130ec2271c3ec874d08461a3c09883730c8217742d582be882b0ce42c384690d2a02bc43b80cb18561c644e387d9084e298466e4407894e183420a840709330aa44464407867211a436880cb1856101c38c85e9138e2b3c35c441585d6101e0de82a91175006600c801101ca0a5a1e0c3c1078b289c47243c18002078c046436b89c217b435c427b98562acc36941e38a26078c154827b12250d3617b88fb0d2a0a0469c82cd0d6a1acc6bf84990b6e2e0213dc6d115ee21e427282ed00f61ae43488693170217b40de88ba83c71b4447a8af710ee13940de88b918d2249a0efc6b30d6a35fc2f084d10f71064617786b8801322e415e86950ade0fa46bf85e5001102be272889c801313445a340018012000433b4009989e00060468001001202bc58c866718f2228c2348b05095a12fc06888a5113e20f4340860d011a143c457833918a21c6441781910aae06a456386cb137e208c65e86e9046e1f1436e41a98f561e943af8823162e2a4c52b8cbd04ea09dc0e481ca8323228c457833918a220bc3c187af0ed6199c2348b05095a12fc25280d310e60344452889f107a1a04306808d083622c41af849d06d6350444a81a9115611d454f819106320c5c0bd818904bd064636b82f705fa247416f8b330cf617ac1f8806f078214ec1a681910016099455d41a9867211a451f8353035e1e8454484ff0ac104664e48144815f002400080af011a0a4418982b70cce31e2057c00900021fcc1488313038225b41c282b7015e162c0468ceb08d22c1425684bf03821a0404688610e2a100c08c8813162e07fc3c881a9152616a43628a31106e093c4e481d5063106a640e8829140627245858bfb180613fc3754119838211a4069888b10c22c1425282f705fa046448e87ab10520a1c55e8a93066617041c382df166635b43dc83f117bd02be3f9829103520704306896d015d06a602989470b021e8a06ac96908060352057c0d11346218405740d5878a0f241e389f4801300244ec88968013023400080090cc631e4000800901aa0c4c15b858b011a33ac2c5866301aa023436b867d11da100c1ae884511ce2394013887708d223842c586630aae1a0404686d70c1a106c4788587067206f434288b90352078c46e82630ec2280c58586c509fe17c42b4853d03be09ec13c81c308031b943718747058608cc5f241e38b0e0ce40de88b908d21a14201884511ce009c43b805311c21a0430682bd03c603bc07683bf139206845fd83191806077c07d854114fe12fc51543bf8f1620dc1b78441161506864e48bfb18061c140d0870283c70b7c04689eb0176078c3b5876d162a1c6c252810b02ea101a0f1c2df062e0c641268175080e1294293862a83bf1a04387880f0c861dac41784bf10460c5c49586c48353211c36b82f705fa247414382df166635b45a385eb07e2138c037862d078209941a6811f032200cc0a340d58b16198c04686d7055231e4675867d08ae243c06a8587120503561df840103c60d7448188bb05d20ce434284970cc61a04482884911fe242c20180d5123a098c5018b0b0d8a13fc2f8856d0ad206a429e865503be27143fc822b139209ec13c8bfb0dd6070c37244018d0212820f1c25503c6243a1dfc8fb121e24144248903004e06960de81a4801302340008009031f11fc1e68538828b0c640a2817509a630ba0a2c3f308fe165c36b8317063209340ba8a8f185d00261898145056e0efc0c78009121d06960d2887880130d7c4818911037a199404684750876125c43c8905109223fc0d280091239069606a88ba831f243c24e89031216244419c81bd00a61174201868106a6241447f88bb031e0dbc0d28b130f021e2c3c1891d140627240e18c0f1a82156a1dfc8fb121e2444482884912060dac45d802701aa21e20d2c9030672242c250833501a905161af80010a8a0aa447288f111e60dac45c849710ee239c42288e10cce023436b81a511da11d400481451239002623483390d0a014c1b5857b04c6280c58584f3192a14fc0e1800884c7014c3b48781103a2fec17d8c0306e62c9c65e83be80131a14340808d0a1e1d845018b0b0d8a350427985f9089610044f587f9018209e437080090f821d241fe820102b20b0a0a2ca9f108e0b7c02f8263053a0c2c1868451053209940408415065e0fe403580a50056087c1628144834b23c419c805308d215ec29f88e711c21a0420d840306a614541b78b130f021e2c4e88a030ff227240e18a511a8206942adcbfb13991516333835f011a1b5c17b82fd123a0aa4479884511ce23c4472846900a60dac45c854511da11d454f8263004e21da131c84716660b7c5a383f109c601bc298853b0a0e0a641038262804f11a4013454591e20ce42bd853f08360d4c28a836f035e) (ReplayFast.packedGroup 6 0x282c081442b867215545ad87e10fbe1f6c1f189c90f0e201418e836f0c3205ec2fb892287ff0ffc48a89e107fe1834286891704b610ac47d83170ed6274c337890e8857183428683ff122e243c317841703490ffe1548b070c1a143415489b504b60ffc68482fd062e1dac4e9842b15dd0ffe154860d0a1a18bc4da841707fe03fc1b6c36d11ad186e14c814c8c2f03cc4dd43ff84b6183428689b50cba269c50583fe8bbf12bc26085de8c230b8c170887482fb117c0be41018cd60402307c00d140d0ece23583b28b6311bc2d8417d8cbe05f2302cbbd1699177e22c8c8a8bbb11c435d45d188c233ca014c323005107fe16f81fe86630b8c198410188de04022e7c4a919ad16e634a8bf88b6319a42dc432585c60c922d5c65d194d0ca61948c068afb19845e542458cd609122b4c66b0c0907c633181f083a315fc0e843dd85be0f721cec6d5073907a617781e8842b0b8c10a456184ee3192101c203100513b617784ec82370b8c08d415f85c2057a2afc03d1521156e1438a7687ef01741fb45458cc229422a0c2d914d113c616f84f0879b1a543fa4041808235421dcc66d15cd076e33581da85430d8c6d0428385063452135c26b079900c61dc803084830904150453d85ba2e6229cc1c7134d149e33589ac818b031413b829287cf1a544e4831f04b6095c44f88950a2e0b8408782ce8747186430e83a307cd00a601482928a2f1d7c39882930266009428241d38c72074a286c00101d626d20e9c3a71931054e0c080cb020d03ae00089b10002145c075850d00021a0440e88291406272458586c50632054c2fb81d28a2f0c0417f80eb0002074c286c42b1525074e4bb886b129a20a44e4875f162e074c0e489a683a709d40e944d3976a2ec45cb43fb8312097418e439396be14fc67341ff80be21b46b682cd18b6081c10587f1053224e403683fa81ff095c556816881d703ac00084a311ed03ae00089b501d600044d8800101fe22d4340800112ce281c3b583c90be626f44e98b2717ee12b44a6886b03fe1e4207fc001116a00044a6886b12ee19fa075c001136a00044d88001116a0e4c12d868100020234287894d10d625dc4d3842b0b0a0ffc07580fe87ff25dc08143c180da1fc21c9c001136a00044d88001116a17d434080010afe105c1c98ba307810f0e5fd8ce3164d0f0647b88d71a120db657f8afa835f12fc2eb869e82af17d469e825b0339006618c86c502f606245dd400180020f0c4874001811a0064368800109a60f042cc82af18ee06bc0ab80d108d2242c56387ab0ebe2ebc48e81c7117617a42b741af811a006400083c10b3231dc15784d30836155c1b081af12060d3e2cc86d1069d06be19c846901a231443f287af0f062a0419c85790a7e23fc485835315d206bc2ac8a8906da17e42fe83a316550f06269801900020ffc1e082af02af0234368890308fe055a1e0c08d00020abc1e08c770b2624421e0c33918a220bc3b580d108d20a4448989051216160c56387ab0ebe2c5c1e0863b0c7e0c5c362860f15d10ffe046801909a600041ff83c30a1a31dc2ce89028a1b023400083c30a7e1b44481859d08fe19f4322850d123a1a341398baf0eaa280c3fc8bb3166d14360468507838e22ec2b782e10bca17b44cb86b487ff023400c84d307860ce4628882f0e321f9436889131766247405780d108d215e448988790bea071c56d8181117604342b783690b8217421a7c47f07e607f463c83790c8a296c693414f85da01ea06ac2b3083d00265cc8008803300041ff800118a6000400c8599011a134c0a78ceb011a000415781e501aa240c23f86d702af295448840d588d20ce462887af15022c14256868101aa034447f890b035228fa0a7c0010b32023467583c30aae00042cc808d0dae079420d8361029e11fc1a7414f94ca1a0406a814f12062c1425680d102ae2b1c01d88ff0351053e58284ad0d0203540e3895710b224ec19c814e89c7211c14c85070a0602045a383f909c614ea269c3c30002113615988da869f0fcc1bc81fd03e6016c1a740198002006468d43c3855e00020a7c1a90d9630543ad89bf1396208c56581c9029d006600c800107860ffe157890e878700041e18c52867b155430c8617067a097428643c380020abc1e1409582f602521e1c5cd0d022a4c40e88291046280c4e4875f0fb62bf41e086c5062e0c642fb861104ba05ec1eb88db039206dc4248cce87830bfc18088db109223fc58b81c9036e074e2828ccf03aa11320bcc9c90ebe0c5c18c825d04a605e20cec5770bea17343408a9307fe30cc40e825d04a60f0c4e88a0316821b1401d819d03a5006615980018032023400084d3112e145c4df876d0da21a7420d8515123a2e7c3698175078221ca28bc6d1175e247428ac021070d134e00c89d882632d7c5008adc80431a54170856f06d6179435a84d10cf5006604681310002063c368847f14aa0064010891d0943070420a4021811a000400c82910da204c423f8a55031e362c21682911b26096c34e85f50a2e07044a1896d0042243a00cc001011a04c40c7841b0032247404686d108fe29541b181df0552244c5d18910882b268c5d189a480331b4434a80af082a1ad43598d7f09a212840048281093a179400c41df91ea2e8c0ef449d8bde16dc24e44a1842617bc2db8135093b))))) (q (q (q (ReplayFast.packedGroup 6 0x245414382f704ae235c17082cf021e145c3f682cd03f21df404680db0052059c38c8022805311a422e896106aa265412289ad15b6269a011c25d0a6e032c0c08517106e1eac18086ef0f921c1438086fd04ae023428781d3021a041c0118bb9145a1b0c3888561095e0152011c0cb080628fc1d38029004601a418440db81ca00ac07f876b0eda271c38d80fd000218cc006865d139e1dcc44b88ef1856036a07ec02b06260aea072c02b030218340728001001a0b1c18f40098da20022072c9f91169036e60f8c76818f06044fc8bf1063d00ce4db8bc0805f16f40d5854c805700bc48a802b13c100be01582a9160d00ae015825b005e0234318865d12c6257447f8849120a2454486818d08ce00cc52989f112061dac3b6876f0ee2164423b835b138e1f6438d873f0ea61f4c48780478092345c59c8585060a1e6439a804718921552023c58506660dfc1bc804707a60944212403381fe00ac017890d122a1a740f6402f80560a4407f860d005e258c4ae891518ee16440f18902805f00ac0f2831300020ae2015c25b01fe183418982a9005618cc063802f133e1b6c4f8876b138e1dcc44881e9091100be06382a9005619744d6850901fe1a7420d80db005e1394683848910da0a640ee82ed04fe0a5c5978549040a06b2017c02b01fe0aa4284865d135a031c06d8d090c6a09fc0f2869d08362244566827b0ed225843b0835b08e6308c54381f9134e06f446b82eb05ae0a5c0728033005e03f411386ab012d03f6297837a81b721b413f825b0c1a0b7406d40c780560aa432e89ad0a1209fc07f860d08360c4c17b82fd05ca342434a812b0db616e4181402b83aa0234154825b03ca03fc34e841b062621b4015866b018e342434680fd0206224417684e51a0e05d414c831d03ba1da43b68a030e361b1c36284f30be205fc4b0820d98222b0a0bfc35b08e6091a081c2a903aa00ac06380fd1a121a34335808d159a09ec3b4896114060d6c23986c70d8a13cc2f887090896194c14f857281fb34243468557129a21b4435808d0a1e096c07f869d0836265422e8403020622442728d0702ea0a6418e822b0ed21dac3b687ad14061c6c39f86c70d8a13fc2f9817f138e253443589a707a2161460780fd19ca1cd4212417f88ba2c4c0858053009a157a081c45d0d1a096c0c08acd01962b243b4876b0eda03bc501872b138e1c6c17c86c70d8a05fc27e85df1776109c1d48138818f00ac154886d03aa023413f825b01fe183416e80c701b704ac186830b01020ddc18586950cd604bc0c0831d0eda1c6c615896106b611cc6118a9f02d6036c35986b709c2147c49c87090a8e16ec10640db8d2a05942db89390bda3164277820e818f03fc16e82a910da0754046899501b60c34185808101060ddc07f82dd0d2a11740c0825b063a1db438d80c718561dbc3a9876b0fb2271c3b48a0301962b2407780ed080625dc4a6886b011a143c07f89a702ee0e9c2c28305094a177c25786b70bee0ca42e0833c81b70aa44ca845d01fe0b7434a802b0cd6155c4bb894d10d60754046827f04b6106c69c82cd082602dc0fc88910546060406581cd063a2b244d3876f01de105c11c83b480570aa412d89ad00562d9c684402b855226b443681d5011a00ac21d80db061a0c2c040808301fe0b744bb894d10da21ac28789a7037a235c081889115fe139414c8c12820715fc2fa825b0302105c18e87690ede16ac3a983550eea0e8a06dc0db01fd00ae07f82dd055226b443681d5011a2654015830d0616020408183779122139414c83771122235c57f8c12820711742bf825b0302032c18e8ac9170a1da422085aa80570d8407f82a9011a0794306859f020600aa0eac2fd1a120df417b808d055203fc09583fe82db2fac212873703a904ae16e827f0d2a34e44d3812b112213946b686b70e8a24e427681228257269c4bb894d10d619ac097841712c20d6c2398c23153e04ac07a816d0e11105e065858508d20ce461587190366070c4e387d9084633742028bdc87ff0df433580ff04fe106c17b8d39016e0a8c0e682dd011a0aa44ca841311220aa44bb894d10d60df42ab82ff060209fc4d383ff0769104e69c80b719620b7413f8695059a19ac62d8d6d165e07fc20c43b588ba06041da86f7018e104a1dac0cb0b0a100c22e825b0f561edc40683a708420c1425783b514561c7402686f28827032c22e86f702a605fc0d989cc87ff1614201845d04b6014c19c81ef0e8627121bec2fd1a1203fc17b837d01b70aa416e869503ca19b40f080f301ea34e413f89a7037a235c3c78b310a9a1fc414b809301b6104a1bec10303ca0d84154860d0b3e0df21dac403179e0e9c269855f08850df607f82f7011a0aa4015c2dd0d2a34e44d38961037a235c3c782d715f602d43f8803300560df4295837e82070aa44d684690b12014c1548995134e2b741a98339163d03fe306850d001a0ffc47b88db02b6183428683ff001a23e412d80ff1a120bf418b876b13a619bc47840ff87fe1834286800d0c5e23e420b8877020603fc45c82df00be273c32e88f3108e236c47b841b11e217342158c1f11ca11dc1ad8c2316f61f5403f805907020dfc1fa80a100660ed2215c58504b6197c32e863108d2014c21541038c1a143400683ff11e21834286825b001a0ffc47388f90cba) (q (ReplayFast.packedGroup 6 0x21e40de8ce11175081605e89131222039c130890b15d6243209dc58700a600ec34081ed0cce04ec2388205055221dc47981bd1172090c13a88ef06a211ac49288f5047a2f6c3b5876d13a61e1411c86a08487103402284df1442326c0c180d706560d2c61c805f197108f607382f705fa34241d2805f142a1772102c4710cce10340228053025e02f4154884511c2239c47988f501ce23bc2358a4b02ff31b4028413b807607b4102823d04a2118c32f835d0cce161c02982a911ce211c43b88f3037a070c0d988b902fe162c55080e7142a23bc0c684f919820bdc17e82ff1a120a1c16f8d6d168e17ac03787411576215c164824d02962be405d813b139905fe47388450b0e079434088f5058e17343f58adf15260f8c414817f1a8908f615488e0840b02f4097825108c60aa4081c8f511e6039c47784f91495039e23d8102817b173407389f8807707b42ab835f007606b405e8902835b11c433280f6817b06f448288ff017a242c46d8849117621e407e82e9121a11ec57640bd8cba1a044858849058900ee5ba81ed0366070c333855706be19742bd8157037a014c01d8471081a28346308275008a03a407980f50552211447088e7117223d413286d7017a21dc26f8c9b03061f541a581ad0722081427140bd881a11c4340812f017a20a412386a2817b06044e486f7017a0612028c1810d0232fc57c810b04b21c644e982430d4100ee0f6857b0cba08f4130827104a22dc41a984f9198200e401d8050847b014c32e857b02ae14fc340841b0a1e11ec154884511c2239c47a88ed0dae118c1a982c510ee137c14f86a10d46154c2eb836f047a1e0214fc3530af6208c14f878502ea30341b842c586a6118c0d981c303020a7c3508cbd045e154c2eb8791187a1ecc37280ed088d0a7e40e882913a227245c8854484eb11c42068c6116f20e3c2498c4280770c8c3d98af2807300e401d857c81fb197407e893084e30f244b48c8512d5098623584631319094615488ec848f1294341818301c5090e65e822f0bae332a11ec65d0f5a274411a85590bf2131a11ac48b0812110a0f6c1ed001a000411a874a8473154c1b74235801a0004173422b87e2088e2f58bde83db07b420f82b303db07740f686310c66088c475884511c2239c47888f911ca225c477805308d20ce42c384b5031a119459187ab0f4e1e941ea86f713961f3c69580490aaa2ce40608cec8447075462682a9043f285c486420f8bb2305a0eec1dd0dae07b432e81ff139e19c447941ff8dae0aa44b1867112b907760ee800516fd07b600081dd91d60756154890883a727cc0028978838b133c26d41ad80620d2c1db8222834717b42f28bf31271030e340800d158a20a441b8a930d4608bc36283ab0b521e4406189bf0eda259c4a985da833b1b042ac41938dce1ae20bfc2ff046905f62fa868113a21f9c40088310c3218745d085c50ba60f8c595416789ba270402185c10ca6103430c835d1651055626e86d119222a9c42f8a5b0c0e2702095c25504b22b8208ec2730a7e003440e876113a2280c3fc82bf0a8a350420581c90346286a08dc69705a9040e36b887c81ff10341cf866518ee252c65540fd88be0142072c2df0c9e2a5c051405185fe16041a98c8500a217e425c817c80a30d4c64285cf0bf2332c0288ad119b1036e64884dd0daa347c42f89c0818b19740ce40478cce149a015c3ab0e51008e36286c70a020e242d785ad07fa2a1c2018764800b00ac0068001018a008c684886b12ee2ebc5cf868d06ce09cc3aa818102f61d845018a8705820be436286c7091e02542f98004805700ac47b88db055e00ac47b80010cba23cc4e78631108a239c47080c50c1a0b1c44b80db11de063423386bd13e2307c472876b0eda1dbc3b8847706b6271c3ec871b0e7e1d4c3e9804711e1036e015889711ee000432e89cf01fe183463b81e3183d0316011893e805319ac0ec82a2804700ac014800d11ee236c1578029001a00ac07f8695004621dc47b82e300f623bc32e88f311b6273c30688970d7a239423b849b11e20a740de8215117100a6011802b01fe0c4c046800111ee2244062802900ff14e446b402989ca0b8c436869500be00a406d87f100da01fc133826101020a6408f814881b721b4147812118b60b4c121820b05320c440a483dd02e601bc68c893880ff0b8c436806d02be087c11482070bda0a6408d893880531394171886d0d2a01fc014819300d6099c0a482c510d1031600080fc80d3071c46b402985c60a1c6b6869518b621b403f805f03fe2cc4133802880ab0b8c1438d6d0d2a316c126825711ae017c0ff8b3100531fc440f823c804b05540558a2c8047036c065802b01fe106c1898029001a001c000886b129a25dc01187690ed6280c4de89c70526031431d864104ea24540128a8516be1b144d685f3134e172c0e489610c4209144ca845d09fa2fa2012c02b01b600a406580230ed626f414982750c7e18ec13880c50e562724006800112ee2534435818101fe1a5415e82f700aa235c17082cd059e07e40878133026e009426084af0c421e5c4d385f30b861c2a02ac301018a032c0c081c50e4a14dc0318133027212bc08e402383020c6406d802b00460034014c41f11ed008e0c08c9d063e0004435897704ba14dc065802b11ee25340c080ff0d2a) (ReplayFast.packedGroup 6 0x222c26f817f1442326c0c180bb069606e4468824300be342420a8b9d0dae05d461f408b88e2243c4b6894310c2199420680450d02003414882f705fa342459080dd11162b14414883715261a8c11783ab094a1a0c0c180e3014e0ee45db84f3167a1e42005c1ed00da11c4332840d008a00ec3408313001606b4481890511fe21241af808b1132252c33e82c9121a1b640c6846b02e221e4183808f02de0c62183c2f711f60c1c1d2805f1ade1772164c8991296212447f89050d02003413589130b9a0cf454981c9036e20744148a030ebe091c0e586c510f217c46a9817e848f0c0417f8cce81170a4418981e5056d002e0f6806d08e2199420680450d0200ec0e0808b00160abc452883d113e228c4568bdb011e05be3b5804b137a274c5c7884c801707b401d806d01160704332840d08e21a04006800b0d8e13cc630835f055e20f444f8387048621cc22c81ca8017071c3408837105e27243af89d306322134549818104e617340058d08811707042388665081a0bdc17e8d09050e05bc157808b11460634235817110e60e1c599805f05be17746b684e90cf505c606484bd197632ca0b7c171065605bc15788a482df06dc0e481c702de0d9c005416f836e07240b78367062105be064818108e2071c17f83010cca155c062835f1a262834074809b807a1dac38c831f020a013c12f403d836e07240e3803c811f0034123406d80da023c40a890e811f01b401d81ed013605bc481800d04c20dec04782c90645023e006826106f61a0418082ff11fe2124485890d031a13e450884b9095207240db808e82df240c0e381c9036e05bc485803711fe24140e38899109222ec48981cb06ee137c43c437788f61b5c2cc82690cfa1924218818306960ebc2f5862c82df11ec34082f706020bfc47d890511fe2124425890b1176037443c81810192047448880e71226173419e8a9313be337a08ec4630a7e0d4c2bc8377009e067204dc06d007604740b8800d04c207240db837b013605bc191c1b70392071c340800d127621644c68bdb19821dac27b89d31526353465e88c681370034130837b01360cac191437b8d022bf44b58835031a2402191c2ff06021a04006808b031a13e401c8a11097212a4047c323197a171c414882715521d7c3e9808f199d0c8e3c88ccb0a0a1b9402780bf15e905be07e808a823b01b401d81ed02e2026c0068463039206dc1bd8037062214fc1a98579064607240db803706220d4c29f832b1a26071c231850f0d02003420d81cb00163424139811d15261a8c65e85d7187a131c38787af0469002e23d800b0dae0abc41f88950ae2037426f830d06160a640b78080839706dc0e481c70302032418c876b007b26f44e98293152632f41178277039500de2318681001a17342c1833d152620744148823140627243af87850fb6116436286c7062e0f5c2fb861309fe333c01e803706e10dee0db81c9038e118c23d82f705fa34241b38d1306220cac29f83530af20abc41f889501ba15c40c080c9033a22940278376833b00340868af50e2e19043d689d1033a110a1bbc2ff139a14dc282875686cf0bfc1808681001a17342c18a93103a20a44118a030ebe1f6c57e83d7067a344c667433d84ba0f8c65b432b855e227a191c3c9078e1e242ac43119a62039c3ac400b91aa223c26f800a8613242c164c90d01fb0034498406d80761a0400681ed00da21844a1896d12b6263c23182c91332063407e84f907663304508830105fe12e42548309037e06c46678cd907c2284a184c4f90d0200343aa89bf1406208c61a82370b522a4a164c95b08c625b44a188610d02003420d850f08f60b24061888b09be0c244d180e7134a183c4b385f30ed21dac50189d30d8e2a4c35184fd0ba6131a184c46300a60794340800d052216041a983db085a1b5c184868107b60d4c2c081b1037e118c029800d063232fc3b4876b0eda03bc50189bd13a61e1436286c71a82333c54983710bf213f41ec86fa861305d429a853b09e60f4c5858b5906e10b2623d805310c625b44a1886103ca0bdc17e8d09037e0e1c06e888b030203240868af5040b1c6c282876d0309037605182c880db070401d4039979228cc224401d89f200e4102400b85be017c184864f082217fc00e800b01ba01b430d43098866060c06b801c860711ac029871b0f0a34ac511836e807700ec48b8bad007700ec28942c980be05fa162c1831a5d0a7e12d894115a227c2138c3b704a30824113423d88e2017c333840d008a05fc2ee8b31142908e62c385cd04b60f7c1c6420580a6118427c818d0cbe1a042bd8353190a17e42fe81d107aa0f841028ccb145603bc2e8420589ea12a437841d18a3631bc1b8417f89be28840bec4310306035c195413b86a615ec340825b03a205f456d403b827600ec226889882e30abc451415b830221ca09dc03b0552056a01dc3c50076079434081ed062604ec1028471081a19940d6804506be08e411e82b702fe05c2123c46b031a33046368cbe82e30794489890d10f2162c10780df117605c421a82e90bc6342c0188241044d05fe0298681120a23fc424890d08d605fc441423988e21034135823911b633a443c4239817a244a102c95d040a08e40de890b11b6243443c88bb09f2037c57d88fb198108f63408925121908e6102847b11b6))) (q (q (ReplayFast.packedGroup 6 0x26d44bb8587067221ac4a6868504c6280c20d805305fa1a044ca8509090a100c58586c5125a13cc27f84a5097e00dc0ba853307a60dcc3c5878313921f644e98c03151a0f0a01bc2fd063232fc4e483be804f11a419c868500a6161c340865d0376350458585d70b8e1e643e08095063232fc4e483bf02ba0ff2001c00b122a000c0f2800b134e26d44b0897710d6253415388f7004e19b401b81cb1122026c4d6804b131211b40e3824311ad012e4a6886b12ee26d40f281cb11220034075804b00d1026e4a6886b12ee07940e5889108760034436857902ae071c4d888d700be012c4c48d6108da05fa025c46906722c1462884a50ed62a7403540378016269c0018027054e23dc0068287136a258417b81c711ae00dc4d68029077a03a407987f10096224416f812118ae14344c4846d0475012e00f894d10d625dc0e382ff060207940c080c9036e00f43b58719063e0414027824704be26fc2e68ccc806f002c4a6886b12ee26d44d38003054e23dc0e388d705ee009c336843b03ca25842ab835f006e26246b0846d08a203a4079804b1122017c3938120809700342bc8157038e0bfc18081810192026a01bc00d134e15e40ab89b1129a21ac4bb81c711ae1a042348339160a034406981bb18a21a1425284bf1122171c38c806b199605d45f7402780160a9c47b81e5136a25844bb886b129a26541ae80271312012c0e5889109be035c4d681c711ae04744d881c9036e00da08ec1d910da163c035856d0c060a6206bc94d10d625dc0f28995004e262402581cb1122137c006886d0af2055c4d881c711ae0b7c03582990616315c090406b80be0b7c134886d023a0484186830b01020fe4035805701ae0522090c2df050e2ccc6b68938823b0b7c62b40d782421fc2025c94d10d625dc0f28995004e2624231828710da0bdc0e388d7009626b401480e9016e035c44882df09be2ccc6b682cb1272081c037849081af06040648107007a1c62025c94d10d625dc0e388d705ee0034143857902ae26c4025889105be2ccc6b68c57127101463f880d71a9d012e1a985790a7e118c0c080c9033a012c0db811c804f118c19c8403157a1a140d4400380162d0c00588b51506002c45a89a7136a014461d88d7050e000c21d896110da009c4c48d6108da0e8c16c83190ed6274c5498b270b82129464d82c500620942028c00b0626014415d40ef937a05c2028c2f7050e000c21d800b12c222d44d389b510da01444d6802713123584236836f136206f446b82d9074a071464d82c5030600c4138834a804f25dc435802706ed014600589b5050e19b421d896110da25dc4358557037a0d7c46b82d916620db409780271312358423681c508a20b1407982091555000e00588b506260ae40058961136a269c19a898901de000c5418c3b050e0e8c4ca850908c6014c2c38319197e1dac4e489d3077e154c5494003934e2a0c4bb886b129a000c3b4881d17f6295c65e8a930bae01446654003850e093c1b78047132a118c28480530f5a04ec5018681129a000c3b5876d13a61c6c52b8cbd1526042c2eb8441046e0146117836c8007280c14882ff06020af4340897710d625345fd831f0a6e01d412a87fd06da01440768441087e068436180030a0209f441641a185fe0c0403a87fd14061a0407689cd088210fc2a186c30ff214040d0882919790dbe05e889105b6278a09dc287132a1424287897710d6253409d824f837a0e8a09dc2ff06020bdc23180530b0e1a0411a813b0ed61db44e9871b0e7e1e145498beb06e217341d5413b8d02161c0298463046a2fec18f825b027508d619b85d706de3084350413b85fe0c041bd83710f06274c65e8b27046a332a077c00b12c2269c4ca846300a6161c28789b512ee21ac4a6813b06a60df41d487170ed21e041b78371066e03bc0bd818918060dea077c10b063a03bc12783ab84b20dea1d4c00b1506002c4ca8961136a269c287837d0a12280c58584fd0a7e0d4c2c389d10ab217e42a281cf037a0cd44c4828712ee21ac1d1833b88c6014c2c38319197e2724076833b077d0e8e46b838d83020e2668a889086fb26541a9886b129a04ec231850900a6161c4bb830105fe0df43b4878106de0dc419b8bfb06f50df61a9853f0b0e1eb44e885450ab2073c36085f908861024205833b06de1e0c3ec85550bae070c61e437b8dda1e6c1f54335932a26d434081c1067223dc19a8377837a0db21b3c0fd12150cf606484cd19650cae472846b11dd00ae0ac8273001a1a043b4891f00550986130895904c211844ab43238ed21dac50189bd13a61b140b885f919b50c46029816e860f11ec206866518c233dc4a24159830203245ce402b84e60bf400686810ed21dac3b08a03137a274c1608b0b13ba2a4c3438159091e02fc01542c980da22ea102c4f318c107b60068326837f00340d6c0010e5d05f64e4875f0c1105c65db80bf196905be0c080c915ea04340df820481bb2574000890881872424047c005122500ee47589cf0001002e0058c550076002c5d4408b82fa10ca036c2f705fa0374684400b8016243c40a803b03da01b4238800b121e256c332840d008a014c045899916ba023c17b82fd1a120a1c5908b3300be0b7c2ee8d6d09d21ee2045c03b03da01b4238800b121e25b44a188610cca1034022808b0186) (ReplayFast.packedGroup 6 0x44ba88a880830aa406e400980060bf40048d08803f0d7c67740098d2a0024159801f0cca0084238840d02760abc48788db01ee24341af88a11926244c07a88791206071c45d818d109223fc48282ff060211ac0e481b700820c7c24a824d0a6e057c3728a71014e0cb2020c0c90ed61db44de871b17de337a010c1bf083d007e004801f055e240a00fc2f700120acc010841f0d2a0bfc180869d008204bc1718c5b00f602b4130890f120a23fc424890b111a243400a818d09f21fbc656801f0fae27243af84950b65010600482b30042107c34a82ff0602021c020804f055e35c445d82e11179010634a847b09ba04ec35a8649055e0b8433e890b10f222ec2cc846303020104489408780120acc20f82ff06021b3c68d86d1009f013c5c58261055e243c48288ff1092242c48684f90215010612b831f11861db438d8040809f0abc43c40418192043408381c7036a013c4a1896d139a263a010c2b3139e06b2004c021010e033c010808705fe0bdc33280d708e20c4c0a386cf01ea10340048b1b008103d620680450d2a13ac1a482e301161adc08e8c9a80830c4c0a3869508e2103409d8041026a03d20a3c69508e2103409d86650cfa0adc143827513fe158c1af40f58d9e10b2020c69508e2103409d86650876226444a828704ea0b843c789ff059e0d7c2b3849f0aae26441dc80f51546010209ac25b026904ee3688594826b2e2c18f876d038215c438d8999019234aa08ec28d0a96327a004c69511b6225c47888e7108a02a414380530b0e22e429e89ff0f1e08545228b310a9a21dc47a82c70aae27e43b6871b0e7e05b4004832a81af035c075c00d000218da06bc69511d602a400288b90a7a291447a408785ee0aa469c8087109627f436886cf0cf2127c047883b081a2422060c8ad116611ec26e89c10086179c2f0848c810f0aa416e834c80430bfc18082fd05ee021c0608021019f228c04cc7f311c900864e78695019e026401082e3064a01ec056890d1132242c27c83b280430084235818d0d2a035c27c803901d622bc452889f10e622541708a451166042e65687d713921d7c078c49519bd03ae235869501d60ecc308876681af22ac07588868043035c231802101d603c2056c667042a02b2010c8ad112a1b4401040eb80a603aa078c69510ea22240fb86d108f61652075c1c110c2250c4b6816e81af23344c682e10da213741f44099939e00044bf84630131033e34a88db112e23c445c853d0cce0a1c0298587042a2914167887711ea0b1c05b89f904960a8a060c087163602a2056c2870d2a13ac17183cd0d6e0b3405b874518b20a8a054c135112d02660008313115223ac42a8965126e014c0b78327110a1b44057408785520b7444c890312160d3423186d10d9e2afc489818d09f20e5a028cb5f1a82097a01bc05f05be05341ee83c0803b267c50b8086801712b42028a7e8007002c48a801d03ca002c4da89a712ee21ac4a68003015a3422001c01d03ca002c001899f031a26d44d3868112ee21ac4a68037054e23dc00681c7063233043b584f713a6353465e8a05152500de143801d00162584001899f08d606344d389b506260bdc01b82a711ee003419381c7081a235c028889100be0b7c090806f09d2226c30b814b029a1fc408f81990132351a028c66d13420cf427980e908aa00a41af403785ee007400589610006267c23589b5134e2654284848715d60a9c046889111ee26240e388d7004f009c090401d80160c4c15c800b12c222d40298003133e11ac0c689b5134e1a044bb894d003a342417e8037030e2f6c65f843b0ed21dac3b687611406274c38d8d4d15262c9c69587130bae12a40548a191a2203c200ec00b136a269c001899f116a258400e8051030e22441438681041e235c4bb886b129a30c45ed89890ed626f44e98d4d02e2345447b40518cda10ec14388b512ee21ac4a682ff06020bdc029858708d60634028876b0eda274c38d873f185209645f5405185fe0c04029846b031a336453c8c290e2620a437b8d2b1572042a00ec00b136a269c001899f0d02083c46b896108d606344bb894d132a142424384f9003a2bac0468239135a22444c489b1074a009c0908939061a103c26b850b0995009e02f84e900de08ec028400380162454005894d10d625dc4da89a70006342401381e5015b02b415388f6815b0bf4340800d005609cc0e38b9b05f60c5c0c4809b0b9a094c54981c9036e3404414409b84be08c411687630d89012e20186810ed21dac3b08a03138e274c6078b0b0d8a28fc52b84ff0182033c2004027801622d454189150016000c68482fd134e26d461d88d712c2014c436827f004e26241c683190ed61db44e9871b164e129401b866d081a11b464d818308660b141a580bb071e0e44082869b01d21964506854906bd00de4bb886b132a1424231805305fa1a0418c8cbf0ed21dac50189d3161632f4593848b087a303c19d40278016000c68482fd134e26d461d88d712c2014c2c3850f0d0225dc435894d08d209ec19c88910d0a0ba413187611406009c01b843b009605d40bd8189013618d431982c1125a043c0a884a5028e02ec4f5409b8d022c2c36283fd0f861f143be82d106b217ec11a86e880970c6465f876b02a2274c0e182c1035e32f40568279138500de005896108d2)) (q (ReplayFast.packedGroup 6 0x26c447b839d05d6048a004c00300220084047809908e20abc677835f1142252c0218665081a011400480af1a121a3446d800d121a2f6c3b48a030d8a01ec2f884eb1aa6022a057c0f511b6243403dc903121e241447f8849122621e423583df00f5026623882af01fd023e021802100220024001808f01323424157868d121a2dcc5ed40998836026436782af0406029e46d890b121a057443c409984c20abc4818913055e273c300890d031a0f7c27c8cad156e1f2c3eb8ca50f5a280c54589c9184e11640a088db121e0fec31c8d2902a1023e02180210022002400186d108f60abc053808f1a1202642cc867d0c92191409d40a78cc6164c33e40998d1a240c489890b121e04c4488408f855e1b44043c69511b6141c487402180220084021c2b30021007e00089d9001a225a00dc00501320002008c0110012000c189801f0036010c44b800d064e11c404780110006002400f801b0626010c44b800d064e11c445788a3115a11ac0c6889f107a229433288b307be01ec439872d01ea02ec580407b801a0634064817907da32a40e487d7106e13dc31d8505137229b43624043803e276200dc3130da211d44ec8897001a000400d88a8803f0044001831300f6010c00f808708e2023e45082b706be09d2043c01f008601ec30680030626023c42e818d01ae342404380a191d600340aa408784f62e7c08e401f8086000c03d8011010e11c445082a9003d021e03d8003010e342451381d50c1a09ec154888d05da21e2043c69505ba29141548b828087000c03d86cf0c1a0044004831308ea021c04c800112ea006e00d80428133003432e8c74811f23944aa800d0001021e001801100f611d436781ff014e021a03dc0110012000c03d808f085a028404c8471015e1cb405d8c7b10b9023e6c3808f144e11c44058b8b081a199402980c1133a223c2358bcd197e1db407485230605030655f829f05520d4467740af9716096c18e87710fa602bc235829f195a0d4410240af826a23ba050cd87014202bc1b2408f9b0e028405789870552023a057c00504b6260c42a8937130227c40c6846b07be2b4c3b78c4104de0cdc2a9875309f613dc54a8bba80f7004400183130da211d403d80af0182010e206839f1a421374021818308620e4455883b700620ebc10886b8818325d405082f103c502be23a86d10552030c053c40d073e348426e8431052a287a03dc6d1062601ec0a380d681432554002895e80f71b44057869505ba0aa463886b51afe1acc04784d1100e179424e40118012000c03d8d09014e033c05389cf0002028400888ab11520684367860d0a1e11ec26e80c10d221a4c09e867a8023028405380110c1a05bc0c68b8b11de2c340dc88ce82df05bc5cd8769140607044c78b8d133105be47688ef14920476054811c82ab0c9c475413d87e23204558401180a60284367860d014e273c000868d12ea11ec26e816708c600440ba81810a6a13cc3638837139222fc08e8571038223444648190823b301443b40a1814e0284130842d023a22ac45683df09f20fb208ec167023a2da43b48a03171a348a050c0a7139e000434686d10142225c45488b308f6137408581750a6a13cc363883713921d7c4db89dd112a02ec0aa410b88f62e7405d8155070d028605389cf00a6042c0b38463085a137423d86d10d1a096c05081750a6a13cc363813d106d059e4c781c111d9042e4e7800112e9029e51380a70216059c0b788ab034322b40cec18d171a2c0c41b416f82de183409782ed093105be154816f10f22924486416f8d9e2ddc175814f148a139c26a87c682cf042c1308167115622cc45684f9171a06341dd41678216029c0b3816d81be0bb427582970ca2195c35a86790865059e3468b8b02ce0c743b48a03055205020b3c25b0642264c524888e829f0bac5a9410b814e053c154895d1132014c08588790302059c008c68d0632137423d86d10ed21db4501871b0d8e043427980bb0a622a9c648885f07e20d2c4e085e10021053e23d814f0c9e33a2085c2a90216059e231890a82171a34489805312ba096c050818110f1028626e847b0da20c743b4876d14061c6c363810d09e602ec29a8531154e0ebc05083ca814f059c05382610902042c4508907010d042e0e980f7000222a44bf810b1301059e4f4800112a903de0e98001130d029e05381ff010d029e0e980878002075203dc04f00f6029c367841b0406183434a808701ee22ac060887302bb13e40648bcd15e232a207bc69501ee291459040f785c22c82043c695010e35fc35986b50bc213545a340a7809e01ec00d8261019e10b44e786950542029c07b88af114a227c44b88ab115a13e40c683df156e32b46138d290f961f5c3d68a031392299c1fd863902a311140db89cc81ef0a8407b84eb0d6e170408e825b03820c6c4cc411d91da23bc085c4f9031a310207bc25b17160c743b887d3026a23b46ac88ee814f0b841c38087815214f200dc6950da211ec26e80af138231c409d82e10c921044207867d010e179c2f0839b061e004400d8732810f15d42d080a7010e23944ad81c71189029e4598b6b11e9021e34a80870a2a225a043c05304b60c5c3b6876f0e7e1d4c0f781cd02cd01ee027869505ba31c41548261121e2264481890b121a063427c8c41037a22f2027c041139e) (ReplayFast.packedGroup 6 0x262c03f8987031e000a03fc033001a0004287874b0d0224dc4b28855001a019c4148837152605a45938cc50ba6232c03d8885098e0b7c2458b871a1101ee66289f9045e1dac077879080d31a040068001126e259442a872110521d2c033c9c902fa259a019c00308fe0c4c0ee80330da21374033806911ea0fcc0c7826b18f224641fb864914ba050c50e406983ba000c01986d11236019c47988f108fe17d42bb841f0c1a000c1b1889703be342417082e30a7a21dc1a08c63018d019e0ee800300661b4448d82b305520b7417580111a12244c488806197462fc45b3403383ba00cc02ac00300aa23d420f818e80ab23e4001847f083e1a044788721105227243068847112e0b1c4fc831710ee01b4527403380060044019845a808706cc1008ad4806700cc0218d09189a0acc02a40578d1a1da43b58a0313a62ecc39089a280ab1a3417e805500ae096c18b876b13a61c8446882e91115015e43982e91129015634686d30ed6274c39084a68067010c68482fd0006004415980331366269461d88b28067095c019831680870b6c51e82d9000600440c080430172234446a80bd1911010e001801108b60acc12b831f00671dac4e98169135206f445b40098012000a018c03110ee0b7c45c403185b60b6443a40118566063a004c8eb11b6001400088f50cba273c47982af0ac9000e004894d10d625dc4b0803311ee003402b8d0905fa1a341398003133e06342358bdb0ed21db43b8876114061c6c3e982c1150e04b436286c71a5201542d7823309ee2d8c28e819f0dc61b9425d8790800700240018061008600441cf80bb081a13742368431006623dc02b8d0904e61a3417e803102b20a4c5ce88910eaa05d437c814880af000c030841b0086002401988f7002225844bb886b129a1a74189869500ce267c235805711ae29d439e831100120c4c001801100860184033805711ae1a5453a813f0bca15bc36d820b116a09a41104057801200cc02b40678d2a103426e846d0d6e10c41db8d2080c3010c004803311ee0034001831313120c9c002839d1361015605f80ab020d010e004803311ee010c6848055134d015e29c88f680870024001803311ee0b8403f40338066018400480570626269c021889101be2f1a021c31300060024008804300ae01844cf818d116a25840de88d700ce3424369876d0e36304468e40678d2a0a0453a84d5027e13ac2f2820b0ade0b4c0b586db016a0e9415c835f051501860048057008625844c4808d0c6624544d3827f116a267c235818d06260ce44e286f70419010e004805700060e744d880051312004421d8d6108da33a444884dd086221b41628d2100620e441db86b70c9a191434a8d0905fa2b343b48a0316fa26b402188d7044e08a40d3823f0ad607d42d240438012010c4d340578012269c004800305d6235c021c1bd09b1006617e819c802300244ca8019133e06345848009132a00644cf84f90a120c4c02188f7064e00444d3896108c6000c34e819b00ae01844d881c711ae191c134815f027d01864cf83df07d9015e001800912c226544d3804311ee00644cf819b0d2a1424189832700221a7417b8915050e0b3c05b8029135a355402b8a4711ad015e00489a7008600860e388f6803300244d3804311ee14244ca896112ee21ac4a680030d3a143c0108d0905fa1a341398061073a26c40e380190ed21dac3b08a03137a0afc17c86c513ba17cc05f80cd036e2aba00cc1c702b2015c139868d05fa118c1fd82fb062e094c38287010ef607240db8ccf139a1b8403387550eba26fc05f840b0162045c3d68a03156a04243fc8447003213242a7855106d20eb2030c009134e010c47b802100aa342202bc4030c462eba02ac00900060564448805385de01a2010c009122a00244b089a700062654008804311ee014c4c4807b073a26c434a84dd0d6e1ad4436897710d625341438021038e235c0d185e50bda17fc296852b0a4224e43fd81270252043c09280811122099c0c080c902f20c643f6876b15ba1cac4d6804702660ef45df806100ad0086143800912c2269c00189950022010c47b8053131201ec1ce89b10b061a5426e86b70b8225dc435894d05ee0c0417f82cf016e00a44d68add00421fb402a825d0ebe337c448407b800600240cd40538012000c00289b10daa071c46b82690bd20b841b5815f0325010e00880338012128a008c009116a2a0c0048033133e063424380030a12004420d88b5134e265434e831313ee010c6848a49037a224439e88d701be1ef2021c009116a00cc4cf8003031a26544fb8509002213e402189b1134e1a740de88d70c8e17a409f83a509f2269c4b088b50b0e014c231886d135a168c1a98c85122a07442f883d30c4e2cc418682648087002445a83b312c100ce00180090a12004445a89a709ba00cc36a8a83029e048a019c0431a121a3417e80030012142400884dd134e258445a858700a60d744ca89b10b4a096c09881c1135a23dc03d8953159a0c7446b8891006605d41c680df029a00c4408407b8ed21db4501873f0d8a30040f74043801222d454180030d2a0024284801109ba269c4b088b50b0e0d744ca831305ba0a041ce86b7136216942e0825b004224544d6886d008e076c0708bc680432b742fa87e28023002445a89a700062624002808d0382)))) (q (q (ReplayFast.packedGroup 6 0x143c1c281c1018221844318067105220dc5498cc5164e05a42e988d100f6131c445848b00da2c2a009c37f06f2027401f85290025015e02089cf001201840008003031e03dc03489828083000c020847d00220aa448b8899121e1a044ae890d1096242c0c6846109f2083c00c8aeb1982284445d8d0910f20bdc252828301460b12019c6530a920b12008c2a91132245c00180111226096c01988fb062e1dac4e98cfb121d00ce48780bd034900c60018313006600c403f866508ee015c2ce82af05662b6400d86a90d5a02843418c9b081a33bc05d834706b624340c688db16020b8c0718017051e02d40598659089e15341cc85bd079e05cc16a40578626025c15b8003006201fc3328097062600cc23b801b014202e402b80af1a120bf4346842d17b61da45018bb301ae003436384f313da0d6c4d181c11161035e1b188f3183e0402057c40d00060a1c4ff85691b16101c478853d11e623d42ea8c6303ad015e02b8097800601fc332803100660b7468482fd0d1a02bc1548bdb0ed2280c04b8cef06b6258c36289110bea244c05cc6cf14d5025e1548313006600c4176819705ba01fc34e8003012e1ab464680c2815f0c4c019803105da065c16e8d09000601fc34e88ad015e2b6435682950d06341a057c5970b222c3c4cd407f806200cc057807f11b6243448580191a1221fc487407f856601fa057c2af00fd02a600c8d0880ff00c403f80a911b602bc44c80b91a12006438a40b985c23112057c033121902a6018803305ba3424054890c80ff01fc1548057006202bc45588af0032071c68482e1112902be2038d090032059a03fc2a900ae00c444b88ed11e2006468481bd0a79015e019885d115900ee18989cf064e00ea00fc01f115100c60188c53006200cc15782b3121a06340f288db121e241402b8d0900562e6a02bc8ff1092241402b81cb0171015e47f8849120a063418082ff038e22ec16f80cf10f100c6018867700620a44001803300fe0c4c02b80af056e03562c88100815f00cc0188d25015e229441e889f115e03545ed81cb038e00ac4398a431129035644f883d114a063417e830105fe071c684889505be21cc067ccb3019220a40e481b713921d7c3988ccf19fe021452040af8d0200340e08861128625b45ae89a3015e0c8c5ed40af85fa342416f808f8372234202bcd2500ae22bc455801908c2071c6848aeb112a0b7c43940579a4a07044c78b5d0032342416f83868063313c01880030066015c340808f11e2225c47788f5041e323405788ec8063313c01983130db201fc04788f1112e0adc01988ef0d02083c05788ed081a238442288e70006165c23e8667020223cc32e803117b633043b4876b0eda13cc27d8a0313a61c6c2278d41164e30a40748511031500c62bd853f0cba1a0410780af00060d8c17e8d09006232cc40e882913a2272467f81850efa0d5405fc1e70ab902be00c84611a122bac018408f80660aa40578003006601fc677840d052a0dd4252890d1132243c340808f0d4623ec6358828815f2264486890f011e3424054c0191215023e16c80878d02083c45d407f80660c4c0f6803300ea0aa448b80779212087c000407591d623bc47c8a17000101864c5896f0001015e01983130c1a1b64001805703ca16740308ad9055e245c05f88fb0611018606a8057811e00cc189860d0db2000c03a891b08fa0d8c03b8d0900fe021c15482e9122e018402b899b1a6633fa043c1df112d01fe17e831305ea2e2c154831900ae245a03bc077025e0b6c054803080ef18346c580770552258c487891702ae244203bc60d1b1623bc47c88f1058e23cc43b807702ad01d6002898b1306260445486810b9a3072019c07f000611fc03a86d114aa00cc0068001010e16741578c770cfa0d8432480af09ba28740678143185e244a067c0030626244c066c3f307ee2972057c47f0da229542ce8c7706c20d3c4c3408780fe000c0198291031e10b203fc00308fe01d43688a55006601fc26e80af0b3a0abc33e86490c8a10c44e083330b82021c68488fb0d1a243c48885770725021e3688291010d02be03f800308fe01d43688a550066101c68480af05de03340ad810a819b183425040af80c2268c0e388d280ff000c23f80750da22954019800d00020c4c4c289831252071c44288cb02b20b846844075815e0abc48b8003015e0abc019800d05220c4c340807500fe342417a88fb018e2bf44b98119106d031e001802b028a244a03fc075000601fc05782af0b3a00cc23f8313121e244c0e383f30dae09ac45d83f704d20b7c4748a5c80eb02bc15781e5006600341488313018202fc68482f311f600ac17d8213062e0fec129890f01621d244248074816309cc340800d0e4220743b08a03016103063408afd12da20bc4e98720817f243c482884911fe02ac05cc1c710f20b7c45d40af8006063c0198291085a00cc047c677001a0a441898681011e342417982fd04e6084c05788a5107a22bc015872105f60c5c1fd881d04a61c143b08a03146e02c654386c5036e2f92057c1c116d225b4015408f811e229441e889f115e02ac43982df038e2252055c6810e4220a43af89c90302072c18f8c9d0602097466f408f870a0704430896d00ce20a454981690ba6234403d82df111501fe019800d00021cbc019800d0002) (q (ReplayFast.packedGroup 6 0x34c444b883f113e20f44528031038e025c44a807b10e5022601c8089115d01ee275847d015a017c36f829b00f6022a04bc0c902f232a441b8a84811301d401c8897002622b445584f908c206340088003009e199c05c80930aae34c444f883d114a273c018836305ee0bf418082ff1a121a5414380ad059a21cc0fc80c900e6097429b855f07ce1edc3eb84f508860e8428d86050c7218f45dd86150e1501ce06482ff0602063467f876b0eda1dbc3b889bd0e361d4c3e98cdf0112043201cc0030022013c33380b900ea10b4039818d0072024c2ab800306c6096c4f887690ee21eb450187d308b2025c4a1898f08c213e46618a6707420d5c344809c812f00e4001807304b627c43b48a0308b21dc43e9876f0ea61eb40c680930aae0d8c2c28305012e118427c8cc314ce2a2c1d0809d06ad025e03a816680f7194c0f84073802601d442e40398006004c02780750022199c05c82f705fa3424056885d171610b417f825b02ce118401c894312da23c444580c913f2230c0d8876d0e3601ca01cc9cf08c213e401c825b05fe0c0467f8585139e1da43d68af3038201ec43b40938026000c008804f0cce02e403a80310126025c45688ab116222cc6688a98812f2174216825b13e21da450181671532364a049c2f705fa342434a8287059e02dc0f040758006013c23e80110552226403a85571142024c04b818d00060d8c485890511fe244c23084f904b627c43b487710f5a280c3e98cc30d92299c1d083570be602763458c4a812f0aa4009890c8127013c00980110062000c17b8abf11f60ec44258281059a09040498a710a8e16ec5374093850211f445080330dbe0594537407b89f21dbc3b887530fa60c14255842880eb013c1548013002201ec0b68074810f0bdc67e88fa80f7013c008803100061b3c05c86450d661ad42f08a7080eb2e2c6c5807506020bfc4878abf1216212447f8913122221e423084f904b617d44fc8ba50ede1dc43a987d3060a181203ac3190ed2280c486891312222a64485405780260044018800305ee2afc47d83b1069a0a041668673005e024a027c0130022000c189804f08ee015c154801b0141015e0018011009e030c00fc6cf1919004e0088031000611fc0c7803b003e030c154801b002500ee23f84dd18e2193c3488693030610c41a187a880270b9c00440118022004c33b88f880273134008c00300760c4c008801300aa0adc06a83130026000c01d801100aa0adc20684770062015c3ee8d8300ea22944568897115e003403d8bdb038e3304015889509e6342402f83b90f6901ee17b82fd038e342444a8287166235b433d4075800611dc332840d008a1a0403a885d17b61da43b58761140626f44e98459164e1294045807b10c2250c47889a302e2003466d85f90d8901ee59384a909721164340820f197a070442288e111e622e43c8838b1a82017c3a48d0900ef070c0214075881a000c23b8d830fba1994022868100620bdc17e8d09050e35b403a80770f721a5c62d86590a962efa03bc20f038208f445c407585ee23bc4cc87bb038e2cc44674057802600445c58057114a20f444f88ad112e22bc43981cb196612f40648a7b105206dc0e4876b0ebe1cc41238cff00cf021409c405780220c4c009803b056e01d402b857110ed015e02a800308ee00c433a818705ee0bf4684805706a2019a03ac99916ba23c2033c6751966207441489d1139233fc0308b5711e5018632e857b0a7e02fa02bc287081a31845bc849f13c9015618980a10002003403a40419176017c27887ee8027000c01d80110552004c677835b081a199401880550082226202ac003007611dc00882a900261034332803101be1f746c18683094a135c486818d13b6000c17b82fd11f60ec41428b810cb216f4166404190f2243c02081871219010600182f711f62434140808707621e3c32c82cd04161532009c011055201da008c0030076010400884770cca1034022859112360d6c52c8013060e076c07987928023000c020818f0076106c008847700aa12cc00680608083004407580088077019c0208313056e01043408057007600c4001831300f6246c36c8097115a22ac44b88af031a03f400c846109f20bdc0e38d091342284444a8287074a21cc2528d6d0cf60d0c1f78222812f015c020803b000601ec340847d012e07044cc898f10c606345ae80fd0032118427c82f71a1228441c3808f80be023a04bc3130076000c48d86d90c1a155c340847d139e23b442388ef11e20634107801908c213e445c8d0902063304508805f05ee023e252807f8146022a03dc66700821a040018057007611f4018807b107e22b44558897115e063400c846109f203f468489a114220bdc0e38873094a225403f805f011501ee33380410d02000c02b803b08fa00c403d81c11332263c431818d16ba006423084f901fa342450882f700fe1294045805f011d01fe327841103c2156c07c407b8d02273c476884711de23c40c6820f0032118427c88b91a1233045258a1100be0bdc25280e50115015e0208313056e015c033c8b700822ea447c40578d02000c02b818f08fe01044e7800100aa0184452883d113e22ac40c88af1a622a4c055881d105221cc50189c90ebe019c58586c507f613fc2fb8069836e0e52033c83f038e01b444a4061885a) (ReplayFast.packedGroup 6 0x71c46b82690006166c34082f705fa0c0417f8d09002a224400882df166601bc2f582250c4e081c305401581a206044f384c3105227243af8731063e019c66f400b800203440e388d7129a25dc43581c1116a00144d8868108ba100c0698b050016245444884a503522af4199822b002200546848b9f00562774139817b03120c5c3aa825f0ec208b4543401590da0484035830b0531004600082f705fa04846844009800226244d389b50012245400a800308e610ec0008989000a26c41f989a7002626b4583865d092e14fc28780010d0225dc435894d00060d8c61d857b06da342400887690ed627444e98c0b038606bc5938cbd095a1e443be86e506aa2b8a008c57b0a7e2fec601831705f6006c40e8cbd0021006e0018363000221ac4bb86ef0efe0d543e4865d0d021d844e88a030e1a157458585f9039e0ff4095848f058500560018473087600044c4800513620fcc4d382fd05fe342448a8013135a2c1c29f865d00021a044bb886b00060d8c2bd81bd06da06044f380cb0986207441489d113921bdc3988bfb063e061409b877d004a0d5408281eb0ab9004e1ad8c230b1a076c1bc83810fe20d146934009800226d40048001122900260008b07001209fc000850f092e30ec1b68d090002142424b899510d6253400980150ed21dac50189d316162a4c27e8553009500560008509132a0014340897710d62534001836317f6300c18c82fb0dde1bac2af87c90ffe00540d78cbd0785005622e881d10461eb450187a51626008c07680fb04f21b9419f8a3e802700042848497112230ec46b82e9132a100c22e868112ee21ac4a6800306c614fc0098bfb18060bec3778705002a12b425f8797197a17e4681401594fe203c13c8ce4802714fc201845d0d021da43b589c91406274c0e18c0b138a2c2c0d78cbd09fa206a008c681000225dc435894d035e0f0a004c001132a100c22e868105fa342469d83768003000c00880010cca11dc1598009055e004c04c80b919de0d441ad88db0d3a10340228031120a212447f890f12222434489818d038e2b6c45d87ed13921d7c5cd8c9d1a121a5400f817910f2005400d401f91fe212448282f706021e3c078801b883621e4428808a8027000c008800108ee0024157801319de0d6c4b1840d0cca0acc0f2891711b6241442488ff121e243400d8cc1038e072c5ed84f310f200ac22787dd1b0634244fe804109ae210a00dc0030022000423b8009055e23fc42489050566236c206803105ee23ec1d881c711761e3c00b88791b0610da00bc2ff060206340674013800600442ce800100120abc0f2830719d60d6c017891280130044000800308ee0acc2ce83130012006c63b80a08013002400882b300a9002600882b3037e0022000c003003e198c00b802d017200c401d869d00220acc009895d0002242c46d8905109223fc4868913121e118427c8039012e063418c83ed07ca114a01cc0130006007c3318017005a02e448980310076243447f8849120a004423e82b311b6242c34e895d00020bdc47d83b1007221e44288c5b002a10e43f7403985fe0c0427c8461031a01cc12e8cdf00b61d742f987d30c0900b60018017002211f41598013122e013c009890f0022007c001801708fa0acc00988db01ce244c6ab8a9310521d7c4e488ff109224140f280ab10f200b418c831707f605ec1298068805b212c0e382c8803f007c0018031002e00e401d8013005a244c44686cf017204bc3258645014e35fc35a86b309aa021a016c0570026242c27c8461121e244447f8849120a007c46d884b031a000c0188017007200ec34e847d12ba0004008859d0bea15dc0e38ba5117601d40538a99012e114c2758833063a2e6c3a8824d1a12248434a8015039a13b4045802d081e010203ac013003e236c48881c7117617d4485846109f215dc5d288ff10922414425818d00721a74001801708fa2574000803105ee23ec1d8878f00b621e4428807e80b70bfc18084f919be1d543ae8a030fa630d4344860480af000c0188017007200ec009890c8073000c00b847d002600e400f804f921a245c425890b11b6243c0c6846109f21a041b381c715d6284417b88fb1176023c43c40398026005c1b0890f0072013c00f800308fa00440f289171096236c482884911fe244c0e581c718f221e445d8649018e05fc02f8d08809f007c001847d00221674018831305ee23ec42588db1226071c1f986d718f207f445d86451042016c0f9806d0f1e202454780cc8073004c48880130022079448b80c5121d00be4878917018a244200fc2b30021005e06e8013855e004600b8899002e0c4c15b80130022013c0018039003e005c677835b121a0d442068d8b00ae244c12d89f10ed216ac4884017809e00e40018011003e199423e80130062035403a88ad116222cc0c682a9081a000c01780171a1227bc5be40758026000c0088039003e013c206866508fa00c401782a910ba005c684868d085a096c4f8876914062ecc4998d8c802f1034022828713fe005c27587dd0dbe022c2da805f0bdd005e143869500ea153400b800f0356038c648816a80eb0a1c1cc85bd02d60b4c05a8288805f0bdc17e8d090d2a0a1c4ff802f059900e61898075056e00e4457808900ea00e400988ad115602a427c80110006013c33380b90126))) (q (q (ReplayFast.packedGroup 6 0x4bc0048007002200144d8897710d6253400183130daa0fcc124839d05ba0bac68488d70046003c00f845d132a004c4d6802b094a138426886af1272009c2d383150ed21dac501872b0d9a04dc09c81110bfa04540318c1a803f000c0008009131200144d88011000e0e7416e8d0905d6235c00783f30046092436a80cb030204bc4d389770626007c4ca8013135a00ac25284e109a21abc49c85a7004e0c543b4876b0eda280c39589c70e361b3409c81110d1e17f40318065172d00ae36a85310a7629742818079013e347c31486b10d22182a007c3f30daa0604279800f0a621dac3578315004f093412a862d0b3622d2011c65d0a12004c4d6400f938e1cac28780cb12ee25342798531094a13842688177022204dc09c8939022a01942d38a28800f000c0008009131200144d8800f11ee00341898006801f0bf468482f70002262400289b10012000c1728d39073a127c4cf808d08ce18cc32e800f0a11007e000800513620024124839d05ba0bac1768d0911ae224458380cb0302100c000897710d62534001836304aa0c543b4876b0eda271c607871b08460e9c3478153179e012407689cd10360ca40fd85c90bf61c1a008c001131200144d8800900060c4c008801d91ee0034003c0070daa0fcc00bc8f7134e2a0c0e388b511ae166c52f40118002269c4c4800513620024001827f0022005c44882ed073a0234241865d001726b42c6835b03b6002a00bc457000200144d880090006060406583190ed21dac3b689c70e3604340838017133e311c0464017938e280c065845712ee21ac4a6836308e609241ce89950a121b1416e840302ee28fc0768d09074e12bc19f881b181e17ec4e6804d160d004600484570002262400289b100060bdc17e82e51a120e7469c899f011a120c24f86330cba003e35f89ad17ae003c448884f0661003e0658c8680130004007899f031a002420d89b512ee269c00e88f7001a071c48a88d70022005c07e8319030e33044ca8d61005622442798d2d1a12113c14e8026802f0044000894d10d625dc4da801d11ee071c46b8009001e267c48a82f705fa005c68480271121004600089b5003a23dc0e388d70012003c4cf8915031a1a04001831308ae11bc4ca84f901fa2bac00c8a1111223424252805f05be0044143889b005a0d0c03787f10296053408f819900b200d200ec001122a000400e88d704fe26d4007899f0012007c0c38388803f000400e88d704fe00bc00489b5001e267c4bb886b00060d8c17b82fd1a12009c16c8891054e2cc46598031116a20744148995017a27444e489b1030a33fc3be824d06aa007c03080230b6226b2018c46115d500be00089150012000422b800f133e26d4001846f132a2bac448827f003a345446b402d8002003c4cf89b515d6224427c818d0d020c4c5088019094a0244684401d8002003c4cf89b50d02083c583400f80022454000894d10d625dc4d389b5001e23dc0e388d7001a000c00484790d02007401681cb112200a4684802b04e60c6418b82fb0312026c000897700560c5c18c886b038e094c04a8a37016100b6000800f150500a626f886d004e017c185889b053200da00ec001129a21ac4bb89a7136a003c47b81c711ae000c004847905ee0bf418082ff1a12009c448818101920074014831f007a1daa014c001116a25344358977038e235c44880ab136209a4001859b07e603240c08d09050e0034340831304be020c042802d105220dc5938a93094a170431385f10d8613cc299819502c6058403e80290c16082c08d402d8ebe1cc414981390266072413b84b10a0a341200ec0011505003e00089150002269c583827f00020024017800f13c62242007c001136a002400e88d7004a003c684802d000611e420d86810da61da43b587611406274c0188b27045e32f425284c5007225344bb87910be226c4436886b135a1c8c5ff8233058a0b0c15f8411065e044c13c8b34805f000c00089b50d02002420d8479003a235c012800f1a120ba444886d30ed2280c01885f10ed6274c54985c1164e129401689b107e621b40178627042e087440b8039135a00cc5ff82c50c9e103c2df8938807300044da86d30ed6274c59384c5129a25dc65e822f07161d243c8876914061d84340886b1a8201da018c6c50d92196c32e865f0a1213cc4d68d61164900be00089b50da61dac4e98b27098a25344bb8cbd045e0e2c3a487910ed2280c3b0802d13621a0443580030b1a070c4d68d41008500b612d8aad19f5003e0048001003a235c012827f136a000c23c831305b20db41d182a7025e0c6445a876b017a274c4d88b2715260fcc25285c100461504007820904da089c01f8a5d00e218941c1402584fe000c23c800105ee0bf468482d916620714011878f0c9e1a6421883431271008e43682c50c92193c0708afa803f0b643c785410d3217ac49c401d8002245400dc001002b06f4583400b965e0a5a004c001131226d400e8001134e26244da800911ee2454000800b132a25dc43581c1116a03440e380051362000c1f98681048a26b400a84971122007c18c8317003605ec0c48d0900a220ac4ee401f81a20034002800112ee21ac4a688c08037000446b88b50d0225dc4358319062e05d40bd818900d601442528b88802b00044a6897710d6070445a80051362) (ReplayFast.packedGroup 4 0x44d38007001623dc0c080c9173a34240cd80088023002434a800500020c4c36d81c70de9002e000899f025e0024002841b10da000c189827f0022006c46b82eb0026002c27384d5027e146400a8d09003226546b0866d0cb2152c0708a62802b235c13f820b02d6036414b400b801629d2009c0010012235c175860d000a1a74001846f132a29246848647085e0a5a008c009000a000418986db0036235c175894f09ce04fc28c8d66800f00040048005000611e400389b101b61b541f9839d052a005a003c00300020024002800f08f213740c0812f134e21b400388f70192071c5ce88d71a120a1c17088e30bfe0b5c2f285ed1272103c64881270306038c0408d19016a0fd429282d3043608640528a8300ba22d2003c001000e096c58340078002269c003827f00060024002800f08f213740c0886d063a1dbc3a9801111ae0bac15386b7116a17042f285ed0b0a24e430c840f0bea0b144d680470f6100460008015134d003e23c84dd0017193c3c68518800f00140008025054e235c0de88b4800b000448a8001131200144d8800900060c4c00e8001131200144d88009000609fc003889105da0e74046865d00161422003c0110002262400289b1000606040658007133e023423384b70c66008c5078420800f00044c480cb0302)) (q (ReplayFast.packedGroup 3 0xaac49a40018002237c15688da800f1efc46f8005855223f2001c001122a0024002841b0d3a00040018313000e224439e800b0026235c17781e914ea1b6c3538519068601bc62f400b80121a74002841b0002001c39e8891134e21b40018479001e002c47b800d00221adc00988d700da00a427685e51a1224e43468273192202ec4ee87550ec2280c16086c7021e13cc3fd40138002269c0058020802300240008052801700040048005000e224413f82ed13c5001e00089a7000a002434e886d0302001c00588f701922e7468480110c1a004c00a88d70c8e04fc598830d04ca057a00ac001134e001c00580208027) (ReplayFast.packedGroup 2 0x30002001c0054001800a07040004007854a35aa001c003000e24d2002c00f083a269a000c009001a0ab40088899001a0ab40028d730001004615a800c800b000c1588004801f000c497400d8006001a005c00111ed002648a88b50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2245446 : (runProg 6 (evenMask 217) (s2245446,get4 s2245446 0) p2245446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h114 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u82 := (R u18 Z864 18)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2245446 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1046 u5 5),Z2064,Z2833⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3969,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1268 121),(R Z2271 u76 76),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z559 12),(R Z4037 u27 27),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u63 Z1563 63),Z2404,Z3373⟩,⟨⟨(R u12 Z770 12),Z4133,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1869,Z2657,Z3652⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3875,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R Z1124 u82 82),(R Z2140 u58 58),Z2887⟩,⟨⟨(R u71 Z369 71),Z3986,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1384,(R u101 Z2320 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z631,(R Z4062 u60 60),Z631,Z631⟩,Z1656,Z2467,Z3439⟩,⟨⟨(R u18 (R u1 Z819 1) 18),Z4151,(R u18 (R u1 Z819 1) 18),(R u18 (R u1 Z819 1) 18)⟩,(R u37 Z1907 37),(R Z2696 u114 114),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),Z2188,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z444 12),Z4003,(R u12 Z444 12),(R u12 Z444 12)⟩,(R Z1470 u30 30),Z2347,(R u63 Z3231 63)⟩,⟨⟨Z687,Z4090,Z687,Z687⟩,Z1735,(R u57 Z2493 57),Z3512⟩,⟨(R u18 Z879 18),Z1957,Z2753,Z3752⟩⟩,⟨⟨⟨Z247,(R Z3927 u114 114),Z247,Z247⟩,Z1209,(R u12 Z2230 12),(R u57 Z3013 57)⟩,⟨⟨Z486,Z4020,Z486,Z486⟩,Z1535,Z2369,Z3319⟩,⟨⟨(R u71 Z733 71),(R Z4111 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1817,Z2620,Z3589⟩,⟨Z966,Z2029,Z2781,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R u57 Z2076 57),(R Z2857 u127 127)⟩,⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1276 121),Z2276,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4041 u27 27),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1582,(R Z2432 u127 127),Z3386⟩,⟨⟨(R u12 Z775 12),(R Z4137 u60 60),(R u12 Z775 12),(R u12 Z775 12)⟩,(R u37 Z1885 37),Z2666,Z3658⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3879,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R Z1128 u82 82),Z2145,Z2909⟩,⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1424 92),Z2332,Z3188⟩,⟨⟨Z644,Z4070,Z644,Z644⟩,(R u37 (R u1 Z1678 1) 37),Z2475,Z3449⟩,⟨⟨(R u65 Z853 65),(R Z4156 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 Z1912 37),(R u37 Z2703 37),Z3713⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z3905 u27 27),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u71 Z1174 71),Z2195,(R u121 Z2937 121)⟩,⟨⟨(R u12 Z452 12),Z4007,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1493,Z2352,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z702,Z4095,Z702,Z702⟩,Z1756,(R u121 Z2529 121),Z3524⟩,⟨(R u18 Z884 18),(R u37 (R u7 Z1974 7) 37),Z2760,Z3757⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3932,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,(R u12 Z2238 12),(R u121 Z3039 121)⟩,⟨⟨Z493,Z4024,Z493,Z493⟩,Z1543,Z2373,Z3324⟩,⟨⟨(R u71 Z742 71),Z4116,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1825,Z2641,Z3614⟩,⟨(R u18 Z973 18),Z2034,Z2794,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),(R u121 Z2100 121),Z2866⟩,⟨⟨(R u7 Z343 7),(R Z3977 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1288,Z2299,(R u121 Z3136 121)⟩,⟨⟨Z602,(R Z4045 u27 27),Z602,Z602⟩,(R Z1604 u127 127),Z2436,Z3424⟩,⟨⟨Z788,Z4142,Z788,Z788⟩,(R u101 Z1892 101),Z2681,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),(R Z2164 u122 122),(R u57 Z2920 57)⟩,⟨⟨Z410,Z3994,Z410,Z410⟩,(R u92 Z1433 92),Z2339,(R Z3205 u122 122)⟩,⟨⟨Z659,Z4074,Z659,Z659⟩,(R u101 (R u65 Z1704 65) 101),Z2482,Z3458⟩,⟨⟨(R u18 Z866 18),(R Z4162 u60 60),(R u18 Z866 18),(R u18 Z866 18)⟩,(R u101 Z1933 101),Z2722,Z3719⟩⟩,⟨⟨⟨Z160,Z3914,Z160,Z160⟩,Z1189,Z2220,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z456 12),(R Z4011 u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1497,Z2358,Z3302⟩,⟨⟨(R u7 Z713 7),Z4099,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1765,(R u18 Z2551 18),Z3555⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2766,Z3761⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3936,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1235,Z2252,Z3084⟩,⟨⟨(R Z519 u27 27),(R Z4028 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1547,Z2377,Z3333⟩,⟨⟨(R u71 Z749 71),Z4122,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1843,Z2645,Z3618⟩,⟨(R u92 Z1001 92),Z2051,Z2806,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1106,Z2112,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z3982 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1369 92),(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨⟨(R Z620 u5 5),Z4052,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2459 u64 64),Z3433⟩,⟨⟨(R Z809 u76 76),(R Z4147 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u101 Z1901 101),Z2691,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1151,(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z436,Z3999,Z436,Z436⟩,(R u92 (R Z1445 u76 76) 92),Z2343,(R Z3210 u122 122)⟩,⟨⟨(R Z678 u30 30),Z4086,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1726,Z2486,Z3506⟩,⟨(R u18 Z875 18),(R u101 Z1938 101),(R u101 Z2738 101),Z3733⟩⟩,⟨⟨⟨Z180,Z3923,Z180,Z180⟩,Z1199,Z2224,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z476,Z4015,Z476,Z476⟩,Z1531,Z2365,(R Z3314 u127 127)⟩,⟨⟨(R u7 Z720 7),Z4107,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1791,Z2615,Z3566⟩,⟨Z952,Z2024,Z2771,Z3776⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3963 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2260,(R u92 Z3097 92)⟩,⟨⟨(R Z541 u76 76),Z4032,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1555,(R u63 Z2388 63),Z3341⟩,⟨⟨Z761,(R Z4127 u60 60),Z761,Z761⟩,Z1865,Z2650,Z3635⟩,⟨Z1023,Z2057,(R u63 Z2817 63),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1048 u5 5),(R u57 Z2067 57),Z2839⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,(R u121 Z1270 121),(R Z2272 u76 76),(R u57 Z3110 57)⟩,⟨⟨(R u12 Z564 12),(R Z4038 u27 27),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u63 Z1568 63),Z2409,Z3382⟩,⟨⟨(R u12 Z771 12),(R Z4134 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1870,Z2659,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1125 u82 82),(R Z2141 u58 58),Z2900⟩,⟨⟨(R u71 Z370 71),Z3987,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1393,Z2325,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z632,Z4066,Z632,Z632⟩,(R u37 (R u1 Z1666 1) 37),Z2469,Z3443⟩,⟨⟨(R u1 Z823 1),(R Z4153 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1908 37),(R Z2697 u114 114),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),Z2191,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z446,Z4004,Z446,Z446⟩,(R Z1471 u30 30),Z2348,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z690,(R Z4091 u114 114),Z690,Z690⟩,Z1749,(R u57 Z2497 57),Z3515⟩,⟨(R u18 Z880 18),(R u37 (R u7 Z1962 7) 37),Z2754,Z3753⟩⟩,⟨⟨⟨Z261,(R Z3928 u114 114),Z261,Z261⟩,Z1210,(R u12 Z2232 12),(R u121 Z3027 121)⟩,⟨⟨(R Z487 u76 76),Z4021,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1536,Z2370,Z3321⟩,⟨⟨(R u71 Z736 71),Z4112,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1818,Z2623,Z3591⟩,⟨Z968,Z2030,Z2783,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,(R u57 Z2080 57),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z3974 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4042 u27 27),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1590,(R Z2433 u127 127),Z3388⟩,⟨⟨(R u12 Z776 12),Z4138,(R u12 Z776 12),(R u12 Z776 12)⟩,(R u37 (R Z1888 u5 5) 37),Z2678,Z3660⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2148,Z2910⟩,⟨⟨(R u1 Z398 1),Z3991,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1425 92),Z2333,Z3198⟩,⟨⟨(R Z647 u69 69),Z4071,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2478,Z3452⟩,⟨⟨(R u65 Z856 65),Z4158,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1913 37),(R u37 Z2710 37),Z3715⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3906 u27 27),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u71 Z1175 71),Z2217,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z453 12),Z4008,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1494,Z2353,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z703,Z4096,Z703,Z703⟩,(R Z1761 u114 114),(R u121 Z2532 121),Z3525⟩,⟨(R u18 Z887 18),(R u101 (R u71 Z1988 71) 101),Z2762,Z3758⟩⟩,⟨⟨⟨Z287,(R Z3933 u60 60),Z287,Z287⟩,Z1222,(R u12 Z2241 12),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z494 12),Z4025,(R u12 Z494 12),(R u12 Z494 12)⟩,Z1544,Z2374,Z3325⟩,⟨⟨(R u71 Z745 71),Z4118,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1831,Z2642,Z3615⟩,⟨Z976,Z2035,Z2795,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u121 Z2102 121),Z2869⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z605,(R Z4046 u27 27),Z605,Z605⟩,Z1606,Z2437,Z3425⟩,⟨⟨Z799,Z4143,Z799,Z799⟩,(R u101 Z1895 101),Z2682,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),(R Z2166 u122 122),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1435 92),Z2340,(R Z3206 u122 122)⟩,⟨⟨(R Z673 u30 30),Z4075,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1712,Z2483,Z3488⟩,⟨⟨(R u18 Z868 18),Z4163,(R u18 Z868 18),(R u18 Z868 18)⟩,(R u101 Z1934 101),(R u101 Z2729 101),Z3721⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3920,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1191,Z2221,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,Z1498,Z2359,Z3303⟩,⟨⟨(R u7 Z714 7),Z4100,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1773,(R u18 Z2560 18),Z3557⟩,⟨(R Z938 u27 27),Z2011,Z2767,Z3762⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3960,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),Z2254,(R u92 Z3085 92)⟩,⟨⟨Z535,Z4029,Z535,Z535⟩,Z1548,Z2382,Z3335⟩,⟨⟨(R u71 Z751 71),Z4124,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1844,Z2646,Z3619⟩,⟨(R u92 Z1013 92),Z2054,(R u63 Z2808 63),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1112,Z2117,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1372 92),(R u101 Z2313 101),(R Z3155 u127 127)⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1630 u30 30) u64 64),(R Z2460 u64 64),Z3434⟩,⟨⟨(R Z810 u76 76),Z4148,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u101 (R Z1904 u69 69) 101),Z2692,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z440,(R Z4000 u27 27),Z440,Z440⟩,(R u92 (R Z1446 u76 76) 92),Z2344,(R u63 Z3228 63)⟩,⟨⟨Z679,Z4087,Z679,Z679⟩,Z1728,Z2487,Z3508⟩,⟨(R u18 Z876 18),(R u101 Z1939 101),(R u101 Z2742 101),Z3742⟩⟩,⟨⟨⟨Z183,Z3924,Z183,Z183⟩,Z1200,Z2225,Z2999⟩,⟨⟨Z483,(R Z4017 u27 27),Z483,Z483⟩,Z1532,Z2366,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z4108 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1799,Z2616,Z3568⟩,⟨Z958,Z2025,Z2776,Z3778⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),Z2261,(R u92 Z3098 92)⟩,⟨⟨(R u12 Z547 12),(R Z4034 u27 27),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1556,(R u63 Z2392 63),Z3351⟩,⟨⟨(R u12 Z764 12),Z4128,(R u12 Z764 12),(R u12 Z764 12)⟩,Z1866,Z2651,Z3642⟩,⟨Z1025,Z2058,(R u63 Z2821 63),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1050,(R u57 Z2070 57),Z2845⟩,⟨⟨(R u7 Z337 7),Z3971,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1271 121),(R Z2273 u76 76),(R u57 Z3111 57)⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z4039 u27 27),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,(R u63 Z1569 63),Z2412,Z3384⟩,⟨⟨Z772,Z4135,Z772,Z772⟩,(R u37 Z1875 37),Z2660,Z3654⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3877,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,Z1126,(R Z2142 u58 58),Z2903⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,(R u92 Z1421 92),Z2329,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z635,Z4067,Z635,Z635⟩,(R u37 (R u1 Z1672 1) 37),Z2471,Z3445⟩,⟨⟨(R u1 Z825 1),(R Z4154 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1909 37),(R Z2699 u114 114),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2193,(R u121 Z2935 121)⟩,⟨⟨Z450,Z4005,Z450,Z450⟩,Z1487,Z2349,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z699,(R Z4092 u114 114),Z699,Z699⟩,Z1751,(R u57 Z2499 57),Z3519⟩,⟨(R u18 Z881 18),(R u37 (R u7 Z1971 7) 37),Z2755,Z3754⟩⟩,⟨⟨⟨Z267,Z3929,Z267,Z267⟩,Z1212,Z2234,(R u121 Z3028 121)⟩,⟨⟨(R Z488 u76 76),Z4022,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1539,Z2371,Z3322⟩,⟨⟨(R u71 Z739 71),Z4114,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1819,Z2630,Z3593⟩,⟨Z970,Z2031,Z2788,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,(R u121 Z2093 121),Z2859⟩,⟨⟨(R u7 Z341 7),Z3975,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1279 121),(R u37 Z2285 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4043 u27 27),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1591,(R Z2434 u127 127),Z3390⟩,⟨⟨(R u12 Z777 12),Z4140,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u101 Z1889 101),Z2679,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1132 7),Z2152,Z2911⟩,⟨⟨(R u1 Z401 1),Z3992,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 Z1427 92),Z2335,Z3200⟩,⟨⟨(R Z651 u69 69),Z4072,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2480,Z3454⟩,⟨⟨(R Z859 u82 82),(R Z4159 u60 60),(R Z859 u82 82),(R Z859 u82 82)⟩,Z1931,(R u37 Z2712 37),Z3716⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3908,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1182,Z2218,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z454 12),Z4009,(R u12 Z454 12),(R u12 Z454 12)⟩,Z1495,Z2354,(R u63 Z3237 63)⟩,⟨⟨Z704,(R Z4097 u60 60),Z704,Z704⟩,(R Z1762 u114 114),(R Z2537 u114 114),Z3540⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2764,Z3759⟩⟩,⟨⟨⟨Z290,(R Z3934 u60 60),Z290,Z290⟩,Z1224,Z2250,(R u121 Z3041 121)⟩,⟨⟨(R u12 Z497 12),Z4026,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1545,Z2375,Z3327⟩,⟨⟨(R u71 Z746 71),(R Z4120 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1839,Z2643,Z3616⟩,⟨(R u18 Z982 18),Z2048,Z2799,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R u121 Z2106 121),Z2875⟩,⟨⟨(R u71 Z362 71),Z3980,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 Z1326 92),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨⟨Z609,(R (R Z4047 u27 27) u60 60),Z609,Z609⟩,(R (R Z1627 u28 28) u30 30),(R Z2456 u64 64),Z3427⟩,⟨⟨(R Z805 u76 76),(R Z4144 u60 60),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u101 Z1896 101),Z2683,Z3668⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3885,(R Z87 u82 82),(R Z87 u82 82)⟩,(R u7 Z1148 7),(R Z2167 u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z418 65),(R Z3996 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1438 92),Z2341,(R Z3207 u122 122)⟩,⟨⟨Z674,(R Z4076 u60 60),Z674,Z674⟩,Z1723,Z2484,Z3500⟩,⟨⟨(R u18 Z869 18),(R Z4165 u60 60),(R u18 Z869 18),(R u18 Z869 18)⟩,(R u101 Z1936 101),(R u101 Z2732 101),Z3722⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,Z1193,Z2222,(R u121 Z2943 121)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1499,Z2361,Z3304⟩,⟨⟨(R u7 Z716 7),Z4105,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1787,(R Z2562 u58 58),Z3563⟩,⟨(R Z943 u27 27),Z2022,Z2768,Z3763⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3961,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1244 57),Z2255,(R u92 Z3088 92)⟩,⟨⟨Z538,Z4030,Z538,Z538⟩,Z1549,Z2383,Z3337⟩,⟨⟨Z758,Z4125,Z758,Z758⟩,Z1846,Z2647,Z3620⟩,⟨(R u92 Z1014 92),Z2055,(R u63 Z2811 63),Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1116,Z2135,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z367 71),Z3984,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 Z1373 92),(R u101 Z2316 101),Z3158⟩,⟨⟨(R Z625 u5 5),(R Z4059 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1631 u28 28) u64 64),(R Z2461 u64 64),Z3436⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z4149,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,Z1905,Z2693,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),Z2183,(R u57 Z2926 57)⟩,⟨⟨(R u12 Z441 12),Z4001,(R u12 Z441 12),(R u12 Z441 12)⟩,Z1447,Z2345,(R u63 Z3229 63)⟩,⟨⟨Z683,Z4088,Z683,Z683⟩,Z1729,Z2488,Z3509⟩,⟨(R u18 Z877 18),(R u101 Z1940 101),(R u101 Z2745 101),Z3743⟩⟩,⟨⟨⟨Z186,Z3925,Z186,Z186⟩,Z1202,(R u12 Z2227 12),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z484,Z4018,Z484,Z484⟩,Z1533,Z2367,Z3317⟩,⟨⟨(R u7 Z723 7),Z4109,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1813,Z2618,Z3569⟩,⟨Z961,Z2027,Z2777,Z3780⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1256 u27 27),Z2263,(R Z3099 u122 122)⟩,⟨⟨(R u12 Z548 12),(R Z4035 u27 27),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u63 Z1557 63),(R u63 Z2394 63),Z3353⟩,⟨⟨Z768,Z4129,Z768,Z768⟩,Z1867,Z2653,Z3645⟩,⟨Z1032,Z2060,(R u63 Z2824 63),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1051,(R u57 Z2074 57),(R Z2856 u127 127)⟩,⟨⟨(R u7 Z338 7),Z3972,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1274 121),(R Z2274 u76 76),(R u57 Z3112 57)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4040 u27 27),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1581,Z2415,Z3385⟩,⟨⟨Z774,Z4136,Z774,Z774⟩,(R u37 Z1876 37),Z2663,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1127 u82 82),(R Z2143 u58 58),Z2908⟩,⟨⟨Z387,Z3989,Z387,Z387⟩,(R u92 Z1422 92),Z2330,Z3186⟩,⟨⟨Z641,Z4069,Z641,Z641⟩,(R u37 (R u1 Z1677 1) 37),Z2472,Z3446⟩,⟨⟨(R u65 Z849 65),(R (R Z4155 u60 60) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1910 37),Z2700,Z3712⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u71 Z1172 71),Z2194,(R u121 Z2936 121)⟩,⟨⟨(R u12 Z451 12),Z4006,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1489,Z2351,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z701,Z4093,Z701,Z701⟩,Z1753,(R u121 Z2525 121),Z3521⟩,⟨(R u18 Z882 18),(R u37 (R u7 Z1973 7) 37),Z2758,Z3756⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3931,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1220,(R u12 Z2236 12),(R u121 Z3029 121)⟩,⟨⟨(R Z490 u76 76),Z4023,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1541,Z2372,Z3323⟩,⟨⟨(R u71 Z740 71),Z4115,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1822,Z2636,Z3613⟩,⟨(R u18 Z971 18),Z2033,Z2793,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),(R u121 Z2096 121),Z2863⟩,⟨⟨(R u7 Z342 7),Z3976,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1280 121),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨⟨Z599,(R (R Z4044 u27 27) u114 114),Z599,Z599⟩,(R Z1603 u127 127),Z2435,Z3401⟩,⟨⟨Z778,(R Z4141 u114 114),Z778,Z778⟩,(R u101 Z1891 101),Z2680,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1137 7),Z2156,(R u57 Z2919 57)⟩,⟨⟨(R u1 Z404 1),(R Z3993 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u92 Z1429 92),Z2336,Z3204⟩,⟨⟨Z652,(R Z4073 u114 114),Z652,Z652⟩,(R u101 (R u65 Z1703 65) 101),Z2481,Z3456⟩,⟨⟨(R u18 Z865 18),Z4160,(R u18 Z865 18),(R u18 Z865 18)⟩,(R u101 Z1932 101),(R u37 Z2716 37),Z3718⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3910,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1187,Z2219,(R u121 Z2940 121)⟩,⟨⟨(R u12 Z455 12),Z4010,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1496,Z2356,Z3301⟩,⟨⟨(R u7 Z710 7),(R Z4098 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1763 u114 114),(R u18 Z2548 18),Z3545⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z2765,Z3760⟩⟩,⟨⟨⟨Z293,Z3935,Z293,Z293⟩,Z1233,Z2251,Z3083⟩,⟨⟨(R u12 Z500 12),Z4027,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1546,Z2376,Z3328⟩,⟨⟨(R u71 Z748 71),(R Z4121 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1842,Z2644,Z3617⟩,⟨(R Z995 u28 28),Z2049,(R Z2802 u114 114),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1104,(R u121 Z2109 121),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z363 71),Z3981,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1339 u82 82) u122 122),(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨⟨Z618,(R Z4048 u27 27),Z618,Z618⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2458 u64 64),Z3432⟩,⟨⟨(R Z807 u76 76),Z4145,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u101 Z1898 101),Z2690,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z424 65),Z3997,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2342,(R Z3209 u122 122)⟩,⟨⟨(R Z675 u30 30),Z4085,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1724,Z2485,Z3501⟩,⟨(R u18 Z873 18),(R u101 Z1937 101),(R u101 Z2736 101),Z3724⟩⟩,⟨⟨⟨Z179,Z3922,Z179,Z179⟩,Z1197,Z2223,(R u121 Z2944 121)⟩,⟨⟨Z473,(R Z4014 u60 60),Z473,Z473⟩,Z1528,Z2362,Z3307⟩,⟨⟨(R u7 Z719 7),Z4106,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1788,Z2594,Z3564⟩,⟨Z947,Z2023,Z2770,Z3764⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3962,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2257,(R u92 Z3096 92)⟩,⟨⟨(R Z540 u76 76),(R Z4031 u60 60),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1553,(R u63 Z2385 63),Z3339⟩,⟨⟨(R u12 Z759 12),(R Z4126 u60 60),(R u12 Z759 12),(R u12 Z759 12)⟩,Z1852,Z2648,Z3632⟩,⟨(R Z1019 u82 82),Z2056,(R u63 Z2815 63),Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R Z1123 u82 82),(R Z2138 u58 58),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z368 71),Z3985,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1375 92),(R u101 Z2317 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2464,Z3437⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z4150 u60 60),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,(R u37 Z1906 37),(R Z2695 u114 114),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),Z2185,(R u57 Z2927 57)⟩,⟨⟨(R u12 Z443 12),Z4002,(R u12 Z443 12),(R u12 Z443 12)⟩,(R Z1469 u30 30),Z2346,(R u63 Z3230 63)⟩,⟨⟨Z685,Z4089,Z685,Z685⟩,Z1732,(R u57 Z2490 57),Z3510⟩,⟨(R u18 Z878 18),(R u101 Z1941 101),Z2748,Z3746⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3926,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1205,Z2228,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z485,Z4019,Z485,Z485⟩,Z1534,Z2368,Z3318⟩,⟨⟨(R u7 Z725 7),Z4110,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1814,Z2619,Z3570⟩,⟨Z964,Z2028,Z2778,Z3782⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3968,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1265 121),Z2266,Z3105⟩,⟨⟨(R u12 Z557 12),(R Z4036 u27 27),(R u12 Z557 12),(R u12 Z557 12)⟩,(R u63 Z1562 63),(R u63 Z2401 63),Z3372⟩,⟨⟨(R u12 Z769 12),Z4132,(R u12 Z769 12),(R u12 Z769 12)⟩,Z1868,Z2654,Z3651⟩,⟨(R Z1044 u5 5),Z2061,Z2829,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2245446 ok2245446)
