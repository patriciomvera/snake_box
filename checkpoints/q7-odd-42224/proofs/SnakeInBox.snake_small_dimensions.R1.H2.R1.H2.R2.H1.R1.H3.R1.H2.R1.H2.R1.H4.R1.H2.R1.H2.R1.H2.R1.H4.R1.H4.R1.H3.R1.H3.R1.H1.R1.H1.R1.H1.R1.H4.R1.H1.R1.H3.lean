import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2464635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 100616656707747) (lf 139654083887216) (lf 100616656707747) (lf 100616656707747)) (lf 1441187619047702576) (lf 62129454227497)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 1794243) (lf 140203907735783)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 1108003719927611542) (lf 17114783959)) (node (node (lf 106113677910173) (lf 131953878499386) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 12986944728738600517664) (lf 1157564759124345024))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (lf 10920940892388331929636) (lf 9445602264933327044768) (lf 7449960491)) (node (node (lf 3288604689) (lf 1409159) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 8707854109071898083468) (lf 13577312605488510992464)) (node (node (lf 1286173) (lf 12886310976) (lf 1286173) (lf 1286173)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 8523833451)) (node (node (lf 1335331) (lf 1695939) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 1859683) (lf 3482023))) (node (node (node (lf 319495) (lf 3293535) (lf 319495) (lf 319495)) (lf 1342130966160039970) (lf 1613957) (lf 132507057873125)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 123709085556881) (lf 1007735)) (node (node (lf 990895282853224602) (lf 13087703092) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115288719541) (lf 15101304989) (lf 1711436585126035516)) (node (node (lf 29139809902597) (lf 14362992726) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956087) (lf 13134550210374361710628) (lf 3277079))) (node (node (node (lf 1187977) (lf 3211631) (lf 1187977) (lf 1187977)) (lf 103915460059301) (lf 127557309087940) (lf 9298240007368016167116)) (node (node (lf 12282224791) (lf 102265050841116) (lf 12282224791) (lf 12282224791)) (lf 3691421747) (lf 1802450) (lf 1859795)) (node (node (lf 12819095707) (lf 117659958689846) (lf 12819095707) (lf 12819095707)) (lf 138001528610971) (lf 123710025195735) (lf 9445881521099734106302)) (node (node (lf 99517413499013) (lf 131955757547606) (lf 99517413499013) (lf 99517413499013)) (lf 140200686117023) (lf 131407143297191) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 106115691421873) (lf 15638257893)) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 1679437) (lf 131407411994799)) (node (node (lf 10404369013426501148690) (lf 11274936360) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387137825643986964) (lf 189122443157590) (lf 16577650871)) (node (node (lf 123708011454623) (lf 13087801408) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 141302345490653) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 680003) (lf 15906726059)) (node (node (lf 9731940489) (lf 12214919222) (lf 9731940489) (lf 9731940489)) (lf 35737416622121) (lf 778319) (lf 141303419363565)) (node (node (lf 85835946946058649289785356) (lf 1695916) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11437512784544503480342) (lf 68725987057741) (lf 16980599003)) (node (node (lf 11208532131) (lf 15033983072) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 15772459235) (lf 3211529))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 15369543813) (lf 130307900350637)) (node (node (lf 945853788618670227) (lf 15435874311) (lf 945853788618670227) (lf 945853788618670227)) (lf 132503030833321) (lf 16174948497) (lf 1007699)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (lf 12953526455) (lf 16980353229) (lf 1153060609606779068)) (node (node (lf 95119098552483) (lf 15302516836) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 130307497435301) (lf 3391773))) (node (node (node (lf 86321394720901) (lf 3375473) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577765) (lf 127557309071496) (lf 9298226494919463764140)) (node (node (lf 118209782145171) (lf 10469629980) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 1761367) (lf 2023543)) (node (node (lf 14966841503) (lf 131953610063926) (lf 14966841503) (lf 14966841503)) (lf 9224227824150620029098) (lf 140202833862815) (lf 9408965512754617893054)) (node (node (lf 6641602578041397330052) (lf 126458870415456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 8781695141208057757862) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 141300197744825) (lf 15638257833)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 103366442524850) (lf 6376087579) (lf 966744)) (node (node (lf 106113677893777) (lf 123158187999296) (lf 106113677893777) (lf 106113677893777)) (lf 103916399665325) (lf 123709890896033) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 128105521160357) (lf 1728707) (lf 9224444023324234498218)) (node (node (lf 14026940553) (lf 12886007872) (lf 14026940553) (lf 14026940553)) (lf 62126769446929) (lf 1827023) (lf 141303419347177)) (node (node (lf 88521223397517) (lf 15436447846) (lf 88521223397517) (lf 88521223397517)) (lf 105015642841255) (lf 15101305051) (lf 17114816699)) (node (node (lf 11476983971) (lf 15436636262) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 15772442787) (lf 3260687))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 129205167055019) (lf 15503909063) (lf 132507057823917)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 5839151123) (lf 13651140118577370775602)) (node (node (lf 6375596059) (lf 138550545711156) (lf 6375596059) (lf 6375596059)) (lf 12416622761) (lf 9298167940976811278492) (lf 14093884496544902529118)) (node (node (lf 125905692565667) (lf 16107823216) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 1062975421309026468) (lf 3178785))) (node (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884133) (lf 876635) (lf 69826572574823)) (node (node (lf 12416458903) (lf 125354795368476) (lf 12416458903) (lf 12416458903)) (lf 12148170915) (lf 103367511432038939215151174) (lf 974903)) (node (node (lf 53330676293663) (lf 12482797626) (lf 53330676293663) (lf 53330676293663)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 141304358904033)) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 1908841) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 7121298999747529801888) (lf 16175145129)) (node (node (lf 3288473613) (lf 10470088732) (lf 3288473613) (lf 3288473613)) (lf 11745452199) (lf 13758931085) (lf 62129856946281)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 14832853147) (lf 8523849851)) (node (node (lf 15100813457) (lf 138551351017536) (lf 15100813457) (lf 15100813457)) (lf 139100906021037) (lf 1153045214564941984) (lf 3326211))) (node (node (node (lf 882795696314450053) (lf 3227993) (lf 882795696314450053) (lf 882795696314450053)) (lf 8560118005452542083208) (lf 1679557) (lf 68727060930661)) (node (node (lf 7674638256168252833928) (lf 1105999) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 15101206733) (lf 8892402629997261095088)) (node (node (lf 121506840682637) (lf 100067638165556) (lf 121506840682637) (lf 121506840682637)) (lf 9076653869361651925142) (lf 14832853149) (lf 1711436586065690716)) (node (node (lf 8338730055520019054755) (lf 16913031292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244511) (lf 57731139264549) (lf 3178773))) (node (node (node (lf 11342520453) (lf 3457381) (lf 11342520453) (lf 11342520453)) (lf 1053944579064422562) (lf 13356277897) (lf 139104127590605)) (node (node (lf 10256777031044682629126) (lf 92369446043676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7084346957107568115856) (lf 14698602707) (lf 2023603)) (node (node (lf 10805829783) (lf 12214362166) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665770) (lf 69825364451415) (lf 14093884494345342271550)) (node (node (lf 125905692598437) (lf 17047347326) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3211559))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 8707655931444491223180) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 12349341846) (lf 139648446742556) (lf 12349341846) (lf 12349341846)) (lf 12282388627) (lf 122609976533143) (lf 7986798679)) (node (node (lf 53330676293649) (lf 117660227125306) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311931) (lf 53332690051105) (lf 141304224686273)) (node (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260913) (lf 7584161895) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 139654889193596) (lf 127004935774371) (lf 127004935774371)) (lf 1441187619047702560) (lf 7047258153)) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (lf 3288719403) (lf 1925315) (lf 132507192058031)) (node (node (lf 32437539397651) (lf 105564391079976) (lf 32437539397651) (lf 32437539397651)) (lf 11363464594523139899412) (lf 1108007568553853078) (lf 17114783927)) (node (node (lf 123705863954589) (lf 138550948364346) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 12986944728738600452128) (lf 1157564759124213952))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (lf 89464347790445215167578120) (lf 9445602263833815416992) (lf 16040960235)) (node (node (lf 5436088337) (lf 12080021511) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 1695823) (lf 13577312605488510992432)) (node (node (lf 51129505521691) (lf 1409091) (lf 51129505521691) (lf 51129505521691)) (lf 11437512784544503578662) (lf 1810525) (lf 8523833403)) (node (node (lf 2617548835) (lf 14362001475) (lf 2617548835) (lf 2617548835)) (lf 106115557073053) (lf 6913040483) (lf 3514795))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (lf 96218878664867) (lf 15369543813) (lf 139104396091627)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 132505178579089) (lf 974947)) (node (node (lf 8117414157133615939724) (lf 12080242740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101717107974313) (lf 139103322218701) (lf 141304224653533)) (node (node (lf 55528894308389) (lf 15033172047) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 13134568224772871192612) (lf 3195163))) (node (node (node (lf 11342585993) (lf 3285391) (lf 11342585993) (lf 11342585993)) (lf 130303739125925) (lf 114362498449544) (lf 9298240007368016167084)) (node (node (lf 14429708439) (lf 105563585773596) (lf 14429708439) (lf 14429708439)) (lf 3959857203) (lf 1720516) (lf 1859763)) (node (node (lf 14966579355) (lf 123157516910646) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 140202833862875) (lf 9445881521099733975230)) (node (node (lf 125906229502117) (lf 138552827412566) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309487) (lf 135805189808295) (lf 3375401)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 141300197744829) (lf 128108608659625)) (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 5436448837) (lf 140203773485231)) (node (node (lf 87421711769747) (lf 13892911144) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674136010772) (lf 1794139) (lf 7986815065)) (node (node (lf 10805813393) (lf 12885549120) (lf 10805813393) (lf 10805813393)) (lf 106115557187757) (lf 123710025212065) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 811075) (lf 16040943843)) (node (node (lf 10805715085) (lf 12482723847) (lf 10805715085) (lf 10805715085)) (lf 62126769446959) (lf 909391) (lf 132507192107185)) (node (node (lf 85837127537679366701088780) (lf 14362706006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 105015777091751) (lf 68725987057693) (lf 16980598971)) (node (node (lf 11476967587) (lf 15301640259) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 15369789603) (lf 3162383))) (node (node (node (lf 1630343) (lf 3473761) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 1630279) (lf 139104127639725)) (node (node (lf 29139004465171) (lf 15436144742) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 132506252353681) (lf 1007667)) (node (node (lf 2214846491) (lf 125356405981236) (lf 2214846491) (lf 2214846491)) (lf 12416639145) (lf 14832738461) (lf 1139548160517701820)) (node (node (lf 99517145063587) (lf 15435874383) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 1062977070778040516) (lf 3440925))) (node (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (lf 103915728511117) (lf 647245) (lf 9298240007367613317292)) (node (node (lf 118209782210711) (lf 13892812828) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 52232775721043) (lf 1040503)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 8412490009117514285188) (lf 131956428636256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 9076843046387410583718) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 141300197744817) (lf 16175145189)) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 15906513101) (lf 9372026984762097385646)) (node (node (lf 102815008776339) (lf 126455112319016) (lf 102815008776339) (lf 102815008776339)) (lf 101167217918116) (lf 14967087323) (lf 7919698008)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665309) (lf 141302345474209) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 1859779) (lf 1941613)) (node (node (lf 11879587985) (lf 1105987) (lf 11879587985) (lf 11879587985)) (lf 11215908654132681310224) (lf 1958095) (lf 141303419347121)) (node (node (lf 121506840682651) (lf 16107536496) (lf 121506840682651) (lf 121506840682651)) (lf 105015642742935) (lf 139103322218715) (lf 16846250171)) (node (node (lf 12013854883) (lf 16107044931) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 8634112179769926238370) (lf 3293455))) (node (node (node (lf 9731907717) (lf 3375461) (lf 9731907717) (lf 9731907717)) (lf 129205167022243) (lf 8486466157489704943750) (lf 139104396091597)) (node (node (lf 47832446984211) (lf 16912539772) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607913) (lf 1761491) (lf 2056439)) (node (node (lf 4228112407) (lf 139650057355316) (lf 4228112407) (lf 4228112407)) (lf 12953526441) (lf 1826911) (lf 14093884496544902529086)) (node (node (lf 125906229436579) (lf 16912449615) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 1062977070777794724) (lf 3277089))) (node (node (node (lf 918820095555379332) (lf 3539315) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739076749) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 12416376969) (lf 126454307012636) (lf 12416376969) (lf 12416376969)) (lf 12148170899) (lf 103367511432038939215151126) (lf 8523800679)) (node (node (lf 35736342732817) (lf 13087752250) (lf 35736342732817) (lf 35736342732817)) (lf 1548349) (lf 9371950412022486253726) (lf 141304358904001)) (node (node (lf 30239321546787) (lf 131956697071716) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 62129454243941) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (lf 57727112241189) (lf 9445602264933595545776) (lf 1925227)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 15906611405) (lf 62129856946257)) (node (node (lf 981871590655615122) (lf 12081004596) (lf 981871590655615122) (lf 981871590655615122)) (lf 30239992635415) (lf 14967070931) (lf 8389615723)) (node (node (lf 15101075617) (lf 139650862661696) (lf 15101075617) (lf 15101075617)) (lf 139100906021021) (lf 9445746397716005126304) (lf 3350935))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 15369609413) (lf 68727060930637)) (node (node (lf 1204243) (lf 1695879) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 16174948557) (lf 9445818464107209818288)) (node (node (lf 121508719763613) (lf 102266661453876) (lf 121508719763613) (lf 121508719763613)) (lf 9076626847213796245654) (lf 139103053766813) (lf 1711436586065690684)) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 59930430971941) (lf 3227925))) (node (node (node (lf 1122437) (lf 3359079) (lf 1122437) (lf 1122437)) (lf 103915728511147) (lf 15638077637) (lf 139104127590573)) (node (node (lf 10671546515) (lf 11544002588) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497320592) (lf 14430134419) (lf 2056419)) (node (node (lf 12819112095) (lf 13087719478) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665754) (lf 69825364418591) (lf 141304358756543)) (node (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3227943))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 8707709976289488486540) (lf 1925325) (lf 132507192090855)) (node (node (lf 12349259912) (lf 11544100904) (lf 12349259912) (lf 12349259912)) (lf 12550824099) (lf 1108007568553951430) (lf 7986798647)) (node (node (lf 10625756950164884652048) (lf 123157785346106) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504349) (lf 53332690018337) (lf 141304224555201)) (node (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356162593) (lf 62129454243881) (lf 3506485))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 1441187619047604256) (lf 7584161833)) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 1925339) (lf 140203907735727)) (node (node (lf 10404224882845128286226) (lf 11274838056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 12953329823) (lf 139650460008506) (lf 12953329823) (lf 12953329823)) (lf 68723839311901) (lf 12986944728738332016672) (lf 1157564758318907584))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (lf 10920940888539839889416) (lf 565315) (lf 15906726115)) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 663631) (lf 13577312604388730732592)) (node (node (lf 51129237069837) (lf 1597612) (lf 51129237069837) (lf 51129237069837)) (lf 11437512784544503578646) (lf 68725987057755) (lf 17114833147)) (node (node (lf 2885984291) (lf 14362894422) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 7181475939) (lf 3547567))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 15369609413) (lf 132507057873069)) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 16175079633) (lf 974899)) (node (node (lf 990895282651873420) (lf 13893009460) (lf 990895282651873420) (lf 990895282651873420)) (lf 12416639157) (lf 123709890863261) (lf 1153060609606910172)) (node (node (lf 55528894275589) (lf 15034081376) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956063) (lf 13134568226422339960868) (lf 3244315))) (node (node (node (lf 1384585) (lf 3309935) (lf 1384585) (lf 1384585)) (lf 103915460059277) (lf 127556637982856) (lf 8855504637150434525356)) (node (node (lf 14429905047) (lf 10469531676) (lf 14429905047) (lf 14429905047)) (lf 3557187619) (lf 14765670596) (lf 1728691)) (node (node (lf 12819095703) (lf 125356540198966) (lf 12819095703) (lf 12819095703)) (lf 138001260044443) (lf 123710025195679) (lf 9445881521099197104318)) (node (node (lf 125905692565637) (lf 139652339056726) (lf 125905692565637) (lf 125905692565637)) (lf 105015911309471) (lf 9076870068535266394310) (lf 3408169)))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 106115691389105) (lf 16175145191)) (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 7315628109) (lf 140203773452463)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 6376104027) (lf 7919698008)) (node (node (lf 12953329821) (lf 13893107776) (lf 12953329821) (lf 12953329821)) (lf 106115557187741) (lf 141302345490593) (lf 3219847))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 1614019) (lf 16040943787)) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 1712335) (lf 141303419363561)) (node (node (lf 85837127663781805736280076) (lf 15033794656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015777091735) (lf 68725718491165) (lf 17114816747)) (node (node (lf 12013838499) (lf 15302418532) (lf 12013838499) (lf 12013838499)) (lf 139100905906333) (lf 15772475619) (lf 3211535))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 12027664488512300269574) (lf 139104396091621)) (node (node (lf 29139004465157) (lf 16107044871) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607917) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 2214846487) (lf 126455917625396) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 16980353181) (lf 1153060608667254972)) (node (node (lf 125905424130211) (lf 15436734566) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 1062977070778040484) (lf 3490077))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (lf 130304812916909) (lf 745551) (lf 1957999)) (node (node (lf 7896026205551422750854) (lf 117658213859356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 52232775720983) (lf 974951)) (node (node (lf 35736342749213) (lf 139650191573046) (lf 35736342749213) (lf 35736342749213)) (lf 9224227824150619963546) (lf 140202699579551) (lf 141304359002337)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551833775) (lf 9076870068535266164902) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 141300197744801) (lf 132506789388457)) (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 120409073901723) (lf 131952670539816) (lf 120409073901723) (lf 120409073901723)) (lf 103366241173668) (lf 14832853203) (lf 852056)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 1153045214564942032) (lf 3285391))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 1613893) (lf 68727060930667)) (node (node (lf 14027071633) (lf 1597575) (lf 14027071633) (lf 14027071633)) (lf 11216124826914795094032) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 121506572230797) (lf 16912842876) (lf 121506572230797) (lf 121506572230797)) (lf 7010591510958326464662) (lf 123709890977949) (lf 16846119099)) (node (node (lf 15235080355) (lf 16107724912) (lf 15235080355) (lf 15235080355)) (lf 35738356244535) (lf 1876069) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 3391845) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 14027382981) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 17046683655) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 1794259) (lf 2023651)) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (lf 864792845495992488) (lf 69825498701911) (lf 14093884496544902398014)) (node (node (lf 99517413531813) (lf 16913129596) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 1892455) (lf 3178789))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 6936768500368374268044) (lf 1695949) (lf 69826572574767)) (node (node (lf 101165808402568) (lf 131951865233436) (lf 101165808402568) (lf 101165808402568)) (lf 12550856883) (lf 103367511432038939215052822) (lf 8523800663)) (node (node (lf 53328528777233) (lf 12482895930) (lf 53328528777233) (lf 53328528777233)) (lf 35738222026805) (lf 1843297) (lf 141304358772929)) (node (node (lf 30239724216359) (lf 138553766936676) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588483047582) (lf 7047274597) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (lf 57727649128487) (lf 9445602264933595545760) (lf 7449976939)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 14832738445) (lf 62129856913489)) (node (node (lf 981886983952629915) (lf 12215222326) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307581975) (lf 16846151899) (lf 8389615707)) (node (node (lf 123708011454609) (lf 1695811) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138605) (lf 1153045214564843680) (lf 3416479))) (node (node (node (lf 73735) (lf 3277149) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 13758931077) (lf 68726792429645)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 14027432081) (lf 9445818464106941382832)) (node (node (lf 846764701413228684) (lf 105565196386356) (lf 846764701413228684) (lf 846764701413228684)) (lf 9076653869361651826838) (lf 15101305037) (lf 1711436586065559612)) (node (node (lf 29139809902627) (lf 17047249022) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211759) (lf 13134568226422340206660) (lf 3211543))) (node (node (node (lf 11342520453) (lf 3424615) (lf 11342520453) (lf 11342520453)) (lf 97318390292621) (lf 14027366537) (lf 130307497500845)) (node (node (lf 12282159251) (lf 98966515908636) (lf 12282159251) (lf 12282159251)) (lf 8855301943827497287824) (lf 14832787653) (lf 2056403)) (node (node (lf 14966595743) (lf 12214460470) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 105784551419033653416149022) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117047) (lf 108203214755541699262988326) (lf 3260711))) (node (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 8707709974640019669132) (lf 1794255) (lf 140203907735787)) (node (node (lf 101165808402568) (lf 98967321215016) (lf 101165808402568) (lf 101165808402568)) (lf 12550824083) (lf 999917328870719638) (lf 7986667575)) (node (node (lf 10625756967207516225552) (lf 125356808634426) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 68723570860085) (lf 53332555800609) (lf 141303419248833)) (node (node (lf 88859811084653856798556166) (lf 139653412798566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221944865) (lf 7047274537) (lf 3522869))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 1441187618913386528) (lf 132506789404901)) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 13087604776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136125460) (lf 6510288983) (lf 16577781943)) (node (node (lf 15100813471) (lf 12885450816) (lf 15100813471) (lf 15100813471)) (lf 68723570810909) (lf 123710025212113) (lf 1157563658807279808))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331913224) (lf 581699) (lf 16846266603)) (node (node (lf 82209907429036952849055752) (lf 12214255623) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 647239) (lf 132507192107241)) (node (node (lf 51129505521685) (lf 1409103) (lf 51129505521685) (lf 51129505521685)) (lf 11437512780695877238806) (lf 68725718605853) (lf 16980599019)) (node (node (lf 2886000675) (lf 15033172035) (lf 2886000675) (lf 2886000675)) (lf 103915996946589) (lf 15504023779) (lf 3383707))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 13758931077) (lf 139104127639781)) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 15101206673) (lf 1007715)) (node (node (lf 990895282853224588) (lf 117659824472116) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115288719529) (lf 139103322218653) (lf 1153060609606910140)) (node (node (lf 10773348921001831055364) (lf 15301640271) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 34638576148527) (lf 125909316706469) (lf 3326235))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (lf 130303739125901) (lf 127557309087880) (lf 9298240007368015970476)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 1802436) (lf 1126035161941164210)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (lf 7010609527555859234970) (lf 140202833862871) (lf 9445881518900173848766)) (node (node (lf 125906229436549) (lf 125359358771296) (lf 125906229436549) (lf 125906229436549)) (lf 140200551866551) (lf 9076870068535266394278) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 106115691389089) (lf 132506789404841)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 6241869851) (lf 966760)) (node (node (lf 15100813469) (lf 117660629778496) (lf 15100813469) (lf 15100813469)) (lf 139101174472891) (lf 141302345474257) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 1630403) (lf 15772442795)) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (lf 62126769446953) (lf 1695943) (lf 141303419363537)) (node (node (lf 85837127663781805736230924) (lf 15302230116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 135802505339063) (lf 12839366271999406604316) (lf 17114816731)) (node (node (lf 15235063971) (lf 15435874371) (lf 15235063971) (lf 15235063971)) (lf 7084401006900703232156) (lf 15504007331) (lf 3244303))) (node (node (node (lf 22541129293829) (lf 3514795) (lf 22541129293829) (lf 22541129293829)) (lf 102816082649251) (lf 12027736546106338197510) (lf 132507057823949)) (node (node (lf 1243008891726479364) (lf 16107233392) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 132503030833297) (lf 1728595) (lf 679987)) (node (node (lf 2080595991) (lf 131953475846196) (lf 2080595991) (lf 2080595991)) (lf 12953526453) (lf 139103053652125) (lf 2089087)) (node (node (lf 99517413499043) (lf 16107044943) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 1044961022799544484) (lf 3522845))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 103915460010125) (lf 876623) (lf 69826572574827)) (node (node (lf 10805764233) (lf 123155772080156) (lf 10805764233) (lf 10805764233)) (lf 12550840499) (lf 48934106488855) (lf 974935)) (node (node (lf 53328528793629) (lf 105565599039546) (lf 53328528793629) (lf 53328528793629)) (lf 9224218816401005428890) (lf 8265145767599913156766) (lf 141304359002305)) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 9076870067985174806694) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 141300197630113) (lf 15638241449)) (node (node (lf 1187857) (lf 10469212167) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 15906480325) (lf 1974385)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 103366442524836) (lf 16846135515) (lf 2056315)) (node (node (lf 12953329809) (lf 131954281152576) (lf 12953329809) (lf 12953329809)) (lf 103916399599773) (lf 1013431976714698912) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3211609) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 1459208065340948484) (lf 68726792478821)) (node (node (lf 14027202705) (lf 1695751) (lf 14027202705) (lf 14027202705)) (lf 11216124835161333678096) (lf 12396716473473078771788) (lf 9445818464107210014896)) (node (node (lf 121508719730843) (lf 17047060606) (lf 121508719730843) (lf 121508719730843)) (lf 9076653869361651925158) (lf 16980353243) (lf 2072701)) (node (node (lf 15235113123) (lf 16912449603) (lf 15235113123) (lf 15235113123)) (lf 35738356244527) (lf 59930430972003) (lf 3490065))) (node (node (node (lf 9731907717) (lf 3424613) (lf 9731907717) (lf 9731907717)) (lf 1053944579064430763) (lf 15637995717) (lf 132507057627309)) (node (node (lf 10256632915856606773254) (lf 17046757502) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 132504104607889) (lf 1728659) (lf 2023635)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 69825498701855) (lf 14093884496544365527102)) (node (node (lf 95119098552453) (lf 17046683727) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117051) (lf 61029942616103) (lf 3227941))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 1679555) (lf 69826438324327)) (node (node (lf 10738647176) (lf 138548935098396) (lf 10738647176) (lf 10738647176)) (lf 12282388643) (lf 103367511432038389123694614) (lf 8523800631)) (node (node (lf 53330676293661) (lf 13893058618) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 53332690051161) (lf 141304224686305)) (node (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 57731273498665) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128485) (lf 9445602264933595480224) (lf 7315742763)) (node (node (lf 5435957257) (lf 1409031) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 15906480269) (lf 62129722695729)) (node (node (lf 981886983952621714) (lf 12483657786) (lf 981886983952621714) (lf 981886983952621714)) (lf 65424633159703) (lf 14967070875) (lf 8389615675)) (node (node (lf 8265006124671624773776) (lf 1597519) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 1153045214430625952) (lf 3449251))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (lf 1400875) (lf 1876165) (lf 13429734148749317144652)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 990879889489084556) (lf 12080144436) (lf 990879889489084556) (lf 990879889489084556)) (lf 9076653868811560468630) (lf 16980386013) (lf 14020088513050138345532)) (node (node (lf 55528894275619) (lf 14362001487) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 13134568226422340206628) (lf 3227927))) (node (node (node (lf 11342585993) (lf 3309933) (lf 11342585993) (lf 11342585993)) (lf 130304007577771) (lf 15637979273) (lf 139104127393965)) (node (node (lf 14429642899) (lf 100066027552796) (lf 14429642899) (lf 14429642899)) (lf 1466419) (lf 14765670596) (lf 2056371)) (node (node (lf 10671579287) (lf 13893025846) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 105785658223678075989245982) (lf 9445881521099734106334)) (node (node (lf 125905424130181) (lf 126458199326806) (lf 125905424130181) (lf 125905424130181)) (lf 140200686117039) (lf 127008828350631) (lf 3309863))) (node (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 8707709976289488437388) (lf 1925327) (lf 132507192090799)) (node (node (lf 12349341832) (lf 100066832859176) (lf 12349341832) (lf 12349341832)) (lf 6863008549520194945170) (lf 1108007568553951382) (lf 17114783975)) (node (node (lf 10805829789) (lf 126456320278586) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 12986944728738600517712) (lf 1157564759124345056)) (node (node (lf 96218610196643) (lf 138554572243056) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779502624) (lf 7584161893) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p2464635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc19d4b298de22aea593c72b06d52c96378870e96470b841844b218b4617d42e04abf81a2013455f4b1f87ba1c0c3b04b1d8bea1c3258dc01f163310b42178464962f1bc458ac2e10645127e13a8277093e01ca589cadd01b12c461ea8094961f0814581cb0307b22c3636c833c9617080417b833496130a54583c15b01292c16216842f08ee2684266846296070f6419a4afd857e081411d47cf895a12bc23347a58f4a1f3a57cc20701292b4e068804d15a52bce3768aba954b10fc57885ce8f6b0afc04a43ff9102215218fc1cb061d0c761eb836a86370404068809d0136013c03c8077004e00940148021154a0c7418f831b0f6a2bcc1ff88fd11f62be44888afd0be22b9c48a860d1226168c2e088550f3a20542024b018caa1d1a57ec04f122201dc03c8aa5113a242c483831f01a2025c0268ae7122a03dc002890f098a061c2338469012a10e415e8afd0c8a291c2438aff89aa138257ec6bf0d72164c34184e109a6114a57cc89d120e078c57c8ae315f710fc2e74af98dc21b8c2d580c9003d2bce027807700f22a9418d831f01a2026c01380250046013447d8aaf11fa2bcc18487f70f3e1f2c47e891112062be4556caad01ed2be6485890715ea245c1d2870f0bfe24543bc865515ef1d1c3a68727144d2bd61c3852b025d2bce027807700f22a9418f8ae3009e240c48580d1012e013421f846915e2172c32e8651099a066c07b4af18dc2138a56cc4c50efa1afa3dac1010f6a2b62577c3850e811ed601280270136027403b8079009e2a9418e831b07fe0c7c0f880d10046013401087b515db2bb430c861115ce28644fc4aed81f60d444a088a512362b9c4a782c9046e072400f84d701920bf4270893b0a460ddc5654aeb88a2119a563c4c50d7d1f7638084fe8f6b01dc03c804f154a0c7c571804d03e20094013809b013a01dc03c804f154a0c7418d83ff158a0c7c0688023004208dc11c83511236252c3878ac7129a169c3da825f0b990016552831f000a000c000870f0bea07f43ee87950f82036456fc5070e212b66026802300520094013804f0136034408081f100ee01e4552831f00420c6c56c8adf06121fdc3fc879f0f421f2c42c80fb06a62bac2f886110b82168c4ca4aeb81f60d4c49088b113122b8400f81c915d308dc5738ada95c3135c06482fd09c225bc2918ae095cf17fc3874ae594322652571c5f10e1d2b861bd812e95bf07c4026809701a2189256ec7bd10f61f0a521ca4310a92b6e56d82c50592265a56dc92105a624ca56ccac101f52b5e32d874695ab076430b823687ff0e041ff8303159f285c40a46258c4a2b3c0ec8ad3957e2482567c993157f0d4c07d4625957e185c11b823906a626244c68921087e0b242e985cf08d2189432e86e1099a291c26f43ff87020ffa3f5c87b0fd52b362b28520957f264c497835315991ed655f8907113a23ec48888fd087e078c27186e10dca135c3da4abf959e2afc5658523158a2b444a58617087e138437085ce95a30d4407d4acf95822abc562893d12362b361628232957f0dcc1bb8385157e2b14566894b12a2246c30b872b0cb60dbc37185cc959b0d44177830e959704bc1ff8ac994861f22563cac50be208e411b8351123617e4164894e958b2b144a581d912352b165538ac383aa24ba560c35106a624f255fc97d154e24ea55ec4c508cd2aee2fc870e95731b8426f4ab7898a167a55ac4d70191215e43b8856956725cc456801e9563264c0cd89e6955f2aa407d4aad9206066c4874aab85a608ea554c34f06a2240a553c61706a2077411c4aa5800a000c00080d703f61f0443187dc9547222c3a94aa18ea22a7e53f8846953b16c43734a9b82c6046a54cc6d9062121a64468868952f0f243aa4a95810211cc3d6887b10492a4e2428550952328dc1924a8f8e8e1d243258a26951b15343a44a8b8e4a1d1a544c53f09c121fe51f8406909b213c42648498b0221fc4408848950f134c280486b947a21aa542ca7f10d12a0e179831094d729ac445485d90ee2172540c44909c9201e3d2880694ff22344454a7d90ba21dc4484a7b8e561b9a53cc5a70c16179a53bc2f305e2007a53ac5530ea129ce17c801e94e3134c27f4a6f8a9a1d2a536c891100721dc4014833912221dc4194a6b911a204a534c5450a6a121a3fec7a50ff9299e446887c94cb135c2704a63837608f2530c1990129297e26984fa90e321c43684a5d85a6061421047b58372007a3cdc0810f361ed252dc06d01712966089801e94af06c410a4a558312067404a4a538ca2078c2e64a5185aa293e02f823a949b070c1824a4b943e220a524c2e3060d291e298853d090d291651f84029487220440a4a418e7a28fe40a8a3d910221fa51dc6ed0e1d28e6446885a946f204c51ac88d0ffd28ce007801903d528c600580810f1621ec3d6478f80161e443c74a2f8b7e28b63fc8a2b90de2162514c2e1060d206e3d2881a944f14dc2a48486944b002c239878f10ea209a511c53f0e8928861d08746943f1e7c3fb4a1d8e3e1cea50dc4cb05aa1af250cc5f50e1d285e44087f4942b020415a8a138f5621e43f84a118be21c4a507c39706be09ea339c60f041208ea241c483003d07e60fc86730bb5283621f84de9417258428389629413281c4f885f913e5281e2ff85f513f128164b285ff12d1) (ReplayFast.packedGroup 6 0x25458788de818f00840268023004a009c04b809b013a034400081b5165a0d2c1a98ac112ae0b845918ac700ee1fdc4b78373070e1e7c4cc87cb0256148c07b872b06a624844c488b1159226343ff8309012a0ae4122849f0392007c06384e0958f0b8c1bd8076958b0f4c5884aad81a203ea3d3c5550ea90c6e48e8b51124106d607d834b036a239c44c88eb11ba237c59187f50f3a2054429837307060dd447b88e111b61cac56487a7012a0c6c1b4836b049229623ffc15706111e9e122836906370ecc20241b581f6001c002837306ee0e1449d895101ee25044528ac90e56246c1a589390de225141fb830902ae067c04a82b9048a0da424f829f04622b14573894f0eee06d2184c36b06de056c556412985720252003c3810252001c185430387ce0ce2115c24507d20db41b4810f158d01e610283e3066901de0948303000f287c3e54005845604a2000c0d1009e0134003800111b20c6c47e800512062aa41844005809a013c0688001063623f400388d9013a026c03c807701f603dc1a2818f11fe243c3788b5d06e60e4c09d84071202139c40983b505d210fc3d389110ffe00141914b5d920e008444e80d1020229dc55a801f062a073c47d431b809e000400388d90636240c0c680d1009a03da5adc6e109c10006068804d15a20002589c4b90b3d1f1639387c38e52121a3c8c6f115bd000600380d1009a1f0c000893d11ba2b04184c18d01f9000600380d1004e00a40268021000204163fc87a110b203ec1a58353131222c447189570de22c9438885f101ee2cc40c7899313222c842838995131e000e2698b3a8003001c03b8027004a000c0008b230612035c17187bf020a1e443e24ae18c2e2cc23e1c02101360274596834b063624e400388dd114a034402680f7031e2524378894100ee009c01487c30f3a2154388870f0a0e17c44a38b3109a6252c59d8b2112991f0e3788003000220542028711076a141c58981048f1b1bc4388431b86361fd43ce8815000e0404068809d0136025c03b8027004a0134001800110a610141b9838306ea0ecc08287c30f1a1ef406b80d90de22c941e087110be2141c58c87cf15c203dc0bf818f13da230c4f7892d12f60254392824506d92b8647788f711f2236c3b68ae096b30b2446d4b5786ea247a5aaca7f10f92d4e1ef83e1012921a611d81a90479216e434885a96a30f4419c4b4f840a025218dc00700ee009c012800300020c2c184837505c20c6c0824b43858208ea57bc38312692bd616481d904792b2617e8ac785f6007a556c29b012919fe0e68238800f013402780d1000e19fc55685f101f60d145574aad800e013c02680d10cfe23f456489030be22ab4557cb2511fd2ab61a480fa8cff013c068804d0cfe2abc0268023004a009c027809b01a2001c33f89031216241c47e8ac711f62ab43bc8655074a2bda563c007009e23f4003804f009a034433f8023004a009c04d8ac7155b245c1c3830b0fee1e7c3e58af515592b1e003804f122a0134068867f120623ec07d834911fe1bc438785ff0bf22444489843f0cb61f262d385ca8cff00840268023004a025c027809b013a03440808007168622744838a77158e245448580f7156a007c5a78917070a101c40a879d0f9204bc291852b09ce138448784390dae1b8426984d5098a061c2438467012a114c33f820b0bcd2d3e0278007120e008444e80d1020229dc55a801f169a23ea5a1c007009e0094013809b013a2d0a563cb2d00420094013804f013602740688101000e22744838ac711fa29dc1a288ff0de22ad400f88fb039e2a945a44b4d87522d2e0e7831496932b9c4884b478cb617325a2c6ed0dde244c228890c96872b1c47e4b41839e2b2a59fc6330d712cf6377871096670b2432a86be964f0754164823c95db125c24a874495bb082411c4acb87520c3a563c38110a506d632a82c9158d001e0da800715930e0404e809b004e0094429c30b15961fd2411c7250e8913be4ff8a010e4a196c3a2444d8d021d8218dcadd01ad08ae5648406800f0c6c03d8077004e00a40038003000208ac2f88aed0c22185c4a6894b0dda168c2e088530f4e216c2ee870d09de036422687c110c6208a576c35116592b2e3ce8815080d08ae068804d04562b444524a438bfe1c32115c1b50202034404e809b004e00940148023009a00845998ad1128203ec1a589390de22cf459f8acb003e290c1158aed07660ed41e0893b12a6092417d873106e1290e52182369597135c06482fd09c224ec2918377076a2b2a521c203036625345938a4316412cfe1a5893912820724114801f15da0ecc1da83c11276254c17e873104c30dc4130836a967b2504598894a964f101c202837306ee0e141d9893b164e254259dc4510e0a140259cc5ff166f1bbc3864b358dde1c3a599cb2d06a2246a598c43f154a073400f8b2f89ae138a596c0d1009a03ea574c71f0e792b863928a8e95a71b4c1b54abf90de2212312c77b084506d60688027004a00a40268abf01f60d2c560895716461fe43d08859036a184430b89951642264a0dac021009a008c0148025004e025c04d80d102022b4c55f80fb0696255c3788ac116461fe43d088590fee1e7c3e588b113122b8400f81c90c4a06d4101899516422bec4c9462595d218920ffc1c9057207fc11b4b2b8402)) (q (ReplayFast.packedGroup 6 0x2eae1d083109753058c08f47e7902e200c5c147a18f421f9a5d3c0df01912e961048336974707741a6830e9743075449b4b9f81d20cea5cec6f112d9209e4138472973703942804b8b81862e2a5ccc0e506712e5e37689fc972b03941a583389727182c2e640ef81de08ca513c6190d7d1f1639289bd13b21f1439386dd144d2e4637686f113fa25b45c7c0e5167520f61008336905311142e84795907a11cc3ca8828971b01c413f43c783ea0f1c1914a2d8dba28b25c5c15f023d2e261cc824d04f92cc62d3860b166129860c38a60970f039419d4b858b4e1c1422886090bd52e0e37d81f706452e06305823496ff1c7c1da873b147e10025bec03f00820c9a5bdc75516aa1cf25bcc5bf0d8e1cea5bbca370801026e04d8747092a1f125aec53716b920c6446883096eb0bd41e8836a96e7146408d4b71832e0b441a9842096df057405980948f73002c067878910f21ee25b6c3a10e912dae2d3843f0c12173a5b4c1df14e711242e74a478cfa2d9a3cec79d14e6291a5b3c6430d692d86375871096bf19ec2d685e4960b1584570c4d909f5291e58285f111ce226452388f50bfe181447888d90b4e10fc57081df0b9d291e58288ef0be223ac4738b5f11e2180c52388d896b3038404a4a4791de131447588e700ca11a4220889908722d845ac8a4709c12d961e0840096b319ec5b28b590d71299e533880896cb191446d4b63949608aa5b0c6d70dc2135c26a801f090e080c33d85e696bf169c21f85cb0c9e1904523848716bb135426f4b0591de17c447588e7113223cc2fc85f511ea23c42628b0508a62d2621f8460960b23bc2fc88f50bea23c42f888eb11ce2c12598c1cd0b99222e445888d0fe52cb651a887c96470b0404a4b118bae1d4a582c4d3087e137c5238ad58c822b262d485ca94e72b2453988f495931e742f885ff0c0a17e447888d911e6169c56487110dd21bbc37888ed11be114410485ea959317e44798507159223b2539c79d14e61c4428388ed09a62b2447985f511e22b4621f84e29593134c2f888e7113211443828b3b01be29dc00f85af0bd6080c0d488d9154a180c4784a7780b611042324a738be21ba437586ed0dde1bc447c88f311da237c34084510bca17b42d3820911e2180c46c4a598d0208242f34a27944e28b2226c725089928b621c84de90ef0b5c161809490ab132404a4853899616723ffc6eb0e1d1f0e059829701291e7638786e90dda1bbc37888f311da237c26980e508a214023acc2e306ea0c123abc5a30b7d189643d878a8b831844229422b8e321cea063c8771105026e3a687490c86194c3e1407788a22cec37085ea809f1d643608756809b1c8c1ac40278d8a1b2c3aa40258b8228b418240238d0a0b0435e4021831a063c4c840078dee0f24192400583361892000c09d0136013c01380250052008c026802101a200040638907113a001c53b8077122e03ec554834511fe1bc400288d904560dcc1bc88fb12020c540e78a73003d08ae2038711102a1e7407b8855031e243c283890d09a62cec2718913087e2c844884005870a001203bc021009e031c44e8907000e29dc068804d00ee0eac188834511fe1bc438880f7031e243c28387cb121901de00380d1009a01dc1a780fa80ef008c012804f0136000406380070042034404e8097009a2cb448188d9000a0ddc480872b11f60dcc44e890714ee242c03b80f70ffe067a03bc72b113a241c53b8077122a0d1447f86f1062a078c5a440778eee2c02003c04f018e0004068809d0136009c0128023009a23f4115891701f6001c46c8ad10706214a003c007070e240c03b834905c223fa24fc6cb0e7908ae063804f11fa0004068809d0136025c01380250046013401080fb14b2236424f88fd113a242c483890306aa08ac4298375120223ec3958373158f1e8c04a810d07ca0daa52cc89d1216241c0038ac7120624045648ac50e560e3c1b4836b14b223ea568c49f12051e8e12287a2951f10fc2e54a59848a092452c4a8b8ede2a2a52cca59012929ce0878ab48feb16ac2e647cd904a11ca3d1c3e306d104ae3d187cc818f01340688ad1018d04163818338818f034402680c70256041449e849f831a03da202c3e907d60252082c12101a2009c0128029009a008407d834b06a6255c0828b2286bb09041ae424f8ace1c043b1422b85ee29ca095c0c7004201340128027012e026c04e80d1025622944a0822b129203ec1a589390de21c4438785070be2251c59884d31676252c50c894c84570134068849f018d04ae07d834b10a60dcc1c18375025622b445088d311521cac59187f50f3a205445d804b116a2c9420285f10782119c23288d7091e127c266876b151d04ae1c1837301f60d2c582812b0f9e257c0ffc5f1164904ae5ae8095162215d4095824f159225ac48e872b04560ae4122896d06d20dbc375829f021e2b5400f896503fe2b9c30c896896bb05fc07b4b1984920dba588c095049e127c4b1424f96462c943fa85f10f3a2c6440a8ac9080a0ecc1e081b506d20dac127810f003d2c161ba838301f60d2c4c189550de2127c4bd87110a0e25e43e5c54d0f3f134c270449f831e03da0dac72b0e62280a095cb190c322c12063c00101a2027404d8097004e00940148023009a00840da80c711ba238c1a988eb113203f408281851646) (ReplayFast.packedGroup 6 0x1cd408a8531159926d61c582bb059626a24d8c6d915a526b617e8ab482270bf426b80db022603224d4cac5012a04341b349a58e821cec293852d0e36209a4a0c5190e6a25044d0c2fb06dd267e36e84e293131b94272495b85c20c924a0c7350902249417e836e8bd317a436a85ec924b045c24049078dca0bec473c42d09c922ee01a8072916b09ec13a86450ca2007400981ec914326341268013131a09241268899803621ca440c397158d007e467801e90f7230c43d487991a621e243ac8a910e921ce458887290df2294437486d917e21b2431c8cb10c5213e44c884e9087231c421484191ae210241cc89d107120d645088348b8312bc2e044879176121a408c8b9102110be025842e9057012452b4453895e114a227c8bb1055109e2538427089d121e45a8486803b007424340138026121a00dc01b090d007e4da801e90f726a400f48799372007a43ac95b003d21ce4c4801e90df250400f486d934a007a431c9b1003d213e473801e908726b400f4841937a007a41cc907003d20d6492801e9057268400f4811933e007a240c481003d10be217801e886310c400f447788ee007a216c42d003d10ce219801e8f3320443cc47e190221f823e3c8110f8d11ce42184728103210c040400b9086002a410c84310811e4e4318792903f21d441c47db90ea1f6a3ebc8750fad1efe43a87be8f7721d43dd481d90ea20823e6c87b0f991e2e43d878a901721ec40f47ab90f21eaa3f4c81d0fd11ede440880a814f213c05347b3909e20d23d7c86f10d91b4643986d088e720ac23940a78f6e029a040c7b301011eae3d580808f2f1ebc040400b8f2e002a3c9c79300151e663cc800a969f0d2c5a74a6997ee29a2563c2f5158d20962558824813710b404d4b918dd62e4259bc507166d01de382807697131bb450c41f98df607e252ec35314b92d3630c8a5092e725dc4b94afd8c962e22523c76b148d1d5e2fa87568b8310bc2e047a385ea1e8a03cc2f500f12bd61788b4c800f0ba40034aa78c2a2bd233cc34715f9157e0328aa683f701040fd40d7807e035a0fec04103f915762558678886f12a42af442589521572028c425086d00f601e8050889f010c22744b7894a12da06cc03f01b1318e1f38c628f8712cc3e14b6f89622dba5a0c2f11681133625684cc81db011c0764a578532295a109c04904251a3e259868e842301241084215809208522b8c4b10ae11a4625986908d2712cc34945b3886616ca2b9c4b10ae515be258856e88a710bc229469589661a525f4c29d17d131ae1ee8773084131a633885a30bb5319e2b3859898cb1c1422885e4976f11445db47b18f620202312c0d9001618943de4c638e061cc43b44aa388a225e2446c20705491e2e3c5800a8d33223434c8aa298c301541194c5f8c6609da62ec6030c0a27ca62dc603164931665e0810111120d6c407c81d101d315e301870e98ab2604573897c98a717fc5924809911a2022584c0b316111f5607483388f13002c0e3878910f21f52628c4c50b2921c64468870989f0b3c15e8094989b09241b44c4b8e660da252dc06114b520962398679104a21ec4304c49898a165a623c4ff0dc2179a622c35f04e90c6e17a892106920c6438480e50635310e2a984fa81d71c24075833898831b7c3b14c3f808e012446b8703067d30f607284fc97df25dc5f74c3b8c0a1ffa61cc7ff133530de03280fe986b0bd41cb87f698670bd43fbc733049a0da2063c0c70fed30c633e8760985f0f7419e4c2d8922126c35d4c2b8dda17e43864c298ca2174a613c7330c4618a46138760836706cc3734c278db20da22adcb8b01ed15663a8855b0ab22a52612c7730d021ada3e8c0810f5621e43e84c2397ea23ea281c4b1095a167227ec4fd0dae140a610c7190e79307e38284510a0530763788bf48f63218c3d84c1b97ea27aa60cc78d12390db6122836786da1b7c1b34b9d8dd62e7260bc2e11705031e0638bc0982b145c28c836a98271bbc3788960982325ec4c2855512f1296e2648a5a980b01b409e4bfd8cae1aea534cbfd180925ce4b98a6911c1303e30686810d79303633e86450d75302e1a9842298132d4c04a82bb083d2d3e19c833701c22d3a603c0e501f12fb638c8bec980b1af435f849b0c46121a28ac5150a2613ea5cbc6eb172d300e24a849108c129d63368a7498030f6c1ec809497ff1b743af4bfd885a10bc23047b585a21ed25fdc3ed07de02525fcc0e501f92bae0328aea8ecf017c05c47658ece1b4c3b24bf7896612b435e4bf58c0a1c3a5f9c5a70bc92fc630985ca97df22b404a4bed8fee031c39e4beb81a2154c27f4be98c5a09525f3c1c9049209d25f2c24903712f8e38c875497c301b40c5814697bf019411d4bdd8dfe1a042f24b0f868e2c3a5edc5010a0613642b84bd9893a01ca5ebc71f17ab14ac39e4bd38706266a416c82d08e52f4651b8402979f188c35e4bcd85de0e4418a4bcb838618041134bc985c60dd41834bc785c20c9a5e2c6d709bd2f0e2a684e0960f0cec19c829f160d2f061be8ae8977f138c3728314977b0de450e4bbb8dca138a5dcc8590b7d2ede032846496ff0de45bf4a4986fa29225dac0d10aa614125d9c73b176321ac3524a1385960aec04a42b38566284c0404abf8e72216655f8858975f18e439d47ad8f5a02025d6c5a30bb1))) (q (q (ReplayFast.packedGroup 6 0x866170881b0ffa201c10c840099671bdc2f585e503e219b46598b149b471b5c2714da18a4a367e38e873c84330c8c10c83049b3b1c644008803147a224439e857917c5366e20084071ae20ef40bc8a949b330ab40bc84069b2f148c2704c4182b205746204bb197621d02424c637104d18d631a88489b2b0aac6468a9510931c6c39d46758cea19bc54a47bf90921cf2268c4d31419035e26887bf01ad2eb62f986f30ce22eb2634c5f318d1364e37086d51735364611583c11489363e23184350b793106620833897b716a40f640eb89fa14045ed86e502d203aa6c6c1d51595362e49d81c312f9362626984de9b0f16b43734d8589c600c407d4d838a6e13826c0c44109c535fe0bb8582949b0b845264d7d8e5214dc3a4485b90b617623f3c2af07821f9c5b24d759afa329c3258d749afb1d1c3a687271aeb25dc29b8d74813719343a3809b0db6172a6bdc1d103ca120a6bcc5a70bd535de37284e09aeb15246524d7392aa1c7c4b54d71877e1f060b884028f270c9c191879302a61f0406c4d6f87060de449d4d5586f23552250c4bb094135a614c8d689adb35ac43c8c4d85f631326b5c2fd021e0daa6b4c1b104a92c8e16a8b229acf0b841e083249acb07541778391061d2d4617a8b509a5b07046964d63898a11a26b0c6e50a8213826afc53d097e167a062c0c501d935764cf84951925356e37883c1064a3566365875296b30d2460083370672083c5ac4d5785da0d1419d4c318e120394543480b85ee0be42164051805200f4028880b0f512ff616784c317f92a16399877107ce1c0c618487f90fe1d02435c751150a1a82351c22b10d61a8a6aac373070624ec48f831703c2073c5418ab29aa70b341d1841e9aa328ac442873a9a9f1cec43586a09a9b18e40e18d4b8e76292c1824d4985420842083c35906b6187c08387c710592a86550857e9a8f23741d1891a9a8b079c41a4d4381d2136c59d4d418f1a25a269fc66d0ea134f6301892e94a7169c5294d3b8aa62f8a69cc3b91a72100a430c7eb10c2157269cc14b06b534de14488248b4b16942de4d3593c22e144fc43c785d20f1a472c67d0e5a1d7a44bc89711ca2a52699c2a907861002698c60d1a5f1c1c2d7820d0bcd34b63d681bd0f152e0e1bc837d1279217e1748b828c7f0f243a944738c7e11cc42f479593e6279c3b889f68a5f1e54297410587ba0412695c39f073a236a694c4a5095215fa693c2f310e9349625284ab0d41348e4e389ab118a2a52690c4d90dcd347e375870c856f1fc415b4d1d8e060bb41a083dd066d346e4ea801d0026006c43c4d19994e247a68bc64d0e8934563938729195932e66878cb89a2732b43298996997732ec688c6550cbe3432687c64d0cb234364e8801d0026006c00f4cb993e62724329801d002632e2685cd0b19ef195467b4d0b926619344974d098e4e1ca465a489991322482683c3ad1235341637889389a070bb41a0830e9a030ddc67fc177080533f61768341062133ee67c8a010eee27ba67cc76d0ed627aa67bc65b13e533d621884330dcd33ce1d4892099e3275c3b7898a99df1dec3bc89ea99871c143048cc299db270c3bb89ce99d70aa41db840099d3196c3a54ce7895612a43a84cdb885210ac43845578e46155c66d4ce192163382672c1e1062d334e1ba8cd299c70eec3aa4ce18026007400d883899bf29ac2014cdd8ce21bcc3a84cdb879a1d525f8c43b17e1336621d86090b95335e5678304995b26346564cd397920eec6694cd5959e1002651c0131945334e567840299a3204c53f804e999f0f0c1e28796999b19643238cb499971c8c1dd87a6996b251465a4cc992be0074009801b10e9331e14f8212998b1e9c4b046918bca17ac1508690998711442d38b850bca0a8434882110c4606a42e648338ea220cc27847a78dea1e9a40ec6f30ce21d4a213c797103a109a0d7c1af0dcd32960098ca499830e946534cbf874a32f632a874c997724a449986531957004c6554cb98036210a65bc9450e9a1d2432186530e5232d600e801b002621ba656c01d0036004c43948998e921ca43a6865f0c962634656801d113132ce5368752994f25dc653486590ca1572653ccad194d32c627e84ff0096136426d801d086132be310800b80161fbc1204cad8e921d3439387290cbe004a608cc11004d32ae00d801d106932a637084fa994f1d243a687270e52197c652c01d00362aca651c01d0036213a650c8db06ee247a64fc6f70645327637f86870bc9326e4f38603121d32660af80c301d9325e3748a71182532561cb806d04e9324e36e84e09923279c0df89a7138623045184c8f89961dc42cf4c8d855618d454a4c8b83e20c9c068822f81ee08bc07c4c898d0e16b43184c878b3e1d6c2cb407981ba044c07a807900be0252640c3d107160d2464284190576284c0708c80990b0b141a984189907112401b866104fd320617a833506721b4c38383690492084a63fc2491896007263ec2cd0efa107a3fbc2fd0fee006a63dc2fd182a152c087801b0e660daa639cc73138931e626b84de98ef1cd42904c7593de141c4f24c738a0e2702638c5a90dcd31be17e82fb090131b603084c90171099e133826300712fde17282e70f1d2b4e24d8acd892e1392563c735124a0daa52bc2f507ce26f63988368863b1cc418e49b989aa) (ReplayFast.packedGroup 6 0x8141f683369aa306ec1894c698c7235446344dd7846a00bc11d483d85ee20f26e9c209067536e649a837d123529d62288c6514ea13ea18fc2f1063d1a8e31c86a2873f0e7c67e4da58c7236946344db58f3618dc31e882c84ab0a6c12a4c698c72168c2f985be8de71bcc6344db3874e0c5a6d8c4b309621d7a6cfc6230d2935d6032823c9ac7158c39787629a430bdc106833a96f7154c5bd4cc185ee10ba0f6c00f003207b2057c235015e08e2651c3870702266264bc71917a92e7e17c8b9e985f169c0ef81cd085e17aa39fca17147a0c14365873e91d723ac6514c2587062c361578400866b2c3419a4bff8e561cd468d4bb585360a7c0dc4b598e5e1c046904b33895e12c4259870117fe1412575c2f315b30d3c18842ff803a006c009848705fe33d250dc441177d21261d383148fe3186435b45b78e3618dc39d4159943605644b7891f058a16dc4bd83530fe22ccc56c80650e1a17c42fa823b041225fa3f8c9550de221243f8898302b225bc575877915ce2602424ca1b02b225bc42486f112aa0d1c599484990921c3a19ec35305a20afc600809501c20cf2456c0dd01f521263f88983143605644b78977115a17c42fa85ff12fe26043bc82d316b225541a98065109208ec3f981f1040e28d458a83b316e2297404a4b5985a60d1c032867296671ba437686ef0dd625fc4bc8985041203946174ad98a0e0b7c4bc47f19b6616dc4bd852b070e286c0ac896f0be217d42ff897f13020b4c3f888890ffa2126169835300ca08f433981bb0e3a25523f8c7410e7a18cc38c8c25130916de0ac896f0fe21dec2db45ed8dfe17b23f8ca1b02b225bc2da8977115a36cc2f885f50bfe25fc4c084c50efa0b4c56c8db90fe219ec341866914aa126c2cf47f192de25dc45685f10bea17fc4bf8981098a1df456c8db90c8a1a0c52a87f10b3d149e2938d9e85cb0e1c18583050196033436582e5093e1e3c39d85270a5a2122002c353074a0b140024a1b9436240257cc70716b1113633e8b1e813f1c946d486ff089a21dc1ef809e95d70dcc56ecd75123d286e3018db48bdb1a341ef87608b6f14fc660891e82b325dc45681590376070c480891f171225fc30880651b6216dc4bd870f0e222b7c2ff8aeb12f2260426484510e0a0b2452f8a87046e059c57c45b782b206fc0e288ab12e20e040dd81c312022e244bf861100ca15644aa82e1123e16dc18380cb0f1e36c438780650c2206ec4bb88ad12e225d42ff85bb13020b2426282371666081c4c18a61134a2cb42f645b78c2201942ac89551b6225dc45687f3146a1c3c2ff8981059208dc0f88207162a0f044c286810b6e2ed404a897b0ee2286a2dbcdb10c22375c64b455986962b7216fc0650696039407d41599b660b7c2db8381024217fc4c085f512fe180c48085f1143e205c3fc8a2b0fe629fc4bb88ad115625c44ba806502b236c464b8b23176a25ec2628d6308ce10d422885c312f218cc35f86b90eee1dc433686831306261404a87190c7a18dc3a983c3012e15625dacdb10fe629fc51a8adf0e2225e45758451099230c45f78955040e2ed264bc0650fe628d4551895505c217b2551c34b01c203f20acc603120201942ff89810bea25fc5518dd302b205746eb82a7192e37661a586729547180c48080650bfe26042fa897f0be20fdc4bb88ad1646376c0cf8dd909921bbc55184669bb713146b18a61086a1a0c59f85c29bb30fdc4bd819f09922bac3884dd7830e05744bd87110a0e25e42288dd58e0a297a2f6c8ad12ee01946e789550de203dc64580d1064a0ecc1e089850d021bfc2f385ed1b7a1b6c5ad84510ed21fc428981670add374e0b584069ba303fc0ac80fa9b9f0d2c104823b01fe03ec0ac8b2285bf0e044bb88ad060a0b7c17089551b9e17c430185f50bfe24044bf8981069608240328707067608ec0708b229b9f1b143874db38e1e1bb46d94dcb8fb61e5a2dbc5a312fe16dc3088dcb120116de2d1897f0d8616842db897b1b962404388850712f21c1422885eb150e29dc10180df156537363b586ff0899372e3618c568b6f372c4c084c50b6d372e3618ae68b6f16dc4c186c3123e2ccc6e4cc5712012bae2838aeb12f116de36383811b961cec2db8dc89b971b0c36688890ffa0c142dc870e9b93168c6d94b338eee2cca6e3c1bf038a2fdc3c58dc581960c1a6e1c1bf0f1d370630387c894a7181c5294dbf8a9e194c3a5425984fe09d432282589b7706446dd4d5b8cf616b46324bb58e0a17a42f5866d0d021b844c283c11ab62ed40274dbd8cf616b42f34db792ee14ec6db4dbb830202526dcc77d098a1af242ac5a7170a352463246a58b4e19440ec85cc813f303c6d48854813b027404f86a4981706346054db78a9e3292620c3dd0e06107420d8c410f8536d66d38db392fe1c3c6d8c6f112aa1bbc6d689789b5f114427d4dad88a230c26d5c5670ee21d7a6d4c6810dfe1d7c0b487609b4f1bb454fc5fd0e1d1fc64bb853d0a62329238ec2e1060914a616486b6856b0ef41df87ab0fe21c7429285291b2a0ad238ec7ab0fe21cf43a0871d153e0ad26d2c859045532361588a9f8c7632320fac1f503e628c2526c2f105e62aca3f3c755153e160233bc1f707821bdc38c82e107062c543f382191002222444a8a170e761cf43a98be3149a123433b850d08e5)) (q (ReplayFast.packedGroup 6 0x20a43988b971c7238f662b89f09c7317f41cb85fb189a1cc471e4e3184920e5c1b3810d002e004458c8c7f00e2313436e8a1315a609ea2fdc2731c720e5c00b8011163209245da82fb109238c445a85fa9c7f2fd44b44e319c720e5c00b8011163209241398bb505f6212458489a106c238c42fd4e3984e60e5c00b8be7058e2c2414a8e39134117ee71f83e70bf62abc2fd8da7164a259a71fc5fb1c79283e6128a0f102d38f65cb870e9c771cac546460191fa244448b89151232244c3008902976b07445da827c8e7f0e0c200873f102938c617d8249072e0da41b7816104e6005c0088b19189e38ec45a482983a2197441447a78e321e9a4d0c249002e004458c8397028626842a5801c976b192471842738492005c0088b19072e0bec038806d003a2b1420285b113421ccc0b0888107ea2ed415182730c6138ee124801700222c641cb82fb03922f9c64a8071003a16c44d08bb51c73058404a4e37802e004458c83970e5615343a58e338cbe192c00e48b584f6195c45a4849839e2122718c65d0039331666289628c030e0c6d245fb9c6218044f885fb13e518062fb860113f138c648889150be6244a2e2c6390b8938be21c854b09bd35ce3a3849b0e91354e0a08145015601d263ec3c9193d317e1778310952711ec5494c098a6e15246644bf7819a2fda58cc39702221cd46378b18941f181442b85bf0d862fd24dec3d71379241e1e983668273063409c44938d7a124c35b4139827224746048a0f1152051c038806f0282241c7174a0f9812247416681391152257c562806d0286283c08886570c8a3322604c139028224740a3806d12aa32fc4b58c09127235cc16688a912be31f4080837d05c60ecc0b0835b012a2034404829b143e21f4182873b0376317a604c139123a30240a3806f05220c42604c1391aa630240a04d53923a04e463ecc7d1aa61dcc7184c09869a23fc48e81391152257c20881611c6630245ce814700de315c14889651c6b078c4244e3380da051a718cb9d0e2213842698a0a9c5f044466487331c5d349e12989a098f704440a144998c861d32206c06f04fd0a461788d2682bf1d541488750827304e449c85391c5610340c684991c660bc41798875069e0c5c63d8e31006603d40af813c9c6704e456c893889330bbc188841109322472128c3d304a20da2718c31706222a0c178811f10ea00cc09e440d831a10346a9891c881b152c09c89391152257c7188877059a0b5c2068161062e04f401980749c630d3c2114139827238c471a82c3083e0f7c7194e359c5622a44af8e37012a38d4322891c9c6f38dc166891c9c6f38c409c841f07c238ca71ace311c560b5c719867d09921aea719ce310a8238ac4b68b9d16c2282c605870f11fe356c2fe89669c6338ac3b98b9d12da1df45b0870f1416356c4b38da70bea23fc4b286411bdd04e671888a912be36ec0c08877026604e40c885231c5638cc4aa82e317820df444487fd060a38d4123891c9c6b06ec13a891c9c672b1412883669c6315344b54e2f9ad60da4129887493431ccc4d04e2d9ab6259a715c54b0a723322714c24504e9389e39a811106d5312e3148c4a80d30644034814698f7011418b8a83005e120c563c2f1062112661c982ef062a257c0e781e110ea005426b810f1ad631ec56384e5028a1ccc24c8cc89c4b27dc1e089649c4707040de878e9c431bfc2f485e50db616bc58f85ed04211f461a4833882f71f440bd4e1f839e078443c4be585f616bc0e48be49acf1bdc6b34e1d8cae191468d4e1b8222051270cc24d0c8a385e33d863098ef044463b4e1595e2172a709ca8f1c2310fc5784e0f8f8a383629b87449b9f0d4c02f80f4806b111c01a4079802a01e212ac01504a92a262698a889b2b1cc4396872f194919ae25784b30bd1198e331847b0cd50fe61588d94856b0fe415a4a758e0a29d2641c60f1b9d00d601a8c828ceb12ac33a41f5808207d2419c6f5106501e61a58078813f1dac04f4d6d872e35b244bc8e9112d26a61c689a898ff0bec63f4b0785b62c1a617c60b185d2f5e1bf8bd690ab182442a4df38dde2b7a563cc6f158d241e17e890684ab1cd412a4ddb858e37ca6e0c7031bb536ae3808daa97371c245cd4cd98b4e33625f8c64f17e12e9e26d8ba6973f1c245cf4d5b8c1a356a6a3c64d1b8134ae6958d469a23192c6884d0f8c8e343a644c72d191132fe3bc8cbe993b16b464e4cab925232aa652c97719492ffe3998bfe949b0bbc52648bb893222ea2e0c04b0b81114e02584529c171b4c36a829b054618c2704c397028e0504037810f10810ede2008407076e05e43cb4dfb93b2004c6fd409b8742026a703c1db062538166c28e039ba203b2700c24d06dd37fe32587469bfb19345474bd197a22c526fdc9d9003a006c4204df9875a192c3a64255822e0bf400c800f090a2b1c12a836e9bef1b542e64c6185a231826fac3d105ea0cda6f9c1d718c137c630b85ca9bdf10fc564c617159135e63058d789bdb191c3a34deb85ea08141f183369bd316bc2194de78dca13ea02ac2d100aa08f26f2c5af0406179a6f1ca3d0e8137861cb810f0289377e19d8165066d216e38c87508d43216c3504ddd89ae2164372831290b3072c0ed84308b7b138c27084350a4616f442c874085b7011c024833a815f08d405782da9bb7) (ReplayFast.packedGroup 6 0x21f44448a350ffa397438e447d81121d0431c8e31139111d60b5847d08fe11d4291812711d6043c1cb81409c631c3c2f88e309873257c72b8c38889f24a472d844e9cbb00ac4ce88b70946100c4ad8b15017a05340d18a30889f022461e890b095e12b438785f10bf227342ff84610c022724221844e9cb712cc2588c630de2257a72cc95f102628d43788e571872024658a81f101121c3c2f885f90121395e04486e90dfe2aec4e64e4d8112100461c86ff1652273261ec089187a30744af4c3d81122fd43778c3d1381392e1ee876898e718ec2968740976b12c425986eb0de22ed44ec4bf78a0e1c32185cbf706152cce26984e28f9f31cc38087ce89e7133c27949d183a6079c282c4d7086106c60d882108113393404484b3095a14144e886b91c9612b44e88b33095e118421f8c57139136561768a0f868a0c4a044c08912511f3e25784b11b2902264e88e4d0a0a12b425986b90d6a02243e7895f095e12c41668783141e1e346caca5f18e5283e164890b0dfe283a63fc5fd164930e625884750966365252bc0dd06751f3e3e78c390e211f3e25784b109661ba437686ef139a27042f280e514ad024e3768db1012319ac4e640899c9a14144e884ad09661ae435a877918fe1dac3bb808913b226341538093012225dc72b837512522514164890b15ea0b64108866b141d0b66176834506210246726850513a212b425986b90d6a1de463f876b0eee02244ec8b61095e11f40498091096231cc61c84fd07ea037c3e58a5f023626c2044c9d9131a0a9c23e8093011211fc23a83731cae32941cc87cf05b1395e4e284af09620eec2008813146a29fc6658711138213f461c80d1000e257a5ccc709173139562a3839b0e99394e1da8d0099ff0e0467f4e51872a0c4261ec4af096230f2727c1e3179932a665485ee96671bac599877113b139362f889d10e1e1bb430689cc9c97242c1648928881b075c2064e45895e12cc36d86d30bdd31f61748c7c9bab12bc2588dd4844b0a141124c39895e12c472246b187a21072282c9d10a0a1ac45718b33895e12c425986e90dd61bb437886ef13b227344af89c10eca30e459986db066617ba63fc6e90dd631fc4ec4e498a7e1652723cb2512bd283e6d389cc8a0b283c72389c90c06085c4e884af012612c42598e4913b22e244e68bdd0cd61bfc36d86e10b5e1da410883330a0a2cd44e04e49941e391c41489c89c8f274432889289c8b30f463945038336140a720c3830455283e4e8890b125239043288a0f13912de623e847f096211d4259871f0e32329463189d8941f2de45074e4193a224a448582c91b62390425984ad1c872b8c35e4e4193a21ac43e7890a9c7f2cb41154db18dda1bc46d84e398686359271bc0bd064d1f3e03287ce9c6312bc2568b489b632734104895e993f0b841e08c9e9b2b0ecc1da8d950ed131fe392876b1b6130e63818db097d71d3c1fa4bb598c6257a5bcc60f0cd52c665b28a3f0455295e3708504941f2e244e649a18f6e20023f2c34d063d1f8e15186928bf7377c6f580948653317448a43219296180c47e427d93e2070c4a6427386521b1419042698ff2287c515888316f108865f58754825317fc3ff4011872e005c0088b19049209cc5da8e37025218042fd822113ea180c3f2860314ae09f2110c397002e004458c824904e62ed409486010bf60bec4248269116a317411087ff18ba280452b86a3964a25a2110c397002e004458c824904e62ed409486010bf60bec4248269116a317411087ff12a6295c592893884430e5c00b8011163209241398bb5025218042fd82fb109209a445a8c5d0ffe04a430082730bf6005c17d83970492004458c8bb510921a8c2d78221037206ec13488b504f618cc62e83b30fc6268452b8a0f14832c944b24a0f941e2c944ab49a193ee283c4cd47e3937a0f4439fcb9d0e1d09a617d8249025216bc11081b90d46180413985fb10920e5c00b801116322ed415389b504d22c244d08161189e1f8c62e85af037206ec1d981470a46152c39f8c8900391cfe61c8a410e7e1ffc4fb4a41929e28041c187191482100239fc6390ffe1cfc4a947e3802e09cc12481290c0217ec71b839700222c645da89f50c061f8c52b87e58ffe280a3f1ce370492005c13981290c0217ec1cb801116322ed45f2427d964a25aa110c6a3076604a430082730bf60bec4248397002e004458c8249176a07c40d4820d04ea09f41538b090c6626840b08c4f18fe08844f983ff983a2592110c603038608843f187e5146a0ffc2df86cd0d860c8c71f4c7f9296316c49c4be593ea316c4b548298c061ffa351c397002e004458c8c7f0a96324c62646718706255a139c01700222c641cb807104e631fa300c20317c917ee1cb801700222c641248bb50bf618040868367161226822fdc2fb10920e5c00b8011163209245da8911116a17ea300c911072e313c2fdc9150bfe1ffc48c8a57155d04a671b82fb1092092400b801116320e5c2fd8c4d18fe0d9c36d873100e220a40868e39025223f448889131232180448b85f50ce118061cb801700222c642fd8c7f00e209241b3810d025238e462686db10521cc471b82fb109209d445a81bb1c621802338c2a7136a313c4818915070619c43514129802e2f9c16381289c730e5c2fd8c4d0db6005c0088b1918fe)))) (q (q (q (ReplayFast.packedGroup 6 0x19fe100867e9cff134c5684c7198e23752012c6c30d8a009273ec05301fd39e60308e789cf7018404a4e79831603fa2f9c38102ee17ca73bc0590696082419a833b1bae2b1407a4e758c162da2739c05901f534de30e8d369ce305ac0484e6f97c222022e0c5ef0b82179a736c6810bd1399634385ad0bdd2e0e1808e6517060e0c4b74e659cca2662730ce6111c30e041ba88e09cd71dbc3928bfa9cd3005400688629ccf278c1be8978836b0c0436d86dd0e4a1cc40da8999170625ba732c3751305398e29d854f199139864b7837b11c5397e37686ef13bd39761b987490e8e24743258c089baf1b8c10485eb1bae330272dc72d18e1396630585a716d2392c3734e578ed61d2263bc5491c6119ae269896b12aa237c335891d0e4a1d2c32f864b18ee3322726c3e705ea0cfa725c209198235e2724c44f0959391e102809498ef15ac63b4e4587360daa717c4d31c5d330617c8cc09c77006c00f4e399baa137a719c013003600744364e318036004c00e887a9c43004c0f44e198dde304c58f89e09bab112422284871b77006c00e842c963f1dcc3408b1e9b63006c00e8dab8026218a6cec43f0b4e18246a38a8f13c2343c2698537141912f636184bc9b2315346744d518ee61144340860d1c41352e2a5898c9a271a046d5430385ea0c0a668c9df13c213146684cd784d20c12668c6810c1a1ad2658c3b31b99328e2f88bdd18b9320e22084e699030e0c63141b587060dd43388983036a0bd43734c638d821b1430485a716d6313e54781bb0c66352a621c3ad19d131064cb86431a2530f6023804b0a0130e653087630ec215b4600c68501292fee6208b1e97e7011c024833497db1f145464bd58d821b146a64bd38d02179a5dac3a512392e562a48cac89bb1b8426e85d09703114462145fb8d822f52044c0890bf51ed604487b48137022404d4b79811238ca45ac089116900460448010867b022419e42ff81120bfa075c08901d52d4e0448c82969f02246dd409f8112027a57cc08915f12c8e0448b2280270224009401b8112006a3fbc0890fed01e60448078942702245094b49811232c24dac089136926a604489a8803b022400e4b0981123202583c08918012b160448b0894c302245fd44058112101252ac08916a528c60448b4e945f022462749d981122c1a43bc08910ed27560448a60939b022452a430981120c22440c089110127260448ac4812b022404a49c58b4e194454749c1945e0c124cec9fb07062652338c67112d512f60e186390b7d10f657b892080af015c21e84bd08d1263622384e691ef328c47b838311c525de5e98a0292bf022461987f7002633d24a2c54d089e093446d4929985e2e02485c1d7046e00c427348eb873638ea45bc6391a9d207628e86e68f9f2fb418246758b5a1ccc70c466b92d6153446f45f38d8a335c20345a18d821b141c18d4c896310fc27344af8cb624aa256c8f70a9614e468d444f8a9a14dc2a488ea81230eec048409385ea0cea048c3750805022604889d5011212b43b6809313b1022604484af0962113c4e08a5f1baa1c044e6863b13b1113e04489c50a0e2ce422789c8895b02444ea84ad096239222bcc3990e95140e1da840089671c2417a8b94894705e4158840688fb0634642447583b60c5a048c47d01262764048898d08ea12c425986e91b621bb437889cd12be3914725447d8e22024c4ec8091131a1f3c3ba85028127024c227c475095e12b430b8b488127022409489c88123113c048895f012627246298088889f024c4e4808906f225dc2ff8bb50e1d024e04986e91c61024e23a8093089e25dc23e895f01220e0c4a28e391251113e1bc844e88fb024c5924475987a242a227c0911c8d024e04484af096617c42fc8bf31399024604882ed187a242c1a1809313920774189409381122de431c873b1106215c0488475139a1c1c1768c3d12160d0c25784b3041219ac2f785f10b4235442df4091811230f448584af096617cc4e68091139218e404989d90dfe113c4af82090cd617bc2f885a10dc216f2227c9450112113c4bb871f0122272431c873b11121ff440d887d10120b8c4ce88b709460ed45bf8a290e3a34e41ad82b1055600ac0df80bf1461024e4a28089089e25dc38f8091139218e439d85f3139a0eec2bc847d12bd02462f989cd128a30f448584af0966182c2d3866b012617940f882090dfe257c4ec83c101222f422f9caf3011111d604485f31475113e4a2844f13b211d41e0895f13b215e44e680890c7717e43ff4475928a113c4ec8719011230f4485847519be20744e6857912be1bdc6c88bd10c7207c433a89c88af330f42bc890a88eb2514227809112be276438c8089187a242c31d863908ea2724610887d14fe20744e682090ceb182c335463b8e32022461e890b1c8221f453f881d139a15e6104866b08ff17c43ff447582d62764044899d116e128c31d847502e205e42bc8525191a19d4668840088eb0fdc23a409182d60fdc048847588ea271223ec6f70e32022443e8889146a29fc40d87fd162a1d4c5b2871d14520a3c1588e5c88eb1cdc0448697095a12c43c0859c8123276437b8d9d0121113e25884b318c6257c37884b30962318c4af8c39089e28a43f98a350121113e04484b30962318c4af8e59089e30e42018e4d12520aac158847508fa) (ReplayFast.packedGroup 6 0x29ae3a4874b14b719543c249738e0e34824afcaf712351b1647e8383122d19ae5ab891a8be71cac3a345bf82be20943a845a1959e1d6225ecd0114d6332a0dac7271b0d00960da86ed004a12be4f4833d972e1ba472f86f114b6259a012c1b51cbe1bb4378896701ca2e5c374802507ba0d243e886e505f212f2012c1b51cbe1bb4378896705be009218dc06501f500960da86ed12260c6c4f88603060209f44ca86f1172e397c37586c10d8a1ba401289fb095e3aaa012c1b51cbe1bb426986030f9623cc1c08025086a138a18dc1b50dda26540da86ed063627e421f861312622bc432885ca863706d437689131cbe0c04157831b13e209f42d085f313f61f2c479431b836a39fc72f41b58de206d42df4269821e03220dacdad063606d473b86ef0d821ba44f1890d0696082413483dd1bea3a8c41e8bf3066e399c06e80e11d120cf437186df088e21b40cb8c611bae170470c89dd006617c433686390ece12d46a7431b86361bc42dfc6e91cee304c0da88ff08a201943088bb7193a119c2478cc90ad62b8218dce770e4a06d437786e906361dbc1ee83490bda2fcc55f8421067a301c48644bd85ee03946188d85085d111e3718e751c950c6e6d68269836a39dc377898f121a09a41d983e712f20dd4104834b00ca18442ac823b03760a9c66a875884d31bbc0da890d04120d2c73b86e91d462fcc41e80dd01c221b47448ddb125506d613481b5042e39dc378831b182625ac22384bd12ca2f546a88968897b318c223cc13036a39dc37886c106e60df41c3895511be24741eb8011031a04e474d896910ea181403781470a46134c7158ad11d1e259431984bc863706d473b83dd06922fcc2df8e77036a0f741a48bf30dde1ba418d86df0e5a1cbc3e883371c6603741068477088e267a18dc6ef04d2278c360831b0d8a06d473b8e191a9a318c4ee431b8dde06d41348e7707ba0d245f9831b0b7f03945818c068637278c733838711da24ac0c68b0884d306d473b86f10d861b14134831b0cd6257c4b2860303860c143fc8a2b0b7e18cc5da8a8a92bf39dc39281b50ede1bc448e83a515ad19ae73b81b50dd20f7407287d10dca2e3a18dce77036a1dbc39286f106e639741ee834917e639aa134ce77036a1dbc39286ef18260f741a48bf317f60e9449541b59cee1bc437781b504d2263c4af895684d306d473b86f10dd61b0436286e9063609a42b384af0cd625cc4b58965038616841828969143e1a043b88d1311063a64396873d1992148c25f859492e739dc134895f8ace039426987dc8cd70c6c33581b491031cb4397801c8cd739fc13444af8ce2039465842698dde278c1c18e770dde1bb43628c8113ba180c0e185a1060a278413487710c66334218dc1b51cee1bc437487250eda0c6c2b3875f0d0e1a34257804701ca275463385330a863322257c5670eda1f7427e84d900962754633854300262d2218dc1b5063639dc3b687250dde1b0c3628a230c6612bc4ee860303862702257c1b51cee1c943b68a230dde12ba18dce770eda1c9437886e907020dd418d85670ebe1a1c346866b1152237c73189d50b3119ae392876d049e0dd41c0837307ce2d5c4b98ca686371db437786e9182623b449589790a8e37e41f38e551ac6197c71941b59cee1bc437786eb0d821b143748d910cd6263c4ab899301ca180c0e1831b13323aac4ab8373036a23dc5c1843d07ce0bd40088c3f1d362204439431b9b2219ac4c981c30c061bbc4c7831b004a10d4599431b8cd639dc1b987250dde263c378895701ca1ba426987cb187a13fc2708e610ad615241f382f5063631344af4cb1836a0e0c6b6466b9d4e364473b86f10d821b143358cb11b5a25944b5860303863aaa658c37307060e0433888f7170610f446983e7186612b4737466b9d4e364473b86f10d8a19ac6d6896512c6070c3e583050f3a17cc50f8177055e205c2018cb112d119ae39b8ea71cee1bc41b9838106ea36b43354ea79b221bbc4ee81c30c061bbc4ed86c10d8a3a9c4f183831d570c140128a1f086a220c39e8ea98a46139a753c1c30c06304c73b86ef0dd61b147538305004a287c21a88171d0a23b40bb85f308060abc1d98dcd13c13a9e1c0837511da24ac4bc854d07ce0bd461f8e6e80af03942288b8f1a8618245c28c1f193a1364024820f041a15b4218809500ae004a6b6cb8311ee10f446983e71ada2206440805380a6062c07b4d918dde364473f898e9b2339fc73b86f10dde1bac3748d911d4e36747544ea78dd21bac37786f11cee36447538ea998c6278a753c2af0dde276c3778b6b087e06ec74285f311d936461b981b507060e044f188ed1b2224aa752c6490ba12c0e1a48abf041e2c0a73bc6eb0dde27946d68b9c9af30d2c1048e771af2330419d4ea38696082419a4ea18992303a19ec20906793a7e104833d04752ee65dc873a9d3b1cbc2b587689d371cc46b54abf832e061404a44bd957e12f25a8c0e516a114a630785289d331cbc2b5875e9d2f037c07d4b4783b22d1a74ac3bd05561002749c18b01293a46009801b003a210a747c24d19113a3629c8dd49d170e643a34673964619ca744c20906963a0404a86e31d0f1a342e04e858a9a139a52dc0e50ace29c2167c2cf0316296a05bc6b5016e1ada741c72f1ba939be39883971cdd3a0616d8a611461)) (q (ReplayFast.packedGroup 6 0x21ca6a5c011072e1b9436e84d509ae10c41b48d4b049a004a6d7c3691d6e0dba424c5af05f629ea10dc21b109236bc7114de982ee0e142014daf9b3a37cc6d389df1b5e315c4ee4daf9c8e2daa6cece19128d2fee505871091b3155428385809093086c07584d31b3a2fec47f891711fa0f046fa88d909c2138c2918ad1122221244808379184221f45c48a3514fe009c489484984d20bbc1c98315006e20e442488fa97f7367407584d317f60f046d38de9024237d44fd870509c2138c54984951a36144c6d74df582ee14ac7284de98f3a134c27084e3092a369c29c8e7f0e1e180c62e8e911ab627c2013cb3b08a2009a5fdc4d317f5367610d8d9d11fa134c27085370a9233842718de912261c140da82f305e2110441c4de99cfe37d26cec4d31b4e39fc387860313e21c1459d845109c2038c52f85370ae1086e075821b1b3a388c6f48ebb1d7f37cc4f14d9d8436367475ecadf1219367610d8da71b3937a66f98960843703ac269821b1d7a23fc48b83c10e322b444888b890e1e244c2f88705187a114459d8a771966037c6f44ebd89a62fec5688c471d770f041c18eb50432222461085770e21311e62b89f497f72b4462b89648437134c07587cb043623fc46c83c102ee0e042018813102a28d450b8d670e3a1c3c06881bb0be22cec5528df51225086e0758bfb0782311c0bb838117a2100c40a8a170e3a086c3874c478f961e725fdcda70e1e259c3018bfb12c92c56400888f12b62c543a980d103e219b46234eb9875a32f2731cb411cc62b2a75bc161023529b63918c7d14da1d5275ac3c1043222545f14d078756341a759c64319693ac617e810f1c02006a6acc285051235641914075810a01d2756ca7f146a3ab26a2c1d31a893ab62288c1f004f03440134e6383c2218a654c1d303ce218a013c70504e60c940f886cb004e1d4c2a9866d19512fee22887050c12169c6618d4917f5379e36c8de698ef14dc63b4e51870a29146104e07807e01041394deb8e5629aa10cc383043109a617e82689b8b0bbc728426981be09a26a4c5eb0bca34b60d48d488b0b02842c24cd1926a0de448f48ed87820eec4aa426989b609a2075c0eb11da27bc7318b4891db23b40758dad18ea1c42476c0eb1232369c4fe485999d634b2075cdc501d6110e176834b00ca22b419dc0fb0626381c02381cb10b210b427140eb9b8a110c47680eb06761c3c461834b115a2d4c5cf89eb0b8317fc4f3433b84121c1c461834b00b2017c19d80dd01c221ec04a85c110790cee383897306760be443d48ed888637144f48e6308a6019473b8a1913cd110e2218dc51cc6202e56f898e888737141a584430e0e3a4c07588ed0e0e0d2c40580e116c2141c4a380650c2239e42ac80ff012a06ec0b58deb0b4225e2405c34b01f603e4668805913b21b9440584e2973f0824383860b185e1562476ce1911d917062d785c091db0824383834b11da251c0bb870f0be201942ac823b037616844bc82f5011202cc07f40eb84121c1c1a580e501d62e7c5958e73085d398e1a58e62888737cc75684430e1228644ef4eaf80ca39da756c4430e12114c6e280651d4e39de21f861708c919fe02280fa8887110c33f8e769d5718646fe4e77971239da33fc2df1b89110e6e2834b1d260b7c2298ea700ca0d2c30b867f08ce11942218b1b1016037407e80b513b13a9e6f989dc9d27011c024808b011a2fcc04983f293831b2c36389c09d1f02a403a4e8b8732246a744c4031026205453f8a17004e0c126fec4c908cd03ae07280ea9bf337f44874dc59bf2243c6e289e917ea1c3c4f585f11936169c21f8a8f17e2190471884d509c537f638785f1193618142d38dfd13d52e5629b8b9498c70eb42a68e551926318a56bc81b0ffa2b5a73dc94d1b5a251a6cece771be61c3c30186051b3a277273bcdf313bd39d646c83a711f537e66fc8e671bf237146d689129c8f37cc387860313ba10fc0f381d309c6135c4364df99b8a39d46f9870f1bf217c430186051c8d39d66e284e91b5a37e2723c9dd13c227144954df99bf2277a640c10d190137167238af79b4e243a56bc38115ee0b9e56b82e71b892bde6998ae108062bdc2034e638e1203940758e5d1cc603ea5f6c37717d939be21f861308c139ae283892a9ccf37cc4864e6380b6330272ec70901ca02b607d80f9015a276272ac54d075a324c3a54e4b8c26384a723cda71be624346fcc0e51bf1388e4868e198a0e2d826fcc709150e134c27f84e109c6144c22c857102ba03da52dc3730e921d2c52d891a9beb2e244884585814a16126edc4410071364615687968af715ec2014d6d8dca33045cd4bff97fe0c222d0c5a1012135460e482330572353e16380949a9b251c1c088ec9a4308141194d138396076c43d4ce98626075449641fb8f161f640fd48e78862239a668c05f031603d2667c17f1d25332e5f98e470669331e3918ce29963331c6ab4c6790fa2224404881b18cd329e3958e8a990305fc09e4c678e460b8c1ba809119d634e40bd83bb01421002631ca5b0e9131860228e7a980b00540878c05012930fe3298cb497f7193430985cc97db398449d45c1854617025eac1e110f52ed61d4892c969337cc4f24b03875a2fb257bc2ad199d2b860b681730f2d2b5e711830a959f0e646744427894e109a185c30b0609) (ReplayFast.packedGroup 6 0x77e38c8b25078228d453f8b11193d036e013821b01b6077c4a4424b86a2230c6ee82f305e221ec02c8e0483bf0d44412892c81b703ac013896313220b841e0821b00ca0f0c4bd81ff164a077c4f38c530bea27ac4f484ad125a0b2432a824710f6299463b872701b5091e0e48203046d036e1ba88c30b5a19ec31886b9047e092c12384c9009a21ec04a880901b6204c73880f6895b0dd417083c1088236042738af1133e1b5c63b8dbd0c8619ec31881f1047e327c4d0804c8787086c01380eb12c61cac59281df13ce314c2fa89eb13d224b41cc8a6b0caa31dc2d6824d1c2d077e2f88065087e39dc1e189e916d61f240ef81cd0c8e21ec63b8c78878717542fc845313d6134c506864d1bde31da0a4cd13062d02161798312804f086c01388b1010a0d446ee8e2906e605244cc831b131e138429185550e320d4428387bf02d630da0a4c21b010a009c1a88cf2810b03ac0138957127a021456f898f02920ecc1e4896f09a622c427184e11b0210e44908e230aa2146428b8c6f174e0dc4124842c829326644c784d309c613846c0843f0872148c4c989210292388c4b78bc110fa28d453f8a191c8d05264cc898f11c623dc2a88c970a2621f47568ae4810b009c042880a816713546c140858292009c3e584d301d6255c10d84e309c210d429b8549195a021439380651b0210fc07d8dd11326037c08d80b310e60ecc1e4896f04a60bec1b8414981d6009c4ab87cb09a60b8410d84e309c210d429b8549195a02146c0843f132602cc1e4896f0786052449043c3837608a411883050ff228ac59089950e0a11442d685ea816702cc0dd8921029225bc3918ae31432265438284510b5a32ca0a4c64b0732093457e8277058e01ca059c2e1060a1fcc3fc8a3514fe28ac42a4085995a1c9c1b98e611242228432587470f0a0b2413b827b0392075c039808510e5009e10d80eb004e02cc18d835107862fec75f83c106a21c440a4806501f630840238523089f377427043c386e60eac18b8a83063e076c43c43ab86e6317c6aa431b86a2134c27184e109e612541d5813b0aa2144c18d833b05e2379c6c0842e8757134c271831706222a0c18f81db0db230f421640b3804e03ac0598d9d07560f041e187110a0e278c0a4844f0e1e08ac4ee85f10c66384a1e1c3830e22141c4f143ab94162d82059c0eb004e086c059895112721c641e087bd12a20f046fa88dd1ade257c1348011078621ba059c0eb004e086c1d58671078213a403284ad1bea26dc46880b2895b0f0438884ad0e3215ea256c4d309c2138c256843f13ea314c5c489ff1ab627ea338c38311ee10f45c1801104d221e41e1c05903ae01bc6ed43ab89a625ac33887110756237c2958177192e37d44448887078a0f0c40d87fd109a101c33b8ad112c919de0bb895d12b2229c6e38b89014a259c2c1870517010eae2698ad112ca0eac2738441089e23b4134887500222472227c1490e1e08ac61085bb0afa15dc74443ab92ca38ac3878b891c5a2812013c02704360d446e2867701d6113c4a283ab0782019407d80ff01a205ac2018813146a29fc1928007182119de26984e306360cec36c82f1187a3604216433b86a2019419d44f386a230da1d5c3510cee0eac476895502ee1c8c52d8961141633142aa88930fce019407d87b30a46034427984e094b70d44269806501f6360406f82910675009e075821b089e251449c83c114b623740bb8df30806251c40984d3146a29fc013894d1712252c21f8a0d15e237c429b8ccc94b7113c631891a928b0dcc4a28351062e0c440ea86e505de2f0c650494586e622944a288dd17da1cac48d8a5b0a6e152465a864b049a329c3c282c904f609dc0e481d7090602140394945978615344a286dd09aa1e143a58dbf1d6525162a68a8d0e9a1b7c36e87290e4e2b4c6fc8cb4889f113c3888cdf0436141c45e89a300ca02cc3ce8c631255113e3e584d3089e337c1e0879d02ee33fc5e88813102a010451a8a7f142e1c7459281bb0be225140138aa5135e2e244d5494589d2086c03280b2889f0c0410d80eb07020dd422787cb0e22141c6a6444f86e6236c730872b14d614dc2a48945089e192c6538785059209dc13d81c903ae2f644278085810e02141fa87f69a9b0dcc6a6892b12f215346f54cdf81d62fec0758cde9b8f1eb43cb8dc70615337e38784d309c6138421f8c09140a25946ad8b8912cd1ef65b0857b82921cf42bb857d19be2f8a0a4c87d111229fc40d857b17c503660ea892a81670f040908177070233fc5e88813102a07c451a8a171ace1c745148b2501a202f40dd802b034617c407b878b046e1ef405980d90292067a679ccf31c530c7c541847510e537e61a8831097ab12ac254804e86370d4406f831a94a70ae4714467786a237121d5c8df0cee0eac54181cb03b621d233bc8df07560c5a10dc0eb0436258c33b8949121e31fc4f4892d17ea27ac5298e50904b0ea457a831715062f5233bc21b1322243c0758963078223044d389c31bf227b438c867707063ad410c8889112a390461087530c3a123428688270a5e0b9c50f8817184a34cc4124df98436243c6d38df913d1394664d870e844328d453f822112b521560138b211329086e075821b1016240c6d3870f132a180c4c9885516d606a45c24e47804e2652711c2690022))) (q (q (ReplayFast.packedGroup 6 0x7ac00d8ab51b821cb407480950dce114c28e8c770f0e18ac3af41af910206ba064c08b019210b259ecb3d121916ce3968d868a3b15bc28e84850b6531ae26b84d5023d27361698c6b033a273460086df1b813a360d481ad066d3a2e0cc8abf00053a261768341066d089e0e182269a230e6465387490a6e344270dc5391c35376e0378dda806b0e5c0378039006a093413a4e8189c63a3427047d585f21f5273bc4370b05019e2918067025d376e02e8dda9ce318640ec843f185139a61da8bd7147e37a26dfcdd51b7d292e5e08a4b149128de2018a3712b5370e0e28dc29ccb009457340ab828a02ac0a04b2396460b2400a800d002e20d265dcd111976190c4994b018ed62c02730c4d90ad613fa72cc51b0ae5395e31c887e944f13245134e518caa24b2600c70314c230024afc65312bd38c6718864313d532e66878cb90c8627ca726c3e7066d2916522873a9c8f369c6704e458a86197c4114e3b8ed63ae22d9c5b30dcd18b6316829d0d1d38e6243801b19e538d63928731130538a64df8e289c5b1cb43978013110238ea600c7710ec61d842b48c009537147c54d4e2b870a1e72714c9a3117a2a526b4c62d1ad125de0e5897699cf339c38c89d29bd71ccc6f54e018e6638025ffc145028201c40368bfe9bc33784038810a8b7f154c2df4e238022218a3dfc7191112225411587bf0ea538762dd822a964f0d4430c8b269c2f28a43f98a1f146a29fc40b8bd51c0e1bac200840302e605b46ac8a149c13315c48b4b2780ca2c9a702c2ed068a2e626fcc61703ba2a926fac9310022042c4314baf803e073c49948dd8e322eba3f0c7e111ba0e5c48d4a7b909229ea6f5c62906dd379e36e87270e5238e26ebc727182132f61d48cbc94f729ec17e842e9a6f08ac610848d0a1a34da6e2c2ef1b89374e1768e349b9f132c2cb40a9815204fa6e2c39306293116622813c9b7f193c2e54db3911e2f8a6ceca831c3e24d26c8c2ef07260c4269dc3c11be92c5638c80250fe6285c53f8d3b1629360e30b8aa48af31cac2bc4acf8e562b3a6bdc619164621a26bcc187154535be22484e6855b0ab45884c258e320e0c0128ad711122254720873d0a4e1d4c246861d104e0b9c50f8817184a11ca47cc037085912ce1a580650966076c47c4d559af613725bccb790e9535462a5853902151f861c8839311b50a3e1748a35101229fc63e804d0ea60a3c31089d10aba1f844334d4d80ca215268cc0e513c5344e1a187071ba533ce009801d19e92fb61bb8bed1202247c1a881d507520c5a4e8c2e90e46274463e4ce9820204b25a3c60b168d2b2e1a282ed075225145654b158dee2c5266fc70719bd29b637b8a6c998b1c1c662408985ea0222256c70309592ede3088bb681371de404d4bed87ee2fb25a8c70916a12c563828b14804f0e040134221804a088210cc0250431337e1a38e9e97a300945e84a6d879229b2602c397180933363838e5898731c0c61c4cc58c1635e2044c2db011132ce0088e08993f00943884535872e14d2412c351104912f61dd84bc98f7005c6a844ad86963a021cdc6d91bad032617c80c881d70eb4075431b87360c6a213c3990959010e021842698ef018c7554bed82422fb2085c397021531d63928e5698c71cac72244478db2111a2fdc3850bf52d461a48b50938b181c4e24c5f832e373a4adc02512b530f60128bf4982314fc63b4bfb8e023a725d2c7011d312e1e3818e4c86071c0c1814b818dfe39923f2c3a10fc90a6632a8e1c83630a640d8429185da0a425a3c5a7168d2d5602f823296930e547454b1182e6101a405c35110152bf65fa89fe95cb1c245c34a8d8caa329a52dc6591955282e2a1865f0e9928160f08bcc92df0bbc479896f126127461ac89a1834e07f24bbcbcd11f514d60878535028125be0088e69179a0784431810f0a6a37840a0807100da0c2439a810a8a6b14d42a2810b9d621ccc00d40c981ce042c064495f8a861d124a2ca83039523e6229885491c7017c07f48a193aa03e407f80e118c1215630c8abc907303e406e81ca904b23c4497880b83aa36ca3f3c1d303ce007a0edc7071749072e3f381d50396076c41a47e791f607840e788388f7f19b459f46a596aa1ce233bc2f3106919c63a4872b1a3115ee17683431b1914ee39a811118de0daa256c64b049a09da18dc53b18f503ae2a780db8cbe1d2a001c00301b603ac4a9857b13ee1c4463a831b18ae2462075c003133603ac4b680db140625dc338857b13ee12b448c89ef0e2231d403289370d4a19dc40a8a17147a1c743a087bd8b761c3a352c93709a6360448c83b5130a2e244fe86011676037c420467789a6360467f840311f205ac07b80d101be256c4208801002228f45e08984895b15ec25646718a461c443cf8c748af71c4473f8c74843710fc10d8b6a895b316c4fb424b887e2efc10dc9d109c5036e075800312da27bc5a484d30166138c21c843f1bf627dc6298b891402356c4fe402790361ff420382e71b21000e075821b004e036c001894906360d441258ce883bf223c51e8d971841000e01380db13da2644075896304360e0c0ef89e900061fcc409887d0e3a2d945928e410be21a7c2dd89eb13ce1a944964003878228d453f895b17c6034400189db078713b438841df83be21f45928e410be217d43198e1313cd) (ReplayFast.packedGroup 6 0x3940718967012a31841df83bd012e0b3c23488f3087e14ac0bb838513e20cf450a8db510fd0a2638086450cae36c42b58bfb0d521d8a0fec651096d05ce3a7870b07ee000c2ba83fb02da05cc0b5871913d21c2c2f889cb119623244fc81fd10fa29fc5f187530aa60a243cd884510ce157430d8471084a13a422984c518921184298895e83fb0e1438c85f1135e149c39e873b0a461234319893103fa225440d84b70ffa27c42db828a896f35bc532886303a21fd2145c93113f205b40b98385139626bc4648a9508e634cc1858913164e25320fec71917c634dc3a94125939626bc46480a78e3e0de41da82e90de21c3c38889a111121cf439d848d0002200451a87b710260d6c1ac84030a1e187c2be81230a5d000638f83790de21c3c4d088890e761cf424683b505d20c941918dcb10262064404835b06b2053c060850f0516069c30f8107144a1f3454a8e69024604943ec882f000207f45fa821d096e029a6e5c3b505d21bc419183250e3e0de439d850308060a1434f821d0142053450a49a1876a0ba4378881b100e203c281840306460d6469c8285014208746e589a09d3b202c4984e9983c2073c4314a6786b6299c39d486190c20902746c1111be93a1e4fd8373070e0df44ce893111e625fc0ca85358a820044741853510c53a0e03781469d032b9c4fc4e5f8c721b32709cb9700052e3636e8e1309bd0d9662789130e6e232c1b9838706fa267449888f312fe0044713807106ca075c431810f0a9605121b2c071058a2e34529827509362d3c1b281429c2711ec23c88cb12bd145e0128ae2888b145c22280250dba1b6c38785f109be126c2e54517989e244c70985171bde36c228bc6dd0a2e2832709c6dd0c4e36c428b84e0989f1c5c36d8e13141e17c430289f917e2389c4bf82e306fa313c57d4e278e6a1ccc6d84e1397ba27c26d5c9fd00061c6429f89fa986b244c38785f10c0627c43288e12895f00441cb83e705ea30d474d8e271b550cf619e838513e2180c444881b0e1e2c940128e5f12ce25342578e05080512be0bb84ae9c0b0ecc702433d93e2180c19e89e90bf717ec387433d867a38f273cc9f10c06396e507894c9cb31a5c3028913141235560ec8d82938310fc27184e709aa135c4e086491aa939162a5843909cd36ee37f85b29b13019430882389727169c5c94cd78e822a7601287bc88af134c6c084e308ae136c21682f115392c1601284d909f62c142b580029753147c5d4439b8c1e0e6c0ed44db89b6037c2804caf8846106c0cb89c8982f305c5968bc096d3065c2114b118f4e0e1c4478a3d192d0696088814517fe01bc637400b851a00ac026835b0ea618840d280bf00152a26146802b0792001c63e804d0ea602f40d18cae87f318d42938c73152a0fe458849c192be139c4cf84e30a7a1b9471c495f888210e46dd439f95360d9a0e6cd830c2e3abc5b481cd085d095e3e2895f04ae3622186c1f1162d095e29f84e10dae1db427384390dca270451186230ec21d7c2b487490c5202cc66b8441087e135c5ad8a891c8a2db41ca825718260fc4046829f11ce06e4186839f08be116464e88a1925e2864498425789ce110427084d70dca2d6c1f688a1061a095c41a48a189c21b5c37282db1141391629f8b5b09c21b5c26b84e7087e110421c86e513821db451186231c8a2a246e0870e9c8b17c462e8a09193a179c2178203122217fc1944dc1804a1bbc4a34d898a7e139c21f8a8912be28044f289f716271bbc5734aed8a7e2bb458984b909be36246e04cd78eda14fc722864b090d2ee6732895292bf14fc3e287771446257c3218bb9090f121c00e80130036239a5dcc7c50a7e1ddc2628a230caa16542b18936938302cc27086d71c711b3666b89c10d9a2ee231fc7230c7d38b62d181f71c5939360dd8adb047938b63688807064d38761b5825b06e12d2e1788b4a881b2b6c20645bd89a616f270bc4c90d790c2e2dd86370c7a0c2c41345058b4e2dac5068b69039a1412701c7f310fa38741824dc18b2a057472c44f58aaa13d21e6c3810782385a158c7031c9905461e6835b02a21d520bdc2b1055605ea2f9c38f0be5361e2938401080605b41fc4cf59392312a4dac24d136a09ea483c397169e091448345c58bfe171263dcc5712050a361e58359051a1d4a635c93d17bb009462b4bd38c1e2dee37f8bd294b31974324801a941f009438749458e561d22440c7331b5d19a623c84850cd1217e1b8826506d519fe1008c7a8c571c0c3078a588b8f205451e85fb0e21147637584cb0b3e16742918b7a889f2514681439f9c0603ea195c0470cfd07ae1038e86835f1bfc6a4413b876a217a064c0c909ce1c0c176834505b60c4c06481af03a6171c47c84d7027506be1768345062600dc18883a70e060b6c06481af089e07aa0d7c70305da0d1416d81af0625095e1f6832b037218a412b40758282051c635803300e904ee2728e5b1d061b9a064c34505da032436e84d705b204ec189870305b60e7c67a802f01fd0e7e38182db035f3a3473c8a6081931c0c17680c91cb63a02074c5f10b66006c71c8013003a3a4436d842f0bfe2f7471640c985da1c0c29c854b019216cc00d8e390026121c00e842d133d03261768a0f09c60b6409b83a70a9614e42a0854d0e060e7c176830d035e00dc16d80c9085a)) (q (ReplayFast.packedGroup 6 0x104c3188bdb084d00ce126864b06a60b14213827b006607245ec8863032e017c17e80f501863802567cacf11752a2e3b783d7184e2a2a580c393129a22ec4ca8381159f1534479454f87262534395884512fe153c1bd88f28abb15242ae4aad87a20bd41b44a6b874a37fa312c01111961892523c3ad14dd277e15784b6936b01941a9823c92df108c20e82cb1391241e1b987490e9a312442248bb83de0e4c4a68025193e141c4ef870f09a2282242ccae713e1206672c870e8f3700441d188cb1aa2152c29c88631b6201bc4da453b85c60df4182450b872639e21b2c10d18c507be0f78279922614ec30183931cb507be4658279132a0d940f7837305a6142c1ca897e8a170d940f78393129a0dec1be88f313f624c42a68eb8872b0d4c65742358e8e14dc65d41ef8a1627ec0f7896706ca09e44ca82d30d2e0e541a98393129a0b8410b8025119632bc20d842312fe065c55f8a55053e27f4391828f0fe60c1438781bb0be208d2285c79b0a1623ca3cdc1ef12ce0e4c4a6836505c209e44ca82d311960d4c498840d17ae25fc1c58cae881b0e4c4a6802511121ff4182870f037617c46ba4365872625340f7896705c2085c29d8279132a1a5c01287790ee627ec4fe871906ca24c42bd828f12fe1e6c1c5840d11e51e6e1b281ef12ce0e4c4a68279132a1dcc4fe877913f60b8434b852b0f9e019430c83531c990a3e1e4828e8af70094701870e881b265416988cb081a15ec48386570c8a04446d8440d80221034431810f1aa20502206c697081a3a0c32b86450a7236c21b2c279132a1de44fd8393129a1a5c465837306fa0e1c4bf88f3126200441b28863081a075c03786570c8a294c6d88b4f0a723a0a1b2c393129a24c41c388f306fa25fc1b28373132a232c0878d6b120e0f4c1ea8c0484df132404386190d7a367c51341ef84f226541a38393129a009446581ef07ba2c1c1ec8e8b00be2d3419980fc83df232c13c8995068e0b4c29d85b50726019430c823d10d219e455f841903de31b4551809483df09bc01981ee8c4b01b403780711392218c7138d6a8af72d3c4838245026209ea2aec8450e8d14ee4f88393129a009456f8e7f13bd142e13c899509770634238c353186d0e561d2893085172ab4193427d80ca22b213cc27d04f10a266cc885884fb0fdc1c9894d06e626741c0837511e625fc498872b0caa29ba13cc27912ce0e4c4a680251be6277c16f8c35126109e61c9894d004a26bc46482e1051209e44098815146a285c514871d1be62c9401581bb0be22a944f8827d037e244c49882c900ca08dc0f88323064e0efc05e862485130fdc2ba857a84f327f413c876b051223cc5818930851309e43b587250726253434b8cff076a25fc688893084f30e4c4a68d7113f60e5447984b719fe23244e58393129a27ec09288f302ee327c28389df077a0ecc295897f0e620b8418c869712620a241458e4b04f20cf40dd8913142a0c140eb81c901321fec431812b05fa33a45d34279926227ec47982a70d2e15d44e588c91c960cf44898a150c32019404b8237105609e445d846909ce12ec2a84395824a25fc1c9894d004a24c422b8395186a37cc0eb847113bd115e4988397119601bc03680711bea101429d4395872e232c70d8c81145e09fc32b86451b610e4e22b839313f615744b386f10a161e6c1ca85370a9236c4498864b194e393c00189f10ed63a02357c4791c3604440198d52872b0e4c4fd8457072a1e6c395850b0aba259c4988a6b16022b3c35789f88f3724c41c989fb08ae2f3429f8a651d311abe62989f08727115c35788f3072620644b789e88d5f142c4ca879b12260cf435784568f371e6c4fc881913d215744b386f108ae0bbc3878df913e220bc1a8806506763a5c229479b8aba259c37886970f36244c3878df91411206640c89310aea115c1c8855d12ce1bc428589951196000c1a88bcd0e62244c74c81e3067a044c4798d6b07d2333c602481988ae24c41c8881890471dac41147f58c262a3a22bc97f08ae1fd44f4482f8c06353448947f58a1626542ae8967024a27ec3fa89f10a7e12c23fac50b132a15744b3812513f614fc2ae89670de2299427086e506761fd222bc50b132a15744b3897f024a27ec37883b505d2232c2ba882f1c26141c39289df0e021f2c26980b311e6138c680843f12be204c4f88457146a314c19289f901a2291c22a8a86952f1c8c54b450b869e142a654c2ef1379312632f8930952b150c29988451bda36c2354c4c51cdd142e354850a90cf14cc6d848458e521c9c6d8482f8aba1e344b3481995063a6418b47f598ae244a3ecc71f0e3225fc1eb89fc8f37157460e89668a172a0c28583168e170b1449846ad884610741ed87b48abb157467e86a9873a24c22aec55d0d52135c56886ac8d5f393c49846ad972e0bb471e891306861abc18946a985da0d1428583128af71d3c709455d8d5215ec17683450e06157473189308d531c0c1a286a911e63a742ae850b0d591aa64fd8703132a1aa44898d950d5f075449846ad85da0c4a354c34505da085c19e855d19520c4a2bdc57b126115761a282ed0032037465883388a173a6449844b782ee0e04203447184d2388a145c7310e020ecc4fc856b17f61d8c35686af0ed627ec4fc83b317f61a142858701139626bc46588c91cc2) (q (ReplayFast.packedGroup 6 0x27a408a89950ef6241c01989e9022a26543bd823912260dcc1c9894d1196151c24e88f313e20dec498897f04ce316c4b34239822a26541a98373006627a40cd870b084507f61a9838f195e107416889c8824b0d243584115849e27c4498812513f2194431289fb0726253408a897f006627a401288cb03fa2f0444487fd0eb21c3c0dd85f11bee27020fec12513f20e4c4a6824f13e224c401285230e1e17c40fe4125872625342a78065022a25fc31289fb049e27c409289671262076401989e911960cf41a58d79047208f41498d4e867b0e4c28b894c849f00cc4f485b50c4a27ec08a897f07262534012824f00ca04944b382df08a62154504870e849f16d422d41159262045401989e9031e0e5c29a41158726253431289fb07ee267401989e9119623cc08a83b1049e0ecc19e896707ce0f8c1f289fd13aa025438c85890a3a142c4fc433d822a093c1fb862507260ec447988cb0b12142c4fc84450ece115c0b489fd080a00cc4f48199119628bc2658695191e30343ae8563185a36c2127c3f70c4a0e4c08a83b111e60db41cf89670726253431289fb006627a4222833d189e115c4fe8771049e109a222c9130726253431289fb006627a425989f103b218543288445185207f426e8df70b9a14c43718c70896718941c9894d07ee267401989e9004a26bc46484b311121ff4514871d0e1e1c4406680cb037e20bc3cc8453107613a428444b38c4a27ec1c9894d07ee267401989e9004a272c4d785270b6e1c3c388882f08a613a42848837103e1f3431e89a4895f16dc2938a290e3a03340658cd7037e14b4512439f86da00cc4f482f5073e12cc489439f86da0fdc3128393022a0ec4479803313d20e7c3b8845713f90e7e1c9894d0c4a27ec62788f306da0fdc08a83b1006627a4465845713fa1c0c1cf44578c4a27ec19e8393129a0fdc4ce8025139626bc4648ad711121c3c61085f10a4607f21cfc2f518022a146b181991abe38e21b6c9f90c4a0fdc1c981150a160ec2185c5270c6a31cc50b8456822b045449841738e621d843b1817317d20da41b382fd153505ce00c82fb15360daa08ac8f30726253401989e9004a232c08a847b02e614f42c4830b095e1c3c72c89f90cae1a4a185c405033213046434173806627a41c988cb0a7a2e346268173131a218c08982fd06d20dac12280c31cf2275404a80f700be244a0b9cd6f14ca218a08ac8f30c4a0fdc01989e91196389c1b6839f0b120c2c4fe878102e60f044b382f50f4630cc1b589d51b6204542988dcf01290c2e01989e907262534012830a8b130ecc1c9894d006627a4012817306171dc440c89f882e718944fd8393129a0fdc4ce8025139626bc46489fd0f021c6434b870f02e6204c40a8a7f142e28f43a98527184208ac30e852d061611ca0b9c393129a18944fd83f7133a2d8401281730e1d0e7e1b6862513f60e4c4a688f307ee26740128553073e0ecc3ad89fd0f022f8c34b870f16c2225440d8173880605cc200439f86da00cc4f48589073e146c270436d806627a428589f90f361f8c415839f06da14c40cc859e905700cc4f483f707262534312899d13f6009446583b302d228bc41581990b3e14c46d88c0d13fa36ac28e482b8726253401288cb012a0a8c72147e3806627a428584c513f10db601989e911960e7c4dc851f06da02521cfcdb10fee09341cf479b806627a428589f911961d9c262859d0b2a27540c38531048a1fdc5b983668ecf00cc4f48393129a0094465870f0be21314628859d0a622b1453446958332214a285c3930a162532349c5f1098a1ad2312c931006627a429f855d13f21ddc32a8c930e8915761c9894d1262142e0128818895f0a8c34a449d80662a544f4445b8a16244a206c931006627a43bd840d074a282c422445785ce209a213c4530d51103601989e9074a29ac50588670e9109e603280e517f22c3c55f4033806609e2133c3a50e562c243d18abe83df1c8c005403387262534213803313f622ec29b85491b62191c6f7403387262534019897f1176148c5e088890ffa14ec0dd855c806724c439b88bb03de15d41c9894d004a10340018033093a126c1338a931b061982133c8bb0936232c1cb801108ae12bc5298c81042a333c04a813d058e017c3b38c951d1a08dc22d82668abb0e4c4a681ef13f200946c18858893b00cc1c9894d004a1274571843f0ba512761c9894d084f00940f7885913f100ce0f789f907262534019849c881b07bc4fc8393129a1cdc019840d084e12760dd81d913e218e450386cc884f0b141c58353117615d4465827f0aba09dc24e8551048a389c28c8abf16ea32144158b5513911036162838b06a60e4c4a68737006622ec29185750c66126c3a08e27084e15742a8851916ea259c170840c8abb0b141c5818d08fa189462244279176126c0f785751196098c0ec81d7039219844a0886302162a4a019c8bb072625344658373006627ec4ce838706fa23cc4bf8931031a0044312813d190214640878a1310c6109c24d8db1049a09d40eb82788a9f30f448944278f3622ea019c8bb0a922c0445d854f06e60e4c4a68acf02420dec498897f006614dc6d84033917607bc1c9864b049a2a2c2ae80330d2600642134693890a36bc37186310fc61a4c1b3808f16e5109e545824d0c96121400787f70fc6) (ReplayFast.packedGroup 6 0x239e0068cf291bf00346bd48d7801a352a10dc00d0435092e006824a91a700346ee48cf801a239a465c00d157d19ce00686729193003461c4683801a1a0a340c00d0d011ed600687b48bd300342f4409f801a027a2e6c00d0b99231e00689249187003463748bf801a284a216c00d085910ce00684328903003424048bb801a2c6a241c00d090510c60068430917300344a04477801a11da459c00d135122c60068b089153003458348a5801a2b12450c00d14c110160068404913b003452a488d801a28c243bc00d145d1f0e00687c290cf003443b4863801a2dba184c00d0611216600689c8812b003404a4855802224ca224c62910aa1124006801f124a006c24bc49b092e31e242ac249126511261b1862907ae112436cc4d510a911265698d0d0cc2305454040358ede0f5c39889bd0db21b9401a87690c462b445698660806b26f417e82fb003e1b941eb836702c62a6c271800d089200dc0188663142600d212fc99707ae1cc4613825f137a0d9c36c86e50ec6147c282cad31a19097e4cb83d70e62097c3b287630a0a0ec212fc99707ae097c613851f10ab343414ec49b092e139a12fc00d07ae1cc44d8836b0ec20bec14e8be904be2afc20f485389363054686484f932e26041c589328273255c46f813912d1212600684831c92239a422c00d07ee11dc240848310771d3c37580030c5b15d460884868bab0e1c514426f8baa09ba282c5d50c5900ce2828032835f06bc01941eb83d600ca074c0e9006520de5c98032905f36ec019482b9b1200ca1cdc39b006518ae3158032903f2f4c01945b38b6600ca40cc5d511411f8e5bd80328fb329ec01947c99bb200ca3d1cb5f00651e6e58a80328f33379401947679a2600ca0edc1db00651c4e5a380328437086c0194247848e00ca385c84900651c1e5cf80328e0b352401946ff9b5a00ca358c973006506d60da803280af015c01946a994f200ca223c44700651a5675080328a5314a401946738ce600ca349c5d5172d1a4675180328d1f2e04019468d999a00ca344cb1f00651a1e5db80328d07337c0194681998a00ca33dcca3006519d660f80328c4b24a40194611938a00ca307c6750065180630080328c1b29d4019460b971e00ca304cc2f006517b62f680328c0f319401945ef8d2200ca2f5c7c9006517a65a980328bcf356c01945e59b7a00ca2f1cdcd006517866a380328ab3156401945df9b5200ca04fc09f0065173657c80328b5f350c01945ad99b200ca2d3cd310065162669780328abb3224019454f993a00ca29accc30065147644680328a17303c0194509966200ca27ecb6b006501de03b803289bb2e1401944c1967600ca105c20b0065083e1078032840f081c01944b38bc200ca101c20300650836106803288a31144019449d8d0600ca22dc68d0065115e343803288a719ec01944458d1200ca213c5af006508261048032881b178c01943b18dfe00ca1cfc70500650e4e307803286db182c019433d8c2200ca197c70700650cae3048032863b183401942138baa084a16dc5d50d1d08562ea821485a317bc019424f8bd200ca11ec5e7006508e62f58032822b1794019408d8baa2822045c6810065020e2ef8032809716b401940498b4e00ca023c5d508a50116303803280770bbc1c4831c801b00343c6803a802f0ecc6f4401583c616a4752400d8116012c00b800d008e0054022887b0a0e22fc54384fd0e0215c4289879e808b00ec378804b008a012444e870f17ea180c46786a9118d011601d86f1008a020c3874045914a012c022889d141e17c430282d0810717c4025804508ca10fc42a88c70bfe233a024c351065500ee454808d01060d5c01d8703011601241f981148127141c6154049847a22a401d870700661c2445f824f1856233c11c88a900761c1c0198049008a17c42fe8aab113900ee01d809311520d24452804b186222fc1278c9e807722a401d874f1d261bac197403b80760b6c12b88c285b722a40258c311be622fa01dc8d3007622c404988a5067a22a40248047047a0cd41d983dd11ae22fc022804701fa005c00680150336063443d8b11109d093e02280470a0e03f40cd88c2847b0d24454409391520034148834105b500ee02488a9008e355c4528025067a22fc00b800d002a093c02488a9008e355c45288d301060fdc1ab808d011622cc45c803b002e003400a809311ae0fcc74983bb067e0d2c6b0889d109e20a46124093809222a40238d57114a024c44e834b0655024e012804b00921c3c6d38bf50be2232c73688ce810722a4046808b01062fbc11e8092867b012c0238a868127011c0248b8711ae0bd419f83d10dd6024c197c00306962274375804b008a1c3c61d85f105a32af4467423d915208f4197832a849f2b7c43d423d822a22a211cc6e90e2504565f9870700661ba41a58a9f113900ce08a8995081a00cc4f48115132a066c2ae89f90efa2adc08a8995006627a42ae89f90efa0e4c4a689fb0472066c2918531049e244c1a982d3047a108407c896707661f64068873d165a256a127c03313d204544ca819b0aba27e43be8d5f0a6236c41c9894d004a1c3c30189f10c82392a11ec115132a00cc4f4819b0efa0b4c1a98421119627341ed82df160e15cc34a400b901229fc3fe8a4900160c1211cc03313d20e4c4a68e870066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a4592871d10f617d450f808b103e220c1278a6515e2148c22a8b3f0e81054e4f3828b0696258c05b802507ee000c1c1892d059227544e189a71182054c1d98405141e0c0c0f882cf162e23bc4008a17147a12ba0a9c025125a0b240a983f18e1e0c0e2f88065046d054e4f3828b0696258c17080b713aa00941fb80030e620e0c34b88530762022c103876902a60c1c3f98a350605054e4f388c1134e02dc34b828b0696258c4298207070624b44e181531002285c51e84af11de244c167822f02ce02520a9c0b7004a279c0f88853040e0b841c18b17064e054c1de80bd06061c740158c91012e02540ae8c8a860707c458b83bd004a0b841938153016e0e0c1fb82171386230450f8817191605ac489815d080e067c04b8a14851724b4164802507e202dc01283f700060e0c4ea892d037607240eb887b0606258c170871d164a1fcc2f88a3500ca08ec0f8828a8607037418149fd8e3e2dfc5338a45029605ea4eac9f9016e27544bd892d1386269c46083f10e1e0d2c4b180a7157617d44f589fb9ce2279a4fcc0250dda1bbc378894913b6258c17680e50ecd0fc64968d8313ce0fc44f8c2c913d127b6150821493d318646ba49d5816e25ec1fb892d138623040dd81c903aa075c0ec887b1292279c01280030a761fcc50f8a35102e220c38789cb0bea258c1d882090696273617c8a569397372c38749c99ce224b24e2c0490fe927061768343062526f639786e693730bb41a083129363185c5394197832e238a4d7c5f10bea17fc4f580650ee60b4c11d8695040e227452e809493530bbc1c48310933b243c5928da70436326a4cac33d0c1926360cb85cc8d070cf4032868292ff1b7c3e8439b84120d1c1698b4d11520e6a4b9c495092211a24b7c43f1d5e2ccc023451996b237521eac35317bd011602280490fc50f4e1d8808b0ec10d7e05b83d711de21640c883d507a60e3439b801100da25bc09e8c0506be146443d8c9503ae078445a877e92df23bc42c806d03220e340a3495f86fa28724a6c8f909c5199e3338881830a219a04dc0450135178622884da816f02dc4a489ed125a0ea42f087c504960b64440894d13cd17864f6895f0ffe243c30285e113d5259e045875e92bf02dc4a489ed176a02dc4a4835102912536629896292530e4c127488193d627b44f78cfb18ea1d1c6b985371c6105265418148816f02dc4964823982213822f0c90f0bfa326c21f85e08c4b1c9c02584530c61170619782090d1a135c31240b793da02dc4c888811046243c4f5802515761c3c38985c091030e943bc8655197e375c3a3430f85c60dec18240b793da0c3c48780b71047009460d40b79ca2243c6d3869707ee208c4f78cfb0e4a0ec4045831d016d208e3a78880861f27b41878823125922e63958a6e90470b2432a8697110233e44118c110cfa1fc2440c3f710ab009400148538bea283a187c30f13d920ae1dc816d0805177e2f185df080a2c8c34a46d98be217d41d880b687e32b9c4f540b78ec21d7c35b80b702d2101414a88a107e10c3e4f5840f061d199e282841b07b2232a314c38f072916ae45484208a0b0d2420e842305ae22a2209c35308261ed424bc0e10669103e0128aba861f283c2ff89e70e2624b214ec0970129076e1a581da84c70d2c104882a8373038404a402787021ff401382e715c1030e1c38c9680a725044838185117d00d601a898100d2265c02981b904c6030c36c8ad309c2343433382491171098e4ff80c308922804319801f09ae141424b8d0d0cce1cd45ba836f06d625a4122826307660f542078bcd129e0a741c38c0511e90a76115887d146a256c06889ac84ab006412480111b5d06e64cb805313fe030c2248a010c6609544a7830f003e18a414e8d0d0cc2199c39a85ab03a209246268aad03720ecc4b481f11c7e2c5a314c38710aa23d2187c4490186006426b8505061e214c1b58735159a3432187c4d715a60f546868667117e2994298877f120d09561878a83175d01a64c08997006a014c0618a010c52095437080690892220400f85051c322e9c4f04505918e1412440cb89084d09564f98cf7197216ac12a801e8c5300d45008981132e014c3148d0a8fcf133c27246298dd601a439584490c5238644f0462989a61b9c2da839f0c4f023438741e9869e2eaa061c44914022b642248deb125218a43138aad12d21bdc24287e70032030c62f89150e1e31742f8864903d22a92427c3290e1d1f9e00f88551b5d112617d82fd003d097e3728d8080a7265c224825f090a32ec029406993d633bc29f894480a711043198627155a25a44ff8a010e32003c42780690a461ce443e8a3517761f9c4a78c4b12520ecc4ad80d100a501a64c480691251213e2428bbb1101097e2248997109e097a3f3c00f05de0c543f381e10cc5213e4278945129a104442c84151cf92536395884f1aee0da2224c449129a11e465d494d8c52213c57f8d0c909f152429b8d0c889318a412fc25f1a1a198426a8ad084bf126c4c64035932e260439883d7109e097c3b7803508920dac356c6e505f60bf46c0801e801b003435641fd801a07f213cc00d04f1099e0068266928300344b74395801a0e52498c00d1d1500ce00680329253003467a41a5801a0692492c00d12bd244e0068cce91f3003447c4907801a32ba479c00d17fd) (ReplayFast.packedGroup 6 0x11b4235807f00fa01ec0d64783800a250c1d0846f08da11ac03f807d00f616bc3c181ad8a0e38a40f4834f15d6134c18b84e3035a23e23c1c779139e1dfc1fb8d1f19e11dfe0028943074211bc236846b00fe01f403d86050bfe24246918ba303ba1f9402482f3136220423bec5950b3e05740ce877b812a219c3bbc49d0d791dd60cd859e8ee30e146c3476d8792274237dc6fb1c591bde38f8a66851b1c8c14641518e460542357c5390d5d1bd623c8dbe80170d4c00546678692199a27ac6f509e90c2e30c830a83f70d040fd419786a6065a31fc6f70c7d1c4e37b8a9684f30d2413c400d868e0032385c08712610e6e3bc839a8aeb15d43bf46f38aea1e0a0cfc575033d15462ba85508d4315d43c2459d8aea1e1a266c575099915c62ba85708adf15d42b740038b3a000a2cbc5970005166e2cd80028b33166400145958b2a000a2cfc59f000506660cc8002833b067400141838306000a0c3c187000506260c480028ac3158400145338a66000a2c9c593000514c629880028337066c001458f8b1e000a2c8c5910005132e2658002898f131c00144c5898a000a2c5c58b0005161e2c380028b1b163400145698ad2000a2b2c5650005158e2b180028acf159c00144bf897e000a29ec53d000515162a280028a87150c00144b98972000a34ac771000515062a08002831f063c00141938326000a2a3c547000518b63be80028a7f14fc00145f78eee000a2f1c76d000517663ba8002832b065400145af8ef6000a23ec45316cd0e6e3b5877710a900160128ae306060014025839b08fa271a1cdc647151d00160028909004a0e6c257cc57138d11f601280050823315c484439b86060e5421f8b5d04ad0e5632c85ac80670cf4019400586060014389892684af007400d801310210016002800306060cf41cd895d072a262c2088975076a095c72988e91be61f2c4df42578606204c51a8b1712b637cc0f88256882300141ca8855138e0c0c0128ae7139e178c20885e30ed61a54202441187d62c8a1cac9c7004a10444ba839515ce273a1cac38f0ef20b4c1ca4411873625744e38303067a12a40128ae7139e027c16989d714da07c41ea439b938e0c0c1cd83030412001400189c7004a21543928ae715be273c4df876b11920d2c5a6439b873639944e7425781a201dc4df4005800a095c4e3853f0822115636b84e0882315d4227853f19062994408874f06060c04208812919d9113e36e87271045104619e87990a7e01945768a230e92188c31684d50e162f0c1d7826d84da091a1f8c39f08a208e2002c005124d0f4625484ab094a1c6443543cb8b461a82181c025060628644e34303860625bc484435f8592249a185c2d307a90c0e2fe8a0e851f129c25585d881df235c270402789aa121a001c0ef0006009c64d828f12921c3c4ce86ef12c61bfc4ed40538716014a147c0270006326c507402781de009c4f586111259054e1a082ed073a0c420a4c5f70ffd009e001890f125a009c4c8814912920e7467e8c1d12c502de0e186cc804f000c487828f12c6009c0a9892d0192374c4f7812913cd009e05b830312f6000c48789c3134e230447780271292000c4878605051e258c17683451cba2cd44ed402786f20c2c40a8ceb1056009c44483f8861728f41854303851e258c17a83f70d2e000c487892d016e1cdc3c38c3d1876306c6d3894913de1ba437780c907221cc41f3876313b60dac2d78a9a851f000c60e890e85170de42814229869e33920a9cc3d129105260018c3d121d03be0018af680430b1c15c80948017232c10280ef161d000e00189eb02a6279c2ff89f90e1d000e005892d000626444e489e7004207544a4802506a626bc3874021800626441a9892d0006264416289e8801724b400589fb02922524005869713de008447780b7051625ec10b828f12c61bdc174837f0e3e1ffc114857a851f002c4f7800313221ffc2fa839a83f70e74227400b93de008447780b7051625ec1bf892d000626441628217134e23044f5814912920094147887d1112002c51c87fd07920f2c524853b12c6033406581bb1b06279c0df81fb0de608241f8428f816e0084477828b12f600941bf892d12be237431989e703b22aec41b400b85c6009438f887d001622220a4c92d000626441ce81488517000c4c8892d07160a2c4a48149869a0522145c28b00062644496838b058a02dc39b839511961054122828f0a3a116c24e877e851f000c4c88353004a24b4387840f0bea27ac4f38065154d0a2e0018991125a0e2c162839500062644496838b190a000c4c880b70e6e0ecc20883d707a221644f7877f12c60b8405b802111de0e1c0128003132224b402f8c5f154e03444f38325146a15ea114c5f5051d0086496800313220e8c09082c50042202c23e8c0b12920d7c4bd82e3016e0df438f83b3125a0e8c4d388c1045201b444e88a913de258c1188523028204040b08a6706b60254319880d0536287c13b81bb0a7508c6171837d0e3e00945e08a4b0f9e21f451a880914fe2a22114c2e306fa1c7c0a3813d0a463162055c0ab06120502001c2291292000c4f5892d1cca35544f3422993aa08a4496400393aa24b40018949045307545e640038006054e6aa892c800700941fb8003016e0e0c49682c913ce0a2c1a5896302a606ec0e481d70462)) (q (ReplayFast.packedGroup 6 0x1f321e8c00510590eae00287b086bf00143d64081800a020219dc0050f550c0e0028826854700143cb428f800a323212bc005134908b60d4821283cf10ec6f841d984121aa208bc7290e4e1b6c6ea811703ce174208bc1170a92379a08bc7270e52076408b8cb503c632aa0ecc6170e4e1ca46ea86db03ce172a08bc7270e52375418081170656185c0ec41e78e521c9c32c865b1955076639387291bce152472341178e521c9c36d85cb0b9e196432d80e9803a388205ac6670a09026e2b2859680ff107421183db117d01f628d881c80f707745614057898a1182002c46f08da11ac03f807d00f6001437686ef0de21402002c005137e2b7c04d4005800a1b8427180050daa015c4a18303009611440ec8b5a80af110402b89c7045a1042002c057138e00144e9809b08de11b4235807f00fa01ec08b80e9139e18e42ff8a43141e0f4415185071286275c7148441016a0ec45ac84d30b662492074c117013611bc236846b00fe01f403d80e90a0e38a422081e712121864116894306060e7c1f885e104062042116c065016a0d4474b833a83cf015c25741df873e11442f381d98a2a2492074c0e9193e250a074c11700ae271c00289d3013612a4255870d0be2180c2fa89090872110405a81d31b2e34a44238a7f10b6275c1d889bd01d1074e22086d709ae1354218892508a61e6208bc1170e21015e00289d3095212ac0e9894306060124195843f0b9618cc02b89d70e32216c4478a3d1d521ce202bc1d3128610fc18184fd0656012404d846f08da11ac03f807d00f61c442838e2907e2181c34380571a59074e21f81170e1a17c40ec89d703a61b8c05a81e70b9d074e2f881d303ce2a920ecc09b000a274c25484ab094e129438c8aa10a4613444df87e71065074e2f881d30bfa37e448441d3876201242f584fd03a6204426b8ad3105e1b9c3978256822f026c237846d08d601fc03e807b0a0e2ccc71440b585e60bc4408409b813602d42ec862d13ae273c35f87fe816b00144e9809b08de11b4235807f00fa01ec25584a5131602d44eb8695139e07644a186bf022e1b0437686ef0de238a44ae84d305da0324271889703be0e1445b89c683bf134c41780490a31045e04d80b513ae1a544e786bf0e1d02d64c5800501361d3c3c087ff0be200143758ce711261ecc4478a3d14fe274c25484a7016a250c18183831c8230843198523138a271c3018e03124e242436782e105c60b244ae89750412180430784e716b6242c408892507e2045c4df89ad01a213da05ac7ff08de11b4235807f00fa01ec05a89090c061a9469140b5800a1bac67389d306a20eac46981de813712fc4e3809b0be21afc30185f5139e242426280b508a60d7c35e40b5845a131405a88230d7a2c8c1608565051e24942344823845a131405a849d051e11a4492851315fd0a3e05a806308b20254147815d04ae14f42cf422d898a02d463b846108ce10e4116849d08a602542b28256845b1af4116824e8ac313142b084510bce2494230481f833603e23bfc4c5069e066c07c859f02ce14c44338a68813702d404d870e897f12fc4e781d91286086c73f80471b4e3abc48444bf816a10fc3098ad5051e095c29e8ab917e10a3e289851b09bd026e237846d08d601fc03e807b0dd61bbc04d89d6816b0a3c05a84bf098a10fc309859515aa14c412b46a58bfa086a147c0050d4a1bb44e385f50b460a3c42e889119ce275c05a84bf098a1654001853104ae19f43b288a5181a249a352c00513a602d425f831d098a165400185230a62095c53485e708a622944df86b50eca1bbc31989d70e321a9467344bf897e14f42ca40b5939e1afc05a8b35137d1afe35f85ff138d1afe2fc81d90436250a0ecc46f08da11ac03f807d00f60c0c50786050bfe242469184fd03b2249a1e5c049151d0a8e00289d30956129c2528639079502d64e784d3016a275c37587ff15760a8c1cf84fa872b114427d42a38bf2114205ac4d30fba1c041ca87630ebe05941518095016a14f4298825715e6115a05ac599016a16521cac72d0e5e095c29e8a2c800b0e5400284d309c610fc5c489c6872b00144df86f915be00141818943072a14fc2f189d7000a0c0c4a184e10962207c4e344bd898a1afa04dc5671c51001604d80051285026e237846d08d601fc03e807b097a026c2f8870f164a1bbc280c95d0dfe38a225ec6d70dd20e7c4df84e115be14fa04dc77f0a0226fc04d898b0436271c059846f08da11ac03f807d00f6207c5e184e109c6360444b853f124a12f452681b4903f1bac37284d706761042280c77f0e9e1144269850114be059c3cf80b30ae214fa3f2c46708ca123c009477f93ae02cc3c189bf0dde1c44283877e8f071144269854f03591dfe2f183958f0e0ea449341ad924a138a04dc005128611bc236846b00fe01f403d81ad0efe207c4e7809b1a4506b6002894307421e0c0d687e5072a1d2425484a50a4615fc42587af0e8e18cc692870d139e1bac04f89d6903f12a43f284a5035a00144a183a10f060e543a485230afe211c53f85ff0c06273c484809f069a0b4c4eb841b07662f521cac4a90956129438b87270e521f1412b86eb072a2a844e385230e9a1c3432985ff139d1f963c1800512860e843c341ad8f0600144a183a1035a1e1e22787858a7e1d220d6c3a108de) (ReplayFast.packedGroup 6 0x3c00f84d70226008411b81f1040e025404b8039088e2c5c06a83bd054500e64d98801147a37cc2638467081a020c3ec825713fd003e2f8800f190611044b9803908d2267c03584cd0a62164468680f7049a3264076816506e10a4e3568293070627fc5e18e85052f135c220843085270e5c17083050376376c00f8d5101563782130c28508e5012e26985f1011a0ca41018451073e130427d816700960fc430382a1012a018c232844101be007a025c04b04c22d6a101c42704060fc20d7c9330de206bc4f0870f0be2134c568808d06520e7c22884c10bc2019453b80e3003e008412342618a2a11446018d0c835f37cc49986f106321c3c2bc8a01035e0a4c136826113fd0a4e2f88915065217f432c843f154a012423285cb03a2079414b426186320fdc180893309d237cc378870f0af228044668a1f1106205c3f98a350952260416e838305261cc40d785f105c2085c3de84ef0766098428e8c8b046d0b760d78c9901ee066420282dd0f7a147216ec35501f506be2f8805b00ca245419485fd0cb210fc7088aa50b9606bc0e8829794b210ba149c6ad0e6217c41fb82a70802101c1d9816b1c3a326407b806100ca0b7448a832905260a5c2fe8e11076208f2130c1d70892098228ec199030e0254010845b048a14723dec96f011913be50f88170fe628d44ad8b1701aa10042018285014211ca136c5f100ca1cdc67d853f0b02113c27787490e8a320c00f808d04d915e66f987f314fe28d449986f10782359c5b084ed17c61c4c4ff89810a7e15e457f8cba8d9b1e4431681950a821b1e262859e8b0314fc532433b857e232a051c0a30b010ade19d82b68d1b23f4757894a8aff21a44f640a3814615fa304c62d0b9f066c21045c387362a322e0c8cb01fd12ce0138918888f00945e343f5898a063c2cf436d87361a8202ec73700ba0fd44cd405d926e01741b681bb038624641628a0f0be226d202ec0250f7a18e45008937004a01721fac025140624dc1fa863914022a7402ec0270e1e24642f885f5088e01742e0884087eb280c012836d15ce28040e1891903760fdc50180251376235450786190bea01942ac896d000a261403285590592183c30089e9046e081c25986571bf60fd422087cf0d0e2b7c4f243f58e6a210446188c702262ad404a83f501e2217c63644b380ca170c37984c508ce12cc35c45c3840e019435b8a27096602542328a77022610b22e0c2c90b810176012805d08821f3c2328adf08a227922e0c065048d111e1b689370c660e1c0ec8a01004a111c50f881711061c3c2fa8387059226ec46a80650f9225b42e0898517ae001425e862d13351706012870f0be2135c30781130b820d4c4cd85c301ee037c4f28df30b9e13822e1c2c902d61c2c20180950766091424e851c8b831eb43e04447870e076450080250a760c144c282e112da1c3c1a581130bea0194339436d870e076450086cd1712180c48c836d060a0b844b680650bd10db61c386cd0c0624642f881d914021fe450f8a2b11061cec3a086c70a56170c262843500ca11a20ecc5ff1cbd02be19782090d1a07641b685c1088e377c26b82971646008430480ae8fbf14cc6fd469b896a1a6c6c747cf8c32131423447cd97f2039438589d88f8303fc3d8c70b01291eb61038b428f570e4c10485e48f2f2e841a888d3010a0c4c1788d8110811e3e29f87448e0f119c24784648d031a0406e87068123206c40784010122013469c80a10ef70a0c23941938326025230fc5630a5d09be16a826e8a2318641698a68884b0ba4391876d06b61f7c288882108490ee61dc87c088770ed437882e90e3e204c40a8809147a0d6421d873d15762c9430f848d0bea118221dc37f0a4d048e37882e90e3e0de41da870f00021c442558801146a22243db88130e7a0d641ad8403091a143c30f857d024610ea3b8c56709f5198623c84850cc114561cf84510a291ce63758be28dab21dc35d41898312067404a46cf822e345a360c4c508cd1afe2658002897b186425e4675870e14ac3e741d9865e076230ec48d0c3902ae39a81110155187630e846089b3127435c4027842e136433a80270be217f43028a0101d3012421f865909fa086c3088bf115aa03a2349c43f0a82139a33ac9f70c06009e01386930e1d159607c80e10ae5009e01386ff166a2792013cda7173a2fd450084d9063a2e74387860313ee012421f856515aa2fc40138a0c89b31364388850713ca369c387839f0bc211442f8860314ee27dc42084fd03521372305c4d31b4e182a26cc6ef13ca00944a98b9d05da0d145cc8b9d01ca1bb45c8867509b205a42b846a9898a199e316819d03121dea32cc4d50a62283230bc43f09a22b542e7c53d0a6237ea2b0c4d3073e114427d831d0ac1159629e8a8f0a6219046fd452f8762259a1e5c5f10bf20f2a28dc553072b0e7c26983948a331ba45ce8c130ace1a5447245058dd228641d845018a7a14c466440a78f1e0a8a002c005014d12fe00289fc895f00144e544ab800a2682000c005000112a60028dca85130014144417b800a05ea1fcc00507f1129e0028770894b00146e34473800a2852237c00515ad11b60028c668567001415943b7800a0eda172c00505c907d600281f488d700146cd42b5800a0ad2083c005020d11860028472887700142974411800a))) (q (q (ReplayFast.packedGroup 6 0x22a41ee82011bf209bc04644a980f20c0c67e891a86070c0c49b841311f630ec254420184120cf410044d18d9e184c21f85490a6e2b5465544ad8c5a12f2254c933004a118a24bc4d301d9121e30185fd138a24ba231c8fb0e1e34f42f888fb1b4e03a437f83ae889b1ffc49b43038606104e00580788607104c18142e798e60b9a181c8fb187a24ca173c3870a4e0b9c31a83028827104c03c844d19561dcc1ee8463125e121c1e98da7001623ea243c0250db62b8c37a446380f2214c34486db0c562f7447d444d8ee61cb422644498a7a1b1a209c0790ee61c0c1ee80250e5e1d8c2b1856b075f2b7c49542b1997632ac2a4874480f301e449982b1125e184c21f8ad51c96138c32784d519550cc6309843f141a2b5457884d50dea32aa156c2e310fa2224404881b0ffa34e467582ad05ce0a8a03cc079187a0cc2158c07917ba0cc2116c39b11d502a664f833081131a54285407980f224bc01c88fa80f323ec1a5807905ea02a41978209067a02241588a51126e04a449940a990a60cc203cc8fb015224d403c8039125d01e648f871f12420364274834b06620b8c180866b004a019403c88ad126e0eec2bd812914fe24cc3d3875301fa1f3c33680470882169c41a407986620094032870f0bfe17d4499807905aa1f22054c8fb01b237cc227833106020364274834b004a02a4116839b12661c3c55d85ff015e24ba116c785075e08b40c780b30ac902a62c0853f0696178c3c283af178608b40c786e5175203fc05484ac881b13444954409819237121b8c53f052f138414b84e6846b1c94499876b046a31d21a3c33d04050cc648d82ed068a3974221892b066223ea0d5c69507a503b622884c1068e297a064c30102421f8406486e9049624bc40c8505073e24dc076892a81930324376830102421f84125881881930c0409087e10d5e032449b80ed1256134c22884c114be06ac0b385710a8103b607681ab8dd6138426b81cb05be1c3a076c6eb15be1502064c2ef060204843f086af0356086c0648e9b01d906ae2698e2f0b6632aa076c731060204843f082ef01920dac1b4810d035623e45f484e70ed209b42a040c9819236441f5840506a201840c58a3301da03da1a3c1670ae10cce3238a5a86632cd416fc6030bfa0b7610d892e84fb0394618870909a6361427f8cc117322b943e6829f02d23182116c18f0a821662102c5d903121082100c34707b622a43da8a4e81fb186407e41eb8752387a0b0c5f10bfa1f8c62e40ad868a0bb4056415b81c2023c1a282ed02b603d4189415b82b603841a280f881eb0cd419c822d065d01e6104832f01b213a41a584ad11421b8c19a81eb03710036032834b01f6374406e80f5001a0d2c03c8dd101fe066404a82791235055e298811c81fb0194360407980720364283807901c20d2c4a58157012a017c07e86730665055e06c85070dde01e40708a1100ca08141a5823b0042246a07ec94b01b2141c3778b1c81eb21bc33f891a80f3036403c86910df20d2c58582dd10de0be455a83390e0603f46658157186d01e61a580791142017c07d407981b2058410486f906620814005807901b2058410486f9040208141a5886f05be01641f287b101e9058606c84e90696085c16e8161011e141c13e886f0d62011c346806511be0cce59c894e84fb0d2c13e416185ba002c1a5833310de0be44e686e90e0601e655a8161012a01e41f9433386962cac374870305be0f9404a80fd80be1c2c07e42df80160d2c1f9815b081901e6385807885bb0d2c73942b985da1d9a06cc2df06960ae44a382ed01b20c4a15cc2b90072277215cc00b131e0ae4732800e8573019442985e884f30ae4690400b80ca002a006c1d71235002e005800c832f0f6c24b400d8d060b7c023800d0cf2232c1a58a77154622ec3da886880171a0c376800b069617c413c8619032e22b416e837106662fdc436433380161a0c0e4833286e31a0c13c804708c60d2c456819b098e12e445483710b1e2f1441e84830902121a16ec34b115a002c2f888f903920b7413c868306671bb4735870c85bb0d2c12b4197808e00dc6418257032e118c24884cc84af066c07f400d81ba0d2c58788cb01e9002e006800b08250036006820505ba0cca006c2dd001600341a582570f6a102424b433381c20ccc5b8809480170cec00543718696108455187b485bb0b74102837088270d2c206c06501f90dc6465834b032e06e407c42dd8696104c149c065046509b6289856e84af0d2c119800b00be16aa0d7c4d30e021dc20d2c53d1419020e0cc8187012900e603282df1d5e011c340400f801e25a449980830072283a041c915034a369c04184fc834b0094427408395a207440f2806b89ae10c201cc5f10f7a01941a58559115a075c0e4801e801f003c0d7893305c20c143ac83810706260447a803913fd003e00781bb141e012e2f88aa4801f1bc4007870e80731cac1cc8737148e15340d28cba801f0234194804b001e26040d7875903762f244d988cd000a27fc1da837513c217c449982e10de2019401c823703e20c8c40088030f6e22446f98933136623340f7826c80731bc41538021007203dc0688b7712b500e656f8186801f012c4f08329011a17c44f981af12660b844d988cd06321804032829311ea0e045148305019606ec2dd8dc30d5a) (ReplayFast.packedGroup 6 0x28a4387891b0c0613cc47d4079925601d449a8385113e00bc48e8051125e314c378879100f21004201816b014205b40608285055223ec279891b09de2c5c38e8801153a378a060cc5708e501e6017891d00a224bc62989330de20ecc1e0893718ae1a5447d83d3008e03f2028c0c10d26236c03c8a0d14ca0cc43708223039a01444994079887e030403c802f123a1bc429e8cab0b5203cc3fa8ac9184624ca079c079018214f4655852300ea24d41c2802f123a1bc431986410e8224cc44487fd0e1e2aec0d884fd123606ec38e40c18152141c73f892a80f300bc48e86f10e22196426a85071256283428a896f00f2088a04ec3bf064901d6017891d00ea027449985f70f2224ac269879f09c602cc2a48cab005e2474378843f1032179a04ec09d008a247c060891b1692092a060c075141e17c42fc8605009223ec5478743006502760178251123901d6017891d00ea094404e802f123a01d437883cb0e1d027603a802f123a02741998250813b01d434b8479090a14dc26a8a0d0cc901d603a80b3197501d6017891d00ea24dc1e08933008a247c47588db0e56248c44f87470f1e1d141b98b490f2205dc67f853705c2283c4958bd1102a0ac42438a17079a0c1406680cb03461e245c485e680eb24cc022891f0e561d3c03a8e0f056219f4022891f0e560fdc017891d09a203ca03ac045123e08d45a489330e56342c5ee88fb1712177a022c89f124600bc48e809d000224d41ab804519422d5c03a4045805e247404e83b505d21bc44098a35064629fc40480c1008a041c49b863f051a013433781a704821fb43ed8bf50ed9041e060802f123a02740228c53125e012444f8923000224d41da82e90de2204c51a832303e20c9406883b102761c3c5fa81070be223ec11e81e708ae32aa09dc3b10666041e017891d0de21c44730892b0a0e1962022c0c1113e248c017891d013a000449a83b505d21bc44098a35064607c453f880907ee24cc08389370e4a1dac045852f008a32ec2b18ba5075d041e174863f051a013431081a710c10116017891d0e4a1dac022808b01e724bc36c8b24818300bc48e83b505d202744098a35113e248c00089350de20c8c53f870f157617d42eb8933125e18fc49b876b09a1000637883b505d2204c51a8325102a28f4404871f06f200041ad873b0e7a053c060843b0a1e1234083409d805e24741da8357113e03cc0a4893519a2100c16e891b05be24bc5928311027618cc21f809c8277028438f83b505d21bc437b873b029621f44448a3509560c8c09d826086232c342fc88fb03ba13f216fc02f123a052462d88fb05ba246c1da835719a2100c0b584f285bb00bc48e8149126a248c44f8005141e17d46d3892f04d325bc47d4149805e24740a48e5311b61f2c18140759236341c03a41498a7e113c0a489330bee00bc48e83b50f0a0dcc201816b0d8d0526079802f123a1bc415788fb1576052448d802f123a086c128cc53125d06c62ff85f905b90526507840f0bfe00cc49741378e4a1e3a079c02f123a0d5c28183730cd62d5c03ac0f300ea0c52079c91b049603cc5418351146503ce48d802f123a072c16f8b248193102448d4075977e0bc41798441106900c648d81950a82139c6bb84e108720c540648074805b00bc48e86f106220d4c47d802d0a4600c2016c31106a623ec017891d0de200b4018c4e7087e315c497402d86220d4c47d818d0a9a150429c854b195600b407b82eb1256038c6d384510bce23ec01780310d1e153c0d8832b0cc61572018c9370ae2297c6d1839f087e0524497402d8a820c0c18880f30a9614e4655854d126a0d3c48d835311f6063409b803104a2247c1c68d27027a00b441a425189a600bc48e8923113e08c449b87dd0ada0cd209bc54d126a00bc48e8923113e09a448f8231126e1c046d385e0806304dc269831101e6152c29c8cab0a9a24d41a7891b04a201840184251805e2474491889f123e2ea411887dd126d00c6399810d012a094417d84e3006220d2188c3370f3e0c4219bc311031a03e406f80e301fe14e42a58cab066b00bc48e86f10e1e17c4032805b18c223ec41a8da70b6211143034311831a03e407f802f1256326418882eb0a810c46273813f088210e4747430392560bae017879112390b0e178867684df24d4017891d070e10f436688da844700bc592891c8403127415241a985d638da07ac5530b2d02a60178c1880f701ec41b409d925e17c42e985eb00f601e62fe88fa80a3181447d402f80f20c0c48d89b90606246c03c8201005e3a2420988fb065e17f4374870d03760c0c48d8079040200bc744870912560cbc68e893706820cd402882ed0a0e18240f4831101ba24cc49a83731a8a3694497402f84020c0c48d8079068202a420581a9013a24ac283802e813b134c38487d5129900be12b881f005e037441a405180f20c0c48d89b904020c0c48d82ed00f20d04028893310ce0b0c20980e101e90146153841311f6080403c830312360d04176860504de24bc20581bb19fa0dcc1d08389126a247c31c871f18d21cec5d9832f1112220c44283370fd2215c3d781f10b8a088c245809d00a1102e181891b137201e2137c41311f61814181891b087e2cbc6a28a3b09f90806181891b00f20f7449b86eb0ffe12a4205820111f6118c5fa89328403)) (q (ReplayFast.packedGroup 6 0x9a6007894f03c6008a128c1f70469092e0fb80770c0a17c412589ff00922a3c68787910cb1093e3c885ae849707dc2f88077042e1e44074407783ee07c4125805b8c0617c462e89dd04460e7c1f8824f09b601dc213849d1086038c02d8dfd0129092e0fb860503e234d411ac6110045088e301845113b908862628774840b0b8433a41d183a2008a101cad109621b9426b84d50936239a0fec01d0026006c21740c7818e14ea0f3c427086506de434821482df1764102816f0ec506c60418002809b0ba41e4804c835730cc011419387662f8a0c1c2cd004505d63218c3e82e70e2c011416f8ad21ed20b6c52b1afd052e43b88b4815314ac054414987d20da2054c17710fd027e2838c9e80eb0d4c03a88cb07be0afc20d407b874a008a03ac41d08460f843da40638b5e108c02ac2c50045012e3c787270e5220ec3e2404581b230c4486403382e205e41af40318306064a017c65b004500b636e87270e5224942724023804600b41814023805e24d4016892b0096008c022892f00ea086c48d838704de236c49985410c0a00cc47d402380c6113401789350096008c490803100f6246a018c02312421764017893500aa247c1eb804b06e60c04018845502e5018e017893500aa247c0258373004624842a088db070e246c1778ad8805f00b4495804b06e6008c490802f123a1e440a4405580960dcc011892106fe0df401888da80770cec0fe402d805a00ec025837300462484017891d0de2236c031809f12360e1c1bd8935123e251402a85f280c7236c02580231242018c48f837f06f624d40f4891a80c702a439580628153236c0258373004624840548ad9123502a601d804b06e600bc48e86f1070e24d44a2874700ab14dc1998cbb15ce24ba01dc04b06e6008c4908055126e1dbc49a84d3005a236c1bf8387123e246c654803b0e623604054862f036e231c0d6402d804600b449040558046248402a89330ef2018e031891b126a008c490804b00f70e1c01688da80c7012c1b9816c80ab01ec0b7814b00c61a5c1018451073e008c49086870bc201941a9883511f21c1c2338055099905be0178b291239052e3a7802f0be21cfa031c0231242176449b847f00c501ee61d88fa80c7018c01189210c5a24cc2ec863b126d018e01189210b5e1764316844d08a20e7c49989350096008c490802f0c0a17fc47d892f0092137430385ef040e35a4311807b123636e41c3891f11b622cc263806308cd049e10383d480f701ec29a404b8096246c0118921005e24740938933013e052c31684c5069e07a456c819b103e095c49a8389186e000c068891f11f61dfc174871f0c260c7422f892f09c6133c37d414b8096246c04f81271266008c49082eb1256052c56c416d8046248404f8ad88297134c48d809f0046248469583a1071224d448f8bd71106215c1a7879f0626138c0dd8435087e077c590892e829316bc3c3413b8a2a041a04fc6e5013d01861a780610b81049e025891b0362088a060c51f02c615ba054c70109a61b9c04fcd810585014634b8adb0fe1012e017891d0de2012c49a80510e1e10fc2f881270bd62d741994051809624d402889370046248449782230bea17fc04f89328097014449b802f123a1bc439b80a9009624bc38785ff008a24cc28380c11255012e017891d05c21bc421f804b03760c1450f88830e1e17c425885230e8218cc70a404b805e24740258b2480a3014449a82230be21d3c0118921005e2474093813b125e17fc49981490f2224ac059810682931de429f86a90d8d04ee017891d087e17ac19986590a6e1e442064127804624842fc85f5126624bc3bc84d0820f0e7c24b40f382ea05bc15940518ffe0144497802f123a0b842f880790bfa09a203cc04909fa2a3c0dd863316c60c1203ac5f10bf2011c499843f00ad014638c87370e9e00bc48e82e10de215ec53f80511256134c3ff85f50c0601141cf88fb092e14545ad899480a31cdc017891d0f221ffc022c5b5004624842f885ff0bea180c49988fb0c5a0b4c26284bd0cce19a428886c6804700bc48e86f100ea24d4028892f015203cc011893707821c6403c82e1141e15ec2fa8a3514fe01144ad8be309da24aa022c4d3073e0882011c04500460144497802f123a1bc42a08ae712661a541fa40c98b3e1d6c2cb40458152008c028892f008a247c283892b0192283c2ff80c1126503ce03a83f7087a01e601180450192247a011c023005e2474028892f00ea24d446d8c5312661bc403c8d3b126e1c3c060c7010be217d430184510bc2022c47d8a770f3220d203cc023005e2474028892f18a624cc3788a190ac1008e4958045123e00bc48e80230dba1ccc39a8cab0f2214f42704023925600bc48e8051125e01d449a88db18a624cc1c286f100f2204c40a881b14fe28f43878adf0be217d430184c511f601943e780c10046148c2988c210e82249449b86330cfa1a5435a4023805e2474028892f00ea24d46298933098a0e143788023126e2f8c3df85530582020c2cb4023898a1a5401180830d8d0306017891d07660f040d5893680f3236c017891d00a224bc03a893518a624cc37880790a5603041d983c1126e1a5450c83d2818300bc48e8051125e01d449a8c53126614ac2628523070a1bc4201816b024e1b1c2cb86950aa624dc5f188950ffa) (q (ReplayFast.packedGroup 6 0xd4c55488fc862b0dfc574423f8592107a026c23f009901860438060838f135418a40cf84561c643a987390a1a1872004c1c70012033a226c8f705662382222c4d309810d1e19e8065068e178445d444180d212f2163c4b90b3d0886316822084df0b1c17a898c83d305f412887470e4e1ca43e286df04de15240f4883a82ab055421b443d898a184c21f8e6f0cb2185c56a8dfb008e193c2d643bd877e0ef4239443b8496385204ec0d501390b5e21d890705ae216221dc41d1102241a11dc0d912c106de0db823a886b229c457800b113510ce007891488630e2c48142038862080a204c3af15061024421442783c2286a209c1e102de01aa18ac6dd013e0fd412a806a85370ebc14d8314881b0abc72b429b83c201aa14ac29b052a09d2188c7270621008e0b788f8802b005401143a38746008a0a5c14b004507ae0f5802284f309e4011440b93e2008a06dc0db0045014e029802282a7054c011440999ca008a114c22900450fd6502802284ab095401140218042008a03fc07f0045091e123802287e31804011426784ce008a1e9c60f00450f36294802287973a0c01143b99282008a1dbcb7900450ebe5a58022875b294c01143ab91e6008a1d4ce0100450e9e5938022874b2b2c01140eb81d6008a085c10b00450e5e72a80228023004401142998532008a1c8c8b500450e3e6598022869b3134011425984b2008a195c7f700450b2e6428022859322fc01142c79162008a15ecbe700450aee5f0802284ff2bd4011426584ca008a121c243004509ae135802284bb0974011425b84b6008a13dc2bd004509de15d802280df01bc01142498492008a138c27b004501c6038802284af09dc011424f84fe008a0f2c6450045073e138802283930724011416f839e008a07dc1e5004501e6163802280d30b24011403b8596008a00fc397004500661d38022801f007c00781dd129d003e195801f001e265c1a9801913fe00ec39883d700f201a419583a880f30ec42ec85ed02dd01a600789970016350200cc00f003100ee500800f132e002c4b482e1141e03ec47a8387007608ac44487fd060a17c4007899706a60194726403b801e265c005896905c2283c2f880fb11ea0e1c1958079001e265c005896905c20d4c07d88f513e616ec032867504ad00664cb801f001625a401d824f13c20e3c395835700d200643a5432b8dda1ef438741dd86a23594011409f8722008a00fc09f0f7a007c507894e813f007c4a7832b04fa027c4f0401f803e07720fdc1fb0045007e1a6838b003d0cae0ee8353033630da0eec997065607741d289690de21e3431383a98a0e09f44f043a5801e110c4a741d583aa008a0eec997001e253c195898101f623d40ee89690de20ba41da8e53102628d419181f10abd0776007894f03ba270200fc475003d0cae4cb800f129e0d444cb800f129e260410b89b3119a110c469896909c214fc18189fe80db01b401140fb81f60d441a98253929e003c4cb40fb81f630da00fc31f1506007a07dc18d132e003c4a7880b004500662a685370a921cac1c780fb00320bec129801c81f70d4c26984e300ca360407d80df08590a961528245848a008a01dc03b0c5104ee09d8025065623fc4b78a1912c90cae6d3813b8a0e25842698451073e13042f080e31b0221d40f3832b18c2082c1f882d108be116c09d84e68657141c4b0839f0bc200940f383a5063a0cac4b48ae712c90e96283896109a61304071839f08a200942328467022a08e421f82a112ca02542648ae712d109d613a802284fb0e7c2f0845100ca0cf41a38a771175041606c890d09a603946c2827d1ada04120ebc1d70045080e21684e283c7255c06c890281df03bc011401583c610fc708899f002a368c10185d0873b008c1a7839d19ca2d2c575887883830b840e081bd060903be2a080ee849b21dc01141c185c20c1451481c104990e8e324865d1a190e66326878e871b27744fa87cb11e10e2e1ce8022871314f468d42e7947a0b9a1a1c3a3004509360d48792844b0934011403d8f5200f41af822517950aae25183b9076e0aac151433b9886008a19bc8a908350cd603d874c8667192c01142df8a7e0b7a198c4c5063a199a188ca6b004504de0be85f7026d0c0e17483b506f21c7c00084030a06028417583591a721dea175c6f1101a2024401887d095d0b7e65f802285bb195c01142d597fa008a167c31d0c0d0b3617683431b1a008a0f0c1e10045094e1298dae858b190c329883a85870b5426586b88583197c01142b38b86008a158c3ad00450aa65a0802284df32f401142698732008a128c3a90045092e3288022843738ec01141f7859e008a0d8c4c5036105f632a802281931b54011400d801a24e203bc3ab0fa605f201ac1f70be2180c03b803518ba1e4426280c9132618b4333821b043b14c40c18a6884371e4431686c6819301dc3018035019227dc10e821b0f22148c29f854113ea1e741c28b65147e308210dc03518ba17c40fb81f115fe138427386d70bca2492064c03518ba07c40fb85f10fc61b8436d83b10bca01dc3c68507098a1a546c0850b07a614bc0f388a50192158c29e801a806b01dc302825103e207dc2f8824b00921bc45478afb04d209bc500821b129e0b8403c837306fa00d2137c049151e0ec411e8457004619746868adf0cb1) (ReplayFast.packedGroup 6 0x13cc1fb8ab106a601d403189f480eb12ec3ce8075035f0194005896512960d4c1fb81af08e22ac44658205057e298a03ac00500ea252c3b989f303660d4c61b841711960f5420782068367145c4a541af801607fc4b241518de20ba46d38503076a204c51a83250646034401a87150a0e051e22289dc820f0dcc1cd822d06ea2b72076c6e5053503a62708d770535018626a853109c1016e0a3879c80932b1c5418202805f085c2f885fd0c0a00bc024805b151e196407483a280b717f40178235000a1bac0a8402f8c0a180c2fe802f0be2264c02d89f3098a0cc4316821d0d8d016e10b805b064200140178603132618144f985fd069e01844fa877907420b5c05a897d12ca00d43c88a6d0a362772030c02f0c06264c10b805b06420d3c2fe800501da2254403806112ca00d463e89a912f903b600287190c061bac2fe85f11c32041c4ee405b800a180c375805b15be277202dc0050c0603b44fa87190dd617f42f884e9073e114402d81070dfe07c4543889512ca03444038bc6820f001426981070c1a063e28a8b5a81db180c07689650f2217f430189dd073e088c2f8805b09a6041c2f08a770e52079c0d9884281db001430186eb0bfa2b7c37f89dc805f00142f885fd0c06181437580ed035e082c4f9802f13ea2b7c025402f800a3864139894b09d2063c4be89f3098a00141c1871913562314375802f0f3a11bc4448895058a1cec6108527019e18741d987510aa6165c041820f04f60914100418f93e6131400289ab118a08f43ce846d0a8207dc0c78e45177a165c3198b5b1926099404d824d09b20252132ce9108a615cc0b186310282099409f423d87760e0c38c86eb08de0ab411e4273865e008e0568d9501ba008c20984e2843301c43ce41af835e082e30285fd07ee1a9411a8252835f03b400286050c0617f42f8821713e6259471280350f22012c4fa81af0642082c536873912fa223c1778a3d058a071c270420b8dd6082c1e1827284171e4402589f5098a0b7c36b820a835f27d44d586eb07ee06bc10c8889047b22540678c2084171b8438c86eb1002200c51e88910e721d4c2a9866d047a0b142cb8c830106082c03542df8f22012c4fa8801147a1384162c5230a8238ac61040ed8c0a180c2fe838f073e0b144f984d30ac203b428a879e858b17f402482df071e0e7c2f8821708a20b121c7c6050c0617f41c742df8c0a180c2fe82df071f278411a89dc868f14e43ce42df8bfa1bfa162c70515f50546302821706522b7c73f89e0800f0f240038c7d02a20a3431f871309da175c21241378e321bac67182e314fe15ea025c2df026e17dc23c817d009504de2fb8137000a0b7c162834686af189412dc25b0d6d0d1e227878e868717d42fe8910862b0074009801b19c210bc07e429585fa0bec12f842d1775008601081d704e9073600f82450295072e0128d04835f264c1c189f482cb075c1d6415790b20d9a00ac0150861018617680610b9900560b28251002a0dcc0ab81af080605ac0e5878d11fd072e1a288391b2906be48b8e75002a205451e83150e22148c377879f1219055e00a8b3d077600140ab8015035e2d143884157802a39d412889170e22171c73486ef1a0223fc702890c802b00541288916802b39d40ab80150dd61bbc002890d168a06ba0abce690a0e23fc48682ed068a397200ac3571cea048444d8905002a2444573830311fe0bb40ad8d950396037453281571569059604f8900822f14c46704089898a0222077c61f0009031603286190bce0e7c2288347160a1f92057c18f0f39017664c836f06ce0594062405980b210ba01cc817110600c674a8c7307f20efc253402f8a82004400f80ef09c201ac03783cb09ce00c401b8294804f0d0c3ce40058966118c4a9800513ee009c20781cc804f00e410b8433000a10f44fb40058072009c2318953005e280c057805d0f3a063c10b80251376235424684330c5a266c38785f5000a26142a0838e815f118c4a98217004a045c21980af15ce27da057c117015e073602481cc815f085c05741cd887e2cbc0e6411788c6254c0178a030072045c0c7818701061e74591805d13ee185403284c50f9e12f435e85c9054208da08bc03900ca186426280030b3e144c5348b2302ce03da017c039022e33ec10b8433005e27dc01383190e7e17c42fa8065098a1f3c23e83990b2a167c0ae808316461dda1ccc4950fbd045e017848d13ed00be0178399042e045c219803908c6254c2c08d6f1082103c2844347873e0d1a1ccc0390a7d045e08b803908c6254c1cd83988073118c4a980250072009c23189530632009439f8adf0bea09f44f2403993ee1c4428389e512de09f2013c027123225b406c8df3007102be2548432807300e424b8117004e24644b680af095e2bcc67d44af92da009c48c84970072045c05784a9073210ca057c34b001602ba254c463081e254a24bc9f708c6254c01c8027123225b4012834b0e1e17c42ff85f5086633ec032853f098a1f2436385950f5a218a246c463177100e623189531406009c48c896d069600e44fb805d0f3a063c61b4039804e246401c896c891715043ce41b9810603fc07c805f037100f63c5803c85cf0e1c50b82e6890f33ec3c2446786621b1a0cac1950f3911962a180da88c71e5c259445f82b2070c187445587ee))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac23740b791362414252891080af02dc481401d8a62007435586a7098a081c534401d840e126c00e84470dba0ab4155844e803b14c424d801d03ca38ca00ec1e5093600742f88b34803b007400d8013085a07f402b444f83fa07dc14d84fa889b0794748444783ee0a6c1d8444583ee0a6c52f443d8a62004c00e83ad8036080a1c9cda701150bfe1ba837301290b4614a8323075908e6262831d08d1045615d86db055a0aac0fe811484231de411c82bb0f8a022c1d583b106ea0dcc1918867012a10f417f8b6d1442144c321801303fa006c00e81e7022a0b441c9821085ff08e415d87790f8a022c1d5837506520c8c4338373012a10f403d8d7d0e8e190c17f443d8ca6130c35d423980f6012c3bc8d7d087a152411c87470c86059c7198791016a30220b3c44502ce0e5211cc779087a15246be831d00961b6c369872703fa006c009801d047204541508447181208443c8827d10d9111e3bc80b4887b35f424c8749124a1b7426f4175996e152429b8d0902ea1d1a218c353031a108a212c31d1c2d104e4cb804b13310b9e045892884b70a6c0fb8a70816f30f44cb80b717ba27144c9424b8916138205bc633187a265c05b824b132502de12d89990c0602da12dc9970736096c3678bdd1325096e4cb839b0a9214dc5ca8d151882036c2298747063a096a0d5c2e7035510161a38afe86df122c2734249803e0924114811106dd059e0b383c28753043c1d443f9822205021f9c1c903ae21ca1f7c5870193079406443ed86120eaa0cfc3090129057626286c70c3216540ae807116462f3c49241218242067a1f5c1210aa101ce09080728237048408d411d8242047208cc121023104f609e879c8287050c3ce413f827e1e720a2c1450f3905060a0879c85630ac43ce43e98a8e1e721f3c5450f3905fe0bf879c830306043ce406d80da1e72037c06f0f3906460c8879c8317062c3ce418d831a1e721f0c54d0f390f7e2a5879c822304443ce413382661e7209ac1350f390436086879c826304c43ce410f821e1e721eec74f0d410f5e3a7857487ab1d3c37943cf8e9e0fca1e5c74f0f010f0e3a7857087731d3c2b940058ed200121d8c75f00090eb63b1800487571d8400243a38eca00121d0c56900090e662ec8004872f115c002438f8d1600121c1c3e900090e061f5800486eb0f84002437387be00121b6c3ed00090d961f78004867715ac002433188b60012194c3d700090c8e1ee800486371d6c00243098d0a0012183c67d0009022e045800485d31d7400242e787ce001216fc77300090b5e3b58004857f1dbc00242bb87620012156c72f00090aae396800485371c0400242958e060012144c7310009022618e8088850b1a7434d41058692041212ac3cf1ab102a61c280a8813b1bf404e41b9869606e211ac7190ea5074e19e81d2805f19ec017422d802228da111c5fd044508a617d825484370b4c256416182c200ba0e6c3930f59071e0b983b88383004438e419780d613820a5c2ef038d05261a4819682170cbc3d54107873e1782075c38b0451036e3218624819f003c194401980321e72015c33304a20b0465a400985c6004440d87fd05560c1c18287bb0fae00ac0044079844a0d9a038c563000901062a480da802301041c0879d06ea0dcc00880cf00f20e043ce8011031601b40208375019e0c6c39583f700e201041ba83810f3a0044067872b0706392411640cf86e6033c6db82ba802301041c0879d06ea0dcc1fb8011019e36dc075867106da01841cb82c1194903ae020837507021e740088373019e36dc1c180251c6a086c19d8c54819f1c9c1998a6e8157178c002401180820e043ce8373002201e619988b880230e043ce829500821cac1b983f7002204440868095029201c600280eb107500461c0879d052a0104395801107060dcc1b78309048a02540898e4907962122020c3810f3a0e0c1b983f717060a54020807100f202ac72483aa81570044087810d10f202540378245004101e6036805f0576062c03c813d017204442488d1a80e30c04362838300e230f44ff407180820fdc5c183810f3a0e0c1b983011c920a5405582bb0756346c0868071039a0252020c3f717060e043ce8295070600441b98025060211ec24282250752042c086887900de0084362814b15f900d601a802f164900d61fb8235006a0e0c226810718b627d201acb25046a0ec402081c3118a26ac04585f1006a087c0678a35102610046f983b313ba2fec3c140cf85c20c6410b83f706020d5406786f10f220702067c6f10fe6287c51a8817064e101c06880ce80830b843788305164a1fcc3018035146a0c9c6f980d113ba088c543403f807e010422388a6845b0ac414a822c84e70a246c5422d82920aec11642658dd6331a116c095080a0d92019cb7d06460a14019401f803e1e7210ec9df05ce20520a4c2450291053644485fa819f05ac07c40bd8e321bac1e080a711122254067873c814f0f0440d87fd100e2d942018a290e3a256c58b80a1017a00ac0a682850346029a105c3c10e321bac5b28b190d32204a103c6950009069632c843f098a184c7378ad503fa1bd437081a48403009438f82e319b5022626280890d7234fc00241ff804a1c64438857a83ef159c00241b38e3e204c43e840308021cf44af817b0a4a0a3a031c3f71562) (ReplayFast.packedGroup 6 0x166c00e86ba83df1cd43998e9081830a241d183ab053603020a8c3df0432016a037c06f1085052e2fe8466823b088c017407f80fe06040c882c9066d027e20d841d04ee062200bc017104a005c0ea809f1382290204fc09f12fa005c10b81ef13562314221896500631c7c1c28303000200c42fc84ab1111027e0ee8017823a259459281ef122204740a88385035a25f41fa809f05de0ebc421814b18ba0d0c27183d3020e138424a892513ba10f460a85070b8e005a0d6c9651356231438f8a411b4e12ac09188891779054600c83af01da05440b8cd811085054600c80ed023a259448881ef13562314179824b035a25f41bc83b5000205440b88402835b0ea420281ac82b71144222411d85da0d140ad82d91cba365400c809f13ba07840b786ef1086037455a811d15be0182127c207042e17c41a184c501161af2123c289070205e2026c2890706013211ecbf5122107be4fa800703d227cc128840906a2244416c83fe83d30b5c0f4417182e205dc4128911055e27cc00c850713ba03b407484e31b4e077a0b8c177104a244415789f316c237cc38a878d1b4e27742f8822312ca022c6c9860682d71bc40b5857d0e2105ae1fe8da102e20a9c4d588c50e7a1d0438b871f0e360a3c4be89f30c6605dc0b589ab003e07bc230834d091208b409e836b00de0bf4421422d803e04440878e9110860894037827083df05dc0b581ef07020e0c04a806d18d907be610857d16c105e600f810d06d5042e05281790512154c2c2816d0b06141c00f85231d5227741a6843900ca320c30c833b065622ea07ac06d0129039e0738993004a114c38785f10c06240c2f3810b131e255c3c881ee81cf0094003870f01ce315c116873708a6179c45e890d01ea0f540f283cc845b00940738c57000e1c3c2f884531be607bc44d80f58be2114c34b84c501ea07bc48288ff06060f4c48041ef898a079403486b881eb17c4012832f0216179410783d3010607bc6e48889112a099416280f481cf0094003870f0be200442298697118a26ac05e8965065e042c2c487a30bca244410782230bce37cc04184c501ce08f41e9897c81cf1214245836f1906165c22c84830772039c07b41ef80221a5c04889711202029c085895483b70e8c1d0886700e2131435d81e505ba32d2093c2bb01160bfc08a812683a714c41c4414580de1b940eb8069049e09d456981e506c6004c1a38144834b0bf417d886e824f022c16f83aa813b173417b82f904be21e2027c32307321082026c24506d1006e09388ca800f1bac00d800713ea1c3c0e9898312a2004446883f70c0617d42ff891704a6019406289e3009e013444a881b100e100c20082a701421f244b582e1013a098458b404f87660f044b582f503b501364a88603122e17d41fb85ff04a603144f180650be2074c4c1801111a21bac3888df3098a03f422581ef080610040b582a701421f244b5804f0ea61d54336804d0d71013e17083f704a61bac3648721009e20143d981a501ee165c068855309ed013e375809d064a0954276808110ca013a0f7c0111026205451a8a1703de1b2c182806903761f2411b830d12d507be37587530eaa19b4276804d0d72359c1618b2312d60f9417a832f1119074e4a8801111a21bac1fb83bb0e460b8c5b0870f18ae17c42fa85ff122e094c03280c513c6141c2628091112a09943a984eb009a19b436886b90b720a9c66a830481230b8c39183bb00220242026c01d0aa613b42ca85970d6605ac3e4822d12d5001e00d83f7009a012c29f8253000e074c2c08c83108a1bac5738a0f011a31741f8891083a70fdc02582530dd62b9c4a5400787ee012c129853f0dd6074c462894b12fa00441dd872316c20b8c2c08c830c761c3c61d88450be2244403281c9048e15641538965080212ac4098895146a202400341d387ee012c094825281670ac405983b6809b006c02681d303de09fc6f9894684ff2e2403ec4d31b02059c1ca8107073e230c0f3807c83df0fdc50785ff0566094a0e9cea70036252c02683f703a6283c159808c809b006c375804d118a26ac4a5897d16c2004417183bb0a0e0e340bb8cff19a61684409880914fe07ba026c6eb07ee01343878b8918ae37cc190890d03a7059c228839f160907365c48c571be61bfc486404d809a044e6f980d881b704ec5b0404d809a1bac1fb84e109ce2b9c5c481d304a5013647682170dd60fdc2a4853707c220ec5f6817708061c3c40985f50bfe202413e82531be6036c4bc804d12c1006e0e6801b06a2094418f8a8308ea211200dc1cd01660fdc128827f05b2109c0748371108a15241f0801b0e4e0ccc3a383dd0226244447f8b890f22041c486411380360ccc15c83c10f22044c68083771b4e204c06d88090099044e00d83f705d22e244ee897d01be044c1958beb0786382c53842e9820e0f4c4bc42b992ca2e243018107166e2582156c019091603a20e6c7ff13ea17fc2fa8603019e245c15681cd12d637cc68c82b8855b07343c8827d13c5069629f853d0a62346c0d289170ffe17c42fa845300d20ab20d2c6eb00960694623421b803a086a001c01d00061aec28983b905d10ab600e86b70b1e1ae200ec01d0a62126c15687fe839b01941a884f3039a020a156c1a5085a180c2264057870e015c156842d83ca0c52156c603118a)) (q (ReplayFast.packedGroup 6 0x37cc046cc0713b901e6010897d006e018c004806f00be37cc4ee84d301ca2e6c273845901ed017e1ef805e8013005c4a5802500020d2c11e4001804225f401b801700c6252c008811913ea26ac4628965035a0ed4000828b0012100c444816a80df005c4a58011023227d44d588c512ca06b4181405f93e604644fa802112fa00dc00b8063129600944d588c5068e1c44748850713ba1c3c2f38da706860c0c06c896480bb00841a380b4804300dc03183f70232007c010818b02fe02541c1824502660d9c13d87c30b3a0302010c289054e018c0108df313ba01e407c4021803e00dc00b8289054e01bc1a381511d2206ac11283f706aa0174034802103ca0e041c180f504e1017601b801705120a9c0378347003e0544748822507ee0d5402e80219d22089400f832b06ce210c086813500410176144801712960e041c18a0f012a023402f827d00ba03da05ac11913ea25f438f801712960b8c01b801100c626ac462852307be2f0452580c71d2221f4444861b1012206c0048d39094609cc67581bd06be02fc3f5835c80f3134c06f8170806f264c0c6811913ea018c4c98037016a25f4087852300f20f5c0c180171296009c02d814100da0404088896511520d2420c411186fa0b8c38c802507922d841ad85770f6e36ca087c11913ea005c4a589ab118a08c45b089650a0e27741a48160816b01e401b8993004e018c08c8017023a105420b81910302025412283670222043c09880b507220f5a08ec079006e018c08c83d71326009c0a8811d068e0fe208ec183004e3a44399822503ca08a4138822d00da055a03cc993031a01e205ac165057a210a03cc12512fa00dc4c9802700c6005c08c89f5129601d448880251356231403c80b512ca08c43c88c7f0a461c3c5ad811c824b264c0e38027024a0d4c0a88965122204fc0f78142827f00dc031879113ba264c09f8da7068e059a099c289069a0914026836705fa04cc098898911f209d20a3c9dd04fa244201bc993006e0b7c0138079823227d400b894b13e601d411f40379326063408c89f5002e252c01b8993004e01d44888079083e060c157407980c604644fa8993002e252c4be802700ea24441d9832305fe05e44b2806d0a460d1c60b878d027a141c5c58146806f264c013828906520d3403c819103020b2404a8245009a0d9c17e81330262210c4c4803704e901e64c98027083e01e403741439326009c0c68143083e01e61a383df05923a44086807882c304644fa8017129626ac4628231180e25920a1c027069a063403740b18846028620e83750591018e00b894b023227d401289ab118a028403183f7002202bc245836f16b602c41e5870f0d2e02f44b2814312220d0c0b0802f1906083422c842f01ba03da0a1c34b186d02c600b894b00c6122c6bb814312fa02bc0508795040e02c40bd8295047e0d2c471888c82f725941da817a8163081c3ca80af07660c6c2cb817b06ca0db404a80b101ee0cb407f417b802e252c1718011023227d44d588c512ca290425f808d0245050e057848b0285018e05089930c5a27cc01380171296018c11f4143992635dc124413f804e086442c40a1802e252c08c89f5004a26ac4628143002202bc245836f0b32167c6bb8c930aa6123c124897d05c61c7c09f817b12ca092c1dd8cc70e1e225453f881b0ffa203c2018401060a34e41ac80a10506087c0d9424b802e252c0388e91052a0eac1838397081e27ca0bdc143015e122c6bb8c93049225f41da817a827f04644fa80171296050c057848b1aee324c124897d0e3e0b8c2cc855316b6167c00883f7004a26ac46283b302d205ec4b2813f198e0f3c387889514fe0a0414f881b101e058420184011a7202840d9c1b308e504fe0b480af00e20db404a806d0162156c09f417b823227d400b894b028602bc2458d77192609244be871f05c600444d588c5063200040d6828b08060bac1818d3902f50926124806f803e050402d810f00dd050e00b894b1326009c0ca8143083e060c02a824a8287264c0ca848b02861b1c4f94143932606540a1848b02f2009c31d848b0b3205040b48ba90a3e041c1dc424b93e608fe61e891082f3009c10c82fe8287264c0ca80270286122c10c8859083e0b240bc86e504950866036805a8287065400f87350e663a4410c83e702860d84086823e8233005c08c894b04c20e6c13489f284c309844c980170e6e001c3e2894b004a0acc4f98d0b04ca1d142a48e91060e09b40348ae30d6d09b639b82611326001c15989f3002e046468582650f8a1d142a48e91060e252c01289110572259414a83ab07620d94387826d06861bfa15ccda700690ace00b894b023209a661e891104d20a3e089896484d3005c4a58c3d12222c942fc827d1d4d0466147873704c2264c00387c5015614fc2c087850f1e09a419982c11d22135403885210b32061c08c42af987a27ca147c737051e37cc1c6428f85621cdc1308993000e02ac05783e90e9a0ccc1608e9100e21662130c2610b5e0abc488800b12ca1e444ee8779051e27ca157c2610ef227cc61d82be854f0bec124426180f6098419982c11afa3a42130c31104c10a3e579827c84ff0154218426184c23a442a4833484cb1ca4706426180f635f212fc86716d1000e001859e802f005c4c9838b002e264c1a7840884ab) (ReplayFast.packedGroup 6 0xb2457985cd07421b7c168403d83860e1c0ec40038646072c573800312d1005e00e808100020e64013803d013e0d2400b403d87ee0c8c0e58ae70271000e1ba8867000500a600e80010052245c0cd807f007a0e6403b8da700cd01de03b81d30b3101de0388d1b0a7a0b1a033c2bb05560e5c1d5403d810225440e1819b0c0626dc46886f107320fdc1d9832906ea0bfc1b9898308be0b2404b837b0fe61fec3fc8a3502561e841e38b1712b6000c0f980d113fe096c4f180d501a600f403b84c718c203343ba8067017100a600e802901030e2c1cc819b069e02c2014c01d0732000401488fd1cca066c21981830006112404083a30b320c1c08b4081803a0e64224807119c2017605e86c68007066c1cc837500060bfa014c00100fe007460e802917ba0e644a7839303b500a630186f107320fdc1d9832906ea0bfc1648097033a021c1c382e108be05643f987f90e3e080451a88090f4228ac1ad83591c0e2c5c4ad83c70206053c0d3808103ea0adc3f78227048200a402e407997ba24ea001c4cb00f207dc0014087929e0e4c26582d5019209540388cb480ff0c6400b4031809e0b241d080e112fe0b4200bc01d004e122c00e819507320dbc2cf814108ba005a011c34900fd0076043803100460004573800f040e0072043c02306a2234c03284e101fe030404185930b160aac1c783a30762229414f8e0b1532073c119407983321afa03ac01f048e013404a405f83aa0d4400c831680bb18dc2d240378dde1bc40f1403581160f32015ce651279008e0008023006a245c3e280ab009610cc2ff8087002a1d1c232802b0e9100d60008023120600d4103843318a62c4c47f8037121900d601a88ff006e24343778b1308661c3c2f885f50116131402e824d0d7900d644d890518a610cc1818901164a0a242fa82bb01de0f4c03c892500ba318411c402b8a660ccc67040238002008c01a807500c20c0402f87c501561e3c015848680bf0004011803500ea27fc1c9820700c20a6402f8207098a1aea03ac0610602314c03a87c501561e3c015878480eb25ac14a80ad05b2365406e81ea804702d403a8001006a008c0638c5b12d2315c60985190a021e7a063c385018d008e14a8022818f18e43018ae70d8616f460940358002180c01a40c18a7a10f205ec30707420fba05ac0b50dda1bbc0ad898e816b315c000408f805e255a02ec08f00b902367328000810f283c47e407580020ab4018807515ce094a03ac48b015e081c36340358e1e00c66e08037039500be62d80008043091c02680f500b5005e2cc80f703ee3262000c0010062005c0178021051d005e01a8001802e04644fa894b000200bc01880750a56009402a817312fa1c3c06385f1037626d201ac02f0062005c4a58025006a2b7c06c403592ca264c00b8001129604644fa80350baa021c0e040358062005c4a58119132627d401a89f31be6277414d80011cd225f414488c5135600bc10b87fb143e213440b88831bd212dc15a83b3012e042c538800501c6067a043c0171296000406680cb132600c401788c5135604644fa8965006a27cc6f989dd04fa0a6c03486191cd225f41448065042e06ec3c4808d046e0684043808f07060c240908005045e13e406f8a771085023610b81bb0f1208dc0d0821480f30a241c183ec806b005c0188269129500be0188911006a1ffc6f98da7044627740b3818f005d00d601a80171296244461e89f30726060c6d3803985be0c742128493024d00d600b894b004a00c44888adf13ba182c0188017132623144d5894b023227d44888001043a27cc4b28a0f068600d2018c0790072005c4a58031122230f44f9808d0c5a060c037814b0ffd023608c89f500621c6400b894b00020e1c01289ab118a264c6d3846f141e30f444488950be231747208c21058a149c26286330c3a1d442a98597030e020c12684d880f300c44b2802100f200c408c89f5002e06bc00040798062259401080171296244461e89f30c5a060c037814b164901be26280638a6211fc5344021823227d400b894b00020e1c01289ab118a264c38780a70042082c444869f1c8100c6018806300730d2c03288ad007209e40dc40398392075c421403192ca00c4031899306a62ac461b4031802e252c1708063042e04644fa8001070e00944d588c500de1e5401c8af3143e200c38782bb0baa070401880cb019a25f403287890512068c1938b1701a20ecc07b858d01060cc4002406f80c601bc00ec44100ca00740ae87ce80df005c4a5811913ea0b84031821700020e1c01289ab118a27cc01c8af3143e200c38782bb0baa070401880cb019a25f403287890512068c1938b1701a20ecc07b83ab0662020a031c911002e252c61e879513e60094387824f00bf09ec126805d874206c201bc0e504b5002647182fe8003005c4a5803700c604644fa8025135623140008009004225946f989dd01b2134c5cd891104461c3a010c0110179002600489650042044c4884021802e30f44a540098d2e2c9431d879118ba051a000c037004225f4000806f00be0024060808c801300dc03c818b02fe0254010897d000201bc1b6829500be03c41a58d7712220cfc6d3820e8003018c02e8001001237cc046c9dd1aee397203cc02112fa00dc03c80b500de0234060cdf300c502d603c80630002))) (q (q (ReplayFast.packedGroup 6 0x10cc0258003000e104c48b803984360882014c27d128d00961a9802480372b0400d4025831a30da010c62d032a122c36340138b7e165a004c01505b223fa002c167072a0d1c28f8140800700140018001002603ac301838b164a0022009c003000a0fdc554838b001f03ac024400985222b62001c0010006180c3878a3b1b821bfc0e54003802600840048737000a000401288fd00aa003c0018031065205cc16588cb030a013412281a505fa0d9c0eb811b0cc2095a001c0090002000c002802511fa003c2198639002e002c0e5893900aa228c29583f706fe1c7c5eb8a4310fa220c44385071472215c426894700ca0a6c13e85a318d207e40dd829303e217742ed844b050a297c5d8855301e6160a007c00b00aa0fdc16f800f00ca186418589e9007206dc15081cf00a10096732843310a600e2009c0050002008400982df086639940c68c3711f900860108005141e1152010c005000217d401c80168027009c0104009800a0024009839c804300a40c680a080130004010805d000a00840008025001100ce19e89b4804b254448b835303760094205803c801300844a8800500120004012803305be00f2019c91700160d4c02a802507ee014c4c1830f0ff228ac573843300661d5c31980650616014430c857e801300140108951004a00040048e08807b2b9c4ff4009831a009c1a980090595008600282bf062201ec6be87c5008232d40128747004232ea01cc08b030600e2011c027004500d6013827e8037019419e801b01fd00ce045891705a600e200dcdd10f6a006a014c41b0846064417f400f801e106c440841c801f0dd412f82fe800b00a40008005010e003c0be82d7171200d2010cae7000100761a58209139a0fcc13140058052000c0008005171209f475f4005807a00a40018001010e02042fa85f1001e01a400e8021000a0e9c0064005870a05dc007808b00d2085c3788e690066016431986370c7a1ae425a87110a0e023c03b8889110e206c4268de91ae2001420340778a561bc43888507070a368424f83d108221f1c41f807710a205b421b81551ae20efc5484077870a368473481770a56206c3d28de91ae2101c15a8099025e04b405f810880b30e14054808d1112221c40d884d1bd235c4002c3b3050e00142394033914607744554005857602940b68553000a357408a4021812a00941c2852b001e17d404585f106320b8401086330c6e18f42dd86b9038212d43f987fb143e1c4451a884d102e220c283803f1ae236840478032804339a40ac82890632003c04582bb042e02a4046887d1112221c51a881b109a00fc6f483b3077a0014052807e803b17d4007821700be0084451800d127e0c0c00e893b07be0d1c1e98cb4804317d42f880770b760254034808b00ee18cc35c84b50c7a18dc008802506320b8402c81c11b421fcc3fd8a1f146a213440b803f1ae237cc0478123004200ce208846b107e00cc73b407780ee02560128df30e22036409d4077802201a402c8bbd0e8200862918df300ee2d6c010897880b30c64008802510fa222451a87fd007e28a40e08df3037607140df80590f72023e13e89a280b30aec0458799017606a40f882e700b208da040c0810e1d02362958aee803b24ec00f801d028a0692019c3fb0065021e014800115ce020637686ef0de209f411d407f8aa605b203bc01f1aee007201ec0290006000410b803d03aa2aa4189808511a601c61788d8110e500f601e800f127a00de10b80370e1e37cc2fa8067818a263a01ec217006e2b9a014c03d000200a43e28067086607a40be82d711fa09943a287470a9233841838a0f0be217d41ab4067807a000401485ff011a23f41d28aae807b00a401e80138f8a09440208001075e03b4033874b0a6e004c213848305e62e2415d81b480cf094419980670e8603a2033c251075e01046be801380260eb2010c08b059d007600e80208053000c000802900e2005416c88ff18a610cc3788b250be217d404580671d7901d600a82d911fe1bc4000889b120a013c1ef834715ce3384181890105de0ea44bb4071800600a400088fd004a1c3c2f885f5002e022c733806788a2181c0838a7703cd00a6001802900ce2f9417683451cba3afa033c00100bb2f744a84029807a017414a8029000600043018d9505b20d14176801903c205bc0a6881b1bd20ecc19c80dd08ee12041f588ce80bb00f401480030002180c02e852b02ee0e1420686a31b4e1c3c609879f09a6077c271405d8002180c00c80ed075e369c3878c131b02041c101404f803203a201ec001007a00043018da70e1e1bfc6e0403d8c06072c3874029800600044818603005231ac17683451cba00ee59b898e8053023c481401d831601d2001c0030f8a00741cc807b0f09005e00085ff019d000e00b8029003a000c1cc80550b9d005e00e8003002e0bfa018c1591275005e0ce8016805300741a98002802f0d4c4714003805200741cc8017000625ac0cd829506460d24210803b059209dc04e80e10292084c17b87d0802f0e6447f829506460d240cd8030800700a400e80010102005c001803d03360e6402e83a30b32019c1a482d1009e1b7c155803b04ee060c16d85cc80cf25a4183850080bb066c1cc83a100e20b24210834912d2112402e8cc8807b02040cd8399007a24e41a4804f0076) (ReplayFast.packedGroup 5 0xc3758001012a0732014c01311b2000a006c4430019009e00280130006009c39b82b107c2001c44c83dd0736013c49e40278002013400186eb0002315c002802500061bac0008027005200fc01a803715ce265a01fc90311fe226c0088e41014e222201bc027000a00a40128013000200dc01ac01300060044720887d111228d401f80a7012900a60028025002600b402f89390f2200a2013c00500061bac013870f004a000431c84330c66004c00185f10b7600d448188ff078207043c8879b121900d6012800300260f541e6866d1c32019c01a80c512c100d637583c10382222c11a4027800a0094013802d800a240c03a88fc804f000c009805f1c3200a2012c003000e2662011c02f12b100864ac80130f22023a00ac0130006154c2aa8395121900160288015000a009c0098003004606341a4800b04de054c1eb818308320f6445483db00da016c09e83471716047c35881ed04b100561f0802d01660a5a002c00504220082002c003002a009c1fb8013000a04e401a88fe800b004c3c88005004a2432002c18d004e004c0028002806b00d434b83d6806301ec000803101d60aa45758ab28037006c47e403d928e2d4403c4039802e1c3a019c0550065008600b8040801f0e2c1a7800e803f20a400040138026005600086030081004e00980010252000a009c001086600f401c8905113600840098015001203a418180c112022e241e94013807200841fb8433098a00f40258003000223f436280410bea039c0248013049a061c04d86c70b2e249418a86b30aa605a40b184a1026e09ac12e83671201004e219802100060fdc01c88fd000201042fa80e7009217c402586c5098a1bac01e889b00a62404009836f015e007c1fc8924809314c429e83148027226c00186eb086613142f88053120200042fa8905002621f44448a7f00ae029c02488fe80af1ff400085f507ee131400186eb0e32020c2cb85530eaa057c04483c505ba015c05b809b0539012624e820f0091004e00085f50be2000c3758719184208ac2db85270a5a18cc2dd86b905ca12743f9808314fe004a029c433000602441dd87be804300e44818433098a000c01c81830c5a014c47e80630716109c010862d03061b1c0cb8189033a05bc121827504ae0b7403940538c5a060c26280030002283c2f885f500de1df201cc4330006000401c806501fa1f3c21c8b8900a6039c03081fc80a710cc03287cf000200f401c8053074e2e2421c800d127e228c181893b07a6018465a405380ca1f3c21c83a7000624f402880e700c232b2028c001009b17d4020404987c60a9201cc039086501063ff8002807b)) (q (ReplayFast.packedGroup 4 0x20244188a7f109a00541468557020a141c051801a801b054c1a480130006001400c801100f6099c0068031129e1c8c00f80230126251a011c0030002134c38480e5186213fc2258553175a29f466e401982a6000400580190c06004c0118b37128d008e005801902a60d2400980030dd6000400284e909a61c24072803d09fe2f5c2a98d8110fa35b453f81931731007e00980030002002c00c860302a61bac38685071cf5006e00180130aaa010c15184f501ae13c200cc1fb11f9003e009800f0032255c3c8898f06020004635802b141e240c4cb85f501890066007800117ba000c37580011432000c00780190dd6084401c40198026000c06d80030dd6000450c800300261e44002801b122e226c486852b04620064480401b8006004c3c8800504fa278c10281bb0065003e009800f12ae1e444c784d3005e24f44818aa903aa02140388312801f000c375800118ae003c0008b8900350066009807d000500464a8838b06823674681400d8ef205d2002c01300060004002800d085210ac4c38007003224fc0088bdd03fe241417080948033003400c82d900be008c482400d800a004c00180010dd6009c006873705620f84003889907ba0e6c49e82cd18f500360138035000600140128027001a007c016400d8632003201ac3190026) (q (ReplayFast.packedGroup 3 0x4c00186eb00020014003838502ee14ac64b8887109a00a400680d90399003600180050026001c295817700020e1464b8887109a00a4006896109a61cdc3cf84e3092a0fac5c48514801b000c00380051a76004a004c001001e0034004893d10a600340078009127a00041978bdd003a240a004c319002600041a282ed0886002472e8603007500360078011001a005402380010bea004c00186eb17ee000c00088290089005600186eb000213a45ee81048023003c006800b0632004c0008bdd086a004448b82110dfe005c59b890c80230004002826f02b20b8c1bd800300262f7400583190dd614ac061887d110e) (ReplayFast.packedGroup 2 0x38af3000e369c2198003000a0002003c007001600340358008800310ec000400d81f60002005c1d1000100265688000800f13f400040058c260002001c43f000300040028009130e000c0a9893f00162f744824003800a002400186eb0002256462d8905143200140108008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464635 : (runProg 6 (evenMask 217) (s2464635,get4 s2464635 0) p2464635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h22 h28 h58 h60 h64 h74 h76 h100 h106 h108 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z945,Z4164,Z945,Z945⟩,(R (R Z1628 u28 28) u64 64),Z2660⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R u101 Z1898 101),Z2837⟩,⟨⟨Z599,Z3983,Z599,Z599⟩,Z1288,(R Z2220 u108 108),(R u121 Z3037 121)⟩,⟨⟨Z787,Z4061,Z787,Z787⟩,Z1512,(R Z2458 u64 64),(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,(R Z992 u28 28),Z1657,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),(R Z3902 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z1957,(R Z2880 u64 64)⟩,⟨⟨Z652,(R Z4002 u22 22),Z652,Z652⟩,(R Z1362 u28 28),Z2325,(R u57 Z3116 57)⟩,⟨⟨Z811,Z4084,Z811,Z811⟩,Z1539,Z2488,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3755,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1046 u5 5) u22 22),(R u106 (R u100 Z1753 100) 106),Z2780⟩,⟨⟨(R u1 Z398 1),Z3925,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1215,Z2052,(R u57 Z2919 57)⟩,⟨⟨(R Z701 u74 74),Z4021,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1421,(R u106 Z2368 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z878,Z4117,Z878,Z878⟩,Z1560,(R Z2565 u58 58),Z3427⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3820,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1107,(R (R u100 Z1865 100) u108 108),Z2800⟩,⟨⟨(R u76 Z525 76),Z3964,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u57 Z1239 57),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z745 71),Z4042,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1489,Z2409,Z3259⟩,⟨⟨Z907,Z4143,Z907,Z907⟩,Z1589,Z2639,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1634,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),Z1905,Z2845⟩,⟨⟨(R Z625 u5 5),Z3988,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R Z2245 u12 12) u36 36) u42 42),(R u121 Z3041 121)⟩,⟨⟨Z794,Z4066,Z794,Z794⟩,Z1527,Z2464,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,Z998,(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z361 71),Z3906,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1187,(R u37 (R u7 Z1973 7) 37),Z2887⟩,⟨⟨Z673,(R Z4007 u22 22),Z673,Z673⟩,(R Z1366 u28 28),Z2343,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z840 65),Z4090,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1544,(R u121 Z2519 121),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u106 Z1758 106),Z2786⟩,⟨⟨(R Z436 u74 74),Z3929,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1221,(R u100 Z2056 100),(R u57 Z2924 57)⟩,⟨⟨Z705,Z4027,Z705,Z705⟩,(R u76 Z1426 76),(R u106 Z2372 106),(R Z3207 u122 122)⟩,⟨⟨Z891,Z4121,Z891,Z891⟩,Z1566,Z2586,Z3452⟩⟩,⟨⟨⟨Z284,Z3826,Z284,Z284⟩,Z1115,(R (R u100 Z1870 100) u108 108),Z2804⟩,⟨⟨Z535,Z3969,Z535,Z535⟩,(R u57 Z1248 57),Z2170,Z2999⟩,⟨⟨(R u71 Z751 71),Z4046,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1495,Z2418,Z3263⟩,⟨⟨Z911,Z4148,Z911,Z911⟩,Z1594,Z2643,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,Z1639,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),(R u101 Z1933 101),Z2856⟩,⟨⟨Z635,Z3993,Z635,Z635⟩,(R (R Z1337 u74 74) u122 122),(R u37 Z2291 37),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z798,Z4072,Z798,Z798⟩,Z1531,Z2476,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1011,(R u101 (R u65 Z1703 65) 101),Z2748⟩,⟨⟨(R u71 Z367 71),Z3910,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1202,(R u101 (R u71 Z1999 71) 101),Z2896⟩,⟨⟨Z680,(R Z4012 u22 22),Z680,Z680⟩,Z1378,(R u106 Z2356 106),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z849 65),Z4094,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1552,(R u121 Z2532 121),Z3386⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3764,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1064,(R u100 Z1799 100),Z2792⟩,⟨⟨Z493,Z3935,Z493,Z493⟩,Z1225,(R u57 Z2080 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z720 7),Z4032,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u76 Z1434 76),Z2379,(R Z3232 u64 64)⟩,⟨⟨Z897,Z4125,Z897,Z897⟩,Z1580,(R Z2592 u122 122),Z3469⟩⟩,⟨⟨⟨Z293,Z3833,Z293,Z293⟩,Z1120,(R u37 Z1885 37),Z2811⟩,⟨⟨(R u76 Z578 76),Z3974,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u121 Z1270 121),Z2191,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z768,Z4051,Z768,Z768⟩,Z1499,Z2432,Z3298⟩,⟨⟨Z917,Z4153,Z917,Z917⟩,Z1600,Z2647,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z1653,(R u100 Z2692 100)⟩,⟨⟨(R u7 Z337 7),Z3898,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1167 71),(R u101 Z1938 101),Z2860⟩,⟨⟨(R Z646 u69 69),Z3998,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1341,(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z802 76),Z4077,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1535,(R Z2484 u108 108),Z3327⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3727,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1020,(R u106 (R u100 Z1749 100) 106),Z2764⟩,⟨⟨Z386,Z3919,Z386,Z386⟩,Z1209,(R u100 Z2048 100),Z2908⟩,⟨⟨Z693,Z4017,Z693,Z693⟩,Z1390,(R u106 Z2362 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z859,Z4100,Z859,Z859⟩,Z1556,Z2545,Z3412⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3780,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1075 u69 69),(R u100 Z1848 100),Z2796⟩,⟨⟨(R Z515 u12 12),Z3960,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1229,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z736 71),Z4036,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1469,Z2394,(R Z3236 u64 64)⟩,⟨⟨Z903,Z4131,Z903,Z903⟩,Z1584,Z2615,Z3500⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1125,(R u101 Z1891 101),Z2829⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u108 108),Z3979,(R (R u76 (R Z595 u74 74) 76) u108 108),(R (R u76 (R Z595 u74 74) 76) u108 108)⟩,(R u121 Z1277 121),Z2214,(R u57 Z3013 57)⟩,⟨⟨Z778,Z4057,Z778,Z778⟩,Z1504,Z2439,Z3305⟩,⟨⟨Z935,Z4158,Z935,Z935⟩,Z1608,(R u60 Z2652 60),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z947,Z4167,Z947,Z947⟩,(R (R Z1629 u28 28) u64 64),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1132 7),(R u101 Z1899 101),Z2839⟩,⟨⟨Z605,Z3984,Z605,Z605⟩,(R Z1309 u28 28),(R Z2221 u108 108),(R u121 Z3038 121)⟩,⟨⟨Z788,Z4063,Z788,Z788⟩,Z1513,(R Z2459 u64 64),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,Z993,Z1658,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z343 7),Z3903,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z1958,(R Z2881 u64 64)⟩,⟨⟨Z656,(R Z4003 u22 22),Z656,Z656⟩,(R Z1363 u28 28),Z2329,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z814 1),Z4087,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1540,(R u57 Z2490 57),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1050,(R u100 Z1754 100),Z2781⟩,⟨⟨(R u65 Z424 65),Z3926,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1217,Z2053,(R u57 Z2920 57)⟩,⟨⟨Z702,Z4023,Z702,Z702⟩,Z1422,Z2369,Z3198⟩,⟨⟨Z879,Z4118,Z879,Z879⟩,Z1562,(R Z2566 u58 58),Z3443⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3823,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1109,(R (R u100 Z1866 100) u108 108),Z2801⟩,⟨⟨(R u76 Z526 76),Z3965,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u57 Z1242 57),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z746 71),Z4043,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1490,Z2411,Z3260⟩,⟨⟨Z908,Z4145,Z908,Z908⟩,Z1590,Z2640,Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,Z1636,Z2677⟩,⟨⟨(R u71 Z327 71),Z3880,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1141 7),(R u37 Z1906 37),Z2847⟩,⟨⟨Z626,Z3989,Z626,Z626⟩,(R (R Z1314 u28 28) u58 58),Z2276,(R u60 Z3060 60)⟩,⟨⟨(R u76 Z795 76),Z4068,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1528,Z2465,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u37 (R u1 Z1678 1) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z362 71),Z3907,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1191,(R u37 (R u7 Z1974 7) 37),Z2889⟩,⟨⟨Z674,(R Z4009 u22 22),Z674,Z674⟩,Z1372,Z2345,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z843 65),Z4091,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1545,(R u121 Z2523 121),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3761,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,Z1765,Z2788⟩,⟨⟨Z446,Z3930,Z446,Z446⟩,Z1222,Z2057,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z707 7),Z4028,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u76 Z1428 76),(R u106 Z2373 106),(R Z3209 u122 122)⟩,⟨⟨Z892,Z4122,Z892,Z892⟩,Z1568,(R Z2588 u122 122),Z3454⟩⟩,⟨⟨⟨Z285,Z3827,Z285,Z285⟩,Z1116,(R u37 Z1873 37),Z2805⟩,⟨⟨Z538,Z3970,Z538,Z538⟩,(R u57 Z1251 57),Z2171,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z758,Z4048,Z758,Z758⟩,Z1496,Z2420,Z3292⟩,⟨⟨Z913,Z4149,Z913,Z913⟩,Z1595,Z2644,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,Z1641,(R u100 Z2685 100)⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),(R u101 Z1934 101),Z2857⟩,⟨⟨Z637,Z3994,Z637,Z637⟩,(R (R Z1338 u74 74) u122 122),(R u101 Z2304 101),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z799,Z4073,Z799,Z799⟩,Z1532,Z2477,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1017,(R u101 (R u65 Z1704 65) 101),Z2753⟩,⟨⟨(R u71 Z368 71),Z3913,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1203 u22 22),(R u101 (R u71 Z2000 71) 101),Z2900⟩,⟨⟨Z682,(R Z4013 u22 22),Z682,Z682⟩,Z1384,Z2358,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z851 65),Z4095,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1553,Z2537,Z3388⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3775,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1067,Z1817,Z2793⟩,⟨⟨Z509,Z3936,Z509,Z509⟩,Z1226,(R u121 (R u106 Z2093 106) 121),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z722 7),Z4033,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u76 Z1437 76),Z2382,(R Z3233 u64 64)⟩,⟨⟨Z899,Z4128,Z899,Z899⟩,Z1581,(R Z2593 u122 122),Z3472⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3841,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1121,(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R u76 Z580 76),Z3975,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u121 Z1271 121),Z2193,(R u57 Z3010 57)⟩,⟨⟨Z772,Z4052,Z772,Z772⟩,Z1500,Z2434,Z3299⟩,⟨⟨Z919,Z4154,Z919,Z919⟩,Z1603,Z2648,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,Z974,Z1654,Z2700⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),(R u101 Z1939 101),Z2862⟩,⟨⟨(R Z647 u69 69),(R Z3999 u22 22),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1355,(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨⟨(R u76 Z803 76),Z4078,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1536,Z2485,Z3328⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,Z1021,(R u100 Z1750 100),Z2767⟩,⟨⟨Z387,Z3920,Z387,Z387⟩,Z1210,(R u100 Z2049 100),Z2909⟩,⟨⟨Z694,Z4018,Z694,Z694⟩,Z1391,Z2365,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z864,Z4101,Z864,Z864⟩,Z1557,Z2554,Z3415⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3784,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1104,(R u100 Z1856 100),Z2797⟩,⟨⟨(R u76 Z520 76),(R Z3961 u22 22),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1232,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z739 71),Z4037,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1470,Z2401,Z3247⟩,⟨⟨Z904,Z4140,Z904,Z904⟩,Z1585,Z2616,Z3501⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1126,(R u101 Z1892 101),Z2833⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),(R Z3980 u22 22),(R (R u76 (R Z596 u74 74) 76) u108 108),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,(R u121 Z1279 121),(R Z2217 u108 108),(R u57 Z3014 57)⟩,⟨⟨(R Z780 u12 12),Z4058,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1506,Z2442,Z3306⟩,⟨⟨Z938,Z4160,Z938,Z938⟩,Z1614,Z2654,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,(R (R Z1631 u28 28) u64 64),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u101 Z1901 101),Z2841⟩,⟨⟨(R Z620 u5 5),Z3985,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1310 u28 28) u58 58),Z2222,(R u121 Z3039 121)⟩,⟨⟨(R u76 Z790 76),Z4064,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1516,(R Z2460 u64 64),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z994 u28 28),(R u37 (R u1 Z1666 1) 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z3904,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,(R u37 (R u7 Z1962 7) 37),(R Z2885 u64 64)⟩,⟨⟨Z661,(R Z4004 u22 22),Z661,Z661⟩,(R Z1364 u28 28),Z2332,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z817 1),Z4088,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1541,(R u57 Z2493 57),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,(R u106 Z1755 106),Z2783⟩,⟨⟨(R u65 Z427 65),Z3927,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1219,(R u100 Z2054 100),(R u57 Z2922 57)⟩,⟨⟨(R Z703 u74 74),Z4024,(R Z703 u74 74),(R Z703 u74 74)⟩,(R u76 Z1423 76),Z2370,(R Z3205 u122 122)⟩,⟨⟨Z884,Z4119,Z884,Z884⟩,Z1563,(R Z2567 u58 58),Z3445⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3824,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1110,(R (R u100 Z1868 100) u108 108),Z2802⟩,⟨⟨(R u76 Z529 76),Z3966,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u57 Z1244 57),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z748 71),Z4044,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1493,Z2412,Z3261⟩,⟨⟨Z909,Z4146,Z909,Z909⟩,Z1591,Z2641,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,Z1637,(R u100 Z2679 100)⟩,⟨⟨(R u71 Z328 71),Z3881,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),(R u37 Z1913 37),Z2850⟩,⟨⟨Z628,Z3991,Z628,Z628⟩,Z1325,(R u37 Z2278 37),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u76 Z796 76),Z4069,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1529,Z2471,Z3320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1002,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z365 71),Z3908,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,(R u101 (R u71 Z1988 71) 101),Z2890⟩,⟨⟨Z676,(R Z4010 u22 22),Z676,Z676⟩,Z1373,Z2349,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z845 65),Z4092,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1546,(R u121 Z2525 121),Z3384⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,Z1058,(R Z1787 u36 36),Z2790⟩,⟨⟨Z457,Z3931,Z457,Z457⟩,Z1223,Z2061,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z710 7),Z4029,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1431,(R u106 Z2374 106),(R Z3210 u122 122)⟩,⟨⟨Z894,Z4123,Z894,Z894⟩,Z1569,(R Z2589 u122 122),Z3456⟩⟩,⟨⟨⟨Z287,Z3829,Z287,Z287⟩,Z1117,(R u37 Z1879 37),Z2806⟩,⟨⟨Z545,Z3972,Z545,Z545⟩,(R u121 Z1265 121),Z2177,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z761,Z4049,Z761,Z761⟩,Z1497,Z2427,Z3293⟩,⟨⟨Z914,Z4151,Z914,Z914⟩,Z1597,Z2645,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1642,Z2686⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3886,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),(R u101 Z1936 101),Z2858⟩,⟨⟨Z641,Z3995,Z641,Z641⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2307 101),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z800,Z4074,Z800,Z800⟩,Z1533,(R Z2482 u108 108),Z3324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,Z1712,Z2755⟩,⟨⟨(R u71 Z369 71),Z3914,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1205 u22 22),Z2011,Z2906⟩,⟨⟨Z687,(R Z4015 u22 22),Z687,Z687⟩,Z1388,Z2359,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z853 65),Z4096,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1554,Z2541,Z3390⟩⟩,⟨⟨⟨Z179,Z3776,Z179,Z179⟩,(R Z1072 u69 69),(R u100 Z1845 100),Z2794⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,Z1227,(R u121 (R u106 Z2096 106) 121),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z723 7),Z4034,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1442 u124 124),Z2388,(R Z3234 u64 64)⟩,⟨⟨Z901,Z4129,Z901,Z901⟩,Z1582,Z2594,Z3488⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1123,(R u101 Z1889 101),Z2815⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z3976,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,(R u121 Z1274 121),Z2195,(R u57 Z3011 57)⟩,⟨⟨Z773,Z4054,Z773,Z773⟩,Z1501,Z2435,Z3300⟩,⟨⟨Z922,Z4156,Z922,Z922⟩,Z1604,(R u60 Z2649 60),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,Z977,Z1655,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),(R u101 Z1940 101),Z2865⟩,⟨⟨(R Z649 u69 69),(R Z4000 u22 22),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1358,(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨⟨Z804,Z4082,Z804,Z804⟩,Z1537,(R Z2486 u108 108),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R u100 Z1751 100),Z2770⟩,⟨⟨(R u1 Z389 1),Z3923,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1212,(R u100 Z2050 100),Z2910⟩,⟨⟨(R Z699 u74 74),Z4019,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1392,(R u106 Z2366 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z866,Z4102,Z866,Z866⟩,Z1558,(R Z2562 u58 58),Z3424⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3787,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1105,(R u100 Z1857 100),Z2798⟩,⟨⟨(R u76 Z522 76),Z3962,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1233,(R u106 Z2148 106),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z740 71),Z4039,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1472,Z2404,Z3257⟩,⟨⟨Z905,Z4141,Z905,Z905⟩,Z1586,Z2618,Z3503⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3873,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1127,(R u101 Z1895 101),Z2834⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z3981,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,(R u121 Z1280 121),(R Z2218 u108 108),(R u57 Z3015 57)⟩,⟨⟨(R Z783 u12 12),Z4059,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1507,Z2448,Z3310⟩,⟨⟨Z940,Z4161,Z940,Z940⟩,Z1620,(R u60 Z2656 60),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,Z950,(R (R Z1632 u28 28) u64 64),Z2674⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨(R Z621 u5 5),Z3986,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2229 60),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z791 76),Z4065,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1519,Z2463,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z996 u28 28),(R u37 (R u1 Z1672 1) 37),(R u101 Z2734 101)⟩,⟨⟨Z360,Z3905,Z360,Z360⟩,Z1182,(R u37 (R u7 Z1971 7) 37),Z2886⟩,⟨⟨Z665,(R Z4006 u22 22),Z665,Z665⟩,(R Z1365 u28 28),Z2339,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z823 1),Z4089,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1543,(R u121 Z2516 121),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1053,(R u106 Z1756 106),Z2784⟩,⟨⟨(R u65 Z431 65),Z3928,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1220,(R u100 Z2055 100),(R u57 Z2923 57)⟩,⟨⟨(R Z704 u74 74),Z4026,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1425,Z2371,(R Z3206 u122 122)⟩,⟨⟨(R Z887 u22 22),Z4120,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1564,Z2577,Z3449⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,Z1112,(R (R u100 Z1869 100) u108 108),Z2803⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,(R u57 Z1245 57),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z749 71),Z4045,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1494,Z2414,Z3262⟩,⟨⟨Z910,Z4147,Z910,Z910⟩,Z1592,Z2642,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,Z1638,Z2680⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),(R u101 Z1932 101),Z2855⟩,⟨⟨Z631,Z3992,Z631,Z631⟩,(R Z1336 u122 122),(R u37 Z2285 37),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u76 Z797 76),Z4071,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1530,Z2475,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1004,(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z366 71),Z3909,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1200,(R u101 (R u71 Z1997 71) 101),Z2893⟩,⟨⟨Z678,(R Z4011 u22 22),Z678,Z678⟩,Z1374,(R Z2351 u42 42),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z847 65),Z4093,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1547,(R u121 Z2529 121),Z3385⟩⟩,⟨⟨⟨Z153,Z3763,Z153,Z153⟩,Z1060,(R Z1788 u36 36),Z2791⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3932,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1224,Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z716 7),Z4030,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u76 Z1432 76),Z2375,Z3211⟩,⟨⟨Z895,Z4124,Z895,Z895⟩,Z1571,(R Z2591 u122 122),Z3458⟩⟩,⟨⟨⟨Z290,Z3830,Z290,Z290⟩,Z1119,(R u37 Z1880 37),Z2808⟩,⟨⟨(R u76 Z577 76),Z3973,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u121 Z1268 121),Z2179,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z762,Z4050,Z762,Z762⟩,Z1498,Z2430,Z3294⟩,⟨⟨Z915,Z4152,Z915,Z915⟩,Z1598,Z2646,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1652,(R u100 Z2689 100)⟩,⟨⟨Z334,Z3897,Z334,Z334⟩,(R u71 Z1165 71),(R u101 Z1937 101),Z2859⟩,⟨⟨Z644,Z3997,Z644,Z644⟩,(R (R Z1340 u74 74) u122 122),(R u101 Z2310 101),Z3105⟩,⟨⟨(R u76 Z801 76),Z4075,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1534,(R Z2483 u108 108),Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R (R Z1734 u36 36) u42 42),Z2758⟩,⟨⟨(R u71 Z370 71),Z3918,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1206 u22 22),(R Z2032 u36 36),Z2907⟩,⟨⟨Z688,(R Z4016 u22 22),Z688,Z688⟩,Z1389,(R u106 Z2361 106),Z3158⟩,⟨⟨(R u65 Z856 65),Z4099,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1555,Z2542,Z3397⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3778,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1073 u69 69),(R u100 Z1847 100),Z2795⟩,⟨⟨(R Z514 u12 12),Z3938,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1228,(R u121 (R u106 Z2100 106) 121),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z733 71),Z4035,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1447,Z2392,(R Z3235 u64 64)⟩,⟨⟨Z902,Z4130,Z902,Z902⟩,Z1583,Z2601,Z3491⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1124,(R u101 Z1890 101),Z2817⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z3978,(R (R u76 (R Z594 u74 74) 76) u108 108),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,(R u121 Z1276 121),Z2196,(R u57 Z3012 57)⟩,⟨⟨Z774,Z4055,Z774,Z774⟩,Z1503,Z2436,Z3304⟩,⟨⟨Z926,Z4157,Z926,Z926⟩,Z1606,Z2651,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,Z1656,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),(R Z3901 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),(R u101 Z1941 101),Z2872⟩,⟨⟨(R Z651 u69 69),(R Z4001 u22 22),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1361,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z808,Z4083,Z808,Z808⟩,Z1538,(R Z2487 u108 108),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u106 (R u100 Z1752 100) 106),(R Z2776 u22 22)⟩,⟨⟨(R u1 Z392 1),Z3924,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1213,Z2051,Z2911⟩,⟨⟨(R Z700 u74 74),Z4020,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1393,(R u106 Z2367 106),(R Z3183 u58 58)⟩,⟨⟨Z873,Z4116,Z873,Z873⟩,Z1559,(R Z2563 u58 58),Z3425⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3816,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1106,(R u100 Z1860 100),Z2799⟩,⟨⟨(R u76 Z523 76),Z3963,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1235,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z742 71),Z4040,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1487,Z2408,Z3258⟩,⟨⟨Z906,Z4142,Z906,Z906⟩,Z1588,Z2636,Z3505⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1128,(R u101 Z1896 101),Z2836⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z3982,(R (R u76 (R Z598 u74 74) 76) u108 108),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,Z1282,(R Z2219 u108 108),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z785 76),Z4060,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1510,(R Z2456 u64 64),(R Z3311 u124 124)⟩,⟨⟨Z944,Z4163,Z944,Z944⟩,(R Z1627 u28 28),(R u60 Z2658 60),Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464635 ok2464635)
