import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 774711505958748292) (lf 99135754527527676485877768) (lf 139104127639781)) (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 14698569875) (lf 1007707)) (node (node (lf 1677910035) (lf 14228676692) (lf 1677910035) (lf 1677910035)) (lf 11437260579666835849238) (lf 68725718556701) (lf 3375401)) (node (lf 12819112095) (lf 106115691405495) (lf 130307766132933) (lf 3408225))) (node (node (node (lf 11074084997) (lf 10200973336) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 1925339) (lf 7449960495)) (node (node (lf 5436219409) (lf 1597492) (lf 5436219409) (lf 5436219409)) (lf 26941189365801) (lf 5570617367) (lf 8255299647)) (node (node (lf 31338296188951) (lf 138551887888456) (lf 31338296188951) (lf 31338296188951)) (lf 35737953542185) (lf 139103053652125) (lf 3506485)) (node (lf 88521357631641) (lf 106115624206496) (lf 9076870068535266394310) (lf 3539303))) (node (node (node (lf 1368199) (lf 10469408796) (lf 1368199) (lf 1368199)) (lf 89464347826477860678565896) (lf 15906480269) (lf 129757943038128)) (node (node (lf 10403111059) (lf 13893025846) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 136904298930389) (lf 3482023)) (node (node (lf 972865490711134356) (lf 16644735060) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362559533) (lf 12986944728738600517712) (lf 3178821)) (node (lf 8264866511433774596240) (lf 55530505183301) (lf 16712016103) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430763) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 14967087323) (lf 3227925)) (node (lf 121506572230797) (lf 8389042221) (lf 7181492323) (lf 3342673)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 9150634525732254580904) (lf 11275395112)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 8560262142083443769540) (lf 15906676941)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 12544200349672429731908) (lf 16980598971)) (node (node (lf 3691175955) (lf 15436636262) (lf 3691175955) (lf 3691175955)) (lf 855784546461073558) (lf 123709890977949) (lf 3506473)) (node (lf 14966579351) (lf 106115691372703) (lf 1062975421309026468) (lf 3514795))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 6241787981) (lf 16040911023)) (node (node (lf 14026940553) (lf 14227767348) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 1540282755513368598) (lf 210014103650366)) (node (node (lf 84628054252200188107210760) (lf 15034081376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 6510338139) (lf 3424567)) (node (lf 123705863954585) (lf 106115624206496) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 13087506460) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957412) (lf 647239) (lf 811091)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 136903762026649) (lf 3178761)) (node (node (lf 32437539397651) (lf 16644833376) (lf 32437539397651) (lf 32437539397651)) (lf 3959857181) (lf 123709890961569) (lf 3375433)) (node (lf 6644097059) (lf 55531042086981) (lf 136904835915945) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 97318390292621) (lf 15101206729) (lf 16712130743)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 14698569883) (lf 3424537)) (node (lf 990879889489084564) (lf 4362592315) (lf 15369789603) (lf 3473749)) (node (lf 55528088969221) (lf 1630279) (lf 109412288176133265261609002) (lf 1105972)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 1695919) (lf 125355869110316) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 119311307530437) (lf 8389501021)) (node (node (lf 100615985504407) (lf 16913031292) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220062870) (lf 139103322218709) (lf 3211569)) (node (lf 35736342732825) (lf 864796144030826654) (lf 61029808365639) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 31338833174565) (lf 14027432133) (lf 15906709681)) (node (node (lf 7674638256168252833928) (lf 2031668) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 5973385241) (lf 3195139)) (node (node (lf 119307280507029) (lf 15436734566) (lf 119307280507029) (lf 119307280507029)) (lf 102816351084699) (lf 6510338079) (lf 3277119)) (node (lf 123705863938201) (lf 680003) (lf 57731273498665) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 116558702215196) (lf 40134926016521) (lf 40134926016521)) (lf 58827831861283) (lf 1695943) (lf 2056439)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 136903761928345) (lf 3326217)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389091357) (lf 1013431976714764448) (lf 3539273)) (node (lf 15235063971) (lf 112713432342661) (lf 15638241449) (lf 3383707))) (node (node (node (lf 95117487743109) (lf 123156577386536) (lf 95117487743109) (lf 95117487743109)) (lf 97318390243469) (lf 8265082710607389065360) (lf 16712122600)) (node (node (lf 117108257235077) (lf 116561118134336) (lf 117108257235077) (lf 117108257235077)) (lf 3557072917) (lf 68725987057755) (lf 3178785)) (node (lf 1302559) (lf 4362592287) (lf 1876069) (lf 3408215)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 1941613) (lf 12483354682)))) (node (node (node (node (lf 2483101701) (lf 16912539772) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 1925325) (lf 139104127393965)) (node (node (lf 3288473609) (lf 12214255668) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 990910679573217428) (lf 16980590812)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 139103322218653) (lf 3375413)) (node (lf 53330676293657) (lf 4362592305) (lf 13208337187768711561254) (lf 3408231))) (node (node (node (lf 319495) (lf 16644243480) (lf 319495) (lf 319495)) (lf 89464347826477860678582308) (lf 15906480325) (lf 130857723297968)) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 53332287332425) (lf 3293443)) (node (node (lf 119307817394325) (lf 16913129596) (lf 119307817394325) (lf 119307817394325)) (lf 1126004372998078618) (lf 122610177917086) (lf 3440961)) (node (lf 106113677861009) (lf 1728707) (lf 15638257893) (lf 3539315))) (node (node (node (lf 79791760605864921497911300) (lf 16644276252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167038635) (lf 53331750395977) (lf 2056419)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 1117012018828214424) (lf 3260687)) (node (lf 88521223397525) (lf 4362444829) (lf 1859683) (lf 3260747)) (node (lf 1351717) (lf 117111747289221) (lf 16712016073) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907596) (lf 745555) (lf 2056315)) (node (node (lf 954848892909928580) (lf 16644571200) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772698647) (lf 53332555767837) (lf 3309861)) (node (lf 4228112407) (lf 4228341807) (lf 13134568226422340206628) (lf 3539287)) (node (lf 95119098552453) (lf 40136939708425) (lf 68726792429613) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 1026913085091496068) (lf 99135754527527676485861384) (lf 130307900350637)) (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 981901281160872082) (lf 1007675)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 105181121531399715726917660) (lf 3408169)) (node (lf 10671579287) (lf 106115691405487) (lf 1062977070778040516) (lf 3440993))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 1053962173398220994) (lf 7449927727)) (node (node (lf 10805715085) (lf 13422362676) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 1540282755513466950) (lf 210014909087838)) (node (node (lf 31338296188949) (lf 14227767375) (lf 31338296188949) (lf 31338296188949)) (lf 35737953542169) (lf 9298167940976811344076) (lf 3522869)) (node (lf 106113677910173) (lf 12953567408) (lf 9076870068535266394278) (lf 3228009))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 123709622493337) (lf 3514795)) (node (node (lf 972861642219094152) (lf 138552693194836) (lf 972861642219094152) (lf 972861642219094152)) (lf 4362559517) (lf 12986944728738600517664) (lf 3211591)) (node (lf 8265006124671624741008) (lf 55531042054213) (lf 15638257865) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 102265856147496) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064422562) (lf 14027432137) (lf 1728691)) (node (node (lf 46732801122309) (lf 16644522042) (lf 46732801122309) (lf 46732801122309)) (lf 12282388643) (lf 14832853203) (lf 3277079)) (node (lf 121506840682645) (lf 8389042205) (lf 6913024035) (lf 3375445)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 1925227) (lf 11543085063)))) (node (node (node (node (lf 1204359) (lf 15301640199) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 8560262138234951729288) (lf 15906676909)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 12544200349672429731860) (lf 16846250171)) (node (node (lf 3691241495) (lf 2031683) (lf 3691241495) (lf 3691241495)) (lf 1107989974220161190) (lf 139103053766869) (lf 3522857)) (node (lf 14966841503) (lf 105015911309487) (lf 1062977070777794724) (lf 3539297))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 8486322024707362447494) (lf 7315529805) (lf 1076488969238724782)) (node (node (lf 11879587985) (lf 15033172020) (lf 11879587985) (lf 11879587985)) (lf 11215841098488869093392) (lf 1777753) (lf 1720442135247568958)) (node (node (lf 84628054252200188107194376) (lf 15301640271) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015911211163) (lf 6510338139) (lf 3473719)) (node (lf 123708011454623) (lf 12953452704) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 1044928033423917192) (lf 778319) (lf 811059)) (node (node (lf 29138736029715) (lf 16644489270) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 136904298930377) (lf 3211529)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 8389091381) (lf 123709890896033) (lf 3408201)) (node (lf 87650737709102135901454371) (lf 55531042021381) (lf 128108608430249) (lf 3506557))) (node (node (node (lf 6198790635083801870468) (lf 11274936360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130304007577771) (lf 123709085524113) (lf 16577781943)) (node (node (lf 117108525670547) (lf 109964048269376) (lf 117108525670547) (lf 117108525670547)) (lf 3557187621) (lf 9224371956933029675162) (lf 3473689)) (node (lf 990879889489084556) (lf 35738356211743) (lf 15772475619) (lf 3490133)) (node (lf 55528894341157) (lf 6912811079) (lf 16040960235) (lf 12214255623)))) (node (node (node (node (lf 1597603) (lf 2031623) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 1695949) (lf 139104127590605)) (node (node (lf 927837191354318982) (lf 126455380754476) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 121510599237829) (lf 1711436586065690716)) (node (node (lf 100615985488019) (lf 13422420040) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 123709890928797) (lf 3244337)) (node (lf 53328528777241) (lf 860289795624386718) (lf 61029808136231) (lf 3506533))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 14832771277) (lf 15906513073)) (node (node (lf 1204243) (lf 16912449588) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 6510288969) (lf 3227907)) (node (node (lf 88520954929289) (lf 2031695) (lf 88520954929289) (lf 88520954929289)) (lf 138001260044443) (lf 778331) (lf 3350935)) (node (lf 106113677893777) (lf 811075) (lf 57731273269289) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 123155772080156) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609451) (lf 1827023) (lf 2023651)) (node (node (lf 15944596496389) (lf 13087752250) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 1117015867454554312) (lf 3162383)) (node (node (lf 1286173) (lf 16644882534) (lf 1286173) (lf 1286173)) (lf 4362510381) (lf 1013431976714698912) (lf 3162443)) (node (lf 11476983971) (lf 117111478853765) (lf 136904835899593) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 696403) (lf 16712122584)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 11363446580124630417428) (lf 68725718605909) (lf 3359011)) (node (lf 2214846487) (lf 34638576148527) (lf 57731139264581) (lf 3424599)) (node (lf 95119098552483) (lf 1035941177349128326) (lf 68726792478821) (lf 12885426183)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 5435957257) (lf 12482723892) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 972894631594852500) (lf 139105000063196)) (node (node (lf 18143619768341) (lf 125357748158536) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 139103053717709) (lf 3391797)) (node (lf 53330676293649) (lf 4362592289) (lf 13208364209916567142438) (lf 3424615))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 89464347790445215167578120) (lf 13758931085) (lf 1071986469257216176)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 53332287332377) (lf 3326211)) (node (node (lf 119307817394313) (lf 123159530176596) (lf 119307817394313) (lf 119307817394313)) (lf 1126004372998013082) (lf 1843297) (lf 3506497)) (node (lf 123705863905425) (lf 1859779) (lf 136904835916005) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 102816082649251) (lf 53331750395921) (lf 2056403)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 3691405347) (lf 1117015867454455960) (lf 3293455)) (node (lf 88521223397517) (lf 8389140525) (lf 6913040483) (lf 3342667)) (node (lf 29139809902627) (lf 125907840311429) (lf 16712016041) (lf 3539327))) (node (node (node (lf 918828891648401540) (lf 11543150636) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062944631225090188) (lf 679955) (lf 1024123)) (node (node (lf 954848893111279748) (lf 138551351017536) (lf 954848893111279748) (lf 954848893111279748)) (lf 11437260579666835947558) (lf 68725987057741) (lf 3211559)) (node (lf 6375596055) (lf 4228309039) (lf 13134550210374361710628) (lf 3277149)) (node (lf 125905692598437) (lf 44535120437257) (lf 15906726117) (lf 13422362631))))) (node (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 1026915284114751620) (lf 114912455614601) (lf 139104127639725)) (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 1744981) (lf 16980599019)) (node (node (lf 2080579607) (lf 15301640259) (lf 2080579607) (lf 2080579607)) (lf 135802505322663) (lf 123709890978005) (lf 3424553)) (node (lf 12819095707) (lf 106115691405471) (lf 1062977070778040484) (lf 3473761))) (node (node (node (lf 10000375941) (lf 102264782405656) (lf 10000375941) (lf 10000375941)) (lf 127005875364007) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 10805715081) (lf 647220) (lf 10805715081) (lf 10805715081)) (lf 35737416605737) (lf 1540282755513466902) (lf 210014909087806)) (node (node (lf 84628054252200188107210772) (lf 14228774996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339638497305) (lf 9298154428528259072156) (lf 3359031)) (node (lf 123705863954589) (lf 12953567392) (lf 8781695141208057757862) (lf 3359083))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 1695823) (lf 1007699)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 136903762026697) (lf 3547567)) (node (node (lf 972865490711134344) (lf 125359358771296) (lf 972865490711134344) (lf 972865490711134344)) (lf 8389140539) (lf 12986944728738332016672) (lf 3227975)) (node (lf 1335331) (lf 46734143692805) (lf 15638257833) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 83418980840616371454885892) (lf 138550948364346) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388627) (lf 16846135515) (lf 3375385)) (node (lf 121506572181645) (lf 8388976669) (lf 15504023779) (lf 3391829)) (node (lf 29139809902597) (lf 8412670170696942895236) (lf 7449976939) (lf 11543830572)))) (node (node (node (node (lf 1335431) (lf 15301927012) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 8560262142083443769480) (lf 16980484301)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 12544182333624451366932) (lf 16846119099)) (node (node (lf 84022336846697872777953286) (lf 2031811) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107989974220161174) (lf 121510733455517) (lf 3195179)) (node (lf 1318945) (lf 105015911309471) (lf 1892455) (lf 3375461))) (node (node (node (lf 13221666949) (lf 10201194520) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 6241755205) (lf 16040960209)) (node (node (lf 14027071633) (lf 15301640244) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 6510288981) (lf 3162371)) (node (node (lf 88520954929301) (lf 15302516836) (lf 88520954929301) (lf 88520954929301)) (lf 138001528610987) (lf 794719) (lf 3506487)) (node (lf 88521223381137) (lf 565315) (lf 1908841) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 10469629980) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957384) (lf 909391) (lf 679987)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 7084346957107568115856) (lf 123709622395033) (lf 3227913)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 3959791645) (lf 123709622460577) (lf 3457353)) (node (lf 11208532131) (lf 97926681079912863791333380) (lf 16712016101) (lf 3539325))) (node (node (node (lf 7379382255801213173892) (lf 13892911144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 95119232770189) (lf 14027399313) (lf 136905775456473)) (node (node (lf 86321931657349) (lf 12885549120) (lf 86321931657349) (lf 86321931657349)) (lf 3825639445) (lf 1810525) (lf 3490073)) (node (lf 990878240020267148) (lf 4362592311) (lf 15504007331) (lf 3539285)) (node (lf 55528894275589) (lf 98531217785703672605851654) (lf 15906726059) (lf 12214919222)))) (node (node (node (node (lf 873787397950718084) (lf 2031751) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 1679555) (lf 139104127590573)) (node (node (lf 1187857) (lf 16644407340) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 121510330671253) (lf 139105000063196)) (node (node (lf 711652314142883974) (lf 13893173320) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953558581) (lf 139103322218701) (lf 3309873)) (node (lf 53330676293661) (lf 1581121) (lf 13208364209916567371846) (lf 3539301))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 15906513101) (lf 15638077617)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 6510288921) (lf 3252619)) (node (node (lf 119307817394327) (lf 2031823) (lf 119307817394327) (lf 119307817394327)) (lf 855786745484361882) (lf 778271) (lf 3375425)) (node (lf 123705863938193) (lf 1614019) (lf 57731139051561) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 125354795368476) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082665643) (lf 1958095) (lf 2023635)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 1008925627771322520) (lf 3211535)) (node (node (lf 2214830101) (lf 138553901154406) (lf 2214830101) (lf 2214830101)) (lf 4362510365) (lf 1013431976446263456) (lf 3195211)) (node (lf 12013854883) (lf 125907571875973) (lf 136904835899561) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 126455112319016) (lf 112711552868493) (lf 112711552868493)) (lf 792728653582860428) (lf 6107603027) (lf 136905708339416)) (node (node (lf 954848893111279762) (lf 125357211287616) (lf 954848893111279762) (lf 954848893111279762)) (lf 1499191) (lf 53332555767885) (lf 3522851)) (node (lf 4228128799) (lf 34638576148511) (lf 55531981545509) (lf 3473751)) (node (lf 125905424130211) (lf 1646665) (lf 59930565189677) (lf 12886007872)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 1925327) (lf 1957999)) (node (node (lf 3288604689) (lf 12885426228) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 990909030104334484) (lf 16980476124)) (node (node (lf 13745439023113) (lf 126457259802696) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 121510330736797) (lf 3424565)) (node (lf 87045020344130017658339344) (lf 4362477601) (lf 135805726941383) (lf 3457383))) (node (node (node (lf 1122439) (lf 92369446043676) (lf 1122439) (lf 1122439)) (lf 89464347826474012186542088) (lf 15906611405) (lf 130857723101360)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 48933972287513) (lf 3350935)) (node (node (lf 720660063086346376) (lf 125358553464916) (lf 720660063086346376) (lf 720660063086346376)) (lf 1126002723126591642) (lf 53332690051153) (lf 3522881)) (node (lf 123708011454617) (lf 1613893) (lf 128108608659657) (lf 3449251))) (node (node (node (lf 92919001325701) (lf 94569274638376) (lf 92919001325701) (lf 92919001325701)) (lf 129205167055019) (lf 53331750363153) (lf 2056371)) (node (node (lf 46732801155093) (lf 123157785346106) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 1794139) (lf 3326223)) (node (lf 121506840682651) (lf 8389140509) (lf 7181475939) (lf 3178833)) (node (lf 55528088969251) (lf 125908377182341) (lf 15638012073) (lf 10201653272))) (node (node (node (lf 385055) (lf 100067101294636) (lf 385055) (lf 385055)) (lf 1062946280693858444) (lf 14698586323) (lf 8389615675)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 68725987057693) (lf 3260711)) (node (lf 10805829787) (lf 4228309023) (lf 13134568224772871192612) (lf 3318163)) (node (lf 125905424130181) (lf 99135754527527676485877828) (lf 16980484331) (lf 13422878792))))) (node (node (node (node (node (lf 1335429) (lf 15033171975) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 119311039013001) (lf 16980484325)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 46734814781461) (lf 16980599003)) (node (node (lf 3691192343) (lf 15302418532) (lf 3691192343) (lf 3691192343)) (lf 135802505322647) (lf 139103322218715) (lf 3457321)) (node (lf 12819095703) (lf 106115691372719) (lf 1044961022799544484) (lf 3490145))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 5436448837) (lf 16040943847)) (node (node (lf 11879456905) (lf 1695796) (lf 11879456905) (lf 11879456905)) (lf 26941055115281) (lf 1540279456575832086) (lf 210014908956734)) (node (node (lf 84628054252196339615170568) (lf 15033172047) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953443865) (lf 1826911) (lf 3408183)) (node (lf 106113677910169) (lf 106115624206496) (lf 9076843046387410583718) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 663631) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 125356540198966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460905) (lf 119311307448473) (lf 3383707)) (node (node (lf 972865490711117960) (lf 126458870415456) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959857197) (lf 12986944727638820388896) (lf 3342663)) (node (lf 2617548835) (lf 55530236715013) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 97318390292645) (lf 14027432081) (lf 16712130791)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 14832853147) (lf 3408153)) (node (lf 720662262378037388) (lf 1564735) (lf 15772459235) (lf 3424597)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 7449960491) (lf 425991)))) (node (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 8560262142083443753096) (lf 16980484269)) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 12544200349672429617172) (lf 2072701)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 139103053766813) (lf 3178801)) (node (lf 53330676293663) (lf 864796144299262110) (lf 61029942616103) (lf 3391845))) (node (node (node (lf 13221798021) (lf 13892780056) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 7315497029) (lf 16040960177)) (node (node (lf 14027202705) (lf 15435874356) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 5973385289) (lf 3187075)) (node (node (lf 84122774184073) (lf 15435874383) (lf 84122774184073) (lf 84122774184073)) (lf 138001528610971) (lf 6510338079) (lf 3522871)) (node (lf 106113677893785) (lf 581699) (lf 57731273498697) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 13892812828) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915941000) (lf 1712335) (lf 1666398938913718322)) (node (node (lf 29139004465171) (lf 105565599039546) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 136904298930329) (lf 3293449)) (node (node (lf 120409073885339) (lf 16644866148) (lf 120409073885339) (lf 120409073885339)) (lf 8389091373) (lf 1013431976714764496) (lf 3490121)) (node (lf 11476967587) (lf 125907840344261) (lf 15638241481) (lf 3359103))) (node (node (node (lf 7379454313395251101828) (lf 116559507521576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739125925) (lf 15101206673) (lf 136905708339416)) (node (node (lf 117108525703317) (lf 13893107776) (lf 117108525703317) (lf 117108525703317)) (lf 31339638464533) (lf 53332555817045) (lf 3522841)) (node (lf 990879889489035404) (lf 4362592303) (lf 15772442787) (lf 3359063)) (node (lf 88253503491431971867082756) (lf 927851487757353094) (lf 9224444023324234498218) (lf 12482723847)))) (node (node (node (node (lf 1089541) (lf 16912449543) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 1794253) (lf 130307497500845)) (node (node (lf 2214731785) (lf 138550008840236) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 990910679573217476) (lf 16980590828)) (node (node (lf 819742003734659206) (lf 116561655005256) (lf 819742003734659206) (lf 819742003734659206)) (lf 31339772813353) (lf 123709890863261) (lf 3326257)) (node (lf 53328528744465) (lf 4362592313) (lf 13208364209916567371814) (lf 3359079))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (lf 89462576903014139050622984) (lf 14832738501) (lf 130857723298000)) (node (node (lf 82814444134824463330082835) (lf 105565330604086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953460911) (lf 5973286937) (lf 3285391)) (node (node (lf 119307280507017) (lf 16912449615) (lf 119307280507017) (lf 119307280507017)) (lf 1126004372998078634) (lf 123160269275294) (lf 3408193)) (node (lf 123708011454621) (lf 1630403) (lf 1621353597059760200) (lf 3506547))) (node (node (node (lf 79791760533807327459983364) (lf 126454307012636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 1712209) (lf 2023603)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 1117015867454554264) (lf 3244303)) (node (node (lf 6241361941) (lf 16913465468) (lf 6241361941) (lf 6241361941)) (lf 8389140533) (lf 1013430876934635680) (lf 3244363)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 128108474212521) (lf 3473791))) (node (node (node (lf 95118293049477) (lf 16644374568) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693907620) (lf 5704933395) (lf 16712007896)) (node (node (lf 954846693886673028) (lf 126456722931776) (lf 954846693886673028) (lf 954846693886673028)) (lf 34638441930775) (lf 68725987057749) (lf 3178789)) (node (lf 6375612447) (lf 4228341815) (lf 13134568226422340206660) (lf 3490135)) (node (lf 125905692565667) (lf 44535120453701) (lf 68726792429645) (lf 1105987)))) (node (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 1794243) (lf 7449960551)) (node (node (lf 5436088337) (lf 548916) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 990910679573102740) (lf 8255299679)) (node (node (lf 31337759301653) (lf 16644636744) (lf 31337759301653) (lf 31337759301653)) (lf 31339772715033) (lf 139103053717661) (lf 3473717)) (node (lf 87046201075363972919820304) (lf 11806208975238511067168) (lf 131407143297191) (lf 3506535))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (lf 89464347826477860678582280) (lf 14832738445) (lf 130857454665904)) (node (node (lf 14161191059) (lf 12214460470) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 53332287234073) (lf 3449251)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362559541) (lf 53332690051105) (lf 3547567)) (node (lf 123708011454609) (lf 46734412161093) (lf 128108608659625) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 11274715176) (lf 110511187370117) (lf 110511187370117)) (lf 1053937981860438178) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 46731190509573) (lf 125356808634426) (lf 46731190509573) (lf 46731190509573)) (lf 3959840803) (lf 6376104027) (lf 3391763)) (node (lf 86322065875085) (lf 3557138461) (lf 6778806307) (lf 3244369)) (node (lf 55528894275619) (lf 8412670172896167502018) (lf 136904835670185) (lf 10470088732))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 14295916691) (lf 1007723)) (node (node (lf 30238247673875) (lf 13423370312) (lf 30238247673875) (lf 30238247673875)) (lf 11437233557518980268054) (lf 68725718556749) (lf 3309863)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 13134568226422339960868) (lf 3375457)) (node (lf 125905692565637) (lf 99135754527523827993837576) (lf 15906726061) (lf 1695751))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c22785548db3011409f433b8db201fa19ac33b0cba0cd2575c5f10d252ba60f3889095cf0b445314a0b89ce13940b380771415139627284e706712b9629688dc95b701cc0b34acf959e2b6a1f3c3b507cd14960a985248e0f0bcc383823895c7297c38382f2890f1924243857a95c3187431f4a17861a0c2c0888a1695bf0fa45694add9556031a56dc63f0c8210f42f5842295b300ac07c4ad78c3a1a9256ac389070e024a569c3bd08112b460f581e110e52b3e1da83b708112b3616289da95971154227863e959311cc2534ac78b9e160a562c7f101252b0e0fe8584958307cc12b8274957f095c0eb4abd829a05a255dc2c900ce093255cc303049914a623c852909452ade33d86a6956b01cc0d6816e8d5b1efc3568000956701a41264ab181fa129a07fc0ff024d1b363dd86cc955f0ff42518aad8ede1d223b9c5430d7f1afc3b94aab82d2059c271843f0a452aa63068694954f0ae41d14aa58f2e1c02551c5db0ced1d6e3ad8410930b12ec06e84f702561c6e4c2871a9543156c2d88a5f14fa15e254fc2d105fd2a7628f84989537117420049e3861e0c3414c89e2953311cc25783c3091a1e442bb4a978ac2158c4b34a9589ee122a549c5d913992a46322848a951f040c07f86b4951b079c545c2d105e529ee103830e8ecb0f0c53d471b8e361d944eec2f30c9a122a383c9dd0e0d2a263288970950f08644d74a85820e0bf2541c3eb0b311bbe15f82af01251ba63de86e88d8b1b1437746d58daa01fa540c5c70cdd1b06360870692df1864534470984420c2a376c5b90b091b0e10386ed047e1b0c384470584820e7c4b787048eaf1d5c2084a7f930a1d9253ec78f0e0529ee2ad857694f31944338453f8a7e049253bc4bb0332049253ac57b0c921232539c4b914e5275e1e189d694e70f0c2474a71877a123a537c4bd00a604aa536c4cf0ce529ae06e848c8eb30b1c32041338266091a35bc4110d6e1d62534c07904f9299e3c486ec92d319642b389690d2929964b786e88377096413d41a9835206ea531c21105f5298601b803905fd297e2d882110471288610885b30479287e50f8697086e28823d4c5cd0ce11dbe3e8876e8e630b841c083388db31b643d48730849717540fe824a94bb02ac0494a5b83fa0f742c34a598c4e15ac2d04a578222024a52ac1bd0aad0ad615a809294a717ec2b3858294a303c424d475385960adc04946af8d5e1d4c2084a4f8a5a1aa2526c3f30b960fba50fc69d0d3217f43068a1e8133026404b839e949711cc2524a4987fe026c1fe4a478ab6165a522c6470d4d290e328867494830a6c148824c8ecf1ef43b34a3f86ee0bf251eca37012628ee0a5838d067128de12a8a36938f05344e34a398eaa104251bc38b066d28d626286749467181c47a4a3184ae0cf2517c2e102960e344f949eb870627aa516c52d0d4d28ae0be8a0986720cf40c08a088f9f0ab404946c78a5a1b1c3e786a6945308741c58308944f177c4e84a258bb219ba511c65f093128863428a1f8d0e108a50ec24d039a093a50dc381061928662ef8a10942f08740494a1593061232509c357107528463348674941f0ad41264a0d86a60d5c44b4a0b85d20b9c00a4a09852a024a503c1f5049528162b28582940718542c24a018c0e16124ffc5f109da1a524fec2bd049d27ee21c84370d2927e6267867693ef25dc2cc49f58cce0fca4f9c30d0ca20ce24f8c3ab03020e8a4f7c1bd099e05124f6c015076a0edc20549eb870a024a3c8c7910f5e1da24f0c21d13c20e1c4f4c6570621279e10c82e30611279614789e38302024a4f0c3870611277e159821d04992776360871e93b70acc049478f8f8e1e3a4ecc60f0d2d1afe35f878293af11cc246499f933e1d924eac2bd058e22024e9c6150d2d1c363e0870c93a3134433b4901920200524e7c469081927362658676939713442668948939320144928092938f11fc06348d391a61fc400a49c5858e09324e1c2c70c7d1bf63d486fc938319a433949bf8cce16ec33749bd8d4626ee4cd877e9373194433949b785fe26d64ba870093670494392c7250fa21b924d8c07f08221b543e08754935f0c2c1878187022926b632f84910b0d26ae28984989353173433749a78d12269628f86989347199c2dd86708f0f1e243c349a1899219d24cfc7c70f011e6e3de879a8e5f1b14397499d89f206542a1499b8fa21f3a4ccc79b0f7a1f524cbc6890cc92656296854293271f54394c7bd0e512646252898f8faa26363de8772931711f433249898be21a5a391c6c50e45261e38d89858f8e1b9a4c1c76b0e4106ee0dd80928f631ec432746c980fe016436987bf0d911b76039827c8d7b01fc35e86dc930313f42a1497f8b9a182c2c2476b8d861daa4bec4730915073e13e8279039e098a3e2c7c70f8925ee264867292f3120433249778f1a1e5e3e8879692eb1f44392497381720c3a4b8c5db0ce125be3de87388d6b000403f86b10f821b52359c0010d6a1aca4b6c7af0f211cf6362873c92d71f1c3b249698a0e145421149678002104435987bb0ead259628886948e3b1afc38e496388de0b2431f49618f8e1c6a0dac32b04f106960da81a50125257e2e282210499257646a88df11b60f0c244452f820e12d4253436b821614bc1b584a50c9a0bf24adc3151161256618a831d1041) (q (ReplayFast.packedGroup 6 0xe941c486ee96f7081c07e831296f321f45bbc6690ce12cb64778b2c96eb29e434c4b1380122c4a574c1e115d12dce232864096e300dc01a812696df0fa430e85a096db1d3438f4b6b86de0dc435c4b698af61e4c3a783eb07fd1d762ad85b10af11abe22f86af0eb92d9e26588a296cb0f0c5b1c3ff0af61e3c3a54b358c1e2cd25b0c6990bfa183434387b696bf184c3008b2e96bb1a0c1b48a2c96b717c45ac4b2f914e2cba5acc1e30af102e6185830f030e02e408a47b79182004c00480110f6d2d5e3b786e496ab12ec06b84f909152d4e14c822896a303440718966969f1a8c5a6c98f09452d2e1e1857a86eb13bc27a875a86e7041c16c831f0e321c844ba876f14ce2a1417f84a7024e0dd41b9821100a601343a2c6b90e8a0fb25a4c2110b622d1229fc10708e612ec38c87210ede299c3b5853e968f08445a2c55b0b3114fe1bf853f09152d0e2da83c314e92d062e68638804f009c0b74b3f8a4e0dfa469c00911a52cf649a869d0bfa18345858b3b8d0e1a62585c0091615228645082f2963324d45918b188a5714ac29889b0967301340cb812a966f0d1c4464b11924a2c8c5884b359116183458fc009163d2cce00887a29663229c34e86990bfa18343438b2f8026004400487b296570b645954b2d8026004400487b496571a0c54287290faa28b2594c0270f711eae03f87ab0c492c9e37a86ea962b23645918b14960f16d45834b258c1e1a72591c6990d3a1a14343861900112a063338a80964317043384b1f8022004c3be4b1d8d0628b258dc99b0d492c6634c869d0d0a1a1c30c8b0a962f004c00887ba962b1a6434e86850d0e1864469c0130022234a589c01300221e92588c6990d3a1a1434386190f83004c3e04b0f904a2c361a6881a951f08345474b0b802600443dc4a8f84122a3a567c1e31541242648488e4957712b441949b9937220fc1a08844947f041c0924a398b76159421cc5870b0a10e41f049b986860d6443f49118cce1704337490d8d3a1a6453c8631075524264dc8698920f060c0608116920701cc13a48ff8cb61262157c38112020e8415786ef022223fa480c2b9074123fe1708309061a1944335833704ae08a2474c2570eaa004a45dc2e909ca14740a680110d160ce2235c2bf08d602c2450c9610e4d13ae34684ea910b0ba4173841e80cb019423680b090cf0b5416b86b2909310f421c849c9053052c1c6833490130abc15f880593d6024c0a5833490070b9c19e47fd8cc612723fcc2d105f91f8616882fa8b4b169432985a88f8300443e047df86ce1bde2968ab683e31ab435986f70eae17dc0f847d184f209d42ff860b0026002410147c791de096400488ef04ae096400887b4811f02240474015901200523dec8190f791eee3ee87ba8f7320543dc47b78fda1eda3dac7f50f691ece3f487b28f83201448047af90221eba3d2c7df0f491e8e40687a28f3b1f843ce477d8fca1df2399c7fd0e651efe2288a3e8847200c21143b780860eda29cc4510a710fce22883f287df11441f743f188a20fc21f6c449075e0fb2211c7f90845004e00984228013002421140118022108a00ac90300291ef648880148f7720a400a47b9921a00523dbc8bb00291ed647480148f67228400a47af921200523d2c84900291e8e48380148f3b219c00a477d910a0052399c8ff0029107e20f8014876f0edc00a43b98772005220ac41500290ed61da801487770eec00a46bb8e661aea38bc7330e2d1b4639986d080ff1df403f40018efa0002367c77d0d9d1e263dd87a28dc31eec37047458f761d1239fc7c114711ac63e086b08da71efc36941cb8e7e072a385c73f0e151b7e3de86de8db71f1c36d40b78f8e02da3bbc7890eed1d3e3c4874e8e9b1ebc3ce46f58f5e1d322f4c7d10bd11b5e3e886d68c9f1edc32746f38f72193a36fc7b50c9d1b6e3d9864e8bd31e942f441cb8dea072a36bc6f3039502de36f80b680ff1b6c03f46d38da601fa35cc6d700fd000635c80008d771aec00043f789660fda505c41f14152a5e5658ace951f00dc5474a3d85c228f2208c44d082128ae1d98a96943f0ed450f408f811e28aa364c0350d910dfe258837e92d30eec4b449f385c227ca526c5dd157506ee30281ba947f0edc5264a3785c228da514c2e1145127d616c8a3e842b00e410a410d806e043210bc039042d117e223845e879b0eb41e64625889a189202cc03500b1015e01a805680ab00d402a43ed80760fb2230c44708c114e61db89f487c30ed41f0406f807a01ba035c03d00d501b601e806c88e3113c2384115807e045208bc03f022d08ae020822a8453010411442278082089a116c0410459120e1dc848287bf0ed41ef43e3876a0f8a1f2c3b507c9114e22985388a6f114c29b43f3876e0fca1f7c3b707dd18ae22a862a87e30edc1f8437f88e6041c252433b86760dfa358c6b100012c2602d8246960f0f0c1ff4b05842208f24f2c0ab13c91ec63e887b096070b0c15880928f4f095c19b47558d160cda208c4110c4a1d543e087a696030cac13a4aff887a10fc13c4ac591b22b1257ec2e10d16096419b4afb886610f431e4af9877a2bde305858a83ab07543324af586c60d2c4224af38a6a14cc4d84af1890e1222378c6f100fd0fde2a083f70945067603f819d0de31b4c3df86f095df0214041839295db) (ReplayFast.packedGroup 6 0x234446d84c912f62a8c3348863116a0c6c5fc88dc91a30fd424288d111be173430386710ca6306632885830b0a27ec605c02f07c1234646883c3023a237425c897110c60fac239895d15e72b94251495d8b5e156c61348d1878616bc2b8811d11ba12e424283f50fde234446b865115ca0fac2398aaf094611643b88af30f1e25744ff876497fb199c2e48670962b2c5443f452f92d6122a07dc11d11ba03ec41284b517fa16b42ed85cd0bb2170443188df11aa238402983eb17ee236c26a8473078627041ff88b50e921dbc2974bf791b2302c2fe860d17ee2cec46940fb97fa30845fe8c2501f6132446d84d111aa0f0c60c886308e612ac5fe85ad07d6156c61184a3184f1dc43ba878f0dea1d342bd83ff04661662611c11d15c930662ed8bfc81f72ff408e89c10ce622d43338ae511c203ec60c4bc19782165207dcbfd01f630862e688de97831e7c3cd87770faa128c3228b8081f708445fe85ad023a23742ad85d911aa0fac25985990f321e7c3c78777094611cc46d80fb0be2302a07dc57903ce226a07ac0f5000a03ea4edcc1f17822b540d189db0745307e0d982c507553026342869697fb30745bb88b511360b4408e88dd17fa27444128319096a041c33b84c511b62b9406e847317de30241b3818d07492ff646a8b77116a226c08e8a790cee2b941f58bfc981b13e46084bfd89561a6434b84ed181a307c46d80e108e62114251850f0ee22ff44b58c12983f132428f882501aa2112606c4ed09560b4460888db0992142c606882517fa21fc18c810711be07ac1798c1f09513046239848b09462ffe4b587709213037429f8a8c823b047433b86710996308208ecbff11be242446d8c2309962354608811d184b17044704c238ce62a4c610c66711c22ffc46f890911b6235408e8c118be2304260fc7770e412426260868f0a22242260ec8e11837199c3384a998ed61cb208ec5af0ab611cc257811d078613b42bb854f8f22122208ec4af07d611cc2ad83c3153215dc3c687930ede1d3c25384a307fa0ffc2938457023a153c2678824942b037450a4af38ed225b437a87630f2e1dbc2ad83eb0aee128c2ca8a490bca188c5794c198bb6218a60bca7f024930563d88718982711cc24288d5095e2572608c8d90d2e1a7434386850a2a234a607c4c10ce530366058b150c0a2fda605c6970d3a1a145fb4c09894a2d5c0924c07899619ba5fbc8d90a162fda602c19302492f8e1f58be29807181c34b8a1f0cb2160a600c7770f3d2ffe46c8bff0d0e1a145fe88d30a2a1a725ffc6990d2e141c5fe47858dea1e125fec8d90c02184c4694bfb8aca169a5fccae509660fac1b68be297ef146c4694a018ba228025eec34517b92ede5db88ce97eb2cbc1908b8897e7118c221457f878616d453987910afd0b2614982c88f4f2fc43de82e70f4d2fc6174814d06712fbe5428bc906fd0b260e9825e856b0b2415a43f18cde17042ec83f096ff0b441b682fc94370b8450d4a15864a079c5bf864b0c9228541794b7f83ce2dfa5f6c1930976265427c80d717d928fe27c80d7147e2f0a5f6c78112d62f0a51fc4bb0eda1b140c98a3e881f11a42074beb8422298c2cd8be98e9a1caa52bc02d07c5089656a830b061a089452b4be788f211ec4b34101820a040435a4be585b60b743584be38b662f8c325864914c62f242514be384220c6c2cc87a10f3e1cbc3bb8a630c9a128a5f0c4bb0ee60dfa5efc5510aae149c22b84a3155a10025eec35711352f6e2d983eb07fe10041de84570b0618dc2ac861d0b292f6616083a696df1dbc4cd84a316de1a8a5ebc31f16552f5616083aa96b317e45ac4bd38cce169c2d08bd18536089a5e7c48d14fe049a5e6c4690996155a5e5c32701ae06445374bc98eee1cb24dec9bd0a81046e25884f70d261f0c3e487cb0ede1d9c3c3811a88d712ec27b846b0d252f1e37a8768978b0c7c19388b6978712c44be411b89ee11cc2968a95094a046c2a14b2b86ee2caa5e0cad507492efe25d8a9488d71f243b3848e82f701cc235417382e605ec2a14bbd850210425ddc6490b312ee63ab855f0d6529d63c7896b079607a453a4bb7868a0d2c44e4bb588ea12225cdc55f173529c62f8869114e216225b8cb71172a26c25d9c68717112e161d58b8507492a3e17d8a8f05f92dee5bd8128976315a42c44baf80ee00c25d6c07908852dee5bd823e975724e4009800900221ef23e0c9250f812c5e3438685105e002458b4ba98c0e1a52599c60716652e9e3068b2c966724b4306801300122cca5d2c60711592e8e303889097431a143438b2e973f18643028b2e973b0df41bd86d4973707742bc4b17905e1a143438b1689bf137c245842d0a052e662148427091d2e5e22f87870a891dee1dc83bb0cc91ade223844b0a8910b6245842d0919140e35b877b0a052e561d883ad09192e4e30a869a89bf11d426f848a8de31b4c36a87410d6211dc245848d085a0f320bbc17502ee1a9a0cfc6f1033d2e46226844b0d452e3e34e86990d0a1a1c3068b8990da2e225c6c7d70e9a165236fc6df0fa92e2e29d84d49713002400980110f392e1e34187b0970b0e243a94b83867e23ea5c0c52d0d452b1e23a84ef09150f3e1e78ac68b7b0f3c2de858280eb01d40e747c180121f025bfc57b0f2a1e4c391876b05e619345354b7d8756))) (q (ReplayFast.packedGroup 6 0x14b4239811f024604846518a94823f12d427b85430efe1e043b7896b1496047c5e14ca397fe292a650c7c50d25327e46183191151327645583191189326e01e8041049932662ef8b76992f0e041d14c958ec61dbc296837e990b177c33b84cb118a14b446087ed0956324434c83a3075603ec2768367031a3212649c5df0cee12ac645452f8a5e150a648c3a313d60e0c0338c8f849a323650e822c99171a641d584ed031a150a17bc52d0ede266c52582f7145932263bf87c30a821a4c22b85f10c810bb61768a94990f25644114c858d0626ea63dc2e515aa31ea641cc8318fa22da641c32318f131ee63d80929903190431f829b18ff17ac3154abb957612c425a893a95772aec4184c7d913a0c644134c7b82260c3263cc9591131287e3038a1f0d2e19642c44c6583320c9c63241838306045263bc0d9009204aa63ac223061d01be037814498e7050400f814498e331c44328323103931c61908325104d31be6368865062a2182636c321062e22da635c02307cd31a62808bc2876f0b8c1db4c47897a16d46234bc181c203544184b1386c60d5447d49e9908e0d5c42d484f909e2c4a4cfc99f0a8119d633385c90ce90c264f48308969f0fac259852d1782190c3248b4e94bb05f452e4c67926a18342fe8b0a98cb014c25f812a98c71a243468baa83af0a5414c81d6987f30fc17f4a9195221a4a5dcc48d0c9215da188c55d17710b1616282b315aa024c0888310844b19ac1124c618222051262fc14702fe050a62ec5b9140923962908aa88fe306cc3f848e381f6238a431c2bd14d11fc60d180928d6b026c04b854482e72eec25140fb8fe222d40b980fb0632226a08ec29f049903ee07d88e50d6a218c5ee88cf11360d8457a887f05720e8c60e83670239316e010806c983b06dc1d548d58c3e26c235ac8d511c2170446a8c1c841b083410486b4987f08cc0934a998582182c2c185850c8207fc21883e091ab05cc3f888b5063e03ec472821111aa316c25584cb098a237446d889b020e0b4461f8a9905fd316e46a8c598bb219da46ac7f1116a08440b9831f11aa315e2d98c55820e12dc1f5864b094e193432482ff17d21662325c7790eea1cbc3a682ff0c961662627c73d0ef130f60cc8bcd897613dc2a14ae597ca1b5254bc4cb08d21024206802300d602940538bcd0aaa138454b411d81f6239433d87f1116a05cc08388dd15ca28b43ed87d90e5e1ddc08e4c39833228b409486c50fb526ee35389bb0a85308e2f981dd12cd308608383eb1591240609388df819a036c358417382e623542ec882502e6274446a4173904a237c431817315451fbe10387ab83b209222f2c5d50ce905ce1fa87f101f6239425584cf0992237446d84f708e605cc61084890baa0ef45ee88cf11360d8457a887f035e0ae40fd8901187a161c14c85650ad208b20b9c4c911b611cc07d88e5099e237427b8c3909561fc445a867b0fde235c3b187670ede266c3e487831496128c55b86a30d26308c0b983eb06f6179422e87aa9873133c5724c2391ba03ec47284ab09922b9446d84f70a81308607d88e5099e132446e8c4f11b5304e32a849a97bf1e644b5848891bf237c4124af386ce06341d048df91be308a556c5cd0ced237e07d88e51872237c46d8aad01de304a556c3f50b660fac57988df11b62f7c57288dd0966304c0d78aad077a126c32a897a955b051c0a0804501fa0ffc55684a897bf06f433b897b0caa2f7c2898c1381f6239457a889a97bf155c24c849701e210c42e683e291bf2bcc1f585b30fe222d410880fb11ca11cc25788df11ba06f460984ed0a022f7c2a88845008a051c4f780e70312045a609c67707d60fd46098c2098a70324022814691bf12bc23983eb0b661fc445a821107ea03ec472853b11bd2bce25584cf11ba132446d847301f623942d983f50fe222d410883eb11bf13dc60988df18a612241de8c550eea2bca62ac3eb0b661fc445a821101f623943a685990ab2190c2e6858315ca17c425186930f8a1dc2629c47307d61d8c3b78af2982715c42ad8c130b3231463a687688fe31fc444d4c4f89ee304a626c66912f528962628a24981706cc0d18ad51815312e3348c498baa19c23f8c0fb11ca23643f88bdd15ea0d84467887f05822df41d181b315a9311e1e18a14988b03240a34c4386de0dc44d84a358bbe28d2620c199132930fe23980dd1529046e33d811a987b17540fd82489303064c4c045a98b9216a261dc29d071d2f1e5e384028a5f14bc3c043f78f0e0fdc2444c3997ba233a484c31f121130de55b898f095130d63348c0e980f17646034c3385c619ac1118312986330042544c0b8dde0e8a4d9c9b30ff12b5e4cd8ad693731cb439487770faa26e24c8c30b061e0d9c07e89910d5129ee6058582933f267c24442cf859e29ea615c67f185530be23984a2985b0ff42ca87970e9130ae34089b097ef15ac33248d1820e047625a8a850c9a129207dc11d0ca203ea08ec11d11ba23444128bf711b612ec33889710b5a17342ec886311be23541e18a15113530a63348970984f17342c184310523190431b82910c551d760f3875c937312943228a2c81f703ec46788d90d2e1a642fe860d0c1e234c28789b891a3234446a8c258bb22742468c8d1184723845fcc66716412d4627784f516a1234607d88cf023a) (q (ReplayFast.packedGroup 6 0x27ac45a812119722d842204cb98d3a11061a588cc886b18fc21a863880f700943f688c103461d4c1d1402597aa058c3f688c1004a22d44f583a4804b0eac46087ed197221f40908753074a06140b5802500f61104660834f119932e60908169197206141d24cb98fda23043a983aa97b317f434e412182422262537c6a705121a8a359c197009a04a20b1c2cb0755048667e8cf70d6633f4090816305822f6465c87ed118227ac0398167036a139c21e87b68d67048467e87ed11820d2c1b088b510fa0b045ec85ff04b21acc4f5412199fa1fb446087f102ba06cc0908a6f19730d2c45a4a6f93d6097419a412199fa1fb446087f103461d4c0db88c5035e208c0c684ed19f6230c25d80dd119634042f88a910dce1e042a3845714de048431f4a6f81ba17642ed88bd10c232e45374a9192d61f145484d01919606dc3f688c10fe2068c3a981b31a02048431e86390bb211c2680c7ed11821fc40d1875319fa10cc31e829715fe33de1b0887c99e325ac4ee4385858e0eaa0b1ccf710fa058c67888cd0fda23041d583a50ea60e141a788b499ff0b1c4304cfd99e22332401c68b100533c6287852119e230243db4cfb8a3a14343db4cf9892a160a678c43d19e133de1608163075533d63468755829e0ce22f6c5ed0ea933ce343850f0d3133c62878cef8bfa1eda676c5fd0d2d1ace039827883cb13f40ca852d096626ea0edc1e503b61aca304c6090bf62eaa3cdc55b042216c42cc87a10f361cbc3ea8ceb948a298a55fc2e70ada07cc55f4cab893232ac653472582521c941804b6d8b62156c1088a8d16da1662674c6110bfe2eaa673c14f02d9309e12c85ff0c4e17ba5cac4cf154513ae0a784ea89bf2e5426f4be38c12309a593c31b17c514e60278b2687e314e41f84ce588a211542d246f1972a1bc226fc44b09bd30fe18f8c3e951f0c7c5474ae5806a2b92593c4bf164d321e1d68c86995b12dc65649b3863226ca106c0390419040601b81008a57112c29548a186322282641c4b7190531ee0058c7a97cf0ec45f348e985ce23a24f1cc9f13c52a1e0068a86984312bc61048638c22218a54bc5d9152d0fc602183f0951b0c5c546417b837e05ea62bc31f18ad2c2615d8b088ecb16bc3b240618bae0182671c11905351bb62b286ec8b53199c2d44bb797ba2eda2dec5650b790f3e30483ce811f020c0474cc7998e21da62ec60718b92e8e3078ba2963f222c58f48d391b2234a585c9351615318e3458c628f7f010c3df4539808614e21f9c04307e5074e0e9822895cb01340238ae491430b4406e88a105fd338654286f38e5e1bca270c4e108a5337e1e186510d2e1a642f884ed0a9e1d92628c55b08e60fac25783c30b32314424644a7895e0fac239855b0b5e0f0c2bd878d0f261dbc3a7876b094e0ffc2468cdd81fa011406481428873194c21c424b80ba092c127828d0459336e24682ef85de15ea593c45d032e1004593812899b3096419e4c058c0a1a5a5ddc107096a3012325c2ff0c961cac253874d1775315e1088c5699af0f1c0f6857a84df156c2d7857884cf01c4002802f0042099c13783390162110c0ae815099ab14b45f74cd385ca1ee22dfc2210cd616fa668c0f30f71333e06e83c3091933361c082e106152c260fc8b089997263c5c04cc9992209240f987b88b7f16fc5fd4cc7864a22c2662c6010d2d2c46588888c81830e0434480c0935f327c4d743ef80860fba661c2e1043a0e2c18543bb8ada0eea5e3cbc709110306170873101820c32660c5210d3932fe4588319119532f61d183a505661fc265dccb911320c7c42f4cb986320c944304b458b5e2d12543c00f150d2d2e2d7855b1695323e0a6816c8c5b16bc2ad8a8285f30be42cc429b853630a43164c8787820f1c4b34c838ab616bc1e18c21195e15ea640c52d145a316e32284a292c70c3c0c3830a8c5b320c64388268537176c17682c70cee2ff46148963053618e431f843508e20214640429b8c5a190464780850536316a647c62b083211c4640c0a9191d18b62f5862d0c5632040428c5b9482316c1244cb78cf61a8a65ac6390c7e10d4056847092c70b1c65a8249049a0084036808512c611bc31585eb0c8132d61638c810a9a11bc1d48299045a001c0368a1c98ff190463f863e92ef25dc2ca4cb3894e32c63bb864e995f1ddc3c94cad87d6041c6188594990b296c1ee8c850ace32ae28e850d001132a61b18846994f126c24c843707c5327e01f8041061d324e466831d11f5300632186450b3230042534c91849200841264a8785c62a1a02dc2bb00b607e41274c8594b603cc32f849c98fb2eec2534959877a1f764b58a6a85db0bb43ee8c991906256418c8c7d193e177c08f88cd0ce2199c53c82c7190931f62ef89cc92b30bb464c8c830fba177c4ac88a9139b131433b4959823e177c4598a79113214b41bf876f0efe0b1c6494183830622cc1a3889683070d2c1a7887a823f12ec08f40c18182060a3eecc9905da177c4e68c9c85db177c17689cd10650bb641085df1852208c4ac8c7d058e2a2433b84c510622ff43ee82ec99170d5c41042f786de188c35242ed8a5a11cc25682f70ec61dfc1768c8b10751f7641787dd0bbe1a0c64880fa80c301840fe824e8a5f065427c852e994b177c4e64ca386ee2c72091c4ed0d31048614e83a2823f) (ReplayFast.packedGroup 6 0x176c43689150b8224c44178c571182270426a86690c7a0b04445841b083a104c06088d90d3a147c1a6884e84d7021c135893914ea24d422a844f010e18dc2e089310bb224542ed886d13ee24b44bd8673124a12ac571426b926a115422780870f3623bc31b85db10da27dc496863d0582222c2e089310ab6176448a85ad16b21e343cb89c308aa113c043879b11de18f4160826b11151e6e49a8087089e11543cd85db0c6d1e6e4fb892d126a021c227845510da33dc49c86370b82176449889150f3623043348673114e12ac5508929159620bc626892515c70f0c239852d07d625742514acb926a27dc4968455089e021c31b85d9122a106c20e8413188e24941aa884f0a3e1a72550c93508aa113c04386370bb224544fb892d181e133c4928c47105d1e6e49a8cf71272115422780870c6e170449885d9122a21b43cd892918ae20bc267867314eb194434b479b90da24d422a844f010e18dc2e0893106da176448a8a7513ee24b429683eb0f352a0e07e84a894eb24d420d841d082629d42ed8bf494eb115422780870c6d27de043844f08aa24d42e6863680d7008c03548d38a321a723ffc19b0d7909b6136833c8fbf0844180421384261ac230dc2d914e911163ff8445067511462968a2d15e6150a135c41b083a104c1b2834f109e234c0d783810749021e0438934845706f4576408788361074043892d1666182c57186088123313c251408784d6021c2f8841d082615c43ef888b0c361144115809084c31b9c3c787648457229c1a388e304560e04130422b85c21a2419b40919116024446c8347114d024611785c1012208ac2ec8915126216b4541888a88a3222c0f1822f0be2113c22a863f053e2ddc46084511262229c18b8aa088a3114404884550cce1684672856d044d1f7e135841b0c1e33a43ef8bf912611f7e2f887de916b079c18b823c9053156c1f589f70ec91f7e453841b083a104c3ae878d13360d5c47782c106c6213c60e89290fbe0e8a401c31715cd09ae436826b126a0af42ed8aca84d709ac43642cd862a0b441b682fa84d722d4445426186a623ba043c41b01221074135860f166a2ccc13082c90be222d443681e31006339449888290f2a1c2c0438acb053e24d468b88c119fa297a043c091010e113c22a82cd0c7d20a6414886c900721b42f885ad100624c449a85d9122a2a0e414855b0f1a1e5c60f88ef1a2e270e4608211150522d645a844f08aa270c4778c1f86a6229a135c93904d62b8e4458361114d09ae1358acb12722b8c60f85f104d6182c68388c1116a16b4496855b10da084449a85d9122a20a43c687971505341e67b8c9711dd33f618b88a6983f24c460f841d0826186c13589350b822b2a67bc357114d307e20e860b0b720b246724ae391b2229c1a58938916b176c49a48298eba229a401c5c112691f3e28c86988d8f307c4f58cbc865f258c661809284e7132c1f7421b84362fe40eb421b83ae086c458417982f204920ebc00d04ae075c401827310521b1a139c803001a095c0eb827310120cba139c803001a095c0eb88b515c6279413981f30f9e09ec0a58d1484e70744139886506ae217a571c257065d22d6401800d04ae075c19a814b0d8f2c0c197427384ae0034363827319ee0cd2363c80304ae075c197c61104f109ce401825703ae09cc308827a84e700344f2829f06ce200c0e88007116a095c0eb8cfd03b22b5c1398679065e05ac0b385170192341c363889d11ea23dc45b82d115c51b1e1ab88af113222b452f86c70e0133de0a58b0298db315c4754803801a001c45a825703ae004c401814b19ee003400388b50bfe004a10dc21b03a209cc3288b2106ae23e24eec317119508ee14382810475086e0068007116a095c404821b03ae34023e6c0dd09ee12ec34987cd0f921c8c3b389dc95af31b444e831b113107460eb8257001a001c45a8d0b1a1209ec13c81d9039a07440f9829f10122c0c139814b1052194433c8689066a23344ab88b310f223ec1b389e51a1a059c4aa80c90b822a342d18ad70e31345e3348ccc9a2b10f40b54d0d86420db46864d13891a260e4c18a8c9a231a2434b4d0f81ba20e2686ca5f136a2b9a685cd0319d134260068007116a095c0eb8cfd12a21a2413948e986ae22da0ebc00d000e22d403c81d711d1086e10d8abe8f9f003456082bb0f9d33f60fb8cfd04f50a3e0c289e5051e024c053814684e70b9c12b8337067a06140eb800d000e22d458182728bdf095c0068007116a17bc474833500f2052c5818ac11a0117be2f7800d03ae279468481851605240e481839e9a13095c0068007116a05ac401851d002533f63018cfc9a0f22ac1ab88f29a0b0b4454249038332284c41045ef83ae095c0068007116a09ce4818d0083af095c0068007116a0b9c03c8073002627ac2b788030d16061451e839103ae0a7413985ee9207095c0068007116a0b9c0f98ac1120601e4009856f1006075c0c280929a07186430280129a0309e430887d0986f21c4434887910c221d440e852d07d6041c61b4cfd8c2e004a67dc35710f133de581827887a70f4c079849a997313441f74b618d2e10f434c405180a22a6a53ac37705f528c630a86870d3522d60a7868d110a28c2220c0dd09150e0e06d8a7482430e0c19a407b8a5a26ea012c899118200940d987ed00f6)))) (q (q (ReplayFast.packedGroup 6 0x6840b34d7b8ca21a626bcc38b06120a4c19b46af873e229c2a282a90d5d2b6e005814d15b6024a6bbc343108a226a6b4cd6910f60d644204b0986260cdc149822892fb13e4070897c957f0884335835506a6211441f82e10df22afc64f832f021e2c243d24d7581da1eca6b9c52d044219ac51686a306ce187418586610b5508de2a188a709de1cfa02bc057046d35b63a28cfb8a5a30ba3a2c4490e89222e30c888a96a300dc01d8ac8821b0b5c0864af1886e35b22aec3c30f1e25ac0f3855c94e72834459835b10f5157e67d885e8abb15ec5398b430aba157c5a84a7387861e3c4b58af114e535c60c785429adf2f7457988b29adb317430383e1005e1bb26b5c48509a531d61ae894283cb250c33d81e496432c845fe881511f231d4263896387de088433585c50b4e19841878963026e34d263acbfd129212ac63a88590a5a357263acbfd102a134c0348d350222068463a813c964319ac5908d589ad30d541a9883e9aa321bc41e852d1aa1359e1ab894a9acb0d5c45543f788e61f4c3ec896b0eee0fda6b1c33f01f5278e09a89e29ac3039c07687bc95570b84087814d018e278c5554d5f86aa21626aec8b1128235462398d509ab335644584d5b867e238a6acc8f906ae1efc4ab4c758cd6039c0768cd318e9355e0b780310a420f7a63acc750f71278e0d689e29aab143428e8b2e97ef1a145fb42238ada088a6a9c3ff149201526a8c0e10a5d350628d8a518012004c6a043dd87ba2942162c2210589353e1b188589a9b10dc2914d4b8372069c0494d49828e126c0118ca69a8f225430885ff161535161e88b0a975f03b45d74d4383fa07d43dc4a0383f6280a6a0c0110f7534fe0d680929a7b002400880130f4534ee2dd8bfa9a7304f469bc0ed01ce1ee269ac2b512bd24b640a830f061224b46694d3383622162111c2230b4d281e10c8a069a5712b42598916925b0174639814313ca00ac12347bf8d1e20541aa8353067e216444a88e303a2183c3448a3d058601cc36e827904b234a44968ab501da080a2d5c5ab0f7e168a668c0eb19a121166958355067e2112698c00b0006003440c83570f6934be4788d2d86ae250a695c8cf0692211a694c50f0a422c2a1dbc6610442169c64883b69a4f146c6904d25890a20bc4364d23843a024a051c16902da05fc05181c2876f0b941db4d218022002400980149a3f076411e4d1d87ba0f5c211801100260ed268dc011002600243d743d98a3a0f6268cc69916c2142c5854d1581fa04a2686c0130e65342e079849c99a70b8c6694ba78bfa2e9a684c9211a0f25446238942997b00fc02083089807300c5be47918eca1e4465e4d03928a1d944a34d01924233f64ec888699ef24844e9888699cb081c1b38308997b12f46674cab8a362cb2574c5111385127e276849e8d8f1b1c43485af10e91b1e2da85b112391a565688ae910b916062c08694810f021c363432f810e0cba10dc0870435075e04381d6990b021c6554acd810e2b3263dc0871a05313e0438d00851f021c14741d1810e07422f7c0870bdd29760438a5c858b021c1624c27810e32f250fc087143d307e0438c7a9817021c64249db810e276a601c08718151fc604387f097eb021c6014225810e089215ac08705692e160438b8496fb021c5be4009810e0022008c08700212c8e0438b229177021c45d46ef810e1bba404c08710111f4604387d0900b021c4024013810e004a157c087055d2b560438ad493cb021c4f24a17810e285a581c0871605278e04389e28ea7021c3a94969810e25a20d4c087035128260438a08947b021c51e49eb810e27aa049c0870125069604381a4976f25541ab88f69543185c55048e991d223325c1c07904ea2bfc015816e96cb283447d836111012bce4718bb717052bb630b8aca87b303cc1ec849e959707fc550c3db0b1527a658989e889cb021c27280110012108c3bd4a7d8d322d8434b87cf0a0e213c302883e94ef0d244714a7581ba0c8c53b4a57892e00b424c49f78a16146c58549c3892e12644fd8a56937325b42bb40af815202bc12649a18d0a1a1c5854987988e247249cc685180924d653e857a92630f541da492d867e0d4c47188950d122e4a494c4bd123d2496210850b10d924565d1860b112d23be4ec888c91b31a2c4aa88970ad6309a460c94110b2147c4ab48a78a8610a42a2488b8d121a6a436c94310b614742868baa905f147c285851b109d1e6e4ab88950d12183c34d411d8d8a1cf4187830b01fa0d9c094839f008a047237cc2e1061d11561ab8355067e255c42c89a711c5113e2ed8952888b172433389a083df14b44dc400180021be40f7441d87d6128a0abc07702d905560ab81550a85106e0d783a0882714b4525426b88e614b4297423b824e261c546422b8182238a043c9350f3623bc11d8929010e20bc267822a810f24d422a844f010e1e6c47786370bb224542e08931047624a41f585db10da27dc496863d0582222c0f1855b0b5a014c62b84b7118230d45b28924847709ac417879b11de113c0438455126a18f4160888b0c6e176448a85c11262176c43685ad13ee24b411d8413127108ee2968c5707d6014c25f81e30ab62d6433d878d0f2a1e4c5a7876f13361c2c3a7834f047612a45168051020a1112209c26b126a115422780870f3623bc31b85d90a76) (q (ReplayFast.packedGroup 6 0x2e224dcc6050022002439949918a5a13dc1fb86f6926316d42ae87270fa61f8436f86a891ff0f0c239852d0d321a5c27685f107ee122451687690c8626e23bdc56517a6169c00381cd1471027630a8d10806b027401a426d829a031c0b3865b04d90bf617d82fd0212083236fc61d040e16922f6c0771aad175e03b816f02ce00c42738d4c8b5722441e188868817196c06343d592ea266c67543bb994e00bc24d432f8a7a0ff2183c3d503fe2eba145c4ad128106b62ed89fc804f2ca4614894911f204c401388f880c303c43da4027804e2ca40308abf1161009e0138b2900c219ac1c782210d1e054c49680fd021e04440d68941118203bc4f689a71446198c2d58c3b061506b629682210cd611cc25684a5131a1f545ae88e305c20cbc4c88063035a18740a385ab01da0eea030ca2900c21954594802713da0a2c20588b112a625042ad84730dbe205403486510cae23fc18386990d2e17b4694440b9a56254c48f89410a5a16bc1f583c308e6096c3b1848909da35ea145c3f31652009c14580690ef620544a785d70816281c498428b804e018432a89ed1a56254c4a78c81051527b60778a9c91ff194432b8a3b028a35e469f4061916201846af424f8bba3002032c0f10f710186594824f00c20e3c01384e9116201a43bd89531282156c23980650dbf238c34182d30dbe2d72032c2e119861a2451d8093035a0192127c8b11abe2ca40308027071e093c01384e8849f22c46958953123e250414584a705c2330c34481d903d628ec15a88950126183c36e406194522ca41c78027049e253c034877b0bae281c4f680ed18be01821c7c03f008202240458cbd0df20e3a3bdc10f01ce050a127c94f004e2ca4655824f19b603bc28f8c0b093223fc511866308fe280464f81f50ef5336e4a98d2b0517247c4a0828b11c532ae2e88b2899031a24618c6070d2d093e2e882e119861a2464f8a3b01260ad403181ad143a093c0a281fd021e1dea541c0fd040e30324cec4ad1339096e3b78a8304b5303631684b307d630c24aec0ef12b93006236840c97ef0d5c4a84b5383ce129a594c02713823562590cbf70932142c65544e981de147c47f8698890713a42414aed86aa22c255ac45511612aae0a58d7c9453357c45849e78ab616c45ac49e386ae22c24aec51f11fe1a6a01ac0a10a89009e0138c29006923f62ed82b5049923be0708c0c8df7228c45488410a5a23ba182c343067e2102145cb5d07d61f643bb8cfa804f009c4a44061856a01820d0c2190341097635886fb0429096e4cd825a848f266c3b78ab7048e2482013c02711f1096e3b787970946191432486a719ca16620d0c1a10125009e01388b108aa2502123c3eb1901086603181ad0279009e0138131852622c2013c485006a12ac6b58069043203f401f810f022204c409a852d1aba292c42c898d0faa2d7447182e10d120194049821d07160cdc12d828b04ba1ee41238d29004d019603485dd056a019450e8b29049d086601a8d6b00d2121459084ab12ba22c44a9852d08e6357442c8305027a039c07687b91ab6279c10c881514520e345268092860b205403481ad034223f4049830513ca28a412688e30bae1a0c1698b5d129e1f4c2ad86da92bb00d46b58069090a12ac458852d1aba21644ae82e11ab5257618789e3043234e247eccbd1a460c22295c6a505ee187c29545978c861a7c2cb454f8ab60f0c2a7857a91df0fac0ca84f90ee633ea01acb21095600d444e88f911da239c3f9886511e623dc33484d1099223ac478852d08e60fac2d984a30ee215743d488f4806b00d44558d670f7f1efc6ad47fb93b2183c34286870d3a148469047bf8d120d4c4ec888e806b2c842558035116222bc42f866909a2132445188a90a5a11cc1f584a30f5222a445681d78786257201acb21006a075a1d8c60b160609f21d7c2e10df22d4c18641d783ae0a4c2648d2e83af157c14984d1176e2bcc0eb83571241075e2d98b4f089a12ac1f58cfb0ee219a41708c9f090a0d5c4f48a73121e205c0eb8d830aba35846318951155610542e68aec85270d5c4ab4035964212ac01a832110ee21d433484d1099221a4437852d08e60fac3d484a30ce221cc3b885ad0ab60f0c4b5878f19b500d659084ab006a21dc43a866909a21324434886f0a5a11cc1f584a30f521dc44c688730f1e1f543b28b5d0be234444714035806a0a4a1d6c85909922142149c845047f0d541a9868903a7276441f403b8526074a01acb2109560cfc1a988e30f7e0ec426883ad075e00dc01d803500722d443fd8779131a16cc38587d5180208fc1cc8a2c8763132434488ee875b0cfc471835316420ebc3df83ad09a2113448985b3169d0ebe24282e10d1228ec2558953112619a426881d7146e14b42398c9f123a08a4049830f01fa043c0988a4b0ef62ad43b884ed0a1e14844b584830012122433283c30ace25321d6cb21067e238c1a984ab0f7e19a42688d81075e0eb447e83b112ba1ea44824d81890a1a2425584d30cd2360c44385b31b01360e239852d05c2327c25581d7146e28f4114809506160c3c4c8836701fa04c43118a4b156a1dc43b7898d09da25ac3bf87d50a82150c2448a2d084e063c6154d81910e0fac67d87710f521574448417794de150c2a081771aff027c0ce43b1875e0ec429684a29afb) (ReplayFast.packedGroup 6 0xcf21f4c841174235da1eac56d073b0b9c4cb4209841222c218dc62508221eb422d86bc84130a4c06f803706aa13a442c4037806e227401b88f1063623ec27b867b004e22dc104837b06fa1fcc476852f02320b441b1852d095a11cc5d7877f0ede266c3d88cfb196e15642c888f70cce17045b7431b806e009c45b820906ee233c344889d05fb276434c869711022e9c287835f108d082601b88f10a5e037c17e88fb09ee14b425684730dee26443e987d911d625ac3bb87870bb2082217ec037113a14b417e803711e203840138c6f10ca22dc29780df122223dc1ea871915162a340ec8a1f11e90bf601b8847113a14bc01b8865004e22dc06f8c6f0a5a244447b821100be233c34486990d2e143c5d3409183de1fe201bc03701220d5442f4091806e157c01b80911079061610382cc812300dc06f852f0122244443a4091806e009c430852f01be21bc048865113f902461b6858d0cde176443484b911fd00de29780df006e024417e8c7506ba066c296836d06360f540c242fd82a62ef20c2c77f0f150246048803682a306140a84091804e0d5444c40378a5a00dc4288a230a5e037c25680911222215a048c36d164e31644254037953a00dc4a18357115100de296803680af15c42b289150b0a160c0ff81f7076900de54e8a2306da14bc06f802700ae02440cd84f7156e1f4c3ec896b0eee1e1c45785c1095a11cc01b82098a82122467d845715bd066e488895481230c6c1b6858d07aa0fcc3b1877f116613dc2568473006e150424485d908ae2b4a02fc6830c36264c35340578a5e0c6c1b6802702320d4c1ab890f102e24dc44b833f01f612b42398cdb12aa236402f85c112a2079c01b83f505fa0244395872d12ea1ca436087770f0e1cd43ea8cfb0d4e1aa41f483ed0cfe1a0430e87470d5e1694368819b073a081c02b409185a20c6c1b68b7f0fc20424085820901210bf607183cb1a25024618d82fd0d620aa40cd8743073e0fb40484037895a0c6c1f7803680bf199c10d860b1956159402f85bd0f7a318c5d582e912f1336e256831b06da2c9c57383d50e521cd43b1877f0faa063a2aec4b90ab9320634c8b610d2e143c2fe87c0953b14b46404597953a2cc2243c1e705a2084457385b10ab61c9c39589610f1e1d345468597090e1b6a640c52f14460c6c1b680df190203ec16c86830d4e1f6c3978a63067e32f648888ae99031a246408c9e99570fbc3bd4c9f91ca1a6434b850f0bfa2cba1c8c68901ce0ba40a68bf1067a096412a839102ce05a403c850f002132061a98c0b8d121a6434b850f0bfa2cd25c9c2e9029a33640084b29829e0022523c6891726143c290807703fe06ec0044a238a5e009c60588e9113114be29788f8933b084452347ff8422186a050c0a10e2b01fc38a82aa8a5f2bb4297478b8a5a2672297cb2910b10c1e296818e82af03b40ab405f80be0c1a213c09b0a8d063e35386a90c8a19fc34086230d5e063c21341e58a16349a06fc0df0992079447c4237842218b20f2c0df099208dc2428aed0759037e11b80df11e6214c1aa88aa832b17345fa40df846e12ac01380df108e23e42688cb90a5a227447588f110ca22dc4be80e111de1db41f5872311ee2a343bd88f481bf08dc25580df1aa2217a06fc2370956009c06f84d10a5e2f440f2836d063606520f2c35d11990656511819503ca245a0cac19509f20d7448789210a5a11cc4ce8b2713761dfc3c587810cfe1a044cd873d12d61aa41cf87ff09112f462558843075a216c425836d132114be2978bbd868603ec5d0c68913b235a2511c1951172230c45e84f90a5a11cc2a189bb0efe1e2c3c0867f0d021dbc4cd873d12d633ec354839f09120fac3ffc3bf177914be26884ab1086212c1b6852d164e2fe442b436b831e1ffa06fc02717a208dc255845506da24cc485894110b213e40ca852d08e626744dd877f0f16191c4ba876f0e7a14bc1b5839f01be0aa417e4455804e232a11bc237099223e411b84c91162132422a47fb8d121a6211bc23711e61fec4554a0797f2251a498c691091108de013823718de22740138237174213442558ad7126108de5d084d10956009c11b886512632184437836d17f223fe4348991140e21e211bcba109a2009c47f88b70232227447588f10fe6239c476815309562fe447b8237144523fe65c84d10956320447f80371a5e22a201bc36d006e228c4c888b2806f14b41b682d106ae00dc48789371242288c4aa877b17ee1704498477b8cce16ec3bd48ff990213441b684ab11fe245c2968b2717f224fa47fc36d0a5a327c47f86891ac5327e25588a3164e29865fc88ae91ff12ac1a98c9f19fa0db41a989d911fd00de01b81ef14c123fe25588910b6a23fa64fc3530d1e2fe467b836d06a614b459389d9112532066058c3b919a0d5c44c4c0b91320cfc1a980fb10fa300634489d897a323e418d88ca975f150c6bf8540974323e4594c8b106ae0cfc1a9895711c622543448699180a34a255fc67f08210e460c08390953b14845d0442783361af461583750a82109c24447fb86ae252c1a987fb111d28a62d385a1039a2f4211bc37b06fa14b410883eb0b6633ec3ba876f0dea1d343bf80510b3606745ce861f046d288e1f58ae7179233ea503c86910ea0fac67d898d0faa28b433c89fd8d322d8434b850f0bfa))) (q (q (ReplayFast.packedGroup 6 0x214c44788dd03a200545238156806300c401b815311f20344018802702ee068445988990cf60db437b87d30f8a22cc264835d17ba29cc13d8840834300c40bb803701a2009c0dd831506da11141f984c906ae27a45b28af30342206407780fd120e0244259892100d2177c51a824f028e290c32b8a088377034401388e882ef2ad401840d181a200c40bb88411aee0d64344887b0d32142c28d8b2f0c0a34420bbc51f01de269434e865b0d0e1a144248b2e81a300c401b80d102a7132455140d180621a3c2428355067e23041b5403181a222a406888f1006234b2068c153113a12b401b803101a2054c01388b705a223ec27b867b02322c4c51384730a5a1fcc47688eb07de0fdc5c081770c3a06ea0e3c21b0f6906ee3bf876f0f6233ec2ac859111ee172433385a082a712b401b803101a2071c45984f70cf6009c0a981bb06da14b423989910dee26ec3e9818d12d6228c54a80691889071e1aa835700620344013803702a606ec18a836d10b60cfc07d809101fa29cc0d0c81903a235840a1814100ba06843de825505d20534205833c8377009c61d415382a60d541ae88b282a713442558bd118760db40a983571322228a0a9c36d095622cc18a833f01222d9407d80fd03a2358410c8153035a358409d805d0f7a0ba40a68adc82a7074440c81f90f7a0ba40a6826d018e196c50440d1806204c447c403181a200c401b88f11152054c0c2c35510a1054e4b88651190103460a984ab01a1054e01b8aa300610346068803700621344475847302a5055e0768209026a055a0a9c5db17f2065433888f711ea04fe2d78cde81a312b4018803701a20d54551815309a21bec53040d181a200dc0188aa306da134409f88411146327c33c8a2d0fb21ddc67d83eb115e172453c413f9ac632e4268868906a6276409f415781da06ea09fc36d08e6221c0ca85ab02ae25d40c2813e82af1d8c0918488827f14b43b7899b19f61aa41f5861d0b52224a018c941006223e208bc1c7042d00c601888b0806b01f42988034806303444ad836d022e00dc0138aed10b214b425684730122042c07e8353112a0d044a781570ec61dfc09f84ed0062356a09fc48b0912150c06483c3031a247c034813e82af00dc1a0894f08e612b42968813121624cc068836d004e25d43b7899b059a33ec35386a9163a164c33f8681050e238c18d81570062247c27683c3133d00c61a0868f02ae07441c887b900ba07e407680770062222c1ef436b8ff6238a156c5311ae1082602e81f90bd902861cf85470502028201ac20906ea1c5c1b5839f006a0aaa08bc117116106ee0fc805d00ee00c400182ad0bd9045e47c8117006e009c2698aed10b2356c0abc0690d1e07441c887b903f201dc0dd8d2902ae053c0768d4500610d0630a869d1a521a144e942ad83420f7c156896e8413113422586a8822f22541a988f881a3009c44c8455006e009c068887d1546230c25584d1117a065446381eb07862fe4464855b07d616bc2bd8caf19f50346013803708aa034455140df98be045c0a140d1918622dc45f88b90fd612ac26888bd0a5a11cc06f88c7180203ec34182d316ba1f4c1fb896b0db613d427789d701c6034418840df8baa30c432c8a02806f00dc455803711e6359c01b87bf11e500de06f83411222082401b889c82e71f643eb80618eee1d340b940378412219401388b711ee084403088fb006e037c63782d107720e741b38377119e0f4c24d83bd082223d41ee849916ca27a42f788bb0f690f4e07789e8877323ec01388b711ee0e741bb88cf06ce23ec3fa8b6507d232a21cec6f713262b9a030c209113a0f641a08209004e22dc01b80df07720ddc46783d30cce0f541ce80e900c10e76333849909362c84285851b073a2cb21e9c209004e22dc06f803706820ee41bb88cf05a231bc43288f704220fb406480e901e21ed422d8a8d16da1c644ba83d309420bfa22dc68911ea15a451985cd19f22ea21f6c20910ca009c45b88f70422037c01b834107b20ee41bb88cf05a231bc24d83bd07da23d4208c1e70b62156c2bd878d12ea1e5c1e982ff09422d1a1f6c4990a16146c59686011a210ee645b886518de24441f6439d93da211c1ce82e907721ed21f6c52d11ee0844573872b0e5a1d343bb817318b223aa0b9c4b30b660fac0b943d98caa0d0406f867287a716c42ad87970f621a844ce43b9805e00a40dd835f11010e762b7839c868323e4104c2090682157a104c34107a60824459828f86ba2102104c0df04120d041e98027006e22641b688b306b60a3c1a280fa851f19ec43d86f70fa61f1413dc5ef0fd203bc1478499093613b428e850d1aaa1a4c34582590be22e4c1da8077005e09ea147c5ef01de198c32d847d08fe0fa41dc83d900ee002412c833d051e06d413a85f1005e127c34943d3868227a41a0802707a60db447443e98bde198c32d847d08fe0ee419b83d904b200221e9c0370682037c01388e906ae2bcc50685ef06a603bc0a98485103214b41a1849909361474286886d18c62e4c1da83d3124212cc59388d8868720642f780ef0cc6196c23e847f07720f6403b800904b20cdc19e828f0fa10d06104803701be0fb41f480fb06820d0c420434181f627b423e834110f62e7c4ae43e987d21a2464f43ed841200dc6b1823f934e08fa0a8c33702a2) (ReplayFast.packedGroup 6 0x28f416186dc803707440e9831b067e03ec1ab8d3106a627a45b2801b06ce0db41cc88cd0cd20b8457e80310abe176c15e80571986016c18587a70442318c315861108ce18ea018c367067e03ec1ab836d119a2bf4170803103b2079c4a889150b9a161432c87a706722a84594403186460d5c1b688cd067e03ec25d80dd0062025459c804d147a1b9c375865918c625844b582090d82184403c82f309da090432685ad14d60ef42c18bf31a1100c6191835706da2334334836f06e20d9c0cc833f01f6086c49b881709762dac3c48031102e243c06e864d0722219c4a88915002e011c2e687a70256196437389590b0500c611782e103320cfc25d80dd06460bcc38c87210e3e1dbc533876b0d8229d4632812b01fa011c1898207047200c42d88d6c80630b8407e8313040e266c36a870d0de216dc2b1858d0dae2c2429682530bce19e4351401b83a627a40e8831b03320cfc07d8b6506a60c8c1ab8d310976009c00d855f00620764175803511d20c8c66a403593d22d944318c63057a0374170805704da28ec0d680730dba2edc0228067076217c4095892104c22542018c32306ae066419f80fb126e205c48784bb01ba02644668057012a00c401a87350e6e1ce439d876f12c225ac10486e90f0e0bcc27a824a806b01f41918357121e205c49b84bb01ba240c140803505e61c64390899b0ed61e1c3528153014100d60cc84bb01ba0c8c323864d0d4a1f6c3e987d90d8a25ac3bb8787025610b4068403186460d5c4878817126e12ec06e80310a62023c48182ab0e26040c179872114ce1dac3c380350559040e25d864d148a055c43387d307961f7204cc0dd064602645454057843619a451e8cc318c6024c4318a2f03f2044c3de403186460d5c49b881701ba1b4c38782ab120614b4047401b86a60c8c1ab8937102e243c0cc84bb01ba006c15189030e6a1cdc39c899b12d61ba4632812b1242011c2ec803103b2079c239895115f229aa018c96b158e258410482f309ea191c43386a50c421d5a00dc32301ba12ec0188199067e03ec1ab801b02e214c45818103119a015c0ec81e712a224542e686dd0b0a063e32c8a3c80af0374191808f00ad040e08189b2811f1cd439b899b12c22914179405786460d5c49b8817121e066425d80dd00ae15c40ab82f30e321c844cd8a670ed61e1c35386a918ca023a0abc199097603741918647148a26ec3ed87d30fb213d4362896b0eee093a02bc32306ae24dc40b890f033212ec06e89511a0e015c17987190e42266c3b587870d4e1aa4047cac7031e229c55f40578976191c1c88a4513761d7c3ec84f5172d006e19180dd097600c419f80fb04360d5c49b8817121e1ae400d81d903ce076c4a889150166173457b85850f7a00b401180290cb219842eb808f0761006e19180dd097600c41ab8937121e066400d82d115161c64390897514ce2a3c023812a80630aa459c8a651205006e1918357126e205c48781990976037435c80310e6a1cdc39c876f12c225ac10486e905e613d40958391003500c61918357102e24dc35c88cd121e066425d80dd12060a7c13d805712a20e4417987190e42266c3c381570061015e19f80fb06ae03742e6860b060e255402b8565140a2fc433c8c63079e10c4490863b18ca187458d86e4860f0c8c1ab8817126e1ae448784bb01ba0cb417987190e42266c533876b0f0e3194183432d902e243c0cc83230c8e219c00b80470f4e04ac63186e5084a266c2958a4484f70c8c1ab8817126e1ae40cc833f01f6243c25d80dd071a0e2c049834112aa236419689511a0e1d141c882f304f61c621c8c0dd0c9a219c02383cb025629fc535432d8b820e2c1c6809300e60b84334860b00ae159450281b504f20cb43328481017e2eac21b816c86830c8c1ab8817126e1ae419f80fb121e12ec06e858d068225442d88a1507920f2c615886705e61c644cd852b0d4d0d0603984bb06460d5c06e85cd0c1606d413c82590c5618ec23680ad124205ac63284ed0e350c6e0138a12813303740cc84bb1366040c1688323013106160c283158d12320217cc10701210b364ba8d0485272ea45788c5c84ff1db43918a8a849f006c09541d383a20cfc07d868906aa0d4c0e9824f03a109ee3b78cfa84db17241108248849f0d4c19f8c0b01f5092e068812a846b0a6c638421991ca1a6434b850f0bfa294210bc5210c321a6a104c96119e107460e88292814306641918441055a1914050409986da1c64390871d12ea299c39c82fb02560e7c13f8099046a1c520e8c33f11c61a2409181d0806b066438e8739073e1c843c38719133613bc27a84bb0d4e1aa433f8281006a2dc20e8c027107225244a084bb033207443b387831329028605086a483a303745e141bb8c8a19fc26f40d181a2006a0abca2d02a713d46158281149d006e32682d505ae29ac00d86ad0e820f341fc8cfa81a3193416a82d7199e29ac1e586b10d96016429686b4806312ec62040278062009c4554007800e0342013c03111e6009c6b340378dbe1a92013c027006e054c0ab4027806e009c5518156804f00c401388aa83430fac2d7855b0db632cc3cc82f882ef2b0c1f04027806223cc19f802711b903462ea824a804f009c018815709a200dc479835506a603444298391111d055e018894881a31a3c1aa8353067e)) (q (ReplayFast.packedGroup 6 0x1542438b268643133c33489f90f5217044a88b5312a90bae1ab82ea85df10645f142eb90be2fe417540378ef2263439787d5006e0c02175c2eb023208e4177830789960fc454b42ef85d60bbc16a88af11460bf662b889885ef315c46342ef85d622bc45688a30b6212f4029826b878611cc1f583ff0e9625ac3c7826a85d708e4410828186b621ec3f4835d17ba210410d81b105020ad4284851704962cbc3d9825900ee313c0b3814b16050b5633487a8834b06940b542b5843605bc0b48077029a1eca144c14d049605a2129cc630eaa2eaa125c5090a2e08d65c9868b0021076e1b3839b06161b0c09441a993f60f9a0bbc63f0c8217f4315405580aa05dc19188b082ef015419383230232076a086cb3d0a2a141c5858c671811015602a810d12b6232a086c177021a2e5411c41778496043602a839501c731bc56b885e80bb018c0a3405584a608d411c839500aa19ac110838f01c6017448f84cd0b9601a4496824d02220ad202ec3950472038c335838f04420fd4086892d021e04441f7866b0b8a34d4111805d0f7104361fa83950cd60e3c4b140e3899e19d202ac253046a08e402a8b95123e01a411c84cd07e60a5a02ac253046a08e424283f5051222c44a982fd12ae038c02a84af07d6043434182ad11c61d243b1878d05de253c0bb83eb095e11cc40a823919860cac0d482ea821b12bc24288b107ea094c11a8397047204344a7817707d612bc2398239060e1d243b1832107fe123402280c901c234cc0a3405592ae121445883f504a608e425583eb00aa0bdc15687630f1a0bbc16a42f7847212ac24288b107ea094c08682d5929e05de32886530ba2181c18d89fb02ed0436129822f021a1d8c3c682ee821b156c1f5847305ea1e5c4cd87b1021a2d1417b82d50dc61bf410a405584720fac23984ab12ae24cc48588b104a614ec02a867f0d020ab43a487630f1a0bbc19583fd091a122407084290a050cae4a78957064208e2156c6430f2e0ab412d40e392a60fd42d685af129e181c18d896915860f8420c84650521015611c83eb08e612ac4588253045e0e5c29d83070e921d8c3c682ef129e0c841fe8a4907fe123424480e308520154366875f08c10c861de831b8ba2181c4b4858285df156c1e182ef13ad0c1e1f5847307ea12143b7899b15921a9407e861d059e253c2e886070c6e25a4561858308ca0f82167c7970ab62d1416787b085fb0a244f142eb87fe314c246410d88e60bd43b7825b0f622b2429a810c8503039c6ba4253846a0a0412942ad8d3e165214bc5dd139d0a261408234850711cc257841c850308e413fc66914d908d611a883884f7181c4b48a0084db024c14e863e84d724c43b24235872a08d441042618b5e3142129c877064222c2127ca931145092e14d8838848319ac3844239872a121400d807b1155028e0a680a3191e031c03c865b09022e4a0f8c0991081074e0e988b083db1e1c35b41df8c1617342c58a6904fa00a601483e083a7077c410407b872a121403d408f931e291203dc1d30036023c03d41df864e076e14d885e80f701ec013882106d203ec1b6889905c219a41b384bb061a03f40ed877f0ede104a0edc8b30a5a30f203dc8b309ee19ec0138821033212ec03d41d3803622c20e7caff087e2bec14b81ce83a317645bb416595922d5c093415799c621820a9c9fd107904ae3438685166a1a7208dcb2b10c1044e41e885d13b2183c34e86870d0a14845c4410389da0daa068c6990d122c52059cb19127234a2050c6070d39026e14b862a811f023c00d88ab0976026c42080d704d5026e00d80998b2e327a047c02700362082033c68901f5016610c8057962e00c6290860d0d39006e013801b104e23b447387f311e61fd447880dd009a016447d89e916ca2bcc1b0806703b20bac018836711f2023c47a81e703be07b443289d510c6015c2f8827704fa1f1c03b868d029e221419c405789ee19ec25d846b0d262a442ba83c90f861f2437387810f621d9c02b809908ea11dc0cb86b10d761b543ad8289050617a2047c21b0b9a182c2c286590cc2159c19c8bf1029e1ed45658b2c806312ec47d84f703b227a45798b6504360d8406e87f311ce23b447c803110ca2754431807d11ea077c0f6811b0be217cc13b827d0f8e01dc26e87b5016607c203ec8630bb6086c3fa860b15ee161413b827d0dba01f432f866104aa1f1c03b8093030e062c19584eb076a0594063403183b22bcc5b289e90fea079c47a85cd0c161bb457b858511ee0ef432c848f00621d8c474897515cd019e01388f3009a209c25d88fb09ee27a45798b65069619ec06e87f311ce23b43e6820911f217c43c087d300ce219437b8367013201f447a85f30bee0284047809a8143037425d84f704121e040cb84271309026e4d8833b04fe2b1a03ec5db03f6161443186590cc2159c3aa8b2c80cf009c41380dd11e612ec02688fb09ee08243c0867b0696019c04c882701ba12ec02682090fa6023c03e40998a6205d45e6408f85122e0203ec82701ba12ec10486e716721fcc476833b0a7e2a2a033c0dd097613dc10487d30ded016600d804680af12ec24785470256026c5cc83fb08be01643688760809b31c414d88f8808f0bf434486870d0a21145d38cc11659006e0e98d2f03a6006c6b340358b9a182c2c286590063) (ReplayFast.packedGroup 6 0xe7a151c3d9004e0a8c154432d84360fb2154c3270cf6228c44c805318ae0d0c45783df11550a8e1a288e30cd2009c1ec8c351156227c45288a300a616d425a852d03320b84193867b03b61bdc4dd832d0fb61f4c34880fd0e7a1c2c3c786f9073e2e6c10382a3055208f40f4810083b70c9c1b38399061a03f40ed43f78a5213c43b943f18a8a1e1420043af8b1a096c1d786e51a290fb628989ab07cf125c52b80eb07690f7e260891087bb08f4105810087b30e541d980011a5d0f56232861117590ece00088a886870db4083832c858b315c48b406581d20192140c5650b721bb42c1822300cf00bc1da402780ce22c41ca8839004e0a044ab835306aa225442c860f11a50a0603389e2849f19a44d44067858a019c1ca83d31559019e1628067072a0ee20d8c511194a093c339406785020b141d981b1072a009c1e9835500ce2bcc5b2885b01de0d0c4d54281858a0ecc1ab81b1872a0f4c4568027050222cc28881b1194a25ec127c6550ca2270a0d8c395004e0a0445983d3197a0e540138c4d01c6217c44c82110362226c30d872b0e9a08dc12741b18d1206c44b282a50be22b3a140cb9505010ece16283b300020e54013835700ce250a1d9c3b311510f4e2678026858b2084000833f104a0d5c41d82c506aa206a1e7c55b0de6298a1e6c60d162d0f2e05183c98a3a143411a43b9972a009a02ac66900a90ede2fb85768767000445843b1864e0c8c42f40c5818a120a024cd3700910e7612b815084cf105c133407d857a01f20fec5af0a9d001e0fe8006872f12b44be4391895a33ea133c08304cd01f60fd807c86d716d42ae432d896a30e218dc4b307ed017e1bb805e86230ecc1884315895a23ba167c5af10510b164d38314855b16c44ce42978cd60b1213dc657076d055e5e2815684e7143c518426b872a35ba0f2c51103c9088e3358222847315c448a41df890a24920ddc60f19d10646303860880b309cc1f840558cd6254a024c16f00ee1ee2000c001009201641b5805480b300044d1805900920e545db40598002012402ac9a3115d01260008059047212142c6804904f6181c18d81fd12d20642024c23900b22e540248a13037601540ef8a931241077e1ab804880ab0b441b68055150a2f2461041bb80b20124614839511d101262c68059000217542b88239090a01245d2831b12d22b0c0c8c2ef15260f82024c239049e016400088b306ba210424283f514e60af40fd81de8003016402a8239090a000402481bb129a2e546148835118e0fcc0838191123630843bc872f13ea03ec344832c83772ff402c40498472000403380488323176c14b40498472000402c8055009206ec6148b95154625c45fe84ab0ca220dc46487cf020e215c0c880d7182e275a0ddcbfd194a2472024c2390002016402a8049037609aa14bc4cb08d20a5c60384090ca227ec635426b896230a455189710996194445e87cf020e212c0c880d7024a1b9c4b58123178506ee2d784bd00b225c42398cde809308e402c8b95104100060008bf71159000602c800100922ff44aa4049847201644598473172a20ec02a853b0ab60124466836d05a206ec6704049972a20ec45980dd096211cc3348a93124216bc1f58ccf006e0ab43b1400186ae000201bc47313ae0b3c3b14001809208e402c8c29115e199c44c836d114a1f9c44f83910cf6176c1178055180e19bc45183ef095611cc08383c3006e0dfc299835b04d61d8c3c689d70912033406d84ff0d220c442be8ce105b60002135c97513360c0435282070c3a16a2024c3910cf601642ed8239045e01542ad8397113e1f9c44c836d08e633841ad8a7305b60b74135804916cd09ae15e87e7113e156c2c6822f090a0fcc2398ce105b60b7402488a308d2102414b86410c2231aa024c4b10b5e320c135804900010e5e6148058859f0fac3b78ab1059d0e4611c8059172a322a0ddc2d106da2fbc16880dd09622a141aa872712d606ea0cdc4af13ad016602c82390336019c42f438f82320c1a02cc239152601621b5c0670471016611c819b00ce066c0ca8058860b184c58f405980b20c1445143698022002468643058472066c456836901f6026604c830486d30f0c2da84bd0d120bac42080d717961b9c4b5878f091e27fc5dc4341910e31ec4dc433b8d0a1a1c42743298a2a186434e43218c321eda02cc2390336019c11c819b090a016426783210b9a181c337896918310c860cd8239099e244445782390d1e01541948321123629b43288d01054a26245674321847201542d9833b07860c8443d89d90ca229b219dca6d0ca20cb634b869916c217f42838d3c865309fc45e88c714da16cc23984af19bd016611c819b00b2206c1948359103d0ca630789d90d3a145458b43218ab60a940f1893514bd019e19f806706aa0d4c53e41b190f60ca43448d1101a22d8430281b085d714643fd41b18a0e2cba0cdc23903360c1c0d882eb033620ec43c84851242341c19088cd19560cae62b89548643121449082d51a0d06c617588b2833708e4549823905d621e445984cf08e6015429d8921095e0c84466836d05a2066c4a885cd137e25542d98ae704220fac59387270e562fac325896b0dea1d3430f80fd06aa0d4c26f885b122a03240d886d917b5066e175823910f222cc4908321119a133c0cd836d095e))))) (q (q (q (ReplayFast.packedGroup 6 0x8a618482e30451072646f8be503921b6a127c449185d091e65582ee8393072417f423f885a26c20f7cb910cf624da0f6c6870021043608683110af6308c2bb41df8d1633620d2c27105620692014c43b005106665b9818594f61612098c21b0f5d04763428d3c821b13cc5da40b3879a1a72047c08f004e043442c811d0166225208ec027033104360138aec813313b4048c4b51329023e0138130805f041c25a808e804f00bc0c2810d004d01ee67681e50d31009e01781df004e046404c82ed00f607b461d836d023a22cc08384b5012104761ab84b5023907b66b2894a830b077c000802f004e046404c82ed11860db4083807b030a2aec047c52d011d077e0178c990131031e2628c5881330264063802f021b289432886990d2e142c2fe882f06b22cd204cc10d013106ee449821b046a1eba063c02f021a02642628911072a06ec4598b65021a009c017809907620cfc47189e904360d5440c84c507e6031c0f6838d0716024c039846d058617640ef840d08120d6c011847f0f7907b610d8afd07d234941ad41bb804e00bc0868099098a0ec41ab88ab096a270408e410d804e0e3c01740c7929621e44aa88cd096a08441b6810703de0c0204cc395018d01ee549802f813222c46ad8099021a252403d88b1005e1a3c1a9879b06aa23020ccc3531161023e0f78a85011e2342086c02f01320432072cba90ca21ea204cc02f01ca238c19f80988323210c62b8856830b000449d40e581ca08fc3448b610d2e1a642fe850b165d039600081851151028e33b84930ca6160a02dcc29118500be0988027005e016c051819104d624844a584bf072a03944668c9306da0be445940e590320e544598b6501ca27a20c8c05b10f2009c02d80a3005e09ac000894312960fbc4908053064e12fc0cc81bb12aa199c2dd85650b4e081c0c888cd06da041c39241918aca16ec33389bf05c207b45028253032107b61eb849118c619920ddc52d1242014c19384bf0332205c487893707d616cc62b83f1169e233422b845908ba187430f86230b9a19a417088b30376091c372870118ca04a463b82f107b906ee193819906ce310c26e852903221de431d86c50e160a7c5bd40a380b600bc05181bb0ca6074c53941bb8002250c26085e48147016c0008943004e028c466825b10f1028e02d800112861304127802e80b700bc01381bb00b6312c67180a31aca0d5c08ec67b11320db4083852d055228b2072c1fb0069016e0dd802f004e016c12789bf06ae028c08c80e5023a30da072c0a303da0db41b8836f10c222f445c87eb118a2324029819901c9094e346898a814712dc25a891880b706ec02d802f004e2f741ab83ef0146088c255811904a60a0461b42238cce16ec2b285a114522f4c2c28587135a0b9c111428f8d1a1992140c0a304a6047608e867b050214b451687db0fb21cbc3bb88d111310a0648c88c518ae251a129c36d1131088e2f5866503b71a3468e40e58a5a0fac2d983f707e22d3c22c845d11a9028e1ab82e10cd20fbc255867b02320e540ed85bb0aca088c2d085a70c3a0104072835d1156066442088a310be293c29687db13761b1453984ed18ca182c06480a30501039617084ab090a19ec1ae88ab033221041d887e7114a228c42f80530a5a2e043ed87d90d8a1e1c63281290a8a032405a80fd08ba2dac37080e5002e271c3d941db851e0ec445588a310be22bc0cc80530b660d1453941d383f625fa0ddc05b09822ab4017415798ae221a08ec395063a055a063c01b0765016e1ab83b2805f009c1ec811d056a00bc43c81bb04d624844a584bf12a20c8c0ed8921129604641ca866905c2330c543852d03a6176c40c838d01260b845b289e90576016c3de847f01d6053456d80c7014a2ae20e9c241061a0c2c541895483770ad408e83d9005e21e46ad84c1072a0d5442d851310322d94151821b07da11fc3de80f303f201dc0e9816e805f047415a8921004e0c8c1ec80530686252c0cc833f06aa238c01781bb119a244419541bb90b6254449085b503ce08bc40c825306ce0e341c5870501260a7c1528897043601cc0ef835b08fe11f43de81bb01e606d40b641df890a077c4368259189d0d6e1f3849884a70e5442d8819090a2d9457e821b07d221b41f38c84805f252c25f8323005e076e466836d05f100be4a5805312a2079c1aa885b033216d41178819064612140ed8353112e0d1446c886d0e0a0a7c017865b08fa124451e81bb175601cc2338442805f086c1708819005e094c1c6838b0a6e024c27581bb0db9094e67a8253037629a21a2c21b0cd214b425f83eb075d076e170866900a6254425f85b503b50d0e260881906aa216c506826b04360fb432a8c0e865b03cc0b742b586ae0472155c6110c8107b633d8b91124e1f640cc81ec85470fa4196402f840600bc685411d823a22ca12dc92118ae0f7c4aa411d915a0f64013834511c60a8c1ae81191146217c5398841096e047444c8c7906da041c12d88ab0a5a1bdc154c1ef131e234212dc21b0fd2130428983ed08fe0fa43d980f303f201dc15a81d382da2794580411d8232228c25b885f06b619ec33482e1186a22ac0cc81d304b622bc11085c91ae604743ed425b8a5a228c452889f0fce0fac2d783f704b62d3c39a877f0c3e188c2a288a70e7e11743888c430556) (q (ReplayFast.packedGroup 6 0x31cc03740df90de309448b80df11860c5c16880f10b82038c49f40f185a20c5c612891701c6306c49f40e387d60a0206fc66917f2037c0dc816281bf037c15b83870745037e4e48111071208a41864023899225ec62686770caa19442e685d901be008c421889901c60d8c46640e39386142c1384023899225ec32a86770b9a176406f86511222038c457885700462764074c35f1125038e4bd86550992244432886770b9a176406f8c4d000a042c24b80e901e203242d68657022e156c0b687b31146217c1f582370f321e7c3c78777031e038c45981bd16b22f5443d418f838a22943f3851113b2146c28588ab10f6004c25981e30bc60d5c2948109190e15ea0b6c16d01c627640c7883d06be21720c7c34310960d7c443416d95d214140b68921068621e20b6c36306c22bd43d2839d107d045e439891b115a2154108880300c22514574836312a1042e07880c907c612544fd843114aa008c0718951115a0d8c42a40e381c6248443c83431165038e0718363107a0d0c42540e39156228c42f823713321bda011c955115e0d8c42b4005994e126c002802280c314b439580610e59037e07781af1a91016651382c70bb62e5464d8058817f10d465a863f07522bbc238407d971a1aaa02cc3a30756352c14e8cb4808f08cc08b401f809e065c094401b8036011c4138c29003d011e1dc801a803f227445b82d1003e23ac00d85db0cee12ac08c836d020e011c47884d50a760e3402c87a911ea2c4c05f405991f611cc32986670cf623dc1f58cb30ab623d40e9835c808f041c44e82d1003e23ac00d85db0cee12ac2608bfd11e623dc29683eb09521de43b7898d0d8a1cbc3ea8d0513ea0bfc1bd837d119e011c47d89a7108e013606a8bba808f176c3f988ed11ce32dc06f858f0c3e13c427d85391361007e00d85db0cee2a4c262836e803705b45fc88f711d6006c33b85cd11ea2704432889d03ce16cc45b80e318ae084411b882702161e8200dc8eb0036173447a866d17f223dc432801f113a079c0c78827009a014c6238c5711e222dc1838199040e011c02c807d13d20c4417089ae833316cc3168aa50479063e1f581e7095616cc3f988ed11ce132426788f111e611cc1e181d706d607f4251874b065d006e5fc88f7003621920b6cbf911ee21942ec801a82170b44391872f0e162a2c17f8cdd047900d62e78bf48037227400d804715e601644f4821b11d619dc00f87f50216133c260882711e2315c62388b711ea182c01a81ff0f6a0a240a6824b0a9a0694320410b808e2bcc02c89e90cee007c1e9821b11d6209c26a8c57062222dc3da807706160b0c28e826b02de05b40a581c2803719dc26284cb0035037e33d8c89057a016205fc2d1078612f406e87f311da11cc0cd8107179e1d8c3b6804f12ea1b1468282ff024a05e4142819e805b156c2d889770eb9007e00f88eb0bb200b433b40a7814e02142368c7e817b1e0c048407d808e2bca016c01f11d6134441385d916ee22dc26288f1099623cc25580c9192a11cc54a8bc311f613b419f401f913a007c03e801a803f032401688f5003e2e54267889d10ca02f445b8c6f017e244447b40bf951a1c7c4b686c10b6a079c2ad8b6d14420fe42bd40bd913a133c626839b11e1007e1fa801f005a02f41f288f1104e23d4064889d01ee03d462380bf10ca011c579805904960f5411a84eb0a4e094c1c740bd8982037a03ec01f008e2bcc4f4805901d6071a02cc04716c900b601688f109822ab2016c485005a2e5444e80f5008e2d9403e8af2805b21942578473090a01642e683f5003e03243f988ed11ce227401688b718de1dec16888f707d616cc62b82110c96209c08584cf13520654329843911f6091c0ec867b030a2a2c383860b0bf61c643908881165a1ec43b582a1054e13742b0823e805b227424285cd07ea007c3fa827f01ee03d400780bb005a28e42b282010c1606640c28517034900b605d84850b9a0fd43fa804716ca2bcc305824b017a00d40d28291033211bc0c7401f805600b400f838b11e9007e44e801f005a0dc4479839911d606b447884c101e2037a1ccc4cb073106b61c688fb06e223cc00f802b01920e6c2678827188e066c432876917fa06b44b688f7110217e43b2439b954621940f38c47104e27e42e084a711ed0e662ec840e871f2ff447b437186e223ec1c6c04711390dc6347837111e203cc4f4889c871717342c386530ce10dc6242853b06df006c44e42c38fea2cb43e3868b0bfe09e41618a3c839313dc33d852d08e600bc0838be106fe0df41bd81970ef21dc436a872f12d62efc06d81c886db338c5e2886486bb2d9444e41db8d16076a06fcaa3060d008e01180de86b711b431f43598d1619921abc52d09510d562858d4086a70964404827882431fc412a8120868b035c5dd434387d62db21a0c69d0d321a1c63d40bd817602f40ef430790ca209c1ef8c0f0cd20c1c47b8c6d116d0cfe34e86990d0e2e9a195c6550a22125a08ac17f02290c8e1cd819c863b142c5c4431185d20f2a185c50d19cd0be66768d1885e3156c65642bb853208b215ac10713650ac606b8c688557221c30c83408553251448c8c4710e10a962938bee854717f4599428194c62fa45a4427196c233bc34b426b88ce0b0c155425b8896093a0bcc17502f1094e0cd8bff0505) (ReplayFast.packedGroup 6 0x25ec264820104e217340a183eb0f4603245b687b2810300340058003102a1e7404b803398ae0c1a018c16d001a000c00580330f7603d4399879d007a00fc04087a300621ecc044808b027a06bc3d2836306920d7c3de88e3013a1df2045c097034a084418b80c90272065c1d54089807a000c01f800b028a03e40a14081801a000c0058081011602244e480f50e661ecc04b803d001a000c01f800b02f6260c0cd40f5902a13441964041944208243814033801a000c00581ad0e66025c040808b011227243ce831f0082005440a87f7100200cc19785d30ce2194451f81c90f4a1ef434b86990c0203d2197c00d0006002c040808b0112272404b879d008200543d189090f650cb662c8814835b0034005800302321e740208815012e0fd462b84d5053d010640a808b0112020400680030016010426084cb099e272439987bb01da1e740d687a3188e1eca020c0ed001a000c005816d102a2a4c399803f007a27bc3dd879d012e315c14f4031901a010401841178b1a045a11fc58d047d02fe2c680be814f163405340f181e200c20c8c58d0321088e11180308653296401841778b1a05da188ca8100610c362df803085270a4c01840078b1a001a185ccab00610c1e5fc8030852f0a5c01842f98b1a340a177c58d0d8d09ee13d80308077163401d42cd986600c2161c6ed00610aee5fe8030854f16341774225844a00c2150c5bd00610a7e4888030852326fc018421f843e00c2144c59f00610a1631480308503189c018427f8ada00c2110c221006109c6333803084db1714018426b8b1a1782131c5c70061092e2e18030845b163411642478b4a00c2120c5a3006108ee2d38030846b167401842298ad600c210bc565006107862c683f2838f257c01841c38b7200c20ddc5c10061010e4d180308083205402180410cce34ea0d6c3f5102a025c17a8043045e315c3bd881081f306bc07c418f863e08ea076c00d0006002c0c780ec834b16b440a8043008216cc2da8811101a199c5fd4197812e0b4414f82c10fca0784383418f902a176c020803d138903d628785210845026e0298b04812f1fb404b809b0fd203d43f68041001a000c01f800b068e0d243be87a5061e197410b8699180a143c211417b8192038409e81af0f4905b6006800b000603b207ac09b10320d2c3f4409b8fda022c044808100820034001803f00162b14170809b06260e04076c08f0f69026e3f680978cd2205203fc01304c500c604788f7012e00c44a388af102203b44aa809b06c20d8c1a5889310ae238403f8aab0dde3072076c0ed0062251c457851910ae0d7c07a8892812f025c4a94117853a18aa07ac031034a251a04bc11712aa025c43a808f11ee22bc40883630696215c04388e0812f045c4aa88370062251c457881102da0d8c1a58361176e24fc42b88e1112606dc03f80970a2e142468d81bb04b20d4c4048603074e09d44a689eb004205ec4c3409782de03d404b4117822e00c44a3818f127e1444076418f8062251c0cb84cb1382232441b88af01ba063c497880f096206b20cbc837123a22bc0cb8875188e25340188947038e03b20cbc837097a22bc06e818f125e203c0cb88c9035b00645e184ed01d9065e457881100aa276c0608234831f20dc45783250385057e1c082e1066d01fe10d881100fd04d66a5813513c103d607a81590176052c0af80f70dde00ac58083a682b30564090413187560e9415f89ea81db22bc34c87fb0d3a065c4708619068e224a04dc8af06960d841b188e11126215c07380ed026100c6457809b11c200c41a488568063063c4aa8031032e06b434c418f915e026c1a588e081d303540d987f113d6063a06ac3a501aa0eaa04dc08f11ee204404d80e913d6063c04788f70136204407489eb0fe20e92074c2cb03660eaa06ac2cb13d5026e42b809b115e023c47b82c101d1026e42b88af013608a443a81e7011e23dc4088c970746037c4648367106e0b4418b80d505e60b3438c4229811e23dc29d8811045202fc4a941ad8d2e143c0d6423f8bba0b1c1d183ab047e287415d824c847f0604052840704d902fe16385db0cee0e141d1823f030227ac0498299053a23f431f8407017d08fe0428083014a323447e423d879205a2114c44f0451026e04d894c84532ddc4a9409b915e026c4aa86070452344411ac8570692238204dc08f11ee22bc408836306c20d2c42b889311c2086c04d807f80e601dc03c89eb0f5e01fc5f8409b902223dc30582c106a609e404d8b4112a508a63038cc1032e1a5a100c4c90ced02c601080b0838f14542838197198a346a0e1c8750536254a0d6c5fd1a35069619481970d321a5c28386051a35065e34386851a35063e15b83a282f30eac1d28389159902f63b380bc82db25541b0836306962edc449885711c206dc289821b02c61ebc075828882c701dc1964117811e23da04bc12102d501fe346868b1a35011e00d88f88033041c06e82d10ec61db44ba876f0e461b1468282ff15920bcc093812502f20a1461f8019012e1b2403f83eb0dfe011a085c2d3170d03c62e2827b0481038e59e82f90d0a27da06fc3ab074606e44f5407d80fa1aac3248b4c80b30164011886f184a245c06f893d134617343d48b77127e27e432988c312760bbc108852d030a05cc30386f71285037e06f88a880df))) (q (ReplayFast.packedGroup 6 0x21cdc55100010e662ab8000837f06fc00041ab835600021c7c50900010e3628380008717141400043898a9200020dec1bd00010de62a5800086e711bc000437188d200021b7c46500010db628b80008657145400042f98a26000212dc519000107be2618000838f133c00041b7898200020d8c1b7000102fe16380de80bf132c000402d836202fc495802d1266017c45f831703dd017e0d880bf1256156c499866900be21ac2d881c70f3e1ddc3398c4d0956096c491405f926606c405f805f125506c601681b1126502fe0168933017e06c64168325053621aa05fc36d126600b405f886b062e0caa016c1b1005a21ac1b782f912550dbe49981b1005a07be435805f972a00042ed8c250402244c695836f124500b60d8805f089a112404788ed03de24ac01685f911120d2c127c15111c507be499805f049e244c2d9844d089207bc3eb874d0b360844195c2d5117d07be34781ee85d727e4000424f849e0dc40d8c1b1000220b402f844b089a1124223832b10d60bac48984bf0b66014c2008749133632da175c05f105a06c40008933049e2734175892286570004499844b089a1124195891305d6248c2628a19117e32dc25a81070fb21ddc1ab42eb8896113422384bb05d50cae4998001097e112c2268449196e1f646148777117e041c25442eb89ee19ec4de41b1905a0bac02f89330896112425584c10996248c489808f01ba06c44768c1110d61404426834b05e3021c47142eb9266270445f882d089611341758ca50cee175448985ad05e224aa175c82d03c221ac62b8a971225017e02f82eb12260cac25b882c865724cc1b989f906e60bac489805f095624dc19584af12450cae499851112f61954328832b0b02270a1b9c2eb1226017c259800086e32744499436d811e23b2175c05f095624cc33b824f8bb224ca02fc933126e112c224805f1246093c43582eb0bbe289c416808f11da2ddc65288bf00020b445f7831506ce089442642eb926e017c491824f10d624cc489836f125617541b68c490cee194c26a8a0305d622221b7c44d0892111c2ad85af078630b21b6c93700be248c127886b05f305fc05fc9330baa312c4fc80be849f24cc2258449049e0be448981d7032a24aa17cc44b049e1dd43a6877112d61de4391847312660be441680dd088213b43fd88d705a60d1c179888903ce1a7430a892a85f3113422489d109a216b44e0859b042222fa0d8c44b0892111c02985b308021d243b78797094619240e3405f926e0be400085111266130422587fb186a235c45f805f042221ac33b85d503610be649b836d0efe266c17c836d0efe1dbc276844b089a11242238c5b13790db61b6893685f32e443fd82f886db112c223854109da1fec46b8347164a2222175c361068e0d7c49b88d705d6213217cc68311ad09d61638ab2838f1124226859482ff023c02340f981f209d2000c17f011e23cc42982f911560d2c000417f91560d8c0004133865a087409989e080ff01fc0e3417d82fe05f44f9423d829a08f21b5c055199901760dc805c834b06e40d2435d84420b1c526809301e10be607488dc855303a4471429584e219c2000c001115507960f282738d0a33b204ec09d04cf069c0404001800225220f6c689192e0e0439883a50566099a085c6550cc60cb40dc83870115040e13f805505c61992072c03d067102760cb83a3070e0cb203fc0f100c6024a00ac111006100060f6893b000207b44a5893b013a23cc0728833002a246406e8945100e249c55d81d1118a327400c807f178621c427685df16e901fe192847301ba2a3400c837302062f0a00ac0dd128a23cc1fa83c3097a0aa415d855b0b5e0054276848f0ed225b417c857b0be207640f58d11111e0ae4553869704fa09dc3438685087e0a5403f40158ff603ec34c868500290396072869d0d321a1c342860d1a4103960728c25123103964a284ed01ca223c0a880fb08e60f0c25784890ec6042c2ad830681cb11cc0f58c25123212bc0fe8a06813b039413988e30d12344404e8b610c02223c690850f06b909ce1a38349111e214c30a89d3198209cc3428d2083db07b44a54341868e03ea0f6c36b03ca1fec07d8015802a0d1c447401586822c8c34e8699002a18640f6436b8d0a301444789a506bb0d7c429435387d62b24657876480fb1a0c1bc862300f90d0e0278a9a851b1dbc3cb8c7c81570e0464b83a5051a05fc055803082f3084408388a082a304c406f81a702d9003e007825704360542001c00302f104d6001813482b3000c0ac4131800604c219fc003180503a600180e881ab000c06a423f800608fa05fc003017d0cc600183528243000c09040678006019a06fc00301bd0cbe00188fc852f000c14b432d8006352a043c003010d0abe0018acc84cf000c52e42258006309a0dac00313b506b600187f0834b000c112419780062e120bdc00316f905b600186ee8287000c1da41398006107a07cc003101103d6001841481db000c402409780060aba049c00315a9022e0018a168113000c505408180061d4a01fc003141100f600189ea8063000c049400d800610cc21e8077029605743778b8304fa06d412a83330662099c049400b916e0094421400381da000c006800b0062205401e80c70e6500f6006800b000600c440a879d012e00f401f80810f76) (q (ReplayFast.packedGroup 6 0xfac108847309121d8c3b4876f0f2e0a3437a85290b3204241fe83ff0ac6158422c804b07cd03c62398887112216ac5ef823681df0c1c44a40b5912a02d4073c9c110f902d644a8897000a223440f80bf10ba0a7c10888830fc6309433b88870b9a12bc1f5889103ae098416784a705062b2400e80b50bee17cc0ee853307cd001640f80bf10ba22542648c4d10fa039c14f85d90b9a221c448897b0caa00141f580c916da21ea05bcd11016e21fa073c201112902fe44a85db017d033e0f289c2817f030c44a80cf01ce023c513867716f2220444384c9017e0fac4468473017221fc1c8889105b21a0c3bb855b0c9d039e0618895112e033c047867b0a5a22045138201110e34ac4468283058e13dc18d876f0efe1142067c2eb1129030e15d88948177017c18840b7984a221c16c822f011e1a0c1bb888100b2008c23984af016e225c05c80ab112102e630387a90b9a194c1538184816f30944438377011e220402c84af08e61a0c16c80ab1122173433b81c709ee328c296831a815706841e7403990ee00e429788b107460e0447181b50795022e458836112ad01fe1a5895680d30e04032c34b11c5017631f86410bd6045a01cc877058e14ba010c4d907310056390871f0ed625b45dc400380aa21dc110800304da005415e88b1011e23e41b5835d199209ec12480f111c6247c1dc830f06ce02e41f7894f0186091c341861d015614b41d386ab07761f4c4a083cd12d6066a00ac87704da0884001808f11f20d7416382491922015454383ef061a0812001c8770a5e30a400a80030042247c01c80651a6d00e600a8021123e01a40458111055e106c049830314990056458885914ee00e4010891f000601fc03387b900ba00ac26380151826330a02ec00300720e0442c8021123e01a456c805d01172784196813c80bb008448f894108e622c407e805d051614b41cb8bff0949017603481bd1396017203fc0030042247c032c1cd04e900e6010891f00d2043c45889e1065a04f407380bb10b20d24471838113e5008600181d900fe0bd4117806501fa043c01084ab0116242c40983eb1162350c4a7855b0b5e03bc4a081ef025a1ee40e281f3112a14b41ab8c0d0ee21dd43c786f50e9a15e466b836f0b2a17d431183e3036a02fc01c83ad11c60b5c0678149016d04b6045800303f22254010807f03b2019407e84ab021e350c4a780ef036a02fc1d6810b869a238a045c065004204dc09a8111011503be1f58ac9195e2d2a045c2af065e0c0c1d4402180ca044401080ef065a0874197802101de0cb44ef8065025a042c0d781bd000601fc42c88b107d60fd42968315128217441dd402180ca043c1fa800303b201fc0108063048a04bc0498a1119a61ee404581f50caa253c65384a7128103be0558147154601fc001802b0192019408787b9116207cc0fa852d112a253c129894101de0d7c42c406593c20cb40998145015630a400189e1065a04cc09e83f50766121403280ef075a07cc14b88b08267000c121806301260c22001c003033a04ca02ec3a918c20aba00ac32d00ba00540a0429786be225203fc29700fd0dbe217842b07f9062e20b836f073a062c22942b390420d2c41d419d85660cb20aac4f70ec61dfc54a809f0a8605540ce409f813e150a18ec5fd06390d562fe8354813f027c2a04385837a0ea2055c2c701560e8a1b5c22106d50cde15f807104f905760ae8120843f087c507417d832e325c0be808085f700f419b42c58bbe017c33b40ab812606fc001407588320e8c1c380750125029e0d581bf006101ae204840d014e01aa04dc2d1136e22d202dc30700b601641b383a300b601641b38081034e0e9202dc05b06ce22a404d88c306ee236c074885106be223416083a2813722a404d885101d20bec46d409b9152026c1b18942813719a445480c10692236a02dc831013621bc2ed829b0cee02ac02f802f00b502ae04d886f0bb619dc055885117160ad60d883848157026c43785db0cee12ac41888a91782016c15a818d0709026e4548831064a026c2ec8b770cee230c017805e813720c44548395122e0b1449e81e70646230c33480ab11b6026c1a4885086470c941918802858b173416a867711862e2c162409b83ce026c46182fb867e2cda04dc21105b20c7c04d89b505f50b16175805f058a20c21f6c131074606fc01e43e9857218fc21a839f015a0e12055c8f11a2e02ac50d4293823e0a4a1e4c1b1032d0c863028320823f06541e44027804e006a016c02d023d0066016801882eb00b40ba410d805a04321f3c02d12cd0676016819c87cb00b45724375805a0dd2106c02d04190f8e0168be6820300b4080419f805a067a1efc02d17390f7601689b087b300b43ad43d7805a1af21eac02d0da90f4e0168a2a879b343c4a043cb869221621e4c9a11162181c34488e30692330442c43b987de0c321dac1bf01250c8e4da809a81431a143438d1d0cb215c459985830b9a1a144fb80a0813b02740cb425d811e22020e4c32b0d3900b60e4802d114907261838932823f047c0e44019863200620bac1750645026e2d9809a807300e412e4343897e0d0a026c3190099007e25f801e84eb177413a417d830205f21d9c53b09a50ec629d84d6838314ec0e043af8a76148a1d3c53b09b50e7e29d847080031554000439d8aa6) (ReplayFast.packedGroup 6 0x9341038110821302fc06d852d057625c432982a70b9a04ac1fa8201115204240c28283116617c43b8867b09ee328206dcaad095602fc04782d51132173409583f50fce217c06d882104020c1c05c88a9042222cc29684730cf605cc1418a2d14de1dbc1be815482032bdc00240db85aa32ec08c885f155a02fc44c812b07ea315c1f78b8b04462cac44d40bf8b9a19dc16a88990256071c0db8821115202fc083885f05360aec610877901b61cbc4fa889a812b05ec002401781fa227c103820b041e0c3c18482e505c6024c3d98095002e0402088c30102220bfa06dc08f113a04dc09584bd05ea227c3f387790ee21b144b5813d11660ac442081b1010e217c02980bf024e22b406d80cd0b6a04d209ec12b1a221fec1c6825b16be210445680d7033504de44f87e70a5a00b41bf88b30ef21b141a281f0825704f4459812b11461314454847300be14b409b8821028222641bf877112d62d540f8414183a2228a09ec12b1146131445481371042017c44f87e7005a074444c40d980a616d425e83c3178e100c3a5896b0f1e0e0c06c4137914613440954135878611cc24484ed09fe04343c687930ede1d3c25284030a4e115c1ce413385820012097c51b155104b60e380ab938202aa068c083034e062403740ab91320a7c047889d154619dc42f80ab116603441bb88e31a2218c406f40ab915a023c44e812b046e1e643c789e7015600141bb824e81a322b4095808f113a19cc32882711546276402c885f000a078c25340ab8ce609c433d855b0cee16b4095889f0fce2a8c02c885f078612bc23984a7046e02ac0f4879905ba0342095cc591145043e362872f0d66043a088cbe507bd043e10882ff0fbe0b6c1bd837d07be0f9448040d192d61e3c068404d8dea1d3402640ed87d610742548479020a0f72026c04d1aa61b3c37f40038006232a073c10f01c603b4087851f01cd03b6076810f9282016c47840f1998e20e2077ccbf107103b628f8b3081cf1fec07d834700090366324847701a30edc08640c383620eaa05ac1d914e101ae1d2806b0745026e270839880d706ac040404d8b2a16641438214805f01541148358800b001408c802f090a01ac44a804d10ba03442ec80b51716039a026c02f112a176c068402f911a21ec0358005096a2254441804d10ba0c9404d888700a600bc07e810710fa09745bb82d50b5a06ec448869507d606642ad8b63040e082c10783c70612040404a8092805f013442e809b005e224444a85cd01360fbc443804d10ba01ac0028b7716f2315c14882230185026e0638894809b2254026889700d6001408c808f0bb60a6c4408b7906c62cac154883e805f0fbc443806b000a12d444a804d112e220c02985b5064a03bc13881bb0652023c1b1888116f220fc04d818f17ae00bc10380d90196238c1be824704760834142827f012a097c07640ef83ce00141928053009a225462b819910fa081c0778d17030621fa077c04d16c90346026889700d6001444a88830fc600b45bc404d84ba013443d40c397ae21fa04cc12b0d3101360618891112a001408c804d10fa2de433489c10132217434a832501a2221c2628263018222342ad887f01ba11cc1698683182a0bca068c0d1013221740618891000a311c44689a50a3e04aa068c005112a013443e8669023220fc1a4822a8133013443e81b503da20fc1a4887e809b001418c804d107e0264112836700d600bc0024099809a20fc002831901862244035885d1212223428f8b2b01a10136002806b0326013437483490f06026406840c3832a2252035c89500d6010c44a80ef036e223403580c310ba001405d88871122311c43d40ef912a01ac14f40b7836e19ca035c06b112e02dc34b806b112e02dc342868703922c7a05bc5f1112a03bc0db888d08e6017c443800501e202dc44840f180d608e2077c895000a270443e80f10ca2041c08785f101de2244088888d09620d4c62c8886822301ac03d889681df01ac44b80f10ca2043c077838d0d31043e0358697112d03c6339889481df180418240b78f2221ea035c89500d621742ed82c5110e02dc15d88950cee06dc446800518422de205bc8950bb6097433b81b7111a00143b8896b05620ad441f406b912a001408c822f016e22442e682d516f202fc443805f06e201ac18840bf845e0fd462b8291036e0c2a05bc89504ba001418380b70bb202d4443887d096e19a44e083c902fa06dc41f887f111a19f406b8036816f22540028b790cee315c02f888680d7078403540b5800a22540dd85d902ad001607780b7112a02d4002881f017e023c44080f10213010c61280b881e3223408484ad10fa21741838c2501e1042627684f9107e06bc48640ef816e2254002888d103e02fc42e86690ce206ec334867309a212ac44383eb07221ea40eb8890816f225440f81c701ce207c44a81c7016a0a7c002888d017e21741088c25016e221c2f882cf174502d6002888d112e207c05f885d112a02d425581c709a213dc443847301de21f433487a9112216ac24487630ed21e5c37a8b7703760fac31681fd04662c1a077c895103e02d42688887112e001444681c709ee12ac05f885d11061f8c077821107d616cc078804b077a0f141df81090f86173433886530cf62bac2c141098ede1e5c14685290b3204241e9404b8b66)))) (q (q (ReplayFast.packedGroup 6 0x16c026891b10e608441f58061002e14b418b83150c3601be42a80e901f50136013805b060e007400082ef002e0b440268317043611cc03780fb01d205441af884a80df0ddc34183ce809b0bbc434852d07d607f418a8ad10225007601381c7037a19dc02683aa800300740e38c25004e2a8c33b85ad037601341c2836700b200040498016800300740e38c25004e06f45518677009a0e14037837301360002049c093118e22f410d886080df020c0c3806e809b06f4040863501a2000200ec3070232075c11488e3004e309404e88c7117a2184341855b0b5e2a8c25584c900b60f0c239852d07d607f41418253028a00743ba82df009908a601381d7013a33fc06f4225874a099c06f41d783ae1944334808f116e083400b422389662b8a0ebc1d7004e25ec02d41d7844a0fac25c808f0722006c0eb8222844b309445e808f013a006a111c09d118d03b63b780ec8443085448d421d8b9a176c439421b83ce07f2106c395041a002c466835f03dd085617b883483fb2d2c3c9874f0f1a1dbc1e183eb094e12bc2398283038e0ff429e81fc81a7034c126417983ce05e2107c82b02f221a2106c3630015017602e83a884170a6c01c40bd817a2f0a102c36702660e8a0ffc8cd03fe20ea0c8c84b0322206a0ffcc57124107ce34281f282930d4447140058292001207cc0f9000904de09b800481cf099407341fb8642001203ac075000907e619b800483ef0cfc00241f5980200120a8c1510009003e007800483e73014002413182620012006c00d000907c6198800483bf077c0024049809200120f7c9d9000907b610d800483d3313c00241e1953200120eec265059105b60b6800483a72c6400241d195fe001204bc0970009073e56080048113022400241cd95fa00120e5ca37000901ce039800480e301c400241c584d200120dac259000901de03b80048357095c00241a9857200120d3c279000901e603c80048343185c002419d84ee00120ccc27d0009063e2ff80048313183c002418383fe001207fc2bf0009033606680fe82fb0d1c471417b8f2a1db40708b4282c70954002415d97aa00120acc3d10351055619683a8816702cc1aa869680af05540028689104a015c586415781c220820aac689162e1a140a4c6190582073c5924147828e1a2458b88250c1a330440d83491041051e41c808f104e276400281390ce62ddc2ec8b8b0182269458741459962128a046c085011a07020a0c093074504f602f8c58827304e4059c0b30d3104e609c85fd06562c5c34b4139871a0cac52841218c16001207cc21b02ba06cc0d6812102b209540a6815b01f2019c3fe849d0cb60bea09bc21b19a2058c11e87b8826b0d944ab412d967a255a095c281161504a60718940822b319c34b4111800a0b041f64109869e238a063c1f70009010e08380dd09620592019c04310f2031c01988cc8087099443c808f11f6031c029804312a204240f1885b060e06641038d17069a03ea021c043018f031c490404390f20b544668c5700850426002801701d20d02003c2c7020a20ec24280f51242176c2968c2907d60a0c3b887750f1e1d34084895112e2001c3298017054e0c541f080a910b6294c31f81170835042631687ef1695041624280f502322e2c55140f5985223342ef8a270cee20ec17684ab098a041c4a1852d14961de4362872f068a27d4178885a81b707ec00240af815e2082061c61d017f18fc21a80a8815f02fc4188aa3098a20ac4b88653060e030c41a81d306c20012054c39f015e021405480d3943a08b2061c5db0b5e0d845a780050c3a0fa205fc485060e176c5bb8aa3015708fc5c5408781ea04e41d7407d9162005e183812b017e176c42f80ab1042005c03e88a9036e270417e407d817e176c42f8087115a030c0f1807c818704ac04388ad078602ac41084bd017e176c42f80530ab616bc5b4407d811e227400282c10156208409584bd002e02fc2ed885f010e22b403e80d707da226c62b8683113219a401b407d811e227400282c1002e030c42040178156208409584bf017e176c42f8053010e22b42ad85af011e227444f87e70a5a315c1f588990cd2034c20e852906ae193423d80fd020a005c50d862d11361e843cf807d0e9e0d0c1ff83d707aa0f1c1e083d90d6209440ee81ca81a702ac095808f113a208405f85db10be315c44c8669010e22b43ba874d0c5a081c06982cb056e024c60f8309022a0e92069c08f113a04ac0558821017e176c42f8c571132021c45687750e9a18b41038d1711361a0c1f5855b0b5e165430e8669002e014c25f86f50802115c4c687d50ee21e3c3bc86c50c7a17c40698129046209ba069c18d07520d9c51640ab817e176c42f8087115a04ac09680ab099212ac57188a8817f021c456855b025616bc047889d017e208409680ab040212ac454852d07d60f0c2398391155e1dd40eb84570e9a217c2ca82c715c102fe047889d16ee22640958087115a16bc08c80bf18ae217c55182c7053606dc62a88a9040e1eac64140bf811e22745bb8899010e22b42ad812b0b5e0fd42968c57020e32b442f8c0d0c3a0b1c103863f086a02bc1cf40878256023c44e889f0fce173416a8899017e2ab425580db05760b1c1f5810910420a6c08383570ef21b14397801f13ea238c043884103262eec09480d3008a) (q (ReplayFast.packedGroup 6 0x173400f85b3006604cc09086390c3a2d3a01bc001053632ea019c007011e006c049806b01f6009e01e81bf01a9007e003808f0036007c62c84c500b604f427b8017004e037404980fb017a063406a4027811e006c003868f00020acc1b180fb01d2206a011c4f717d9007e003808f0036007c00e884a803f0d8c00b401d81d2002e04988e2800f0074003813d003e22f449083070002002c2b8808f0036009c55186730caa1944067802300b5009e00e8007027a007c45e800112420c1c005808f003606dc02d8023058e2a241d583890d31008e415886902f2005a00fc007027a00744908001011e006c33480c111c6007c028884a803f06c412d8cf300d62f640c58368803b001c09e8001003a2a8c33b81bb003e21e44e081fe803f023c00d801d0cee06ec0058571000e04f400081390ce6195432880cf00b612f400f401d8016001c047801b000212ac0db805b003a009c011803302720c1c06b803710c2066c5ff8c20806f0c1c1e18a8903de00dc5a587930ed6048c247403783d6005a019c83b10f2233406b819b0ec61dbc61082ba8047009c0118669003a023c00d8007036e016c255800b000204e418380c101ae238c3418036804f023c00d8007036e016c0058001004e19a401981471075009e005808f0036001c0db805b0002010c003813d0002012a00ec08f0036001c0db805b001604f4000801d004e0114025c1ff060d0116003800b0002010a013c001004e010e09c8033988e005a013c3c910b5007600e8306804730a443c401d811e006c003801d004620f412d8b8e8047001c047801b036e016c255800b12e2007e239813e803b216c15a88788017001c09e808f00360004183800b0b9a1ea416a86770ca612ac0db81e100b602e441d8817124207fc466887918420fac083829b0ef2005c362872f01ba010c3fc8125009e0df41bd835f033d002e003813d1236023c00d830712a2007442a800b0002085433480c114ee005a005c08f00360c1c000883510e6087414d8aa3058e30a416284ab036e231c48d805b020e30841f580d70ef205943628045024a0934069818d05320ea2003c00b000e0654047801b003a215400f818906be005a00fc01d10aa344434b88e30d0a1a1c0258d3c803b33cc151869719820472003c08f0036007402d800b060e000441d8951102e243c25d82d5119a041c2968007149621e43bc831f021d0076047801b00160c1c000801d1076254440b890f0b9a1ea416a84b50cee194c46684c5054e041c49081ff07d621e41ab829b058e02a43bc801700ba1b1439787f9031a007c0928a9f07be31dc0658212803b002c1838001004e0074011867718b227042e682208047002c011869d16760a8a011c4c50016009c00e83070002146c28584930546008c3d48c091a79008e32986690cda160c110401d90e608743d480a11752181c051400b8016008c00e808f0036016c013803280a30d2400b404b869a0012019c0330a362e3a019c0330d0a2eca019c699063a1a5a013c08f00360c1c00085db15460b1c5448c29098a269409780a900ba02340bb401d811e006c183855b003a002c43c85db058e30a407a852d119a24842d780c31959008e00e800b011e006c011810510f1008e005801d002e023c00d802303ea07bc0f98a890d0e00145c44023860e07ac011848500022e2c55189c110c2320c1074023860e023c00d85d918b22ddc53c835f047e054a00ec00b011e006c000883b103a0c1c5518c29003a1214055401d8002008a005c08f00360004005883b060e00744158223004720c402b80b2803b0c1c2d8855b0002023c00d80570432206c0f78c5909561314418847302ae13e4011848a8017005c047801b060e002c2ec8c590ce22ddc262865100b605e4106400b811e006c00b801d00022484013835f1096039c242890900162e2c4e0402783ea07bc0f98687000a0da2011c7690d2e25b45ad401d802e0fd4047801b0002079c623805b060e0074099802700460d241d180fb070207d40ff4027811e006c07481f711c600941bb83228047023c00d8133060e000442d819103ea07bc0c4807506750076623832507ea08bc01980e706be06441a38669018203ea000c02700021734612820100b60c1c16a86770ce202e425581c70ca60a9c0c285fb003a008c040817100b221e44668921102e243c5d585b3042214b41f584dd05061dd437a874d00a2166c311861f07ae0f741ba83bf0095016600085cd184a0c1c33b81c70ce2194c1538201030a17c40f084ab00b6046433d84f70d261f0c3e5876f13361e1c5a884f70cf614b45168543013e29bc1b28174804700042e686710ca6309418382a70cee071c16a8023073e021404181b902aa03541c940238002173461283070ce2194c1538201030a17ec31f81170745007616380a900ba18fc196813b1481000600082f5003a176c047801b184a2a8c16380230576071c0aa832d058e034c02e8063073e106408b84348047007455181c7058e30942ed800105ea008c1d4813b043e290405f4023803a2a8c0e382c7184a176c00082f5053a02fc14a401d984a000400e802700460184471809b0126248443c837700b2088c183409b92a2024e1a5801680c3009c026c22501be0b2c01e4023804e0004026802306ce0ddc11280fa809b00040138307003a) (ReplayFast.packedGroup 6 0xce2025c071087a10cc0588198802f060c0d081f8802300044ab4005800214bc21e805b000a00443188017084214940254017887a0004585801701f100fe00089290155004e00080128023013402d8001004e00fc31f8011026500fe31983790755001601f843d07160012026c05b0002255c026843d0bd62c2c1b280f8809b0144026817e80a3000414e806b0a5d0136053815c8097010c1d54045864e0c7c47c801f119500fe0c7800100b604d40224017804e016c000814912ad004e4858813129e247c43b80d9015500460848956800b00045854003800a1a1c34b80510006004c00b83ab07460604125803f0c7e101405e8010807f0a141448a4d0061005e00180050d0e014434c808509ce004c1d5803f09c6108400b8103013e002200bc003006a005c02d800901be012a01fc657046a045c01f800880270014343869909c6139c04281890006108400b80350496016c16382cb056e18bc026801300aa012a009c0130482198407280088027004c0ee8059044d013600286870d3201340424051800a1a1c00b8003006a092c02d80010d2e1a6404280a1002201441d8804d809a0022008c46d0c66004202cc15f0011004e13f81d4802327c4018400980ba238a002c0050012000c125827300b20042002c00504e62d8400940058d121a140098005002b238c1a3807c8013000c125801504e6002402cc4630c1a0464320809b0265012e000807d129e250443b80ab1212232a00ac0010f71000e00b811b015e005403e841700020a4c02d894f10ee000c163804b023a0e7c05683aa80970b1c02d8001128212e41e1818906be012c09283cc809706240f585f100962a2c1a38058802b02bc08d86870526000404480151152027403780d71072006c026810a813b1a3c04280c080df016c45484f900b600044a7801b03c602a42bf40158002016c00a809d00de250425c894f188e030c091883880df005404e800100dd0276042869c802b062400a80c9000225041e680e101d6021408280d302f900562f8805b0002253c4a083c30972311c00a809d1071049607583aa823709cc08d41238e460276546809d1195046e0008b0b0c1a0464688811b11c50476136875882370d3400d405991c6013402c80aa8233035434e411784960d6a087c107038a0cd2086c1ab001e034c19e40b592d62a4405a8208818b19940628338806f059c01b410782d600da082c169006d03fe12d803681f70db401b40f9871e00da07ac1a3006d01ce039803680ef01dc01b40f381e600da076c1b3006d03ae0d7803681d3147c01b40e781d600da03cc079006d038e28e803681ab148401b40d3829e00da068c161006d033e0a58036819b056c01b40cb829a00da020c3170081030e0f3817a803312c400c4033818e00ca060c001025902fe0008b3c800b1064002400f85ce003a017c2e1005d02f6136821e817300046a340b38002319a057c001123d02ae0008838815317c42fc869712ad029667a8036814705bc01b40a1856e0e8c1428299048d027e34482e107021fec5b084e4803f065c1da806a801b0464006801e81370d7c03e4091806e01f41a5809101f2238a049c36300f902461b18037069604dc471408d869601f2044c001123e16d44a740858a1e00da041c2e1051d0206286803680eb0d8c1a582a9006d01be070894080db016c031c36312ad012e00a87210e3e1dac4b6804b0af9016e02d8061871a2cea02cc00101e20c9402c405b84e6016a02ec34900f9016e0008c6703922c2a02cc20b197d015e01e833480a31024206815918d5013e0008876809719242b9848c809306a41d5404585f200da021c1b1006d006e0fa801a806f000442c4027804e01aa019cbb103560b9c0ed82fb01fe0672012c1210585007e0008d4e801b0d841a580011072238c0d781ed003e34dc01287b900ee059c0a7800d0012063c0f8402585d205340ef816700e601e401e80891615007e0f68d37157a012200ec09705c2069200dc1890d2e023c342800111f200144d040178002038a003c78f12d60e0c066810c8003000400e8007011e006c183801f1046012c0fb801706c6206a00fc001003a001c019801f004a2074296808f003608440b986f7194603ec074881b06ca0812012c08f003600740038001015e00ca00ec025011e006c183801f000e007400b836102660e8c1b3803703ce0c8c1b18843192e2bd201bc025002e001c01b8c2906c620f201bc08f00360c1c00f80070066005c1b08133075606340128037107a13f40274037811e006c18380070066005c1b081330756000401283a30302070405280850bb6034a012c08f0036001c019801706c203a40fb88e3006e2cac012401d860e007c02180510b66014c047801b05aa24144058007006614b45a786230c3e011400e8854808b0fac25f8193130201141f8405185aa30a4439404f897e21841f5810701221afc1ab40438086087400380330cf6007c047801b002e00dc027805106c612fc1fa8843107a0fac08382c7017e0d5c30e8cca80a3023c00d86770066007c1fa8001171603a4471811b011e006c3388653054e007c1fa8001058e296c05f80a900ba06b40d9806d1481013e01b8017000e00cc047801b118e0d8c595806e8087007c00082150086001c025c361002d011622c845d01da1dfa021c08f0036))) (q (q (ReplayFast.packedGroup 5 0x240748098800b0014008400b83b201cc0cc4005802a0014005807d0002013c032813300de029c00c80f501da003c018803d0172058c0698334803304cc0038019031e06d40d3807301a2015a00cc00700b60204585400b8022001403e834b11c6000411780150122038c04081330015003e07a80ed02da00f401881630152069a005cb0b017206d4007819d03d201dc1014005800a027a004c005002a2c440f98084800b02bc000817f001220e40028023002a01444858813001220e4465802d0009002604788f9002a01f41b1834b01d604c44714005800a009c04f40058002002c0048005007203ba005c0050012011441c400980fa002453b8015011e011c0de8130801300540048877011e02840234009802a01f40478047037a00144ee809711c60d240284005800200540478047000a0544471807d00fe005400480b2800b023c0238015016201c4002800b0031004e04a816c800b001400f88ca800b023c02380b1008600540988004800f028c082807900ee032c0698b0b001e1ee2002c839011e011c058804311c60ddc16c8013000a001c1b882a50739001e009800500920064013808f008e02c4021803f0042115c003401391c601240478047002a0174099801306e201ec32087a104961cbc3ff4013811e011c0588043002a04cc024822f003200fc00384570c7a1904009826b01f603e40954013804e0082003c839123e014c02e83c3011208bc409890b0026100c27f87510e961b140034049811e011c0588043002a012443b4019802a023c02380b10032014404d80ff00d61a6434381fa8033021c00a808f008e01f406e80b10086017417a80b7009202f46238a8d02f21c643b780bb1242006402f84ed167e0e6a05dc0ff00d602ec34c8687055502f60898878816f00540588957016703fc0e9401f811e007c02340b1802a023c0238111001101ee1b8863d0c821874156824a804f05fc03e807b004e019203dc015000201ea007c68b001d01ee4ab807b0ca202dc0f281d2814f039c053406f80de073c346868b00f22c2a057c0010159021606a8084815b006c4ab40ab8062058c19a401b8036005603e835f0029027e0008940802b01f400a83610021005600a8689013d02a60668334814f03cc3dc40199076205c00c88cc814306a40924085810a1f0204fc697017e0214059409d902601f446580191281026e02888cc810f04e441d404b80e6028c01b80d301960ebc0e8804b0356021a04ac0cf021d01c6021813080df0b9c086401981ba00645e1406b81fe1a7202ec001129d016e07180790145016607280cf0061014604a80f501da05b40a0404d819e) (ReplayFast.packedGroup 4 0x7346a38b0b01f601e408380130056001a00ac52f002a00b400e801f91c602344ab401580fa14bc01689570696238c1c081cd05c200e4013891f1072014c11780f1002e0f344a084b909ee01540188363007e351c585800f00f2013c3738703024e03f41668313040e0054010843700a2050a00ac01f002a16b468f400587020b840e58731009a0164065816d0096001407b402f803a0192013c95700fa0d8402d865b00ca00b402a8031010600bc6a380271615016e016807d00b614bc1a588e3070200c402a80170189016e17080648057066401580cb01ed00fe1708381014900b6016805b007e018408a405b92ae01f403a852e80af00fc07f869880a3032c08340238022008a016c02d0a5e01f4028800d12ad01464ab8017128213dc04e8838805303b407a803d0155008e01180290331005e1838017005b000c297401782fe255c00b836100f900960078130802f01f44ab8025008a00b40188011003e019c1a5836311c6039c0078018800b005c002404f816a0012019c0330009009601280048093060c002404781b60012022c0c7000900fe08f8004806b00d40024031842e0012016c1c30009009e150800480470404002402187b6001200fc583000900562c480048023048400240098ba20016000807d015a0d8c0bf8005002a)) (q (ReplayFast.packedGroup 3 0x1b402b807512ad000e00d895700fa0d844ab807d001a000c09980110026001c48f84b912ae13dc03e848506c60d2c4718009001e002c1c082e1007e07345858079000a06640d3865106660124022803b006e25cc3dc400b800620e4003891f10ee014c007807d090a0f3446583a10082002c01e4009800e0b1c00440138252004c4ab807d12820d840328011001e00cc05380188013011c00480228027018c03e4007806a00044ab80930002007c04580071a8e0092003c0d3005204c2001c3070a5e000c4ab807d06c214bc4ab807d005a00bc016807d12ae01a403e895706c6255c00b807d005a00540328043007e) (ReplayFast.packedGroup 0 0x5fc000800300fa))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h30 h43 h56 h58 h60 h63 h64 h90 h92 h120 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z911 u90 90),Z1843,Z2784⟩,⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u43 Z497 43),Z4086,(R u43 Z497 43),(R u43 Z497 43)⟩,(R Z1366 u59 59),Z2348,Z3508⟩,⟨(R u71 Z739 71),Z1580,Z2579,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3942 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,(R u101 Z1901 101),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z344 7),(R Z4021 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1183,(R u43 Z2185 43),(R u63 Z3226 63)⟩,⟨⟨Z552,Z4112,Z552,Z552⟩,Z1405,Z2375,Z3569⟩,⟨Z785,(R (R Z1653 u92 92) u94 94),Z2641,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3962 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z996,(R u101 Z1941 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4040,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1223 120),Z2261,Z3335⟩,⟨⟨(R Z595 u92 92),(R Z4137 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u30 Z1502 30),(R Z2456 u64 64),Z3632⟩,⟨Z806,Z1724,(R u120 Z2678 120),Z3868⟩⟩,⟨⟨⟨Z183,Z3982,Z183,Z183⟩,(R Z1073 u69 69),(R Z2035 u56 56),(R u121 Z2943 121)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3415⟩,⟨Z687,(R u30 Z1518 30),(R u57 Z2499 57),Z3696⟩,⟨Z875,Z1760,Z2697,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,Z1865,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),(R Z2138 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u43 Z509 43),Z4094,(R u43 Z509 43),(R u43 Z509 43)⟩,(R Z1388 u92 92),Z2359,Z3514⟩,⟨(R u71 Z749 71),Z1585,(R Z2592 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z367 71),(R Z4025 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,(R (R u43 Z2195 43) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z571,Z4119,Z571,Z571⟩,Z1447,(R u43 Z2383 43),Z3575⟩,⟨Z791,(R (R Z1657 u92 92) u128 128),Z2645,Z3823⟩⟩,⟨⟨⟨Z156,Z3967,Z156,Z156⟩,(R Z1018 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,(R u120 Z1227 120),Z2265,Z3351⟩,⟨⟨Z605,(R Z4150 u60 60),Z605,Z605⟩,(R u30 Z1506 30),Z2474,Z3652⟩,⟨(R u1 Z827 1),Z1729,Z2682,Z3876⟩⟩,⟨⟨⟨Z187,Z3987,Z187,Z187⟩,Z1105,(R u120 Z2054 120),(R u121 Z3029 121)⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3434⟩,⟨(R Z701 u94 94),(R u63 Z1557 63),(R u121 Z2523 121),Z3712⟩,⟨Z880,Z1765,Z2722,(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z332 71),Z4011,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),Z2145,(R u30 Z3178 30)⟩,⟨⟨Z525,Z4100,Z525,Z525⟩,(R Z1392 u92 92),Z2367,Z3546⟩,⟨Z770,(R Z1604 u127 127),Z2606,Z3780⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,Z972,(R u101 Z1932 101),(R u120 Z2898 120)⟩,⟨⟨Z386,(R (R Z4031 u60 60) u90 90),Z386,Z386⟩,(R u120 Z1212 120),(R u43 Z2227 43),Z3319⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,Z1490,(R u63 Z2392 63),Z3610⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),Z2651,Z3833⟩⟩,⟨⟨⟨Z160,Z3971,Z160,Z160⟩,Z1041,(R u101 (R u71 Z1997 71) 101),(R u121 Z2935 121)⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,(R u57 Z1239 57),Z2269,Z3359⟩,⟨⟨(R Z647 u69 69),Z4156,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1510 30),(R Z2484 u128 128),Z3660⟩,⟨(R u65 Z847 65),Z1751,(R u120 Z2686 120),Z3881⟩⟩,⟨⟨⟨Z285,Z3992,Z285,Z285⟩,Z1114,Z2059,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z481,Z4070,Z481,Z481⟩,(R u30 Z1305 30),Z2332,Z3469⟩,⟨Z705,(R u63 Z1563 63),Z2541,Z3718⟩,⟨Z887,Z1814,Z2753,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3936,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u101 Z1892 101),Z2799⟩,⟨⟨(R u7 Z340 7),(R Z4017 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R Z2166 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,Z1397,Z2371,Z3563⟩,⟨Z777,(R u30 Z1608 30),(R Z2618 u59 59),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z992,(R u101 Z1937 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4036,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,Z2234,Z3325⟩,⟨⟨Z585,Z4129,Z585,Z585⟩,(R Z1496 u94 94),(R (R Z2434 u107 107) u127 127),Z3616⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z3841⟩⟩,⟨⟨⟨Z164,(R Z3977 u60 60),Z164,Z164⟩,Z1058,Z2022,(R u121 Z2939 121)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R u57 Z1248 57),(R Z2273 u107 107),Z3386⟩,⟨Z679,(R u30 Z1514 30),Z2488,Z3666⟩,⟨Z864,Z1756,(R u120 Z2690 120),Z3885⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,(R Z1126 u94 94),(R u57 (R u43 Z2076 43) 57),Z3105⟩,⟨⟨(R Z491 u90 90),(R Z4076 u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1349,Z2342,Z3495⟩,⟨(R u7 Z722 7),(R u63 Z1568 63),(R Z2563 u58 58),Z3724⟩,⟨Z902,Z1822,Z2771,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z914 u90 90),Z1844,Z2786⟩,⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R Z2112 u107 107),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,Z1384,Z2353,Z3509⟩,⟨(R u71 Z742 71),Z1581,(R Z2588 u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z362 71),(R Z4022 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,(R (R u43 Z2191 43) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z558,Z4114,Z558,Z558⟩,Z1406,Z2376,Z3570⟩,⟨Z787,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2642,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,Z1957,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z428 65),Z4041,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u120 Z1224 120),Z2262,Z3337⟩,⟨⟨(R Z596 u92 92),Z4138,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u30 Z1503 30),(R Z2458 u64 64),Z3644⟩,⟨Z809,Z1726,(R u120 Z2679 120),Z3873⟩⟩,⟨⟨⟨Z184,Z3983,Z184,Z184⟩,(R Z1075 u69 69),(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨⟨Z460,(R Z4062 u60 60),Z460,Z460⟩,(R u121 Z1276 121),(R u101 Z2307 101),Z3427⟩,⟨Z691,(R u30 Z1519 30),(R u57 Z2503 57),Z3707⟩,⟨Z877,Z1761,Z2700,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,Z1868,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1158 71),(R Z2140 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R u43 Z512 43),(R Z4097 u60 60),(R u43 Z512 43),(R u43 Z512 43)⟩,(R Z1389 u92 92),Z2361,Z3515⟩,⟨(R u71 Z751 71),Z1590,(R Z2593 u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,(R u37 Z1908 37),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z368 71),(R Z4027 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u56 56),Z2223,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z572,Z4120,Z572,Z572⟩,Z1487,(R u63 Z2385 63),Z3577⟩,⟨Z794,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2646,Z3824⟩⟩,⟨⟨⟨Z157,Z3968,Z157,Z157⟩,(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z443,(R Z4047 u60 60),Z443,Z443⟩,(R u120 Z1228 120),Z2266,Z3352⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R u30 Z1507 30),Z2476,Z3653⟩,⟨Z833,Z1732,Z2683,Z3878⟩⟩,⟨⟨⟨Z188,Z3988,Z188,Z188⟩,Z1106,Z2055,(R u121 Z3040 121)⟩,⟨⟨Z473,Z4067,Z473,Z473⟩,(R u30 Z1293 30),Z2325,Z3436⟩,⟨(R Z702 u94 94),Z1559,(R u121 Z2525 121),Z3713⟩,⟨Z882,(R u43 Z1773 43),(R u101 Z2729 101),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3933 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R u101 Z1889 101),Z2796⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4012,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),Z2154,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z531,Z4103,Z531,Z531⟩,Z1393,Z2368,Z3547⟩,⟨Z771,(R Z1605 u127 127),Z2613,Z3782⟩⟩,⟨⟨⟨Z88,Z3953,Z88,Z88⟩,Z973,(R u101 Z1933 101),(R u120 Z2901 120)⟩,⟨⟨Z387,(R Z4032 u90 90),Z387,Z387⟩,Z1213,(R u43 Z2228 43),Z3321⟩,⟨⟨Z577,(R Z4126 u60 60),Z577,Z577⟩,Z1493,(R u63 (R u43 Z2394 43) 63),Z3613⟩,⟨Z798,(R u37 (R u1 Z1678 1) 37),Z2657,Z3835⟩⟩,⟨⟨⟨Z161,Z3973,Z161,Z161⟩,(R Z1047 u5 5),(R u101 (R u71 Z1999 71) 101),(R u121 Z2936 121)⟩,⟨⟨Z451,Z4052,Z451,Z451⟩,(R u57 Z1242 57),(R Z2270 u107 107),Z3382⟩,⟨⟨Z652,(R Z4159 u60 60),Z652,Z652⟩,(R u30 Z1511 30),(R Z2485 u128 128),Z3661⟩,⟨(R u65 Z849 65),Z1753,Z2687,Z3882⟩⟩,⟨⟨⟨Z287,Z3993,Z287,Z287⟩,Z1121,(R u57 (R u43 Z2067 43) 57),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,(R Z1312 u58 58),Z2335,Z3477⟩,⟨(R u7 Z710 7),Z1564,Z2544,Z3719⟩,⟨Z891,(R Z1817 u107 107),Z2758,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u101 Z1895 101),Z2804⟩,⟨⟨(R u7 Z341 7),(R Z4018 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),(R Z2167 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,Z1399,Z2372,Z3564⟩,⟨Z778,(R u30 Z1609 30),(R Z2619 u59 59),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z993,(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z418 65),Z4037,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,Z2236,Z3327⟩,⟨⟨Z590,Z4133,Z590,Z590⟩,(R Z1497 u94 94),Z2435,Z3618⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2675,Z3854⟩⟩,⟨⟨⟨Z179,Z3978,Z179,Z179⟩,Z1060,Z2026,(R u121 Z2940 121)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R u57 Z1250 57),(R Z2274 u107 107),Z3388⟩,⟨Z680,(R u30 Z1515 30),(R u57 Z2490 57),Z3670⟩,⟨Z866,Z1757,(R u120 Z2691 120),Z3886⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3999 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1127 u94 94),(R u57 (R u43 Z2080 43) 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z492 u90 90),Z4077,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1363 u59 59),Z2343,Z3500⟩,⟨(R u7 Z723 7),(R u63 Z1571 63),(R Z2565 u58 58),Z3746⟩,⟨Z903,Z1831,(R u120 Z2780 120),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z915 u90 90),Z1851,Z2788⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),Z2117,(R u121 Z3136 121)⟩,⟨⟨(R u43 Z500 43),Z4091,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1385,Z2356,Z3510⟩,⟨(R u71 Z745 71),Z1582,(R Z2589 u122 122),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,Z961,Z1905,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z365 71),(R Z4023 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1193,(R (R u43 Z2193 43) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z569,Z4115,Z569,Z569⟩,Z1408,Z2380,Z3572⟩,⟨Z788,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2643,Z3801⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z1012,Z1958,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z431 65),Z4043,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1225,Z2263,Z3339⟩,⟨⟨(R Z597 u92 92),Z4147,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1504 30),(R Z2460 u64 64),Z3645⟩,⟨Z811,Z1727,(R u120 Z2680 120),Z3874⟩⟩,⟨⟨⟨Z185,Z3984,Z185,Z185⟩,Z1076,(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3432⟩,⟨Z696,(R u30 Z1520 30),(R u121 Z2516 121),Z3708⟩,⟨Z878,Z1762,(R u37 Z2703 37),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1869,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),(R Z2141 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z514,(R Z4098 u60 60),Z514,Z514⟩,(R Z1390 u92 92),Z2362,Z3519⟩,⟨Z758,Z1591,Z2594,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3949,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z369 71),(R Z4028 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,(R u43 Z2224 43),Z3317⟩,⟨⟨Z573,Z4121,Z573,Z573⟩,Z1488,(R u63 (R u43 Z2388 43) 63),Z3578⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2647,Z3825⟩⟩,⟨⟨⟨Z158,Z3969,Z158,Z158⟩,(R Z1021 u92 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z444,Z4048,Z444,Z444⟩,Z1229,Z2267,Z3353⟩,⟨⟨Z631,Z4153,Z631,Z631⟩,(R u30 Z1508 30),Z2479,Z3656⟩,⟨(R u65 Z840 65),Z1735,(R u120 Z2684 120),Z3879⟩⟩,⟨⟨⟨Z189,Z3989,Z189,Z189⟩,Z1108,(R u120 Z2056 120),Z3086⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,(R u30 Z1300 30),Z2329,Z3437⟩,⟨(R Z703 u94 94),(R u63 Z1560 63),(R u121 Z2529 121),Z3715⟩,⟨Z884,Z1788,(R u101 Z2736 101),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3934 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z938,(R u101 Z1890 101),Z2797⟩,⟨⟨Z334,(R Z4014 u60 60),Z334,Z334⟩,(R u71 Z1169 71),Z2161,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z541 u107 107),Z4104,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1395,Z2369,Z3550⟩,⟨Z774,Z1606,(R Z2615 u59 59),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z976,(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1215 120),(R u43 Z2230 43),Z3322⟩,⟨⟨Z579,(R Z4127 u60 60),Z579,Z579⟩,(R Z1494 u94 94),(R u63 (R u43 Z2401 43) 63),Z3614⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),Z2663,Z3837⟩⟩,⟨⟨⟨Z162,Z3974,Z162,Z162⟩,Z1051,(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u57 Z1244 57),(R Z2271 u107 107),Z3384⟩,⟨⟨(R u30 Z664 30),Z4160,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1512 30),(R Z2486 u128 128),Z3663⟩,⟨(R u65 Z851 65),Z1754,Z2688,Z3883⟩⟩,⟨⟨⟨Z289,Z3994,Z289,Z289⟩,(R Z1123 u94 94),(R u57 Z2070 57),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z489 u90 90),Z4073,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1341,Z2340,Z3486⟩,⟨(R u7 Z713 7),Z1565,Z2551,Z3721⟩,⟨Z894,Z1818,Z2760,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,(R u101 Z1896 101),Z2806⟩,⟨⟨(R u7 Z342 7),(R Z4019 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),(R Z2168 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z548,Z4109,Z548,Z548⟩,Z1400,Z2373,Z3566⟩,⟨Z779,(R u30 Z1620 30),Z2637,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z994,(R u101 Z1939 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4038,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1221 120),Z2238,Z3328⟩,⟨⟨(R Z593 u92 92),Z4134,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1498 u94 94),Z2437,Z3619⟩,⟨Z803,Z1712,Z2676,Z3861⟩⟩,⟨⟨⟨Z181,Z3980,Z181,Z181⟩,Z1064,Z2029,(R u121 Z2941 121)⟩,⟨⟨Z456,Z4058,Z456,Z456⟩,(R u57 Z1251 57),Z2276,Z3390⟩,⟨Z682,(R u30 Z1516 30),(R u57 Z2493 57),Z3689⟩,⟨Z868,Z1758,(R u120 Z2692 120),Z3896⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4000,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1128 u94 94),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,(R Z1364 u59 59),Z2345,Z3503⟩,⟨(R u71 Z733 71),(R u63 Z1572 63),(R Z2566 u58 58),Z3756⟩,⟨Z906,Z1839,(R u120 Z2781 120),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,Z1862,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z322 71),Z4005,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1148 7),Z2126,(R u121 Z3137 121)⟩,⟨⟨(R u43 Z503 43),Z4092,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1386,Z2358,Z3512⟩,⟨(R u71 Z748 71),Z1584,(R Z2591 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3945,(R u65 Z67 65),(R u65 Z67 65)⟩,Z964,(R u37 Z1906 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z366 71),(R Z4024 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1194,(R (R u43 Z2194 43) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z570,Z4118,Z570,Z570⟩,Z1411,Z2382,Z3574⟩,⟨Z790,(R (R Z1656 u94 94) u128 128),Z2644,Z3820⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,(R Z1017 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z436,Z4044,Z436,Z436⟩,(R u120 Z1226 120),Z2264,Z3341⟩,⟨⟨(R Z598 u92 92),Z4148,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u30 Z1505 30),(R Z2461 u64 64),Z3651⟩,⟨(R u1 Z814 1),Z1728,Z2681,Z3875⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,Z1103,(R u120 Z2053 120),(R u121 Z3027 121)⟩,⟨⟨Z467,Z4065,Z467,Z467⟩,(R u121 Z1279 121),(R u101 Z2311 101),Z3433⟩,⟨(R Z699 u94 94),Z1553,(R u121 Z2519 121),Z3710⟩,⟨Z879,Z1763,(R u37 Z2716 37),(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1870,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z331 71),Z4010,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1163 71),(R Z2143 u58 58),Z3158⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,(R Z1391 u92 92),Z2365,Z3545⟩,⟨Z768,(R Z1603 u127 127),Z2601,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z370 71),(R Z4029 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,(R u43 Z2225 43),Z3318⟩,⟨⟨Z574,Z4122,Z574,Z574⟩,Z1489,(R u43 Z2389 43),Z3579⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z2650,Z3830⟩⟩,⟨⟨⟨Z159,Z3970,Z159,Z159⟩,(R Z1022 u92 92),(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z446,Z4050,Z446,Z446⟩,Z1235,Z2268,Z3357⟩,⟨⟨Z635,(R Z4155 u60 60),Z635,Z635⟩,(R u30 Z1509 30),(R Z2482 u128 128),Z3658⟩,⟨(R u65 Z843 65),Z1750,(R u120 Z2685 120),Z3880⟩⟩,⟨⟨⟨Z190,Z3990,Z190,Z190⟩,Z1109,(R u120 Z2057 120),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z479,Z4069,Z479,Z479⟩,Z1302,Z2330,Z3439⟩,⟨(R Z704 u94 94),(R u63 Z1562 63),(R u121 Z2532 121),Z3716⟩,⟨Z885,(R Z1813 u107 107),Z2748,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3935,Z35,Z35⟩,Z940,(R u101 Z1891 101),Z2798⟩,⟨⟨(R u7 Z339 7),Z4015,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R Z2164 u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z545 u107 107),Z4105,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1396,Z2370,Z3551⟩,⟨Z776,(R u30 Z1607 30),(R Z2616 u59 59),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z991,(R u101 Z1936 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z410,Z4035,Z410,Z410⟩,(R u120 Z1217 120),(R u43 Z2232 43),Z3324⟩,⟨⟨Z581,Z4128,Z581,Z581⟩,(R Z1495 u94 94),(R (R Z2433 u107 107) u127 127),Z3615⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R (R Z2668 u56 56) u60 60),Z3840⟩⟩,⟨⟨⟨Z163,Z3975,Z163,Z163⟩,Z1054,Z2011,(R u121 Z2938 121)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R u57 Z1245 57),(R Z2272 u107 107),Z3385⟩,⟨⟨(R u30 Z671 30),(R Z4165 u60 60),(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1513 30),(R Z2487 u128 128),Z3665⟩,⟨Z859,Z1755,Z2689,Z3884⟩⟩,⟨⟨⟨Z290,(R Z3996 u60 60),Z290,Z290⟩,(R Z1124 u94 94),(R u57 Z2074 57),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z490 u90 90),Z4074,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1347,Z2341,Z3488⟩,⟨(R u7 Z714 7),(R u63 Z1566 63),(R Z2562 u58 58),Z3722⟩,⟨Z897,Z1819,Z2770,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,(R u101 Z1898 101),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z343 7),(R Z4020 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R Z2169 u122 122),(R u63 Z3225 63)⟩,⟨⟨Z549,(R Z4111 u60 60),Z549,Z549⟩,Z1402,Z2374,Z3568⟩,⟨Z782,(R Z1631 u64 64),Z2639,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z995,(R u101 Z1940 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4039,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1222,Z2241,Z3333⟩,⟨⟨Z594,Z4135,Z594,Z594⟩,(R u30 Z1501 30),Z2439,Z3620⟩,⟨Z804,Z1723,Z2677,Z3866⟩⟩,⟨⟨⟨Z182,(R Z3981 u90 90),Z182,Z182⟩,(R Z1072 u69 69),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z458,Z4059,Z458,Z458⟩,(R u57 Z1253 57),(R u37 Z2278 37),Z3403⟩,⟨Z683,(R u30 Z1517 30),(R u57 Z2497 57),Z3691⟩,⟨Z873,Z1759,Z2693,Z3898⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,(R Z1365 u59 59),Z2346,Z3505⟩,⟨(R u71 Z736 71),Z1574,(R Z2567 u58 58),Z3758⟩,⟨Z909,Z1842,(R u120 Z2783 120),Z3918⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
