import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1695949) (lf 16913031292) (lf 1106053)) (node (lf 1728659) (lf 140202699579551) (lf 1728659) (lf 1728659)) (node (lf 106113677910169) (lf 7382859856) (lf 106113677910169) (lf 106113677910169)) (node (lf 3288719401) (lf 94568469331996) (lf 3288719401) (lf 3288719401))) (node (node (lf 1630343) (lf 1958095) (lf 16912449615) (lf 1630343)) (node (lf 2147688470) (lf 893029) (lf 2147688470) (lf 2147688470)) (node (lf 827433) (lf 2072701) (lf 827433) (lf 827433)) (node (lf 106114751766673) (lf 13087604776) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 110512261243017) (lf 122610110882003) (lf 138553901154406) (lf 110512261243017)) (node (lf 119857371906194) (lf 128108608659625) (lf 119857371906194) (lf 119857371906194)) (node (lf 26940786663433) (lf 16913268928) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956063) (lf 123156845821996) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 1695903) (lf 8389402715) (lf 1695903) (lf 1695903)) (node (lf 53328528793625) (lf 130307900350637) (lf 53328528793625) (lf 53328528793625)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (node (lf 56630687899719) (lf 109964048269376) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1204359) (lf 1794243) (lf 117661166649416) (lf 1204359)) (node (lf 85771907383428) (lf 6510338129) (lf 85771907383428) (lf 85771907383428)) (node (lf 106113677893785) (lf 2023669) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362477613) (lf 109961632350236) (lf 4362477613) (lf 4362477613))) (node (node (lf 40134926082057) (lf 432390099683573776) (lf 123159664394326) (lf 40134926082057)) (node (lf 119307280507029) (lf 134156258181349) (lf 119307280507029) (lf 119307280507029)) (node (lf 56628003282983) (lf 8523726942) (lf 56628003282983) (lf 56628003282983)) (node (lf 864788446912512144) (lf 117659019165736) (lf 864788446912512144) (lf 864788446912512144))) (node (node (lf 95118293082253) (lf 9076770979996205891734) (lf 95118293082253) (lf 95118293082253)) (node (lf 2214846487) (lf 1925227) (lf 2214846487) (lf 2214846487)) (node (lf 828759099802173576) (lf 11543830572) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 35738356162593) (lf 139649520484396) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 2214731785) (lf 794653) (lf 2214731785) (lf 2214731785)) (node (lf 53328528777241) (lf 130307497500845) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228259887) (lf 12215058456) (lf 4228259887) (lf 4228259887)) (node (lf 127008023060679) (lf 123158187999296) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1597603) (lf 1695823) (lf 14362001487) (lf 1597603)) (node (lf 100615582834835) (lf 53332622835744) (lf 100615582834835) (lf 100615582834835)) (node (lf 123708011454621) (lf 135256306630866) (lf 123708011454621) (lf 123708011454621)) (node (lf 3288670225) (lf 123155772080156) (lf 3288670225) (lf 3288670225))) (node (node (lf 84122371432581) (lf 123709085524113) (lf 139652339056726) (lf 84122371432581)) (node (lf 7969714099905612644488) (lf 7382818854) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 140204243271902) (lf 100617059377319) (lf 100617059377319)) (node (lf 1107986675685179542) (lf 138549740404776) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 385041) (lf 123709622395033) (lf 385041) (lf 385041)) (node (lf 6375596055) (lf 1941613) (lf 6375596055) (lf 6375596055)) (node (lf 1433773) (lf 13422878792) (lf 1433773) (lf 1433773)) (node (lf 12953460897) (lf 1491023) (lf 12953460897) (lf 12953460897))) (node (node (lf 5436088337) (lf 1826911) (lf 5436088337) (lf 5436088337)) (node (lf 53328528744465) (lf 8523735143) (lf 53328528744465) (lf 53328528744465)) (node (lf 1450159) (lf 10201194520) (lf 1450159) (lf 1450159)) (node (lf 5436416009) (lf 139650862661696) (lf 5436416009) (lf 5436416009)))) (node (node (node (lf 81373256810629) (lf 909391) (lf 15301640271) (lf 81373256810629)) (node (lf 118209782145171) (lf 1013431976446263456) (lf 118209782145171) (lf 118209782145171)) (node (lf 123708011454609) (lf 17114783927) (lf 123708011454609) (lf 123708011454609)) (node (lf 106114751783085) (lf 139648446742556) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 110512261111941) (lf 1761367) (lf 139653010145376) (lf 110512261111941)) (node (lf 1286291) (lf 9076870068535266394278) (lf 1286291) (lf 1286291)) (node (lf 127005875364007) (lf 16980385985) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717107875993) (lf 13087637548) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 42884040736784) (lf 778331) (lf 42884040736784) (lf 42884040736784)) (node (lf 1826975) (lf 8389501029) (lf 1826975) (lf 1826975)) (node (lf 1417261) (lf 15033491552) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 15436529766) (lf 1859779) (lf 1859779))) (node (node (lf 7674638256168252833928) (lf 69825364451415) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3542063110672340975632) (lf 1076488969238724782) (lf 3542063110672340975632) (lf 3542063110672340975632)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (node (lf 1044949476249747592) (lf 14362894422) (lf 1044949476249747592) (lf 1044949476249747592))))) (node (node (node (node (lf 1204357) (lf 1679555) (lf 17047249022) (lf 1204357)) (node (lf 86321931657363) (lf 8265145767599913156766) (lf 86321931657363) (lf 86321931657363)) (node (lf 123705863954585) (lf 7382859824) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362477615) (lf 12215091228) (lf 4362477615) (lf 4362477615))) (node (node (lf 1122313) (lf 6510223433) (lf 16913129596) (lf 1122313)) (node (lf 1677901832) (lf 129757943210210) (lf 1677901832) (lf 1677901832)) (node (lf 827437) (lf 1024108) (lf 827437) (lf 827437)) (node (lf 106114751733905) (lf 109962437656616) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1879179277) (lf 122609976631447) (lf 139653412798566) (lf 1879179277)) (node (lf 1286173) (lf 128108608430249) (lf 1286173) (lf 1286173)) (node (lf 26391030841352) (lf 10201653272) (lf 26391030841352) (lf 26391030841352)) (node (lf 35188600324126) (lf 125355869110316) (lf 35188600324126) (lf 35188600324126))) (node (node (lf 1695919) (lf 1024091) (lf 1695919) (lf 1695919)) (node (lf 53330676293663) (lf 139104127639725) (lf 53330676293663) (lf 53330676293663)) (node (lf 15906218125) (lf 85772107743256) (lf 15906218125) (lf 15906218125)) (node (lf 47284235075655) (lf 12885549120) (lf 47284235075655) (lf 47284235075655)))) (node (node (node (lf 1335431) (lf 1053962173398220994) (lf 123158724870216) (lf 1335431)) (node (lf 1237015) (lf 6510338081) (lf 1237015) (lf 1237015)) (node (lf 123705863938201) (lf 2007267) (lf 123705863938201) (lf 123705863938201)) (node (lf 3288702993) (lf 10469629980) (lf 3288702993) (lf 3288702993))) (node (node (lf 21991843299337) (lf 123709085556937) (lf 125358687682646) (lf 21991843299337)) (node (lf 88520954929289) (lf 1892455) (lf 88520954929289) (lf 88520954929289)) (node (lf 3087335463) (lf 8523726910) (lf 3087335463) (lf 3087335463)) (node (lf 101167352037526) (lf 123156577386536) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 112711552868493) (lf 9076798002144061472918) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228128799) (lf 7382859883) (lf 4228128799) (lf 4228128799)) (node (lf 1044936279962468488) (lf 1491079) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4362584112) (lf 12886392896) (lf 4362584112) (lf 4362584112))) (node (node (lf 3288473609) (lf 8389402653) (lf 3288473609) (lf 3288473609)) (node (lf 35736342732817) (lf 139104127393965) (lf 35736342732817) (lf 35736342732817)) (node (lf 4228243495) (lf 105563317338136) (lf 4228243495) (lf 4228243495)) (node (lf 7896134315035445444742) (lf 125357211287616) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 873787397950718084) (lf 663631) (lf 14362992726) (lf 873787397950718084)) (node (lf 118207768879251) (lf 15101321433) (lf 118207768879251) (lf 118207768879251)) (node (lf 106113677861009) (lf 16980549861) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362477585) (lf 125354795368476) (lf 4362477585) (lf 4362477585))) (node (node (lf 92918464454789) (lf 14698602707) (lf 125359358771296) (lf 92918464454789)) (node (lf 7969822190145161576584) (lf 6912786470) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 17114833121) (lf 127005338443943) (lf 127005338443943)) (node (lf 135252212498582) (lf 139649252048936) (lf 135252212498582) (lf 135252212498582))) (node (node (lf 647185) (lf 123159866687688) (lf 647185) (lf 647185)) (node (lf 6375858207) (lf 7315742821) (lf 6375858207) (lf 6375858207)) (node (lf 1417379) (lf 1105999) (lf 1417379) (lf 1417379)) (node (lf 106115221553312) (lf 1695926) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 5436219409) (lf 69825498701911) (lf 5436219409) (lf 5436219409)) (node (lf 53330676293657) (lf 7449927727) (lf 53330676293657) (lf 53330676293657)) (node (lf 11879702695) (lf 13892780056) (lf 11879702695) (lf 11879702695)) (node (lf 43985364631560) (lf 13423370312) (lf 43985364631560) (lf 43985364631560)))) (node (node (node (lf 1122439) (lf 1712335) (lf 15302516836) (lf 1122439)) (node (lf 118209782210711) (lf 15504023779) (lf 118209782210711) (lf 118209782210711)) (node (lf 1368227) (lf 16577781975) (lf 1368227) (lf 1368227)) (node (lf 106114751783081) (lf 94569274638376) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 6308945990) (lf 126459138850916) (lf 92919001391241)) (node (lf 1794205) (lf 9076843046387410583718) (lf 1794205) (lf 1794205)) (node (lf 8486285992611741450374) (lf 17047716064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288604825) (lf 11543371820) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1302673) (lf 1827035) (lf 1302673) (lf 1302673)) (node (lf 1318945) (lf 7315693613) (lf 1318945) (lf 1318945)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (node (lf 827465) (lf 16912924796) (lf 827465) (lf 827465))) (node (node (lf 10134659219) (lf 69825364418591) (lf 10134659219) (lf 10134659219)) (node (lf 88521357631641) (lf 1144045712696787118) (lf 88521357631641) (lf 88521357631641)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (node (lf 1044953874296258696) (lf 15033983072) (lf 1044953874296258696) (lf 1044953874296258696))))) (node (node (node (node (lf 1335429) (lf 1794255) (lf 13422420040) (lf 1335429)) (node (lf 86321931657349) (lf 9371950412022486253726) (lf 86321931657349) (lf 86321931657349)) (node (lf 123708011454623) (lf 7382630448) (lf 123708011454623) (lf 123708011454623)) (node (lf 3288703017) (lf 105563585773596) (lf 3288703017) (lf 3288703017))) (node (node (lf 22541666230281) (lf 5436416017) (lf 17046683727) (lf 22541666230281)) (node (lf 17593863946248) (lf 134155989721314) (lf 17593863946248) (lf 17593863946248)) (node (lf 6711246888) (lf 16980541676) (lf 6711246888) (lf 6711246888)) (node (lf 797232803100295312) (lf 11274936360) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 86321394720901) (lf 9076798002144061571270) (lf 139654889193596) (lf 86321394720901)) (node (lf 10805813397) (lf 128108474212521) (lf 10805813397) (lf 10805813397)) (node (lf 97318121824393) (lf 10470088732) (lf 97318121824393) (lf 97318121824393)) (node (lf 69273460785182) (lf 126455380754476) (lf 69273460785182) (lf 69273460785182))) (node (node (lf 927837191354318982) (lf 745501) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 18143888220177) (lf 139104127590605) (lf 18143888220177) (lf 18143888220177)) (node (lf 129754184654988) (lf 92369177608216) (lf 129754184654988) (lf 129754184654988)) (node (lf 56080328097863) (lf 13893107776) (lf 56080328097863) (lf 56080328097863)))) (node (node (node (lf 1335443) (lf 15906513101) (lf 138551887888456) (lf 1335443)) (node (lf 2013462551) (lf 53332689952801) (lf 2013462551) (lf 2013462551)) (node (lf 106113677893777) (lf 2007251) (lf 106113677893777) (lf 106113677893777)) (node (lf 35737416572945) (lf 13892812828) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 39584029343753) (lf 114912724066449) (lf 126458199326806) (lf 39584029343753)) (node (lf 119307817394327) (lf 61029808136231) (lf 119307817394327) (lf 119307817394327)) (node (lf 6845480999) (lf 8523595838) (lf 6845480999) (lf 6845480999)) (node (lf 135252279746726) (lf 125355600674856) (lf 135252279746726) (lf 135252279746726))) (node (node (lf 95118293049477) (lf 123709622509721) (lf 95118293049477) (lf 95118293049477)) (node (lf 6375612447) (lf 1941739) (lf 6375612447) (lf 6375612447)) (node (lf 8560118009301034123400) (lf 12886007872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4362584096) (lf 1597622) (lf 4362584096) (lf 4362584096))) (node (node (lf 5435957257) (lf 1024029) (lf 5435957257) (lf 5435957257)) (node (lf 53328528777233) (lf 1957999) (lf 53328528777233) (lf 53328528777233)) (node (lf 7449468967) (lf 13087473688) (lf 7449468967) (lf 7449468967)) (node (lf 8486466157489704943750) (lf 126456722931776) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 10000343173) (lf 647239) (lf 15033172047) (lf 10000343173)) (node (lf 100615985504407) (lf 15101321425) (lf 100615985504407) (lf 100615985504407)) (node (lf 123705863905425) (lf 17114783975) (lf 123705863905425) (lf 123705863905425)) (node (lf 2361403943108284317712) (lf 126454307012636) (lf 2361403943108284317712) (lf 2361403943108284317712))) (node (node (lf 110510650499205) (lf 14430134419) (lf 126458870415456) (lf 110510650499205)) (node (lf 7969822190145161560200) (lf 60480052314150) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 17114833089) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115288719529) (lf 12215222316) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 647199) (lf 123159866687640) (lf 647199) (lf 647199)) (node (lf 1319071) (lf 8389501035) (lf 1319071) (lf 1319071)) (node (lf 1925293) (lf 1695879) (lf 1925293) (lf 1925293)) (node (lf 1630403) (lf 15033876576) (lf 1630403) (lf 1630403))) (node (node (lf 11879456909) (lf 53332690001951) (lf 11879456909) (lf 11879456909)) (node (lf 53330676293649) (lf 8523735087) (lf 53330676293649) (lf 53330676293649)) (node (lf 1433767) (lf 123155503644696) (lf 1433767) (lf 1433767)) (node (lf 1044953874766045382) (lf 1597519) (lf 1044953874766045382) (lf 1044953874766045382)))) (node (node (node (lf 1237127) (lf 1695943) (lf 15435874383) (lf 1237127)) (node (lf 7895918115861830975622) (lf 15772475619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 368681) (lf 16577781943) (lf 368681) (lf 368681)) (node (lf 106114751766697) (lf 12215189544) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 110511187435657) (lf 6308945942) (lf 138553766936676) (lf 110511187435657)) (node (lf 1302675) (lf 9076870067985174806694) (lf 1302675) (lf 1302675)) (node (lf 8486322024707295297670) (lf 17047716032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105565532782744) (lf 13892943916) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 1433745) (lf 1794259) (lf 1433745) (lf 1433745)) (node (lf 35736342749213) (lf 8389500973) (lf 35736342749213) (lf 35736342749213)) (node (lf 59376849494028) (lf 15436144742) (lf 59376849494028) (lf 59376849494028)) (node (lf 819272) (lf 17047142526) (lf 819272) (lf 819272))) (node (node (lf 1220755) (lf 3542202753600629358622) (lf 1220755) (lf 1220755)) (node (lf 106113677910173) (lf 7449976881) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737416622125) (lf 139648178307096) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874766045320) (lf 15302418532) (lf 1044953874766045320) (lf 1044953874766045320))))) (node (node (node (node (lf 1597573) (lf 1925327) (lf 13893173320) (lf 1597573)) (node (lf 83572884127876) (lf 1843297) (lf 83572884127876) (lf 83572884127876)) (node (lf 88521223381137) (lf 7248412720) (lf 88521223381137) (lf 88521223381137)) (node (lf 35737416605713) (lf 13087506460) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 40134926016521) (lf 6510223377) (lf 17047347326) (lf 40134926016521)) (node (lf 2147688456) (lf 134156258156770) (lf 2147688456) (lf 2147688456)) (node (lf 1368103) (lf 2089087) (lf 1368103) (lf 1368103)) (node (lf 864788446912544912) (lf 13892911144) (lf 864788446912544912) (lf 864788446912544912))) (node (node (lf 95117487743109) (lf 9076798002144061571222) (lf 95117487743109) (lf 95117487743109)) (node (lf 87971467526284) (lf 128108541542600) (lf 87971467526284) (lf 87971467526284)) (node (lf 128104984289447) (lf 11275395112) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 138550008840236) (lf 1581121) (lf 1581121))) (node (node (lf 1187857) (lf 1024097) (lf 1187857) (lf 1187857)) (node (lf 35736342732825) (lf 139104127590573) (lf 35736342732825) (lf 35736342732825)) (node (lf 1433647) (lf 94568200896536) (lf 1433647) (lf 1433647)) (node (lf 56080865017927) (lf 117660629778496) (lf 56080865017927) (lf 56080865017927)))) (node (node (node (lf 1597587) (lf 129756332400780) (lf 139651399532616) (lf 1597587)) (node (lf 5771608087) (lf 6510223393) (lf 5771608087) (lf 5771608087)) (node (lf 123705863938193) (lf 2023651) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362477609) (lf 117658213859356) (lf 4362477609) (lf 4362477609))) (node (node (lf 39585103085577) (lf 123709085556881) (lf 138552827412566) (lf 39585103085577)) (node (lf 6789122479188201341064) (lf 7382818886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100616656707747) (lf 69826371108926) (lf 100616656707747) (lf 100616656707747)) (node (lf 135252279746710) (lf 126455112319016) (lf 135252279746710) (lf 135252279746710))) (node (node (lf 112711552966797) (lf 119311441666201) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228112407) (lf 1958123) (lf 4228112407) (lf 4228112407)) (node (lf 1044936280432255112) (lf 1597575) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 4362469408) (lf 13423263816) (lf 4362469408) (lf 4362469408))) (node (node (lf 3288604689) (lf 68176164110364) (lf 3288604689) (lf 3288604689)) (node (lf 35736342700049) (lf 8523735147) (lf 35736342700049) (lf 35736342700049)) (node (lf 7449600047) (lf 109961363914776) (lf 7449600047) (lf 7449600047)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)))) (node (node (node (lf 10000375941) (lf 778319) (lf 15034081376) (lf 10000375941)) (node (lf 118209782161559) (lf 15101272225) (lf 118209782161559) (lf 118209782161559)) (node (lf 123708011454617) (lf 17114783959) (lf 123708011454617) (lf 123708011454617)) (node (lf 97318524526761) (lf 138548935098396) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 92919001325701) (lf 981902380672499858) (lf 138553498501216) (lf 92919001325701)) (node (lf 1302685) (lf 9076870068535266394310) (lf 1302685) (lf 1302685)) (node (lf 127005875298467) (lf 17114603713) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115288719513) (lf 105564659515436) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 647215) (lf 119311374549144) (lf 647215) (lf 647215)) (node (lf 1302679) (lf 68726792478765) (lf 1302679) (lf 1302679)) (node (lf 128654538801314) (lf 14362402902) (lf 128654538801314) (lf 128654538801314)) (node (lf 1728707) (lf 15302312036) (lf 1728707) (lf 1728707))) (node (node (lf 14027202705) (lf 69825498701855) (lf 14027202705) (lf 14027202705)) (node (lf 3541923497434490798096) (lf 140203773485287) (lf 3541923497434490798096) (lf 3541923497434490798096)) (node (lf 1958063) (lf 125354526933016) (lf 1958063) (lf 1958063)) (node (lf 972891882211819656) (lf 1695939) (lf 972891882211819656) (lf 972891882211819656)))) (node (node (node (lf 1368199) (lf 1827023) (lf 15436734566) (lf 1368199)) (node (lf 1253401) (lf 1876069) (lf 1253401) (lf 1253401)) (node (lf 6778363945) (lf 16577650871) (lf 6778363945) (lf 6778363945)) (node (lf 97318390276241) (lf 105564391079976) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 110512261177481) (lf 5839044630) (lf 139653278580836) (lf 110512261177481)) (node (lf 1794195) (lf 128108608659657) (lf 1794195) (lf 1794195)) (node (lf 1384489) (lf 17047486656) (lf 1384489) (lf 1384489)) (node (lf 69823350956079) (lf 117659287601196) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1695889) (lf 794715) (lf 1695889) (lf 1695889)) (node (lf 35736342749209) (lf 139104127639781) (lf 35736342749209) (lf 35736342749209)) (node (lf 11879686285) (lf 16912539772) (lf 11879686285) (lf 11879686285)) (node (lf 1630279) (lf 13087801408) (lf 1630279) (lf 1630279))) (node (node (lf 1237139) (lf 140202833862871) (lf 1237139) (lf 1237139)) (node (lf 123705863954589) (lf 7315529777) (lf 123705863954589) (lf 123705863954589)) (node (lf 3288719405) (lf 92369446043676) (lf 3288719405) (lf 3288719405)) (node (lf 7114276942) (lf 15436636262) (lf 7114276942) (lf 7114276942))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x144e196816f0651024e11a80928a0706dc0d74249863e092227fc21905e9127610b849c88ab06d422a40d7836a035a124c24f049113060c084ee89570b1427f4453858a140a200c31309550bde2608452853b0a7417b41eb877a1002010c02103d507b601081ec8a23031c02680b90771143621380070a19143e08d813a861f0c2418782a48a1b109c008800f0771142e0f0823e857704d418e82ba80ff0c7c03f4455863a04d41618455061e121215dc2c10575129625280648a13022c11f4507803a007c0d84505833e00cc0a744ff807207e204ec2dd064501fe03f809c81af06bc0d6813109fe068c06b80648a0700e40a7450187da06241e244ff89f2074a04ec0d701390ffe1c683fe88df0c7423744fd85b20c8a22dc1b908b501ae035805889f706e404a80b289f3043407e806480db01ac036830685af0b5c191426184c207fa27bc0db03a506360c680f5039d13d616a832285eb0bd402c44f3802a052a278c22308cd089609382b4804f009c11284ec89df0bcc18244ed83c207ca275c2f1091113a60e7830701de08a2273c223052113960f082b489c7088c18242bb85360aea186c30d0489055e0ba811b02ad078e0f182ae88df06dc0d681af027211ba22cc2730651026604c823508b1112e0d0844a819311d4064847c89c303bc0e744df85de0caa26ec21304320c0226dc41900b11366077805889af03a405044d5825a050a269c04f041d13462118011000e003c1ef40e5804a039405344cf824e0ac2266c185031e0eda265c0e10993033c05044c7831e073a262c307044e0162261c18f0395130619a83390871114e22983f0897f084c10c830483b3075c0ec8310897b084c10b82908977109419a83e28973096413744b785ce12d61898324819b032c066832c8967086410b8328895b0bc419444ab85be0c92201c3e508050ffe00383fe894f06fc0e0805888e70f4c0088007001e0f320bcc2b7057605e417d4401800e1002201c011001e001c1a64401801e00441a443ff8022003c1a24315805211ca17bc31505ee0ada0ccc1b70496074c0cc848d012a0ff2125c19d04950ff60d581af063a054c09d43fb806601e21fcc2d9075908261bf8121072502fe05f820887ef05440a9834f00c90d661f28155000e0f940a98155001e0d32009c35900250f7e1af840086db0d0c1b643cd86960f321a6c34d07bd0fd61ab83f8870f0d741ff4345868a0e1a1adc35b07f90ee61b0840287430d1c1d0434986920ee21f9c35107e507ae10e81ea84170d54105435386a60fd20eac02103a907b610e81ec869f0d541fb41e7842a079a0f2c21503c9078e10a81e284170d3c10540118022082a003c0070415003e007820a80270fec00944018802004a1b6c36d00250f361e6801287bf0f7c00943f987f2004a1ffc3ff00250e1e1c3801287fb0ff400944038806004a1d0c3a100250ee61dc801287e70fcc00943f787ee004a1fac3f500250826104801283ab075400941d783ae004a101c203002507660ec801288bf06e422f42a385820a8a0f5c1d503d509f610b827c8453084c114409d803a027209dc01f02750be611082f8827b007c09e423783ae08da17dc22105f50a1610f82848507087c14141ed83aa07b2231c21f043612aa1c8c355069e0554231416385e20ac20afc26d094e057c0e981b502c60dfc1c88399071612b21c8c33704ce0e42258c31b03d20ada248c1e90921129e0b1826d0705058e0b18211043e0884253815f03a606d41d384af095a109a257c319066112b625682cd05aa11a2166c32b0606060416644ad85de11a613181fe859b0ca406981c282c70b340b1800f000e021c23480c6894f0f4c25342a7861e0c2415344a7859a0f340b142cd82be0b3425383d289570a6420b42cd82be129c16644a985e20caa166c4a9079a12aa0b0c2710661057e25783df02aa0f941a682cd02be02ec105846500ee058410742cd84da0e14166834d07ca099c1f4810f08c90b36258834d07ca0f7c136838502c712b40b182cc896312c4257834d07ca041c23244b1895e0d341f283df095212ae0b184aa895f09b41c242cd88ca031c05d80b9059a021c1058015041a01e2256c16502a6013405c80128957031c041808502a6004a254c46902c9129e0db81d2894b0c7c04d81ae8947007400f81aa8943010405a449f86ca04841bb449d84f60162125c1bb03a5091e18d81e90495024e049824685470a6c151445f835e06b404a845e893704c40d6430b824604741d6419b8346066a154c2a906160a8a24bc049092d12662328469092f041c063449580820532249c1b508ad124602081fa891f049c0a1448d83420664032448b8312073a244c1e1055d121e1758476890b04d40d6448381ce0732240c097035d11fe074847d8052029a23dc097037206ba055c0ab029111e609781ac88ef013c0b244758052028a239c22303e511c614d831b03d20afc15d446f812a0192124c09703d20922236c227060d07ae0f682c303d511ae12d833088d30124232c15108c9119e178830088cb02dc03244638176082a230c2730659117e098806488bb0c640d7445b826a052a22cc1e90636092222bc1310355066e0cd806488ab07a415d445386660fa2228c0d90181113e14d82c10571113607381ce889701240b2444981e60732223c1890395) (ReplayFast.packedGroup 6 0xc7409a81b2825b117c0964477825a129c241445f8966018222bc46f050e129419084b8846f020411b444f800e00440ec415d85a20572213c319069d101e1898516875b054c2884149801605221a7c1b9069d0116019804485830a6c1604193863206ca096c3ad025a11bc14381cb039a064c06680f687e70d9408e8367096e127a1d6c12d08ae101a096c4a508de0a1c0e084a7025a0da41c1810b07e60eb41da43f38172054c28f83cc875b06240e7841f060e0b4416d8325043b0c4c1eb412d825a129c252813f038211bc14383ad0372017c251847b043a05ec21380b9089e042c0a982110076125c0248079010a07f4118838709d60fca227c1c709c21402213c4e10729087614383ad0372128c0e780f7083e019c183821d05a20c2419243ad86c602e405d80b7075a0d9c0a8815302aa0db409b800105d601940cf8476875b06240e7841f060a0c1c17682f105b6113a1d3c42707860a76189845e825b11bc25284a7038206fc143847f050e04b41bf80b9053a06241cd815307420004042821a853b0dfc05c81cf01ee107c033830705a20c9418983ad05b60e6c1088153053904b60c781cf083e0e9c182814305e204b223fc1c706c60d940de84a300fe02dc0ba806500ce11fa253c4b309ca129a114c229060913960c980eb039d138617881bf09c1113e1bc844f06ed138609582b089b30c740d644b989720cb2252c327038e0cf2203c1cb039a064c0c1840683d70b940f5449985d611ca248c0df09b112360148142890b13d4234447f831e130c0e781c101ed11ee18e848488df0c9c0e3833e88cb05ac158446385d6100a22fc2e50649116e16b846888b30bac192444f863a04d4227440781ba0162160c2c1080d115e10c8217065d109e0f584010785108e04283a0883f01c407b441b8582116a20bc041058a07ea209c0cf047908de12e8236880f0c4c152414982920ffe0cb819f00c90ff609183c887ef04c40a443e58946115c03243d3835a05d428743bd84ce0fba1d3c06901ed04ee08d813a86e709a41c7429d80020e8201ec1750355006e00d803c8237046c0d9413b836605d409d4281811608f2124c0dd01d60162123c273047508ce134839883fb020c04283f48133093c04c4137800e00441b940b1816e019204cc09703d2092404c82bf08e2091c14e8233003e04e409b828103ae01940fe800680630214018810701610406089810100c90e36160824f09210dce007836c86ab001c007801106b50d3e283821c85ff04bc0a54045808a006201ec03d00c90bf60c784e281af06d428380d6859711fc20642a7801e004400383868337076c21e40a5819e0292011c0230335035e01180d6852f008c2524257804613e2110c02308dd001e0118006801f008c007421f80461232008c023002106660118198843b008c22f421b80461262108c02308c90196011806483fb00d411681fc80c301640c984e080bf0c7c23d4023804601841f28211043e08840e581cd07a6064c0c184af00b203342134023804601841f284230422087c1108257052e0ef40a984b70836017c1a780b9071a09941e982a1095e07fc21382ef0595017e0ed8417080e086c10e805f007207dc12883730422087c11083d3054212bc21384e90326129a14bc0230846084410f82210312073c1e98123095e106c21384b5094e0b44038830684af084410f822103ea0f4c25784a7084d07d607a8193039d0186011842300c20ce414b841307a607d4213831d04ae107a14bc061063e0f4a12bc2f108b2105a103c1270403022c0d541f580460cd4211406180c20f4a031c10904950186290842700be06d4030841f05e2133c02f81b503590186242805e8047008c13384168047008c2138061066e0f92011c06107ca0c84193833b0046045c1034023864e0c8419d81f5052e018c02f8257058a0dcc03083e5043a086c10081f90046028c04583d3035605160a281d283eb018c02f8257058a087410d81f484af018c193832106760a1c15382570472098c17e841f095212b413ec0d304f90bf602f821d04420bf2103c06107ca017c1aa832305ba081a153c32706420cec03083e5054e0444136838c85fb0c6c14d82c1056d0a9e193832106760a1c2314207877a08160ce815e840301841f2851b00bd07ce0da81aa80bf017c1d341e783c208ea030c529038e0182031c4fd08350186190833c80bf017c1028201040e0ffc136852280bf0f4c05c81e70a4604fc1aa806300c2017c0d4832305a20b741fb83bc83cf088410f84af084e148c05c81e7064204fc031805f038e04240db81d3067605ec0d2828707fa025c20981f3083e0bc425484ad060a034c0e1805102d6139411441f3863a06b409b851f069d079e291832303ce14a421341e78a460c9c16e83bd03ce054c09f80630276107c25484ad01a60bc409f82b107a605ac03f81bd038e070a0f3c52305b2106c1688373054e148c16c841b05360aac213821d040e088415e8179024e0afc2038029028606440c082fd05fe0ca40f9849d03cd14a610f8221095e0f4a291c523023a0ef203fc1ad00fe06aa293c1b70212074a292c2730479148e21184b70242106a290c21f044212ba28fc04d010a031a1fbc165009a0fda28ec1b709030c7c240451b836a0f4a28cc1210875145e200832505ca11ca28ac04d02c9)) (q (ReplayFast.packedGroup 6 0x40412581230781035e1f480d707a90a0e0e981bf816e008a06bc1bb01ad036621b80d9037e10cc25b83c100c20dd408e83ab07aa072e0dc82b8837f0364030837503b604841ea840b075606e409a81ca81b310dc237843900c20dd41418309062610cc09183c102420f541d581510372055424081bf01b20cc2141c437057e10cc09183c1086e11bc21c83d5063205540bb846b05050afe25b83c10312073c22380cb00c2105415e80f304830b441924031848200c215ec189039e111c06580eb00b20aae179846481c307940d940d580ca03540e9400180020382056c001015902c600080b0845f000411740df8002037a102c001040900ce00080328437000410d410180020402011c00100450a5e000829684af000412b4221800208820ecc00103b102fe00080be843f000410f41d78002075a101c00104050666000819882bf00040af406580020192100c2010a1505de155817681af136406b41cb8396035a15dc45f01ad0ae623d80d6856f0aec06b42a78582035a151c2ab07a50a6e20d80d682770aac09d4291871a035a04cc09901ad09de22a80d684df12c406b417982f2035a110c22101ad091e15180d6843b11c406b41398272035a099c13301ad07a60f480d6826b04d406b42118636035a0f6c2c301ad079618e80d683930afc06b41bf85560be209ec2ab027903b615e80d6803f0ae406b401d856e035a009c29b01ad002e15581ec80130aac16340018696000400e801f036500061a5800b0002002400980ed037e0d14136833906bd06fe1a5801d003e064c1b0831d01ae0c7c1ab801301da128c0da8347004e0d440e3800b00020024178811d059a0d24168821d0721009e0f084ad004e072424e40ed81da002c004800100c20d32076c4a3003a007c0c98361001600040048343036e04b41a6401380160004004801306960c7c1ab801d003e064c1b08273003e0074256835d063a06ca06bc0d7086a06fc1f683390882035c21a80ed037e0fb408b835d013a0f140cc83d8837f035c076809f03ca11040e38211018606fc1e28501044f0b7422381cf060e032c20f41bf81ae10d40768211021606fc0a980b9070e01340634211872a0794136844083cb035c21a812d0666110a076c37900c20fb407683af01ae10d41ae81e5088209b41ca8111023a0f140af80b7043d07961bc806107da035c19c843481db0de406b843506ba01841f68339088209b41ca8111040a02741e240e18332054408040d784ce110406b8269072a11041438327067e038421d8123078a14641d7819d090e03b417180bb054d03b61348395050e0c9c19f835d0896084206bc443066a03b41bc826901ae0e52076c44304ce03b422040ad820202b424940e184d20e541338441080212d405d82e5054d035e06b835d04360b3a06bc0e101ae110c134839506ba06fc1bc806107da031405b8335043e057c22040ed80c20cd41f640d781c20a1c193833f01da09cc216826704d20e540f2851907b20ebc18f80d683cb12dc22040ed83ca0384113844f01e20de40df80ed0729089e0f28291044e113a0f2c0e104ee09a41ca81bf06b20de2070c41d078a0b3c1338441066a110c22480e104de0de40f28247085a14741ec426f889a09bc22782f508b30a24180426f80a209ba227c4ff0651113613b835989960cb2070c223060e0c041ac818b06f213fc070827709cd112616882db064a0c4c21d435984460c1c180817b030a062c1d781bb09fe09dc27b84e6859f0f1420e83ed0a02073c0fa844701960164147829d82de0c12137c18b098906fe0418085037d00de01b814e845f054412b41ad836a04bc03f41a983520ef41f441a982420fac09f81a9023a0eda0d4c15301720d3402680bb035a0d640b2820f02a208bc0d4421d8456134a0e5c0410586052a0a4c149076d07261798129056906b617482e108050526171846281e7107c18340ef863206b2073c12f0291037e08a8101067d029606580a480670c6414e8401017602e4227401980660062030c12d00c21094073406b843a0f6a030c06100d60ccc2248061082a037a035c06b0842039e03080df8396060c24881cc80d701840e5832303120a840c7812480c30184096845b088a01ac189843f0542037a035c06b05a2037e0968061084a116424881c908ad01ae096845b00c20c94222406180c20ccc030806b039203cc07780df082a016422b82d1054212d4219406b80d612f422c406b80c20ccc20a845880c3116c167826f072e018425c80e708b61084226816900d509be16780c304de0182246c1bd035d09be22d84b9025a071c04f81c502de05ac0b481cf01e609bc12c823d01161324158844080c3116c2108061086e03cc22cc1cf02d2129c035c06b014d018622d842f0632108413f833105da129c030816908ae0a8404781dd014607c418242cf88b60f6a0b0c30505220bb40b0428388b2082a0bbc2cf02ee0be2105c20b001e113a12dc0f30979036606c825b0505116e09684a706460a840e281dd00ae05ac0b4845b091a0492270c2170905132622f81bd08b912e60698412894f032c26444a588220162241c2150476104223fc2ed095d114618c84af08d6114223bc2cf02ad115e0b7830287ff00041ff85148383054c1da41bf82a60e1a09bc155017604da096c47708ae07040df812c88bf) (ReplayFast.packedGroup 6 0x3409881ad033a074c06a80db02c604fc03381b5015600341be80030772141400480a703de00ba02fc0e301ea016202ec0ff0231014e0c5846c808b06d40298282803300641da402186060114180401980320f1c131802100af0b540d8402180320c8c1e340198042015c0da839b03f604841e18313064a006405d82690701005e127805d002d015e02b8381004209b41e3826903f5015e01080bb016e014c0e981bf02e2015c0d283c700ea01dc063826304ce04cc02f8157059206c202fc1ab00fe025c05480ac80af008402981d3037e0e6c05d8121074d014e0e8825702ea0862022c0730329008601083b7099a0114261814302d6130c26380cb025a0712022c021076e133402284c700d2130c065805902de0c140f881dc808b0484010403b855e0acc0b6812a8043015c1cd81cb076e008409683c880430e6c00581b901de1174093808b047a09c423f82b080370c4c112401985be07aa00bc0650036045403780b303be1422005c05f002e10ac022800b026a035c01d400b8016005c0048041007606e4010842700b6039c02982cf07ea011c00c405383fa0dca010c0170016002402080210076093c0fb8231084d002e0058409002e076c215400b8076109c0208017085606e40058135029a067c022c123077d002e020800b03f201dc0a7401780760c6405583e703720b3c21381cb08f2002c1fa8045071e005c22980770955011601d82cf063206e423c83f503fa0114213403b81560f9c0968430802f06e416183270076040409783190372109c0778479024e0fd4158831903720bb4198801705e607fa00bc271039e05ec273811503da092c05a801707f500ee01d8091037202f201dc091020206e401d814704420f2406f80af0106014c1cc4147827e05640ed8124817b02f41f24145832e0fda080c101081e0b1c02f808b081208f41388177095d04be01d8426820302ac09683e081af06e407740ad850a035a055c0ab026204bc0558131020206e40568145016504be08081b9012a008c0e940ab83720afc05581d2815b02b40dc81d3025e093c099824d03460afc1a78127028e0c3c00681a9041a076c100843e825f06e40978233034605cc129412f808202b40dc82330046068c15f8095084e049c09780af001a058c1174233815a06e40e9422f842e08ca106c1630861080600681b9040106a60b1840e830f0ff421f4103822a040c032417d80160a6a018c243006105760c3817d00b103e612784a081b30c9c12d40bf83520e12025c15d0649005605080f9014500360da82b8800705540068003002a11140a880bf017a0194286821f00960bac0b24015802a09b41cc40c58342011c0b2401582aa036411780c5002a02ec286401582a6013c05c80b7077200540b28151041a01e4032422f845e0eb210cc52700fd05ce18f849b052d04f60b9813c842f021404183b88233043c03240ed824e077c0764105820a0464032421585c6126207cc06901f1014e02982bc8427014c23441ff80a609220f4c05304c106c602981fe80b3014c02c406f846207da012c0250146029c045806f02ff123c0d840e984ba0c4202bc36700c20eda02ac2f302fe0c12029c21705fa014c02b8055042e084c26d8247080a03a41f1833d00c20dc41278215094a08ac18b82f703d20c340e480130549085e074831c842703a4210821904260b6418040e984fe0f8c07482f90749085610b8215047509fe0e3805500a6085c22784ba84ef05a422b4205838e0812055c1bb0155037e02e80de84b70a1c19d4253850e094a12ac287067d0946143834081af0a6406b4115822a035a08cc11901ad03fe07f80d68207040c06b4105820a035a08bc11701ad093612680d6849f094406b42318462035a125c29501ad08ae13f80d6842308ac06b410b8216035a087c10f01ad07b614980d682f30ccc06b4133866e035a088c11101ad03a609982f7048e10140748401002607b40bc41fb8672035a0bcc217042a08ec208821103d20cd40bc4133848e10141f1813301ae096c1b882f701d2085c10a823b05221042099c333025a1092074c31b01ae091c20280e902660dc412d83e305ee095413b83d08267093c27040e9848e101418d80d701d20f8c12d837100820bdc0f6821703f607a424140e98832091c20282f70432084c099837101d205ec18240e98636035c20c8219042612f418080db01d20b4416d838b07760544058851502a601241a9807d018d04ce0f68219042612fc180817b05b60b041dd81330202092a17ec0d709660c1a123c2fd074a0bdc26e82d103b6091c20c42fd8612035c25982fd063b099c21042fd84320bf425d431b863604b419c83e286370ccc21243098966109419b82f907c50c1e19b842485f30864109818f06090bde10a8219055d023e26b844d011e09cc230851303850bd60cf819700c902ae08081310156124a06bc0d7082a1212167c1b90443024422e411382260882163c1b908b90b0e04b845c858306ec24a422580260c4206cc0b7043d035e21b80d7023a0f0409084b70865035e21b80d907d20bdc1d580d707aa06d415c822500fd035e1ea80d907d210dc17b80d70376147421482010816010411282bf029a0b14219812300020f0215fc1bb004602540d5422585e2133a100c2f103c2089410040d787d20a9c21980d70266))) (q (q (ReplayFast.packedGroup 6 0x22c285404d809e10f404e804c80930124063404d809a013c133843c809b013404240f5823206d40e9408587d600b4027843d00fb05440588154809b01841bb806d029a013403e808506b5013606380a50099013e02783eb0062013c06083ea809f07ec13483d700060c2c02740cd81b602ec06980a101160f92027c0e9016204dc0aa835501ea013a00ac015019a0282026c04d06b5044605d81d2821f02c4032410d80be06ba085c04900c9031603083e6806b012406b8137029a029407483df09a200d4206819b00f303fc0624035806a08b403c4109809a021406340378156029a002c00509e604f401b407f826201fa082c43d025a0fbc091811907b602ac0da807f0262074c06c8104820f01340a680a507bd02a6054839e800f001c20140fd83b60faa07dc26d07dd02a605480c381aa0fba054c12101520faa01fc009007e08c40248078807302c40528165029a0d3401c804d016a0194004823100f1013e02780ee81070214041834c8113030c0444009821e0022071c0fb0011034e07e800880930124004404d809a0022042c085001102ee08680088173041c00440b782120022041c0830011013e0278008816302dc00440a58172002204bc3270679023e19382fa807704cc01d406b866a00ea033c3170075017e18c803a80bb0184047405b80ba0022025c06100620242021c179007500c613380bf0062016c091826900d606240fa80430095016e05f803104d2016a018c0bf04d2002405d803100c200cc0e3805f00c20294069803280bf019c090814d0172108c0af40318062038c245403180c2029418c803304d2002408e815d039e017c0468167047a002c1d4830b0172025c18980b10326046c09d815903b2004c01840d38372002c140845c8177071c12880d3017609a400480a500c200cc138828b05120c640af814d095e02e4042816102ee063c0e583a0817709a4069805a80cf053405a806680b700240e0805b01720f3405a80bb016205b402381210739034e223848b031207d4069828d053a0162033c06f00ce02e4058835b010a051a02dc06f07ad011e02d8165008e03ba018c317066200c418840f1845600ea031c0630011031e063800881d302ec004401180220fba073c1e505761232070c0e1025a076c1f040e1825a0faa017c305005e088c20640c182f2029205fc1c704a1029e08e83b0814b04b401d409b817e0e7a040c12d079501b60858008808b03c403680a6807700ec02282670889011604083b307ba000c022817106f9011601d808107660f74055825480770204022837d00760ecc1ee806100060fc2022c0810766026c21f812300760f7405a80810766000c1f8806106fa06e4005810303b6103c00bc24f0082005a01dc445007609b4004403b80760df40b88081076601141ee403b888a02041d983dd037200ec127804104da002408580f909f6085c04e80e6813700ec04c83dc80770f7404083b30016103c0e581e1007502660058239049e01040be841681030474090843f00de0354222402d8222002600480d5072d00ae27a81b08037045c0a94009870600240f2802b00260c4c00d80e9046e0204060809b00de10040ab80e080570e0c004802b070a0034104402b8706002403083630056072c104402b801201841b1838303960dfc0968399031e079400d8179046e0204228809905da138c1c44009814a0e1408f81f5014a0e1403083630706047c01581ef005a0dfc005800901c6017c046823d051a060c2774009839e07340b4800900b100b6030818d005a063c26381430252017a015c0a5070a047c1c1838903ea088c01584c70982017a015c389044602941c2806106c60dfc005802b09d9047e0528385025a0e6406a8179072d005e27d801700c9035619182d5042502960528397013a047c052839701aa050413381048283047c052839701aa05041b180db0142022c2498382828302941cb8267022d047e0528397023e0dfc0e3826305e2015c166411f873202941cb8267026502960a0837f014a0c4c19a839905e202b419240a5872607ec19a839902e6047c052838300020d8a0b9c37f0283000c1c140a585e2058c0398129060a06440a084a9014a0162089c11302a505c603083f0828b0b5c0f4401180c20dea007c06106dd001e008800f000e01841b6406780ce0faa00cc145003105b610a8018818b031400c416585ea0062000c0010031039e073801882b3056423b415f843600620abc15902ad055610f801882a7066400c415182be00620a6c1530031051e24b80188093012400c4047808e006209bc155003104be1708018809b013400c4119833a006208ac159034d013e027801881ff0ba400c40f585d60062077c1650031037e0cf801881af068400c406380c6006206ac205003102d60a8801881670f2c005839e80f702cc03d80b4817b10bc0fd83e6815b0b441738303030a0062019c03306d6000c1f940a9823a01ba019c03306ee0244091801902a609a41b180b7017204dc1b682eb07fe127a019c12d06fa0c4c054803306c502a6134809182f207ec1be8077825a0daa039c2f106520bc4111827303c501be25b801880cf01841bb402f85ba0c0a004c2750825000e0da80ab00fe000c25b840102ad000e05581b500fe049c19a800d0006058c0c34003815606d403f8127066a) (ReplayFast.packedGroup 6 0x9e4015400f8006003417883290952096413e4007813a0ec2001c00300d601d4001800f000e06dc00b4007801e00040638006801f09a400e80748007003406c82f10002003c0118021000204740014023801a0bc41e78021844613c40ad8304801f01bc06c4005811604ea000c00503f60014035800f004200340db80ab0a3a000401183a904e6058c103823c8043003c002806b004200941ce8023801a0bc40114025801a06ec020803d000a053c0bd82f1009a0904181400f800a07ec002806b001e0014019800d05e20014026832505a2119c022828f0512028419780cf089d008e03981850609003e007800501d2034a010c06f0009003e02e8368800b003c0118021000a0ec41ed811d003500160558004801f008401d800d00460dec0e384a9094e0aac0e14005801a008408b824f001e00f40dd804101f2001403d402384da003a00bc01700190086134800f804200940538021001e02ac1ed400f801e008401183b1023a0084012c00f01d2041c09b807909a208441074023805a0f6c0da807f03a6068c0874021801e027407f400f801a001c00780ab036e036400bc05f0545003e0668007002e003c1ed4017800e02dc0db80d900be074c00b8154801f02dc07e4007800e003c00e8267014d007606c8022801f0334003c0e9026e003c2688021016a043c0528049000e021a006c01d010200940e5800d015200a601880c0804b0034025801d01ae02a200ec00d03f609a40068081009a0794009c0e9015d0036040800d0026072c00e80a9003f02fc13683b1031e073c07580dd098601640b7816b060a08a40f88142803b020400681cb0026027c00e80a901aa0ec40c781cf0986032c07b805100d2135200ec0310135004e0068081002600dc0894013813a044a006c00d01aa0042006c013001a09a401d400d802a0204009803b06f6022400683b103ca00bc01a401584da0274007c1c7001d004e096801501f6005405d808103ca004c006826d012210341d8802901ca0324051808b0366049c0a1818100b1004e00a80bb010209b4048800d0762038c09681e5002604740728137003e04e4047826f003a10bc0ef823b04f613fc16682d100c5007e07181e50026007c05a808e802b02ec096808103ca01f41f78077013a00541f08025073e06f401480db08ea0544045817b02fd009605880b500b50056040812d00ee098c0f28047073e06f40128015094e015c027401586560cb427f80d10029011e0408077026a039c07081df018a011c11f407d8176020407781e5001a03a403e80ed012103be05d808100fa02260748089001a029a03ec02d025a027403e40bb8102094405d80ef001a031a077c0e904a202ec04081e5001a099c1bd80ed881a0ec40148475011606cc0938143023a05ec03c810701dd02ee04080ed04a2003413383b1023a0226071807900c5020605d81030086020405d81fb020501ee03d8088820703541ed40db81b601b423e807681ff00b407ec1c700f903d611a814d03ad02c60a880b102c9033604e83da817701d401883ca80eb01d4035826707b501d606c80cd017601d423980ed84d203a2066c0d9009a0c92063c26b06f60b2c1d840af864a033403a820a80f302bc06384d0800f01e400340998132001a056c0ad000d01be0378006807300e409240e7856e001a009c013000d038e0e4800681c3087400340d7854e001a069c407000d03362008006818f04bc00340bb85be001a057c0ff000d01d6172800680c70aa4003404d8626001a01ec2c5000d00be0038185002610340178029062a0bb4076814280730a7c003400380060e8a010c0d30176047a003c007007200840668045007a13fc22c844e807b001c01c825f00ea00860108063000e013401c812d0236042c063839f00ee02cc0ed852507c2022c02081b9029a00f40418065015d031e0858063018e035c1bd800306c9035e08d8063016e054a031c0070102042c08d839d00c60da201cc10b0071031e27e804c8073031c003812d023600841cf803901c10336150804c818f001c0638021005a046c096807c818f031c00381fb0209031e0fd83b08043013409080c704ca001c096811b03620bbc26f82770041031e1698265036102e60b18095895205ac0954075894e137c0d8404f89fe0b3201fc075018d003e09480d701760542003c00704ce003a01ac129017600d2003c03f0236001c026804f012a0dec09083b107b606d406680f4812b0134003811b009e018c09083b08047017c0da849b0162043c0118110809f01ac003403f84d2003a003c04d024600fc00340478116039a003c00f01fa02540278269013e05340748137025205240238006809f003c1b58269009d019605c80e300c903f607e83bd001d011e052804704050256085803f073d013e0a68083012a013a07ec0bf001d025605c8128807f00c40074019817e09a404d400f8076003a00bc0950a05003e021811b009a043407e8061002e02440ed800f04da02c40948165007d005e08184fd0372076c20680410032005a081c4fd07b5005e081800b0372005a094c0b1023f02d403240fd81fa046e091804c81fb0464136810d01fa00e41f0409181220dea086c10d0216010c1d8411980860fba086c10b07f20c8a085c1210099013e05880b50216031a026c04f087a09b40264085821a)) (q (ReplayFast.packedGroup 4 0x36042800c800701b400140238132000a005c00b00050086155800c803b00340808002803709340014019801e03ca00bc1b90005005600780f68027003c0464011855a0032002c0f10006019c049814d021203d40ea82448003000400a8011000a0e7c021800d009a0bc40568324802300140098001073e047403740058022005409f80050085004600880150002003400b8269009a0c941688053079600641f081e7044609d402a80588033000400181b9007a010417f8083000600040dc814b029e04c4032803f0229005e0018001027e02ca00ac0010185004e0008018801f027c00140098312089a001c003009602fc03080d50121000e0008009001e000c13681188013000400480a88023000403780c28013000400780030012027408c4009801e04a4000806f07de002406f8150801f09a4001800f000205141f7804d0796017c009400f80de00041de40038006003417882b1023a0252002c0b90019000e000806f00220004190809680030004001803a8003000c0078001002a04740fd801b07b500060078003002a00340008091027e071c0fd840d07b6005c05e831f000a11d200bc0270019003e0068001001e0bc400b84890745005e0068001001e000c0fd82f1002e10340f0850b056a022c09381f307b5005e006800f095a) (q (ReplayFast.packedGroup 2 0x16001811d000e000400184470312073c0968031000a00241ed80170046003400e400581960624005801905ba0f6a001c001001e007c0018005000200c40c784c3098e032c00a807100d20c140a18013002208fa002c00f01aa0ec2001c0010062000c09680d5085e006c002400f827e00e2004c00f0011) (ReplayFast.packedGroup 0 0x300520002001c0010006062422381cf01960014272802100b1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 5 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h26 h28 h30 h33 h42 h44 h52 h56 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u25 := (R (R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u18 := (R (R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u17 := (R u25 (R u18 (R u1 Z819 1) 18) 25)
  have u82 := (R u18 Z864 18)
  have u89 := (R u25 Z1235 25)
  have u27 := (R u57 (R u26 (R u25 Z1239 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1245 25) 26) 57)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u46 := (R (R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58) u170 170)
  have u34 := (R (R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58) u170 170)
  have u110 := (R u46 Z2329 46)
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u21 := (R u85 Z1023 85)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u144 := (R Z3469 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u152 := (R Z3545 u194 194)
  have u159 := (R Z3608 u196 196)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3689 u194 194)
  have u174 := (R Z3742 u194 194)
  have u175 := (R Z3752 u196 196)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1889 101),Z4100,(R u65 Z19 65)⟩,⟨(R u77 (R u65 Z431 65) 77),Z2427,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z790,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z790,Z790⟩,⟨(R u56 Z1189 56),Z3961,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u71 Z2000 71) 101),Z4128,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u34 (R u18 Z2560 18) 34),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u26 (R u18 Z879 18) 26),Z3158,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1222,Z3986,Z1222,Z1222⟩⟩,⟨⟨Z187,Z2197,Z4160,Z187⟩,⟨(R u77 (R Z647 u69 69) 77),Z2677,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z976,(R u128 (R (R Z3316 u120 120) u124 124) 128),Z976,Z976⟩,⟨Z1563,Z4010,Z1563,Z1563⟩⟩,⟨⟨(R u71 Z331 71),(R u46 Z2332 46),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z765,Z2786,Z765,Z765⟩,⟨(R u85 Z1106 85),Z3938,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1773,Z4067,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1898 101),Z4106,(R u65 Z25 65)⟩,⟨(R (R Z491 u90 90) u106 106),(R u46 Z2437 46),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z796,(R u121 Z2930 121),Z796,Z796⟩,⟨(R u56 Z1197 56),Z3968,(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨Z161,(R (R Z2033 u38 38) u168 168),Z4140,Z161⟩,⟨Z576,(R (R Z2593 u82 82) u98 98),Z576,Z576⟩,⟨Z924,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z924,Z924⟩,⟨(R Z1233 u120 120),Z3991,(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩,⟨⟨Z287,Z2220,Z287,Z287⟩,⟨(R u7 Z710 7),Z2700,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1017 u82 82),Z3902,(R Z1017 u82 82),(R Z1017 u82 82)⟩,⟨Z1614,Z4016,Z1614,Z1614⟩⟩,⟨⟨(R u7 Z339 7),(R u46 (R u42 Z2342 42) 46),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z771,Z2798,Z771,Z771⟩,⟨(R u7 Z1137 7),(R Z3943 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1799,Z4072,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1958,Z4116,(R u65 Z33 65)⟩,⟨Z522,(R (R (R Z2460 u44 44) u64 64) u176 176),Z522,Z522⟩,⟨Z800,(R (R u121 (R Z2945 u89 89) 121) u125 125),Z800,Z800⟩,⟨(R u56 Z1201 56),Z3973,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z178,Z2055,Z4146,Z178⟩,⟨Z594,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z594,Z594⟩,⟨Z948,(R (R Z3263 u95 95) u125 125),Z948,Z948⟩,⟨(R Z1391 u89 89),Z3997,(R Z1391 u89 89),(R Z1391 u89 89)⟩⟩,⟨⟨(R u7 Z305 7),Z2267,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z723 7),Z2753,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 (R u85 Z1051 85) 93),Z3916,(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨(R u128 Z1652 128),(R Z4039 u27 27),(R u128 Z1652 128),(R u128 Z1652 128)⟩⟩,⟨⟨(R u7 Z343 7),Z2382,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z776,(R u56 Z2811 56),Z776,Z776⟩,⟨(R u85 (R u71 Z1158 71) 85),Z3949,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u34 Z1831 34),Z4078,(R u34 Z1831 34),(R u34 Z1831 34)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R u37 (R u7 Z1974 7) 37),Z4120,(R (R Z87 u82 82) u98 98)⟩,⟨Z535,(R Z2483 u110 110),Z535,Z535⟩,⟨Z804,(R u121 Z3038 121),Z804,Z804⟩,⟨Z1210,Z3979,Z1210,Z1210⟩⟩,⟨⟨Z183,Z2170,Z4152,Z183⟩,⟨(R u93 (R u77 Z631 77) 93),Z2642,(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨Z961,(R u128 Z3306 128),Z961,Z961⟩,⟨Z1428,Z4004,Z1428,Z1428⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u135 135),(R u46 (R u37 Z2278 37) 46),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u135 135),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u135 135)⟩,⟨(R u77 (R u71 Z746 71) 77),(R u56 Z2764 56),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1076,Z3926,Z1076,Z1076⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4045 u27 27),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z386,Z2394,Z386,Z386⟩,⟨(R Z782 u144 144),(R Z2855 u120 120),(R Z782 u144 144),(R Z782 u144 144)⟩,⟨(R u71 Z1174 71),Z3955,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1867 u98 98),Z4088,(R Z1867 u98 98),(R Z1867 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1890 101),Z4102,(R u65 Z21 65)⟩,⟨Z467,Z2430,Z467,Z467⟩,⟨Z791,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z791,Z791⟩,⟨(R u56 Z1191 56),(R Z3963 u27 27),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z141,(R u56 Z2028 56),Z4129,Z141⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R Z2590 u82 82) u98 98),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z1225,Z3987,Z1225,Z1225⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u38 38) u134 134),Z2209,Z4161,(R (R (R (R Z269 u2 2) u5 5) u38 38) u134 134)⟩,⟨Z652,Z2683,Z652,Z652⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z3896,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u159 159),Z4011,(R (R (R Z1574 u27 27) u29 29) u159 159),(R (R (R Z1574 u27 27) u29 29) u159 159)⟩⟩,⟨⟨(R u71 Z332 71),(R u46 (R u42 Z2335 42) 46),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z768,Z2788,Z768,Z768⟩,⟨(R u85 Z1112 85),Z3939,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z4068,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R Z1904 u69 69) 101),Z4107,(R u65 Z26 65)⟩,⟨Z493,(R u46 Z2439 46),Z493,Z493⟩,⟨Z797,(R u121 Z2932 121),Z797,Z797⟩,⟨(R u56 Z1198 56),Z3969,(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z2048,Z4141,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z577,Z2594,Z577,Z577⟩,⟨(R (R (R (R Z938 u3 3) u17 17) u27 27) u147 147),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R (R (R Z938 u3 3) u17 17) u27 27) u147 147),(R (R (R (R Z938 u3 3) u17 17) u27 27) u147 147)⟩,⟨(R (R Z1388 u89 89) u95 95),Z3992,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩⟩,⟨⟨Z289,Z2221,Z289,Z289⟩,⟨(R u7 Z713 7),(R (R (R (R Z2722 u21 21) u49 49) u61 61) u181 181),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1020 u82 82),(R Z3906 u27 27),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z4035 u27 27),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z340 7),(R u46 Z2345 46),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z772,Z2799,Z772,Z772⟩,⟨(R u7 Z1146 7),Z3945,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1813,Z4073,Z1813,Z1813⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u7 Z1962 7) 37),Z4117,(R (R u65 Z34 65) u69 69)⟩,⟨Z523,(R u128 Z2467 128),Z523,Z523⟩,⟨Z801,(R u121 Z2977 121),Z801,Z801⟩,⟨(R u56 Z1202 56),Z3974,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z179,(R u121 Z2102 121),Z4147,Z179⟩,⟨Z597,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z597,Z597⟩,⟨Z950,(R u128 Z3293 128),Z950,Z950⟩,⟨(R (R Z1393 u89 89) u95 95),Z3998,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z2270 u106 106) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z725 7),(R u56 Z2754 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 (R u85 Z1054 85) 93),Z3919,(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z4040 u27 27),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩⟩,⟨⟨(R u7 Z344 7),Z2388,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z777,(R u56 Z2813 56),Z777,Z777⟩,⟨(R u71 Z1161 71),Z3950,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z4080,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u71 Z1988 71) 101),Z4121,(R u71 (R u65 Z115 65) 71)⟩,⟨Z538,(R u121 Z2516 121),Z538,Z538⟩,⟨(R u85 (R u65 Z849 65) 85),(R u121 Z3039 121),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1213,Z3980,Z1213,Z1213⟩⟩,⟨⟨Z184,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4153,Z184⟩,⟨(R u93 (R u77 Z635 77) 93),Z2644,(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨Z966,(R u128 (R (R Z3311 u120 120) u124 124) 128),Z966,Z966⟩,⟨Z1437,Z4006,Z1437,Z1437⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u77 Z2317 77) 101),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z758,(R u56 Z2766 56),Z758,Z758⟩,⟨(R u18 Z1089 18),Z3928,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u42 (R u34 Z1726 34) 42),(R Z4048 u27 27),(R u42 (R u34 Z1726 34) 42),(R u42 (R u34 Z1726 34) 42)⟩⟩,⟨⟨(R u65 Z415 65),Z2401,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z785,(R Z2856 u120 120),Z785,Z785⟩,⟨Z1182,Z3958,Z1182,Z1182⟩,⟨(R Z1868 u98 98),Z4090,(R Z1868 u98 98),(R Z1868 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1895 101),Z4103,(R u65 Z22 65)⟩,⟨Z477,Z2434,Z477,Z477⟩,⟨Z794,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z794,Z794⟩,⟨(R u56 Z1195 56),Z3965,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨Z158,(R u56 Z2030 56),Z4130,Z158⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z2591 u82 82) u98 98),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R (R u18 (R (R Z887 u2 2) u17 17) 18) u146 146),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u146 146),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u146 146)⟩,⟨(R Z1231 u120 120),Z3988,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z284,Z2217,Z4167,Z284⟩,⟨(R u77 Z679 77),Z2689,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1002,Z3898,Z1002,Z1002⟩,⟨(R (R (R Z1579 u27 27) u29 29) u159 159),Z4012,(R (R (R Z1579 u27 27) u29 29) u159 159),(R (R (R Z1579 u27 27) u29 29) u159 159)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u46 (R u42 Z2336 42) 46),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z769,Z2796,Z769,Z769⟩,⟨(R (R Z1128 u82 82) u94 94),Z3940,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u163 163),Z4069,(R (R (R Z1788 u3 3) u33 33) u163 163),(R (R (R Z1788 u3 3) u33 33) u163 163)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1934 101),Z4112,(R u65 Z31 65)⟩,⟨(R (R (R (R Z514 u3 3) u9 9) u27 27) u139 139),Z2444,(R (R (R (R Z514 u3 3) u9 9) u27 27) u139 139),(R (R (R (R Z514 u3 3) u9 9) u27 27) u139 139)⟩,⟨Z798,(R u121 Z2933 121),Z798,Z798⟩,⟨Z1199,Z3970,Z1199,Z1199⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z2050,Z4142,(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z579,Z2613,Z579,Z579⟩,⟨(R (R (R (R Z943 u3 3) u17 17) u27 27) u147 147),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R (R (R Z943 u3 3) u17 17) u27 27) u147 147),(R (R (R (R Z943 u3 3) u17 17) u27 27) u147 147)⟩,⟨(R (R Z1389 u89 89) u95 95),Z3993,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩⟩,⟨⟨Z290,Z2256,Z290,Z290⟩,⟨(R u7 Z714 7),(R u101 (R u85 Z2736 85) 101),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1021,Z3910,Z1021,Z1021⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z4037 u27 27),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z341 7),(R u46 (R u42 Z2348 42) 46),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z773,Z2806,Z773,Z773⟩,⟨(R u7 Z1148 7),Z3947,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1817,Z4074,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 (R u7 Z1971 7) 37),Z4118,(R u65 Z63 65)⟩,⟨Z525,(R u128 Z2469 128),Z525,Z525⟩,⟨Z802,(R u121 Z3036 121),Z802,Z802⟩,⟨(R Z1203 u152 152),Z3975,(R Z1203 u152 152),(R Z1203 u152 152)⟩⟩,⟨⟨Z180,(R u121 Z2106 121),Z4148,Z180⟩,⟨Z598,(R (R (R Z2619 u52 52) u59 59) u179 179),Z598,Z598⟩,⟨Z952,(R u128 Z3294 128),Z952,Z952⟩,⟨Z1425,(R Z4000 u27 27),Z1425,Z1425⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z2272 u106 106) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u77 (R u71 Z733 71) 77),(R u56 Z2755 56),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u93 (R u85 Z1058 85) 93),Z3920,(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4043 u27 27),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u71 Z363 71),Z2389,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z778,(R u56 Z2815 56),Z778,Z778⟩,⟨(R u85 (R u71 Z1167 71) 85),Z3953,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R Z1865 u98 98),Z4083,(R Z1865 u98 98),(R Z1865 u98 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u71 Z1997 71) 101),Z4122,(R u71 (R u65 Z125 65) 71)⟩,⟨Z541,(R u121 Z2525 121),Z541,Z541⟩,⟨(R u26 (R u18 Z875 18) 26),(R u121 Z3040 121),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1219,(R Z3982 u27 27),Z1219,Z1219⟩⟩,⟨⟨Z185,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4156,Z185⟩,⟨(R u93 (R u77 Z637 77) 93),Z2646,(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨Z969,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z969,Z969⟩,⟨(R (R Z1446 u90 90) u124 124),Z4007,(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u77 Z2320 77) 101),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z761,(R u56 Z2768 56),Z761,Z761⟩,⟨(R (R (R Z1100 u21 21) u30 30) u150 150),Z3930,(R (R (R Z1100 u21 21) u30 30) u150 150),(R (R (R Z1100 u21 21) u30 30) u150 150)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u162 162),(R Z4049 u27 27),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u162 162)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z2404 u175 175),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z787,(R u56 Z2863 56),Z787,Z787⟩,⟨Z1184,Z3959,Z1184,Z1184⟩,⟨(R Z1870 u98 98),Z4092,(R Z1870 u98 98),(R Z1870 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1896 101),Z4104,(R u65 Z23 65)⟩,⟨(R (R Z490 u90 90) u106 106),Z2435,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z795,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z795,Z795⟩,⟨Z1196,Z3967,Z1196,Z1196⟩⟩,⟨⟨Z160,(R u56 Z2031 56),Z4131,Z160⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z2592 u82 82) u98 98),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z917,Z3211,Z917,Z917⟩,⟨(R Z1232 u120 120),Z3989,(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩,⟨⟨Z285,Z2219,Z285,Z285⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z2694 u120 120) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1003,Z3900,Z1003,Z1003⟩,⟨Z1606,Z4015,Z1606,Z1606⟩⟩,⟨⟨Z334,(R u46 (R u42 Z2341 42) 46),Z334,Z334⟩,⟨Z770,Z2797,Z770,Z770⟩,⟨Z1129,Z3941,Z1129,Z1129⟩,⟨(R (R (R Z1791 u3 3) u33 33) u163 163),Z4071,(R (R (R Z1791 u3 3) u33 33) u163 163),(R (R (R Z1791 u3 3) u33 33) u163 163)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1957 u98 98) u110 110),Z4113,(R u65 Z32 65)⟩,⟨(R (R (R (R Z519 u3 3) u9 9) u27 27) u139 139),(R u46 Z2450 46),(R (R (R (R Z519 u3 3) u9 9) u27 27) u139 139),(R (R (R (R Z519 u3 3) u9 9) u27 27) u139 139)⟩,⟨Z799,(R u121 Z2936 121),Z799,Z799⟩,⟨(R u56 Z1200 56),Z3972,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z2052,Z4145,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z593,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z593,Z593⟩,⟨Z945,(R (R (R Z3236 u59 59) u64 64) u191 191),Z945,Z945⟩,⟨(R (R Z1390 u89 89) u95 95),Z3994,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩⟩,⟨⟨Z293,Z2258,Z293,Z293⟩,⟨(R u7 Z722 7),(R u101 (R u85 Z2742 85) 101),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1022 u82 82),Z3914,(R Z1022 u82 82),(R Z1022 u82 82)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z4038 u27 27),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z342 7),(R (R u46 (R Z2353 u38 38) 46) u174 174),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z775,(R u56 Z2808 56),Z775,Z775⟩,⟨(R u7 Z1149 7),Z3948,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1818,Z4077,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u37 (R u7 Z1973 7) 37),Z4119,(R u65 Z66 65)⟩,⟨Z529,(R u128 Z2480 128),Z529,Z529⟩,⟨Z803,(R u121 Z3037 121),Z803,Z803⟩,⟨Z1209,Z3978,Z1209,Z1209⟩⟩,⟨⟨Z181,(R Z2112 u106 106),Z4151,Z181⟩,⟨(R u93 (R u77 Z628 77) 93),Z2641,(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z958,(R u128 Z3300 128),Z958,Z958⟩,⟨Z1426,Z4002,Z1426,Z1426⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z2273 u106 106) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u77 (R u71 Z742 71) 77),Z2762,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z3924,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4044 u27 27),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u71 Z370 71),Z2392,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z780 u144 144),Z2843,(R Z780 u144 144),(R Z780 u144 144)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z3954,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R Z1866 u98 98),Z4084,(R Z1866 u98 98),(R Z1866 u98 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u71 Z1999 71) 101),Z4123,(R u71 (R u65 Z126 65) 71)⟩,⟨Z546,Z2541,Z546,Z546⟩,⟨(R u18 Z877 18),(R u121 Z3041 121),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1220,Z3984,Z1220,Z1220⟩⟩,⟨⟨Z186,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4157,Z186⟩,⟨(R u93 (R u77 Z644 77) 93),Z2676,(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨Z970,(R u128 (R (R Z3315 u120 120) u124 124) 128),Z970,Z970⟩,⟨Z1562,Z4009,Z1562,Z1562⟩⟩,⟨⟨(R u71 Z322 71),(R u46 (R u42 Z2330 42) 46),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z764,Z2784,Z764,Z764⟩,⟨(R u85 Z1105 85),Z3936,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1765,Z4066,Z1765,Z1765⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z2414,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z788,(R u56 Z2875 56),Z788,Z788⟩,⟨(R u56 Z1186 56),Z3960,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z4094,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479316 ok2479316)
