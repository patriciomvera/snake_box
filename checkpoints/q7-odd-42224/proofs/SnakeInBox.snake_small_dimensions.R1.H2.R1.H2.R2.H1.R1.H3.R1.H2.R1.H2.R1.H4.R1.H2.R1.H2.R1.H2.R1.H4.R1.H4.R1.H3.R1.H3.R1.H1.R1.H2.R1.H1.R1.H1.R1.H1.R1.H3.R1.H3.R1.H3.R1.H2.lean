import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2455474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597519) (lf 155653) (lf 155653)) (lf 1384489) (lf 132506252353737) (lf 69826438291503)) (node (lf 1302673) (lf 132503030849705) (lf 6241869851) (lf 69826371108926)) (node (lf 972865490711134344) (lf 1581121) (lf 141302345441441) (lf 3227973)) (node (lf 106113677910173) (lf 119311039013061) (lf 7047258185) (lf 126454038577176))) (node (node (node (lf 4630585349) (lf 14362001487) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 14564352197) (lf 1974385)) (node (lf 10805715085) (lf 101167217918116) (lf 6241755165) (lf 141304291655872)) (node (lf 33537319477269) (lf 869299194036617376) (lf 15772475619) (lf 3195219)) (node (lf 8264866511433774596240) (lf 1925325) (lf 132506789159081) (lf 139648446742556))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693858444) (lf 122610110881991) (lf 8892402629997261095088)) (node (lf 14161240211) (lf 105565532782744) (lf 69825364451415) (lf 3162383)) (node (lf 6375596059) (lf 125907840344261) (lf 1062975421309026468) (lf 3342703)) (node (lf 55528088969251) (lf 14027432077) (lf 15772442795) (lf 1597612))) (node (node (lf 6198790635083801870468) (lf 16040452263) (lf 6510288921) (lf 1126035161941164210)) (node (lf 118208171548823) (lf 4362592303) (lf 9371950412022486253726) (lf 3178789)) (node (lf 35736342749213) (lf 1646665) (lf 9076843046387410583718) (lf 15301927012)) (node (lf 125905692565637) (lf 1958095) (lf 132507057823917) (lf 15033860192)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 57727649128487) (lf 8855446076609906966728) (lf 132507192090855)) (node (lf 1433759) (lf 106114751766673) (lf 14832853203) (lf 140203773386943)) (node (lf 972878685320454280) (lf 35738221944865) (lf 9445746397716005126304) (lf 3227975)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 7584161833) (lf 11544002588))) (node (node (node (lf 4630814725) (lf 15301640271) (lf 4630814725) (lf 4630814725)) (lf 129204361732267) (lf 14497235140) (lf 62129722499121)) (node (lf 11879587985) (lf 12349513892) (lf 14832853149) (lf 3195139)) (node (lf 121506840682651) (lf 9445602264933327044768) (lf 486445941139456068) (lf 3277149)) (node (lf 2617548835) (lf 1925339) (lf 1925227) (lf 13087604776))) (node (node (node (lf 40133852274697) (lf 139653010145376) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 9076770979996205891734) (lf 811091)) (node (lf 1243008891726479364) (lf 4161241114) (lf 105785658223678075989245982) (lf 3293455)) (node (lf 3468267126628559306774) (lf 13758931077) (lf 57731273252903) (lf 10201653272)) (node (lf 99517145063587) (lf 15906611405) (lf 62129722712165) (lf 14362706006))) (node (node (lf 95118293082253) (lf 62125695688745) (lf 14564384921) (lf 17114816747)) (node (lf 1253401) (lf 69823350956063) (lf 53332555735073) (lf 3326245)) (node (lf 18143888220177) (lf 3246987285079943315464) (lf 62129454243941) (lf 85772107743256)) (node (lf 1368103) (lf 62128917192781) (lf 1080994218402152620) (lf 17047126142)))) (node (node (node (node (lf 1335431) (lf 13422420040) (lf 1335431) (lf 1335431)) (lf 468400752277372936) (lf 6107619411) (lf 132507192058031)) (node (lf 1187857) (lf 132504104607913) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 10404368998033204142098) (lf 35738154827808) (lf 6913040483) (lf 3195211)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 128108608659657) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 16107044943) (lf 13221601413) (lf 13221601413)) (lf 95119232770189) (lf 48934106488855) (lf 508966138500743216)) (node (lf 1543675923) (lf 311318) (lf 14832738461) (lf 3285391)) (node (lf 120957017759898) (lf 1728707) (lf 130307497681093) (lf 3318163)) (node (lf 11208532131) (lf 6241787981) (lf 7449960547) (lf 117659019165736))) (node (node (node (lf 9740205143287027277828) (lf 131956831289446) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 7449600047) (lf 53332287348809) (lf 2023635)) (node (lf 47830433718291) (lf 532541) (lf 140202833862871) (lf 3211543)) (node (lf 10671579287) (lf 56630687899719) (lf 495453140528414758) (lf 1474695)) (node (lf 99517413531813) (lf 1695823) (lf 62129722662989) (lf 16107536496))) (node (node (lf 918828891648401540) (lf 62125695639569) (lf 15101272265) (lf 884796)) (node (lf 48929945346057) (lf 8523341871) (lf 436900846807679008) (lf 3326247)) (node (lf 35736342700049) (lf 3837319128084159954952) (lf 7584161895) (lf 105563317338136)) (node (lf 6912548903) (lf 62127843385361) (lf 1957999) (lf 13893107776)))) (node (node (node (node (lf 873787397950718084) (lf 125357748158536) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160357) (lf 1794259) (lf 140203773452463)) (node (lf 3288604689) (lf 12148170915) (lf 6510321755) (lf 141304358904001)) (node (lf 119857371906203) (lf 141300197744801) (lf 6913024035) (lf 3342667)) (node (lf 123705863905425) (lf 876623) (lf 128108608430249) (lf 123155772080156))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 423386749323591750) (lf 141303419314353)) (node (lf 369309464572100627) (lf 106115288703129) (lf 53332690034719) (lf 3178761)) (node (lf 2214846487) (lf 55530236715013) (lf 130307497435301) (lf 3211631)) (node (lf 12013854883) (lf 7315628109) (lf 15906726115) (lf 131952670539816))) (node (node (lf 92919001391241) (lf 11745452199) (lf 48934106505241) (lf 2056371)) (node (lf 5838725143) (lf 532543) (lf 140202699612319) (lf 3244315)) (node (lf 14966579351) (lf 127008023060679) (lf 128108608413863) (lf 1105999)) (node (lf 125906229469349) (lf 909391) (lf 132507057873125) (lf 13423247432))) (node (node (lf 647199) (lf 11216124835161333678096) (lf 1008925627905540248) (lf 2089087)) (node (lf 396334361072549896) (lf 140200686117039) (lf 123710025212065) (lf 3178801)) (node (lf 87045020344130017658339344) (lf 119311039013063) (lf 57731273269289) (lf 13892780056)) (node (lf 127004935774371) (lf 101553901350691461298487312) (lf 69826572574823) (lf 126456722931776))))) (node (node (node (node (node (lf 286739) (lf 1695939) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 123709085524113) (lf 110620845065368920025317422)) (node (lf 1433745) (lf 132504104607919) (lf 6376087635) (lf 140204578824415)) (node (lf 972878685320454294) (lf 35738356260913) (lf 9445746397716005191888) (lf 3260741)) (node (lf 123705863954589) (lf 114912455598217) (lf 7047258153) (lf 131951596797976))) (node (node (node (lf 1409392645) (lf 14362992726) (lf 1409392645) (lf 1409392645)) (lf 1400875) (lf 14832836805) (lf 62129856946257)) (node (lf 14026940557) (lf 12349513906) (lf 12839366271999406604316) (lf 141303352131776)) (node (lf 51129505521685) (lf 1153027620231119024) (lf 15504007331) (lf 3227987)) (node (lf 8265006124671624773776) (lf 1794255) (lf 1049465172316979368) (lf 11544100904))) (node (node (node (lf 40133852209157) (lf 125359358771296) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (lf 945853788618670227) (lf 4228358187) (lf 69825364418591) (lf 3211535)) (node (lf 4228112407) (lf 15369576645) (lf 1062977070777794724) (lf 3252619)) (node (lf 55528088969221) (lf 14832738501) (lf 16846250155) (lf 13423181896))) (node (node (lf 7379382255801213173892) (lf 16040583343) (lf 5973286937) (lf 17114783975)) (node (lf 711652314142883974) (lf 4362592287) (lf 1843297) (lf 3195173)) (node (lf 35736342749209) (lf 44535120453701) (lf 9076870068535266164902) (lf 15436144742)) (node (lf 125906229436549) (lf 1712209) (lf 132507057627309) (lf 15302295652)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 8265082710607389065360) (lf 140203907735787)) (node (lf 1695903) (lf 132504104607917) (lf 14832853147) (lf 9445881521099734106334)) (node (lf 1269787) (lf 35738289143856) (lf 9445746397715736690848) (lf 3260743)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 62129453998121) (lf 12080873500))) (node (node (node (lf 11074084997) (lf 15302516836) (lf 11074084997) (lf 11074084997)) (lf 129204227498147) (lf 14765670596) (lf 508967238281003088)) (node (lf 14027071633) (lf 4228177943) (lf 15101305037) (lf 3227907)) (node (lf 121506572230797) (lf 1153027619828400288) (lf 486445941139456036) (lf 3211615)) (node (lf 6644080675) (lf 1053962173398220994) (lf 7449976939) (lf 109962437656616))) (node (node (node (lf 40134926016521) (lf 126459138850916) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 9076798002144061472918) (lf 802898)) (node (lf 1243008891927830532) (lf 4026875930) (lf 123710025195735) (lf 3326223)) (node (lf 10805829783) (lf 15369543813) (lf 56631493189671) (lf 10470088732)) (node (lf 99517413499043) (lf 14832738445) (lf 7584194667) (lf 15033794656))) (node (node (lf 95118293049477) (lf 62126769446959) (lf 123709622509769) (lf 17114816731)) (node (lf 18143619768341) (lf 516143) (lf 436900847076180048) (lf 3211559)) (node (lf 35736342732825) (lf 3837283095438648967176) (lf 7047274597) (lf 92369177608216)) (node (lf 2751782947) (lf 53331750395921) (lf 1080994218401956012) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 13893173320) (lf 1335443) (lf 1335443)) (lf 468400752277356552) (lf 5839151123) (lf 140203907735727)) (node (lf 2214731785) (lf 132503030800529) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 120407194837147) (lf 106115691389105) (lf 7181475939) (lf 3244363)) (node (lf 123705863938193) (lf 647245) (lf 128108608659625) (lf 10469629980))) (node (node (node (lf 13221798021) (lf 16107823216) (lf 13221798021) (lf 13221798021)) (lf 97318390243469) (lf 52232641470535) (lf 141303419363561)) (node (lf 5570207763) (lf 4161060886) (lf 1826911) (lf 3293443)) (node (lf 120956816408716) (lf 1859779) (lf 125909316706469) (lf 3342687)) (node (lf 11476967587) (lf 7315529805) (lf 7449960491) (lf 123156577386536))) (node (node (node (lf 9740205152083120300036) (lf 139653412798566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11879702695) (lf 6510288983) (lf 2023603)) (node (lf 2080579607) (lf 499741) (lf 123710025162911) (lf 3227927)) (node (lf 12819095707) (lf 1468220762757857351) (lf 468430992672604198) (lf 12886007872)) (node (lf 95119098552453) (lf 663631) (lf 7584194637) (lf 17047060606))) (node (node (lf 253969) (lf 62126769446929) (lf 15101272217) (lf 753724)) (node (lf 18143619751945) (lf 8523341855) (lf 436899747296051232) (lf 3195179)) (node (lf 53328528744465) (lf 114912455614661) (lf 62129454243913) (lf 13087473688)) (node (lf 6912532515) (lf 62128917192721) (lf 62129856929895) (lf 117660629778496)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 1728659) (lf 8855513644349823500462)) (node (lf 5436088337) (lf 12148170899) (lf 6241869853) (lf 141304358772929)) (node (lf 119857371898002) (lf 106115288670369) (lf 15504023779) (lf 3178833)) (node (lf 123708011454617) (lf 1486246157188972620) (lf 132506789388489) (lf 125354795368476))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 8707655931444491223180) (lf 423386749323591702) (lf 132506789224625)) (node (lf 10403111059) (lf 101716973658265) (lf 69825498701911) (lf 3211529)) (node (lf 4228128799) (lf 1459208065542299652) (lf 1062977070778040516) (lf 3260783)) (node (lf 12013887651) (lf 14027432133) (lf 16846266603) (lf 139649252048936))) (node (node (lf 110511187435657) (lf 12819226795) (lf 5973401625) (lf 1859795)) (node (lf 10256777031044749778962) (lf 4362592303) (lf 140202699579551) (lf 3326235)) (node (lf 14966841503) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 1695879)) (node (lf 125905424130181) (lf 1712335) (lf 132507057873069) (lf 1474639))) (node (node (lf 647215) (lf 106114751783085) (lf 1794139) (lf 8523726942)) (node (lf 396334361072533512) (lf 140200686117023) (lf 123710025179297) (lf 3309873)) (node (lf 87046200935750735069642768) (lf 128107132035271) (lf 7584161893) (lf 117657945423896)) (node (lf 127005338443943) (lf 132505178579145) (lf 62129856897071) (lf 131954281152576))))) (node (node (node (node (node (lf 141839281831940) (lf 14362894422) (lf 141839281831940) (lf 141839281831940)) (lf 22542605918217) (lf 132505178546321) (lf 110621361578709332567638062)) (node (lf 1695889) (lf 106114751766697) (lf 6376087579) (lf 140204578693311)) (node (lf 972878684850667656) (lf 35738356260897) (lf 8302034753247350751392) (lf 3342661)) (node (lf 106113677910169) (lf 128107668906181) (lf 57731139051561) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 15033172047) (lf 2483200005) (lf 2483200005)) (lf 1342130966160039970) (lf 120960776290500) (lf 62129856946225)) (node (lf 10805715081) (lf 101167217918116) (lf 15101305051) (lf 3162371)) (node (lf 51131384602653) (lf 1153027620231119008) (lf 1876069) (lf 3277139)) (node (lf 8265006124671624741008) (lf 1925327) (lf 1080992019110232232) (lf 12080971816))) (node (node (node (lf 40134925950981) (lf 126458870415456) (lf 40134925950981) (lf 40134925950981)) (lf 3288719403) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (lf 15944596496403) (lf 4228358171) (lf 105784551419033653416149022) (lf 3244303)) (node (lf 6375596055) (lf 13490495621) (lf 1892455) (lf 3187075)) (node (lf 1315073083908046852) (lf 15906480325) (lf 9224444023324234498218) (lf 1409103))) (node (node (lf 7379454313395251101828) (lf 1450033) (lf 15101272279) (lf 17114783959)) (node (lf 963857191877664902) (lf 8523358271) (lf 53332690051153) (lf 3227941)) (node (lf 53328528793625) (lf 44535120453641) (lf 9076870067985174806694) (lf 16107233392)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 130307497500845) (lf 15436513382)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (lf 468400752277372964) (lf 8855378520966094717072) (lf 132507192090799)) (node (lf 1695919) (lf 132503030833297) (lf 14967070931) (lf 9445881521099734106302)) (node (lf 1946378259) (lf 35738289143840) (lf 9445746396616225063072) (lf 3342663)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 7047028777) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 15435874383) (lf 13221568645) (lf 13221568645)) (lf 95669055742114) (lf 14765719748) (lf 508967238281003056)) (node (lf 7674638256168252833928) (lf 507942) (lf 15101304989) (lf 3252619)) (node (lf 87971467575436) (lf 1614019) (lf 468429893160960036) (lf 3244383)) (node (lf 2886000675) (lf 1679437) (lf 7315742819) (lf 11274936360))) (node (node (node (lf 40134926082057) (lf 131956697071716) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 9076798001593970114710) (lf 2056439)) (node (lf 1237015) (lf 4161093658) (lf 140202833862875) (lf 3227925)) (node (lf 12819112095) (lf 8412634141899923931268) (lf 61029808136231) (lf 11275395112)) (node (lf 125905692565667) (lf 15906480269) (lf 7315742821) (lf 15302230116))) (node (node (lf 112711552966797) (lf 35737416572945) (lf 123709622509721) (lf 7315628093)) (node (lf 13745439023113) (lf 516127) (lf 436900847076180000) (lf 3227943)) (node (lf 53328528777241) (lf 3837319124235667931144) (lf 57731273498697) (lf 11543969816)) (node (lf 56627600613411) (lf 62128917192777) (lf 1067481769849749676) (lf 109964048269376)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 1522266157846519826) (lf 140203773485287)) (node (lf 3288473609) (lf 132504104607889) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 120407060603027) (lf 106115691389089) (lf 6778806307) (lf 3260747)) (node (lf 123708011454621) (lf 745549) (lf 132506789404873) (lf 13892812828))) (node (node (node (lf 1122439) (lf 17046683727) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 47834326425623) (lf 132507191877809)) (node (lf 1812127763) (lf 4161060886) (lf 53332690034775) (lf 3326211)) (node (lf 120957017759884) (lf 1613893) (lf 130307766132933) (lf 3195245)) (node (lf 12013838499) (lf 6241755205) (lf 495455339820105770) (lf 125355600674856))) (node (node (node (lf 92919001325701) (lf 139654083887216) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 53332287348761) (lf 2056419)) (node (lf 5838675991) (lf 4362575901) (lf 140202833862815) (lf 3277079)) (node (lf 14966579355) (lf 1468229558850879559) (lf 495453140528185382) (lf 1597575)) (node (lf 125905692598437) (lf 647239) (lf 7315693645) (lf 12886376512))) (node (node (lf 385041) (lf 11215908654132681310224) (lf 14564270233) (lf 7248511036)) (node (lf 396334361072549908) (lf 8523341871) (lf 123710025212121) (lf 3309867)) (node (lf 53330676293657) (lf 119310502125765) (lf 7047274569) (lf 109961363914776)) (node (lf 6912598055) (lf 101553310987325458780586000) (lf 69826572574827) (lf 123158187999296)))) (node (node (node (node (lf 1409359877) (lf 131954818023496) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 14698602707) (lf 9372026984762365821102)) (node (lf 5436219409) (lf 98968060313746) (lf 6510321741) (lf 141303419248833)) (node (lf 1286173) (lf 141300197695665) (lf 15772459235) (lf 3211601)) (node (lf 123708011454609) (lf 1695949) (lf 132506789388457) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 396364601467912214) (lf 9445818464107210014928)) (node (lf 12013723795) (lf 106115288604825) (lf 53332690001951) (lf 3227913)) (node (lf 6375612447) (lf 1459221259950268420) (lf 1062977070778040484) (lf 3285391)) (node (lf 8338730055520019054755) (lf 14832771277) (lf 15906726059) (lf 1474732))) (node (node (lf 110512261177481) (lf 16040452267) (lf 6510288969) (lf 1859763)) (node (lf 87421443301523) (lf 4362592287) (lf 8265145767599913156766) (lf 3178785)) (node (lf 1318945) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 14362402902)) (node (lf 99517413499013) (lf 1695943) (lf 130307900350637) (lf 1695924))) (node (node (lf 1216014783430770704) (lf 132503030849709) (lf 6376104027) (lf 8523726910)) (node (lf 119309428072601) (lf 105565935485086) (lf 123710025113761) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 114912455614601) (lf 62129454227529) (lf 123155503644696)) (node (lf 783718705347707014) (lf 132506252353741) (lf 69826572574767) (lf 139650862661696))))) (node (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 132506252353681) (lf 110621361574202983892762670)) (node (lf 1302663) (lf 132503030833321) (lf 14967087323) (lf 140204310257855)) (node (lf 7969822190145161576584) (lf 35738356162593) (lf 9445746397716005191840) (lf 3211591)) (node (lf 123705863954585) (lf 128107668971721) (lf 7584161865) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 15034081376) (lf 4630683653) (lf 4630683653)) (lf 96218878664867) (lf 14765719762) (lf 62129856716849)) (node (lf 14026940553) (lf 12148162724) (lf 123709890977949) (lf 3187075)) (node (lf 51131384569877) (lf 1153027620231053472) (lf 59930162274341) (lf 3342675)) (node (lf 1335331) (lf 1925315) (lf 1080992018976014504) (lf 105564391079976))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (lf 15944596496389) (lf 4161241130) (lf 105785658228184424664121374) (lf 3260687)) (node (lf 6375858207) (lf 15369609413) (lf 61029942616103) (lf 3219847)) (node (lf 1315106069256880132) (lf 13758931085) (lf 1941613) (lf 1695916))) (node (node (lf 95117487743109) (lf 35737416622121) (lf 14564384969) (lf 16577781975)) (node (lf 963857191810515078) (lf 69823350956079) (lf 53332690051105) (lf 3309861)) (node (lf 53330676293663) (lf 3837319128084159971396) (lf 1908841) (lf 17046757502)) (node (lf 8412526037914533249156) (lf 62127843418185) (lf 1080994218402152652) (lf 16107602032)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 1728595) (lf 140203907735783)) (node (lf 927837191354318982) (lf 106114751733905) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 6107144219) (lf 35738289045536) (lf 1859683) (lf 3162443)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 132506789404901) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 15436734566) (lf 11074117765) (lf 11074117765)) (lf 128654538793122) (lf 1761367) (lf 508967238012370992)) (node (lf 1204243) (lf 507926) (lf 123709890863261) (lf 3260675)) (node (lf 990879889489084556) (lf 1630403) (lf 486445941139210276) (lf 3277151)) (node (lf 441375855776923683) (lf 5436448837) (lf 7315742763) (lf 13892911144))) (node (node (node (lf 9740061028098951421956) (lf 139653278580836) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 7449468967) (lf 1777753) (lf 2023651)) (node (lf 1677910035) (lf 4362575901) (lf 123710025195679) (lf 3277077)) (node (lf 14966595743) (lf 1630279) (lf 495453140528414790) (lf 1409159)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 7584194661) (lf 15436447846))) (node (node (lf 918820095555379332) (lf 62126769446953) (lf 119311441666201) (lf 884828)) (node (lf 18143619768329) (lf 1040447) (lf 436900847076114464) (lf 3309863)) (node (lf 35736342732817) (lf 3837319128084159971336) (lf 57731273498665) (lf 12080840728)) (node (lf 3154452519) (lf 53331750363153) (lf 1080994217999302828) (lf 12885549120)))) (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (lf 101716168319113) (lf 1761491) (lf 140203773485231)) (node (lf 5435957257) (lf 8855234388183685070992) (lf 1810525) (lf 141304358904033)) (node (lf 120407194820755) (lf 141300197744825) (lf 7181492323) (lf 3293515)) (node (lf 106113677861009) (lf 745551) (lf 132506789404841) (lf 117658213859356))) (node (node (node (lf 1237127) (lf 17047347326) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 52232641372183) (lf 141303419347177)) (node (lf 5570224147) (lf 106115288703145) (lf 69825498701915) (lf 3350935)) (node (lf 2214846491) (lf 55530505183301) (lf 128108474179749) (lf 3309933)) (node (lf 11476983971) (lf 7315497029) (lf 16040960235) (lf 126455112319016))) (node (node (lf 110511187370117) (lf 16040468655) (lf 5973401673) (lf 2056403)) (node (lf 5838659603) (lf 1564735) (lf 140202699612375) (lf 3326231)) (node (lf 12819095703) (lf 1468229559387799623) (lf 131407277777095) (lf 13422878792)) (node (lf 99517145063557) (lf 778319) (lf 13429734148749317144652) (lf 1597620))) (node (node (lf 647185) (lf 11216124826914795094032) (lf 123709622395033) (lf 7248511036)) (node (lf 396330512580509704) (lf 8523341855) (lf 123710025212113) (lf 3326251)) (node (lf 53330676293649) (lf 110514274869385) (lf 7047274537) (lf 10201194520)) (node (lf 10847144907794660253730) (lf 101553901283135817486237712) (lf 62129856929839) (lf 125357211287616)))) (node (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 14430134419) (lf 9372022478413690945710)) (node (lf 2951695242168969035784) (lf 101716973740197) (lf 6510321693) (lf 141304291786976)) (node (lf 51129505521691) (lf 141300197695649) (lf 15369789603) (lf 3342673)) (node (lf 7084274890716363292816) (lf 1794253) (lf 128108474212521) (lf 131951865233436))) (node (node (node (lf 22541129293829) (lf 131955757547606) (lf 22541129293829) (lf 22541129293829)) (lf 1062944631225090188) (lf 423386749323493398) (lf 9445818464107210014896)) (node (lf 12013756563) (lf 101716906541208) (lf 69825498701855) (lf 3326217)) (node (lf 2080595991) (lf 13758963909) (lf 1044961022799544484) (lf 3309935)) (node (lf 1351717) (lf 15906513101) (lf 16040943787) (lf 12886310976))) (node (node (lf 110512261243017) (lf 12819226791) (lf 53332287234073) (lf 1728691)) (node (lf 118207768879251) (lf 8523358271) (lf 9371954918371161129118) (lf 3277089)) (node (lf 18144022470681) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 15033491552)) (node (lf 125906229502117) (lf 1827023) (lf 132507057823949) (lf 14362771542))) (node (node (lf 1187975) (lf 106114751783081) (lf 6241869907) (lf 8523595838)) (node (lf 828750302635278472) (lf 139650795946142) (lf 123709622460577) (lf 3195205)) (node (lf 88521357631641) (lf 128107668906183) (lf 62129454227497) (lf 125354526933016)) (node (lf 1035923583015338118) (lf 132505178579089) (lf 69826438324327) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p2455474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc00246af8d5e001235ac6b50009263e4c7899290f71a7443d471187b21c42489c475122524362b5890c93bb0a6447148e98b3a23a2302c3d90c090fde1e983f68c070f64301460787b2181a264c3d7099113161eb84c4898f0f5c26343f587a60fd21fcc3d307f126161f0898491c30a644704065806a0192030c03500c1018e01a8062881b0f6c206440b87b6102a204c3db0811039e01b80e681c700dc07140e5806e0392440c2591101186e1f0861a83fb00e40fe41ff807207fa26fc3df09bd0d36196834c8c3b0f8430e44e187be138226ec3df09b90d7e197835e86b70cbc1ad461f87c2187a1aec32f06b924261ef8908913f00dc44f49db8a2215424ecc4d10a0d275e33383590ab51b1e363807c93ab035415846a98d5200124e9c5f90cf927460f8820e939f160c2c4884c939b18ac31885f504e222aa115c22b0471232e25986948d6f07dc1cd86b70de102a605488ca93971344200846b0a05272626a85090c6a1a4213ec28d04fa023a355c111000a1aac36c47118736180c38887470e71271e1e483cb0479271602f81089387182c34649c18b9e19ba4dfc3bd0792190a4dec5e10a8526ee26184c1115526e628f8540936f17c431546dd8dba01f20d7c1eb035d26d6329844c82f301f40bc86dd8d821d1436e49b38bc207542a142ff8106020417f444b8c2a1a32222c4450ca2112a371c7470dc526c63338359089526be0f481f1124a1f3a363c73d0d8d26b615f83209357183c488897c935306fc120499b8bc6190a4c9c9931335269e2ca860f0c8926960ae83269347176c321487b89f2067443d88eb0c261a424d0c03d071d267e11585c4933b125c339499b8c8a191c1e485b7075512262448487088526662f8889c932f0f841ef87af105e1a444cac2d710bd222e445858d0aea1eda4c9c32d065e0e22445c88b0f5526463a6858d0ead09fe147827e8d27016405646918d261934348498f87c20f6c322498d87da18c24c5c59b0a7526260668446930f146c4be49858a36147430f4983882212d421c46a58e8a1a9400247018e861c024c0c15d09e525fe06a80f68d7b1d0c35e497d8cc6183c2ad497b885610b420b847892f3127c3394977856e0aa238cc719073525d6328842492e7105c233842692e30fbc1b7496f85a219ca4b6c2d9061925ae1bb842892d310a432f82a692cf196c2b24965854a197c214496381a6033c436496187da0dc24afc3350b8e15024aec4b30899256e06a82ae92b30d442a94861851209ec047427584ea218403e49578be2190a49fc45f127d1b0e361807c92ab14442a749538cae10aa4a8c1550235253e0f8894d85b20ab2150c1d9056e0a824a5c1df054d25261e38540928f163c29e494587da13ca4a1c2cf12851c4e389839a928705ac18649418a2214a2495c0bb125524fe0b6893d809a03ea49dc11b026124e62c9853c926f01b409a42cb84460b2a49ac5a10c8d1ca61a385408e2b1ca4358c39b0d621c52499c06d048124c60f782eb055924be32b833f08ce1092496c259036e08ba495c151023524a6026846301ed249e2c583ed06dd249628d866706b216442b0487f86460cac17d887e9247164c10e492183e215e4107491f8b9e19c248ec3470849246e28d83430b2214fa0edc1db069614fa48cc2e50615245e140808e922b176428e853a9227015c1a2838c92231954346490f852a0a0c047470f880a023a353c6a70e1e0e6a486c5110a55242e2d585b10a5124260aa848f09bd241e1b6809706cd241630982810c89240e0c6818f0fe9240617782ae91ff125c21548fd868614ea47dc711073523e626886650d1d23de17787fc91eb105c21346b78d6e1c62479c4bb0cfd23c60c680fe91df11d408048ed8cb6109a475c2f905f6023a474c28703aa0882473c4170cca1122472c51b0a75238e0e582a691c3072c15048df85ca19f246ec1d1050e0882385c73d0e15236e287852c91b30b6418748d786b2199c22448d5868614fa469c7f9119e1fda468c7f9119f14442b5852c919b0064196832f0719232e12a814d011d09fe13f808e9193072415048c785320a82462c419084d230e1a185409183196c21448bf8cca111a45ec28503a20adc10d48bb91760a1414387fa91771efc14887d08de71d1c37948b985760af43ea48b78cb6109245ac41b018522ce23a810491630ae415d87a6915f0a4432248ad85de19fa455c07d07361b0c3a3871091530cd421448a78cb6108429f48a5895a109a451c4170891228614d82a2913f054405d80e2913b12cc33d489b882e111a44cc1530929225e0f88550912b178414682410146191a449c45b1029224620b8442911f171c338488d8836109a445c5771035222603e80530d821d1435c4887892e19ba442c70d0d9701f435b86ca9107127c2764881836e07fa43fc191011d21f6145832690f706240ce808e90f3105c22648778bc2077c29e41b3848208f40d9822e90eb05d4186487380d20902438c2b7064521be004801303c921b6002807d0d521d1c36146ad800a1aae35686aa90d7020404182fc90d300141cd86ab0e861c4a433c2bd06552196168867090c701f413b88618d821d1437c43a7874e006242fc1f10559115606a8455087921760fa85fb0aa1216e42d845308ba205242dc83908ae205a42cc45308c21dea42bc3430849) (q (ReplayFast.packedGroup 6 0x15cc1a8836e95fb077c56b4afb866a14a257cc1bf054d2446331860f0d2e24442b24af787da13c257ac3510aa917461cf834c8b9317242e84af3882e1092578c0cd08892bbe324854e95db14843304aeb868a10a24ffc3f313fd18f6323863d04ae187a574c3510a9d2b9e1f6858b0c5d2b96147832a95c707c44ea4ad7854a259414d829915ad2b8628d856095bf0334259888095bb197c2134adb83b225da56cc2a70cba0a6c14c854115af0d2c1964ad585c6059c1864ad384be09843464ad18d521c1c1a949178526245a05ec0bd01cd200e40183c313d9266e02080c701f50ffe208841310d10a3614683ff13352b3e1a188c10a7d2b3630b868c94b307c42a885f114b20ab2565c1f104212b2625d867a958f173c4324ac585160caa561c26103f92b060ef89bc957f0b2405a8abd858e0b242d781110db61c6255dc2a305520a6c14c81df1573078c39a4ab78b62192a55ac2ef11e52ace177885e95630bb417586b2955f01c409a4aad8a3621da439c28910e52aae034813495530c94195828911d504e609c814509d904de16e8137061929e60238a7901f52a9e127824b04192a960e3820e826f04dc1644aa38c0e18ba550c24b0e212a7e2898528953b207441f892510a12a6e0698a628dc319242a946a58d4a1b8254cc60b0cd21a2a54bc3d907aa143c28d854f10592a5638985150d590aae15582109527099c173830a952309444554a8f8b9619c2546c2d10fa92a2e177867c95130bbc16647378bae0e6c39b4a8784f20842542c2a705360a6400c4a83813203ea0b8c17106212a060b280d301f11c562fa867c89471c542514a7f827e0b2253ec9010fa529ee2e9866e94f309c404d863094ef0f4c1eb84ea94eb050c09f82cc94e70f4c1ec862a94a714545294a718f8a22aa537c829115529b620e866094d71be413c49c9864e27244874a69855a27d415746e18dc2071a533c659054d299602081c30425298e17682ae94c3011c0b480fa94bf20cc00b800d002a006252ec265064d296e0ba831094b30b5c3464a5784de1efa52ac2f705ea1b0a529c1c10a5529460a180f487d318c41f483f30d85293e106801f042117de35486ad0d8617dc3894a4d809a083a525c5190aa5292614d82a6948f12e42764a4585820aa2521c3d307b218ba520c175147928fe19883330cc128f61e983d709e128ee020802904251bae35486ea9473210c0ef87ca946f0994106416382c60b7418642db84ce0b6c1854a3584da05c41874a2d82e628b24c5c145131528ce09d813d0cfd28c636e817c945f0f641eb867a945b011c13883f3013d285e25f898a87d318c431683e9142d0bc617885fd0cf928963d78a24945717c42ae4a2983ba0aa22e8c5d10e25289e16f867e944b003400b80150e75288e2fc867a94431724289852a93170bcc33f43418682262a50fc3410b2214ea50ec2df128528063f88a0093f300344fc46a787ee1a9c38d4a038fba280a50dc2570c3528661f783e51415285e2fa8722942b0cd4509c34f06cd2846359870906a9283e0f8856f141b14442a94a0b896e12fc4554a09808e05cc07d4a07809a162c109496792ce1132502c041041d27f600689fc9407005c00a800d0f1d280600b8015001a1ea24ffc3e91155001600286f5044927f600a80170e6927ee177890113ea0ab24fcc017002a1d124fbc04d08be249a4fac1ef13e91b6636c811093eb07ac4b1488587aa22141ab49f381020a5a4f8c6630c2a156a4f7c8430b061eca05dc1510176039a4f6c657084d27ae13585cb115527a630a85210b89279e37e886c93cb0a1415e83208bcf0d2c01985e70481278e3b9845b0e9527863af84610ee5277e42c883908b61df24c9c78508c6207a449c99311261dd24c9c45708c61dea4a2c8fb0efa118c40b48fb88c211743ba4881888a111c333835c901f1474330480d878e10aa405c3c9078a10aa404c5130c95201e28a864a900b1ed42e787b89007195c2144801821203fc23480e68fff197c215455f8abe193c2b147eb865a10aa3ebc03100dd1f0622e894480331d9400c475f8ebe1f5a3b9c7490ee51ea63a987c08f1f1d443d4474b8eba1e3a3a3c7630e8d1d163a587448e871d843a1473d8ece1cf239dc74d0e751cd63a787348e631d5c39843ab8eb60eaa37ec7590df90cbe01d832e8eab00e4440435f87ba0d7a1adc3dd06b50d761ee835c8e4f1d6c393435787aa0d5a1aac3d506a90d4e1ea835287571d541d54017802e0eaa006c00d0755005600a83aa8033203400c47d7900e00623b9c77300311f063f580188f531f5c00c478f900a00623a3c80b00311d163c780188e87202400c473d901e006239dc7a900311cd63e080188e631ffc00c47279006006237ec80100310cbe197801886630cc400c432d865a0062199c33300311ad637e86b48def1bf437b46f18dfa1bc2374c6fd0dd11b6e37e86da8daf1bf436b46bf8dfa1afa1cdc731073501f6398807c800b1cc400246af8e7a1aba392c73d0e751c0e39e8702882b1d0c20a46ed8e861bb2372c7430dc91b4e3a186d28d9b1d0c36647098e861c22362c7470d891c8e3a388fa8d531d1c35447218e8e1cd237fc7470dfd1b063a286c0882b1c8c20a47178e4e1052364c72508291b16390841487371c5c1cd407d8d9201f2360c6c100f91ace362807c800b) (ReplayFast.packedGroup 6 0x17be32b844c85fb1f1c41982fd0bde0f6c1f0864105161fc416c828b0fe209945ec463983c2073439342fd8fba208c17e882705a20f4431c883705ca246433f867d0ce219cc18685ab04960ee423e8a33013222aa43cc39d054e238c43c8bda8c7317bc41983db07be0f8434b86430d2209945e442fd904617bc5cd8837106618e404683a505fa1f1c1538239053208ba17ec823173620dc168899d0602023404583df073a0f845ed86510cae0bf25edc42b084e14dc0198385069918e6132863907be0f8434882d717b30b441854b9b89c6208c18085ef10660f6c1f086790d422e6c3214bd783e20aca5cdc26516af0b4448c482390461ebc3f889978f8e1f744b3c1d112ed208e3f885ef10660f6c1f088231736209a411c7f1104620ca21ac64b086a154a411c20107ba0f7c1f08823106e1a643488b57132d208e1ee83df07c20bbc5dd890111e6217c0f480cd1046259c4174bd5839607743934b9b8d3a2f64321487983ba106c39345638cca158a2f7c83317aa17bc31b83dd07be0f845eb8879106e1a445abc66305ae2d5c156865503d2159243cc5ef1066165440985c717aa18dc1ee83df0cde125c5cd882705de240447980cd10f12e6e1ed83df0a0614242328473089e05744118b9b0ef12f5e100882f03e2265c5dd88368bdf2f544198bd717b61a6441b8ab3105e17bc0f48bba97b70f6c1f0864517b30a2c3e34bd78b8e21943f842fd85fa1a525eac7af0f8e1f742e381d10ce20b444bb87f0843b16740ec821c97a711144114bd1819e0ac243cc8230cce21e24b3c66712cd2f3e1f6862a979b03bc1084bcb8d521c741fa4bc985ae0c2a394c1cd0bca1ca25e3c7b304de211a5e2c5dd17892e6e06a8b9a978b179400b4bc38fce274c3f24bc18b9e14ba5dfc33f096210924b8c04b12e12ef60988133014201c25ddc2ef05592ee625b867b0c4613aa5dbc66b16b52ed61a587fe877f19141df863e972f10ac4bd859b172d2ece2ce821e9763073c1534baf8ffe0a9a5d6c6990c161a425d5c04701f12ea603e873e974f0cac192829511d5270e33489c2974b176429e4ba38b8e221a1d3c0350552228401583a705320a8a5d0c47311192e7e2ea849d0ced2e765a286710ce6175424c88aa9737013407c46dd8cc6157c2ad86550a462cfc0fe417b8dba05ea5ccc5e50a812c660f8804d1632217a515c1e914552e5e32d853a9183230429d4b958af618ba2f3c047163d0d261a485e6972301245c84b93807200ec2af45ef87ba0f842af45e98bd20e842f74b0584e62c124e6ca73139909de18182768bef0f642fb4b3b947a2cea4e4c69d1391179e01885e69723117c4b84a1987ae28622fec3d90bf927fe1e989fe96170f5c58549bb87ae26ea505c3d714152cc62c78b3084bf198c12f4b8f906a22aa5c6c79311552e2e16989789357198c4d54b5b8d322d6a4a3c51b128d287e28d8a1e8683177c1a04b378b2a2cda4f4c66913d127c629089f093fb1f1c4fe4559807215623ebc3c70fad0d7e01d835e86bb00ec1ae412b821604ac166822304792dfe41b800d16fd2e260eb82a4967b2cf40734b87814a01925c2c34308512e0e1f6836697031294255801696ff20dc00b80150e792df61dd840c8ae715cc1a88aef95de10f2570c59315c12dee19a836686b700ec1ad4b798cbe110a5bbc52303f21572506c56d141925662b6851112b12c4e5a28b1296eb0fbc1b84b73866e0ce44344b718c7e19141df80ab08152dbe195832305f22cd25b6c68d0d16056c26e4b6b88362da432f82a496d307240eb8330878710a421383c306992d9e14d82a496cb05b424f84f283a7074c1104b6385ce180433e4b618392075c39e48c9853223225afc71b07ed2d7617789d296b70be4309868c8ad3173c28885690a552d6614d87a896af0f841ef868a96ab05d45a7437f8aba0dfc2b24b5388ea10b25a8c4cd0cd61a3a4fcc5210c1215922acc55906b9079e004801303cd1e563ca89f8969f013422f80fa969b0b4c3d04a6d8cd619945364949879a2522463c1cf118d2d2e14d8b4985720a8a14ec017002a00341d5829d147d08ae2ed822a968f0d144b44b1d963a0ac25a2c5cd0ce12a562898a949687173c33b4b3f8cc62cfa5a0c49b0ce52cfe30c82f90d192cf6084814b02092cee12484f309da02740a386b286d70dc41b5845706ad2ab62c78aac9673090411b85db045d2cd60c88b34966f182429089d6843b0a4415b821c966b06040474b33826204b41e580709663146c2f081d50a791c3e4d38b2d0e1d2cbe04a80970c61261e2c78986965b183c331868b02b61a32595c097012613c2370c6e108712ca60898494964f0d4421c4b25850e18fa13bc2e105c61b0437c867309321274582827693d709cc2e989ea96470d4421f4b2181aa03e409d895a963f05cc07c486d83de07ac4364b1d840a03da584cb090ce52c6e1588553019a0d3c224456389a2110c2228657083e038c0ab868e84bf183c4d5897d0ac6148c12f81fc85570aac07c4b1985c2083c10881c3038209b44b182b0962f19442144b15893219ca589c6730ce20ee4588c4990e252c3e185831115aa0b840bb88aa961b09b40bb8310961712f425a88aa9613125c2134b07868610b2174c2e705d222aa582c9eb0ce117f62fe85f511552c0e11b85bd045d2c060b6888295ff))) (q (q (ReplayFast.packedGroup 6 0xaec370c6e10f952d5e08c8b5718ae0e8e15d83a296af315c3ea4aa18b02242a411c823186a106c4d8c2a503b2303a4aac56b12a923260d481f68747232445083a30f51262615d82a2823304644d887f50fc21ecc620884505ca1f2c5ab8847155a210c33e898905aa2d04338830b0ce62d141dc8aa093130b9433f84b30f9603a44128c41108a2d5c4238aad0f32262460d88389313105c625898907852d5e1378b568dc3277415488a118211146228857906a21b824d8cc57173a315c3d3811905de105c3a989010cfe217c06684b30ff226c44404c59878e01c260cc2d506190fae4ff86030e221d041f586ca95bf2b7c33f4989882e109c25481dd00d60a9c4c489091832137a623cc4711ad315e1688c1e98ab125c4b74c1f85ca19cc60f8a2698a717f433e4af183e215dc2aa82b1069e2bc24edc1f113b53146125867c989f020403849898ca6197c4c482ae989b293c0284ab9839e2ae2625c9b1188f03341574b798ca62de208ccc4708d204643d987f50f3220e4172885f144e130416a86710cfa19cc18583b90b5609bc5504c4983e22562623c0e9023a11a408c88250f661fd441c82e50cfe306e26182d11262306a08cc46902322e7655a87f2823311a408c8c470f6104666248c4705ca11a4410885f107a1f2408c883b144e12fc1688931161a2e7208ccaad023220fa624cc21188f12ec5134c4580620d32621c3b90a5d2b0e2b0855b03622b0a620c2e510bd30a604c8c28987f07741534c3d8be207a42af4c3b95f214b261cc1e3039e1cea61bc3c3006610a2411c05f00aa00d415281c903b2208c1e14c35820a0a945c4803703922da419684289867017c1a1859f071930c601a8104985f1684202838e985b088c0de4c2b8686166c1c44c29813a13c2613c90909be121c0984c258e721812611c413016210f2610c4690fbd1fae19887ea831705fc0c54c1f89ce0c3260ec27d0481306e185830d04da05ea60cc17f0259305e25e843e982b0d443c84c1387c2054c0964c1183ba1d7a508c3d514212afe16a8672925724ac0984a7f94fe2afa607c2a503ae0f0a5fac00d002e2fd2606c35706d9302e334866b002d302624b84ec980f0cd43208c0587c60d9a601c5dd0a81300626d868e889719a42254bff869607842a04bfd832e06140474bfb87c60dc25fcc02d07852c962cb8b2497ef19ac26b868a97eb00543b94bf3820604240708059011d09ae170826b0615062e0c5808e97e3003400a80170e852fbe3358bc897db0b5c2f884b30d21016e02d818b02112fae2d58aa0904f12944134be98c2a14841bf4be78c2a14842b2480f8cd2203a5f2c42706ea10aa5f1cbc90a7d2efe20b8467177d2f8620f8660904f12ac2328827001a0054197889097bf0d2c2144bdd88d6142a5ecc015001a005c3af4bd587c6190a5e9c58d0b0620625e4c34b068e0eac5e2c015002e0cb25d3c015002e00343a34ba18a3e19822a1c3470bca150a5c0c69906b2183c2ca86dc9613105c2328b0896df105c23288a4966b16544be4ad9868a10b2554c0170e6129e6442836c939316342c4881c932f105c5c2498b806e00ec2244917828603e2487c33510f123ae28d81d50a7d21fe0d881fc90f7183c2ae4879892e10b2430c4f308fa13221efc5c70a7909fe20b83de8027004c13f483780262f12417c01316dd20ae0098ba6904f004c5c0429d80260a72387c0130e1d204e0098b348fe3004c55447dd8026245a3e3c01313910036009800c802b004c00a47af8026218200bc013002d02a600980a88ef3004c475475b802621ea13ec01304f91c9e009890e8d5f004c43f408f8026023a2dac51b0bc223f21f0c12d026a122c08d43df88ce215a139c4ed076213c20b8c27302e10f4604b862e874b05dc13983108747075c154439d858616d217ec2d30ce5022e2348ad68027022c3f889970025022e168808a8027004c3d7408b85fa0f4416c86710ba60b2418581370ce61204582408580c6086a009c7dd05fa021400983a3074a0e741ef82d30f8e1e545ea808b1056173c1f0408b810a1f741ef87c717aa0e741d183a505a61e54009808b0b8e0f86337849707c218e60358132811702143ee87c717aa022a1f0c72705320a9a1efc2fd0ce21f1c04285cf105618e42e387dd01171d6c56c408581161f7417e8085138220aa042c29b0109022e3ee829b07be0bf400480130b120e8c1d2839d092e19b40458795177a252c415829b08360a9c21581bf066a14ba045c4970536004c045849f104e106c2138ba1116a119407243df85fa19c43e385cf10561f7414d894a87bb174c1edc4a10ced004e00982fd0746022c08d87dd16961fc408cc26f011b0b4416c830a80270e8c045811b017e0234009882a811b1f74042c94b0f8d004e0428837011a022c1d1811b002602fc17e858904020f741f085cf0fba0a9c0df85690a5620bc287866303fa1592042c08b0746046c04282010012018405f80af0232047417e85890ef20f7c08583dd07b61f743e3894b1056173c529866f092e0a9c0df8a2117820cd41da86af14f2262c3568339102621e41c5498b85fa0bc41e887130d6611f44c58a3305e60522357c0270d5e1b3c06443df8ef20f741ef844f08b6227c5e94b9b90da0ac248cc18d0641238e20b84289067073c0f1882388360cc20dbc1b703f9) (ReplayFast.packedGroup 6 0x334e4b888ab0d860f94354804506dd303e1a581e3181e150263dc3bd08153186209841107fe2dcc6304c35804602c435640db85620ab40a180da93630a6c4d842e3805230d2135c26b07ba2c141718cd2960b2a3c5a083dd11562c1463d4bc5868a0cfc5e24acd8cd22b32464c2d30f15081610288c899cf012c672c27104212b7e1778ade99c717942ee8a00964712cc5914b1f80922c7a220c44106b5338654d8b9a98eb15e463a4bed81aa256c5778bed087d337e13882691155046608c87fc99bb10143224beb85be0b44185c67f0cfa0c2c338862517d5336e2278427085a105c20d834513c5336625d843e985b020426a8bad052d0bce15682c703d230b20a0c2f30592050433f4cd787160f8c3174cd58cee127438946db8be61b6a669cb4106160c340b08b0499a315ec5e0487b8cc621ea667c5e50bba0052666c39f075217b2633c59d18cd332e07a80f9003a0324059864a85d30b546428b4105d219c2639c20102c525f62cb897c91e3198c47845338a6610b4213888d0cbe105c1528823006630c46648259167a0194052808110c604ba59ecb3d020930c601b8c308a6714cc15448f18ac2159430785a68a67332c019853304b20d341cf88a1026a04cc0bf811a8a6711a4665835b03b214dc2998ccd039e00cc63988a119061ea401b803511e131ce0ec81df18e61e8a666c663158531ce4a78c7299971ffc1514cc983c63322627c471084d2fbe098813510c600bc627480f8856203c5f786609993073c1984cc780660a9a649c2d10f7d311e3a3856b0e852f96243842a97530b441864aed98aa2f92538c66915d923fe47f866e90c7106c20c811a8b5f0b4433882c7059219cc2d7848119250916163813706160914431491788e60422182c30502f123e61a885750aa50c4609d891684ef105c2338c4682e30cd454f4163904e0c4416887c908b6035413b81630d2e1f440b8826b151e19c433985d311f229c2188c2d1104e331c20b869708ca0c443e843db876a14a2188c16304d60c44452878886232a3c0b887c502d62d0418883db14e1277e1ec8ba90c09276665287d884ef27643e287cb04ee21d24ecc0e913be1f143e487cb01aa05d44ec4cc7998e1f2a413c8270f960b44663c2d910e9209e41387c919870b644ad49d981f20c44186809505c20b8c43148f9882221ae23e843a904f0c04074846509a2105c45f8665131622944ec88270cd223e4345886b02ae098c04749d988ca134420b88bf13b2140c0a58cc296af177c32349eb8bba2d5a1edc9eb07b5276623289d8937b16840ea8343137933165e485408a772f2429d4cc38156067a2f5c3c90bd5296e25884a917b10e9626b8bc884ef296c1d282769983125c13f4cbf887a10fc24184c6997b06cc034808e965313645944bd781aa2f5a5b4c1d1197a2da23eec7dd050e32f6007800700221cd265dc4051269326620e84d71931272e34b89ca99730e143234bdd8d2e10042688bdc996f01240218c9e996b07043544cb3846a04540994c9d854e32741514cb18b7e097430d4caf8756005451f4a5182762942656c821115532ae2ea867699532d143e64ca7952a14b260ec00700d6077460e4ca1857616846504ca58fca0d643ef4ca3801e001c3b94ca180be237264fc2ad055e07d40f98962993b07441604b5f8b3e0764567438d84e62d7c278406186860e341c480a700c200ac5674c9b806204d264cc44d113e12525f5c6710ce60ee423e8bea992f11ec5e44c95896210aa649c3b909453246360871b07f114ee2ef853a8db7145c2a7411182221b6c38b46c5898a1b143954c8f814e1032646c9bb0cf52b7e56f8900991709642164c898ca2109a643c25902690ba62ea82e8987b035433e8c3d05652e9628e8ba4990b09b463d4c8380660cb2640c4a10e210f0e02f805507852af61dc8abc98c317542944b198216318251fc00d002e28fa4c4c98905760a6c63c413f827e0aba09ec30d0616026409e45858b0a2c621f5c3d907d5208e15d882293b715bc4ed482b8d3220aa63fc47515d530be02e8c2e97130aec5c44be98cc62fa2475c59311d516d62c785b48e53147c3944bf78cca2fda225c66308952f9e3318be6988b0ae41544259878e31120dbc259036d31f62c4821098f705bc1884c7983ae0aa2639cc730f9d31de2f285dd14051ade2948a9f0a2a1adc1564aa9802a0034554417b84ca18fa09ec13d02f531d6026821098e7077c1544c718fa207740e5801898df22840eb4c6d839e078c00c4c6b8a2e22aa61cc1d91871075e63581d10392075c39a4c6b8f4607740e5873a94572eec515867c98d3252c32e887698cf178432349c7809a163410949bf8b9a19ba1e5c9c7079626fc632c25d0365318e0eb81c90031318611182cc98bf0a6c39a436986d20dc42ba835698bb097430f4c5b8392075c3b94c57849a1542625c6bf0e3d310e59580f8986b1c0419d4b578a3a14f235dc6a90d76014a587c4b70cfd25be1da8c4284cf2d5c42487fd106a1fa4168896f092e127424c8b0f109e2b545a28266961f1f4c0ef894b14920a643ff834b0e7925be5ab896f0ff9099e5878c110f762c341334c1b868a1cf2133c267171d304615d8b6191422d841544833868620cc48d4b9d868625a4419c83308512a8e39c8aa296af04645ab8b9c981f19741524b9d8fc2)) (q (ReplayFast.packedGroup 6 0xa0c4228461074214e404f829710a21f3c036828b0f8e06cc11e831504ba1a441df8643097712cc2b142978f9e14e404f83a1079a04dc036829706260be40d94297879a0e8429c862100da12ec04f82970d2112ee6588a1b04790a5e14b8137056e1edc15c8781050621142308539013e24c454d8589079a1d8c25984db0f5e0c9c499815d037e077c27684f11096126451089fe852f04dc15c878105062114230839f0a72027c3108a9b07420adc41e80d514c205741938a1b0d2213740448081052e12c449b409f875a04dc15c87810506211423082b70f6e20b442984bb10a2008e54d893105de24045dd867f0cfa033c0f584b70bea17f443483eb19be05cc50480470046027a25dc853097622b22b1c3e30c76269427844bb90a614e41d083cd026e0ae41418845097620f42b1888b0c7a0ef41fd83bb12f5222e29c8137056e222c24b8417177e10ac1a385a2911704dc15c87810506211423084f302ba1f3c3e3c53907420f34036828b10fa08f412d81b28ac70e841f187cf00da0a2c11e8c5d0c8514e614189711089129e041808903410f362e384a70cde0f341e48283108a127c3ce8135101604cc0c08862894f171c09b82b90f020a0c42282b70f6e20b425385a90b7616dc3ad849d09320e6c39f853910a6126424e8a9b12620bbc33f867d09ca180c2c489cc8a7304dc15c87810506211423082b70f6e20b43b18a9b126222ac04885e70ef2035455e883c894f2e9c5d185c7050621143ad849f0f3a1064215856310a61f1c15384a70a7233323e3c335026e0ae43c08283108a118415b87b7105a0a6c14c874700360d2c1a2893113f60bbc425881b1116011c33f8a9f14320dc22b1c137174e106421587630c6e2ca43e789dd0f5e129c329829b053e1d1c1a48b5b11a1129e1538cb311a50a0e09b82b90f02158c41e80d51202214c09b82b90f02158c41e80d51612138c15b87b7060220b44ad82eb05da0a0c253804d01f203dc51880c5018e3382141c137056e0ae43c0892910a22c242b1883d16de035434e87b7008e2e6c07c879d02ba21f414144a78d8e28443978cbe850704dc15b82b90f0224a44288563107a2dbc34e8763032a0c9c3e382830e4e129c2578c2d174d2dbe16b895a8eb7171c33745639252214434e813705721d8c3ad82ef0ac51d6e49488510d3a04dc15c876316de158e429875b06ba158a5b7c92916de04da584c1371252214415c878108b620f4231881b0ec61d6c4298b0916df2dbc3ce82b70f6e2eae1698bbb03de0b1c33e8b410ce616cc6404b098ec604dc15c878108b620f4231881b0eb60bbc4294929826e0ae43c089290f3a2eac22d8b08975724a43ce813705721e045d580d516112eae4e5813705721e045d58a6117ba256a530c137056e1edc15c878101ea03e40268047003a2fb46118a6097bb272c494879d032a04dc15b87b70b12138c15c8781060220b425682b1049a28c41388047042606fc15387cf05360a643518746975724a43ce8b0996de20f24e5c13705722a6c3c04929826e0adc3db82b90f0220b44e58b09107a035449480c5018e33845cdc1691755298609b82b90f02035415b87b7105a2e6a494c0d514c22f7449480f700822fb421e841317352fb650881ef05612f76069815f01e92c261698b08939704dc15c878108b6118c41e881b05a6247c3398cc11095158e23285628eb72f743ad89ca9607091c4424abd8cca1a3209bc8a1026d2a4614587ce94e3072c3e74137826e0aa24b8cb8b0f3904de41b87ce823f20b405ac2d105b20abc1648137061a19c433980b50902047c55e48d3906e0a9a468c7af011e01a45818872906f07740e587468de70bbc2c18bbb03d6240454d82cd0cfa033c2d98225000a1bd43798a6500fa1ce413886028d4701ac09a46378cd619a45d3457d906e26e2299c5cf0afa14a20e4c29903920a9a228c57506a22fb2224c173008e13cc04e821281c31f5410080e10f7e277452281dd0f520b044504381884e10ac1c08cb8823307c444240e18faa03843df841b0cbe277461f87a881c331fc3ea84e304021fbc07087f304ce046423a87ed06b60f943fc84510c6e12a4224842b0a660a6c14c80fd19361ea231bc663140219a4290861513e22f9c5b681b70d4618dc2e2445188ea12c42158533078e03f409a44498cc611d4254866b085614cc33080fd0a36321a1f2c58d03e20d4422888f91306155425e85190a2e0ab4158825101ae334a08cc7f318fe1f543f78427085212c42548335140216a408c818b0ff215dc0f8844906861fb41a8845112e2260c1b38555097a0ab41f28a9088932be4469418b8cc629c208cc427096212a4500849708521fcc10087530ca60a6c14c87a919060d2c0188aeb0cde1fdc3f6835b0f7e171c2e78c49047e1fec3fc81b713f103863ea8469084e125c25884a91402234408c86670852138c3a9826714e20a6c14c87a9069600b433787f70f7e171c2e789e90ff608a460e818b01c2040208cc46909c608043fc835d0232199422481f119db033415848d18faa11a4214834311a131fe3ea844f08c2114c22e8ced0ee21fcc3f688d18fee1efc20b8429066a31fc4ee87a91492037c0df88d711a133b6227845308ba1fcc4cb87ec99c7338c2a049398a3624e24a8c48f12a133ae13482710d8d33a620f80df0891) (ReplayFast.packedGroup 6 0x242c29483b907fd0c460d1803b0072198c1c28ae10be2183c3b08b950ec9014e126863d0eb21b0435c829701ea03e400e886d00a50a5e3ac824d09660b5c0088007001e1cf431e8039006a05d427387530cde1d4439a87c7117a1d1c3a6876503e216242e58296835318f44ad80d50562093420884130c92103c0088007001e1d7c0d181e506fe1cf41b0842f087e06a42a481f103e61d3431b831113ce1aec07b80f9004a009c35a46bb8c7a007400f802101ea1ad629681750ea21d8456d875286232944188801d0d7518de0b98c42888b243401485288353093416b83610c7a068c0088007001e1d7c01d80390eb21d8c1aa86630e1a1c2437883850c1e1d94222874d03ee2b840d487610af6172429544458e121c3412687590bce07ac35986b500820c421c2c663010e1a545c984dd070a2f921bfc36101aa256c66c82f505ee0ac4564854d0be21d8c5088b930bce16643a641e581aa00e432a864d03ca11143b38ac919b217c41bf80230a9a0ac2222c6570022001c007866b07562e2c19f8c950e89079633487ce834718dc31e80110346328c003800f0ebe021c01d803703ca1d7422284b309da05740b687450fca199461347e5807600dc45141e58022068c65180d503ca0b6415741e58ea61d440088007001e1d7c0f287cf956a1d9a0f2c0110346328c06a8007001e1d7c01d803917161d140f284b109520eac5f38023056207c43a689670e691e760f882b083cb00ec01c8011000e23b42168427066a197c207865105460a9c22a879d056e079458385370eae15841a880228f8f194c33182a300460adc0f8874c8c6f125c64480110346328c31b8007001e1d7406a849712021cf4476842d084e1cd419a865f0f3a1d423dbc5cf0c551d1e34c868e8c6f00ec01b87468347021c03f803b007200d40088007006e003c3a88637186204043a682b90f52099c0d187b7096212a41d58be7129e008a3dbc8ed085a109c19a865f0ca21d3c3cec03b00720a9c0df894b0ec2233c66887630eca183c2b2478197161d1231ec087007600440038037001e113c31e875f13c2114c3ae88a3088a199426f848704d518f6227803b0022001c01b800f0c7a278c3a3c8a30e83111433284b30c7518f6003800f002200d401b844f0ea204040c7874518620ae43d482d502ba25b231dc8ad0ecd18de15d8c308c0710641d545c1802e08ba2d8c8c90ce1158e16986708047008c3f2453985d607da26cc423021112ee049836e880b0fcc138863087d72a6c5048931110a27da1e6c47518650b3602f82bd04410a0e2fe867a84d7105c2348426845b1a641458404826f0b54135411f8b3623f2088c29b1169008e011811f0ff1008e416813705720adc3c087b7050621142308023045a214434c8853153624c45c582ef120223cc456867d019e12dc04f85b10b66192c08882cc845b08b43e74387893219ba116c62100460a0c09b869f05721e044228461045a0c7418b838708f612645d3866f0b8e173c42581df047224cc1208cb10f3a2524580864f0caa232a1c3c3cd070e18840118283026e1a7c33c82b90f02211423082b70f6e162441689cb052f27fc14b85d30e46337c5514387826e008c1418845045a0c7c2e5866f092e127c3ce89dd0d4604d40368747026204545d3422d826e008c15c8781050621142d4822d10a61a644288387079a0fac54d89fe87d70a0c4228023045a214c34c8851070e1f3c1f6881b093219bc2e385cf1096077c28e88c2879b04dc15b89310f6d0e1e09b82b70f6e0f344988386879b04dc011822d10a61a6442882b90f020a0c42284610f9e0e8431b831d062e1264275866f096612d42e385cf107a212c33281df0d2a16fc11c4387826e0adc3db8023045a214c34c88510b120ae43c08283108a11842d4882d052e174c39187390c0e18bc54d8cde852f18ac318860704e21ce43a087230d9612740b284f2845b19e42d48023026e0ae43c08283108a118415b87b7105a1a7c310893105de19f433f809f8c061d0425b84bf07d61c4424e84f302e61b2a011c283108a25c404f813705721e04141884508c20adc3db882d0ec62a6c498822d10a216243e7802310a618dc14b8387064e09943d783cd0b5212ec41e8665180112ee06a85e70d961d043038ae70c5e28444c189fe879b2e9c50d84d90d210e1e14b882d026e0ae43c082b70f6e0a0c422822d10a2008c42984611536027c3b1815d10260e1c41e80d514c10e1e31b8665159a1a3c26b8ba6852f027c416813705721e0415b87b70506211411688510046214c31b87cf079a1d8c16b831312b620f43bc82970cca01a4439823d053e20dc2e08be080471184011837b893a29ea116c09f079a04dc1418845045a214c177890111e619fc33e80cd107a12cc2f8838706260bfc31f837b0c850e1e54883270c7e190c0c8837b88160dec1c38444845b04dc15c87810506211423083cd0ec608b41d482971522101619388130c2618fc32184bb0d210a5e3b1831305f60be465e87ce845b04dc15b87b705721e04141884508c224c454d809f079a20b43b18ba70c1608b416b83130ef2256c15782ad0c7e190c04881eb0ace0f8c202888512c6206c020836e845b027c5d3860b0c6e0f341418bad0d1a2af4327865309ba1714044818110fa0a9c538822c813f0f3409b82b90f02)))) (q (q (ReplayFast.packedGroup 6 0xac439e8b410ce606942638497094207c439581a30e9a1c8c32f88bd054232a201dc1a10eba004401a8053048e328c06a863d08760ac415782d7081e18ec34d803b00720c4445284ad032a04d423881a308561f1c3b1825916a22f9c5e4431183421d7431e8011006a014c1238ca301aa10ec207863b000e003c3a282d30ce6069424b81a2834b06843ae8011006a014c1238ca312b60b5c16986710b8e1a6c01d8039000e003c3b18be70cc624445a88765123e069439a87610cba077c662424783360ae448b41a585a60044003800f123e1cd44a587608347014c34d81a10eba00d400881a3034a245c1928b6f1945069600882b9056e328c571874c8347014c34d81a10eba18f4008819b1946114462787568343014c01d8037082e11943a0898a82c70f04206407f81aa2402038c20d012a083a029c75100a6004400780070f521d6405a4053800e003c0088053006a00dc15c80ff031a1d145c5875e80a71d440b182470342021c03f81a500a61d740d184670eae105c31e80111946001c007875f007600dc1888385089a12cc5808745026a25ec1e3825903be01c2188c417007600dc24b84ed096611343298c9d0e9d0686043807f048e0694008800f000e0684029875d082e058c31e8ca30ebe00ec01b8311092e13b415384b313690c4620b8011000e003c3af8087007600dc1c5844d09662c0449d8744848f0684029875d0346119c3ab81630c7a004465182470622008c2ba83550717194c15343558622008c20b8011000e003c3af808700761d6401b844d0966137c57b84ed09e209cc3b283ef0d32126415389770cb21d3454d893118d62962188c4170022001c007875f010e00ec01c80370cce113425984df15ee1d9430785650cba0a9a123c2470022001c007875f0c7a328c029875d0346119c3ab8417010e00ec01c8037037e0d541c2844d0966137c57b876512f60cd418887630c1e261c2b288db0ec10c461aa81bf001e06a44678310870b0d540df800f0cce008c0d481d6848f0044003800f0ebe18f465180530eba068c2338757082e00ec01b849709da12cc22686530cce0a9c1518023037e0d5415b874d035301344e841a18022001c007875f034212a43c041a1873e014c3ae81a308ce1d5c0b1863d0022328c003800f0ebe1d640d087a905b20ab4157830f048e033c06981a906aa0e145aa804d146a21b408c802706d90e1600781d686ab003c2c68581062330e43b041a98022003c00387a9194618f40b1830f04ca014c3ae81a308ce1d5c20b875f007200d418881a90ace087c4c84311807600e401a8759006e32dc02687630e9a199c10f844d0b2e12cc57b87648353004400780070f52014c3ae81a308ce1d5c31e875f007200d44bd8335069a0dc41f6876511b209945d98a4483430e7c029875d0346119c3ab81630c7a00446518007001e1d7c043807f0eb206a40d0811d12f60cd41a68adb0e9a26440268b4f01f22a041b8836d019e0fbc0f28025019229a43668ab083cb01344e389211606083a0d4c63d073e014c3ae81a308ce058c0d4807f000e01bc00780110e8a1d5c651875f0eb225ec19a834d15b61d344c8893f009a266c0628a8106e20fbc1f6886d0eca083c39a85e1051626a20d4c39f082e01fc01d8007006e0d520b1c0530eba00446518007001e1d7c03f803b006e05740b6874503ca03ac077875102c6105c18881a909520d5609a897b026201c412c848f136a252a0d4c15d0022328c003800f0ebe05d43a9816d0e8a068c18880530eba18f40d4874d0eae05940b9808707560d5421183e1092e1d7420b8011000e003c3af807f007600e4038837f0ec20e1415381bf12421d8c1f5866713f21d921c2c5a9010e00ec01c8759006e194c22689310966309c337807d115a2f9c2e7873f0c0a276c011437f83be14746014355810e003c49d4311896204d41e3897a83cb00446518053055e0ac416b824d02c61d443ae84170eae001c00780110ebe05b43a281750ea605940b9815d010e00ec01c803703521d340f88763110a199c4fb844d0eca309c4c3860f0d3223c432a8abc8353105c03f803b007200d40038037001e22f415b8b33054625444da416380a61d7423381a280a70044003800f0c7a1d7c65181a3085e11e41bf80d503ca014c21d8163035203e214bc0d512b60ac412681f1142106a625a84bd01aa256c14b82b082c70044651895b0022001c007875f0c7a328c06a81a3085e11e4029843b096a12f4259845503ca0dfc39e836105ae058c3b183550cc61c1c38486950dfe17c4307876503521d342f38bec83530d8401d80390eb2166457085610ec2143c2bd85c90d7614a431583af0675058e0088ca3034610bc23c805302c61d84288864a82c70044651863d01aa068c2178479000e003c3af837f0e7a014c22a8163087612f41b0803b006a1d641a182b1049a15342a581f10e9a1aec2cf8889071605cc04a809709e6335c24b8765172e10ac2ec83fb0c05058e2a280390022001c00785670aee15c4623874d0eca0d0c4d98751043a058c3d440538c7a0044003800f0ebe068c0f2837f0e7a0d8406a842f081e104c208895b05620b5c0d484bd0866014c2f381730e9a03d407c801d012a025c27984970622008c0f98385188e0d0c2154385892e1924207875915de10ac19a83430ec2) (q (ReplayFast.packedGroup 6 0xf044bd82590266042c431842708f2147c1d28bf70de6212228fc2410c860eec5ed43c18692211c3e58a5b18f6268a1d2c349108e1f2c2ed85e317b1099e3e58349108e037c30487e081bf235c3d981f101be0d24423894d12221fd434c8848823f07c450783530e0e1bfc08f88cf121a083c1db80410675047e0e181c117a21aa206fc8d70f6607c446b87b30ade20e406f8467102e11a43be804d04ce15dc10781bf18ea09943e58349108e178408f88d70f6615bc41c80df08ce205c234877d009a099c2bb820f037e1f2c1a488470bc2143c2a0834b0fc22144153411f8782154206fc8d70f66099c2b78577023e0d3c41c87cb0692211c2f083a5102e037c3be8945009a31d413288e3066a0dc41f186430be233b420b8757114612cc332867b10910e962cd83431181047e13387cb0692211c2f083a5102e047c2878552874b235c3d9836101be1df402687cb0692211c13385e1128a155463a836f0be209945ea40df807215bc41c841704ce0d2442387cb08d22f7c06f875f0b0a147c0e685e11372199439488910c160e92394c729039a26e45fb8c0b133e2f222c2cbbb1091037e234841719d2037c3298665116a24243ab456f84ce14942b78a390fc115be46b87b303e215ba1e0c5f10c860f04120456f84ce10bc46b87b30aee15bc40b835110b61f2c1a488470bc223e42aa850f0be2150419a836707c6190c145894d0fe915be3e58349108e166c1a18ac10fc1099e3f08349108e235c3d987cb04ce07c44a689110fea232c424426784ce235c1d7877d04ce205c46b87b310860d24423882503e2276c2c28c750be21fd41328b7111b5099e421856f08ea1f844758335162e10a448b826705721b8248bc8d70f66234447fc5f113b523ae23a88cf037e23aa2b7c7e1108623fc23384170a22235c3d9856f08520cd41a288511875244646b8ab30f6523fe3be88d70f6607c44ea883891d725a4153834510a10d2646b87b30f961f842c489dd069206fc0ee8a3917821d7c2e78335083623fa1a4c7e111d61fd43e58621054e0aa4428829b11e2210c2e7891f0cde0b4c24b87990ffe1a8c31c81810636046c1d4834891e319741a587ff17461502475c8d70c422f1c04648e5857228a246dc995064d232e14582b90d32232a1e0c0a3078121c6142887087830f0420548d983aa17842ce823904ba18fa46bc7cb11a61fd44b387e091a7209405a48d18cae105c20c8b6c919b0adc15148cb8ef20c8c0cb87548b932d6c2c987270b91094e129887e914f094430248a594da2f22028c0510002036a445c037010e1c3a440c343159e229c215487b8846068c3464853928a09ac42d485185320a6c3af484b92b620e2422c35919d120f60d1868a906f0b944ad483387f60c42417c4670a991bae02c810685bb03ec07b816912c507de5dd890103ee033c375415785ba058418640e381c6055c0a583268d27034407b428f851e1a4a416c417081a1982116c5a70541001e003822c9057001c468481b800e3322409c00717891fe60038ade8fe3001c64147eb800e28fa35ac0070d691f960038b9c8f9f001c5b547c7800e2ff23d7c00717e5022e003808a8027001c0094781800e20ba3bcc0071055172600385c88ecf001c57e4765800e204a3b1c0070fe11d860038ad68ebb001c3d7432d800e0cb23acc00711990cc600383308eaf001c44040a9800e02a23aac0070ef109f6003827c8e4f001c39346af800e1aba047c007011d1d4e1a98a4a8ea312fc51984ec8e9f119c221474b800e31543f54681800e1faa199c00705de0cc4199832f1776240442f895b03d203341aa874b089a17c425986808e9b184c17c86908a8b151462e47498a8a32c2011c97d004509de13b80228e8f24e4011418b8316008a3a0c8f100451c3e43d80228de328ac01146dd987a008a35dcb7700451ad641980228ccf2b0c0114663964a008a225c44b004518f65f480228c772f9c011461f966a008a30dcb810045186647580228b6b16d401146158dba008a308c5451785183e59f80228c132ab401146039662008a2e4c70f004516964eb802284bf097c01145a39356008a2ccc8e50045165e59b80228b2b251c0114593965a008a2c8c9870045163e50f80228acb27a4011456193e2008a2afc9a70045157648d80228ab7248c0114557924a008a2a6c8d7004507ee0fd802283f307e4011435986b2008a2a5c6110045152630c80228a47185401145218c12008a28dc5230045131e2ab80228847198c011440d8cce008a1fdc59700450f862c98022878f166401143af8a8a168a1d5c59100450e162ca802286bf15143aa435d8a8a186a0ffc54503fd0d562b280228623157c01142a18aba008a123c561004506962ad80228347183c01141a18a42008a043c51b0045014e2a2835e8077151430f40398a8a0d7201bc58f004500d62a285a480230a442ce8646801f0c9c1928285057d001e3a88053006a00440038037001e00e401d874908e604040ae818f0e8a0b6460c403b80720684661875c807306843ae8011006a014c0438753048e328c06a8007001e00ec2598039095a065409889010236256c158873d0cd60b5c3e3869b0d1d00e63a98007001e004401c87448247048c07c403980a6138c0088035048e328c0d0875d01aa00ec01c8759000e003c48082d31536) (ReplayFast.packedGroup 6 0x1004517883509aa0dcc2af827d0f8918ce22d83d707aa1b82242c3410f6e20a21a0c579068220c442187db0f26204423886b50f96208402988270fde18cc242845b0f5a0f343bb4827904e0ae4319845b0eed209e3b387c48f271f6c3c981df0f891e4e1cc8397072601ec03c80770f26115c65687cb945e134441a408b87320e5c1c9807b00f201dc0ec879308ae118c65687770576022a3c9c3d907aa0f4c54b836712be18aa1a0c57906821e4c408434188e20d0c2cd8915091a1e6425588b706811236243848d08491e4e2bc87930f5a16341b08a2f106a1344410835b08ae18cc2c847938af21f2c41387928f970d84227846508821f2c41048278b3a1f6c0ec8ba50af20adc15d87ef0eee28bc41a84cd104e2f2435047938fb607643b04579909220443c9884510a228bc41a88b50f322a6421186650af122d620c885b894a109a424c8490f26211442884010686166c2818915094a1e62424c8291092214e2b583738a220dca424c793108a214442483850802140c06f84a50f32263c29080a90d221bc2424c811105221143c9885107320e5c1c9807b00f201dc4248cad081a23d4252879915321bc2428c3fd0956140a424c8450b02211e22b83d707aa0f4c424484587ae0f54227846508e6211c41047cb8f961644378479387ae0f543c98821108a212e2278473108f1b843bb484590621e4c422882110861f6c1ec83d3108e1fbc54b862b1486171c13787c50f5a077c394853d0c66167c22b8810908f1bc44188793108a208442187db07ae0f541e988470d6a204422b884988720d9c20788a8908f20c442288430fb620c41ec83d30c56290c2e382650f8a077c11c82410e921a443aa819d0146037a422c8291062173c5398843902e15ec41448178ae21f6c35a858710211ad623886b48fc30eac04388fc8efb173c3be47938f26199437847939062119420b8399072e0e4c03d807900ee224440b879300721edc5c28a6e8f6f0f641e987b68f2720c440b87930fde1f6c232841706b2204421483350fc21ddc15c819b0a0e037c08484ab191d1e4e1eb83d90f2619ec41a483986b21d3a3c9c399072e0e4c03d807900ee1e4c3bb826b092e12b455f8b8c902f15c42c3835910211e4e2328793102e2ea2412c5070156140a40bc66508ca105c16b868f0cd219ac3cc84ab084d1e4e0ae816b0a0e12b43c947f58cca134454c47e187aa0f4c23183668f9715d4319c3d707aa18ca2e1c4010c8d15e6410857508ae0f5c2e18b268aa70d6420b8561102610a229dc4750aa611c2228c08f0e4e152c322424585a20912182c45908a104ee09d8304835315e40d442cf873e14ea0abc2cf02ad162e2c58ce68f67117c58f446f84022622147c46f1089065e0cb828e8e9b1a643a646a18b3a26ca34fc47515b1138e271869e8a17138c350447989c611e2205c4e308151026271840889bf138c26f44dd89c6137206fc50b01bd141628280de8a13142406f45078a0e037a281c50301bd143628680de8333066406f419d833a037a0c1c18301bd061e0c380de8313062406f44cb8996037a252c4a501bd066e0cd80de89f713ec06f446588ca037a280c50101bd11b623680de88d711ac06f447788ee037a27fc4ff01bd101e20380de89fb13f406f44038806037a200c40101bd13e627c80de89ef13dc06f44d389a6037a26ac4d501bd133e26780de899b133406f44d189a2037a1fec3fd01bd12ae25580de895f12bc06f46978d2e037a256c4ad01bd063e0c780de8327064c06f44f589ea037a34ec69d01bd11ce23980de8d371a6c06f4195832a037a238c47101bd1e6600b8015001a1bf22a9c5530eed1df62bd862a8ebf10341ac82468e5307543a346ff892e29da378ca2f10691b8606a843e8c6710e42e1c64906e5161620b842a8adf0f5c1ea84530871154e2308a408a3f0a1c3e244a788ae2c9a242c57707b20f4c137862e86e70f541ec854e869328f459d849d162109de5a28cd484cf0bbc37840df8f960dcc3f089dd04ee1df446b82671092210c06f83490f66209454d893117760bbc48088ad0de607ac5d5895b019a033c08584850d5620e4088801b081a0cca1d2c52d06da143c1a783550c66091a13bc37304ee129c35043738692211c13b86990a3d09de06f8349108e235c3e583a5070a154c14582770346108c468825f0abe0de41b942778aa61f8437082b90efa0e9406f884905de09dc425455381be1fd42a98beb1091154e3fa80df0692211c1d2838511ae068c21188d115da097a1b9c37308510e961d2851f91a61fd21d2c3a5094f147c37087e0874b154c42983a5102e099c4bd833504b2235c3d9877d009a1e643e58349108e0a2c13389ef01be1f844ee893115360db41b884a7064e0b5c5d5895b109222140488754894f1df41338a9b11ae1ecc02689ef0692211c3e5815d094e03e459c80d5037e079404e89c68aa70e943cc83c1892e0bf21d2c7cb0692211c14583a506560f0428fc2b90fc10f061d2826701be0d2442383c10a42296c643897a87831f2c1a488470516099c28f806904b20f044bd451f8692211c3e583a510fa0a2c13380df026a04b452d84a90782054c2ed81a1023621cc11e8863017e30dc2e1882d08f10e963e58349108e0a2c18088d704ce210c06f87b3104a240c3b2819103021df4121854b16e2))) (q (q (ReplayFast.packedGroup 6 0x24164588771056e1daa46dc8db09d9240e043853c91f30f4c53548eb87c200dc3dc43cd8ede1e943ec83cd0fc5238e02f84750211236e04d84ea8aa323842a848d784da2b2a2faca9b05de22b4545895b098a17d4249872e8aa32284514874486d303540698369103e013407489930b1209a4138888507b215443828389041e07041b6836f07ce0cf22a8c369103e162446b88c1109d0da640f804d01d2264c2c48621040207c45718035035231d445481bf04d21f4c47180d311b60f640e180290e1a213c1b489eb07ce189c2a8850f0a2e14fc64b843891c703dc01281f117a21bfa46dc81f0c42080401a81f10fd203a44c98269071206a43e98519009a16240df81c1109e15443138371066a14fc32e894a91af035442080cd11ae162402080d311b607bc08c836d124e0cd43e987e9082e11941bf87990849236e2c48041149e083c134802914f11d4e06a80d307260e24384875285bb07ac16e8399018a03e40af864491af03a4227899311a7105c2a648d1855e0ab406781eb0d5106be35686c1038206ba033c28900ce0902461c4b109522dfa460c1c3140922de4508a2911c21cf2455c087054122a60238ce48b5b19c42d685ab10a521d60048427085611c41a645af90ea30442d7487590ea1ff2444c46511e921d615b8b608b5f0b643c282d110ea22242d748a5895a1e82444c2d912861e12436c69d158921a62488c24807f09c401f821290a715d4574407b88d601ea425c1e30b261372269c18909a6037a03dc40109a201dc3a6807b01bd21262d08904908f1684148898e8d87024436148458a221c8c5858b2690870a1c49a483d85a62d0241cc4d1088520d616b875510be101c0d186429023090411c80a1029a2042418cc6504791f763ee8942905309f4321482783120674047438f88020e3a410c0830815205e0ca83268ceb0b4c33a4245811a0c3404c82449023096c04745c38b42170a406c66509a21a3a3f7c19115551f7616a8b4505d11f6e15c81028f970ae461b810917f22592228c69d033a062422847c5974a2f8a3dbc419094a215a3d6c34304fe24543ccc4ab094a2dfa3c9c8a9119d1d3e4c9884110aa1c2e20b840d06b21d3c1c2879288bf1c2c39741e3884620f20eccbbd101a04ca0e7c58708be0fb40ec81e3039e0a7c4a581bf0e6a1e8c057804d140e27dc540820f06e209c40f2864501aa009c07b477d881a105c41c477786761c0638083968e6f09ac4468b3c80870d441f68aff087a10fc0218413097a1ab41c942778be2069202ec05d04ed0b7602e82dc813f017404f413780ba04da05ac05d01691bce02e86f287cb01741f2472380ba318238cc05d19d51c4e02e8cde8b5f01742d7413b80ba04ea37fc05d19c11a9e02e86a6848b017412246fd80ba2c12174c05d05d11bc602e88688d97017464846c780ba329a361c05d193d1ade02e86b6827b017409e46c180ba2a520bcc05d02f109d602e82748d67017458946b180ba2dca322c05d10d918ce02e8a7e87ff01741ff43e980ba0fa230fc05d1561165e02e8a308af30174534456f80ba295229dc05d0e6d128e02e84a28a3f0174455439b80ba0e6a249c05d0d61124602e87228873017438c43d980ba1b2a1ebc05d0d8d0f5602e86c280fb017403e43d380ba1b021ccc05d13e90e5e02e871287270174359439180ba27ea1c4c05d12c50dce02e8888868302244f9421581aa1f240698041042228ec0f78119135e0db43e1408b8922124c330407b8312023a03bc403033a037a02ec05d07aa0f4c1a0882900ee204422e858116f60dca03bc077068220a402e807b1042114c1c4834510a6146c37e808b0c661dda045c05d08ea1bfc446407b872201dc1a08829042a20c4429807988ce0dd44764077868220a403b8215106101de1cc807700f601e41c9839700ba022c2298cad082e0e4422e8811089e0d04414842710a60dd620683590b2e1224409408b8fb60e441a0882900ba0dd42b385830b0215ac3d68811068a022c1eb8a77092e2334213853b0fdd0f5e1a286510836106419888130a421aea1bac391066a0d04414805d07ae0f641ea83d310a619ec1b384eb106a204424b81a3070a187c2d283751042109c207856e87130e2428f8777091a10e228fc05d08c20dca246c49716a50d061a087da887329dc02e434186820e461b9838980ba0e641cb839300f601e403b844f08a6238c656437380ba0f5c1ea83d309d6125c215840f082e10e4410434180ba0f541e9833506860d2c408845d145e20d40458367068620442c3857510620a041ad859081170a6c14c86fc80bb0174045869b0de10a0620b818b010e2292045c05d145e20d434b88310fb61fbc1cc8397072601ec03c807707b20f4c10a8a6f102e290c3158a9704de171c3d6808b03b2230c408421587b20f4c3be405d868220a41b985671086160c2c0856b10621eb4408840100ba148428f864480bb085420084710af20e2432287dd0502133c02e881307210e2610a840108e215e42a5805d0722204c24388c480bb11c42bc805d06ee023c246814f0f3212ac2864215880211c42bc8c2f07120e3c19f82150a96148404784cf0f310856322821506211e4e200847109960d642cb881307110dce2bc87cb07ae0f54410884b10420dcc4238810890b066c0814373890a20c42bc83411052) (ReplayFast.packedGroup 6 0x97c41b8c730fa5097e3e887bf11761a7415b87cf084e0cac41384fb09fe090c3a686430fa617c46464127803e1db402787cd100619c413b86490a22144c337812711121f22102c2b70f45049e2c080d512b6097c158843b028e049c12683b112de0ed41b88049040a1bb41c94277809e1f342c08529066a192c207842a84bf1044435866e824f03543378127094508763de804f0b8e17a42f683c5016a19c43df82d312461e22093c127024a03d2105c42b10162492027c04f0f7907662c287c8809f013c3ff842b083604ea027c01f0eda0d845e4804f0fa6076410587d1043a103401b87c906b60bbc36e421d8fa61f445dd8ab3016a1ef40f487a3043a1efa105c01f0eda2f2402787d303b22d74206807f0f91076619a8419009e1f4c00f876d10060d841778bbb12022a2c456895b019a12cc3e48447089a151c232834f00720db41b3808704ce01341f688ea83730a6462f404f803e1db4462804f08ca1f240dc842315c61e8c4bd869b18e61efa0dcc01f0eda231423287c90cd613344ad8cc305ae1efc34d868e809f19ac20c834b066a007c401836108f2135c332849519320d3c01c8281017e1cd40dc888b0fa2161c5c1401f900609ac3e4801f0fa2161c027825f08e62ad41f687d304ee082c19a834b08422f241b383710cd60d4401e80870846203c05a8b8b0f7e1e240ec818d165202fc400830985721ef2105c20b009d09de13587c904be11cc55a87d3003e1f441f6804f1006161c1b0835b04ee082e3ff842b0836082a13bc33506ce0d4431d8561084607f41f081b70ac9097e0278add111a109c105c7bd0277206c153404f803e1f443e6804f08e610b419a8cd108e62b740df89a2809f200c13587c9003e1f442c3825f0b9e03a455a83ed131a0e1c315824b009e03662e785871382066454f849d01b1013e2e7858707da18ac4c6824b0ce20e1c55a8337009e144c30380d987361cfa027c3390b9e161c40183ed0c562634125852b009e082c57b84eb185204ec184812501b205e2105c4330c9504ee1f6880315ee13ac614812502760aba027c3ed0c56092c1b78b2f0416013c35c83d301b2305a12fc51112b20d4429981f30db60cd419c842d0e4611cc21e898301ae1ac20fec5c70a6a14c413b862a82b71a340ad84dc833314a454f85110c0d007e2c887cd0b0209ac3e4880306c21ef400f87d3156a11cc213865f10461e8c6248199057226420ccc47306c2109c32f8823085a0cd4328888d0e6e0a9401e802d037e1fc41b8806503620f8c0cc83a50a19007e3de85910f9a160413587c910060d842c981fd0a2225641a88c49132a07d40f9854f0f461f3c21583350a5a14a41b689071542175400f884483fb1ef41ad899f03fa008c32a865b0cba212c2158b890ba107f621187bd04be0e7c4d1865d0cb20a640fe8926873f108c437839f1096195432b8927085606c43f8439f873e10645ed49a3854e1ef24cfc699132302d43df4925998e0d322c9c26b0f920d84239869713da109c476865f0ca2208c3d18c490b26249c5698187124a023a2c8c36104d60d6c3e488030f7a26443e98591133e11cc34b8427085a23142078651068e27f454c84b3094d267e55d899585760f943d14991956a11cc446842711da231455c865f0f8a208c01b8ab30f45261e2c089c10b9e14cc1f68499153e14441b383970e120d5a401c803130e1f4a4c5c417089e109a4c3c4570f92113c1b084170ff1200e22b87c908c61db422e844f06c2134433288910072261c3e888030d361efc09b8789095a063c216850516fa028c09a480389a2200c2a48523030e141c4c4c4ab094a27f2401c66509a22fdc3458669100627f24c3c66509a21a5c54c81a310a22fdc4fe45a38d2e068c1fd86910b4613441ad497d860a1f224bdc46508e61f24182876c9267199449941fd95a607f200ec01d004a083a4b8c7810f11252631689490c5525b62bb889692cf163452649638d3a0c9419181890e4d257e34e85c2926f105c2338936929b1a740ca84ad10c50ede1db83b306e1252604e8274928f060408d49458d321d3441385088d071a6434184d50e4e190a4a1c46515e5146e1e3851a861b0b7c186493f880211c435a8053185524ee34b887a927310342338427095224de1ac854d1122056426f490f921e19ba242c473090902de05b80d5082924d634e8827065124ce23288a29253054424a408b811612520e9c5a103a5249e38781a3070a0d6c1aa48b7916e1f4a1c7c3351809074e02f8477071d015602a81d2924b101c28648ab8fce16743f14487890e1372040c42d16fa02040538101111a09ac073483988ca105c33288389103167c44041878332061c047461788360cc2201c403011d053633284d10a0e2094345814d0c2e023a28dc51b03f21d7a2a3c1e90ace17c42a3840d1155218e23884010a19054e256869d032a04d40988031124a21f44ee806d02a61a04431829b129621d2492c4ad032a04d40188c59124712b40ca81310d3a10ac3ff841b054e25445f783fd0a1100c60178031175d18ce319807f0ed1248617a8aa70cf9246e23b89c48c6718cc48d82d10f19246e3c582b90aa315443c446338ce619c41dc82ef120222b42608632923311dc2008c2a922f0b9418549118826035c21d48db91b605e427640e181c21e32484c2b91231)) (q (ReplayFast.packedGroup 6 0x13e1698788805f11ac268880d00ee1d52011c16505ee04fa00fc16d0f81002602e87d1003e00bc3e187bd016a1efc58a89790ce61e2424b849d009e19c41d083a90b5214ec29280230f92105c2158259069a04cc09a8009128d01763de802f0f86007c02e876d123e1f3405ecabb039e0a9c47881b880bb02d43df802b0409007e4ce80b50f7e1ef401787c300ba1f440c4801f0eda039c05e87d30d360b745b787c908ca053216ec0b50f7e1a6c225880d12f902f601787c300ba1f4400f876d0ce602f433840e78cd219cc33887d3017b174c456847d0be9017601787c30f7a02d43df80e700ba101c01787c3133a007c3b680bd0f86007c3b687d305ba1f24171c41708ca1fe216ec07f0fa502f605a87bf0d3a1f0c16e86690eaa0c2202ec0b50f7e1a7405e805d133a140a0c4c0b50f7e039e4c4804e80bb00bc3de805d0eda11943e480d5017a267405a87bf128a29f205ec7bd005e01743b687c3017a119427a84410f9203543e484b3100602d43df82af087e0d4415881e9009e18ec17787d2817b1ef401780b50f7e1a7405e899d0a1902f602e876d0f8602d43df869d0312209c27c804f016a1efc39387c30752183447a86430f9213842dd83050c1d017605a87bf0d3a1f0c15c801f08e6066c24284ab094a037c4fe81590e4e017421487cb0ec2176429b864680bb106c20b80e6805f1ef405a87bf017a01741d2802f05c602f41d6899d0fa21f2420080b50f7e1a7443185030312209c3938403118a1382201c0d50fa2100405a87bf0d3a21242af879d0f450eb601787d105c6100405a87bf0d3a02f42698727133a218c5798503104e0cfc26589fd0c1a223c32143a78c360d641a0840d091225ca1d2cb490ed90b8e05e805b12f21e2202dc05b0f7902f623880b50f7e19cc24f81b50f1100be01787d3017a11c42338ab50f9102f601787d3017a2ad43e48673123e125c13f87cc817b1ef405e82e30eda00bc3e986710b9e172c2e987cd0d6a2d7c33989d314461e8c17a82f708fa07c4454851e85c71ef405a87bf057211d4151805d8cbe2bac0dc402f816a1efc017805d0d3500be05a87bf05c60b5c3aa83a7005e119c23a83a50f9100be3de80b50f7e25e43c48191005d0e9e05a87bf05c60be4238899d073d0d9e255842485c702d43df805d05c62674238839f19122b32171c471116a11c44fe8813095610b202ec36106ce15c402e87cd17160b8a0aac48f02aa1372171c7bd016a1efc3c481b50fc901762e785110ad219dc1c38529093a0b8c02e4367911e1f841b343a592b61db21cfc8270a0e143426a840286cf247c3e64341881a24da184c97d10f50b7634b87f4852f11c43db427783ea0b841564149989a31f209fc0d3027e12fc0a441b18676009c01080fa81c7100406f40bd8af615c435a87cc80b7016c05e4033885a00cc19a88ed037e1ef421386510836105c40d8b6903ae1fc43e487cd0b0606c402d87c3069a0d6c401801f18920eb433383550eda1d042d385f1009a1f4c310837104262ad433e892105ee0274365405b8f7a1f943e681bf04ee1f4402d80e3082e1e4a13bc5cf121e3342071c38500b6105c3858359081a24e42a98489084d016e3de87e500b6106c14d886f084e233424b8c930ce5016e3e48361023a02d43df802b00b61db442c80e2836b11c4015876d089e119c3e480d50f7a0d8454d82b1036a0a9c4bb829905361e8c39a85e700360a5c322841308a906d6238802b0eda113c23387c9156a1f4c06a82b103d21ef41b0811d01c6106c14d88cd0f4621bc0f88343111618f41d58087085617ac47e40e381aa0abc1758a9b0f7a075c55c85e70f9a0a5c1eb83d91306115421f86cf023219242738cca805f00bc05ec2a712d20a6414d83450e6900be3f282d700561db401782b706260c5c3d1886f01c6217c4ad88d30f91016e3de819508e212b42168add084e0cfc5f782a680570c2405e818d0056007c21687c3068a0cfc02d8aae817b06340158109095212c44fe83a70f7900ae239846906121f2455a87d3031a1ef40da8c4511420a8c01587791212075c05e8201068106d60c687bd188a0ae4017c8a10546304c0da802f0e69097e51184b315e100ae0c682b91696311407f82a3005606d439a421d8c56092c13a420394160bd433e824f0559049e0b28a46823326fc33785d50871013e093801f0eda013c3e68581100604643e885cf07da0e1c4c6862b049608743d1804d14a609c4540837107b20f5419c833708721aa4510820317a1087602787cd02321f442e78127003e200c1b082b70f9e19bc213842b093a11e419a842f130d08165c587888233049c02780230f92105c00f876d0f9a1604401836115362e2c3c4842b066a096409a815d03021d943938243040a033c10e87a3009a0db45ba811903ca0f544608cb4843b072415b897711421fc2102c90101f21f4c0268699040a25c2011c01f0eda0d842178ab501aa0d6c23c87d30d320c1447680230e8207a41584127803e1db402787cd10061ef409385cf0fa222243e480d504ee03e405a87bf043a02440b481530f11087602787cd024e173c00f876d0f7a173444488030f92035413b80b50baa087412f87a3050303e407b8a9b12620ac42cb80c705b909de44487c9009e1f3409385cf0baa17343de821d003e1db402680490f46) (ReplayFast.packedGroup 6 0xab4158855505ae033406a834f1076203433284d10bdd04ee0f8857717a225b44ed82b10aaa146428b80d501a60d3c3398671107603b409d83b90a2e14ec24c847d107219ec427413b8772125c3898499111103b663a8a4f15a103ae07680eb003a0aac1248388808b01143b740618b360182022c045129e1dc2022c1f10aee08044ed877f12da217c158855502860d3c022813b0eea0d443bd81b5107212e209dc50f06c211c41a180610b361e0c16f866f0c5618b41d8809d04920fd41ec871e808b10c44b689db0efe01143bd83e50eea04ec244c29b076f252c004413b8686143c09d866f0b8e0eda09dc49708561ffc09d40458aee10c44b6885f03e20ac40a185170a32276c3bf842f0912105c2338775008a125c24c849d09221b4421580db069602bc3b9848f85322ec2022c50f0efe19bc2e38045015e0ede0048bff13ba1dca022c0db0da21b5439086a9008a293c1db87190bad12262bb81f10aaa0d3c15880cd15e212cc33d88e70f0910c64ed877f089e10c422e8859132e1dd2218c44f03e215dc244878305621554218877b00ba2bc426887848913113c4ed877f091e122425cc785092b2274578448f927e224a244c69d00f701ec01c8838890b1dac15b88a118b625da09ec13d0ee1120e4138a5c88ff0d444aa430b8bc60022146c28d00110b9e1c285a485bf171c145854083bb1d8c004416f83ba002209ec2d1183e0b44173816f05be04f433f42e796c60b9c185416f861a19cc24d8671077200240b0816f0dfa0f6428f87830e6617342d5877f0cf6131423f80370b3616b43ba447f98d21dba22ac89500111146318824b0c550fc62f08008859b129450141878802061a122c8290011075616882d90489045e2cf81d5059902360f885670b060fc408b89cf17a611544278ab5080202343fb845108fe125c55a869d0cde171c12f864688ff2ad434e886286cf11c45f8881306cd115608b8bd3139e160c2b381f103d21c3c32a8311082302d43fb431188461a642e441178b12045c0f885671392021c46a800903be1f9a145c1df0011082605a87fc822f045c0f88402822f07c404381e90ace1c3c1f8842f0b1a0d6c40f8311048e2ad42f8854b0a42194432688df0fda1a74004828b0bc2191c481859917fe101c0e68bc9011e1cc425284cf022e1252046c20901190fc60f885830b1216341f8840d102a20fc41d84038b6a00221f8c3f103d207c42c685670806021c4ec82468807160c3f143f183d2159c0f8841117a6160c41d8359062217c42c6858907e22a2c201441183d207c42c685890ace021c2088a9c88871a7422886470a12133c3934441839a0022210cb85160e197c20d841907921faa11ec31b04790cbe00b800d002a0cba208c87700110fc62c6856707e2206441d89cf06b2068c18844039082213c2ab881e87e3222c54e43eb83e215fc46088a90b9e294c1c482690bf618b21d6c1d500110e9615e833c86df161c4c6433d83361a6c1944309813612ea0c3c18701bd0c163f185810fb10a164438426839f12645dc838680430fb4248851f0e0e0d5c483836f012a008414281ce85ef0bbc163402f88c61f6422d87df08c202d43ea82f70fd21a6c01786690cd6280c255892e85ef116c3ef841708c61f6422782f7060a1f8c4ce8856860b0bdc05a87d508b61f7c23187d908c2113c182891f0fce1a7420084d30e4e19c42e3895f0c8623fc3d2430588c2116c3ef84630fb20bdc385891f0fcd0bde05a87d508b61f7c20b84630fb2118422788c9095a25340ca87e716ba103441783590886132c49542dd83e2225c15885190711010e1a88b9113aa03540f981f500850a162e7898c84bf0a2c0044199833218b2128c709072508563cd85cf0b62081615b855083b30a1400441cf8e020cf2024c04906de026c07c41b988ca22420dac4650ef5062655b849082b7056c2794177890611fc2754167896e19ea0adc47d09e105360b3817707a904fe1288c56817b1444506854f049e282c30289df0e7212e424840778c16056c54c405b82062e1c082404f956a1f7a019c1fb043500c621587ff08362da4153402b87e218c2004c04f016a1efc00487c300561db4401811d0f7a039c3d1804d00ee016c0ca84ad026a00c40dc82a7037e00cc4e384650f92035459080f90132165a02dc0090f86200c05a87bf0f7a013c07387a300561db4026858d150204fc05e805b02e6179c1f78b7509e6035419a849703b1016e3e887bd00ee013c05a87bf00561db400487c301ce1e8c1e9805b0df20abc158827905ae0bbc0f889c70fa606fc34c8a6710f502f600487c3100602d43df804f01ce1e8c015876d009a2a0403b858d07da0dc401380bd0f9a173c19b898d070e18ac52982710a3e17dc0598ab6817b00243e180b50f7e013c01580bd0ed904fe02780b50f7e00ac3b680090f861ef407387a3009a200c54080770b1a282407b80d500b618841f689f707d60dc40f28035066a00a40df8389054e070432e853f0f99016e1e986f9009e02d43df802b0eda033c00487c3009a163402d87cd04f22a1c532864480ef02d43df80e712621e8a02dc04f016a1efc015876d019e00243e1804d0b1a200c1e986f904f22a1c10a8644809f01dc3c440098012013c05a87bf036a016a073c201056e31bc4bb407785a6002202ec5f904bd))))) (q (q (q (ReplayFast.packedGroup 6 0x736169883d0ce219cc2d584a110d105f62f881f10be600240be877101da0b4c41e83dd123e19cc28f877f092e162c3ba81b588e22c1a0bec009019a0354454814901da0b4c41e83dd0a3d05263f98143882e119433284d1088d03b634d869109a213543ae881701d71da406a879680bb066c34d80ea80b707c400e8035009611b402e885f00b60ac406680d703361f6a02dc01d006a012c236805a81d70ae40ee40d785b223da02ec0d70faa017400e80350336012c236885f05ae03ac3f484d1101a141c06f86690cd60ef450140eb803a00d4025846d0929017600e8035009611b434e869b0fce01743f440d7803a00d4025846d10be0b943f4805b89a22bc2025c0ed006a00740f8857713b61554025805b01d60d4406b883a81d7217c0f885770562050c0758555003a03a401a814904d20f64386826503360b5c1a9843714460c9c190869b05721fa20a4c0eb0c5a18bc2e9836507ea312c0a440eb84e20f4206bc00908e61f7c04bc2b90ecd016e00e857703e203a4076885f0562050c4b6851913b6083c10882710e3209a41c986d50dca016c06d80018002071a02dc57703e21554108885f05620024132820f037e012c4b6850f05ae276c01a801d15ea10dc33d80eb012e016c06b881e81d71f8c42780d785720cf204bc47706860a5c2a08ccf01d631da025c57703e2007407480ed10be15541588143009625b428c850f13b600d43f987f715ea035c3f68097041e08440df817d14ad025e3f681b50c5a18bc52785d3012e2f2a0daca570faa077c0bec343052e338a025c2e104de18bc108809706ca012c0a440ed81da05f44ed841082fb03b40be80b50ff505f6076817d036a15dc0f88af5016a1fb20dac1b5006a24fa0dac0ed027702d43ea40ed82fa014c01a801d03e215dc076813b036a246402d41b5806a05f407681b50277007401a857703e22bd440e87e708ee0ae43b08b85083631b2076c0ed0276276c3f141b5824a00720bec83f0fbe04ec05a87f2829b09f4004413b803a00d442f82d70572258a092c19b057221b400440ed93b6213202dc7df15ea1f6201ac035089e07c42bb89db0aaa0ac41a780cd01da2bc4259867b00b6239c427405b806a113c4a781f105620334076845d003a080402d8035089e03b457884b30cf607c42bb82b10aaa03341a788a30cca1fa207dc57d001103b60f88577006a114c00e80e908ba15541a9870d0dae036c05789db129e113c41d87f3102a0d0c3ef80eb8572259440d842880b7105c5ef8b850fda0ae402d404b8d7a0e4a01ac1f10aee0ac44b6855510be050c28c803505c2012c1f280d7086e03ac137826d060e0f4c1c640eb949e08443568b2b0725012e2bb885f006a25b428c81f10562050c2aa89db003a03a417082e503e2012c183814d041a293c37181c6809707c402583d700fa0f6439786d50dce1c3403080db06a600041b28aa48097235c04b804b00c2117c1a9406190c213c201ac0eb00c225b428b857710be07c415881430aaa00740748009006a06fc0ef81cd03c2083407d87190daa03b406d80af0f1d03b60a18437024900d607680eb00c225b428b85190a1e15dc42f81f10562050c2aa89db003a03a409d803501ae10dc092820d149e1a92092c24904e20494314838713fd049627584f1024a05e201ac577040205f4124827107b21c341a9836107da00d41ef862a82fb2b9c317835307e61c3435f814882770b5c0f885770ff62e2c3cf80450fcd03b62bb885f03e20ac40a1862101f606fc07640fb841a01c4078c24911f103b607580ed17160382076c0610012178442f82d712da143c00e80ed01e2001c55987e881e300744b6850f00c200242f088c901db0ae45a588e511c203b2075c06101d60072076c32d0a8103ae4bc86730ce2038424b85c701d609ac3ef83e50fb20d0c24640eb85722d2c4638c0f0d01018605a89db10be00743fb82d703e215dc3f1804517161e6a022cc45121206fc51b402988d2105c33288a3170a00e200ec1f10aee0ac40228ae300c211842aa8bd101a625b428c885f01da09240da83530352013409d8525003a05f44b0802905b9018602280fb027614940f8857704022f44158896d0aaa217c066850f0a320d3c00e844f01e2083c0df802f001203ac1a18b9900c103ae2278893082e1d5c49984b30cf6264a030c343052e01841bf8a5e803b15dc0f880ed0492034c07583530e0e1c3435483d90082007454140eb8492034c0f88577035205f407588f9060e24f20bec099127a007435240fb83e215dc0be82b112da217c454825101a6146428b8463009a31d40d480eb01f609a42cb82dd00520dc41f386290a3e126c33742518aee07c44548bd112da1554158851901da0d4c069826904a106d6383870d0d520f6400e8a0882fb09bc0f882771152293c16e413b808a07c42bb813b036a2f444b6885f05621554454851901aa034c076830304d21c641c983890dbe1c24020801d06a6083c231893d005225841b8817d0c52049433741b5808a04ec0f8857713b62f444b6885f0562155428c851701aa034c0768303049206d41a4817301de01f437d8a86869311841a487090d5a0d4c00e893c836b1fdc0f8896d0562035441d884d0d3a06d433d84b308ca2bc20e0c8c117a20d4c38386a905620704078820e836b07c42bb8511109e) (q (ReplayFast.packedGroup 6 0x74420585450c8110de1fe8b56886b065409a443188e210042cd834318560a5c3d6891516fe014c2ef858e85ff0a540c882ff064d10564c2864088230c2c51243f58452023a04ec76500d2027203bc3a90cd201da1f9c0b30d910fae04987b88797005c1e543e78b3a2e9209cc13914c50d9612488a106ca1d0a1f2c28b01321ed21efc7ff04ae10aa1eec16f168d0f460b781890c2d095e1248257054d0f2e00a800d0e950f2614d816f0d010f1e0b781890c2e30da12bc16f0c2d095612a868d04ae097403e425584b6095403e43c583121fc20e3c3c507921092004c1c70011045e08b8008847b08f4004405580aa00221decc7700110ec61e58008871b210c0044389906200221bfcbff00110dde3f7800880cf019c0044369902200221b2ca2900110d76465800886932364004433d90e20022183c72900110c0e30c800885db182400442e18cc60022007c00f00110b764158008800f001c00442d998ce0022152cc9d00110a3e4f5800885131a840044287937a002213ecc3f001109ee650800884f3150c00442778c060022139c639001104ae0958008845708ac004426f96720022136c8730011098e4f2800884a31d74004424993ba0022120c8e9001108fe46e8008847722f4004422984520022118c2310011089e1138008846708cc004423984f6002211ac235001108de2ee800880d701ac00441b3836600220f0c23f0011077e11d800880db01b400441dd8bca00220e8c2390011072e12080088357176c0044189839600220c2c1e1001105261438008820b0a2400440db8f06002415c8b4b11ca238400c40d784c60d7204cc1d10011024e3f38099012501a60348008814f119426885068133026415b87e6813b1d541934099840207543fd4093855222846314075857a02240c287ae80e701d403984c90e5a1cbc384872506a618144aa407d846e002202fc40d051e0d6402f83c70a36244c3ac4057865a10a2023c5f900b50116017876e8053025c0008047014e01f404e857703e2217c16b805b00ae011404987d907ca3084014409383e20ac442f82d7008a06344a7893105da03a404980cd177623bc01e821104ca063419386990fce09c404c4057813a15dc0f882b1019a1e2c15c80d70f2e0f943c888b3007a015c10781bf16ce0a9414c874481af19942348417114604142148377007102762bb81f105620334227845d08a600a43c887970cca105c451878b057225ac459402983e2217c16b80450fbe19940f882b1019a105c0148b1b0a221f8a03ec94f012e029c0704051857222da023c85f01ae00042bb81f1012e0b5c5dd8b8b03b900062bb81f1012e217c17682d705622eec498894f00b600043c280d708c201f40d5809509ca014433785ab13be011c04e82aa812b035403084f302b61cb4395849d016e062203ec1f10aee05740b980ef00fa084437d826504f20c9c31084e280a307c4454862707da0522000c0a70aee07c404b885f05da0b5c498894f00b609243b88093000208340df80510be21da43b782a70552194c32c829b0d1a1a544a8831f0966302409840518aee07c4227845d10b21dd43328417163614445c2877e800300042bb81f1129e24c442f82ed014e092404980971776016c04a861f0d7a1b4c06d845d08a6014206dc8f901330f5c39785f30c4e0dec0308b0b09e1000604b80a7049215dc0f88211041e217c02d85f105ae253c3b8876912620bb404981bf0132187c38486d30dca00043b782a70ca61964154868d0d2a0c7c34c84b303be1e0a000c1f108ba114c1a980db141e000c000409984ca080404e827100121e0c34c87810d220afc2598c2909de117424b877513ba336a049c179012602641084249814e15dc0f8809710be0bb416b82b11262253c02d85f108c2094434884b3049206ae0f882ed09e209cc13681ab00fa0f4c37d871b07ee01345434251812e07c415880d5019a217c17682d7177624c44a7805b0be20944259826f0cca1a5432b88bf089a119c01c426f88c215dc3f98699107e17cc45483d507ae0dec248872f070e188c3128bcd00c1094604b81f1014e217c17682d7056224c44a782490aee217c04b846104da09cc27681f1056203545e8893100b61264128426d808e30a4155425185da187c28f8415156d0926070846100b607c42bb815d02e603bc03e8211041e1bec0df827903bf099410085f30c4e189400484eb092e07340e389ac839b0e1c24e8b8c838f1a8c4ee8a490d0106ae0f888a909e22bdc3138149949e1d4a053cb8b012f07c4158885f177624c44a7805b0aee05240748097005a0b4c41e81cd123e19c454783dd0c4a124421c820d149e1b4437481c7000606ac21a80da805b0ac4066820103be1f543c68473095a063c053842d0202223434b803d005a0cb43fd821113ba295a0efc69b033611cc05387db0f15029e23984ad0a1a10b40808383014e00b4032409785ae2eec49880d708e6025c0eec7a1008a1fa204bc2d3039a247c4278009012e1fa20a4c85f05da0b5c0f882b1177624c402d857702921e1406b81dd0f422d3441e81cd151e22a41ee8b8e83bb035442081f1095a077442a83eb109e09fc1b48c75103d07760ca869d02fb21f4004414983e20ac4066885f05da0b5c5dd8931129e17c40be81cd03ba0354076814883bb1dc4076c0ed0011) (ReplayFast.packedGroup 6 0xb407682b080e303dc34c82d7106a217c18581ab00e1047e19a8a1303f902c607b8127023e1e7c34e825f07e202c41d683490289047e08f8a8f024e03dc05883ad03b219cc33883b90946171c24082cb03a102c60588127012e1e1a08fc0b101ee23242a882b700521e1a078c2d713a502c63c5828b14ce02c43c584890516021c07881dd046e1e5420c811f0cc223c43a240f1891201cc078414583b2072c144859d0fae115429e80a30d321052093c1270f2203dc0a285c707e2077411b866f0ce21e7c3ca849711920fb42c3836f0832154422882b9056e1da43c3804d153627dc1388029022e221419a842f08f210920a2c145024e1e4407b81530b1a1e2c2a8848900e60ae43a280290ed226e4176804d066a045c3cf415381ee1e1c102878a828b0a2c3c5412786860514093842a828b196c20c841b01f61d141bf81dd046e1e52093c343092e049c220875b1371049e24b875b0f1612240398744823f0a645d0411787da11741b840f7816a1e32079c33507bd03c6124874481df2c54586851e80e301c40f140c9882e20ba063c1d9022d03060df8bc08163108c20687a10c661e5a03bc1490b8501c62668794806b0f442144027804e1184100801d01d21a6412f8029034600d403880770f020afc05882fb0eaa0be418a828d00d2032414f8135025a304c24580c103160052058c1a30d3221ec348817d000e1964259815d061609f4276834d016101de100825f006a068c34c830108c2188403b87550d2212cc5808791138e2a6c4988c2911f101de310809117161e444e38a9b126223e2038c20104be00d45e9846101d206fc03b804d00e2031c17d875505f202440648b8b0f36070c2bc40c98d32097c10086af05ba092415f40c78402097c0df869901d221ec32c8323054e0afa038c1a30d320b5c34884b315020c043108071185203c203bc20104be00d434c84611032070c5c58791018e0b5c43d844b000e19ac03b40c783461a64100825f006a11842bc895b012220543aa8bf70896001c03bc30b155101c616b82ab02ba05f201ac42303461a641c2861b0622157c30a83bf00ee19ac605837906fa003400a8758804f00741f88201004e06fc01a81a3111600dc2cc87e104a621fc1a388210c8100d601a857703e206a4553820f00e201043a982b0804f0fc40148594803b031c427801d0f76081c3f4401d818e213c013801d02da1e840ba826d0ff9031e06381450f75031e00e802702ca05cc0ba87fd02da1e8431087e9018e057406483870b8e097c0ba816d0f42160c0b98165049224c447c83d507a62994468871b058a03bc0df8a49039601ac39e40ef872a05cc0b28461138e084c10683f701de03cc3228177017103263f480c70b0624c447c839307aa0f6453288d102320b0c24b849d035e00241ef80af0789031e58a8b45173e24c45c7401d8fd203dc013801d028a1eec06487fd0d3a213c310879904be06ac063881f08be062411540c7895a1e84427858306c2118c02680c7108211941e381cb04b225a207bc027003a05143dd80c90ffa1a74427858302ba03a4310811f0f42218c40f8993009a056c42080c7818a05a40af80d501ee031c322812701e20aca08fc027003a03243fe869d05fe054a064c15d02d603243d087e9001204d41ef83d100da21d41e240c5818a1a4a07dc44101f5007610480e90862264c40f801d004e057434e81450f7601342c6815b10822b8c01b8087023e0b3c5bf841908560cd41b883e307e2110a0adc4651286143419a8bfa828b16bc3f441278b5e1eec32282108137026c1fc401d804e03243fe87e90b5e1eec34e84310f32207c08f801d04ca07c463a401d804e03243fe869d0fd216bc3dd87990862207c0748993023e1634026851d0bb20a2c2a0833506e20f8c32185f10039047e2ec803708a614840bd40c982d62292013c0c9004e0704230849d09e60ecc33740c98fd216bc3dd846d109e160c2e68a9f137e0cd4058c49707bd009e013846d109d01ce1bf865d076d009e31081c108c2009c05880d500e502c63f483970d9a16bc3dd80f50bce03e40268041103e1a9c5b284f30192125c12480af18360f7a039c7e90b5e1eec2c186210382118401384930e5e0e5c3668709023e01cc02680f90162049c44180c9004a0ce44678c0c824f051426440739082105c310881f08ce25cc214849706ea13cc27680730d4d047e249872f14122d3c07a86a700c20514278402788f6070423087e90b5e1eec24c838702b6049c27684b3096a2104236884f0b06047c026893d07de03e405880cd082e009c1b6834f03ca11340df838a804f149c013864512cd047e42081c10fd216bc3dd881f0682160c08f446d8fd216bc3dd820780520bb2069cb8f01a62a0410382b088a716543f081bf138e207a068c0d1018a03d20e0c20904be1a743f485af0f7603a40e0843107e20bb400e81f115c617c415888410c8603342328417111213dc3ab41c18fd216bc3dd81c108a6082412f869d109e117c40f804d01f203544208465082e22241e384290f3209640d581ca88bf100423883dd0c2e1cf4213829b094a0a9c214898f037e0cd44678384838303a4310845b08c6264c3a784310381114e12487e8838315dc0f8884f0382283a143c42715ba095a136c2870b3a0a4414483ad07e209dc1a383e704da))) (q (q (ReplayFast.packedGroup 6 0x5fe0bf800083030604000406980d20002035c06b000106460c88000831b063400042c389620002094c1290001044e0898000822b045400042c18cf2138a159c6790a150aae33c84de807719e401d429f8cf2187200ec69500390a4e345801c85071a3c00e427d8d1a0072139c691003909b626a801c84af1a6c00e42558a460072129c2fb003908ee17c801c8457135c00e421589b60072109c54900390846343801c841f1a1400e420d8c260072104c60b0039068e0d1801c840f1a2400e42058d3200720fec423003907de335801c83cb19a400e41e38cca00720ebc467113502f62b680bc839b11cc47a41c78b1a07920e0c511088906be17a8c50835b0e841d841178b0e045a0c3c477030d06a620d89b082cb02640b240a981520da20cac14905b1058e1498cba82a714740a940a38146058a0c7c4cd0039062e1d082ce82f70fb42c383ad0606047c3a340ef90ca0b442ea85cd05b62b5407741778d2e00720bac29708e20d0c200859b1856245419782cf0cb604420b6c467082e0e143be83590a9a12cc06684f101f20f8c4d0416989a2007202fc47500bd0366148869d01b105960ec807c82bf197c12b415b883211cc42d4135826a0002098c1310001054e11b837e81db1a742cc8903010e152c2908827179210642528443080e18d404784cf0a0e11cc232835b0cce0afc32680ed1269052e0db85c4828f2ad441d8467074d00d61e2803480db01b40004145811a2eea0a1c4a9000104fe11d81d9125a01f2093c461024e12b41e080008257125c2568abf0001049e074898b11250446255891c81a30b1c1648225021e034207bc6470c860ebc2a540ed899e2262075c07f107503960a5888901c9038e2b585770f6903660cd886681a7152c329865d03f60fec15040c381c21e9a04ec525100a158a020c3df054e002619a81bf19a1001e3b58007003a00243da8041156a008c3d882a70ca6197c14d82990e76006c48082ef151622b45dd80cd161e12cc1278447089a0d3c48080cf0f62119c3d580390b022e440fb83d90e2e201a020c01d053e075c55a890105de2a2c5dd87b1019a2c3c127841f0186042c54481ad0b66089437a86f70736127408c400985160a9c247829b01b1001e00486530cca108c02087b10ed6034c3d383b70f6a2be42308569121a0fac2e38b6f000d002606987a717160004004809d0f6a0f9452483b7091e196439d806b025a0c7c12a8764813b1dac06987a7171600042308525013a19bc24b824907be04c4139813303021cec04b82590222119c072409d8b8e2014003869904be0c5417c809d0259002612480090f6a0f9424483b701b323c439d40098ed6034c3d38b8b0002118429280d90cde125c1ef8377066a1d5407183eb19a206fc1538a49001219644a8831f0d1d038e003869913860c2c0be8a25176e1d9206cc5c7100a001c12f82d70eaa04ac1bb40d386020b02068c39b0de902c60c78000814f04fc0a38948812f185c213407b965e0dca038c3ad0ab9007600e87e880a312b400040419716000200ec01d051609241db829b11e21cf200ec20900a2007442a8041109e270448f849700e2096421a8b4c80e3173c1ef8497095a2d3433b40518b5e1eec4278583003a21542e78041103e0fb44c6845d070e18ac228827101b2014419a83370f0a2d9406980010b52230c1ef4041909e02d402087fc80bb03540688b9b0dfd012e0ca800080830104124804b068a0f7a025c0410b5e1eec2c186170e7a109c5a5829b08e21e1415383df004e06fc19a8bc110a9010624b8041003b007402887848083270442a402d86020af445887a4800303dc058879b005a1e7c2bd878b00e21e842e7807b0f0e010434d805d0aa200043378497012e038c0258315014e03aa071c69b0d2217c42a484830c59025e03d878701ee00b43c580710f420104058879b0f3e01743b4869b0b9e12cc26884d50f2e03ac128845b00960c9c21d84fb081e0a12020c0b10f3600b43cf85cf070e1e2c2bd80f70aa20ae43b48041080a025a020c4610af6070c5328041144227044b78a810e25025e07b878b01621e6c016879f0aa20ae43b48097073207bc23085cf070e15ec54d86ff0cde07341eb8a2110122c7420983f2812f03dc3c580b10f3600b43cf855105721da42e7857b14a62f4446088a90d5a187c2bc40718f1603dc2a886330f2e02c43cd80710f0e00b43cf82b90ed215ec2e7866f092e22241788387004612741f489cd04e21394141407b805a1e7c058821501ed01c610280f6805b00b43d080f70f1601c42a882b70f0e18cc04b87970e160b8a038c02d0f42285c058879b0f16188407b8551056e0ae43c387690c6622b4545890117762acc2c1893103d6118437980cf0f2e12cc25b877d013e1aac3c88339121500b6016867901ee1e2c1ae85510ed20adc013878680970b5c157402d81ee00b43c3804b05ae0be43aa8827055e0334038814301d501c623982bd0dd5012e07b802d0f0e0a441d28769009612cc26684d10f2e03ac22d843f00e230542d140718d3211c42008849108e0e7a025c0f70d3202c43cd874d0d22209c2f881a312aa01ec3cb8c1508e2038a016c0f704be03dc34c802d0cae19ac334879507fa12ac4a286830d0a071c27d8326805b02c43cd858301ee1a641808071101a24ec02581f10be2) (ReplayFast.packedGroup 6 0x6631080b50fee0d9401f82d70cfe12cc55a883b062a0c4c15b87b50032217c3be403f816a1fdc1b2803f056e1ed402e8027024e0e4405a83650fee00fc310805d056e1ed40138023024e06bc0558a4f03e2051a093c0ab016a1fdc1b2805d007e0adc3da802702e6049a055c365016a1fdc055831f00ba00fc15b87b5004e097c31080199032008c55a816d0b8e071c011846107be125c3398019054e06fc22489c7035f06bc47c41c7809a118419a825916ea0db40e581bf038d05b63378497093e0d1c1ef40ab816a1fdc1b2805d007e0adc3da8027156a20ec230825f064e05740b68819009a03e4066841701560d9c2e3830b0cde125c1ef8335069a2dd400d839081570f8c055840b16ca0b0c1dd83de86cf190c32385f1075e19ec20684c712b905b605a87f7007e097c193815d06ca0adc3da805d004e049e55a883b08c22acc0b6405d816a1fdc01f825f06ca0adc3da869d064e0574025812713360d9c02e883a86cf049c05a87f702ba0d9415b87b506ce206402680f9019a119420b828709f21d5a1b3c0b50fee1a7415b87b5080211ac1b34127816a1fdc34e8365056e1ed4227812708b6100441d836787ca105c19881ab0a06132c1b343db8a3e1bc406785e686e70c9c27e8642858317c402d81a2807f00fc5c580b50fee00fc1608373104e090c05a87f706ca0adc3da83f7005207f4109827d04e6195c0fb81e502d20d9c1ed43f7816a1fdc1b282b707a21ed21b9c0b50fee00fc1608365056e1ed4426832704ca09441b982f107a10dce13682730be2016c31781fd07c60a0c28484ab06e500fe05a87f7007e0d560258129873201441aa83de807f02d43fb884d06ca0adc3da83f7021604a41bd8461039e0bc40118bbb12020bbc54481eb019e1c5462980051412009401f412987ee02d43fb82c106ca0adc3da884d00520fe40fe8191030204a4047821307be09f419a81f703ca045c409881887ef02d43fb83f705820d9415b87b5109a00a41fc81fd03220604047821304fa0dcc03682c302650fde23080b50fee0d9415b87b5109a008c0e7837b1776240417781eb0e2a314c1cb8a09186a28b2160c0b50fee0d94426831f07ee0b041fcc461016a1fdc1b282b70f6a00a45c58a9b12620dec124815f07f2103c1fe87130a3e27fc0b985e7012a18ba1fec37303fa02d43fb847b162a2fc41fe82550536006400e89510261103e161806d02690ff60fe837317e2068433043f98b52172c3378497026a04c41ef806b00da0cb408a8bf087ef0d9405a87f7056e1ed4426825705e20a8c1e8c2ef07a10a8e1cc805102be11c415143e986f20c821f2c40108d61c2c269805b0e4e255a1edc83b01aa116c05a8819009a0f5e5cd828087a70b5c21f8aef05eb12cc17a43d185a621345dd867103d6172c2e980d0879b0674572414d85ae0a0a07bc08f029a03da1c7c27304da1c9c0c7838f0fb2100432183cb83560f1e1858a02871f09cc1368727031e0e3c0f28a03074f0ff41858642871f09cc0b487df08ae12cc13e81fd06a20ccc0cd84730a1a0e3c4ba43338dc21dba184c2d706f2101c284850d02d211cc3ef895b0edd074e0258119009605f208cc2d70cfe12cc283846508e61f7c03f876e80a7217c3d281d313a6024c02987d90aea0d44479867d0cfe17c42ff860106661f8c2888119120e0c2419a847305fe306406c87d486671674144814907e2301a0e9c1d30089046626184c113760f642ea83db0231074e479844f08ae1f6430884010cfe12cc0e987d5025614140ae8c190161074e0cd869d01bd014e21780530f4a23cc0e989d301250c6e22b83cc82df07f40d1837906d20e9a00cc01902de0aa424b86590ca60b4c03581430586003433785c703960784189831d0636088c2df800104fa042c5444067892e019c33785cf100a17345598931151622b4169809f00a1019e24b86590ca60ccc1f582d300d6050c161800d005219bc12a85c700ce072c1bc831d04f90cce24b89c080330a6414d8497016a194c3a187a9133a0b4c02880e70e760ccc01389c100310bee17d807c878b052414c81cb04de171c4a080d2877308ac23c4345868a1ffa1d9c1a304f90d562388346822f013408b414b83fa09540f2814b06a90ec60f28bc8874f068c102827c874b0144232804b191604d21d0c34705fd0a8e215842704b2140409a40fd854610ac07e8346873f03f4154439980a20a1a1cac16903c60a4a198c0510b8e125c33a41b982d2078c0dc4057894a11cc0068017002a0cc402b439380b20de21c5c04b06550df63e78c3712c90de6129823b011d0dde2d084010d3a22ba1bac3cb14010dce0fb81e517e10da60fe865503ee079419781a482b3056449442ab81920aac3be41e7857a0634195411b8002072c0f3811a86bb093c485871086b30e1466e41d7882e11940f1816903ae1d5a097c069025d0d260348134868f096409a434386a211641b643418b8e0eb429e43118286231217fc05108590bee2de81ca85f311644bf42ab82b20aaa17ac5f104e50b760d0825505260d540b4835a85b307a45e840d78456035a167c06d0395035e14980d705050b2e27b82c7835609120cfc5f108fe068a096c30b1401047608e819e80df04740374001825a0002097c12f000104ce09980008307060c000419383260002162c4af0001)) (q (ReplayFast.packedGroup 6 0x15c02d814f08c203a42bd85cf0faa026408082a502be0564329829b050a01ac337849707be0d1409983350fda11e444f895107da284c226416d843a18c20b4c1cb00d605660e48b59054d055e4e08018829f08043b887d5013203020a6c1fd0765016e02d80f6828f2e2c02b412388c20e1c337852f0a56127428980fd8e0206c2077c2d1003202ec24b8b4303a9016e02d805701de006205dc24902be0a1c215847504b202ec09a83c9073d02ee143847502be03f2055c52f0cde0cd424b87fe80ef143c28881fd0cc1016e02b8b8b0185015e03b805b00ae095c0558093052202ec49a83290112083413984fd04ae0a443218273031e0cf416383c68177016c055809300ee015c15b829104ae02ec413820d04e60dcc0c783ca8177015c15b82bd04ae003a055c07700b6015c00c810104ae07640a3407780ee015c1bc819d00b6094c009823b04ae02ec20380ab0a1208241988647079a0cc410c81ad03a212942e040bb8176016c04980df8202006205dc05704ae016c1bc8077033a02ec20380510a1102ee03480190126173c0f340ad892e04d203bc05706f2095c02d83cd00ae081c1bc819d00b6094c009801904ae0adc03b82d3123e024c203864306620c2203bc05700b60adc1078211031e0de40ce8253002601a41a484f7058a02b410b82fb0539016e091805704ae016c03b83eb04be053406f8273041a02ea06fc05704ae0b5c1bc819d080e142406f80ab0662068c32383af12b611ac3d8414d80ae01dc1f5825f04ae0534193818f04da095c41384fd041a09141638410829b063c136825706f2081c203828d058e289202dc12300ee006402b825702ae053c13985f102b2209c193825f00b607f41418655029a11c423285a706b620fc12381e913a905662f8805b0425053e12b826d04a20c9c27d84f90b060a1c0a741578032015c1bc809106020b5c2c18a9b126223e4532857880ef00642e7856300ed051e0258326828b07f40f2825504f9048e02b801900ee051c0a282d30ed6095c48f87830582097c0918827047609cc1b9818f03560c2c5fa412384be095c193825302460de20a2c25703360ae40a241478f4a006403b80570b0604040a3814f84ae1f9c160838f04e612ac0b682cc829b09cc28385f10956129402d825514bd051e12b825306f209440ce87e70582101c14682c70156063c5014123880e0a3416380ab031e2fd2072c46501c903ae06a82f908b2048a072c16903ae039428340bb904e0c9a03bc057009604a412b8077057e003c075832a80ef014402b804b04ae11cc07182ff0a1a04c41c180ba80af01dc00c805704020b4448f81d4823b10040c385c280ef053402b87d50032053c3b881010ff605dc0ac81470fda11c4200807706620474281414786c20d6c3f9819f08b603544ad814713a9053e1d18056829b015c3ea8099073211cc23282a702520a8c53387710fe6194c27d814d12b5051e16b81e904e62c8c419413783460b82060c8b10551015e02b87a7018204dc0ea412d894232aa02bc057018200640ab82d5168a2d0464282db05fa128428f40578032030402b8177025904764318401029e04740c780a1032608241ba881306160f3a02bc0570182051c0c1815982d2075c20b846510a2082c1ba81f7094a056428388250239082e0f282090729064e163828d06e9060e0608057028e1fcc0c1877108b603541608b9b03261fb4238840110c6140c0a7818f058e091418583748327035422d804d0501060e3b884ab094a0dd40f2820902da0a4c13981fd05ae2f5a0b6c20904da0b2a0a3c019018204b63fd81018b9e158a02bc0c10faa11cc02b81770ff6051c24b828680af1f5402b8473050d015e00c80c1025a125c2558057028e1fec198820902da100408082c682db1fcc3f6835b189206840a541478032173c33a412d82b609ac0dc84ab065e07940a38394820302240b640c1818203de05a87a6818302d4060400987be002452240c1820203040bb87d500a20a1c096812902be092452284ff0306064c1e480f6825b01440bb8863080211c40c181930a06023c0c7820d058e04b412240c1820200642c187fb0faa01441ef8a45066a030207bc20b01ed0c7e12a85c485bb07f40f282dc820311cc1cc831f02021f9a18fc051016205dc43180e283cf221c09a41018032173c43280b102521f5205dc507020205a405d41c7840a0e141ac81af877e05ba0c3c3310a0505b61368186803300643f141478be2016c12a41458656049e19280eb84a60942071c05108e60e82051c0a3026902362dc85b70b4901760ec81e6803300643bf80b50fee0ae41b2403f840a0ae40c683250656094c3934019816a1fdc1b282b70f6a00644e7803f004e02d43fb8365056e00640a287b4807f02d43fb8365056e006407187b5011a2f4c4e7870b13aa20ea00cc0b50fee0d9415b87b5007e0c5400c805d01d6213417883d1025103ae05a87f706ca017401f82d70cfe12cc33e85f100320c5418983170156100417180ea81571424198864280bb00fc16b895b1076006415780cd03ad006601f82d7016a1fdc1b282b70f6a00641bc8027012200a454d8931109a256c1578885107603344fb80c91031006605a87f706ca118401f82d7056e1ed4011867d161e0064426871506f617f41cb8a090bce22a451681eb1869) (ReplayFast.packedGroup 6 0x6a40208b3c812b01ec04684730faa22c4411826b06fa01045bc84f909b10236001807b07d604f404a8471011a0294055813d106e1f7a052c00300fe1fca046c5a108020d840a4870b014a0232055ca1d0731029600180190ad6144451382e50cfa17c42ff86410b8e19bc29481c108fa0ed43bb408d800600643858511085e11c43ea839905a60bbc0464095800601ec09e80b5012301d4001407b87d6036403d408983560222046c64b02820b2433f810d021e1b12044c52105c101ee1f5869d0292000c03d847106ee266408e407b81ce1dbc073800300ee01e603f87de80ef0b8c001403b84ba00ea032c2bd00c901d603f82e30fe501ae2b7867e80cf1694046875f04c20a7a032c18d11c5016e34e804b00a2218a02bc69d056e0a441c540418f9e0f0a01fc2ef12622a2c5878710803702dc1cb400380ae2e2c01f805700820064001801b0b06173c20285cf070e24c454d837b0cde147c24b80f3153d006e01f8057008200642c1805b0006009c124802912622a6c032807505522a14035801b0b8e07840e5831d04720514117401b8036000c02d82a7055200fc02b8041004e118400c8583040219c452983870cde019c24e83df02e20f6a03ac0570082016c01f8027000600a40fe824902be00642c18201037e31c414d88a100ea19540fb81e514be01b4161840f101608f41ef81b7045e097419f822c80eb07f403b86610a5a068419a842b02860b0c52f406586020b5c1bc82af055a0244067864511f22992020c05700b6000c01f80e9000f001c4508c78800f0adc003403f80ae2e2c02b800300b600640328583007e173c03a89c1092e126424e804107be092414d80ab066a1dcc0e1893100d602e4085813280eb0ae4154818d03ce01a411983e8807f000c00c80650b06015c02d80db040a097c1608029007e01d4498815f00f2171c31f864307c601ec24b83df04b20eec5ed81ca80f70c04279813902ba05e4193809106f101e6001805b00ea032c10280190cde125c1ef833504b214bc09a81bf062a299c0a6403f88ba00fc42c8775058200a403c40658006016c019c301120a1214012cc6f0181000e02b8b8b00ae00cc00c805b004a000c2bd80e9008a173c1c38a53005224c454d806506f60dbc08b83ed13ee09c438983390c56221440485f708662442032c7d901d201142e78387005224c454d837b019201942f382b103862c7428f864501662022012c01900ae016c0198003060203a4022857b0b9e2a6c3378089004a0dbc1f684510c5602543d98274804b15ec2e780e9008a2a6c337808906f60e1c3ec8065014a032415780f501f20bac012807a814b15ec288885d038214a44a485f30eed02260b984e902d901962e7857b070e048c0c38a2102e60222001c7e7004e1f9c065825f040a03a402287a5153603fc00185c70cda17342ea813700ca1f6405e88cf037e072c0348379014a0c9c106811a817b0ce40c9832702ba13cc27683ef06c602f2032c25f040a058c1c6837907c62604193400381d2097c06587a5040a0e1c3378497093a000c1b08581020a06fc083818103220c54032808f0a22083429480a504e60cd418581ab14060ee4216410784be081400782d706f201a40978b1900f904162c0890d0a5614bc0fe83fb0346143c28985150d620b6415040038fb201d4288856b121a0704294864b06761c1438186e9038a000c0f989d50d9103fe58a86710d662d145cf85c70e12124409b87390a22192c05b82b1055e07d445383d512aa18dc3d9843306a502b60ac810502ee0942052c6430c7e102c10c82ce80cb0fec0bf403380b6015c00c80a500661dbc5c58201020e063424b80ad00d201ac1bc8131064209440a8810301fe11d40324107819627043f340cb840a097c0ac40338ede015c5c58019014a160c02b805b031a00cc3f385cf070e041c0e189c1092e1274056806906f204c40858029126207f405c833512a621e423a84690fb205541f689b7003902e65298529153e19243608491072e10e439c86cd0dee066406582250e2629d405c41078b06173c1c3866f19a228842b4849d066a124439c887908ea24c43ec8607179d00ce02d818d040a097c193837900d202b402d818d04be081419380a5040219bc2e3805b06f208ec189803300d20ea40d940a5828e0292054c32905ae0de402c821b0226041a052c05b00ae02a405282050ede06343d2826311c60de4207840900d2065a054c76f005a016a052c0a502b207643b540a582b2063409340a18132076415b833d06560de405480a1014a05942de813e83270b5c36183788237060404740758346097c0e3403380b6094c1bc825100d2046a009c469186e0f0c03a8109002600cc3e340c9819a035406487de830f19bc274812282ff068c102818103221c9c0d7417786f20604192415986460cac0c8837881830c040604113819a044a0a7c511121a14a40df8335175d01e620b846705ce01e4214411383d20ad2069c17f022604c2044c4510a3d016e05a805b00ae00640a780e902ee024c45d87d50112159c2b581fd03461aec5c58099054a0564069806b04dd022645d809301d22e2c04c82a514ce09240ac865300d609bc1e2807d03960224106822904b60cd4185801d07be0dd4115848683070b0c0a18374810b072c0e8806900d60d7c04241778032)))) (q (q (ReplayFast.packedGroup 6 0x64028869d03a500b60018087006e062c0fe81a3040a05bc1b482a1034a0a4c041829506b221fc1ad822b0f8900660018087006e2ad43ef840d04cd003e016800f006a2e2c00c800304ae03a4043828b0142122416986730ce2125c250849b0b8e172c16f80e500e60e6c19687b10dde069c14c82f30a72275201acb8b0032039c03d80030d6a0b8a00cc003010e1e941f083410ac5003e0168019006a000c12b80e900a20394025803f04ae03a40078b6f0fbd00d60fe80e908c2000c00387a500e200c200cc0190006014401a8079007f1224073848f07be0d2c39d403585c600ce00182970fc21ad41de401981d2118455a8019000e1f7c206803180061e940bd87d88033000c2ae8013003100b61f5800307e20c1c17687a480331ec404c87de8027000c155814304fd00162928003800a2e2c0028013005a00fc0198019005a15ac28880030026010401a813d006211bc02984690cde2bec43c4035805a00cc02080030cde0b9401a85ff0cf9010600c856b00261f543378497029d00fe0708c41000500ce05a80130032173c2e3800501861f5445d809902d100b60028013005a03845f58002805b00b40018013006604f40018013000a0064018846f0faa0b9455a87df08d2017c182866f0932127443c8a27066a139c33e86b704960c3a016c0130006001415980190b8e173c1f5802d027a004c0018005056600c4170846f0be2237c3ea403180261e9c07787a4805b171c00980190b9a175401680f700321604001800505c217c4564867b02ce0e5c38483571722080a016c0130b8e03dc00980890306000c002808902920b842f88ac90cf612cc00d815f00620e0412c838880371f7c3be87d88027000c0028019002600b4288803f006a19bc2ea82ef1202192c587801a807f000c2ff8a8a806b001424e8499003214440018ab508c2124c1cb8491006a00fc325402d802600b4019403f816e0fcc07a4035800a000c0b984e700d500ce0198005007e1264001800500462a2c48080350b662adc0678a89016e1b6201fc019137e00d6001800508c22a2c5dd88ad049e027a019c003000a00640118ab508c215ec2e78157039e0dec17782f1115a274c38a86b709ce008407e402d80062acc00980350006006400280230b0611841778a8b177624044568931161e07ac067809f0de6173428986ab038614aa009c02d002600cc3b7402d800600140098033156a06343d2802d0fbe11a420b83c30211004e014803f00661dbc01f8033000a000c55a87a5005a1f7c0328417002500fe00c8583000a000c01f876f006a01d41ef83350082126424e8bbb06ba2a2a03ac497008100fe01a8005000606340208497093a04c40858a89151616cc01f4041806a006400280030cde26fc2ea803e806b006400280030b06173c1bd8387080a285c1778c52801307ac0684005816a00240288005006a02ec3ea4035800a1f54001800500120e6423880348013000c002807508e604f403b83c105a60024001800500ea11cc09e82010032160c22784650fe611c43f6804d018a02440468041025a2d145a084910e0e1c741ef8a45066a06fc1b580950d8d024602680190b06000c288885312b20d0c2ff81ed06721ac419b83ff0982129a03ac009000a01d424b8005012219ca03ac003003201d414387d50ce204b42e68a93190a2d0400c80030a3e0ba40b08c18812b026c4cd408d800600643ee87d48083000c00c8005008211cc238891f05a200d203ac2d5050e1f52020c019000a025201ac075027900160468097001200642c18003011a01040cd805108e600d4098810b05fe0cd44768add014a1a7c2e78bc114a62a7c0df81c305e22eec544800503d2088c05781bd0f1d023606f804108e600d43f383c10d3a010423980350336000c08c817c806b0ae45a5803505510106020808d012f000c028804b06aa1f9c12f869d02320c9a046c0090032000c02082d3107a2acc4988a8b025a2d14388405b80fe011e17187de8083010406f83550ede0024001804701922402015c2710055010600180df06aa1dbc1d2807880130064020805b011a1e9c2e786710cde1e9416a849701760022046c05b0082188400c809d009604a43d2405b8082006402d8471011a02540cd82bd12350236046805b08e2010400c80958b9e19c4048c2d307322a32046c05b0082000c18080e70ede240404680c880b7010402d80190202029202dc04100322b1c02d800301ce024409e408d8032000c2bd85cf0a2217e44e980a71445016e02d84650fbe1dbc03f800280b701043ea80190006173c3378497123e0b4c025805b0a0a12cc456405b8032247c16985cf0cde125c31080a280830754020805b0f4d01de0b582d5061a000a02dc3eb00ee010402d87a5078211c41ee805b0d3a097c4318097104e06740c4822700fa0744185806e80ef010403b8473011a04ac14387a4811b01dc02083eb0f4e04943d2407780821dac001807700f701fc3d84041811a01041f5807b03aa09ec3ea4041811a11cc1f58149012a02ac04c82bb06fa01043e7842704b208fc10d833103be0d7c1fd40ab816202ac059800300a71f7c17280528167245c00140b185aa0292055c12b03990256046847300f60fac0a4809507f61f5404c88b100820882052c0b101c5025603d808d08e600e404a88b90faa) (q (ReplayFast.packedGroup 5 0x360068092802311743ec4005800a0c6a001c0110005012e1f38002809310dc0014047875a000a020c3b7000500fe1458002806f09e40014035877a000a019c881000500c600288aa805b2c1c001402b832a000a011c28f000500861448002803f235400140198482000a00bc237000500560ee800280270d2c001400f87e2000a006c59d000500262cf80028003007c007876f02760024010800108e6066c12b800d005a00ac00982fd092e2b72009c00303fa021c00983bd06fe005c22086170f1e198408881e50029005e00180870a82240c5e4814b0ab20b72006c00307c20eb40ec82bd04420e4c1944001800600843ec81fd010e006401687e708ba0fb400686591716063400b840f088206143c780bf026200040a1823504620c7c501401780061e9401687e70b1200843ec81fd010e06342078017077a280c2a08a150295005e001818d0286034c5da87ff0262094408f811503a206ec3c7400d9716000c01081fd010e0634207802306b600bc3308419002e054c006402f83ee079450140178006021c20c8617077a052c00b40238006021c20b8469105a10a418883b08043000c0fe87e108ea08dc1de81f7084100660018201018e09dc3ec87e708ba00c2004c021004600cc00c802b0012000c2398441030a185c1e08426801300cc010801900561f9c23988b500061e941788087077a15045e485a90ac60b4c1778bbb0ba60022015c19b08e60144098888d12a202042824023956a1f7c20b84690ff2000c04387e10756100c03340218006021c1f081db075a0c1c0ec8303057a0ef42ad822103f607e402c87c7011e0cb406e810302b611a4027401383ee063c25284190115003e007801f0275003e0078013003f000c043801b8006123c1458489076e23c4340832d092e0b7c3374013860200bc00980230fce162400d801f00661f6401580210fbd00ae02680d507ad0086026802f0372075c1a780cd00920a0200fc02f00661f64026804701aa03ac17c80f9024219ca00dc02f093e2c0400f84b30fb2006c55a8020804708045c58019800605d434e803707e2097c076863e802703a410082bf00321f9c009802304ae02b2011c05b000601440da4013800600bc0748087002600843ec804d022e27dc1f68a81066a008c015842f08f20c4421480fb077a106c1bf878e80570d5c442870902e61cb4030402383de09a463e4021800607f401780e90402021c3f0855d075603242e386670bce0e1c1a78ca50666256c158843d097a09340f4864907b20a841bd8671087217c41ce40138b1200bc0e782f1156a008c1bd87df00261f644fb8021110a172c0154019805a) (ReplayFast.packedGroup 4 0x7c5c5800103b2011c15e818d04c60de402c806904360d7c03e40038002000c00487d907da11742b8876f16ca010c3ef801f000200440f180030c42011c0ec801d004e005401a8017005e035a013c00103960744034806d0e920de4017827c803b000400881e3000600243ec83ed0ae2188401c80270b8e005401a862b005e107411585f1003a113418c8379113e050c09740278002076402381e3001202140e581d1062e01a40368749005e0074115821507ea280a001c01100062e2c3f3820500ba007a001c00911f6004401687e70ede2d941028027001e000a016c011003201041f5401981960afc006801280070f8c00187a48023007c01980090022013c3f38031052200b415e80550076127c33785c7008e00dc0e5801900b201ba01dc00108d20af4074841700121f642ba8301031a09ac188842902121ebc24b82c314060cd401e82430ea216a41b88a1911b500b600087e7052200c400480110ede00b45b283e3001e011c32081d1009600ea016c7e70062004e00082910012003c01080470396004c0e8806906be018c10f400980120f040268471005901365c58008808300a4000403396ba0002011c201003d0026004801b8082197400d40098012007e00080290f4900260048047003e00dc011864f0caa197465781430065))) (q (q (ReplayFast.packedGroup 3 0x256c199800d0ae5002e0048003000a002c12b80010fb21dbc3f381f115c60b0463a87df072a09941d3802e8023000401c81b91125002e00083eb000a00243ec87a5008a15d4005400d85ae0bd2005c00300160062002c0230006004c00a819b000a000400687a4800b03a400080090072001400840158026005400085f9001210bc44987d90ede03542b9401580060024009842f1126004600083eb00121f643d2857500160042006c0f104c5002e000825f001e1a7400680210056011c31f8049066a0f8c2038371007a087c1af826103fe077c005806e80271f7c001800905c5004634e800d00ba004a001c0110006) (ReplayFast.packedGroup 2 0xfac0038003007e003c12f81d104460b4c17b40078006001c019800d00060fac02b876b0006015c004807f05c61ec2006c0410006001c002400b8006001e15c8024800b001c001c0030016001400f81d9008e0af40cd825708e602a2005c0010016002400180050022095c01c87d90ede06e43ef835101aa)) (q (ReplayFast.packedGroup 1 0xa40008003001200e4002825700220034050876b001e06e43d8400d80060024006400f800215d41a8895b01aa0f4a006c0a10f55001e00080290066) (ReplayFast.packedGroup 0 0x2d400d87d5000200a40058001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455474 : (runProg 6 (evenMask 217) (s2455474,get4 s2455474 0) p2455474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h29 h33 h58 h60 h62 h64 h74 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have u126 := (R u62 Z3158 62)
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
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2455474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z2054,Z2824⟩,⟨(R u71 Z320 71),Z1215,(R u37 Z2285 37),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R Z594 u74 74),Z1606,Z2480,Z3635⟩,⟨Z787,Z1855,(R u60 Z2661 60),Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,(R u106 Z2145 106),Z2859⟩,⟨(R u71 Z362 71),(R (R Z1336 u94 94) u122 122),(R u62 Z2349 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z664,(R Z1653 u94 94),(R u121 Z2525 121),Z3699⟩,⟨Z806,(R u101 Z1892 101),Z2692,Z3979⟩⟩,⟨⟨⟨Z155,Z4146,Z155,Z155⟩,(R Z1128 u94 94),Z2201,Z2908⟩,⟨(R u65 Z431 65),(R (R Z1445 u91 91) u124 124),Z2394,Z3382⟩,⟨(R u7 Z720 7),Z1750,(R Z2592 u122 122),Z3825⟩,⟨Z868,(R u101 Z1935 101),(R u101 Z2745 101),(R Z4004 u22 22)⟩⟩,⟨⟨Z188,(R u71 Z1174 71),(R u60 Z2242 60),(R (R u121 Z2945 121) u122 122)⟩,⟨Z526,(R u27 Z1558 27),Z2434,Z3488⟩,⟨Z761,Z1818,Z2644,Z3928⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),Z2792,(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,Z2058,Z2833⟩,⟨(R u71 Z330 71),Z1222,(R u101 Z2307 101),Z3257⟩,⟨(R Z598 u74 74),Z1620,Z2485,Z3645⟩,⟨Z794,Z1865,(R u60 Z2665 60),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1053,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z2875⟩,⟨(R u71 Z368 71),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u106 Z2362 106),Z3319⟩,⟨Z682,Z1657,(R (R Z2562 u58 58) u178 178),Z3746⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z2700,Z3986⟩⟩,⟨⟨⟨Z159,Z4152,Z159,Z159⟩,(R u7 Z1137 7),Z2220,(R u57 Z2926 57)⟩,⟨(R (R Z465 u26 26) u42 42),(R (R (R u29 (R Z1470 u25 25) 29) u61 61) u157 157),Z2408,Z3388⟩,⟨(R Z728 u143 143),(R u106 Z1756 106),Z2604,Z3896⟩,⟨Z892,(R u101 Z1939 101),Z2754,(R Z4009 u22 22)⟩⟩,⟨⟨Z287,Z1189,(R u106 Z2253 106),(R u121 Z3142 121)⟩,⟨Z546,Z1563,Z2450,Z3496⟩,⟨Z769,(R Z1840 u164 164),Z2648,Z3939⟩,⟨Z917,Z2025,(R Z2801 u126 126),(R Z4033 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2076 57),Z2839⟩,⟨Z334,Z1226,(R u101 Z2320 101),Z3261⟩,⟨(R Z621 u5 5),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3663⟩,⟨Z798,Z1870,Z2676,Z3968⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1108,Z2179,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z389 1),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R u106 Z2373 106),Z3324⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 (R u65 Z1703 65) 101),Z2573,Z3756⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),(R u37 Z2712 37),Z3991⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4158,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1149 7),Z2228,(R u121 Z2937 121)⟩,⟨Z497,(R u62 (R u29 Z1504 29) 62),Z2414,Z3424⟩,⟨(R u71 Z742 71),Z1773,(R (R Z2616 u59 59) u179 179),(R Z3904 u26 26)⟩,⟨Z901,Z1958,Z2765,(R Z4013 u22 22)⟩⟩,⟨⟨(R Z296 u69 69),Z1201,(R u106 Z2260 106),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z555,(R u29 Z1568 29),(R (R Z2460 u64 64) u176 176),Z3506⟩,⟨Z775,(R Z1844 u164 164),(R u60 Z2652 60),Z3945⟩,⟨(R u27 Z926 27),Z2030,Z2806,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1011,(R u121 (R u106 Z2096 106) 121),Z2850⟩,⟨(R u7 Z342 7),(R u121 Z1270 121),(R u62 Z2332 62),Z3299⟩,⟨(R (R Z649 u69 69) u93 93),Z1642,(R u57 Z2503 57),Z3670⟩,⟨Z802,(R u37 Z1880 37),Z2683,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),(R (R Z2191 u59 59) u171 171),Z2903⟩,⟨(R (R Z410 u25 25) u137 137),Z1432,Z2386,Z3351⟩,⟨(R u7 Z710 7),Z1728,Z2586,Z3820⟩,⟨(R u65 Z851 65),(R u37 Z1913 37),(R u101 Z2732 101),Z3995⟩⟩,⟨⟨Z184,(R u71 Z1167 71),Z2232,(R u121 Z2941 121)⟩,⟨(R u27 Z512 27),(R u29 (R u27 Z1554 27) 29),Z2424,Z3445⟩,⟨(R u71 Z749 71),Z1799,Z2630,Z3919⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),Z2780,(R Z4022 u26 26)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1206 u22 22),(R Z2274 u124 124),Z3211⟩,⟨(R (R Z571 u28 28) u140 140),Z1588,Z2465,Z3545⟩,⟨Z779,Z1849,Z2657,Z3950⟩,⟨Z947,Z2035,Z2811,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4084,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,Z2055,Z2829⟩,⟨(R u71 Z321 71),Z1217,(R u37 Z2287 37),Z3251⟩,⟨(R Z595 u74 74),Z1608,Z2482,Z3637⟩,⟨Z788,Z1857,(R u60 Z2662 60),Z3956⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4117,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1023,(R u106 Z2154 106),Z2862⟩,⟨(R u71 Z364 71),(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z2351 u42 42),(R (R Z3316 u124 124) u126 126)⟩,⟨Z665,(R Z1654 u94 94),(R u121 Z2529 121),Z3701⟩,⟨Z808,(R u101 Z1895 101),(R Z2697 u124 124),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z156,Z4147,Z156,Z156⟩,Z1129,Z2217,Z2909⟩,⟨(R Z436 u74 74),(R u29 Z1449 29),Z2401,Z3384⟩,⟨(R u7 Z722 7),(R u106 Z1752 106),(R Z2593 u122 122),Z3854⟩,⟨Z880,(R u101 Z1936 101),(R u101 Z2746 101),(R Z4005 u22 22)⟩⟩,⟨⟨Z189,(R u71 Z1175 71),(R u60 Z2243 60),(R u121 Z3036 121)⟩,⟨(R Z540 u91 91),(R u27 Z1559 27),Z2435,Z3489⟩,⟨Z764,Z1819,Z2645,Z3930⟩,⟨Z910,Z2011,Z2795,(R Z4028 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,Z2059,Z2834⟩,⟨(R u71 Z331 71),Z1223,(R u101 Z2311 101),Z3258⟩,⟨Z599,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2486,Z3647⟩,⟨Z795,Z1867,Z2666,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1056,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z369 71),(R u27 Z1358 27),(R u106 Z2366 106),Z3321⟩,⟨Z687,(R Z1658 u94 94),(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨(R u1 Z821 1),(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37),Z3987⟩⟩,⟨⟨⟨Z160,Z4153,Z160,Z160⟩,(R u7 Z1139 7),Z2221,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z466 u26 26) u42 42),(R (R (R u29 (R Z1472 u25 25) 29) u61 61) u157 157),Z2409,Z3390⟩,⟨(R u71 Z736 71),(R u106 Z1758 106),Z2610,Z3898⟩,⟨Z895,(R u101 Z1940 101),(R u62 Z2755 62),(R Z4010 u22 22)⟩⟩,⟨⟨Z290,Z1191,Z2254,(R u121 Z3143 121)⟩,⟨Z547,(R u29 (R u27 Z1564 27) 29),(R (R Z2456 u64 64) u176 176),Z3500⟩,⟨Z770,(R Z1841 u164 164),(R u60 Z2649 60),Z3940⟩,⟨(R u27 Z919 27),Z2026,(R Z2803 u126 126),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2080 57),Z2841⟩,⟨(R u7 Z339 7),Z1227,(R u101 Z2322 101),Z3262⟩,⟨Z629,Z1637,(R u57 Z2493 57),Z3665⟩,⟨Z799,(R u37 Z1873 37),Z2677,Z3969⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1114,Z2181,Z2890⟩,⟨(R u1 Z396 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2382,Z3325⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 (R u65 Z1704 65) 101),Z2577,Z3757⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),(R u37 Z2716 37),Z3992⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4161,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u71 Z1161 71),(R u60 Z2229 60),(R u121 Z2938 121)⟩,⟨(R u27 Z499 27),(R u62 (R u29 Z1510 29) 62),Z2415,Z3425⟩,⟨(R u71 Z745 71),(R (R Z1787 u3 3) u33 33),(R (R Z2618 u59 59) u179 179),Z3910⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u62 Z2767 62),(R Z4016 u22 22)⟩⟩,⟨⟨(R u7 Z304 7),Z1202,(R u106 Z2262 106),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z557,(R u29 Z1569 29),(R (R Z2461 u64 64) u176 176),Z3519⟩,⟨Z776,Z1845,Z2653,Z3947⟩,⟨(R u27 Z932 27),Z2031,Z2807,Z4071⟩⟩⟩,⟨⟨⟨⟨Z35,Z4109,Z35,Z35⟩,Z1017,(R u121 (R u106 Z2100 106) 121),Z2855⟩,⟨(R u7 Z343 7),(R u121 Z1271 121),(R u62 Z2339 62),Z3300⟩,⟨(R (R Z651 u69 69) u93 93),Z1649,(R u121 Z2516 121),Z3689⟩,⟨Z803,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2685,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1125,(R (R Z2193 u59 59) u171 171),Z2904⟩,⟨(R u65 Z424 65),Z1434,Z2388,Z3352⟩,⟨(R u7 Z713 7),(R (R Z1734 u33 33) u42 42),(R Z2588 u122 122),Z3822⟩,⟨(R u65 Z854 65),(R u101 Z1932 101),(R u101 Z2734 101),Z3998⟩⟩,⟨⟨Z185,(R u71 Z1169 71),(R u60 Z2233 60),(R u121 Z2942 121)⟩,⟨(R Z515 u3 3),(R u29 Z1555 29),Z2427,Z3449⟩,⟨(R u71 Z751 71),Z1813,Z2641,Z3920⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),Z2783,(R Z4023 u26 26)⟩⟩,⟨⟨(R u7 Z316 7),Z1210,Z2276,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),Z1589,Z2468,Z3550⟩,⟨Z780,Z1850,(R u60 Z2658 60),Z3952⟩,⟨Z950,Z2049,Z2813,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4088,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z973,Z2056,Z2830⟩,⟨(R u71 Z322 71),Z1219,(R u37 Z2291 37),Z3253⟩,⟨(R Z596 u74 74),Z1609,Z2483,Z3641⟩,⟨Z790,Z1858,Z2663,Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1046 u5 5) u22 22),(R (R u106 Z2164 106) u122 122),Z2863⟩,⟨(R u71 Z365 71),(R (R Z1338 u74 74) u122 122),(R u106 Z2356 106),Z3317⟩,⟨Z668,(R Z1655 u94 94),Z2541,Z3703⟩,⟨Z809,(R u101 Z1896 101),(R Z2698 u124 124),(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z157,Z4148,Z157,Z157⟩,(R u7 Z1132 7),Z2218,Z2910⟩,⟨Z441,(R u29 Z1450 29),Z2404,Z3385⟩,⟨(R u7 Z723 7),(R u106 Z1753 106),Z2594,Z3866⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1937 101),Z2748,(R Z4006 u22 22)⟩⟩,⟨⟨Z190,Z1182,(R u106 Z2250 106),(R u121 Z3037 121)⟩,⟨(R Z544 u91 91),(R u27 Z1560 27),Z2437,Z3491⟩,⟨Z765,Z1825,Z2646,Z3932⟩,⟨Z913,Z2022,Z2798,(R Z4029 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z992 u28 28) u148 148),Z2060,Z2836⟩,⟨(R u71 Z332 71),Z1224,(R u101 Z2313 101),Z3259⟩,⟨(R u29 Z605 29),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487,Z3651⟩,⟨Z796,Z1868,(R u60 Z2667 60),Z3965⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1070 u69 69) u93 93),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨Z386,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u106 Z2368 106),Z3322⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3753⟩,⟨(R u1 Z823 1),Z1905,(R u37 Z2706 37),Z3988⟩⟩,⟨⟨⟨Z161,Z4154,Z161,Z161⟩,(R u7 Z1146 7),Z2222,(R u121 Z2935 121)⟩,⟨Z493,(R (R (R u29 (R Z1473 u25 25) 29) u61 61) u157 157),Z2411,Z3415⟩,⟨(R u71 Z739 71),Z1761,Z2613,Z3900⟩,⟨Z897,(R u101 Z1941 101),(R u62 Z2758 62),(R Z4011 u22 22)⟩⟩,⟨⟨Z293,Z1199,Z2256,(R u62 Z3178 62)⟩,⟨Z548,(R u29 (R u27 Z1565 27) 29),(R (R Z2458 u64 64) u176 176),Z3501⟩,⟨Z771,(R Z1842 u164 164),Z2650,(R Z3941 u22 22)⟩,⟨Z921,Z2028,(R Z2804 u126 126),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,(R (R Z2086 u33 33) u42 42),Z2843⟩,⟨(R u7 Z340 7),Z1228,Z2325,Z3263⟩,⟨Z632,Z1638,(R u57 Z2497 57),Z3666⟩,⟨Z800,(R u37 Z1875 37),Z2679,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2185,Z2895⟩,⟨(R u1 Z398 1),(R (R (R u27 (R Z1367 u25 25) 27) u59 59) u155 155),Z2383,Z3327⟩,⟨(R (R Z704 u74 74) u94 94),Z1712,Z2579,Z3811⟩,⟨(R u65 Z845 65),(R u37 Z1910 37),(R (R Z2722 u61 61) u181 181),Z3993⟩⟩,⟨⟨⟨Z181,Z4164,Z181,Z181⟩,(R u71 Z1163 71),Z2230,(R u121 Z2939 121)⟩,⟨(R u27 Z503 27),(R u62 Z1516 62),Z2418,Z3427⟩,⟨(R u71 Z746 71),(R (R Z1788 u3 3) u33 33),(R (R Z2619 u59 59) u179 179),Z3914⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u62 Z2770 62),(R Z4019 u26 26)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1203 u22 22),(R u106 Z2264 106),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R (R Z569 u28 28) u140 140),(R u27 Z1571 27),Z2462,Z3524⟩,⟨Z777,Z1846,(R u60 Z2655 60),Z3948⟩,⟨(R u27 Z935 27),Z2033,Z2808,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4110,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u121 Z2102 121),Z2856⟩,⟨(R u7 Z344 7),(R (R Z1282 u91 91) u93 93),(R u62 Z2343 62),Z3310⟩,⟨Z652,Z1650,(R u121 Z2519 121),Z3690⟩,⟨Z804,(R u101 Z1889 101),Z2686,Z3975⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R Z1126 u94 94),(R (R Z2194 u59 59) u171 171),Z2906⟩,⟨(R u65 Z427 65),Z1437,Z2389,Z3353⟩,⟨(R u7 Z714 7),(R (R Z1737 u33 33) u42 42),(R Z2589 u122 122),Z3823⟩,⟨Z859,(R u101 Z1933 101),(R u101 Z2736 101),(R (R Z3999 u22 22) u26 26)⟩⟩,⟨⟨Z186,(R u71 Z1171 71),(R u60 Z2240 60),(R u121 Z2943 121)⟩,⟨Z520,(R u29 Z1556 29),Z2430,Z3469⟩,⟨Z758,Z1814,Z2642,Z3924⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),Z2786,(R Z4024 u26 26)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1212,(R u37 Z2278 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z591,(R (R Z1600 u91 91) u93 93),Z2470,Z3613⟩,⟨Z782,Z1851,Z2659,Z3953⟩,⟨(R Z964 u91 91),Z2051,Z2815,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,Z2057,Z2832⟩,⟨(R u71 Z327 71),Z1221,(R u101 Z2304 101),Z3256⟩,⟨Z597,Z1614,Z2484,Z3644⟩,⟨Z791,Z1861,(R u60 Z2664 60),Z3960⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1050,(R (R u106 (R Z2166 u74 74) 106) u122 122),Z2869⟩,⟨(R u71 Z367 71),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2359,Z3318⟩,⟨Z671,(R Z1656 u94 94),Z2560,Z3706⟩,⟨Z811,(R u101 Z1899 101),(R Z2699 u124 124),Z3984⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R u7 Z1135 7),Z2219,Z2911⟩,⟨Z451,(R (R (R u29 (R Z1469 u25 25) 29) u61 61) u157 157),Z2406,Z3386⟩,⟨(R u7 Z725 7),(R u106 Z1755 106),Z2601,Z3868⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 Z1938 101),Z2753,(R Z4007 u22 22)⟩⟩,⟨⟨Z285,Z1187,(R u106 Z2251 106),(R u121 Z3039 121)⟩,⟨(R Z545 u91 91),Z1562,Z2439,Z3495⟩,⟨Z768,(R Z1839 u164 164),Z2647,Z3938⟩,⟨Z914,Z2023,(R Z2800 u126 126),(R Z4030 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z994 u28 28) u148 148),Z2064,Z2837⟩,⟨(R u71 (R Z333 u69 69) 71),Z1225,(R u101 Z2317 101),Z3260⟩,⟨(R u29 Z609 29),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,Z3661⟩,⟨Z797,Z1869,Z2674,Z3967⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1075 u69 69) u93 93),Z2170,(R (R Z2884 u64 64) u184 184)⟩,⟨Z387,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2370,Z3323⟩,⟨(R Z700 u74 74),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨(R (R Z833 u25 25) u145 145),(R u37 Z1906 37),(R u37 Z2710 37),Z3989⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4157,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1148 7),Z2223,(R u121 Z2936 121)⟩,⟨(R u27 Z496 27),(R u29 Z1503 29),Z2412,Z3417⟩,⟨(R u71 Z740 71),Z1765,(R (R Z2615 u59 59) u179 179),(R Z3902 u22 22)⟩,⟨Z899,Z1957,(R u62 Z2764 62),(R Z4012 u22 22)⟩⟩,⟨⟨(R Z295 u69 69),Z1200,Z2258,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z551,(R u29 (R u27 Z1566 27) 29),(R (R Z2459 u64 64) u176 176),Z3505⟩,⟨Z772,(R Z1843 u164 164),Z2651,(R Z3942 u26 26)⟩,⟨(R u27 Z922 27),Z2029,(R Z2805 u126 126),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4107,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1010,(R u121 (R u106 Z2093 106) 121),Z2847⟩,⟨(R u7 Z341 7),Z1231,Z2329,Z3298⟩,⟨Z638,Z1639,(R u57 Z2499 57),Z3668⟩,⟨Z801,(R u37 Z1879 37),Z2680,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2188,Z2896⟩,⟨(R u1 Z402 1),Z1431,Z2385,Z3328⟩,⟨(R u7 Z707 7),Z1724,Z2583,Z3816⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),(R u101 Z2729 101),Z3994⟩⟩,⟨⟨Z182,(R u71 Z1165 71),(R u60 Z2231 60),(R u121 Z2940 121)⟩,⟨(R u27 Z509 27),Z1553,Z2420,Z3430⟩,⟨(R u71 Z748 71),(R (R Z1791 u3 3) u33 33),Z2626,Z3916⟩,⟨Z904,(R u37 (R u7 Z1973 7) 37),(R Z2776 u22 22),(R Z4021 u26 26)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1205 u22 22),Z2267,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z570 u28 28) u140 140),(R u27 Z1572 27),Z2463,Z3525⟩,⟨Z778,Z1848,(R u60 Z2656 60),Z3949⟩,⟨(R Z940 u3 3),Z2034,Z2810,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u121 Z2106 121),Z2858⟩,⟨(R Z360 u136 136),Z1316,(R u62 Z2345 62),(R (R Z3311 u124 124) u126 126)⟩,⟨Z656,Z1651,(R u121 Z2523 121),Z3696⟩,⟨Z805,(R u101 Z1891 101),Z2689,Z3976⟩⟩,⟨⟨⟨Z153,Z4143,Z153,Z153⟩,(R Z1127 u94 94),(R (R Z2195 u59 59) u171 171),Z2907⟩,⟨(R u65 Z430 65),(R (R Z1444 u91 91) u124 124),Z2392,Z3359⟩,⟨(R u7 Z716 7),(R u106 Z1749 106),(R Z2591 u122 122),Z3824⟩,⟨Z864,(R u101 Z1934 101),(R u101 Z2742 101),(R Z4002 u22 22)⟩⟩,⟨⟨Z187,(R u71 Z1172 71),Z2241,(R u121 Z2944 121)⟩,⟨Z523,(R u29 Z1557 29),Z2432,Z3472⟩,⟨Z759,Z1817,Z2643,Z3926⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),Z2791,(R Z4026 u26 26)⟩⟩,⟨⟨(R u71 Z319 71),Z1213,(R u37 Z2281 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z593 u74 74),(R (R Z1605 u91 91) u93 93),Z2479,Z3633⟩,⟨Z785,Z1852,Z2660,Z3954⟩,⟨(R Z969 u91 91),Z2053,Z2817,Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455474 ok2455474)
