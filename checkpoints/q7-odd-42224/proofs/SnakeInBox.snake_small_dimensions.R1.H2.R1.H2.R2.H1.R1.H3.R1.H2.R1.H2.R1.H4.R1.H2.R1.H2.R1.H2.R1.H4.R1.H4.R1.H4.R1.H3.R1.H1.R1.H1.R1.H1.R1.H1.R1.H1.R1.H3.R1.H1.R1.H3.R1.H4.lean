import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2487461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14227767303) (lf 286725) (lf 286725)) (lf 15235080355) (lf 98531217821735768159698950) (lf 811091)) (node (node (lf 918828892453732493) (lf 116560312827956) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053944579064422562) (lf 121510599237843) (lf 3260675)) (node (node (lf 6641530511650192507012) (lf 117661971955796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 8523604055) (lf 3457325)) (node (lf 10478164980977407000588) (lf 34638576148527) (lf 7047274597) (lf 3408225))) (node (node (node (lf 872488965) (lf 102264782405656) (lf 872488965) (lf 872488965)) (lf 11611185285) (lf 1794253) (lf 2056315)) (node (node (lf 10035244966473436856328) (lf 16644489270) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 4228259887) (lf 1540282755446358038) (lf 3227913)) (node (lf 118207768879251) (lf 1396149973036711974) (lf 1859683) (lf 3359035)) (node (lf 10805829783) (lf 105015911309471) (lf 16040960235) (lf 3506535))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (lf 12282355879) (lf 15906611405) (lf 17249034477)) (node (node (lf 14161207443) (lf 13893107776) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 136354006221012) (lf 3326231)) (node (lf 1261025489527668744) (lf 34638576050203) (lf 59930162274341) (lf 3227975)) (node (lf 2214830105) (lf 17248559295) (lf 15906726061) (lf 3473779))) (node (node (node (lf 9739988966106397196292) (lf 13087637548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127555161342116) (lf 14430150867) (lf 141304358756543)) (node (node (lf 46732801187861) (lf 2031683) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912544912) (lf 1810525) (lf 3440927)) (node (lf 1269787) (lf 1581229) (lf 61029808136231) (lf 3490133)) (node (lf 725166411895472272) (lf 6778626117) (lf 140203773485231) (lf 10470088732)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404707) (lf 4765294601) (lf 2056419)) (node (node (lf 9961593105864873607174) (lf 16644472884) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 24741897609229) (lf 117112149942421) (lf 3350935)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 140202699612375) (lf 3375413)) (node (lf 1302559) (lf 69823216705567) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 2483134469) (lf 10201194520) (lf 2483134469) (lf 2483134469)) (lf 15369281669) (lf 1925339) (lf 8255266875)) (node (node (lf 11879456905) (lf 13087752250) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 119311441748119) (lf 3211535)) (node (lf 100615985488019) (lf 11437260579116744491030) (lf 7181492323) (lf 3244351)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 16846282987) (lf 3244399))) (node (node (node (lf 188423) (lf 13892812828) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 909391) (lf 2105581)) (node (node (lf 15944596496403) (lf 126456722931776) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 1794139) (lf 3473689)) (node (lf 88520954929289) (lf 11585104751532957843482) (lf 13134568226422339960868) (lf 3424585)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 1067481769849749676) (lf 3219847))) (node (node (node (lf 10268844169) (lf 117659287601196) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 14430134419) (lf 1153061709118423230)) (node (node (lf 99516071190675) (lf 14227767375) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 6241820701) (lf 3457315)) (node (lf 10404224882845128286226) (lf 1417373) (lf 13208364209916567142438) (lf 3424599)) (node (lf 2617548835) (lf 55531042086981) (lf 1144045712428351662) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 2031623) (lf 1597573) (lf 1597573)) (lf 55528357404677) (lf 1477237857080344584) (lf 1859763)) (node (node (lf 1302663) (lf 12214362166) (lf 1302663) (lf 1302663)) (lf 11068532859376786243596) (lf 990910679573217476) (lf 3482023)) (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 1387137825643986964) (lf 1144036915530023070) (lf 3506485)) (node (lf 2080595991) (lf 106115691405495) (lf 136355080093924) (lf 3424613))) (node (node (node (lf 78582687194285503361908741) (lf 125354526933016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724199971) (lf 7315497029) (lf 2056427)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 999917878962176150) (lf 3326223)) (node (lf 7895918115861830975622) (lf 105015642742935) (lf 15772459235) (lf 3408193)) (node (lf 14966841503) (lf 1581121) (lf 7315742821) (lf 3441009))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (lf 15637733541) (lf 1958095) (lf 2089087)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 4362477613) (lf 8255168603) (lf 3244315)) (node (lf 119307817394325) (lf 9224227823600260169882) (lf 125909316706469) (lf 3195211)) (node (lf 87045020344130017658339344) (lf 680003) (lf 7449960495) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 139649520484396) (lf 24740957888517) (lf 24740957888517)) (lf 58827831877675) (lf 51132995624981) (lf 17249067201)) (node (node (lf 86321931657349) (lf 15301640271) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 14832853149) (lf 3260711)) (node (lf 837756402579759250) (lf 35738356244527) (lf 128108608413863) (lf 3359067)) (node (lf 3422871587) (lf 117111747289221) (lf 1657385143260479536) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 12148056227) (lf 876611) (lf 140754200363224)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 990910679573102740) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 16644882534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148056213) (lf 193520355475488) (lf 3424567)) (node (lf 6375596055) (lf 140200686117047) (lf 8255299691) (lf 3359079))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (lf 10847144907794593103878) (lf 14832771277) (lf 17114816731)) (node (node (lf 12013707411) (lf 139650460008506) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 136903762043093) (lf 3178773)) (node (lf 10330320810210796666888) (lf 100617260679318) (lf 15772442787) (lf 3522881)) (node (lf 35736342749209) (lf 175926223028256) (lf 7315693613) (lf 3539313))) (node (node (node (lf 13745036271621) (lf 100067101294636) (lf 13745036271621) (lf 13745036271621)) (lf 15637815461) (lf 6107603027) (lf 1720444884831944766)) (node (node (lf 46731190542357) (lf 15301640259) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 14967070931) (lf 3391773)) (node (lf 972865490711134356) (lf 12550774941) (lf 1044961022799544484) (lf 3375445)) (node (lf 88521223381137) (lf 1728707) (lf 69826438324327) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 1531274456545771540) (lf 3162371)) (node (node (lf 117108257235077) (lf 2031695) (lf 117108257235077) (lf 117108257235077)) (lf 12550840499) (lf 995415378645057692) (lf 3309867)) (node (lf 1286173) (lf 35738356211743) (lf 1044962122311188646) (lf 3277151)) (node (lf 12013838499) (lf 1026932878448541828) (lf 202317388120112) (lf 1105987))))) (node (node (node (node (node (lf 286727) (lf 14228185172) (lf 286727) (lf 286727)) (lf 8338730055520019054755) (lf 963883583311200390) (lf 811059)) (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 119311307530437) (lf 3285391)) (node (node (lf 7822230220957885309074) (lf 125358553464916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12282388627) (lf 6376054815) (lf 3522861)) (node (lf 10478164982626875768844) (lf 34638576148511) (lf 7047274597) (lf 3440993))) (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 15369347237) (lf 1925325) (lf 8523833451)) (node (node (lf 10805715085) (lf 139650191573046) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 1540278906820018198) (lf 3178765)) (node (lf 100615985504407) (lf 1396149973036711958) (lf 6913040483) (lf 3391803)) (node (lf 12819112095) (lf 140200551866551) (lf 15906726115) (lf 3539303))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503581351) (lf 15906480269) (lf 2105595)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 119311374647448) (lf 3375385)) (node (lf 88520954929301) (lf 11584834533905444192282) (lf 13134568226422340206660) (lf 3342663)) (node (lf 35736342732817) (lf 141300197744817) (lf 15906676941) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 11543371820) (lf 84122371432581) (lf 84122371432581)) (lf 127554490237064) (lf 14698586323) (lf 140204578824383)) (node (node (lf 46732801122309) (lf 2031811) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 6241869909) (lf 3178785)) (node (lf 32437673631771) (lf 1581213) (lf 13208364209916567371846) (lf 3539285)) (node (lf 864779649745649816) (lf 6778691653) (lf 140203773452463) (lf 11543085063)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (lf 55528894275619) (lf 7047012361) (lf 2056403)) (node (node (lf 1187975) (lf 139650057355316) (lf 1187975) (lf 1187975)) (lf 11068262641749675245580) (lf 121510599237829) (lf 3416479)) (node (node (lf 30238247673875) (lf 125358687682646) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 140202699612319) (lf 3391797)) (node (lf 2214846487) (lf 69823216672815) (lf 15638257893) (lf 3539297))) (node (node (node (lf 4630618117) (lf 13892780056) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 1053962173398220994) (lf 8255135803)) (node (node (lf 11879587985) (lf 12482895930) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 122610110881943) (lf 3244303)) (node (lf 118209782145171) (lf 105015642841255) (lf 6913024035) (lf 3277119)) (node (lf 14966579355) (lf 9371810785588751548590) (lf 16040943787) (lf 3285391))) (node (node (node (lf 319495) (lf 116558702215196) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 1712335) (lf 2105565)) (node (node (lf 29138736029715) (lf 16644571200) (lf 29138736029715) (lf 29138736029715)) (lf 3288719405) (lf 6376104027) (lf 3490073)) (node (lf 119307817394327) (lf 11585104749883086422042) (lf 130307766132963) (lf 3457353)) (node (lf 2214797329) (lf 1597507) (lf 1957999) (lf 3277179))) (node (node (node (lf 684626317392527492) (lf 125355869110316) (lf 684626317392527492) (lf 684626317392527492)) (lf 32438747504683) (lf 14698569875) (lf 1153061708313116862)) (node (node (lf 117108257235091) (lf 14228774996) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 6241755165) (lf 3178789)) (node (lf 10404368998033204142098) (lf 864793395117523100) (lf 13208364209366475784230) (lf 3473751)) (node (lf 2885984291) (lf 46734412128261) (lf 7449976881) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 2031751) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 180326886850568) (lf 1728691)) (node (node (lf 1433735) (lf 13087719478) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 990910679573217428) (lf 3490053)) (node (node (lf 47832447000599) (lf 126459138850916) (lf 47832447000599) (lf 47832447000599)) (lf 1387137825643986964) (lf 6376103969) (lf 3522869)) (node (lf 4228112411) (lf 140200686117051) (lf 1925227) (lf 3457381))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 5167947789) (lf 2056411)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 972895731106496662) (lf 3457297)) (node (lf 7896026205551422750854) (lf 855784546461073558) (lf 15369789603) (lf 3440961)) (node (lf 1318945) (lf 35738356162593) (lf 7315742765) (lf 3457393))) (node (node (node (lf 1368199) (lf 16644276252) (lf 1368199) (lf 1368199)) (lf 11879637129) (lf 14027440332) (lf 69826438225983)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 3288702993) (lf 6376087579) (lf 3277083)) (node (lf 119307817394313) (lf 1581243) (lf 128108474179749) (lf 3244363)) (node (lf 88521357631641) (lf 811075) (lf 8523735143) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 100067638165556) (lf 42334217805837) (lf 42334217805837)) (lf 58827831861283) (lf 46734814781461) (lf 141304358969537)) (node (node (lf 99516339658901) (lf 15302516836) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 14832804045) (lf 3309863)) (node (lf 981871590655615122) (lf 35738356244511) (lf 131407143526599) (lf 3277149)) (node (lf 6644129827) (lf 125908377182341) (lf 1657385143260479536) (lf 12885426183)))) (node (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (lf 15369281699) (lf 876635) (lf 17181909224)) (node (node (lf 3288473613) (lf 117659958689846) (lf 3288473613) (lf 3288473613)) (lf 8707655931444491223180) (lf 1761367) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 139653412798566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 99517749035156) (lf 193520355475488) (lf 3473719)) (node (lf 6375858207) (lf 140200686117039) (lf 7449960491) (lf 3408231))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 11745419427) (lf 14832738501) (lf 17114816699)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 119311441764505) (lf 3211543)) (node (lf 1261025489527685140) (lf 104465886920854) (lf 8634112179769926238370) (lf 3547567)) (node (lf 2214846489) (lf 1441187619047604256) (lf 7315497005) (lf 3359091))) (node (node (node (lf 1140924421) (lf 102266124582956) (lf 1140924421) (lf 1140924421)) (lf 15637717129) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 29138736029701) (lf 15302418532) (lf 29138736029701) (lf 29138736029701)) (lf 12953460909) (lf 16846151899) (lf 3440925)) (node (lf 972861642219094152) (lf 1532077) (lf 1062975421309026468) (lf 3391829)) (node (lf 106113677893785) (lf 1859779) (lf 69826438291503) (lf 3539327))) (node (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 837765199746654370) (lf 1531270608053633044) (lf 3195139)) (node (node (lf 117110136316053) (lf 2031823) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 1826911) (lf 3375405)) (node (lf 18143888236565) (lf 69823350956087) (lf 1071984270166769830) (lf 3318163)) (node (lf 15235063971) (lf 1026937276495052932) (lf 1007715) (lf 1597575))))) (node (node (node (node (node (lf 286739) (lf 14362001415) (lf 286739) (lf 286739)) (lf 1351717) (lf 1035941177349128326) (lf 679987)) (node (node (lf 253969) (lf 125356405981236) (lf 253969) (lf 253969)) (lf 26941055131685) (lf 119311307530389) (lf 3293443)) (node (node (lf 7822230220957683957892) (lf 126458065109076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824099) (lf 8523603999) (lf 3457327)) (node (lf 14832378013) (lf 69823216705591) (lf 860263) (lf 3473761))) (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 12148056197) (lf 1794243) (lf 8523833435)) (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 3154468903) (lf 1540282755446259734) (lf 3195149)) (node (lf 118208171548823) (lf 1396146124410372118) (lf 7181475939) (lf 3440955)) (node (lf 14966595743) (lf 140200551833775) (lf 15906726059) (lf 3391851))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 15503646887) (lf 647239) (lf 2056429)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715651750) (lf 136354006220952) (lf 3408153)) (node (lf 84122774184073) (lf 11585104751532957909034) (lf 13134568226422340206628) (lf 3375433)) (node (lf 2214830097) (lf 17248559281) (lf 15906676909) (lf 3449251))) (node (node (node (lf 9731907717) (lf 13892943916) (lf 9731907717) (lf 9731907717)) (lf 127555161342088) (lf 14295916691) (lf 1153061709118554334)) (node (node (lf 83418980732527781374738436) (lf 17046683715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691421747) (lf 6241869853) (lf 3359011)) (node (lf 32437539397651) (lf 1482925) (lf 13208364209916567371814) (lf 3359063)) (node (lf 864779649745649808) (lf 5704818693) (lf 1076488969238724782) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 15435874311) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 180326886850628) (lf 2056371)) (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 11068532859376786292772) (lf 121510599237781) (lf 3449251)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 169328347856932) (lf 140202699579551) (lf 3424565)) (node (lf 4228128799) (lf 69823216672799) (lf 16712016103) (lf 3375461))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 1679437) (lf 13946306040904549089338)) (node (node (lf 7674638256168252833928) (lf 13893058618) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 119311441649815) (lf 3260687)) (node (lf 118209782210711) (lf 105015642841239) (lf 7181459491) (lf 3350935)) (node (lf 12819095703) (lf 9371810785588751548574) (lf 9224444023324234498218) (lf 3375473))) (node (node (node (lf 581639) (lf 117658213859356) (lf 581639) (lf 581639)) (lf 11879637157) (lf 1695943) (lf 1941725)) (node (node (lf 46730922074131) (lf 139650862661696) (lf 46730922074131) (lf 46730922074131)) (lf 4362477615) (lf 6241869907) (lf 3522841)) (node (lf 119307280507017) (lf 12819325099) (lf 128108474425509) (lf 3490121)) (node (lf 4362346521) (lf 565315) (lf 7449960551) (lf 3416479))) (node (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 8043744303020015894674) (lf 1148555359906676926)) (node (node (lf 117108525670547) (lf 14362001487) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 12839352759550854397980) (lf 3211559)) (node (lf 10404369013426501148690) (lf 1564735) (lf 128108608643239) (lf 3490135)) (node (lf 6644080675) (lf 97926681115943859833552900) (lf 7449944113) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 17046683655) (lf 1335431) (lf 1335431)) (lf 10773348923200854310916) (lf 180326886834184) (lf 137454121795762)) (node (node (lf 1433759) (lf 12214460470) (lf 1433759) (lf 1433759)) (lf 11611185293) (lf 972894631594852500) (lf 3514795)) (node (node (lf 47832446984211) (lf 16644866148) (lf 47832446984211) (lf 47832446984211)) (lf 169328347742228) (lf 23623090268) (lf 3359031)) (node (lf 6375596059) (lf 106115691372719) (lf 7315742763) (lf 3506533))) (node (node (node (lf 11074084997) (lf 16644243480) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 7315628109) (lf 2056379)) (node (node (lf 82814444134824463330082835) (lf 126456320278586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 999917878962077846) (lf 3490065)) (node (lf 1253401) (lf 104465887019174) (lf 15772475619) (lf 3473729)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 59930565189677) (lf 3482023))) (node (node (node (lf 1630343) (lf 139648446742556) (lf 1630343) (lf 1630343)) (lf 15637815463) (lf 1728595) (lf 1720444884832075870)) (node (node (lf 15944596496389) (lf 14362001475) (lf 15944596496389) (lf 15944596496389)) (lf 4362477585) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 720660063086346376) (lf 12550840493) (lf 1062977070778040516) (lf 3260747)) (node (lf 106113677910173) (lf 1614019) (lf 7449927727) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 51132995510293) (lf 17249018049)) (node (node (lf 117108525703317) (lf 15435874383) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 14832803997) (lf 3326247)) (node (lf 981886983952629915) (lf 69823350956091) (lf 1071984270166999238) (lf 3211615)) (node (lf 87650737709102135901454371) (lf 1026937276964839618) (lf 202317522370608) (lf 12886007872)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 12175328519692063703106) (lf 17181909208)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 52232641470487) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 17047683198) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 23623090208) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 140200686117023) (lf 7181459499) (lf 3424615))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (lf 12282290339) (lf 15906480325) (lf 16846250171)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 136903762043033) (lf 3227927)) (node (lf 1261021641035644936) (lf 855784546461073558) (lf 1876069) (lf 3227973)) (node (lf 4362346527) (lf 1441187619047604256) (lf 59930162339885) (lf 3391859))) (node (node (node (lf 1677795333) (lf 105564659515436) (lf 1677795333) (lf 1677795333)) (lf 15637815433) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 46732801155093) (lf 15435874371) (lf 46732801155093) (lf 46732801155093)) (lf 11879686289) (lf 14967070875) (lf 3490077)) (node (lf 972865490711134344) (lf 1532061) (lf 1062977070777794724) (lf 3424597)) (node (lf 106113677893777) (lf 1613893) (lf 110621361574202983892762670) (lf 10200743943))) (node (node (node (lf 112711552868493) (lf 12080242740) (lf 112711552868493) (lf 112711552868493)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 3227907)) (node (node (lf 117108525670533) (lf 17046683727) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 6376087639) (lf 3391789)) (node (lf 51129505521685) (lf 69823350956079) (lf 1071983720075411622) (lf 3342687)) (node (lf 11476983971) (lf 1630279) (lf 1007699) (lf 1105999))))) (node (node (node (node (node (lf 548899) (lf 14362402902) (lf 548899) (lf 548899)) (lf 29140078338083) (lf 8486466157489704943750) (lf 1666398938913718322)) (node (node (lf 385055) (lf 126455917625396) (lf 385055) (lf 385055)) (lf 59926672416811) (lf 121510330785941) (lf 3326211)) (node (node (lf 7822230220957885309060) (lf 16644735060) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550824083) (lf 105785658223678075989245982) (lf 3522863)) (node (lf 8117288054694580748428) (lf 69823216705583) (lf 860261) (lf 3490145))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 15369412773) (lf 1925315) (lf 8523833403)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 122610110882003) (lf 3162383)) (node (lf 118209782161559) (lf 1396149973036613654) (lf 6778806307) (lf 3522875)) (node (lf 10671579287) (lf 140200551833759) (lf 16040943843) (lf 3441003))) (node (node (node (lf 73735) (lf 10469629980) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 778319) (lf 17248919773)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 136354006204568) (lf 3424537)) (node (lf 119307280507029) (lf 11585104751532957909018) (lf 13134550210374361710628) (lf 3408201)) (node (lf 4362346525) (lf 17248559265) (lf 15906480301) (lf 3187075))) (node (node (node (lf 10268778629) (lf 116559775957036) (lf 10268778629) (lf 10268778629)) (lf 127555161325704) (lf 14698602707) (lf 1153061709118554302)) (node (node (lf 86321931657363) (lf 17047249022) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 6241820749) (lf 3391779)) (node (lf 50031738724379) (lf 1482909) (lf 13208337187768711561254) (lf 3408215)) (node (lf 864779649611399312) (lf 6778560517) (lf 1144045712696787118) (lf 12080021511)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 180324605132808) (lf 1859795)) (node (node (lf 1433745) (lf 105565330604086) (lf 1433745) (lf 1433745)) (lf 11068532859376786292748) (lf 119311307415701) (lf 3457285)) (node (node (lf 30238650343447) (lf 16644751446) (lf 30238650343447) (lf 30238650343447)) (lf 169328347856916) (lf 1004422578034032798) (lf 3473717)) (node (lf 6375612447) (lf 96114251522628260181950494) (lf 16712016101) (lf 3391845))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 6241755205) (lf 2089211)) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 91277957943850287122169894) (lf 999917878962176198) (lf 3293455)) (node (lf 6715326495144419672198) (lf 100617327796375) (lf 15504023779) (lf 3375425)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 1941613) (lf 3408241))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (lf 11208532105) (lf 1827023) (lf 140754267504860)) (node (node (lf 29139004465171) (lf 1597519) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605713) (lf 6241869851) (lf 3195163)) (node (lf 88520954912905) (lf 16845889723) (lf 130307497681061) (lf 3539273)) (node (lf 4362346513) (lf 581699) (lf 8523735147) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 16644407340) (lf 24740957921293) (lf 24740957921293)) (lf 58826892337187) (lf 1744981) (lf 17249067257)) (node (node (lf 117110136283283) (lf 14362992726) (lf 117110136283283) (lf 117110136283283)) (lf 3691405347) (lf 14832853205) (lf 3227943)) (node (lf 87421711769747) (lf 35738356244535) (lf 131407277777063) (lf 3539287)) (node (lf 2886000675) (lf 125908377247941) (lf 202317522370664) (lf 12482723847)))) (node (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (lf 11611185315) (lf 876621) (lf 141303956185305)) (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 990909030104334484) (lf 3522821)) (node (node (lf 47832447049751) (lf 139653278580836) (lf 47832447049751) (lf 47832447049751)) (lf 99517816152213) (lf 193520355475488) (lf 3408183)) (node (lf 4228112407) (lf 106115691372703) (lf 7449960547) (lf 3539301))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 10846928735012479320070) (lf 14027432133) (lf 17114816747)) (node (node (lf 10134659219) (lf 16644522042) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 999917328870719638) (lf 3522835)) (node (lf 18143619768329) (lf 104465887019158) (lf 15504007331) (lf 3506497)) (node (lf 2214846493) (lf 175926223028272) (lf 7315693645) (lf 3506545))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (lf 15637733513) (lf 5839167571) (lf 1720444884832075838)) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (lf 11879702701) (lf 14967087323) (lf 3375389)) (node (lf 7969714099905612644488) (lf 1532085) (lf 1062977070778040484) (lf 3342667)) (node (lf 106113677910169) (lf 1630403) (lf 8523735087) (lf 3473791))) (node (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318601250) (lf 1531274456545771588) (lf 141304291852480)) (node (node (lf 99516071190661) (lf 15436734566) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 14832738461) (lf 3195179)) (node (lf 981886983952621714) (lf 35738356211759) (lf 1071984270166999206) (lf 3244383)) (node (lf 11208532131) (lf 954875284410613892) (lf 202317522337840) (lf 1597447)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 12148121765) (lf 1679555) (lf 16712007896)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 1540282755446358086) (lf 3211529)) (node (lf 100615582834835) (lf 34638307581975) (lf 23623073824) (lf 3522871)) (node (lf 10805829787) (lf 105015911309487) (lf 109412288176133265261609002) (lf 3457383))) (node (node (node (lf 13221666949) (lf 102265050841116) (lf 13221666949) (lf 13221666949)) (lf 15503515811) (lf 13758931085) (lf 16846119099)) (node (node (lf 12013723795) (lf 12885549120) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 136903762026649) (lf 3277079)) (node (lf 1261025489527685128) (lf 1531963) (lf 59930162520101) (lf 3211591)) (node (lf 35736342732825) (lf 175926222913568) (lf 15906726117) (lf 3424627))) (node (node (node (lf 1677860873) (lf 11543273516) (lf 1677860873) (lf 1677860873)) (lf 96768164659336) (lf 5839151123) (lf 141304358887615)) (node (node (lf 29139004465157) (lf 15436636262) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 9224371956933029675162) (lf 3522845)) (node (lf 972865490711117960) (lf 1581237) (lf 1892455) (lf 3473749)) (node (lf 106113677861009) (lf 5704884293) (lf 140203773485287) (lf 10201653272))) (node (node (node (lf 918828891648401540) (lf 13893009460) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053944579064430763) (lf 1531274456545656852) (lf 3252619)) (node (node (lf 117110136283269) (lf 17047347326) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 8523604059) (lf 3440941)) (node (lf 10478164982626875818004) (lf 69823350956063) (lf 1908841) (lf 3375457)) (node (lf 12013854883) (lf 6912925767) (lf 1007667) (lf 1695879))))))
set_option maxRecDepth 524288 in
private def p2487461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c39783b8957718bc34a8abb12112afe1ff8abd8a46158a55cc62f0d2a242455c88371577257448e4ab98c5e07040e6885506c62332550c2e70e160c3c18680d7041e2a8255bc60d06da0dbc19a88a285630ac413f46958c861a5255ac43f0ab51a56317891d0c5e1a544d989169567266428f4a93839a10541de894b92961d2234ac62f123a1a545494ab1837e2abe274851e8d2b18bc34a891c955b081418d47538ea61072555c1bf07711a5632186948f27264c54b46958c3a0f8c34a862f15561e4c348875f155a0d9c42a80d9106e12f448884e908ae11da556c47f09d20d9c42a4aab8afe0f8c34a862f06ca21c42c6891b0b722aa62918542954f049c2594aa587c6161c2a44aa3866e228a550c87106d2215254fc0dd153b073409d46958c861a523b0c0e115311a5631786351172222c48e8a91122e0b9c34a80e110aa0da4438820f061a1c3c348879307c6186c43885b914d11a5631786351172222c48e8a91122e2a7442a836910e2083c173830f0e221a543b0870f0d221e4c30d857f07c627164e28546953b18bc31a88b911160b9c18787110d2a1d845488a99122d2a6e1f189cc953313a454bc3e308fd2a5616883be9527190c30d4a918c8618bc547c9b312392a360e683b895170db419a4a89897a1872543c13b150b042419b4a83838e0efa540c12b067129fe06e847a94fb279c49f4a7b824e0cda53cc14904bd29de2ad891694eb170c2ab4755847a0cd2341c41d0d061d520fec2b903fa0a02539c7890d9529c64a586c694ab14bc2c58a5494db29641148a6c94df0bdc19c4a6d84c6155c2ac843d006e0fda535c127067129a62bf85430a92148c107858d10d9299e2c5826094cb01240258324936f17fc4db495385ca254a52dc4ef14b5298e06e831494c31f443b24a5f83be0b7c1e4472b81120e3c35687ab0e5529762c7822904c51ae60d280ab012d039600480e50cf21f1c35c4a5b88c6125a52cc22907e6156252bc123012d295610d85568f9f1f3c3e8870894a716a430a4a5181f21252527c537047e15e2526c5d30a02196a525c7c90cf5079e16a85f883c7078c04681e69493027c04e83bc948f07a411b41ab835613742884a4588ae1282521c0dd061e181423d4a418a46159251fc627068928f62ff86589477250c1864a3985820adc132475d8f8a1d7251bc385064528d615f82649467174c2f747518ea2107236ec6950db928c61738312945f085c12f4a2d86060cda515c0f5145313d42308492944f140432c4a2587460cda511c241073e0cca2cac28b0522165413b4a218c1e124a50fc26503ee099a50ec6750c3526a64d4879894370e4419b4a198482025a509c4bf1425285e4b4847a942b19bc30c4a1381ea056a508c9690625283e10d8262941b14bc2aa4a0b8b8a155a36cc7cd0db128264e08314940f14bc2ac4a058b5e13843274a03874e0cda500c43d0876193a4ffc24504c527f6317864e93f70c544c8c9910e1527e6074831a93ef18ec1a849918d1626424fac9570acd27ce11e8301067127c6172831093df12fc4f6c6750c39276e4ed879293d70e6433349e98622279e4a1854693cb1e4c3da875e93c709041ca833a93c30ad44efc1a3012d277616c824104c9276e18986910e1d1b7e34c86de8e031ed438049d985b2025a4ebc54913ab1ebc3c7c7cd0f1d274e133826503ee08b24e8c78f0d161ebc2fc49cf88c6124a346c68d0f05273622b847a9397148c46449c98d761b3e3e486ce938f1cc437ec7cd0df92716300847a9327147c3adc9930eb5270e3c7868b0e620ed24e0c92d0e611bde3e486f6937f0b6c12f48d391a600724dec80311d6025a4ddc46501891e463e28790915322a43f8801c937321dc33a88888de31eac37849b793160eda4dac971077526ce2c7861a936319544d7c9850efd26b62a58614935712e430e49a98fa21eb24d3c3850cb1269638a87d10d85268e044841d0d521f243a849a1866a0ce40d68130933f183c2418558933b0ee44a8832292a70dec4a983b6933714644ccc737132f1e243c345538c2e154c24a4995897e187a4c9c7cd0f01264639883be931f1184259498d930a1eb24c5c65712e325c43e7479d8f8a1e7238fc6990e3d262627481c70a31261e1f9855a930b1f443e7498385ee0cda4c0c6350c2925fe297858b0aed25f60d380bd025d25ee3ea87198f8a1c624bcc2f7048a0cd42bc857b0a6a0b0c2f34977894225d63ea89738f8a1da24b8c7d10e5d25be34c871292db1184257496b8e161f34362496992c21c424b3c0eb08ca124a3a1c7bb0c0d1ac63a1868981121a243584965845e097a4b1c20f0619258634a876092bf0b9c187495d897e18724adc22706352566235861492af1e344aac7d10f31254e19089518e5e253e3e88714929b07ec29d494b8f8a1cca4a4c18302fe01c40b28163128f0024044867b0f921aa233fc0090cfb19fc33e49458a8a250e38789418f6a1e4a49fc2e7061924f6172830c92770b9418749398ec624de1da87398d321ce249ac4ef09e610aa499c7cd0eb524c6004841d0cfa1f0c3a9492f8e660b94186870d8d1a1c32343c0090d121a1a496c7cd0e1524ae1808336925322cc45783e308ed109e213801c924f08d42ea8564924b045c281837909421814191492389d6147a490c4e509fa146248fc2d1076d) (q (ReplayFast.packedGroup 6 0xf661ec801c883f107c00e43d587aa00721edc3db00391bd639686f48dab1cb436a46c18e5a1b02044c77b011100263bd80088d031eac34046ef8f861bba35ec7c30d791d063e187408e771f243a8467b8f9219ea352c7c90d491a5e3e38696855f1cec15740b58e7602d2018c73b00611c0e39d87028dc31f1437047498f8a1d2235bc7cd0d6d1ad63e686b48d571f3435547238f9a1c8a353c7890d4d1a163c486848e0f1e243b647058f121d32359c7b50d651abe3da86ae81431ed4050468f8f6a1a3a374c7b50f651b9e3da879e8dcb1ed43a544d58fa213520fac7d103e918b63e5862c8c0f1f0430346e18f7e181a35bc7bd0c0d167e3d3859e8d6b1e942cf44d58ee21352157c707055d1ace38282ae83eb1b940fa46af8dd207d2355c6e703e90676370819c816b1adc05a40a18d660282353c6b50141022635780888d2f1a9c04446938d560222018c69700611a3e34780308d0b1a4c01840098d0a0022340c68100112c962d085e6958f0f7c5634abb80922aea536c01114d92b3e17f8336948f118c5674a37808e291a511c2ff14451ae61768a36846f012c11b41198092046211cc04b0471177622485dc8a0f111c28343ed879a0fb2030c04700c110060268400823b012408e411b8092046a229c44f0d710fde1ea83f680d7013c035444b8896114a098c051026104ce0288132825f014409745e588a21792125c05304951446227851088db0f6423643f587aa0fd21fcc3d507f10fee1ea83fa8bcf11442f345e988a217a24a6c3db129914ee1ed853a8a1f113c287440787ae101a201c3d7080510161eb84048f330af43cc41ab889e06aa4bec05112f92c8e2e98a409643088c4594b1f848a098258ec6bf0d5b1ab40444a4b8012292c35d4a078b16281a58dc52f0aad19ee33d80089633019412f42c58b960b12393c73b0e4d1c863e8872093c302ac4f04b178a66080a375c6030a8919e60958336842b002410a86790f8e1baa58ac5450c060c423a1c7d10e8519f60b5834a875b05ac004867d0da10eae1d6809507552c4e033815c962313ec2574b0f825a0cda586c60d0cd12ade55b830e96172bc433482410c1a0cd2584c22104bd2a8e09384b4840322b455141ff840207fc30a46e380d20552239c47308ed074604481d10d4e1f1c3714b0784461572582c5d311692c0e2e585f68d5b1eac3564b01917214044584aff8442099a389c73b0e2624ea239c60108e6151a57ec12109612bee228844d0af5286619b83350246286257cc24106692bde01e810495eb0e5c1ca809695e7014c02a857a93b30b7c4ec4af18cd619a4228860d0b520cd412285e495df0e941d3809695db01a40564aeb8bfa11da572c457094500de01b825e95c70b1c2fc4adf8a5e15d2551c7f1012d29de08484fb09611e662d5827c8ed3117427e849e8e7b1f0c39e47658212128a350c7c30d411c5629b86148d9716141ff868d881a127c1acca610e89067e28c868d0ed104e606b813882a712cc25a84670a21053e0a788cd02a60d7c4454153834623340ea885503ae06840d9883700ae2b7a0a7c3b1029e078c0a983671115054e0a78837034606840d9805715462b74484891d034206940a9891108c2061625c84b082a7015c0d1814f106e0ec40f180a7102e01ac019803703422a8c01a800f02a6228c19b861309ea125a0a9c19f034602540d98113027e1b0c36587d10f121c54388832306de22e40c2849706b2183c309860b10e20d444b1827d0b4a29da0a7c1d310aa053c0a9891d034606840d281b300ae2b8c30f857f0b1e16345728917123613a429189090932124c1ee861308aa118420a833712221d143a688a307fe1f443c487650f321cdc2518567063e0ee2574c0e108ae2b9e187896908f12b8e02b81b3034a24740a984e115c62b9640b88e711fe15fc2c7858d122e246c202851f0f061f143a48413082a0ffc1f1891112da2422571c1530c3e2472570c51f0f0f1e1c3c4873707711d5e24b849908c2131220ec75708392b7e55180d715b52a8e17182e515452b7606e8adb95aa050209cc13915ab2b543654ad985ca2b5e06e830e95ab1e24388830e95a70b941924ad189ea124a567c4ef09bd277e19c8337057e277a199c333049e0c6a566c2f706352b2e18d861309292b1e2c283e5158e159c2b182330b9a24c2563c5290a5624c21dac36f05da0ed44a88934958b17f423c4abb821e042c4a34aa987c62aa255cc311156f181423c4aa1821213ec25b493582260c8a3ddc205041e245c385c58f0ab11b361ff85668d8f08f44d0469b8382147a34cc7c50d8d190e321849c8d23163430c468b8d321b3224ecab90c5e1a544848635117224745638ac50b1e163448b891b0a46127444589ab12220d7c1b283ff119a21c42dc82d10bf21eb43d9869b0d221e6439a8567077608bc55b449d8c5e2474562858f122e163448d8abb106e2b1c47f863111ce1a5448489350c6a22e4305849d07ba1c2c24984b912220ffc20687470d162a82385c48f0c39127631788e711fe1a54484891d158a163c48b858d1236148c318863511720b9c55d8837157224d4310860b0922125c25c80c712220c3c384870b0d361a2c3dd86c50f02181c09d849d0a391aa63548088959325ac0a04ac78afe2b16317861b12392b0e176836f133b044c4ce4ac18e2a) (ReplayFast.packedGroup 6 0x1e4e3c988b113da12fc4578457143a15fc33a858f0b1a22cc45a852307c60ffc20686cb0e8a13ec58089550c5e2f62619c5630f421e7438387d5093e30c62fe8bd68f2719d43c98a8910411e4e33a89ab0f2622ba083c0d9020d1e4e50e858f11660f8c2c688b50a4615fc618835f10ea0d8c1b0883f10b613a41078b53152d041e0e084e90f25040e081800d020d30c606e835f10e930be4578c2d897e2082615c45708f2127c614c9330ecd309e16185e4984b24b456b4c2393ca11da610c58f1165307e2c688b4965b148c5964b3f89d2071c59f4c1d89422d1409d4c1b85f61b1a035c26104c602a40354c19838204ea60bc7070f4130563378666967f147c59f85f8982719bc30e4c118dca1e12606cc01077d2f665ec8664900722b42df85c310052b2e18d8acb05fa0bec6064c0f8a5e15e2606c3f307a9302e1bc8c09837a0ee2603c969061d2b760e68adc980b0eec601c5f918031ba439a4bff877227045c44bfd929e0c825fdc4b912d92fe615f82c10ccd1f8606d89fb077e00943f04bf781b6285c0a086c5125a24cc188802f14fd285e0128027142d2fd6172837b06452fce1f183ff139a1d7c372840c97e325c45b94bef8e6a1ba42fb4a43925a24cc5214bed85ee0cd250dc2ff1435285e50b831097d71b9c38d4be989262f9e01f83f8817f02fc0994a578bfe195a124caf5066a0cdc1248a5697cb117422f893097c70c0418183d497c30444086894685df0bbc178867a97bf181424f4bdd8caa2f6e4c685ee97b3172c2b14bd78a0219525acca61130a127c5ac865497ab11fc5b383df13452f4e4c685f6936326c428a4bd18dca1d7a5e7c2fd05f61eaa5e6c38505da2ce44bd8934979719cc30d4bc987060e04349446b88d60bf430a4bc782ce13525e2c45b08f52f0e0c581990a312f0617a845b0d6d2efe292854297570bb40878baa977b18042b34bbb8ea6149c33f467d8c0a116c33e4b7d8e762e945be89a297730e1432b4bb7902a23944d14bb587320cda5d9c2fd0f4d2e365b08b8d13452ec602f8140975f29842514bad8a66156a20ec5fd0c5218ac5c8841c97570e0c19143e996d20fa42db873a975316dc2d88541083a1a1c22d80cd08f52e9e318863311a52e961c6838b0d512e8e0e2851e9743071c1dc4b9f89c614625cec35f17370d9c4204b9986ca0d9c41c4b9787b20f6c30a4b95888e14725c9c4e70a292e4623c842f08f52e3e33d86ec971b0f441e6847a837306e41b983b8971706e40cc813a971303744af44d588b2138c27f84d4970f115c22d8b85949604725b2c62703322d920c7c18d031e19625c1c449088e19525c0c6270a0a2d925bfc627070e2df62eb865687d32da42a483e90e751bc62e585768dc31b843ea46d38c4e0dbc17683b90e5e253c39089850d720c8451f834716e6196432b810b021e0aac0f784d302d608e437886d296f703745ad4b798b5e193a5bbc5b70ea52dd61ba865896e70dd459a4b71838213a45934b6f967e17da5b6c6e90e1d2dae2e9865496d316c4292854496cf1164271847896cb0e2432c4b6382c213ec26f48d39182234a5adc95f06ea2d6a3ffc0110ffd2d86024804702792d7e4c8895e96bb257c0e68b5b93820ee25a0cb4109652d661fe85cb0ae92d5e1be837f0d252d563c7874696a71d7c4a0854696a31e5c2a34b4f8c4e0dd45134b4d8b4217925a5c335067206b45a4c0b702612d1e44b801b002200643d34b4594c21b0a5a1c9d50be12d060968511095d2c9e59385f6967f265c3db4b3d81b213a423c4b3b8182185259cc627144d2cde29785890aad2cd631389c89667289c44d4b318aea15e416085e6965f19544ba849e965b0f8c2a34b2b89c6139c20e4b298c4e0dd41db897113912c9e3db8a47932e147a4fbc52f0dca1ba42fc85f70b5e172c2aa857507ba0ff420649c98ba6195a4a5c7490f61239e291856691c71d243ea48038022200a3fdc0110ff514ae27f8505134507d6136852b03e9237e22d847891b719d433788cc91af26342fc48d38036006400887a4919f25ec32b48bd8b722a92449c94b082921ee37286c88013002437c827490c309c4498484582d6272408d4827882a11d623a851e9007006c00c88a88fff006c00c87708ffb0db427d86688ff7006c00c87aa8ff309ac4a346b1888a1ac420047f785a217e23f2c5590aae10f41fb47e194e20502353c06f0d4d1df60d380bd02651cb6344877c87970f2c39689468fa314c430a47cd85fe0e8c4fb47cb860e0c1421247c985d20bac33f4441888210f424b47c780ca02b23e2c15f02aa12ec09947c38c26125a3e0c2e506451efe17283208f7b184c18287b587aa125a00ec7df00391eae40987aa8f4f1fb43d347a58fea1e923cfc7e90f3d1ece40188d28f13201c3c4477b901e1dea3b8c7e10ee11db6405876c8ea3205c3a8474d8fca1d323a5c633148d10ae3ff842a8e5b1ff43a54045808a1cb21ebc05507ad0f2e3fc83ca880f11342034403889a100a202c44d0809100622283cf080110ae3fd842a8037006c2154011802210aa00cc01908550076413801c8f57238c00e47a7912600723d2c8bd00391e7e43d801c8f13235c00e477b91be00723b8c84500391db646d801c8ea3239c00e474d90c200723a5c8cf00391cb63fb801c884b109400e43d787ae00721e5c3cb0039))) (q (q (ReplayFast.packedGroup 6 0x7c6459852f0fe21fbc45581f10d52073c16a851d0efe1e2c4a789850e72181c1de857906da0dec201888d095a0cea0f8c37d0bae0b3432d87db02d31ce41db4023948624a430b8793114a19bc45c87ef114e22ac0f88431037a07340e381cf104212f425f88b1115e115c32988270d261aa435086cf004605a439d482786fa175c1668bd30cb5194e27383df172613563ad847682d3189427185150efe298426a8a45016605a2011c4570c46173c5eb87d30fb21f5c49987050dd2194c20a847b004601823c2c623184d10c628e877f0f06253c4c287490862172c2e988b50c0e1fc42bb857b0a5e0ff44598403081a12e41f188ae8d93115c24f4607845e0914446837b147a0c82218c51d0f161ce460f87850dd21e0c3a4877f130a25545b7865b0bee0dec1bf82c705a2223442d86c900ae17bc3f788a7115610541ee84310ca6181c45788b3097216c445889a30c4a2f5a364c26504ce08bc1228223116a2904459465387ba0f8c30388b283e3290c49486170cde13ec58084bd0972208445781f107ba0f8c4598653116a14bc2aa85591006191c320846709be185406181f9045222a2329c3e311660f7c1ee88ab114e1fbc521866f11721e4c45281cd0ca627dc30387ad0f72209c4aa87390812307c2b185290a55181e2fb85ef05a216bc583885a83e322ac45387ef148619bc45c8929160212e44578793114a12f441081cd0c2e194c4fb84ff0a0a2a4c0f886e512821ba420a85f700ae0b1c16882cd04ce216c354820504460fa445941f1839a1fbc45388ab0e6a1e143eb8c1f0a3e1a4c35484e70dde1cec63486230a520db41bd888d18da105402b81f10aca25543d685f70bde0b1c16885b11642099a0f8c6c9045e08dc19d81f10212181c238813a98db14a43a2874912aa1ec42b285f70bde08bc16382d10b620984590cb2110b5318e206856318c325543a24a939156229c3f789f70a0a140445a8a930e6a1e1428f84e7183e1ac4295840d0e921ec42fb85ef05a216bc2d8885b116630861118b36983f0df416683bc95271b94374840d0bee0b3435849f78a0a14042e985d70b9e1ac429584e707be147c608840c8ca7073416a805f104e17dc2e98653116a0ef4549873507c627dc45948278f721ec43db868b0e92265c413814096ef16c45bb49298c3e24a460f4a498a8217e2494ca430cde22e43c988a512520df41b68a49111a187c2bf88ad0fe21fbc45388ab0abe174c2028c2109f62c045fd84b5095e22bc0968613066a08bc2c782411166025c631852307c6026429585650b621e6c3c78bbe9843174c1be837f0afe1fbc45388ab18c21954311862516de268c6318c2096df073c16a8b6f0a3931863ec87d7132e1ba428e83b30bed24a6521866f0f26229430f857f11721fc43f788a7115616342c788b5080a22cc2e9852318c224a416a82cd18c631a43ec87d7132e1b9c37485650bde08bc2d88c650a560f741f18515115e1384635c461092131a62e989c90cb6188c2954c638a4616dc1f08a3313aa150a494c5d30bee1eb43dc87af130a1ce449989c90cb60ef42fe84fb0a262fec4944c278c4a268a524c61f0b1a290c33788b9116a174c3c988a506f6187c2bf87f1080a31846318a49184e2fec41084fb039a196c633c9af0a39318e2e987a30f3a1c7c3ea89c90cb617fc27d8323021212d2524c8af18c6174c1bd857f0fde229c45589270aca08bc2c788b307c631944e4865b0bfe17f431184fb096a042419187170e36253c49986e50e5e24a420a84e7149214aa632c7d30fb21f5c3c787050dd2151c20a85f7040a015c163825e98c7148c6104c619172174c4588b01149a0ffc3ec87d70e0e1b9c62fc49f18bb18042b14c27948619bc45c8461131e2fec084812509f6144432d84ef0fb6124c38f80fb184d316e29a861498b313bc2494c578c4a195262ac113126a18142504c5392aa158a5ecc4a10bfa289a582c3fd09492afe02083f69487303430d861d116a15fc2c788b3148620844ae84bd115e22c41f183ff08ae1034365874717b22c12521c793114a2afc168885b14860d9443a4a438f2622940e6861d181a22d455f82d110b60b3416a87ef1156290c45784b911620da462983ff107e035c62a85030a022c1439584e115c1315628e877f0f1629844b7849f0c0a0c3a582cc0d09f614045824a438f2622940e6861b0b1e22cc55f82d110b60f8c52187810a3e13a41b4883e98a70b943c988a5039a044c1b4883f18a3035c627cad50275309e3e08874960b22e424e86650cd2193c2d08c26957f2c144108c0d116a161455f8c4f0b5e17e43d7895d0c361e3c457858f155222ca55fc5f70f5a255460688b50c3618742c784bd11662afc4584c4f981a22d42e585d31172127433286670c9e18740d884d7097a143a606c58d0c352c163c988a5039a30341df8737132e147c2708c4f0b5e193c24e861b0afe163458285f6989f1e4c45281cd181a17e4626c57f0c3530363c98c0d1149312e61c85f6989325443e04c478cca199c27d836d0a3a26641de4c4589f61992621c1c701c20efc620c9c1061d30fe2dc85f0987b24cc23c4c3b8cca199c1ce850e987326a42b14793943a163445a879310420d8c41f835f10ea035c1b0885b143a15fc2c788b3041e16e42918545186f1e5c61ac96f06292f6627089331251) (ReplayFast.packedGroup 6 0x176c32b4b6f838e13a45b74ce7838e2062672c7831245338e10c82250ea133861c28b388dc3189c5a782ed0dc1337e2748cdd86ce20f266dc5cb0af5336646282d110d130c622b8c3099af335416888da99ab19bc4384c318a0230c42e9822f0ca5334e46182d110cd334646482d110d930c62e9847d18621e7408487d5066e0db45264ccf870a2cd2666c66f0c352e965d286a90a0a1962665c5230b0215125b7cb6f0a312c0658087d89993189c6444cc789d232224bdc113070a0ca44bd8a26986314042e9847d0f421e7438387d518621282194c2ed070a0ca223ec5230b02159214ec3d1079a11f204dc4470cf619fc3ba850706ea0d141dd829d01361a4a1d9c1cf07660d140f5829d128d22de1ab835f116e0dd446541a7834e04c206dc0db00ba05024c5c2470671197e18083d6815309840548262880709142c6898b0cbe0cd419d861100a2100c2bc4af381c2035c416465f8b1a197c12282c314a615e4540c0550805294e6068245198d197e122858d18422bcc20140c186060cd4161865f067203046638a530bcd262e122898b14730c0c540498b8b1a187c6628c0d048a262c1318265147209146638579095a0ce419d830105fe0f0c1eb8c17044202341704cc78c2214d419a865f0bcd3316122858d184215dc256861106712b76297822904360f5c2bc498b8b1a187c25e84b9198a30341228afb00ae013c66384ad06720cec30882e306020bfc1b6857707ae008c2e5865f14da00d4032826115ea0b1c4c588191082212c56e883a931733240e383bb0e6224cc66586271315332e48b89090ec2222a4c5ccc9038e262c1dd4cc9918e208c461858716e1331e02782450b1a2bec61085790c12184429b8339066a2e5c0d682c300ca025a662c58d0c3e30341228afb05ee0ce419a8cc5198e12b4610865f12f1331e12282f7067201442c6861f1342053420189ff0af2089410c8609172d33162c6824505ee0ce40288afb181a04ac337840312f11ffe42487fe89ab135428a4c338bfa1952597c3ff0a0230cc2fd8601165d2ad647d85bf0b861fea221c4431569330e00d8019002210ac1848b96998311ec3008542997f139427f8518977714945dd4cbd85be0b6457a80971977048c19d4cb9824e12ec4c74cb789ca13fc28a41c3838611d265ac12302b932ce0af81a102b532c63778692995f0a8c14f8564995b091419a4cab87c611ea654c20b04261f2433d80cf061d329e18686030a8d0776105867e83ab07740ea8096994b008c45b4ca3813e17e2650c02707d9327e04e851c993b08bc1314c9b88c212e42494c99839a0efa64bc4b90c3d325634c87830a39324e4b88a8c99230ffc2524c8f94c21292646c94f12aa0c942b3810907fa12ca5f5c11307fe323425186050c020c945f58566991b1dbc3b5871f0dce0c943018566991718142514c898cb226bc28c4c8788c212e45fd898f125206bc2498c8589ae14424a5c94b0829320e064867e919f15e42ba822f0b96233c3df4c8181ea126263fc54316ab2d542064c7d926611da63dc67312b931e6339861c98ef06cc0aa44fd8a0613f44d14c758dce1d7a564cac9062931ce375830c98e327ac33586390a1d290e0d081a5148531be1f1858318db0ffc2064c41840a0c5261ec5d70b9e268a617c033007a098a616c5851465309e4c289c8984316342bd4c178cbe2f4e16183ae97a32f4420a4b6f987a1e025acc3df08192c8e2c283ff0baa312a590c0b102312c362c283ff08252c064cb85148cc3049c55384b50c26198419b4abd8b02174c55e4abf8b022c8a549c58f0c3d290e58683369483305c25249f78a661f92494c4b3095e06bc05b812e9153310454648a78e3e1e2a401c22f05a2254a3f8c71d0e321c1c3ea8bd88f27266428e46a3896a12cc0a9861303622c3a2b4c3ff0ad1194e19a833906da04244bb865a8c0f2cdc55f855488631a5c351807483e3163430f4023948619bc45c8793114a008c401843103e20dfc28281bd0a3a17b63bf878b130a1ce432d85ed077910c60118a431252185c3c988a50cde22e43038b01097a12e441088af039a161c2c284e7116622d428f852f114e1e2c218885b0e720b441de460792521e4c45286071726147445781cd1859181e0118a431252185c3c988a50cde22e43f8877f129e261432988af0972100c2c38585116622d429786070af1194e3bf89850046290c49486170f26229433788b9115222c422b86529153161c2c28653116622d42fe852f08621962401c023148624a430b8793114a19bc45c84c909fe27dc3bf8781115224cc45884b9115e161c2c284e308b222cc45a84770a5e200c1ee855493ef147428a81cd09c630ba454c45d09fe1894530898509422f5c51381090ba60db41bd88b5111a2d64308833688eb0b541df41f18046290c49486170f26229433788b90b0e161445988b50a5e07c431185cf08ea229c42d82d10bea1eb44c28bd7116212f42188821039a1fba453c5c518411fbe1de8c010be911d62d785b3166e088c42d41f1916a22cc29788b90fde229c45587530e761d040f88b010a0212f425c8401104222bc0e6843108ea14ac2eb82cd183e1cc439a892d0dd217d42d78b37040a089c531887488eb073416a805f077a1ccc39b86990e92265c0a08475081d10c61b6837b111a091419d84ad0af1)) (q (ReplayFast.packedGroup 6 0x2412415c89909ea20f238dc90709ea214a228c4f509de13cc3ff444f86ea0ee2226c2ff06710ca647d844f11fe36dc460844d08a2140438d88f71b3e2bec2c6857511e6225c29083291056219447583e308ae135437084e9115a0d7442443298e3623dc57d8897089e044c19448658b1a2652194cdb7118223fc38d88f715f6225c1bd844d08a23084117844f0fe236bc19488ac8fe314043f8471b9b6a113e47f8db71182113422788ef17f623ac38d84bd1526187c479857f0b1a0f8c47b85d318ca2dcc456887f0b720d6c432487f9afe2aa238dc8ef11fe36dc460871b0ba61614415844d089e2fec47588ff10fe073443282d116e224a442483751b7121fe227844d10562fec47f81cd11d60d9443f8b7b06b622b2494cbef07791c6e415844d089e23bc5fd88eb1b6e23040e688ff08a223dc6cf8afb184216344798897045e15d41f1858706f6183c25b8109064e24a438d871d129e017c37289970e5e103428e8c1f0a0a1ac26dec2e51b7703744544db986ba22b26dbc8ff0cea303447b89b3143a23cc2bf836110ca0d7c697887e9b6b2cbc47f4db38f1e33aa6d8c675136536be44b88ff118236741ab887e9b170b5416685b10b6e14aa47fc8ff0c5e362a23ac1cf08e936b622b80e108f136ae69983369b530ffc24f4afb848a163457d4d6b9ad60c52565c2ed064126d64da8b348aa703ec25f89951596154c10e822b1b4f11941ec4d9f8b12367a6d2c11f0671368e1b78ba09adb0bb46b64da18f1e2aa24fac52307fe27d45544d9f889a114456f4d9d85ca0dec1904d9b92de24fa178c2f102160c926ccc60f096d250e4a1893e9b2f16046974d959aea23126c9c21b042e17224e8c58713a12d0e1688b429b1f174c6a38d8f1686364659788689b1f0ec45978cd89b1b35144894d8b88a2113c47f866f0cc936261728a3b99d6083c51d4b438b7233ac2c08b429b0f086c2c78cfa9b0b325c5404d83835a0e7c04b4d81954a161c6bfc7910f6217ba588c197027527064e0893a848f091c19a496b92d604ea55ec955130a2af45b583fd162135f653b86589af70adc2f34d7981ba20d2590c0e301a6292e5258b209aef0b9449a4d75919a2cbc4644d739392221a6b8c0d7037e27ea6b7c4bd150135b61c28320968f13bc2798b469ad7037c3e448df92d60c52066c0cd11bd35a61f987c29acf101425b4bb385f62eca55cc93315712bf62348afc9acb1ab435f811c857706b419a820305760eba4d2c36d06de19a431d8ca4925304fc4d28326825f11844b68929035e10ec006812e9ac71c7c3cb46f1845e1bc2574c4e915d1355630785549a331274662c4ef0c9d19f622c867c9837017c6aa4bd5802a306a5c3c3d1170d2e0e2c68cc496fb2e0c5be429d853a2f52563c3cd158d343e5ce8d0e8cfb17f433e4d13879a346261ec5871a252f862248c3c89fb111c27e4a1780922f821e5c0e3142d011602283ca8a57111c295497b8c4e25ea4fbc00f13ed306e00b8c1a97cb0f445f24bf38b0a2fca5c3c049170d2ede47e8bb69ac3071435349df99fa277a0a7c0a7029d2b762c58adc8d8f00543634a43874e290a5e3c62b178d07d617981f48f7b0c1c3de4d3785ba34da554c58315511ac602686b08ff723ec3fd440780aa101a202c0550809357e1db83bf06e2073c3494c758a46115c1ff83e30ace31d423d4d5d87fe115c291858307c6151c3c6879514c21c144b084a3082211ec0848057018e056a6adc22f11cd0ace0338a5d04ce0acc1254d5981ee089418d4d5798fa1d1a6aac1cb082621ee43d813e829f053c0f24ad595aa35426a9c1c70a3d35460898c189a9f0ffc6a6c58508192b0656087be9a970234034813302b935261f382130a8d351e59788829a8b2cbc4854d43920e11844874c5d94c2255462e84a29a830c0c3d54d3f848a303a58cc2df163134f607e87aa9a7703746554d3987220bfc19a4bdb97b6196a69bc221163134d61e0864e981f162c6074d338c260cbc25b4d3192de1e2a697c5b919d6275451949a199fa2682303c52f0aea2cc421185a10c0d34b657a8b0f012d0e7e17f8241073e0cd2695c9970a3934a629b83da97a32f4423b4d278a021472692c613095d33ae10785b91995319629187d718ca1b9c6754b2f8b0a174c5974d2381b22a62690c537047e15da473c58311cd1b1e00b86c69a3f06a41d74d1d88d204ac25b4b2d8b062cb2662ccc50c3d346e0e7851e8d9b160c29186cc9a330f841f389309a2f140451385fd093d06b619c81ad066934560d884b68d5724cc54c420985da148c119826d0412159c355879a8b3f1734138859e9a270f8c5e88a969a2318bc33486650586179421184290b42193c1b384f89a1f21dc4208313041e34361b4885c9a1716e46024d098e0e1e52602c1cd180931162e58c449a0f16e410789db199529061ff81131482158a682c303026130e661c85ee9a07199c33281b10a1d34062328cff0c260c6a67fc219044a0f621f8c3f1008510ee24a849308760fe267ec05100a60ce267dc26101520b8267cc241074a0cd267bc057161933d6130803504c933ce2d386148d8f0c043634cf185ba019457f475586021d52677c60f092d33b623280b7092d2ef65de84a2935326a42f841a7840e19fa05ec0bd034d305e1228577066a0ce40d68c1699d708bc23e4ce986fa) (ReplayFast.packedGroup 6 0x32f403387890f662d3c1ff87d90e0e1b2265ec1ab13e6288c0118e5b097a235c0aa81b31c52074c3068dc3075e395419582b50afe185c2c7825f1b1a32f4731cb2f0f1132f6291820506ea189c1108e610a022d3c64487d309c21e3c65e4e619b1e242a567c24104bd288e72d82ff14462b3c1d08cfd012d38be72d8e609bc719ec37682369a2b086411287a48357345417b8e2f03552f7e10c82250f1106ae68a88d712320bdc20281ab121e130428083ff01f60c6c70f89bb02c20d5c45b8ca51672189c3ed87d90e4e1c1c5ef834683570bdc4f98bd90356378a5bace6311622dd43bf4e63920226244264d159a2a232a72cc06701e23962730c1d3012d345668a89070976391c46b8e5f965e246272ec1c70a020ffc3138375169e0b9c64487db0fb21f5c27584e50e721c9c38389970dce0eec1a384a5093e38ec0b180b30c02046435d86bf0e761ab42ec829f0ad51ed61ec87b49cb701a40ec815496eb26145ba4e5982aa37fe0e98dfe83570c0c0d54e57840a098a63bc0c718ed370e6cf8dc30675395617f832b075e0ad41324d1588de130409388d7080a345472a861305fe12dc27d888910a632941ba8e509cab235c68a846f0982049c202833706da222442981c709d2038472884fb096e1154729c99308f133a632b8ce90bb214aa728c4e9038e32242fe8e189a2b11bc26081271a2a039c0788d410672393e11e87aa9a2b11bc2608127080a3454309830306020bfc25b84fb0f563294033862706ea055432c81b318cd2dd63138b749c9b22d43bd80670c4e0dd40aa81b3191134560938cfd066e0ce471481ab047a0afc0aa806700d20f6468a80969847148c1f18c230a8d067e1ff81c709d2067c3644cc7838e331a725cca5169e25c42274e4990a612fc4254ab7925a24cc55b4e47921e12fc4804e4587fe2142721c049009a12926d6c4e91b593906078879e9c7f14041228a270caa0db42e583350c22374271ec52f118d38ee0e2851c8d9314043644d17930a29841e78d1711a938e6024804d15ca20126b5cd6b061938de4268b4f107d38d628884b69c670ecc1db447387c61e3c4998473152d38c60de851891af235c17b824514a629bc717c11f028e378e70f831a97b303a407b87aa9317140459c89751489235e1228a53119624744c584bb121e2a042808c0f11ae214c0e3851d0efe29844c28b4f194a0bfc226833502120db45ec48d7922a24744658587122a0da41ae886f194a0b442dc88d7169d262e52988891316214c529890709d2071c12284c1024e0ce46e2891516ab264c3b0498b94a6241c40982451c5e049c7078339131618446a083011b8a378c0338dfb122a15fc0aa83e303a6278404b825f05860814110857d10de0ff45aa88bc9c5f294c2604d7b8af215ec29a8d7a94a709146b7858d14a538b6485884f1c5714047114c7d87c631f2303c5890c0d38a60a58e209c4f039c07887889c4b2e844b88b4e9c47115c70c498b81ce03c46a0898b0f5538860ec89de835711a409580c50356347270fc219044a1eaa70ec31b044a10ea62dc63118b5386e07780ff172d37862028cb89b8b18441228de11b8938660708b6e9c2f09146f18c0f0cbe0ce2528c3f314a138561228b709c2709145b882649c23019c21d42479a82091c3d54e0f848a0cea706c06902b9382e0ef81d7012d38260938a1a9c0f18e4284866489ab0f8c26a4e0587c631fa701c22904361eaa505c223141538060ac815f024a01a404b4dff83b2025a6fec0110032006c3b64c158c5e30526fdc1d902aa37e607880e70f5537de40983390676377c6a04df58bc63742517cd3705ba28bc3d54c8189ea32026f9c5c50ab537c667e8a771431283e11e8a0e9bdf08a403c80429bdb12f4330861c9bd7023c0f24de98fa237026f3c36d0b9613ec3354de593320efa031c06302bd0ece0de83b29bc7019c122833b0672373461789e102a937862c58a6c9bbf019c589815b13c200f412f4ddd824e1a8c6edc61f1bb316342024dd7813e14aa529c5790af6184419a82c314a52d6e0e38b5a99b708bc1fe8cda9bab16e463f4dd39a8219e43d548ef848a0cd418188ee9ba32a042be4d3d81da34f227bc5df0a6a15f2278c4f109ee1fea6e7c5bf0ab5373630882450af233d432f4dcb8c6e1f426e4c58b0a5e29646e286149b8f0e8c17f833c9b8b091432f8c0e9b87090404b4aa19542147232fc3030cbd37061f983ef0856006400d83d49b7f006400d80110ef536e62998614944b0bfc5124db7816e04026a0c3011a8136d602880550965367e0288d9e9b5f19ec3ba85069b3f014c19d4d2d89c234b26c1c66f121134b62d789fc99870b4464c4cbd96f21512632c4f311a5307e0e6879307712f9e2e587ee825f118409784b286530ca46c149d9865227625b8c32919792bee1948cc295eb0ca469646a386521a8a0eac32903a90926194824880230ca400840198652006200dc32900352bbe1948af493c30ca44f04a7786522bba50cc3291431277e19489de82a70ca40a94979865225e204bc329012d25164a2830c94cf2b7453348ef8b1623ba4c8c71114e623fe4cb813b14ee147247dc491007e124a47bc4ef09e61fea479c491092628045f348ef8a5e2b74536806a91d70b444c88ad69183136c30a48ad8c6218cc3fd489792d22b5a424c90d1936)))) (q (q (ReplayFast.packedGroup 6 0x7640af80f11cae2cbc3bd875506ba0eba648c241073e008c1ba8b09131714045a7898b0fb224143838c90961324347308a2305ae2c243c44e5782462434713823d14463982714ce4302b627cc0788df79c4e2cbc3bd4d2981ea056c0ac8e5b00ce277c3098be30929194e4658653013638a47268e5710a6071c4878501048a37dc0848d291c7f1dfc28e4d298a0229844c284a10bfa38fa5e9c2450b162b744ff4653813638a47268e57048a05e46fb890f0212047c0918653120e1c6c07a8ad106ba28843098dd117a60cd2329c501048a115c25089730faa2d3c65282ff0652194c03481d90b96057c6e880f11a51395e12281270d4628e470789f31bbe0f5a5a1c5d316852b4607a8ad09cab03e43d54e5181761852726c05100a602440498d9f089a0eba721c11f01ce056a714c09b080a1a8c7144e2d9a8e221a714ce5f121d38866c8886c928b17fc2fd89449bd714c42d64c31909630c44284d95909639143644d8f880a35d435188c49b0f0d6c42b4ce9965e2142618cc31109d1a8e09386a2999333f45cb4c6589de31925cfc875169e220a5aac127080a1a8a46bc12702b6056405389de835713fc5cf41198c26197c553409b91ae026c48d81ab12222d54674888b023203a407b814719910466674888b097e242422b8acd040a089c48b858318460464274885499d3233425f890916ea215408c814701e2039c664c9f30ea104661ff84bf12120464084814d15ca1d9c3b5878f0dca1b9c6308cc9122e148c2c183e30d9a151c1178e569993047c40b8a0f0ea22974198832f143237bc663c3dd1a9931862c7891707c635325bac45713c3071c07084e91ca504664f983ff097e242440b8e5b0232015c033875106060ce41178241049e095c04b816f018a183c3f289170b060f8c3668c610821046672d89f3097e242440b81550232388471781d30afe163c18182411b86245c3a889e10a460f8c12f8c7f044216e44384b55813624725a9c45f0162128a511c21704be0b5c16e8096835712f448e409b8356235c04d8a231aea140425f8b53159a2cbc10c8225120a1dec1b3811f10a20d5c4c181c709d2008c1b68cc896a70bdc67e84bf01d203cc07b8147130627cc1b687b3172e1dc43108cc6944712f451180e901ee051c4f98788944712f45668bdf023e260c537824f04a2055408c83571bd5026e0d584bd11ae026c0a389f314462324593cb2f1189288e25f84bd1446221c482890d08ae140470c885101e2039c3bd4a23965e031c25e8e471106389c426894b838e0e8627482b58a3e2adc3c0409b835612f446b8d95013606ac25f84bd11ae0e845a984bf097a067c597814d0246047c25e8e47109a071c2748a23056a1d543c4894b04ce0b1c2c285d3164d288e25e884d038e12fc2c78a2319790e8604d8109035612fc25e88d70742241448684570a0212844b987d5169e16761ae8ca48743026c0d58b2f029a048c08f8051097a0e8415a87550f1216741978263129708845aa459d803e20144768135066a2864117809919e201e45aa826700860b1c2ce83dd16ae16142e986a10bee01844a54b55845239822cec2c70b0a174c2fb87ad12aa26142b285fb13910ad6028833104ca0ad404b82dd1cc2361c52e87888743163c1a7c3691cc1026e0d584bd11ae026c6ca411982aa396c71081d31caa370a04dc1ab097e12f446b809b06060cdc1b68119069e221c482890d1c5221421a7cb2f097a12fc08c819f06060cdc1b68013109a071c1a7815513be278404c859c869f12f4181833706720904009800d097e015c034824f04ae025c1d081a90046031431382e70c1e11543f2834e833f220c440883b0a02067a2cec4bf097a1674133858f197a2cbc511c4bd1c8e2134360c4e916a9167625e8205165e391c40288d5109a394407084e9132611fc23c83df0c0a17f418987cf19d10466181833706da0ce412080af0026003425f84bd063a04d472d8e2f012e05540c483a102de015c127825700460314313860f08aa1f94511888711ba23d4482890d05ce262c2808b4f02321f6c3e98b010d821c9c35b8b2b0b3a0d12511c023097a288c1738d469447189c1a78501169e1f643838da8869f391c48585230b060f8c35b87470829026e0d589f3097e12f446b8a23069e019c04d8b53910e24144868e2b10a10d3e3cf87890f6638ac3b8409b944606ac4f984bf097a0c740aa834f00460dd46f5833b066e090430882e31c5a008c31381b3097e12f409a801f1b1e393465e8523013614045a787d30fb21adc383899707a2115c7218b9511023974425409b897a12fc65e85230046189c7238883100a23545ba884d09fe141407084e916a61d8410587590ec61c843a187390dbe116c04d81829c9b163c13380ab14160b826f5c1a31bd60eba1a7c155144606ac4f984bf097a235c17f8cfd066e277c1b689e101460d3c716c79f0f121ecc3b88e298a0239421a7c4bf097a363c02182670b1e0fd4210842308da14ec1a786149b1f12fc25e82290442363c65ec8851c5a240a5a9c4bd1c8e220c426890b0b060f8c3b0852316a5288e0d589f3097e12f446b8a230046189c1ba8cbd110e203446e88f5120a24343bd82e708ae262c2808b4f003e39343ed87d309ce138c39386b7068e0d142ce81f3016624c265ec1ab1446008c4f984bf097a) (q (ReplayFast.packedGroup 6 0x253c3908985178e1ae41a38a3f17020594135826d04e2046c35d86bf0e7619ec356807300b60b3c05042c99112135409a837b05920da4618885285930dec16484e911f22384408886f10a60d74652862719222614513884485930b941bd8bc50592322408b894710dd0b26164886e928f140440888e111f20dec4a3894f14c226145be8d9d0d92196c2b089190b16274448a48458c4e0b941bd894f0e4226145fa83471702196405984d310893246384872f1276302c0698946978714147184b1d8c4e113c719893e92d325a423f42c99022238447c82e506f62f14164872f1816251a164c2e5178a204447c837b129e26145fa8d9d05921cc439b8ab7132e038c5e142c9876e302c16782c9163a046a5e1c81111c223e45e18d1b01092f160698c90810b021408d8231163926664cc89888d03071c2748ab31741188e0698bc4810b1a1c340867b0d7e046c043808517862e943118b2a9cdb24fc3e78b4e9863071c6184e6b8892111c32d4e69840e083407249478e121cbc49d893d076e038c10382cf0592251a5bec50106f6253c530898516fa3674364865b0ac224625f7c5d317dd135604d888f11321354439835719ba02c473082d11ccf0d9442c4e6189d2071c6c744d59cbe026c44788991cc2216426a8a931ccd135644c84bd1ade226c26a8e67913a274610785b905a2274445e4e619cbe026c44c888f1cc22a4c44e83690d8220f2732c1b30a39398644c888f097a226c28084571c320da441e4e5f8136228272ec2d11b1d321664d840517f612cc0d78c849caf0c1c30a4e438a0214526bec94f130a35f43e0443f86d201fe21f807e9c531cbc4c28b329c470bec1ea4df78a6e0c144c04cdb86ae3292644c7f10f812df64a78a61130a336a5acc62705da0dec28f877f0f161e0c39089850e721d2451f89c90cae2dfc1dd859b05aa2df43588b5892e32e844b88b34949713a40e38a4b1911355e2c383e31aae10326eecbe10f0a195a312c65b0cb218945f04da788ae116c08d4d8f95660eea4acc30712b1358e1b38d2986d2215a66dc7bf0d92336c32d4cbd888a112447686c912ea196a37ac6f51009324622d8ae698c314044c44c31920e22245d7c0e1138327041dc4b55870a0d5c4524a4b8c4e28de1ab80229387038449d498b8aea15ec290822f0a86358c3df46f580921fc453244d58c0e2cbc44f4359886a152217cc2f913010ca61ae8022829f172c117857a828b0f8c43540b186f60dd4446409b81360ca440b88cd01620ebc44584d512ba2a4c0f88b55122e246c488835910aa071c0a780eb01f21d4411e83010eaa27cc0d6836d028a288c4388cd7138633aa0a7c09b065202c426a81f112362d54488899506b20ffc2bf8a930dea015c033814f082610ec0ac874508aa04245d746f58652233404d80b109aa07c448d8b55122226541ac8855038e2a4c48b852307fe15fc0ad815f1966042408f81e5014602ac37a820504a224dc3098455066a128c1b6876f0ece1dac39c878f0dce0eec4bbcccb0bd6158a49bc43b0082125237ac25f045e08f447387510f42010c3828cc686b3205c694810907fe2b44640845507ba128c1ac8d4c8d47065c25240b18652026c48484d5152607c448b891b0a4602c4445861f080a15fc1f186a312220d941ff8dd510e102c61948909013613540f88ddd1222115c48d8a93122e148c47e88e5102a0c74058858307fe35741f1861f18c21d143a38c7f18c6255449985b10baa1b3423b8b2b0dea28da329c5610bed135648e832981360ca41d78653152607c430f84050d4636341b283670afe0bdc71089370a0230c4597890508ae13a426a4937921a24043bdc5d30b7221fa1d7c2f708f60ebc1a6447b80ce013c07d831b0432089c6d3843a869b03ec0ad831b1ab2014410c8cff07aa125215dc23d0eaa14cc15d834d04050ebe074811f02b50ca604d8653065207c46c743298136194c0f8832881630ffc2c1813508ae0f8c6ae84110416084c3a2874714c224cc572849f08f606640588a4a86530ca4329809b1bba38b2194c6531c9a026c549832900ce01a420286a3075e265412b825b0ef6047c0918145012e10ec1cf860f0c260aec1ec477b93e6324419c43298652194c726809b15260ebc4ca8b550afe25dc08f81231316140465e8b2f10a21dec0e3823d0eaa1474511836d0f16334449b4cbd952626542bf8977023e048c4c585010212257407c815f036614743bf8a6109421154584c64b0925262e6c6884d11da201446a890d1cc2262c3c4823d1445262e2e98523038e03e4110815f03ca02640518d37008608bc1ee847d0f361e844aa878f132e1eb42a1851d124632dc2fb85b10a0a0b344d1497782b627cc07580f916110ebe329809b15260ca46ee8cbd075e238e42689010d83071c36043af8a022cbc4828e2310a10ca6329809b075e015c033806911c601a40338e4d1526265407a8d290876095c12d811f0c1e184c1ec83290575238e04d8b550ca6393454989770212048c04b839f00460dd430f8d8d0afe262c486890107c62dcc471841492ef27cc4bb815913be32461818b099cc61dea4bbc0e71bed0ebe04d8e4316aa194c7268a93075e03d46948cb302be04240ec8ad1012e1154120839f1612008c2808977169d0ebe04d86531c9a2d5471481230212390c5498c91012e) (ReplayFast.packedGroup 6 0xece16682d507650fae0698c070c450ece33f867b0d3e1a4c030889318150d3e1db872f0e661cd44a787490dd21efc329840c869b279c49e42859212228c46682e5097a24445748855050a0da443843298b1a293a142c8a305ca242425e891115d221546b7828505670dbc1ae88b8850b242447e88e5102a324448f894f0e621ccc3df892d0e9208bc49e8205041e245c2c7860704c633dc48d427980e6247212bc611063504860078120836b06d4055423b85fa27e20a4c2d1165104862c782b280ff14c46e7407380fe01cc0a488c5024221946ba41d388c631620a4c0730976055c090c07f119502161ff858b123101fe039807f010a12fc43281571c5a03ec090861316122572090c0fb08f60d3423281588163189c5d08e250e5e309c4864085847601cc1ab8257010a026c03f80b106f60d9c429890f1c4a3292042c0fb08c228ac24a849309de04840e98afd04f20bec69284b11b6a0f540a48225010a097c202857104cd09e623d834c83a7069428841598636089c70e412181f6057c0ac804f00ce11ec0908e228163074c07d8461092613841ab8cdd038e02c41b28e5d10b1095e03f807308de026c25d81d31c8e095c444837b1c4a336a12bc07308de39241b3823b80fe22220e9c87311360d5c2808cdd050a223203fc07301360c2c03f84bf10ca055c0f4837b05ca074c11d81c717422b0439b89971a4e0dec5d0872f130a39ac39a86e90e6224b402588d5121a08d42e985850cb617dc28282d5152602ac485423b90ca33a412b41d3897e03d45688c8109ea08ec232877d026602340e98cb3030e019c21f423b897e03d456884f514260564307861308ca013c03381b31c5e26543da83b90476096c101872f04d209e43908a3f0045095e25f8865121a2134549834e83d3227c0e2cb2f1135055e6ed846117f6263c54981af0a22108427780e597d231aa03fc0e51cbe0b941bd807303d2243c2808c890212071423788530e3603d4640836906ba32943138b4f0fb61ce439383b9068e06cc0b08157030e019c034807e83d30dec09a849b08c228ac470881110a6071c560837b17421cbc4a78bf50e6e265c398892d127a24ec0f4802d018e033c33d84930d7613845e1811a81cb04d4039846f1cbe12ec1bd82e50dea238472381e51c92322408a835d06d232944378b4f1cda083410387db01ca1c4a0f2c37b0a020712055c6a90d2632a46b5408582be32cc05581e480e7135404288c306f601cc12b81f1120a376c194888106ce0d5c1b2884b0046334c0e389b48653174c461837b0652212c5d0872f129e26145fa865b149a042427d84b512010ca6461835d06d2008c6698b2884af12f4480850104ae22041b383571096008c142c1c718ce2d3a12bc50106f60b9412b835d06d2008c4338b4f0fb61ce439383b7147e0a147364257909607160e387931741067e39c896f0e4e2c72042c07309aa021445f88bb0fe6067c12b81f110ee23241ab8365173a174c452885d0c4e0e1417689c90fb61f4c3ec87271266265c51f834704d609b4138816302ca13a44d8851f038a05ec295869308fe0fac33f419f810a01cc26a84bd1ade2314280819f10ee0d5c5ce88a509d22d545808b38833f067c42084e91b5a1d743c18e42833f0d741b488a510ba0e146ba858d0c0e231c2dc819e84af021403981f11192174c3f988bb09aa187c549857f118e21fc2918d2f0b6216dc42e8369108213a40708761187a1d643af875d12aa1ba43c189270bee375c28a419f8a020f8c2c38bdb0b96262a042c4d506f601cc04281c7175e067c0f882570652292c1ab83650a02008c434890d05a226d2194c88315d6221a12bc37b038e2ebc274849b0dc2187c525835706ca15fc27f8505004613a40e3837b1cba217c3f18b58833f0dec0e38baf09d212f40cf8a4b06ca140472e8868810b13540398b7d03e2095c203808507560d9c3644085826a021419483aa84af01cc26a8b7d03e2026c30f8a930afe095c1d9883b10a2213c3bd8b9887670d9c1d9888684af2a4c30f825706ba0d6c428884f1b1220e212bc2e509360dec09a825696fb04d425e8d6f16fa1b241b383571732213471b87d90fae1c1c3748d950c0e2f1e3fb884e8d9320ec4418d6306ba2e7c3ec87d70e0e1ba436483ff110e181c44287f78b0e16e43fb4b7d86f60b9437a808500460d741ad88471086213441c8c9114c22df43038d94810b0dec17286f501092bae52689af18c11b8654988850a3e0f8c3bf8781130a24cc5758d72833f13a40bc84bd1ade067c441888708ae3184303878118fa22121d9c5d30c3e2a4c2bf888510fe16e469443ab99d22132162c06702b5095e1d580230c4e2114384872f12be113c1db80c703660b1c0af8159009e095c0848e010f821c5c38c87230faa0d1432b826905890216042850108ae32245a78cbd0dc204543ed83d30e7225bc393895f01c62c72042c62706f60b9437a88ed11aa2114384872f0efe257c49f844f18160edc07180d3039e0ecc39287230e321f4c5fa80851b392df61bd8501129e29844c28d9d0d92196c11785cb0ac230844e88912928f1cbc48f46bf8b0e150a167c58517dd01ce483807311950b2629885bf0aad02860f4823880e71354164837b026a0d9c1ab836511f223844088853194a21bc0e3862705da38945d0872f0e6a))) (q (q (ReplayFast.packedGroup 6 0xc54187820f0bfe26dc48a89c907d5034e069897585d60c3a4a5c051025a025a177c2ef064524960df80d902750fae48c85cb07d5225e2c58b1a8393072416a83bc8efb163c113806b0efa095c53648938b4614ea422c94f130a0c9c32b822f0b963082421c7cf171111c6238893a836b1ce44b783b707720b5416681b48fff1bbc11b477b8b0a1dea3c9c6310c661ffa108c1ef047100be01787c882df11e43008564806301c4108805d00622d42019c03304bd04a6094816f01891e1e3aa8dd28efb30bc035477b8de216e46d087ae8e2701a40af46f185a230fa36ac0e71c811a0630485371ab22e5a2a9c4571b5114c62c18c748293253c4c28d6d0de2195a011c651076211bc04d802311120ec4328807308de026c011881d0a6220741b6837506f621d42a9887280471b54011814906ce1c4c4294149819a008e36a835700460ec4328807302920d9c34088188dab0dd466d40cd876219440664571809235920d5c975147905260a484e906ea15c20a4c3671086211c5cc835700460dd431381cd07721cbc39b894f0e4226144cb8b810356052441e82ed0d72042c51f834704e205ac36a8b2b156505261ab802317320d9c201814910a10afe17b831b044a086470f8dd3025611a451c80c5057e347a389c4e90ae315c45d046f5839a1b4c66e46cf86ca21ba2b8c1cd1565154e17f835d06b60cdc41d8857021203641688a9d14e23262298c1cd0a6220ec3c38ab08a6307340bc835d1ac6008c31382d119861b4c594872f10e6221c4c286570a622e7a289c58f0b8a2c1a1e8c4e906ce2062139c375146d03360398834813709cc1e880730136230c41180dd0ae21bd436788a5070a0e24173862706da208c46180cd118e154c61284e309ce084c105888f01ba1fcc45d86c50fa6144c09d871302122e1c3ac833b0e8609144e545138396144c5f086548e271b14109820b01ba04ec5c38d3a8aa70b9c06e8897152d03360bc88a5070a223c1b680dd17121c243888721130a29cc4b089970aa6033237ac823118603741ae86cf90820e860e083a08cfb171c469427387a20db4039809b1186208c06e827309d221044658a630e121c44387898514e625041ae88a5070a223c2a988c7154a16e468645538eaa229417386270b1e26cc2a988c9080a174c5b58bd709f6144c4628adb0276347402b81090f4a36ac52e45538a5e371460b443f8b9e1d4a139c09b07a201cc461882301ba10fc3c087d314c61c24388872112c21bd40bc8553019b033423f84790fe622ec45f8b7f07120f9428f81cb0d520a74367867b04e619f2227cceb11910f46039809b1046230c06e8571089e139c2718713114a2e243848711130a29cc1e84713889e13a426ac35d1081113e06e8ab70f021f4c26a876312de2b5c49d85ff089d0b262c782c88deb1a6c42045718136232a227c44f111d154e1ae88a487a31fcc45d86270cb20f442898bb089ab1fcc45f84790bfa196432b85050bae173c28f81cb0539113e5138657139223142e58b8311910f4632b85710cb104764c9847e8137026c039882d039a0f4408e80230c4e0dd4227872f130a195c2e584d50aa6212a26ac375105a0734227872f130a2dcc0bc836909aa219a08ec1cd06b60d7408e886710960db41bd8cc301ae226439982ff0d322a1a08ec84b01ae2e84398892d0dc2212c5d08731125a1cbc4c28403023a0c3a370c93b11311b260898c8889ab1354369889889ab330c3978985167224045c18904823b17fc4e4890481370f4403984d5039a2dec01186c906b60d741bf837b06da073406e86e10e621b143c084751986026c54e8b9516ae20e435e811c8dc303744968ab715ae13a4171883d1072330c39986990dc1047671584e902391b865428a9c8d93135403981cd01ba0ee4454872f0e621ccc2ff860505ca0ba41758985125a24cc34c8a270cb229fc531828501362a74282802f1709194e273851e8c47163458f460797c2377416687ee8ae314145f044d587a201cc26a837500460d7440c8af31295135626a807306d20d6c40c88210aa72bcc5ad419f85ce067a26ac3d100e6206c25a881906ba135441045318b962e0a26ac62705a2247c594872f1066261459c8657105e21142e58b83103d12d60e384e91cb911ee3c78b14887f24b455c43eb848a25fa1e8c073106a241c1e884e907d5101e397898514790fae0e68b7b194a0d7442943d180e620d448380dd039a0ad208ec11d06b30bac5e2428587a20f344688a7f104909e62178358813701244008a9f0fb901ce04d80731146233440b8285111609e41d98909097e265407d835712ba0d9c2bf88b90aa621541b78917038e0d94325887119ae126424985b907760f74309873106361e3c102854887670d9c1b2835710aa21c445c82d1069b071c274836f1b1d0a1604d80731146233447e88e5102a04d413c8285097e21940ab89951526246c488857f122e148c1ff8d8910e20da442a81c705660b3416a834d04260d3c34980ab0d421c44030870508250d3e60581170a06323c397434d927a0d34384870f07c2253c5308941124a1da45b489a285670efc39887330e6a24b43a486e9127a29246a6428580e609e404d88a3119a0b9447e88e5102a04d448482851526187c0f889170afe246c1f18523069a084c1f5820b0766310c1a782b310a9) (ReplayFast.packedGroup 6 0x392c06680bd121e24540f48889039a0d6c1ae886f10a6083c58a41e9817a243c1ab8367194a27e442941ab8fe224d40d58c54839320a405ec65106aa055c05e414f9bee09f205ec43f06aa02f406681c9029e32940a78a8106fa09cc564889b03d20734560822f181d09ce540831d1a7e07a41de8e2106d227e458d41e9921a2fc4546414f8bda163c0a782730b1e2a0432881e90a5e2964364863c83d309cc36481e884e72a041d8889b06b60d4466c8c0f045e254a0a7ca81110621cc71681cd029e1dfc13945ed950234fc1ad8e2106a20ef648f8737132e073469343518762243466c81cd0b0a174c49441c9887e02f406681c9194a0ef4313837d06a205e40e68a8d0da638a21dec62715022a34397898516e62d3c32b890d0b960914610437d839a2e7c4d7827286a30d443648883138221321a8c87311360df441e41c995021bd43a0858d11520734280851d192a1dfc3c587810bda29844c2814f1a2e1ce43c788271cd62ccc32d8873113a07241de85fb0bfa036c1a848a991da2354402890b110622a41ae884c8e830d7420146f59592363447688d5100a220c4868b431152035221fc3550ca2055c1aa80bd019a04d43288a81087e163c3be8227045e014c164835706ce329437a87410a5e2cc23a0c1e91ada253c3978aab07551bd65ea8aea887f02f40668357194a251c468855f0dea27e448581cd0c4e27e455588ed11aa201444d8c1f0e5e1cdc59c84ff130a265c200865712461d0421f48d186ca23424a3ca810ca20d94468858d12f123466c68e2106ff161c2dc82d118090d561aa837e908b253c4a34355817a0d544d9822706ae32940118845120a192459b484586ce25c44254355817a033432883b1163a0d5465286270046240c40088e911a2073458f89051652226442283fd06ce212c59cc2ed0b0e189c555872f0e66307c4a78721130a1d2427f8d6d0d7228fc32b840d021607bc2e78d12908b0734369858d0c4e2aac3978c1f108a052427d81091b312ca6606858d05ee2e0c4bc8573182d2c7e2c385d313921f643eb89970dd214746168d8b0bed0d561d883550046240c433858719a6342a58ec0cd026a130c0f8802312022cbc48248a9839a035c50481b5183e22a4109878b0fb613fc2ff87c9124610fc32b48038c1618c431988029613324c5a74ac98a02307a203c0d715910df628080d71742101c45443518bd61514250820b142d09ce6938882817b033409a865106da0dd41bd8ca506fa163c13980bd06fe11845688c87080a14bc6fb8a5904fb260418383d6817b0ec45848b1f017a2a042c7865103d214bc52c863c817b2c2431a813505fe0d743aa839f066e073458e8b1b021202f414180d702760d44362827d125a31041644b1f8ca2026a568c46109720bfc4c0852f15a10df6328827306fa055c1bf4b078b0e035c564831500be1c443878997128214744918b690a5525f6168820f1ae10dfe3288b0686fb0d741b6837b04e62c241be837f12f92c5628080d7062a34ac388497d839a2c6c58a8b1d113a225444887eb113614044be4b1d88060d6c7104b1585a20efc3f087330d322c5258dc84d107a100c6744b1581ae35c40a0813b041e081c02f88d911e2285c4854b0990e60bfc6568e2c960f008c1d8809b110125f628e878b0e7225bc23a80aa89bf12dc4be84de810b2a740428a9d029e0ffc48c4b01894a298471f4aeb8b1e187c1138acd091e03fc07783db0ab1136e2308db5131e2fec5a0812b09ae136c63588fb07aa2f8c6dc4ad188c236d417f8405190a263c5fd8b41016e135c31f8c6b11f6185429983d48f4f14a42b1463d86522cc43d3863d08ca395a54ec113129e298454e49c1837e035c4e04a87950e124a55cc46508750136026804708252ac61be8a1716ae1f246274a09837e035c50483b8953b322c49a4a978a3a30442094a87892223ec07683d4949712e40974327897211845fd8b410842135c072414f8226253c525814f064d29c60758e54819b02c40664a6d80820f52414c023120d200e6e0849083cb24bc48f406381f2018a058ca870161067e0118880816302c40cf8023105a19440f88a6c833f20740cf8831004620b454b881f09722a045388833136a303c401881a833f1f744128829004620b425c882f152e207c1bd8c89022a07944108b4f1cda1f6c109819e83cb008c41684b9105e2a5c40f81e506ba206254bc4b9150219443638a71106616346068245184235ec0608cf5003902c654380230ca220b441a8a9703e20d9c1ab88191042055c0584a97897220bc1b3881906ae27e44104a878ca20ec40394a6d82ae29b44194a71897229b6597882e94af03dc115831a94a701340258566949f091419e4a4d927622820c8c191016615c2525c94f130a295c49a4a4989d2264a51eca5303e128de0c5818f0bfe0c8a4dac58b136903561ae835b107100c606a80308577086c15d4a2b8b06308a090c2290241167e2d9859e85671614159403187ce00c215dc301057502c61ba80b090ff161443f41578972055a1e9c3d31775288e0058dde9427162c70b49f58b0627d22cfc6290b3d27e61ba8e2493cf002c72c49cb802a288a371c0651bdd04a618181288dab077c37140f381e61b524dbc2f7176526d62978a0a932b01a412f498b86ae361a1f5c91f05a21cbc3988985125a)) (q (ReplayFast.packedGroup 6 0x15aa364c99b077115be1ff8c52871f0e3c267c4e9037e00bc570441d880a133a205c74111110e3e017841d01ba15bc33786f5071e0e8c0e68a8d10221cbc398873312aa24b44998ab70d3223e447080d314c62b5c5b384e7153e0504012860305d204244988dc70d9208bc48c85cd08150e3e185802f151a1cc4496838e8adf10740118695005e1b3c0e68a8d0ade1cdc1d189970e5719a4394c4fb0a391bd60e6856e8d9f107401786cf1b7a20f2367c02f06ba16ac6dd4607841e2a922d5c2e505ce22322b7c02f17fe329220ec41d0ade19bc444456f883a00bc0e683b911121cd4374883b1ac61fdc31e452d8bea137e2e58c46899f119c28484de883b0d9c429866f005e073442983b90e6a1ba45cc89b3178d104627d8c1e871f222456c88a0850b017c02e81e881ab21ec20840cd87460cd202cc2f719f9011e1608334805f011c011802f06da01641ab88b906ca0dbc43888a31986260c39981090d32249202cc4e901b206fc011802f056a222a023c02f00462154011802f039a0d9c44580dd06ba0da445c887105a22d7a017c46f026a00bc023849b051d011e0e680cd01aa32945c48711132e25845398371008e0c742378135050a03745b08b9500b10356011836d019a037434a802f039a19bc33484fb071e03542748ab70f0214621c7c36d00461a54017866f06ba073433484fb019a037416888eb13f618141078e191366213a023c0cd008e32941b8836f1712225444887eb0e2229cc0e68058808f033406e81cd008e0d741ad883d10b213a455b873119850dee50085c31419027e10788bc808f033456c870d0e660efc3888997004600bc1b686950cde19a427d898905a20352017c1cd11c20334023856f01ba115c30386cf0046027c3628699125a24cc3998ad7171227341df802f05421ca41c7409f91c223e406680dd008e115c30386cf027605041bd8ca506e22e241738b5f0e121c445fb8ae7013e1c844b08a170d122e4420e87430a5a07cc5c684cf06950dee02380cd01ba04ec084856f144a2282023c1cd008e0334408802311c20dec3628699125a24cc399878315ae2e241df8605054229fc0178729071e066c28e437b91c223e4066881101ba19dc09d837b054201621bdc7e1077e1cc449680d30b562b5a02cc0dd028219dc02c8b8916be027c1bd405980461cac1c7847500b21ca437a8730808f03341bb837901ba2b64386873305ca2b6c1df88f9008e027c1bd8ad881b7147402f80da8deb1f2461245ab85d22e121bdc1cd0e22265c4b080dd00460dea06dc72d0a0d033606d80cd1112036c24d846f057b04d4147c4c3182506ae2d582bd0bc90336011869509360db4066828f0356326439986990dea209a3a0c36710a51bd61b686f501990fae1b78cda819b033422b8357194a0dbc1b3883d124a1b144998b3c819b008c34a845706da044c450866f0cd213ec1b380cd1079036e3a0836f06da008c34a80db1106226c487828f8cde0faa06dc741051e22241b680230d2a1d0414781cd06de21f41b8866f182a19a42e584fb0ef620ec06c84e913121e2c39c868b0dbe11d406d477b9366303444288870ef6358a147c36d06de0a3a06dc0db12490a3e01186950fe20a3c0d58c990e661a6417b83370212209e1b3892510a51fc6011869511420734337866919be13ec28c878b0e72330c733428f8cde0a3a3bcc07b05351d063178cdb10ea22241b6866f0cd213ec1ae898b1076266466146f58212260a1bdc6ad0ef22d9c1bd46d389d205fa367c49b1c722d145b046c985fe293a303c19b0c0d1a9e0478cf91a0a370a33bc18d162118f64d98884881715ac20585648c0f06340cb8c1c8bdb238440888f90ff610b44d1456f81ba2b6421fc11312d50fae17b8335130619a4333861b17f206bc2b7850f085217921dec22515990a3e4c186690956187203ac28f051a00a403a437d8f32199a1bdc5070a3900be0178a6286ab0f4c2a342f385e609b451f435181c60b3e1068314857f004c005801c84fb0bdc53d41e986420c8c11a82331575072610781e483570b4436741918226243a06dc19102fd033606c8b6e817b044c28081aa816732644e3828c810b033405e81e91112204447083b1010a32941ba862705ce0734546872f0e661c844c28699068e28fc5c086570cb2036c2cd82a709fe02cc0e4886f00120da40f58a0910a50726141826d06d605e41d640b3819602cc09d4085817a03341ae8853037e07a444480d7010a2a3439986990282017c39b8997197e1cbc4c2835b10de18d447c881111c219441d88c1f1cba248c33b850509c22de43034085817a09f4066835b10de18d404281c908c20dec4508dc91232330c16882ce84fb02f40f48889019a0d74429835b10de25f448a41e9819a02f40e680850ca20ec41ab88b706ce3294429862704fa07245d0872f0e66253c4c2869903d222846b68657045e172c4bf8971123109f605e836710a60d9443788b7122a2e84139c7350dd21fda0f4c2bf018e03fc077813b0f5604244f94085817a03344878085194a0dd45844085817a0d5c1ad835d10a609cc05e8889019a035c0df886f03d22a0448783b90e5e02141f588a084e702f41ab8889019a0d74429835b10de243c47c881111c2035c0df82d11ae20efc3f082070e6e2ac402f86a683d302f448780cd039a) (ReplayFast.packedGroup 6 0xd6c0e685ab194a18bc14785d101ae0c3c388870d132e1ccc546836d0e5517460e682bd10790a3e44d85d1109901de0dc83650cde0da41ad8ca50fce21e441d81bf00ee26cc2018ccd13562214443857f1106148c1ff84110b9630e462585630b6e16c416682d50f4213f4695407786d20d9441d813507de21cc44182ed00ed06e6328802f026a23a44008369109606fc1ad8ca506ca2204579828f0936257c06dcb5f0e1a0b3406d8733037117461b789c08907120c6aa452d8ede1e8c62f45078c220c0c52c842489bf16341228cad0c2215e215ec11305790ed6306866c80ef0dbc03b43719bb22fea097c4b9192e2a4c6ec812e84630c0c33c4077926a2544555402180b201dc444823100410af61b784ce8043016403b888900420d6c5ae8ca4832307ac10a402180b201dc4448191039a00bc47c881105060db41ad8ca505ce0dc41b982bd09c21c6c5af895f15b60b5438886a90dba265c35281831246008215ec88905ce243c15e88a1039a00bc4838135076a131430988fb1a810ed64448a85189d0af60e6843e83232224118888906b632945ae835b194a06441b983710ca2126c44488f91022036e17381cd12be2b6c38889970a3e139406d423181ae06461b4885280ef0d9402c4021804201da06ac2210ef102ce1f3805d01a90166059866f09be02cc1da8231032204d420189b30c361b1c2bf862f00b20af441c886910da21ac42b852307fe035c20885cb1872318c2b18541186a1e8a208c62f08210af60e682d119861cd437482bc80b318bc30d89b30ca20bdc02c8e1b159a34041288615035a224c4a68d190b4e143c33244df816626ac1dac02f10ce02cc33785d0816708c40c883b5121e214c0df886f11c223e440880b31112035c1688cc31ae225f43f087330e6a1cdc10389150d321ba44cb813b02822484491810d126216cc3e440b3805e241c317890f037e238447c8813102204d417b835717aa329470d831b040a387c11380af122a0b442dc8cc301661cc439b826d04e21bf44cb82911242248c0388930876b064442981bf10de00bc483823108c218bc66187330e6a1cdc34c86e9132e0ed444480d712fa24546e4813b080a2a821dac02f120e18bc230886f10260bdc30a87f7122a089c2998e1b06350af65818c46846308c428381bf0d660af41da84df10b221cc1688d7112fa081444e82c9168e14b226fc6b3037e137c43487f110ad137e0df866f0c5e0b446618737132e147c28e8c4709c213ec2e5864f134a1dea1dac66f0c5e303430d8357136615fc1da88591136227c44e82d10a460ffc26f8c4a876b32941b782ed076a267443443b5994a0dbc16883b51a16242a15ec2bd0d6719bc017813507de219c2e8c02f13661b3c4814507846219bc0c8802f026a212c41c883d05a207341f7884d02260ed41ab883b1986133c39b89a5132e1ca21dac3b5194910761728ad487df12e450a858f1bb2292a118c1910ca2204447c88e110de228442983ef1112035c66187330d32354439b89970e6a06fc28f892309ca08c21f7c2d1037e22841f7890f076a336a1f7ccc30e6a1ba4415862f005e241c230849b19861cdc4cb87330d321cd40df88a111c223e44088651026a147c49184e109ca08c4063875707de0fcc5e786150fa214bc20e87fa84631474168814102762e2c06d805d0216141c1bb87770eea19fc39d823104de1744359482b8fee2452414c2e5189d209e0898c4e8fe3044c3f7c2e518a11fae333856b0cd11bd63868733152906460c883670c5e19bc1ae8ca5005e26cc6068ccd0afe1bd4433886b10da13d44d585230c9e21a42d783ff1872172c208cc150cca0db420846f5999a15fc3378c0d0c5e00bc37a84f50c9e16bc1688c0319851cb637485f88deb240c4408905041e250c67546cf84e6330a1e7c3cf079a353446e4191832221bc1b388890dea2454107835d0d9e329237ac62f11c223e40bc8cc30e6e265c1ae8ca50dea16cc2dd81cd005e147428f84cb0d061dcc27646f5805e241c1b3888919861cd43748731125a073416884f5026a1bd4262872c8f93243c47088f91502017c69f85f5142e175448c472d96be24fc063820503a6288455a85570afe17e237ac4611b9224642c285f8832300bc31781910cde0d9c37a886710b2215c27a835d194a0dbc3e487eb0e591f2601788670b1e285425c872d90d2073439646f5805e06440bc86f5105614b2367c6cf127d14b6317866f0c9e16bc1688c99039a1cd4374852c8deb064437a835d194a13d43e447eb8972118447947c9839a19bc317864f06de16bc1688be7188d1bd6017819106ce22043ad86f512051dee2d787ee8eb719bc4d9419190de22841b381911111180e107893c832319443a0860303ca042c087820703220b440e688e11022126c72e8c1f0fc2132c6d7474186de1672396c113099d1bd6107893d0d9f1c343998cc28d0b083c6654653843634f2301cc49123d15ae27d85cb148110fe21f893a899f31241dc41dd8426077219ec241074a0cf2239c3e50d0910263ad847e871f11cc3c0406580ca0884021402f80460e3c0e6802f07721cdc4cb86530e661a643988933125a1cbc4aa88e511fa2054267885506ce222c06e8ad714c6034c56c8a9f02822d9c17186030c0a0ba401288a3021229fc4988339045e091448d85cd0812))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c4a08a1d1366244c1f183a906c229a2303c8c90de6221c03989190f9a33344fe857f0b5e20044368cd10bf21ebc3c786070fe92006379888711ea237440685c506d2244c40088509057379428f41038d26040c4d141bb996e390c28084eb0a3a38ec0db8be1037617da1d4c5b906c221b212bc2231be50746705814b13c5026e04d8918820707745b4409b8de6095c482809b1066040c01783631191026e41587f11056095c482887b0b1e244c1f1857f018e2a6c3af86e5082a015c3ae87830dd225043ac898514c204d43798887101e026c48d8695182627f40a885af0bf22a9453485ef058e08141ad8361053217042e385cb04be36fc22586670cca2fe42858aed14ee0ea204dc9050de6221c47a880d0ca2008c04d85011c860d4c522851d193e13a445a8b6516fe074243dc61b10571f3412b8905106600bc33a88c88f9b19d4337807284af24643e6890d097220ac45a8257119231e40ab890c84af243406380851236095c07a88510de6221c4af870d0e662e846f0836f113d1f3648c86f3110e20ac45a82e7018e21ec42887cd112319d4446895d106522363798887038210fc187889f0e2229cc4cb813b0a3a042427d850113c6246c1cc8af090f703d4419883d86c61ef2415c82b10660d4c3de482b9232085c1a98072852b0a5401c822c900b118425d849286970b9c1a5480189d203843b08ab70ec61cc43c0896f15062e844c48d1b0542066c05547f98c4e269a3fac9b312251a3e02d868e86e30dc464b47f195122432208c41111791f4633a89188d3713a434d46f392321f44482835f0de51f461af87cd9192021448d821704ad1ef615488c88ef7246c04288c88de72324042891b0cde26cc464802f1066021448d8c13097a243422b836710a213a40e3891307c6264c23b4407860208f44ca8df0864b047c1818e5b1be10c46339866885530214010891a84af0084419413d8382101a065c0cb12e9028623384af0a1201ca04ec11301ba0b943ac8763129e29844b7868b1aee0c945728311027a04ec33b82a9013a02241ff86f3014108ae1f9822b04ae156a33ec627068e28fc0b181650ff10bf636689571995056617e80ef02b1196e31b8cf30ccd13562d5830c83ef07dc6e8448f8cfa2172219c5bd052210cc2a44483805e00844848911135624721c5c6510eea1dec4628b2f11922a0441187f50c2e0e2c463852f166216fc2418a0d18b60fcc245848f17c61ef424688a4871719443bd8a810c2e231441181370e3e1a2c4b7838b071b0c3418a82e701ae1354452438b965e232432888230fe622fc102820b0f9a223c17280bd02260e341c58325027e196a3e6c2451af609823b2c61308aa1d9419c47c9897a29ac3098aa68f4f189c5dc44db89b6321a3c2c66f0ee90bbe1b682ee8ef712e43ba413f80be072c09f477981ae35420cec50302c612944b9819c8cfb170433e47778226298454e8c5d1bce12923bac09b119912365e6888e84ff09fc461821700e509fe039875b118e01cc1f1866f182612f44628457091a11dc606827f0eb112362748b9a84ff11bc246420384fe080a0cac389068e065432c47578b9a1e9a395c2e712c51ca6677855a8d670bdc4ad467997422062266c02110690616304860b0c622e9c63285c3092e06142ad448d94c219bc46188c90aa613ec688444f810a24240178836842f12fc6094185891a061410b885d0436231c2668877018e081418a870f1282232c2c6844e891b1234465465b996208e2246c4cd10ee061410b80c7040a0c54387894110ba086c4638d850652113a0c2c8cb007a1e940c2822306b6229446384cd10ee081424680c7099a21dc10283150e2229cc076884101d6208c05c82510b1a232432d84b9118a2d2c33c448d891a186a33ccd51111d123606383150e122614076884101d6208c3f988bb11b62dfc0e08b06830b232c266803d0f4a03b4116836b0b1e123431a80c7099a21dc10283150e22265c539896f01da21040758823017202ec05b86790c9e236c3378137030a2314568888e8cf3153c30a448d891a192c30c42a7870e0d14153865688f725bc23d41858382354428e88c509f6061232dcc13119a055c59346558c5e01ca312c421085217222e8c4b918d513360778d148823279454d41bb8caa196c1508784826f140424d878b0ede2a047218b2f0a3a23240dd81cb082204dc25044118fb61e5c3f988bb0bfa180426686550b962f8421784350822150c463858d15bd10462bf85871c7a15d209bc5010f16147459788c9039606ec721849b15021f6c3a787f31176044c09b888f09be0db43128411085e14bc20a8587118d10463ed874f0cb618942e5842f0aea15fc20a438f847a272a1bec08510de19d442e428f8b0e071c274838f0a3d08761218df4837308ac10e83d883330bdc6644177834204c206dc46508c605da056c1990f8101de705807280b318ec1be87cc80430084337865100b20ec409a81b906d201dc14789b3080633344d581e3039a15fc1ad8ca505ce036c20880d7015a13841878a470e2102b633789fd0b8e0a4c14b829908962b6c02b825f015a014c1208a77169a3052208c66f109e214472285230822172c61c8c630ac615046cd87a281b70b9c0e6880511da213406b80db061d0fbe11182c8851f008402c81b90cde0da403b813507de) (q (ReplayFast.packedGroup 6 0xf520cec00b07b5063e005842482f7002c213415380160f6204bc00b083d024e0058aee8123002c53b408b8016286202ac00b08a5014e005809680a3002c4ec404f8232049c58940458a0a063c28c401581ae3062009c1271c69002e009800b002a204c0a9801d07521e94022805118f21d42022c813002a004c0058153003a0ea43d282010b1e1db4029817b063a024c048808b00aa011432885d3165e1e2464389bd043a21fa022c2011026185c00a80130016054c00e83a90f4a014c2c7876d0a4615fc0bd8751009e1134208878902262fac1ff87eb183608d4119877706da0e4c361874506c63294586877100ba07046a8819d01920112027c04f0c6e18e4215444d9026080400a80130016054c00e83a90f4a163c3b6821d002a002c0098751089a204c100808b012602444de858f0eda21fc029444d802a002c00988130402163c3b6808b012602444de83e302a6130c30b801d07521e9402985230afe05ec02785cb1c0e06642158ca50c6e0bb4333836d089a2aa463f878d0ac22ff2226c81304020054009800b02a600741d487a50b1e1db410ec5b906c21d320a9c0150016004c409820100a6163c3b685230afe024c048808b02a612f425f86170f1226f459783ff07c61a5422b86eb0ea1054e40980150016004c0288c130ea1014600a800b0026014c048805500a2194459781530f1108062268a1d1025014e409809300aa014c2c6874f0af2169c2f38201089906ae2af81aa8137087404d41f783ee026a44bc897013522562af8b4c9127157c6b343cf8abe0f3a26fc4df01350dee1bd809a829f053c04d46918d22026a0a4c14901352246690809a911b28f404d48878abe224a340c681013521ee656809a90db34fc04d4865936a026a311c62301352146503809a909337dc04d43298652026a1d5c55f075504862af8120907b2f4c04d483398b6026a40bce150135203e4bf809a901b371404d480b91de026a403cdcd01352006707809a848f091c04d44f789ee026a3facdc901351fc6709809a8fdb284c04d47e99ba2026a3efc86501351f46533809a83e307c404d47cd9706026a3e4cc0f01351ef656e809a8183030404d44038806026a3d9c8cf01351dee598809a8ebf283404d474f9842026a38ac9ff01351bce606809a8493092404d469f8e2a026a31dca550135090e121809a847f08fc04d45e38bc6026a2efc5df013515ce2b9809a8a6f14dc04d4245848a026a2c4c5890135162e2c5809a8b1b163404d45e58abe1792125c55f049515f62be809a8af715ec04d45778aee026a2bcc579013515d62ba809a8bd3157c2f4456d8ada026a29dc55f0a7514d629a809a8a5f14bc04d45918abe1642202c55f0809013e21184211026024c00a800b0026013c3d280850ea20ea43ef844d0b1a17943178c13097a1fd2226c813002a004c00587a5010a33343a843a9802a002c00982bf810a00843a842019796204a027c4210122013c28788071026108c04982010ce60ea42f2862f0cc90806409809300aa014c40b85e7165e3084407404f90260afc33983a9009e1f7c25e820087533034409404f90260afc33989b31016161c00a8013001626ac3d983e300a6013c04d852307522aa42a385b9040a26fc3a643a9802a002c0098813057e19cc4d9880b13561ecc3ca89611a461a7a15fc813002a002c009842101220154028851102a62fec25e87b3057e19d400a800b0026204c4d9880b020e1a7a100cc79102506661c9863b0ccd05ee3f680150016004c0cc817b0ea20e646cf417b90261134100862703320ea43f482e70fda014c00a800b00a2004c33a89ab0676201c1b68501144e1f6c3ec896f0e4e265c1a3851d0de605ec34f46f3861e1fa2226c7ed03320ea43f4820105ce0054009800b0f6611343ef881300a6015400a800b00261f244038ae90d3f0d8c3b8444d8fda014402983a90fd2080400a801300161ecc19d836d06721844313805517121c244c2869e83331fb40cc86511c99066600a800b00261d44409862f0016005400987ed03321fa43d2866f08991bae3468c4518c5113640987ed1366202c02a8c0d01360144029833b06da080400a800b002600843ef895d0f9211343d988070e9e31ba34fc6570b9615f459a809a889b013c028873912de0ee463b895e88230154028898f0972204a1d4c7ed001626dc67e42018fda024c048808b00a601442268200856b083c20842a98c5e0e643388668813724641d489050de6221c15a8913055220cc04d84e111ba20343e687f108ae0d642c383e308ee2f443b1875f0e7225bc4a08ca70dd60094105886d0cf61a7c030847506c223221d4c3a912311bae4b1820f0b721baa1d4c2a90c0e20ca15ac919055220cc3e689b285531ef43e887bd0552241448c89ab121a20f442886f3110e035c1a988b505ce2232154c83d10a20704379888701ae026c27082b48137246404d86750cde1dea04dc6f3110e0ea4419809b1232200448282a911920d8c42880d706a622d4173889110911a9e04a86a690031bcc44383a91066037448c802f11920d4c45a8b890e2225845b3870f12821c1401788c90de6221c06e88f511ba20344d98a1d122615fc1f189c519821054012820b17511fd63378d02875324641d489050c0f1f344ae43a98de6221c48c86070f9a1fc41b188511b5a) (ReplayFast.packedGroup 6 0x5f43bf895514c223e40818447088a065c25c88ed093e18040c241978c3215fc07e85230b1e23c20c2cc4d01f905f65ca818502fa0b9c652835d06a6211c0e388be830b111c28a84e111f21124222871112de1c142c2852d11da331c2e8417d888e14545ca88f902fa04dc478417d830a211c0be830e830b0d74455872b06d2218a09bc9b3020719d433780ca81fb1114224856281db12e40f840cb819604dc042891d00e6113c41b80ed020624445408691093a03f448b85890a5e1dec2df864f09161d7a07ec1cd01fa0da436788708207021424d848281db04dc04280cb123a01cc2278837039a03b442a80d70276118425c86430206065c0e882bf04f218540c2843b0ae602dc25884fb0a3a1e2c3e6896f1276228a13cc461017210ea0e8c64b11f5065e042891d089e12e432184610b1214bc3bb81970ea223ec1f986470ebd065e0428837039a24742278303060e02e44518ca51936282c1b784e11cba21c209dc085123a20dc0e6891101fb215406b843f0806228a076c137010a24740658073089e20dc27a80ed193603f409d89170d9e0da466a413b8b1214bc1f98a810aea1dec2d0875e81fb0214227891d09ea326c3218911106e073407e82bf08ca125c2498617150204ec0cb83691bd221c43678916832f02141838303194a0af4451413b884210a41fc852f0ef503f627a8c9b15020ca2076c085123a0734063864301fa03b43a88537020612241b4887119ae1eec4fd4103810a24740e68849116e329445182bd06de24441dc84b90e661cdc34c88fe8197040c09b8073010a20dc0e6844f08de247447288fd080a161406582d1198620ac3f087310e661cd439b878f0e921ba44cb8ceb0bf214742dd85b309f6132c3a98bfb0e7a24441f68c6c8197021448e8585106e113c0e6846f11ca23f466a80cb10560efc39a87370dd2265c2fc85f70a3a10d42e684cb06b61a0c652877316be035c27640cb880a021441b81cd123a113c16a82cd0196245c2c78a0b07de144c1b4852107ba370442a84c906b63294173813b122212e426d413b81ae16141ff8c4f1a9a318c08887490b9a33945db40cb859a0b542c28405106e0734472881511fa14f4291813b0416084c0c2891107fe285c13c81970efe1e2c3c08a6118ba25bc3c787690bd6032c0e842798a4616c42e68c38830b0c9c643413b8b0a04ec2d88b690b9a35fa09dc523059a0b542c281cd11ca20540c2885509ea04ec0638c9b12220ffc0cb877f0f0225543c78976832f147428f84fd085e10d463f413b859a0b540e683150e221c3c3868a73132e2504399813b0a3a147c5468197099609e45db4185859a0b540e680d714120c543888a73132e19dc28f892309ca2eda081c137010a040c5478916820704dc0428073106e02142418103194a0d7442a897d06b621c2081c3ff0b060734472881511fa0b9c51d887106d2215406b895f16be313c38487110e1e0b541668111021a29844cb89410ed2248c081415793562c9a09bc8cd119601cc3ba81570c6a329409b8185118e1cac387894119d60e2a0a4c38502910e2e0f8838b0de5061631986311b82061209bc07311961dd40ab8635194a343409b4157919a232c03987751046055c65282e70c4e04dc27a892508c212e451486951526031c463830f0e12123455e88b6924b208c46289251526231c1b4885d128e1caa492c8c507162cbc3794137919a208c42080d7124a12e409b89291189249641180d705ce233454988c7061e1c244a188c508c224924a1c0d705ce0c3c38889970382349a492c8cd0c4e2af40f8448d8c4e223c2468385118a11846be415780e6232c3ba88cd1046249417f888f06ba210406b813702ae253209bc4b9118a04dc3458d50924b0d744a18841124a25361ad885c924b01cc41180d711961dd4466815709722314597813712de260418a852f1249055e0398823119a232c3ba8a93118e083c4a681571189253606b8315128f25bc09b4943919a232c03987751046115423088c506ba210406b8501038230740898929911e2cbc2014925841e231a3a7c67307320f22060c9a101821d3a48dc2dd05ae014a473c44d048229e44f147ff8a4616143ab88e70ac61d4c15587fe9233047c512491380d237c2486c1fd053524161818da491eb0bec10c831a8e27077c389433385ee278c36a844d01260ccc0aa48ef85fe0332475c53303392376297861491ab059c0bf41b988ca06e44cf48d185ee295a467c6eb006d1f4612287f508ca1f4233ec2f30cf9121e32583c88903184c2408487117a057c03488c98126022a45ec613089a077c1ca808a916f14dc45b46b99ada1ae411c810b171d22de1808614916b101465c48a981260f221e1c3c31976014244fc9e7102f048c02948139b661e6a080c03d02011fc61ff8ae51a122aa23f6c05f08251fae25c8c971bb2263a3e5ca6112aa2ef23dac2df15d91dde23086148a871f0408486d483a3344c2a1400b8016074203bc00b00ed06e600581b88ee3002c6ff46eb801629b2283c00b0a0d1a560058a868d03002c340455f8016340228cc00b0f69114e0058816889b002c705442b80163802213c00b0fe1109600587ec883f002c70d441180162dc21edc00b19fd0f660058af483ab002c0ea43d580162f8a124c00b04910ea60058b96843b002c3e542018016))) (q (q (ReplayFast.packedGroup 6 0x11940a941c385060daa08ac45f022a12820dac2d9089904ee117831f160a15ea050c35706be2292002c67511b603bc445837f076607c4438836910aa071c09d84050142228c0028911116a263c4b68837021213ec64a8014800b228c0e3858707fe0014384871114c2255438289970d9a103428f822f07ba13843b28490800b03bc44588e5102a148c15983ff038e001405585030a3a1dfc3c58a610d4606d2002c3ff0a46071c2c382d5038620ac625872f09d613942e6895508a203f46b5800503b90ace1668b2281431014077888b038e14f44728815063a028448883ff0abe0acc1a782d5059a02aa2afc5230b0e1c24388870f0e1a2554539870512821ccc4938d49181611d4241869d0ef2018458640a19496263c4b680a10c3104ee077888b11b621540e383b30fbe100c41b88a301ae04ec49d8461132107c6077888b0fee16e43d7878f0d0a07c21d9c61701950dfe46d844f0cea01ca15dc45707fe355a0acc2451a7104be12287f5085e162c3e8880d035a119415b891b0f7a33ea077c3b3106e04bc34983b1005e24240ac89170d6603fc07782bb057d056648e83b3106e1a4c0178909025e0dfc5668ce30abe1a541b2887105ee05642c382d10b7212e42fc8c0512221eb41b683ff12aa356c19a437f825e0d9443883b3106e1a4c017890901fe03bc15f875506da0dfa34ac12f06ce100c48e43d981262be41ec412f876620dc34a890906be2334451835706ce22e442a836f05da2aac397894f126a2444097891c8d2b0ecc41b802f0d270d7c46643e595521bca1d9c91d07660d9443843b386be23341d989170d2624241f183e515121bcc48885810a460ffc6ea469387660d941af8871119a24741f2895c87670ecc2c7891c8767040c113869312120ecc46889f70ea11a4e081822701f60c6c30882fb14b21d421d9c8a306be0ecc466433381d2047c1994129823e039c72d812900a51a3e34188c88d1303c407387508d070c0418187508cfb109408f883c8c43241c4d9862106be230a33bca33131a2cd2310c903010a0d9443387f70f721edc39c899706ca219c48482d10c42194e0e383bb0a3a12743fe464b8fee30041dd46478e4217aa320c16502ce170a1b9c3731811029e05380528c430d9c4254619824a144224cc4dd0a210f9648b85870b721fdc1b387af10aa1e3c30c890901f612fc32584930932184c1f2461985a2161c2dc8b3e8c130bdc30a44378e7a11421f2c3dd155a15221bac02110e10ca61ff87050e0e2c3425184a500ba117c28182858cfe11220cfca910652067c04282270b1e032c1c541c585ce038418987090e2225544c2896108f218042e985650f4e27241178a8b0389067e0cf83e51195067e54883e506520a141ba8227033d0dd65488329050a18d4102843706ea24fc011870d0e66088c66983b681fb03f43ff45eb81fa19f20ddc0fd0375027607e809c8ba303f45bb45c381fa24c21aac0fd06a907a607e81e8836b03f40da40ab81fa02aa2b8c0fd0ae10f4e07e83d28ae703f46af456981fa344a2aac0fd165514b607e8ba48a2703f4634443181fa10c2276c0fd17c90a7607e829c89b703f45e444d981fa268a1f4c0fd07d1132e07e8682893f03f439d448d81fa1a22245c0fd0d59122607e86a8811303f4044448381fa1a5a228c0fd0ea5112607e8692888f03f4563444581fa2aea21dc0fd129110de01188ae87df35e448343e587de22b41b08363085a0a141948205152218cc31886350c421834114821b012e02bc652890710de222442982e701c20c4c384870f0e4225541f2836d070a228419a8dd3086a08bc48785850ba615a21f2c0fd102223841a3834505e6058c0b3826b04e217b4498806f07ca1a3a21ac86d048a28e4540442f848a203a1f7c22706510ee633a878486530fbc31a8ca5050a2a4431986210c120ee46d88907156a22b447088110ab6225c2168443086e174c1b1885306c20384437832911420e1421787db0cad10be07e82e712de1c9c1898347068a0bcc106816702ca2182194c907065220d41d0c0e107410ee654880850c6618c430483b887df2a4404286330c6218241c5835f0773232c469858f14e90e2e4dc89b311110ca60c2860d11910a1631886331b82182414286450aa90a1631886331b82182414286450ab50a162c5858f0c6208a410d8251044e0a1447b838a850b18c447b820501fa18c43198dc10c16125c0638a910c6a18344708889194a20d43d582e7065202dc19c88a1062a0e14384894f050a04f21c5c6310c663704548860b1006125c25d80eb1cc50ca631886331b82182419487930b8615542c78852865318c43198dc10c12182c2288497065215542ac85c30c82364c4d98d3c865318c43198dc10c16114424b86090b1e194c193cab50ab50a9e26c88c082fb175416585f68207089c11d40e588c2039207ec2a7064e05f4478852301fa25543d6810310fa0d9443187f706be22fa0bec17d0b1e23e20bec8f9199a23f4042817c864f1614153c8f9054e23f415ec66f0de50a9e47c80850de619d445f42798c4e0a9a0cac627032907460c68a368097012c6f14059874601620cbc3a50d4d06160ef87b480ef023c03b40cb999a2874065417d943a22fa081c17d11d2061408188f0830b112422285230b060f8c631410391f2040c4d988f882fb) (ReplayFast.packedGroup 6 0x92610f890f0b1a06d4485800b118a092443485b9049e1e443d887f6849f1a1455488831202391c1d7424980d20234485800b118a0e3c124822100f6010c07b842f1c4e238c44142499216002c4628789120a09440e2884d04921b0411d888284931e244808e47085e2ae20e2c1c502f5087e0bd8219999a243a0e2ce27064906d60bd875b121d05ee00588c5010a24420b7c789085e0b12082c06700d204143c4414d860629ac23482410251050e16b8ace820b0c046f840bb81ee0ef204bc06715fd022e6148dac809f220c458884d121621a4070803985ce341a01ac3e10b7a31fa009c7591b59002e02782050072101400588b5024e38244f1817b13e63294226815d02aa12f4063803d11c220444838bd91bf235043d587871112214c5da83d9017634741b6839705ce13a448e8099002613ec189862709921c243888721130a25841a3865d08fe058c2ec85db07be1362005c04f007205bc08f812300a200d40a6800b1c06022c3d58591143d022e005816f023e013c7018915121e048c02882050072088443785910b7233d411782fc801705bc01a800b0246014408f804f00721d3c045822904360f543c4408b82de048c01a800b007201443a784bf0212013c1028097011607141ff8ae51a122cb204bc03502de047c02782050072391c4858bdf07c6148c2c188830a8e1e544b0876106c6213201ac9ed0069022e5978916806b00d404b81df012605bc0a188bd023e013c1028039121e022c3aa8d410dd608a424a8105122900d6027803500d2096c049861f1a82022a082cd5d120d025e0b7812300a2047c027803902be00f404b809300a6277418c82490e9e1d540da8104812f013c0af803d02de048c028811f0072025c3d58249143d025e0af836302de048c028804f007a047c082821f0432025c1274105809e00f40b7811f13de0412127c44b01062bb2124c7ab043616420b7c9e3089a05ec0ae816f009e278c226817b02aa00f46a08bb5123a0f0c487416f82f612fc0b7417b809e093c0348093067505be4f1844d02aa013c4f1844d02f600e40b78901038b2cbc484417b8ce61d3c12c861a82df013c01e8a1b194a27cc0b7868301de0ce44458251019505be01c81b502f613a4063862702de0ffc2808c2a836b1a245978e2682f70eac42a416f89d2013c01e820500721e244888333017216140e28882809f00e40bd832d036a1044117823d084e0a540ae8155018e0f040278e27121e391c42689b30492242c355879a809f109c0da829502ba05540638411047a08bc196804f007238241ec84bd14f6329448e82471bf60db459a85d30b0a214c3e987d709d224cc373816e885f03ac07c8788884f1044120817b084d10460bd8411085d109e091833114be014a1e0c32d02f600e41e0895d13662cbc4848917057613a41b1885487ab2cbc3a841b5836a239a1e0c039065a0d3e597891c865b05ec0278df10732297a0bdc671076205ec46d891c82f705ec1968241009e11341a783c107872cbc01c43c18cea243a1a7c1271c1a0f62196c3c304be0a560348093009e022a0bdc3c10016013c01c8a7b052a08f4196811f024605340a3805104ce185c260864902f61642196c04f066d0a561e1833b029a097a124c911157e242a0bdc48702f507de26b850e82f70d3c28c404f8c22013c0bd825f04ce239c197832b079205740aa822503ee19242ad424794e2241a0fbc6170b2200e20bdc04f05ee0b8c308803900a210440eb812304aa05540bd8bcb044a15640fb4225807e0f520fbc0c711120b6c48a8d0710dd05ee02881d7009e048c0aa80c70822095416d82f705c6184401c817b01f200fc2ac81f71116245c683887083ef0bdc208822f05b60b1c01c81f7110a215c2e98581157e16e44d441f78822095411782db03ee287448a41f78072174c17f82e308fa148c3d1879b12de1e3c67587e310be216c433862717821adc189845903ba1744554417b8822095411782df05b60c0418182f70c2200e41ea879f0e9a1a3c2ac85d30eda204c23e404f809e094c208404f91ce0c0c1808067009e1d443a78d40809f0c0c180806700722cbc3c4804f097a350201cc24508a600e4311825f00ce01a46a082488073114c01c806904b6201c1244039848a091c047803905ee21ec1998219044a29ac1cc817a8073091c0478245052a21ec53583390732047c01c853703ee179c21485a10b520cb443d8833090234d2196c46d116d00e6122829514d621ec1cc8339023e091c0ef808f08a61bac0bd803d00721f1c19685e70846112a196c1df02be109c2c682450fd2112c3078439092e13020bdc17b033a179c3f44295848e077c046861306060c0414a8127100205541cc803d0cbe063c009429586020c0c308824703be023c12287e9052a0e6419685e702aa00f40bd429586060c04375824703be109c2c6867d08a6200414a8aed0abe057c01e80970895157e0a384c1089610e43e14247884e163422982450492024c308861306060c0440086eb0246049c02987e90136172c2af8247007a057c24387c30981157e09384270b1a05640ed81430016125448e8853194a241c48786270a0213a44d8442f84be239c03488a8876721b433e842f084a203443d8a8100d20b0c4a5437f837e035c5af434f84520fcc394412f825e08f41ff876483e3)) (q (ReplayFast.packedGroup 6 0x241c260845709d2056c0638e528027018c00588cb010a2474014849b00260c0c08f8df100d205540ae80eb0981018e00588cb010a2474180891301e5004e3d58067020a28bc117824500262f641de401380520ffc24d800b11960414678857f00ce008c0318907098205740af81091bf21f2c009885280c700a41ff8cf10afe019c0318a7102aa042403287cb0e8904160338221028600a424d8053024632d40aa80f9098103ce00b8301047a28bc6f8409b848a00a424d8df10122184419d809b102d0196046838f023e051c3d5807b00ca0f7420640238046222203bc0290936019c07c83f30452031412f80a500a637c415b87c303ee013e04883b51be1008e0118085042e222a011c04f02121f9c43c88811112008c445811d110a01dc0488099020901de08e811911022224011888b01e60914201858d185e01da079c885005203cc440411d91022224011875b1115046644088890046222c027811f0f3e0c046f880690232163c5074119809e047c3cf88891102008c44583011be2026408487e710f22214082c02908ae0f8c44687f10a461b2c2d885b7056613f203bc04f1102047c3aa879f00ee052c44480230c3a19bc44540779102019c0af80771112019c014800b14ba35bc039888509be03ce1f185830a460ffc63185cb182901de440804f024604241178241048a014c01483ff15ca1dac37286e70d9a221466386e2809f013c495833b048201dc41d877101e6046203bc029009e20044958105110213a40948069029a046403b80a3066e0c0c3cf811d008608a4093414d820a22040bc8029009e200419d822f018e222419b8611060608942988af70e162212094c14d0252031c08281790052013c400833b045e24ac19b8611060608943cf8af71626220424d84c10e1614c4442414d8252031c0278dc3020a22040bc802910020cec120822f034a05a46f886110c1a0c0c112866d15ee14c444288950ab504a60278dc3020a00a4495849b023205a46f88a4306061e7c033815b02d219bc2604119925605540338118820b013c4958105023328b43cf407780d201dc0aa410580ce0412062c3f30452010a03ec16702c61362027c07d047a0314048804f023222042748029048a222433789b3024f0aec442411d911218bc3378a0113660fd208cc07d047a0314048806902321e7c082c0f902090466062809100d203ac082c15b097e2222074c3430bfe0d22062c085111501f603e89f3120a1e7a03eca23001e0db401d80911a6e013c42b8889097e12d4440403b801601ca014c03b024e27cc0628105023212f425d8029080a09142128a3914de02141eb8907123a222448a809113a234dc4374029823a00ec08c84bb097a04141b680c5024e12dc27d8151060628e40a6824100fa031c0748085120e24744298889144a071c2748ca513121e2c3c0896f0dbe24cc5188183005204a20b4c8810046222a0a8c03b024e046425e89f30f5600ec093811d096e019c00f810509f600ec08c84bb097a0db4062812713e60214483891d144a02446528dfb10a6071c4c4878112661e2c05d8129920e13a440888e1111203843b08ac501c20b9c274896f0e4e1b7c51881830da605941a282890321047601d8119097a031409389f30c261154305846914d60ea41208d5913ce350c44489e110a5046601d811914d6091408e8105025200ec08c88d7024e277c0ec80c70346031427d8151154e119c2888ded08aa350c5b7885282a300ec08c8a6b080a091208cc1050076049c1958a23023104a6082803b024e05745898069023229ac120824500a606c408ec4051545041601d8105097a04a2082c03b04fa049c40088b5020a031419d824114f608c44f988890f56241c4f38853038e13a420287611a661d7427d87830a2d041601d8127100222d419d824114f61844118827d018a27cc0428129097a22243d58915120e2474202806713ce08a469988530a1a142407081c709d2370c0828155044a0c9a082c22900ce0544051804307ba0472062c03b00160314005803b024e27cc08287a500ce05740948a23034609041228053080a01dc330861d119504a60938a7b1002184c2028aa6820b002c01d8a39048a11a42028aa7018b12f4465407d824e11a409480c51a3a06a426e8499144a05d2027c83b01e6396a01dc1b502f605bc01d800f121e085c1fd403b82de0f740da890b02f6002c462803b009e241408286eb04be098c163857f00fa09240668335116205a429086811106083c53e407d809e24140b786eb040200fc03e404f82de013c100803f0dd6091403ec03b036a002c48588c5159a093c441404f848a00ec141816f036a05ec181811f1232071450181fd084205d403e8219120208ec027421981d626ea03ec251043d00ee0b781b502f621a401d8303123224146f882dd03fa01f4128821883fb00341fc407d884610f403e890c807721a40b7817b020a1bac100803b04be34dc48d8091197500ee434835b02de00ec0bd8259084610f40fe829b04aa086212cc1b502de05ec487821707e905a61b687e90b961bc40b487b88493091430882f705fe1fa444188b10b961cac5b686f082df087c0da890b02f6002c462890f0b1a09246f882f706060c0444181050f12093c43482210286014c44f8123109a1b044808e4702dd093e3fb89d519d5) (ReplayFast.packedGroup 6 0x2c3c487834f176a06bc154404386be007e4658013003e20d2011c013106a008c01bc01f1195008e122801306c2010c0258915004601540318a3908c200dc47b85c9087a1104019849106720cd41ec84ad07320e542f3857d0a6e067401e8b18806f015412288331a8219340198041006d018e12280630b42168c3f4406391ee172421e8033067233b44d040339a821f0c01e803280ab091402882d9072e06b419d8611035e04b43f482a91649012e0098043122a008c031835f06c221bc0218835048a2224025833b021221ec3068159194a0b9c02a864f06c60f1412f88530382015c09c405582b20152031c01300862454011836110de0564122883500c62fb443d87550c260c0c6a086eb007a125c02acca5122a138423780550e361c440e08a4680c7004c021891500460d84437835f009705646528399123a024c04c836d122a2224173805500961c2202ac72b1111012e3138721130a0d141a38279032a195c32c826904e205842e584fb09a61d2c2f686310a6a16b2021c2451016162c21a80931c0602a2011c01306c221bc0ac8ca500460d7c444403f8e221c3c4b089411981008e48382e7041e0fbc4ed809e803f0214010891c8027004c437800b1196021448e8029007e081400f82ff12320334701822f048a24542dc82fc803f00fc102801310de002c46582d1010a2474014831d11c2329402182f7060635040118e03003e24542dc8055013633ac01c878d0f2e2984381828d04d609b417e83ff16a6012a02ac3031c0624546a0803d003e0c04375800b11960814408809900c60db402a40638016232c17b802300c6093c40040638016232c17b8023010a2474014849b065e018c48387c31502093c27b88f680c7002c4e888ca8087004c00588cb194a00fc042891d005237c40348043002e047c48283371bf609141b68063122a089c1b54063802e047c6fd8853120a08bc057800d10de0814168881111c214f42dc8581045a2f640aa81b307761cbc398873712aa07d437e878f132e11f414884331242173403885c28087002c465801310de329401f82051c3e380c011891500861eac00f824f10f60db400588cb010a24746f88099102201562dc82d10b0e1fdc3dc87af0e721c0c3c783bb08660a3414881c7037a09ac218404390de380c48a800b1196008c127800b1196021448e875503f608f470180231be200a424d87e90cc6177c43789150b720234465820505a20dac0ec84f113a21fdc48387b901ea1c0c34f829101b601b40c3403f8026002c4658085123a00a424d803f1a8233e402a8043048a241454080650f55010e437800b1196010c042891d1a8237c403482d10052018c3d58067023e008c19b8dfb06da214c0e389391b59018e031891500aa010c2378d410016232c042891d047a101c58b82b1084616941fb8bac80c700a4437800b1196010c042891d1a8237c4034853d00c5019e11d87aa80ab350400588cb010a247448c8e4f0199010e6a08907008624143d5800b1196021448e8cf911de00a424d8df100d2098c540806500aa1642032c53709ee080a02ac0291be201a4477825f0cfa14cc58b83ff056218dc6e585a5025e156c3b583dd0dca3532021c00b1196021448e823d0f56091c48c8325159a0daa01fc0130016232c042891d00aa37c4048809b05ee0bfc01f89070086090444f836a8087019c131833b0b22048c03b403f8016232c042891d0136161401483ff1be21834048806710de11bc22b803f00c6010c1ee806504be0b8415b866d09f61a32032cdf10052126c19784c102b5018e48a85910b7232744fa404380ce00fc021800b1196021448e8df10052026c2c283ff0c22024443782d10ab6110c2d78081113e02546e1810915ca1cb43b5403f8016232c042891d1be20bdc17f8ca50046026c2c28611001e21bc16880c71bf200fc01c8853122a156c2d78b3e80ab00a424d80131502019c437800b11960154122886d0e2a097c48a857f014a018c210806508de0fd405d80430046031c15a40658b72019c007800b1196091c1de804300460f7410789d70fed018e0338055048a097c052800b1196021448e802909362a0427b800f0022018c483824707e1018e02a802909362a04436891500ce1c542bf801310de16e400588cb05a2274459f840a80ab00a424d801310de002c46583ff00aa11bc26080630366076442984e90176147c0118781126636b2031c067001e002c465802902be057407b8df90212008c429808b15c9015600588cb0b0a00a41ff808d0132019c00782d1010a247440888e1120e091c1de8023049e245403b80c5045e028c03c815510a604240e387cb0e5e1dfc3d683bb0a3a248c49085f902fa066c027c5b309b1004e03180650f56004c033822102861dc442981b30016232c014804f122a02ec0118055120e29246d6405580ce002c4658063010a247453883f3018a01ec6f8861104ad013e29e80670442050c009800b1196021448e8029012e0b1c02a82dd009e026c2c085cb07fe148c625409780ce088412f80970b220912032c01300c6002c4658085123a0034181811f12320cf46f88a030ee201a416e80a300ca29c423289bb02ea10842148639050203cc1fc8a5a81e7088c13389ad05350196014849b0016232c042891d00260c0c6f8811f067a1dc442980690366)))) (q (q (q (ReplayFast.packedGroup 6 0x2204032888480ab19cc4d98047103a31ec4408673110a04bc25e888300ca1bca023c04718f204c2023c1310ce618f409886730de6161c0a182c70a46051c44084b911060ffc023871d0f42158c65785cb110604c433988790fce01544398113016606cc1e4836d07260c8c17688748167161c0898c1b01662c0427d85030cd60bbc2444063834a0f2202ac6730e9e290c02a4047910604c4339813510f21f9c0a48873032e011c3a78a4300aa018c287414987fe1c143f68beb022608cc11a832881b70ffc3ab8caf01b5051e09881470f2a2584691814586c620ea0a1c1310ce604d44d986f3110a160429181490c5e05140828881098617cc1f18aa90b9631fc3c681430cce06642b0894f10e60db45658874829304c433989b3110a1bcc291858110f21f9c3d687af0f6229844aa878f0e92051c44089ab11062c341ff86cd00be35343ab856305560f8406dc4fd01b5051e0828aa8828b12e433986510c5e04142f985cb187610842148d1906c217220a1c67313d6011c30684ab176904e625c84bd110200bc40e4131804221da096c12d110904be442861d025b19bc4dc8085000904a61ad8032824f08042ac41238f3209ec15c8576823b04741d88b9c823b20ec173884f10a619d4379811986c228ec01941058b7203f2032c3ff0b02148c1f18065057503f61b0803281ef0f3421b83ec81e7298422e874309a236a206dc3ff1b52129422e811109b103362da85bd093d031627f8c56815f06f40e784888153138c23b40a785a617e2052c2e7083609c4314834b068a064c1d640a386c60d9c1ae88a5119621dc0518137118d028e1738a3b013b1634065409b8486097a04bc6750de5024e00f88a0811b189c0a4408b85da0e14313834716c61fe203dc379064501e6377844880cf14cc182861480b3067c46e404b8ac6159c15582368083182c230846505ee0f6c18d80fb0d8e107a019c0410066012c1af8856809721bc033807b10b201e402081350de60d8c1a9883910b6070406b82e7009621c424e82a9061e13ec02c87110c9e265c270851680f701ec1b1883880f701e4435806710de010403d88691356219c040cd230ec625bc56c407b8082035c20e407980ce26cc4374077813a34ea019c03310b9011e1cc83110cd6183431b80470bc90106020881a80db13bc319846311e5019e437837d19a90106437804110e233540334041808221bc042885d1b2212f44f6404190de1634666804106fa21c2033c2bd136621ac2c1852312ba219c0a28a8910d20ffc22b8d5700cb34b463f40598c920104435886f0b5e217c40d803310ba0d4c1b1885b10720b9c06b804b10e22f2c18787090e221c3c530895514e625045548ccb14d2219c10583e1135621a41ff87790ed203f2025cd9113560e8443340418de621ba019c08506e9008e038806f05da17aa00fc01f06be004e00980230096007c0198041007a241c41a805900ca0aa404681f70a1e019c5a484c5139d019e2318bb51a82131447d40658096007c0198041073209040298065034a19c41e44065803e0aa402040598482118402c805312961434449405986c2023411e82410ce221bc1cc82310f0e222458583c90a1207540b9885300b2035c65280390c5e24544f5822907e62ad42f285a70ab501561cc8c708083004c011804b003e00cc1b082410bd2247441a805506c621bc01e8907111208f441a885301ae0d4c65280410072183c2328463122a1eac7018ab5130d0106437888910a620d406b823d0482329413d8627007224540cf803d120e08f41208041078e0194033864f1bd623da033c19f156a141c30a83370a9e0684053826680cb067c2e9857f04a21014597890f0f0e0fcc03f88f70c9e16bc2a58bdd0c2a13ec6994041833e214c41a803d120e174c444822f090e0f2432480410afe0944597890f0f0e0fcc2ad85210c22159419b87a302121a2c00a40418082380c1818615066e154467640418aae157430883f3066e1e1c020406388521792021c353194900f644488350742019a019c023003e010c4448033120e004c01e8335106a0db41cc8391194a24744218b34807b010c019888900260fbc483801f0096008c30883030602350467a88cf0afe00f4049833b0b22380c2ad83630c920f240d081e0807b3504171806d16322454102852307c627a2019c043003e012c0118013106a015419d803d066a0c0c1808d4100c604b44678033090e13d40f040638606184c19d8177090e0d8c020c4c500c500f641a80551112023404c833b08de20d440888e100ee245429185831a720cd465282e30c260c0c6a081311a6e2c6401e804110de081449b80330956138424388f70e360aa40d9859301ae247418989e900ca1c441f0838707121b7446a84d880ef0cd4036c3031a82380c58c406581ae0b9c291820f0b060c4c01886470e1101564448391194a01543ed896f0e4e01941b0886e80cb0e446528399123a024c04c836d10222384032806786c6214a032c2e701ae0b3c2f5406391f636dc249405586da0e6459a891c8097008c009801f00a20e5c021888900960cec09681af121e0aa41a7404b85b621bc16c8051049a095402586110c1a184c17f8d41065e3294202883500aa2474597890f0966131c6cb8a5912290156338836313d6214c44a80d70aae00e448a404b872e) (ReplayFast.packedGroup 6 0x6a4398891f06de069465241a9925a180c3ad88d8834b0b941688c43000f0d740324003800e000c268862d0916132c2738d1a82e70dbc19040338066241a08cc079047100ce04280331b0626ca019c085120e00cc6c181188067240c0b9824f006505ce4838085057a0012019c9030b0e241c010882d1206021400280330b96360c317817f00ca05cc2d7864f09c202140028907038e1bcc6098a890a46391c28f83ff18a61dfa0b9c085000a172c48389030de6304c544852318720ffc7234033834a241c0428005004220b4481862f182a05fc332806509f606c40e386f30066304c5448e4703ee14741ff864f0efe2a5c0b9895500ae259436641a5920e02146c14021810a008400240a381ae028c03241a3949a02ca0d0c5fd0c0a060c1a2806f04da09ac222419d85ce005413c8570820307e469e80b9062e04020cdc6e11101066613682710b85065e29285b50a8901f61a2834704d601f20b5c5230b0638120a0c085119503d600287b90f6e1ce44cb865281df02b40e8851c81a3174c43f407380d202dc6a5401381ea0192002c91d000a15fc07780cb1115001648e80731212001425f84b9106e2444009811301de222c068806503821fba068c01301a20d740e68ac3117100160a0883702d601cc484891d01de222c00982e5032e00146618731125a24ec1868603018e081448b81d310a20b246e04005923a1a440c98005122d065e48e81970026050441b80ef11160b942918a3b0332050441b80ef111605ac009893b0e1a1ccc5468709039a01cc48482e5087e20a44888461063e32320ccc0ef1116035c0c5c17f00c905ae48e88db02d5050648e8a93122e24740398909000a257206dc18b0f8101ce06d8837028201ca0cbca93122d05ae30e891c82832474077888b00260b9433a8a8912220d8c5748064820b0d8c03240db81b6245c01788cd1b62247206dc0ef1116037406d870f128200bc466891d0cea04141f240db81de222c49d80128077072c65181408027228c009803b106d004e077888b026a066403280d70026036c22780fd1199004e0cb8917114603bc00980050de6222c127803902d5036e45180ef0026065c48b800513562444445819900ca035c0e086f30a46032c2bf88e5102a03f409488cd1172257c1bf87090e220b545308955132e248c06d4199832e245c45180ef00260014379888b06c62334127817e832f228c077888b026e004a0b5c8cd06a622e20aac1510be20a7c15087be82730bec6dc411d8e42253c173836f064208e40438155054a05ac315834480cb214c08e8841010a215415e811d1082021442a80211032085c09c884f023a2104042885500422064425866f15120194426411d827204741a9883e827336c42c78841010a333442a411783da0f4c10a407b822e01ea03bc13904c9006e22b80768023006c00840d1814605fa00ec45b01a211e2008c01900220afc00e41238506048a0cac2830c4900ce48d803281ab0354019419390ca00ca0c8cd370065063614189d281070a0c04141878b8200ca0bfc369006505ee2e3803282ef0a0c11641758b8a00ca0b9c297006505be16e803281930b0c2f240b585ea0594064845f016a1dbc2514161812a075c215415b89761184635896711f60802004c20b042600220a8c2ab055a1efa056c19b015900a6014888e816f057405b815e823318844404091906a05bc41b862f0cde33344d986f30afe20c408c882302b620840b083a5012219942e588950bca193c211842902a205d44d5882d09f205cc1b3881c82eb148c41783ff18c6150461c409182de20dc0b083a701220db441a866f0de626cc41881190c5e05d436381f70a1e193c2108625110e0a4c14c844b06d20a9c0f183030f8e00720bac4fb106e19bc3798119104626ac4168173103a0d9c1e88819038e1b220b9c24f0d8200cc1b4881882c320d40b788370cde1bcc4d988310232208c2918ccd0afe304c60a8b0b02c213ec40e824f006605cc0478095032e12ac6e141738b9620dc337862f112a1794327842308520da427084f90a2a26ac3bf856f105d056e1d182ff144a0e7c1ae815b1615054641a816f106e19bc37989b310620464411817306da05d440e836506ce00cc139815082eb0b9c186824f0e1a00cc39983690cf105ce41a816f106e19bc37989b3106204644118b0b02c213ec40e82e7061a093c3888033132e0da4673851c82330d4c1af8821103a0b9c08c416f906a0214411867513da36c437988310ba62cbc41784b9105a041443f416988ea0dcc2b982cd0891058617b887b066e33e4317866906ce056e0d7862f0cd2199c2f28895084610a432d864f09f21184287415986ca00ca0aac381129e1c843df82a501d1022604484d90df213940b3862b02fe1b5c36d87210e1a0d2c18a81eb04e905461688cc3150620620a6c5f9054617ba0a5c413194210320a3c537033905163bc80d711bd050e1738ae88273287c125413184fe208a097c5290b3d04b60c6851c8167011c444405585da0e1451f4047808e222c0428055103a26e4544812c80ab011c445808510ee051402a8881008e222c04281070716221202ac0b3097201544d540b38166011c445812d9a8e1bca059c047111602144dc4055952604b2023c66f0de6011c4d9812e808f011c40e805510ee04e425f88831366)) (q (ReplayFast.packedGroup 6 0x320c21d40d98b0e245206ac1b1098903361c2807c81831c343c88c72817b24ec04940b5838a06f402940a1830e0752007c00f06110106483890f194a050c059401b870a189c38487110e1e1c844a08055068e0bcc0cb826b02ca058c0b385690a9216f414383550036016c6b0403f841e03845088a988037122426c80cd177d004e0098804800b006c08e8005008200fc25c8b26807f0104549803f00090106020809d10ed012e4c28a610226140402584a10b9630ca025ca61129e044c28080bd02762b4a020c0050036047409880411526067c25c88c515022cbc2c4852f037215e417c8609045e22944bd888e8083001400d811d00822cbc46284b9007d0106020813104fe001405088c5150202d4025888e816b0bdc12280c08143006c076811c8113074c0f0404b979a0282020c005003604740ab86f2800b236c30d801b023a236c30389ab0c8616342c788c701120c74363804b0166010417b841f0c2a0c6c443853b04a234642d381ad0a1e0012044c58d0b1e231c291857f00360474303882311b626ac462864311761fcc447808902920db438e8d77126a02cc17680a0811307542b581d08097236c30e801b023a12e446283ff0c0e208c291858111761fcc044820f0426082c0c5812901ae229417380b5061e19ec38486ed12aa012a044c01b023a12e446283ff0a46160445d87f30102062c094810d01ae070409e88a50e12017c173895513d2313c2b1875707c204442ea8088810333ac0518c36807f006c08e8b2f118a0dc43f581af03c2108427780e4805312cc0d781e08037036443b846f003600a41dc8a88805300a40f688c70b0e0f8c06c88771046037404085b9041e00fc4f8408181b221dc0f688c7005202040c5401b918a036443b87f3005207b4463801b104611bc083402983da231c06c887708de223c06a88230052041e1dc86550de60ffc15d8a0502d503560f688c701b221dc06e80d5118a2fcc04e40d581b221dc06e81ed118e11bc06a83b90de6070c083818a81ab07b446380d910ee11bc32183b90c3a1bcc0a981a9095627cc0958337067608c40e88dc305fe09043d281ab112a229401c80d4825711bc06c887703da231c1dc861d0de6054c25589f30352060c0da88a500a604ac01c832b060606443d2415388de036443b83b90c86075400280c9030606d444a84230852229432781710072062a095c1ed118e036443b846f0c860ee4065861d0de6376401c81ef036606d4029812b13e6054c0d884a7091e1854327853b0316108c0b84153800a12dc68e81ab112a03540a9412b83de06cc0da805302560cc425484ab0322185406485390f4907be19b84ab03a907b62c780d9019621da06cc0d903da1bcc1138649112d07b65ce88c7020e04c2064c0050192075206cc0d903da236c4d940d982b2231c2dc8aa90f2e1e544b7896101b232ac54c86051a1d036609880d9173907b60ac81ed0386231a0f6c13103da223c13f877d045e2e74050869b114e35b20f6c13102b2070c463858f1366089c35980c70c922e742ae84e90d360f7420441c38b7203420bcc179038505c60bc84f8810705e404140f182f205c2032c0f100c9076e0ed806483d713d403241e386ce0192073c0e700c90786328851083b319442f340058cca00120eac669000907463338004839f177c00241cd8a1600120e5c5e1000907161ce8004837b0e6c00241b5874a00120d9c3a7000906c628480048353143400241a58bc600120c3c3990009060e1d1800482ff19c4002417b8cde00120bac639000905ce31b800481eb0b4407a40a588320292004c20f00110436010838c816b043405a402f89d200ba0b7c2ed02e502a622c80a882d318fc4ac40d582de035207fc0ff045504ce1528210823b00cc46140bf826602fc59d400185ca0c2c5328000822f115c1738021022e11d40b486a1034e1c443828b0d0796018208bc3ff05ce0084397873114c224b42a98ae512be0c3428182071641040627489c31a62354a058c02101621d6c002401180420044277846309921f744128085000a20d4337809102fe04a4327881f00ca20842d78175038e368c41887310e6e24b43c7899712761354063802d019e125c1ee8923022e1afa008c11d002205ec27981010c9d0476094817f194a01940c38085000a071c01088350cde0244327881f09c22acc6d14101810a001433784cc81c7037c06785c280eb113425d8a71085500be06c81c1030500ae0fc846f048e0402000c0330166069417280010e5e1cc439b8721125a265c4e1835101a60c340d38065040e1b4433d86870dda1d043df802b014a04742aa8235015e147a015c0b3000200cc398892d1386000e2ce8064800300cc05981a505ca247c1b7837706f2000449681a708ea1122000c2d1006602cc0d2837705ca0de423a8449034e1c3c38087090f5e310c24684890d4a01d40428001000608341ac867e80070b941bb837908ea11240d3870f0e021c444b082d11886123424486a500ea1bdc2ca800301c600ac23f400389121bdc2ca81a90862105c13b400186ee0de422486bd05ca0b446218781005e000410381a903de09bc0f98ad31b4e1d0c001851483530a3414585bb0861069e1a880d3034e0c3203ac2e509ce15542d985f50b3616642cb80750df61bfc3a1870d08e10696042800511c2) (ReplayFast.packedGroup 6 0xa3414880df04da09ac0378284802f12ec0188009038a02d402881df00d201b40c6801704be08fc2b68a71017e1b5200bc06d006205dc00b81f90f8a121434f406d801a03e43e2404985ce083c186894501821c24392894f00b61efa015c009120e190c0bf802b00922a0405a8071008a0754226805311ee0f240d788f302ba183c129825d0af100ae4838643001205fc24d802a80c700fc000402b9a86004447988f7008a00ac05a4039825e1e743ab403585da136c0f4403180120d7c059806300120ec4000817f011e0204018809106a6035c01c8ca4806333ac3ca8705079e1604291878d12aa294c3cb896f14c2083c03680ab1356362440f889b014600c41ff83130eae00d43b482e905d6170a055caf303350206059820f010220d2043c0b301260fbc4f8406380e6018a036c20f09d200fc3028a2a80c70024059808f000233ac3c887b10f2a1c143c6800b06a632942d58039025e031c07080cf00c6021c0494063801200042c0852312aa294c03189ed097a01b4723406380021604291895514a616e457189070b2200042c0852300c612ec487806d87fe353c07982090ad1018e004864302fe01b438980b50792075c055846100c502ae708893704cd023e0828008805701a404789071a86243c03a84bb03fe14e4389825f00561852043c9ef113101ce1af80088093002c0ef80728023190c0bf82df00a202d40434009804600440048001009202ac0bd80f50fed02ae3678834809301240088009038e000416880ab023a181c1ab8093194a0dbc32540ab80120b4400085b9002202ac0bd86f30b022cfa055c0d9167d021e0d481d480ef28d403b40498022002400080b30042083c04382d1012201244978a82810f004400480010166083c0e38087023a181c04986f5127902561688c42810f02cc107828e8023078c0118009000202cc01080110122021c40f40118002002405980230022181c0498087839201ee1b780028093008440f4011801202cc08e800113a2008a004c023000200240c580210022024440f40118126056402386070d820472004c0230002062c0ac8129194a0bb41b781c70c8602cc5d78ba1099e2b0408e872f0e621cd402480110c0e253c49686e911c2257c49e80c701be033c10581dd0cf61bb400488f7100a243c03d8095010e0b340a885f4810f08e4055858103cd00260e3836f099e01245d08731125a257c06f80cf127a082c33d86bb158208bc01085930012021c11a811b0a6a073c24d87e880132e84398892d12be037c067820b0cf61bb40ee87350dd21cbc3908009047203a42c0816702c617440f380aa8143019407387aa812b16c42db853f0ba213b431586b680e306940e8405b868a0d1c135813302c601e2022c173039e0742019c76f08f61d9a017c1cf0b59008e00288ca8003008c4638915010a05ec02d80ed110a008441888d91012000430e8607097a032c019890b005e22cc08b858c805f245401188c7004220c43038033005e001a000c023118e245402d82d1010a05ec0768885004220c41728045000e22cc1b783b70e5e253c4ae8000808b008c463805b05a202140bd80ed110a00844188c430089016e0c58023118e02140108831122a05ec017804592ba240a017c023118e02140bd80ed110a00844188a8916ea242a011c0230cea2452011c023122a1bcc07e8195005e240c4d5890b0c8a011444e8b2f01420394287809511290116076888506a622cc1738071106204140e080d7122a00bc48189ab104e242a017c0fd00e22454379802308de04141a98645116600bc44e80450c3a0284072805b112901c648a860700160d4c481889d116603f4082802f89d200ba031c50f03a9008e01186310852108c48a864f020a018c4f7817080c7008c318864f020a10a42118171106203b4442891506a622cc1738023020a0704076888501ae18c421486f31356242c59780cb189e242c0848113113a061c050833b0a1e09540314023819237f4011890309e6193c32189150de626ac6a24023804601c448a835311660414022c4e90c4e03b444282e701c22ba41878359156e242c38486c50f021f4c5448721174601140ce883080e3008c44e80ed110a04141a988b305ce038432180a10c9e13ec270891515d22adc4858781151220c40e0851680b7130c25589e2804703246fe810506a622cc01186430c9e03f42708915005f03b444282e701c223644048ae91386242c38487110e1e2a243908a730dba258441881c1002a00bc59e86d300e201bc30081a1063e03741a082070d5d008e07e835311660e1431380ed110a041417380e1085a236440489c30e121c443908a3f068e008c17982710c8201f4106805b08e503260828107113a032407e83531166043448180ed110a24541c282e511b2202457489c312161c243888a890e421b744188023005d04363198cc4819318cc48a864f09ae032437941078c66041407688850c9e13bc481800b074220c2076c0ed06be231a076c0ed020e22740ac891505a2078c303803307d63982083c15905a2078c0838831037e0efc39a86e903c606fc0ac891505a20214321817b0c3615fc2fc8a051055041e48a81e3020e071c39b89970c0e2abc019410782b20b440f181c707760db44c1811f05ee35643aa876c81db008441840e5830e074206ec38109b6))) (q (q (ReplayFast.packedGroup 6 0x5427480e1005201c4054816901a202441ee847f0ec625bc4e1401581b202cc45082e50006003448388e11022001c65280150b5e0414465836f05a2247c39787310e6a253c390892d0dd224f40698351034e17d410380a50f5205442ee4015800e329406c80b3114202ac102810511960dbc0f2400d82820d7c00c8ca50c4e22841c28003120e02cc1728811015202dc01284e901c200540288505121e00a4038801b001a0204102831300561c442eb85cf12c2265c5d1829c805302dc05580a1040a0f744b48312804b04140a0401b88ce016200cc3530281005628a89af0ff1003e056838301b61472006c00d001d000e00187df002a0064014801b00e2036406480a9016e009405580a100b20344039830700a5006e014846300b2000c2778055043a3294054801b1502228406c803b0136232c117836f108a05ba014c8a100520504038810501660b94470881101b202dc05580a101a201cc01b8593121e0d4c2808ca50c4e0e1467080510fb61f642758727132e38ec03e402980522a04214814101360124017402988520504014804a80ab03e40744053839e16b405480b7013e048a009c1eb0025006e23084bb09de06c400d801312ce1d2c258812501e100ee0bf80d90192000c054803b016e01b41a98105150202742bc80830aea112c1608185039e02d40298afb039a0752025c0b7000600ec06480a90eee00dc1848063009500de00180eb097600da025c891047e076415b8260806f2bf40b080888053000c05484bb08c2006c03c8003015212ec0a78028805f02dc00180a90aea15dc4488a81048601d200dc46302d203b403c818e802b039c001c003000a025c001c01f11c2000c00d803702fe0c2c05480b700da009402c801500e208740178309047e0344035402f89de030c05c874b01aa273a00ac0c9016e027407e80a90156027c1a980d102460052012c0a9016e01b423181f100e2027a00dc0b30033032405480b700da00fc055809100ca01cc231846b01b9005606480a91a3200bc00c400382820d7c41a80851142036406480a90166028c05b8003040a034418a87090096243c3bb808d060e3292001c0850146204406480a9016e0244055806d07ba01c4277801b121e012c0898bcd0d860054001401b88c602a43bb821d194a0e14313808d0f661c243a283fd062a103c012820700be006c02a808b04d61f6c38f86b880371c9439187190fa62eac00d40058162001201bc037106903b631f806681bb0374100400191d60002074cd690001039e1d98000816302c400040e5826e0002071c95b0001037609c800081b3064c00040098012052a068ce030001019e033800080b3016400040cb801203da064c19f000103060048214817f040c00040b78b160002055c897000102a6297800081431d7c000409f8c76000204ec37b0001026e3e4800081232144000408f81fe0002043c121000102063f2800080ff01fc000407994a20002039cdc1000101c655a800080df26cc000406d94b20002032c5bf0001018e10d800080af153400040438b1e000201fc227000100ee00080fb0a5e162c52c8227020623d409340098a7a0006004800101fa00ce0428022805300a4257402b94621f3c3d3401b9ada2dfc08c400180120214011835f0012006c05980011b2e027200dc009010a008c1af8009012600ec06c881111c200042dc80b3041e0b946cb8043106a00fc00d8ca50c6a015c2a4854516d20f841f385210a4e018c015850100ca13941e980e300660452032c0090002083c2dc8e4301821e0a031c81111c2031c5388313060a1c24388870f0eee26144cb86e90376243a02bc09305ca002406c881111c21e343cb87950f2226144b789970f620c4c06381bb0055006e00080091b2e024c172820f0076036440888e10c4e006c5188385018e037c067802b144e01443ed84e509d61c9c022402b88de00240428023121e350c0154051944e26bc7214043800200246cb82e5041e16e418680c1128a1c24388870f0f061ec43ea894f14e62504053814d01de15242a2852d07ce149c021867a807f00240428105004500ee004808500460d7c48380090126014400083e301b2238404280230b7202cc01d820f013e0b9441a8d810f2a1e4401f81db0b96175c2e7870512c2265c3d8840d082a02a405383fd00ae018c260849b08021ac439f85051726127a031c0b702be01940508147047e15f2028c009000216e4068890680930b040ec403b920e04d405983ef102223840048001041e16e404980870e121c44387894f130a29cc4b089410dd22d9c2a2803b02aa0fa42fd852c808b066402a404385e2042c11c813f00f100c62ec86b4802f05d40d881d48013005c07e8008805712ec49b8e1102c2057c028809b0899005e0398031001205fc3798009008602cc04982e5011e00041078017106a035c189870f12821c444cb801f1022051448781c1006200242dc864302fe0cfc015804503aa13ec0d88afb085a04f441480d900ba042c2a2851709ca0f4a015c0010b7200c4004836d016a026406c8048802f00240218009011e00c4059800b013a228418e80b305ce00042dc80310012190c0bf820f013a23844088063120e036401584bb121e005c0388a5f03aa0744226805309f6172c1e48189058e17cc3d687b914c225bc38181150626) (ReplayFast.packedGroup 5 0x3c0e3801705a20324470846f1506161439987350e6e1d2437489970bee17e428f85cd0b761384272845102f21cf40048015001611bc4878d4300ce056a007c00b01260054001800b08de004c48783ff002e02cc4708811001e001400588cb00f6247a007c01105ca1cbc3988a61125a003c1864017800a002c465818b0166238440880930252329400182e5038e0dbc6d18ac10e6208cc496830d127600b406780c080130024001400f801e24ea00ac011106a002e005801480230084006400f96a639a2006c0050045002e019800586be00140728046800b000c002817f020a02cc1a98ca505ce03f400681350b0a002c020890f08de0ffc01c800f0efe1e2c3c18a6112de1d243b480bd061a353c06380df040a0f740658a5b00fe10b43fd400f8006024c17380c90b0a238440880110e3a1edc388800f02fa02f418680df019e081c33f8449014e28145d14011800616141ff80390e0a1c1c5868d4f0ed2009c06584eb12462e8c0db80610d3a1a8424184db059609ac2ea817d046a0abc3dc400b812605fc08280c9002200641e481d10016005c226878b00e2072c4b7864f138623dc4834019812602d400c8717125a02f44e180c7120e12ec38940198006007c05a806900ee0db404980190f7e08bc12f80d100ae02e4728400d81660ec441a80fd020a028c0e08353194a000c059809305ca20d44708811001a20a456d87090216017c02e894f006a07a433f831f040e07d200cc36d0a8602d2005c17f019200440ea83c909f63992002c0050166006c005800311c203f400c89330e4624b436c85d310222284172810501c213a4189801d08fe11e45628b67041a081c1ef86011362011433f85c30a0a1b442d9803102da0a240c04019800616143a387810f5e1f4c00c401b807a001200cc0030ba60314616804d0bee05f42dd85b305a6144c26c852b0259001600f80190166000c2e9881111c2241c4508585165e03f4172890f00260d4c65283850c4e001433b87db0fae16ec2d987270dd2033416985f680330414059881111c220d445080fd000616142e982e50382035c49d882915b61c24388870f021e017c4c289970dd203144918a3302fa013a004c3ff0011003600f81a2800b333c001c003001a001200ac17b00dd003604b8003803e005400688a10006241c06c835f11960d5c168834d194900560f1800d816622841728003120e036400a800d012a232a006c0190166000c48388a105ca005427480d901c200a4038800d02fe32940598003120e038427482e51022270c0208ae7156e1c2400b85fd0e2e1c841b680b50f7e026402d40198006241c05988a105ca)) (q (ReplayFast.packedGroup 3 0x1ccc5308955125a1d243b480230032000a003c00d0016228405982e5000a0b440148006801f0034059800b11420b9400282d100522384408836f123e1cbc3988737129e1c84496899702de0c8c01180270026005c343867b014a1aec057801b001e02b428d4005801a02cc00588a103160404002402998860012001cd4f0005009e1a88004802b02fc00a402581760052011c0d3000900867308004803b000c043801480130024040401b8aaa001200cc005088e000a00bc2350005004e119800280230ffc001400f8022046a002c009000a0472004c015001203ec00580e3179e023c32680e88013000c002800b1196) (ReplayFast.packedGroup 2 0x3000e00940028015007e010c0004007800a000c00a803f00860074000c0010011001600f800d000a0b4400388a1001632941b7802080170d5c001400783c6000a002c1590007002c00f800d001622840598811000a001c652836f001e247c008872f0e62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487461 : (runProg 6 (evenMask 217) (s2487461,get4 s2487461 0) p2487461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3921,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z853 65),Z1791,(R u57 Z2926 57)⟩,⟨⟨(R Z297 u69 69),Z4025,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1075 u69 69),Z2144,Z3323⟩,⟨⟨Z487,Z4132,Z487,Z487⟩,(R u121 Z1276 121),(R u48 Z2388 48),Z3531⟩,⟨(R Z677 u30 30),Z1564,(R u56 Z2648 56),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3944,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z902 84),(R u101 Z1891 101),Z3105⟩,⟨⟨(R Z360 u40 40),(R Z4047 u60 60),(R Z360 u40 40),(R Z360 u40 40)⟩,(R u7 Z1137 7),(R (R Z2193 u44 44) u59 59),Z3353⟩,⟨Z523,(R (R Z1363 u28 28) u59 59),Z2488,Z3589⟩,⟨(R u71 Z736 71),Z1591,(R u101 Z2729 101),Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3965,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z948 84),(R u101 Z1939 101),(R u126 Z3186 126)⟩,⟨⟨(R u65 Z428 65),Z4069,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1174 71),(R (R Z2270 u100 100) u112 112),Z3430⟩,⟨(R (R Z572 u28 28) u44 44),Z1461,Z2560,Z3645⟩,⟨(R u48 Z771 48),(R u94 Z1636 94),(R u126 Z2788 126),Z3839⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4004,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1018 84) u92 92),(R u121 Z2093 121),Z3247⟩,⟨⟨Z459,(R Z4097 u60 60),Z459,Z459⟩,(R Z1232 u120 120),Z2329,Z3463⟩,⟨Z599,(R u126 (R u94 Z1541 94) 126),Z2613,Z3713⟩,⟨(R Z806 u112 112),(R u36 Z1724 36),Z2847,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z871,(R u36 Z1822 36),(R u121 Z2939 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4031 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1082,Z2152,Z3328⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,Z1282,Z2420,Z3563⟩,⟨Z705,Z1569,Z2675,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3949,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z906 84),(R u101 Z1901 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z366 71),Z4052,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),Z2200,Z3384⟩,⟨Z531,(R Z1367 u59 59),(R u57 Z2499 57),Z3609⟩,⟨(R u71 Z745 71),Z1600,(R u101 Z2740 101),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u37 (R u7 Z1974 7) 37),(R u126 (R u94 Z3199 94) 126)⟩,⟨⟨Z441,Z4074,Z441,Z441⟩,Z1184,Z2276,Z3436⟩,⟨Z577,(R Z1471 u30 30),(R Z2567 u58 58),Z3654⟩,⟨Z775,(R Z1657 u92 92),(R Z2802 u120 120),Z3868⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4009,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u121 Z2106 121),(R Z3260 u123 123)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,(R u57 Z1244 57),(R u48 Z2342 48),Z3483⟩,⟨(R Z620 u5 5),(R u126 (R u94 Z1546 94) 126),(R Z2619 u59 59),Z3719⟩,⟨(R u1 Z814 1),Z1729,(R Z2857 u120 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3933 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z327 71),Z4036,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1102 u30 30),(R Z2164 u122 122),Z3335⟩,⟨⟨Z500,Z4146,Z500,Z500⟩,(R (R Z1312 u28 28) u58 58),(R Z2432 u112 112),Z3569⟩,⟨(R u7 Z716 7),Z1580,(R (R Z2694 u100 100) u120 120),Z3778⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,Z928,(R u37 Z1911 37),(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),(R Z2219 u123 123),Z3390⟩,⟨Z541,Z1384,(R u121 Z2519 121),Z3615⟩,⟨(R u71 Z751 71),Z1606,(R u56 Z2754 56),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1000 84),(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨⟨Z447,Z4085,Z447,Z447⟩,(R u56 Z1197 56),(R u37 Z2290 37),Z3445⟩,⟨Z585,Z1499,Z2577,Z3663⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),(R u56 Z2810 56),Z3881⟩⟩,⟨⟨⟨Z264,Z4016,Z264,Z264⟩,Z1032,Z2124,(R u126 Z3294 126)⟩,⟨⟨Z477,Z4120,Z477,Z477⟩,(R u57 Z1251 57),(R u126 Z2365 126),Z3503⟩,⟨(R Z646 u69 69),Z1555,Z2630,Z3733⟩,⟨(R u1 Z825 1),Z1756,(R (R u56 Z2881 56) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z892 84),(R u37 Z1883 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,(R u94 Z1122 94),(R Z2169 u122 122),Z3339⟩,⟨⟨Z514,(R Z4159 u60 60),Z514,Z514⟩,(R u94 Z1331 94),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3575⟩,⟨(R u7 Z723 7),Z1586,(R u37 Z2714 37),Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3961,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u20 20),(R u101 Z1933 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z421 65),Z4064,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1167 71),Z2252,Z3412⟩,⟨(R Z568 u44 44),(R (R Z1391 u92 92) u123 123),(R u121 Z2532 121),Z3619⟩,⟨Z764,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2766 56),Z3832⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,(R u84 Z1009 84),(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z453,Z4091,Z453,Z453⟩,(R u84 Z1213 84),(R u101 Z2313 101),Z3452⟩,⟨(R Z595 u92 92),(R u94 Z1534 94),(R Z2591 u122 122),Z3707⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2817,Z3885⟩⟩,⟨⟨⟨Z284,Z4020,Z284,Z284⟩,Z1060,(R (R Z2140 u44 44) u58 58),Z3317⟩,⟨⟨Z481,(R Z4126 u60 60),Z481,Z481⟩,(R u121 Z1268 121),(R Z2377 u112 112),Z3524⟩,⟨Z652,Z1559,(R Z2644 u123 123),Z3754⟩,⟨(R u65 Z845 65),(R Z1761 u100 100),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3922,(R u1 Z10 1),(R u1 Z10 1)⟩,Z859,(R Z1813 u100 100),(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,Z2145,Z3324⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,(R u121 Z1277 121),(R u48 Z2389 48),Z3534⟩,⟨(R Z678 u30 30),Z1565,(R u36 Z2650 36),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z903 84),(R u101 Z1892 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z362 71),Z4049,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R (R Z2194 u44 44) u59 59),Z3372⟩,⟨Z525,(R (R Z1364 u28 28) u59 59),(R u57 Z2490 57),Z3591⟩,⟨(R u71 Z739 71),Z1592,(R u101 Z2732 101),Z3792⟩⟩,⟨⟨⟨Z87,Z3966,Z87,Z87⟩,(R u84 Z950 84),(R u101 Z1941 101),(R u126 (R u94 Z3188 94) 126)⟩,⟨⟨(R u65 Z430 65),Z4070,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1175 71),(R (R Z2271 u100 100) u112 112),Z3432⟩,⟨Z573,(R Z1468 u30 30),(R Z2562 u58 58),Z3651⟩,⟨Z772,Z1641,(R u126 Z2796 126),Z3854⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R (R u84 Z1020 84) u92 92),(R u121 Z2096 121),Z3252⟩,⟨⟨Z460,(R Z4098 u60 60),Z460,Z460⟩,Z1235,(R u48 Z2330 48),Z3469⟩,⟨Z602,(R u126 (R u94 Z1542 94) 126),(R Z2615 u59 59),Z3715⟩,⟨(R Z807 u112 112),(R u36 Z1726 36),Z2850,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z873,(R u36 Z1828 36),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z319 71),Z4033,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1097 u30 30),Z2154,Z3331⟩,⟨⟨Z496,Z4141,Z496,Z496⟩,Z1288,Z2424,Z3564⟩,⟨(R u7 Z710 7),Z1571,(R u84 Z2677 84),Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3950,(R u1 Z42 1),(R u1 Z42 1)⟩,Z910,(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z368 71),Z4054,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2203,Z3385⟩,⟨Z535,Z1378,(R u57 Z2503 57),Z3610⟩,⟨(R u71 Z746 71),Z1601,(R u101 Z2742 101),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u101 (R u71 Z1988 71) 101),(R u126 (R u94 Z3200 94) 126)⟩,⟨⟨Z443,(R Z4076 u60 60),Z443,Z443⟩,(R u56 Z1186 56),(R u37 Z2278 37),Z3437⟩,⟨Z579,(R Z1472 u30 30),Z2568,Z3656⟩,⟨(R u48 Z776 48),Z1659,Z2806,Z3870⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4011,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1025,(R u121 Z2109 121),(R Z3262 u123 123)⟩,⟨⟨Z470,Z4115,Z470,Z470⟩,(R u57 Z1245 57),(R u48 Z2344 48),Z3488⟩,⟨(R Z621 u5 5),(R u94 Z1547 94),(R Z2620 u59 59),Z3721⟩,⟨(R u1 Z817 1),Z1730,(R u56 Z2863 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3934 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z328 71),Z4037,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1117 94),(R Z2166 u122 122),Z3336⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,(R (R Z1313 u30 30) u58 58),(R u48 Z2439 48),Z3570⟩,⟨(R u7 Z719 7),Z1583,Z2700,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u37 Z1912 37),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u1 Z398 1),Z4059,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R Z2220 u123 123),Z3395⟩,⟨Z545,(R Z1388 u92 92),(R u121 Z2523 121),Z3616⟩,⟨Z758,Z1614,(R u56 Z2757 56),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3977 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1002 84),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3231⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,(R u56 Z1198 56),(R u37 Z2291 37),Z3446⟩,⟨Z590,(R u126 (R u94 Z1530 94) 126),Z2583,Z3665⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R u56 Z2811 56),Z3882⟩⟩,⟨⟨⟨Z267,Z4017,Z267,Z267⟩,Z1041,Z2126,Z3297⟩,⟨⟨Z478,Z4121,Z478,Z478⟩,(R u57 Z1253 57),(R u126 Z2372 126),Z3505⟩,⟨(R Z647 u69 69),Z1556,Z2632,Z3746⟩,⟨(R u1 Z830 1),Z1758,(R u56 (R Z2882 u40 40) 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3941,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z894 84),(R u37 Z1885 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1125,Z2170,Z3341⟩,⟨⟨Z515,Z4161,Z515,Z515⟩,(R (R Z1338 u92 92) u122 122),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3577⟩,⟨(R u7 Z725 7),Z1588,(R u37 Z2716 37),Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3962,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z944 84),(R u101 Z1936 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z422 65),Z4065,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),Z2253,Z3424⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1392 u92 92) u123 123),Z2537,Z3620⟩,⟨(R u48 Z765 48),(R (R Z1630 u30 30) u64 64),(R u56 Z2769 56),Z3833⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4001,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u84 Z1012 84),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z454,Z4092,Z454,Z454⟩,(R u84 Z1219 84),(R u101 Z2316 101),Z3454⟩,⟨(R Z596 u92 92),(R u126 (R u94 Z1535 94) 126),(R Z2592 u122 122),Z3708⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2824,Z3886⟩⟩,⟨⟨⟨Z285,Z4021,Z285,Z285⟩,(R Z1070 u69 69),(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨⟨Z482,(R Z4127 u60 60),Z482,Z482⟩,(R u121 Z1270 121),Z2382,Z3527⟩,⟨Z653,Z1560,(R Z2645 u123 123),Z3756⟩,⟨(R u65 Z847 65),(R Z1762 u100 100),(R u57 Z2923 57),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R Z1814 u100 100),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z304 7),Z4028,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1077,Z2147,Z3325⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u121 Z1279 121),(R u48 Z2392 48),Z3540⟩,⟨(R u94 Z694 94),Z1566,(R u56 (R u36 Z2653 36) 56),Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z904 84),(R u101 Z1898 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z363 71),Z4050,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1141 7),(R (R Z2195 u44 44) u59 59),Z3373⟩,⟨Z526,(R (R Z1365 u28 28) u59 59),(R u57 Z2493 57),Z3593⟩,⟨(R u71 Z740 71),Z1597,(R u101 Z2736 101),Z3803⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u84 Z952 84),(R u37 (R u7 Z1971 7) 37),(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨Z436,Z4071,Z436,Z436⟩,Z1177,(R (R Z2274 u100 100) u112 112),Z3433⟩,⟨Z574,(R Z1469 u30 30),(R Z2563 u58 58),Z3652⟩,⟨(R u48 Z773 48),(R u94 Z1647 94),(R u126 Z2797 126),Z3861⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4007,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1021 84) u92 92),(R u121 Z2100 121),(R Z3258 u123 123)⟩,⟨⟨Z462,Z4101,Z462,Z462⟩,(R u57 Z1239 57),(R u48 Z2333 48),Z3477⟩,⟨Z605,(R u126 (R u94 Z1544 94) 126),(R Z2616 u59 59),Z3716⟩,⟨(R Z808 u112 112),(R u36 Z1727 36),(R Z2855 u120 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3929,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,(R (R (R u36 Z1839 36) u40 40) u44 44),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z320 71),Z4034,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1098 u30 30),Z2156,Z3333⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2427,Z3566⟩,⟨(R u7 Z713 7),Z1572,(R u84 Z2682 84),Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z915,Z1905,(R Z3129 u62 62)⟩,⟨⟨Z386,Z4055,Z386,Z386⟩,(R u7 Z1149 7),Z2205,Z3386⟩,⟨Z538,Z1379,(R u57 Z2506 57),Z3613⟩,⟨(R u71 Z748 71),Z1602,Z2748,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z997 84),(R u101 (R u71 Z1997 71) 101),(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨Z444,Z4078,Z444,Z444⟩,(R u56 Z1191 56),(R u37 Z2281 37),Z3439⟩,⟨Z581,(R u94 Z1475 94),Z2571,Z3658⟩,⟨(R u48 Z777 48),(R u37 (R u1 Z1666 1) 37),(R u56 Z2807 56),Z3875⟩⟩,⟨⟨⟨Z247,Z4012,Z247,Z247⟩,Z1028,Z2112,(R Z3263 u123 123)⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,(R u57 Z1248 57),(R Z2354 u62 62),Z3500⟩,⟨(R Z625 u5 5),Z1553,Z2624,Z3722⟩,⟨(R u1 Z821 1),Z1737,(R u56 Z2866 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z887 u20 20),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z330 71),Z4039,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1119 94),(R Z2167 u122 122),Z3337⟩,⟨⟨Z509,(R Z4155 u60 60),Z509,Z509⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3572⟩,⟨(R u7 Z720 7),Z1584,(R u37 Z2710 37),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3957 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u37 Z1913 37),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z410,Z4060,Z410,Z410⟩,(R u71 Z1163 71),(R Z2221 u123 123),Z3397⟩,⟨Z546,(R (R Z1389 u92 92) u123 123),(R u121 Z2525 121),Z3617⟩,⟨Z761,(R (R Z1627 u28 28) u30 30),Z2760,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3979,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1003 84),Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z451,Z4087,Z451,Z451⟩,(R u56 Z1202 56),Z2299,Z3449⟩,⟨(R Z593 u92 92),(R u94 Z1531 94),(R Z2588 u122 122),Z3666⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R u56 Z2813 56),Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),Z2135,(R u126 Z3303 126)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,(R u57 Z1254 57),(R u126 Z2374 126),Z3506⟩,⟨(R Z649 u69 69),Z1557,(R Z2641 u123 123),Z3752⟩,⟨Z833,(R Z1759 u100 100),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z899,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),Z2183,Z3351⟩,⟨⟨Z519,(R Z4166 u60 60),Z519,Z519⟩,Z1341,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3578⟩,⟨Z728,Z1589,(R u37 Z2719 37),Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z945 84),(R u101 Z1937 101),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),Z2259,Z3425⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1393 u123 123),Z2541,Z3635⟩,⟨(R u48 Z768 48),(R (R Z1631 u28 28) u64 64),Z2772,Z3835⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4002,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u84 Z1015 84),(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨⟨Z456,Z4093,Z456,Z456⟩,(R u84 Z1220 84),(R u101 Z2317 101),Z3456⟩,⟨(R Z597 u92 92),(R u126 (R u94 Z1536 94) 126),(R Z2593 u122 122),Z3710⟩,⟨Z798,Z1712,Z2832,Z3895⟩⟩,⟨⟨⟨Z289,Z4023,Z289,Z289⟩,(R Z1072 u69 69),(R Z2142 u58 58),Z3321⟩,⟨⟨Z484,Z4130,Z484,Z484⟩,(R u121 Z1271 121),(R u48 Z2383 48),Z3528⟩,⟨Z665,Z1562,(R Z2646 u123 123),Z3757⟩,⟨(R u65 Z849 65),Z1765,(R u57 Z2924 57),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3924,(R u1 Z17 1),(R u1 Z17 1)⟩,Z869,Z1817,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z314 7),Z4029,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1080,Z2150,Z3327⟩,⟨⟨Z492,(R Z4137 u60 60),Z492,Z492⟩,(R u121 Z1280 121),Z2408,Z3543⟩,⟨Z700,Z1568,(R u56 (R u36 Z2659 36) 56),Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z905 84),(R u101 Z1899 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),Z2197,Z3382⟩,⟨Z529,(R (R Z1366 u28 28) u59 59),(R u57 Z2497 57),Z3596⟩,⟨(R u71 Z742 71),Z1598,(R u101 Z2738 101),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R u37 (R u7 Z1973 7) 37),(R u126 Z3198 126)⟩,⟨⟨Z440,Z4073,Z440,Z440⟩,Z1182,(R (R Z2275 u100 100) u112 112),Z3434⟩,⟨Z576,(R Z1470 u30 30),(R Z2565 u58 58),Z3653⟩,⟨(R u48 Z774 48),(R u94 Z1648 94),(R u126 Z2799 126),Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4008,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1022 84) u92 92),(R u121 Z2102 121),(R Z3259 u123 123)⟩,⟨⟨Z467,Z4102,Z467,Z467⟩,(R u57 Z1242 57),(R u48 Z2340 48),Z3479⟩,⟨Z609,(R u126 (R u94 Z1545 94) 126),(R Z2618 u59 59),Z3718⟩,⟨(R Z810 u112 112),(R u36 Z1728 36),(R Z2856 u120 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,(R (R (R u36 Z1840 36) u40 40) u44 44),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z321 71),Z4035,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1100 u30 30),Z2158,Z3334⟩,⟨⟨Z499,(R Z4144 u60 60),Z499,Z499⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2430 u112 112),Z3568⟩,⟨(R u7 Z714 7),Z1579,(R u84 Z2688 84),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u37 Z1910 37),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z387,Z4056,Z387,Z387⟩,Z1151,(R Z2217 u123 123),Z3388⟩,⟨Z540,Z1381,(R u121 Z2516 121),Z3614⟩,⟨(R u71 Z749 71),Z1603,Z2753,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z999 84),(R u101 (R u71 Z1999 71) 101),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z446,Z4083,Z446,Z446⟩,Z1196,(R u37 Z2285 37),Z3443⟩,⟨Z583,(R u94 Z1477 94),Z2574,Z3660⟩,⟨(R u48 Z778 48),(R u37 (R u1 Z1672 1) 37),(R u56 Z2808 56),Z3880⟩⟩,⟨⟨⟨Z261,(R Z4014 u60 60),Z261,Z261⟩,Z1030,Z2117,(R u126 Z3291 126)⟩,⟨⟨Z476,Z4117,Z476,Z476⟩,(R u57 Z1250 57),(R u126 Z2361 126),Z3501⟩,⟨Z626,Z1554,Z2627,Z3724⟩,⟨(R u1 Z823 1),Z1755,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z891 84),(R u37 Z1876 37),Z3095⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1120 94),(R Z2168 u122 122),Z3338⟩,⟨⟨Z512,Z4157,Z512,Z512⟩,Z1322,(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3574⟩,⟨(R u7 Z722 7),Z1585,(R u37 Z2712 37),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z938 u20 20),(R u101 Z1932 101),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z415 65),(R Z4062 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R Z2222 u123 123),Z3410⟩,⟨Z551,(R (R Z1390 u92 92) u123 123),(R u121 Z2529 121),Z3618⟩,⟨(R u48 Z762 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2765 56),Z3831⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,(R u84 Z1006 84),(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z452,Z4088,Z452,Z452⟩,(R u84 Z1209 84),(R u101 Z2304 101),Z3451⟩,⟨Z594,(R u126 (R u94 Z1533 94) 126),(R Z2589 u122 122),Z3670⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u56 Z2815 56),Z3884⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4019,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1049 u5 5),(R (R Z2138 u44 44) u58 58),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z480,Z4123,Z480,Z480⟩,(R u121 Z1265 121),(R u126 Z2375 126),Z3519⟩,⟨(R Z651 u69 69),Z1558,(R Z2642 u123 123),Z3753⟩,⟨(R u65 Z840 65),(R Z1760 u100 100),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3912⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,(R u84 Z901 84),(R u101 Z1890 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R (R Z2191 u44 44) u59 59),Z3352⟩,⟨Z522,Z1358,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3579⟩,⟨(R u71 Z733 71),Z1590,Z2722,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z947 84),(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z427 65),Z4068,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1172 71),Z2265,Z3427⟩,⟨(R (R Z571 u28 28) u44 44),Z1447,Z2548,Z3644⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z2784 126),Z3837⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4003,(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R u84 Z1017 84) u92 92),(R u57 Z2080 57),Z3246⟩,⟨⟨Z457,Z4094,Z457,Z457⟩,(R u84 Z1225 84),Z2325,Z3458⟩,⟨(R Z598 u92 92),(R u126 (R u94 Z1539 94) 126),Z2594,Z3712⟩,⟨Z801,(R u36 Z1723 36),Z2843,Z3896⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1073 u69 69),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,(R u121 Z1274 121),(R u48 Z2385 48),Z3530⟩,⟨(R Z675 u30 30),Z1563,Z2647,Z3758⟩,⟨(R u65 Z851 65),(R u36 Z1773 36),(R u57 Z2925 57),Z3920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487461 ok2487461)
