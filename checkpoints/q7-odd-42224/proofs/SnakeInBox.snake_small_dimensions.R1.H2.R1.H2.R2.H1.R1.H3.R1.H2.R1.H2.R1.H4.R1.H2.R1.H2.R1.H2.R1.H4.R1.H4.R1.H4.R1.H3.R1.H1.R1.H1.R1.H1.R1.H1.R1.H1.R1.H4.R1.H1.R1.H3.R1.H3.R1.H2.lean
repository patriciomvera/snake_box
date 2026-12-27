import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2481405 : Store4 := (node (node (node (node (node (lf 155653) (lf 15637815433) (lf 119311441666201) (lf 3211543)) (node (lf 1187857) (lf 417811) (lf 15772475619) (lf 15301927012)) (node (lf 13745371906056) (lf 4362584096) (lf 8389501005) (lf 109963645616186)) (node (lf 35736342732825) (lf 1925315) (lf 8255266875) (lf 125359358771296))) (node (node (lf 4630585349) (lf 1053944579064422562) (lf 16980386011) (lf 3309867)) (node (lf 1543675923) (lf 4228177943) (lf 495453140528185382) (lf 125354526933016)) (node (lf 10404368998033204142098) (lf 46734412161093) (lf 7449927727) (lf 123158187999296)) (node (lf 123708011454623) (lf 909391) (lf 16980599021) (lf 123708011454623))) (node (node (lf 110511187370117) (lf 4228243495) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 46731190542357) (lf 1126004372998078618) (lf 7047274569) (lf 126454307012636)) (node (lf 10537361557) (lf 1468220762757857351) (lf 60480119504944) (lf 13893173320)) (node (lf 1400995) (lf 1008921229322190992) (lf 9445881521099197104318) (lf 1400995))) (node (node (lf 385041) (lf 35737416605713) (lf 6510215200) (lf 3252619)) (node (lf 810733704834072708) (lf 69823216705567) (lf 7449960491) (lf 139649520484396)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 1859795) (lf 15436734566)) (node (lf 12148121733) (lf 52232641372183) (lf 3293443) (lf 12148121733)))) (node (node (node (lf 1106053) (lf 32438613270563) (lf 123159866572952) (lf 3195163)) (node (lf 5435957257) (lf 12148170899) (lf 59930162520133) (lf 85772107743256)) (node (lf 119307817394313) (lf 141300197630113) (lf 59930162339885) (lf 117660227125306)) (node (lf 53330676293661) (lf 5436448837) (lf 16980599003) (lf 138553766936676))) (node (node (lf 1613957) (lf 59376648142860) (lf 15101173917) (lf 3277119)) (node (lf 10403094675) (lf 4161060886) (lf 9076870068535266394310) (lf 94568469331996)) (node (lf 120409073885339) (lf 55530236715013) (lf 110621361574202983892762670) (lf 139650862661696)) (node (lf 106113677893777) (lf 1958095) (lf 69827243663455) (lf 106113677893777))) (node (node (lf 13490069641) (lf 12819243183) (lf 140202833862871) (lf 3342673)) (node (lf 29139004465157) (lf 4362592315) (lf 860233) (lf 102266124582956)) (node (lf 1302559) (lf 7896134315035445444742) (lf 1007667) (lf 126457259802696)) (node (lf 1417379) (lf 5704933395) (lf 141304359002305) (lf 1417379))) (node (node (lf 647215) (lf 11215908654132681342992) (lf 17248821465) (lf 10470088732)) (node (lf 5838675991) (lf 106115691405487) (lf 15906726059) (lf 109963242962996)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 17114783975) (lf 17047347326)) (node (lf 1368103) (lf 51682885550102) (lf 3211529) (lf 1368103)))) (node (node (node (lf 1204359) (lf 10994736881380318601250) (lf 6376087579) (lf 3211553)) (node (lf 9731940489) (lf 1482805) (lf 59380608049220) (lf 105563317338136)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 139104127590605) (lf 138550948364346)) (node (lf 53330676293649) (lf 1712333) (lf 17114816699) (lf 139654889193596))) (node (node (lf 1630343) (lf 1062946280693907596) (lf 1826911) (lf 3227973)) (node (lf 12013723795) (lf 549473243359494186) (lf 9076870068535266164902) (lf 13087506460)) (node (lf 981886983952621714) (lf 11953940565911115702276) (lf 1076488969238724782) (lf 1597524)) (node (lf 123705863905425) (lf 6510223437) (lf 69827176546366) (lf 123705863905425))) (node (node (lf 24740957888517) (lf 16040452267) (lf 8265145767599913156766) (lf 3211615)) (node (lf 83417800140907063963435012) (lf 4362592287) (lf 15638241481) (lf 11543371820)) (node (lf 2080595991) (lf 44535120453701) (lf 67076786634802) (lf 1695828)) (node (lf 15369347235) (lf 14430134419) (lf 141304291655872) (lf 15369347235))) (node (node (lf 1433745) (lf 12953460881) (lf 6913040483) (lf 12886007872)) (node (lf 87421443301523) (lf 140200686117023) (lf 1941613) (lf 117659824472116)) (node (lf 1318945) (lf 876623) (lf 2056315) (lf 15435874388)) (node (lf 1324114368627269666) (lf 9076798002144061571270) (lf 3211535) (lf 1324114368627269666)))) (node (node (node (lf 1597603) (lf 102816082649251) (lf 1794259) (lf 3227943)) (node (lf 11879587985) (lf 434196) (lf 61029808136231) (lf 13892780056)) (node (lf 32437673631771) (lf 1630403) (lf 1957999) (lf 12885549120)) (node (lf 88521357631641) (lf 1695823) (lf 8389607532) (lf 88521357631641))) (node (node (lf 1188963496839159812) (lf 4228259887) (lf 53332690001951) (lf 3342663)) (node (lf 46730922074131) (lf 105015911276699) (lf 7047274597) (lf 10469670940)) (node (lf 144131132739452940) (lf 918844288368394372) (lf 7315529777) (lf 15436636262)) (node (lf 8265006124671624773776) (lf 6510223377) (lf 141304358887615) (lf 8265006124671624773776))) (node (node (lf 112710479093893) (lf 1450033) (lf 6510329936) (lf 3318163)) (node (lf 86321931657349) (lf 4228341807) (lf 8255283307) (lf 123156845821996)) (node (lf 6375858207) (lf 468418346611163144) (lf 2023603) (lf 15034081376)) (node (lf 1876141) (lf 5704925204) (lf 3227907) (lf 1876141))) (node (node (lf 1433759) (lf 3557187619) (lf 6913024035) (lf 1695879)) (node (lf 963857191810515078) (lf 1144019871287591070) (lf 68726792478765) (lf 138550545711156)) (node (lf 35736342749209) (lf 1925325) (lf 8389615675) (lf 125358687682646)) (node (lf 1368201) (lf 9076798002144061472918) (lf 3326223) (lf 1368201))))) (node (node (node (node (lf 286725) (lf 127555161342088) (lf 123709622395033) (lf 3227927)) (node (lf 1140957193) (lf 3959840803) (lf 15504007331) (lf 15436144742)) (node (lf 17593863946248) (lf 35738289045536) (lf 8389500973) (lf 12482895930)) (node (lf 53328528777241) (lf 1925339) (lf 8255135803) (lf 126458870415456))) (node (node (lf 4630683653) (lf 1417261) (lf 15101288605) (lf 3178801)) (node (lf 1812111379) (lf 4161159206) (lf 131407277777123) (lf 126454038577176)) (node (lf 10404369013426501148690) (lf 55530505183301) (lf 8523735087) (lf 125357211287616)) (node (lf 88521223381137) (lf 1712335) (lf 17249050861) (lf 88521223381137))) (node (node (lf 13490004101) (lf 7449468967) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 29138736029701) (lf 1126004372998013082) (lf 860261) (lf 138548935098396)) (node (lf 10537361549) (lf 1468229558850879559) (lf 59380607877168) (lf 13422461000)) (node (lf 11476983971) (lf 1728595) (lf 9445881518900173848766) (lf 11476983971))) (node (node (lf 647185) (lf 4362477613) (lf 15101321425) (lf 3187075)) (node (lf 1237015) (lf 8523341871) (lf 4501501009324950700074) (lf 102266661453876)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 1859763) (lf 16912449615)) (node (lf 15369412781) (lf 51682885648454) (lf 3326211) (lf 15369412781)))) (node (node (node (lf 1204357) (lf 58827831877675) (lf 1794139) (lf 3244315)) (node (lf 3288604689) (lf 12550824099) (lf 486445941139456068) (lf 94568200896536)) (node (lf 720660063086346376) (lf 106115624206496) (lf 68726792233005) (lf 123157785346106)) (node (lf 35736342700049) (lf 7315529805) (lf 16980598971) (lf 139653278580836))) (node (node (lf 1122439) (lf 59376849494028) (lf 16980385949) (lf 3350935)) (node (lf 12013707411) (lf 34088216215574) (lf 9076870068535266394278) (lf 98966515908636)) (node (lf 102815008776339) (lf 55531042086981) (lf 140203773485287) (lf 13423370312)) (node (lf 123705863938193) (lf 1712209) (lf 69827243532351) (lf 123705863938193))) (node (node (lf 13490135177) (lf 16040468655) (lf 140202833862815) (lf 3227987)) (node (lf 46731190509573) (lf 35738356244511) (lf 128108608659657) (lf 105564659515436)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 811091) (lf 138551887888456)) (node (lf 1482915) (lf 6107619411) (lf 141304358772929) (lf 1482915))) (node (node (lf 1216014783430770704) (lf 12953460911) (lf 15101272225) (lf 11543830572)) (node (lf 5838659603) (lf 106115691405471) (lf 16040943787) (lf 12080242740)) (node (lf 12819095703) (lf 647245) (lf 17114783959) (lf 14362001492)) (node (lf 3154436131) (lf 122610110881991) (lf 3227913) (lf 3154436131)))) (node (node (node (lf 1335431) (lf 102816082665643) (lf 6107586587) (lf 3277089)) (node (lf 14026940557) (lf 434226) (lf 15906709733) (lf 13087473688)) (node (lf 972865490711134344) (lf 1153027620231053472) (lf 139104127590573) (lf 139650460008506)) (node (lf 87045020344130017658339344) (lf 1679557) (lf 16846250171) (lf 87045020344130017658339344))) (node (node (lf 1122313) (lf 1433647) (lf 53332690034775) (lf 3211591)) (node (lf 14161207443) (lf 549473243359494170) (lf 9076870067985174806694) (lf 109961632350236)) (node (lf 1286173) (lf 125907840344261) (lf 1144045712696787118) (lf 14362894422)) (node (lf 123708011454617) (lf 6510223433) (lf 69827176415294) (lf 123708011454617))) (node (node (lf 9887797121270329483268) (lf 12819226791) (lf 9371954918371161129118) (lf 3244383)) (node (lf 86321931657363) (lf 8523358271) (lf 128108541542600) (lf 13892943916)) (node (lf 6375596059) (lf 44535120437257) (lf 2056439) (lf 14362001487)) (node (lf 15369412771) (lf 14698569875) (lf 141304157438144) (lf 15369412771))) (node (node (lf 1695889) (lf 1466419) (lf 7181475939) (lf 1597575)) (node (lf 118207768879251) (lf 140200551866543) (lf 7315742821) (lf 123157382692916)) (node (lf 18144022470681) (lf 1486246157188972620) (lf 8523849851) (lf 16912449620)) (node (lf 15503515811) (lf 8191327264458147414166) (lf 3244303) (lf 15503515811)))) (node (node (node (lf 873787397950718084) (lf 129205167055019) (lf 2056411) (lf 3309863)) (node (lf 14027202705) (lf 12148170901) (lf 495453140528414790) (lf 10201235480)) (node (lf 32437539397651) (lf 1728707) (lf 7449960551) (lf 13893107776)) (node (lf 106113677910173) (lf 663631) (lf 8389607532) (lf 106113677910173))) (node (node (lf 1188989885118226436) (lf 7449485359) (lf 69825498701855) (lf 3162443)) (node (lf 46731190509587) (lf 105015911211163) (lf 57731273498697) (lf 117658213859356)) (node (lf 17594132414484) (lf 1026932878448541828) (lf 60480388137040) (lf 16913031292)) (node (lf 2886000675) (lf 101553310987325458780586000) (lf 9445881521099734106334) (lf 2886000675))) (node (node (lf 112711552966797) (lf 35737416622125) (lf 53332622835744) (lf 3342687)) (node (lf 99516339658901) (lf 4228341791) (lf 7315742763) (lf 125355869110316)) (node (lf 3468267126628559306774) (lf 468418346611146760) (lf 2056419) (lf 15301640271)) (node (lf 1482885) (lf 46734747664404) (lf 3252619) (lf 1482885))) (node (node (lf 1695903) (lf 3557187603) (lf 15504023779) (lf 1106004)) (node (lf 1253401) (lf 1144019321196232862) (lf 8389501029) (lf 139650057355316)) (node (lf 53328528793625) (lf 1794255) (lf 8523833451) (lf 126458199326806)) (node (lf 15637815463) (lf 9076798001593970114710) (lf 3195157) (lf 15637815463))))) (node (node (node (node (lf 286739) (lf 1400875) (lf 123159866687688) (lf 3277079)) (node (lf 2214731785) (lf 12550840499) (lf 15772442787) (lf 16912539772)) (node (lf 17593863929864) (lf 4362469408) (lf 7315497005) (lf 13893058618)) (node (lf 35736342732817) (lf 1053962173398220994) (lf 17114833147) (lf 138553498501216))) (node (node (lf 1220741) (lf 26391299309580) (lf 16980336797) (lf 3211569)) (node (lf 3025491222364862709779) (lf 4161159190) (lf 131407143526599) (lf 138548666662936)) (node (lf 102815008792731) (lf 55531042054213) (lf 69826438324327) (lf 126456722931776)) (node (lf 106113677893785) (lf 1695943) (lf 140754468946156) (lf 106113677893785))) (node (node (lf 10268844169) (lf 7449600047) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 46730922074117) (lf 1126002723126591642) (lf 7047258185) (lf 139648446742556)) (node (lf 10805813397) (lf 1468229559387799623) (lf 1007715) (lf 117661166649416)) (node (lf 12013854883) (lf 5839167571) (lf 9408965512754617893054) (lf 12013854883))) (node (node (lf 385055) (lf 3288702993) (lf 17248821471) (lf 3219847)) (node (lf 1677910035) (lf 8523341855) (lf 16040960235) (lf 105565196386356)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 1728691) (lf 16913129596)) (node (lf 15369347205) (lf 51682885648406) (lf 3350935) (lf 15369347205)))) (node (node (node (lf 1335429) (lf 10994520702001000833058) (lf 6376087635) (lf 3326235)) (node (lf 5436088337) (lf 12550824083) (lf 59380608049250) (lf 98966247473176)) (node (lf 7969714099905612644488) (lf 140750441922736) (lf 139104127639781) (lf 125356808634426)) (node (lf 53328528744465) (lf 7315497029) (lf 17114816747) (lf 138553901154406))) (node (node (lf 1237127) (lf 11879686315) (lf 16980222109) (lf 3178821)) (node (lf 14161191059) (lf 1531963) (lf 8781695141208057757862) (lf 102265050841116)) (node (lf 120409073868947) (lf 55531042021381) (lf 140203773485231) (lf 1597519)) (node (lf 123708011454621) (lf 53331750395977) (lf 69826438225983) (lf 123708011454621))) (node (node (lf 1155085) (lf 11745452199) (lf 140202699612375) (lf 3277139)) (node (lf 46732801187861) (lf 69823350956091) (lf 15638257893) (lf 13087637548)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 811059) (lf 139651399532616)) (node (lf 1876131) (lf 12470404365078758055954) (lf 141304224555201) (lf 1876131))) (node (node (lf 1187975) (lf 12953460909) (lf 9445746397715736690848) (lf 12080701492)) (node (lf 5838725143) (lf 140200686117051) (lf 15772442795) (lf 13893009460)) (node (lf 14966579351) (lf 745549) (lf 16577781975) (lf 15033172052)) (node (lf 6912532515) (lf 122610110881943) (lf 3244301) (lf 6912532515)))) (node (node (node (lf 1335443) (lf 102815948431523) (lf 549490837693284378) (lf 3326241)) (node (lf 10805715081) (lf 3557179412) (lf 1062977070778040516) (lf 109961363914776)) (node (lf 972865490711117960) (lf 140750441808032) (lf 139104127393965) (lf 13087801408)) (node (lf 87046200935750735069642768) (lf 1941709) (lf 16846119099) (lf 87046200935750735069642768))) (node (node (lf 40133852209157) (lf 3288719403) (lf 69825498701915) (lf 3227975)) (node (lf 7748434236364146507923) (lf 549473243359428634) (lf 1908841) (lf 10469629980)) (node (lf 18143888236565) (lf 112713432342661) (lf 7449976881) (lf 15033983072)) (node (lf 123708011454609) (lf 53331750363153) (lf 69826371108926) (lf 123708011454609))) (node (node (lf 86321394720901) (lf 16040452263) (lf 1843297) (lf 3277151)) (node (lf 99516071190675) (lf 69823350956079) (lf 1925227) (lf 11543412780)) (node (lf 4228112407) (lf 468418346611163204) (lf 2023651) (lf 14362992726)) (node (lf 1482925) (lf 46734814781461) (lf 3187075) (lf 1482925))) (node (node (lf 1302663) (lf 434227) (lf 6778806307) (lf 13422878792)) (node (lf 118208171548823) (lf 140200551866527) (lf 8389501035) (lf 125356405981236)) (node (lf 35736342749213) (lf 1695949) (lf 8389615723) (lf 17046683732)) (node (lf 15503581351) (lf 9076798002144061571222) (lf 3260687) (lf 15503581351)))) (node (node (node (lf 1089541) (lf 129205167022243) (lf 1794203) (lf 3326247)) (node (lf 7674638256168252833928) (lf 12148162708) (lf 495453140528414758) (lf 117657945423896)) (node (lf 50031738724379) (lf 1859779) (lf 8523735147) (lf 12885590080)) (node (lf 106113677910169) (lf 647239) (lf 1024122) (lf 106113677910169))) (node (node (lf 84122371432581) (lf 3154468903) (lf 69825364451415) (lf 3195211)) (node (lf 46732801122323) (lf 855786745484361882) (lf 860263) (lf 123155772080156)) (node (lf 17594132365324) (lf 1630279) (lf 60480388137008) (lf 17047249022)) (node (lf 6644097059) (lf 123709085524113) (lf 9445881521099734106302) (lf 6644097059))) (node (node (lf 918828891648401540) (lf 3288719405) (lf 6510329888) (lf 3285391)) (node (lf 99516339626117) (lf 8523341883) (lf 7449960547) (lf 126455380754476)) (node (lf 10805829787) (lf 128107668906183) (lf 2056403) (lf 15302516836)) (node (lf 1876149) (lf 5704810516) (lf 3260675) (lf 1876149))) (node (node (lf 1695919) (lf 483379) (lf 15772459235) (lf 14362402902)) (node (lf 18143619768341) (lf 1581121) (lf 7315693645) (lf 105565599039546)) (node (lf 53330676293663) (lf 1925327) (lf 8523833435) (lf 138552827412566)) (node (lf 1450121) (lf 123709622509769) (lf 3227925) (lf 1450121))))) (node (node (node (node (lf 141839281831940) (lf 32438747504683) (lf 123159866687640) (lf 3326231)) (node (lf 3288473609) (lf 12148170915) (lf 1876069) (lf 17046757502)) (node (lf 119307817394327) (lf 141300197744817) (lf 68726792429613) (lf 12482936890)) (node (lf 53328528777233) (lf 1679437) (lf 16980599019) (lf 126459138850916))) (node (node (lf 13221666949) (lf 486415151055323148) (lf 16980385997) (lf 3326257)) (node (lf 10134659219) (lf 3355754518) (lf 131407143526567) (lf 139648178307096)) (node (lf 102814874558611) (lf 46734143692805) (lf 69826438324271) (lf 138551351017536)) (node (lf 123705863938201) (lf 1827023) (lf 2089087) (lf 123705863938201))) (node (node (lf 110511187435657) (lf 11879702699) (lf 140202833862875) (lf 3211601)) (node (lf 46732801155093) (lf 1564735) (lf 7047258185) (lf 98967589650476)) (node (lf 720662262378037388) (lf 127008023060679) (lf 1007699) (lf 125357748158536)) (node (lf 15235113123) (lf 6107603027) (lf 141304359002337) (lf 15235113123))) (node (node (lf 647199) (lf 4362477585) (lf 141302345490641) (lf 10201653272)) (node (lf 2080579607) (lf 96114251527134608856825886) (lf 15906726115) (lf 13087703092)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 1126035161941164210) (lf 17046683727)) (node (lf 15369412741) (lf 47834259308566) (lf 3178761) (lf 15369412741)))) (node (node (node (lf 1597573) (lf 10994736874783114616866) (lf 8255168603) (lf 3178785)) (node (lf 5436219409) (lf 837768498751226002) (lf 57181383442500) (lf 102264782405656)) (node (lf 972865490711134356) (lf 140750441922720) (lf 139104127639725) (lf 126456320278586)) (node (lf 53330676293657) (lf 14027432133) (lf 17114816731) (lf 139653412798566))) (node (node (lf 1368199) (lf 15906218155) (lf 123159933714588) (lf 3195205)) (node (lf 10403111059) (lf 279255615845777434) (lf 9076843046387410583718) (lf 105563585773596)) (node (lf 981871590655615122) (lf 11953940561512800755716) (lf 140203773452463) (lf 1695939)) (node (lf 106113677861009) (lf 5436448841) (lf 69827176546398) (lf 106113677861009))) (node (node (lf 24740957921293) (lf 12819226795) (lf 140202699579551) (lf 3162463)) (node (lf 46732801122309) (lf 4362592303) (lf 15638257865) (lf 109962706092076)) (node (lf 6375612447) (lf 1646665) (lf 679987) (lf 688207)) (node (lf 12148121763) (lf 14698602707) (lf 141304291885280) (lf 12148121763))) (node (node (lf 1302673) (lf 106114751766673) (lf 1859683) (lf 12483354682)) (node (lf 10256777031044749778962) (lf 140200686117039) (lf 9224444023324234498218) (lf 12080283700)) (node (lf 8191210140627843104918) (lf 745551) (lf 139654554501334) (lf 15301640276)) (node (lf 6912598055) (lf 122609976533143) (lf 3162383) (lf 6912598055)))) (node (node (node (lf 1597587) (lf 129205167038635) (lf 1827035) (lf 3211559)) (node (lf 14026940553) (lf 3557179412) (lf 1892455) (lf 10201194520)) (node (lf 1269787) (lf 1614019) (lf 1067481769849749676) (lf 109964048269376)) (node (lf 87046201075363972919820304) (lf 1679501) (lf 2072701) (lf 87046201075363972919820304))) (node (node (lf 40133852274697) (lf 3288719399) (lf 69825498701911) (lf 3293511)) (node (lf 1220629) (lf 4501284809600976371738) (lf 7047274597) (lf 13892812828)) (node (lf 18143888187405) (lf 125907571875973) (lf 7449747505) (lf 15302418532)) (node (lf 8264866511433774596240) (lf 5436416017) (lf 141304358985951) (lf 8264866511433774596240))) (node (node (lf 95118293082253) (lf 16040583343) (lf 53332689952801) (lf 3293535)) (node (lf 99516339626131) (lf 69823350956063) (lf 7449976939) (lf 117659287601196)) (node (lf 6375596055) (lf 360328107062231048) (lf 2023635) (lf 15033172047)) (node (lf 1417349) (lf 5704925252) (lf 3195139) (lf 1417349))) (node (node (lf 1433735) (lf 3959857203) (lf 7181492323) (lf 1105999)) (node (lf 711652314142883974) (lf 864796144299262110) (lf 7315742765) (lf 126455917625396)) (node (lf 53328528793629) (lf 1794253) (lf 8389615707) (lf 123159664394326)) (node (lf 1035923583015338118) (lf 9076770979996205891734) (lf 3293455) (lf 1035923583015338118)))) (node (node (node (lf 872488965) (lf 1053937981860438178) (lf 14967070875) (lf 3195179)) (node (lf 1204243) (lf 4228276263) (lf 468430992672604198) (lf 123155503644696)) (node (lf 10404224882845128286226) (lf 1613893) (lf 8523735143) (lf 117660629778496)) (node (lf 123705863954585) (lf 778319) (lf 1024108) (lf 123705863954585))) (node (node (lf 10268778629) (lf 7449468971) (lf 69825364418591) (lf 3244363)) (node (lf 29139004497941) (lf 1126004372998078634) (lf 7047274569) (lf 125354795368476)) (node (lf 10805813403) (lf 56630687899719) (lf 60480387940400) (lf 13422420040)) (node (lf 1368227) (lf 941365585509941392) (lf 9445881521099733975230) (lf 1368227))) (node (node (lf 918828892453707908) (lf 4362477615) (lf 53332622835744) (lf 3342703)) (node (lf 702645114753925252) (lf 69823216705583) (lf 8255299691) (lf 138550008840236)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 2056371) (lf 15435874383)) (node (lf 1876101) (lf 1761367) (lf 3285391) (lf 1876101))) (node (node (lf 927837191354318982) (lf 417827) (lf 15369789603) (lf 15033491552)) (node (lf 17593863946260) (lf 4362584112) (lf 7315693613) (lf 13087752250)) (node (lf 18143888220177) (lf 1794243) (lf 8523833403) (lf 139652339056726)) (node (lf 1908913) (lf 123709622509721) (lf 3277077) (lf 1908913))))))
set_option maxRecDepth 524288 in
private def p2481405 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19742ee43cd8cc20f3230cc6610c31180e33086028bfb19842fe46358cc218d231ec6650c79175e33285d68c5f199431745fb8cca17ea2f7c6630bdd17de331864e879b192c1e645f38c9a0f32035c5f700d517be2f7806a8bc317cc03540078bc2001a2eec5dd000d1fee19088828feb00b43fa422580f608921b3c7fb06cd208625c883286930c641a4452984fa2082222c3a10a51110e1cf844488830e7c22043bb873e110a1d1c39b07750b0e1d182c282c70e9c0b14339862e0ce21dfc3a3077d03e601680f881ef00b407b47c7849a1f1a298c3a90a6107de01781f688a70e9c2294533875214ca228c3a708a10d3618c834c86970c641a5483b84a2227a0a0c14110751f5e01687d6904f147c41348e790fe1672472c56d068e12a2471c3c501d20f92442c3471109238630283c1878201aa46fc0e9054d175e2eb800691bb147c2d848db8a32127246cc4310b89235e13a82a28b9f11542e747f781321fda2a6c54d091922fe45f83d8842b085415f460b8b260afa2ecc121000e1764305441b8836105c2df48a3819a228a337c7050cdd235606c803f0215234e2c984e509d216f42ac82be91a320f434a45e587aa0f5a1b9c3730bca1852307c60f00d5233e33e843107e5233623d856d0965232e41e8690832701ac0c9860f8bde198c30748c9907a1a22463c07100de0bea462c52b0b790fe618f885687e70fcc2ab83f88c5315b41a383f88beb038c08742e785ce18a403543c18cba17d2161c39107810af6161855f0579230e20d841d0581230602b814686770c5c19d48bf8a8e16621eac54b07aa123a45ec0f307e922ee20c841707e11f4e28c87d29173012c08a47f5861e0c540b587f4916f09c43fa48b5816e1eba2e1c045013917062e185530b8122ce06687ce916300b4015810a83f707ec18548af8b3a22b62a383d691570f141f348a980961012453c5030b3d22962b9859c8cdf19bc03f48a3903a0a52450c0e308620fd244fc4eb043d0f2e1e5843307c522762b985b28c631984318489b818e03340c9489982e2118244bc04b040517ae33085ea912b15a42418566912709b41864891819a21e2321c64306e5223e0638294911b09d4153488b817e0a52444c5610965221e27d859e910b012c1b24883897e0c9c440849f093607b428d87ac910311dc23c87ac90ff151c1ec487d81ce03943db4855864a215243dc3b306b521e614b88778a9e0f6243ac43107f521ce07482a490e30f841ac462384d2188c035486f830611822f8c5f100d521b6131886290d716143d0877490d311c424d464580d6191433185ee90cf0604425486584fa0b24151486383120c12430c2c905fd1e862c287a10abe07743c5829d016e075437084c309fe217642e83d890bf12e4426485d8a96123242dc3b308c121662a583d68c7f18fc1b94857878a0f5a42ac4710915214e19284c5092121460c780fe909f03343e1484d88e213fc24647f18fe2123a3f9c3250fe51f0e19283dc8f43161437d85850e7a1da42c387c3019a1e84362484b84c60c12424c26302e20c123e1c5850b161f0c3894641816e0a522efc3730bbe1902423c0e301fd21162a2848c908711ec2b68347099612ba420c5030f5520fe24685450b3520f60638298907702a420e812e8c5317d432e8628907313ec2cd416382c6026403f483785a60bfa31dc47d092917562ea863b06e520d628f84370b6920ce238848c9063099c417c3b90a850d261a684cf069120b62b9859a9057094415f44dd89ae13742454829878a0f92413c471093920962bf82b0904715242d9482185ba0a923ffc1b30ffd20262018808903f0f0c1fa481d8a92167240dc26b0616094e12982029033147c29d48178b921f7a40ac34707f518f631e837290270bcc17a807e9023171c407c4490ad616fa404c1a7021917962f286428ff30ba43fc44db886e16ca112c15d05820b140b088088423089411584db0421203606b829c90170bbc178807e837f06fc1014809849e01fa403c47b092920161a3856d07ed200e2b985070b3520062bc859c8fff173418a47fd80361fee18b831906c91fe6175807e8fef09240b0807e8feb09ac03f438f85da0b021b3c36706ca0e3c19d47f3878a0f6a304c6650c11089e27f82268fe3152c1ed47ef8512035414e47ed8a26169230fc6650c3d1fae0ea86da8e631cc400d47478e8e1ba23f4c67b0ea201fa37fc6ff0cde006a3f3c1b302251f9616e85b28fc7148428d87e180d60dcc2f886650c791f7e2c285a48e8f07743a347dd831211723edc58b0acd1f6623d84cd09551f5e0b280af01ed1f5621b845c8fa710c42d747d189e216923e7c3c507b11f36035803b0bde198c2f347cb893a153415347c98c7217e603585e50bf11f1e0e181f68f8b06840da807e8f8709dc14a47c1831e0c023dfc2c90f7b062418047bb87a6159a3dcc13d0276014408d81190f6f001c03585d70cca17c22edc0070bb3176c2ec47b584ee0a4a3d9c27505251ec61e783fa8f5f09d414a47ad800e0dcc2ec86610c7d178e00385e50bc51eae2bc859a8f53033414a46238bde198c31147a78382087c1c0c38100351e962a682a28f4703a41f347a1884a10b41c2479f83de148424e479d81da10e416883e50a9e0a923cdc3b108c11e66219845c8f2f130c25e87868f2b0b243c9c26305fd) (ReplayFast.packedGroup 6 0x27ee477853709c50d76255835d096527e606680bf0d3527de23d81df039a0c6425749f5850a0b023e4c6b70f9127ce16985b2896315b42678347096127c62c5859512851ec61bf8665063200b42b587b0851f006400b800f070a0a3c49849ef87b6152c24549ed886a11724f5c3b308b1258e239896293c715a44f149e98aee18fa2cdc5490b351ffe13687fe93cf10d422c49e5864a1fc24f1c52f05de16f24f0c8910e0d277e0c289a082bf04540af811093bb0c941ed47f3819a1fca0cdc1a903350e5e078810a8337066c03f405d828e0e5c02e49db810e02242a1498d882e106c4c685ba911709d444544f98aea13e42cd49d982e20c4a4ebc4fb1059275622483f107e615741e880f702d616fa4e9c28705121bfa4e8c3c307ad273e2a783e6939b04044e5c0b9018a175a2bbc5770b392726280859e938f0b1c4e2c171061505b60b680f8886710e421987e093870a6414980c304f527062a68292937f13d44df473184be1cc43f089bf8aea166a4dec5230a3a1f824ddc0c707b126e61d984bf103126de0c1845c936b0c841aa49b381c622aa4d8c4bf067e0d62434c4b70a3e21a2413c4b7104d26be3d986e2935b0fdc1f8816d014e03da4d5c4570a8126a646e85450935269e29b88ef0af616c24d2c1d50d91268e1d9845e9343099c182499b8af6266a4cfc3c507c5245e2798916933b147c46e85b50af623e24cdc57d0fc126661918354932f036c14e49958a96126a4c9c4810acd26462be85ae91df0ee4477498f89fe14f24c6c2ef0a61262e2a38970931303043e1498784e20c520f2c1db03961bfa0e8c1d103ca0e024c2c47b095d0fd6071843107e9260e168897f82fa0c02126c24d12fd0856145821493030a3409382c092ff070c10f497d84ea0b4c152497b868225e631a863e92ef02c407c49758a9216c24b9c27f0502175a296c52d0b7925c621b85ae90b32164245496f8d52203432b496d8772063423047e38a8614f41dc83b10fc5240e16e890287a70f4c144856692d70f241ed49698296055c22e496781ba035c334472b85061caa4b2c27d01ce251a4b1c63f08ea176a48fc63d1276247c3f04961924a257e07380fe92bb0b742d8495b878e0f5a293c5270b6125660c5830492af14742d849558a0216624a9c39b073e11624a8c39b074214ea4a7c6d10fc125363ad87e0902b15b440a494b831617824a4c18301fd251e16d82a49237244c48d894589fa18f2322c53d0a86090c32283a292871d9400c800f002e1ac233fc7510cfd227e2c485870d32003c44f49418b0e1624479493f8b0e162447a493d8d8e145428788f492770b9417185f0913f1a642c38589113d24e60c3846091fb150c47e83b90be124de06b80dd0d2524d61cd83a10a8124ce1c483dc92630c6c18e8566925f0a0c395832e925b0e6c1cf845e92570ec422c492992220f0432a87cf0881185e2eb8616924f24442204415878e10d420a4925829a053c2d9492387420e7c2d742e18afe10ec17048fd8a8614f41d888fc924315fc16f891f8a4616c248ec3db065a175a48dc91309220cac31e49198a3212aa48bc4fd0c7d245628f85ae922713cc239848c92230f1c1ec490f8a82115c2da44cb8a3a13cc29e42e185c216ca199c3330996125233fc00f0cfd1dee486877a91e71c6c479490d878a24123e4c00f0f910b5616a82d70bc1242e288850d11eb1bb447a490989ca14c2483c18f03021af2482c0c107b102ce0598566920715fc26d49018afe237212ac4a9095e0954299424b849614c247fc325091d0eb61da83ad11f123f628e863c91f7178431a83429107003c44148f9886a10ec3f0488991120fea052c3c901ca0292475c00f11d523de1e483d891eb006400b800f0cf123ce00c8017001e19ea478c4ff10a52036144880c91df0ec43f048ed88620cf41f94007800e188410748eb802e006432b48e98ac20fc244fc019002e1a4a441c019002e1bfa3e4c019002e198233fc0190cfd1f1e218845c8bb310442ec47b7840e1eda39ec32707b91cee1ce87c906891ce613185428e6f13fc2a147358ad214ac254416582ca02bc07c47338eae1eda398c25f09ea1f822fac1e90bea0a9a397c26d06150fd61f983f50ada0d2a13dc27904f6176a366c5950d9a0b021c7c591071d1cb621a84370c86177c2f985e30e5711d42a847158ff201fc09282bc8dcf09d415244ad895a155425846cd825a0dfa33fc0170cd1089603a8224803719fc00d46b18d0a1b9a349c6670d2519ee33886cc8cf319b435846698cf61cc2332c67d0cc9198e34186628cc319a4330465d8d02197232cc6870cb1195e33586568c9f19d43274349874a0d221c2c679070918ae33b862a863300c418c4673805e1f1a1a6c3a506990d2e1d2834a8c9b19e43264345873a0d121a1c39d06850d061ce8340870b19cc1c2401980320e12007c00f0709005e00b838480371cd400d46e78e76006a349c69300351b3638a801a8d631b9c00d46658e66006a331c73900351986358801a8cbb1cdc00d46598e7a006a32bc6cd0035193e395801a8c9b1cbc00d462b8e5a006a1bfc37f00350c6618c801a86370c6c00d4317862e006a18ec31d0035189e31586268c3b18ac30e46158c561852306c62b0c19181e315860680d7196403540078cb2001a325c6590cad18de32c86368bbb)) (q (ReplayFast.packedGroup 6 0x12cc1fd821f0ec2041c3aa40f794ea0dd44f8837b00f603dc15f828b051a04bc32681a511a903de53a876500fa0df407b8755045e248c26781c30e82087c39787ff02e2287c3ac422f80fa0df43b08107149a087a083c51f14ea1d9439787ff02e21d6441a843712e227b417282e308be15ec47740f7874a0dec03e807b06fa0e9c1fd8a6b07a21d840978a45034a1cbc10f40b194ea1d941ba89f106f601f403d837d01620594057812f085606943ac872f0616096407b82bf043e070c52640f7874a0e9c1d485630aca12cc1f88761080212f428f874107661502058ca7506ea27c41d2807d00f60df41d382c1057a1594145897707e2087c083872e814b29d4084870506ea27c403d80a50fae03dc05882c0814b04244fd876914ea1d94382837513e207141d283a9014a1d8453589230966133c3aa8563057e1f2c21585cd0d6e08bc2f147cb8e821d543ac84b7876610dc22c40a5838a042438289fb0ed212dc34c84bd0a3e1f2c0f680a50eaa213c3ac843713fd213e0848a750eca1c141ba89f10856173435b8673057e08bc44586ec8ce70a142f1c6ed11661d42052c699074a0e9c1ef8a7b07f6045c52d83d1069e1d4452280a50c9a00740ef85e30eba18e41a08868896f1a641d283a701d203943aa8a7b07f629ac52d83d10ec20d3c28f8a450c9a00740ef875d10d212dc1a081ed0733178c31c4109838a29d43b283a5074e0ea413e8a6902121a6443982a50eaa038c1fd8a6b0aba1d842e289010ed1042653a876514d207140fd86ed0dce038c0fd86ed14ea1d9453483a507521ebc05b839902120c3c18585c904021da425689010ec104260258741099200cc07183a5074e05c40d981090eb20fcc1d989a310e21d521ccc1fb0dda042c0d286b70f5e03343a841c583d2071453e870483f7072c3f781db0c9907160e2837d03f6093439781a50d6e19cc53c875d14b21bb413a81e9074a0e9c46b82a701c60e641f987510802213c3a041fb94ea0dd44f883a506f601f403d83a9057a0afc2b1828b051a07dc09784a9034a07ea1ccc75514ea1d941d483a714961da417182e505fa0e641be8673049a29e4111872f0ffe1d740b88759098610dc4f6845f077223bc31184ca94b329d41ba89f114b107160f48a7506fa0dd434c8a7d0e0a27c40e2875501d20a9c1398275057e1bb40ea824c838b0e941d383a9038a29ec3eb8a5b07f6133c2b088e494fb29d43b2827d14d20a8a53dca75074a01ec1d3837513e20b042b2828d01ee0fea52dca750eca0e941bd807b074e1f5c1f983fb07a204bc2158408838b07a41d2807d00f60e9c1d481f70ce600540e280f707f615742e282bf14b61da253cc3a5075211ec26684a894ef13d448f4a7594e2229c3694a7183aa29c2539c1d50da529c63d986ec94df0cac24549fb86fa0dec1ba8883074e0ea44fd82ed0b892966142837b00f60df43f78997025e2964536c24f058129ae1d283a707522222534c3a707520b1c16e8a490ed1299e21b882894cb1f3c3a841c3874a0ea40e381c309650326064829894c7272c494422f8b16169411781c094c3151c48a4a5f864a0f5a0e0c28500fa0df40e082be91d323a42594a5d832217e252dc705147709f451d4a59839e07843264a57864a124252ac0e307f527562b589d494a709d416982a294a30b1c17f48898ada2222527c42d084a0062526ca450ec1292e1768a498b921702522ca45039a1d72523c9bb0ea129160e4885f0da528062e48a00906f098c41b4a43876614ea520c54905451e8e1e287a2914322842d9490f921e0c0a118c23109e2123251fc8dd0ded28f61ca85a494770b741514a39850a0a72064c0c904f528de05c88f6946b13ac2994a3387860f62518c4c7064a27ba517c5b3048a16ba4d3c595025304a4160460b89d2182a45ec3d11179183e3078194923307a448c498d8736269a2c7c58f1319029605c80a4825b004409649fb8b2216342c7888293ef00bc01884ac92470e941d484ac8e5b0e7c396473184ce1cc248fc923123d24d61cd89fa8c8b24d43224929873e24a23e9c56d0fa51f8e49a87e2875b0e7c1d6498d870626324dec3a1137923be1cd88ee88670e7c21948f9873e23e24bdc39f12f5215626689f6814b0a04052412d8b2a04b225dc4bb10a910562be8414866711ec199422580de089249bc0db126d1cd6240873491d71b4c47548838e0a220a4f8c59313e1274e14289d2869300c41a4434d80620d321a5c031069528b610b82c49457062442d4a298a1e16924a4c0e9129112fe19f83b3097e0d52513c06f008a03e408949fb8a7227ea366c80d1421093e17482c50383070410f412d825a0a3400a800b07061b3412782c4932b12fc19f899507cd25ee21b843512f528962688494944713fc12e853c8c77134431d4985899a2612510c5870a1a169250fc43713452876186830f04d6066a47fc4bb08e223fa1dac3b50322118250dc43709b6151c1f14a0d8d7e03745064a198a36082c2714a0f86f2283a50bc055028d28560e581db0635284e281882c8fa70d1c47287d307e128460e581db0cb1283e1c1842e941b197406b86be9417162c4fa4a098e3e098c36b4a078e3a098c36a4a0585ba2402127c24f043d280e49d85f1087616ca500c3a9074e16ea4ffc98b07c927f613e82dd055512de23884b70939) (ReplayFast.packedGroup 6 0x25a41da85fb0546153c13f828107ae0f6401185dc876b06441da830304c21b3a2fdca490bf60f642a382170b62181412183c08bf7292405080ef0c0218142fd83c101a2090c01188ac94b30b4c52483df05520a9413985490a9e09fc41185b10876090c07d800107b21ba4527c0b70539016e0e4805b149b075c334496b817a25aa525c5d10fd929261d0839f0b6917762ee860512d203ba2f2c4c70bc9291e16b82ff04b609842f08a4590f2033c13dc27b0525228645086e687eb0fd42d9412f857e04bc16249f3886e0b4c4f985490af615f4151879d0b6a117c12188ee918b147c4624a43898a0c941aa4a1f937a266c2d848f78b6a16cc2be89bc8f7716d42d985231256266a193c99b0aa1085e1e283c901dd084e05e88f682cf073c193412f82ce04ba0b0c28d0f75016e2c580d3051a049c4c082c5042e084c0b0814700b6109400b4a1d851a049c51680169437036c51c4a018876263411b823b13ff25d4151499385a616d41d0899293f70644130830293270b4c2d988230b6a151c2bd857d0546090c22c845d07ae0e244c9864286cf0d9c014836491d30d1c31480e311d10c9e0f0866280030ed400085f1054a25cc2a7832683a7074c0f386629343090c15148e98ada0aa415281e90a92208c2d884310a3223a205ac0d30169266605b8a38932705f452e48ad915a16c205ac28d01e602d21ccc39906850be614680b482c3058417c48d58bba17fc0684001876a25a42f885e111aa180c00080ee92ff0cac42b4979811a183a3edc2850fb525c6289876092bb0cb41eb49398a3207a425644db8f8a0e7426d4923850e0a242b2855913a60c642bf83fb086227ca47dc973054523b639d899891ab175c4b983c9054a02841ec40b587a202d2462c49d0a8a2452460c8a50d6122de05b87ce915300ac088433983be0ce424a47ff89021ffa3fcc1250ff121c64528726909f072c426c1db0035211e0e581db0cd120d60e581db0cc9204e53083e4901722943be4715914a1be20ccc1990e291ffe10b84ee8ff306640a34759884a1d623fbc2610609011e01580468feb004409388c100fd026e04d8167028d1fce18081890ec91f563de86608f97036433c46378c6e186a16bc2d712fd1f1621b899e8ed30e7447d44db886e136c50d885708b215ec2be8343071225e23b2c8a50d85032606482928bcb0c942f287c2864f0c9c1eb47618b1616923aec587132502d609380b48e37003c00c871a8eb310b400747558b1a23123a8c59113011d0605b810a833b06bc0ce807e8e37005c349410f821e045407a804500fd071616781c48e2b068c03f4705801e005c00c865c8ddb14bc1a4437386e60652023c04700fd12ae2c285c70b750d26259834909551b4e295848109651ade2648a428d33038c476467387a2159a326c00f002e006433245e3802e006400786628adf006432745538eda10ac35c43a98a1e109433f43a7882e16ea00ac015149d0e9600a88b686fb005450e428f802a0a3a0cdc0150335003e00a800e802f005400b437b802a1c5200cc01500310dd600a87f6849f0054409424d802a202a117c0150fe9080600a87c483f700543fc407f802a01fa0e2c25f05fd026e0a3841d0261025e04b809b040507062bf895c802b1ecc37680150e3607043828a710f2a1b4a0e0c71b14e6098c53a837513e2088c52881c08387063c4254109863e0d8a07bc26712b102c60c880af84ce0c0a03dc1911341005653a876506f60e9c1ba83a9002a0b1c03d87690b0a292c50087050ad609f43aa88730d3207ec05886ed0dce038c3a883c5085e0f640d280b7021622a4087407d877224e203dc0150b4e02bc3aa807b0dda0b1c37388d701c607a453587610a3e23740f685b50a8e055c3d7807d148e1a6203ec0a101f603bc3a88601019e175a03dca7500fa01ec1be837503960bec4f8828503aa0a740ed824f01521932057ca750eca01ec00a85a700fa0bec057842b0d6e0b1c058869901d21b9c33980f70dd902c653a876508561adc0fd85e2815f00541638759014b136c21b85470af615f42da83e50a4603b4039c8ef08b1005653a8765014a15640578769002a1a6403985cd01621d5407b86ed0ade03a413a82a703d2248c26787ca81ef0a7405b8a64816302942b68761097a02c437681dd03aa1d7442686d28163005434c883d0ea101ce34c80af0ed2154c2ac8a750eca169427881090dda02c42b68761097a147c29e825906221a64057876914ea1d9403d807301ee06dc523813f0a8e0b0446e8a690e0903de0b8869914ea1d941d283a7085611ac35b89f9108e0fca058c755016203dc3ac410986fa0dd40ee810783aa145a07bc0af0ed21d5421b845d02e20c3a058ca750eca10ac35b8a6501821d4200ac0af002a1da2057ca750eca0e9c1d48a48802b07ec37680a514ea1d9400a870514d229f42bf8529120207a42d980e30ec229ac49184cf0eaa13343a084370eba1d6421586b70fe61d4200ac5530ab229d43b2837b00fa01ec1be82bf058202bc126821f002a04bc21581a5149a0c2c49184cf0ada080407c8405022502be53a876506f601ec39787ff02e206943ac812f015e02c43ea875481630e941d383f30802216c3a040a594ea0e9403e837d074e0dd41d481c502121c144fd89f10ed2029405880f705820af42b185650516))) (q (q (ReplayFast.packedGroup 6 0x97c00280ef83b21afa002c1e90d6a00140ab80ed0b6616d435d85450a32147c29a86c1091612c419286b280c302e44c782d3087a1e4c35486b508aa0c0c48c81d90d7e132c0308455029e1b0448c858b133625e427885410a32109c21087ff0f91001603585f90782186c32d860507c2085c0f88005037a03bc4bf8326832b02e44c7843d08561a22030c0610a4606542d8853d0c2215f44a2499b923225e42a14919829624942a482a482a709f42bf8919147505460a9815110460a9221ec891087923a637b84b10dd114de19584fd13dd10f616982ff0602098c0ba843d10990dce1b986c6887b098c12f8267017221dc363837303b21bd421e85b30b6a23dc2a2853514dd10f622a899b087a15f429b85b0887b10c422a8a490bf2196c1f086f7133610f4378873b07fe23a452186e8933729242fc865b13e625fc22043e18a3e0f82426c84d0d190dce261899a829f292428f88dd0a8214f42da857b0afa0e2c046814f06e5252e49085b306020bfc045894a93e313dc4f84885899e22124f9ca49143d25e61cd897893e3160450c4885880222124d4c58b05811f2e06d87ca8eab15a43aa46d38ad21b4a271c4e31471266e0ec86f492bf061418247338602071434f80fd12e60a92057c0af01721154399817912bd264e0c080c101fd263e405898f0f661be24c7c80b131d235620188d4931f0b4c4c6c2ff04c6260e0ea86de87c323742da85fb0a9215f415283e1088102be0c580ae90170b4c2b9880a91ab012c46a469f82f21a7a300c2ff0602099c12f860092fb1444475456f802e003c2b7494b829e183a491c1791295084e36180d70425246615881bb837607c2094c9f10252250a487ca1d0b26005a470c429001d23560d380db0229232e131898e8f97034c3e548c190be21c2456c7db147202b4012831a8827076c330412388260f2409148778fde21c60ea81cb03b6195a426c1d50d151b660ea86d88d3f062c2f844db947624642d8421384261b0a05cc5a705fa02e2109c0dd0d6102e634f821305a6136c0c5817901721cce43f85b10b6624a41218877054502e606280b901fa0a94154854904fe16c412187328f731ee4027813c8fe7072c14e81db03aa0a2432b435786ae0d6c26083448d3f0b4c3e0821285af1f04379421384260b5a271c1cb126d0b5e000869f05a602c416b891107b20f742a383c50b622374271869d0a321a8c19583210d421a5423d84cf11c90b5e05882d7109a1a8426183d512260f5c19588f7086a23e44de87f2909b077434642138426213438e45158a2a23ca426c0011195138e2d884e30b65202e2d882ff0a6a20b23f9c25f121d1ef61e383c902411eee51e88c3085d1e7619583dc89c710ec4de447393361f844de847309c5084e00082130d3e20f43b642138002084c34d82d30f81084e43c80c704251c862be84350b65000600087b30df61c563f78a108c0305d406445fb8a3e26a2000c0010bf61bcc0e587ef109917ee00087210eda0b4c3ab80fb04ea1b9c52982ff06020a5411b808b0296033430744dd898e13721dac1cb03b61ac2064c0c90bc1000600083b5114a1dca2eec1cb03b613163f786b0876b000443884c50e720ed42ee880a876b17ec1da81d50e290ed616983b50fe517ee2fd86010e2a012c45286c301b604440e581db01e61ac2262c4c50e721d9644887d48e73062426dc2d30601131643884c509b61004300c71503ba22943a585e50f1113163b285fb09b60ed626281d70769136e202834f09b6202a262c8a5098917ee16988a50ec6291c36f44c58f6a1c421dac0b50392230212dc4c509fe0ecc39c405b82e2268a000c001108e000438e825b05a61bbc4f987b503121c1c35c879300b61b5212dc8470ed60b4c3a780fb0dde09d43da870712fa1ef435c80b5076a1b5412d80a105290ed60e48a4c80030004130c7b30fa90006000829101f6296c16985dd04c100061da80fb0f3a1774378800105a60b5c30086f50bf6152414088230b6222b421a81890f7517ee169826181620b5c15185fb031227b4181826108c1180616b82d30c02264c355843503120c0c3dd84610b620984520400187be0b4c36389fb0f7a03ec16b85fb050200022fdc2a30bf60a92456c54f04fe0f641eb832d11a9000600083df05a61b1c37580fb132610c4474825b054a152451f47bb8606118411d898c84c308dc4c6425b85fe260c130825b11c203ba3cec0fb0427084c2eec2d3149210dc4f9879d03221eea109c8ad05a62924529897d042625a407785dd0c0a07ac05883c0915b033c3d743b58f660ed437788478fde211a1dac7b3076a1f563e286e48e831d041ec47c583961fbc0ed867a876b0ed43d987c5080a0d3c26d81d50de11f161da81d505a61ecc3e286ab03121f7418189ed140211823e2c4010f661ba41da88ad0c0310b449f8a4a876b1ecc1da8405069e0b4c26d86f10c021ef435d4601901a20d226dc2d3086e136c3e285b51046126415143b58f661004000c2d3076a00043008a5d01c6072c0ed8923053a03543ea4a5d85a60a9452dc2730a9e296614e80b707b100061ef800101c629644cb81db1245296637488ad8bca1bd2000c2d301f60a94139899705a60aa415285490b62090c411843b04fe292400086e8876b0b4c1da81dd0c031ef435543b587be03ec0998a5905a6) (ReplayFast.packedGroup 6 0x8407389bd0a3616c226fc75f0d8220340e981670f0e1e5c36e84ff091a14f42a2854b08ea148c5018a3709bd16de43786c1101a074c0b387870f2e1cdc36e416f8d06157c2b8829d004a1af438786e1061e0c2c0e583a50cc602a4053816f086216dc3f2878e8dc31b8435e870f0dda1e3443582dd04b215c43af868303aa07741d286dd0f0e05240d084ff0f06130c2d985b1086a148c47e46ed8ae21672370c6bd0e1e0c343b8817104fa15c436487830b3a1e343d082dd0b6610d421d823f056216c423084e111dd1b262e685cb0f1a22943c746bd8ae2162c2ce878c845b08b4123821e8a17075437b42d5914e1b720a7c2d50602053c17f44f989f2142c4f446b787a203cc1fb469f862a0c340d781fa8c8f15fc15988250232046c3db4399838a272432382d10731191e4df857713921f84398895e8a5b163429645158a2a1b2a193c2dd064d145628785148c8b031439e4547928210b4357451b85c61f32255c0a90581127e2c9856687cb001434d43e18a360f821ccc57705fe0c040ba87308137015404d42df843a0afa11fc2df056208fc2d8437786ee0e0c28b40eb878a20a41f180eb073103b61f283e301da1da2207c02d11510eee0fa86ec875f16742bc86c90e1a0ea6283859e82af055c3734375867e130424f42f9875e0edc4f942d781ee1dcc45386d4830310b41d485a4822f130c2a18a3113de24cc322832d07460a8c4b9864681ef001408b82f9000a045c07b82ff04c605e60ea86e0822f05e408b409586ea0254101417983020eea08bc83d02f2045c16b43bb81ee0c0208bc1790d5610ac08b417982f203dc3e080f705fe098c36c4179800a045c2e3842b0d6a1e840bc840f0d761ab4210856b08920a1403084aa822f0eec08b853f907a1be216bc0f705ad045e1dd883d0dd603dc08b44df939624720bcc0e901ee20a443982a906020bfc13f823702f2062c0c78a630d3d13662c882bf0b7e17042b48250881f09f407b82a50546259418082ff01fa08dc34f860910fe0acc3de83d8877703dc4c680f706020bfc2bb81790316098c0e289c9137e07544a7411786020bfc12f896e821300cc08440f781ee001417c80f7000a14fc3c887a1058e0b243898a0b022e273c362898114210be641e86fa842b0e4c288880682ab0e741cf899e81ef20f407b41298786241207bc12901ee0852081c5bd0836018651e85a509ca018207bc2f90b8e03dc0aa83c5000a0b3c074875711c617c42fc865b0776063c3cd8851020610cc06289590f9a136426f86b6877703a41e2892907760314207895885f300143d082c70a8e0be42ac8569059203a435e8a3d0b4a109441484310b821394298882b11051af600287a1078a1eec48286ac8a8f00143d082c708560be42ac8569059203a4471899308621ab42e082bf04a313ac128853085f300143d082c70b7e10c44714061870a018210ac1290a7e1be429f82c90e2203a4163899313ea1b0a094c2c902510836408856b147a106c2174061802e018209dc6c308521e12094c129058e14fc47086f90de22044379818f0dc61bac00282cf05a20c1413182670d8e085409d80c10d561d440eb8678825314fc47082c702521c4438488110e16070c4d2413b80d618841e086550bc217ac08289110a8e110c10689a3000600ea094c12902761ddc0c782fd060a0754504413b82520b1c09d818f13ae241a09dc983058e14fc4708a0b022e04a409d82c7050a0afc10280fb14161f5c35e8005059e0b443ab830504c6099c2a380b703aa21c417c86a88a8f0f0432a8911020a110c22f89a30f9a00841ed85470a9624d235ec6bd13af1d444274983825214fc3c281d503861b7a094c53f11c20b1c09482850efa171c51e85a5057e13a44eb4129858e14fc470880f0b8e1124142856b0b8a0afc275853f058e0a144c181810d8610a409449838a7e212c4c149f58ea20ed24ebc4210c9923862c285910e211c0e1cf870282ab05540ac88288a7f14fc16782d1107a1bac4704959939625cc0dec1bd0aa1248e3a987e08e070e744cf87528a7f0b2429f8703059e0b44470c9c90aee26fc39889590fc114fe49182c70a7e1d5e3ab818f125914fe0028767073a0e7c4cf87530ad616441b8836f06d601a4033806307420e6c22485c50a7e253c47089f50d6a045c4e7c1810277030409d48e1850a269c4c082bf09d60854470862a8a7f098c281853e9247248c167896f8aee062c0bc896e8a17142c2cf41bd837a0a9a491c30504c6248c2ce8547120925be4df89c90fc1248e0ea82838396076c4b742098506082441247f785aa248c3fb443d8b2610f24cdc593145925fe09a83d892eb001434d884712971ecc37749458b0e1c1249cc7ef0396104c50d81e48fff1bdc1a386f08e67004400486928c23275c3b9460585460a940f781ed10f914d60ed880d039619a221ec4e905890fd613e887287c311dc24d419581d20652193c57f07ea14a20cac9cf10e5053e12f8922817303a405c8939055100a60148316815f159414e4005800a0b4c05780c514921cca057c0af000903be2f5803a817325d44394061801e00644984005800a263c16980b908aa10f421586b50d5a15fc4a540058172263c21582d3087a1e4c3548005098603ba002c0b905a610f40ca879310ee1aac52986e704ea1aa422a806104ce)) (q (ReplayFast.packedGroup 6 0x42a001c07500da01dc3f48407000609d4336828104e619f40578409149e007a001c0130e66002400886690006223c336400380260024008801b0cd2000c203867d006200b4080868508ba118421881d30cb215ac1fd8565078629620e9c82d086a10ec1c581d28203004c004801100361ccc33480af0812000c20381010dfe03dc338867d005a1174230843100c210d42bf81c10a32084440a851f022d084651b802f0cee15841e1855706ba0f641eb8551022e03141c4888080c319f40188013001200b400886590f4215ac2e487b107f616ec2b280608203004c00480110e6619a40578409080e28dc4cc801f0cf903f62b583fa8007000c20480ae8007040433680130e66000c07e80e500120044203867d0cd2007e017802b0022007c10181dd099e1a044608116803f075433589110cee096400f81dd0d0213fc3f8848d0a860e2419689628203004c399800301fa1eba00fc02f098612f434088430d05000e05782a5054e102400980090022006c399818d02f60904163818f0ce205c403b807500da0d3c33482e70d0a103c33785d50cda000c4cc8100800719dc03586210bde179c01d81d50006007c335830b04b208422eac6770782184c44d87ae881f004c00880090a5219642e4830e85cf20040bd8677031a09040c788a505cd101e05783df080d0fde1a1863703e10b660ea8656815f02bc009840f0e660024008801b00ea00c401685d505b219f41f985f7016e00c40098009002226b4519866885b302dc0098009002225243e789670cc102be009840f0e6601d4018802d05b219f41f980af0cda0fdc2fbc56b0bed0fde0188013001200b400883f70cd20f0c4dd40af806200b41f980750bee15ac05783f68bef105c22942d980ee01d403682d90fd1030e061829685b3004c207873301d20024008801b00da00c4015890d01ee1f3c47183c510ae1984338843708720c7c32c82d90d0a205c2168425070a1434161868106c20c9433a42d981ee19dc40e82a5054e09044b682e7018a19dc16c857912b217c22f1c9d30539175645a866c881f004c00880090cd2006c015802d0226103c0b880b7006200b43e788cf08b916de26186808a4f1a0c26689f68a37240408b450b83ba1a02274c01300120044002866889bf1a7c187827103f509ee14a80cf04f50b7e14582de822f045c3d986f6887b0694025840102290d4e48987e084f709ec27c42fb93460bae0a6891885ab0c54187826f03f50836218820082cf04944d4412f898e270208bc1170e4a04bc3c1877101ee1a8c106828502ce062417541678ee2045c39280f70d46212c43b412f822e1c943b880f7000a1e3c351820d02ce1e342c5828505aa171c51e85a50842178c27487ef025d0bae4cb86c085ab0d4c0b3c771022e1c943af8399022e1c9407b86a302ce1e0c36088d503aa146c3a486dd0493140c429416782ce045c39282630a06218c0ee851b0f2e20fa106c1170e4a1c3c14887950a161b72100c57f0fc9074e2b983b914ed05ce073817301fd05be17685910b96203a08bc11703ba1e1a08bc11702cf075436e4117841a045c16a878d02de0b1c3af81d30b92130c3c784ff04021b0440685b70ee21534246849102ce0a9423a832d04ca21f2100c18308ba1e6c23089ed08760ee44f989bd1445074e106811705aa1e340b782c7040215c42c485870b1621ac2f1870f085a09f43608183047e074a100c20d022e088c16a878d02de0b1c3af85a509e20504387827d0402139426182a501ca1dc4248848d06560cb42a5896307b202dc07e829d08ba27b42ac84310b761e3a119c455026610ba100c2d50f1a088c2d28a3d090e145a0a0c28514720bac0a0843d14d9045e16a878d02de1e0c2e68117050a162c51c82eb0ec228f40a08421087a178a08bc2d50f060d4c360820d02de0b1c341870f022e05c4100823305de1e3c3af8771018208243dc411785aa1e0c1a986c10f1a1734106816f0d060c5412c8249022e0bc41d241178f06173416382fb0292109c21087710bc603042c385a509e2045c027837d82fe04f21a9c42b0f190b560b788390af215cc38782ed0f1d083637086a283a715fc2d9843b086a2094230820b11dd05be0b78787041a1a8c3f781d2841b05bc28d877105aa05c43af820d0f061dec1ef83098182041407f83dd122221fc22e886f06a60224073802107120cbc31685f70bde175422182e30a4d083634182010d9206de135830c82df1a0c16a81b706120df43608771074a06843c186e10d46030413686dd09fe09640b7877b117e1e3410684df0f1d06de37086a30ee20b540b8875f0d060c340db819b04021b043c180c103aa1b7408280ff13120f74230808901ce0cb43e6825d114e059c3c641b7861a1b8416a81d503b6072c36e8663101a01e403881b70b9a172c3c688030f1d1b860ed81cb0fde198a35ec56b0b79146e3c386c1101a074a16ac771061e0c2c12c81670f1a09b416a41678ebe17242e6878f0f06137c35187ef03a61e1c3cb85b70a361b0450d81670e1e1b7416e857f05c213fc2d9843511f9146e35e851a8b6f148c51181670db9146e28d85b68d7b10544f68135122116de265854308b2118427e818711f1146e1d883b90ebe130c26587e111f205dc22e44df8ebe16dc1d983b90762137c060818307ba21fc488810501fe) (q (ReplayFast.packedGroup 6 0x171c25144e18b96128a0d6c1ad0945137e2e684a286f701e4037837a89b70e7c1d085710b0a16bc3b341f58a2207d2266c4cd0e9e10ac44886b489a7006400b800f0c55133e261853a896302bc098803087d303a41f443e387c6152c25844cd92a6128a259c2d3149112c61ce83a109350d8616e8360831f063c18287c1047224b44e187f6895f146402e42e780ea0b9a256c21b00fd12a600d8566894f04c435b44a584be0b3c18144a38f661bcc25181dd0f01128e3d986f3094613fc36c44a389861db425180b710b9128e3d986f3053a0a2442744978412191a249ca3b0a5207c4072861689070b2c0ba8300856f07ec160400784ee033c06680bd000e176415b448181c61b9a23dc0e90a51119e13885c2881f0e3c18540018002137a16ac00105a906660008198864f00041934029800200a2203c0010d3d0256000809487e70004456419d80020672087c001021d0f6e0008a14833700040cd41d1800207421ddc00112610c5e0008316863b000418e437f80020dfa1d2c0010ff90e0600083808637000418d437b80020dea127c001049d0936000824c82c700040b141fb800207ea03fc00100fd0e6600087a6871f00041d243898876249422e424b892e092a128c49704a1045e1dd8116870b125c4844215842a045a1b0c4db022d02e605c811686bb1d7408b43578fb2045a1a6c755022d0d2e442811686930d2408b43478c52045a199c815022d0c8624b8a3e85cf1f4c08b42d98962045a161c985022d0a0642a811684ab278c08b4241892e163a108c8e5022d083612a811683ef201c08b41f58666045a0f9c735022d074e44a81168373201408b419783ea045a0b7c1f3022d04c61a38116824314bc08b41078a56045a080c4a5022d03f6241811681bf15a408b40af8ada045a03bc4cd022d01d6267811680db125c2984061892e07da02ec4b3022d00d62568116806312bc08b402f8952045a016c4a3022d00ae2538116803f120408b401b88f6045a009c4970699004624b84d28013125c1a54003850a0e3a000c1d300da01dc03a87e9000200c401680030cfa002407b866707fe0fcc22484e90d0d002600080030cfa19c400980090022006c330801f016e00ac51c80130012004437f820105ba070421885190a3600c4017802d111100ae0d6867d00ea01b40188013001200b40088659089205bc1f980fd0f620ff4098867500ba078c52f8680803f002400880130002000c33e801f0cb2112407e83d8803f19c400480110026006c3308001000619f400f873310fe0184015842b058e1a1444e8961000219f4018802d08620fcc1fe867508aa19dc43f85b1124e194432a865b0c2a02bc0cb83c1020a090c01a88fa815f194c31a8651000219f4018802d08620fcc1fe86750a32244433b8037020a02341ab8321064a18f434085250a4d018600084550cee21fc33e8031005a09f44b285291476080416e81c1124e039421889110486194c328865507e618d430483c107fa048433a82b7006e1384082863d011a0c841ab402b8036000443f85a7001200440098661000619f403b807500da00c4017802d0cde274c215868500560fcc1fe867500c202bc341856d07f615842ae84b3146a0afa057c9110002115433b84c111ba147c4aa815905c6249c32886550c7a0f0427a83b70a7500ae00d800110fe002400880130cc206b4001867d086216bc0308675061e0ff4018802b005a119c1b0851f063e1a0c1ed83c31009018643f85af0a32000c33e8031005e147c34188cd0d0213ec518401b8002000c33e801f003600244e980110266037c14e401f805600b41ff87e68037000c33e8001006200b4400868500c20804218801b07fe0fca00dc0010006200434280610b9a19f422a801300120044399801b07fa19d400f82d880c319f40098009002219642248060803f03044b282dd0a52080410480e5124e194c32285da803700c401689d507e6083434340038026002400880030cf6001400d8685002600440048001006200bc32c87a10b8e169451e84f108420e1428686d30d02208408b401b8026004400480030cf6000400d8675115e0c94285401b81ee19dc00980090022006c1cc86608037199c0158013005a24dc40440038a160004001801300120044330801b08561a1427d883e803707742db4003921a199c00081b3005600b445b810a8003004c00880090cd2007c00088910cd9000600080130022002400d801f0266000c2ac856513a6200434281010cfa240c0578659102e0e5450781068203004c0088009006200b41fd84310402196440b844d072a10ba057c0130012004400d88010d0a0004080831f015e01b4018802b07be240c2028659102e0b0c24983628007004c0048011000619a4057829d016e1f3c33e84010cea1f0c28540018026004400486690036007c099800300ea01b4015802d0cf600040dc87dd08621d0407ec031005a0f0c1e280fd0cf904060098011001219a400d801f000600c4015802d10ae19f41ee83d7016e03341e1866d053a042c2ac81710f8e0fea00fc0090022004c3308003003e22d43e5401f803e004c00480110cf601dc03a806d020205c418082c90cde28e40e9c7b30cd904fe09f82bc820322c4001401f8012004400986610006007c0d2802b005a22d4085401f834a00ac009802d0f96) (ReplayFast.packedGroup 6 0x16440698981049e0bcc17a81a30fe913e627c86890a621aac41e86b88a6315c40ea86a90a62200c361457183ba1afa27dc4fb0a061afc0f186a88a6313e434480e90a521ab4052855313321f3a27cc7b30d56138e3f781cb0825136620188b8896f173c18744ab8c6a0e7a231c26b0339029623180a505c60b9421b808d096d02ae05584aa811b023422e44b7886e12dc3b480ed0796262c039c51d00e5118e0528437102612f415088c4888324e434484e30d1d079651c81e4811b023422c4411896619521f8c2890ce5024e049809106c504ae14682b7025601fa1e6c32b0a9505e61b789cd0741058e3d986fa80c71dd403181dd0f15018e03181790f21018e38a86a70d9a1b1406081630f42169427883cd065a0cac51b89110a56018c25a848c80c71c5435387a102c60f34192874d0d9a1b1406087cf0efe0f641e185a509e228f418f8821015e04c420883fd00c6118c1f84411885e060c20b8a5501fd058e1e683250e9a0cac18f87150d4e03dc39481790f22137c36684c30d8a03044a4818310de05cc488877f020a11741d58163026200cc03a836282f31c5435386cd0d8a030445f850702f10f3638a86a70d9a1b1406083dc8783291427c406b83ba01aa16bc1fb057d08b621084270cfd06360408530823b108420488ba80d71dbc0ea86d509fe01ac383811d0eea063441b871c831b057441681d50ee6162c0a0876082bb0a14186830f071e08940ae8593057a072c116411d850a130c0ea86d509fe04740c6871d00060bb426c830d02d20e3a0c6c591050a075436a826310c6294429e86b909b20b0428c89a702d21af4228411d8b22130c0ea86d509fe047438e8a070a7a29440c6423f914e1dca0c6c51903aa1b5427f85bd1042037a08ec2ed038501ae035818d03860474105c2f1049a0e3c0da8314823b070c13e82c70eea15fc423869b10e6259411f89010b6609f42bf81530566186c208864b0881046e08d811d0a95070e186830f03420e3a0c6c06b0e3a0634423869b03aa154c16b418d83aa1b54433845280d7211c3b781d50daa1a6c10586b903861c744208773031a01ac3ba886b102e28f428b845d09ca10c42e0824d035211ca035c1d50daa130c49082e10afe13fc13e82dd0402240c29488dd054610d407284db04ca0f0403585f30c361cac0f8418d83aa1b543b7869b03861c74420877302f606342b8857f124201ac1ce861b04fa0b7410089030a522374151843501ca07c41e6872a8ae305c40ea877510d6205c51e851708e605541a6447385e20e3c18a420b8d36075436a886d03061c74099876f0986075436a88410ee6082c3ba886b102e28f428b8383085d082e3cd84ff05c224844f684db04ca11cc10584cc8adb1fbc3344569834206d403f4453908e1a6a16ac2d5061a06d40fd441f883e114a13dc631073d0106020827a892f010424b414f8082053a184c04106110d4e020835289f3010427c455d8082245a2a5c0410f5914c602086048a5f010430040c980820322239c04108e514ae0208962832701040c945278082183a292c0410c4514860208a028a3701044ce44db808223f2269c0411275133e020891a899b01043f044b38082177a253c0410c791136020864287c701042fc43c180820f021d0c0410be101ae020806a873f010431f439d808217821cdc04111010dc602087fa86df010443e436b80821f32190c3210b4221ac2c485870b16156c00b8019110600a41b5849486430774435858b0ae21ecc371836f064201da1b7c5a10ab60e4c24a432185ba0c821b5ca0500ed0d7e4fc83358d72223c34441f58d1603dc36541f38a4209742a041638886010432986510c6a18f41a083e082ab172440b830d061e09ac0b183850b8101a61de81b508d901060f9804080cf0ff41f8406382620ff41af40418eb601043b183a1073613ec26740418082254c03181550ece16142b584e9089216fc2dd8257070a1692031c0410ea6129c1cf839d07c50106020873f00c6131c3d986eb07420e6c0ea86d109fe14ea031c37106de0dac034806700c625340f9c7b303ba1baa020c041099a1baa020c1f300ea01020f9c4db0e32037c2598766808301040aac74f09b6001438c404189b61c643a780f70d2e0104200870281fb03f40b784b08083136c38c874f01ee1a5c3b3837106de0dac034806700c607d428d8289050e18ac0208155124604c41f881f306ca113419a84d28a371d9c3a781f50b0a159c00d875b09b6146c38c41f589b61c641b8836f06d601a4033806302aa248c09883cf03e6134c0fa875b0a37130c1d088cb03aa1b4226dc9530a36149426d8a3d0842134a292c51b0b0e169427884a712a1146e4a984de894f1334375837106de0dac034806700c6130c0ee894c8613060c184415385ba054a11fc57f047d119e20084a688ab06bc233440588aa1012204c455081110be22a842e8a1711542e844a388aa174a229c45508a5114622a845088db11b425141b18362128a0dac1b50945067e0cf84a28343068425144238846128a210c421094511ae23584a2836706cc25143ff87fe128a1fec3fd0945100e20184a2877b0ef4251446388c6128a225c44b0945111e22384a288931124251446588ca128a214c4290945109e21384a2834f069c25141ab8356128a215c42b094511a623484a289d3))))) (q (q (q (ReplayFast.packedGroup 6 0x5a600d84a907a605a20a8c3b7147a288438d8419048205441448169850e079c349408f947a10ba01ac34f07ca1a4404785a702360ec40578075076e001c3478131015e0f9434885a7006a09a42b18565050a00c4108820d0d1a07a4275888d057a038c0b483fa806b04c405785a7058e0ba41728561003e14cc01a81e905520a8c071887510450b9609880af006208440f4851913fd09a609880af05820afc3eb81690666158410884eb0419023e261811b014a0bf4039c4710a3e21a43cf855b0682023c31c86350c4e157429d853d077209a201cc4c302360bf434a83b30072147c23889b90ab615043cf84f309fe13f4253862504d2022c23040398d2a046c1d984c3014a0ca417282e313ce0ecc01c85ad00e50ca608d83b309860294390835b007216a422c408786620d1201cc53b0a82157431a85eb068a0d541ac8329010e00e21adc11b0e420ecc26180a50b6616c421d8523077e0d541ad83450e760cc44ed43bf864a1a6a003c3bf00a2046c00381d50d19001e16e857f0b62147428c82e11242080446e869b0b4e0ec437388d701c607a42048561078601743958131000e277434a4409840210c416e857f11ba22841998408877f046c34d82dd09fe130c1df840d865612421dbc3210d420edc028858b0d1e161435382dd113e0e1c08d83bf89fe130c49082e10e4227cc13284da876f162c34781d50f6a1a321d6ca3b0b6207a4257420b8a0a0d1a08dc3b700a2103408d86a704161a441318a51081a046c353886b076e01442d283ad04161a4446987950d1d082e10581c2876f103408d86a70fbe143c1d6411b881a0efc1f28691076e1a840e182c7084e10ac1d6889f0d121a6c26a8a290b4a1f4402881410d1e09f42618491065a0cac08d440d89d2137c35383db87ca1a421dfc7b30d190eee13283da876f28841d6c421084e1c6a1c6c1e300a10cbe2c283f085d702c415241cf839e014211dc543047614ea0adc5770b3a167c45788e70aea0e34011832e82a3037c2c284a8803310ec172896902a20bac0ad40178032003c00b8318874f03dc35041d986421fb20dfc1d900a101860df806082770e9c213813a874f250c21587c886bf140c29e434791de14ea193c47713e102161d984a7099a18cc1a28359010a118217cc9110822249a14dc27d05ba2092107c235041d0a562c8824f0b890556517808d0741051607b868c82071f2c0a3409586be0a52015c817039607541ca81dd012a037c015829d03b60a2417c40958b920d1c0e58155049a0bbc030809480570a6c0ed85c9068e05142c28817072a072c08183bb049a0bbc05681b5012a01842b3842f00560e9a17cc3810a2d06de1a3819d05de06da0d0c1a10d8615e441c86be83431afc17c86c50b0a172419386ab102e28f41a381a1061a09340da842f03aa0dda0d0c26d071e0ddc21781a0868f11cc187432789c61a2413e888f0d710be61d684f90d760b742d3827d055a080448081c1086214641a38689054607a416c86b305f2154c235832513a20c9a17cc52901ca2594100892109be0b742bf84c3062a0964136805109fe150c1db82f9073a10342a986450e56176a1a3c4df03660ffc187846d084e231c1df822f068d0eb61d6868909c7138c3da86aa875b13e435d82dd0afe09f446e80530a520a8c10081c101ca07a428c851d05b21acc1d6832506520c8c39643318c6a157213dc27b0661156e21a8990832305f40c883a08a6b0f5c1e483c70a95046e2bf82b30412046a297c28907011376132882e87631a9c1cfc0a50d39023e28f83410c7218d41cf88190a7a023c1d883e305ca146a1cfc4f70a0a25ec4c8839e898f02943b544638f6614d43774451814a1bc21b0c57f06c10f6e1db854285bf164c16f43af89be06cc00042838b7616f4178845083eb09c40fd41b98ab6007c2d28a3d0a2d05ee2318000827b12f428f88dd0a9217ec15286990b6903be1c7889681cf065c44b40518b861b5402883af0dbd014e0bd82e501cd014607786d5098e0144141838b00a503be0ee86da80a7060c06083dd06560cb4082813d0106014c07785ec80a31b5402886db09ba13c40dc88530d9d06e60fa86cb09be014436d84dd09e220840e182c70372130c2a682a48373038c07486d707fa06e41e883da89bb07d436584df084e1694210858711d501460fa86cb09be014419085a4898f21dc3454457880606cc08a438b8306216a03cc07905de1af41c585c084ff0b3c4d040eb878a130c418832b065a131c25282cf04be14f42a1824308ae0a8c13f80ea898f10cc076405188420142168c79f03de0b3c3d241f58daa0bf40fa87b310ee1b1a073c0e702a210ec0ad40c98a5e277c0e282d1019102c607b80b112d20e742fe8603042e0f5c1ec802301421ed40684481820e171220fc481021505a60b4841e893318641ce43ad8486131c26e83ad06b60d5401b84990e7511fe23f828b0acd171e00d807706c10ebe1d785c38f661b1a197c27b065d0ebe47380b7147207741d745b7864212a21a8c4710a3e21a424583510a7503f603a80fc893f007c24f40518a1a25f2027c051009e09f424b42b58a22143400b42af855e152415a45a1897a127628f88dd0a8a12722c7c04b0806044a1c5c41708a106c61c6838b06a9067e0d8819f00fd162607b89750f4115c61de846c8a63) (ReplayFast.packedGroup 6 0x3e145800f051a0a143d98678801f157c06c811102ba05b4212842d08c6003c11c8203034e082c031803f01ea0c2c08581df04b20e3c07181650ff208140268a67044e1de207ac0d9087a03d2101c285040607ba11cc42b02d9075e135830a81eb00fc185810b022a0e3c07a840482db080c08880d9050a05b40d381ee82db0a14101811102da156411c855f03de0a2c0ae85c503ae091a11cc1110472080c14281ef01b200fc25b84690229091e1bd840e84730a1406c811102ba080c1398239034e0c3a11cc6e50e4e010438e42038472108c214800f02ba05b408880d90abe156409980fb106e018c10184810b8a146413184bd060a1e4c2a0814d038a25e211cc0fb047225d40314239850a044411c842501b210b4007816d02ba157c2ac8273040612042e28519097a232c14981df0de908e617e816d022203642af8559131e018c10184a30b7d05b608880d9051a05b20d3c1a703f5082e10185c9041505b601f816c8417157c46985a482db045408583ed02d9080e12781a78572285a088c15d050a04440d1c7b3027d04460888758827f229c37c41118332158c09f81a70346069406c82850ab203ec01f819706920174088806312ea07be3d986e482230a541f583ef0221069e0cc821b0abe158c09f84ef034a05c40d3850d03aa212c0f741a78332068c1018063049e069c2ac852d034a128a101c1990436157c2b1813f09de069407d820309e225d44168726840714340ea897503df217c391413f8332086c12b813e83c70cac29541b7884e10844a085150b49024e04982fa835b069c0154191848e01fa0b5c0450072289a0b2c165058a0af40b5897682c70cdc1a540a3880202bc051406380c6058a0adc59f0a0213d42bb84a702b607140c8885a83430334488414b885600aa08bc1ad005700ac35c409b813614f411b823911ad03ce2b58566805703cc3d986ab00561b0c1c688870d7d03ce01588a70d85028e03a804b01fa119c1d2402b814603dc01582ad03dd028e01580f30d5e045c35582750296040405184df0d8a029435d8297019e068435f84c30bca0904359831f06950686057858b03be0734330828d07a212a20a5c6af01e600ac08b88c90d55045e2c582851472072c08f8413015602b405482ed03c61b1424f84f9015e1aea04ac5450b060f34247402b8d5a045c357802b0d8a03cc27c86bb015e15fc2e381a0805709f42e480f3036e068404a807700561aaa08bc6ad0b12001436281170b4a13a4164814a822f168c0798589000a1b1406f86ad0b2e28f408b85bb0b7e041c16387c90842052e13e82a5038a02c208bc0f3000a1b1406f82fd082e10bc09d844908960d3400f811705ed03ce07986af0296071410182c904fa0baa101c0f30d5e03dc0f7c4410f661aaa0a5c0f30d5e03dc3d986ab038a1104164827d10c20a9418082670296149a079c1ef0f661aac07984fb0d8507be07986c30f661aac2cc8579117e266435640f381e61ab40f780f30d5a080c3558a050d8a09dc0db83348407077410141ef8b92281436240f3840612f40ee86ab04d203cc2e484df058e07ec362849d011e1c84040851f03de16d40df851b0876082a079c20304d2172426f86c504da13e435986bb04ea07340ef888f0f5e198434480b701e6012c200811084db147c25e83b30a8209644e2885a84d309d4080833484071afc10185c90d8a12e426f82fd014a23fc03942038d7e0684356858b0fa22082030c0610405095613e8969128d02ee1e480bb07b101ee03d8913094a10ca126c1c70629088e111876e8483244c248848f09fa11d429a4231865a03143f84223874e1c8a108c5870421088611183768373088c0dc40518a62014210fc2d500a105061118140842328a4028418183020142106c99b00a107d64b8805083cf243c02841e3844629b2096c22302590786449805083a3074402841d98e5e01420ebc223107507260e4805080af015c028405f8446017a0eac50f00a1074e1118516838f09b4028419b8446087a0bdc223073105a6289805082bb075c028415783c201420aac58b057d054620381f502b904d6163818d03f501b612b806c823f0754028411d83b20142080c17b080d028e2e481b68137090c12288d6812705640ab408d878e10d42be836d0b5e148c20a838902aa24441eb89eb011a11741ce862f0c12008c09a80a30bb624bc08f408f8af6255a03cc3c7042e181c22640398226029c08a403580d61bba016c3a307c61922001c00303ba00e2001c3b70832000c347802d0b92023c35386a10afe0b7446e8168805b000c347869b0832105c1c183b70b4a054427886a1023a001c353841b0b7609541bb824d098609bc4298695005a0a2414381e10d2500b62b381d308de00b40808221091608c418f80928007107420c8383076e0a1446187db00060b1417481c70d4e087c0f180350d4100e635080790072172401a86a680730a141db8a3d0b4a1c6c51481410c1500d601a803880f31a84347808f076e28f438d85a509ce139408d80070d4e0a0c19781cb00f1023e2e480070d4d01e634983b7147a1c6c2d284e50d1e046c00386a70b7a01e4126808f033624dc04d411d8d42046c12086a7076200d4004811c82a30edc51e8a2103b21c6c20e81510d4e079c28f81c10d1e0a1453641e7876e28f4510871b0832)) (q (ReplayFast.packedGroup 6 0x4e20c8c43102f90266452811f03ce1c8c106830d061e0264420870d050a0164112819105ad08360f387230122091a0dac1b5130d07f613880b083e3088411941bd83e20a2414381bc83e30a740eac0d703a9079e17e826d044507560ed8268837b076c32e41ad87d21a320d4c0df0366011405881fd0625067e26d83a10a0a13dc25340d581aa0ed20c7c26f020505be27281d2821b200437140d9851a0a2c33c40d38e961e24268801b01b212c43be816f009607743b986f901a6100c0d48727000a224403c87af035a0b0c05b833d13660432069c4d101a505be00d874b09a212c43be86a50ee60f1407481d511c622ac19e8343006218e403c861d01720b8c2d581f1053e06f206cc7890e9607a40f3877d041a03640cb81e90096077437c888d01c605bc0cf818e82df1be43b9800b11661c9c0a9811281b305bc0cb81e90432012c20181dd0ee6002c37c87271166067444680e301b2042a10cc1e9041b1a9407481d483cf1e240b181e683ab22340ea420587a2077c18d416382c6028a0d4c04b116a115a069c01b09621df402581dd0ee61be400581a9014a1c9c03c819d112e22cc1c7828101a60e5a06cc0d903d7034c35841e783a207560ee86f883a31a940ddc83d0ee506ae48683088353006c0cb84b10efa029403c809506ad039e073819c80c709bc0378062834b01e407c40b1816602c403f419b91161a6a0ccc1530629004e2008012831310c4071833283031464218806282fb1464079417b824e08320bac2990526033c13c854a813b0ef404e4167878a1da41f3406d80c601b40814147867a04c43d1871e8267036c3f940e18266038202fc13300bd00ae0a3802a82c306ac015405780ae00aa06cc0d90055037606e802a82ab06a40154153834a00aa069c0d30055035e06b802a81b7036c0154143885a00aa093c127005504962d3850a8243169c2e741078b4e14ca031c5bb00c5040e2df806281f316f403140f38b82018a075c44b00c5037e27080628193041c03140b585ea018a059c2f100c502c617780628143113c03140958242018a048c2ed00c501ee2e4806280f3037c03140718b1a018a037c56b00c501662c8806280ab132443d40518b2a0582026c23d0375011e00280c8807f032438e403d81f225dc059402d8b4a28f40ea80f4804711c427f8263109612ec245854302ea0cac01640158a322364031400f888e018a006c4e900c5002e3d980c900161b8c006800f059209f415182a50f7e0dcc0588237094a09fc4d5400f801a00fc37c800b0dc603243df82c904fa0a94007825f0161003e164827d054a1efc49580b106e603dc16480150f7e00ac13e82a3054a09fc0f5853d037e003c37a807907b20f5c01180a1091202542a8401582fa0b2c181400f89aa109421688f4801b002c3ca86e28017002c015886d019203dc346800b00561f74006897500c628ac37481890f361bd4261846102a614e40ae81c90cf201ec41086f101be119a006c00b030206fa005c0c9007e1be42c480f70d1a0bf40058015007a10b4006842511ea003c0f381d0801f10b40cc842511ea242c2d2800f0a16011c05a85b900a9011e0aa875102f5003621680f70d1a003c0388047049e0032023c155134e086c47a403d8016032407b868d001e00fc37c897500c6013402382f3007901360e480510cf1011e06480f712ea018c01f86f90d1a003c026806f084a1bd40058059067623d40238090816b0aec10e81028123135407580c880b300fc21686f8808f011c12d86e8809b01fc1278166802b002c06480f70d1a003c01f86f9009a00540378125135225d41278062809b032407b868d001e01c44ba8063049e00f60aa8751043219e200ac0c901ee1a34007803f0df2162403f8057012200f402c803f0df2032407b868d0332002c00a86790336109405a82b508fa1bc442b831f144a101401c4015807e1be410e8014807b032407b807f00ae1a34026800f007e1be42c4803d00b3050c1624055858a13bc0938485063900f637a820504c6089a005c0c901ee1a34007803f0df21094005805900aa23d44ba8063049e26a40aa81250959002e064800b001b0014031400b807e1be43ac84d5019203dc34680d90ff20574007858900160554276821b00fe00f4006831f047d003642b83d70de20f0c079400b807e1be43ac815d049e032407b868d007a1354006800b005208fe0ef86f501d7098c27f88f10986150c41984910dd20eac07580750ffe0d8a01fc03f019108e624c81f0831f09d445a85f4830321b4015414f90021c1a064c181047e0324231802a819306040a780631096062406484e90069062e0e7866883031ecc11c414f90160b4c3c98239029e00ac148818b12e9053e3b9842b0ee6053c383858b0b4e0bf413982770dde142c4ba818f030109de16988470f820f92139c739005508e608f86ee831702fc3d7415384720c120a7c975059a15fc46e8301031624840a7861902a509be224806284db076c0e587ef0cb909a60e5865c84cf1ecc37a424790021c32027c27d009e0df424b4239831200aa105c0a50ef9080e212802a834f155c2b0857f075905b63d786ee817f030405f86ee82cb1c3423d877882b706cc18a413b84b2276207ac597084204ec11680f5116623d2088c421084e23ca07ac421084e193201fc88702b5) (q (ReplayFast.packedGroup 6 0x1c402784ff14ad037602784ff025d02263d986ef0f66008c02386f90112037405a81670046013c374807109fe21142a68491091a0c7c237847500861bc443988df01d20b8c1fb88aa808701d41fe813101fa0b9c1b283d100860c6a06ec6e509be1ba4011804b080606cc08081130dc6038c16e8105004e1bc41e28176811301944a540278696100405180270111019602784ff00e2008c04684dd01ba211448984cf123e0194290410580460b74082416f804605bc12b8587020d05de4fe829b04120f9c10383f6820b240401140ff80ea0ff409884b103f20d9a07cc13105ba080429481a703110376284840c81af129c26940998fe6035c06e818a809b02440ec4023809e221c011404582ae073c262403b8fe6073c1094023809a047c02280230ee6224437c4023808a0264011802f83361bba011c023005e013c01d81770d1a02fc0c1890d131224144db80ff0de21ba41e18188807721ac03d8471097202ec0bb868d017e060c4868105131224140b983dd12221bc4010854f007601bc08a85d701f207b446d417793f221e20afc41700d90266026802f00f609340f081af0161011604c86f90ee6011441e86a4808b00bc026809902a61be40ec82c70162011420f81c902ba07aa08ac2c7031a02c2084c1c703310266017804d030e21ac03d8099021100de01b81e911d1026603d886b013104261088a3d01cf080c33f4099842228f4101871b107a23d2044c04b00ea039c08a404d809e0224011807109fe01342cf80318d4a00c43b9404d809e13fc038883f009a1774044c04d005e008c03d886b0b4a0e540d2404d8f66013c0bc87b302be059c03c802f0046013c03d886b00e213fc026868d0306075437480750dde060c060886f121a216408283ab0ffe0422026c4ff10d601ec03c8101013209f426e80890766075429d823b02ee14641f180f90cbe0b1c22282a30b020132044c4ff0dde1ba402580bb10b20c7c196832b06961bc404487ce82bf1ecc0af86f9038b0ea4027415f8f6600bc011804f00e201ec01a81370d1a00c627f84dd0a9a214c246823108ea00c45118243048a1e92018c36f00620a940a6815908b9039e0af838f01cd06960e981a50396071414e81db0a5d071606b80dd0701061e09b802e82f30ea437c40a180de21ac03d8271071e02c4050416790be013a09bc15300f60c3c0fe8198805f008c0178179026e1c5c130838b0d2104de0bc802f038a008c027803f04c21a4442f81298182060c48689b701fe1c7c21880e302520cca044c0b703ce123409b87990a5500ee2f486510076110c044845a826f05c40c38137021608ac11480e3046a059a0bcc02f038a21b401140a18142040a009c36900260d8a07bc25300c100be01f80f704321a440e28023009e217c03c84c309fe1374017403186d605e2017c4c309fe1534478848d04621c5c237847500ea051c018802f03d214641538a2306dd03de0e281f104c600fc07b88610881086610c87c503de08660e281f10f2a24e2106c1e9055507c6005802282f705741c0828d02f507160f881c5004507c601f81f1107a047c372403789860c941d9895b00aa0d5401b83450e7618d42ae823a83e3098434841e792d210e441441d58766268c0c0c1810a75071608f800a837b16941018514834b28f40f885a483470e3c075810282df169451e816e81eb109c07a40718986013a011c02301be01c40e1418f836a02c20b0c06f031d018e0e380628193037c1898259019104660e3821e81930e3c07580f30a320d7a04cc9e10dc501c601180b101be06d2026c2b10566081c02681190931018e08b8310805b01e403880c901f1008e04c804f005a018c01f800d10d6052c26188cb0a32098c17f81c513be0b1c01181a481ab1bc43f78834805b0264031803f01ee046c016814b11220ffc137806f117a21dc0e4815d0cf100b6031803f013203dc08d887701320034016409980c600fc027809901ee221c05a4099813200fc027806302ca068c06a88f10e96212426c4099809e221c3d9807f823e1be2031c2610d2200fc04c800d107a1b94031807e81331c9c02783a90379018e006804f04c21a4406084c3037a13fc4f7832d0656075438b80630f9e1c7a031c86b07fa018c137806f0182130c0b98111146e24440a084d5019214ac0bf879f099901fe0a5804f037a0984348803f03aa1c5c393850700fe1c7c28387ab11c61bf4218828501320b1c2cd887280ff09bc1fe816100fe1eac37e416182c215c20eac2490e4e1f0c060814a80ff09bc037805900c601fc081402d90d600b20dec1650e4e00340db4165910e013a0a0c0ff07b2038c40f40b582361a9203fc257016a01fa09cc11701be02441874123858e0762041c131015e01d4018802f032e1394083404f84ce079c39180830f12048c21084df009e16942138944809f1fac0de81e70e46020c3c4812309be070c09c870d036a02c42bf826d0d420b1c0e58421072a1c142c384e70ede030446e8165009e02bc1f8801d0cb904e62c581410ec1048e0de876f04da06ac3504083810609b4350409980b203cc15f810304a201e2041c1cb0106026405b8a0d12920c243b74099900228e4386408390021c3451c81d503ce1c8c04c80df10021dbc2b980c1105a13d4280817312220f6448f844d02fe183408281230106) (ReplayFast.packedGroup 6 0x2e400087b30109000605e88a50ee61be444881530242000205ec8a50ee614fc35240858dc6021421a82008173229410540858dc61be42b980af07be006c51d80b906c203e412a81c1096a1ba412184d712aa021205cc82d0df1020e00d8082815b1ecc2284073832e01ca055c07b0131023e2ca808e8007081400140a982c6000a003c00701a5029e00381aa813f05a40014099823a000a04bc1f50005023e23f8002811316dc0014087800e09ea040ca21000501fe190800280ef01dc001407386ae000a00dc01b000501c60fb800280d708540014065800e0c2202ec3390005015e31d800280ab289400140539216000a027c0070e8d0116286800280770734001403783be000a01ac511000500ce24a8002805711f4001402389a2000a00fc1bf0005005e0ee8002802304e43714007890e000e00887b3000e000c01586ee80230044003819b000e01ac3774011800e00fc02784c3000e00d437780330022013c00380350dde008c00b8275018613f4279801f0e0e15fc100852901ca1cb200fc01f0006001c0e4817b006100d60038003013100ce4e0804e803f001c0b287728023001c34d801f009e12e400b802300060bf40038153014a209c0ec8a0500e607a4383834f03f6004402b809708a9007e03880170046000c003869b02a602943b580350dde09d40ec82c7011e1c8446b81e9003e1d0c01b80330c82107a01bc0170766013c1ac8055068a0c8c2554035800e1a6c001802b82ae073c2b64007800e008c027801709860594023800300561c9c09280a5006a262438b8073025100d62a381bc8057001c01180170056060c060807d10fe1e6c1c480170046013c261808d137a16c40238003123e0b8c29284ca805700ec001802b023e008c027801705c2001c05281c114761bc428c851f006d00ae001811f0076000c01a80070046013c00b84c3008e1b8c05280530b161bc40e4802b016e1e740ae89e50cf2036403986e9015a02a405380ab056e0ccc1638081086223da015c58b02ba072433c80d90055010e10188f4806b001c0b28003107a01fa015c127056e015c0154007800e000c42680070046011c3ea8003000e00d443b8064806b17940274007809e130c00380170046033443f83890f3a068403e89bd06a60b8c2d840078046011c01d80070faa0f6a003c023002e00ec0528035009e01142bf892105c2070410082dd11ba147421a805d0086001a02ec023002e0294001813300ca23bc02784c3064a295c0438354808b00ec02284410d190116001803b00ba013c261804513ca01960118017014a013c261804700e6009a02ec15701b6178a013c6f1004e1ba2022c03b016e011404f804f09860f544ae805c808b000c0f286e302ba011202ec023009e005c2618913011a034412085ff065612ca022c1c90cf2036c51c4043815e1a7201dc7af019e02f400b8023009e130c046891304820cac0ba403582ca008c023801700061c9c09081090d4900ae0aa802a802f005c01a803f022e000c02780230086184200bc023002e011c0f781650006005c01d87b300c900ee00b80b5006a052c29f40178046005c01a814b006a000c01d40358046011401a80170ee500d602e8003008a071c26f803502b601d64fc87ae808b0114035c003023d01160b28045016a000c02e806b09be20f42108427127a24fc2d2406b808a14fc05a404580d601740278887000601140d9804280d7059402e8003112201960d980430df101760118047007e1d9401183db008e000c0b28727036e11a401f80c10046013c001804702e606dc261811108ca1f3c488887f07ba14dc26a871f123e0c94253817f0c6605041a08869015d010e26f824c802f15cc00b40318286039a00bc839009d000e0e28003009e13fc00b88530ee5005e00b803109be0224001804f09fe214c0354031802e013c27f80030112214c229804f09fe0ecc03880230a86096429d851d0086137401880a500a623b40974043804601c40bc804e8063008c038804f09fe0d4200bc003022600fa001c0170ee6005c3a58031000602240118071009e13fc02e80b502ce01d4021877d01d2238c03280b880bb06cc201804b00720ed200bc0310006022426f806b0062000c26f80890842008c038804f09fe072c0da81c303f60b1c0b780a3016a059c0dc80dd0e020fd451d852912421d140f480e5015e017400b8319003a08242494017815e0a241e8829d06ba02dc00b8911091a08c41c3852a81bb137c0dc81c3058e008c02781cb00e213fc03a80ff0172076c06e40b9832a0cf405c40dd8cca027c144829d016e27bc488848d0462078a051c4df036a072c0d987ef03b608bc2c7864e803f01d425882d9003e095c0834031807e013c01180710062000c05a80470e2e13fc0b38075028e010c38f88e301d202e4032c43f0b5a22ac171853d04ca1da2021c02300e2013c27f8491091a211418f846f008500c601180470f8a0222001c071009e0374001874b0062022401180a50efa04840138151020a1c42001c0a301ba022401180a500ca000c3b541798a46288a001c04f09fe20840e5802300e2013c27f80af0006014c24684dd08de11d41f9870702ef28ec4908238814702243f78023014a072c0ed864f0cca059c05140dd80ca00fa044c08901ba044c377412f91f223dc4e3845e8227)))) (q (q (ReplayFast.packedGroup 6 0x21cc00e80e30de209bc03783fb07a200ec18d401580020584378833f01d206b40c889948027001400880b5029606ec37c40118022004c451802e80270044003801f1082004c0028138802300140038011005a1bba008c0010d1a000c3748005000e037c008884104fa018c08a86450ddd004e347883d029d001e00280070026229400084bd0a3e000c00c84df020200540008a050e010066000851f0e96005619f89950bf60a842504007800200140038013002a2814384801f14260ebc3be401580020ffc0d987af027a02dc16381d7021d004e003800500260054509888b016900560a58a1303a1004e0098075000d004e00280070002045c03380150d4a1dcc063887f0025001e0028019000e00d200cc001000a006403386f90ae6006c0d980128037001403386f90d1a00f4377401982961be4509814b0df200562b981170002004e09188dc800b1ecc0008013002a01ec00186e90066001408086e3076602ac1938019016206bc00d840502d5006e000807b006601fc0378459086201b41bc83830465006600080030dd20ecc03d803300321bc425f89b1067e00841e5801b010e02ec1b8401b80020ecc25e81b10f3604ec2a1401980f601fc03780a102060c4c218805a802b1ecc00986f900061ba41d988a71002118437181710099004e3d98001097a000c37480130002147c25e80030dd20ecc2a089eb08c210ec0b8808b00020bf40ec8525058e08dc2d040138002147c2ad83b3137215040f9850509ee099406b851a800b0e2c346400380a20d3c00280030146001400181b308060144012814a800f01cc00a86e28007005c0028051000604dc03d8101000e22443da8706800f0004028800300f604040258023026e12f4055807f0dde1b8c1938007003200a400d823307260e4400940298aaa01bc02a83f90de1001e13e814905b625a41068006803700041c1815e80330004278805308161f8c12c825d01ee23bc44c83128007000c00f87b30002147c2ad84bd069e11441ef8401027a01f400c82e3073a18d41a083e1068e141426640038002012c011815300a2206c030827104b2007c28f84bd00fe0d3c2ad853d0a8213c427b850507560ee42d28037094e004c1838633063e006c001802907ba215c4b580cf06820e6c24d402980fe1c1c01882df02560e0200dc00108a21004269813c800b005c02880050236052c05f802902da00e43d7801a8073014426f807f07fa00e2022c07f00e2169201cc26f02c201a40584029829602fc04180010a3e1ebc0e086e2800b005c0288005005200e434d88910d1900e60288005005202fc053816c805301ec03f8033147a02041018031107a1c6a002c0010052001421b8915073e11442638549111d00a61ef80058f66000428f805100fe1a34377806503821b8c00f800500a6050c01b88f501b2015c18f803b00520f5c1ee81270a9e031409a82c0804b012c26c8025007100f6000857311ba2454416815909ea1404060890d05f100b606f88a310021a34371890d012201640b086f080371f3c3784015940a0002003c02301dd0016096803b006e0dfa001c92105c2067a000c017000201440028007029601dc01f84270036000c042805c8007000c1a7800d029600fc448801f007e01e403f86e5007a035413183c505fe0c1416382cf030a040c21880ec800f00040288005029602ac03c807f003601dc00a806b0ad2001c01680b301620e3c024805d008a10841474049806e017c024809c805b003403c807f020600b4007828e800703f40014007801a01fc04881a3062100160008051000e00fc00286e504ea052c3d4803e8107052c26f8073010222441164007800201440a5801b00ee01ac00381b301060174022814b045a0216210889100a5020e01b84030096136401cc03901c1001e0008051003e046c003814b017e01dc035801b00ba13c43d7817300e61ba437184c907760b741048176800f046c0a580bf0f5e01cc371847b000d01ce26f876100e31084029406789be0262028c01700871ecc09f801e808300fc3d9803d828a1b9201aca130df1000e03c826f0262000c033402784ea01040a7400781f21bc2000c0170002002c0f74001802e1ecc0008027000d00ce03f8a3d0069009e377807b00fe01e400d8077002a01ac01a80a70d1a067401386e900ba13241d984f103021162013c0770dde01fc00d834f006e02a4013804b10ae1f3c18f80b70066042c029803b007a03c41bf40358102010a003c001000d005603c809500e5001e00f80070f6601e437c86e910021b8c02c80910a0613241d9853b002a1162003c34f114e001a000c017006a000400580a50e3e02bc00d807706c21bf401d80370cf60f441468088806b005c000807100a2252c052809f008a00d4278808311220214101864c810b224407d82fd010a13241d9809309ba026c0c98460810b02a4101856e810701dc00d845100a602bc1e7836101121b8c01b80d880a300040388045006a252c052805108a21934448820280a300040388083015e029404f84f11296006c03b836100a2234426483b30126023404d84dd0a761cec4da89bc80a302bc000801b00a61b8c1e78051011e00dc33c4071800201dc01d8071006e0c5c056801b015e0f441b08089051a26ba000c001002e00fc00587270dca0f0400f4001802e) (ReplayFast.packedGroup 3 0x7642b800680371f3c003401988f2000200ac1ed0001004e0658006802312f400040099122001a001c00303dd001e001803e800b03ec00b80410007005c00280070012004400182c7035206cc00a4003800206cc06f800306260e3c13580eb01e6092c1c2802b06f207fc02e4011800a001c00886f901be0112008c0050012001c0088019002602440134013800212f40094019835206cc06f81c706260b1c00ac7af016e107a008c0df0022063c00080030dd21304009c1b30191004606f8119021900260028011016a004c4458005002202d400386f9000201cc371827d01be01fc00186e9001200541638115054a)) (q (ReplayFast.packedGroup 2 0x3427880530a7a003c0be40218006002c0a58042800b010c001800b0296002400180110086002c0a58047001a025c3718483084e108447a84d513be21840008865059209f41d0839d002a0a94180861f0c06083c0028021055d001e05d8006804325fc003400185a2000200fc375000100160028217000d) (q (ReplayFast.packedGroup 1 0xc0058047001a01fc00282630022008417f82c702c2003c07a86f1003a0c7c00d8013000e0c140a689df00020e742ed80570032005400f804e801f) (ReplayFast.packedGroup 0 0x5c01080090086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481405 : (runProg 6 (evenMask 217) (s2481405,get4 s2481405 0) p2481405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h82 h84 h92 h94 h106 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481405 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z1015 84),Z2258,Z3424⟩,⟨Z334,(R u57 (R u27 Z1251 27) 57),(R u121 Z2525 121),Z3928⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 Z2767 56),Z4053⟩,⟨Z770,(R u101 Z1899 101),(R u57 Z3123 57),Z4147⟩⟩,⟨⟨(R u1 Z39 1),(R Z1075 u69 69),(R u110 Z2358 110),Z3524⟩,⟨(R u1 Z389 1),(R u27 Z1358 27),(R (R Z2619 u59 59) u179 179),Z3954⟩,⟨(R Z621 u5 5),Z1723,(R u56 Z2813 56),Z4072⟩,⟨Z794,(R u37 (R u7 Z1974 7) 37),(R u110 Z3192 110),Z794⟩⟩,⟨⟨Z182,(R u7 Z1146 7),Z2404,Z3666⟩,⟨Z453,(R Z1496 u94 94),(R u60 Z2655 60),Z3975⟩,⟨(R u110 Z685 110),(R (R Z1787 u3 3) u33 33),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4104⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2061 u120 120),Z3261,(R u82 (R u65 Z843 65) 82)⟩⟩,⟨⟨(R u7 Z305 7),Z1196,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3854⟩,⟨(R Z491 u106 106),Z1569,(R u37 Z2716 37),Z4016⟩,⟨(R u71 Z739 71),Z1866,(R u121 Z2942 121),Z4123⟩,⟨(R u82 Z907 82),Z2188,Z3325,(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1028,(R (R Z2275 u106 106) u124 124),Z3443⟩,⟨(R u7 Z341 7),(R u121 Z1271 121),Z2547,Z3939⟩,⟨Z590,Z1652,Z2772,Z4057⟩,⟨Z774,(R u37 Z1906 37),(R u121 Z3137 121),Z4156⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z1101 u18 18) u30 30) u150 150),(R u110 Z2370 110),Z3610⟩,⟨(R u65 Z418 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2641,Z3961⟩,⟨Z635,Z1728,Z2832,Z4078⟩,⟨Z798,(R u101 (R u71 Z2000 71) 101),Z3225,Z798⟩⟩,⟨⟨(R u84 Z186 84),(R u71 Z1163 71),Z2414,Z3696⟩,⟨Z457,(R u27 Z1554 27),(R u60 (R u56 Z2664 56) 60),Z4001⟩,⟨Z705,Z1813,(R u57 Z2925 57),Z4109⟩,⟨(R u84 (R u82 Z891 82) 84),(R u57 Z2074 57),Z3294,(R u84 (R u82 Z891 82) 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1203 u20 20),(R u110 Z2473 110),Z3898⟩,⟨(R u27 Z503 27),Z1581,(R u101 Z2736 101),Z4022⟩,⟨(R u71 Z746 71),Z1870,(R u121 Z3036 121),Z4131⟩,⟨Z917,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1049 u5 5),(R u37 Z2291 37),Z3470⟩,⟨(R u71 Z361 71),Z1288,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3945⟩,⟨(R Z596 u92 92),(R Z1656 u94 94),Z2796,Z4063⟩,⟨Z778,(R u110 (R u101 Z1933 101) 110),(R u121 Z3144 121),Z4167⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1126 u94 94),Z2382,Z3635⟩,⟨(R u65 Z427 65),(R (R Z1469 u30 30) u157 157),Z2645,Z3967⟩,⟨(R Z651 u69 69),(R Z1737 u33 33),(R Z2855 u120 120),(R Z4086 u106 106)⟩,⟨Z802,(R u56 Z2025 56),(R (R (R Z3233 u59 59) u64 64) u191 191),Z802⟩⟩,⟨⟨Z264,(R u71 Z1171 71),Z2430,Z3752⟩,⟨Z461,(R u27 Z1559 27),(R u84 Z2689 84),Z4006⟩,⟨(R u7 Z716 7),Z1819,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4115 u106 106)⟩,⟨(R u82 Z897 82),(R u121 Z2106 121),(R (R Z3315 u120 120) u124 124),(R u82 Z897 82)⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1225 84),(R u57 Z2490 57),Z3910⟩,⟨Z520,Z1589,Z2753,Z4026⟩,⟨Z758,(R u37 Z1880 37),Z3105,(R Z4135 u106 106)⟩,⟨(R (R Z940 u3 3) u20 20),Z2217,Z3384,(R (R Z940 u3 3) u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1060,(R u110 (R u101 Z2307 101) 110),Z3501⟩,⟨(R u71 Z368 71),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),Z2613,Z3950⟩,⟨Z602,(R u101 (R u65 Z1698 65) 101),Z2806,Z4068⟩,⟨Z785,Z1958,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z785⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u7 Z1137 7),Z2389,Z3651⟩,⟨Z444,Z1485,(R u60 Z2649 60),(R Z3971 u106 106)⟩,⟨(R (R Z674 u46 46) u142 142),(R Z1760 u106 106),(R u56 Z2875 56),Z4094⟩,⟨Z808,(R u56 Z2031 56),Z3246,Z808⟩⟩,⟨⟨Z291,Z1182,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3756⟩,⟨Z477,(R u27 Z1564 27),(R u37 Z2708 37),Z4010⟩,⟨(R u7 Z725 7),(R (R Z1843 u44 44) u164 164),(R u121 Z2938 121),Z4119⟩,⟨(R u84 (R u82 Z903 82) 84),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3321,(R u84 (R u82 Z903 82) 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1244 57),(R u57 Z2503 57),Z3920⟩,⟨(R Z545 u91 91),(R Z1604 u91 91),Z2762,Z4032⟩,⟨Z764,(R u101 Z1892 101),(R u57 Z3112 57),Z4141⟩,⟨(R u84 (R u82 Z999 82) 84),Z2221,Z3390,(R u84 (R u82 Z999 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R u84 Z1021 84) u92 92),Z2267,Z3425⟩,⟨(R u7 Z335 7),(R u57 Z1253 57),(R u121 Z2529 121),Z3930⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2768 56),Z4054⟩,⟨Z771,(R u101 Z1901 101),(R u57 Z3124 57),Z4148⟩⟩,⟨⟨(R u1 Z44 1),Z1076,(R u110 Z2359 110),Z3545⟩,⟨(R u1 Z392 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2621,Z3955⟩,⟨(R Z625 u5 5),Z1724,(R u56 Z2815 56),Z4073⟩,⟨Z795,(R u101 (R u71 Z1988 71) 101),(R u110 Z3198 110),Z795⟩⟩,⟨⟨(R u84 Z183 84),(R u7 Z1148 7),Z2406,Z3670⟩,⟨Z454,(R Z1497 u94 94),(R u60 (R u56 Z2658 56) 60),Z3978⟩,⟨(R u110 Z687 110),(R (R Z1788 u3 3) u33 33),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4105 u106 106)⟩,⟨(R u65 Z849 65),Z2064,Z3262,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z306 7),(R u56 Z1197 56),(R u110 Z2463 110),Z3866⟩,⟨Z493,(R u27 Z1571 27),(R Z2722 u181 181),Z4018⟩,⟨(R u71 Z740 71),Z1867,(R u121 Z2943 121),Z4128⟩,⟨(R u82 Z908 82),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327,(R u82 Z908 82)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1032,Z2276,Z3445⟩,⟨(R u7 Z342 7),(R u121 Z1279 121),(R (R Z2562 u58 58) u178 178),Z3941⟩,⟨(R Z593 u92 92),(R (R Z1653 u92 92) u94 94),Z2773,Z4058⟩,⟨Z775,(R u37 Z1908 37),(R u121 Z3138 121),Z4157⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1102 u18 18) u30 30) u150 150),(R u110 Z2371 110),Z3613⟩,⟨(R u65 Z421 65),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2642,Z3962⟩,⟨Z637,Z1729,Z2843,Z4080⟩,⟨Z799,Z2011,Z3227,Z799⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z1165 71),Z2418,Z3701⟩,⟨Z458,Z1556,Z2676,Z4002⟩,⟨(R u7 Z710 7),Z1814,(R u57 Z2926 57),Z4112⟩,⟨(R u84 (R u82 Z892 82) 84),(R u57 Z2076 57),Z3300,(R u84 (R u82 Z892 82) 84)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u84 Z1213 84),(R u110 Z2474 110),Z3902⟩,⟨(R u27 Z509 27),Z1582,(R u101 Z2742 101),Z4023⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),(R u121 Z3037 121),(R Z4132 u106 106)⟩,⟨(R u27 Z928 27),Z2201,Z3353,(R u27 Z928 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1051,(R u37 Z2294 37),Z3472⟩,⟨(R u71 Z364 71),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R u82 Z2580 82),Z3947⟩,⟨(R Z597 u92 92),(R Z1657 u92 92),Z2797,Z4064⟩,⟨Z779,(R u110 (R u101 Z1936 101) 110),(R u121 Z3149 121),Z779⟩⟩,⟨⟨Z141,Z1129,Z2383,Z3644⟩,⟨(R u65 Z428 65),(R (R Z1470 u30 30) u157 157),Z2646,Z3968⟩,⟨Z652,Z1750,(R Z2856 u120 120),Z4088⟩,⟨Z803,(R u56 Z2028 56),(R (R (R Z3234 u59 59) u64 64) u191 191),Z803⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1172 71),Z2432,Z3753⟩,⟨Z467,(R u27 Z1560 27),(R (R Z2694 u120 120) u124 124),Z4007⟩,⟨(R u7 Z720 7),Z1831,(R u121 Z2935 121),Z4116⟩,⟨(R u82 Z899 82),(R u121 Z2109 121),(R (R Z3316 u120 120) u124 124),(R u82 Z899 82)⟩⟩,⟨⟨(R u71 Z322 71),Z1235,(R u57 Z2493 57),Z3914⟩,⟨Z523,Z1594,(R u56 Z2754 56),Z4027⟩,⟨Z759,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3106 57),(R Z4138 u106 106)⟩,⟨(R u84 Z947 84),Z2218,Z3385,(R u84 Z947 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1064,(R u110 (R u101 Z2310 101) 110),Z3505⟩,⟨(R u71 Z370 71),(R u82 Z1322 82),(R (R Z2615 u59 59) u179 179),(R Z3951 u106 106)⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),(R u56 Z2807 56),Z4069⟩,⟨Z787,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z787⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u7 Z1139 7),Z2392,Z3661⟩,⟨Z447,Z1487,Z2650,Z3972⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z1763 u106 106),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4100⟩,⟨(R u1 Z823 1),Z2033,Z3258,(R u1 Z823 1)⟩⟩,⟨⟨Z293,Z1184,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3757⟩,⟨Z478,(R u27 Z1565 27),(R u37 Z2710 37),Z4011⟩,⟨(R Z728 u143 143),(R (R Z1844 u44 44) u164 164),(R u121 Z2939 121),Z4120⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322,(R u84 (R u82 Z904 82) 84)⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1245 57),(R u121 Z2516 121),(R Z3922 u106 106)⟩,⟨Z546,(R Z1605 u91 91),(R u56 Z2764 56),Z4033⟩,⟨Z765,(R u101 Z1895 101),(R u57 Z3116 57),Z4142⟩,⟨(R u84 Z1003 84),Z2222,Z3413,(R u84 Z1003 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1023,(R (R Z2270 u106 106) u124 124),Z3427⟩,⟨(R u7 Z339 7),(R u121 Z1268 121),(R u121 Z2532 121),Z3936⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 Z2769 56),Z4055⟩,⟨Z772,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z4151⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z1097 u18 18) u30 30) u150 150),(R u110 Z2365 110),Z3546⟩,⟨(R Z410 u137 137),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2632,Z3958⟩,⟨Z628,Z1726,Z2817,Z4074⟩,⟨Z796,(R u101 (R u71 Z1997 71) 101),(R (R Z3206 u94 94) u122 122),Z796⟩⟩,⟨⟨(R u84 Z184 84),(R u7 Z1149 7),Z2408,Z3689⟩,⟨Z455,(R Z1498 u94 94),(R u56 Z2659 56),Z3979⟩,⟨(R u110 Z691 110),(R (R Z1791 u3 3) u33 33),(R u57 Z2923 57),Z4106⟩,⟨(R u65 Z851 65),(R u57 Z2067 57),Z3263,(R u65 Z851 65)⟩⟩,⟨⟨(R u7 Z314 7),(R u56 Z1198 56),(R u110 Z2464 110),Z3868⟩,⟨(R u27 Z496 27),(R u27 Z1572 27),(R u101 Z2729 101),Z4019⟩,⟨(R u71 Z742 71),Z1868,(R u121 Z2944 121),Z4129⟩,⟨(R u82 Z909 82),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328,(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1044 u5 5),(R u37 Z2287 37),Z3449⟩,⟨(R u7 Z343 7),(R u121 Z1280 121),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3942⟩,⟨Z594,(R (R Z1654 u92 92) u94 94),Z2784,Z4059⟩,⟨Z776,(R u37 Z1911 37),(R u121 Z3142 121),Z4160⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u82 Z1103 82),(R u110 Z2375 110),Z3632⟩,⟨(R u65 Z422 65),Z1447,Z2643,Z3964⟩,⟨Z644,Z1732,Z2847,Z4083⟩,⟨Z800,Z2022,Z3231,Z800⟩⟩,⟨⟨Z247,(R u71 Z1167 71),Z2420,Z3703⟩,⟨Z459,Z1557,(R u84 Z2677 84),Z4004⟩,⟨(R u7 Z713 7),Z1817,(R u57 Z2927 57),Z4113⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z2086 u33 33),Z3306,(R u84 (R u82 Z894 82) 84)⟩⟩,⟨⟨(R u71 Z319 71),(R u84 Z1219 84),Z2486,Z3904⟩,⟨(R u27 Z512 27),Z1583,(R u101 Z2745 101),Z4024⟩,⟨(R u71 Z749 71),(R u37 Z1875 37),(R u121 Z3039 121),(R Z4133 u106 106)⟩,⟨(R u27 Z932 27),Z2203,Z3375,(R u27 Z932 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1054,(R (R Z2299 u46 46) u173 173),Z3475⟩,⟨(R u71 Z365 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2588 u122 122),Z3948⟩,⟨(R Z598 u92 92),(R (R Z1658 u92 92) u94 94),Z2799,Z4066⟩,⟨Z780,(R u110 (R u101 Z1939 101) 110),(R u121 Z3150 121),Z780⟩⟩,⟨⟨Z156,(R u7 Z1132 7),Z2385,Z3645⟩,⟨Z436,(R (R Z1471 u30 30) u157 157),Z2647,Z3969⟩,⟨Z653,Z1751,(R u56 Z2863 56),Z4090⟩,⟨Z804,Z2029,(R (R (R Z3236 u59 59) u64 64) u191 191),Z804⟩⟩,⟨⟨Z284,(R u71 Z1174 71),Z2435,Z3754⟩,⟨Z469,Z1562,Z2700,(R Z4008 u106 106)⟩,⟨(R u7 Z722 7),(R (R Z1839 u44 44) u164 164),(R u121 Z2936 121),Z4117⟩,⟨(R u84 (R u82 Z901 82) 84),Z2126,Z3318,(R u84 (R u82 Z901 82) 84)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 (R u27 Z1239 27) 57),(R u57 Z2497 57),Z3916⟩,⟨Z526,Z1595,(R u56 Z2755 56),Z4028⟩,⟨Z761,(R u101 Z1889 101),(R u57 Z3110 57),(R Z4139 u106 106)⟩,⟨(R u84 Z950 84),Z2219,Z3386,(R u84 Z950 84)⟩⟩⟩,⟨⟨⟨Z35,Z1067,(R u110 (R u101 Z2311 101) 110),Z3506⟩,⟨Z386,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2616 u59 59) u179 179),Z3952⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),(R u56 Z2808 56),(R Z4070 u106 106)⟩,⟨Z790,(R u37 (R u7 Z1971 7) 37),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190),Z790⟩⟩,⟨⟨Z178,(R u7 Z1141 7),Z2394,Z3663⟩,⟨Z450,(R Z1494 u94 94),(R u60 (R u56 Z2652 56) 60),Z3973⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1765,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4102⟩,⟨(R u1 Z827 1),Z2055,Z3259,(R u1 Z827 1)⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z1186 56),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3823⟩,⟨Z483,(R u27 Z1566 27),(R u37 Z2712 37),Z4012⟩,⟨(R u71 Z733 71),Z1852,(R u121 Z2940 121),Z4121⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3323,(R u84 (R u82 Z905 82) 84)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 (R u27 Z1248 27) 57),(R u121 Z2519 121),Z3924⟩,⟨Z547,Z1606,(R u56 Z2765 56),Z4050⟩,⟨Z768,(R u101 Z1896 101),(R u57 Z3117 57),Z4145⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2254,Z3415,(R u84 (R u82 Z1008 82) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1025,(R (R Z2272 u106 106) u124 124),Z3430⟩,⟨(R u7 Z340 7),(R u121 Z1270 121),Z2541,Z3938⟩,⟨Z579,Z1641,Z2771,(R Z4056 u106 106)⟩,⟨Z773,Z1905,(R u121 Z3136 121),Z4153⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1099 u18 18) u150 150),(R u110 Z2369 110),Z3551⟩,⟨(R u65 Z415 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2633,Z3959⟩,⟨Z631,Z1727,Z2821,Z4077⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),Z3211,Z797⟩⟩,⟨⟨Z185,(R u71 Z1158 71),Z2411,Z3690⟩,⟨Z456,Z1553,(R u60 Z2661 60),Z3999⟩,⟨(R Z699 u94 94),Z1799,(R u57 Z2924 57),Z4108⟩,⟨(R u65 Z856 65),(R u57 Z2070 57),Z3293,(R u65 Z856 65)⟩⟩,⟨⟨(R u7 Z315 7),(R u56 Z1202 56),Z2469,Z3896⟩,⟨(R u27 Z499 27),Z1577,(R u101 Z2732 101),Z4021⟩,⟨(R u71 Z745 71),Z1869,(R (R u121 Z2945 121) u122 122),Z4130⟩,⟨(R u82 Z910 82),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351,(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1046 u5 5),(R u37 Z2290 37),Z3469⟩,⟨(R u7 Z344 7),(R Z1282 u91 91),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3944⟩,⟨(R Z595 u92 92),(R (R Z1655 u92 92) u94 94),Z2788,Z4060⟩,⟨Z777,(R u101 Z1932 101),(R u121 Z3143 121),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u82 Z1109 82),(R u110 (R Z2377 u106 106) 110),Z3633⟩,⟨(R u65 Z424 65),(R (R Z1468 u30 30) u157 157),Z2644,Z3965⟩,⟨(R Z647 u69 69),(R Z1735 u33 33),Z2850,Z4084⟩,⟨Z801,(R u56 Z2023 56),(R (R (R Z3232 u59 59) u64 64) u191 191),Z801⟩⟩,⟨⟨Z261,(R u71 Z1169 71),Z2427,Z3750⟩,⟨Z460,(R u27 Z1558 27),(R u84 Z2683 84),Z4005⟩,⟨(R u7 Z714 7),Z1818,(R u57 Z2928 57),(R Z4114 u106 106)⟩,⟨(R u82 Z895 82),(R u121 Z2102 121),(R (R Z3311 u120 120) u124 124),(R u82 Z895 82)⟩⟩,⟨⟨(R u71 Z320 71),Z1222,Z2488,Z3908⟩,⟨(R Z515 u3 3),Z1588,Z2748,(R Z4025 u106 106)⟩,⟨Z754,(R u37 Z1879 37),(R (R Z3050 u91 91) u124 124),(R Z4134 u106 106)⟩,⟨(R u27 Z935 27),Z2214,Z3382,(R u27 Z935 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1058,(R u110 (R u101 Z2304 101) 110),Z3500⟩,⟨(R u71 Z367 71),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),Z2594,Z3949⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120),Z4067⟩,⟨Z782,(R u110 (R u101 Z1940 101) 110),Z3158,Z782⟩⟩,⟨⟨Z159,(R u7 Z1135 7),Z2388,Z3649⟩,⟨Z440,(R Z1473 u157 157),(R u56 Z2648 56),Z3970⟩,⟨Z663,Z1754,(R u56 Z2869 56),Z4092⟩,⟨Z806,(R u56 Z2030 56),Z3240,Z806⟩⟩,⟨⟨Z287,(R u71 Z1175 71),Z2444,Z3755⟩,⟨Z472,Z1563,(R u37 Z2703 37),Z4009⟩,⟨(R u7 Z723 7),(R (R Z1840 u44 44) u164 164),(R u121 Z2937 121),Z4118⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3319,(R u84 (R u82 Z902 82) 84)⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1242 57),(R u57 Z2499 57),Z3919⟩,⟨(R Z540 u91 91),(R Z1600 u91 91),(R u56 Z2757 56),Z4029⟩,⟨Z762,(R u101 Z1891 101),(R u57 Z3111 57),Z4140⟩,⟨(R Z969 u91 91),Z2220,Z3388,(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1072 u69 69),(R u101 Z2317 101),Z3519⟩,⟨Z387,(R u27 Z1352 27),(R (R Z2618 u59 59) u179 179),Z3953⟩,⟨(R Z620 u5 5),Z1712,(R u56 Z2811 56),Z4071⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190),Z791⟩⟩,⟨⟨(R u84 Z181 84),(R u7 Z1145 7),Z2401,Z3665⟩,⟨Z452,(R Z1495 u94 94),(R u56 Z2653 56),Z3974⟩,⟨(R u110 Z682 110),Z1773,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4103⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z2060 u120 120),Z3260,(R u82 (R u65 Z840 65) 82)⟩⟩,⟨⟨(R Z298 u69 69),(R u56 Z1191 56),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R Z488 u106 106),Z1568,(R u37 Z2714 37),Z4015⟩,⟨(R u71 Z736 71),Z1865,(R u121 Z2941 121),Z4122⟩,⟨(R u84 (R u82 Z906 82) 84),Z2170,Z3324,(R u84 (R u82 Z906 82) 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 (R u27 Z1250 27) 57),(R u121 Z2523 121),Z3926⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u56 Z2766 56),Z4052⟩,⟨Z769,(R u101 Z1898 101),(R u57 Z3118 57),Z4146⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2256,Z3417,(R u84 (R u82 Z1009 82) 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481405 ok2481405)
