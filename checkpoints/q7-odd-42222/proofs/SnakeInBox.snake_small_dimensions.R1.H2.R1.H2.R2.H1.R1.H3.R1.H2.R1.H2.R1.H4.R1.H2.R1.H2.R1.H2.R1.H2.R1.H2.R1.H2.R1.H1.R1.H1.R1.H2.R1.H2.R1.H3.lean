import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008894837821505688) (lf 17047142454) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021021) (lf 121510733455517)) (node (node (lf 385041) (lf 3473751) (lf 385041) (lf 385041)) (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 8412670170696942895236) (lf 108203214755541699262988326)) (node (node (lf 117110136348821) (lf 11543085063) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 1712335) (lf 130307430383788)) (node (node (lf 1286173) (lf 17046929436) (lf 1286173) (lf 1286173)) (lf 11437512784544503578646) (lf 48934106603593) (lf 8389599297))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 24741763391523) (lf 1597504) (lf 24741763391523) (lf 24741763391523)) (lf 11732417495893935505438) (lf 52232909938719)) (node (node (lf 2214731785) (lf 3375461) (lf 2214731785) (lf 2214731785)) (node (lf 15637749927) (lf 138553498501216) (lf 15637749927) (lf 15637749927)) (lf 57729259970569) (lf 57731273498665)) (node (node (lf 84023517438318590189256710) (lf 14362402902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416572945) (lf 1728595) (lf 860209)) (node (node (lf 86322065875085) (lf 136350717116456) (lf 86322065875085) (lf 86322065875085)) (lf 12148088985) (lf 103972048137830297584173128) (lf 3350935))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 14362001475) (lf 125905424130211) (lf 125905424130211)) (lf 11806208975238779502624) (lf 6913040483)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (lf 102266259734699) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 18143619751945) (lf 102264782405656) (lf 18143619751945) (lf 18143619751945)) (lf 3691405331) (lf 51133264076869) (lf 1728691)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 136903762026649) (lf 3211535))) (node (node (node (lf 110511187435657) (lf 3195211) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412526040113556504708) (lf 125357748158536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021381) (lf 130307766132963)) (node (node (lf 29139004465157) (lf 3539321) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 6241755205) (lf 7315742821)) (node (node (lf 32437539397651) (lf 98966515908636) (lf 32437539397651) (lf 32437539397651)) (lf 11363464594523139899412) (lf 990909030104334484) (lf 8255135803)) (node (node (lf 18143888220177) (lf 138550545711156) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860061) (lf 53332555817045) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 139100905906333) (lf 123709890928797)) (node (node (lf 9961593105864873607174) (lf 3342681) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98530627489893313900199942) (lf 128108608643239)) (node (node (lf 7822230218758660702340) (lf 12214919222) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715651750) (lf 5436448841) (lf 7449960495)) (node (node (lf 33537319477269) (lf 102265856147496) (lf 33537319477269) (lf 33537319477269)) (lf 12819292339) (lf 53332287348761) (lf 991329))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 14227767360) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 6510338141)) (node (node (lf 10805715081) (lf 3506533) (lf 10805715081) (lf 10805715081)) (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 99135754527523827993837576) (lf 66527500755017)) (node (node (lf 118209782161559) (lf 15301927012) (lf 118209782161559) (lf 118209782161559)) (lf 97318524526761) (lf 6107619411) (lf 974947)) (node (node (lf 103914654638229) (lf 100067101294636) (lf 103914654638229) (lf 103914654638229)) (lf 100067639099544) (lf 136903762043093) (lf 3514795))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 15301640259) (lf 95119098552453) (lf 95119098552453)) (lf 811075) (lf 6913024035)) (node (node (lf 15944596496403) (lf 3391859) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238059478307602444) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 10330573011789929414664) (lf 109961363914776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170899) (lf 12544182333624451366932) (lf 8121147447)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 136903761928345) (lf 3326223))) (node (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 56627600613411) (lf 17047289928) (lf 56627600613411) (lf 56627600613411)) (lf 117111747322053) (lf 130307766132933)) (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 14832771277) (lf 7315693645)) (node (node (lf 50031738740763) (lf 10469531676) (lf 50031738740763) (lf 50031738740763)) (lf 12148170901) (lf 103367511432038939215151126) (lf 139104127525053)) (node (node (lf 35736342700049) (lf 12214362166) (lf 35736342700049) (lf 35736342700049)) (lf 35738221912093) (lf 53332555767885) (lf 3391773)))) (node (node (node (node (lf 1597587) (lf 3522861) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 139103053717709)) (node (node (lf 1302663) (lf 3162463) (lf 1302663) (lf 1302663)) (node (lf 57727112241161) (lf 125358687682646) (lf 57727112241161) (lf 57727112241161)) (lf 7896134315035445444742) (lf 1071984270166999238)) (node (node (lf 30238247673875) (lf 1105984) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 85835946946058649289785356) (lf 109962437656616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015642742935) (lf 53332287332425) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902597) (lf 15435874368) (lf 29139809902597) (lf 29139809902597)) (lf 140200551833759) (lf 106389051217826615441096736)) (node (node (lf 14027071633) (lf 3457383) (lf 14027071633) (lf 14027071633)) (node (lf 58827831877675) (lf 17047535718) (lf 58827831877675) (lf 58827831877675)) (lf 119310502125765) (lf 7047258153)) (node (node (lf 7896026202252887867526) (lf 16912539772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 97318323159184) (lf 14698586323) (lf 1007699)) (node (node (lf 8117414157133615939732) (lf 109962706092076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136351522816152) (lf 123709622509721) (lf 3227913))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413499013) (lf 16912449603) (lf 99517413499013) (lf 99517413499013)) (lf 1859779) (lf 1035953273856082082)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125925) (lf 876635) (lf 128108474212521)) (node (node (lf 10268893333) (lf 123155503644696) (lf 10268893333) (lf 10268893333)) (lf 12550824099) (lf 119311307530389) (lf 13798705064517816729654)) (node (node (lf 10671579287) (lf 12080242740) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 6376104027) (lf 3227927))) (node (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540137507) (lf 15033172047) (lf 56628540137507) (lf 56628540137507)) (lf 117111478853765) (lf 1044961022799544484)) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 13758931085) (lf 68726792429645)) (node (node (lf 120407194837147) (lf 13892812828) (lf 120407194837147) (lf 120407194837147)) (lf 12685058197) (lf 119311441748167) (lf 139104060407996)) (node (node (lf 87046201075363972919820304) (lf 13893025846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810925) (lf 51132995575837) (lf 3244321)))) (node (node (node (node (lf 872488965) (lf 3473717) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (lf 35738356211759) (lf 9298167940976811344076)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 10920940892388331929608) (lf 17047404630) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 40136939708425) (lf 1908841)) (node (node (lf 47832447000599) (lf 1695879) (lf 47832447000599) (lf 47832447000599)) (lf 26941055115281) (lf 123709085524113) (lf 7449976913)) (node (node (lf 85837127663781805736230924) (lf 117659019165736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16711606453) (lf 66526426865689) (lf 3252619))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260897) (lf 123709823778976)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 96218878664867) (lf 119311039013061) (lf 8121032777)) (node (node (lf 18143619768341) (lf 92369177608216) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 14698569875) (lf 679987)) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 13422420040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042054213) (lf 13134568226422340206660)) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (lf 130304812884133) (lf 1794243) (lf 7449960491)) (node (node (lf 14563877013) (lf 138548666662936) (lf 14563877013) (lf 14563877013)) (lf 11363464594523139899412) (lf 121510599237781) (lf 16712016089)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 14832853147) (lf 3424537))) (node (node (node (lf 95117487743109) (lf 3490133) (lf 95117487743109) (lf 95117487743109)) (node (lf 88859811120685952352403462) (lf 16912449615) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840311429) (lf 65427854647335)) (node (node (lf 117108257235077) (lf 10469212167) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 663631) (lf 139104127590573)) (node (node (lf 120409073868947) (lf 125354795368476) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 118761685827734) (lf 2089150)) (node (node (lf 123705863938201) (lf 125356540198966) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 123709890978005) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3506473) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 12482773050) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103915996946589) (lf 139103053766813)) (node (node (lf 647185) (lf 3490135) (lf 647185) (lf 647185)) (node (lf 127005875298467) (lf 123159530176596) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172895966150788) (lf 108203214782563847118569510)) (node (node (lf 117110136283269) (lf 11543830572) (lf 117110136283269) (lf 117110136283269)) (lf 12819226791) (lf 1695943) (lf 138554371571884)) (node (node (lf 18143888236565) (lf 94569274638376) (lf 18143888236565) (lf 18143888236565)) (lf 11437512780695877238806) (lf 66526426882133) (lf 1024097))) (node (node (node (lf 4630618117) (lf 3473719) (lf 4630618117) (lf 4630618117)) (node (lf 29139809902627) (lf 13422362688) (lf 29139809902627) (lf 29139809902627)) (lf 11732412989545260630046) (lf 12913153249393756454942)) (node (node (lf 3288473609) (lf 3391845) (lf 3288473609) (lf 3288473609)) (node (lf 15637749925) (lf 17047486560) (lf 15637749925) (lf 15637749925)) (lf 99135754527527676485877828) (lf 8121032807)) (node (node (lf 84023517546408279781031942) (lf 15033171975) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477609) (lf 5839167571) (lf 663601)) (node (node (lf 103914386186389) (lf 138549740404776) (lf 103914386186389) (lf 103914386186389)) (lf 16711590057) (lf 103972048137830297584074776) (lf 3416479))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 14362894422) (lf 99517413499043) (lf 99517413499043)) (lf 565315) (lf 7181475939)) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 48930482233353) (lf 10201071640) (lf 48930482233353) (lf 48930482233353)) (lf 12282405043) (lf 48933972254741) (lf 15168323762)) (node (node (lf 4228112411) (lf 138550008840236) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 136904298930377) (lf 3244303))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855876) (lf 126457259802696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97926090784102505085681668) (lf 128108474425509)) (node (node (lf 46731190509573) (lf 3187075) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 7315497029) (lf 68726792478821)) (node (node (lf 50029725442067) (lf 100066027552796) (lf 50029725442067) (lf 50029725442067)) (lf 1387141674136010772) (lf 990910679573102740) (lf 2072701)) (node (node (lf 35736342732825) (lf 17047126068) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 68725718605909) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 12482895930) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 139103322218701)) (node (node (lf 1187975) (lf 3359067) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 131407277777095)) (node (node (lf 7822230220957683957892) (lf 12482723847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 6510223433) (lf 7449927727)) (node (node (lf 51129505521685) (lf 11274813480) (lf 51129505521685) (lf 51129505521685)) (lf 12282388647) (lf 66526426882121) (lf 991297))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 14362001472) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 53332690051105)) (node (node (lf 11879456905) (lf 3539301) (lf 11879456905) (lf 11879456905)) (node (lf 32438747504683) (lf 17047519332) (lf 32438747504683) (lf 32438747504683)) (lf 99135754527527676485877768) (lf 57731273269289)) (node (node (lf 118209782145171) (lf 16643981319) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 5839151123) (lf 974931)) (node (node (lf 121506572181645) (lf 102266124582956) (lf 121506572181645) (lf 121506572181645)) (lf 136351657132200) (lf 119311441764505) (lf 3547567))) (node (node (node (lf 22541666164741) (lf 3342661) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905692598437) (lf 15302418532) (lf 125905692598437) (lf 125905692598437)) (lf 1614019) (lf 15504023779)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577771) (lf 647245) (lf 128108608430249)) (node (node (lf 10330573015638421454856) (lf 10201194520) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550856883) (lf 12544200348022960848916) (lf 7986798679)) (node (node (lf 10805829787) (lf 12080119860) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 8265118743802991411352) (lf 3358995))) (node (node (node (lf 24740957921293) (lf 3211601) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724216359) (lf 14227767375) (lf 30239724216359) (lf 30239724216359)) (lf 125907840344261) (lf 130307766132901)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (lf 3154468903) (lf 15906513101) (lf 7315693613)) (node (node (lf 10404368998033204142098) (lf 13087506460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 103367511405016791359471638) (lf 16980476124)) (node (node (lf 53328528744465) (lf 13087719478) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311917) (lf 68725987057749) (lf 3490077)))) (node (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 121510330736797)) (node (node (lf 1433735) (lf 3211615) (lf 1433735) (lf 1433735)) (node (lf 10920688686960707141640) (lf 126458199326806) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8486430125394151096454) (lf 1071984270166999206)) (node (node (lf 47830433718291) (lf 1597575) (lf 47830433718291) (lf 47830433718291)) (lf 3288719401) (lf 123709085556937) (lf 131407076245678)) (node (node (lf 85837127663781805736280084) (lf 11274936360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855784546461073558) (lf 53332287332377) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 16643981376) (lf 55528894308389) (lf 55528894308389)) (lf 860289795624386718) (lf 123709823844560)) (node (node (lf 14027202705) (lf 3539303) (lf 14027202705) (lf 14027202705)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 66527500738633)) (node (node (lf 7896026205551489900678) (lf 2080775) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1466419) (lf 14295916691) (lf 1007667)) (node (node (lf 8117414157133615939724) (lf 11543371820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 136903762043081) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229502117) (lf 16913031292) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 1876069)) (node (node (lf 46732801122323) (lf 3342711) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125901) (lf 12175328519692063703106) (lf 136904835670185)) (node (node (lf 10805780631) (lf 125354526933016) (lf 10805780631) (lf 10805780631)) (lf 12550824083) (lf 121510330785989) (lf 2039929)) (node (node (lf 12819095707) (lf 13893009460) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 6241869851) (lf 3277079))) (node (node (node (lf 9887797112474236461060) (lf 3391829) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 56628540203047) (lf 15301640271) (lf 56628540203047) (lf 56628540203047)) (lf 125907571875973) (lf 1062975421309026468)) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (lf 7449468967) (lf 15906611405) (lf 68726792429613)) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (lf 12148056213) (lf 118761685926086) (lf 139104060407996)) (node (node (lf 123705863954589) (lf 116560447045686) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810909) (lf 68725718556701) (lf 3211559)))) (node (node (node (node (lf 1409359877) (lf 3506485) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 138550948364346) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 8265136760400524181660)) (node (node (lf 1140957193) (lf 3342687) (lf 1140957193) (lf 1140957193)) (node (lf 10920940892388331913224) (lf 125359358771296) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 48933166964745) (lf 7047274597)) (node (node (lf 47830836371475) (lf 14227767303) (lf 47830836371475) (lf 47830836371475)) (lf 3288703017) (lf 1008921229322191048) (lf 7449976881)) (node (node (lf 88521223397525) (lf 123156577386536) (lf 88521223397525) (lf 88521223397525)) (lf 12282306713) (lf 53332287234073) (lf 3285391))) (node (node (node (lf 188423) (lf 3473729) (lf 188423) (lf 188423)) (node (lf 55528357404677) (lf 1597519) (lf 55528357404677) (lf 55528357404677)) (lf 4362592317) (lf 123709555343520)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 102816082665643) (lf 128107132035269) (lf 8121032745)) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 8043744303020015894674) (lf 13651140118577370775602)) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550600218) (lf 123709622493337) (lf 3244301))) (node (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855906) (lf 116561655005256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 46734143692805) (lf 13134568226422340206628)) (node (node (lf 29138736029701) (lf 3449251) (lf 29138736029701) (lf 29138736029701)) (lf 6936768500368374268044) (lf 119860593524930) (lf 7181459499)) (node (node (lf 7969714099905612644488) (lf 17046896664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125476) (lf 990910679573217476) (lf 16712007896)) (node (node (lf 18144022470681) (lf 125356405981236) (lf 18144022470681) (lf 18144022470681)) (lf 33539064504365) (lf 14698569883) (lf 3473689))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 127004935774371) (lf 16913129596) (lf 127004935774371) (lf 127004935774371)) (lf 125908377182341) (lf 108203214782563847118798918)) (node (node (lf 117110136316053) (lf 10470088732) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 647239) (lf 130307497500845)) (node (node (lf 837756402579759250) (lf 126454307012636) (lf 837756402579759250) (lf 837756402579759250)) (lf 65425170161687) (lf 118211594469526) (lf 17114710206)) (node (node (lf 123705863938193) (lf 126456051843126) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021045) (lf 139103322218715) (lf 3375401))))) (node (node (node (node (node (lf 1204357) (lf 3522857) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 12482797626) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100905971885) (lf 123709890928845)) (node (node (lf 647199) (lf 3539287) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 131407277777123)) (node (node (lf 6641530511650192507012) (lf 12080701492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 1958095) (lf 1957999)) (node (node (lf 18143888236557) (lf 98967321215016) (lf 18143888236557) (lf 18143888236557)) (lf 11437512784544503480342) (lf 48934106603545) (lf 1024065))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969251) (lf 647232) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 12913148743045081579550)) (node (node (lf 5435957257) (lf 3424613) (lf 5435957257) (lf 5435957257)) (node (lf 15637815465) (lf 126459138850916) (lf 15637815465) (lf 15637815465)) (lf 99135164195684672269221896) (lf 7047274569)) (node (node (lf 118207768879251) (lf 15033491552) (lf 118207768879251) (lf 118207768879251)) (lf 3288670225) (lf 6107603027) (lf 13577299093589848621104)) (node (node (lf 121506572230805) (lf 17047027752) (lf 121506572230805) (lf 121506572230805)) (lf 16711590041) (lf 123709622509781) (lf 3449251))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 15033172035) (lf 125905692565667) (lf 125905692565667)) (lf 581699) (lf 6778806307)) (node (node (lf 14161240211) (lf 3539313) (lf 14161240211) (lf 14161240211)) (lf 90673421238059478307651620) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 10330320810210796666888) (lf 10201096216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 12544200349672429731908) (lf 8121147495)) (node (node (lf 4228112407) (lf 17047060524) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 123709622395033) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3260747) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (lf 97926681079912863791333380) (lf 130307497681093)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 5167947789) (lf 59930565189677)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (lf 12685058227) (lf 1761367) (lf 68727731888189)) (node (node (lf 53328528777241) (lf 102266795671606) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 51133398294557) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 13893058618) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913244) (lf 123709890863261)) (node (node (lf 1302673) (lf 3244381) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 17047388244) (lf 26940786663461) (lf 26940786663461)) (lf 98531217821735768159698950) (lf 131407143526599)) (node (node (lf 1237015) (lf 12483354682) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 53331750363153) (lf 61030076833839)) (node (node (lf 51129505521677) (lf 11274838056) (lf 51129505521677) (lf 51129505521677)) (lf 12819292327) (lf 48934106505241) (lf 8120967233))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (node (lf 24741763391493) (lf 15033172032) (lf 24741763391493) (lf 24741763391493)) (lf 140200551866527) (lf 6510338129)) (node (node (lf 14026940553) (lf 3359079) (lf 14026940553) (lf 14026940553)) (node (lf 58827026571307) (lf 136354877866086) (lf 58827026571307) (lf 58827026571307)) (lf 99135754527527676485861384) (lf 8121032805)) (node (node (lf 6715326495144419672198) (lf 16644104312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318457409704) (lf 6107586579) (lf 974899)) (node (node (lf 121508719730837) (lf 11543248940) (lf 121508719730837) (lf 121508719730837)) (lf 136351657132184) (lf 123709622509769) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229469349) (lf 16643981379) (lf 125906229469349) (lf 125906229469349)) (lf 1630403) (lf 15369789603)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 103915460059301) (lf 745551) (lf 136904835899593)) (node (node (lf 10330573015638421438472) (lf 116558433779736) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282388643) (lf 12544200349672429617172) (lf 7986798647)) (node (node (lf 10805829783) (lf 13087703092) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 9150562459341049888920) (lf 3391763))) (node (node (node (lf 42334217707533) (lf 3244369) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628003282983) (lf 14228774996) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342661) (lf 1062977070778040516)) (node (node (lf 99516339626131) (lf 3441021) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 14832738501) (lf 8389500973)) (node (node (lf 10404369013426501148690) (lf 109961632350236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 99517816152213) (lf 103367511432038939215052822) (lf 16980476092)) (node (node (lf 53330676293657) (lf 109963377180726) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 53332555767837) (lf 3522845)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (lf 35738356244527) (lf 139103053717661)) (node (node (lf 1433759) (lf 3244383) (lf 1433759) (lf 1433759)) (node (lf 10920940892388331929636) (lf 136353804124246) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8486466157489704943750) (lf 1044962122311188646)) (node (node (lf 30238650343447) (lf 13422878792) (lf 30238650343447) (lf 30238650343447)) (lf 4362477615) (lf 114912724066449) (lf 139654017433774)) (node (node (lf 85837127663781805736280076) (lf 13892911144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12282405033) (lf 66526426865737) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969221) (lf 16912449600) (lf 55528088969221) (lf 55528088969221)) (lf 1144019320927797406) (lf 1013430876934635680)) (node (node (lf 7674638256168252833928) (lf 3441003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 10994736874783114616866) (lf 17047683192) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107132035271) (lf 66527500738601)) (node (node (lf 7896026205551422750854) (lf 2080903) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691421747) (lf 14698602707) (lf 811091)) (node (node (lf 8117414155484147122316) (lf 13892943916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94902964506261946789871642) (lf 136903762043033) (lf 3326217))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (node (lf 125905692565637) (lf 2080835) (lf 125905692565637) (lf 125905692565637)) (lf 46734412161093) (lf 59930162520133)) (node (node (lf 15944596496389) (lf 3375481) (lf 15944596496389) (lf 15944596496389)) (lf 130304007577765) (lf 1679555) (lf 1117020816129425576)) (node (node (lf 88520954912905) (lf 126454038577176) (lf 88520954912905) (lf 88520954912905)) (lf 6863008549520194945170) (lf 121510330785941) (lf 8121147481)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 104576584825608357357961242) (lf 3375385))) (node (node (node (lf 9887797121270329483268) (lf 3424597) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 88858040197222780681601030) (lf 16643981391) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 99516339658901) (lf 10200743943) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 14832738445) (lf 59930162339885)) (node (node (lf 120407060603027) (lf 117658213859356) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 118761685926038) (lf 2089198)) (node (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (lf 68723570745373) (lf 68725718491165) (lf 3227943)))) (node (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 17047175226) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148527) (lf 53332690034775)) (node (node (lf 2214731789) (lf 3490145) (lf 2214731789) (lf 2214731789)) (node (lf 11342766245) (lf 126458870415456) (lf 11342766245) (lf 11342766245)) (lf 44535120437257) (lf 66527500755045)) (node (node (lf 47832446984211) (lf 14228185172) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605713) (lf 941365585509941392) (lf 893009)) (node (node (lf 103914654638235) (lf 125355600674856) (lf 103914654638235) (lf 103914654638235)) (lf 16711606441) (lf 66526963769369) (lf 3293443))) (node (node (node (lf 319495) (lf 3506497) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 14227767363) (lf 55528894275589) (lf 55528894275589)) (lf 4362592305) (lf 1013430876934635680)) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (lf 102815948431523) (lf 128107668971721) (lf 7047028777)) (node (node (lf 18143619768329) (lf 98966247473176) (lf 18143619768329) (lf 18143619768329)) (lf 3959873587) (lf 1744981) (lf 1859795)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (lf 94905178115550791936065562) (lf 136903762026697) (lf 3326221))) (node (node (node (lf 92918464454789) (lf 3539273) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412490009117514285188) (lf 117661166649416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715013) (lf 13134550210374361710628)) (node (node (lf 46730922074117) (lf 3473785) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 1679437) (lf 109412288176133265261609002)) (node (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (lf 1387141674136125460) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 35736342749213) (lf 126455917625396) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504349) (lf 120960977617050) (lf 3490073))) (node (node (node (lf 95118293049477) (lf 3359063) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005338443943) (lf 2080847) (lf 127005338443943) (lf 127005338443943)) (lf 7822338331541218279556) (lf 108203214782563847118798886)) (node (node (lf 99516339626117) (lf 11274616839) (lf 99516339626117) (lf 99516339626117)) (lf 11745452199) (lf 778319) (lf 139104127393965)) (node (node (lf 981871590655615122) (lf 136349911810076) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 1777753) (lf 17114710206)) (node (node (lf 123705863905425) (lf 136351656640566) (lf 123705863905425) (lf 123705863905425)) (lf 103916399599773) (lf 123709890977949) (lf 3408169))))) (node (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 1008894837687255184) (lf 13087752250) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100905971869) (lf 139103322218709)) (node (node (lf 647215) (lf 3211609) (lf 647215) (lf 647215)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687899719) (lf 128108608643271)) (node (node (lf 7822122132367603810436) (lf 12214255623) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 1712209) (lf 7449960551)) (node (node (lf 18143888187405) (lf 100066832859176) (lf 18143888187405) (lf 18143888187405)) (lf 93696104730988573316399126) (lf 53332287348809) (lf 8389402689))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 1695808) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309471) (lf 1843297)) (node (node (lf 10805715085) (lf 3457381) (lf 10805715085) (lf 10805715085)) (node (lf 8560081976655523119240) (lf 136354743648356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754491495030974873608) (lf 7047274537)) (node (node (lf 118208171548823) (lf 15301640199) (lf 118208171548823) (lf 118208171548823)) (lf 4362477585) (lf 5704933395) (lf 1007735)) (node (node (lf 88521223348365) (lf 98967589650476) (lf 88521223348365) (lf 88521223348365)) (lf 16711491737) (lf 119311441764553) (lf 3482023))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 15033983072) (lf 125906229436579) (lf 125906229436579)) (lf 680003) (lf 7181492323)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651596) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 10330573015638421454868) (lf 13087473688) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170915) (lf 12544200349672429731860) (lf 8121147479)) (node (node (lf 6375596055) (lf 100067638165556) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 136904298930329) (lf 3293455))) (node (node (node (lf 7379454317793297612932) (lf 3342667) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 30239321546787) (lf 138551887888456) (lf 30239321546787) (lf 30239321546787)) (lf 97926681115943859833552900) (lf 130307497681061)) (node (node (lf 46732801122309) (lf 3375485) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 14027432133) (lf 8389501029)) (node (node (lf 50029859659795) (lf 10469507100) (lf 50029859659795) (lf 50029859659795)) (lf 12148170917) (lf 103367511432038939215151174) (lf 14020088513050138345532)) (node (node (lf 35736342732817) (lf 12214337590) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311925) (lf 68725718605853) (lf 3375389)))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 139103322218653)) (node (node (lf 1433745) (lf 3277149) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (lf 127008023060679) (lf 127008828350631)) (node (node (lf 17044108140563) (lf 524295) (lf 17044108140563) (lf 17044108140563)) (lf 3288719405) (lf 5436416017) (lf 13503516619794991923246)) (node (node (lf 51129237020685) (lf 13087604776) (lf 51129237020685) (lf 51129237020685)) (lf 12819292311) (lf 66526426882073) (lf 794689))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 15301640256) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 6510288977)) (node (node (lf 11879587985) (lf 3408231) (lf 11879587985) (lf 11879587985)) (node (lf 32438613270563) (lf 138553901154406) (lf 32438613270563) (lf 32438613270563)) (lf 114912455614661) (lf 7047258185)) (node (node (lf 7895918115861830975622) (lf 16912449543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318457376912) (lf 14430150867) (lf 1007715)) (node (node (lf 6936696433977169445004) (lf 13087637548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136351657033880) (lf 136904298930391) (lf 3211529))) (node (node (node (lf 40134925950981) (lf 3227975) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905424130181) (lf 16644595832) (lf 125905424130181) (lf 125905424130181)) (lf 1728707) (lf 15504007331)) (node (node (lf 29139004465171) (lf 3228023) (lf 29139004465171) (lf 29139004465171)) (lf 95119232770189) (lf 876623) (lf 136904835899561)) (node (node (lf 88520954929301) (lf 117657945423896) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 119311307530437) (lf 7986667575)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 1794139) (lf 3490067))) (node (node (node (lf 24740957888517) (lf 3342673) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628540153895) (lf 14362001487) (lf 56628540153895) (lf 56628540153895)) (lf 125908377215173) (lf 1062977070778040484)) (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (lf 7449468971) (lf 15906480325) (lf 7315497005)) (node (node (lf 102815008792731) (lf 10469629980) (lf 102815008792731) (lf 102815008792731)) (lf 12685058213) (lf 103367511432038389123694614) (lf 16980345020)) (node (node (lf 87046200935750735069642768) (lf 12214460470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33538661785629) (lf 68725718556749) (lf 3178785)))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 139103053652125)) (node (node (lf 927837191354318982) (lf 3277151) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10920940888539839889416) (lf 138552827412566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1646665) (lf 1071983720075411622)) (node (node (lf 47830836387863) (lf 1105999) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 123709085556881) (lf 909421)) (node (node (lf 85837127663780156267462668) (lf 116559507521576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12282405017) (lf 48933972287513) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 2080832) (lf 29140078338053) (lf 29140078338053)) (lf 35738356260913) (lf 123709823844512)) (node (node (lf 82814444134824463330082835) (lf 3211631) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736881380318601250) (lf 17047715964) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 128107668906183) (lf 57731139051561)) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 14430134419) (lf 811059)) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178124558541550665770) (lf 123709622493385) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436549) (lf 2080963) (lf 125906229436549) (lf 125906229436549)) (lf 55530505183301) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 130304812916909) (lf 1794253) (lf 1049465172316979368)) (node (node (lf 10805780629) (lf 136349643374616) (lf 10805780629) (lf 10805780629)) (lf 1482805) (lf 117112149942421) (lf 1693419988264484952)) (node (node (lf 855771900802187414) (lf 117659824472116) (lf 855771900802187414) (lf 855771900802187414)) (lf 35738222026781) (lf 14832853203) (lf 3408153))) (node (node (node (lf 86321394720901) (lf 3473749) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811084653856798556166) (lf 16644694136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747289221) (lf 1892455)) (node (node (lf 117108525703317) (lf 10201653272) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 972895731106496662) (lf 17114710206)) (node (node (lf 88521223381137) (lf 123157516910646) (lf 88521223381137) (lf 88521223381137)) (lf 103916399665325) (lf 105181121531399715726917660) (lf 3309863)))) (node (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 548928) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 53332690001951)) (node (node (lf 5435957261) (lf 3514795) (lf 5435957261) (lf 5435957261)) (node (lf 11879653543) (lf 136354475212896) (lf 11879653543) (lf 11879653543)) (lf 48933166948361) (lf 57731273498697)) (node (node (lf 47832447049751) (lf 14362001415) (lf 47832447049751) (lf 47832447049751)) (lf 4362477613) (lf 1008921229322190992) (lf 892977)) (node (node (lf 121506840682651) (lf 126455112319016) (lf 121506840682651) (lf 121506840682651)) (lf 16711606425) (lf 66526426767385) (lf 3326211))) (node (node (node (lf 581639) (lf 3522881) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 14228676692) (lf 95119098552483) (lf 95119098552483)) (lf 4362592289) (lf 1859683)) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (lf 95669055742114) (lf 8560262142083443769540) (lf 66527500509225)) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (lf 3691405347) (lf 46734814781461) (lf 1859763)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 119311307448473) (lf 3162383))) (node (node (node (lf 110510650499205) (lf 3162443) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412526037914533249156) (lf 123158724870216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55531042086981) (lf 13134568226422339960868)) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (lf 8707709974640019669132) (lf 5436448837) (lf 1941613)) (node (node (lf 32437673631771) (lf 94568469331996) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 972894631594852500) (lf 8255266875)) (node (node (lf 35736342749209) (lf 136351522422836) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 1810525) (lf 3522841))) (node (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875314855) (lf 2080975) (lf 127005875314855) (lf 127005875314855)) (lf 8412634141899923931268) (lf 108202919607636519910162470)) (node (node (lf 117108525670533) (lf 11275395112) (lf 117108525670533) (lf 117108525670533)) (lf 12819226795) (lf 909391) (lf 138554371768524)) (node (node (lf 981886983952621714) (lf 138548935098396) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503578662) (lf 53332287348821) (lf 1024121)) (node (node (lf 725166411895472272) (lf 138550679928886) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021037) (lf 139103053766869) (lf 3424553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19f255cc46f0ab5 0x15aa55dc2730e16 0x2af63a781190b12 0x2afe0fd81f3012d) (w 0x235c560c8eb1029 0x2b1647588d69587 0x1daa563c7a5102d 0x23444314ac98c0e)) (q (w 0x2b2e00084d30f2e 0x2b36046808f0865 0x2b3e2fd860b09b5 0x102a568c8eb10e5) (w 0x4341c04ad38852 0x20fe3d5883e95ab 0xcd41ae4ad78882 0x2b6e29a857a95b3))) (q (q (w 0x206456ec8c3114d 0x1e5a570c65b15bf 0x1e6600087978f32 0x64c03a81610f76) (w 0x23943e04ae38332 0x2b9600080890f2a 0x972573c8db1071 0x207a12ec005001e)) (q (w 0x2bae41a8ae991e6 0xc5c137844106fe 0x23cc4564aed8e9a 0x2bbe29c8742915b) (w 0x23a2578cae911a9 0xcdc1ae48e991d6 0x7f42e3863a95e7 0x2bde3d4887895eb)))) (q (q (q (w 0x152257cc23306b5 0x1eac4704afb88a6 0xd6a57ec81d0eae 0x2c061f88aff8472) (w 0x1f22581c22b06b5 0x21443d0c0890f42 0x2c1603d82e08f93 0x1eb2583c10106e9)) (q (w 0x22402d87bf11c6 0x1eb6463873a80b7 0x1572463c1fd012d 0x206a584c0eb0a66) (w 0x23ac3eb4b0b95ee 0x52440ac815161b 0x2c462978572961f 0x19f2589c7ab1039))) (q (q (w 0x1b7c3b64b1584de 0x1c9258cc3d1162f 0x74c2ee4b1b8a0e 0x2c7e2988742963b) (w 0x2c860e880c10259 0x2c8e32586c50d25 0xee246cc8db11b1 0x1eac4134b2582ba)) (q (w 0x2c9e2978576904f 0x157244ec89f1139 0x10443bc4b298c0e 0x2cb630a876e9657) (w 0x1572597c5b91651 0x19343a14b318c12 0x1cf42a786709667 0x2cde2798702966b))))) (q (q (q (q (w 0x134c3e088e510c1 0x23cc3ea4b398112 0x2cee0a3881f903e 0x19c259ec2150e85) (w 0x2ba43fd4b3f8c9a 0x2bb62098aec9683 0x2aaa5a1c6c10eb5 0x243400a4b458eea)) (q (w 0x236c4524a07940e 0x24745368096914b 0x2d261d38a32968f 0x2d2e1d383a113bd) (w 0x1dca51fca3f0029 0x2b4446b4b4d8df2 0x201a5a8c549169f 0xf94220480791ca))) (q (q (w 0x2d56560883696a7 0xd661f28b5306b2 0x20325a9c6f90ed9 0x202a5abc81711b6) (w 0x23943f0480b91d6 0x2d6624786948fc3 0x120a5adc5230a91 0x131e26384c509ce)) (q (w 0x228a5aec5310ab9 0x2b144514b5f91d6 0x203e461880e958b 0x20623f6c7ab0fd9) (w 0x73c04b4b618f4e 0x230c43b4b6385f2 0xcd41bf4b65914e 0x2da656f865c96cf)))) (q (q (q (w 0x11342624b6b86be 0x1a7432e4b6d8896 0xcd41af4b6f8c82 0x2dce589835e96e3) (w 0x28ba5bac46f0ce1 0x23ba5b7ca3116de 0x123c2bb48ef9186 0x2de6209844096ef)) (q (w 0x2a8a5bdc7a711b9 0x1be43b54b7d8ef2 0x13bc276876a96ff 0x2e0e2ef876a9703) (w 0x2d541b14b858dbe 0x1fa647587e8970f 0xdd25c4c6f90cdd 0x192c3364b8b8486))) (q (q (w 0x1e9c40c8362971b 0x2e4632e8b8f914e 0xf2a5c9c2ff012d 0xf9c4e14b958822) (w 0xf9c4ac4b9787c6 0x2e6e2de875a9733 0x26aa5cecb0b0a91 0x18f25cfc3e307a6)) (q (w 0x1cf42ae4ba18a26 0x2e96203876e9747 0x183c3b74ba78c1e 0x2eae3c289a29753) (w 0x18545d6c4010edd 0x2ec62ef876e975f 0x2e4a5d9c329012d 0x2e4e1e583cd039e)))))) (q (q (q (q (q (w 0x2ed630a852f0ab9 0xaf41e64bb781ee 0x2eee0b783cc9773 0x10445dec779146d) (w 0x10ac2168096977f 0x2f0e1e98b789783 0x2df60fa81cf16f9 0x21e43d4881b06c5)) (q (w 0x1ea63d487ea90f3 0xee2212c4250791 0x134a3f5c33d0826 0x11bc336486190c2) (w 0x109615d8424978b 0x25c0b784270795 0xaf41e44427884a 0x21d646d8874978f))) (q (q (w 0x7e45164bc991da 0x277c1198aa69797 0x2f3e56f835a979b 0x1cbc3998bd18cba) (w 0xd7439c854897a7 0x81a5eac0df0b2e 0xf22100c201011a 0x81e38a83070602)) (q (w 0x196a5ebc1d302f5 0xf4c1ad4bd98c82 0x217c2694bdb866e 0xbec04b47938f26) (w 0x1e2c4b3485f815e 0x2f7e07c855e97bb 0x156a5f0c1530c75 0x14d42b94be38a62)))) (q (q (q (w 0x93c23d867097cb 0x2fa6297874297cf 0x192c23786c30ce1 0x2fb6298856097d7) (w 0x20c63e288b91061 0x5f25f7c0890846 0x98a5f8c0bb0bb2 0x21f212dc25b000e)) (q (w 0x37c1b1426391e6 0x181c2dc856290fb 0x2fb62ff8bec97e7 0xa5a5facac306b5) (w 0x5f25fbc26f0d56 0x1d0c1e7853103a2 0x1a84137829497f3 0x26fc364898297f7))) (q (q (w 0x197c32082390466 0xdfa5fec6990cb2 0x1a525ffc74d04de 0x3006325848f0d86) (w 0x300e35e850b0955 0x2c0a0fac1f5118d 0x2d0a463c3db066e 0x1cbc32d4c058b6a)) (q (w 0x23b44538c078ece 0x205c40c87a50f4e 0x205e57387d88f4b 0x1daa573c4730ce1) (w 0x227c3ee4c09959e 0x9ac20e837e8fbb 0x303603f82e09817 0x1e6e269879b10c9))))) (q (q (q (q (w 0x1522116c22d0535 0x1d14558486581be 0x304602b814c981f 0x1b343ad4c138b2e) (w 0x30460f28c10982b 0x2d6a60bc4590a99 0x164460b4c1988b2 0x197439a8548982f)) (q (w 0x3942f68c169837 0x164c0f68146983b 0x1164357865e983f 0x18ae31581469843) (w 0x1ff2611c6410cb1 0x309e32f8c2596be 0x1f6a586cb0d10e5 0x534614c8011186))) (q (q (w 0x30ae19180570536 0x228c60d4c2d83da 0x218c26948a390e6 0x19745b2854890c7) (w 0x235c3ab87290e56 0xa623d1c8a30f46 0x104c1378bff1682 0x36460848a3867a)) (q (w 0x30c61298374985f 0x151a3ffc8db0ffd 0x1d1c2918757169e 0x1e9e3d38800969f) (w 0xb7a5bdcb7b1001 0x1b1c3ad4c3380fe 0x30de57e835c986b 0x5325facbf50ead)))) (q (q (q (w 0x2b0442a4c39902a 0x1f063e080889877 0x1f623d5c7ab0fbd 0x166c60847d991b6) (w 0x229e47788a68fbf 0xe02477c6e70cb1 0x151a608c1190e9e 0x20025e4c7671792)) (q (w 0x2d8643e880196c2 0xd7c61ec7390a8d 0x308e22c8c22987f 0x2b92620c23316e1) (w 0x151a621c1150222 0x2bac6084c458e62 0x2bae209833d0882 0x2b2a623c5eb0a8d))) (q (q (w 0x2b2a624c6470c92 0x1a0433d82710e0e 0x312e352845b1892 0x1524626cb650cb1) (w 0x313e291858108b2 0x1cdc3b388a70cb5 0x1d041ba48a78e66 0x12aa629c55f18a3)) (q (w 0x17fc2ee4c558a1a 0x35c1ee835c98af 0x29fc567876e98b3 0xcd41c14acf94ae) (w 0xcdc1e9835c98b7 0x53440a835c98bb 0x2fec612865a98bf 0xe4a630c6410d42))))))) (q (q (q (q (q (q (w 0x30545554c6384ca 0x8cc358829a98cb 0xd141fb837498cf 0x164c06f8c5e98d3) (w 0xd7440a814498d7 0x31b6297855e828b 0x317a269c86709a5 0xf9c51b486781ae)) (q (w 0xd74585854698df 0x31ce2d7857498e3 0x31d654c874f1401 0x31de558874d1401) (w 0x2a4015815500c9 0x159c13188528153 0xe243bb41558946 0x31ee327874298f3))) (q (q (w 0x5223d8c8d10f61 0x23444234c7d8232 0x238c3c88000908f 0x31fe3c18a2c8f23) (w 0x320603d81f7036d 0xb6a641c2bd0439 0x1e8a642c23f057a 0x10a43bc4c878b2a)) (q (w 0x1cb43958c709913 0x9f438886929917 0x323e291856a991b 0x32462178431012d) (w 0x27ea649c0e5126d 0xcd45814c958e92 0x8e4115899c992f 0x326e2eb85729933)))) (q (q (q (w 0x15d264ec5230a8d 0x14fc32e4125824a 0x200414a453f8e6a 0x4341c14c9f86be) (w 0x120e22584829943 0x2ffa651c5d90795 0x8cc4de4ca5866a 0x1f1645c87c4994f)) (q (w 0xc9421088310111 0x1e4c42144218626 0x22e624785789063 0x244e489891909b5) (w 0x15e2085c10b02b5 0x238c3f74919824e 0x1dec51b4ca98f7e 0x32a665480888ef7))) (q (q (w 0x1512655c7050ef9 0x1acc3ab453f8a7e 0xff41a58426995b 0x24e41198952884f) (w 0x32c63bc8a1c995f 0xe4a659c1290af1 0xb7265ac043008a 0xd7227ac4f309ea)) (q (w 0x20744398c3d987a 0x238446b884111d6 0x146431a481d8eae 0x43cb87e290e7) (w 0x23cc3d6479782d6 0x1f8e0b983ca8f5b 0x196a65bc6bf0ead 0x193410e4cb98e6e))))) (q (q (q (q (w 0x2d8e0578b629977 0x204c414c8f31051 0x2b7432f4cbd8772 0x12a2660c8dd197f) (w 0x1e540004cc388b2 0x1f163e280888f2b 0x331629181190ad1 0x19f2663c48f0d21)) (q (w 0x10c5904cc98c82 0x6960d28bf09643 0x19a054c0410151 0x10c09840678082) (w 0x124e22684928263 0x1252248c44d0921 0x11443284495889a 0x1c5628287148ca3))) (q (q (w 0x11fa240c44b0901 0x113c29d447f8896 0xa1e02282868a77 0xa22389c5050e25) (w 0x10c0994045808a 0x4b6021812c8267 0x4ba09ac0430269 0x140428d412f8086)) (q (w 0x146e280851e8513 0x192280c5010a39 0x112c23e40658082 0x1476282885e88fb) (w 0x48a090c03b0241 0x13e428841238076 0x122601f84888a23 0x1232245c03f0915)))) (q (q (q (w 0xe402c448d807e 0x118e221846280b3 0x188a233c44308cd 0x13f4312451f89fa) (w 0x189627f870e8c47 0x9da232c44308c9 0xf413a4277807a 0x9e601e827884eb)) (q (w 0x2f62212c34b0849 0x14c462b469d8d3a 0x217e3a68aba8e1f 0x1de255dc4511811) (w 0x16146624bf18862 0x16e01c805a9813 0x2bb2263cb6d098d 0x14141034aed87aa))) (q (q (w 0x2d3e2c18b4e840f 0x31225b6c591185d 0x1af46154c2f8892 0x310e01d8c429857) (w 0x1082616c6bd1859 0x115462544218646 0x1e7e3cf80009893 0x222000c79d0001)) (q (w 0x1efc044479d8f86 0x2263e380888f7f 0x2da3e1c7cd016d 0x1f2c05b47c78f9e) (w 0x175644585d4816f 0x1cea36ec8b50db9 0x233439d47cb9192 0x1cee465873a8f9b)))))) (q (q (q (q (q (w 0x1d423e7c8d30ea1 0x23cc05b4751919e 0x175647985d4816f 0x22c242cc8c310b1) (w 0x230c460488b9186 0x216e44f885a9163 0x1f1a441c89f1105 0x23ac41547c7913e)) (q (w 0x1f0e47587c29057 0x215a3e5c8eb0f95 0x2104408485791b6 0x201642088049023) (w 0x1efa420c8e31121 0x23943dc47bf91c6 0x211647288448f73 0x21823cac8e50f29))) (q (q (w 0x2344427486191ca 0x1f4646887d0909f 0x1d423fac8d10fe9 0x22643d9475191a2) (w 0x212644c88488f67 0x222000c8990001 0x20cc3da40899132 0x1ef641987bc8f6b)) (q (w 0x1e7a3fcc8330ff1 0x114400a479f9066 0x112e225801488a3 0x5226ac4d50029) (w 0x113400a444f889e 0x136626c8014889b 0x52419ca3b0029 0x26bc00a48919472)))) (q (q (q (w 0x227e4c780149133 0x5245aca570029 0x25ac00a48c19496 0x232652180149187) (w 0x52465c9cd0029 0x27ac00a48cd9442 0x23465278014919f 0x52469c9470029)) (q (w 0x291c00a48db94a6 0x4600884da802b 0x136a004c00909b5 0x111424440138026) (w 0x122e222848a8913 0x1222222c4450919 0x13ec245448989f6 0x111627d84448917))) (q (q (w 0x1242246c5030925 0x140c24a44918a06 0x1136023844c8927 0x224224ac9171065) (w 0x240c44c44db922a 0x20ce47f889e8a07 0x2302448c9351169 0x23ec46148999252)) (q (w 0x22d649088c8913f 0x232a460c91d147d 0x244446648c3920a 0x232e48488ce9193) (w 0x234a466c92d11a1 0x24c446d48cf91ee 0x56492801491a3 0x2bb2469c74f1811))))) (q (q (q (q (w 0x1d3462448db867a 0x2396225856091c7 0x1362475c0111181 0xd4c1e6417982f2) (w 0xe020bcc4d902f2 0x8cc4bc48f3866a 0x1d042b048fb92ba 0x5e41a883cc9207)) (q (w 0x190c3d641798bb2 0x245602e80b49213 0x245e1a584290791 0xce619c833b0f31) (w 0x24761a9835109b1 0xf3e1a58429079d 0xd74490cac11041 0x1772494c33511e6))) (q (q (w 0xff458249478a62 0x29c44918ae492d7 0x30409a498f948a 0x1c9c1db413583a2) (w 0xcf413582ab06fe 0x2736117829a935f 0x27ae1eb83e91355 0x19bc510c4ef08f9)) (q (w 0x1b043258a398ce2 0x257c1ea89649477 0x1b7c32d49eb93d6 0x13ec3e48444947f) (w 0x2094441856a9487 0x292e1178c60948f 0x310a527c22f17b1 0x444664a5384ce)))) (q (q (q (w 0x7b45754a578026 0x26be20e89ae95db 0x278a582cb2b1821 0x9ac5294c098ef2) (w 0x23ae00988ea94a7 0x300e02b859b1805 0x312655786c714cd 0x227e0098011113d)) (q (w 0x281e0098011140d 0x15ca625c48f0981 0x4c2814c578e7a 0x202415a4cc58022) (w 0x330a000c6d90002 0x4c22746d98d6e 0x15d402385350a6e 0x10243b748098af2))) (q (q (w 0x332e42c87da9987 0x1b1c666c5b30eb5 0x33463758c20999f 0xd72669c0df06b9) (w 0x10446584cd581ae 0x335e08685789963 0x232266cc80510b9 0x336e00980110012)) (q (w 0x4c00880091185 0x337e293854699bb 0x1dba662c0091989 0x16bc31b4ce187a2) (w 0xc6403582c899c7 0x339e025829699cb 0x5340a380511885 0x15c35e829a99d3)))))))) (q (q (q (q (q (q (q (w 0x1440f5814c99d7 0x295e0048a5699db 0x2822677c6c70d25 0x15f42cb875b0d8e) (w 0x281e0048a0699e3 0x33ce35b84591835 0x151a67ac5b31829 0x1a02315c8d30c56)) (q (w 0x2bdc3154cf78c82 0x204c40d82630fba 0x18ae08c85230b26 0x1d3413786a119ed) (w 0x1e74427848a99ef 0x147c42087ee99f3 0x174402881bf03e2 0x151c0a4814711a6))) (q (q (w 0x209456887dd1106 0x46429185851042 0x24dc0c782c88fdf 0x33ee28386389083) (w 0x33f63ba83070ef1 0x33fe2f085e909a5 0x2b2a680c4590cb9 0x1c52681c0d301ce)) (q (w 0x114c32e4d05860a 0x1a4468286949a0f 0x192c360866e9a0b 0x342e02b8a229a13) (w 0x164c06c85ed0a8d 0x343e13187d49a1b 0x4c00480111195 0x78c4bb49f193e2)))) (q (q (q (w 0x1c143ba4d1183da 0x3456117865a9a27 0x1bdc4e9c9d319b9 0x345e56e865a99bb) (w 0x305a68cc6df0ed5 0x215268dc7d715a2 0x12a432e8d1d96be 0x17b468d8b6c9a3f)) (q (w 0x1a8432d4d1b81b2 0x222c40c4d218c82 0x12241af867b1a47 0x33aa692c84f0672) (w 0x13940394d278456 0xa6a694c8650046 0xe40a44d2b9002 0x2bdc4324d2d8076))) (q (q (w 0x8ac6534d2f9036 0x227e004889e994f 0x196a698c59719e5 0x1b1c5184d339a32) (w 0x30843208a231a6b 0x336a69bc6990cb6 0x43c3e34a27944e 0x1e643d0852702c2)) (q (w 0xaac158886309a6 0x336e06f8337055e 0x34e63638641142d 0x1cc15887930f6d) (w 0x336a3c9c2c9058a 0xb24162807100de 0x2064407881b19ca 0x219266dc22b10fa))))) (q (q (q (q (w 0x2c4c57b835f0e72 0x34ee32e88ab1152 0x32aa69ecac1118d 0x244754cab8822) (w 0x34fe183871491d7 0x23604a808d065d 0x25623586c30cd9 0x151a6a0c10f028d)) (q (w 0x196a6a1c5250bc2 0x25f26a2c6e10c86 0x170c60a4d478812 0x10443bc8ab69a93) (w 0x4c00888329a97 0x1ba443148338012 0x20ce4ca88329a9b 0x351432f845f10c1))) (q (q (w 0x7c665481f0932b 0x151c2a484e108c9 0x1f0442187950a4e 0x37c62e4d4f8f7e) (w 0x14942e885469aa3 0x77c0e381468ba3 0x111c2218548838f 0x17942e885d49aa7)) (q (w 0x17da2eac52502ca 0x15223cdc79b111e 0x1d0a6aac54709c2 0x257a6abc44f08a2) (w 0xeba6acc405080e 0x259a6adc3750686 0x19243404d5d880e 0x1f0438488628c93)))) (q (q (q (w 0x1e6a384c7950f32 0x17442a38d5f9aaa 0x90c60680129ac3 0x1440f4814c9ac7) (w 0x318e2088c629acb 0x26b26b3c2250cb5 0x1dda6b4c31b0646 0x1d244e34d6b8822)) (q (w 0x35be2d686369adb 0x35c602881e10299 0x144218cc3190535 0x29b44754d7389be) (w 0x2400888d091d7 0x1522536ca7b0026 0x134c3cf8527019a 0x35d637486e10cae))) (q (q (w 0x21826bbc8b70c49 0x26566a289950dd2 0xa626bcc41f0701 0xa6a6bdc29b0416) (w 0x19ca6bec04b046a 0x19342284d7f8c9a 0x360e0f4879c9b03 0x294e1bf8a530701)) (q (w 0x88611082670529 0x15aa116c04b0459 0x1c1c33d4d8584c6 0x362629a87429b0f) (w 0x29cc52489271671 0x34b46a98b389493 0x192c361866e9b17 0x359e3228d669b1b)))))) (q (q (q (q (q (w 0x363e22384430a89 0x2ffa6c8c5250a89 0xf7c4e54d93867a 0x8d460d4d9587b2) (w 0x365e5af8ad108c2 0x366632782830d25 0x2ce26cdc8070f81 0x1e6247cc8f912d2)) (q (w 0xeda4b4c8630c8a 0x35e26cec3bd0386 0x302a6bcc33d022a 0x190c32c4c0b867a) (w 0xbcc17482949b3f 0x36863218d1485e7 0x1d0a6d1c5270a91 0x1e726d2c5390692))) (q (q (w 0x18da6d3c41f083a 0x311a25ec639097a 0x76c0c94da98b26 0x161464e4dab82be) (w 0x36be42c88769b5b 0x36c620180ed06e9 0x2dda5adc58516b5 0x19c26d9c12b0a6e)) (q (w 0x1c1078d091442 0x1a543488711050e 0x36d63608a218c96 0x36de06c81e31825) (w 0x36e632c87350a89 0x36ee2a48b0d0291 0xa1a6dec5af0eb5 0x1a543488287860a)))) (q (q (q (w 0x37063798d149b7f 0x1f026e1c7050cf5 0x1c226e2c41b0832 0x143c089811704d2) (w 0x1a0433d845b08aa 0x22cc25484ab191e 0x165c02b885d110a 0x35ac1bf4455890e)) (q (w 0x1d34137867d0e0a 0x19c439e855e9b8f 0xd043ca4dc988de 0x1bac630433f867e) (w 0x2b926e5c22f0636 0x1e726e6c1170226 0x112a310c8630c42 0x2b2a6e7c34d069e))) (q (q (w 0x36826e8c5290a56 0x17e431b4da18dca 0x3756019847e9ba7 0x222c4114dd78aba) (w 0x9bc5ff86831bb3 0x37760e6812c9bb7 0x377e550878f1469 0x4543e4c7c90911)) (q (w 0x1a040a38d710232 0x21ec45687ab10be 0x3786137874d10e2 0x19f433d826d0f91) (w 0x34ee1198d3a8f93 0x378e32c82251ae9 0x20145af8d97052a 0x218a6f2c8b3115e))))) (q (q (q (q (w 0x1a043838489109e 0x17c42f28de50cfa 0x9bc6f0854d16b6 0x378632080d90e9a) (w 0x37846f2c39913fd 0x278451a81e30646 0x29e4528892f1a76 0x21f26f0c64101b2)) (q (w 0x8cc1f2865d15be 0x19f46898ab69bcf 0x37ae3a688ad1bd3 0xcfc6e24ded84de) (w 0x22cc4138383070a 0x14438b867d1b8b 0xa646be8659027e 0x9bc6f687fb1142))) (q (q (w 0x27841cc89ff0e9a 0x294449783231bce 0x378451a864114f2 0x1d43dc87c09bc3) (w 0x1ee60c981990386 0x17940a381c51b15 0x9b437587b90a82 0x351432d844100a2)) (q (w 0x2b7441c8c67052a 0x1f743d48af70f4e 0x21f440d8819158e 0x8cc0f1832307ca) (w 0x24bc1cc89e1146a 0x118432080d914f2 0x150624b8de108be 0x8cc6f3c335193d)))) (q (q (q (w 0x22b438b867c9bdf 0x19046308bfb0ff6 0x37c6191826f0e9a 0x22f443785110e49) (w 0x1c2c08888ad0f3e 0x33a46b8814710be 0xcfc20d87c090df 0x1446218383070a)) (q (w 0x22b43d3885f0532 0x1d343ea87db15d2 0x29b2674c32304de 0x12142608be50a26) (w 0x14409f8dc50d02 0x37b43fd82990092 0x33a44378585152e 0xc8c6f882250cae))) (q (q (w 0x29e4528892f03c6 0x114c320862701b2 0x125c6f0845f08c2 0x27fc137874d0b86) (w 0x19dc36b8a350a82 0x194c1458ddf0d32 0x15065ce835e827f 0x8cc69d87370e6a)) (q (w 0x21be6db8a348caf 0x8d46f14ce98fba 0x152469885e50e6a 0x11642cb80d90a9a) (w 0x21ec3d5886e9a63 0x299c67488a91a62 0x24bc09f8aaf0d8e 0x4fe34c8a7914a2))))))) (q (q (q (q (q (q (w 0x21be6d685df0c71 0xc8c14c826f1bc9 0x2abc34c89e1146a 0x1b3453380570d82) (w 0x33a6401813f1552 0xc8c1f28d4b0881 0x30bc22a4d3183c6 0x323c2f2845b0226)) (q (w 0x121c6d68b5b1aaa 0x165c06c874b0a46 0x2b443ea82630f56 0x16bc2bc44558fae) (w 0x33a46988a3488b7 0x177c67d483d907a 0x165c2438dad0956 0x33a422d8a9699d3))) (q (q (w 0x304c0a481d9021a 0x2bdc02b859701b2 0x123441e87dd10b6 0x1b043668aaf14ce) (w 0x1a64498813f1552 0x2b445ea413f9bbe 0x128a22dc8371582 0x22b442c867b0e32)) (q (w 0x313c5ad887110ee 0x19042cb874b090e 0x754096471988b2 0x14dc3bc839d107b) (w 0x2f562d785730af2 0x2aa438c8a97156e 0x1b3c5338aaf091a 0x4fc4d186d30d92)))) (q (q (q (w 0x4dc49880d91bbe 0x16a4588413f8d32 0x33a610b82be989f 0x2f1a3f1c3530fc5) (w 0x1f8c4688bc786a2 0x7400f85409a63 0x34ee11e835e8a83 0x2b441af802910c9)) (q (w 0x15040a687d71582 0xbf4674454181b6 0x305c5b2865e99d3 0x36526a5c4590d6e) (w 0xd726e2ca030732 0xf644e44de19616 0x181c3b74de387ce 0x37c63a0855c9bdb))) (q (q (w 0x281a6f9c64b0d29 0x17726faca0d0dee 0x370c3ba40c38186 0xc8c6754dc3915a) (w 0xa6c614814a9bef 0x37e635b80571853 0x1dbc3b685fb1be9 0x37f641c84409bf7)) (q (w 0x1d0a6ffc1e5028d 0x15aa700c0bf017a 0x343c0a34e039a1e 0x34bc43e4e058ad2) (w 0x10244e489ab0472 0x2792697c3d1080e 0x51c4c48119073a 0x2d6c43d87ab1b6e))))) (q (q (q (q (w 0x34bc4b280d903c6 0x34be2c084590a46 0x51a703c7ad1025 0x170c3ad4e09961a) (w 0x3941378dee9c17 0xe941cf89c913ca 0x78c65884409bdf 0x1bac4d5840912ca)) (q (w 0x2b1c56e88390cb6 0xf4406f83631032 0x26aa658c3230466 0x27944b28dcb0812) (w 0x32c44a0839f1bde 0x2792658c6410646 0x250419a8def873e 0x32c634c8cb09c1b))) (q (q (w 0x1b4c2468bd51439 0x19dc6588989074e 0x37c32b4cb1921a 0x281a707ccf10caf) (w 0x1dac708c60b0bf6 0x30ac5044e13941a 0x18f2678c6c719e2 0x13bc2758bf30352)) (q (w 0x20146754e158c0e 0x38543804e179156 0x38563ac8e130816 0x114c65fccbf1031) (w 0x14c406b855b06c6 0x1bf42048a0712ca 0x1b7c50683d11c2a 0x181c3ac86991c26)))) (q (q (q (w 0x262450a89c90466 0x14c42778a069c2b 0x38541b88b2f17e6 0x181c709876f141a) (w 0x102c37e8a06965f 0x2fcc2ad80f70a62 0x206456e865f08a6 0x2794119833506b6)) (q (w 0x25041d2839f1392 0x1b7c5068989165e 0x1dbc1e88a150d32 0x2cbe3038e130eb2) (w 0x4642c684871b09 0x14bc1ae8a111026 0x2fcc2ad80c70a42 0x36163a683350c0e))) (q (q (w 0xd545d18b1f140d 0x11fc00280070066 0x282450b8d8509de 0x1b244e489e51282) (w 0xe8c1ce83a70da6 0x181c3b783d1165e 0x281e3ac8e13141a 0x8bc4e483a31311)) (q (w 0x3842597c65f17fa 0x1a645974a0d941a 0x28343b74b2f9356 0x26245278a16941b) (w 0x116450486d30d8e 0x293e4d58699165e 0x3832597cdef1281 0x8e41ad8ba390fa)))))) (q (q (q (q (q (w 0x31846788a169b0b 0x8bc18b80d903c6 0x26244b2894113ca 0xe8c20383a50732) (w 0x22ac5898d851392 0x1b7c50189ab149e 0x281c5078a151c26 0x2822527ca0d07a2)) (q (w 0x1a64610865b1a72 0x34bc6588a1099e3 0x1b244a08a09142e 0x33c2658c3a70da6) (w 0x2624119836315be 0x27244b280e51962 0xf4452784050812 0x28545038a0f141a))) (q (q (w 0x281e70986df1406 0x293e1158ba31605 0xa54675826f165d 0x8ac52788190f4e) (w 0x250422a8db6965f 0x272420383a512ca 0x242c5028a0b165e 0x283a22ac31f07a2)) (q (w 0x2f94508845517c6 0x285c2468a091312 0x19a436787691356 0x37d437c86c10d9a) (w 0x24343ac8a071bf6 0x115634c8e131406 0x1512485c80119d5 0xc5c5254a0596ca)))) (q (q (q (w 0x2cbe06f8928940f 0x1de43ba83070e25 0x32c633b8a1d1747 0xe8c2088b2f1391) (w 0xc1438a8a210ef2 0x192c1e886910d2a 0x170c248853d1bf6 0x4643a78377121a)) (q (w 0x285c3ad85c71282 0x11546de8a111962 0x28546978a0c860b 0x36f45088a03060a) (w 0x170c50485c71282 0x383a182c4550eb6 0x8ac485490d88b2 0xf444d5831f149e))) (q (q (w 0x384c5018dfb0df2 0x170c50485c71282 0x27241ce89890eb6 0x115418289e50732) (w 0x285435b890c941b 0xe644c489c9141a 0x282418289e5073a 0x1d6c2e385c31282)) (q (w 0xc1622a8cb1142e 0x283c486c5b90eb5 0x33aa182c455060a 0x1b046de44558636) (w 0x2826441881a9313 0x283606f862b1881 0x522508cad110fd 0x1b5a510c383103e))))) (q (q (q (q (w 0x2ec46d64a4f8cee 0x33c621787129963 0x1dba697c7750ef2 0x1db43808d3989e6) (w 0x37be2de8c349b0b 0x305257cc33515f1 0x1e3c5014df58b92 0x212a182c3051426)) (q (w 0x334a6fdc4650f3e 0x383619a80df0c56 0x340a707c03508f9 0x34822f0c5e10bd2) (w 0xbb45f745e98466 0x17fc2ae4d03822e 0x384639a867a9a43 0x3532709c52f0ab5))) (q (q (w 0x92c6844d4d8dc2 0x386629185669c2b 0x1ca70ac6f91c29 0x19b23dbc7bf0f6e) (w 0x16cc2464e0f9c1e 0x2cec4794e1b8926 0x19bc37b847c9677 0x378a70ec64d0ce2)) (q (w 0x114c32c4e1f8732 0x1a9424384aa9c43 0x38962ef855a9c47 0x12b25b0cb611bed) (w 0x2e741b14daf9b5e 0x1ac411982949c4f 0xc143c28a1a9c53 0x116432b43059406)))) (q (q (q (w 0x1b9c1198bd89c57 0x32e665c835a97b3 0x1e5419c80cb06b9 0x18da716c7c10f3a) (w 0x30e41b14e2f8c12 0x38c606b81e31873 0x2ce2719c4870ad5 0x55230ec61f0c3a)) (q (w 0x1b9c32f415588b2 0x2fdc24c86809c6b 0x15125fbc74d04de 0x34742514e3795a2) (w 0x8cc6304d1d8cb2 0x38ee07b85629c73 0x100c0808c511661 0x33406e87949663))) (q (q (w 0xe1271ec14918a3 0x323a71fc2991682 0x39063a68119090e 0x1b8e37182251595) (w 0x1f02721c7390ad5 0x7543bc4e45867e 0x15e429b8e47825a 0x1cdc3404e498ae6)) (q (w 0x2204413888b0706 0x1a02725c74d110a 0x1cd41c18e4d9bb2 0x121c725856b0e72) (w 0x392e3a681190b1a 0x1a0408684850aed 0x1a0657488ad0706 0x522727c4530ab5))))))))) (q (q (q (q (q (q (q (q (w 0x99c5724e51851e 0x224c28f4ae584d6 0x394e369875a9127 0xcd406f8b0f19a5) (w 0x1d6a587c5850232 0x1b4c2464e558d9e 0x16bc5ea875b0d92 0x14bc2d4855c9caf)) (q (w 0x396e2ef87669cb3 0x331a72ecac50ead 0x331e3258c01050e 0x1e6272fc2330cbd) (w 0x1cdc32e4e618452 0x33c1ae4e6386b6 0x8f419c87951ccb 0xb9433e4e678452))) (q (q (w 0x174c0b642e985d2 0x1e720b6c1910332 0x1e2c50c41918fea 0x114c5c847f5860a) (w 0x2e462ae855b018e 0x138c2314e698c0e 0x196a735c65d0cb6 0x210c2314e6d958a)) (q (w 0x11646434e6f8f22 0x39c636f8ac8990f 0x25a2739c7f51405 0x39b43ab49698c86) (w 0x1962736c72d0e6e 0x39de2a48e758e6a 0xe0a73cc403160d 0x3945a74e519ca2)))) (q (q (q (w 0x244c1aa8d569cf7 0x41273ec0110012 0x177273fc0110012 0x39f2740c5390176) (w 0x16c40964e7d8026 0x113445a857b0ae6 0x244c0088013089e 0x11340218ada9d07)) (q (w 0x872742c4d9116a 0x532181c2ff0606 0x295a743c0570b36 0x227a744ca770dee) (w 0x2d7c60d489f92e2 0x113434a497195a2 0x3a2e325824f0482 0x3a361f983e51469))) (q (q (w 0x3a3e07280d71299 0x3a46002800f04bd 0x28d2749c78f146d 0x1adc7154e9598fe) (w 0xd342264e2b8b2e 0x3a662f98dac9d2f 0x1e72594c5a51651 0x4ba159c8630566)) (q (w 0x7b474341d183a2 0x5ac3af83b89d0f 0x3a6e3e287e51672 0x25344a8857f129d) (w 0x164c2c28a8e9d3b 0x2a0c2c48a809d3f 0x28aa74ece9d1d3e 0x1a6c33e4ea18b0a))))) (q (q (q (q (w 0x1a6c32d4ea38c82 0x3a9e3738ea58c82 0xf2c1e682ff057d 0x156c078844a9d53) (w 0xc7c4db4eab8aba 0xc7c4dc4ead9452 0x13bc2414eaf9456 0xd141fd83ca8907)) (q (w 0x146e275851a9d63 0xf3c060c0c103a1 0x1574276847e83a3 0x32443bc4eb38abe) (w 0x1de03b81ae9d6b 0x1dd275bc5fd0bb9 0x22946dc4eb98d16 0x21d63b388ed10ea))) (q (q (w 0x1dda476cc890609 0x1c4c3ba4ebb8e26 0x1d3472683869d7b 0x33c66788774870f) (w 0xd8411c84091359 0x39361e889cb12ce 0x2f2275fc4050ed9 0x2f2629185f301b2)) (q (w 0x1cee2b588830e75 0x1e0c760c7851459 0xff40b981b49d87 0x14dc095857a9d8b) (w 0x3b1e13286948257 0x3b2611c86eb1d49 0x1512765c7410ae5 0x2e42284daf9b5e)))) (q (q (q (w 0x3b362ad855d0066 0x3412248c0470921 0x2bec3384ecf8c96 0x37ca57dc63f0e6a) (w 0x1b443364df38d8a 0x15ec25b85749da3 0x3b4e22c8548896f 0x37ca76ac0ff1199)) (q (w 0x38442b54ed784fe 0x2a52708c263115a 0x224276cca890a5e 0x3b6e53f80130022) (w 0x197276ec6ab1c95 0x3b7276fc45d047a 0x1a942514edd84de 0x16246ff4ee18a16))) (q (q (w 0x104c4944dff8232 0x332c0a54ee387a6 0x143628681eb0956 0x3b82665ce3710a9) (w 0x206c456885b11c6 0x20041ad48e39026 0x3912772c2951c6f 0xa52722c0510096)) (q (w 0x3432773c6a70646 0x12246c34ee9961a 0x149c3cf885109a6 0x2476d4d878a4a) (w 0xc1450c4edb94fe 0x1236023848c9433 0x386a249c0470925 0x29dc52b4e1b808e)))))) (q (q (q (q (q (w 0x26d64da8cc494af 0x251a521c03f1485 0x192c04a49478bf2 0x29de1a48db0812b) (w 0x308a662ce1f1b89 0xcdc62c4c238d3e 0x331e3618cc698b3 0x3a2a6d8c5811c81)) (q (w 0x25bc47c4dc58d8a 0x1c66352871891f3 0x34c24b7c4471ba1 0xf947184d3187fa) (w 0x38760038e1c9ba3 0x2f6270fc4431cdd 0x1cf47664bd98d4e 0x38463a58e109c63))) (q (q (w 0x358a2eac7610ba9 0x13f43104d638806 0x376e3a68dda8c43 0x2b926e6c03b1b99) (w 0x13f430e4ae5807a 0x14362cd850c8c3b 0x2fda720c0391c89 0x35747264bf78d56)) (q (w 0x1c2627f87089c8b 0x336a6b0c4fd1ac1 0x16444714cdb87de 0x353e6a98d4e91c7) (w 0xcb6196808f0661 0x1432198c52f1651 0x354c6b0450d80a6 0x23e04787129653)))) (q (q (q (w 0x31c26b0c5ff0ed5 0x17b407285230afe 0x39be0bb81b49c9b 0x1972745c8271155) (w 0x2d7c3d3888b17ee 0x9bc1c188211046 0x8cc32083350e9a 0x273635b89cc97ef)) (q (w 0xd44327823f1905 0x217c20d8e409d9b 0x222c1c283830532 0x22144408827100a) (w 0x1882440c26f0646 0x2ca422f80cd0f32 0x89438b87070cb2 0x222c773885f0cfa))) (q (q (w 0x208c5688b5f0f4e 0xe14028804b1042 0x4fc4698b2b1c7e 0xc8c49785230b0a) (w 0x1a64320888104de 0x294453c874f0232 0x213409d83870912 0x314419988a30826)) (q (w 0x31a454583751436 0x270c4f08b310806 0x87c1178233044a 0x1a64313892f14a2) (w 0x190419185c3092e 0x2abc1378d491552 0x2de21c3c0c70d8e 0x25fc6348a1b07ae))))) (q (q (q (q (w 0x20d406383870282 0x270c10f83230532 0x3b9c11989e1045e 0x1a643208deb0ff6) (w 0x2aa43638aaf04de 0x222c6f443879a92 0x190419e8bff1046 0x18f2440c26f0e9a)) (q (w 0xf3455f8519034a 0xaf4216842b1782 0x29dc07e88d11a62 0x31a41a2893114f6) (w 0x14643194b2987ee 0x74c0d28bc11663 0x234415e83cd0792 0x4fc545810301e2))) (q (q (w 0x31a41fb8b2912fe 0x170c4988a7b068a 0x286c2098880834b 0x8bc4f089c3034a) (w 0x204c7738c41043e 0x9bc1c38deb0ff6 0x2aa455789a30c82 0x1a646a486c70da6)) (q (w 0x3340ef8ae4834b 0x143c62181490296 0x214c14c84ad04d6 0x165c02b87d50ff6) (w 0x1dd43458572870f 0xe1a594c7411103 0x2aa41338d7d08b2 0x2ba46da8e3f0f4e)))) (q (q (q (w 0x2abc19186bd1046 0xa2c02b8edd1822 0x12445338a7914a2 0x27fc08c874f1516) (w 0xe8c4d14387952e 0xe944ac8413070e 0x30821c3c9ff067a 0x27343758c25984a)) (q (w 0x2abc6da8aa9045e 0x268c02b8edd062e 0x27fc2488a67152e 0x37a61d18a350a7a) (w 0x38fa0d2c1a51bc9 0x77c0f4841115ca 0x87c1288c291a62 0x36406e8c6912fe))) (q (q (w 0x11646dd80c7019a 0xc8c35e8db51552 0x268c02b8edd155e 0x148c53c8a510746) (w 0x1d3c2488a670b0a 0x286454b89ff0232 0x1d4c29e8399070e 0xe1c6f489c2870f)) (q (w 0x6943ad43878732 0x43471f41a58b86 0x12343a6826f0af2 0x3ae47244de5955e) (w 0xc8c4ff8b2b1bca 0x1a644d1839900ae 0xe1c6de8e570b5e 0x4dc49881a514ce))))))) (q (q (q (q (q (q (w 0x1ffc6fe41a5946a 0x4dc0d283a8870f 0x207c1c041a58516 0x2a840d28ab6903f) (w 0x145c27b41a58f1e 0x5dc004860d0df6 0x109c1e58d3100f6 0xff41a5893114f6)) (q (w 0x5dc23c80089bcb 0xff453d83cb1a62 0x1e3c550834b1bca 0x38ac1cc89e094f7) (w 0x299a53dca7b1552 0x2a826f2c7ff1bee 0x32a40f74de98f1e 0x37ae2d886369953))) (q (q (w 0x37f63208e5d1a29 0x390611882230f31 0x48e3e287d30245 0xf2a092c5370249) (w 0xaec16d47d382ee 0x3bae5688c3e9cbb 0x7ac776c0510295 0x3bbe157879883d7)) (q (w 0x1532778c24706e9 0x2dcc4704ef38bd6 0x11642ca8e7696e7 0x3bde11b83389deb) (w 0x240a033c02b00cd 0x33466f4ef988f6 0x365e06e8d9699bf 0xd7a77dc0df0a8d)))) (q (q (q (w 0x24745dc4efd9cda 0x2d325dcc3fd02ee 0x20541b14eff8812 0xce2780c0d70fbe) (w 0x18444f840e181c2 0x1be420543398bfe 0x1db2781c76f0ed6 0x17242484d399a72)) (q (w 0x184c2ad4f058b6a 0x3b045504f0788d2 0x1b9c6138cea9e13 0x28d4517898b0d6e) (w 0x2982613c9431446 0x2f1a785c6b10d7a 0x2cf46194f0d87fa 0xd44003847f09de))) (q (q (w 0x4a59ec2bd07fa 0x2cf4787c55b0c26 0x2cf600680071772 0x2cf478784750025) (w 0x2cf600680071772 0x3a2e19a8e8b17fd 0x3c3e4ce869b133d 0x3c3c35886a71549)) (q (w 0x3c4617c84349e1f 0x2ee459e8f070025 0x4a783c00d000e 0x90c73c4f138df6) (w 0x3c5637e80129cf3 0x2ee41fe86150ee6 0x2a8a78bc00d000e 0x4a78cca370f0e))))) (q (q (q (q (w 0x3c6e00680071772 0x4a78ccf19156d 0x340038bb900fe 0x1a5c29784909e3b) (w 0x304278fc743040e 0x16a47834f21866a 0x1e3c7844f238a5e 0x3c9678b8e951e13)) (q (w 0x1d6a793c3231335 0x31845574f298dae 0x31864d189ff1552 0x3ca2795c3231309) (w 0x83c78f4f298b72 0x3c7e15e835105b6 0xbe431a80b3012d 0x74c0068f1f16c6))) (q (q (w 0xd4415e83c9079a 0x6dc07b83a89e3f 0x18242158429157e 0x91478982de9e5b) (w 0x3cb478f8f289e27 0x3c4c73c873d0c12 0x16e459e83c91e3a 0x2ee415e83511e4a)) (q (w 0x3c7e1fe800d000e 0x32141958303012d 0x3c740e98f1f047e 0x2cf439e83c9079a) (w 0xd440068f250b72 0x872181c2bd07fa 0xd4411f8c85053e 0x154c0db429f857a)))) (q (q (q (w 0x1b1c24945578aae 0x155c59ec4c90982 0xbe404b80ab0166 0x146a78fc5bd16c6) (w 0x318228dc5bd1c5e 0x2f62630ca350646 0x272c51789e71d16 0x2cf427580129c5f)) (q (w 0x3c7c16e80071772 0x3479183cd03a6 0xaf41e48f1d0aae 0xc0c2de8f0706a2) (w 0x38bc518455787fa 0x146e056851a9d17 0x146c78c86090c69 0x3c7478f82dd0aae))) (q (q (w 0xff41e483cd03a6 0x3c5c7918f07057a 0xc0c2de800d06a2 0x10a403083a88a37) (w 0xa7c73c851b1782 0xf2478e800d0e7a 0xff418185bd1e0e 0x1862ab82bd06a2)) (q (w 0x2f0421481f70751 0x12ec3198f188a37 0x66c2b1875b0a36 0x3c7414f8061033e) (w 0x3c1c39e83c9079a 0xff478b83030b7a 0xd4473c82bd001a 0xa7e3c58ab280c3)))))) (q (q (q (q (q (w 0x1b9c5594303946a 0x184c27b44bb954e 0x155e3c58a348a37 0x34642832b1765) (w 0x2ece13d8ecc8c6b 0x28ca766c3e713cd 0x3c663bf8f078f0a 0x18478b830300c2)) (q (w 0x21ae435851080c3 0x3c543b8860f1459 0xff42ab87890f16 0x3c5e00680071772) (w 0x3c7e5fd8b411949 0x363e6c780d30f29 0x2762625c5b31895 0x185c0094f238f1e))) (q (q (w 0x1dc400680071772 0x38ac5114f2587fa 0x18346f44f299286 0x1c5dc8a350026) (w 0x1c52796cf25001a 0x13dc009471585f6 0x3c4c03084811e5a 0xaf400680071772)) (q (w 0x2f1a240c3fd1e3a 0x1204059832f05f2 0xaf416f823f05ba 0x2a82240c3fd1e3a) (w 0x268c7058959141a 0x2c2c6204a0d93fe 0x31c229857f0a92 0x2bd40ad8b3d1542)))) (q (q (q (w 0x27fc09a8a0d0b92 0x148c1e68715122e 0x2a5c05780ab0166 0x1a5417d848f065e) (w 0xd4424086c70d26 0x2a2c16e8215041e 0x2ee47898aa900c2 0x3c5c559800d000e)) (q (w 0x3c944d1824313c2 0x3c7415e82df047e 0x104478f413587fa 0x2adc48b83c913fe) (w 0x268c09a815b955e 0xc2c7928aa913c2 0xb7410f8243047e 0x3c74789835105be))) (q (q (w 0x340038bb9057a 0x10445e3413587fa 0xa0c5b389fe85f7 0x18fc394821d04ca) (w 0x2d7c2f4865b155e 0x8cc3fd87fd15d2 0x874327815a8903 0xbec240829504ca)) (q (w 0x1ac415e83510466 0x148c08c856a85f7 0x6960d289588903 0x27841cc8c6901ea) (w 0x2aa454583fd05f6 0x6ca17dca350616 0x2eec31a4a0d89e6 0xd4416a82fb1346))))) (q (q (q (q (w 0x3c5c78a8ab30dbe 0x3c747898061026a 0xff40068bb9057a 0x308453342fb800e) (w 0x1a4c40c86c715ba 0x2aa44ff8c611882 0x18da57ac9a313c2 0x6dc0848ddf0b8e)) (q (w 0x3c545598061001e 0x340038bb9026a 0xbec16d82431e2e 0x2eee1fe82bd1e3a) (w 0x299c715839f12b1 0x4a630c6930d8e 0xbec5dd8f2589ea 0xaf400680071772))) (q (q (w 0x3a4c5504bbb87fa 0x256464081f91782 0x27841fe8af501be 0x2f040fb81a495eb) (w 0x2a2c36f8af5040e 0x3c4c0308f171566 0x83c10f8c851346 0xbec16d8243042a)) (q (w 0x4d478a8a351e3a 0xf2400680071772 0xf345dd819f0336 0x66e1fe8351057a) (w 0x66c48b820718c1 0x2aa40308a8b06a2 0x268c78b8ab31e26 0x278410a820f190a)))) (q (q (q (w 0x3c7417d82db0486 0x4d478a82bd07fa 0x56c00680071772 0x2aa41a88a350646) (w 0x87c64289a31e26 0xbec16d824313c2 0x3c5415e83fd1e3a 0x340038bb9026a)) (q (w 0x56e3c28a36826b 0x90c0cdc7851395 0x1834761419f826a 0x2c4c62080c7036e) (w 0x183474a41a59156 0x69471a845309ee 0x1e1419789e70166 0x1d8c1e48b6305f2))) (q (q (w 0x3c7416e86b1047e 0xaf409a821f001a 0x3c6c0cf835107fa 0x288c22c8c26833f) (w 0x1b1c1cf87851452 0x8fc3b187151b32 0x87c78982dd0616 0x4d40cf82bd122e)) (q (w 0x340038bb91e3a 0x28a20cfc06107fa 0x56a0d2c7851e52 0x81e15e83fd122e) (w 0x31ea16ec6371d85 0x3b0a17dc00f0a76 0xbee0fb82fb19c6 0x2afc0d28f231395)))))))) (q (q (q (q (q (q (q (w 0x3c9417d8109036e 0x56c1e4842b1782 0x67c16a8351001e 0x340038bb9057a) (w 0x18409a824307fa 0x170c31e41099e3a 0x4d41838ec3157e 0x1c5dc801309ea)) (q (w 0x2f1c15e83fd001a 0x1b1c349801309d6 0x2ee40cf82d50212 0x8541fe800d000e) (w 0x69640a81468213 0x4d216ac45913d9 0x1e144c54207840e 0x13d65d9813505f7))) (q (q (w 0x1322084c20f0211 0x288c27bc5c30d8e 0x6dc61084f30c32 0x2bc05580b316be) (w 0x327c19787fd018e 0x120c13282f71c52 0x42416d82df043a 0x1d8c1a8877f1466)) (q (w 0x1845148bb30c9e 0x1b9c10389e7066a 0x28bc27a86b1026a 0x2ee415e8f1d1e26) (w 0x2ce1fe800d000e 0x42438ac77f1465 0x28bc059830b05b6 0xaf478e8f13026a)))) (q (q (q (w 0xff400680071772 0x67c16f40b389ea 0x42678e82bd07fa 0x2ce09a87850165) (w 0x2cc1198785145d 0xaf478e8f1309ea 0xff400680071772 0x1e1409a40b3826a)) (q (w 0x13d64028298833f 0x20565688b5f1ced 0x165c22c82990ffa 0xbdc1974af580ae) (w 0xdf217bc2db043a 0x2ba41bec3850e5a 0x10443c28e8a870b 0x3c747898135178e))) (q (q (w 0x340038bb9057a 0x38dc7734bbb87fa 0x3c42613c26f066a 0x2341e482f91d7a) (w 0xd445dd824305b6 0xa2c1fe82bd1e3a 0x318664282fa9777 0x321609a8bbb05f5)) (q (w 0x18d416f816f1419 0x31845b18c85047e 0xaf478e8bbb1e1a 0x3c6c09a83fd001a) (w 0x245c0ad81348c6b 0x18d61fe82bd0c6a 0x245e54280df12a5 0x4d2506c1c5028d))))) (q (q (q (q (w 0x67c5174bbb8efe 0x2ee415e8f1d1e26 0x31861fe800d000e 0x2eee5dd819f1465) (w 0x148c6238a111579 0x3a745158a2d090a 0x1b1c62584f70986 0x250c3588af51446)) (q (w 0x31c0cf8a2913ce 0xc2c13280ab074a 0xb6c10e82f718d2 0x81c32781350486) (w 0x120c36f83511766 0xaf478e8f1300c2 0x1c1fe800d1772 0x2eec630810909d6))) (q (q (w 0x272a030cf1b0c6a 0x18d40598061033e 0x4d431a8bb305f6 0x170c2d7849080c3) (w 0x42619a835a8157 0x120e7648239179d 0x29fa27bc3e3066a 0x4a282c5050eea)) (q (w 0x17a231ac6170c06 0x2f6a508c233179e 0x29fe11985e915be 0xd061a081110705) (w 0x2bd618b822b0589 0xa5a5dcc1e315d5 0x4341be4bbb8466 0x33043ab4c618af2)))) (q (q (q (w 0x1dc2642c59508b2 0x33061b185df07a2 0x31a26ccc26f06f9 0xc5c5fd4e8b84a6) (w 0x1643d8879c9d2b 0x3c4611583629e1b 0x113a096c5370259 0x3c4e12382570a66)) (q (w 0xd8a78bc19104f1 0x8cc77e40e181c2 0x3c6e57283829dfb 0x159a78ec2830439) (w 0x16f46e44f25890e 0x6860d082de9e53 0x1e7a796c119165d 0x2142797c0cb01b6))) (q (q (w 0x102459648518f3e 0x3b862438ee09e63 0x1db2799c3ff0edd 0xfec3b64f3587fe) (w 0x3ce61fd876e9e6f 0x25f279dc45910c9 0xf9c1f28ab3165a 0x1ca47354f3d87a2)) (q (w 0x2a5c72c8a8a9cd7 0x17fc308889e9e7f 0x18045364f418c2a 0x2a2c7a1c97f0c26) (w 0x25f430a8ab29e8b 0x1be44dc4f479512 0x11bc2b14f499522 0x29946008aa69e97)))))) (q (q (q (q (q (w 0x373a7a6caad152a 0xa6a7a7c55d0066 0x2a5a71bc72d1c6e 0x3d465598aa10b5e) (w 0xf441f18b4d1381 0xd7c4008df69ea7 0x16cc5a14f558e5a 0x3d5e5478a5f1536)) (q (w 0x3d662368513097d 0x295a433c1e310cd 0x1dbc7adc60b0bf6 0x3d7e3588d149ebb) (w 0x11cc5c64f618dd6 0x2f946d988cd1d12 0x123c2d686c30506 0x2a545568a651e9a))) (q (q (w 0x1ac432d4f4d954e 0x3d863948f609ec7 0x29745408e2b1521 0x20643d382969ecb) (w 0x30ec1ad4f6784ca 0x19bc229821f095a 0x2ae261dc72d0cda 0x114c5b54f698b4e)) (q (w 0x39642ad8b6b818e 0x16a429787290e5a 0x156c5b5855c9ed7 0x26425b5c7290e5a) (w 0x267a7b6c6c90d8e 0xd444654f6f873a 0x11646264f71817a 0x3bea7b9cf3b189b)))) (q (q (q (w 0x3dca7bac72b0b2e 0x2e046ea4f738d5e 0x15726eac55b0aba 0x23327bbc55b0066) (w 0x1a543278a571eb2 0x16b46d9848f17ca 0x307a7acc27f0d96 0x246ab4c1f81be)) (q (w 0x328c69c85050022 0x1d4c1e98a190ede 0xf4465a8bc707a2 0x1d4c1e98a190696) (w 0x34e43018eda996b 0x3dee3b789811ef3 0xf941e88cb50852 0x32d63a983d31432))) (q (q (w 0x286465a8c891389 0x32d63a983e307a6 0x10a44b383dd1431 0x1dbc51387790c06) (w 0xf443a98a371a72 0x3dfe2fd889e9efb 0x3e063b78d391752 0x355a65accb51ef9)) (q (w 0x328c00880091226 0x32d41d44ca38a0a 0x2ada65ac13706ae 0xf9c4b34f7d98de) (w 0x299a7c1ce8d12fe 0xf9c4d18a8b14f6 0x32d46448f7c94f7 0x33141e98a349f0b))))) (q (q (q (q (w 0x26b2662c7531432 0xfc65cb8a3507e2 0x32d665a8f851989 0x33164ff874f152d) (w 0x3e164b1874f12e9 0x3e1e11986e70cb5 0x4dc1ab8cb50751 0x3de67bc876e996b)) (q (w 0x447c4c78f0029 0x2ea43018a270012 0x3e2e282876f00c2 0x3e364f3874f1455) (w 0x25da7c2cf8507ca 0x3e464b38f8f8f1e 0x28bc5118f731451 0x15f42d48f9107ca))) (q (q (w 0x1b246678dbd0eb6 0x1db436f872b0e52 0x1d344bd4f7387a2 0x1d345184f9192c6) (w 0x3e441f28f9393ce 0x39f27b9cf851ee6 0x2d4c7b986031f16 0xf441ab8d390ede)) (q (w 0xf9c7c64f738a0a 0x3b344ff4f8b998a 0x2abc1f38a309d9b 0x377c1f38c7e9f2b) (w 0x3e543648f8b1b7a 0xe747b98ecd0e9a 0x180c4da4cb5996a 0x34e41f183e512be)))) (q (q (q (w 0x289a6efc3d10ede 0xfbc7b9c9670c06 0x34e43b78ddf135a 0x32d46efc3f107a2) (w 0x2b86570835a996b 0x1b7c55582330d62 0x1ca4396876d16a6 0x2a346868aa29f2b)) (q (w 0x15c5348def0b86 0x2bdc395857d18be 0x1cb406b835d1036 0x29a41198f549f2f) (w 0x1d6c5a186c71556 0x260406b81e31f2e 0x3e5e65a8f950812 0x29a42ef8f751519))) (q (q (w 0x1be46a48f031592 0x17ec76d4f7586ae 0x1b7c3b5860b1f33 0x3dd45558a111f37) (w 0x206c57b878f1546 0x10244c080d706ba 0x3e5c5588f9507fe 0x28dc4d28cb50e5a)) (q (w 0x2afe2828abe9eeb 0x109a04bc505012d 0x14145c944278a0a 0x7d628281f49727) (w 0x2f0255dc5051575 0x14146484bc18a0a 0x2d8e2828b629923 0x2022009c5050025))))))) (q (q (q (q (q (q (w 0x141400848098a0a 0x2628280088023 0x3ad26b1c5051ac5 0x141473e4eb58a0a) (w 0x3a0e2828e829cfb 0x4d273fc5051cfd 0x141478a41358a0a 0x81e28282069e2b)) (q (w 0x67a059c5050165 0x1414030419f8a0a 0x1416282863480c3 0x182431ac52f1ed1) (w 0x3e562468b109ed3 0x56c55b4f97982a 0x2aaa7bacf751f3b 0x206c70a8af71e76))) (q (q (w 0x2a343c38cd3156e 0x29a42be85a91546 0x1b24667875b1b7a 0x1d343a78ab11532) (w 0x3dd41ce8a01146e 0x3dd665a872b0e5a 0x2aac6a4845514d1 0x1b7c3ad86991a2a)) (q (w 0x11563948ac90b72 0x37c6a48f5514d1 0x3e8635e82969f3f 0x3d845558f9f146d) (w 0x1e9c56e8455151a 0x1cb41158b031032 0x2a8c7ba89c5196a 0x1b246de44559d26)))) (q (q (q (w 0x1d343a78ab11532 0x29a27cfc39d1402 0xa6c55580571a92 0x3b1a6e0c7291b82) (w 0x2ac455582930c96 0x29a43a58f6100ae 0x36f405585c31532 0xc5c6e086990eb6)) (q (w 0x2adc3d38add146e 0x8ac58184551032 0x3a4c5518f9f134a 0x32d43968f75138a) (w 0x153c1c587428527 0x124432586710d2a 0x1c4a22ac5bd0b52 0x1d0c63c8dcf0126))) (q (q (w 0x1dac2b0847b0cca 0x1d6c59a84551e82 0x158c334876a98f3 0x1cf42a986729b83) (w 0x3b1e7a08dc08aa7 0x3dd664c8ca71305 0x1b4c2468b111525 0x11527cfc75b0d92)) (q (w 0x1d2c6758a9d043e 0x2a3c4cd8f2714be 0x1d6c2d485b90b7a 0x3e8e1198df688ab) (w 0x16f44cd8a5f1536 0x18546884fa58b72 0x3b1a7d3c76b1592 0x23ea63ccc790eb2))))) (q (q (q (q (w 0x87c63c8f751e62 0x2a3c3a789f698f3 0x3ea62d485b91d8f 0x39247d5c74b13e9) (w 0x1d3c7cf4fad93f6 0x1b4c2468fad0e9a 0x3ea67d4875b0d92 0xd6c06380d718f1)) (q (w 0x1d2c4df4c7986ba 0x28fc56449bf9372 0x27ec3a78a92947f 0x3eae3a68faa9f5f) (w 0x37dc37c822b137d 0x2a747b78a631592 0x3d227b7cb43182a 0x29745648df70456))) (q (q (w 0x3dbc3a58999151e 0x31e27b7cc150ca6 0x31e61498cb50e5a 0x2d0c2468b111edd) (w 0x31e440c87a7182a 0x3dbe09b83570752 0x1ca452f8a3f14c1 0x266c51f899c9f63)) (q (w 0x28fe3948fb11bee 0x29842c6805718bd 0x3ec639682331522 0x375437e85311065) (w 0x3ec44cd86071592 0x3cc447d80d703c6 0x2a9247dca3f1eea 0x2a3a7d8ca910e96)))) (q (q (q (w 0x26627d9ca9d0e96 0x8cc7dac99f0e96 0x3ecc56486df0cb6 0x1ca447d8def1f62) (w 0x1e9c3ad8699196a 0xea463c881915ba 0x23ee7b7813706ae 0x181c4cd82331535)) (q (w 0x31ca51fca3f1baa 0x1ee27d8c779071e 0x185470f89770196 0x3dac32e80510bbe) (w 0x38dc14a826904da 0x29c4491853d0e52 0x3e9c22082331afa 0x3b2450886df0dd2))) (q (q (w 0x266c7938a9d1536 0x28fc24b8def1f62 0x20e47b788fb0a5e 0x2b1c3d487a715ba) (w 0x1cb463c881b1032 0xd5c1d48293196a 0x23ee3ad8699026e 0x2abc3a58b11152d)) (q (w 0x28fe60a8b43091a 0x1efc06581df1a81 0x9a413685a10f22 0x211455788870e96) (w 0x39ac14a8def1086 0x1f743d38add14ce 0x206402b80510096 0x8cc1ad8e371036)))))) (q (q (q (q (q (w 0x268c1918a3f1552 0x23ec4978a5114f2 0x1d4c396875b0d32 0x16863c7853d196a) (w 0x20643d384551f49 0x1d642dc8aa118f2 0xd5c1d4878f0b42 0x246ab4455826e)) (q (w 0x2a422d0c0111226 0x2972422c9f90e9e 0x3ea2443c9ed0e9e 0x4dc22a839d0f1e) (w 0x4c45a44558526 0x298c2c68a9291f7 0x350659a8742947f 0x11527b7c1750bb9))) (q (q (w 0x1d2c52e44558f0a 0x14bc7d84fa594c6 0x3ea63038dd49f4f 0x38dc40c871f1a2d) (w 0x1ca4396823306b6 0x288c02b8a2f1a2f 0x1b0434c8455196a 0x11544c5875b0d8e)) (q (w 0x28ac3a58a309f63 0x3ee67d58fae9f6f 0x3eda7ddc611144d 0x39aa7cbc4551f2e) (w 0x64c01181651062 0x197406b81e50332 0x1ea456e89671432 0x28b42ef861507fe)))) (q (q (q (w 0x1db440d8819135a 0x1b843758e691ed6 0x8cc63c86df0dd2 0x287c5178a351422) (w 0x1ca43968a31144a 0x1a6429e8cb50ea6 0x125c22a8fb70a5e 0x1d6c7d88f970dae)) (q (w 0x2a943a689f88dc3 0xd5c37083a89063 0x1b9c50846e1826e 0x31e63968a2f1462) (w 0x3ec465a8f970dc2 0x1d344c346e188aa 0x1154370898a9cd3 0x2c7c37b8a268dc3))) (q (q (w 0x28d428586bd1876 0x35021c5c38b145a 0xe2c6df8219041e 0x262c51185b90afa) (w 0x16f4248864b0d2a 0x31fc2d48fb70eb2 0x1adc68b438b8b72 0x32d402b838b145e)) (q (w 0x1b842de8a231316 0x16a47cf438b88aa 0x279c3a6874f1456 0xe2e22a838b073a) (w 0x31c456e85df1a65 0x334c2c282331032 0x296c5308a6701be 0x115639587290e5a))))) (q (q (q (q (w 0x78c2ef8cc312f1 0x245c5428c5f18e2 0x1cb41198f751552 0x38da370c1370e56) (w 0x15c2c686e10646 0x50c0cc445588aa 0x177c2048efb12da 0x26c403a876b0eda)) (q (w 0x196c7b0845f0dbe 0x2b74028804b0cba 0x206471b87a915ee 0x37c66982331036) (w 0x1cb452d8a6114ce 0x2a1203ac72b0e52 0x38dc11986e10b2e 0x1d6191807500ae))) (q (q (w 0x115403a87bd0f9d 0x1b04363878500eb 0xe2c65a87530cee 0x2cac22044558d32) (w 0x1de41c785788dc3 0x245e5c18c708f9f 0x2abc51f80df0df2 0x2e0e395872d150e)) (q (w 0x37c2cb8f49122d 0x2e0c3a58a81152e 0x194c395872d137e 0x219e3968866922f) (w 0x25cc4dfc40916a5 0x26ea5c1ca8b136e 0x7646718aa116fe 0x1e3c6388c5f0bbe)))) (q (q (q (w 0x1cb44338b8301be 0x15c1c58cb50e56 0x30ee697829296ff 0x11563ad837708aa) (w 0x1de43ba808f1921 0x1f3c7da4c7f808e 0x330e60a8b43091a 0x34ba68bc5971e75)) (q (w 0x330c4ce8d171eda 0x265c669881b15ee 0x32d4395872d08aa 0x11563ad838b0526) (w 0x2d0c24687cf1f6d 0x2ce2661c293182a 0x26433f816505d6 0x324438283b9076e))) (q (q (w 0x1dd424280470822 0x28646d587cf0ef2 0x177c20483ff12ce 0x28d44d6876b0eda) (w 0x28c463c8f611a8a 0x1b1c36f845f1f6e 0x8cc511865b0cba 0x2b746618a2f1c56)) (q (w 0x206441488ad0f52 0x37c66988131036 0x289450f890f1316 0x1c9c39684551452) (w 0xa4c65a87530e52 0x11563ad86990716 0x19fe4f9874d150d 0x31e6557874d13fd)))))))))) (q (q (q (w 0x4dc1ab84550751 0x330e3c78a8288ab 0x36ae1c58d418b86 0x8ac18b86bd1c6d) (w 0x296c02b88671706 0x15f41c58cb51b56 0x39ae1c687789b57 0x3e5e0558f3b8d2a)) (q (w 0x115451487851b55 0x336c6814dab8716 0x78c2f28359028e 0x119442587bd1a52) (w 0x31c416282c90046 0x354c6968819101e 0x1cac57b8d5510ca 0x334c40d87dd1aca))) (q (w 0x26ea681c0df0e5a 0x3d5c6818aa10df2 0x194c191878f14e2 0x125c2e18f578dbe) (w 0xf9f8afa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(4,14631403653),(8,14631403667),(9,14631403683),(10,1008895386771816544),(34,1035923583082487970),(44,9740205143287027277828),(45,193140408490553001469529890820),(48,102815948365981),(50,756688309946753156),(51,900812294652600457),(58,1397794588774056982382123866004030549627064908296418041881),(59,56825417187140972093513861),(68,14942214005766452543494),(70,11879645343),(71,16040902801),(74,1062976521022054601),(75,95668115996806),(84,92369782481033),(85,136904298930375),(89,8523238030302826962997),(91,124824616366432827151122451),(96,117658147291287),(97,990912328639078547),(112,8052879203663402824205443363217414),(132,1387141674270367780),(133,35893456202735479654127435789053788292),(144,10256777031044749778962),(145,1744480360882367976155257424183302),(146,118761685459091),(149,118210789040275),(150,7933050311282644942999),(151,963857191877664914),(152,963870386017198226),(153,963870386419859607),(154,842268249014116476),(159,76171514163677233965932569),(162,148568824826174063128862687240),(170,160630559199384287956843076351652633583686),(173,2080893),(182,47193313638443078578501493526236381196),(188,66801232054392092378579076),(200,10883930309550351187974),(205,12080619572),(207,842268249014116417),(208,584364524439560528934246506645),(210,11400484171913575448596),(227,84628312650750550461325332),(232,77076917049169904617586839),(245,84628386437713650757320721),(248,1947304459941199242945950717706246),(250,1013405584475758726),(256,123156108116120),(259,842273747243393181),(272,89464347821974261319671843),(278,89464347790447414392070149),(301,1026919682631073957),(302,1026915284316102803),(305,3383639),(314,10846928735012546469922),(315,10847144907794660253730),(316,10847144912193109418018),(323,1076460377775333538),(324,123159329734856),(329,1144051202536153113),(335,138555109113921),(345,65798611401359282513404559324264660998),(362,7379517340147044098102),(366,120960775880829),(372,108203214755541699262816303),(377,10920972448372451778596),(379,37554504414688306223515642081594966156),(381,11275313192),(385,16913465468),(386,16711630906),(396,89464347776934416151093256),(406,11879678120),(408,1139534415213011092),(412,1139532216055283766),(415,14499438109751106387972),(416,11437512780695071825939),(428,1318510144822341965204441815818260),(446,1396149973036613654),(450,1860020734655774742),(451,10957658747848140128288),(453,1121513413190000665),(487,1148520721598988442),(504,138550008324149),(528,23576378033474275484352518),(530,846779546565206189),(531,6899906537417474179206),(546,179227241136199),(549,887298196832829572),(550,109412279795844),(551,950348591616016516),(552,1022406185653944452),(554,9187451418593831854105),(557,97019433299366682114301977),(561,11953868503918762827780),(562,11953940561512800755716),(563,11953940565911115702276),(574,954875284611965060),(575,1026932878649892996),(576,846786653429897556466059370521),(577,3800484175735438065709),(580,179226167279687),(581,179227241021511),(582,15436677319),(584,14362935495),(585,15436792007),(586,89070240825423),(603,1049456924771819670),(605,1135043460841013357),(606,1049462423001047200),(611,574473094970082794893887996036),(617,15053020595190753755202),(618,923326993851793540),(620,986377388634980484),(621,900808995714924616),(634,15975348768584749072392),(635,3800484178484351377453),(640,114912656949392),(641,774708206148550700),(642,139103053308061),(646,31435650307131915578294289),(648,12396644407632368042000),(653,71334482607099957166186636),(654,1076457628526428294),(655,1576312652513886238),(669,981902380739747986),(671,59157542089216054855065195877165727765),(672,217903139613398485610763853829),(681,8707894648615906992292),(683,16912449657),(720,119860459094178),(744,12544213862120780636180),(746,1022641234502095135462077472788),(752,17614238568164229386743450646725435398),(756,13134568225872584024105),(782,2150175607069896720337866078683142),(784,8032096675049588280127517135863814),(785,1576312102422495262),(786,1648378493627318318),(789,93393098625440303915671572),(794,1031445275377049801),(804,108203214755541697383677987),(808,126459139874978),(811,257522056795314166893839196185),(831,1035944474742546516),(832,562182363670514569638821320455558934183974),(846,13134626775416653520932),(876,812119194395164532798566768648),(878,126941712560545388294848554),(880,11807064660817247338528),(881,1393944954803470532306562123364968728857985028),(900,18444864046566870888793636277804122116),(903,139102919499930),(905,16040902830),(906,16644022336),(908,31133566489239492302675988),(925,2474746155116704740840080767598614),(936,14647255291908456103990),(957,15973466176),(968,14351864145614343290884),(969,224496517633718386492145986908729745885438107503951876),(970,14499438098204019703812),(971,1825580282690812405835944039596036),(972,14647012050793696116740),(973,2515281263158786803703400460992540),(974,14610172612439680614406),(975,15089733908562725355524),(976,15089787958356128956422),(977,299612925305010673274476331028),(978,765084727195193116863389728804),(979,3481897),(980,3514653),(981,3547417),(982,15237560108916392214578),(984,3252489),(985,3318025),(986,3350793),(987,1582216129874555527191914881269764),(988,212522434585259103273066868442397856799337966311882756),(990,3350797),(991,14351918195407746891782),(992,14462598659850004201478),(993,126033542186047456325828627),(994,14794640053176776130566),(995,129660319644891343849947155),(996,32702415028987189600061777988242621852080230498310),(997,15385134061506068627506),(998,15938536383717355175986),(999,1148536666665304247),(1000,3252503),(1001,8080529691580627828893),(1004,3449113),(1006,3514649),(1007,84628386370159656615223316),(1008,3219739),(1009,855787295844049043),(1012,3416349),(1013,94905178138069340432818202),(1014,3547421),(1015,51675685662887813990250139063127580692),(1018,12482781242),(1020,3350823),(1023,3449129),(1024,2531625),(1026,3547433),(1027,3219755),(1028,972895730703450244),(1029,3416365),(1031,3481901),(1032,3547437),(1034,1032474637598514423531754258452),(1035,2629913),(1038,2454463747326589378295915178532884),(1039,10367601628269349584918),(1043,3547447),(1044,3383611),(1045,3416379),(1048,1035953270835568740),(1049,119860459012136),(1054,860287594587676818),(1055,3547457),(1056,408364763334237644928849831261654726410261),(1058,1026938374999433316),(1059,3252549),(1060,3318085),(1063,3252551),(1064,12064467880474358890500),(1067,3449161),(1068,3481929),(1069,3514697),(1071,13208337187768711438383),(1072,14499618272979467206722),(1073,14610298737421724516418),(1074,102761941677051505598177305),(1075,294656328116299001966723538952),(1077,14462679743887837822992),(1079,841867236465978068260494712852),(1081,8302025743848065728657),(1082,20771662155537440301522509057554415676),(1084,1535760461839237140),(1086,11363577188362316185625),(1088,9408888943313138933970),(1089,3514711),(1091,963880283634851912),(1093,3481959),(1096,139648849559684),(1097,1765463836863447070),(1100,1026909785281298532),(1102,3514721),(1103,119860458913820),(1105,257522660409556646080314417160),(1106,3449189),(1107,309517654655852345188011106340),(1110,3383655),(1112,3481969),(1114,963859390498111574),(1116,1040450275608436886),(1120,954852191243370580),(1121,810737003167514676),(1123,1387141124380270633),(1124,89070240825408),(1125,819744202422255670),(1126,1116981777828708472),(1127,729666712316706840),(1128,1134996176338190460),(1129,12617996332616766644249),(1132,3449209),(1133,31132238197548901095252000),(1137,3445605345626867778244032418296304624535224326),(1138,544758000333823975430472908932),(1140,3416445),(1141,119860996178004),(1142,140204444147770),(1143,13134644787616005505092),(1145,11437512784544503603222),(1148,386269332112014665571836854288),(1149,8043744298617606799446),(1153,990909029164671124),(1156,124826092412248034099478578),(1157,11400416626716331769881),(1158,136904768757973),(1161,14631403655),(1162,62870636635070970534658181),(1163,2564897432040270494205110612015733521284169753),(1164,972895730300870809),(1166,986391134744920196),(1168,2548021),(1172,35665599345142918407176212),(1187,123709756711066),(1204,2048768509300306193827614299308036),(1205,71333523232275341860118673),(1207,262469585527588075253608267780),(1208,1032473428561955796014757871636),(1220,1121523316178034903),(1223,554626153516774707917492453380),(1226,7971868418978875625020946746196004),(1239,777520038636113977860575043625),(1242,119860459044908),(1247,139103590260893),(1254,89464237222574612355031048),(1257,119860459110452),(1269,837764099160416317),(1272,119860459126838),(1282,13171389648178554486852),(1283,32644797613773472068378665),(1284,2810165),(1286,84628054283725385901482004),(1288,32644797613770723155132457),(1292,12483231802),(1296,2393542227302386202213211216969736),(1299,14631403584),(1308,70126147164364328548991108),(1309,75264155698213596261810308),(1311,8486466154184659640345),(1313,3763523139640452431888),(1315,93998336303003415255498774),(1316,564532698138107373520033136656),(1317,32644797613767974040477737),(1319,1049464070926041191),(1321,421969742677092898114105378711087295365124),(1323,136354073247864),(1334,138553096503420),(1339,815246651317002387),(1341,188591534238364628805717744101133146864570958740889625),(1343,32644797613773472336879657),(1372,8449599696438547857609),(1373,139104060465377),(1374,103366736637259346346434585),(1375,1013405584475791494),(1376,3416373),(1377,3088693),(1378,3088741),(1379,3449141),(1380,139104060448981),(1381,2150158270771006118228631549427716),(1382,105015844192401),(1383,139654957113532),(1384,3416405),(1385,77076068507949713904205980),(1386,11437661434119002185778),(1387,15975173135897138167840),(1388,1387141674270367764),(1389,120410953269398),(1390,3481957),(1391,2924853),(1392,267426484283635808378470940708),(1393,212522434562944746281378621978594027842483066687766532),(1394,1582191373794258791636246970105860),(1395,8560320698774203957381),(1396,3383607),(1397,215421214094099937019488895001),(1398,240186664156287369514148298777),(1399,124259512238227),(1400,3088695),(1401,1387141674538803220),(1402,742796666966704734627153920041),(1403,3514709),(1404,11363649245956488470569),(1405,841869352860943665953132683284),(1406,1391678813230661720),(1407,11363649245956354228269),(1408,11363757354887399489581),(1409,11363464594523139973161),(1410,11438129791437348683801),(1411,7859159751647963676829),(1412,990910679572750483),(1413,2793781),(1414,2793753),(1415,26297272793356932942602248),(1416,118761685950662),(1417,3547445),(1418,886400735498763035597200613417),(1419,16980082797),(1420,16979435581),(1421,13577744951052738560048),(1422,990912328639176863),(1423,124259512524978),(1424,100065961246871),(1425,1071983720276500646),(1426,94906395879884483602112562),(1427,972895731307823254),(1428,9408888943313138933939),(1429,2089023),(1430,139102516641949),(1431,292179541232683067103909191702),(1432,1013430876934578321),(1433,125908175700131),(1434,8560320693827207323812),(1435,138554371711148),(1436,2150158270771006118235229424582662),(1437,2393542229418190921537392270819348),(1438,75263602228335191608819848),(1439,1044961020786016419),(1440,2548009),(1441,136904701681880),(1442,15973777508),(1443,954858789118541908),(1444,92919001186368),(1445,92919001186356),(1446,1139536614571606189),(1447,4464580490782332067860),(1448,13909241395078958186516),(1449,139103590383789),(1450,2629941),(1451,2531629),(1452,8560329705974398525606),(1453,12544177830023884120084),(1454,990912329042010260),(1455,3416421),(1456,210471871973069588414983340057),(1457,105015240040582),(1458,2924885),(1459,11437512784544503603238),(1460,11400556267445663858724),(1461,4462664967283386840522650309533732),(1462,84628386424220445135052825),(1463,107602884474863143000473636),(1464,1387138925356941332),(1465,1697886199932551188),(1466,8560320698775009566884),(1467,8523368657784919367830),(1468,96716463916148333144834080),(1469,3088681),(1470,88521357598816),(1471,2776754511590679860920524678976937856589963289),(1472,16980222149),(1473,8449563617055335612444),(1474,16979435613),(1475,1445688469291827220),(1476,9335097462319832473764),(1477,6936791021115491508372),(1478,1062977070912282820),(1479,1607818055877165076),(1480,36558151411985504444145716676734132260),(1481,56826413405900393277423750),(1482,846779546229489727),(1483,1135001668459929653),(1484,9297843596031196307480),(1485,136904768659657),(1486,11400484201054459166740),(1487,837764093053476917),(1488,8302025743848334500000),(1489,2089190),(1490,139102986346653),(1491,139103321890973),(1492,139103321948317),(1493,138549739921448),(1494,139102986395805),(1495,139102516633757),(1496,16980082781),(1497,1040434329870999715),(1498,9335025397028340605076),(1499,9335025397028340605081),(1500,215421214094099937019488870425),(1501,89464348029142592689324040),(1502,1556544),(1503,524351),(1504,1148522920890466438),(1505,96716463911642534359990304),(1506,8707908163813708046537),(1507,855787295844180131),(1508,2535603290470288584192343247396889),(1509,725165861937872960),(1510,9150611980239077974053),(1511,1607818055877279780),(1512,257522057164172482776318492708),(1513,37178306330818128495681572),(1514,77078208492409444191510680),(1515,860289793879400594),(1516,13134644787066249322537),(1517,1387144423317872676),(1518,10469974044),(1519,7969952822025031721093),(1520,1013428677374058647),(1521,990912329042010308),(1522,120411020517574),(1523,8560320698775009304709),(1524,124259244089522),(1525,1040457422299799716),(1526,1139531116543770772),(1527,193137688850243785514731831302),(1528,17114259615),(1529,9335174021313602289812),(1530,299617156656059775173943246884),(1531,257522661737785269782520864790),(1532,4584351990312889403521841618935954),(1533,89464311135655545251635236),(1534,881488572200419183259267137589),(1535,11437445230550093021225),(1536,1040457422434017446),(1537,12101501001654193168409),(1538,1121523316177952921),(1539,7708197100478522779962659396091940),(1540,12752158772),(1541,11437512782895236112425),(1542,71334187369106840803901597),(1543,139653412757623),(1544,11437373172956055093273),(1545,84627943648301887787311124),(1546,136904567357641),(1547,102762421346446116274118676),(1548,102762421305910970848714772),(1549,7221379649562506678158901750562836),(1550,102762421346442267177951261),(1551,84628386424216047893815318),(1552,13134568224771998818340),(1553,13134568225872584286281),(1554,10957852424074271727652),(1555,31132238202052501259493412),(1556,2109588490735310581555671108599816),(1557,217899512208696292325005139988),(1558,240186966682912686452051746836),(1559,255045572327589054522597621764),(1560,8449455562006669402260),(1561,71334187369105191335133341),(1562,136904701575369),(1563,299617156656059775173943246868),(1564,217895582757038166813528195080),(1565,9187514477234952249369),(1566,841892317396766186440894095380),(1567,841892317396766186440424194068),(1568,11363649243207575085076),(1569,1582191373794443236556237485244420),(1570,12544339963460102823956),(1571,102763306790159455309414420),(1572,9298280537558256238664),(1573,75264155635161002522738824),(1574,103064911087296951567949897),(1575,136903627808966),(1576,118780098020886115820675078),(1577,65289853454974268908798100),(1578,812120101421584147896101642248),(1579,124809067028678),(1580,1387141124380139545),(1581,11437512780696078565398),(1582,1387144423317872660),(1583,217895582757101217208311382024),(1584,93699720981956379263033382),(1585,824256598410518567),(1586,1144051209046925412),(1587,10920927384338698674184),(1588,842272647731773588),(1589,240186059508878591315727818760),(1590,972895731307806868),(1591,139646365835317),(1592,227807566732857313112256561172),(1593,1121520016703504534),(1594,139652339515511),(1595,139653413257335),(1596,1135033562149388407),(1597,127007687327907),(1598,84628054391824420939399176),(1599,140203169210551),(1600,66497856833785376866992273),(1601,68311208692245968312369315),(1602,299617156803705807899793629220),(1603,36573843421020160629440532),(1604,17114292407),(1605,35968937730808280984756244),(1606,9408884439714182324393),(1607,103367511405016791560798230),(1608,1148522920622030982),(1609,5756068744873541566485),(1610,1035927977974489190),(1611,11363464595622852927529),(1612,1026913077574344741),(1613,995415928669397190),(1614,12544200349672563974164),(1615,257507548283359593711190442004),(1616,11437661434118532382758),(1617,66800678661077631243796642),(1618,11437445230550093045801),(1619,1026915276597567525),(1620,1947304454500553425822304321011718),(1621,17113669695),(1622,13872496543862459400265),(1623,8412471985915394564120),(1624,102768029566469341289062420),(1625,972895730301067417),(1626,1121461732251181081),(1627,13872496543861586862121),(1628,881506399244266231986502672420),(1629,8449410519962276364451),(1630,93394020850040255082283034),(1631,11400574283493642108964),(1632,93096623225728386392686612),(1633,123159530078273),(1634,1135024766056366199),(1635,69823915659915026832359586),(1636,108203214782563847118823462),(1637,12138371980050819596356),(1638,136904768676041),(1639,136904701567177),(1640,13134536690777708666916),(1641,11363577188362316300313),(1642,11363464594523139842073),(1643,118761685827607),(1644,2695465),(1645,9866139701226494640779349021149481066978768789510),(1646,9335119980317432512564),(1647,12544200349672429264915),(1648,16980344893),(1649,1121520017039089824),(1650,742796666782169733297973993489),(1651,89464347758918368374235141),(1652,11544125607),(1653,10920801280799883427865),(1654,84628386437713650757304337),(1655,9187550532427432140966),(1656,140203169145015),(1657,7221379648655332684584615657373716),(1658,136904567349449),(1659,13208332683067693391913),(1660,252563344724350988826827685894),(1661,123709823385681),(1662,2089135),(1663,123314344747336099095494722),(1664,107598235323386772274618404),(1665,48959184609269327558280452646149244047076196610279597818056572953),(1666,1144041864204927174),(1667,13134969046789176180772),(1668,1121526065091354788),(1669,900755112597856265),(1670,12544222866021097381913),(1671,2810137),(1672,1008892082800304153),(1673,2089071),(1674,107598382910851810972770345),(1675,102762421292397422382063641),(1676,16980344941),(1677,30528955996465789566951449),(1678,2190757759251544668352068463411268),(1679,2109620692289638907222691686940680),(1680,9335038908376978964628),(1681,2941237),(1682,297081448611686526674397264017548687512426575315386372),(1683,89463204114834492072730649),(1684,56497625724535842859483891440925409293),(1685,11400556238304780255240),(1686,1261056275853246471),(1687,17114644663),(1688,76169337240737896247361660),(1689,107603732989052392986918948),(1690,1121524413809606720),(1691,881488572200130949033750954020),(1692,16980222140),(1693,11363649242107861958661),(1694,1878033483763654697),(1695,17047609535),(1696,9187455946388218216513),(1697,12544222869320035377172),(1698,1603340298196131876),(1699,9335169497920080642076),(1700,136904567431369),(1701,2190750330402161762012256058769428),(1702,14610312254268725903426),(1703,31058024950335131328817159705780938463465598664708),(1704,11363577191111498047513),(1705,1531272257522393108),(1706,12544182333624451440660),(1707,801729803912790148),(1708,1139514621720625180),(1709,74960337607122626161082516),(1710,1139514621720789020),(1711,31058292583779672107377354354880662830898529665044),(1712,139104060399829),(1713,71334666952927559860641949),(1714,84628054292737532555853841),(1715,13134568226422339739683),(1716,11543126057),(1717,17114710079),(1718,819754096349077556),(1719,1013430876867469472),(1720,84628054184644544429195281),(1721,12396644407632099581968),(1722,31058125321384038766863754439154514044222273798148),(1723,1765472083938951214),(1724,11437512782895235981337),(1725,10920940892388331905032),(1726,89464348029139843910148101),(1727,1062975419295498403),(1728,1031449119036588164),(1729,980472087565787576298069237766),(1730,139103523274924),(1731,2194621922103783093433431190290740097091464054401415561220),(1732,124259512541362),(1733,31060032041904160473561125012703293039438213578768),(1734,1062976521022021796),(1735,65305221540006800557070358328972984324),(1736,12544200351321898524740),(1737,11437445230550361497641),(1738,98964435607611),(1739,1032473428561955796012945842181),(1740,11437445230550092947478),(1741,11031504262140027600902),(1742,94905178115550791936065567),(1743,13134568228071808999492),(1744,13134563722822712401961),(1745,12544182333623511449619),(1746,124259512262803),(1747,119686534117683002794442758),(1748,102763306790157805840179220),(1749,616563356765934297725127696409),(1750,12544200349122673451028),(1751,2109598406346506581414622848909320),(1752,103366957998189880329822233),(1753,8523368657784315240595),(1754,5172631012894655723887128110088360),(1755,84627943648315082530856985),(1756,7221379650771543236788617971671108),(1757,217903139613466025860607934472),(1758,136904768757975),(1759,70126220951332925597876386),(1760,76473155304808919395377300),(1761,124830999246169991707115590),(1762,8523427179288354660498),(1763,7261870238004513334668136271986729),(1764,70126147119328882098208916),(1765,463926290647719977),(1766,1764762774112797123438590556241924),(1767,887309743919513732),(1768,26598766346961997491544072),(1769,1013430327178862752),(1770,76472970796833586428920008),(1771,564567156804165031984178462917),(1772,2941239),(1773,272378244514438206082985115689),(1774,819743653069250706),(1775,11543224373),(1776,1535760461839351828),(1777,837768495126552637),(1778,1042421682784182024677563334681),(1779,257508152856949865468035104788),(1780,138553498501185),(1781,1013430876867133593),(1782,139103322153148),(1783,136904701550793),(1784,990910679572963476),(1785,1040457421292904614),(1786,136904567234713),(1787,10920801290145732263961),(1788,2048741269480400219812491260272662),(1789,2028429149014349121198275170451460),(1790,2454463748535957987331105765040169),(1791,84628386433217747979804692),(1792,15167824019),(1793,84931392655893696445202454),(1794,2393557092557860895820887300947988),(1795,11400637341584805478450),(1796,12581075792630986752020),(1797,136904768757961),(1798,29319661241962540315353113),(1799,584377824689863854081204355237),(1800,1022571721747150195846537592854),(1801,990910679707459780),(1802,9335174024613210726569),(1803,13171304057792448725017),(1804,103367511432038939215175750),(1805,136904634474695),(1806,76473118411316372855619747),(1807,207996898847158477818741964804),(1808,13134969048988400787554),(1809,99135717634043377827258376),(1810,972894631594852445),(1811,217903139613466045104141926420),(1812,10920927384338698674214),(1813,3726625148993387438105),(1814,3434420939639543337634424304236807586849013764),(1815,564555670680316744099453976617),(1816,68614657803417266240544902),(1817,846786653983304383377290371094),(1818,13134644787616005259300),(1819,294661163635078491800961581064),(1820,32644797613767974376046633),(1821,8117540287062857719961),(1822,65304004585526153747135320181203599366),(1823,2393581843499448031193139580682248),(1824,119988322805682997972582406),(1825,103367511405016790554009622),(1826,762647535731209033245463379988),(1827,1148517970739388562),(1828,9408812373322172383384),(1829,31435871731112846156939289),(1830,29319661241962540181110813),(1831,990910679573217349),(1832,421996660355358394052522362193109764456468),(1833,136903694819497),(1834,136904567357609),(1835,77078208492409442245214342),(1836,1121517267924459668),(1837,14020520860264573009980),(1838,56826413396900891879309452),(1839,107598382910851808959569961),(1840,982954919004746136508650536964),(1841,881506399096678750456002289700),(1842,11363464594523139842067),(1843,65970911040402277311308018207533801478),(1844,819747499144962088),(1845,17114259623),(1846,36573991008492346287743012),(1847,66499000599488434212601996),(1848,139103322153069),(1849,1523770),(1850,13134568226422340083780),(1851,7221379650771543236786418746949652),(1852,7859128224800969089181),(1853,36573843380488864300179485),(1854,981896881436541108),(1855,8043699249427864813717),(1856,120960977117331),(1857,68010121052573418587717718),(1858,986377388634964054),(1859,84628386370172851560062996),(1860,9335169524312118607992),(1861,1031427131153162388),(1862,138542559174685),(1863,954846687443263509),(1864,1026919682362613907),(1865,2080865),(1866,732891636823335266546228731940),(1867,896316943174353028),(1868,102763306745121806009704468),(1869,1924881752448672614255098183005977527084704378400391954438),(1870,1008923978503487577),(1871,1008923970248548377),(1872,963819254229499929),(1873,13208400242012121243686),(1874,1603340847884836900),(1875,1603350193733672996),(1876,6936818042713188614298),(1877,544758907139085341769740632196),(1878,116559775957041),(1879,117659287601201),(1880,1139515171880214682),(1881,68916741670855888258367620),(1882,140200014643334),(1883,1013430326775750810),(1884,140203370799303),(1885,140203169136814),(1886,17114644654),(1887,139104060088493),(1888,15033409632),(1889,1835133),(1890,66497819940297229112336524),(1891,1008923976489951328),(1892,1603338098971156525),(1893,118761685827763),(1894,1135007165749575733),(1895,1144041864204951750),(1896,8707894651363880632489),(1897,102762421305909871135760404),(1898,74961259858751870397988984),(1899,1040457421293019305),(1900,1117008714118381652),(1901,17047437516),(1902,3800421132487614603289),(1903,107598235323386771469148165),(1904,99135717674576324699168836),(1905,35665710021103761037115412),(1906,257509664014233394802250268708),(1907,10920936398134553395236),(1908,10367507065323370291225),(1909,1032535083446714748774889324564),(1910,84628054184646193696653329),(1911,982944340645534065972954054660),(1912,8449455562006669320340),(1913,102763306790159455309299732),(1914,7221379654700699738004498948890644),(1915,119988322805688496067747846),(1916,8449599694786998206597),(1917,102762089264516544363667481),(1918,6247281772059056059876542721105940),(1919,1139536614571483293),(1920,240182432731419742480669843481),(1921,9335083946570463740060),(1922,136903761911961),(1923,16644022392),(1924,16913268801),(1925,125357748199465),(1926,1582206226354241226135316910358532),(1927,126459139391593),(1928,11363464594522804396052),(1929,8449568168490229342342),(1930,1139541012483776675),(1931,2068998914540794743476858210353158),(1932,2031741),(1933,3456776132010745004018079223040450416768843780),(1934,69823804835322751310135459),(1935,255046175757377598275650396196),(1936,11437373172956055117849),(1937,123157382438964),(1938,846786653983331405525146026057),(1939,1008898681950707761),(1940,75264192591702293503836308),(1941,810740296265924657),(1942,292180146544152111757304176665),(1943,123615100264523036400721926),(1944,139102516519069),(1945,139102986395821),(1946,139104060137645),(1947,139104060137653),(1948,139102986395829),(1949,9408884439714182512823),(1950,9150544393255627759669),(1951,76171514105143635567362132),(1952,139103053717532),(1953,1135028616427438108),(1954,1135028610454421532),(1955,9150580424255361155100),(1956,9335119972063175688236),(1957,8449599696438547783828),(1958,5132063715992187568016910403158088),(1959,544758907139085350567243309190),(1960,9298136362446528184406),(1961,626472621728818169759845031989),(1962,294651794644443915313326792724),(1963,102444561494332627637335873923387309386657121153440151951269724185),(1964,614088083253634578787188678776),(1965,1139547060267884664),(1966,1139547060267614328),(1967,13134568224772871004201),(1968,1603346895064113193),(1969,13134568224772870971428),(1970,564565343267803042475728511001),(1971,11400839995867630174216),(1972,8449622213886928822429),(1973,5050864749914173156131076634484772),(1974,1121524415822626856),(1975,990912328638898323),(1976,6899902037115844722742),(1977,1139532215450337308),(1978,1026915284315185189),(1979,990910679573217413),(1980,139654956810397),(1981,139654956810268),(1982,139654888661045),(1983,9335065932722917834780),(1984,139103321948188),(1985,138548934582325),(1986,7896026204449762943029),(1987,107599010100150317097590825),(1988,1008895386771816513),(1989,9298122883533415882805),(1990,117659958960192),(1991,123155771826204),(1992,1035927980323299356),(1993,126456051982400),(1994,1035946675981164744),(1995,631424684228144656839748559031),(1996,1144053408674324684),(1997,139654957113453),(1998,2081020),(1999,12505439635538650756687926402839210027904941203603810125381657),(2000,10920801276951391404040),(2001,89464237222583958740738073),(2002,1035945575462133832),(2003,9408960997608574853303),(2004,76472970819351584565772488),(2005,117659958960231),(2006,631418941240057034010604265526),(2007,1035945574254174310),(2009,1035951073959796832),(2010,1035945573314650152),(2011,126458199466048),(2012,126458199982199),(2013,1139532216391082048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be452e8d031361 0x3d5c5338a590b5e 0x194c2be83231eaa 0x87c7cf86df01be) (w 0x2194229866d0ce2 0x32d4669881b15ee 0x1d64395857d0e5a 0x1ef40394d038c96)) (q (w 0x28b44258d0d19da 0x288c01185c308ca 0x35a44d68ceb0592 0xddc6818a350df2) (w 0x203c3d387dd0ca6 0x87c06f8d551032 0x114c33686df0ce2 0x334c40d8af710ca))) (q (q (w 0x1cac2be872d196a 0x3e82681c64b0eb2 0x288c34a805704ca 0x1e1451680ab0b86) (w 0x19c410f8d03188e 0x2bdc3d3886508a6 0x37c669881b1032 0x32d4395872d1b56)) (q (w 0x192c22a87590afa 0x340e1c686948157 0x1d643c78f971335 0xa4c055898b0c96) (w 0x16bc54040ab88aa 0x2a1c3c7874b1506 0x16cc2e18fb29b57 0x3d5e1158b609eab)))) (q (q (q (w 0x1e3c7d98a5f16fe 0x3d5c48b4b7f996a 0x3d545bf85af1f4a 0xe2c65a8dab0f1e) (w 0x35a414c49178afa 0x300c02b86f90cf2 0x288c42d87a70ed6 0x206c40c85df145a)) (q (w 0x31c46de8ccd0d4e 0x3edc51880df19a6 0x1cb448b8a29146a 0x15f41c58cb50e56) (w 0x2ac3c286798eb2 0x17ac516491788aa 0x3edc06f8c711b7a 0x1cb433c89171452))) (q (q (w 0x15f41c58cb50e56 0x17ae05584550eb2 0x36f433cc78f1335 0x2ac2f5898b1f6a) (w 0x1d2055c4550eb2 0x11543a986b11a82 0xe2c5428a2906ee 0x1e1433b8cb50156)) (q (w 0x34ca2f5c38b1452 0x2a8411989178d62 0x1d25bfc7291536 0x1e3c5bf85c31e16) (w 0x11541c58cb50ea6 0x206456e80ab06ee 0x15f463885df19a6 0x17ac06f8cb508aa))))) (q (q (q (q (w 0x1e1433b872b0e5a 0x311c48b8a3480eb 0x8cc51185c3145a 0x2b7403a8a2f1c56) (w 0x206c40c85df15ee 0x17ac06f8cd318e2 0x32d439587290e5a 0x1d605584550afa)) (q (w 0x345c4c885c30cf1 0x2674669881b15ee 0x1cb403a898b132e 0x11541c58cb50e56) (w 0x3b1a03acc3b0156 0x27da055c5b30b86 0x17ae54e84558e9a 0x4dc1ab80750751))) (q (q (w 0x2a046de8cc280eb 0x19fc36489f30e9e 0xe2c03a8a29073a 0x33343c78f8c96ff) (w 0x1b247d74c3b8da6 0x311e2e58fab0eb6 0x1bdc3a180c30021 0xc3418e8e9a9a67)) (q (w 0x44420084411432 0x25b44d8811506f6 0xc3639689ed14b2 0xa746e285351edd) (w 0x192c37b8671144e 0x288c3b58d17145e 0x114c3c78a3512ce 0x177c61d8c4710ca)))) (q (q (q (w 0x343406f859318e2 0x334c395881b15ee 0x189c65a872d16fe 0x4dc1c58075073a) (w 0x1bdc56d8e7c863b 0x4341868d171062 0x20a41ab8c1f03da 0x34b456388391026)) (q (w 0x350c6aa8d530fba 0x102420080df0b26 0x206c57b8d0d1f22 0x3e4c395872d19a6) (w 0x386c63c876b0ede 0x311c3a9875b063a 0x164c63885df1876 0x1cb45bf872b01be))) (q (q (w 0x1d41ce8627196a 0x288a186c1370716 0x1b244188d170f1e 0x1cac61d830d0d9e) (w 0x206c57b8075073a 0x1cb465a8b7f19a6 0x1b4c055875a861b 0x37cc14e86708157)) (q (w 0x345c7d788450c96 0x1cac24888871f56 0x371429b8d32863b 0x2a6c3258671053a) (w 0x1dac3a68d17153a 0x36f47a889f714be 0x177c229831d0aca 0x1d6c2be8c7110ca)))))) (q (q (q (q (q (w 0x2bdc06f87530e56 0x32d45bf8cd31036 0xe7418680ab0e5a 0x1d34531437b80ea) (w 0x20c42468d171f5a 0xe2e3ac86cf0d92 0x1cac18680ab06f6 0x1d41ce8293026e)) (q (w 0x2dfc669881b15ee 0x3b02186c72d196a 0x2194229831d1b7a 0x36a4055875b0afa) (w 0x334c40d8af7061a 0x1cac06f872d196a 0xe2c03a839d16fe 0x2bdc1868da90156))) (q (q (w 0x2dfc06f8cd31036 0x32d41498075073a 0x1d609b872b0e5a 0x23aa055c6031065) (w 0x102469c876f0c06 0x25cc186c9b70527 0x2a8c3078980863b 0x2a0c307897286f7)) (q (w 0x298e3c28a668717 0x2a3256dcb0b1a2d 0x2dfe4d28aab1c56 0x307e53486d31349) (w 0x2a2a61dc7831469 0x27ca623caa91c56 0x2a8265aca810e9e 0x146475a4d338f0a)))) (q (q (q (w 0x2dfe5bf8a689a83 0x267a047c08f012d 0x1e345514dab9cd2 0x3a6e3c58ab49cd3) (w 0x28ca75aca3700ea 0x1e3c54f4ec18f1e 0x3d5603a8a331d8f 0x15ca7abc5ff14ad)) (q (w 0x1e247aa45a78b4e 0x3e7e3c58a2c9edf 0x158a7aacf551ede 0x19ca7b7c47101fe) (w 0xd2c3a14fa1843e 0x3eae00984da9f4b 0x295a7d6c4710ac5 0x25f47d7c6170c06))) (q (q (w 0x28627a9c3e51ea6 0x5741e18b03197a 0x1de438789c10822 0x2b243b78e890df2) (w 0x32f6393872d0c0e 0x25f43c984011431 0xb242208023031a 0x1de44e084110456)) (q (w 0x3a2437c83230b9e 0x35944328d550dbe 0x322c2ef876f0ed6 0x37c5268a750e56) (w 0x203c40d8af70fba 0x334c56388391032 0x1d47a98cbd1512 0x3d3472440238e5a))))) (q (q (q (q (w 0x299454a8677091e 0x1de43ba83070e26 0x8c2be85850b2e 0x194c7a98cbd1512) (w 0x1d451989a1026e 0x3d8a011cf551d6a 0xd6c36f881915ba 0x1ca43968f3d1592)) (q (w 0x177c3948916831b 0x1cac40d8af71df6 0x37c1af881915ba 0x1cb4553818d1512) (w 0x3d541ab8023179a 0x245e03a89a11466 0x11044be860f19c1 0xc8c633814306b2))) (q (q (w 0x20e440c87a700ea 0x1044396835f158e 0x2a2406f89170ef2 0x8c5538bcd031a) (w 0x26847aa8eb506ae 0x2aca011c0751466 0x28cc01189178f0a 0x3d363c5802380ea)) (q (w 0x18dc05c81a90209 0xcc42ba8f770ede 0xcc629785a50c0e 0xcc47a9c77f1469) (w 0x1d1c515813706ae 0x182c28986329f63 0x123c2d68be5144e 0xf745d489669f67)))) (q (q (q (w 0x35a43924fb787a2 0x18e436f86f90a0e 0x177c0ec88b10ed6 0x334c6458c5f1032) (w 0x15c7158a2f1f6e 0x280c35d8fb31446 0x1dd43bc87050852 0x279c3a28a310e5a)) (q (w 0x37c3a38a2b0e92 0x3d347a98fb11452 0x1d540118f551d6a 0x1e2c4c547558046) (w 0x8e01187551d6b 0x1d563b78d391ead 0x3e1a7a6c7831565 0x1bdc3b54f578e52))) (q (q (w 0x112a7d8c6111f0f 0x244c7d9c0110026 0x3ef623d84751f6f 0x3efe00880091131) (w 0x4400480130029 0x1d0c7a78e129f83 0x3d3e303852f0b4a 0x23ee004801111f5)) (q (w 0x2daa7c3c60b1f0d 0x2dae303852f0b4a 0x2e8630285b71741 0x1d0a74bc34f1d2d) (w 0x180c3b74fc38a6e 0x3f1e36f8d1c9f8b 0x3f2630986010021 0x3f2e29e8f411e89))))))) (q (q (q (q (q (q (w 0x3f3613f8e971be5 0x3f3e214834b0725 0x1d0a7e8c6111f81 0x1b143258be71f9a) (w 0x2a543a58aac9fa7 0x1d143a38a929fab 0x1bf452b4fd59faa 0x295c37e896a9faf)) (q (w 0xcac46681770492 0x4d421387e30796 0x270450c84290696 0xf941f183d312fa) (w 0x4d6559892d07a2 0x25ae50183dd12cd 0x3f66301861713e1 0x3f6e51483e71515))) (q (q (w 0x3b6a7eec3d31435 0x5cc44889150a2e 0xcac03d81b302ee 0x28745d9842703f6) (w 0xf4c4c0837b138a 0x24d451b83e507c6 0x28ca195c3d10c4e 0xf4c4b24135826a)) (q (w 0x25ae4b5891587ca 0xcac3bc84291752 0xcae1e88f550046 0x4d651983e70269) (w 0x280a5d9cfdd1469 0xd5c5d98d9507ce 0x36567be8c891767 0x2ea44be432b8656)))) (q (q (q (w 0x1d41e88a3307ca 0xf945d489629fbb 0x3d547ee874913ce 0x2aca7efc32b07a2) (w 0x3b343a48a3307ce 0xcae03a832b1fbe 0x285a766cc0f1569 0x1d1451883d31912)) (q (w 0xcac7668023026a 0x1d1464a413580ea 0x3e4c1f38c791fba 0x4d67aa832b026a) (w 0x14bc3a1864f1c61 0x2602195c6070b4a 0x1f740a381e3175a 0x334c645881b0bbe))) (q (q (w 0xcac54680df0b32 0x1cb41a58393021a 0x24d4011827f1eaa 0x1d455a87471532) (w 0x1cfc1958392942f 0x144c76d432b9e9e 0x1b2c24784bf17ca 0x5d47814c958b5a)) (q (w 0x3b6c6e285350bba 0x1b1432586f70ce2 0x32545348d171556 0x2bdc43284530ed6) (w 0x334c645881b0bbe 0xcac54680df0b32 0xd5c395872d142e 0x8c13f81351eaa))))) (q (q (q (q (w 0x1d1c54c8a37126a 0x3752195c075156a 0x3f4c327844b1b66 0x14bc7a78e131eee) (w 0x3d5401186070b4a 0x2ad43a38a99126a 0x34fc3494a1780ea 0x345c55586c50c96)) (q (w 0x21942298c9514d2 0x1664669881b15ee 0x1cb41958a17151a 0x9fc09a8f550e56) (w 0x2ad43a38a990046 0x16dc598432b80ea 0x285e4968c910c0e 0x18e2598c0ef1da9))) (q (q (w 0x102455f870109d6 0xe243428742992b 0x12452b82a70a62 0x219c37e82d705b2) (w 0x1dd464a897d15a6 0x2994248858d1be6 0x1dbc3bc842f142e 0x9fc1ab86071592)) (q (w 0x2a544968f550046 0x1de419542d780ea 0x2b4c16c82a690cf 0x146431c81fb16c6) (w 0x324413f86cb00c6 0x18e3b7876b125a 0x124468b8df3154d 0x18c03a872b14ca)))) (q (q (q (w 0x206c2ef8af710ce 0x37c2c28cd31916 0x1cb454a82d71512 0x8c13f813506ae) (w 0x1d45198f550656 0xacc0af85f680c7 0xedc1dc8d550ba6 0x206c645882915ee)) (q (w 0x286404c85971026 0x299444680df19a6 0x2a2420884291922 0xcc43bc8f590ea2) (w 0x24ac49680630aca 0x1c9c3968a75149a 0x1d409b83570e56 0x19dc09a86270046))) (q (q (w 0x3d54195876306ee 0xb5e3c58a2a80c7 0x3d5409b83570662 0x1d1c16b432b8e8e) (w 0x123c62b869485af 0x28a23a8c5ad0d96 0x3f347e148678f16 0x192c338824f1b8a)) (q (w 0x345c517827f0d8a 0x2194229878b1446 0x1664669881b15ee 0xcac16b875110ce) (w 0x3d54395872d00c6 0x8e011827f026a 0x1d4031c9171465 0x3d4c3c581358046)))))) (q (q (q (q (q (w 0xeb2011c1350046 0x1d40118357026e 0x4d63c589e68047 0x27f4195cd2f1d99) (w 0x1d40118aad0e9a 0x27ec03a832a8ea3 0x8c3a887450e92 0x1d664084268047)) (q (w 0x2f42195cb991285 0x299c11984590d6e 0x1ca43968a8b1552 0x34e430185a08ea3) (w 0x2504030834b0ede 0xf8c1e989371276 0x256a2d0c3d107ca 0x2322446c023073e))) (q (q (w 0x1e1455b4a1781d2 0x1ca435b8d009733 0x22364468ab498af 0x322e36486d30919) (w 0x2a8a64ac39d1569 0x2ea44c04d3f8f1e 0x2c4c57c83d107ca 0x2dac5468c571156)) (q (w 0x2aac5348b990466 0x36f434c86c10d8e 0x28dc69f89a51402 0x15125cccc7518ee) (w 0x31d639584590b22 0x2e6263bc78513fd 0x2ad4011895b074e 0x1e3c4a8488d911a)))) (q (q (q (w 0x36ce011839f1733 0x8c718c78512b1 0x3b561cf89429d9b 0x2f426d9cdb30046) (w 0x25525e8c7290e5a 0x3cea7a7c94f0e96 0x3524360864b0922 0x3d663638e0a9eab)) (q (w 0x315c32d8e711299 0x2b747ac89490d6e 0x1cb42d0835b1032 0x254c65780230e52) (w 0xe7c01189391eaa 0x22346d9839f1d9a 0x3d3a62bc0231daa 0x315e0118c57073e))) (q (q (w 0x36f43ba868b0f9d 0x2d542204e718b5e 0x32bc0ec835b16ab 0x12d46a4863b0646) (w 0x16843e78411091a 0xe7c3bc89391286 0x16bc011872d1b7a 0xe7c4a18ecd1ce2)) (q (w 0x22340118db318ae 0xa0c34a45a1873a 0x270403a8a1898af 0x24b41e883e307a6) (w 0x3a410388cc80eb 0x1d44e08a1901e6 0x245a03ac3e307a6 0x1e3c54f8f3d197a))))) (q (q (q (q (w 0x1af453242079342 0x14643828725195f 0x18e43ba86df0a0e 0x22c452b85fb0ed6) (w 0x3d7265ecf871032 0x31744e080e51a8e 0x28640fa8cbd118e 0x1de4214842f1922)) (q (w 0x8c4ab892d0646 0x286265ec78f153e 0x32f448b4d479912 0x81e4d082071512) (w 0xf944be8faf00e9 0x32f64968d4080eb 0x32f42608eb90991 0x11640248a650b8a))) (q (q (w 0x1ac45e88e3708a6 0x1d40c68a890646 0x1e3c54f802312ae 0x81c5e68aa71faa) (w 0x295a03ac3571342 0x1d448b418d8c0a 0x1d62d08a33111a 0x7d452b860b1bd5)) (q (w 0x1de42ba842f0a6a 0x24b43c78a9f0b62 0x81e01189570252 0x7d452b85170c75) (w 0x14d43bc842f1922 0x1e1c54f85b10aea 0x24b444682071566 0x255c03a81291466)))) (q (q (q (w 0x15e203ac0230b42 0x81e09485b118fe 0x255a260c6151c75 0xaca5e6c0230736) (w 0x5840b2815f0f32 0x1c9c39683b9076e 0x16845e6807482bf 0xace1ab83a880eb)) (q (w 0x16864c3874f1331 0x3ee2393c7851989 0x1d3c47d4bcd986a 0x34e43b78fd90c06) (w 0x3f4263fc3d11f0a 0x32f6564876b1ac2 0x32d456e865b0dbe 0x2f441ad84591032))) (q (q (w 0x2114119878f18fe 0x3e34394872d1686 0x221c39386bd1f72 0x1c9e2d08f8d179a) (w 0x1e145e88c7f1989 0x2114785823308b2 0x17044438cb51b6a 0x168439385c91e0a)) (q (w 0x16861598f8d1f72 0x1c9e36385b50eb5 0x8cc19186b11dc9 0x1c9c2d048458e5a) (w 0x1c9e44680750566 0x3e445d4878f0bd5 0xf441f383e518f2 0x221e03a87271f26)))))))) (q (q (q (q (q (q (q (w 0x1642d187b51111 0x110407280a10a8e 0x183c33f84111f22 0x1e3c2f58b6b0ef2) (w 0x1dac71b85df003e 0x2f4432d86df0646 0x1cac394875b0d32 0x2bdc24b85650046)) (q (w 0x20e440c8add1036 0x1cb4443835b158e 0x3e4c67a88310466 0x22342d082b30b6a) (w 0x168e03a87271b56 0x3e4c2d1878518f1 0x3efa2d1c0750e4e 0x25e44de8603033e))) (q (q (w 0x141c5f08fc0833f 0x1a2c3928d890af2 0x2ca43ba87050d0a 0x196c45288bf0f1e) (w 0x1ca4191819f0466 0x25720cfc6df0d32 0x30143b7819f0156 0x16d43ad8d390eda)) (q (w 0x145c2fe8a6c8157 0x7e431d8bc11bd6 0x16d43c78aa10ef2 0xc1405589311f06) (w 0xf441f283e307a6 0x1d41f382b30b42 0x2474140ab911a 0x10b40a98deb0c16)))) (q (q (q (w 0x1a2c3bc8be50af2 0x67e2b28b451536 0x26ec22c8b6b136d 0x1b7c3b683ff1362) (w 0x206456e865b1ec2 0x67c1198bd106b6 0x67e34c87290e5a 0x15e42f5c1270865)) (q (w 0x2d14388868b0ef2 0x17ec3058e7c8e4f 0x1540af89768f6b 0x297c20982670812) (w 0x1ed44fb8a711376 0x1b7c374876b0eda 0x20a456e865b1ec2 0x7c01e88131032))) (q (q (w 0x21141ad8e370886 0xc14393823317a2 0x1cb4191878f033e 0x1a6460283570e52) (w 0xacc2d085b50eb6 0x1d6c29a888082bf 0x182c0a98ce2833f 0x1dd434588330af2)) (q (w 0x1d6c0af878f1336 0x168415985b5033e 0x44009889882a7 0x17e4536415f8012) (w 0x2a845548f6b0c0a 0x22342d087850ea2 0x1c9e2d180751e16 0x8cc3a8c7851551))))) (q (q (q (q (w 0xacc602878f0e4e 0x168c05581530b42 0x54c5d5888d00ea 0x223403a85a30156) (w 0x67c69c8a268157 0x220a9c3d10b6a 0x37ac46484e90bfa 0x28b45e581250c76)) (q (w 0xfc45d980b31876 0x16842da81531f06 0x2ac44680750566 0x28a47dd8f6a8167) (w 0x28bc1198bd108b2 0x16d40cf8c051e16 0x30142d041259446 0x2b7c57c41538566))) (q (q (w 0x1af40a98a2f1eae 0x279c0928a351446 0x2cc15985a11316 0x168c44680750156) (w 0x3e2a055c88d1746 0x1b2466640b398fe 0x54e1d38958824b 0x67e0118ddf1c2a)) (q (w 0x253463a86af1899 0x177c4a889531292 0x1dbc1d385a90dbe 0x1ca43ad8dbd0eda) (w 0x67c0a983d10046 0x8c1f380b3024a 0x2ce05586c900ea 0xe9c49f874f129d)))) (q (q (q (w 0x54e66781258046 0x1cac3968b9d06b9 0x1b246de8b98833f 0x2ac0928c050046) (w 0x11147e344e980ea 0x1e54204884d0eda 0x2f4411c82291276 0x2514394850b0d5e)) (q (w 0x233a2d0c02311ea 0x168449b45a38022 0x67c74780d301ce 0x16a44a8894d08b2) (w 0x19dc3ad8dbd0afa 0x8c4a485650d92 0x49401189531c62 0x2cc27483a702a6))) (q (q (w 0x250a059c0ab00ea 0x2ac01180b31692 0x24fc3a689548167 0x8c05580b3074e) (w 0x16ac5db40ab80ea 0x49637d8a568167 0x3b020a9c24b1711 0x3d6c6f5419f8156)) (q (w 0x24b43ba871103ea 0x2a540cf8a9f00c6 0x27f43a68aad0e9e 0x2234011895700ea) (w 0x1e0c4ac40758156 0x67e28384ac8157 0x13a631d84b50919 0xb222d0c2550ce5)))))) (q (q (q (q (q (w 0x1c92038c6ef00e2 0x26fc4e245ab99f6 0x11ec5ef46ef9302 0x1ca63c58a368e4f) (w 0x1e2c03a472d80ea 0x20c601189430f6b 0x3c5a422c78b1285 0x1e2403a4881807a)) (q (w 0x22263da8a2d110f 0x27fa446c2651f9d 0x20223c3c9f70f0e 0x7d46f5860b0012) (w 0x15d42bc8535008e 0x1c44217877c9013 0x1df44048f528efb 0x1ed451589e70252))) (q (q (w 0x1d243a388311112 0x1d2396c0750e5a 0x185c51342d785ae 0x1ed64b3877d8c06) (w 0xb5c44485b11089 0xb5e03a80230e5a 0x168e00480130b45 0x2a72396c5fb13e1)) (q (w 0x25544fd8887040e 0x1d2416b8fd5181e 0x8c03a87530e8a 0x355a03ac9e30047) (w 0x315a103c0f10206 0xf941b142d78c9e 0x3a407988d09013 0x20c63608ece81d3)))) (q (q (q (w 0x211611984591c4d 0x221e6f18bb313c1 0x2d7c568853f182d 0x19142f0453f88b2) (w 0x197429f8cf30c86 0x27241ea89a68a7f 0xf9c4d145e1973e 0xfac4d34889930a)) (q (w 0x14fa44ccb9713c2 0x11645af8ad10466 0x23d611287988a7f 0x247a070c0e106b5) (w 0x255601d803f191e 0x2d324dfc4fb19f1 0x39040704aad87fe 0x7740f3879c9653))) (q (q (w 0x17b40728c9c968b 0x91c12b88c896d7 0xf2417e80449713 0xf944af40458726) (w 0x269c1f4896085fb 0xe4c10b83c8972f 0x2bd61f18af4842f 0x2e6601d803f0ad9)) (q (w 0x30f2022c2170089 0x3f0210bcac115a2 0x381c5ed4b9d8c06 0x239622788e4973f) (w 0x2ede1eb83d312c1 0x1125e5cec91389 0x8cc5ed40458696 0x138e2718e1e979b))))) (q (q (q (q (w 0x2bce501896b15e5 0x39925e8c3e31e21 0x14ea594cb290676 0xaa410e453b8bb6) (w 0x2f862ff8fba97bf 0x2b82607c3ff134d 0x2e7a570c7330e5e 0x3e44664b9f866e)) (q (w 0x313607c88c8987b 0x157a62bc23906c5 0xdd263aceb3006a 0x118402c4b899712) (w 0x11644d847b18f62 0x118432e4c79937a 0x327637c8f3498ff 0x1a54003820f1475))) (q (q (w 0x136a003c64b1b7e 0x1d0a65ac0110012 0x83c1434cf3868a 0x397a143c6950d22) (w 0x1dbc36f85df140a 0x73c21a4a058eda 0x2146428848a886b 0x1a50bc0f3142d)) (q (w 0xbc23f40078d82 0x33ee0728ad899f3 0xdd26a0c5ff1fa1 0x95c4664dab84a2) (w 0x8d463f4db3848e 0x33261378cc898ff 0x10d26dac52718e1 0x1244003443585fe)))) (q (q (q (w 0x101c20489a69bbf 0x14fe2c8853e9bc7 0x5f2577c35315dd 0x149c090417d83a6) (w 0x332c25141218a46 0x1d0a665c6af08b2 0x5f41e64deb86a2 0x3ac626417d8792)) (q (w 0xb3c0bc8618989b 0x5e60d781b100fe 0x39720d7c3e31605 0x9ec34a42cf8652) (w 0x18660698da28653 0x36d269dc0e71a75 0x2c2c2a64da381a6 0x36d607384611a76))) (q (q (w 0x382105c20b04ed 0x3863e0879d1cce 0x19c26ebcdd71c25 0x14c46904e078d8a) (w 0x389e426848a9a43 0x2b9271bc6fd0ee1 0x389c6474e3b80aa 0x39761378ee69c4f)) (q (w 0xca6364864f0651 0x1862732cb690211 0x3de230cc0d31bc2 0x101c5964de1880e) (w 0x3a0e789855e9ccf 0x2faa766c46f18a6 0x3602741c46f1d06 0x1b3433a866f08e6))))))) (q (q (q (q (q (q (w 0x28f443289449b03 0x368a223c4470886 0x88c6a749458676 0x37c119805100ae) (w 0x2b047754d4f803a 0x3b3e30b8e369b47 0x3b566698ef710f9 0x17de6aa85d30bed)) (q (w 0x5ae292852702d5 0xc5c1158b870881 0x12e025814c970f 0x1eda772c6fd144d) (w 0xcfc52940198032 0x31166af8c44867f 0x357e6478d0f0291 0x1ff45748d97067d))) (q (q (w 0x1fa43eb433f8ff6 0x12e06e804a8fd3 0x11f2091c03b0245 0x7a43e0402f805e) (w 0x3bde22c8a9a9dd7 0x127e2a3849f0a95 0x3c4e29185830a8d 0x3c5e32086a11a29)) (q (w 0x3cf629185811e49 0x151273ace750a95 0x1834008418f831e 0x1ec5c94f4f8bfa) (w 0xcba7abc1b11eab 0x15c14c432f8576 0x5cc7a781b09ed7 0x30966128df69f0b)))) (q (q (q (w 0x3e2e22184490cb1 0x1ff2529c73714a5 0x165c22c8df712e2 0x77c6c149718d62) (w 0x3b1403f80109b07 0x3ebe1288c689f23 0x2b943e0833f052d 0xcfc47a8d82867f)) (q (w 0x7a45728e3f0622 0x3b74557431183be 0x23d62fd89d2867f 0x23d27dfc60f1759) (w 0x377a47ac76f1a72 0xfa44da49899312 0x1dbc69c85fb113e 0xf441f28f809f8f))) (q (q (w 0x3f361e888f49f03 0xf443b78d390e59 0x3f463058e368e5b 0x32d27eacf7f0edd) (w 0xfa465ac9b11e2a 0x1db469c896d0bf6 0x3c561e88fbf0ede 0x3eae00880091f55)) (q (w 0x3f1e1e88fbf1f8d 0x1c027ecc6df0bd1 0x17ec4194fdd8586 0x3dd41ff8fd10ede) (w 0x3e046a8887d060a 0x3f862c08c189fbf 0x3baa7f1c33519a5 0xe8c49e4eeb83be))))) (q (q (q (q (w 0x303c47a4fe5874e 0x3647048c1891eb 0x345a704c59703c6 0x30627f3c5770a42) (w 0x30662c08ad91616 0x19bc51c86fb0011 0x1be455d81529fd3 0x1cc63988c449577)) (q (w 0x31160e385d11b15 0x3fae0f180d9028d 0xd727f6c15d0795 0x3fc60698fef8676) (w 0x303a7f9c5df0a95 0x1cd42a54c0f87f6 0x54e32581529feb 0x39e267cc4f119f1))) (q (q (w 0xd2c7b84e79868e 0x3fde3038d409ee3 0x23ca5b3c02316cd 0x180c77f48f38046) (w 0xfe01f89be9ff3 0x381a4dfc74b1e79 0x10247674e078c96 0x2cbe0118b2e9d9f)) (q (w 0x3b8a5fbc6ab17ed 0xf5c5dc4ee38046 0x3cb63a78f2c9773 0x1862664c6a11991) (w 0xff47c246198676 0x2fd60118bf49e7b 0x2cea494c0231251 0x11244b44b3b8046)))) (q (q (q (w 0x6604d80188893 0x37f24b4cc9d1f8d 0x8c5cf4dfd8d42 0x2e1e1f18b86973f) (w 0x353a29fc6b70a7d 0x8c6924d4f8072 0x1cae3958d869a4b 0x33222bfc57f16d5)) (q (w 0xe400c4b6b8e9a 0x1d163a28dfc8033 0x363a642c6b31909 0x148c3954cc981ce) (w 0x10041ff895e8e57 0x54e36281529b0f 0x39d26c7c2bd02f9 0x2b626fec45f0dd2))) (q (q (w 0x355a73ac0e507ca 0x14ea7c2c0090026 0x14946ba40c5818a 0x2b445af85491cee) (w 0x25c43eb8225046a 0x1ac42cb84591b6e 0x8bc612422581b2 0x152615c821c8a77)) (q (w 0x3faa4b8cc511dd5 0x177c6d6481f903e 0x314610d8650984b 0x19621c9c27f0725) (w 0x1fe445d46f18de2 0x40c07888ce8ff3 0x2be44908ca49aeb 0x38ee0278e3a9dd7)))))) (q (q (q (q (q (w 0x34845f98b811065 0xb5e16b88cc9f8f 0x158a01ac0350895 0x3eb27fdc47b01f2) (w 0x3ac61e4fad81f2 0x6362fc818c987b 0x3ff62cd858d151d 0x156c7bb80ef0895)) (q (w 0x3aae7bb8eaa9fff 0x51a721ce431821 0x3fc0db50018faa 0x3ffe7ff855ca007) (w 0x46457482631c85 0x1a9435389909c87 0x191e323867aa00b 0x2a3c4fb8edd1539))) (q (q (w 0x162452e4a9d94be 0x3ff67fe8a5f1ffa 0x2c1e1a283f9160d 0x274a803cb210bb9) (w 0x35c61c50098bfe 0xc5c1c389cca017 0x258c76e897a870f 0x34ac5e6500d92ea)) (q (w 0x30e2695c2330d6e 0xf541c3500f8456 0x4046364875a870f 0x2b6e2918adb1aa1) (w 0xe1a809c0531b99 0x78c46d438780ae 0x38619380e0a02b 0x3aaa683cd070989)))) (q (q (q (w 0x372280bc73d0c9e 0x2b4032802d0056 0xae23784c5097e 0xd8a016c53311a1) (w 0x11a47db40658466 0xaa25fcf770ab6 0x81a015c5bd0d9a 0x3fdc3b74dc98c9a)) (q (w 0x1cf40c68ab89f6f 0xe544d0418d8b6e 0x36cc1d850198646 0x14c474486731da2) (w 0x16dc0c68ab90a66 0x3a520c6c46f0c0e 0x9c46214e95845e 0x3b461bf838104e6))) (q (q (w 0x406e0058003119d 0x3642404c0e51011 0xf944f04d918bc6 0x9d613a867ca03b) (w 0xba33ece0f0cdd 0x764609402f89e2 0x304e1f6901c89e3 0x3cf2707cf570369)) (q (w 0x2c0768ec51eaa 0x1b8c32c4ec5868a 0x1b8e6c884490cba 0x36aa79ec21b0e85) (w 0x2cac0ad4dab81fa 0x13ec70c8a6e9eab 0x49609289c09c33 0x36b2724c5af1c91))))) (q (q (q (q (w 0x3d944cc4b0d961a 0x4640d24f5793ae 0x3d9606f8fe30b0a 0x38160de81c51c09) (w 0x1ac44e78d4913b5 0x6f4506501d8d7a 0x28360e48e04837b 0x15944aa8d0f1a59)) (q (w 0x13f470c49558b0a 0x2bd45ab887c9a1f 0x6f45f74e058456 0x407e2f681929c33) (w 0x40864bf860d1541 0x408e358822f0529 0x151a812c0111f09 0x244c81245258a4a))) (q (q (w 0x3fac3f4901ea04b 0x295a3f4c1ed01b2 0xc04389501f9a72 0x409e69c90248603) (w 0x3f167e28d3913a5 0xf447aecf5d153d 0x284c20989f6a053 0x40ae035805a9427)) (q (w 0x3aea439c5c310e5 0x1b4c6664c4b9896 0x40be7368bf4a05b 0x392452f50318472) (w 0xea43698c8b14ba 0x15f42c985970eb6 0x1bdc5c65033826e 0xe744cd50359702)))) (q (q (q (w 0x1bf43b550378456 0x5b281dc60b2073 0x3b543f0881b0f52 0x2fbc417882d00d6) (w 0x16a0b6c0df0846 0x37ea211c0a3062e 0xb1c16482af0472 0x102c0c080190846)) (q (w 0x108e1e983570586 0x3a6a3f0c3fb159d 0x3e6c611482d9656 0x1b3c5588c1f1556) (w 0x16bc1d490110516 0x206456e882d1b7a 0x278c19a83e519a6 0x4dc7df89810fc2))) (q (q (w 0x104c50e8f55156e 0x2a6469f8b2b1402 0x2b1477a482f9656 0x3a6a562c6b30eae) (w 0x2b3e4178b2b0732 0x2fbe1e883d71ef5 0x28745e3834b1945 0xf4c3b78d39138a)) (q (w 0x2ac25e3c3d107c6 0xbd41788aab1d46 0x29a40918d49199e 0x6f47f58db71aca) (w 0x251410b88af0fae 0x37c011837714fa 0x2f1c416839d134a 0x2adc54c8acf13c6))))))))) (q (q (q (q (q (q (q (q (w 0x2cac41784111eaa 0x26c17887b88247 0x35f47148ec91bfa 0x1e9c56e819918ce) (w 0x206c40c87a915ee 0x333c5558ab100ca 0x48c2cb8a691a92 0x24cc2ef837b03c6)) (q (w 0x36f434c80df14fa 0x2a8c1ce89a50646 0x2b3c4f18bc7105a 0x3d5455b882f1532) (w 0x3862091cb2b0822 0xbb440d80510fba 0x336c702887d1ba2 0x295453e89330456))) (q (q (w 0x2ac217ac0df1656 0x2aac5bf8a7f199e 0x14f41ff86f9143a 0x2cac4d28f55156e) (w 0x3b24558437b8dbe 0x2b746a48ccf1556 0x21f45b0881914d2 0x1dac1bd89c50456)) (q (w 0xe744d281230ede 0x278c5e3882d1546 0x2adc4178a99159e 0x1e3c2088b2b1eaa) (w 0x78c06c81928247 0x20be19b8c7086f7 0x177c4f18a1d01be 0x1db43b584070802)))) (q (q (q (w 0x148c7aa8b2b156e 0x404a567c1230b0a 0x44c1638423055e 0x317c2a081470032) (w 0x21946aa843f087a 0x20643ee8af7101e 0x10546a883371036 0x10042048a1d138a)) (q (w 0x1d406f8a0d1ef2 0x29f44998de113c6 0x148c7aa8ab714aa 0x2b3c36f81230b0a) (w 0x2802163cb2b1302 0x108e50e84130732 0x2cac7aa8ab707f6 0x8ac4d2443f905a))) (q (q (w 0x21f479a89c5073a 0x21ec19b8b13143a 0x3d9477d8c711402 0x1dac2ef843f13c6) (w 0x3d545958ab70eda 0x20b409185850a46 0x10fe16380d903c6 0x57450081190fd1)) (q (w 0x2adc2088eb10732 0x48c2c28f551656 0x2cac21182c7105a 0x1f8421147e9905a) (w 0x2cac55b87e91546 0xdea211c82d1eaa 0xcdc3f68a1d1fda 0x3bec638887b0666))))) (q (q (q (q (w 0x2adc208876f0bbe 0x48c2c285231eaa 0x108c4f182c701b2 0x25140b6437b9656) (w 0x381417a82ed0bca 0x2cac52a8a7d1266 0x48c0f18f650b0a 0x5b41ce89a482db)) (q (w 0x28741ff89c5087a 0x1b7c4168f55156e 0x161403a8a0d087e 0x3d9450080d90a46) (w 0xb1c0f1842313c6 0x5b61bd8b2b0246 0xe744d28d4f1ec5 0x2aac7f581130892))) (q (q (w 0x2bdc56e85e50be2 0x150462f86f90fba 0x102c40d881918e2 0xecc20a8d51066e) (w 0x2834500837b02da 0x108c4f180751eca 0x29f4499843f0dbe 0x148c7aa8b2b156e)) (q (w 0x60441681230b0a 0x10ec16380d903c6 0x48e3c5891680eb 0x23a0b6c5351d6d) (w 0x10ac3ba80470d16 0x1de46de8e49085a 0x35244c4848c811f 0x2ffc6ec8cf6858f)))) (q (q (q (w 0x4e4283886e85db 0x1d2c243856b0956 0x197a09cc1d90a46 0x87c6fc42f59156) (w 0x33406e83750622 0x2aa422c8dbb018e 0x15c35e8aaf1312 0x1d429e8a671dba)) (q (w 0xc8c5288a79125e 0x4642c285231346 0x3d3c762431193fe 0x36ac468837b82e6) (w 0x2abc6e589c300c2 0x382c6a486c71552 0x23c54b8cc50622 0x268c09b834507f2))) (q (q (w 0x2aba1fcc9ff0746 0xb1c55482ed1d72 0x4dc6de8e49090a 0xbb64d189ff0a7a) (w 0x35ec0a4826b12e1 0x1d402b86bd1c7e 0x5046d644238646 0x1a6455785df1146)) (q (w 0x382c2e18c35097a 0x1e9c3ee842314ce 0x2084411882515a2 0x4645758c1103b2) (w 0xbb454b8cc50b0a 0xc8c1fc8a1b067a 0x24bc03a83a31346 0x37a44ff8a5114f2)))))) (q (q (q (q (q (w 0x10ee3c2812312fe 0x14ea21ec8350881 0xe6421d443f8dd6 0x134768443b8246) (w 0x204c62f8ae900a6 0x3cb44fd44bd866a 0x3cb44fe453b93ba 0x3f8c4fe454193be)) (q (w 0x36c44eb47e193be 0x98c7f189cf13ba 0x1fa641b8ac1106a 0x71e0e388950a3d) (w 0x170c3ad86d30751 0x21be72b83a8905b 0x22562d790110751 0x1f3a4b8c1fb1921))) (q (q (w 0x36f42748a0d8b5e 0x192c79d44e98b5e 0x3e5c5a14a1b8d82 0xa7a567c6c10c96) (w 0x27fc7968a9710de 0x27844988075026e 0xc14086888c978f 0x1ffc6a881490532)) (q (w 0x20dc41c8ac10fb2 0x10a475d488d81be 0x3544716830505c6 0x216c57b813885c7) (w 0xb8c409881b04c6 0x24bc55784e9152e 0x8c41118a5114f2 0x7a40ef81d916c2)))) (q (q (q (w 0x1af402b888d0882 0x2acc1ce89a30646 0x311c56780750f16 0x2acc1ce89a30a7a) (w 0x15a43e441398f16 0x31140ef813d0e56 0x1104134826d0e2e 0xa54633865b1a8a)) (q (w 0x1e9c56e88391aca 0x98c45687dd15ee 0x2064563845f08c2 0x8cc32b88131036) (w 0x3c3c557864100ca 0x299c6a48f591552 0x29e449780750272 0x268c191802314a2))) (q (q (w 0x37c3c58ab3073a 0x7645aa80648273 0x1b1c36684e91552 0x16143ad8a67152e) (w 0xc8c09c857d0b2e 0x1e2c559839d1346 0x278406f8075178e 0x4e621d87851bd2)) (q (w 0x116477a8b850a99 0x3924806413d8d66 0x3524163898912da 0x3f52163c95d026e) (w 0x25ea171cd591a72 0x10fc6e5896d1eb2 0xe8c4ae82c712f2 0x2e9c171853d12c6))))) (q (q (q (q (w 0x1e2c4be8399058f 0x3f0221dc139174e 0x1cae69c84e98f1e 0x4e45d28603080e) (w 0x2b3e0e78432911b 0x34525e3c74f1c85 0x294e3588f6114a6 0x10ec7c7843b1119)) (q (w 0x223627585008877 0x1de4622c639159a 0x20b44eb8aeb03b2 0x271c482813710de) (w 0x1e2c4ef49c99392 0x378c18f89c91947 0x3efc307876b1752 0x272621d813912c2))) (q (q (w 0x10bc3828abf0b55 0x407430787790eea 0x20ec458839d130a 0x183c3b586df120a) (w 0x16ae5d48de3063e 0x1c4c360864b1a05 0x261421f89db0eea 0x21cc4e78491073a)) (q (w 0x338c3bc842f1922 0x1d42d5844103b2 0x378c18f860f120a 0x4e44e48ca31752) (w 0xea221fc43b12c2 0x10fc79145aba05a 0x35bc622443b8876 0x150454a443f8ef2)))) (q (q (q (w 0xcd419b89e48a83 0x2416183843290e7 0x10fc0e789c98eea 0x2f744be443f8ef2) (w 0x2afe11c8c2093cb 0x2f764dc8a5d1522 0x3cb45ad82d513f1 0x18e216ac0df17ba)) (q (w 0xc1c2808433039e 0x3e1c3bc8775159a 0x1e2c2a0882d05aa 0x206c40c8af715ba) (w 0x21cc36f843f19a6 0x183c7df84090ed6 0xd5c03a81371752 0xb563c58ec6839f))) (q (q (w 0x26ec52f8abf1535 0x1de40b8890497bb 0x3f043ba85350bba 0xd5c2d58bdd0dee) (w 0x1b7c3b78409175a 0x3cb454741718ed6 0x1e3c4fb8171120b 0x21cc669881915ba)) (q (w 0xb5403a8137175a 0x73c2744171839e 0x5c60b886030c2e 0x25dc43780471c91) (w 0x279479689750f1e 0x1d409b817112c6 0x5c621d83570272 0xc0068e851225))))))) (q (q (q (q (q (q (w 0x1d8439841cf8016 0x174c3cd47318ebe 0x1eb41db83b90db6 0x11c4b846db8e62) (w 0x183c506877919c6 0x1b6e68786da8f37 0x295c3988b2502d9 0x18dc31c857d0a2e)) (q (w 0x189c3b187791922 0x293453a892d0c1e 0xaac2e98d8a82db 0x1cc41db83b90562) (w 0x148c2c28dad1aaa 0x77c0f4816d152a 0x293418f844103b2 0x1d8c03a89c114ea))) (q (q (w 0x17dc638416d8c4e 0x1f143f2888f02d6 0x1cc41db83b90556 0x3dd414d416b866e) (w 0xe7434c8d491332 0x165c0a1875b14ba 0x77c0f4816b0afa 0x29044dc8eaf0882)) (q (w 0x1d8c03a891f14de 0x20a431380df0272 0x1e9c40d8af71026 0x354456388391032) (w 0x111c36d45d38876 0x148c2c28dad1aaa 0x1e2c0b6879b0ba6 0x98c3ee8af71072)))) (q (q (q (w 0x204c40d8ac71052 0x10243fa8d51066e 0x14f409b8ba91f7e 0x8c09c876300ea) (w 0x189c0b8843b01be 0x3244058863282db 0x16bc6718047088f 0x1c4a2e9ca0d0ef2)) (q (w 0x25b43ba842f1eb2 0x25e457b8fe10ef2 0x102c6a886f91036 0x174c4ba8c8912ca) (w 0x37c1ab876f0ed6 0x10bc3058f7e885f 0x4e40b6878b12fa 0x266a0b6c1710876))) (q (q (w 0x1d6c1ce86990536 0x7a40b5857d0286 0x40dc18f844103be 0x2bdc409882901be) (w 0x291440c87a71036 0x20e43c7892314e2 0x50e03a8d51158e 0x10247678b9d0edd)) (q (w 0x1e3c0a1816b9376 0x1d8c64482d5060a 0x5b40b8843b0272 0x36da09cc16d1f1e) (w 0x1dba0a1c441102e 0x17ec29a85dd0786 0x5c621f876a82db 0x27043f0831f16a9))))) (q (q (q (q (w 0x5b480f83ff07f6 0x3d6c0b8416d80ea 0x48c3bc81e302da 0x32c20b6c78b0272) (w 0x286416acad107f6 0x207c7f5833d0fae 0x2a542c281190e9e 0x36403a89fd0a82)) (q (w 0x4e4091816d0f16 0x4ac3468d8882db 0x14d42ee817b069e 0x3f3c1a1840a8257) (w 0x2b4a1a7c27f0726 0x5b21a7c34f072a 0x116440a43939a5e 0x110453288370d5e))) (q (q (w 0x2704319831f0b5a 0x3e1c81d8517154e 0x295a217c76b0dbe 0x10a4218842f0256) (w 0x1dd449687791922 0x3d7c4d0412b9eb6 0x4340898449069e 0x2d6c7f585e508c2)) (q (w 0x2b445af87d91b5a 0xc7c22088371072 0x24ac26e903b1382 0xe4c0958a9514ea) (w 0x1d40c081e301b2 0x48c3b586df0ede 0x3e1c553813902da 0x1b2c532442f8246)))) (q (q (q (w 0x12455382a715b6 0x317c16c815304fe 0x277c20589a1066e 0x60418590190646) (w 0xa9e50c80d903c6 0x18cc23984b105ad 0x1b0c28c8db30ce2 0x36dc3a18a650a72)) (q (w 0xd3c38089a10c96 0x277c0868343080a 0x2b043ec8d511fd6 0xa9c22088371072) (w 0x324450c842f14ae 0x1dbc3b587790852 0xe4c0958a95125a 0x78c06c816d0246))) (q (q (w 0x3d6c03a81390302 0x182c52b412b8246 0x123c28c8be50c66 0x1de45328a951922) (w 0x4ac2be85970b0a 0x5b4091892d0726 0x1ce4686412b8f16 0x1e2c0958ec682db)) (q (w 0xa9e3c2813e8257 0x382c191814314cd 0xe8c5d58785027e 0x4ac09c81e300ea) (w 0x36f47968a9685af 0x1e1409f89ff13c2 0x4ac09c807505ae 0xcf408c881e85af)))))) (q (q (q (q (q (w 0x12f467d430b80ea 0x29044eb8a5d1526 0x3ee406c89f514de 0x273c70489da869f) (w 0xe4e03a81191e5a 0x36f20a1c3230285 0x2a42217ce491d72 0x290452e8999044a)) (q (w 0xc1221dc91f14de 0x3fac18587d705aa 0xb5606c81190e9e 0x27b44c3822513f1) (w 0x8964f4890713de 0x2624217843b05aa 0x4dc5d183a31eb2 0xb5c09581390a7a))) (q (q (w 0x2aec18f89a68617 0x3cb41c984410d9e 0x12f60f180750fd2 0x26fc76a85d1038d) (w 0x98c5608ad10fb2 0x110441a88371072 0x1b3c55d89a9063e 0x271c4f6871913f2)) (q (w 0x14ec31384bd13d2 0x1d40f1834f12aa 0x39241d48fb901b2 0x20b416b8139091a) (w 0x71e09b812b0616 0x290c25184591521 0xb9439187211be6 0x2d9c220899904ca)))) (q (q (q (w 0x216c41c805300ae 0x2b1c62f811515d2 0xcd459788131036 0x27d44eb8a5d19f6) (w 0x19dc06c81e300ea 0x9941c2434f8922 0xe4c7f58df30faa 0x116a1c2c0750232)) (q (w 0xc7c703844108a6 0x38546f989a9053a 0xc54070445b80ea 0x21ec41f8b130882) (w 0x27e47048fe1022e 0x27bc4e389ed08b6 0x1d41c289e9120e 0x892070c0d903c6))) (q (q (w 0xd3c07089890726 0x20b40e388950922 0x14f409b82d70616 0x50a070c12b0272) (w 0x32d20a1c1e300ea 0x4aa0e3c9b10dfa 0xb5e07082258732 0xc2e070839d0255)) (q (w 0x283452e81431331 0xd3e0958139091a 0x20bc43d8f2b15ad 0x286463985210a8e) (w 0x177c3bc8429071e 0x1d450684b50c66 0x1d4c09c80d903c6 0xc2c1a785c30eb6))))) (q (q (q (q (w 0xe1616b812b01c2 0x2a44032832316a9 0x35241c289d71332 0x78c03a830b069e) (w 0x384095813901b2 0x36474c434f85ae 0x261456d899c870b 0x35447f089da8727)) (q (w 0x36dc3eb8ac115a2 0x1f021c9c0d90726 0x218408b8327062a 0x20e43af8feb0882) (w 0x206c56387ad0fba 0xc562f285f11026 0x116e5d5814314c5 0x261441785df1e05))) (q (q (w 0x145e5aa8d50897b 0x12f40a189cf0646 0x352422d8c891432 0x3640f1818100ea) (w 0x38409587530272 0xc2c1a7852305ae 0x116c09f8e0a897b 0x1e14185812b0272)) (q (w 0xcdc320831488b7 0x3ed44cf8fdf105e 0x264c4c68985133a 0x3640f1807511fa) (w 0x1c9218ac5230aca 0x1b7c2838d670e12 0x1242e1876b167a 0x177c22981170226)))) (q (q (q (w 0x359402589cf13b6 0x17546968feb029a 0x354c6d68b5b1aaa 0x2d7c3ec88b11aa2) (w 0x20e441d8ac115a2 0xc8c2208835106e 0x322450c8393062a 0xc2c25e8f0f08b6)) (q (w 0x1d41a785650a46 0x1d4c09c80d903c6 0x12e16b80e10256 0x189c3a987851ea1) (w 0x534153875a829b 0x3d220a6c12b0272 0x19f44eb8999170e 0x2d0c3608f870b5e))) (q (q (w 0x1d429e86530c96 0x39c47ab42a79eb2 0x78c29e814d054e 0xe7416b813901b2) (w 0x4ac0258f5901c2 0x8cc19b8358829b 0x264453089cf0646 0x322450c8a1b0726)) (q (w 0x3d640a685650922 0x38416b804b073a 0x4e406c81e300ea 0x3922025c12b0ea6) (w 0x1944e783991d72 0xc8c22088371582 0x2d0c7b68a5d14c2 0x16143ad8ba31eb2)))))))) (q (q (q (q (q (q (w 0x4dc025857d0b2e 0x4e406c81e300ea 0x3866f4804b8256 0x37fa0a6c90513b1) (w 0x50c4cd42a7961a 0xb5455042d794be 0xc2e74f89f7151e 0xb5a0a6c14d13ed)) (q (w 0x4ac09c8ccf0746 0xc563c78ba30096 0x26ec2518e151ded 0x1c8418f87231486) (w 0x14c5b3844105ca 0x454574885b1072 0x204c40d8ac718be 0x297c7f18335165e))) (q (q (w 0x1d44ec89f705ae 0x1e3c33b80d903c6 0x1e1407090330b56 0x4e409b8565062a) (w 0x3865d1804b0256 0x4e43c2878f0615 0xb5e02580e10256 0x38416b878f0299)) (q (w 0x894070c04b00ea 0x27647938516829b 0x322450c878f00ea 0x12c070814d073a) (w 0x4ac3a9813903c6 0x38633b87128097 0x50c4c08ba71f39 0x3f447cc412b8096)))) (q (q (q (w 0x2adc20281398ede 0x2ac46e589c50f0a 0x29a46a48f591556 0x12c5008ab50256) (w 0x12c55a83a3134a 0x4ae0258ab50732 0x322c60f8fe71555 0x36f41d4828b0d9e)) (q (w 0x2cbc40d810d15ee 0x1d409b8a011fc6 0x12c4f18ab50b5e 0x5340258c94829b) (w 0x8ac377414d8256 0x29a45bf8b610286 0x50e02589a50a7a 0x14438b81df0f91))) (q (q (w 0x20e463385e90882 0x2b1c45687a715ba 0x19432088131032 0x35247ac8aab1562) (w 0x36f434c8143092e 0x26941918785156e 0x278c01180df029a 0x24cc03a85650256)) (q (w 0x5360258ab514fa 0x278c7968c951401 0x1d40a68a990256 0x2e142f442258096) (w 0x206457b8add1df6 0x2aac55880651036 0x50c2e18c151eb2 0x8944d28785156e))))) (q (q (q (q (w 0x161409589e301be 0x2ad40a68a990a46 0x12e0258d3f0096 0x235c5688b5f0279) (w 0x12a032c6b30eae 0x92401b404b8f16 0x382c188405d80ba 0x2a5c662813f0746)) (q (w 0x4dc1fc808f12fe 0x37a41a2804b07a2 0x1d41768de88257 0x15c211814a827b) (w 0x50e6898b6a827f 0x35247ac8aa9155e 0x1f7409f8a671bd2 0x208c41287a71116))) (q (q (w 0x33142c281191822 0xe8c4d1813d152e 0x27fc0958a19067a 0x24bc5288a7900ea) (w 0x2acc1cc87851566 0x1264647412b8f0a 0x220c4328149027f 0x20844128ad10fba)) (q (w 0x161408c8a6711e6 0x2a5c4ff882d0a46 0x24c409b8e57073a 0x37a44f080df0046) (w 0x3224047414d80ea 0x27fc003833e811f 0x10a453d422594ce 0x23c54b8491044a)))) (q (q (q (w 0x299c623878f1542 0x23e025853d026e 0x4f64ff83350279 0x17c28a846d1895) (w 0x109c3e98d3114da 0x4f41a58429084a 0x4f6498804b07a2 0x46455081ed1675)) (q (w 0x278409b89ff105a 0x1a2434784c2844b 0x1147d2851508da 0x314536805f1f9e) (w 0x1f4c1e58d310182 0x8941a58429084e 0x23c09e8a970b0a 0x25fc06f814d1112))) (q (q (w 0x1e14559893113c2 0x4ac44388991826 0xf4403a853d026e 0x1e3c81440458096) (w 0x2cea02fc0450096 0xe8c7e240758232 0x11402583d100be 0x3067e68f22811f)) (q (w 0x4ae50c83a3176d 0x3c8a09ec3a3172d 0x4f416183a311ea 0x12c047812b0096) (w 0x13a2047c04500be 0xf443b78d390c06 0x3e047c7804b1f02 0x114025808f07ca)))))) (q (q (q (q (w 0x180c5d4872a811f 0x11402583d10ede 0x4f62178ba28257 0xa2463480670169) (w 0xafc16982d10596 0xf340e7821b1782 0x80430d85d91b12 0x1dbc69c8565027a)) (q (w 0x10a421583450eda 0x165c16a843a80cf 0x25a478a82c70e5a 0x4ac3bc80670852) (w 0xf44022808f00be 0x2d609b853d0096 0x33cc33086850dad 0x172c2eb875b0eea))) (q (q (w 0x4dc03380b50c36 0x1dbc69c808f0a7a 0x17c3bc812b0eda 0x19e02583d1008a) (w 0x4092047cccf1745 0xd143b78d390bf6 0x1e3c1858976816b 0x10a4033808f016a)) (q (w 0xf4402f87630ef2 0x30409580450096 0x3e3a02fc0450096 0x2edc1ea83d705c6) (w 0x4ac022804b1432 0xf947c08f8e80cf 0x114095806700be 0x29c0d840458096)))) (q (q (w 0x2bc4608405f836a 0x1e2c02240678eae 0x23e3018ba4808b 0x29e1f483e312c1) (w 0x29e05382fd134d 0x5cc3f184350799 0x5cc1bd839902f2 0x36ac44880ed14ee)) (q (w 0x2adc1f589c500c2 0x24d402583d10a7a 0x2d60228ab5068a 0x11405a8ba71a7d) (w 0x2ada060c781016b 0x39a402280c1174e 0x5ac045016a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(3,616563963479765780579032154280),(4,14631403653),(8,14631403667),(9,14631403683),(10,1008895386771816544),(12,23576857594766550171230217),(17,974901),(21,75264081839173659937538200),(22,9298118395879593377916),(23,116561655931021),(26,887299847174111366),(31,3763460089245669244944),(34,140193437327385),(37,46733606748185),(44,9740205143287027277828),(45,193140408490553001469529890820),(46,59243748495756043683463301),(47,8117414155484147122321),(48,102815948365981),(49,16913465464),(50,626434234238332274973526794260),(51,2454463747326441799827081155461145),(56,90672277539926908315402269),(58,217903743338447538825491324948),(59,56825417187140972093513861),(68,14942214005766452543494),(70,11879645343),(71,139102919237789),(74,1062976521022054601),(75,95668115996806),(83,810742501396193341),(84,92369782481033),(85,138548666441752),(89,1139528917520195737),(90,6899897521417293930521),(91,124824616366432827151122451),(97,990912328639078547),(98,117661972979867),(112,16040444007),(116,9297888682611179692156),(132,1387141674270367780),(133,35893456202735479654127435789053788292),(144,10256772556582583205911),(145,16913465409),(146,9150652539580336504876),(150,7933050311282644942999),(151,963857191877664914),(152,963870386017198226),(153,963870386419859607),(154,12214804534),(156,1144053408674054317),(158,9408960997608574599320),(159,6936876264897720782571608570249225),(161,13209017231312645709865),(162,148568824826174063128862687240),(169,1139537714687090857),(170,160630559199384287956843076351652633583686),(173,2080893),(175,125358956970084),(181,1139533861563924524),(182,12544222866019017007129),(184,77078356066364783787983030),(190,65893393987040003075834002),(198,626472621728840738894400127096),(199,841825826218405933858657837069),(200,10883930309550351187974),(205,12080619572),(207,99139628415845147576139784),(208,584364524439560528934246506645),(210,11400484171913575448596),(215,11363487112521276825641),(222,10330573032681254363156),(227,9335119974268909715500),(232,77076917049169904617586839),(245,84628386437713650757320721),(248,1947304459941199242945950717706246),(250,1013405584475758726),(259,7859128224800230776966),(261,10847144907794660253733),(267,126033911292098154500366356),(272,89464347821974261319671843),(278,89464347790447414392070149),(301,1026919682631073957),(302,1026915284316102803),(305,3383639),(314,487333200953225686813293327080006934134818),(315,10847144907794660253730),(316,10847144912193109418018),(323,70126220951332925597876389),(329,1139527265568399444),(335,138555109113921),(339,240188176125331214833752940564),(345,100066833662005),(359,56826413392396192471875724),(366,120960775880829),(372,108203214755541699262816303),(377,10920972448372451778596),(378,15938473325626191806500),(379,37554504414688306223515642081594966156),(381,11275313192),(384,16040902827),(385,16913465468),(386,16711630906),(390,1139527264494059564),(396,89464347776934416151093256),(398,1139527259594784796),(404,1121523314097201315),(405,1134990673075150872),(406,11879678120),(407,6899879515820649676944),(408,9335065929424987127960),(412,1139532216055283766),(416,11437512780695071825939),(446,1396149973036613654),(450,12544348967910376710169),(451,2048704128861886609078791503609881),(453,9335047913369357680668),(487,1148520721598988442),(504,138550008324149),(528,23576378033474275484352518),(531,6899906537417474179206),(542,15200409884801336999968),(543,77077765770554425082331318),(546,179227241136199),(547,631417430230437538056988008582),(548,250093812170447533423001124868),(549,887298196832829572),(550,109412279795844),(551,950348591616016516),(552,1022406185653944452),(554,1008906380075917408),(561,11953868503918762827780),(562,11953940561512800755716),(563,11953940565911115702276),(574,954875284611965060),(575,1026932878649892996),(576,846786653429897556466059370521),(577,3800484175735438065709),(580,179226167279687),(581,179227241021511),(582,15436677319),(584,14362935495),(585,15436792007),(586,89070240825423),(591,102762089251004095609864201),(603,1049456924771819670),(605,1135043460841013357),(607,8117549295912521187529),(608,9335025395927688126617),(611,574473094970082794893887996036),(617,15053020595190753755202),(618,923326993851793540),(620,986377388634980484),(621,900808995714924616),(625,269896318663066720822047588356),(632,84630747607461879957626900),(634,15975348768584749072392),(635,3800484178484351377453),(640,114912656949392),(641,774708206148550700),(642,139103053308061),(646,31435650307131915578294289),(648,12396644407632368042000),(653,71334482607099957166186636),(654,1076457628526428294),(655,1576312652513886238),(658,12544200351321898524692),(671,69288058043844768866875220448814374918),(676,68310876637341842658328739),(681,8707894648615906992292),(683,16912449657),(703,12544222867120810532893),(720,8707894651363544899717),(721,119860458881048),(723,968391031967523014),(744,12544213862120780636180),(746,1022641234502095135462077472788),(752,837768498280669245),(756,13134568225872584024105),(757,64986810298292073116410007),(780,3247009800328629886995),(782,2150175607069896720337866078683142),(784,8032096675049588280127517135863814),(785,1576312102422495262),(786,1648378493627318318),(789,93393098625440303915671572),(794,1031445275377049801),(803,108203214782565496453390406),(804,108203214755541697383677987),(808,126459139874978),(811,257522056795314166893839196185),(828,123156577132584),(830,71335183677961896250147016),(831,1035944474742546516),(832,562182363670514569638821320455558934183974),(846,13134626775416653520932),(876,812119194395164532798566768648),(878,126941712560545388294848554),(880,11807064660817247338528),(881,2182528079817193615768989173198098383392700791180299911172),(888,107599010100150317097787460),(903,139102919499930),(905,16040902830),(906,16644022336),(915,8449581680390569140357),(916,2080889),(925,2474746155116704740840080767598614),(930,36573991003988746660323369),(936,138553766740033),(938,1139547059462307960),(957,15973466176),(958,139103053258816),(963,1135030263614021686),(968,14351864145614343290884),(969,224496517633718386492145986908729745885438107503951876),(970,14499438098204019703812),(971,1825580282690812405835944039596036),(972,14647012050793696116740),(974,14610172612439680614406),(975,15089733908562725355524),(976,15089787958356128956422),(977,299612925305010673274476331028),(978,765084727195193116863389728804),(979,3481897),(980,3514653),(981,3547417),(982,15237560108916392214578),(984,982954919705807997295122317321),(985,3318025),(986,139103052496924),(987,1582216129874555527191914881269764),(988,212522434585259103273066868442397856799337966311882756),(990,3350797),(991,14351918195407746891782),(992,14462598659850004201478),(993,126033542186047456325828627),(994,14794640053176776130566),(995,129660319644891343849947155),(997,15385134061506068627506),(998,15938536383717355175986),(999,1148536666665304247),(1000,3252503),(1006,3514649),(1007,84628386370159656615223316),(1013,94905178138069340432818202),(1014,3547421),(1015,51675685662887813990250139063127580692),(1020,3006759),(1023,3449129),(1024,2531625),(1026,3547433),(1027,3219755),(1028,11363577191111095255069),(1029,3416365),(1031,3481901),(1032,3547437),(1038,2454463747326589378295915178532884),(1043,3547447),(1044,3383611),(1045,3416379),(1046,9187491969136648945816),(1047,227807566732857313112659238932),(1048,1144051210053787846),(1049,119860459012136),(1054,860287594587676818),(1056,408364763334237644928849831261654726410261),(1058,2048741273108432201381774658707476),(1059,3252549),(1060,3318085),(1063,3252551),(1064,252561531298705554139634515972),(1067,3449161),(1068,3481929),(1069,3514697),(1071,13208337187768711438383),(1072,14499618272979467206722),(1073,14610298737421724516418),(1074,102761941677051505598177305),(1075,14228070484),(1077,14462679743887837822992),(1081,102266795630643),(1082,20771662155537440301522509057554415676),(1084,1535760461839237140),(1086,11363577188362316185625),(1088,252563344060155608334577418256),(1089,3514711),(1093,3481959),(1094,130306155282576),(1096,139648849559684),(1097,1765463836863447070),(1102,3514721),(1103,119860458913820),(1105,257522660409556646080314417160),(1106,3449189),(1107,309517654655852345188011106340),(1110,3383655),(1112,3481969),(1114,963859390498111574),(1116,1040450275608436886),(1120,954852191243370580),(1121,810737003167514676),(1123,1387141124380270633),(1124,89070240825408),(1125,819744202422255670),(1126,1116981777828708472),(1127,729666712316706840),(1128,1134996176338190460),(1129,12617996332616766644249),(1132,3449209),(1133,31132238197548901095252000),(1137,3445605345626867778244032418296304624535224326),(1138,66498779121444518171295876),(1140,3416445),(1141,119860996178004),(1142,140204444147770),(1143,13134644787616005505092),(1145,1396149973036736534),(1148,386269332112014665571836854288),(1149,119861130395734),(1153,990909029164671124),(1156,124826092412248034099478578),(1157,11400416626716331769881),(1158,136904768757973),(1161,14631403655),(1162,837755296960454709),(1163,138555109081153),(1164,972895730300870809),(1166,986391134744920196),(1168,2548021),(1172,2287666511357753344020),(1186,3394597273063037247507),(1187,123709756711066),(1205,102265050865717),(1207,262469585527588075253608267780),(1223,554626153516774707917492453380),(1226,7971868418978875625020946746196004),(1239,777520038636113977860575043625),(1242,119860459044908),(1247,12618036868861838139465),(1252,1148522920823668894),(1254,89464237222574612355031048),(1257,119860459110452),(1266,16644276252),(1269,837764099160416317),(1272,119860459126838),(1282,42040648717225507789936774956034990121),(1283,32644797613773472068378665),(1284,2810165),(1288,32644797613770723155132457),(1289,8264979114614571147327),(1291,729669461565677632),(1292,12483231802),(1296,2393542227302386202213211216969736),(1299,14631403584),(1308,70126147164364328548991108),(1309,75264155698213596261810308),(1311,8486466154184659640345),(1315,93998336303003415255498774),(1316,564532698138107373520033136656),(1317,32644797613767974040477737),(1319,1049464070926041191),(1321,32521868193137127772102502253738310481595273969668),(1323,136354073247864),(1334,138553096503420),(1343,32644797613773472336879657),(1358,569520125813280629222543794201),(1366,1139536614571597997),(1372,8449599696438547857609),(1374,103366736637259346346434585),(1375,107598382897332214319980589),(1376,3416373),(1377,3088693),(1378,6896318882398371636432019523182612),(1379,3449141),(1380,139104060448981),(1381,2150158270771006118228631549427716),(1382,105015844192401),(1383,860289795624386721),(1384,3416405),(1385,77076068507949713904205980),(1386,11437661434119002185778),(1388,1387141674270367764),(1390,3481957),(1391,2924853),(1392,37178453918299658996064292),(1393,212522434562944746281378621978594027842483066687766532),(1394,1582191373794258791636246970105860),(1395,8560320698774203957381),(1396,3383607),(1397,215421214094099937019488895001),(1398,240186664156287369514148298777),(1399,124259512311955),(1401,11364032104701977075732),(1402,90673421260580225223573545),(1403,3514709),(1404,11363649245956488470569),(1405,841869352860943665953132683284),(1406,1391678813230661720),(1407,11363649245956354228269),(1408,11363757354887399489581),(1409,11363464594523139973161),(1410,11438129791437348683801),(1411,959369537115160733),(1412,990910679572750483),(1413,2793781),(1415,26297272793356932942602248),(1416,118761685950662),(1417,3547445),(1418,886400735498763035597200613417),(1419,16980082797),(1420,16979435581),(1421,13577744951052738560048),(1422,990912328639176863),(1423,124259512524978),(1424,100065961246871),(1425,1071983720276500646),(1427,972895731307823254),(1428,983017480915942727563469889542),(1429,2089023),(1430,139102516641949),(1432,9150544416351546679416),(1433,125908175700131),(1434,8560320693827207323812),(1435,138554371711148),(1436,2150158270771006118235229424582662),(1438,75263602228335191608819848),(1439,1044961020786016419),(1440,2548009),(1441,136904701681880),(1442,119686534126683053747314694),(1443,954858789118541908),(1444,92919001186368),(1445,92919001186356),(1446,1139536614571606189),(1447,4464580490782332067860),(1448,13909241395078958186516),(1449,139103590383789),(1451,2531629),(1452,8560329705974398525606),(1453,12544177830023884120084),(1454,990912329042010260),(1455,3416421),(1457,105015240040582),(1458,2924885),(1459,1396149973036736550),(1460,11400556267445663858724),(1461,13208364209366676987945),(1462,84628386424220445135052825),(1463,107602884474863143000473636),(1464,1387138925356941332),(1465,1697886199932551188),(1466,8560320698775009566884),(1467,8523368657784919367830),(1468,96716463916148333144834080),(1469,3088681),(1470,88521357598816),(1472,16980222149),(1473,8449563617055335612444),(1474,16979435613),(1476,69217939963958634065576000),(1477,6936791021115491508372),(1478,1062977070912282820),(1479,1607818055877165076),(1480,36558151411985504444145716676734132260),(1481,56826413405900393277423750),(1482,846779546229489727),(1484,12618104422856315822087),(1485,136904768659657),(1487,36875853429415544432795684),(1488,1013427027905683616),(1489,2089190),(1490,139102986346653),(1492,139103321948317),(1493,138549739921448),(1494,139102986395805),(1495,139102516633757),(1496,16980082781),(1497,138550947848245),(1498,9335025397028340605076),(1500,26296534919090384597655577),(1501,89464348029142592689324040),(1502,1556544),(1503,524351),(1504,1148522920890466438),(1505,96716463911642534359990304),(1506,8707908163813708046537),(1507,124824837894019089818902553),(1508,2535603290470288584192343247396889),(1509,13135225789351465885749),(1510,11363649248705535975465),(1511,1607818055877279780),(1512,11363487112520941248532),(1513,37178306330818128495681572),(1514,77078208492409444191510680),(1515,860289793879400594),(1516,13134644787066249322537),(1517,1387144423317872676),(1519,8338730053320861573163),(1520,139103053717568),(1521,990912329042010308),(1522,120411020517574),(1523,8560320698775009304709),(1524,124259244089522),(1525,1040457422299799716),(1526,1139531116543770772),(1527,1144053397935595579),(1528,17114259615),(1529,9335174021313602289812),(1530,36573843362459620236214308),(1531,31133566426172603503026198),(1532,4584351990312889403521841618935954),(1533,89464311135655545251635236),(1534,881488572200419183259267137589),(1535,11437445230550093021225),(1536,1040457422434017446),(1537,12101501001654193168409),(1538,1121523316177952921),(1539,7708197100478522779962659396091940),(1540,12752158772),(1541,11437512782895236112425),(1542,71334187369106840803901597),(1543,1139514622123343916),(1544,11437373172956055093273),(1546,136904567357641),(1547,102762421346446116274118676),(1548,250090185208498722006635028500),(1549,7221379649562506678158901750562836),(1550,102762421346442267177951261),(1552,13134568224771998818340),(1553,13134568225872584286281),(1554,12544781313474604245012),(1555,31132238202052501259493412),(1556,2109588490735310581555671108599816),(1557,217899512208696292325005139988),(1558,240186966682912686452051746836),(1559,255045572327589054522597621764),(1560,8449455562006669402260),(1561,71334187369105191335133341),(1562,136904701575369),(1563,299617156656059775173943246868),(1564,217895582757038166813528195080),(1565,16912228416),(1566,9150544416351278243960),(1567,841892317396766186440424194068),(1568,11363649243207575085076),(1569,1582191373794443236556237485244420),(1572,9298280537558256238664),(1574,959355791340642368),(1575,136903627808966),(1576,126459139874987),(1577,65289853454974268908798100),(1578,812120101421584147896101642248),(1579,11363649245956354187284),(1580,1387141124380139545),(1581,11437512780696078565398),(1582,1387144423317872660),(1583,217895582757101217208311382024),(1584,93699720981956379263033382),(1585,824256598410518567),(1586,1144051209046925412),(1588,842272647731773588),(1589,240186059508878591315727818760),(1590,972895731307806868),(1591,139646365835317),(1592,227807566732857313112256561172),(1594,68916741670855888258506900),(1595,138550679445558),(1596,8412616112100734443564),(1597,127007687327907),(1598,84628054391824420939399176),(1599,107598235323386772274356229),(1600,66497856833785376866992273),(1601,68311208692245968312369315),(1602,36574359961388218787110948),(1603,36573843421020160629440532),(1604,17114292407),(1605,136904835653801),(1606,9408884439714182324393),(1607,103367511405016791560798230),(1608,1148522920622030982),(1609,5756068744873541566485),(1611,11363464595622852927529),(1612,1026913077574344741),(1613,995415928669397190),(1614,139103590375597),(1615,257507548283359593711190442004),(1616,11437661434118532382758),(1617,136351521972276),(1618,11437445230550093045801),(1619,1026915276597567525),(1620,1947304454500553425822304321011718),(1621,17113669695),(1622,13872496543862459400265),(1623,1117002666804584489),(1624,102768029566469341289062420),(1625,972895730301067417),(1627,13872496543861586862121),(1628,881506399244266231986502672420),(1629,8449410519962276364451),(1630,139104060350560),(1631,11400574283493642108964),(1632,93096623225728386392686612),(1633,123159530078273),(1635,69823915659915026832359586),(1636,7971828801270361396126752725704710),(1637,250091696476507760027194957894),(1638,136904768676041),(1639,136904701567177),(1640,13134536690777708666916),(1642,11363464594523139842073),(1643,118761685827607),(1644,2695465),(1646,9335119980317432512564),(1647,12544200349672429264915),(1648,16980344893),(1650,742796666782169733297973993489),(1651,89464347758918368374235141),(1652,11544125607),(1653,10920801280799883427865),(1654,84628386437713650757304337),(1655,9187550532427432140966),(1656,140203169145015),(1658,136904567349449),(1660,125357748953229),(1661,11363577188362450542621),(1662,2089135),(1663,123314344747336099095494722),(1664,107598235323386772274618404),(1666,1144041864204927174),(1667,59155351866307656331000883736912609316),(1668,1121526065091354788),(1669,900755112597856265),(1672,1008892082800304153),(1673,2089071),(1674,107598382910851810972770345),(1675,102762421292397422382063641),(1676,16980344941),(1677,30528955996465789566951449),(1678,2190757759251544668352068463411268),(1679,2109620692289638907222691686940680),(1680,1139531116745236628),(1681,2941237),(1682,36264736058833528279646934576625990238353223630852),(1683,89463204114834492072730649),(1684,56497625724535842859483891440925409293),(1685,250085953230197253612597747720),(1689,138553498271809),(1690,1121524413809606720),(1691,881488572200130949033750954020),(1692,16980222140),(1693,11363649259700249575429),(1694,1878033483763654697),(1695,17047486529),(1696,1139533865859850336),(1697,12544222869320035377172),(1698,1603340298196131876),(1699,140200014446650),(1701,2190750330402161762012256058769428),(1702,14610312254268725903426),(1706,12544182333624451440660),(1707,801729803912790148),(1708,1139514621720625180),(1709,74960337607122626161082516),(1710,1139514621720789020),(1711,2393542236975084175330592359088136),(1712,139104060399829),(1713,71334666952927559860641949),(1715,13134568226422339739683),(1716,11543126057),(1717,17114710079),(1718,819754096349077556),(1720,84628054184644544429195281),(1721,12396644407632099581968),(1722,7859128216003466666008),(1723,1765472083938951214),(1724,11437512782895235981337),(1725,10920940892388331905032),(1726,89464348029139843910148101),(1727,1062975419295498403),(1728,75264340165648283627307142),(1729,119686534126683053747281926),(1730,139103523274924),(1731,1139514622123278364),(1732,124259512541362),(1734,1062976521022021796),(1735,539798683541831706846969430162),(1736,12544348970109601751108),(1737,11437445230550361497641),(1738,138550746521653),(1739,1032473428561955796012945842181),(1740,11437445230550092947478),(1741,11031504262140027600902),(1742,94905178115550791936065567),(1743,13134568228071808999492),(1744,13134563722822712401961),(1745,126033911292098154030465044),(1746,124259512262803),(1747,119686534117683002794442758),(1748,102763306790157805840179220),(1749,6936791021115491459205),(1750,12544200349122673451028),(1751,2109598406346506581414622848909320),(1752,103366957998189880329822233),(1754,30528771542542449228791813),(1756,7221379650771543236788617971671108),(1757,217903139613466025860607934472),(1758,136904768757975),(1759,70126220951332925597876386),(1760,76473155304808919395377300),(1761,124830999246169991707115590),(1762,8523427179288354660498),(1763,7261870238004513334668136271986729),(1764,69219378954113222767190150),(1765,463926290647719977),(1766,1764762774112797123438590556241924),(1767,887309743919513732),(1769,1013430327178862752),(1770,76472970796833586428920008),(1771,564567156804174040833103331528),(1773,272378244514438206082985115689),(1774,819743653069250706),(1775,616563963479774794375490879656),(1778,1042421682784182024677563334681),(1779,257508152856949865468035104788),(1781,124258908332195),(1782,139103322153148),(1783,136904701550793),(1784,990910679572963476),(1785,1040457421292904614),(1786,136904567234713),(1787,10920801290145732263961),(1788,2048741269480400219812491260272662),(1790,881516070503235680685217390612),(1791,84628386433217747979804692),(1792,15167824019),(1793,84931392655893696445202454),(1795,1040457421158686884),(1798,29319661241962540315353113),(1799,4462595634781988683334969405374598),(1800,1022571721747150195846537592854),(1801,990910679707459780),(1803,13171304057792448725017),(1805,136904634474695),(1806,76473118411316372855619747),(1807,207996898847158477818741964804),(1808,13134969048988400787554),(1809,99135717634043377827258376),(1810,972894631594852445),(1811,7951551351285401217082552576704534),(1812,10920927384338698674214),(1813,3726625148993387438105),(1815,564555670680316744099453976617),(1816,138548666179608),(1817,846786653983304383377290371094),(1818,13134644787616005259300),(1819,1139531665762648237),(1820,32644797613767974376046633),(1821,1582208708279871308746537518120969),(1822,65304004585526153747135320181203599366),(1823,2393581843499448031193139580682248),(1824,119988322805682997972582406),(1826,762647535731209033245463379988),(1827,1148517970739388562),(1829,31435871731112846156939289),(1830,29319661241962540181110813),(1831,990910679573217349),(1832,421996660355358394052522362193109764456468),(1833,136903694819497),(1834,136904567357609),(1836,1121517267924459668),(1837,14020520860264573009980),(1838,10920936398135492943908),(1839,107598382910851808959569961),(1840,982954919004746136508650536964),(1841,881506399096678750456002289700),(1842,257522057164172482776452735012),(1843,139102516584605),(1845,17114259623),(1846,36573991008492346287743012),(1847,66499000599488434212601996),(1849,1523770),(1850,11363577191111229612061),(1851,7221379650771543236786418746949652),(1852,959366238043398301),(1853,36573843380488864300179485),(1854,981896881436541108),(1855,8043699249427864813717),(1856,120960977117331),(1857,571997517122971441599870042246),(1859,84628386370172851560062996),(1860,9335169524312118607992),(1861,1031427131153162388),(1862,138542559174685),(1863,954846687443263509),(1864,1026919682362613907),(1865,2080865),(1866,89464311135661043279568937),(1867,109413689352324),(1869,17047683137),(1870,1008923978503487577),(1872,963819254229499929),(1874,1603340847884836900),(1875,1603350193733672996),(1876,6936818042713188614298),(1877,66498890031626628634001542),(1878,116559775957041),(1881,68916741670855888258367620),(1882,11275280424),(1886,17114644654),(1887,139104060088493),(1888,16643981409),(1889,1835133),(1891,136354475212865),(1892,1603338098971156525),(1893,118761685827763),(1894,567041827846181658170844414086),(1896,421969743184182849975524084990973204103172),(1897,102762421305909871135760404),(1899,1040457421293019305),(1900,1117008714118381652),(1901,17047437516),(1902,3800421132487614603289),(1903,107598235323386771469148165),(1904,99135717674576324699168836),(1905,2398342472200383283220),(1906,1139541012483776576),(1907,10920936398134553395236),(1908,10367507065323370291225),(1909,31133566376635756515336233),(1910,84628054184646193696653329),(1911,982944340645534065972954054660),(1912,8449455562006669320340),(1913,102763306790159455309299732),(1914,7221379654700699738004498948890644),(1916,8449599694786998206597),(1917,102762089264516544363667481),(1918,6247281772059056059876542721105940),(1919,1139536614571483293),(1920,240182432731419742480669843481),(1922,136903761911961),(1923,16644022392),(1924,16913268801),(1925,125357748199465),(1926,1582206226354241226135316910358532),(1928,11363464594522804396052),(1929,12544330956260780974100),(1931,13134568225872583958569),(1932,2031741),(1933,3456776132010745004018079223040450416768843780),(1934,69823804835322751310135459),(1935,255046175757377598275650396196),(1936,11437373172956055117849),(1938,846786653983331405525146026057),(1939,1008898681950707761),(1940,75264192591702293503836308),(1943,123615100264523036400721926),(1944,139102516519069),(1945,139102986395821),(1946,139104060137645),(1947,139104060137653),(1948,139102986395829),(1950,115460667695267),(1951,76171514105143635567362132),(1952,139103053717532),(1953,1135028616427438108),(1954,1135028610454421532),(1955,9150580424255361155100),(1957,8449599696438547783828),(1958,138555109081185),(1961,16912425024),(1966,1139547057784029280),(1969,13134568224772870971428),(1970,26297272793356932942659609),(1971,11400839995867630174216),(1972,8449622213886928822429),(1973,89464347903039054343880729),(1974,1121524415822626856),(1975,8117540287063193264261),(1976,842271546609270838),(1977,1139532215450337308),(1978,1026915284315185189),(1979,990910679573217413),(1980,139654956810397),(1982,139654888661045),(1984,1139534405145436213),(1985,138548934582325),(1986,981896880899375238),(1987,139103590686925),(1988,1008895386771816513),(1989,1603340847951945795),(1990,117659958960192),(1992,66498963701488990584733843),(1993,126456051982400),(1994,1035946675981164744),(1998,2081020),(1999,15033376864),(2000,1062975421309026341),(2001,89464237222583958740738073),(2003,9408960997608574853303),(2004,76472970819351584565772488),(2005,119860459274312),(2006,8117540287063193231493),(2007,842272647731642501),(2008,139103590588621),(2009,981896882174345348),(2011,139102516641888),(2012,126458199982199),(2013,1139532216391082048),(2014,125908712857797),(2016,123159933714528),(2017,124259243802771),(2019,626472923812681157563156430888),(2020,121510330343571),(2021,121510330073116),(2023,1148520721598955670),(2025,8523427203480563409065),(2027,9335169524311380041848),(2028,13135149190224514818089),(2029,1135023659967553589),(2030,130307430383661),(2032,12544240881519320178708),(2033,11363577188362450542617),(2034,136900539482136),(2036,574473397570499607670585401508),(2039,1387141674135879699),(2040,1387155418501259283),(2041,12544781312374891642900),(2042,12544231877068844466196),(2043,139103053717600),(2044,1139536614504374429),(2045,8449599696438547390597),(2046,1008923977697665049),(2047,66498890031626627358892166),(2048,15200513451097743081492),(2049,66498779238544706290942085),(2050,109962437927015),(2051,8117553796211532824727),(2052,9335047913926362038324),(2053,217895582757038166813796671496),(2054,569517102317941753621516615705),(2055,1785000613945988744465995018698760),(2056,136904701575337),(2058,255035295314320597772304359449),(2059,69823841895464978548695174),(2061,89070643503128),(2064,9298154421375527026716),(2065,10920927381589718278182),(2066,14631403698),(2067,139102852186290),(2069,12961433406298478186682942738137161732),(2070,136903627710633),(2071,299614134341569300789794873380),(2072,299614134341569300789794873389),(2074,1139538264577581261),(2076,139102986543277),(2077,139103322087597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa44e283d10271 0x2d44c083ed156e 0x11469f80450096 0xf645f78ab6816b) (w 0x11402580b5143a 0xf445d48d3e816b 0x278c1f289811efa 0x116022804b016a)) (q (w 0x15d2025c23d1cc1 0x46454a8ed90b4a 0x2a2a05aca89021a 0x4ae02280c18f0a) (w 0x278455784f71551 0x243480886cf0f0a 0x270a09cc12b0b72 0x4e4699414d8f0a))) (q (q (w 0x4e61d1814d18ee 0x2f1a0bcc9171756 0x275c4e789dd090e 0x5e63c78178839f) (w 0x11041da82ab1b05 0x14c42ee831f02ba 0x8e43cc8aa71d12 0x42406d80cb044e)) (q (w 0x293453a892b1dc6 0x1145448ac9016a 0x20ac41a833d0826 0x3c844108ae91582) (w 0x28644ef8a950826 0x2ebc5d2817107a2 0x1d8c7a389fd165a 0x3b1c0228a890302)))) (q (q (q (w 0x86e11c81088403 0x8060bc82011381 0x2e9430a83a3132d 0x18e45668500844b) (w 0x86c5428f870ef2 0x2bac41081d91582 0x2a042098ead1e42 0x2eb4416843f1432)) (q (w 0x4dc1c58a830ed6 0x1e3c02289d50302 0x1140bc8201044a 0x276457689d68513) (w 0xc7c3ad890d0b52 0xed215fc9850d9e 0x89c4c787970556 0x3b8c08480db0196))) (q (q (w 0x248c522833d0826 0x77c0f48ac11056 0x4647908aeb1042 0x24342d48a8f063e) (w 0x4262e784130eb6 0x19a44cd85b90ab5 0x14c43b581090d9e 0x3ec473e82bf0f1e)) (q (w 0x16342438a468213 0x277429081191822 0x37544e789d71f72 0x16e441683312022) (w 0x40b46ea42bf826e 0x2baa163c5a90a5e 0x7b416389d7063e 0x104c4c282bf13b2))))) (q (q (q (q (w 0x18545d78109067a 0xb2e0c08045044a 0x16e427b90111525 0x38ca168ca8f1522) (w 0x298455285210b1a 0x16e441690111baa 0x2b04441821b1536 0x4647908821104a)) (q (w 0xb1c011813705a2 0xea4209878f0c2a 0x2ebc50c81090596 0x60409b82890c2a) (w 0x1140bc8201044a 0xf8c59689d48213 0x1e3c4fb428987a2 0x27cc367890d0597))) (q (q (w 0x40444fd42d3808a 0x27cc4fb85b91d92 0x2f6c40c8add0f1e 0x286416989f90472) (w 0x27cc4c389c7175e 0x80411282890212 0x26ea084c04502f2 0x1b3c48682898f1e)) (q (w 0x2ff2169c045136e 0xb564868bf308a6 0x20840638b5f0512 0x26e408c8f211dc6) (w 0x104c16989bd058e 0x2ebc3b58a190dbe 0x26a44c189a70c2a 0x8041128109136e)))) (q (q (q (w 0x3e52084c04502f2 0x14bc2d28f691fa6 0x1de476b8cf082f3 0x3b1c0bc818d0922) (w 0x5e60228a89026e 0x1c9426f845d0f6d 0x295a0c6c6af0cbe 0x29942db8ba11ba6)) (q (w 0x1e8445d8625031a 0x1b840ec81df03d2 0xb2416282b10556 0x22c441c831f1d4a) (w 0x2064563880f15ba 0x322436f8a1917b6 0x29d449581811592 0x8e41f180451512))) (q (q (w 0x277c0bc8aa71d8e 0x26844e08917072a 0x4241ce81798212 0x19a42ad418d9756) (w 0x14c433c85b9121a 0x1144cb8fb11066 0x3c7422742018ed6 0x3bc07f873d0e82)) (q (w 0x37bc2dc82d51f52 0xb144cf899b0552 0x2b7418f8ec90f1e 0x3dd41ad8819101e) (w 0x1b7c100899d04b6 0x261430a83370ed6 0xe744cb88ff1306 0x32241128a190bc2)))))) (q (q (q (q (q (w 0x1140848179031a 0x1634037902a8213 0x16a454741798592 0x13dc4bc418d9506) (w 0xe8c367897b12c2 0x25dc2dc890d2022 0x8964b9895f12c6 0x4e648b878f0271)) (q (w 0x28640b88bb91529 0x114544860713fa 0xa261e1877882e3 0x1dbc5648e89128e) (w 0x5e40a342c78c0e 0x1f7440784190836 0x206c40c81451252 0xb1c553821b0472))) (q (q (w 0xcc419a80d7152a 0x1dbc0b883fb13be 0x2d456486070dbe 0x2a244fe8a75026e) (w 0xc7c0f183e9008a 0x4244e0897d1d8e 0x322c62740b58272 0x1d209cc5a90eb6)) (q (w 0x27ac57540759656 0x1e3c11241459432 0x5c605a8109008a 0x2a0c6de8c8b17a9) (w 0x11409b81390f1e 0x3a744168a5a82f3 0x275406b80750b1a 0x4dc4f98a810746)))) (q (q (q (w 0x8960bc81e3008a 0x2a3c16886cf1219 0xb462de8c14858f 0xb1e4eb878f058d) (w 0x163459581cf0879 0x13dc53041cf939e 0x35c03a858d147e 0x1d6c80886cf039e)) (q (w 0x1d20e7c31f03c6 0x15f42dc89d901ae 0x1b4c0e742d383c6 0x1e3c16941cf8eb6) (w 0x26c20e7c2c7039e 0x15f42c6875b0da6 0x26e44d380d700ea 0x5e60bc81e3039e))) (q (q (w 0x27e47648239171d 0x1d6c80886cf13f6 0x73c2dc82ca839f 0x5e44d489c701ae) (w 0x5c411283a3014e 0x19e2053c109016a 0x409a05ac137027a 0xfec1a2876f0bfe)) (q (w 0xc7c0a283a9027b 0x1e144d180b51332 0x261c4ae898303c6 0x4dc05389971342) (w 0x11fa053c109008a 0x2b4c3bc40b58b6e 0x11454483950eaa 0x29c08489a1122e))))) (q (q (q (q (w 0x29c1ce8996828b 0x29a0b8c045028a 0x20ca0bcc145073a 0x8047d881cf8bfe) (w 0x20e418f86e08403 0x8047ba8363158e 0x268c1cc898501ae 0x260c0f183e90f0a)) (q (w 0x29c084817912ba 0x19ca053c14502e2 0x2d45f641099f7a 0x2f5c00280bb0aba) (w 0x295c29887790e1e 0x181c81d8ac90df2 0x3b1c3aa83ff1e62 0x11454480a7122e))) (q (q (w 0x2d60d28ad8800b 0x16e480886cf0ca1 0xe8c4f04145921a 0x28620b8c0050f0a) (w 0x4e409541798eba 0x2cac49441a5800a 0x2344465811907ce 0x31c07f80ef116a)) (q (w 0x1c4c1e387768403 0x33e416781b505b6 0xa8c15282010ac6 0x18243ad882d2022) (w 0xff40308357026e 0x5c40d28f091caa 0x80605380050256 0x39ba016c02d1d65)))) (q (q (q (w 0x16e469942258c02 0x4ac00282010f1e 0xd4c0a287428403 0x4dc1ab81050a66) (w 0x29047688a92828b 0x2f04790809914de 0x5c00180230822 0x2b6449082a5866a)) (q (w 0x6943bc8c77058f 0x404406382011f06 0x512165c171000a 0x4dc1658105001e) (w 0x5c41ab812b000a 0x1b4c7fe41458402 0x27dc547875b00ea 0x5143c782cb9a22))) (q (q (w 0x5c410081a5018e 0x1e140164145800a 0x1d0439e8c82805b 0x23ba016ceb3005a) (w 0x25ec4bc8b5f0c82 0x35c410845312fe 0xb1c152807900ba 0xb400187791782)) (q (w 0x1a6415090111f06 0x31dc3ad86cf0546 0xb61ab8137105a 0x1764bb80d70595) (w 0x29c0a2802d0f1e 0x8040d280050256 0xb4c0c6402d82e2 0x16e41ab804512ee))))))) (q (q (q (q (q (q (w 0x14095878f00f3 0x80401685b90f0e 0xb60b8812b000a 0x3b8c08c8785152d) (w 0x1c8c38f8d1c828b 0x2bac2c684870c82 0x2a5c5548a67155e 0x114c31b81d90f0a)) (q (w 0x2ecc0a280c70ac6 0x1e144bf42018c12 0x51410080d70543 0x404434c86cf18ee) (w 0x4dc2dc875b105a 0x6941ab80050256 0x3c240b8802d1432 0x3a2a016c005073a))) (q (q (w 0x363a095c3451b92 0x2c1c0788207163e 0xfdc1298e8b0256 0xb45d5412b868a) (w 0x23ac2fd8cc2805b 0x5161ff8d390ede 0x104c5e183271da1 0x20e476f81451432)) (q (w 0x20645638ae915ba 0x3a3c19a8ad91026 0x296c542864107ca 0x19fc54389f313aa) (w 0xe8c34c86d30d9e 0x4dc3ad9011073a 0x25cc0f18a3d14d6 0x27ca0a2c0450526)))) (q (q (q (w 0x16bc5408075073a 0x25cc747857d03c6 0x330c02289d5026e 0x11414981450746) (w 0x35c2c48074828b 0x34e4804876e80eb 0xafa0b8c3ff0746 0x27643038ac90df2)) (q (w 0x271c19e84130f1e 0x5c450c839d0746 0x1d447d4171828a 0x17fc19c8f411fee) (w 0x37b469c876f1a22 0x39f203acf3107fe 0x20b437c8fa90a62 0x6962dc903b1592))) (q (q (w 0x1e3c4fb807900b9 0x4e403a83a3034a 0x5147988171026e 0xe74002802d014e) (w 0x73c3b7405d800a 0x4dc1d440759a72 0x1de42238dd280f3 0x16e481d8fc71cfe)) (q (w 0x101479888ff0c0e 0x101403c867900ea 0xb402e899700ea 0x11409b80a7000a) (w 0xb64368510800b 0x113202ec2330535 0x1d65f5824704ae 0x51612b8247089d))))) (q (q (q (q (w 0x262a0b8c4131b25 0x69651789ad045e 0x1acc0e7c59f17e9 0xd8c2a18e628403) (w 0x408a149c8a11026 0x2d947f042a58636 0xb1e2d28e12857f 0x1c02165c5a91c25)) (q (w 0x181c51642d389ae 0x1dfc3c48a350ede 0xb5e58f817c85ab 0xfc407782451191) (w 0xdcc4e580311f06 0xb962d4849085c7 0x28aa176c90d1d85 0x37b45168dff0272))) (q (q (w 0x279c4a182ed146a 0x279c5b8881b0fba 0x124217ec9cb018e 0x3b24518832917d2) (w 0x8fc10a8213135a 0x272c01880ef1192 0xbf44b3430b86e6 0x2dc440c8add0616)) (q (w 0xe9c151839d13ce 0x272c24b80c7043e 0x25aa17eca2f06e6 0x5643ad42d785ae) (w 0xbb451a4159820a 0xc560ac8b2d0623 0x28d45d9875d1b39 0x201c04482b5165a)))) (q (q (q (w 0xc4c13c87f30fee 0x33ac14b8d45064a 0x206441487a715ba 0xddc19b835f1026) (w 0x250c1d48a0300ae 0x243c51280f700c2 0x262c35789cb018e 0xb72198c2090586)) (q (w 0xb7637387a50bbe 0x28d419ccbe10edd 0x279c62082d705ba 0xcc40828157073e) (w 0xc5436b87590cee 0x3a4410882150426 0xbf44c5825b04be 0x31c10f8a2f0d5e))) (q (q (w 0x125c1b989cb0062 0xc5615182ec85fb 0x232467582451ad1 0x87c07b80ef1286) (w 0x9bc4f343318062 0x4146b4839f052a 0xc410f800f048a 0xcfc70088c8867f)) (q (w 0xbb433186c11462 0xc544c586bd0662 0xb8c1b188190f4e 0x87c17e8339146a) (w 0xdcc4e58031018e 0xbf616a8a3285c7 0xb5c4e542e385c6 0x1845968bb285af)))))) (q (q (q (q (q (w 0x8441b989cb05ae 0x34d216bc213042a 0x2cb451a83111d4e 0xdcc10f80f70762) (w 0x206456e82e31446 0x2dac38d8bfa862b 0x1b1c19a8a311422 0x28cc1cf815913ce)) (q (w 0x1e9c18a82d5020a 0xd8c4098819115a 0x96c12f8e9105ae 0xc4063821f1316) (w 0xb8c51183731396 0x2e6c5194159945e 0xa8c1718a2305aa 0xbb4519415982b2))) (q (q (w 0xb5619c8a350efe 0x56416a86cd05f9 0x1d5a0acc2e31446 0x28ac2c782d58d5a) (w 0x156c2298b6f16ee 0xb5e51786070b6e 0xb5c516859d05a9 0x280c19b82011446)) (q (w 0x8c12583ff145e 0x3ac4a180bf0172 0x2b0446b881915ba 0x5641e8821f06c6) (w 0x3d4c1b989cb018e 0x181c2db8ab885af 0x1d5a171c789145a 0x288c2cf82fd8d72)))) (q (q (q (w 0x3d4c16b826105c6 0x3ac4a180bf0046 0x2b0446b80311192 0xdcc4e5821f06c6) (w 0xb5e063815907a2 0x1d0a171c5590eb5 0x2f405f876b0cce 0x232413086cf05c6)) (q (w 0xb5c51983730062 0xa8c171876a84c3 0x28cc0ac826105b2 0x1b24176426185ae) (w 0x92c5178ea71462 0x28cc1308a35081e 0xd8c40c8add05ae 0xdcc4e580c7043e))) (q (q (w 0x2324077815907a2 0x404451842618062 0xb5e4d68a2f1d92 0x2b74120830b145d) (w 0xf4410f83631032 0x5641d38105018e 0x3c1b980311396 0x64413b42e384c2)) (q (w 0xe0c17881bd0142 0x3c842c48149028e 0xb8c2478a2b0232 0x28947648a310652) (w 0x28bc104828b121e 0x204c57489ad0482 0x206456e881b0fba 0x31c1e8821f06c6))))) (q (q (q (q (w 0x98411f83a71286 0x279c19a802302b2 0x6461b989cb073a 0x64451685b905ad) (w 0x87c1b1881915ba 0xf441b989cb018e 0x98411f824102b2 0x8262cf8cac8323)) (q (w 0xb1c2298b5916dd 0x288c16a858f1456 0xd8c56088d70412 0x31c4a18105035a) (w 0x272c51783d10046 0x7d46468a36858f 0x1a7451889110c6e 0x16ec517876b0dbe))) (q (q (w 0xb1c07b840f0c0e 0x87c5c78a2d001e 0x5641e88031018e 0x90410a823f041e) (w 0x28cc1b989cb04c2 0x10a45fc41f58322 0x1e240fa423f9f9e 0x28ca0c8c1911466)) (q (w 0xa8c0c841f58f12 0x1d0c2aa876a8323 0x55c16e8c4084c3 0x1704206823f13ce) (w 0xf444e580c701ee 0x1a6410782cd1316 0x3a4451b8261146a 0x97c10a8213043e)))) (q (q (q (w 0x194c12d82d90062 0xa8e0ac83730322 0xd8c0d4875905b9 0x98451a82a3020a) (w 0xf44063821f0d32 0x96c16c8e911396 0x97c109821502b2 0x6441b980310ca6)) (q (w 0x85410982610622 0x96c16c803104be 0x5641b981910ca6 0x19ac130840e8353) (w 0x1d6c32682450426 0x3ac07b85c11192 0x28bc0ac83730062 0xf3c20642158352))) (q (q (w 0x2ec51683a91592 0x41416682d90fbe 0x33ac1988d6912ce 0x206c40c87dd0f4e) (w 0x250c16883631446 0x6a45178a37042a 0x272c01880c7043e 0x262c0ac83d106e6)) (q (w 0x3ec451340bb8322 0xb647a981a99ac2 0xc4082800f04b2 0xdcc0c880bb1466) (w 0x18d4515421582b2 0xcc43ab8a230b1e 0x20643d380230d76 0x28cc1b18ac111ae)))))))) (q (q (q (q (q (q (q (w 0x87c0c8898b0176 0x31c1e883731396 0x250c10a8159035a 0x31ec2988a26835b) (w 0x327c1378fb11462 0x279c19a86bb1ad2 0x84c207840b047e 0x193410782450422)) (q (w 0x6b407580f71192 0x2ec5198031146e 0x272c10f81911316 0x3ae063815906e6) (w 0x1e2451a8ac91459 0x3ac12d82d90efe 0x5640c880bb1466 0x3eec3b540bb86e6))) (q (q (w 0x18544b340eb9ac2 0x56606f80d71452 0x646546804512b5 0x349a0d6c0d91bfd) (w 0x30e2107c9ad1ad2 0xf6c1ad421180ae 0x191a10ac3370472 0xd1c755423f8e0e)) (q (w 0x2a0212cc52f0e86 0x10ac75e425f9dba 0x1dda130c6770ef2 0x2e8a151c3c90602) (w 0x35ac6cc42c78cee 0x87c63481a4859b 0xb5e6e0875a85ab 0x84216cc3471715)))) (q (q (q (w 0xa9c51542118456 0xb765b48360854f 0x3842171ca091b61 0xbb608c8bc71956) (w 0xc063e688270705 0x6b2185c6ab1ed5 0x3c6a188c5231dd2 0x1d5a18ac33d1af2)) (q (w 0x2bf462043318d6a 0x213219fc7490d6a 0xfc24580511c7a 0x99c137826b0392) (w 0x1eac57483831822 0x98c2b588d311c2 0xfe08c852311aa 0x1cd432d84e30cb9))) (q (q (w 0x1e54426848b0ad6 0x2d7c1c1826704de 0x235446b8ae904c6 0xcfc3ab80cb01b6) (w 0x163c3a486b50466 0x153c3a140db8232 0x37fa19fc64b1686 0x32744d6434f81ae)) (q (w 0x1904137830086b3 0xdee11582948603 0x289a1c9c9ad1ad2 0x114c25243c78df6) (w 0x1da45f18a26879b 0x358451343cf8cd2 0x1d6c7d88339079e 0xf661928298879f))))) (q (q (q (q (w 0xfae385826d0d05 0x35c501840112cd 0xf441ad8363066e 0x82e147820a87db) (w 0x3b22147c0571a55 0xfe610a881915ba 0x9e423188490fed 0x2ad409c89a4881b)) (q (w 0x1140028a8d1532 0xb24272865e881f 0x348481244238dea 0x112c227855a884b) (w 0x244c00980090022 0x10d639e84be885f 0x28c4517858f0e89 0x28ac4c58a331286))) (q (q (w 0x10f635690308877 0x17a221fcee51359 0xd3410e444795be 0x1bdc2174435886a) (w 0x11c42348fb288b7 0x53c05c8ddc88d3 0x53e6cd82b68173 0x35143928645013e)) (q (w 0x2d5c164409f8cb6 0x11b6115831b06c2 0x22424387f70415 0x394400e80a100b6) (w 0x5240a381bd05e2 0x3c841c18c8f06be 0x2ba41318b130f56 0xcd4011887110f6)))) (q (q (q (w 0x389a00ec11901be 0x5cc464405b8226 0x1840db81b100fa 0xfc40308a1707fa) (w 0x32c7f740899766 0x2d7c4748c06837b 0x1aa424382ec8417 0x11c60f2900a85db)) (q (w 0x15a42b3811310a1 0x12f60ac876e894b 0x2c0c1af8a3507a2 0x250c11588131602) (w 0xd7c1f684bc897f 0x1cdc4a1822b097b 0x18bc31684a48987 0x1c1424787251456))) (q (q (w 0x9943638cef0d2a 0x33ac152822d1446 0x130c40c87a71162 0x8ac011890f143e) (w 0x1bac358831b1286 0x28c432287350c7e 0x30ec25f82630c82 0x12fe39b87891466)) (q (w 0x250c58984bd1875 0x12fc68a88ab0456 0x279a25ec6eb0d62 0x12f419a8a371912) (w 0x22ac58988c71406 0x1bac35884bf1a2a 0x1b9c3578658897b 0x130e3668f28897f)))))) (q (q (q (q (q (w 0x156c6bf853108b5 0x139603e900289c7 0x21d2274cba31561 0x8b452945118dce) (w 0xafc66845158636 0x7860f08eec857f 0x8b228bc3130531 0xcdc1de422d8636)) (q (w 0xcdc11c82008a77 0xcdc1ef835a8403 0x9c014836087bf 0x2e04212454188ce) (w 0x1892212c55d0e82 0x8e415f45438ff2 0x15562ca8cb68a9f 0x24442acc7851261))) (q (q (w 0x16263c588c88acf 0x167600680030016 0x24422d5c78f1191 0x167449645d3808a) (w 0x17de1ee8cfa8bc3 0x244a2f1c5e30a49 0x31c2303c5fb0c16 0x18b619a83e501ca)) (q (w 0x167449685c71f11 0x3400580031192 0xc16388908c5f 0x42a31ac00d0016) (w 0x185c30386110406 0x10402185670ed6 0xc00580910116 0x24b447b83a50c5e)))) (q (q (q (w 0x1dac2ac40438b3a 0x2d1c3c789250c0a 0xc4648043008a 0x24c048800d0016) (w 0x16ac00a40438116 0x24600680030016 0x10c27584f30c65 0x174c46040438122)) (q (w 0x24e006800b0006 0x10c2e385b92036 0x2442ce892d001a 0x24633b848c8087) (w 0x124a085c6770da9 0x192c27442038cee 0x124e34284e8891b 0x13a22acc68709d1))) (q (q (w 0x1a5427445678d22 0x174e34984e88b3b 0x13a230bc69709d1 0x1b1c274462f8d86) (w 0x192e36584e88c8f 0x13a2328c6c909d1 0x1b0427446618d8a 0x199e34584e88cc7)) (q (w 0x13a213fc27f09d1 0x1c44274464f8c9e 0x123e24784e88ce7 0x13a2141c28309d1) (w 0x9f4274427b84f6 0xa1614284e884fb 0x13a2140c28109d1 0x300427446799686))))) (q (q (q (q (w 0x1a0e5f584e88cff 0x13a2342cc0509d1 0x34242744687999e 0x1a2e6c684e88d13) (w 0x13a204ac09509d1 0x37bc274468d9b7e 0x1a4666384e88d1f 0x13a2349cb8d09d1)) (q (w 0x19dc70d46959a0a 0x1a7651d84e88d2f 0x13a2354cdc509d1 0x22e427446c19be6) (w 0x1b167b684e88d87 0x13a2363c6771f25 0x2c8c27446c99fa6 0x1e00384e88d97))) (q (q (w 0x13a236ac83109d1 0xa1c27446d79bbe 0xca619484e8850f 0x13a236dce0709d1) (w 0x54c27446ef9d06 0x1bd676b84e882a7 0x13a2380cc3509d1 0x40442744709a02e)) (q (w 0x1c4e33b900c8e23 0x13a238cc6771539 0x1d42744721a06a 0xa8e33b82a280eb) (w 0x13a221dc6770875 0x19dc628433f867e 0x181c3c288d089d3 0x10c04585010c66)))) (q (q (q (w 0x2c00188c9092e 0x344c6ed4043801a 0x191c34784c68117 0x10c26d8c150c6a) (w 0x2c2f080470082 0x233a020c003001a 0x1042dc85c70126 0x178400680030016)) (q (w 0x10e68987248083 0x3446480411f11 0x2392001c00b0006 0xc06380d71f96) (w 0x7b480785028017 0x136c00a8f3100ae 0x16f42be85b9020a 0x2304005842f11ca))) (q (q (w 0xf444648045000a 0x230c2c488cd0ede 0x4dc3b184d509b2 0xdac3b7400b8006) (w 0x11446088e51f0a 0x135426c800b1192 0xddc1d4400b8006 0x563c78ff6801b)) (q (w 0x1e1446888910016 0x146a005c0451182 0x1afc0e7404188ee 0x11e1ed83370456) (w 0x3c42049c3db0401 0x122432441cf87de 0x8062cc875683db 0x122624686630ce1))))))) (q (q (q (q (q (q (w 0x109a04bc003012d 0xc5c944278006 0x1356001851c898f 0x324226dc0031781) (w 0xc5b1451b8006 0x113e001844e8a3b 0x114226cc00309b1 0xc22544518006)) (q (w 0x1626001891c8897 0x373a2f0c0031aad 0xc10346078006 0x18d60018ecc840f) (w 0x1bba324c0031b01 0xc38446778006 0x1bbe0018ffe8d7f 0x4aa384c0031c1d))) (q (q (w 0xc01a412b8006 0x11a60018468806b 0x51212cc00304b1 0x1840be40038006) (w 0x3c320a2c00f057a 0x2fec5dd82e70146 0x8c1c18ca5038a 0x3152051c26f066a)) (q (w 0x2c4c10a417d80a6 0xc60188104857b 0x2a6a082cd411e65 0x41460a8a131dd6) (w 0xf947618aa10d1e 0xe7c4fb8a2d0b82 0xe944ec83a71336 0x1c8e37c8cbc85cf)))) (q (q (q (w 0xad41da472b949e 0x1e643e08161100e 0x2f0c1338b4503ba 0x20e45b38c0b1a8a) (w 0x154574882915ba 0x204c40c8ac7009e 0x2a6c5e682331a56 0x29c4191872b0cf2)) (q (w 0xe9c4cd8923148a 0xcd42e0875b0d32 0x245418282c313ee 0x28b401181051426) (w 0x25dc1738a5f073e 0x2d0477341059e62 0x32a215ac26f17fe 0xb245e181c1030a))) (q (q (w 0x20e41dc8c0b11e6 0x2b845748829101e 0x204c40c8ac700aa 0x2a6c5e68d2b0dd6) (w 0xad4347867914be 0x248c53883051426 0xc5c4fb83350046 0x53a0c2c3e30456)) (q (w 0x3514220826b0376 0x23cc1108af519ca 0x203c56e883916ce 0x20645638ae90f4e) (w 0x2a6c57f86eb1026 0x248c53882b50cf2 0xf8c1158317066a 0x2bd404f82c8829f))))) (q (q (q (q (w 0x20644078add1162 0x8ac18b8aff0dd6 0x2b040d7409f87c6 0x198c1378ee70ffa) (w 0x1ddc382809f1536 0x53c208841b0832 0x1d6c34c892314e2 0x2ebc4bb822b066a)) (q (w 0x4144dd81850766 0x1d6c4cd89f70d32 0x17041d3839f145a 0x2a6a04fcaa3026e) (w 0x16f43478c151d92 0x1e9c56e8df714be 0x35c11581cf1032 0x53e1ff8fb6820b))) (q (q (w 0x1d4c5168105014d 0x2ebc4bb809f12a2 0x416551814f1376 0x3840c2c68f14bd) (w 0xd8c40c87a719d6 0x29c115831707b6 0x25440828305145a 0xc1c4dd809f0ea6)) (q (w 0x2a8455187790eea 0xad6070868e8383 0xea4173c38d0b39 0x2a6c0708663091a) (w 0xad452f8491051e 0x35c4bb86151cb2 0x1de418381c1018e 0xa2c18b83570eea)))) (q (q (q (w 0xc144dd8a2d014e 0x27c3a98951020a 0x1ee2053caa31542 0xa6c6be826d0136) (w 0x3c9c77381990882 0x20e42ef8a2d1a22 0x2b1c3b587a90f4e 0x1b7c374881b1032)) (q (w 0x266c508823306ba 0x305434c86d31536 0x29c42de868f0eb6 0x35c16183371246) (w 0x25dc1ee809f12a2 0x66608283051e62 0x297c1458f27051d 0x7043918a9a8383))) (q (q (w 0x29c0cc8a2d000a 0x27c4a88105060a 0x27e55087531546 0x32c2053c3dd06c1) (w 0x3874346410587a2 0x17241cf83a7050e 0x123433c86631e0a 0x325c4008e5c8333)) (q (w 0x351a0e0c22b07c6 0x7044fb42b597b6 0x6641d3899b073e 0x1066541804512a2) (w 0x297c391c5c90e01 0x25444fb8e9519a2 0xe7c56e87a7008a 0x8e402289511032)))))) (q (q (q (q (q (w 0x86c15a89f68e57 0xf8c55187530e56 0xe9c4cd42b58472 0x2a8420c8a9b056a) (w 0x2a0c516804512a2 0xe7c4fb42b5813e 0x31fc32e84590146 0x248c53886410d42)) (q (w 0x1daa20cc23312a2 0x197436f87351fe6 0x297c22c86b70cbe 0x1e9c56e84190e46) (w 0x206c40c8ae915ee 0x254411988091026 0x329220cc0e5008a 0x2ba41cf89f71426))) (q (q (w 0x6641828c5d1026 0x266c20c8a9b193a 0x5ac4bb80e5074e 0x1144a882b51376) (w 0x27c5418aa1145a 0x5ae18d837a813f 0x28a15ac5050edd 0xfbc62b437b88c2)) (q (w 0x235c6608da28833 0x2a7a395c8e11626 0xa8a04fc09f1f3e 0xd343a142a38822) (w 0x121433d434d8c9e 0x197c2be8e4e8e5b 0x13a41e44731a05e 0x1e1e5a887568eab)))) (q (q (q (w 0x36123cdc48d0e85 0x385c61047b98586 0x1f4e1178cd08f93 0x2a0c02283a512a1) (w 0x1dbc69c8fc10bfe 0x2a8404f89d9080a 0x1f667cf8a9f145a 0x1f7e04f83a513b1)) (q (w 0x2a7c516804512a2 0x123f0ca831f3e 0x3edc55047e38516 0xe1c0c247e58fc2) (w 0x266c4fb8a1311b6 0x399c6888aa30fc6 0x27641d289511542 0x2a7c1828a2d013e))) (q (q (w 0x1f941fd83991f3e 0x27643ec89bb0fc2 0x3e7c54f8aa1013e 0x1f7c54f41859536) (w 0xe644fb47df9f3e 0x63409e830515d6 0xfa43f18f271a22 0x25dc55187d91376)) (q (w 0x25440228a831cce 0x27647cf8a9f0fbe 0x4f65168aa1013e 0xd141fd8b951c7d) (w 0x2c9c50c810d1642 0x115438c88db04de 0xe6433c89f70122 0x26ec02b86bd027a))))) (q (q (q (q (w 0x34443ec8f2714be 0x2a0c4cd8e6705a2 0x1f7c4a880450fc6 0x2a7c5168aa3030a) (w 0x2a8404f89d91f3e 0x4f60488c4e813f 0x27e5168785013d 0x1d603a80f10ced)) (q (w 0x1a3459a83470e85 0xc59a4185850e 0x2c7c0a2418d8a66 0x1e941b044558c9e) (w 0x1c663688ae68cef 0x6c23d2c48f0ae5 0x19da02fc05f098e 0x148c42241b1914e))) (q (q (w 0x1aac22c8e64898f 0x399233bc6410466 0x190433b86a106f6 0x1e9c4098ae90466) (w 0x388a1bdcaf91032 0x40c7d746778b1a 0x1a5624686948d57 0xb9634782e50eb5)) (q (w 0x29aa3ecc3ef15fd 0xb1c53e47df808a 0x2be46918b6a858f 0x28940028a7c8fc3) (w 0xe9c4a5828b0ea6 0x29cc29181548fcb 0x16d4535819914de 0x13ec27c857d0b82)))) (q (q (q (w 0x5563918a5909fa 0x13f63c78f81013d 0x1fa642e8b1315f2 0x2ba41c0866719ad) (w 0x1de414984110eea 0x160404f8a6f1f02 0x8c22c84a30b22 0x1d6c19a84fb09f2)) (q (w 0xb1c33c8a730466 0xa4e3f2899314fa 0x1b7c40c88b10e49 0x13e47c08ac906b6) (w 0x1f944c9832309fe 0x1fd65d78a1889ff 0x13fc3fcc78f013d 0x8cc3f4829314d6))) (q (q (w 0x1af40aa867914e6 0xb1c011872314b2 0x27bc19a87e51326 0x29e20aaca25073e) (w 0x55651281550f0a 0x29ca149c5c3013d 0x243427fc6631f46 0x1eac4028e87013e)) (q (w 0x1a3c52c87e51326 0x252c512804514d6 0xf322e1c2c702aa 0x29cc33c84890afa) (w 0x13ec27c821f0466 0x29ac3478a5900ae 0x264c1638a25008a 0xf360aa894b0fca))))))))) (q (q (q (q (q (q (q (q (w 0x24342be8c2d013d 0x1a3c52c86630cf2 0x27a3f4c04514d6 0x16342cd8a6f1f4e) (w 0x1fa453986b70956 0x13e42e1885d079a 0x29f41ab83a909f6 0x29ac3478a5900ae)) (q (w 0x264c1638a25008a 0xf360aa894b0fca 0x16342298c6d14dd 0x13e425584a70afa) (w 0x1af452c44a789f6 0x24343fc44ab8d1e 0x28940228a6b0b87 0x201427f81551296))) (q (q (w 0x31c25584a710ba 0x1a3c52c8057079a 0x252c512804514d6 0xb1c3f2899302aa) (w 0x5543c58a7482ab 0x123c2ce43cd944a 0x440048494894f 0x1bdc04a44958026)) (q (w 0x12ae2ff8494812b 0x27a27fc5b7013d 0x16bc04f45b78b72 0x16e62e3809e8b5f) (w 0x27a2ddc5bb013d 0x7ec04f45c78c1e 0x7e60fc809e83f7 0x27a304c609013d)))) (q (q (q (w 0x182c04f45138a26 0x1836306809e8c17 0x27a302c605013d 0x171404f45198a32) (w 0x16b62d6809e8b8b 0x27a2d8c5b1013d 0x17e404f45a58b4a 0x17ee2fd809e8bf3)) (q (w 0x27a2fec5fd013d 0x7f404f41f383e6 0x183e31e809e83fb 0x27a319c633013d) (w 0x18e404f46378c6e 0x27e31d809e8c73 0x186a2e5c6270b95 0x189c102461b8c4e))) (q (q (w 0xe2e7fb838a840b 0x86a2dfc5bf1f59 0x1bac55f421b87c6 0xfae35383ea8c4f) (w 0x5f231dc74b1e49 0x1bac21e417d8b36 0x14fe1e6853e887b 0xc02176c58d05d9)) (q (w 0x17ec24a43018e9a 0x1f7a24ac76f1a72 0xe943ad894b0b7a 0x29d40aa864713a2) (w 0x556512878b144a 0x347224ac7890929 0x13ec27c8ccb0e6a 0xe944a544f988b2))))) (q (q (q (q (w 0x13ee1e689d10b2e 0x289402281991295 0x1af427d84f91492 0x264c36f84ab14d6) (w 0x1dbc2ef83a30eda 0x21c04280831a72 0x274426784cd0996 0x12ae0aa8a59079a)) (q (w 0x1256255849514e9 0x29cc4f78413070d 0x1e3c2db86790732 0x29f453a87e31326) (w 0xfec50584051366 0x133420388f903c6 0x20c04380850996 0x28940228a6b099e))) (q (q (w 0x29641e689d1092a 0x20e512878b02aa 0x28943c583a514e9 0x20c4a583cd13a2) (w 0xc1c0704083858e 0x18dc0588632810b 0x2c624785a6810f 0x556317848d1789)) (q (w 0x20c53c87851449 0xb1e2978dd68107 0x3ec08081cb03fd 0x18dc2ae80870bba) (w 0x16ba1e6c5310bf2 0x16b42b944958f06 0x132e2d885728957 0x133649d80451359)))) (q (q (q (w 0x1e144ac85051749 0x3b407a8045119e 0xae404b44cf81fa 0x3f415a88c889f3) (w 0x133427dc40301da 0x28cc7a980f5099e 0x13e2282c4cf0746 0xb7a057c08d015e)) (q (w 0x6ae0d585d71e7a 0x69c17080af05bd 0xb7e2ed8742815f 0x20843f78ad11b51) (w 0xcf429184111822 0x1522170ca0313ce 0xb840eb80970502 0x2bc16f81b300f6))) (q (q (w 0x1bfc18081ab0c9e 0x279c098833d0232 0x100c0c080c70732 0xd1c12180f51286) (w 0x148c2b284d71316 0x28bc27d8a350eba 0x3f446480611406 0x13ec51a871501da)) (q (w 0x25c15c82f68263 0x6ae0d381f303f6 0x18dc51982930a01 0x6cc03d877f0c72) (w 0x1e0c2fe81ab05be 0x4c43268ff9146a 0x23241a382430806 0x4c626b80ed01fa)))))) (q (q (q (q (q (w 0x3f446483471b11 0x6820d5ca2b01da 0x193c27485dd0dfe 0x90c20181ab0c9a) (w 0x135c07680fd1192 0x1dbc51585fd0a6a 0x30ea0d0c4030bfa 0x232420181a1056a)) (q (w 0x4c609880ed01fa 0xb6c28e84d50ef5 0x7cc0fd80970572 0x3f446482430806) (w 0x30ea0d0c1a701da 0x100c0d080af1dca 0x3b407e88c90486 0x183451340af8262))) (q (q (w 0x2340bf81b28343 0x22bc6e38a36811b 0x1b1c3e687cb104e 0x5fe4f3833d0c82) (w 0x69e00984eb0c71 0x4c6b1807f0119 0x6840d380610806 0x3f446480af0262)) (q (w 0xad451a878301da 0x3b407e88c90806 0x3d426684cf0a0a 0x8ac48581ce80ff) (w 0x242c1b1408d8636 0x258c07289f2815f 0x3d61cf89e681db 0x3f606f890b06c1)))) (q (q (q (w 0x802098c5950ead 0x310a0d0c0df16e6 0x20c61741a78106 0x6ce04184208357) (w 0x218a0ebc0830f39 0x20c3df42818106 0xae604187c0856b 0x1e82170c0830f89)) (q (w 0x20c26942f78106 0x133e04188608843 0x2652269c0830f25 0x20c59c44d58106) (w 0x7c604181f089d3 0x373227cc0831b4d 0x20c4b744fb8106 0x147604187b68a0b))) (q (q (w 0x33fa2a4c08315c9 0x20c471459b8106 0x176e0418ca88b4f 0x112231ec0831689) (w 0x20c00c44498106 0x1bfe0418e3a8033 0x1b8a3bdc0831595 0x20c18a46e38106)) (q (w 0x1e4e0418d4c862b 0x220200ec0830039 0x20c28a479d8106 0x28e04180a28a2b) (w 0x259a041c08306f5 0x169c3be849908e2 0x114c33a8693043e 0x16bc2a689450a4a))))) (q (q (q (q (w 0x40b4511875b0b2e 0x206c57b8dad1456 0x1db42ef83d11fc6 0x243c51480df0ed6) (w 0x250c07586cf143e 0xdee1ce83a713ce 0x114c10f88790a99 0x2bca238c66d0cde)) (q (w 0xd664b381cf06b2 0x16bc5118b6d1285 0x148c51585b30b6a 0xd6440d8af70a8e) (w 0x259c07282170fae 0xdec4c5857d0efa 0xf443b585df1452 0x151a10bc1a90eda))) (q (q (w 0x328224cc5230b02 0x1ce407a857704de 0x2db42a389430a42 0x15de24c8a2b0b22) (w 0x15dc2d3c60b144d 0x24424c8a2b1936 0x2bdc3ad86cd1446 0x204c40d8ae90fba)) (q (w 0x262c011818106b2 0x1dac2ef8a2906f6 0x15de0d482170cf2 0xe7c3668d0b1285) (w 0x1e9c4f3875b0536 0x231c64f881904de 0x35a4182822b066e 0x259c2048401135a)))) (q (q (q (w 0x19e4353876d0aee 0x15de1bd898b042e 0x9bc40c87a70725 0x10244f389ad192e) (w 0x3944a18967073e 0x19e4353857702b2 0x1dac3b683d1042e 0xdec4c581a91452)) (q (w 0x1c8c34286d682b3 0x1b427c8ca5042f 0xabc15887990ef6 0x2ba440782c50592) (w 0x35a411588131032 0x262c4f383d1118e 0x2d241cf876f060a 0x259c4a1877d175a))) (q (q (w 0x34c07280e701be 0x1b7c50f890f0ea6 0x289c2e786f9135a 0x1b629e81590dee) (w 0x85c353826f0725 0xa2c4e583770752 0x34a43de859a81a7 0x15f467685231b5a)) (q (w 0x33d460a82931456 0xe7c4a180fd1446 0xb1415880d313ce 0x287c6b4822b08da) (w 0x2bdc3ee853d135a 0x206440787a71036 0x34e4e5833706ba 0x3d9414981d90c6d))))))) (q (q (q (q (q (q (w 0x39e8168a2b0c56 0x2c3c20e80a103e1 0x35e43158c111eca 0xcdc1ae881315d2) (w 0x38741aa40fd8046 0x5d424686a90e86 0x9942bd85dd0d2e 0x2efc4948b67021a)) (q (w 0x3f451585350eb6 0xe9c4f3894301ce 0x34c4c586cf073a 0xcdc1ae881315d2) (w 0x2eb43b7830507a2 0x1b7c48789670efa 0x56437b8a270df2 0x34e4e5806d0a7a))) (q (q (w 0x1c9444b830f05c1 0x18c438284a10c46 0x14c08a87750a9a 0x28dc57b889d1162) (w 0x206c40c8c6b016a 0x3f8c0f2850b0bda 0x1d6c4f385af066a 0x165c4c586cf073a)) (q (w 0x173c36f890f011a 0xfbc03686f7144e 0x15940ac86f9135a 0x2f92029ccf51446) (w 0xe7c10b85b50122 0x2d667a87531692 0x289c05a80531285 0x14e0ac853d0dee)))) (q (q (q (w 0x204c5ad8263027d 0x3f8c00e8b0f0232 0x2344c5839d13ce 0x16141f78023121e) (w 0x18ac2fd80e6816b 0x39e1ce89e71fc6 0x305457b857f0525 0x39c4c581cf1036)) (q (w 0x1bdc51380b51446 0x1be44d683ef00da 0x34c0298a2b02b2 0x8ac6f340539396) (w 0x279c353826f1ad2 0x2d241cf82171316 0x14f403680531286 0x56437c89ad0ea6))) (q (q (w 0x1c142b340539396 0x22fc7118725091a 0x15c40187ff10b6 0x1b66b486bd041e) (w 0x2f9c58f80c31191 0x262c2988329091a 0x12442db850b00da 0x272c2be85bd1446)) (q (w 0x16a451585c11286 0x1e640eb40b5879e 0x134295861f0187 0x220c711856b0ada) (w 0x136243850b10b6 0x143402688251609 0x121c1388273146e 0x46405a86a51c96))))) (q (q (q (q (w 0x262c1ce89e7066a 0x288c248850b00da 0x16f43ac89431456 0x15f42db85c10b52) (w 0x14c51483cf17c2 0x1b7c37b86f9144e 0x287c4e5802302b2 0x144e24053921e)) (q (w 0x170a036c323063e 0x1454689a50d9e 0x2ba05ac753008a 0x16dc6e08a69018e) (w 0x1e3c2e182d11fee 0x2a344e283e30456 0x2d43a9806d008a 0x34e1498c14815f))) (q (q (w 0x1b402140e794b6 0x39a021c0af0ea6 0x26dc115878f19d6 0x2be3a9806d008a) (w 0x3fdc2db80c705ad 0xf8c115878f06c6 0x19dc62789b881cf 0x24407389b100ae)) (q (w 0x201442b80af05a2 0x10c46288bf1626 0x18ca021c053016a 0x18ca057cff70b6e) (w 0x2d6283878f1fee 0x2d4073c78f0b6d 0x30543c78292816b 0x1eec777830481fb)))) (q (q (q (w 0xe2c4b98073175a 0xd8c01080d70196 0x202c5608af50592 0x142c2878ceb0ffa) (w 0x8ac07e8a5b0a12 0x28f44db800507c6 0x10c05a8a8d1236 0x1d4c029806d008a)) (q (w 0x1b7c00a876a8043 0x27c200ac0530042 0x962010c6050bf2 0x211c14040438d7e) (w 0x14bc058406d88c6 0x2c61a1874280e7 0x2d63a185392049 0x3f66758cd91805))) (q (q (w 0x2ae2046c0d70119 0x17a09fc5310bf2 0xe2c3b7405f82ee 0xa4c2d7849082b3) (w 0xf8c1f2831c82eb 0xee212cca291fb6 0x26c20b84d302d2 0x108c00f82ab0032)) (q (w 0x17416282c91cbe 0x20a43d3880f15ba 0x2f3419b88131032 0x296a00cc23315c2) (w 0x26e14985af04be 0x1dba0b4c4db0ef1 0x1e14514425f8bf6 0xb5e3c78a288503)))))) (q (q (q (q (q (w 0x23ac202876f0bf6 0xa061408a8b0dfa 0x28a41408ebf0181 0xb8628d87788503) (w 0x5960b081650ef5 0x2532187c507013d 0xc7654687e30742 0x2a22194c78f0b71)) (q (w 0x1ffc28a4355874a 0x20dc41c8ae916be 0x11044f98099106a 0x1de4208842909b6) (w 0x1bac51e83e903c6 0xdee35889b7063e 0x1e143c781591515 0xd544a6828106f6))) (q (q (w 0x566546831d132e 0x5660ac83fb0181 0x27ca18ec86706a9 0xa4c1cc87011496) (w 0x27ca1aac281136e 0x56450784130732 0xdee54288671512 0x7a40f181df0a39)) (q (w 0xaac22e837b070e 0xb1416484230cbe 0x37dc3fe880b16be 0x246c3c7835514b6) (w 0x283c1ea831f0dd6 0xa044db822f02b2 0x1f8c4cb8a850d62 0x25344338a8d1512)))) (q (q (q (w 0x1daa0acca29063a 0x182c475431d8c16 0xe6454443558bf6 0x2ba45958c6086f7) (w 0x392c1858a810ff6 0x26c60a8a5b0122 0x3ab413786a705ae 0xe8c4cb8a8d0502)) (q (w 0x25341bd89f302b2 0x1a04dca89074a 0x1e3c140c1750526 0x28a41d1809b0cf2) (w 0x26e0ac8a8906f6 0x15f431b415990ce 0xdee0fd809685af 0xea21c9c5af0ae5))) (q (q (w 0x24845ed43a1842e 0x9c1b143d582e2 0x2d7c6dc40278052 0x17c4210402995a2) (w 0x3442a2879f0bca 0x367c39a8645004a 0x116432c8ef50cbe 0x3a6a20bc5950d66)) (q (w 0x2dd2210ca370746 0x37c5b8446d8da2 0xf6602883d88943 0x174a269c02318b5) (w 0x339a27cc663091a 0x152414b450d846a 0x65406a814103b6 0x117c3bd4141832e))))) (q (q (q (q (w 0x11847fa8c7e832b 0x213c0f640e381c6 0x46408a81d7034e 0x76e3128724822b) (w 0x14020f6c3491f85 0x2d7c7314515810e 0x14c476d451d9582 0x2bc6ea876b09d6)) (q (w 0x2adc7fb84970ca6 0xc8402e40af8b6e 0xfec501432180aa 0x15ce246866e8acf) (w 0x15a2127c24f0e31 0x2c222bbc52b023a 0x25a2bdc5bb1fee 0x18dc0438b7d19fa))) (q (q (w 0x193c13d84a68aff 0x187e0428778894f 0x30cc60680ad065d 0x89400486fb0082) (w 0xff423d807d006e 0x1060fc8636806f 0x1402056c2890e1d 0x1a6440e42258b8a)) (q (w 0x183a144c02308e2 0x146404f432f8a32 0xc1c567447183fa 0x1de428d84db08f7) (w 0x21c31b85198eea 0x1896161840a8c47 0x113a315c5b10c45 0x2df404b46318a66)))) (q (q (q (w 0x1694588468583fa 0x1afe61e8a888d2f 0x1a7e320869f1a01 0x29a368c1610f85) (w 0x2f2c4f140a7866e 0x1e2c51147199556 0xed439983ba8e73 0x1cdc39783b8876b)) (q (w 0xeee26788928773 0x133e11f8d550ba2 0x1e7e30285f90011 0x2c23d0c78513c1) (w 0x199c3ba47b7891a 0x1ef66ac897e8f77 0x423dfc5fb0c71 0xe6c4d047c18dee))) (q (q (w 0x1db42fd8e888f87 0x1455a47c58ede 0xb7e16f85dc8fbf 0x206457b8add1ced) (w 0x169402147e59036 0x255c3ef8a328087 0x182c52b47c38f86 0xa4c38047df8bf6)) (q (w 0x35c1cf893a8fd3 0x26a465389c106c6 0x26b23f7c9bd15f2 0x1fbc6c389ab14fe) (w 0xf442f488ab1626 0x26c23fcc9bd0dbe 0x13344db868f1bee 0x130240ac9ad1276)))))))) (q (q (q (q (q (q (w 0x114c63c89b70b82 0x1c8c4d886b71cbe 0x20643d38add102a 0x257c4d589ad179a) (w 0x26f44e086df1b0e 0x18da40bc7f9194e 0x17042b181570f1e 0x397c2298c79136e)) (q (w 0x205439189b10d6e 0x329c4de86df135a 0x20643d38add1382 0xf443fc88170fde) (w 0x1f8c4e247ef8ed2 0x20561d389c08ff3 0x1d6a40bcff71ba9 0x207e4e0881d8b82))) (q (q (w 0x140a416c7851359 0x3fec334866b09c6 0x15ec65e8fb70fde 0x170440a89831fee) (w 0x2f8a271c81f1382 0x1e3c27145038bfe 0x270c4d683a5134e 0x138e49d89c1105a)) (q (w 0x19ae2ff85311ba9 0x2eb20a6c14d1359 0x171c020481f8b8e 0x2b0473a895f0083) (w 0x6645958ca51042 0xe7c4d488151306 0x269c0a689c5135a 0x24ec4e085b9074a)))) (q (q (q (w 0x38e2418c4e3136e 0x26d241bc0831632 0x20ee3b585fb0c16 0x171c5898e7512bd) (w 0x1fbc610876f1156 0x1c8c4d8883b0dbe 0x20c44de8f75106e 0x26a44d389ad1ad2)) (q (w 0x260c480839f074a 0x53427189b7102a 0x26b43c7893b1382 0x2056297839289c7) (w 0x269c41680151385 0x26e476e89a90732 0x19e44d88091102a 0x1fe44c189bd05a2))) (q (q (w 0x26dc2db875b0d32 0x26b42718137099a 0x35a45dc482d9382 0x26ac4d48e591372) (w 0x303c1cc83711ab2 0x3edc65e87ef134e 0x26dc3fc89831fee 0x26b42718137099a)) (q (w 0x53441686531382 0x19e42db86d6829b 0xa2c2b284971dba 0x138e00e8d16899b) (w 0x5364d6878f0299 0x18d236bc2e5050d 0xdbe2de84c306de 0x11b2238c5c508e1))))) (q (q (q (q (w 0x192c253446d8c9a 0x130e2d28e12894f 0x5360a6878b1359 0x156c063857d186d) (w 0x6ca31ac0230ac2 0x9414b41c5838a 0x1bc4371401b8036 0x9da012c7350a4e)) (q (w 0x304417684d305e2 0x9de57483350232 0x37aa176d0070ae9 0x2d7423442f18c9a) (w 0x192e07d85628a4f 0x4fa20dc41b0701 0x16942ae413f89fe 0x16942ba464d8a5e))) (q (q (w 0x8e432f46e38a5e 0x1fbe3e189fc8de3 0x8e43758cbf0429 0xf3c2298a2f0d5e) (w 0x13060fa85c10982 0x4642ce826509a5 0xb2c4f38a2b0922 0x196c229863f073a)) (q (w 0x2ba456e86510cbe 0x12f440988191316 0x8e43758483042a 0x250c19b84970d5e) (w 0x20b60298a2e8ff3 0x13040fa89cb0ff2 0x100450183d10c2a 0x2ed2260c4071396)))) (q (q (q (w 0x14142b547f98b4a 0x128c25485090276 0x2fb426e8a268277 0x1e5a26ec4530a82) (w 0x1d7c29d83b70386 0x70e19b84d10562 0x1bd44f38277146d 0x13740e1813b090e)) (q (w 0x1fcc3fc8a2b0922 0x31c79787951096 0x2c4c42d835d037a 0x89c11b882904c6) (w 0x2fd446a88e111be 0x262c51786b90eae 0x28cc2cf80470126 0x243c1e884970302))) (q (q (w 0x10045018337143e 0x130420389cb0046 0x262c3d3820e808f 0x120c10a87111032) (w 0x11c2db83cf145e 0x1004501833707a2 0x2cb426084071396 0x1bac3784047829a)) (q (w 0x162c17e40938d5e 0x24c51783cf1466 0x20645608add11ae 0x3ef4517413b8046) (w 0x2cc515813b042a 0x3dc2b184531a42 0x11c4a185bb0c2a 0x101c50189cb0982)))))) (q (q (q (q (w 0x28a40a68b2d0802 0x2ce2de8a22808f 0x272c08085270ac5 0x11c51980b31446) (w 0x1a3a059ca290c2a 0x100450183370906 0x14c5178b2d07a2 0x11c0a683571446)) (q (w 0x2ce51980b31452 0x1bc209dcb2d1451 0x14bc51541bd8d5a 0x10f4356858f0e62) (w 0x39144a1881915ba 0x18540c080c701ee 0x1004501833707a2 0x8e43c48cbd0dbe))) (q (q (w 0x22aa0e1c4071396 0x114c0de8237857a 0x280c30a81c30ac6 0x13fc20389cb0802) (w 0x6f63c48cbd0dbe 0x6f4517813f08b5 0x1e2427f8615197a 0x28a4059813b1446)) (q (w 0x422023c14d008e 0x1cf429985310006 0xeb41b287428167 0xddc3a987890b76) (w 0x15843328b5d0a62 0x42637b8a270a62 0x11c20585890e85 0x1d0a09dc5310a7a)))) (q (q (q (w 0xcc332813b06d6 0x289c29881090df2 0x232209dc7690dee 0x3c4081836b1666) (w 0x1bdc51385310212 0xcd431a41098ed2 0x1ae409d81091396 0x14c43b483d11446)) (q (w 0x4fa084c6f7144e 0x1bdc51381090f12 0x8c2aa41098352 0x6a60f9837a8277) (w 0x169a0dec5c71dfd 0xfec7db41c38bf6 0x14a408b84e884ef 0xac6243863b0ada))) (q (w 0x1dba15ecc591ce5 0x45416642fd9e82 0x217c1ec850d0e0a 0x208445787fd16d6) (w 0x1904353826f0e9a 0x22b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(1,1031440325292630162),(2,1148483880039546905),(3,616563358389612630462206115942),(4,14631403653),(5,729663412841750553),(6,98967322034231),(8,14631403667),(9,14631403683),(10,42041886253730193680719648907151712281),(12,1204381814968135006812474627566420835306905628),(13,10920940888539839766533),(14,844301706370777174356961468422),(16,995412627851837494),(17,974901),(18,32522202727454805609121757346547772971689936207876),(19,1387146622408237061),(20,1032474637598514425730978979908),(21,75264081839173659937538200),(22,14610253696477514235920),(23,116561655931021),(24,6641571046246063448210),(26,108312969625746),(27,4645199218216633496209352882815109),(31,4203851097823481878875399682963338270123171846),(32,1139529463517880416),(33,8117535783462223265888),(34,5704785945),(35,1139505274261504064),(37,119989614136321549866778630),(38,321026691359653901492589838253807701889243881907814406),(41,1139547610291798080),(44,9740205143287027277828),(45,65139108669730006770340270708363567123),(46,89464348029142593159110664),(47,66499000599488435621961876),(48,102815948365981),(49,16913465464),(50,626434234238332274973526794260),(51,2454463747326441799827081155461145),(54,262470492258837264976979705860),(56,90672277539926908315402269),(57,118211795820646),(58,69218973125754597682880614),(59,56825417187140972093513861),(60,100067639099417),(63,815237854216757292),(65,2089338278755945224308930929426438),(66,16040583271),(67,120960775757920),(68,623988276623575715999256125493),(69,631380855907198485803731140649),(70,2693463350283608498201),(71,139102919237789),(72,13423403111),(73,13134536684180303421485),(74,1139536613565079654),(75,11678236816),(77,116560380231764),(79,118761215754336),(81,28319894875150207070679122471971175489453024133124),(83,11363460090922572947476),(84,92369782481033),(85,138548666441752),(86,9408979008708415037627),(87,76775976983412557080166473),(88,124258908299445),(89,1062975420436734133),(90,124258505605267),(91,124824616366432827151122451),(92,100066363891861),(93,117109062541376),(96,138552692867137),(97,163421989087109479419942584324),(98,117661972979867),(105,136904567234656),(109,1349332573044397114053131979480109000826232838),(112,16040444007),(113,7221379649562506696173298448048133),(115,136903762026561),(116,9297888682611179692156),(117,139104060350528),(118,7822239228150562594837),(122,136899465838646),(126,29319144665567884027920409),(130,102768029111604677802401812),(132,76473007658781686874243127),(133,1117020815994716263),(138,69125028050310732693318094128440090630),(144,10256772556582583205911),(145,16913465409),(146,9150652539580336504876),(149,1031441425207042221),(150,7933050311282644942999),(151,963857191877664914),(152,13872496543862660702281),(153,963870386419859607),(154,12214804534),(156,136903627808937),(157,13872496525718638207017),(158,1121514519011065959),(159,1031444725486919776),(160,1814687243916079987002329611268775127225644912750031405068),(161,13209017231312645709865),(162,8043627195683594150051),(166,1409068),(167,1139527816263868512),(169,1139536611417333862),(170,1062975420436652134),(172,14228562004),(173,2080893),(175,125358956970084),(178,2150123604822501335320604474130436),(180,17114292368),(181,10920940895137379459110),(182,12544222866019017007129),(184,11437445232199628939305),(186,136903761911904),(188,102262970998904),(190,99135754568056224639819793),(191,3691700636670061444113664466968617),(194,38552257109176286388648254750001004646),(198,8560320693827207323829),(199,841825826218405933858657837069),(200,139652205051969),(202,17614319690375003425671461013129576452),(204,9335174023512558084198),(205,12080619572),(207,99139628415845147576139784),(208,299617156656046260526568996889),(210,1026915284315275301),(211,163424709612943488351884935172),(212,95668317429856),(213,31133492715769044853112836),(214,84628386433234242399084569),(215,11363487112521276825641),(216,2535568626940742411780187117355028),(217,2324550989006577582086),(222,1139536611417235552),(224,3800322043400073617449),(225,139103052759104),(226,2324550989006577524742),(227,9335119974268909715500),(231,11363433064927097757716),(232,77076917049169904617586839),(235,1783450743219552262),(237,7464832938897479922142870482845742),(240,84628054184644544429211665),(245,84628386437713650757320721),(246,124259243827347),(248,237703832053155936910962720774),(249,88521357631584),(250,16643792960),(252,88521223381088),(253,88521223315552),(254,88520954880096),(256,13872496543862660702233),(257,14362927207),(258,725166411626971233),(259,959366238378934421),(260,13872496543862459277337),(261,1032479775680835256241600561188),(263,89466856660241875741253657),(264,1785032802502925514603269586100244),(266,1387164214527172653),(267,75264081834659612936314982),(269,11363649248705267540013),(272,89464347821974261319671843),(274,8006828292472520704096),(278,10920940890739064381445),(283,1607840596268326957),(287,13208400240362920927302),(295,1031448572972048517),(300,116553870188597),(301,1026919682631073957),(302,1026915284316102803),(303,139102919295072),(304,17114292327),(305,3383639),(314,487333200953225686813293327080006934134818),(315,1139527816263934048),(316,10847144912193109418018),(317,92919941062758),(318,96218610196582),(319,100616656707686),(320,616563358574134105597796991072),(321,100616522457190),(322,100617059360870),(323,70126036357782601903415398),(324,39216871107039725640821892048790921236),(327,250085953230197253612597747737),(329,136903761928288),(335,138555109113921),(336,138548934615068),(337,9408686257138100396095),(338,1333121018059104294),(339,4340675843357508920387658515161108),(344,255925562459845447475668252214355256617511153448386566),(345,100066833662005),(346,1751925545827958790),(348,1765436344710070278),(350,1387210943368503321),(351,30528587061584315644411924),(355,68916889258322026468835528),(357,1121517267924459716),(359,56826413392396192471875724),(360,136904567333065),(361,130307430506668),(362,68915671615561331793985573),(363,120957017260121),(364,846776247359135892),(366,2109620692288900978903601092263956),(367,1017934476763349170),(368,17114259600),(369,93393319986369189638496281),(370,1121523864859893862),(371,8560307172581488124006),(372,108203214755541699262816303),(374,66499000725604620498813080),(376,125908175773859),(377,10920972448372451778596),(378,15938473325626191806500),(379,1841997538375368710),(381,11275313192),(382,139102516641820),(384,302088503152099492075334344726),(385,16913465468),(386,16711630906),(389,89464311009550906924777497),(390,1139527264494059564),(391,118757994004561),(392,3579060210200169652249),(394,421969742433686649593598532539770254524420),(396,89464347776934416151093256),(398,139104060285024),(400,732891939054826204498636382225),(404,136903761535041),(405,1134990673075150872),(406,11879678120),(407,8117540280463371935840),(408,13872496543862459400233),(412,139102516641856),(415,9187509990133234810982),(416,11437512780695071825939),(422,115461003173990),(423,84628386433217749590450201),(426,1139532215987470420),(428,762647537207196257121934319636),(439,9187509990133503271060),(446,1396149973036613654),(450,12544348967910376710169),(451,2048704128861886609078791503609881),(453,1139532208202743836),(457,1121514518809722976),(464,75264081834659613741744230),(474,11584834534455803985946),(476,11585001168741595570202),(477,32040076422541273087885342),(483,1067479020399337536),(486,986407079945609312),(487,9335174023512827011136),(490,31132238197548901632122916),(492,10920940888539839799313),(495,1387177408666705956),(501,13208400238161615511593),(502,93096623014043260987670553),(504,138550008324149),(508,463926290916220973),(518,16949360856853033301863918540675104772),(519,540479238646857753),(523,59157542131308132142980326755477463046),(524,11363649242107526488084),(525,93696104744499372198453270),(528,17047134377),(529,7221280614359363798183568682098724),(530,9335043411976606228628),(531,842273747243344016),(535,990911779286196428),(538,36558191984233262256601242251142922403),(541,5030602147047258538542223476654125),(542,4464566977782614499373),(543,1139541012482883628),(546,179227241136199),(547,11400574282943886172201),(548,30529029805961730265759748),(549,108312768168068),(550,109412279795844),(551,116009349562500),(552,124805442584708),(554,64382236712521716808835174),(561,11953868503918762827780),(562,11953940561512800755716),(563,11953940565911115702276),(564,119861063262405),(566,8449568162991865888931),(568,110511187435616),(573,1076465326785740961),(574,954875284611965060),(575,1026932878649892996),(576,846786653429897556466059370521),(577,3800484175735438065709),(580,1121522214451314790),(581,179227241021511),(582,15369789542),(583,118210990497894),(584,14362935495),(585,131407277744230),(586,136903762043005),(588,12544200349122673844244),(591,102762089251004095609864201),(592,11363577185613537116185),(594,31240913380765589101129951235070679341565734862852),(595,968384432145981542),(597,968389382096076896),(603,1049456924771819670),(605,1135043460841013357),(606,45942907824543149752426537),(607,13134644785966536532036),(609,990910129817288800),(611,2048741273713005791653531503370260),(613,968389381894381664),(614,5050887022856925598909852499124249),(615,267918462341884004275778111439616567874781541707268116),(617,1396146124611698710),(618,973128469113632278444939690020),(620,120407396073604),(621,140200551866512),(625,16783288514256943777325671297853890566),(626,66498779238551853317988485),(628,262470491963644309505084358662),(632,84630747607461879957626900),(634,15975348768584749072392),(635,3800484178484351377453),(636,1121527164468248678),(637,215421515808933400127878594564),(638,139092583489589),(639,119311307448416),(640,114912656949392),(641,1139531116745236676),(642,32039744327097051387052036),(646,89464348029135995418124293),(648,2535603289261842402443279603367996),(649,114912724066400),(650,8117540284864371687520),(651,10920940891838576115720),(652,17114079376),(653,140200551833744),(654,126034354072493372836585508),(655,1576312652513886238),(658,12544200351321898524692),(671,8458014897930269614547881758629894),(673,1328622920084013102),(676,163424709428498568361369796612),(679,30528587061584316181356564),(681,8707894648615906992292),(683,16912449657),(684,128108339978342),(691,1139514621720789050),(697,1062977070777532518),(699,103367511432038939214929939),(701,1139527813981954144),(703,1148538865755299936),(717,15053020599040051159106),(718,1044959371652808806),(720,8707894651363544899717),(721,119860458881048),(722,119311441764448),(725,89070240825441),(726,119311441666144),(727,136903762042976),(728,119311441272928),(731,136903762026592),(732,136903761535072),(733,119311307055200),(735,990909029500002437),(737,136904768659521),(738,119310501748832),(739,139103053258848),(741,8006850814871858249825),(744,12544213862120780636180),(745,1071984269830963302),(746,1022641234502095135462077472788),(749,237698391407338813264566026246),(752,97867407704196),(753,12544348970109601751060),(756,13134568225872584024105),(757,64986810298292073116410007),(763,11363577187812694728733),(764,121510733455456),(765,139103053766752),(766,121510732996704),(770,121510330736736),(771,108314177724548),(772,121510330343520),(773,139103053652064),(774,121509793472608),(775,990910679237263456),(779,1071980969417031782),(780,3247009800328629886995),(781,8154442781860312612961),(782,2150175607069896720337866078683142),(783,17114718311),(784,8032096675049588280127517135863814),(785,140202498261088),(786,851282596235280429),(787,13134536690777708732461),(789,1148538865688191072),(790,227807566732857315861169872925),(791,128108474212454),(792,117112149655684),(793,120960776274016),(795,120960775880800),(796,120960239009888),(798,14610114065644726231046),(803,136904835670118),(804,9187541524126987747474),(805,8117540287062857916569),(806,990910129816895584),(807,15235047526),(808,136904835407974),(811,257522056795314166893839196185),(816,128108473950310),(817,136904835899494),(819,131407277514854),(821,9335079442423094091976),(825,140203772993638),(827,99135717629535929439035400),(828,136904567357542),(830,71335183677961896250147016),(831,1031442525658071142),(832,562182363670514569638821320455558934183974),(833,1031441426146426982),(834,95668317397088),(835,136903627710566),(836,1121526064956604518),(837,1062975419631042662),(838,70126036357782601903390822),(839,136903493492838),(840,69218936178212807294337126),(841,1062977070777794662),(842,1144041864070479974),(843,118211795796064),(846,75264081834669508272357478),(847,13134545706773861965860),(852,8449369985366539518054),(853,959369537115234437),(863,9150314727822211350612),(864,1031433177661751398),(865,972895730502123622),(866,1121524407165583400),(867,100063544926272),(868,8449568167940607778918),(869,1071982616738316390),(872,1032466777920250245787441856531),(874,1144051209919316070),(875,616564265600544713496077836390),(876,812119194395164532798566768648),(877,1031432078150107238),(878,126941712560545388294848554),(880,11807064660817247338528),(881,118211795402848),(887,8117540287063797285021),(890,1031433178601300070),(895,180759195041015678651917811721),(896,136903694819430),(900,544750443698973227946163257492),(903,139102919499930),(904,136903694557286),(905,529893348694783285178199670809),(906,16644022336),(908,13135225820142959427687),(912,1139538264443166822),(913,136902687793254),(915,8449581680390569140357),(916,2080889),(917,933483262886526918860158042132),(918,108206203191135883687157858),(920,484598648585973674126646964185562207395876),(924,13422764104),(925,2474746155116704740840080767598614),(930,36573991003988746660323369),(936,138553766740033),(938,68917147395630622938906727),(957,262470491963644302907209203716),(958,139103053258816),(963,299617156656059788919784898580),(968,14351864145614343290884),(969,1783485382601162818),(970,14499438098204019703812),(972,14647012050793696116740),(973,125908175700070),(974,30829600855720030204313616),(975,121510330146912),(976,138550545227828),(977,299612925305010673274476331028),(978,972895731106521190),(979,3481897),(980,3514653),(981,3547417),(982,15237560108916392214578),(984,982954919705807997295122317321),(985,3318025),(986,139103052496924),(987,1031439775671165030),(988,139103523274797),(989,140203370537062),(990,6973684497164993396764),(991,1139531116207931488),(992,1139541013222342803),(993,136351723749416),(994,9335169519911319830624),(995,129660319644891343849947155),(996,267425576998862690459324809241),(997,15385134061506068627506),(998,15938536383717355175986),(999,1148536666665304247),(1000,3252503),(1001,13134536690777708666921),(1004,11363649242107862163485),(1006,3514649),(1007,1139547059998621792),(1008,33249260523578037876727849),(1009,1148510821765619737),(1010,765079589112872284153543426068),(1012,136902687375456),(1013,94905178138069340432818202),(1014,3547421),(1015,136347495350312),(1018,1139527814250168378),(1023,3449129),(1024,2531625),(1026,3547433),(1027,3219755),(1028,11363577191111095255069),(1029,3416365),(1031,3481901),(1032,3547437),(1034,1121514519011049568),(1035,76472970778817538450587744),(1038,136904768659609),(1039,139100771557472),(1043,3547447),(1044,3383611),(1045,3416379),(1046,1139547607002808384),(1047,227807566732857313112659238932),(1049,119860459012136),(1051,42038924704976720241330756527165997062),(1054,860287594587676818),(1056,408364763334237644928849831261654726410261),(1059,3252549),(1067,3449161),(1068,3481929),(1069,3514697),(1071,13208337187768711438383),(1074,102761941677051505598177305),(1075,14228070484),(1077,14462679743887837822992),(1081,102266795630643),(1086,11363577188362316185625),(1093,3481959),(1094,130306155282576),(1103,119860458913820),(1105,257522660409556646080314417160),(1106,3449189),(1110,3383655),(1112,3481969),(1123,1387141124380270633),(1124,89070240825408),(1127,729666712316706840),(1128,1134996176338190460),(1129,12617996332616766644249),(1132,3449209),(1133,31132238197548901095252000),(1140,3416445),(1141,119860996178004),(1142,140204444147770),(1145,1396149973036736534),(1149,119861130395734),(1153,990909029164671124),(1156,124826092412248034099478578),(1163,138555109081153),(1164,972895730300870809),(1168,2548021),(1172,2287666511357753344020),(1239,777520038636113977860575043625),(1247,12618036868861838139465),(1252,1148522920823668894),(1254,89464237222574612355031048),(1257,119860459110452),(1266,16644276252),(1282,42040648717225507789936774956034990121),(1283,32644797613773472068378665),(1288,32644797613770723155132457),(1292,12483231802),(1296,2393542227302386202213211216969736),(1299,14631403584),(1308,70126147164364328548991108),(1315,93998336303003415255498774),(1317,32644797613767974040477737),(1319,1049464070926041191),(1323,136354073247864),(1334,138553096503420),(1343,32644797613773472336879657),(1366,1139536614571597997),(1374,103366736637259346346434585),(1376,3416373),(1377,3088693),(1378,6896318882398371636432019523182612),(1379,3449141),(1382,105015844192401),(1383,860289795624386721),(1384,3416405),(1386,11437661434119002185778),(1388,1387141674270367764),(1390,3481957),(1393,212522434562944746281378621978594027842483066687766532),(1395,8560320698774203957381),(1396,3383607),(1399,124259512311955),(1402,90673421260580225223573545),(1403,3514709),(1404,11363649245956488470569),(1405,841869352860943665953132683284),(1406,1391678813230661720),(1413,2793781),(1416,118761685950662),(1417,3547445),(1418,886400735498763035597200613417),(1419,16980082797),(1421,13577744951052738560048),(1422,990912328639176863),(1428,983017480915942727563469889542),(1429,2089023),(1432,9150544416351546679416),(1433,125908175700131),(1435,138554371711148),(1438,75263602228335191608819848),(1439,1044961020786016419),(1444,92919001186368),(1445,92919001186356),(1446,1139536614571606189),(1447,4464580490782332067860),(1449,139103590383789),(1453,12544177830023884120084),(1454,990912329042010260),(1455,3416421),(1459,1396149973036736550),(1461,13208364209366676987945),(1464,1387138925356941332),(1468,96716463916148333144834080),(1469,3088681),(1470,88521357598816),(1472,16980222149),(1473,8449563617055335612444),(1474,16979435613),(1476,69217939963958634065576000),(1480,36558151411985504444145716676734132260),(1484,12618104422856315822087),(1485,136904768659657),(1487,36875853429415544432795684),(1490,139102986346653),(1494,139102986395805),(1495,139102516633757),(1496,16980082781),(1497,138550947848245),(1500,26296534919090384597655577),(1502,1556544),(1505,96716463911642534359990304),(1507,124824837894019089818902553),(1508,2535603290470288584192343247396889),(1510,11363649248705535975465),(1511,1607818055877279780),(1512,11363487112520941248532),(1513,37178306330818128495681572),(1516,13134644787066249322537),(1517,1387144423317872676),(1519,8338730053320861573163),(1520,139103053717568),(1522,120411020517574),(1523,8560320698775009304709),(1526,1139531116543770772),(1528,17114259615),(1530,36573843362459620236214308),(1531,31133566426172603503026198),(1540,12752158772),(1543,1139514622123343916),(1544,11437373172956055093273),(1546,136904567357641),(1547,102762421346446116274118676),(1548,250090185208498722006635028500),(1549,7221379649562506678158901750562836),(1550,102762421346442267177951261),(1552,13134568224771998818340),(1553,13134568225872584286281),(1554,12544781313474604245012),(1555,31132238202052501259493412),(1556,2109588490735310581555671108599816),(1557,217899512208696292325005139988),(1560,8449455562006669402260),(1565,16912228416),(1567,841892317396766186440424194068),(1568,11363649243207575085076),(1572,9298280537558256238664),(1574,959355791340642368),(1575,136903627808966),(1577,65289853454974268908798100),(1580,1387141124380139545),(1582,1387144423317872660),(1583,217895582757101217208311382024),(1585,824256598410518567),(1586,1144051209046925412),(1588,842272647731773588),(1591,139646365835317),(1594,68916741670855888258506900),(1598,84628054391824420939399176),(1600,66497856833785376866992273),(1602,36574359961388218787110948),(1603,36573843421020160629440532),(1604,17114292407),(1605,136904835653801),(1607,103367511405016791560798230),(1609,5756068744873541566485),(1612,1026913077574344741),(1614,139103590375597),(1615,257507548283359593711190442004),(1617,136351521972276),(1623,1117002666804584489),(1625,972895730301067417),(1628,881506399244266231986502672420),(1629,8449410519962276364451),(1630,139104060350560),(1636,7971828801270361396126752725704710),(1638,136904768676041),(1642,11363464594523139842073),(1643,118761685827607),(1646,9335119980317432512564),(1647,12544200349672429264915),(1648,16980344893),(1650,742796666782169733297973993489),(1652,11544125607),(1653,10920801280799883427865),(1661,11363577188362450542621),(1667,59155351866307656331000883736912609316),(1673,2089071),(1674,107598382910851810972770345),(1675,102762421292397422382063641),(1676,16980344941),(1677,30528955996465789566951449),(1679,2109620692289638907222691686940680),(1680,1139531116745236628),(1682,36264736058833528279646934576625990238353223630852),(1691,881488572200130949033750954020),(1692,16980222140),(1693,11363649259700249575429),(1694,1878033483763654697),(1697,12544222869320035377172),(1698,1603340298196131876),(1699,140200014446650),(1701,2190750330402161762012256058769428),(1709,74960337607122626161082516),(1710,1139514621720789020),(1711,2393542236975084175330592359088136),(1712,139104060399829),(1715,13134568226422339739683),(1716,11543126057),(1718,819754096349077556),(1720,84628054184644544429195281),(1721,12396644407632099581968),(1722,7859128216003466666008),(1723,1765472083938951214),(1724,11437512782895235981337),(1725,10920940892388331905032),(1726,89464348029139843910148101),(1736,12544348970109601751108),(1738,138550746521653),(1739,1032473428561955796012945842181),(1740,11437445230550092947478),(1743,13134568228071808999492),(1744,13134563722822712401961),(1746,124259512262803),(1749,6936791021115491459205),(1750,12544200349122673451028),(1751,2109598406346506581414622848909320),(1754,30528771542542449228791813),(1757,217903139613466025860607934472),(1761,124830999246169991707115590),(1765,463926290647719977),(1778,1042421682784182024677563334681),(1784,990910679572963476),(1786,136904567234713),(1787,10920801290145732263961),(1788,2048741269480400219812491260272662),(1790,881516070503235680685217390612),(1791,84628386433217747979804692),(1793,84931392655893696445202454),(1798,29319661241962540315353113),(1800,1022571721747150195846537592854),(1801,990910679707459780),(1803,13171304057792448725017),(1807,207996898847158477818741964804),(1808,13134969048988400787554),(1809,99135717634043377827258376),(1810,972894631594852445),(1812,10920927384338698674214),(1813,3726625148993387438105),(1815,564555670680316744099453976617),(1816,138548666179608),(1818,13134644787616005259300),(1819,1139531665762648237),(1820,32644797613767974376046633),(1824,119988322805682997972582406),(1827,1148517970739388562),(1829,31435871731112846156939289),(1830,29319661241962540181110813),(1833,136903694819497),(1836,1121517267924459668),(1837,14020520860264573009980),(1838,10920936398135492943908),(1839,107598382910851808959569961),(1842,257522057164172482776452735012),(1843,139102516584605),(1845,17114259623),(1846,36573991008492346287743012),(1849,1523770),(1850,11363577191111229612061),(1852,959366238043398301),(1853,36573843380488864300179485),(1854,981896881436541108),(1856,120960977117331),(1860,9335169524312118607992),(1862,138542559174685),(1863,954846687443263509),(1865,2080865),(1867,109413689352324),(1872,963819254229499929),(1874,1603340847884836900),(1875,1603350193733672996),(1876,6936818042713188614298),(1878,116559775957041),(1881,68916741670855888258367620),(1882,11275280424),(1887,139104060088493),(1888,16643981409),(1892,1603338098971156525),(1893,118761685827763),(1897,102762421305909871135760404),(1901,17047437516),(1902,3800421132487614603289),(1904,99135717674576324699168836),(1905,2398342472200383283220),(1906,1139541012483776576),(1909,31133566376635756515336233),(1912,8449455562006669320340),(1913,102763306790159455309299732),(1916,8449599694786998206597),(1917,102762089264516544363667481),(1918,6247281772059056059876542721105940),(1920,240182432731419742480669843481),(1922,136903761911961),(1923,16644022392),(1925,125357748199465),(1929,12544330956260780974100),(1931,13134568225872583958569),(1932,2031741),(1935,255046175757377598275650396196),(1936,11437373172956055117849),(1945,139102986395821),(1946,139104060137645),(1947,139104060137653),(1948,139102986395829),(1951,76171514105143635567362132),(1952,139103053717532),(1953,1135028616427438108),(1954,1135028610454421532),(1957,8449599696438547783828),(1958,138555109081185),(1961,16912425024),(1966,1139547057784029280),(1969,13134568224772870971428),(1971,11400839995867630174216),(1975,8117540287063193264261),(1976,842271546609270838),(1977,1139532215450337308),(1979,990910679573217413),(1980,139654956810397),(1985,138548934582325),(1989,1603340847951945795),(1990,117659958960192),(1992,66498963701488990584733843),(1998,2081020),(2000,1062975421309026341),(2005,119860459274312),(2008,139103590588621),(2011,139102516641888),(2014,125908712857797),(2020,121510330343571),(2023,1148520721598955670),(2027,9335169524311380041848),(2028,13135149190224514818089),(2030,130307430383661),(2032,12544240881519320178708),(2033,11363577188362450542617),(2034,136900539482136),(2036,574473397570499607670585401508),(2040,1387155418501259283),(2043,139103053717600),(2048,15200513451097743081492),(2050,109962437927015),(2058,255035295314320597772304359449),(2064,9298154421375527026716),(2066,14631403698),(2067,139102852186290),(2071,299614134341569300789794873380),(2076,139102986543277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278a166c42b0791 0x3cd40a6436b8eea 0xeb636f86eb06f7 0x1c044f1861f06d5) (w 0x17ec4e9436b939e 0x303c69c876f076f 0x274c2fd863288b7 0x182c81c44c18a02)) (q (w 0x125c22d8acd0982 0x272c3c7814d06d6 0x130630583b688b7 0x183a268c08709b5) (w 0x2b3420581f9111a 0x13043b5876f09a2 0x272c22d82c30f1e 0x125c0cd89e113c6))) (q (q (w 0x66e1cf8c0906d6 0x8bc615445b8b72 0x183c0a680c703b2 0x2e0427586fd0ac6) (w 0x14bc4eb858d13a6 0x19ac7fb8817197a 0x1f8c4ea89850b6e 0x278c22d893d008a)) (q (w 0x278424b87531396 0x21c170445b8ca6 0x344c70842e18bf2 0x116a260c14b0faa) (w 0xdac4e589db0f0a 0x32f21b5c9cb0f1e 0x275417087a119ba 0xea41b5878f008a)))) (q (q (q (w 0x272c3a987e3026e 0x272c02289d501ce 0xba430e82b086d7 0xac63a58487047e) (w 0x46413882730099 0x216c0be874b1c96 0x17bc224404d890e 0x12fc06e817d819a)) (q (w 0x2d7c7f085451b22 0x9ce22c852315a2 0xba63a584871b85 0x85e1d3839f042d) (w 0x24f44e583290335 0x942a2419b86d6 0x2d7c6cb80248653 0x36bc256885515a2))) (q (q (w 0x15c35b859708b2 0x2d7c6cb8328804b 0x1adc2cb845915a2 0xdae0cd89e28653) (w 0x1d6a22dc5a10299 0x12bc31944bf8b5e 0x3fdc7098b11095f 0x29b42e3889e89a3)) (q (w 0x1374305902089bb 0x14261d2894289bb 0x24476e8c4f1455 0x279c1d289431446) (w 0x14a600289388a4f 0x3932125c24b0299 0x1a021eec33707ba 0x1d543a1453b8e9a))))) (q (q (q (q (w 0x372c50c814d07ee 0xdac199833d0822 0x46426983831b32 0x1d4c3a68653152e) (w 0x35ca2a0c26f15d2 0x21a418587250f06 0x69c3c883130e16 0xec3738d670cb2)) (q (w 0x14341ec86410222 0x2a02088c26f0d62 0x11420d3c94f008a 0x1a3c785430b8c9e) (w 0x254c0228a2e88a3 0x3c2c54287230aab 0x1ac41378aa708a2 0x24008844c8ad7))) (q (q (w 0x3646af444d8026 0x3e3451589670232 0x19fc0ac8509011e 0xb94029857d144e) (w 0x1af43ad87211446 0x12141488377146a 0x1a64132848d0b3a 0x1e0c0ba408f84de)) (q (w 0x1a64246859d0cf2 0x28cc047826f04ca 0xb941d0408f8ad6 0x916122814c8523) (w 0x16741bb828b0521 0x99434c856b091a 0x5d433c429184de 0x2ae02280aa8743)))) (q (q (q (w 0x233c05587210169 0x122412b824706ce 0x11435e89490962 0x19e417281591e0a) (w 0x16741d08291011e 0x15ac1328699091a 0x1e3c04740ab84de 0x91e2e28636816b)) (q (w 0x2a2402289570d0a 0x1c8452b813f0bf6 0x1af453280b5122e 0x99424685d30ce6) (w 0x23c2b5826f0d32 0x2a4307408f8156 0x291a054c4c91e96 0x148c08c8c110b0a))) (q (q (w 0x2d60478ab48157 0x256c35882171555 0x95e13780b5011e 0xa4634c82e50da9) (w 0x2d412b826f011e 0x95c05a826f08a2 0x16f403a83a884af 0x28dc534819100eb)) (q (w 0x1ac435e8aab0daa 0x2d404783770516 0x23e12b813704de 0x52205ac2810cf1) (w 0x137212bc1190b0a 0x17ec0af42818bfa 0x1c3415686dc88a3 0x13261b58ca2855b)))))) (q (q (q (q (q (w 0x3845b382650d81 0x1de43ba8b2b0856 0x204c574878f02ea 0xe7449f875b1cea) (w 0x15ae36783a306d6 0x15ac2b6cc890751 0x15ae4a68f391286 0x175c2ec82f11d51)) (q (w 0xfec1a28d390b46 0x15ac2b68589993a 0x253c3c784be8adb 0xe7449f862d0a46) (w 0x177c3ad857d0ada 0x25342b5858906d6 0x11b22b5c9371286 0x14cc31884910d52))) (q (q (w 0x2d340a6446d8a5e 0x94e129814c8adb 0x16262fd860b0b45 0x16243b545a18ede) (w 0x24fc0e089388b4f 0x15ac64486630d9e 0x250c4ad85a10816 0x254a205c3570586)) (q (w 0x604747840b0a9e 0x8dc313440b8a7a 0x14041c68acc846f 0x123433186390b3a) (w 0x1dd418380e10352 0x8dc4a986f70ef2 0x171c5d6876b1282 0x1594248840b126e)))) (q (q (q (w 0x19e20d4c95b092e 0x24fa1c6c30701c2 0x286458984290436 0x254c31382371156) (w 0x16bc3bc8775071a 0x256c3a981a9129e 0x20f42bc41a99286 0x293c249866703da)) (q (w 0x12fc1cc87751fca 0x24f44ad85af0ef2 0x2e941e8884083db 0x2bdc2a285df0ede) (w 0xafc45588a91022 0xe8c49c822f0fa6 0x7b44a785230b02 0xc7c4a984590dd6))) (q (q (w 0x6a449e84971286 0x8de1cc80b483db 0x4b2045c4870115 0x1de41c9857903aa) (w 0x104c045894f0b5e 0x2441cc893f067a 0x24e44a086bd046e 0x7b42d083a307f6)) (q (w 0x256c24b81a9127a 0x351a045c53d1286 0xe64589893d179a 0x372c78b893f1156) (w 0x254c36986eb1272 0xa4c3f48c150eb6 0x256c3a9808b1292 0x13ac319408b9286))))) (q (q (q (q (w 0x3fdc16182d30b46 0x22c4a68cbd0b6e 0x19a428185a2825b 0x32f43ad812d1f62) (w 0x22e045894d0b6e 0x22c0a686f90b4d 0x5341ff85a0825b 0x324c41741a98116)) (q (w 0x31720f6c5df0b8e 0x102449b8e8f0fca 0x7b43b5876f0dbe 0x22c0a6894307a6) (w 0x11642be81a91282 0x148c14989490d5e 0x16dc4a685af129e 0x1682096c12d12a6))) (q (q (w 0x22e045814d080a 0x24f409685890c45 0x255a045c95b0116 0x4b64a1808b0f16) (w 0x532098c6b90261 0x1e3c09641a9880a 0x621c6c94303db 0xd1c77843fb8dd6)) (q (w 0x288c2688a288817 0x16642cf857d1456 0x6e00d80a28a8b 0x31022a7c15913a9) (w 0x2c4c41388050036 0x9bc5b582331166 0x1dbc2fd8ee48037 0x28aa202c4051d7e)))) (q (q (q (w 0x262a2b5ca290dc6 0x5322c4c9e70736 0x33845c842db85b6 0xaee15d814c8b3f) (w 0x14622d0cb530299 0x2b0c10041fd83fa 0x169e0118c590b47 0x134a112c2250c71)) (q (w 0xc622e3c81315d2 0x1cd468a431980a2 0x151e5688b5f0a8e 0x532201c4030299) (w 0x9540a643fd87fa 0x946128814c84ab 0x532121c2430299 0xfdc0a642498492))) (q (q (w 0xffe1ff814c87ef 0x96a2ecc6f90299 0x1bf40a6425b8586 0x185637d814c8bdf) (w 0x532160c2c30581 0x1f40a644098812 0x1876161870280fb 0x53203dc07b0299)) (q (w 0x31a40a64427884e 0x18b6640814c8c3f 0x33a231ac2c31ad1 0xb0c196463b8586) (w 0x193e73c814c865b 0x532332cc310299 0xb0c1f8406180c2 0x54e0a9814c87e3))))))) (q (q (q (q (q (q (w 0x532333cfe90299 0x2ab40a64681993a 0x1b766d5814c8d6f 0x532378c7090299) (w 0x3f5c0a6412b8256 0xb3e167814c8df3 0x5320d2c2c30349 0xb0c10742d985b2)) (q (w 0xf1e1e3814c841f 0x2cda12ec2c304b9 0x13940a646fb8586 0x1bf6799814c89cb) (w 0x532381c2c31d59 0x11540a64145828a 0x1aae355814c88ab 0x5320a7c14f0299))) (q (q (w 0x3e440a64037806e 0x1c2e71b814c8e13 0x52386cebf0299 0xb0c38c40158586) (w 0x6f60de814c8e33 0xb4a023c2c3008d 0x10140a642c38586 0x13bc279855a829b)) (q (w 0x4042db855c85a7 0xd41ba44058c12 0x193c3a085330ac6 0x100c20286090202) (w 0x17c38444058b6e 0x13ce3028a2680bf 0x3b2a327c43f0ee1 0x199633c86650122)))) (q (q (q (w 0x2adc384c1a91f6d 0x28dc1d2819102b6 0x28ac5e489668e97 0xbe416d4755808a) (w 0x1e144a142db85fe 0x145a17cc3a512b2 0x6fc28781f10a92 0x374469814b095a)) (q (w 0x1ff442a80d9019a 0x9cc6dd887f0fae 0x165c02285230232 0x3b2a066c45900ae) (w 0x121436c41bf8f76 0x14dc454839310b6 0x1b7410f88c91842 0x262c03f82d906ea))) (q (q (w 0x13c404f41f18746 0x9419485070fae 0x7c44b385f301b2 0x28ac25f85af037e) (w 0x165c02b86e7019a 0x8dc5118f0b0aaa 0x14f41d2874b0fd2 0xe8c4c5890f143e)) (q (w 0x96022839913ce 0xc541be82a31431 0x2d7c1ec850d0222 0x209c40288bd0682) (w 0x50c45988af115a 0x1a9c137874d0ea6 0x15e405f8e46819b 0x305433280910726))))) (q (q (q (q (w 0x16bc3a583a50732 0x22f40888382817f 0xccc413880516be 0x33445988af115a) (w 0x1d2c05f85550286 0x9bc3a68a1f074a 0x262c1cc89e7004a 0xc02066c3a3008a)) (q (w 0x446199834502f2 0x4520bccad10229 0xdd410f8ea716be 0x5e41c2896700fe) (w 0xa4c60a85550222 0x148c08c8edd1446 0x279c01280cd1456 0x287c4878a351316))) (q (q (w 0x1d2c3a982f9008a 0x961d283a30732 0x51450c875d02fd 0x3363a985210a62) (w 0x156c2fc86052049 0x40c07888c9019a 0x87c2298c5306d2 0x1a641cc8ea70cb2)) (q (w 0xe8c4c585b70eb6 0x50a066c6410dce 0x3344508111915a 0x279c1d1898b0e96) (w 0x133451540cd8732 0x28bc60a80bf1446 0x262c28485b7019a 0x2fe1cc89e70746)))) (q (q (q (w 0x50416a83151431 0x61c06380d50192 0x5240c581890306 0x1fb4402814b03c2) (w 0x287c28487530f56 0xe644f383a31316 0x1d741f08e5a819b 0xb541ba8a191be2)) (q (w 0x28bc3738753043e 0x50e1288630822b 0x38d42298c530abe 0x22ac51782d9022a) (w 0x1b440d9417991e2 0x15a431081c90f32 0x1cd418983250702 0xa6c22e84570e6e))) (q (q (w 0x1d3c71a8f631a8a 0x38920bfc6e71ace 0xf843e587670a42 0xc520d9c33d0eba) (w 0xef439281610a1e 0x87430b82a90e0a 0xf841c18265051a 0x115450c833d0eba)) (q (w 0x1f6c3d3817f046a 0x52418588c90fae 0xdcc1b4810301e2 0x22ac4628179018e) (w 0x2ba44148263019a 0x287c3ad86990ea6 0x15c2028967121e 0x28bc37383a31316)))))) (q (q (q (q (q (w 0x4643a785b70cf2 0x14242c6839913ce 0x1a3c2b284911446 0x4540a04161817e) (w 0x60c0c380c70192 0x7840a4818b0312 0x1f9c3fd88e70296 0x4642c681610faa)) (q (w 0x279c50f875b0d32 0x19e420289670732 0x1a3c51180570b6e 0x14241d1898b017e) (w 0x15640df8742822b 0x45451588150a5e 0x16dc3ad8a35017e 0x2fe3a5802502b2))) (q (q (w 0x18c463a41158f0a 0x5061b982510486 0x11540a082070c3d 0x4ac1a285b70d1e) (w 0x39742a087fa8283 0x3acc259821f0d2e 0x18c4554855f06ea 0x5040a2812b040e)) (q (w 0x14a43ad83450d56 0xf343a983a3017e 0x1d2c01281590b6e 0x4544ac839913fe) (w 0xc8c220412b874a 0x104c0b88ae9106a 0x2a5c3dd88148283 0xf5c0a083231772)))) (q (q (q (w 0x16dc3ad812b1432 0x27fc3a983a30a52 0x10144bf81e30732 0x25643a5802502b2) (w 0x9605f83a5022a 0x22c0a6804502b1 0x961d280251f6e 0x56405fc0451c61)) (q (w 0x4561d280250352 0x216433b80571315 0x1c7412986890746 0x1b9c1c28a2f10ee) (w 0x1d545158a230dbe 0xf442be85af0526 0x28640d48a350eba 0x100c4b3875307ee))) (q (q (w 0x4542848159004a 0x288466b8a2a8257 0x288c2cb80571dba 0x239a0a2c26f0122) (w 0x28bc37387670222 0x279c3638145182a 0x165c22c85108223 0x1fa411b8a23145e)) (q (w 0x279c4c5833d0222 0x1d6c1cc86990746 0x1d742f980d90256 0x4542848a3512ce) (w 0x6a41e8874b02b2 0x941fb8a190806 0x4642b541118ea6 0x35e41dd4115821a))))) (q (q (q (q (w 0x28ac7c68d9f0ad2 0x157472c84530a42 0x177c2f385f50ac6 0x98c5af88e90ece) (w 0x5243ea87d715d2 0x1d744f38a1f0b6e 0x13cc326412b8dce 0x586279855c828b)) (q (w 0x239c4788ae90199 0x52c3d587cc819b 0x179c2fa818b0892 0x58429080cd0ece) (w 0x163409580d50192 0x1b9c0a28a2b1f1a 0x19e45118a2f00ae 0x1d6c34c83cd0d1e))) (q (q (w 0xe8c4c5890f0b6e 0x279c08a833d0eba 0x32629e85090732 0x19043738e210365) (w 0x149a066c8e916be 0x20840668a2f182a 0x324363826f0706 0x279c4c5833d022a)) (q (w 0x14f42848a3512ce 0x1d6c34c83a30732 0xdc43c280c98b6e 0x6a420183f71432) (w 0x1d4c088802507a2 0x25640f18140819b 0x14a41cc80cd13fe 0xfdc50c83710192)))) (q (q (q (w 0x941e881a90806 0x1d2c08883a3074a 0x1e143de40cd8ea6 0xdc406480cd022b) (w 0x6a420183f71432 0x1d4c088802507a2 0x4562018114819b 0x14bc30280091d65)) (q (w 0xc8c5dc8a971e7e 0x4543c289ff12b2 0x14a4066868f0cf2 0xe8c1b883cd0192) (w 0x44429e85b70732 0x6a42018a19074a 0x1d2c01283d107ee 0x3263c780258ea6))) (q (q (w 0x24da066c00b119d 0x332088c96d0e26 0xdd2004c0110012 0x2f82008c2d90286) (w 0x30ec01241158192 0x1582095c76f0192 0x30ea0a0c9030022 0x4ac0648025022a)) (q (w 0x4ae0d48c3a822b 0x45601280c9022a 0x28d20a1c6cd15cd 0x9409587830b42) (w 0x14ec0869000828b 0x9bc1888a2b096e 0x346c51186470c82 0x1df44b380d903ca)))))))) (q (q (q (q (q (q (q (w 0x1ac42c987590ede 0x288c66682a68297 0x1df44b380d91a36 0x52c0b0c76f0bbe) (w 0x30ec4f3833d1316 0xdd43a081450aaa 0x1d4c30f83991432 0x28a409583a3074a)) (q (w 0x5160128509022a 0x306a0bcc7830049 0x52a06ec46101ba 0x5842eb896702da) (w 0x1c343b7843f0efa 0x279c01285090256 0x28a41d282530aaa 0x34dc0b0414b822a))) (q (q (w 0x1424095870d0dbe 0x2b7408a8a29004a 0x5e451a814b10ee 0x87c12989e70aaa) (w 0xe8c4c581450732 0x32408a83a51452 0x52e2aa8a84828b 0x279c4f98045127d)) (q (w 0x1d0c249816082db 0xe941cc836902da 0x262c2eb85a1145e 0x1dd418380e10746) (w 0x1fc69c861b0ef2 0x4ac3b78a37028a 0x94284811502b2 0x940648c3b0192)))) (q (q (q (w 0x9041e08cba804b 0x13643b7877904f6 0x93c51385fb0a72 0x288c4c5848d0f36) (w 0x1ae435d86a30e42 0x28d451b87890d32 0x289a03fc78b0efe 0x3263b78d390bf6)) (q (w 0x1fcc156870704e9 0x1ccc39b898b0db6 0x87c11387950ef6 0x9c1ae8ad906b2) (w 0x22b45898ff106c6 0x114c46a88e111b2 0x160c3c385f10eae 0x287c4878523169e))) (q (q (w 0x1b7c3c480c907a2 0x1bdc51385cf0bb2 0x8c3bf8a350ed6 0x177208ac78b12ce) (w 0x4ae29a87790786 0x32403f83bf0ef1 0x1e2c3bf8a35146e 0x39408a407f8f12)) (q (w 0x28ac03f80ad1452 0x32420089670256 0x28d43b586f7144e 0x1e2c51b87890efe) (w 0x2b63c58bbc80ff 0x2722033c74900cd 0x28dc1bb80ad03a6 0x12e433841158f16))))) (q (q (q (q (w 0x18dc07085010c5e 0x146400183070f7e 0x177439e85390eea 0x28d42fd84d7022a) (w 0x1e2c51b87890efe 0x2b60568377159a 0x138a004c0130011 0x2562009c58d0a46)) (q (w 0x22e3ad85b90116 0x296a070c1570c1d 0x1ff208ac949008a 0x8ac18b829b1a7a) (w 0x6e350801a8257 0xe640cd8a7f11d9 0x25640228a8a828b 0x9c4134898682b3))) (q (q (w 0x47e08f841a82c3 0x9ac02e80a10571 0x2ba45b38441011e 0x20e440c87a71026) (w 0x3f8a047caf9158e 0x17ec26e40a185c6 0x269476e8a6882db 0x2c2c7f141799402)) (q (w 0x37c2f983f30a9a 0x60e229819e82ff 0x8bc37983f50415 0x259c3f18980830f) (w 0x6263a983a7126e 0x4f4088418b8566 0x25746e5897905a2 0x25cc01289630312)))) (q (q (q (w 0x62c0cd8967008a 0xcfa088c981126e 0xa1c2ce84890432 0x198c24682e50d1a) (w 0x62e0228966827b 0x24dc0c4813d12e6 0x62c49b413d8222 0x66e0c483a88317)) (q (w 0x3edc1c583710ac5 0x1e3c22985b70542 0x33ac3fe8b5f0cbe 0xc6c375822f12ce) (w 0x1a3c4b6819b004a 0x44449b818b12e6 0x257409e89790d62 0xa844b341118312))) (q (q (w 0x62e3c78966827b 0xfac13684f51165 0x137c01384668337 0x2b0442d8e230952) (w 0x522013c7fd1006 0x13ec065852b1c06 0x37dc6bd82311c82 0x77c0eb8847004e)) (q (w 0x66c2c6804503d2 0x9e191802300ae 0x25fc65e80150bb1 0x1a641b586790f0a) (w 0xe640c585b70eb6 0x4444b3804512e6 0x32244b240cb926e 0x6244ae8323051e)))))) (q (q (q (q (q (w 0x25b40a2868e833f 0x4f465e86df033e 0x6244ae80cb12f2 0x26041cc818b06d6) (w 0x4444b3804512e6 0x5b43b740cb926e 0xc1c34241118ec6 0x16e43b4857e827b)) (q (w 0x51608880cb1302 0x1d8c0a2816d0ed5 0x259c3c789670542 0x1d8c0b6414593ca) (w 0x1d840ca865c82db 0x1d7c48441898e5e 0x40c0058d748317 0x2cca005c0fb01e2))) (q (q (w 0x150c13c40f1868e 0xa941798da11ace 0x238446b880516be 0x2802081c6eb045e) (w 0x32c1828647202a 0x399c3ad839914d2 0x26943b180af04ee 0x16dc09b80250842)) (q (w 0x3a4c09b81911f3a 0x1b52065ca37156a 0x5e654c849102f2 0x5e20cac5b70cf1) (w 0x6541cc8091189e 0xdcc59f41798842 0x1b341b7846f0016 0x2aac51b819102f2)))) (q (q (q (w 0x2ad409b8e930196 0x32c1d2895a8197 0x182c38540cb956a 0x32e39480ca82f3) (w 0x1c20cac1bd0289 0x3b82038c31b0456 0x3940d8419f8b0e 0x520d9c3f30be6)) (q (w 0x19e42ec895b0d32 0x278c65e839f0eb6 0x35c0a240158196 0x28745898baf17a2) (w 0x1a3c38c83f91156 0x5455580af14d2 0xe7c4ad81910b6e 0x2ad40ad878f156e))) (q (q (w 0x28dc06589e30f16 0x29fc323866a837f 0x17bc5558a1d1db6 0x32f400a83ff0dbe) (w 0x6442e185b71f6e 0x32c4f18a37073e 0x567ce8e93037e 0x280400a87291569)) (q (w 0x1e2c1ce87c2802b 0x544d28a01146e 0x6463048144802b 0x12343648be708d9) (w 0x6fe37a866104fe 0x5120e4c4091ef1 0x512023c3ef008e 0xfbc67d41d3975e))))) (q (q (q (q (w 0x11e1f1804683bf 0x18da0f0c7051635 0x11451b41e98bf6 0x28dc191883683e3) (w 0x2adc1d387e9134a 0x32c4f1893302b6 0x256c3948ab5002a 0x31945348e9303e2)) (q (w 0x2ad474985b914d2 0x81e0f8895b0e52 0x28740a281650fd5 0x13c37483ad0392) (w 0x2b7402e8c210fa6 0x191432188290f4e 0x39945e988131032 0x24cc22c823315f2))) (q (q (w 0x5406589e314aa 0x24840b8420b8646 0x1a040a28a1d1cea 0x278c10b81c1037a) (w 0x28dc29e80150196 0x1ca455a83a7134a 0xf940e48144837b 0x6f4555820b07c6)) (q (w 0x2adc1d38a37134a 0x256c749820702b6 0x2ad406589e303e2 0x1a3c53441bd8e52) (w 0x5419a80af1422 0x32f436f80cb13c6 0x1ca455a8fb707a2 0x17bc00440af956e)))) (q (q (q (w 0x1b4c328866b09ee 0x2aac05789a5074e 0x32f400a80cb13c6 0x2ad42db875b156e) (w 0x7044d240af8e52 0x2bc36786790bb2 0x32f400a80cb13c6 0x2ad42db875b156e)) (q (w 0x56c057ca370e52 0x56e74981bd151a 0x6f63ad86690a05 0x16e454681f112b5) (w 0x1d8c749875b015e 0x56c34c8729156a 0x1724706895a815f 0x5406589e302ea))) (q (q (w 0x2a343ad8729156a 0x278c0578ab718de 0x1a542478a990196 0x1a9c3588aab0d32) (w 0x2ad44d286bd14d2 0x29a4347815b0e52 0x2ad44d286bd0d4e 0x1bba00ac15b0e52)) (q (w 0x1a645cd40af8c62 0x32e3948ab502b6 0x1a9435782911555 0x2ad40ad80cb14d2) (w 0xe9c4ad40cb8e52 0x543948ab503e2 0x51200ac0cb151a 0x7e40a240cb81ee))))))) (q (q (q (q (q (q (w 0x1f641e8811081ef 0x1f4c4558b1306b6 0x10fc3b641118466 0xcc20adc76f0bf6) (w 0x2bdc76941758046 0xd8416e881b0e6a 0xe9449c41c988b2 0x520f8c9a1008a)) (q (w 0x3ad40fcc98b0a52 0x2684105c3a5040f 0x1d4c0fc42199d6a 0x89e2758fdc83f3) (w 0x17a11ac5fb1065 0x4040a2405f9f92 0xf2401a82da8203 0xb3a121c2bb0ac6))) (q (q (w 0x8c6b642498492 0x540fb816884a3 0x28bc5fb8a2282d3 0x1ddc00a41f793ce) (w 0x9c63bc801484a7 0x136c1df83c500ed 0x3cc0b480150ef2 0x19b423c867c80ef)) (q (w 0x60414040f38e7e 0xd4403b85aa82d3 0x13745d6427386a6 0x1e1426c818111a2) (w 0xd4403b82731192 0xdac4ef407786a6 0x17ec30588fa84e7 0x69e0d38a2a84eb)))) (q (q (q (w 0x288a13dc8671511 0x14743fe4115822a 0x262c02289968503 0x39b40d08046851b) (w 0x8e43a3858f205e 0x3fdc2dd842e851f 0xa867fb83548523 0x196a151c0d90ba9)) (q (w 0xaf2153c6430dca 0x193409942ad95fa 0x21f205cc1cd0172 0x35c4ea41338b46) (w 0x17e431141cd81b2 0xae6239845a8567 0x18cc289842f11d5 0xa1614285d2859f))) (q (q (w 0x5216acb2b0029 0x1bdc14842d98ce6 0x18040a242db997a 0xbce0b4814485c7) (w 0x512058c5310161 0xa2c80242f98c06 0xc0635e8a2285ff 0x2cc405e836d0061)) (q (w 0xd5c02940318426 0x6de0db8144817b 0x245a182c4290029 0x97a194ca330e1a) (w 0x18c0d486f91d82 0x17e42ae43298652 0x42198c5310b76 0xfea008c55d1be2))))) (q (q (q (q (w 0xcfe19183d30d62 0x73a1aac60b08a1 0x10e4614435981ae 0x36c0338057086e) (w 0xcd408c858f17ea 0x27fc54b86b50466 0x294455489e11346 0xd8a06dc045125e)) (q (w 0x7361ab83e5039a 0x73456388390dc1 0x2a2c186814503c6 0x96419182330f0a) (w 0x1f8c012836b0a52 0x5409b878b1512 0x1dd400a430d950a 0x46e08d84e886c3))) (q (q (w 0xa844588b1b0c1d 0x2be433988190d0a 0xe9c4cb8a4f0646 0x16e41cf875b13e6) (w 0x1c1412c8a85002a 0x125c544878f06db 0x1dac3c782a086df 0x1e14545836f0dbe)) (q (w 0xdac186894d06c2 0x309a1b7ca89004a 0xe7c4cb89f30466 0x172412c83a70e02) (w 0xe0e1d3899686fb 0x2a141b7837d14b5 0x941b5830d129a 0x1ac41c1436f9512)))) (q (q (q (w 0x25345428a8906de 0xb32186c78b061a 0xdb41b042bb8576 0x1abc2a7830d0dd6) (w 0x3043c787e914b6 0xb36542878b1512 0x641c58bad1431 0x14046836d828a)) (q (w 0x296c35782cd129a 0x153c12c878f0fd2 0x1c0c00a8a3d0182 0x2a143c58a890dd6) (w 0x7341b642cd861a 0xe7c1ce894d132e 0x1bac3818a3d0182 0x27cc11c82590d36))) (q (q (w 0x3b244558b1309ee 0x1e2c54482cd150a 0x7362a7878f061a 0x7042ec82a10ed5) (w 0xe9c4cb82170182 0x153c0e6839f13e6 0x26c00640c18f1e 0x3904615400d8ea6)) (q (w 0x2645c181d701ae 0x45c28d87850256 0x286426082710226 0x1f8c00689f31912) (w 0xc8c02b819b0b1a 0x296c24380270046 0x734329891b01a6 0x153c00286a704b2)))))) (q (q (q (q (q (w 0x3044a680150f1e 0x26651e8a810ea6 0x26404885af0f9d 0x25343f1800d13e6) (w 0x1e3c3a980d30182 0x2d2006c1cd002a 0x12342ce87e31cd6 0x73400683a10cc6)) (q (w 0x25343a980150f1e 0x26613d800d8182 0x5204dc3fd0289 0x104c1bf40c19912) (w 0xf426989068227 0x3a247a6403b8076 0xf665786a702aa 0x13ac01e84ff0151))) (q (q (w 0x3a24092861d0df6 0x55423786990516 0xc201eccaf0d4e 0xc6109853d0d7e) (w 0x1d0c0188bed1e99 0x1a0c01e8531027e 0x32bc353846f091a 0x189c3e28aa68063)) (q (w 0x2b745198625122e 0xd5c50c80a71032 0x3940c087c30456 0x65c04e8192807b) (w 0x3fc07788d0813b 0x17e1a9805e814f 0xf941f38f4302b1 0x29c72c829e8153)))) (q (q (q (w 0xf8c0ac80a900c2 0xf940a28bb307ce 0x3be2db8ab28153 0x564213820501b6) (w 0x13943c781fa81b7 0x29c1e8805f11a2 0xf8c5d9806102b2 0x45e1f383e5028a)) (q (w 0x90a01bc255006d 0x92401b80db1be2 0x6d427281cb012e 0x29c02f88d100fa) (w 0x2a408b806102b2 0xf9c1e883570656 0xf940a283e31766 0xf9c0ac853d1e8a))) (q (q (w 0x1e3c0b4403787ca 0x17e1f383e5028a 0x25c03ec2bb0029 0x17c31686f102de) (w 0xf8c03080e907a2 0xf940a2803700ee 0x268201bc3e71766 0x17e4fe8aa71e3e)) (q (w 0x114096878d12ad 0x13f401b40618132 0x17bc308876a806f 0xb841d440778012) (w 0x2a9c3c780a78b6e 0x3d8a054c5d9002a 0x1de40ae84110772 0x20a456e85310bba))))) (q (q (q (q (w 0x2f3411988131032 0x17fc01b83570152 0x54002828b00ee 0x2862054c6df03da) (w 0x1dc2ff80a90dfa 0x1de3c580771ac2 0x29b2054c6150011 0x4dc03b40db8bf2)) (q (w 0x158a074c0450132 0x45e022809901ce 0x84461580a91f41 0x540028137006e) (w 0x264298873d0f16 0x121c01340a9808a 0x163435e80a90cf2 0x1e2c00a8005006e))) (q (q (w 0xb4453340278ca6 0x29444978551004e 0x11404c82cb152e 0x1e2c5598117018e) (w 0x9c073855a804f 0x1e2c55980450132 0x1e3c30280da804f 0x9e01380450132)) (q (w 0x542db82b31f79 0x11404c80270f1e 0x262013c78b1566 0x37da054c04508d2) (w 0xacc0548a670502 0x16dc358823308a6 0x2aa43c780450132 0xdc00a8005004e)))) (q (q (q (w 0x1102054c78b1566 0x1e9c41c8e2918c6 0x78c1b18819158e 0x14bc0a2812f01ae) (w 0x18245f887410a66 0x4dc01b85630abe 0x8cc19180450132 0x36e3c58015000a)) (q (w 0xad408781670f8d 0x1b4421833b0a5a 0x197437484631c3e 0x1904752826d04d2) (w 0x351453380510d1e 0x38a46fb829b1afa 0x206c40c87a715ba 0x2a406d80c706c6))) (q (q (w 0x8cc35885b70752 0xc8c0138aa90f1e 0xd5c559892f14a2 0x11404c8137006e) (w 0x1e2c00a80050516 0xbac20640278f0a 0x108c78b8e5f1ace 0x35f414a8df715ea)) (q (w 0xdc3d3880f15ba 0x1b7c07483170456 0x16dc3ad8699197a 0x11404c83a906ee) (w 0x14145878f004e 0x4dc1ab878b002a 0x2f343fa814480a3 0x264028881906b2))))))))) (q (q (q (q (q (q (q (q (w 0x540748005008a 0x22028c0270f16 0x2f4406385631702 0x32f407482c31fee) (w 0x9c02280990b6e 0x1e2c00a80050f1e 0x3dbc05740a9826e 0x18940e88fce815f)) (q (w 0xaa42688435015e 0x37dc57a826514c2 0x20643d3880f052a 0xea434c80510152) (w 0x8ac09b85b70eb6 0x1b7c7db8ff7062e 0xd5c002828b04b6 0x26465e80e90586))) (q (q (w 0x1e3c3c58015008a 0x58c3e34051804e 0x387c282873709f6 0x359c54a82eb00da) (w 0x108c72f82a70cb6 0x35f418c829515ea 0x203c56e84ff09a2 0x206c40c8a650f4e)) (q (w 0xdc06b8359011a 0x293436f83170456 0x11404c8cbd01d2 0x1ac4495878f004e) (w 0x540028051154e 0x643fa406d8f16 0x2a9c358806d028a 0xc5c01b8051149a)))) (q (q (q (w 0x32f436f800501d2 0x9c02280990f1e 0x60a00cc78b002a 0x18dc3df85610afa) (w 0x200c0ce81a310b6 0x15c0468ceb028a 0x3fdc115803114ca 0x1c3c09f85311f6e)) (q (w 0x647d88009014e 0x9c07483170f1e 0x1e2c00a80050516 0xd5c09b80450132) (w 0x16dc0de82da800b 0x143c7812d197a 0x6bc07281948033 0x3b2013c03706ba))) (q (q (w 0x21cc3408bd1103e 0x640068027066a 0x177c290849e804f 0x6aa018c62b0996) (w 0x174411f8c8f0236 0x26fc2c0848705d2 0x154027803113ea 0x1c414d89e904da)) (q (w 0x8c11581c102d6 0xbfc0488015006e 0xec45682630646 0x17aa018c0e515d2) (w 0x1de43ba8579060e 0x177c0b8849913ea 0x1764340876b1432 0x24400680e50062))))) (q (q (q (q (w 0x546fa80190332 0x2bdc4098ae90b72 0x206440787a71036 0x1e3c3a9839f004e) (w 0x5c43408a188063 0x51401889ed0382 0x9c4098ae90082 0x37d43c7839f0b72)) (q (w 0x9e3a980190332 0x121c08f8523099d 0x2b52018c9bf0b02 0xc44cc85791656) (w 0x2ba413188ad15ee 0x39467d88131036 0x261c0208335028a 0xdc011839f0b72))) (q (q (w 0x26344c88091001a 0x37d41d38027200a 0x1e3c00a80190332 0x38c200cc00503da) (w 0xc600c8027800a 0xed458a82ef0001 0x1fc40f781b90772 0x3fc467d8bc31c82)) (q (w 0x2b04415888b106a 0x20844118ae900aa 0x5c445182310446 0xc8c0e083d50826) (w 0x294453389ff1346 0x8c0068785125e 0x1d4c50c8005006e 0x18142fc8e7c8003)))) (q (q (q (w 0x1a6400083570c6e 0xe9c2dc86790eb6 0x6401880d3073e 0x600a803103fa) (w 0xc42dc82610cf1 0x63c780150002 0x39f2006c5bb0c95 0x663b5837b0c16)) (q (w 0xc64e5828f1455 0x1ab4375812d0f16 0x13e04c8a288083 0x7e2028c0250651) (w 0x1d3c2bb406d8746 0x29e1d18236811b 0x47a038c3ef00e1 0xcf408940a98e9e))) (q (q (w 0x2260448f82815f 0x7206dc005041d 0xdc613401d8b0a 0x3a61a8845481cf) (w 0x19a055c74f0155 0x165456240678b1e 0x43e00283ec81db 0x1e92041c0450105)) (q (w 0x163c2a241138b66 0x47e01283ae822f 0xfa032c59500c9 0x2e64252403f8e9e) (w 0x28e11980a2824b 0x52095c4310029 0x10ac00a412f885a 0x4fe0b98144802b)))))) (q (q (q (q (q (w 0x5120aac16f0289 0x184c0a2415d82ee 0x5a6203814482cf 0x5120b7c4010289) (w 0x1ec0a240ff81fe 0x5c62fe814480f7 0x5120b9c60d0289 0x10240a2417783e6)) (q (w 0x64e20181448307 0x5ea0a2c1b50289 0x604083417b8302 0x6560c081fe820f) (w 0xd820c0c1810c49 0x5dc04b41978e0a 0x288a0bbc637010e 0x121407e41998f92))) (q (q (w 0x123c2408a2a8337 0x6762478ea1090a 0x35743b78d391ee5 0xd8404282708347) (w 0xd240a188c8810b 0x50e1ba840b0e7e 0x6b43c181a31469 0x148c55e88850f56)) (q (w 0x3f451186911456 0x18d428489e7010a 0x29c00780251316 0x198c2468287090a) (w 0x214012853d04ba 0x6ae1d1821f0732 0x1f2451180850fd1 0x9431a8a2f0dd6)))) (q (q (q (w 0x6b6284821f1316 0x6b43c187b91469 0x6ac01283a31712 0x166c66f41ab86ce) (w 0x7ac18a82a705ee 0x209c5688b5f0fd2 0x21fc20f841d0f56 0x161408c80ab110a)) (q (w 0x28ac7c68485033a 0x288c32381130d1a 0x69437586b10f92 0x21450f890f145e) (w 0x262c31a850913ce 0x142c06440ab804a 0x13e438287250c3a 0x201445f829904ca))) (q (q (w 0x1214254885d10ae 0x114c277859700ae 0x288c00383010dbe 0x50c33180f30912) (w 0x280c46480170156 0xd241a283470c6a 0x262c39f83330e82 0xe640d583a306ea)) (q (w 0x21428480250a7a 0x41c0d1861c802f 0x1c04258868d001e 0x12343318025074a) (w 0x122401984ef08fa 0x21429e86630ae6 0xb0c813400f802e 0x1fa43c18a350eda))))) (q (q (q (q (w 0x1bac3e48a2306d2 0x14240128635145e 0x3c0d28017010a 0xdcc1d180251316) (w 0x1f22007c399002e 0xe8c4c581a50c6a 0x9451786eb0a12 0x2ae3c187e8802f)) (q (w 0x357451a80171446 0x37fa00bc085001e 0x17b44f385470fae 0x1fa41cc857d1456) (w 0x9437587010d0e 0x2141d1898b0d62 0x142400b80d9145e 0x262c0d286350332))) (q (q (w 0x9451786eb0746 0x14f405340178a12 0x1e6a079c017010a 0xd942e580070ae2) (w 0x1e1d286790732 0x1a1c4f383111455 0x14f41d180070732 0x21400b800f0a12)) (q (w 0x1e0c079400781e6 0x3c0038d5d146a 0x5143c18170800f 0x3e1e88bb302ba) (w 0x148451585af05d9 0x3bcc4328b5b0bbe 0x2b6440d8af70a9a 0x5fc06f8137001e)))) (q (q (q (w 0x165c51a80071396 0x289c007c9e71446 0x114c277802f0066 0x14f42b984890d3a) (w 0x272c36780bd073a 0x30ec25f4017800e 0x5c14e86c10922 0x1b3c00389cb017a)) (q (w 0x5c1d38942802f 0x272c05e8a350156 0x1e0c0694017800e 0x1c4e580bd146a) (w 0x28424a8a2a8157 0x5c1ce875b13ce 0x1c4e580bd146a 0x288c1d389430d9e))) (q (q (w 0x2f41f880a18156 0x2ae12580071396 0x1922079c00700a5 0x41e09f815d078e) (w 0x114c0178033001d 0x14f43388a390cce 0xbe0798c3a801f 0x121c24c87650e75)) (q (w 0x8c291801d0232 0x3ce19a859701be 0x18fc07984bf1455 0x250c48789e7001e) (w 0xf4406483f1146a 0xe7451180071396 0xe9c05580170d9e 0x95a007c0a1005e))))))) (q (q (q (q (q (q (w 0x1eb426287d50092 0x36b457d84530eca 0x161400e820310ca 0x37c01185650a46) (w 0x5c42ee40f3866a 0x4fe33a83c70227 0x4fc2358113144d 0x14d41e3866e8227)) (q (w 0x3cc51581130e7a 0x41c149839d13ce 0x3a345d983f1001e 0x2841e880c9146a) (w 0x2ac1d38943005e 0x272c48786cf002e 0xb54608400f800e 0x1b4c149875a802f))) (q (q (w 0x383400e8104805f 0x250c4f38a2b01be 0x243c1d3839d199a 0xbc36980071396) (w 0x279a00ec02f1876 0x2c2c60e402f873a 0x2861e881831fc6 0x1bac11c87e516e1)) (q (w 0x1e5413283408157 0x111431f884d0b3a 0x116461186590ca2 0x128c1148b17090a) (w 0x2c4c42c8add16e2 0x21c443d887715d2 0x1dbc2ef8c171b6a 0x11640118a1f0142)))) (q (q (q (w 0x165c06f83350d5e 0x1d4c5a489430026 0x28d4285890f005e 0x288c0078a2f0f06) (w 0x28600389cb003a 0x2842d78c230e21 0x243c0098a2b0156 0x288c35784590b2e)) (q (w 0x2d244a180df003a 0x3c517802f0ea6 0xe4a079c0071396 0x345c29084bf1916) (w 0x28407988a915ee 0x1abc06f85970156 0x250c0098a2b08b2 0x3c51787531692))) (q (q (w 0x1c4e5890f005e 0x1e4a079c01d1446 0x206c0258af70546 0x3f8c30c82dd1026) (w 0x280c1e881830c82 0x28d41d6815b0e22 0x2842d780f30dce 0x4c5158335143e)) (q (w 0x37c2cb80ab121e 0xbc3a98b491286 0x7451184590d5e 0x1c4e5800f145e) (w 0x4e6ca8362801f 0x397c00ec8ab1626 0x272c119876301be 0x3c1d4898b0d62))))) (q (q (q (q (w 0x72017c137000e 0x272c119876301be 0x1c00783a91316 0x1247b3401d826e) (w 0x1cdc262859d06be 0x3d8c323848f0c7e 0x8cc358801d0bd2 0x288c3c1829301be)) (q (w 0x3c4e5898b1c56 0x760178453000e 0x3d8c26a805b0891 0x2bdc56e85e30bd2) (w 0x204c40d881904c6 0x37c11986b10046 0x28ac00985851c56 0xbc230845f003a))) (q (q (w 0x8cc50f890f0752 0x272c3b180df026e 0x4e007898b000e 0x164c0ad81cf02d9) (w 0x43c3b785df187e 0x22ac4548b1315ee 0x18a46d6401d81be 0x206c1318af7024a)) (q (w 0x164c515835f1026 0x1a1c39b873508c2 0x3d8c32f8d670fd2 0x4c51a801d0bd2) (w 0x8cc3588023143e 0x262c7158a2301be 0x4e00389cb001e 0xf74017c1830ed9)))) (q (q (q (w 0x272c51186871456 0x60c5d8404b800e 0x16e06f83dd1b5a 0x12c02d87171a49) (w 0x195c06e87930caa 0x287c48785931a86 0x1bac36f8e2b0d62 0xd7c40d8af7003a)) (q (w 0x28d41d68a03066e 0x8cc06f80130dce 0x3c4c580071396 0x1c143968578803b) (w 0x12e1388361071e 0x12c3b58c251455 0xa4c3f486410752 0x206c4568af7003a))) (q (q (w 0x280c19b835f1026 0x1b7c3738a35075a 0x37c7158a230026 0x8cc3588023026e) (w 0x3c4c580071396 0x39438d8c9e8027 0xf440c187e11422 0x1ac46e5826f02b6)) (q (w 0x152a00ec3350466 0x2b7439a8c21170a 0x206c40c82dd15ee 0xf440c18af901ca) (w 0x288c22c811102b6 0x279c19a801d0fd2 0x272c11986b1073e 0x250c007898b000e)))))) (q (q (q (q (q (w 0x5c4513401d8026 0x2c4c1ad808902e6 0x3dc5118c211156 0x28d437382330366) (w 0x279c39183350d62 0x7400389cb073e 0x4c4a1800f1316 0x7dc0e28e388097)) (q (w 0xe7c1ef89e71c5e 0x250c1198653121e 0x22ac58986e70026 0x1c4e5804b17b2) (w 0x7451a800f1316 0xcd469d80a280b7 0xe7c4e5890f13ce 0x201402d84970113))) (q (q (w 0x22844558ae91626 0x7451a804b17b2 0x262c00389cb0d62 0x760098943001e) (w 0x16d4515404b8f06 0x288c527819f0eb6 0x3324133816a80b7 0x213457b80f5087e)) (q (w 0x111445485b517ca 0x148c6a58f631456 0x281436f85df0e6a 0x121402d876d0ede) (w 0x28d43fe88550946 0x116429f85910a16 0x287c4878a230f06 0x272c11986b10ca6)))) (q (q (q (w 0x250c007898b000e 0x16e1e8801d0026 0x16c00987231285 0x2c4c40280888143) (w 0x1c45088ab15d2 0x125c007898b0d62 0x284009894300b6 0x1b7c3b68a3480b7)) (q (w 0x28402d85e917b2 0x262c00389cb07a2 0x1044129405b801e 0x279c00d8eeb0e0a) (w 0x8cc487869f073e 0x4c4a1800f1316 0x6e00389cb00b6 0x22ac5898af901e9))) (q (q (w 0x1c4e5801b0113 0x4c4a1800f1316 0x3940c1401b80b6 0x1b7c39b876d0392) (w 0x1ac43e98c210cba 0x164404484590466 0x12c51a87231446 0x250c00e805b0036)) (q (w 0x262c00389cb0026 0x3141e54013801e 0x124417382708037 0x1e0c06984bf016a) (w 0x28d4246800f0a7a 0x198c00389cb017a 0x1d0a003c013145e 0x214003400f8036))))) (q (q (q (q (w 0x36c400810e800f 0xb4402740138456 0x854501401b800e 0x13a00ec18302de) (w 0x167a025c00701d6 0x1c02785ff0a62 0x16c21f804a80b7 0x8cc320869b097a)) (q (w 0x16c21f876a8097 0x1c0278ff70b6e 0x22ac589810e8113 0x1a6c0448ec91f6e) (w 0x1c02782330c82 0x98c45682b08113 0x3f44298457064a 0x15c24386771a3e))) (q (q (w 0x16a45118a2b0a16 0x224025857d0b7a 0x1a6c50f890f1286 0x1c02782330c82) (w 0x1f8438b8a108097 0x16c21f876d07a2 0xe7c4f383351b96 0x13c119804b0b82)) (q (w 0x12e320869b000e 0x13a02dc7531691 0x19ea044c0070672 0x16f472940a1832e) (w 0x3b2421f8cbc8147 0x2f1c41288a1009a 0x272c13884111e42 0xe8c34c848713ce)))) (q (q (q (w 0x1d6c3888a2f073a 0x287c48783cf0cd6 0x28ac0518a230b1a 0x13c02d89430272) (w 0x335400e404d800e 0xd3c17e40a387a2 0x209456087dd0146 0x9c42088f211042)) (q (w 0x272c51789e7066a 0x16dc1d18053073a 0x250c09c8a2b009a 0x136003804f00b6) (w 0x1341bb835700f1 0x158c229809280b7 0x17047a080cb0306 0x35da03cc007009e))) (q (q (w 0x127415b8725100e 0xa6c16283b304d6 0x18d4110818102d6 0x1e9c1ab86eb0126) (w 0x2b746a288b1101e 0x1ac41e88af91032 0x10fc07540a38466 0x206456e80790146)) (q (w 0x19ac51183d115f2 0x194c02d89430b82 0x1344c5804b0d1e 0x20b40448007009e) (w 0x12340c2405b86ae 0x28ac2488edd0cc6 0xf3c16885a91446 0x1344c58007009e)))))))) (q (q (q (q (q (w 0x16c139850906ee 0x65c39240798ea6 0x1c02785b70a16 0x142467587ff117e) (w 0x262c35886eb0c6a 0x9cc012804d034a 0x1e4517875300b6 0x3fdc0f28f408147)) (q (w 0x30a40a480c70ac6 0x2ae02b81190b1a 0x14bc588819b102d 0x114c05180ab1456) (w 0x200c5af87dd0cbe 0x13c24b8ceb0ffa 0x69431a8509000e 0x1bac026898b0d62))) (q (q (w 0x9cc0128079145e 0x1a3a051c75300b6 0x1bac0518a231496 0x9431a8079145e) (w 0x13c3a9805b04e6 0x16e026898b000e 0xe64517804b1395 0x13c34785bd182a)) (q (w 0x279c026898b000e 0x19ac21f404b80b6 0x60c7808cbd0b6e 0x8cc04483d10026) (w 0xe7c4a1898b145e 0x12c511805b13ce 0x14c003804f009a 0x16c4f383991396)))) (q (q (q (w 0x12e22985028027 0x13636f843f1cbe 0x14e29782d3058d 0x16dc02dc0131875) (w 0x94a03cc007009e 0xb8c5134089860a 0x1c1404440a382ce 0x1c347804e8113)) (q (w 0xae03a802a8157 0x1d62ef81870321 0x28ac063858d18f9 0x114c03a8e130ac6) (w 0x200c5af87dd0cbe 0x69402b89cd0ffa 0x19e451189e7145e 0x13c3c1868f0732))) (q (q (w 0x1bb42848079000e 0x18d41458013146a 0xac5174075804a 0x1d418086b10732) (w 0xa2c1d28007009e 0x3b7440a8a2a8057 0x288c2848007009e 0xe644f38c3b0122)) (q (w 0x6e015801b0026 0x28bc1cc8dcb13cd 0x6e012802b0036 0x6e00d83a500d9) (w 0xae06581910ac5 0x2d7203acb5d144d 0x17e45ae409185c6 0x21403c8678816b))))) (q (q (q (w 0x316388898a817b 0x32e1198bcf1cbd 0x28d403c87830c65 0x2f423f84e70026) (w 0xcc23b8074817b 0x1e4003804f017a 0x289c3c185f88067 0x1c027803309da)) (q (w 0x1a3a019c013146a 0x1c0278033010a 0x3a407f86308067 0xf447468bb307e2) (w 0x2ae04280aa80eb 0x13c03a80a30ab5 0xcc0428079000e 0x4c00d89cb1d1a))) (q (q (w 0x2440b38a2680eb 0x13c74680750ac6 0x272c03c8013000e 0x13ca03ac0330036) (w 0x157c298856300b6 0x1c027803300f2 0x6c411980c480b7 0x1d400d89cb00f2)) (w 0x4c51a86e7018e 0x2ec2448a2f0d5e 0x214003804f00b6 0x2460558a230066))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136904566120501),(1,1031440325292630162),(2,4362510361),(3,16710803520),(4,119860458881089),(5,959366237305086017),(6,8117526766917120106592),(7,68312204969557683284172978),(8,66498890031614534005981228),(9,16980582464),(10,12819325103),(11,1396163716932059161),(12,76473265935712872613806124),(13,16711589952),(14,93096623014063602691121180),(16,995412627851837494),(17,974901),(18,16711589932),(19,138548666179637),(20,1032474637598514425730978979908),(21,7969952814325564178460),(22,14610253696477514235920),(23,139104058966044),(24,42041176248048134071799014301502906393),(25,16711721024),(26,108312969625746),(27,4362575925),(29,170436516552711),(30,41209840850640996965912200802042486813),(31,513160432589508944064844662421438112931846),(32,626462344051264281965834797101),(33,8117535783462223265888),(34,5704785945),(35,1139456889307177005),(37,1139531116745236549),(38,484604132138249000477880470780459708940329),(39,1736788),(40,12147687468),(41,71637267518375069864337608),(44,9740205143287027277828),(45,16711319616),(46,89464348029142593159110664),(47,41210692709382978252859395870931943460),(48,1139547059394904129),(49,16913465464),(50,76469022734171420083429396),(51,36573843357957120254689305),(54,136901345607720),(56,11068393250537116868637),(57,118211795820646),(58,16710631485),(59,9335011851584909254700),(60,16711884864),(61,79724055724060),(62,846779546229661740),(63,1031445273497247797),(65,2089338278756129714268766478868486),(66,103),(67,120960775757920),(68,12550856815),(69,1121523858886361112),(70,12617996333166656675859),(71,4371109411230946143134964243300705615730688006),(72,16710860864),(73,13134536684180303421485),(74,1139536613565079654),(75,11678236816),(76,14227767361),(77,103916398542876),(78,85837127663780156267462673),(79,118761215754336),(80,13208400238713586335814),(83,9187509989582404632672),(84,11437373174605322534943),(85,16711753792),(86,8449595176344097857591),(87,11437512786194039496742),(88,1017933926604660917),(89,1062975420436734133),(90,986407079945338976),(91,124824616366432827151122451),(92,66498779211523657947078752),(93,117109062541376),(95,138548666343489),(96,1532087),(97,163421989087109479419942584324),(100,139100838166592),(101,267426484283500700389649825833),(102,729666712316706881),(109,10920801283548930973721),(112,8117540284311192903776),(113,7221379649562506696173298448048133),(115,3800322043400073584676),(118,841835801074019975150191583252),(119,9298136411375064252512),(120,125908175724707),(123,88520954478620),(128,117110136283164),(129,933440341150053223256077738025),(132,76473007658781686874243127),(133,1117020815994716263),(135,11364333864018214420505),(138,116561655562312),(139,9334597489634476294169),(141,17614096576439002827719840546276114438),(143,819754649259278380),(144,10256772556582583205911),(145,16913465409),(146,3813588059175486950821527250374838786812223492),(149,12819292319),(150,139098422247448),(151,12819325087),(152,1693419988264329289),(153,299617156656046264375061020697),(154,12214804534),(157,13872496525718638207017),(158,1076465325107781728),(160,66498779274588898083373100),(165,125358553890916),(166,1139510217970024492),(167,1139527816263237676),(169,1139536611148349484),(170,102815008776220),(172,1135023664531472449),(173,1139514066260721708),(175,125358956970084),(176,819747498070695971),(178,2150123604822501335320604474130436),(180,139100905971740),(181,10920940895137379459110),(182,139103052759068),(183,139100906020892),(186,13872496534515737862185),(187,990910676955037724),(188,1139523418283835436),(189,837756402512576541),(190,20771236202649517957442891528949252100),(192,851282596234371101),(193,139100904849436),(196,32519783070739305150512144114379777160194314780676),(197,124825944788752548711850034),(198,8560320693827207323829),(199,841825826218405933858657837069),(200,121510329843740),(201,103915995889692),(202,725166411626971165),(208,299617156656046260526568996889),(209,139100368142364),(211,117661972496470),(212,139100905971756),(215,11363487112521276825641),(219,8117414157133011845148),(223,1031441424938508390),(225,139103052759104),(227,9335119974268909715500),(233,139102516633628),(235,1783450743219552262),(237,7464832938897479922142870482845742),(239,11363577185613537189917),(240,13577880113467385249840),(244,1139531116744802400),(248,6678478025396658380840),(250,16643792960),(256,13872496543862660702233),(257,14362927207),(259,11275534376),(260,13872496543862459277337),(261,136901345738792),(268,12148080680),(269,11363649248705267540013),(274,66498926884554889736880224),(275,130307430424621),(278,10920940890739064381445),(282,9335047908976143106088),(290,125905155678252),(291,990902429678772320),(295,1031448572972048517),(296,100067638714487),(301,1026919682362613805),(303,139102919295072),(305,3383639),(312,190),(313,12080578612),(314,1139532216121688150),(315,1139527816263934048),(316,10847144912193109418018),(318,96218610196582),(319,100616656707686),(321,100616522457190),(322,8781695138456392818790),(324,39216871107039725640821892048790921236),(326,116559507161113),(328,9335034403127479705696),(338,1333121018059104294),(342,460550268974104828933778415641),(348,8707894651363880116268),(350,1387210943368503321),(351,30528587061584315644411924),(352,102266259726381),(353,130307430506541),(359,8117549295911714947156),(362,63),(363,120957017260121),(364,16040452198),(365,9335083945472763830368),(367,1017934476763349170),(370,1121523864859893862),(376,125908175773859),(377,121504357154844),(378,15938473325626191806500),(379,1841997538375368710),(380,139103053766684),(381,11275313192),(382,139102516641820),(385,16913465468),(386,12819325111),(389,124804368728166),(391,118757994004561),(398,139104060285024),(400,732891939054826204498636382225),(406,11879645229),(407,8117540280463371935840),(408,986405426651365472),(415,250083837610012928011340685340),(422,115461003173990),(426,1139536064882180192),(432,238),(437,16711581748),(451,2048704128861886609078791503609881),(454,16979787800),(470,139100771164261),(475,9335047908976948412468),(477,32040076422541273087885342),(508,463926290916220973),(511,139100906020908),(519,540479238646857753),(523,59157542131308132142980326755477463046),(524,11363649242107526488084),(529,7221280614359363798183568682098724),(530,9335043411976606228628),(538,36558191984233262256601242251142922403),(541,5030602147047258538542223476654125),(542,4464566977782614499373),(543,1139541012482883628),(547,11400574282943886172201),(549,108312768168068),(550,14631403719),(551,116009349562500),(552,9335079443521799487584),(561,11953868503918762827780),(562,11953940561512800755716),(564,119861063262405),(568,110511187435616),(573,1076465326785740961),(577,3800484175735438065709),(580,1121522214451314790),(581,179227241021511),(582,15369789542),(583,118210990497894),(584,14362935495),(592,11363577185613537116185),(595,968384432145981542),(597,968389382096076896),(599,8117540280465989607520),(605,1135043460841013357),(609,990910129817288800),(611,2048741273713005791653531503370260),(612,12080128052),(618,973128469113632278444939690020),(620,120407396073604),(628,262470491963644309505084358662),(635,3800484178484351377453),(637,215421515808933400127878594564),(639,119311307448416),(640,114912656949392),(641,1139531116745236676),(649,114912724066400),(650,8117540284864371687520),(655,1576312652513886238),(658,12544200351321898524692),(681,8707894648615906992292),(683,16912449657),(691,1139514621720789050),(694,1139536614571606060),(697,1062977070777532518),(701,1139527813981954144),(708,84116934934568),(718,1044959371652808806),(720,139103590383660),(722,119311441764448),(723,36573843348948271598116889),(726,119311441666144),(728,119311441272928),(731,136903762026592),(732,136903761535072),(733,119311307055200),(735,990909029500002437),(737,136904768659521),(738,119310501748832),(739,1391642524984328214),(748,139104127590444),(749,237698391407338813264566026246),(752,97867407704196),(756,13134568225872584024105),(759,139104127393836),(763,11363577187812694728733),(764,121510733455456),(765,139103053766752),(770,121510330736736),(771,108314177724548),(773,139103053652064),(775,990910679237263456),(782,138554371571757),(784,8032096675049588280127517135863814),(787,13134536690777708732461),(791,128108474212454),(792,117112149655684),(793,120960776274016),(794,3288703017),(795,120960775880800),(796,120960239009888),(797,11476983853),(798,14610114065644726231046),(807,9335043413074439045164),(808,136904835407974),(816,128108473950310),(817,136904835899494),(831,1031442525658071142),(832,139103590375468),(833,1031441426146426982),(834,95668317397088),(836,1121526064956604518),(837,1062975419631042662),(838,70126036357782601903390822),(841,1062977070777794662),(843,118211795796064),(852,8449369985366539518054),(859,1139536614571597868),(865,972895730502123622),(866,1121524407165583400),(869,1071982616738316390),(875,616564265600544713496077836390),(877,1031432078150107238),(881,118211795402848),(890,1031433178601300070),(894,139102986395692),(895,180759195041015678651917811721),(900,1139527815860584492),(903,139102919499930),(904,136903694557286),(906,16644022336),(915,8449581680390569140357),(917,933483262886526918860158042132),(920,484598648585973674126646964185562207395876),(924,13422764104),(930,36573991003988746660323369),(936,138553766740033),(963,299617156656059788919784898580),(968,14351864145614343290884),(970,14499438098204019703812),(973,125908175700070),(974,30829600855720030204313616),(975,121510330146912),(977,299612925305010673274476331028),(979,3481897),(980,3514653),(981,3547417),(984,982954919705807997295122317321),(985,3318025),(986,139103052496924),(987,1031439775671165030),(992,1139541013222342803),(993,136351723749416),(995,129660319644891343849947155),(996,267425576998862690459324809241),(998,15938536383717355175986),(1000,3252503),(1001,13134536690777708666921),(1006,3514649),(1007,1139547059998621792),(1012,136902687375456),(1015,136347495350312),(1026,3547433),(1028,11363577191111095255069),(1029,3416365),(1031,3481901),(1032,3547437),(1035,76472970778817538450587744),(1038,136904768659609),(1044,3383611),(1049,119860459012136),(1059,3252549),(1071,13208337187768711438383),(1077,14462679743887837822992),(1081,102266795630643),(1106,3449189),(1110,3383655),(1112,3481969),(1123,1387141124380270633),(1124,89070240825408),(1133,31132238197548901095252000),(1145,1396149973036736534),(1153,990909029164671124),(1163,138555109081153),(1164,972895730300870809),(1172,2287666511357753344020),(1239,777520038636113977860575043625),(1254,89464237222574612355031048),(1283,32644797613773472068378665),(1288,32644797613770723155132457),(1292,12483231802),(1299,14631403584),(1319,1049464070926041191),(1323,136354073247864),(1334,138553096503420),(1376,3416373),(1379,3449141),(1382,105015844192401),(1383,860289795624386721),(1384,3416405),(1388,1387141674270367764),(1390,3481957),(1393,212522434562944746281378621978594027842483066687766532),(1396,3383607),(1399,124259512311955),(1402,90673421260580225223573545),(1403,3514709),(1404,11363649245956488470569),(1417,3547445),(1422,990912328639176863),(1428,983017480915942727563469889542),(1438,75263602228335191608819848),(1445,92919001186356),(1447,4464580490782332067860),(1455,3416421),(1464,1387138925356941332),(1468,96716463916148333144834080),(1469,3088681),(1470,88521357598816),(1472,16980222149),(1480,36558151411985504444145716676734132260),(1487,36875853429415544432795684),(1500,26296534919090384597655577),(1505,96716463911642534359990304),(1517,1387144423317872676),(1519,8338730053320861573163),(1520,139103053717568),(1523,8560320698775009304709),(1530,36573843362459620236214308),(1548,250090185208498722006635028500),(1552,13134568224771998818340),(1557,217899512208696292325005139988),(1572,9298280537558256238664),(1574,959355791340642368),(1583,217895582757101217208311382024),(1602,36574359961388218787110948),(1603,36573843421020160629440532),(1612,1026913077574344741),(1625,972895730301067417),(1628,881506399244266231986502672420),(1630,139104060350560),(1646,9335119980317432512564),(1650,742796666782169733297973993489),(1653,10920801280799883427865),(1667,59155351866307656331000883736912609316),(1674,107598382910851810972770345),(1676,16980344941),(1680,1139531116745236628),(1692,16980222140),(1698,1603340298196131876),(1709,74960337607122626161082516),(1715,13134568226422339739683),(1720,84628054184644544429195281),(1736,12544348970109601751108),(1744,13134563722822712401961),(1746,124259512262803),(1778,1042421682784182024677563334681),(1784,990910679572963476),(1787,10920801290145732263961),(1788,2048741269480400219812491260272662),(1790,881516070503235680685217390612),(1801,990910679707459780),(1803,13171304057792448725017),(1838,10920936398135492943908),(1839,107598382910851808959569961),(1846,36573991008492346287743012),(1849,1523770),(1850,11363577191111229612061),(1853,36573843380488864300179485),(1854,981896881436541108),(1856,120960977117331),(1860,9335169524312118607992),(1867,109413689352324),(1874,1603340847884836900),(1882,11275280424),(1888,16643981409),(1892,1603338098971156525),(1905,2398342472200383283220),(1916,8449599694786998206597),(1917,102762089264516544363667481),(1918,6247281772059056059876542721105940),(1923,16644022392),(1929,12544330956260780974100),(1932,2031741),(1947,139104060137653),(1948,139102986395829),(1951,76171514105143635567362132),(1961,16912425024),(1966,1139547057784029280),(1969,13134568224772870971428),(1976,842271546609270838),(1979,990910679573217413),(1989,1603340847951945795),(2005,119860459274312),(2011,139102516641888),(2014,125908712857797),(2028,13135149190224514818089),(2030,130307430383661),(2032,12544240881519320178708),(2040,1387155418501259283),(2043,139103053717600),(2066,14631403698),(2071,299614134341569300789794873380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x46456c82650b8d 0x19444a189e70b3a 0x6c4e583a7073a 0x16c0638075010a) (w 0x1244515855b0e7a 0x13c04885df1c26 0x2ac0198079000e 0xc940dd879c8147)) (q (w 0xa5c62f81490626 0x15c675858d06ee 0x384c51589430752 0x1e9c40d87dd0bbe) (w 0x2ac51186af1ace 0x206456e8f630e6e 0x1d403c809106c6 0x4c51a86e7018e))) (q (q (w 0x272c051898b0466 0x2ec2448a2f0036 0x214003804f00b6 0x55c31b40078066) (w 0x177c3c180070037 0x28d403c805b0122 0xaa421a40078026 0xb6c31a825b058a)) (q (w 0xa0c1a68531087e 0x15ec36f85bf1192 0x13c5118cbd1fee 0x28d42be85830b16) (w 0x235c3bf87570f12 0xd8c40c8ac1101e 0x1aec01183570516 0x1e42009c0071466)))) (q (q (q (w 0x23844218b131fe2 0x1e1c3ab84e108ca 0x13c2918583169e 0x287c4878a230d06) (w 0x28bc0038a330046 0x17642a9879a8067 0x1c38a405b8d6e 0x177c144804e80eb)) (q (w 0x28d435b85d900b6 0xccc19b8a0300ea 0x1d5c4708b1306ba 0x28bc24680330b16) (w 0x8cc11582310446 0x1aec0118013043e 0x13a009c0071466 0x235c65e80338276))) (q (q (w 0xcdc1ae8ac10f12 0x1a2c51186811406 0x87c0038a330bb2 0x3d4c1198a2f0456) (w 0x288a02dc0071466 0x15d4361852f0066 0x2b0446b87570afa 0x28ac094805b06c6)) (q (w 0x28cc35d80230026 0x4344944013800e 0x288c13886c30822 0x235c2c1813b1456) (w 0x1c5198ad91582 0x2f7c16240338afa 0x3264398873d0e82 0x96c1328563189a))))) (q (q (q (q (w 0x13415284530c6a 0x1b7c0848a2f1cbe 0x13c7fb8cbd1f6e 0x28d43ab857d0066) (w 0x1e9c4078add11ae 0x2064560877f0f12 0xa2c00989e715b2 0x28cc35d802306ae)) (q (w 0x2e045134013800e 0x31c6908ff70ac6 0x28cc7a985bb0026 0x60c2b64033800e) (w 0x136119822b145e 0x1c51987890065 0x16e00381f48067 0x1dc436f82d7205d))) (q (q (w 0x5b40038a330306 0x280c03f8a2f087a 0x13416b8bf5066e 0x3dc3bf8a3502da) (w 0xcc02780e500b6 0x1c51986bb0026 0xa2c00383570762 0xffc161876a8027)) (q (w 0x28ba019c5fb04be 0x1363ab86ad00fe 0x28bc11c83ff0c9d 0xce79c89cb0066) (w 0x26203cc009144d 0x4c4c5407f808a 0x2b1c4528cb88027 0x28e0b7876e8123)))) (q (q (q (w 0x28d2055c5a500a5 0x93c22740bb800a 0x2dec4e640bd8a6e 0x15ca02bc0570412) (w 0x1426440c58c3a 0x1e2c3c780ee81a7 0x1dba06ec045009e 0x9409140e98352)) (q (w 0x3a606980e901a6 0x3ae207831f1771 0x3ddc06e8fdd0ed5 0x240c23b8ef90e82) (w 0xd1c1a480cd0016 0x114027813701a6 0x1e7a005c0e90f0a 0x334022804f0f1e))) (q (q (w 0x2c09b83470692 0x16c448c400b81a6 0x26c0aa83ca819b 0x34e417c815e81bb) (w 0x1e2c55340e98ede 0x372079c02501df 0xe9407740dd825e 0x2aa40b482fc81df)) (q (w 0x3be077814b0f0a 0x205c05c84b50c71 0x14bc37186971fee 0x27e45dc8a908173) (w 0x16dc1cc8a150172 0x254c0a582770b86 0x1e3c3c283a51552 0x3bc3c58aa7063e)))))) (q (q (q (q (q (w 0x4ca077ca2f01e6 0x60c07440f38046 0x57c00d833081d3 0x16e47fb8cbd0bde) (w 0x28bc0028953154e 0x114207ac0ef13b6 0xffc37e80fd9a72 0x3f607e876e81ff)) (q (w 0x2de40ec83550c6d 0x2b1c41c80ff142a 0xc8c07a80991cea 0xe7c2dc899d13f2) (w 0x144a98037074e 0x28bc07480ef13b6 0x1e2c517878f154e 0x2df40bd4099945e))) (q (q (w 0x3842b140e98c6e 0xc22070c4ef09d6 0x183c342801505b2 0x3f7416284eb0552) (w 0x9941aa876b0dbe 0x20643d3880f02d6 0xc7c01b81af01ce 0x3264196899d0b72)) (q (w 0x22c34c8099074e 0x2a9c1cf89f9066a 0x1d8c517800512a6 0x3f7200ac0ef13b6) (w 0x3fdc65e80e181c2 0x176c0c080fc81eb 0xa6c5bc80550376 0x298420989af11e6)))) (q (q (q (w 0x2ba441487a71072 0x206456387e9142a 0x6bc07380151026 0x326434c89f9066a) (w 0xe9c045839f133a 0x254c01b8927154e 0x1d8c07789db000a 0x565178099063e)) (q (w 0x5b402ac0f7048d 0x28bc3c580148117 0x563a88a2f0f1e 0x28ba04cc1910c6d) (w 0x16e431b4015802a 0x3f616c868481df 0x2662dc80f70131 0x3fe7838785000d))) (q (q (w 0x1c51941058efe 0x4360c1876e820f 0xe7c532411182da 0x1ec17981b68227) (w 0x1f406e80c7012e 0x2c4c50c83630136 0x32c4558333066e 0x1ac411984591842)) (q (w 0x1f60888a6680f7 0xbcc3b880ef1565 0xdc03e807b0dbe 0x1ee07b805104e6) (w 0x16e403ec2f30c6d 0x3dc03d81831566 0x171403e407b802a 0x2aca03dc0f700f6))))) (q (q (q (q (w 0x13c0c88099021a 0x1ee082810700f6 0x41403d81111345 0x1f61cf89fe80f7) (w 0x6dc0b780999566 0xd8c5ed80c71432 0xdc1178b130436 0xcfc0518a188137)) (q (w 0x22ac3138f8b14ce 0x203416480690136 0xc5c11786eb0122 0x1a607b82f3006e) (w 0x5b404dc1690edd 0x9cc1d28ab301bb 0x2c4c10d807c81df 0xbcc07b863680fb))) (q (q (w 0x5407780690b8a 0x436358801480d3 0x2acc03e86eb05e9 0xcdc065407d845e) (w 0x32f40e986df1432 0x16ec015845300fa 0x1ec0868069009e 0x4140778037002a)) (q (w 0x89c3b54069820e 0x26840b685b90c1e 0x3dc03d80691346 0x60c0ad4069820a) (w 0x1a43c58a3500f7 0x60c7db407d820a 0x416082855681df 0x22c511412f80d2)))) (q (q (q (w 0x543758023190a 0x4ce0b6809b1396 0x4e600a822f0f16 0x22ac4e58b130039) (w 0x3edc229865f0f16 0x13c37585bb0056 0x4bc0b6809b0272 0x1f411780690d6a)) (q (w 0x760348eb5002a 0x2992015c0bf020d 0x1ac4191865f1c2e 0x12ec27f821f08a6) (w 0x446ad814112ae 0x41c0808193004a 0x54015804f0322 0x4401382728023))) (q (q (w 0x141394011820e 0x5b4096809b004f 0x74083801100d3 0x1f651a877f0023) (w 0x8cc05fce6d0341 0x272c36f804f0046 0x45c04d87711f6e 0x250c03e816d0306)) (q (w 0x5400886b5003a 0x4be096895880fb 0x46008878b00f9 0x20146758e5d1891) (w 0x27fc229865f1156 0x1bac08083990ac6 0x1d6c002810d04e6 0x2acc09781910b6e))))))) (q (q (q (q (q (q (w 0xc5c03480ff02b2 0x44117801d020e 0x3fe3bf807d802a 0x9c42d6830702ed) (w 0xc402b83611446 0x18d44e586eb0046 0x3fc51a816d0136 0x1ad4008801d1286)) (q (w 0x1f2008c01500fa 0x7410380110f16 0x18dc09e82708023 0x1b7c77e401d86c2) (w 0x5d4470872b1626 0x7203ec2330d6a 0x3946438a230b8a 0x70c11981070d6a))) (q (q (w 0x3394016872481ff 0x2ca42c5863500e2 0x2c4c515843f0112 0x14bc2988e7313ce) (w 0x2e4419b83351156 0x20343208a110bd2 0x244009902f117e 0x32f47db86df07a2)) (q (w 0x70c07f804f0b76 0x41c35a8a1f121e 0x1d451a89cb0466 0x1c62cc807c805b) (w 0xf4408784470025 0x13c65e8fb70dbe 0xb409680d700e2 0x272c1198075146a)))) (q (q (q (w 0x21c0ca402d820e 0x2940ed40718c6e 0x1ebc45b80590102 0x1794068852480fb) (w 0x7c03e84d50f2a 0xa6c6d0865f1ace 0x20145688b5f1162 0x1d1447088d711ba)) (q (w 0x1d1c2c18757190a 0x7e375822f0d6a 0x28ac2d881c30039 0x243c09b801f00fb) (w 0x53431a8107143e 0x13544358724803f 0x2d7c45881031ae2 0x235c46e803f0f56))) (q (q (w 0x2d3c10085e511c2 0x39b43a287c90e8e 0x3643d1845f0dd6 0xfe2cc822f0d6a) (w 0x15e40e181d500e1 0x28ac24785ad04e2 0x1f243a28a23007e 0x243c00f812d0b32)) (q (w 0x18d41178107143e 0x3200fc14d0dd6 0x3fdc2dd80fb084a 0x188201fc01f009e) (w 0x1cd42318125108e 0x197c2118d670556 0xb141168d151b42 0x20444028b5f19ca))))) (q (q (q (q (w 0x235447088d704c6 0x1d1c2c780570eae 0x287c4878a2b0876 0x8bc08386b5000e) (w 0x14a02bc0150dd6 0x1a5c2d284c3095e 0x159c01f812d00ae 0x32f47fb8fb707a2)) (q (w 0x53431a801f009e 0x440168075146a 0x394263401f802a 0xb61398a9514ca) (w 0x297413a8d191841 0xe7c4fa80830fd2 0xdc54b8a95123e 0x71c00c403f8466))) (q (q (w 0x9c423d863680af 0x15c2fd86fd06c2 0x1044047405794ce 0x29b42e7827109aa) (w 0xdc4ff83350152 0x1c6191803b0466 0x62404e811b0f8d 0x21cc5cf81650ec2)) (q (w 0x58413683ad1ce6 0x1c43f486410bd2 0x114c2218b3d0a26 0xdc0718dfd0a96) (w 0x206c57b87a901ca 0x204c574803b0a46 0x1740248add1a8a 0x20643d38323052a)))) (q (q (q (w 0x15ba038c2331012 0x23c1dd848b06f2 0x20c19a80a9109a 0x8c52889ff09aa) (w 0xc8c01d8523006e 0x1daa040c2331a8a 0x17c404087e91fb2 0x2ba403885df0bca)) (q (w 0x3f8456e881304c6 0xa5440d8af701ca 0x202440c87a70646 0x15c1d580718466) (w 0x39456e803f1fc2 0x202440c881b15ee 0x25a02bc2730466 0x9c423882d90256))) (q (q (w 0x42c683408186c2 0x12404086410406 0x44c1cf832300ba 0x2b7401f8fe100ae) (w 0x39408688190f4e 0x8cc404881b15ee 0x7c0088273002a 0x33943d881d68093)) (q (w 0xcd4054826b0196 0x1144f680578dd6 0x203c4098ae9006e 0x206c57b80e51fc2) (w 0xc5c02e8039052a 0x8cc40488190f4e 0x1c402b89fc8103 0x2ba401b80450102)))))) (q (q (q (q (q (w 0x3947f0880f1026 0xe414a881b15ee 0x20643d3831700ba 0x16201cc2331012) (w 0x9e423087f70f66 0x33946b38e5f05d6 0xddc76486eb15ea 0xc5c02e82950072)) (q (w 0x203c01b80450092 0x1e9c56e803f1fc2 0x2bdc072810d1032 0x5411988091036) (w 0xe600f801104e6 0x15f42dc85c50059 0x5413980370072 0x2022016c01f0022))) (q (q (w 0x1e2c01640398466 0xb600f804f0f0a 0x152c01fc5df0039 0x116432e80498e6a) (w 0x206c57b80e50b62 0xe440c8add0466 0x182c2fd8faa80af 0x16c402b8a67003a)) (q (w 0x1d6c02f405784e6 0x49c06684b50d86 0xc1c3428097013e 0x16c41b082710822) (w 0x16623880150466 0x1b0c24286410141 0x17e2d881291966 0x15c02f832300b1)))) (q (q (q (w 0xe40868813115a 0x4400a82730046 0xb43c2878b003e 0x7a016c04f003e) (w 0x16040c740398f0a 0x15e22c8523057e 0xc1c3928685061d 0x16c41b082710e0a)) (q (w 0x22fc1648057152a 0x22a4452881115ee 0x1bac11787d31156 0x1662898fdc80af) (w 0x1a1404b87df065d 0x7202fc5c505b2 0x29942e280718fbe 0xc5c1f4810d00ae))) (q (q (w 0x7c00880511566 0xb41d28015009e 0xb600f878b0072 0x4bc09687810055) (w 0x13c016802b808a 0x126c2b7402d803e 0x2dc0b1851f011a 0x33c295811d1136)) (q (w 0xa5413586ff05ee 0xcd4119802300ba 0x3cfc02bc0a904c6 0x299c1908a6d0c0a) (w 0x14f45598a510fd2 0x204c574803b066a 0x2be440c87a706ee 0x17bc812405d806e))))) (q (q (q (q (w 0x1747fb8cbd1be2 0x39c19185bb0662 0x15c54b40818466 0x54453386e30642) (w 0xc8c5598a510fd2 0x8cc07383350d62 0x2ba401d88190f4e 0xddc01b8af91026)) (q (w 0x32c02582908077 0xec65e86df0bde 0x1ac401b85bb0102 0x3fdc02e404b866a) (w 0xc8c2dd83310ac6 0x32c229823301ce 0xdc19a804b0dd6 0x87431840578d62))) (q (q (w 0xec7fb855b0e82 0x18fc229805701f2 0xb1468a80cb0552 0x994025825b0dd6) (w 0x1e9c4078add052a 0x16ec57c83351032 0x8cc01b83230d62 0x32a01dc01504e6)) (q (w 0xa4419b850308a6 0x16ec0a785ef1ce6 0xa42025ccbd0dbe 0x16ec2b180579702) (w 0x8742f0405d9fee 0xa5476482650616 0x106440c87a715ba 0x17406380f91ee2)))) (q (q (q (w 0xb0c57a825b0552 0x244406804b0302 0x3edc2bd8cbd0dbe 0xdc119803b0132) (w 0xb401c801104e6 0x7c19180150d62 0x3fdc02b800c8077 0xe9407d8ab30662)) (q (w 0x3601680390076 0x3401dc78b003d 0x1e14069812e801b 0x11a430285628097) (w 0x2627f80b50012 0x11043f48de51071 0x1bac18b822f140e 0x1762c68df880af))) (q (q (w 0x9dc4ff82d500ad 0x15c05c8a5c8103 0x542098bb9070e 0xfa418b812f03c6) (w 0x158a02bc5b70eb6 0x3edc7ee83711702 0x15c01089ff197a 0x22010c5b70fd2)) (q (w 0x293c4ff8fb706e2 0x20450c802111b6 0xfa40f185b70eb6 0x12c01c812f023e) (w 0x44016800d002a 0x10c54a4009803e 0x9dc50c8bb911b6 0x78c55989fd1fee)))))))) (q (q (q (q (q (q (q (w 0x4bc08f8009062e 0x34008804b0072 0x2aca004c01f005a 0x13ea010c0250e12) (w 0x35467282c5055e 0x1ff420a8c2b1016 0x37dc1c3858d00ba 0xfa418b822f03c6)) (q (w 0x13fc16740578dd6 0x10c54a805714ca 0xe64526853d002a 0xb0c13b8a191fee) (w 0xe645598085197a 0x12c0048021025e 0x7c0068039005a 0x8d2004c03b0022))) (q (q (w 0x361ff86fd02f2 0x2bdc22c80490cb1 0x2b6440c8add1036 0x117c01f8ae2803f) (w 0x3a940b08659047a 0xc9c00f86c50c82 0x23f44c68bc30e3e 0x1ea42dc875b0d32)) (q (w 0x20e440c8add1036 0x3473980af158e 0x2b644098ae90046 0xe7c4c380e5006e) (w 0x82c1b580051272 0x1b7c0f48018805b 0x82c1b586c5003e 0x1d6c34c839f130e)))) (q (q (q (w 0x17c46fe40398b72 0x1f340c5876109d2 0x217c31e87d10242 0x79c0ee80390c82) (w 0x39cc771802d03b2 0x22b457b8add001a 0x204c40d88191626 0x1d6c56c83350d32)) (q (w 0x1e144d1839f130e 0x23f44c6801101ca 0x16e401b80150046 0x82c1b580051272) (w 0x3482006c0091316 0x32f42f788330036 0x13c3c289a31fee 0x1449c85b9001a))) (q (q (w 0x244c5820b06d6 0x3475a89a0801b 0x2417d400d8012 0x1a6400f86c48037) (w 0x3944c3875b09ee 0x7c41b5839f0b72 0x1bac4c583e91342 0x1e2c1468939009e)) (q (w 0x54004898b0022 0x16ec0704011801a 0x8644c280051272 0x268c0088ff7197a) (w 0x244c5800d0036 0x41c3a485888013 0x4616a8066801b 0x2dc42fb80331ce5))))) (q (q (q (q (w 0x1d5c2ef88e11626 0x5435685831cf6 0x272c0728023020e 0x1f403a8a35029a) (w 0x162403a8a3500f6 0x56a00dc0090516 0x2c4c03d82bd07fe 0x250c2cc875711c2)) (q (w 0x54356804f0036 0x5344e58023020e 0x3a200dc075146a 0x7e7fb85bb0af6) (w 0x7c4a181170559 0x32f40a7843f0e1e 0x54356801b01de 0x5344e58023020e))) (q (q (w 0x272a00dc075146a 0x4cc0b682390136 0xb600d8107002a 0x235c5688b5f082d) (w 0x89c31940338262 0x288c2e281c30ed6 0x28d4375802d0066 0x41c50f890f00ea)) (q (w 0xa2c006801b002a 0x28d2006c04f0012 0x342dd807501ea 0x8ec0be400d8036) (w 0x321407680290cb2 0x1acc2cc86f31b22 0x235c5af8ad108b2 0x36406e40298412)))) (q (q (q (w 0x24c4e5402d80ca 0x2d7c0148a35005a 0x243c22c820911ae 0x1d451a4029820e) (w 0x18da019c0dd005b 0xc1c0e18f39159e 0xe62d6836104e2 0x7643b580590c71)) (q (w 0x4645a781470bbe 0xa451180391456 0x6c2cc88e10f56 0x1ab44f387490402) (w 0x344a180d9020e 0x8e42504029802a 0x272c01480328073 0x8044708b130072))) (q (q (w 0x54027802d0d5a 0x1d2400689430036 0x14a014c10713ce 0x1041fc85a500e6) (w 0x74c04d8a031396 0x41c00a802d197a 0xce0c8800d0036 0x28ac2b3833d0021)) (q (w 0x250c00d80ab0062 0x3edc7fb89e7001a 0x1ab40148cbd0dbe 0x460838015005a) (w 0x13fc7fb853d059d 0xb465e82c30022 0x2fa008c0290036 0x1ab44e580230472)))))) (q (q (q (q (q (w 0xb40b6809b0dd6 0x41c00a804f0b32 0xcc00689430036 0x250c1ca80308053) (w 0x169c1ca89ca8063 0x1ab413883051406 0x41c0048015009e 0xa4008800d1286)) (q (w 0x1ab436f80308053 0x14a018c107002a 0xb0c01885a5059e 0x14f40168ff7197a) (w 0x3400d80090052 0xe9c3e1400d8022 0x1e1409740118516 0xa6015804e8037))) (q (q (w 0x2400683a70245 0xac014800c8057 0xae3c2800c8053 0x2401583a71565) (w 0x2df43ef86368057 0x17141d3836100be 0x2a5460c8a65010a 0xe9c4fe80e5006e)) (q (w 0x44088805104e6 0x1c2008c045025a 0xe9c008802d8b62 0x543c58045025a) (w 0x24014800d009e 0xc6045812c8023 0xbac106811d0185 0x9c4208837f0702)))) (q (q (q (w 0x2994018806f00d6 0x2a416282c90c4e 0x2064574880f15ba 0x8e410d83351026) (w 0x543758045006e 0x1d3c4958a4d063e 0x27f40088a951696 0x4b41d3828b0f86)) (q (w 0xa4006804f008a 0x4b41d3802d0012 0xa4006804f008a 0x1e2c00640118012) (w 0x1400d40118022 0x8200dc02b001a 0x3400d82730f0a 0xe7449f401b8022))) (q (q (w 0x16dc388402992ae 0xdc19a80630906 0xa2c0368916805b 0x54015802d04e6) (w 0x2400680110036 0x9cc03687ee802b 0xac00a8029000a 0x5600680090516)) (q (w 0x1dc148801f0e1d 0x840a785ef04e6 0x6e65e876301de 0x547fb85bb0039) (w 0x9dc50c401d8022 0x1a4002827301d6 0x24145801d025a 0x3400880150036))))) (q (q (q (q (w 0x1b4013812c8023 0x5400887ef074e 0x1e2c00680090516 0x5ec2ee4009801a) (w 0x17e429880b51d02 0x2a2401e8a64801b 0x1ed43b9401184e6 0x1e3c02d8008802b)) (q (w 0x11d406240098012 0x1234330824d0ce2 0x14c416f401b8012 0x3c64181401d8bf2) (w 0x861268008803f 0x22013c66d0011 0x1bdc004402988ea 0xb612080088057))) (q (q (w 0x22018c6710011 0x3374004403397ce 0xe63548008806f 0x2201dce890011) (w 0x1c9c004403d9f7a 0xe0018008807f 0x22020c4890011 0x198c00440438db6)) (q (w 0x12e34480088093 0x22028c67f0011 0x1a2c00440538c5e 0x166349800880af) (w 0x2202ec48d0011 0x1b2c004405f8dea 0x19e330800880cb 0x22034c0950011)))) (q (q (q (w 0x634004406b849e 0x1be084800880db 0x22038c0b30011 0xbc400440738f36) (w 0x1de3e0800880eb 0x2203dc0a70011 0x914004407d8ada 0x20e34080088103)) (q (w 0x22043c5a10011 0x1764004408982a6 0x23607880088117 0x22047c1bf0011) (w 0x40044091815a 0x24e15c80088003 0x2204ac2db0011 0x2f400440978f6e))) (q (q (w 0x266046844a8013 0x10402580290c39 0x9400d86d7004a 0xdac1cc804900ba) (w 0x14519401b803e 0x6c3bf802592ae 0x1c000836a8053 0xa63b180288003)) (q (w 0x6a020c06f13cd 0x6e01489590176 0xf42988da50131 0x19c01980210086) (w 0x2c4e5402180ba 0x7665e8037003a 0x1e247db878b0081 0xec65e40338036))))))) (q (q (q (q (q (q (w 0x2c03985310f1e 0xcc55989571466 0x1c404b400b8052 0xce01590248053) (w 0x7465e83430162 0xec014401d80ba 0x743c482730162 0x2c00d838d00ba)) (q (w 0x11c5f0807c803b 0x23c29e801307a2 0x6c1c6801d000a 0x23434640058016) (w 0xe643ad82e500da 0x1402480010042 0x17e431b400580ba 0x1d401f84d88017))) (q (q (w 0x4a00dc53115de 0x9f4032401d8f16 0xa63c48ec08043 0x6c5be800d01ed) (w 0x2e2dd80950016 0x7c002805d0f12 0x1402e800b1d82 0x12440e400b803e)) (q (w 0x82002c0050016 0x14d4039400b85b2 0x123c00484aa801b 0x5a004c4a700ba) (w 0xac18e401795d2 0x7e0b680a28037 0x69a010c78b1395 0x18da00bc12d002e)))) (q (q (q (w 0x204c00b868504ea 0x224027801f03be 0xae0058005066a 0x1e2c78985df0099) (w 0x5c2e2802b0b06 0x206c5608af711ae 0xcd407281df1026 0x224002804f0042)) (q (w 0x94409a8009003e 0x13c09887388013 0x2c4c0ef8134802f 0x24010801711c2) (w 0x224002804f04a2 0xb40214009803e 0x140403584b909b2 0x2c7431c86370a72))) (q (q (w 0x2b345678e7d0bf6 0x2c00482710866 0x72004c01b00ba 0x7c005c02107de) (w 0x6200bc0090106 0x66045876b0bf6 0xf44009805500c1 0x84005816d0ede)) (q (w 0x41400280090032 0x3dc31c402b8052 0x1dbc1e8801300c2 0xb6014800502da) (w 0xb40c0878b0191 0x6401585010042 0x2400b8271159a 0x2601481050036))))) (q (q (q (q (w 0xd1479c85fb0065 0x666d28076802f 0x24400bc0171e6d 0xae00d89e7144e) (w 0x17ec31b80fd06c1 0x243c5802a805b 0x18c004c029020a 0xb407b82248057)) (q (w 0x9c4030803b159a 0x5b400f876b1466 0xac00d8009000a 0x9413940378052) (w 0xb452b403d8012 0xac00d80090b8a 0x1a642ce403f8052 0x22c41bf872504ca))) (q (q (w 0x39d4409881915d2 0x18e42838a33063e 0x1c1416c84910d0a 0x16c436f808b0822) (w 0xb43b5827106c2 0x14544805d0bf6 0x8c01b80290056 0x244fe8273066a)) (q (w 0x2452b803d007e 0xde014802b0036 0xb6428086850c71 0x17ec1388361159a) (w 0x255c01f8a570036 0xdc00b8a33008a 0x24544802b0036 0xa12004c0050052)))) (q (q (q (w 0x3a5a00bc05d05b2 0xa3449c402980d6 0xbe045802e8057 0x3c1e4863b00a1) (w 0x1741a5830502de 0xe410e400f800a 0xb040398539089e 0x17c0358029089a)) (q (w 0x280c1ed801304fe 0x1a40178017001e 0x414004805d00a6 0x22c0c18014801f) (w 0xe24006844c802b 0x12443c482710036 0x5406d898b00be 0x45409888e1100a))) (q (q (w 0xe34002804f001e 0x3e0118009020a 0xd4039853900f1 0x15c04986070102) (w 0x14c02e808b00b2 0x3040c0401580d2 0x2400a87890192 0x41403089cb001e)) (q (w 0x87c0214015800a 0x1bf41f7801301e6 0x1e1c77d84530bbe 0x2b441a580730a42) (w 0x4c42d388d71406 0x3c00a81150d72 0x272c2cc80df0046 0x24030838d009e)))))) (q (q (q (q (w 0x1daa007c005020a 0x272c3c6801b076e 0xf4400e40138116 0x4140098087002b) (w 0x4e004800f0736 0x1e240b680150edd 0x3c1cd81050042 0xe6c009800b0012)) (q (w 0x68a005c009001e 0x414005838d00fe 0x240058397000a 0xe3403f805a801f) (w 0x4140048397000a 0x6400140138016 0x15e2001c0270062 0x123c13885ad0722))) (q (q (w 0x1e1c3a381a700a2 0xac2cc80d90d76 0xe5c002804f071a 0x3c009800308a6) (w 0x25c290805d00a6 0x240058395020a 0x173428a86328007 0xd0c3b58033001a)) (q (w 0x1400480030036 0x70c3c481050016 0x1e24002838d00fe 0x240058397020a) (w 0x3b02005c0630007 0x1f7c3b5400d8006 0x2c001808b001a 0x1dac016803a801f)))) (q (q (q (w 0x9cc0b680250b8a 0x4e006800b0006 0x9c47ae83050301 0x2c00180090026) (w 0x782009c00d001e 0x20641b086391162 0x1dac50c86df118e 0x5b401280f7003e)) (q (w 0x4200ac31b04e6 0x299435e80150182 0x2c007800d0026 0x2400187c3000a) (w 0x1141cb89568017 0xc544800b1466 0x1ea001c0050012 0x1e3c0018001000a))) (w 0x428003000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h63 h64 h92 h96 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z807 u96 96),(R Z4049 u63 63),(R Z807 u96 96),(R Z807 u96 96)⟩,Z1536,Z2362⟩,⟨⟨(R u7 Z305 7),Z3721,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z956,Z4132,Z956,Z956⟩,Z1762,Z2618⟩,⟨⟨Z485,Z3901,Z485,Z485⟩,(R u71 Z1171 71),(R u101 (R u71 Z1988 71) 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z652,(R Z3979 u63 63),Z652,Z652⟩,(R Z1364 u28 28),Z2225,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z865,(R Z4066 u96 96),Z865,Z865⟩,(R Z1577 u63 63),Z2395⟩,⟨⟨(R u7 Z339 7),Z3775,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1005 92),Z4151,(R u92 Z1005 92),(R u92 Z1005 92)⟩,Z1834,Z2651⟩,⟨⟨Z515,Z3924,Z515,Z515⟩,Z1199,Z2064,(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z683,Z3996,Z683,Z683⟩,(R u92 Z1434 92),Z2244,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z4087,Z894,Z894⟩,(R Z1627 u28 28),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z424 65),Z3829,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1073 u69 69) u117 117),Z1866,Z2675⟩,⟨⟨Z557,Z3944,Z557,Z557⟩,(R u57 Z1251 57),Z2128,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z716 7),Z4014,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1475,Z2265,Z3384⟩⟩,⟨⟨⟨Z185,Z3663,Z185,Z185⟩,⟨Z915,Z4108,Z915,Z915⟩,Z1732,Z2568⟩,⟨⟨Z457,Z3864,Z457,Z457⟩,Z1128,(R u37 Z1910 37),(R u56 Z2754 56)⟩,⟨⟨Z605,Z3962,Z605,Z605⟩,(R Z1313 u58 58),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z769,Z4032,Z769,Z769⟩,Z1510,Z2330,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4053,Z811,Z811⟩,Z1546,Z2368⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3732,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z966,Z4137,Z966,Z966⟩,Z1787,Z2624⟩,⟨⟨Z490,Z3906,Z490,Z490⟩,Z1177,(R u56 Z2023 56),(R u56 Z2810 56)⟩,⟨⟨Z664,Z3983,Z664,Z664⟩,(R u92 Z1368 92),Z2230,(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,(R Z4070 u96 96),Z873,Z873⟩,Z1592,(R u64 Z2438 64)⟩,⟨⟨(R u71 Z365 71),Z3782,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1023,Z4156,Z1023,Z1023⟩,Z1842,Z2655⟩,⟨⟨Z529,Z3928,Z529,Z529⟩,Z1209,(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨Z690,Z4000,Z690,Z690⟩,(R (R u92 Z1441 92) u96 96),Z2252,Z3337⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z902,Z4091,Z902,Z902⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57)⟩,⟨⟨Z441,Z3835,Z441,Z441⟩,Z1102,Z1870,Z2682⟩,⟨⟨(R Z570 u28 28),Z3948,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1271 121),(R Z2141 u58 58),(R u57 Z3003 57)⟩,⟨⟨(R u7 Z725 7),Z4018,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1495 u125 125),Z2269,Z3390⟩⟩,⟨⟨⟨Z247,Z3689,Z247,Z247⟩,⟨Z921,(R Z4113 u63 63),Z921,Z921⟩,Z1749,Z2579⟩,⟨⟨Z467,Z3874,Z467,Z467⟩,(R u7 Z1139 7),(R u101 Z1933 101),(R u56 Z2765 56)⟩,⟨⟨Z615,Z3966,Z615,Z615⟩,(R u92 Z1317 92),Z2193,Z3204⟩,⟨⟨Z775,Z4036,Z775,Z775⟩,Z1514,Z2340,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4057,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1553,Z2372⟩,⟨⟨(R u71 Z327 71),Z3750,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z980,Z4141,Z980,Z980⟩,Z1813,(R Z2641 u123 123)⟩,⟨⟨Z496,(R Z3910 u96 96),Z496,Z496⟩,Z1187,Z2033,Z2850⟩,⟨⟨Z673,Z3987,Z673,Z673⟩,Z1384,Z2234,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z878,(R Z4074 u96 96),Z878,Z878⟩,Z1598,Z2457⟩,⟨⟨(R u71 Z369 71),Z3789,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1032,(R Z4161 u63 63),Z1032,Z1032⟩,Z1846,(R u56 Z2660 56)⟩,⟨⟨Z543,Z3936,Z543,Z543⟩,(R (R Z1234 u96 96) u120 120),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z701,Z4005,Z701,Z701⟩,(R (R u92 Z1446 92) u96 96),Z2256,Z3353⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨Z907,Z4099,Z907,Z907⟩,(R u101 (R u65 Z1704 65) 101),(R Z2537 u117 117)⟩,⟨⟨Z447,Z3854,Z447,Z447⟩,Z1109,(R u37 Z1885 37),Z2689⟩,⟨⟨(R u92 Z575 92),Z3953,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u121 Z1279 121),Z2147,(R Z3024 u63 63)⟩,⟨⟨(R u71 Z742 71),Z4023,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1500,(R u37 Z2278 37),Z3425⟩⟩,⟨⟨⟨Z267,Z3707,Z267,Z267⟩,⟨Z932,Z4118,Z932,Z932⟩,Z1753,(R Z2591 u122 122)⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,(R u7 Z1146 7),(R u101 Z1938 101),Z2770⟩,⟨⟨Z629,Z3970,Z629,Z629⟩,(R u92 Z1326 92),Z2198,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z782,Z4040,Z782,Z782⟩,Z1518,Z2347,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3568,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4062,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1558,Z2376⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R Z995 u28 28),(R Z4146 u63 63),(R Z995 u28 28),(R Z995 u28 28)⟩,Z1822,Z2647⟩,⟨⟨Z503,Z3920,Z503,Z503⟩,Z1194,Z2055,(R u56 Z2862 56)⟩,⟨⟨Z678,Z3991,Z678,Z678⟩,(R u92 Z1424 92),Z2239,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z4080,Z882,Z882⟩,Z1609,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u65 Z415 65),Z3823,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1050,Z1855,(R u56 Z2664 56)⟩,⟨⟨Z547,Z3940,Z547,Z547⟩,(R u57 Z1244 57),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z707 7),Z4009,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1470,Z2261,Z3373⟩⟩,⟨⟨⟨Z163,Z3656,Z163,Z163⟩,⟨Z911,Z4103,Z911,Z911⟩,Z1726,(R Z2562 u58 58)⟩,⟨⟨Z453,Z3860,Z453,Z453⟩,Z1120,(R u101 Z1898 101),(R u37 Z2716 37)⟩,⟨⟨(R u92 Z588 92),Z3958,(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1309 u28 28),Z2156,(R u92 Z3098 92)⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,Z1504,(R u101 Z2311 101),Z3434⟩⟩,⟨⟨⟨Z285,Z3713,Z285,Z285⟩,⟨Z943,Z4128,Z943,Z943⟩,Z1757,Z2614⟩,⟨⟨Z481,Z3897,Z481,Z481⟩,(R u71 Z1163 71),(R u37 (R u7 Z1962 7) 37),Z2797⟩,⟨⟨Z644,Z3974,Z644,Z644⟩,Z1358,(R (R Z2221 u111 111) u123 123),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z797,Z4044,Z797,Z797⟩,Z1532,Z2356,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3514,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z808 u96 96),(R Z4050 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1543,Z2365⟩,⟨⟨(R u7 Z306 7),Z3722,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z958,Z4133,Z958,Z958⟩,Z1763,Z2619⟩,⟨⟨Z486,Z3902,Z486,Z486⟩,(R u71 Z1172 71),(R u101 (R u71 Z1997 71) 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z653,Z3980,Z653,Z653⟩,(R Z1365 u28 28),Z2226,(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z866,(R Z4067 u96 96),Z866,Z866⟩,(R Z1579 u63 63),(R Z2406 u63 63)⟩,⟨⟨(R u7 Z340 7),Z3776,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1011 92),(R Z4152 u63 63),(R u92 Z1011 92),(R u92 Z1011 92)⟩,Z1839,(R u56 Z2652 56)⟩,⟨⟨Z519,Z3925,Z519,Z519⟩,(R u56 Z1200 56),(R u57 Z2067 57),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z684,Z3997,Z684,Z684⟩,(R u92 Z1435 92),Z2248,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z4088,Z895,Z895⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z430 65),Z3830,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,Z1867,Z2676⟩,⟨⟨Z564,(R Z3945 u96 96),Z564,Z564⟩,(R u121 Z1265 121),Z2132,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z719 7),Z4015,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1476,Z2266,Z3385⟩⟩,⟨⟨⟨Z186,Z3665,Z186,Z186⟩,⟨Z916,Z4109,Z916,Z916⟩,Z1734,Z2571⟩,⟨⟨Z458,Z3866,Z458,Z458⟩,Z1129,(R u37 Z1911 37),Z2758⟩,⟨⟨Z606,Z3963,Z606,Z606⟩,(R (R Z1314 u28 28) u58 58),(R Z2169 u122 122),Z3158⟩,⟨⟨Z770,(R Z4033 u63 63),Z770,Z770⟩,Z1511,Z2335,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4054,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1547 u96 96),Z2369⟩,⟨⟨(R u71 Z319 71),Z3733,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z970,Z4138,Z970,Z970⟩,Z1788,Z2626⟩,⟨⟨Z491,Z3907,Z491,Z491⟩,Z1182,(R u56 Z2028 56),(R u56 Z2813 56)⟩,⟨⟨Z665,(R Z3984 u96 96),Z665,Z665⟩,(R u92 Z1369 92),Z2231,(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z875,(R Z4071 u96 96),Z875,Z875⟩,Z1594,Z2439⟩,⟨⟨(R u71 Z366 71),Z3783,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1025,(R Z4157 u63 63),Z1025,Z1025⟩,Z1843,Z2657⟩,⟨⟨Z535,Z3933,Z535,Z535⟩,Z1220,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z696,Z4001,Z696,Z696⟩,(R (R u92 Z1442 92) u96 96),Z2253,Z3339⟩⟩,⟨⟨⟨Z155,Z3641,Z155,Z155⟩,⟨Z903,Z4092,Z903,Z903⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z443,Z3840,Z443,Z443⟩,Z1106,(R u37 Z1873 37),Z2683⟩,⟨⟨(R Z571 u28 28),Z3949,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1274 121),(R Z2142 u58 58),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z733 71),(R Z4019 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1496 u125 125),Z2271,Z3401⟩⟩,⟨⟨⟨Z261,Z3690,Z261,Z261⟩,⟨Z922,Z4114,Z922,Z922⟩,Z1750,Z2580⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,(R u7 Z1141 7),(R u101 Z1934 101),(R u56 Z2766 56)⟩,⟨⟨(R Z621 u5 5),Z3967,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1320,Z2194,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z776,Z4037,Z776,Z776⟩,Z1515,Z2341,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4058,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1554,Z2373⟩,⟨⟨(R u71 Z328 71),Z3752,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z991 u28 28),Z4142,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1814,(R Z2642 u123 123)⟩,⟨⟨Z497,Z3914,Z497,Z497⟩,(R u56 Z1189 56),Z2048,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z675,Z3988,Z675,Z675⟩,(R Z1393 u123 123),Z2236,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z879,(R Z4076 u96 96),Z879,Z879⟩,(R Z1600 u96 96),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u71 Z370 71),Z3792,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1038,Z4165,Z1038,Z1038⟩,Z1847,Z2661⟩,⟨⟨Z544,(R Z3937 u63 63),Z544,Z544⟩,Z1235,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z702,Z4006,Z702,Z702⟩,Z1447,Z2257,Z3357⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨Z908,Z4100,Z908,Z908⟩,Z1712,Z2541⟩,⟨⟨Z450,Z3857,Z450,Z450⟩,Z1112,(R u37 (R Z1888 u5 5) 37),Z2693⟩,⟨⟨(R u92 Z578 92),Z3954,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u121 Z1280 121),Z2148,Z3052⟩,⟨⟨(R u71 Z745 71),Z4024,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1501,(R u37 Z2285 37),Z3427⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3708,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z935,Z4120,Z935,Z935⟩,Z1754,(R Z2592 u122 122)⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,(R u7 Z1148 7),(R u101 Z1939 101),Z2771⟩,⟨⟨Z631,Z3971,Z631,Z631⟩,(R u92 Z1328 92),(R (R Z2217 u111 111) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z788,Z4041,Z788,Z788⟩,Z1519,Z2348,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3569,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4063,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1559,Z2377⟩,⟨⟨(R u7 Z335 7),Z3757,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z996 u28 28),Z4147,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1827,(R u56 Z2648 56)⟩,⟨⟨Z506,Z3921,Z506,Z506⟩,(R u56 Z1195 56),(R Z2058 u120 120),(R u56 Z2863 56)⟩,⟨⟨Z679,Z3992,Z679,Z679⟩,(R u92 Z1428 92),Z2241,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3617,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z883,Z4083,Z883,Z883⟩,(R u64 Z1610 64),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1051,Z1856,(R u56 Z2665 56)⟩,⟨⟨Z548,Z3941,Z548,Z548⟩,(R u57 Z1245 57),Z2112,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z710 7),Z4010,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1471,Z2262,Z3375⟩⟩,⟨⟨⟨Z164,Z3658,Z164,Z164⟩,⟨Z912,Z4105,Z912,Z912⟩,Z1727,(R Z2563 u58 58)⟩,⟨⟨Z454,Z3861,Z454,Z454⟩,Z1123,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u37 Z2719 37)⟩,⟨⟨Z594,(R Z3959 u63 63),Z594,Z594⟩,(R (R Z1310 u28 28) u58 58),(R Z2164 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z759,Z4028,Z759,Z759⟩,Z1505,(R u101 Z2320 101),Z3436⟩⟩,⟨⟨⟨Z287,Z3715,Z287,Z287⟩,⟨Z947,Z4129,Z947,Z947⟩,Z1758,Z2615⟩,⟨⟨Z482,Z3898,Z482,Z482⟩,(R u71 Z1165 71),(R u37 (R u7 Z1971 7) 37),Z2798⟩,⟨⟨(R Z646 u69 69),Z3975,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1360,(R (R Z2222 u111 111) u123 123),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z799,Z4045,Z799,Z799⟩,Z1533,Z2358,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z809 u96 96),Z4051,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1544,Z2366⟩,⟨⟨(R u7 Z315 7),Z3724,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z961,Z4134,Z961,Z961⟩,Z1765,Z2621⟩,⟨⟨Z487,Z3904,Z487,Z487⟩,(R u71 Z1174 71),(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨Z654,Z3981,Z654,Z654⟩,(R Z1366 u28 28),Z2227,(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z868,(R Z4068 u96 96),Z868,Z868⟩,Z1590,(R Z2408 u63 63)⟩,⟨⟨(R u7 Z341 7),Z3778,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1014 92),Z4153,(R u92 Z1014 92),(R u92 Z1014 92)⟩,Z1840,(R u56 Z2653 56)⟩,⟨⟨Z523,Z3926,Z523,Z523⟩,(R u56 Z1201 56),(R u57 Z2070 57),(R u56 Z2882 56)⟩,⟨⟨Z685,(R Z3998 u63 63),Z685,Z685⟩,(R u92 Z1436 92),Z2250,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z4089,Z897,Z897⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z431 65),Z3832,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1098,Z1868,Z2677⟩,⟨⟨(R Z567 u28 28),Z3946,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),(R Z2138 u58 58),(R u57 Z3001 57)⟩,⟨⟨(R u7 Z722 7),(R Z4016 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1485,Z2267,Z3386⟩⟩,⟨⟨⟨Z188,Z3666,Z188,Z188⟩,⟨Z917,Z4111,Z917,Z917⟩,Z1735,Z2573⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R u7 Z1135 7),(R u37 Z1912 37),Z2760⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,(R u92 Z1315 92),Z2170,Z3168⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,Z1512,Z2336,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4055,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1549 u96 96),Z2370⟩,⟨⟨(R u71 Z320 71),Z3745,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z971,(R Z4139 u63 63),Z971,Z971⟩,Z1791,Z2632⟩,⟨⟨Z493,Z3908,Z493,Z493⟩,Z1184,Z2029,Z2819⟩,⟨⟨Z667,Z3985,Z667,Z667⟩,(R u92 Z1372 92),Z2232,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z876,(R Z4072 u96 96),Z876,Z876⟩,Z1595,(R u64 Z2443 64)⟩,⟨⟨(R u71 Z367 71),Z3784,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1027,Z4159,Z1027,Z1027⟩,Z1844,(R u56 Z2658 56)⟩,⟨⟨Z540,Z3934,Z540,Z540⟩,(R (R Z1230 u96 96) u120 120),(R u57 Z2083 57),(R u57 Z2922 57)⟩,⟨⟨Z697,(R Z4002 u96 96),Z697,Z697⟩,(R (R u92 Z1443 92) u96 96),Z2254,Z3351⟩⟩,⟨⟨⟨Z156,Z3644,Z156,Z156⟩,⟨Z905,Z4097,Z905,Z905⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2523 121)⟩,⟨⟨Z444,Z3841,Z444,Z444⟩,Z1107,(R u37 Z1879 37),Z2687⟩,⟨⟨(R Z572 u28 28),Z3951,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1276 121),(R Z2143 u58 58),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z736 71),Z4021,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1498 u125 125),Z2273,Z3403⟩⟩,⟨⟨⟨Z263,Z3691,Z263,Z263⟩,⟨Z924,Z4115,Z924,Z924⟩,Z1751,(R Z2588 u122 122)⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,(R u7 Z1143 7),(R u101 Z1936 101),(R u56 Z2768 56)⟩,⟨⟨(R Z625 u5 5),Z3968,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1322,Z2195,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1516,Z2342,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z4059,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1555,Z2374⟩,⟨⟨(R u71 Z330 71),Z3753,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z992 u28 28),Z4144,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1817,(R Z2644 u123 123)⟩,⟨⟨Z499,Z3916,Z499,Z499⟩,(R u56 Z1191 56),Z2050,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z676,Z3989,Z676,Z676⟩,(R u92 Z1422 92),Z2237,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z880,(R Z4077 u96 96),Z880,Z880⟩,(R Z1604 u96 96),(R Z2483 u111 111)⟩,⟨⟨Z386,Z3805,Z386,Z386⟩,⟨(R Z1046 u5 5),(R Z4166 u63 63),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1850,Z2662⟩,⟨⟨Z545,(R Z3938 u63 63),Z545,Z545⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z703,Z4007,Z703,Z703⟩,Z1468,Z2259,Z3359⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,⟨Z909,(R Z4101 u63 63),Z909,Z909⟩,Z1723,Z2547⟩,⟨⟨Z451,Z3858,Z451,Z451⟩,Z1115,(R u101 Z1890 101),(R Z2695 u120 120)⟩,⟨⟨Z583,Z3955,Z583,Z583⟩,Z1282,Z2150,(R u64 Z3058 64)⟩,⟨⟨(R u71 Z748 71),Z4025,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1502,Z2299,Z3432⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3710,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z938,Z4126,Z938,Z938⟩,Z1755,(R Z2593 u122 122)⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,(R u7 Z1149 7),(R u101 Z1940 101),Z2772⟩,⟨⟨Z632,Z3972,Z632,Z632⟩,(R Z1339 u122 122),(R (R Z2219 u111 111) u123 123),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,Z1520,Z2349,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R Z4064 u63 63),Z859,Z859⟩,Z1564,Z2383⟩,⟨⟨(R u7 Z336 7),Z3762,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z998 92),Z4148,(R u92 Z998 92),(R u92 Z998 92)⟩,Z1831,Z2649⟩,⟨⟨Z509,Z3922,Z509,Z509⟩,Z1196,(R Z2060 u120 120),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z681,Z3993,Z681,Z681⟩,(R u92 Z1429 92),Z2242,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3618,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4085,Z884,Z884⟩,(R u64 Z1615 64),(R Z2487 u128 128)⟩,⟨⟨(R u65 Z421 65),Z3826,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1054,Z1861,(R u56 Z2666 56)⟩,⟨⟨Z551,Z3942,Z551,Z551⟩,(R u57 Z1248 57),Z2117,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z713 7),Z4011,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1472,Z2263,Z3380⟩⟩,⟨⟨⟨Z179,Z3660,Z179,Z179⟩,⟨Z913,Z4106,Z913,Z913⟩,Z1728,(R Z2565 u58 58)⟩,⟨⟨Z455,Z3862,Z455,Z455⟩,Z1126,Z1905,Z2722⟩,⟨⟨Z599,Z3960,Z599,Z599⟩,(R (R Z1311 u28 28) u58 58),(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z761,Z4029,Z761,Z761⟩,Z1506,(R (R Z2325 u111 111) u125 125),Z3437⟩⟩,⟨⟨⟨Z290,Z3716,Z290,Z290⟩,⟨Z950,(R Z4130 u63 63),Z950,Z950⟩,Z1760,Z2616⟩,⟨⟨Z483,Z3899,Z483,Z483⟩,(R u71 Z1167 71),(R u37 (R u7 Z1973 7) 37),Z2799⟩,⟨⟨(R Z647 u69 69),Z3977,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1362 u28 28),Z2223,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z802,Z4047,Z802,Z802⟩,Z1534,Z2359,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u96 96),Z4052,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1545,Z2367⟩,⟨⟨(R u7 Z316 7),Z3726,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z964,Z4135,Z964,Z964⟩,Z1773,Z2623⟩,⟨⟨Z488,Z3905,Z488,Z488⟩,(R u71 Z1175 71),Z2011,(R u56 Z2807 56)⟩,⟨⟨Z663,Z3982,Z663,Z663⟩,Z1367,Z2228,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R Z4069 u96 96),Z869,Z869⟩,Z1591,Z2435⟩,⟨⟨(R u71 Z362 71),Z3780,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1019,Z4155,Z1019,Z1019⟩,Z1841,(R u56 Z2654 56)⟩,⟨⟨Z526,Z3927,Z526,Z526⟩,(R u56 Z1202 56),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨Z689,Z3999,Z689,Z689⟩,(R u92 Z1440 92),Z2251,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z4090,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57)⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,Z1100,Z1869,Z2681⟩,⟨⟨(R Z569 u28 28),Z3947,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1270 121),(R Z2140 u58 58),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z723 7),Z4017,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1487,Z2268,Z3388⟩⟩,⟨⟨⟨Z191,Z3670,Z191,Z191⟩,⟨Z919,Z4112,Z919,Z919⟩,Z1737,Z2574⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,(R u7 Z1137 7),(R u101 Z1932 101),(R u56 Z2764 56)⟩,⟨⟨Z612,(R Z3965 u96 96),Z612,Z612⟩,(R u92 Z1316 92),Z2191,(R Z3183 u58 58)⟩,⟨⟨Z772,(R Z4035 u96 96),Z772,Z772⟩,Z1513,Z2339,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4056,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1552 u96 96),Z2371⟩,⟨⟨(R u71 Z321 71),Z3746,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z973,Z4140,Z973,Z973⟩,Z1799,Z2636⟩,⟨⟨Z494,(R Z3909 u96 96),Z494,Z494⟩,(R u56 Z1186 56),(R u56 Z2030 56),(R Z2832 u63 63)⟩,⟨⟨Z670,Z3986,Z670,Z670⟩,(R u92 Z1373 92),Z2233,(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z877,(R Z4073 u96 96),Z877,Z877⟩,Z1597,(R u64 Z2452 64)⟩,⟨⟨(R u71 Z368 71),Z3786,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1028,Z4160,Z1028,Z1028⟩,Z1845,(R u56 Z2659 56)⟩,⟨⟨Z541,Z3935,Z541,Z541⟩,(R (R Z1233 u96 96) u120 120),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z699,Z4004,Z699,Z699⟩,(R (R u92 Z1445 92) u96 96),Z2255,Z3352⟩⟩,⟨⟨⟨Z157,Z3645,Z157,Z157⟩,⟨Z906,Z4098,Z906,Z906⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121)⟩,⟨⟨Z446,Z3853,Z446,Z446⟩,Z1108,(R u37 Z1880 37),Z2688⟩,⟨⟨Z573,Z3952,Z573,Z573⟩,(R u121 Z1277 121),Z2145,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z739 71),Z4022,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1499 u125 125),Z2276,Z3408⟩⟩,⟨⟨⟨Z264,Z3696,Z264,Z264⟩,⟨Z926,Z4116,Z926,Z926⟩,Z1752,(R Z2589 u122 122)⟩,⟨⟨Z473,Z3877,Z473,Z473⟩,(R u7 Z1145 7),(R u101 Z1937 101),(R u56 Z2769 56)⟩,⟨⟨Z628,Z3969,Z628,Z628⟩,(R u92 Z1325 92),Z2196,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z780,Z4039,Z780,Z780⟩,Z1517,Z2346,Z3469⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u65 Z849 65),Z4060,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1556,Z2375⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3754,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z994 u28 28),Z4145,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1818,(R Z2646 u123 123)⟩,⟨⟨Z500,Z3919,Z500,Z500⟩,Z1193,Z2052,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z677,Z3990,Z677,Z677⟩,(R u92 Z1423 92),Z2238,Z3321⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨Z881,(R (R Z4078 u63 63) u96 96),Z881,Z881⟩,Z1608,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z410,Z3820,Z410,Z410⟩,⟨(R Z1049 u5 5),(R Z4167 u63 63),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1852,Z2663⟩,⟨⟨Z546,Z3939,Z546,Z546⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z704,Z4008,Z704,Z704⟩,Z1469,Z2260,Z3372⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨Z910,(R Z4102 u63 63),Z910,Z910⟩,Z1724,Z2560⟩,⟨⟨Z452,Z3859,Z452,Z452⟩,Z1117,(R u101 Z1891 101),(R Z2696 u120 120)⟩,⟨⟨(R u92 Z584 92),Z3957,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1288,Z2152,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R Z754 u111 111),Z4026,(R Z754 u111 111),(R Z754 u111 111)⟩,Z1503,(R u101 Z2307 101),Z3433⟩⟩,⟨⟨⟨Z284,Z3712,Z284,Z284⟩,⟨Z940,Z4127,Z940,Z940⟩,Z1756,Z2594⟩,⟨⟨Z479,Z3896,Z479,Z479⟩,(R u71 Z1161 71),Z1957,Z2796⟩,⟨⟨Z635,Z3973,Z635,Z635⟩,Z1341,(R Z2220 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z795,Z4043,Z795,Z795⟩,Z1531,Z2353,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z4065 u96 96),Z864,Z864⟩,Z1565,Z2389⟩,⟨⟨(R u7 Z338 7),Z3763,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 Z1001 92),Z4150,(R u92 Z1001 92),(R u92 Z1001 92)⟩,Z1833,Z2650⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,(R u56 Z1197 56),(R Z2061 u120 120),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z682,Z3994,Z682,Z682⟩,(R u92 Z1430 92),Z2243,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3619,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z891,Z4086,Z891,Z891⟩,(R u64 Z1616 64),Z2488⟩,⟨⟨(R u65 Z422 65),Z3828,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1072 u69 69) u117 117),Z1865,Z2667⟩,⟨⟨Z555,Z3943,Z555,Z555⟩,(R u57 Z1250 57),Z2126,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z714 7),Z4012,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1474,Z2264,Z3382⟩⟩,⟨⟨⟨Z180,Z3661,Z180,Z180⟩,⟨Z914,Z4107,Z914,Z914⟩,Z1729,(R Z2567 u58 58)⟩,⟨⟨Z456,Z3863,Z456,Z456⟩,Z1127,(R u37 Z1906 37),Z2753⟩,⟨⟨Z602,Z3961,Z602,Z602⟩,(R (R Z1312 u28 28) u58 58),(R Z2167 u122 122),(R u57 Z3123 57)⟩,⟨⟨Z764,Z4031,Z764,Z764⟩,Z1507,Z2329,Z3439⟩⟩,⟨⟨⟨Z293,Z3718,Z293,Z293⟩,⟨Z952,(R Z4131 u63 63),Z952,Z952⟩,Z1761,Z2617⟩,⟨⟨Z484,Z3900,Z484,Z484⟩,(R u71 Z1169 71),(R u37 (R u7 Z1974 7) 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R Z651 u69 69),Z3978,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1363 u28 28),Z2224,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R Z805 u96 96),Z4048,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1535,Z2361,Z3510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
