import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2446945 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106114751766697) (lf 123709890928797) (lf 3375461)) (node (lf 99516071190661) (lf 106115288604825) (lf 62129454243941) (lf 94569274638376)) (node (lf 14966579351) (lf 869299194036617376) (lf 140203907735727) (lf 125357211287616)) (node (lf 1384489) (lf 121510599237829) (lf 140203706269886) (lf 1384489))) (node (node (lf 1188989885655154697) (lf 93091568025198314593337364) (lf 123710025195679) (lf 3375481)) (node (lf 118209782145171) (lf 68723570810925) (lf 7047028777) (lf 105564659515436)) (node (lf 106113677893785) (lf 1477237858288345096) (lf 1085498367650955440) (lf 123158724870216)) (node (lf 128105521160329) (lf 118761685827734) (lf 3449251) (lf 128105521160329))) (node (node (lf 918828892453707908) (lf 93696104730989123407855638) (lf 1013431976714764496) (lf 92369177608216)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 1958123) (lf 126455917625396)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 1040503) (lf 131955757547606)) (node (lf 103915460010125) (lf 5973385241) (lf 3457321) (lf 103915460010125))) (node (node (lf 10403111059) (lf 3825655833) (lf 129757943210148) (lf 92369446043676)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 139104396091565) (lf 105565599039546)) (node (lf 8412526040113757855906) (lf 123709085556937) (lf 2072763) (lf 139654083887216)) (node (lf 16040452267) (lf 14967087323) (lf 3391803) (lf 16040452267)))) (node (node (node (lf 10000343173) (lf 132503030833297) (lf 121510330736797) (lf 3539301)) (node (lf 117110136348821) (lf 855787295844155546) (lf 7584161895) (lf 105564391079976)) (node (lf 18144022470681) (lf 125908377215173) (lf 1144046262788374758) (lf 139650862661696)) (node (lf 89464347826477860678582308) (lf 120960776315028) (lf 1040481) (lf 89464347826477860678582308))) (node (node (lf 110511187370117) (lf 103916265447573) (lf 1144037465621479582) (lf 3473785)) (node (lf 1253401) (lf 106115557187757) (lf 132506789404873) (lf 123156845821996)) (node (lf 106113677861009) (lf 119310502125765) (lf 974899) (lf 138551887888456)) (node (lf 8560118005452542083208) (lf 53332287348821) (lf 3383707) (lf 8560118005452542083208))) (node (node (lf 1433759) (lf 855785096552431766) (lf 1013431976446263456) (lf 102264782405656)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 62129722662957) (lf 102266795671606)) (node (lf 99517413499043) (lf 15705260236) (lf 8523800679) (lf 126458870415456)) (node (lf 8707709974640019669132) (lf 123709622509781) (lf 3375413) (lf 8707709974640019669132))) (node (node (lf 46731190542357) (lf 3825639449) (lf 1612353545167503463) (lf 102265050841116)) (node (lf 8117414155484147122316) (lf 140200551833759) (lf 130307497500845) (lf 117660227125306)) (node (lf 1368103) (lf 132506252353737) (lf 1925307) (lf 1368103)) (node (lf 8781505959783715651750) (lf 1810525) (lf 3490121) (lf 8781505959783715651750)))) (node (node (node (lf 11074117765) (lf 132504104607889) (lf 9298167940976811344028) (lf 3506535)) (node (lf 7822230220957683957892) (lf 33539064504365) (lf 7584161893) (lf 117659019165736)) (node (lf 87046201075363972919820304) (lf 954875284611965060) (lf 1974385) (lf 1835104)) (node (lf 97318121824421) (lf 1540295950055702615) (lf 1024097) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 103366442524836) (lf 123710025212113) (lf 3375485)) (node (lf 84628054252200188107194376) (lf 139100906021045) (lf 132506789388457) (lf 139649520484396)) (node (lf 7084274890716363292816) (lf 114912455598217) (lf 958549) (lf 125358553464916)) (node (lf 32438747504683) (lf 6510288983) (lf 3244303) (lf 32438747504683))) (node (node (lf 3288604689) (lf 855785096552431766) (lf 13134604257418583777316) (lf 116558433779736)) (node (lf 981886983818403986) (lf 69823216705591) (lf 139104396091627) (lf 116560447045686)) (node (lf 125905692598437) (lf 14832738501) (lf 7986667575) (lf 126459138850916)) (node (lf 4228259887) (lf 123709622509721) (lf 3506485) (lf 4228259887))) (node (node (lf 99516071190675) (lf 101717107974313) (lf 131407277777063) (lf 116558702215196)) (node (lf 6375858207) (lf 106115691421857) (lf 1957999) (lf 131953878499386)) (node (lf 100616656707747) (lf 1080987069898653896) (lf 14020088509751603462204) (lf 100616656707747)) (node (lf 26941055115281) (lf 123709890978005) (lf 3424597) (lf 26941055115281)))) (node (node (node (lf 13221798021) (lf 3959873587) (lf 1826911) (lf 3359091)) (node (lf 100615985504407) (lf 68723570860061) (lf 7047258153) (lf 131952670539816)) (node (lf 106113677910169) (lf 14362935495) (lf 132507057856689) (lf 2064508)) (node (lf 128105521160359) (lf 122610110881991) (lf 925761) (lf 128105521160359))) (node (node (lf 95118293082253) (lf 1499191) (lf 123710025113761) (lf 3473789)) (node (lf 101715631349911) (lf 106115557073053) (lf 1049465172316979368) (lf 109963242962996)) (node (lf 1351717) (lf 7969930299079227113608) (lf 8389566517) (lf 139652204838996)) (node (lf 1053944579064422562) (lf 6510288981) (lf 3522841) (lf 1053944579064422562))) (node (node (lf 11879587985) (lf 31339772813337) (lf 130307766132901) (lf 126454038577176)) (node (lf 121506840682645) (lf 106115691405471) (lf 139104396091621) (lf 126456051843126)) (node (lf 99517413499013) (lf 14832738445) (lf 13872483031964266987576) (lf 131956831289446)) (node (lf 11879702699) (lf 119311307448473) (lf 3424567) (lf 11879702699))) (node (node (lf 117110136283283) (lf 101717107875993) (lf 130857454854310) (lf 126454307012636)) (node (lf 14966595743) (lf 106115557105825) (lf 132507192090855) (lf 109964048269376)) (node (lf 127005875298467) (lf 1744981) (lf 17114718431) (lf 127005875298467)) (node (lf 132503030849709) (lf 121510733455517) (lf 3408215) (lf 132503030849709))))) (node (node (node (node (lf 1335429) (lf 132503030833321) (lf 139103322218701) (lf 3391845)) (node (lf 117108257235077) (lf 833265998702641304) (lf 7047274597) (lf 98967321215016)) (node (lf 14966841503) (lf 869298094524989600) (lf 140203773485287) (lf 126456722931776)) (node (lf 22542605918217) (lf 121510330671253) (lf 1040509) (lf 22542605918217))) (node (node (lf 1188989886728896521) (lf 93091568007182266614972436) (lf 140202833862871) (lf 3408249)) (node (lf 118209782210711) (lf 68723570810909) (lf 132506789404901) (lf 1409068)) (node (lf 123705863938201) (lf 12101532535098593320968) (lf 1085497268139327664) (lf 125357748158536)) (node (lf 6789194545579406164104) (lf 999917878962077846) (lf 3482023) (lf 6789194545579406164104))) (node (node (lf 148437157003280) (lf 93696104703966975552176150) (lf 8302034753247350751392) (lf 94568200896536)) (node (lf 7969714099905612644488) (lf 139100905906333) (lf 16040943787) (lf 131953475846196)) (node (lf 95119098552483) (lf 1794253) (lf 974951) (lf 138552827412566)) (node (lf 130304812884109) (lf 6510288969) (lf 3522857) (lf 130304812884109))) (node (node (lf 84672462880915) (lf 35737953542169) (lf 127558718357668) (lf 94568469331996)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 132507057627309) (lf 1523770)) (node (lf 8412490009117514285188) (lf 132506252353741) (lf 2089195) (lf 139654889193596)) (node (lf 12819226791) (lf 1810651) (lf 3522875) (lf 12819226791)))) (node (node (node (lf 11074084997) (lf 106114751733905) (lf 139103053717661) (lf 3359079)) (node (lf 117110136283269) (lf 1548349) (lf 7047274569) (lf 1376296)) (node (lf 18143888220177) (lf 117111478853765) (lf 1080995317913796782) (lf 1638472)) (node (lf 89464347826474012186542088) (lf 118761551593620) (lf 1040449) (lf 89464347826474012186542088))) (node (node (lf 92919001391241) (lf 101716973625493) (lf 1144036915530088606) (lf 3506553)) (node (lf 84628054252200188107210772) (lf 106115557187741) (lf 132506789404841) (lf 125355869110316)) (node (lf 123705863905425) (lf 110514274869385) (lf 203417570934834) (lf 139651399532616)) (node (lf 8560118009301034123400) (lf 48934106603593) (lf 3178761) (lf 8560118009301034123400))) (node (node (lf 11678236816) (lf 104465954168998) (lf 1013430876934635680) (lf 105563317338136)) (node (lf 7969822190145161560200) (lf 69823350956087) (lf 68727060930605) (lf 105565330604086)) (node (lf 125905692565667) (lf 14027432133) (lf 8523800631) (lf 131956428636256)) (node (lf 8707709976289488437388) (lf 119311441764553) (lf 3391797) (lf 8707709976289488437388))) (node (node (lf 46732801155093) (lf 4362543145) (lf 13208400242012188368934) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 9371806279240076607646) (lf 9298240007368016167084) (lf 123157785346106)) (node (lf 30239724216359) (lf 123709085524113) (lf 1144052859522465978) (lf 30239724216359)) (node (lf 1450033) (lf 68725987057749) (lf 3178833) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 8855234388183685070992) (lf 9298167940976811278492) (lf 3539303)) (node (lf 1237015) (lf 33539064504349) (lf 62129454227529) (lf 123156577386536)) (node (lf 88521357631641) (lf 1026932878649892996) (lf 132507192107185) (lf 1867876)) (node (lf 92919941079177) (lf 12618104422856315822102) (lf 1024065) (lf 92919941079177))) (node (node (lf 756688309946753156) (lf 103366442524820) (lf 123710025212065) (lf 3391869)) (node (lf 88520954929301) (lf 106115557138605) (lf 128108474212521) (lf 100067638165556)) (node (lf 11208532131) (lf 128106595131529) (lf 958517) (lf 126458065109076)) (node (lf 102816082665643) (lf 5973401673) (lf 3293455) (lf 102816082665643))) (node (node (lf 10805715081) (lf 104465886920854) (lf 1603340847951945764) (lf 117657945423896)) (node (lf 981886983952621714) (lf 69823216705583) (lf 132507057873069) (lf 117659958689846)) (node (lf 99517145063557) (lf 15906480325) (lf 974953) (lf 131956697071716)) (node (lf 7449485359) (lf 119311441666201) (lf 3522869) (lf 7449485359))) (node (node (lf 117108257235091) (lf 101717107974297) (lf 128108608413863) (lf 117658213859356)) (node (lf 10805829787) (lf 106115691389105) (lf 69826572574823) (lf 138550948364346)) (node (lf 100617059377319) (lf 1008921229187940496) (lf 16980353213) (lf 100617059377319)) (node (lf 62125695672361) (lf 139103322218715) (lf 3473749) (lf 62125695672361)))) (node (node (node (lf 1122313) (lf 1482805) (lf 69825498701911) (lf 3391859)) (node (lf 118208171548823) (lf 35738221977629) (lf 57731139051561) (lf 138549740404776)) (node (lf 123705863954585) (lf 15436677319) (lf 1085498367919587536) (lf 2080894)) (node (lf 97318121808009) (lf 122060287959238) (lf 794689) (lf 97318121808009))) (node (node (lf 112711552868493) (lf 34638307581975) (lf 123709890961617) (lf 3539325)) (node (lf 119307817394327) (lf 139101174472877) (lf 1080992019110232232) (lf 116560312827956)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 7852564565) (lf 123159664394326)) (node (lf 1417261) (lf 53332287332377) (lf 3178785) (lf 1417261))) (node (node (lf 14027071633) (lf 3825655861) (lf 128108474179749) (lf 131951596797976)) (node (lf 103914386137229) (lf 140200686117051) (lf 132507057823949) (lf 131953610063926)) (node (lf 125906229502117) (lf 15906480269) (lf 2089213) (lf 138553901154406)) (node (lf 11879702695) (lf 123709622395033) (lf 3473719) (lf 11879702695))) (node (node (lf 86321931657349) (lf 106115288703145) (lf 127558852591782) (lf 131951865233436)) (node (lf 10671579287) (lf 869299194305118384) (lf 140203907735787) (lf 116561118134336)) (node (lf 127005875364007) (lf 1531287651155116117) (lf 17114718399) (lf 127005875364007)) (node (lf 106114751783081) (lf 139103053766813) (lf 3490135) (lf 106114751783081))))) (node (node (node (node (lf 1335443) (lf 106114751766673) (lf 123709890863261) (lf 3457381)) (node (lf 117110136316053) (lf 11584834534455804051498) (lf 57731273498697) (lf 100066832859176)) (node (lf 8191210140627843104918) (lf 117111747322053) (lf 131407411994799) (lf 131954281152576)) (node (lf 26940786663433) (lf 120960776315076) (lf 8523849825) (lf 26940786663433))) (node (node (lf 92918464454789) (lf 93091568025196665124454420) (lf 123710025162911) (lf 3424633)) (node (lf 963857191877664914) (lf 68723570745373) (lf 128108608659657) (lf 116559775957036)) (node (lf 106113677893777) (lf 12101532535098593320968) (lf 974965) (lf 126457259802696)) (node (lf 8560118009301034123428) (lf 122060220711062) (lf 3514795) (lf 8560118009301034123428))) (node (node (lf 1302673) (lf 93696104730989123407757334) (lf 1013431976714764448) (lf 98966247473176)) (node (lf 7969822190145161576596) (lf 9298010295745849426076) (lf 1941613) (lf 138550545711156)) (node (lf 99517145063587) (lf 1925325) (lf 974935) (lf 139652339056726)) (node (lf 8707709976289488486564) (lf 6510288921) (lf 3440943) (lf 8707709976289488486564))) (node (node (lf 1220629) (lf 31339638497305) (lf 129757741613220) (lf 98966515908636)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 139104127590605) (lf 109963645616186)) (node (lf 8412526040113556504708) (lf 123709085556881) (lf 2089179) (lf 8412526040113556504708)) (node (lf 16040452263) (lf 1827035) (lf 3547567) (lf 16040452263)))) (node (node (node (lf 13221568645) (lf 132504104607913) (lf 139103053652125) (lf 3408231)) (node (lf 6641530511650192507012) (lf 35738222026805) (lf 7047274537) (lf 109962437656616)) (node (lf 35736342732825) (lf 125908377247941) (lf 1144046262788374702) (lf 1736788)) (node (lf 89464347826477860678582280) (lf 120960574849172) (lf 8523751521) (lf 89464347826477860678582280))) (node (node (lf 110511187435657) (lf 103915996881045) (lf 1843297) (lf 3539321)) (node (lf 84628054252196339615170568) (lf 139101174472891) (lf 128108608430249) (lf 131952938975276)) (node (lf 123708011454617) (lf 119311039013063) (lf 1024117) (lf 117661971955796)) (node (lf 8560118009301034107016) (lf 5973401685) (lf 3227913) (lf 8560118009301034107016))) (node (node (lf 2214731785) (lf 104465954168982) (lf 1876069) (lf 1245208)) (node (lf 1269787) (lf 34638576148527) (lf 68726792429613) (lf 1490998)) (node (lf 125906229436579) (lf 14832771277) (lf 7986798679) (lf 138553498501216)) (node (lf 1433647) (lf 119311441764505) (lf 3424565) (lf 1433647))) (node (node (lf 46732801187861) (lf 3825541145) (lf 1612353544764842022) (lf 1277980)) (node (lf 2214846487) (lf 1581121) (lf 9298226494919463764140) (lf 125356808634426)) (node (lf 56628003282983) (lf 132505178546321) (lf 2072701) (lf 56628003282983)) (node (lf 26941189365801) (lf 53332555767837) (lf 3375445) (lf 26941189365801)))) (node (node (node (lf 11074183301) (lf 3691421747) (lf 9298154428528259072156) (lf 3309935)) (node (lf 47832447000599) (lf 68723570860085) (lf 62129454227497) (lf 125355600674856)) (node (lf 106113677910173) (lf 1026937276964839556) (lf 132507192074417) (lf 1884262)) (node (lf 128104447402149) (lf 1540295949653041174) (lf 8389533761) (lf 128104447402149))) (node (node (lf 900803498022609028) (lf 101167217803412) (lf 123710025179345) (lf 3416479)) (node (lf 119307280507029) (lf 106115557138589) (lf 132506789159081) (lf 105565196386356)) (node (lf 11476967587) (lf 128107668971721) (lf 8389566565) (lf 131955623329876)) (node (lf 1053944579064430763) (lf 48934106505241) (lf 3408153) (lf 1053944579064430763))) (node (node (lf 11879456905) (lf 1515577) (lf 1603345245998456868) (lf 123155503644696)) (node (lf 1286173) (lf 106115691405495) (lf 139104127639781) (lf 123157516910646)) (node (lf 125906229469349) (lf 13758931085) (lf 974937) (lf 138553766936676)) (node (lf 4228243495) (lf 123709622493385) (lf 3359031) (lf 4228243495))) (node (node (lf 99516339626131) (lf 106115288719529) (lf 131407143297191) (lf 123155772080156)) (node (lf 10805829783) (lf 106115557171377) (lf 69826438291503) (lf 139650460008506)) (node (lf 127005875314855) (lf 1080978823225868432) (lf 139104060407996) (lf 127005875314855)) (node (lf 91882494649641645491191824) (lf 123709890977949) (lf 3490133) (lf 91882494649641645491191824)))) (node (node (node (lf 22541666230281) (lf 93089501971846011145191444) (lf 123710025195735) (lf 3473779)) (node (lf 118209782161559) (lf 68723839311925) (lf 7584161865) (lf 139649252048936)) (node (lf 123708011454623) (lf 15436792007) (lf 1085498367919587504) (lf 116561655005256)) (node (lf 128104984289445) (lf 999917878962077846) (lf 3187075) (lf 128104984289445))) (node (node (lf 112711552966797) (lf 93694038668630720082395158) (lf 123709890896033) (lf 3383707)) (node (lf 88520954912905) (lf 139101174472861) (lf 16040960235) (lf 117659824472116)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 7852564533) (lf 125358687682646)) (node (lf 59926672416811) (lf 5973385289) (lf 3375401) (lf 59926672416811))) (node (node (lf 7674638256168252833928) (lf 35737953558569) (lf 130307497435301) (lf 138548666662936)) (node (lf 121508719730837) (lf 106115691372719) (lf 132507057823917) (lf 138550679928886)) (node (lf 125906229436549) (lf 1712209) (lf 2072811) (lf 139653412798566)) (node (lf 12819243183) (lf 1008925627905638600) (lf 3522871) (lf 12819243183))) (node (node (lf 99516339658901) (lf 106115288703129) (lf 130857387475110) (lf 138548935098396)) (node (lf 14966579355) (lf 869299194305118368) (lf 140203907735783) (lf 117660629778496)) (node (lf 1035923583082487970) (lf 12544308438262711230484) (lf 17114587327) (lf 1035923583082487970)) (node (lf 132503030849705) (lf 123709890928845) (lf 3318163) (lf 132503030849705))))) (node (node (node (node (lf 10872832132) (lf 132504104607917) (lf 139103053717709) (lf 3506533)) (node (lf 117108525670533) (lf 11584834534455804051482) (lf 57731273498665) (lf 102265856147496)) (node (lf 1318945) (lf 125907840344261) (lf 140203773452463) (lf 138551351017536)) (node (lf 31339370061833) (lf 990910679573102740) (lf 1040497) (lf 31339370061833))) (node (node (lf 92919001325701) (lf 93091568025198314593222676) (lf 140202833862815) (lf 3449251)) (node (lf 963870386419851410) (lf 106115557187765) (lf 128108608659625) (lf 117659287601196)) (node (lf 123708011454621) (lf 114912455614661) (lf 958515) (lf 131954818023496)) (node (lf 8560081976655523119240) (lf 1777753) (lf 3547567) (lf 8560081976655523119240))) (node (node (lf 1433745) (lf 105015642742935) (lf 1013431976714698912) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 1564735) (lf 68727060930661) (lf 139650057355316)) (node (lf 125905424130211) (lf 1925339) (lf 974903) (lf 125359358771296)) (node (lf 8707709976289488486540) (lf 5973286937) (lf 3309873) (lf 8707709976289488486540))) (node (node (lf 29139004497941) (lf 3825639465) (lf 1892455) (lf 100066027552796)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 139104127590573) (lf 116560715481146)) (node (lf 8412526040113757855876) (lf 132505178579089) (lf 2089147) (lf 8412526040113757855876)) (node (lf 16040583343) (lf 14967070875) (lf 3408201) (lf 16040583343)))) (node (node (node (lf 10000375941) (lf 132503030800529) (lf 9298167940976811344076) (lf 3457383)) (node (lf 7822122132367603810436) (lf 68723839311931) (lf 57731273269289) (lf 116559507521576)) (node (lf 53328528777241) (lf 125907840311429) (lf 1144045712696983726) (lf 1753174)) (node (lf 89464347826477860678565896) (lf 1761367) (lf 1024113) (lf 89464347826477860678565896))) (node (node (lf 110512261177481) (lf 846777897163456660) (lf 123710025212121) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 103916399665325) (lf 132506789388489) (lf 138550008840236)) (node (lf 123708011454609) (lf 128107132035269) (lf 958565) (lf 123159530176596)) (node (lf 1400875) (lf 48934106603545) (lf 3162383) (lf 1400875))) (node (node (lf 3288473609) (lf 101167352037526) (lf 1603345246266916965) (lf 109961363914776)) (node (lf 102815008792731) (lf 34638576148511) (lf 132507057873125) (lf 109963377180726)) (node (lf 95119098552453) (lf 15906513101) (lf 7986798647) (lf 139653010145376)) (node (lf 3288719399) (lf 123709622509769) (lf 3473717) (lf 3288719399))) (node (node (lf 86321931657363) (lf 106115288719541) (lf 13208400242012188368934) (lf 109961632350236)) (node (lf 4228112407) (lf 106115691421873) (lf 9298240007367613317292) (lf 126456320278586)) (node (lf 56628540153895) (lf 132506252353681) (lf 8389500989) (lf 56628540153895)) (node (lf 35737416605737) (lf 68725718556701) (lf 3391829) (lf 35737416605737)))) (node (node (node (lf 13221666949) (lf 3959857203) (lf 9298167940976408625308) (lf 3482023)) (node (lf 100615582834835) (lf 68723570860077) (lf 7047258185) (lf 126455112319016)) (node (lf 123705863954589) (lf 127008023060679) (lf 132507191877809) (lf 1966192)) (node (lf 97318121824393) (lf 12618104422856315822102) (lf 925793) (lf 97318121824393))) (node (node (lf 900812294115631236) (lf 103366241058964) (lf 123710025179297) (lf 3441021)) (node (lf 88520954929289) (lf 139101174472885) (lf 1080992019110461640) (lf 1474612)) (node (lf 93469629776035) (lf 8560262142083443769540) (lf 8389566549) (lf 138552693194836)) (node (lf 1053944578930204834) (lf 5973401625) (lf 3490073) (lf 1053944578930204834))) (node (node (lf 14026940553) (lf 31339772813353) (lf 13134604257418583777316) (lf 125354526933016)) (node (lf 121506840682651) (lf 106115691405487) (lf 130307900350637) (lf 125356540198966)) (node (lf 125905424130181) (lf 15906611405) (lf 860249) (lf 139653278580836)) (node (lf 91277957943850287122169894) (lf 123709622493337) (lf 3408183) (lf 91277957943850287122169894))) (node (node (lf 117108525670547) (lf 106115288719513) (lf 130857454854342) (lf 125354795368476)) (node (lf 12819112095) (lf 106115557171361) (lf 1648386740367253550) (lf 1572928)) (node (lf 100617059360931) (lf 1080987069898653840) (lf 2089087) (lf 100617059360931)) (node (lf 106114751783085) (lf 139103053766869) (lf 3359063) (lf 106114751783085)))) (node (node (node (lf 40134926082057) (lf 93091568025198314593337380) (lf 140202833862875) (lf 3252619)) (node (lf 100615985488019) (lf 33538661785629) (lf 7584161833) (lf 100067101294636)) (node (lf 88521223381137) (lf 1646665) (lf 1085498367919390896) (lf 117661166649416)) (node (lf 128105521160357) (lf 122060287959190) (lf 3416479) (lf 128105521160357))) (node (node (lf 918828891648401540) (lf 93696104730989123407855654) (lf 123709622460577) (lf 85772107743256)) (node (lf 119309428007061) (lf 139100905971885) (lf 15906726059) (lf 125356405981236)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 7852433461) (lf 126458199326806)) (node (lf 59926403964965) (lf 48933972287513) (lf 3408169) (lf 59926403964965))) (node (node (lf 10134659219) (lf 3825655849) (lf 129757943210180) (lf 139648178307096)) (node (lf 121508719730829) (lf 106115691372703) (lf 139104396091597) (lf 139650191573046)) (node (lf 6641602578041397330052) (lf 1513271053890756624) (lf 2072795) (lf 138554572243056)) (node (lf 16040468655) (lf 977398781112287384) (lf 3359035) (lf 16040468655))) (node (node (lf 117108525703317) (lf 101716973658265) (lf 1908841) (lf 139648446742556)) (node (lf 12819095703) (lf 869299194305052832) (lf 132507192058031) (lf 123158187999296)) (node (lf 1035927981531652258) (lf 1531287650886656020) (lf 140203773386943) (lf 1035927981531652258)) (node (lf 132504104607919) (lf 139103322218709) (lf 3514795) (lf 132504104607919))))))
set_option maxRecDepth 524288 in
private def p2446945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162c33f84fd08ea146a244c845026219bc2458679092e19dc24e867b09421984425867508fe083419685230cfe13642c1867c8263212c33a884508fe04c433e858f0b06164c33d867f0cd60da41968679091a120c3308677041a148c23ac4db0ee10cb627e83298a42080e42882e5034f109c2c04131908a212c33a8131079e11fc0d38827065a0ca418e886310ca19ec248867709aa117a0d3c845109619d4098847f0ab619fc2c3858b0cf619ac0d3867709b2157c22f83070691069e1b4877d08fe126424186610cf2080c10685210a4613fc26f8349034e10863d78446834f108421b804b005e0174020801300220cec23a81a6826304c4424867a826304c4422884b0cea11fc1b484890f5a19ac2c9858b0cfa19fc423877d0882112c213841f10860d2426f851a908f13ec43247ad88fe08344288661023a1234224844b0cf2109c33f85830cfa1df426884f90a35122623f85210a4612f43d68679063a120c33b84db09b20d2433e841d0b06164c224867f0cd60474097881082632114425867508fe209c423867909121234241867b0cc219dc1b48337067e0c1c018802f06922154098820d0a46136433e85830cfe140420f804b023a1122098c66b0262164c3be867c90ab146c29084d9041a2152423c827108a212c33a847f108e0da419b833f001a1eb428d852106a6216c3b8867e90b701542c1858b0cfa19ac3be820d10b600ca3d6c4ff09fa19fc2c1858b0cfa19ac3be8441089603e43d64847908a11fc33d847708f60794423850c904f2114425867508fe209c1b4867b0912219c33c4827908a11fc434867909121234241867b0cc219dc26785230a36083427d88270cd521a6422847f10cf218c23b486589a2146a431c4f90a0619ec2c3867e90c310741cd485f87360c241c28431066d217604c804a90b704b422548598272087a42bc1fd0095212e42585910cf9212e2ad884a90a71e14429484b8b1219fa422c84b0a8219fc422884b0a8e199c2a286730a8619e42a0867f1092108c33d84fd0b02156c17088558cfa164c335484b8ab20e9c425867f0b1616242c385830cd619d433d867d10aa2164337885b0c7e0f041db86710ce60ffc20e8385060a215a42dc8590cde0da41d3812d089615743be485990aa0e9c1de83b3078e19c4339863f07fe1074096838508960d2c42bc55d069121561d388550ce20ffc2228441025a0da431f83c70cdd21561d383c1077a18fc42b866e909715641d3884b0ce60ec41d983ad0cea19bc42a867090af0da4096844890ab1dc41fe8853860a0e12428c21103fe012a427c4d11099212e42588458cea1644422484d89be0d22425c4231096211c33d484b909619ac2c9884490971dc41d383630892110409683fd0c7e0f0433848498b0e19fc423c58f108b156c33e484380b2077c02548418a5e114241fc31d095a0c6241ec5751077134426f88208227044c025483980d60efc1bf48378f16087a41ac50103fa14822f8c6370c4e17c2419c54b05a20902418c2150d0920be212804a819f06cc067482d8612117a415c155046920a61688708819f033c02542d98ac2159c3b142d785ae0b62413c58b0cfd20961b0844a90471574410c55f0691207e2cd85990e95207617182e50095206e0d58133035920660b9804a902f136423042038406138429141318882112c07c8130902b0ba4126481382ea06a2408c5010095203e2d18628901b05c400346398c2e18e2405c171049d20262418454900f088c402c78b08a90b6616c804a9007181430b85f2900305cc16e82488fff07ec0b981aa8ffb168c2e747778eee180a3fdc1fb00951fe631a86028fef051c0034165835a06ac09981648feb15d43f9c55d0f091fc61d6837e8fdf137410383690a451fb618b847a8fd701c411947e987b201cc06347e786fe1dfc31147e580e6001a3f1c701025a1d1a3f0c3db025a03223efc6bf095e1b0a3eec689025a1a4a3edc08507b2031a3ecc27d04fe1a223ebc20d0a411f5626a87c48fa71e5c2de47d188020e223e7c079000d17762d385dc8c4b189c31247cd8c1611aa3e5c46b0f3218823e4c14d02ba001a3e3c0790117022c00347c589ca0d223e1c5250ed11f0620283f506911efe1db871e8f7b169c2e947bb815a1ee62e586350b690c46231846106a60c422d5c12b0095167624687248a2707ac28a8513031204e42304023808616bc2ce85ab00451ede2a7846a8f6b0464094804a8f6704ec10f47b18282087a30cc125009516a62d486190a551ebe08e87ad825e012a3d5c4c50ae11ea61d387a78ba615642d3862c8ef30a04172820d009600ac3bc47a5827e087a2d0c5a10c6d16962d285f48f47085c11041b98396071c09a81b88f430ff41a446338c6a18ca3cfc36f088d1e763cb86208f3718043ccc63d0c151e5e31e85d48f2b001c0be805f049d058e000800502c51e4e311859f0f2317bc1be478f843e1e36228878b8b9e1e2630b86048f0f0854110478587ee101c1a44783812609023c0c5d10b4a17d41be477f8c6a17ba3bec3f308060d223bdc34708291de60d581ad026605fa2d0c5a10b991dde31a86228eeb188c3b9c6350b951dc62b1856506911dbe15c812705fd1db60a28153000d1dae255817503551da60b7846a87f70fec20683488ecf0e9c1d883c30e3e1cb43b2c3090709) (ReplayFast.packedGroup 6 0x1dc446f864906a20d5c43385cd0c4e18dc2b8858f099a196c32b850108be1ebc28a82fe885f06ec2b6821b0866109c2c7865b10a223820ccc8d7119206ec29c856d04360664217864b05c209d42b38771049610140b982c50f5e0bf2265c20b0ff510be13c84cb025a0b842448301041a07ec3f08431085e23923f0c5810982092c0ba850a8997132c2a286fd07a210f2265c4cb04f216ac3f08433025622e23f0c80d04f20fa43f0843b085e22e410784bf06b21dc245cc2e90b02140402580990499203613c802b004e0ba4126824b012e2032174c2e705d2012a3f0c0cb01920194049809d0dfa0df42f6863d0bee0e4c20c88dd0891132e1d383ad0dfa10f6211809d073d0dd604e80c88333066446b88c9099623a42d5843b087a06ec2b6821b0fc206ec2b6821b0b560a041ba8045005622e21bac281069a0dd440e803105fa236c06548e78b1e1d0246dc0dd11cd1f8621d843d05021f84105802b09120c0c06582db01ba0b123f0c281069a10f446d837503f600c43f088ef8136012a265c1991192132c474c58f0cb5132e0cc88d7037616ac09682810996082c0fd88e5085e06ec2b6821b103a0bf42c088e7080a0fd447484c10a1523b62c786da91d7059c31048e98b02140c1a448e78ace0b12472c449084e012a2d5c58f0e09132e2b6821b0995066646b88c9037615b410d85ab041a23740cc84cb825a0a04180830305b60b1406f88db097f00ac02e419991ba083415083e90a7215b4323854704b60854472819905c61ebc22483a7097e148c29084c506ae13ec2b883490c760fd42f2863f0ba601b426541998c8e085412d8547041a06ec10d8199025e11241d384bf0a460d5c3b848e588460f8432983ad097e148c29088e386ae13ec1a444bf88fe12c433281410cad066610688e308660f8421383010096140441a851f033212fc0f448e38b02083428087af11c30bfc46fc5670ee2101416248dd86c61dc246dc281103a0c022d5c8d711920a841f485390c961b2c12d821511b619ac03682210ba217fc2fa85ab06d21be41de837c8b570df41d383bd075a1be437e84b5084620d42d584488ef70d143bd48db91ae2366202877091af164438848d182ae001a1b9c04b0a02147428f84af069a0dca20bc4af08bd104620b8343082123261e0806b04d2232446885390b22160c3a788d50f46159c37548d587d21e02469c52911852346134806b07820fa429c8781099517c61e083e90be1232e1e085f180d61e02265c2a107d214e411082270f4614a410a813b0be20df426284cb0bde18d431185590b0611fc46586f1119f159c3b048cb91960dbc21e83630ee21bd436f869d05ae09d4466c20d0601232e291820d0d0e159c34e48c980d609a429c88c90f461b842c185670e1123261e083e900d614e43c048c789ba072a462c217052a089245cc0c90196017c053461f806206aa2d6c61f0b5911de27e8476900309d440040bd8a6615c42c784c51171014e0298009017a00d2461c78104412306036837c917f09ec11748bd853a1c2245dc0670f7122e62918760855f0abc11b47b981621ee4110487f8a7e21fa45bc4d7039522d62588756916701ec458c06f000d14de29a85710c0a11421f5c53707d60df2457c31708ed22b610a84d4915704fc10a82228f470a543d147fd84c6089a2e0c7fd0b8117c629b85710be20df2454c0950aa2090231cc20503ee012a302c6390c0916e615982308b4f169c2dc48a78ee6179a452c7b90161228e1a5852291430adc04282328f1722843c58224914314cc22a46658a6619942ac489f820610aa44ec7a70441226e1c280bf07192266225834b070907262ad871a81a703f4069403d807a0722407c80f0b81168e2d185c0912f1e742ac479582ea092a2cfc59f0c0621020f1c00500be1e5412781e3049922562a288938f261562448c26f049e017c119488f82aa09ec118488d82b608da445c35508c922262518460910f1f4c0c648858a761154401837e8143028412748838a8e1b7a249c09d0741115e249845690db018443648818a861d7243fc06b06fd21f62a183bd10f7122c2ac487982821d5a43bc0b7034521d625a852290e7025c003485390461574429487182e2092a186c30d08c90b3601e81ca82d705ac166823e90df0c141e5838490db03ec06945b78bfe16da435c3d110d316443a748678522085c3d9486382ae1fda2d5c11b0b55216e04e824e90ab0c5c252847a9097153c0b7823e9093180c2284847890e21160b78188908705bc247818a904f109c42848218a6604c4332c775043d059e31e85f682c30584001816689ab14e4150821e897f0d5c25f8348891304a410582810601016602c804a826304c4299852d0a5e14c4332867d0cee19c424483ff0f0a19d426a859b10421fd2244c1310a6219c429986650a5e19dc24487c900f2210c1c64489826214c4338852f0cee14b433e8489104d210e098852d0cfa14c4338852f091219da413c1310a5e19dc23281310a5e19dc29687ad0cf9208615b866a8f5b135427288208efb0c24252846289230e14244c55d0abe11d618683488263211423f884b0cea04c4337849d0cf6122c33c84970cee11d41b187710cfe1284330858b0cd6160c106867d09b2147427c882088eb2114098866f091619e424b8677093a19ec23f84890cd6)) (q (ReplayFast.packedGroup 6 0x1a4c09f81d50ade21023aec20708d6148427884fd08d21d22235c47f0906148427e874881e3008c12d85470b060fa41bc836901e21d5c23583f50eba19fc1d387aa88d70da410388f308fe11aa3aec58307d20f841fa84490cfe04b43d583c10cbd11ae1b48207042a14e42b688f3096a12a434e875d027e05bc235867f082a0a8c271821f0a3e172427885578c7a1f32235c16f040e1dbc3e082c709a6212c28f85db09e2185c307846a81e3096c2a380f1074e0eb42ab886a90f3035420a486b840e0da43f787c1042a14e42fb8791089219cc1f082a300da23cc1a48221096a12a427185c90d221cfc28f863d02de13c43e64861854620be03688c281e3081c2fb83e90f560da4078806b105e0f841fa844907b618fa417c369042a096c2a3853911e611fc2ac85a90c411fbe27d84d30a3d1eae151806d0f051e461e788b88f07085412d8539118517de219812f0f5e207428085808bab160c2c7859107d215b43b0874b0f0603c42c785910e96160c3b0806d11b219ea2dac2810605075610a825b0a8e060e24c813f0cc903c610a85470a720df4026c5a90bd9008e2c1858f0b220de42b683730ec220c42b6858f06f216442c183730ec21d2c3c1821504b6151c18f83e90a721e443a087ab07b6196c035809506fa17b42f785f50c7a18d42ff85d50bee16d42e888a904860e4c05580ad044607540788183009a008a3d5c56d06f216442c183730b1e1e443a087610e961e0c1f485390f56196c47784490832109c3f7806d0cf60ae4417802d0072081402e482f903a012c0fb82fe8fdf14e42a3837d105e17b23d5c54700d602541be88e90bd91e462c785910e96160c3b0821504b60fa429c83cf117204b4093865b0cf601ac46582a304411e0e1bc83a7075a0f043a0865b11de22e21b9c20709ba12bc29187ef06da10443a7881d06e60ae408a82fe8f030c5c1cd45d9858e1e0a282c5c103110e8e035837c848318d42f783e906f50666464819911ca090437b42ab849a092c04c881884830e8c15081bb07d214e42b6821b0b22160c3a7865f0e5604b41de85050d3a0a04106830306021e0436f854704b60854120847f096221e433242418ada04b4140820d06060c043c08241058a0b5c015836f097e06b41ac80110081090636f812d06020b1c18183e907ea0aac06e88f30876031404980ff04820bac2ec81e70c4e147431b87aa8f03083409682d505ba0b7c162804b01be0dbc25f4505877a160c2c8874f025a0a8429c813b04ce128428287e10ab2085410b86230dbe1bd431a827705aa1e4417e806d055619fa282c5830b221d3c09685390a8a151c46987450dbe01944358277013a03121d1c2a107d20de429c856d074616442c1874f0cbe04b41ed8369089210641f0878111e6083442885050d3a109412a827702761d1436f83ad115a1724417c63d0bee0e423c0c2a108fe12d4257875711ba23c2282c12d041a214434e8425020204ec1338745018a0eb40328781044d0e8e2a085450a8e1a5c32f87450dbe12a41e98861062e0274282827710b60e8c016817b105d23d60b9824a91e714842918357097a0d22477c121025a1042048c015012123a631e85f7072923960cc88e38b1e235e2c18760910303fc025486187a60c5c217840f0ff70f841cd46978a822202282c3db062e2184217833f115e0d24218836b0a0a23bc1d1442f86a20d3419b432985be0b7402541999192235c0cc842f0ff6196419488ed0d2e163c34c4697842a151c150853902761ecc2e4863d0bee163c32d812d0fc21c9c1ed88310d2d22e6211844910630d343b847e189420ef433247dd891a211234bc4490832108c3a083ad0721196612d82670d090ca646b87fb085e066446483e90a720ca434b83690fba196410a82170c8e1b2409683db05b6112421184270da621441d6889505fe01b415586668fbb0da4216813b11ba19043ee84af07b61f8422485210a460f84471465991ae1fec4648199085e1a5c41883690a720a84194842d0436087c2e485cb0c7a18d42ea85bf0c46196425788e50cae1f8c3a883db0892150c2118559075a1cf2422c5470ed119661b488450a42140445c86410506191c32c87af11d20c02422c36903d61f843208647108a1962474c2c7109520c6254880c8d2f0a8419483e90d2e20c446e88e90dae23c6266853691d30a8429c8547042a22b433283bd0e462396266878c91bb050409d8694901b13f4406832c9063128c46e832c8d2f14e419488310c5a17942e985630d2d238610a87b2906320c43678547063615641d383ad0e3e237e211839a90630ef443e85590a8e1b6234bc2a10a721a5c0368227044204ec41846978a721a5c09d8867115a159c36446978f821982194c47f11b60ca427e88b90b3b1674250848b0d2d22e627d812d1171236e23f864109421234327865906d20cb245cc36907b61f842248523104f0f841ab83488b3b16743464329865220361b78431103a1602194c47f0651069e40e81a68fc304b41ed8827089110be46b842f0fc21fee0cc868904ce0a841f485390ace1dc4370835106ae219c2e585cd0c6a189c31186370ae2163c26687050e02117c25184af0e0621f437c47e1825a09dc17082fd037615b410d88de885f066446b88c9054206ec1f485390ada086c325864105c2099c21785810ace) (q (ReplayFast.packedGroup 6 0x14fc41c47678a7e1e4a3a7c3ad11291b7e1e7885e8ba70ee43b343af875e174a22bc53b08ad1a761fe88988caf14e4462463d8a721e8a31dc483108118de298887c8c6314c43f84627843220ca305c2750ffd17de29788088beb0b8418045e380560ca22efc4230889174e04a83928b9b096c36645cb82de062a26bc5e50bc5130e2d485c888d718f42ef41f98ba207162ff85f510fd06ce2508558833308240fc804a830713a426b83488047066401186a2819f00ac25f80cb06b2003c02040bd841607ec17e81150095008e01183e90a72033c37b80bd040e08040c1820303661d742c7865b0d3207141e0806b06a20d5c46987930ab211fc24c845f0ea510461d683c10ca50dce051824c836702f4103856711c5060e05e81f7040e081413b804b0132205447140d784ee0aa417e40bd8ada0de420880d7017a06cc1b9843308d6060c2c083e3082a0d5c1ac87af03ca078412582f7038d060e2c1865f04d2060a235c275049605cc3d743738ada0de406b80bd03661d742c7841107d214e4180825504ea060c1f18415069a11ac1b986f10cb6085c03588c286e715b41bc8415069a10441f488f308fe0dca235c3a7075a0f0422484230ca50dce3ae853906e601ac469889286e71d7429c863f0c92236c03684c283071d742c1856d06f2104421683e90a72197c47186f50d3a174c1e0806b042e0dcc46981830ead06ce20882a905fe0f8c3d7841503660d5c1ac81c6817b15b41bc841107d20b543ae82d505c214e42c188e30cbe1bd419483c100d609a41b788d30f46172c2e686350c4e188c31b855908fe02f206bc56d06f223bc13b830106f215b420883e905c20b5419480d708d6160c2e9c75d0a721a7437a867f0e56099c03683bd0942130e3d188d30f4d11ae170856d06f223bc3bd841111c600ac16e82e104ee0dbc3b58303097e143c0e1851e81b318f43058468819f008c067846b01b2081c20281c4840709a41338640838b163c2c187710ec103663b782b9024e036412a830281b3163c17088d704060a5409382b90bee0b1c1f48539060609dc06c8571098a0ae43e084c30651036614a82170a7218c431d863d0bca177c2e982850f46087c0d7806b0272036426e81c484070b5415c80d50de2080c19484d3098700e41b7851f0986071a2fbc275060517c601880ca8bab20fc23c446b819e10142c187710e110366320813f0cad033e2c786f701b2008c37b82b90b22160c06782e10e9d033e17f8125022a21a402580cf0a021dc41a683570a3d036610380cf8b221d2a011c1990d46033c01183790a7215b42c785830f5603642f886cf0db61b7c33385f7040e0a8c036846b0d92085c3c182550cb2167c180881d06de00ac1f185d48f070ef41f488d30442172c31a862310fa156436c847f101917c62f8870b0eba0ef410a825b07d214e43c1882f02611e0e10a825b0a7218b42f285d3044201b4336475d85460a5433445f18f9a0aa446785f10eba1caa2f8c2a907d217c43aec2db0bee0bfa2f8c3bd042a096c29c88610cfd03663ae80d90e4e17c4395475d8db61b7c2f8c7c1040e1fbc3b7836f1039036606c820711b21d8206cc2b9024e0c0c1de875d07d2036414085f10de2196c14a806b0f0517c63b787c10be220741b787ee8be3085412d85390cbe1bd403582950be2088206cc76f042a096c2a383bd0eba0ae406c86f10ec21a6414a87c1103a1f840ea8039027222dc3a940d98ede0b1c15c80d90f222074171836f00721fbc0dc4791842a096c2a383bd0a721bd434e829509421f842ac81390c421e440e247cd840e233a3d5c583019e008c1f485390d961be4384825b042a0ef446c88610cd51e4631e81af0bbe0a123bcc6230c6a21223aec5690f8116ee262851e81b3134c3e040cf819e066435140cf804616ec1bc85390ada1bdc2c8858f0b061c8436a874b0e9e096c103875d0caa01ac06786eb11aa1e8a067c41105720b6c17f812501b2033a3aec207042a096c2a3856d08220ae4477830305fe0a0416d881d0d261bac01c84a1052a19940ea8139118e1d1a356c4fd0a390bae17580428b770ef41dc872085d716bc31785ba8513011c02282ea81af0f6c477836b005a17541f08448819f104415c80cf01ae045402581b305111aae2a088828d4f0ee41e08654881f04fc35540cf87c6033c1ab840e8d03085442540cf88220f8c207835901c2033c0e346038a8a151c36945ef89c6147a2eac05d06b200e420a459f84b609a4323446b85520b6c17f42038f8219a2078c4a909fa1482011c6f703320fa41bc85390ada16442c7858300461a7c36d86df0daa081c1b985f706d21fbc36b87910f821b4c3338545075a01b41be85ef0c6a188c07884a9065903c636c84830ab2095413486590602191c25a88350ef1008e2c1858f0b221bdc0cc83e90a72151c12d821500461ac435486ad0bee1e4435383ad01e2218433140f186d20fd43e084fb040623cc28f847f096a12bc26285590d021aac311813f0b3d008e2c185910dee0de42b685d5040e03c4208874f0572008c1a6836d081e20741f082ff0b02045440840238ada0de420882b90b22160c3a780230e8e081c3f7846b0782195447783e305fe103c16d82e309c60d640dc446b8b22081c2c1874f08d6096c2a385390ab21884311863d0c6a182c301875d096a) (ReplayFast.packedGroup 6 0x14605680b101da01440fa48078a5214941c48065100d1e361e587648bcf14a4292846102720c94453821e898f14a4292813f092a131c3c6822284cb09943aa43bb90fe179a132c13f04ca14a4292806b038a088c39487210ba216941dd48bb8ea61c9c0e287348b8314a429285c1031d0fe639b83f90cf922b6311887f8efe21fa454c261115116c612d88ac821f043c45d45ad812e093a010c0210b5a16c211ec16f0479152e10c854a92030a2c2ba48d5856e1ffc46a82ea8ef30ef43bc48e9827e095c0c5468184ae1a0231dc63b0b9d238612b88e0906f04fc41b87928d831afc24c8682848b1d4409f86c0847b0914294823c817305e400288f7049602e405248d38d1e126439848b780aa00ca279c79909e509ae13582670d6913a62238710861b165c3af414b829613a41864881920a16fa408c30b010e0e2a2a5c2d10a952036290834f0a3918ee3c4863a8c2b133c27d851e8087010c30a47778606203417e4657899e11822d0c5390cae16842b841dd86060bf40ee80551101197e29787770cbd17f613b824c81fb138c2fe40e181fa03823d2c281005603023c9c53d0f25154612b87a489df14f440841e384d2078a275c4eb068a13ba063c54d018d0dfe29d837e872715441c948af8a9e234a455c54d11d10a6e2938900817b09d405e42638536098a43ec4a310f9069613a81a49107096c48a47a58a7a1e9242cc5351105204612b88aa83c7085c45b40018002078a20bc4db082d181e1d68810899309b426445f3895222ba2e0c5c1043d11563b98858872b14ec1d5846d0be60dfa063c3ab0a76121422a86010c0e059c2f485a5072a0c841bf809300360194063493380ae00ca498c309071518163028570844f1214228421d843a149c113447b82ea11ea497c2d5049524b60ba87ed895a1fb2495c4b308bd23c603b8006817b02f4478832888f7129c23d44c984d21a0a0d2c60b02e607ec264800b0349132602380350c150dce19483730095103615e840d0ae9120629e81410992120205ec0bd05f51026242846c87f310241fc834892530e2c1c4835106250b9e0b982e70495249e0d2800b035524960ab81ac92470d4c18a4921862e0cf23e7c7cf071112062408450813f0ca404f804a897b12f4287409f813e093248fc02f0359247601b80c89237031400480c888e711cc18d449b801a0c520e2c3bf09360712445c06d00ce1942079c0f300b10d6e1ad888a92330534118491784fa1faa48ac2150a8e1992461c53f1185179603685e4920314a43bcc7790ab10a7e2a3825b042a0a7c48049138502244610581fb0652012c128c09904a11fa604b87e8921f04a4194490d898a0fa42ba490b8ff217da409c2791025237e18b88de921309e404c80c8900b0e240328805044d241e31189058ff21152481c17504f2092a480c1410cc922be27c88ae91ff13e423c4619822a18622dac1210b6923f6251847691f715640b787ca91f318ec3bbc7770ab1229606c86208a2b14542ac48098f9618da28ac6230ff2220a0d3c21110a214540d347fd8b8a11b22f9c5c50be5098e1318067021a22943fe4549898e2022279c4810a9213cc23448f782f2094a41dc081000d0fde1fb83888f2704fc3c947a5842a1e923fac83b0fe923c609288ef84160c0a2fcc77f0bf1239631a824291b7113c401837a91b3020c3f248d78faa1192447c2b7111d22fe0aa88be902f12c440b4857841e215a46ac015011d071629d813f0389234e0b7884b119f11bc465c5c50bb523261c28389002e0c4a463c3fd06c6112a462c3f1083e111245cc38b06a20e2245bc067052614cc11045ef84ee0ca4125824d02f621721b3c3290601082610483670bdd22661848462912b081c15c82fe90fb11dc27e887c910b081c15983029107133432f4233856a08ca43ec3990b010fae159886087770eec1f5486b89b6133c1a4486185fa0c0c102881c82d708640b5483f884620fa2dcc15b0b710a3e14782950d69171e10c884a83eb010c2e381f490bf007c1904849878e1c72420c2e1049920fe1e78444907b0adc41e47c186061f0417e48398782221241ac423088d20ce211879f05d21602085c7c51065007600e810b016120ce4268752905f1b0c26c86be902315141c9480d85ca2142404c13f08a11ffe13782308fe3007c0c547e18b52086436642c1856e0b0433542eb84de08ca088c2eb022105660ac822e8f9b0aec3d547c185be214220bc307082d1efe18384a508bd071622a81c50c0d1eae18182fd05be18e23d3c09304a5103e09d840e8f4717142e74793890e11423c8c5c30b4e063c0c6813902d208d412780650e9f024c056469380be0292270c2bb09c215d2330c53f00d6088222bc4c908ad05260a482308cbf04f42284213808a084a2a5c54b047d03ee3a384990d25018607d8061014d035e16a80d68c6b1dcc2eb462f8cbe0f1c395461d8c3a1efc327461d87660f1c329461b8c3619541e387208c370f141e1864e8c2f0d5c1a9838c804b009402e460f8cc204fc33b45ff842a08fa2fec4d306911796298874e875f15441d740438bfa010a2d7c62f0b5d170e2f285c28b6718d42d945e18c6a17822fdc5ff0bf517a62ff85e88b8b185c307452b8c3a14aa2d9c61b0a55075e2e281d6808716cc02145af8b5e010a2d8c5b100850aae13c82aa8f07)))) (q (q (ReplayFast.packedGroup 6 0x3b41ef858f082e1d02078c475070a0f542c780f0838b0ff43964111803e1d3c1d2410f873611041b0831a81db11142258825084e15e41b28319021e11f2056c0af0ada0144216800905da150429485250d561a5c2a28745038a1ce403583c10046073c33f812704c6094c39584a1003e238c44a89150d6219843dc813b0ba217042db81ed03e202b4076811084a715042a28745079e209412941c58a8209940e2867e84cb150434b85450e8a0994395801f094202a431785290a4a019c151822106421742132c4a5062e1b7a0e2c5410a8a1d141e480a9024e24d420082450c5e0712129c5410a8a1d14222841d04a60d22131c32911c6128c108836f0f3e1484291841d09f215520e7c529039d094e2a083c10a52094c45341c58a8215143a286970d56112c222835d084a10741a481c50e56128400f825311c6128c26785e684a70a542b486f4838b21541b5810f82f6012a057c051001202bc08785430a8a151c2ad86dd0eb61d0c17084230aca16042b1850706921ebc12283bb038909161e4869c821f002402880af0a821d8c3ab8545027e12643a2810f0e7201ac41c410f87fe0f2440340af8a52150c2a28547015e043c03583c10ab6159c2b185650dba1d6c3a186f306920b8421185810a0e1ebc0fc883507d2101446182930cf907e61b2834f0696012c22f80a308e2094a087c5450ab6158c2b287370e8603ee1a4847507920ff41c240518a52014403583c101f6043c2c88675039f0fbc15188c282970aec2ba410f815e043c2ad874c821f014407d80af078201ac29488ad0ab6159c09886f307da0a4c46140fb80a203ec08783c100d6159c2c886eb03f218f2087c54110d103ee0288545001202bc0a5824501f6156c132810f0e8503ee0a58051078201ac00485290a4a1d343a380fb057a04fc0e74245878201ac2a1821b0a5214943ad8751048a0af42a981cf844617442e785a50f120e8c4868450829702bc02883c10a8a150c2ad85650e9a1d6c3a1814b0e52128400f859706461d7a0a5c74d021f0d0418640af8a8224ec3b140519272156c028872f0b221cda028c9390ace156c2a2854300120bb40548529015e15240a5810f0b1e1d74131859100ce1cec3a380fb0dd61d2c31e813f068217442e7861b0e4216dc2d18789003e21642e0818b039e0142131c60f1041043e2a189390ab602bc2a485670a8a1d343a186f30cfa0f14149810f003e165c23b8728829724e42b1856508ea02bc2b3855b0a8e151400480a90296164439d86d50cea1bac170806703c617442e785b70b46098c30d87210e92007c056858f01261d2c12984a302d2118c09c818a84c712943c683cb062e10bc209414b8a8a1d343a186f30cfa0f14149810f0036007c39484a507962482057c9390ab6150c2a4814b1272159c2a38545001202a429485250732164439d86d50e8e03ec37582e1027e0a5410f85d10b9e16dc3c4826310b21d2c3548341112a186c39081070c32007c057817b0f4d0fe625084990e450e660a580d5127215942b185670ab6151c2a280090a4a1d3436e87430de60d241fc87550b2e0b84437813f09321d7c394880709fa007c2c0839908fa05a40bd818b0c3216fc44a877310ce1aba0a5c9390ab6150c0a585498a921d6a0a5c9390ac6159423a85670ab6151c2a280090a4a052c2c8873b0daa1bac17082950b1e1d2c251887d08c6117c1c583850272131403283e90b411d2623f849f08be155626d8348829711d406a80a90e9a1b743a186f306920fe41e282e110220e343948065010e01dc00f8007029623dc35780930f76219a2a4c5910e91098e29285488013002449c86890ab6164c34d40098aaa151c2a285430dfe24e410d85290a4a002438186fd0d96098c37d806b0ab61c1c01187810df2007c2c7870509fa159c41986e1020e0a3c3dc47818a8a1bf4211854307761c0a131c5450dfa108c2a386cb0a861c0c1e4855b0e0e163c38284fd0b02158c2b282e906920d941fe8440801314a40048263053a229a1ddc3cf0f01098e004859906f224e413183bb0ab607121ddc543116e156c3ad87290942007c2b28323877621ac19148b78ab61d7a131c9390b32150c131893b0eb611de3af834189520c5c23b42638a8a156c3a140098b2616642a385450a861bfc49c80a90436149400483410ab61cdc3a187290eaa0f24250801f027e098c2b183f9100d0d062a285430ab61cdc3ad874307aa237a004c00901e2108c2ad87370dba1d6c3af83c9094613f41cf8581048e11e2078c3190e7e23f43a0400981e20f3c45b800906821d7a45bc9330e650d061e783ff0ec903c6396874107aa00261848369095e0d0419b80f1063a108c49a838b073e002402f808c81e31df4078800b116d0c8e27e84a30a360d74191494589fa12a428d49338e5a1cd418b88fc8dff24ec49987070b221bfa499c93b0b36164c3a6430b86160e1a408c309094a0f2c18b833d066e204449949438c560c862f4832092830a74146893f85b21bca24fc4a1093e1c9a49ec59b0e9124ee2ad8938860b0c141a449398a821c6a49bc5290e6e0efc39441c58d361ca43aa81c50e6d043e2948525021d24d6200878c922b1ac41508762920b1a1436d86d70da201ac26348bd917a1d8a1dfc3bf114f07e4330400d801a0c4a00bc385002e0e2243fc789089d) (ReplayFast.packedGroup 6 0x3fa1d4c54f08ed043e1d4810e898f14f440240f184ea03c2243c52f0ef103fe243865e81db03fc07644858a7a20da23cc0090cc911de2438768821f14fc08743958a9a0e521bec53106f910262a6840888e304a43d24463801217fa1dfc42d077d0c4e1aa831288a3240c38a43ab842a19821bfc3ab06fd111e2628792887b07bc09e8881108d10a625a8857123e012a210c02b0195106e2e28468882700540034395890a0e521bec3ad06f90fb6438800683c30534230418f803e12840c741b983c206e21efc58b0ded0efe1e286a70ca10eee003808102ba08ba1d2c139055d0e8e03882348733120c23443738032001a0acc08102b10d9604d839c86bb05bc2a5434f8ffa176a1a0c06d0f0d0c4e0098312865b17dc3804323857e2232190c92900320e2a186c0c70ead0ba6253886310250b660d78136853b14c429986ba852b121c42c428d861212bc19b411f895e20b2089c52d0a5e1d5203dc02700f6047c08980c0848b14b429986c4823f00ac08f80c0838b206412441a78836181a087c3ed1181043621483a481ef164438c40ed808a03dc06080bd801600da004c1c512721514004810f048a24ec07682e1034e09dc0968301021a02f4131c8e70e85069e329865d0846163c0d3858081db24ec0878939048a0bb42a380090c06191c36e83d1025a177c01186d1118a03b205ec09d07a202f2122c5471276091436a85910db909162a2893b04c60024122810f12720b8404e85fc84c71cec2c88742848b19542c8865c82231abc15c867c821f0024088810f0dfe0f4432641a789fa196a088c54702221bfc3668939087a043a0d2c13f0f1d0446004864c821b214404c881481f705d448940f182ea244c0d540bd849a15f41cf40af89ce1192051c2e9055500d613c8175049d00261348009015e04342a18547006a028c0d386d904ea0a72051c10d015e00d42a380090a520444078828d0d9e028c05e85470012043401a80af022203c40d286dd01460a3436785290a4a098c07d86670dae019c24b858f04421b6c122820d0956131435641a58ab600d205ec3bf0da1028e078855b0dba0a5415082a30d921a7c33382db04021dba01ac545021a02bc004854101521aac34b874502ea24b405e8739079224ec3b1858f0ec212ac47f81a50f5e00d4463841d069100d649684ab034a1ebc13a8175073e028c265876b124e00d402b8448817b1504004810d0d5609d434b8175125e1bd42a28745125a02f43958529077d02f61458293017a19fa14ec2e706e61ebc10585f4851b0f3c46f42638792049c20085de848b149443f85ce81f7158c07d410d8a520914086854304c604342a185470db202bc34b81a7084600241e4839b073e0c6c051828d096a0da442b844107e223ca146c10d0d2e150c2ad875b0e0616543ac426384c61cca086c10d0d56151c365855b0b261b72086c245001214a40ba893b0a8a043414686fb0dfa19842e887ed0b4a1e0c37c428d801205d4004828d0fda164c49b428f87822122146c545015214a43968411114d09962ea847c821b24e449d824500120434383826509fa16aa132c17508f212ac2d5410d801209944968593015e108c1e4839f012614a42928729078e0a3411085d10b6e02ac083810d0cfa1004222428d8792019403387d10cf909962a285930e8503ee2b280fa84c70f0445342458a82098c12288bc83f3086c0fc828f053a1b820fcc1f90e0d098e2a082450ada1c2414682d90de9094e39b82950dcd091610d855b0ace2504383828f0dc107e614686f2839f0af405e40af815e07162a18714834f150c2a2873e815f02bc49c80090a8e069c07886d4834f16442a38939034e002449c80f1015d069e2ad86dc8223180c078c17505c209d412540af8dee150c40f893d0a8e02bc2cd86d4815f002449c84ab09fa05d423c40ad860a0cda035c47508c50026004868a80a3078c371400980120bb402880af127201ac2a38023015a0b8436883f101db158c3d040ad85da008c2a18565021e108c2c085630f420714399406b8012014449c80ad015e01ac17082e30a8e180c21187af103a11143cf83c9120901ae0048051127202bc2a180ed01e201ac399858f03f103c60048051015e02b449c854301da03c421185810ace069c26381f90e660f040e7811083f301440048939015e02b407680f10846160428384fd11761ebc41f41a78ea213f42c7875281e3151439e872d00d603c2076c565021e108c2c0856301da0d22087c5450e1d03c62a285650a861cfc2b18349093204fc2948525098e088c3a085cf09fa0d8c3c4832d08a2069c2dd40ed88460f24122810f0a0e1eba056c0af00a2002417680ad0a8e158c2b280ed0afa0b8417282e30c060d2402587af048a0d943688023088d03b605685650ac6150c057805100120bb407680f100461e8439984230b02071627e858f0e6903c60048051015a03b421185810aca158c2b385470a8602bc078806b0782073c08884fd038a23b2088c4230cf21bbc093863d107e174418d87250b6e04420e2c4230b02141c3d7883503f20d22078c0f10846160439986d10692141c0fc842081e30f2423a838481db02b42b285630a8a02bc028800905da0d240768023038903b60578545015a15942b183490a861cfc301800900a202a4078872d00d60f040e78673024e)) (q (ReplayFast.packedGroup 6 0x8962af855d0692101c3864119823208923a5c11d00951d261b5812f08911d1e18b83cf066d17ce224842710a102b61b483d5083a0c5c2f980ac8e7f04b4062473b805a2072399c369010a09f409680c5089604041f8885111e51cbe1f083848e4b0d8c1fe84408b770f542dd405b888a016c2204721880615d2081c3f30866040c215471586d2148a07cc441089603e409787118096214427f85208ddf0f6c21ec12d0895097612e843c8b971534377448f891e172a31dc2810c75178e14085e2823309dc08c403387aa00ca353c54d0d4d015e02280568c1f12d4307442185021082355c1290d550dd613b83748c6b09d431a43ab84b20eaa381c3d510a5020e1ec8082885b15b412243dd885a0f721bbc42d06ed0dc6216837088931124388444388861c42222c4450e21110622087108897112c388412b82561c42097c12f0e21045e08b87108237046c388411d823a1c4220ec41d0e210fd61fa871087e70fcc38843f187e21c42096c12d0e2110de21b871087930f2438843d187a21c421e7c3cf0e210f6e1ed8710886b10d4388443b88761c4221fc43f0e210dbe1b78710887310e4388436b86d61c421b4c3690e2110ce2198710886310c43884425884a1c42213c4270e21107e20f87108847108c388436386c61c421fec3fd0e21101620287108807100c388436186c21c42200c4010e21048e091871087af0f5c38843ff87fe1c42093c1270e210f561ea871089f313e4432466589ca199237fc5510f460ea237ac46f1196090a377c39111d61a9a307c20d0c1d1bae1e3887a87230ecc1c846df800a000c046463b8f6a05cc43b88008bc7178c31d423f88d61e5c10c823f050a05a40d781e88db309bc11a467382fa092a317c2190b51108609484208c3f0a9c317451388ce16043da8513060112b6139847106520932078c4ad006203c22eac2a1099a1752307c2810c3d16ee2dd80791261040e08182fc8233183c08c88508b2b136433944cf84e6133a28ec5310b2900ce3c2803289a312ac10684d109f21472155c32905551b563da80c88cfb13940a384648c87161c0e441d9842e0a4c10f40f383b203ca307c225121e0bea2f1c5e30cf9095e1708642844b09dc3e041d183e6183a07ac2930449016617e81db01ea0162010c16f04ae085400482430d0203bc42388e903a2013c01046af81021ab648b80068d57082c25f44eb837613aa354c27d11411a9e1d9887a88ef097c09e84768d3f14c41e085588bd70a442f5469d8942179a249c3cb07350436249809d07a20432017c4b506da00ba34bc06705461e1a233c50105c616020f3c46703cd12f623384bc82c3058438a45bb8b761c52243c4870e2919f63ca871488f711ec38a42e985d21c5207dc0fb0e2919e623386968ceb251438a40f181e21c5201ac0350e2902e605c87148be717cc38a467391121c522f7c5ef0e2919963df87148b3b119c2ce400188ce00020bdc17b0e2905e60bc8714862f0c5c38a44ff89fe1c52283c5070e29140e281871489f313e438a417582ea1c52255c4ab0e29129e2538714895b12b438a44b988ce12e2252c4a50e2912a6254871482fb119c0be450b88ce142a0bfc46702fd11f623e87148a13119c28444fd89fa1c5218ec4670639143e233850e896f119c25b431b88ce0c6a31dc76b0e29128e25187148977119c25d45d5842a096c2ea81410c75197e10684b10a45080617f82fd04020a0a2e5c01f0b950f4e1de888287070ef40d9438185020ab431782fd04160b5a0f3c1e70a1d0dd6018809d06ea20043da415187020e0c06540af82a202ba05dc7b5017620021bac3d306e9197618182fd040a0b5a32ac2fd0606084416b45b5857a16d22f5c217028217aa25ec36d008e12d429084bd0af1190e24480a28c7b009c492440b8816136415e857488af14bc24c85f486ff0dfc22b463586060bf416f84ca86fb0fbc1be43e790021ed4060423380fa09f411940d387ce034a009c01306aa0c52302c5350c0a0a52317c30305f604a416b461b92362472302c4cd0c09089e204879b044d1866299852f0d7d099600485450d7905860b0813304c9183e09d81888bab14f43d845058932156226bc53d0f150abe09c82af0ba9135609d821504ae05bc28284d485b3086426b85dd047e0a140b482d88bff190414582bb056e190c3228217027617fa303c3a7077a124432845ff840611e2138c271105513ce3e284648903120427986008beb0f142ac437f90060dfa24ac1f3092917ae24b85e784d20f1c23c45df872e23ac2ac45d58e021a8409e86888b830b242e345bf8ff221622ddc7c90ef9029607a80a48b6f055425881ac88db1514245846c89ef09bc1254043808613da2d7c4db0a4516ae2c581c88b4315643ce88a887cb0f9421545958fce15622bcc36d10e915a604a870e8aab1e644224553842a085c364433b8faa042c2688752805f00bc19d454f8fde0d222a4c2150d9914fe14d84788a4b162c0e485248a5301a43184495892a04f40c445258b261c621d7c55b0ace1bca1afc5c902ce0eba0ccc1990a3d015e42b8056867b159c38d4057805e0172019c3050709002e184833d066e015c019800b11310c2e2d785eb06bd005e00b87ce8107020c18544e78aa218d434044cf8102057411a448782ea09e442d826488ef125c24340ff8a86) (q (ReplayFast.packedGroup 6 0xadc17581c9010e00740a680f38212161c08540cd877a14c40e4854108fe0adc00e81eb03e6043406685a30c52156412a825f04da162407982fb060604bc194410d8392150423f82b7003a053400f8187030a156431087970a9603cc175810902171abc32d4109856e00740aa87ad0066128c084857481e703cc3234109856e157408c83fb045503360f982b7003a072406680e901e7245c3e440e988fe0adc00e81550f5a00cc07488230cb6191c251840d045503a600e813904da062c0b487c9056e224436640cd877a14c423f803d09461c5a000c0b1010e00740aa81c900021a3425785870d310006298847f056e00740a6815d02aa1eb401981c90abe15742b08001094612bc2ba80070dca0d2448b840d080608ac1df803d0d9d00060a6815d0d5a14c423f81550b0e1f24393865b0de212941e0803d00021b6a058c08700660724058871d095e02d62c38734800309bc00082ea816300740aa80330d1e0adc0ae814d000e245c328826d0ac21b9c2ae855f06921eb409c81c90b0e1cd4251840d04561b4402f87d3091d021e15b87ad0abe157422f80b10691018e15b87fe807b150412f889700bd007600e803d0d6d017e12f835c807b00f414580b5104500f62af855d0692018c02f80cd007a0d6c272846506960d44134830704aa0c3c23081c9010e080c40b80ae819b173403140878ab6157c2ae8561010e03340238045025206d4074824f08e604341f2858909d103a60668129008a025c00380e9026d0336194824b049a026404b804b02ee001a043c6ab0555018e272846108fe11941a8834b060e00f4019801d053a07242a0856100c6021c11087730b12188c2ac83a7051e112c09686070c9d021e10b86e70dca0ef428e406389ca00f4019856100c6085c206808c80c71394232830f06960d6c01e8033039215840668817081a019404680870d560aac07980630c42161c098806d0e69033602f84e508ca0c3c1838461007a00cc00e829d0392156c2af855d0ac202d415e80cd010f222c0988775010d0336066858902590336046806508fe0d441a58541019a03cc03186210ab216241d3844a81e7199c03686d0819b09dc0668099013a025c1f2800709d20f7406580e9006e04dc02381b481d305e412384bb10a20c02066c277049a093c06282df08e604341f283dd09d1018e23587970c4e0b442a58093050e0a140b480cd035e04dc0318006816b139423280b186a215d2046c6e700da19a2043c6710cc218fa03bc0490425017e272846506a2052c01ec033003a0a740e485410abe15742b0805f0b560d2434486b50df61b84272835b04d6085c232830706a21be41de81b30c5a1ef443386a112020884032806d0cd60b0c166803d01d203cc075405f8b56205c03b81c8803b072402f8237056e007440b858b00ed007602f823504aa208c2728465046e0adc191846108fe0c1c0e48541006615842c585890b0e1a2416086fb0df21b8435087050a620ef42ca81b30c4218b431586250f2e169c2f4835d0d9609cc325801f00d202c4192801d02120c2c0d881ed02da0b4c27a81d680ef161c382405f8392208c272846506a2017c114857480bf08c415b83de8067157c2ae847511ae017c22c8823080e15d40e483df0aba157c23a8823080e0e34116803303920af426c405f8aba157c23a8750806715742af84750eb215742af847509e612c42538157028e06540cf815500661fcc04340338aba1e142ad86790aba157c23a81c909220e341d380330b0e1b0a019c13903920f7c299806508fe1584019807701aa09a4046855900be18b412787bd0aa6088a03bc0770aba157c23a87ad08ca055c0a38077096207243f98087015f161c32d40878aba157c23a87e5071901de36f80338aba157c23a88d700660af42ae855f08ea1e143ad84590ae900ce10d8033016a07242c6815e806715742af84750f0a0e342b080af00ee208c331866909ca19f4148821708ca117c09c801508fe00cc00380730bce18fa03bc55d0abe11d43c2838d11ae01dc04387f6816b15742af84750f0a0e34226810b08ca117c00a80b50962051c478867a816b02d405487170816089205ac55d0abe11d4226810b08be1e141c6821b016a128c32d807f0cf51b7e10d81c901aa13662c4815f87fe057c1eb849082bf15742af847507fe0e341a486df09ca11942ba80150576057a112c55d0abe11d41bc821b09b21194112838d09c2005436f815e806715742af847500661e141c640338aba157c23a821b0eca03543d6846503920054019808d0ed202a40a380b5094612943ae40338aba157c23a87650f5a119409c856108fe01cc1a4840709220e9c01986e50c9e085c149826908f11da62ae855f08ea1eb420984648ecb0724019866f08161d762c387268067157c2ae80330bff16240e445d386c610f205ac55d0abe11d42e984d908ca17fc3fa81390aba157c23a875b08fe158414582bb0ae612441c6889b074e02d400a815f0266093c3a7c5530e9b196423c45ff8aba157c23a875b0ba612bc23f85610c921e14327874d0c0e17fa2e9c55d0abe11d43ad847f0ac212ec019874f104619243c2886f0e9a174c2ff474f8aba157c23a875b09761d3c1ec85730ec91d6e2af87598aba1d463e2845e8e9f15743c2874d8abe15743e2857484570bac115800111a9) (ReplayFast.packedGroup 6 0x1ea0a7c12d07ae032a07dc09700e6036a07ac8010da9036e13c83e680c7085c07a404d8652082c00788010f6a09e401580c1002a06c40af84bf0382036c0e2402b801e09e40c9802b06520922007c07b001e013403185870e81018e03d80fb029e09e403180c90b120f4203dc2570e35003e12b871b0b1209e412b80fb0c6a05840b8814f00c60324060804d041a0c0419483d102be22cc25f800f0352160c02082bb0e85013607d814f04f2018c060806502c205a431a8257006a0134018824d05de06b40ba819700f61cac3b08395116901ee03d817504f203ec0b0814f00c603040268031049a0b540b881fb0de21c9c0d18223107507ee03d819700c609e407d8635006a095c0b0814f018203240268031049a0bbc194838f00ca05a40af84bf001e07ec0d4839500820aec2c1872883f707ec03dc0fb04f205840a78063018205c40b9807a834705840b48197006a03ec0a7827900c60304032839502ea18d412682ef035a068c11d8676834700d40b0816904f2053c07d80630182065c03281a283f7018c13c80fb0c6a095c0a780c10192013412682ef035a0ca41c7815f0962160c25f8755001e1f340e2c04103530d6413541a3872a14c42a6846d0c1a1dfc2d9837d042e1b1401986be832f018c13c80fb029e032402683d70e1905d612b85870e3504a63cc846c80c7058407d82790056065c1b3403180620f6c064404d806a15340a7816102e203ec31a825704f204a40ba8031019203041ec81a3060208343b082bd0e6a16143af88b300c60e0433d86c30de2013408741a386520bbc25e82cc82eb0e3c0a780fb04f205d40d1832900560f7406441a3829e058407d827909120c040e2819707ba24220bac175029f05840b9814e82eb05840b880fb04f205d4180832911b211c20bac19711b203020b0c0fb0c6a09e416184cb05de09420a7c099048e1224025412984ae144416640fb83f618ea078c2790602242426540e38f6a09e4210885d0189013610b804c80f701ec458403584f205d407d803501c6068a01ac03501c700ac2f74035806a088c3b640358bde011c01a80fb0bc605d413c845110b60b84071814302c2130428640e382ea09e442d845105c2093c04b85ef0252011c01a813901f6178c0d480f1000e0054008814f004a032c243850d068a0d1c1b8886d07ae10ec071871705a6161c33f86c70e561d1439c86b100da0dfa174c7610b061d7a16bc58711c61d8a169c5870ead0b362cb85890ec10b0e13c81a30c760b060158366857b14b429785330ebe1d4c44786c2831f0f240c742b18256046c02542ab86d6012a148c36b08950a1e09d84a108f109fe1ea827386d2112a135c34306c6227c274423b896219ea11bc3db0be108c61b4851a83f707ec3da422b84760e5a112c2b1056e1b820fec12d060106c613a820d03620bea0d4c27502ea24ba0acc7b5019505263f581590292001a0bfc06700120fbc1e087670d3d009e0aa827f0006009c31e84cf035207f40bf422380e2025c2564035806a025c174422189162294353421f84fa24643f583ba8427117c1a5851a838f0f3c0e341ed87d213a20ebc11d084a11220e3c36908461d24233874b089106e63908348836b11141a6844883630ca40978634835f09ec17d82fd023a132a0cfc3510829063e211839a830f06e40e3418580a60c0a0bcc11d025e012a0b6c36f0891057e1b7843f06cd056e25a871482970aa432e82fb025e0b5a09bc3b70e5904c61f984030691043627c83f30691042e042827d01890426042827d064208d2079c369015d03a61b484a9079e0c5c057874708960cfc217849a819b160c38d40af825e0474388406b8cae01aa056c317092612a4056408787fa00f61f883488067000400ec5ab0ded00062af855d06921eb401e800100660a7400e8086811b04cc0be401d8aba157c1a486b70392150415e85730516007409c80330ac2099c04687730c46161c05780cd01d2127c39383bd0ab103a615e82670ac200cc00e8139051602343b98623026215cc0e485410b0e02bc066806d0ba2169407481b301e6085c37240f3806615cc074828b0f5a007409c81c908f211fc2c483630a4618c417c88510e3e109427440e9874e0a3c1de83b90ba6193a066c2670dce1c7439a82170d3a06cc32883a70786174a058c363089502be0e485870066199420b848d015e1cd2046c21f043a085c04640af8a82161c2ac869f0b120e9c32d83610879021e34580011046021c3d680af060e24aa057c0b1015e1ada058c7ad09620834451845e815f0a2c00e813900660724057875d0162127438b40b18b0e1cd41e986da815f072400e8157028e001c14587ad0272158413a86430e4e1bc410b80b10916179c2c480af0cb604b422f82ab00560d541a5820b00b902c623d817501420c62057c195049e025c05740878f5a00f62ff87208003000400e81550d1500060e48541000202c4043847f056e00740a6815d0272158401e8007122e1924136801f0b0e1a7c378862d0946170c42180e8807b00740ad86a3016200041de853103921504043847f056e007409c80cd01e61f2448b8587007a09b40c7880f0d3d00f623f86470cb600f425140f38002072404382b7003a05341758109003e03ca084c26f016200041de81c90a82021c23f810904da1a7c3c8862c8213))))) (q (q (q (ReplayFast.packedGroup 6 0x71c37d400b80160c6c18e819b0f19002e1d3818f0c3a002c3a041a78d3e1c320cbc04d032700cc38c4121891a097c2a385bd0b461e6431487c30ab10136326848d04be151c0c986210d3e1c3412f848d0a8e064c31081970c9a069c34f804d078e0edc09086010b9206a430e87030e8506a638c852f091a0ffc05080650bee113c277813d098a1adc35182bf0ae904863aa87310e061c8a026c16f091a097c2a3869f0ab2149c089852f0c321f0c3988613033a0ffc2ee873d0ac2212c1e486e305a201340908756834f123412f8547032a17d422b81130b12068e2ad8756833b1e6431086130bba151c04a83b70486149c2ac4197832e19320cdc3fd0ee1065e296858f0b26164404883a7078e0edc1e0870d019a04cc38b870b038e1c3a099c6fd0e0a1be4211856302661c9401e400b895e002a0cac62103271e643ee409184be02420c8c32905f504c62ae8130815f0da425480ae830f13c40ab41758946136c109417384121a8a0b8c1eb03de0596291816189ba1a8a0acc3db0e91055e2a1839882530da4094410987a204220a9c5610ea90436201810c82a30adc10f414786d21bba0a2c20500ba0bdc0c341438a7200242d4413586d217ca099c369088104a6158844882430ffc1c2842307360c9c220410f86c20d2207dc2070d4503d615486a281e70a5435140f1856e09f409682fc81c70aa415d86f281bf0f241cd40dd8b1e1c1406d86f906d2008c1338009095e148c28d81df01ba123433a80cc81bb14c434f85590c960e9c158844a81b7099c00485310705033e2cf86b6803f007c4a140c78a4e22ba05dc775068102de1ed812d019502d613e8085005a0562059c179088a112c21382aa81470ffc079827e81430f241c4409d86d21122026c04d07920e24464801706a607242ba82d1051608b416c40918a8e123447d4083894209b43f8405980b20bea02bc53300120e341c28065074e2272026c3c9070901061b483d50b760c74146403587ae1cfa018c12307ae1004222402b8a0205e400c881d0afe05b2012c36d00ad006600c874b060100660978300802b04a43104011805e0064214400f84f20044015800f033602dc1604011801e09e40128011013a028406d880b082500460078011016a025c02084130082004405a8097001e23440088279019604840208031002a02d404b8093004a00d40078139009a183c12b800702a6020a026c01504ae0b32020c015002200d418e802504f201ec26581ab00620de40078003026a051c02084b5009a038c21082dd05ce07a42848345062a0ddc19c404d804a09e403d84cb0356010425a8015002202d4059804c8083009413c807b0996003c0a3803504ae05140188015002202d404b80930272010406581210107020c2c487448107020c2c4830c81071ae4395866f034e17e40874041828a051c1bc8139012216442da87550e52031c3a140158022009413c807b099606ac0078035025a00540a38041096e095c0ba81fd08560f84194836f0895010613c800f002204b406580b5012e00c41bc8015028a024413c812d019603c431a832901ba0a4200ac00f002209e409680cb002a21cc05a4011804a09e402085ad0021010605d802504f201ec265803106f2003c00181430106183c12b83dd03fa057c0d88329097e06a402080df07ca13a2041c00f028e02ec012827900f6132c0d58035096e0f6c026c30105c20b32008c0bb004a09e403d84cb035600c41bc8035001e001c1b3815700220cd41ee836f096d0096007827902e606443da804d048e0c02008c011004901360b987b5009a18d2031c2e10e35013600780db045a013416a82e10652005413c81730f6a03240c8819502e2018c0b288b3001e08b401982c480c705cc3da800f032209e43e681c1097e018c2c8815f11c5018e3b185890b0e057c3af404d801e05cc3da80ce806309e4018860b0f6a020c02680a3000e088c04b829d0d76036c032806f0ce2018c07a824880c700d42a1800f02720b5437382170986018a07ac00f019f064413c8300814700c4305800f04f2028a026c0830c16003c13c804d0147005406d80990996012c0d582470911020e00782790266244440d407b85be0942026c0fb000d00c601a800f04f201341ba84b5010600c43f4807b019e028c16640cf806a0dd418e83d9067204b41b5832901e102d613c80f4814709e417083ec80f709e43f483d9096a003c1b9832f00f60b34170887080f709e40968151089500c613c8035001e01341ba84b50966020c39a8597025a00c41ed807b01320cbc00983150d560d0c1a880a30856110a03dc279006a003c0268375096a12cc041831d025a00c41ed809706721db4003836b0286028c03d873881070c7400c801501061cd42cb812d046d020e1ec8083029e108419c834d06ed01ee39a87310d761204352404d801e06540ce803504f201ec02680b502ae005400884b704ae1ce42c4812d03fa032c194815f097d02d60078195033a00d413c80070286051c42d84b704ae1ce42c48583025a07f439b8329039e0dbc0e286aa809b09e404b80a11002092442087b50e7203242c4804d016901ee03d816101f609e42c483d7029e01fc067800682eb04b40fe816d0651033e096800f033a00d413c8143028e12dc0fe832906de033c2254161801e09e400a814f0b12) (ReplayFast.packedGroup 6 0xfe13e83ea805b00a42c38599005600b40e48706805b00a40f986a303d6161c015831d009a002c246812d006e0bfc181827d0392008609680a90e521d8c36283db103a0b8c010836b02b200b402e80b30eaa107c19c80390612067a01bc6a30056013400580a9091a097c14582bb05661ca408882450d8a0f6c0108755007e0d0401b8736807f05bc2468547026100de3c38065126100ae2c78029818e03640158029006e151c296800b0302164c38086b501160ea4042860d0ff200fc37082af065900fe10c85b2806f1c5c01580c702ca00dc01580c7009a0104081870c806f036435b402980560364063852d009a002c0b7848d04be151c09680f3089a033401481950fbe0f6c1b4814708920f844798583026a1b1a014c0c70a5a00a41d38090805303cc005827d009a031c06c802b019a14b42b6831d030200a404883ad0e1a021411a814f02ba00dc1c5821106de116c22e8522805304b413e888506d212bc0a3804108920cfc19b83e111e610bc014802d033e214401f82b500fa0382066c00b009a151c12f848d02de14b40c787270d860f6c09c80cd0e6904e6042893081e7002c026812d01b2031c09c86c30ea609f41d4860d11c61fe41f580f28273002c026812d00560364063852d02de123412f85470272065435f83db06d2051c1d4844907c218342c187f90d8e022c14a813507fa153c3514139818e00ac3ee804d001604b413e88850d46151c12f848d02de14b40c7860d0f321fe431082950ab2160c38d8723074e0eb409a870d0602021439d814e80570364063804d00161d0435e802b0e7a0ea430685930ff21bf414a812d04fa2214351402b891a05bc005804d0aaa14b412f85470b7a18842ac85930b061c6c1d386fd025a09f43bb802b10a20bbc213851280570c04015881d06de1124225851f0c2a209a06cc0c7063a0364387411f842a14b40b7848d04be151c08f40d9842a14b40b7848d04be151c06c86a3023f0a8409c40d9823e1c5c2a3825f091a05bc296818f01b21c2a0b2c54704be12340b7852d031e1c2a06cc04d001612342a383db06d20a3406c804d001618042c985830e36059437f856f0f2505961b48701028e081c1f883fd0a9d047e38b854704be12340b7852d031e002c0548021023e054e2ab85bc82731ecc098c5570b91047e08f873102070eb4081411f8a8e097c246816f0a5a063c0268103074e0eb438e8369095e0cfc00d818b031a04ec0f58164820714b404840c7863a013400580a902de123412f854702061d0c3af80c7048a1b140c7872907b60da40108755051a12bc39b833f075a047c00d81210e0e05c40c64021875204fc30985dd0b860082063c743009a002c0b7848d04be031c383812d04fa2214351813102261d541d4813d0122184c1d685c30e1a062c042801b029d04c602680c70e0e002c13e874302de123412f8547023e1c340428041046a053c394813900360ecc090818a823f14c41d6818f0ab21ca43118241028d031e3a180c702a61cda063c743009a05bc246825f0a8e047c098875500821ca4063818e8263002c042825f0752184c30685dd0ff21704379852f091a09742fb83a50d45047e16582c9127d046e35180fd0331040e38b816f04be151c0e481030b16046c08f854b033614cc246818f0ac21b9208fc53302de123412f85470bb617141d4811f031e00cc391411f80661cf208dc533042a151c08d852b0b8a00cc1d48700823701340058131028d040e0e48577009a05bc12f811f02060ea404886130bba152c2c5819702361af41d687030e19046e0cb804d0016046c38683ad0335065e005816f091a097c2a38195032e066e2b086e8832f063c1d686f90d521c32081c04d001605bc246825f0a8e00cc08141958d7a063c35c41038aee1cf435f818f0e460f6c1b4858b0fc61c042258449056e09f4081411b86d20f6c1ff808504fe11041fb811b0855047e0b7848d04be14bc3e186130bba00cc2a5811e831f1f2c35341538a6203361d68090811714bc04883ad0e19013602683b10b22162404581c90e85022e2cb8591009a0f0c1dc83a700160334226808b0e1a054c36286b9031e1b0a0a9c085006624c4394408b819a165c026859107860ee41d3816f04be151c04586130fb9022e10a85dd0486024c0a980330e521d7c184808b073d054e0198736819b01341dc870d0b1201342c8859b0786002c246825f0a8e0334049816f08de184c2ee85c30486065410c83ae823f054c37640cd8b1201342c8859b07860e9c005816f091a151c23786130bba170c0ca83a1019a02a42468197023e1ada0cbc31b010a0e2c19587db04fa156c383419581521d5c3848763023e1aa4363411f827e0082026c1950242002c0b7848d04be151c2c885590a4e14bc3e1859b0b2e162430986110bba17ec4258243058e024c02680cd83461d52026c16f04be151c0198531091a1d7c3838737048a1d8c13e8085009a1d0c289841907221ca41ec83090117047c397886a809b0f341d089310635002e246825f0a8e193402680cd00160f140ca85f50b22069c3e185970c2217a442f80330e861d7c12287290f1a0f2c257893107c601e443581e10115063e417811e819b05bc246825f033a1eda005c04d0c9a123412f81810a8e065c296858f032a033434f85930ab2002c14787350e5a)) (q (ReplayFast.packedGroup 6 0xa8447040b9878e1c2a051c10f0881017e13e82a705f9008605c84ff02f6017c0f4401d878204da000c55f003a00840b1800100660592000c00102c6008405184030202126424b8349018e1a32080c47f021a1a541b483f88147058c01080a311a611fc2ad851102e20cec34a857507f20a2c15b8369015e031c07481470d7e13a4291834904d61cf432684190856040417a8123049a1b5a0b8c1630042028c469847f0ab6126424b883d0d1a1b041b480af018e03a40a384e9069209ac348864d083210ac08084df0e42148c14582f5049a048c34240a388fe00cc0b280a307f21a3424b869482cb120c246869482c70084288803302c6122c241833b01661c8a0b1c20d004211fc268884d0a460d8c1a440218aba00820acc6b30da21b3c3428553077a0a1a0a9c267050d0546036825b0f0e1dd431b41318d66179436940c786d212a427c40b3841a056a010c021109e156c38d85410692100c1b18721081a00cc14582ad056e19b430c80b30c9a09b406380510b921dcc3cc86230ab20e9c058817905f2147c278846909fd031e15b86b68167100c01980b306c6156c09680b109d20e9c1e8842b04d604042fe86b70302031c3a74021909e008415b81b88043008435b4119826207f2010c349080600cc30c884f081a19b439082ad051602cc1b181510d2a1a1c46e821700420e9c3a684790406051c1eb868f00da0462010c40300661a5405980b1025a19342f580210d1a1c0c3474151816600cc2ad871b041a056c291851f0956079c287804902a2054c14081fc82a7150432680510ee6188c2ac86eb074e0a3c3918141098d054612a8269029219320a5c4830a8614bc47c4089811219b20a4c85103f9046600781190d1a0a2c24b84d6828b14f400482670a0903160ee80c480ff01fc3364139868200c6018866c826b10043364127824e19b2099c6e3027e0762098c2ed05021f6434140b58a66219a023c0470169048e1af83aa82430d8c2d7403f807e0d22002c0050ce500460228579005e0044491411f8a8e09842d0411186a60d5c1c2410381b20e8a07ec1450d4503ce0cc86a281c7052c3514077837601da070c7ab0d45037610086a281b306ec0b140d781fa1a8a066c1830d4503262dc86a2818f06ec20740bb8c721a8a059c4e10d45028606b86a2807300e4351409183ee1a8a045c1c30d4501c60dd84ec807700ec351405f837606da026c1cb0d45010e0dd82c48083134c351403f89c61a8a01bc2050d4500c615c86a280530acc3514021801209a40f187750d3d006e0f981f10085002e026801b0052108c00583d102de123412f8547006200841d780288043013400d80290016123412f8547006e164c010403788460f440b7803184320e7c04986f4805b0a5c10c816f1096175c2ed85e10c66168c1428571037e06f40c44021809a006c014842300160f44016812d004100b601485670dc100a6014802d0e36162c2c186e10ac21c1a016c02904be0864016884b0bb617143ee402d859220a2014c48d0a8e00dc014801b009a002c12f802d006200fc16b803305a500fe3a9815105d100c613e812d07a20604018803f0422214404d861a807f09f40968181047207f430f82c7051208f4049861a806309f409683d106d2051c22481d7083a21440fe88f30c3e0b1c25785c70dd900b6005802904fa0134096801b07a205bc12f844d0752184c2e1802d0062021408480a101960e2c1ff832b06660ba439984928063097c0b7800b00520ea430985c3005a14bc048827d009a04b4176870d077a00c4393872b0b06017c39482250caa1b92018c25f02de002c01483a90c26170c016827d009a04b400d83d1046600c41748369028e11240eb83e10ef6214430f856a806300a402681c90ac20adc2ae855f00be0d2437884df0e4100b613e8511092a0b5c35182b7029100a601486b680570d341a4402982de123412f8547005600a42c585930e36233c2e083ae80570ea409f890b0c1900a601485330016013400d83d104be00ac382870100661c1c08f85830d461c2426e84230ace00b40fc866b00621bec05d80dc8063108c1c7839b02660c7c18d402d8062048c37d8023088900ae246854700561c6c01680378836176a016c583001601340968029042a006c1e8816f04be151c121884b00be024c1638717005a0bfc42881ff084a04a418d839c805b14cc0b7848d0a8e0a2c07186a302622382015c00b009a085400d83d102de097c2a384230056090c049839e8057123446740298b32163c2c3801b009a002c37b83d1025a07243b18423004311144188448803700a42c381c9005a00a42c3859900561444026800b02de123412f81810a8e08e43838763025a008435180370d8a09f401f80410116024c053856700e21bcc06582190036221c121408b8a8e097c246816f001601340158743008200a42cc870700421a8c01b86c504fa04b401680c50192021400d8737031a0eb4090404187ae0f6c39b88090e5100fe02482e500ee006201bc16f091a097c2a3815303a10086005804d005216640158707025a161c3b18743091a097c2a38511063a05bc0dd803f048a063c01b804100420bfa020c12d10c207dc31c82f3084e1604260850a805b00a42c3859900560134005816f091a097c2a381f30d4600b40e487430e0e1d8c0c7812d048a) (q (ReplayFast.packedGroup 6 0xf638c8221007a00a402d86410b1e196c0f180fb00c205e40d480ad836e079c09c80d680c303ec17f81ab00c2074202dc029025a09f40f4403d844202b402d86410b1e04b41eb871701f602fc05880d3036e11140cd803c81a702c409c801281630ff405840bf825a06ac05f81d080b702b411c81c700b60884389858f018a1adc15181d5074e034c05d811d03620362069c71300b6088405684990b1e08e40e386b7054615443b986230b9e168c2e487990f2e085409f854705da034c09681790506196c0e680e302ae1b8c089804f02de02ba069c58f0472071c06286b706020a0c1eb82ff01ea12642a382ed027e085409986e30b92173c3cb87990b4605ac06981e302ae013c0b4816f01f20c6423e404f88c606240c582cf009d034e1eb80d301b306dc22284f107fa0fc400581ad0691034e17f828b03aa085424c81230272098c1d9872700af06341a4830507fa015a062c1a30356074405d812f018204cc37181370b9102b611c81c700b608841768713015a1a3c341864107de01b4011858f04661c5c0a3868c815b08e40e3805b04421c4c24c80ad0b1e034c03780c481a704b40bc86510c8a196c0ce8117036e048c32940c58472071c17f830105061c3435b84990a5e0bb408b8023021a036c1d3870b088a088c0918262815b1c4c24c8221058e06ac0e880bb025e163c060813f0546085427380ad08f2194439a83a7017f0dbc0958123037102b6389849907de01b408b8233017e194c32780ad0cb5030636181e300c102fe1f782ed00da008c119870b06d61bba02dc22100b600c406080bf040103060d580bb03a602fe13e864c80c30dbc0b98041041e04e41a4405b844208e40308031024e0bb402d868f0d06190401180bf05fe03ec0f940bf8062049c0d181ab03a206a405d80470605016e01881270b1e016c17f806f81f61c5a02dc031024e08e40d181ab03a206a405d83030506011c0de81bf0e2e078c1b780410691011e01c80eb038601bc05f80d300b5010e096827700c60bf419e8042808b04b41eb810b008a011c08480a6817b02141eb818d02c502de0148190811f06c4082407f83d602ec03ec0990bf9013e02781f480bf068c02f400d826a049c1eb807f04ee023c225814f06960cc400640558376049c03e827d045e074c05b82fd01b203b402a80c08113066407c40618442049c018808900c20a0c06e80c50605018609a8221024e0f5c03f80bd011e112c072833100c1038613b80e080e3044403841578a8e07142ec8156825704ac0b6418387de060a119c0090a5e125c1de8892846304cc35b414382861c62061c041018505fe297817e844b066c0d88431008104a6024812884470f6c13942218a4a1bda08dc19d0235036e09f84990a5e241c06d40c382e60d22030c4450186048c0304205895208120f0c06304ea23d40bc41c184ee07f207cc369095207040f080f8825306c40944219841a12ac10341e986060bf4062c1ab017502f609a83d700fe07a203ac07501d5015602a80bc816f04b41ed80c5016d06e60dc844a808f0f64023409b87a2109404d81290c35084e0cb84e8842306dc0d88148841f13a40f0851e8417048c0db41e785fe10e428f41e389e2002c0cc40898112079c09a838d07aa078a104c2610a8e0edc04a85590f3a090a103c199040b2034012419180c60162070c0e1022a049405d819084030bec17e809102f1039e09788ee80eb049c03a84e901a6039a067c6b30c8a033c0fdc0950bbd07e6096844883ef0f440d8836482af048c0db84f102ae06620f9c58f0e2d07c600084ea83df084418041eb80c60c020f4c1e3011d079e04481350711078e18980ea83730004224851f07c206e40cb407b84ee01ec0a4400180021c640f0c58303bd072e0bc81a90395077e1ab802481bf048c06f41cb8866072c0bc41dd8a86224a08fc219023d076613e81fc8227044c30e855883af160c38c41d3824e06ec18141d1835606a402540cb896a0da43eb40c1819603041e880a6839f018c18080190866072e0ce81b6805f0ac40b6804a804b063c009c18d06910046008802f05ee004c01241c78cb21ada0e2c3c902460e7a0e1c03901cd07062548230822f0fbc2f2408f80fe04d41c340038006023a02dc44500b6045c0254041808203ca0c1c4cd030503561ea84350a3e0354291417f89e205fc0cc40d589720662021c0d50085023e06a808e81a3035406840e781ce19b2072c0e50cd9045e08b866c837f101433641bd87ea19b208ac1150cd900e601c866c824b049433641bb856a19b2037c06f0cd901d603a866c80fb01f433641b98aee10aa0dbc5810e3506c6213871a835b140c38d41ab85ca1c6a0d4c2e30e35069e283871a83470b6c38d419f8afa1c6a0cec5010e35066e27d871a833313f438d41978afe1c6a0cac57b0e35063e2b2871a831b158c38d4011841e00420c1c53b11b5047e1db811e8037074c00d417f8a9a08820b8c54708ed03a612c8696815b02b407441338a7a04ca094c3db0251009e258802682cb09a40bf40b584ce02d203dc27700f5058e1c488b90079050e00087168273107c38d405984de13dc02c824c826f085c0a1412388461c6a087c2b7045d0436145821504be151c11c81810ab21d34316813b0f7a04e2075c0eb0cd9040e13e81028203021413e8234818f) (ReplayFast.packedGroup 6 0x12a418c847d02f605e400c82ff04de0a2c29f86b6803b003405480170e2608842c78123007a0cf40d88851074e0edc05c801d0dd20da414b80890c0a0fa40228179033a147c0c68070807b09b424c852f0e820edc2a2851480531c4c11080210b1e09b42668029036e00f40bc81f3033203fc1d3809d017100a638982210b1e09b409e8499099a14bc20c81b10246180c0148851067a010436983b701fe15640cc82050c5a0c6436785c308fa05a4041404184da04f424c84cd0a5e078c02080ff05361564102862d0632170c23e81690106082438f40418a5e0e9c1db80b90dd203e414a862f0c0100a6301826d093214bc36d8741076e07ea010c58f04da13340d581d1025e00a401080ff0e2e0dbc0cc8851041d00a60d5806303460b1c2c784990a5e048c01488510de21b6c08f87408053018c091860303a204bc0d5858f04da126429780610a29005e345800d0442163c014806f0442005c03180b70e2601b435b818d031e0cf41368499027e0a8c0b286e3042e11e41d380b9014600ac22481cb00ae1cd2014c221001a163c00b80b70d6e1c4c110800d0b1e005c014843902f2018c0d880bb00da02dc091826504da1264054813f0546019c10e85cf0ee61e24311814502260edc3a0819d015e111c079402980c606c405d806d016e048c132826d093214bc17f80f50052156431687bd046100a609c8123074e0edc05c801d0e82029c13f40178e2602a41108017005206dc01e817900de013a01ec4f1033a069c00586da805302a40d881390176013c0bc84390052046c36d4029815206c405d804f087210dc219810700da048c301826d093214bc01e86b70052156431686230b4e1dfc020838900ca15a405540418a5e1c341f7837a805300a40d880bb0272048c1db874103c6079c01fc041007d013e18082ff00520a0a01ec06d0c0609b424c80a90a5e0bb410d813f054603a410a828308f217242e7830101c60edc05c86e30f2e168c3a080af02d605bc027401784da1c4c24c852f0442068c0d581d1017604bc01e8055002e1b6c1b780750042083c274819907d2021c386806903b901d61b78139032e030a00bc1d1025e06ac05d81a3002e1c5c0f1836f041d005e2a3826d093214bc09180610ab218840b387e1002d01861d383b701721d041b481b880ab088409780bb006200e436680c10e2e078c1b780f303be01d201ec1d1025e06ac05d81a304da1264054821b027e154c1418303051600c43a680c5076e008409186d280430e9c3a480b8802f106409186e9076e02541c9400d8e32018401e82210e260034320864700c6163c32d80210c8a09bc0c884f703760a2c02a8179039606740bd8177036e181421b83ef002e194202ac30110a206c40db81990a2e07b430240218c82163c32d8063027a12642668203054214dc29f83e9008a04740bc8851033a0cf40db8649031a048c10b8485004101161d3844b088a0da4091861c801b1a2c1108061007a1c4c24c8045001a163c02a807b04ee17f404c81490e2d01ee35986db01a609f40ec8149042206c428b81f880ab0a9409e8499025a133410d8267008614dc29f83e9074e111409180d4801b01143898061027a088409684cd007a14bc2c7800d00aa09dc17e830103761b0c03d814903de08440ff81690252026c0cc86b9044e1af2006c713027a1264110812d099a0a8413385370a7e0fa41d384450362048c06a8277001a052439a83ad04c5035636d86d3028e0ecc367405580aa1aca022c03d008a0882069c3a707ae060c3864061807a088403f80610e3101fe342864100c609dc096807e80c300f4030864c814f02c4112834880db049c01882fe80c30884389805b00c2029c2c780d304ce01b2069c6b301aa1b0a036c58f025a1264297813f054601b41eb80d3036e1114043827703d6063401b809101f6142c2f740878db6066c04340d387ae04b40d88123027202ec17f830101ea09dc2a986db0e9a1b4c05883b306921b3c112827e80db04b417680d300da1b4439a80d581f60702036c2a3001201b4011821d0f521112069c05b025a06c409180bb060209dc36883ef0261029e24c81a300c61b240e386b30526085c2c7813f08f21b6c1d380e480c308840188045040209dc366404580c61b3201ec7190d161c4c01e82210932035c0228061014e19442c7865b03c606dc0d8812302722144069864501aa10dc21c851f031a04441a440d5844206dc0d8885102720bfc1808229031a0d240b1861701a9034e2ea829f040a1872053c49904be151c29785bf0b1e188c32d855903c6082c20840618e260884030858f01a6029c0f1821104fa1ada053c3d7044204b411c86c301b2040c08581b10246029a069c25f054a1264266852f042a0692030c221025a1c4c26680610e1a09f40b883010b1e1c2c38b812910a1011606b8713007a126412f85470a5e08840d581d1025e01142c7865b03c621441b7851f03e2112c1d38514808b1c4c297825f093208840e880d30472036c1eb858f01ca1b0c081804481cb06ac42880be81b71264152813d099a1c341f7853681af00f432682210e2604f424c84cd047214bc02a84530c121ef406386b680c31c4c266822100c21c340b886b90b1e1b0c0f1812906d2214411181f10a3d018624c825f099a14bc03040d3899a018610a82a10349)))) (q (q (ReplayFast.packedGroup 6 0x9f400580230012007c13e800700c2005c12f8095003a002400f8181004a1c34298800b025a010c18d803b0022004a005c095003a007c00b86cd0b1e018400480250e1a009c0dd83ef00860c6c2b6812d0022002c278825f02de14b402f805b091a09f438b870b04220054163802d0dd1009e01a8008804b02f40044023800e1b7200ec009003e026c07b4017802e007404a80090d1600a4011401d803a007a00bc01f0b2e005a011c00904f606bc07381d0803f020c2c7852d0086008c015801e8047025438b85910d1600060048043007a09ec01f820d00d20004180805304690006106800904f601a401182f10001008e004827b0086061402e4007856e001a00ec58f002f0184004827d0d1600f40218717007e009c03380850111004609183d1088a06d43fd88788013015404a80570012003c00b806500661a6c13380610a66005c021831b0022003c39480370e86007419e86a70eea013200bc12d001a07ca009c0610e521a6c3a1816f0029002600480828023048c1e8839a8013015402b8095085a163c03e80430102071c00982a100121b3c34280110da60ecc2a48152802301840e380430636037c19e81588013018403e8081038e004c021859d0d16018410a80c709aa05bc005813b0b9200243cb80110d01004e030804301021674096831b002e004c0d581d10176008c36d807506de00bc107402380c2004c0d580bb058e005c1518043010216742a1802302de0d3c340402380c2020402187170d1a02fc0a883d70d1d004e03080170546010c040859d025a0c6c00980250d9e1b6c07d8023005e106409185cb0da500be36d819d005e1b4c08b86d107ae021c222402f87a207dc01740238082008c28f402580c205bc00584f1036e04e409181b100de009439380150e810096079802386c60092009c061010204b405480430e2e1a3403f81510d1e0f5c04b80b10025005e040856d025a0bb400b80310d9a01b40d181d10352011c01181350e6a1a3c129803880db01b438b4081825a00fc14087170002233203ec58f00c21acc02186b90d8601f434181c702de078c00a86bd02460f4407281b6802b018400a86a680fb04b40c0803f041a000408c406580661b1202bc0830b1e10b40218057030201f400f404580c606dc0cd8065008901b607d806c809f013c28f40578d161c5c01f8056800308340004057841a015404a808b004900060e8836f000214840ef8212803f01842a1801f0c99013634d80b50de500e603082150062010407d82ff058e074434080390bae115402640438066015c38c4037825a09dc0318043031e07ac0508091006e02ec04f808080af163c2c1818f031a0d2402b87168103034404c808e80fb1324101864480c300cc0eb871900fa07ca02ac5ff01ed001e48b8061000e09f402a8081021d026e15b80348013002412d88e50b61025e09c83f10889025601981d6803f1c2c05c801e80fb066403e8024803f06cc250801e807f00fc38b40018cbe0002045c1210001022641580008107064c000407d82ea000203dc0c90001009e013800080d701ac0004073899e0002038c271000101be066800080d316dc000406786220002032c4750001018648c800080bb22fc00040338066000202bc417000101560ae800080a30534000404f89b60002025c45d0001012622d8000808b1194000404182c2000201fc4b1000100f60aa8000807700040dd821e806b087c000402b84da097c323401980e6025c01a40018002161c00c4029856e1c6200cc0190286162400040198b06000200bc031002e00dc00c80ba8043018c438401d8062038200dc1bb032100660e8811505f9005e17d8303024a0742000c1c901ee0002008c0ef003500360318277060201f4428400183921c640068221000209d40f081eb041a07ca000c021001a0884389858f0e2e083400b8001003207f41808049033a007409381cb036e048c21b84390c3a147c00881830e1a04444644011841a147c0db8139007d00063898221001a163c38b820d002e0864010825504f60a04000801102f2067400e81b7024600aa008c4cd04f6095410c80410296050435b400184420834000817905ee06740564001844208340368713067a1b8c14c82550432150c00b85350082156431087990002048c01e4001844208642a18713041a005c12a85590c5a1ef4036828104f600040db804502b60da40ef84e88003088410c85430e26083400b82550ab218b43de862104f60a0406e806d0dc61064000819d003a0044028802880231e640b386530c8e193c11f822b081100060d8822104320c74140827b04aa0834025836f000200ec02283d500210116389804500a21ae40bf86bc808b194c0bf864e807703cc290808b03420172000c36f027206c4106844b000208940798523034203f401d834880830a0413d821905da1adc0228001004602cc18d861d0172037c328402b8c3a00aa01ec187036d00ae266814b028214d42a18419024600a606786bc8043067c11081d1025e00340d584cb03e60dbc0ca820e803b0674065400d8e320034345401788fe120c103400d8e26005c266800d015208841368021003a06dc0c7818d03e606740cc817901fe01141d3802b08910076006801700521c4c11080210b1e09b409e8499099a06c4091803d10a2007407f82070332) (ReplayFast.packedGroup 3 0x1ec00280790d26029403b81ea800b0184004800704de018c12580130db202340ed81e503d606dc21984370711000e03880210f8d000603080090026001c0318059037609bc12585110002005400b808d02fa001400186d8802f001c004826f00c6004c0c781ff033a07ac0db818d0872013c1a4401580c214440098001000e00241378063049a01640c780430636037c00a822d00f21a4c05281b100d607ac28c8044802b0184004800704de018c12580130db202340ff81cf000e002436c801304de0e241c6815f0092012c29140138b121644003800900520642008c00700360022005c04300661ca2003c009003e)) (q (ReplayFast.packedGroup 2 0x1c32001c095000e002413780030009003603080130012001c1378043002e01cc007812d0032160c03181eb001a092c0ed84bb011a019a00cc0130012001c137808502020f5c00c838b00a20dca00bc583000207ca00ac061024606dc0c681e50a150016030801300860c6c06f8001000e00241378063049a) (q (ReplayFast.packedGroup 1 0x1c009800d0002025403180f10e310006030800d00260024003826f0c9a025403180010022093412580330016024c00a8743076a22ac2f680030a52) (ReplayFast.packedGroup 0 0x2210012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446945 : (runProg 6 (evenMask 217) (s2446945,get4 s2446945 0) p2446945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h64 h124 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2446945 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1219,Z2368,Z3775⟩,⟨Z480,Z1437,Z2648,Z3980⟩,⟨(R u71 Z749 71),(R Z1657 u128 128),Z2841,Z4073⟩,⟨Z970,Z2154,(R (R Z3262 u123 123) u128 128),Z970⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1311,Z2412,Z3858⟩,⟨Z535,Z1518,(R u60 Z2667 60),Z4002⟩,⟨Z796,(R (R Z1842 u34 34) u35 35),(R Z2910 u128 128),Z4107⟩,⟨Z1016,(R (R Z2220 u105 105) u123 123),Z3333,Z1016⟩⟩,⟨⟨(R Z298 u69 69),Z1364,(R Z2482 u128 128),Z3940⟩,⟨Z593,Z1545,(R u125 (R u101 Z2740 101) 125),Z4029⟩,⟨Z882,Z1870,(R u60 (R u57 Z3000 57) 60),Z4143⟩,⟨Z1119,(R u60 Z2239 60),Z3512,Z1119⟩⟩,⟨⟨(R u65 Z424 65),(R u60 Z1404 60),(R (R Z2589 u113 113) u122 122),Z3960⟩,⟨Z699,Z1586,Z2794,Z4050⟩,⟨Z912,Z2048,(R u125 (R u121 Z3138 121) 125),Z4164⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),Z3591,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1224,Z2373,Z3783⟩,⟨Z485,(R Z1494 u89 89),(R u60 Z2652 60),Z3984⟩,⟨Z759,Z1752,(R Z2853 u103 103),Z4078⟩,⟨Z992,(R (R Z2166 u105 105) u122 122),(R u64 (R u60 Z3270 60) 64),Z992⟩⟩,⟨⟨Z182,Z1326,(R Z2432 u103 103),Z3862⟩,⟨Z546,Z1528,Z2679,Z4010⟩,⟨Z801,Z1846,(R u57 Z2922 57),Z4112⟩,⟨Z1020,Z2224,Z3341,Z1020⟩⟩,⟨⟨(R u71 Z330 71),(R Z1388 u89 89),(R Z2486 u128 128),Z3944⟩,⟨Z597,Z1554,Z2766,Z4034⟩,⟨Z895,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3010 57),Z4148⟩,⟨Z1127,Z2250,Z3563,Z1127⟩⟩,⟨⟨Z453,(R u60 Z1410 60),(R (R Z2615 u35 35) u49 49),Z3964⟩,⟨Z703,Z1598,Z2798,Z4057⟩,⟨Z917,Z2054,(R u125 (R u121 Z3149 121) 125),Z917⟩,⟨Z1177,Z2329,Z3658,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1228,Z2378,Z3791⟩,⟨Z491,Z1505,(R u60 Z2658 60),Z3991⟩,⟨Z782,(R Z1760 u97 97),Z2859,(R u33 Z4089 33)⟩,⟨Z997,(R (R Z2191 u35 35) u41 41),(R u64 (R u60 Z3276 60) 64),Z997⟩⟩,⟨⟨Z187,(R (R Z1336 u89 89) u122 122),Z2463,Z3873⟩,⟨Z572,Z1533,Z2686,Z4016⟩,⟨Z805,Z1857,(R u60 (R u57 Z2949 57) 60),Z4134⟩,⟨Z1025,(R u60 Z2229 60),Z3385,Z1025⟩⟩,⟨⟨(R u7 Z342 7),(R Z1392 u123 123),(R Z2563 u49 49),Z3951⟩,⟨(R Z650 u69 69),Z1566,Z2781,Z4041⟩,⟨Z903,(R u101 Z1936 101),(R u57 Z3015 57),Z4153⟩,⟨(R u7 Z1137 7),Z2256,Z3569,(R u7 Z1137 7)⟩⟩,⟨⟨Z469,Z1422,Z2627,Z3971⟩,⟨(R u7 Z725 7),Z1635,Z2806,Z4061⟩,⟨Z945,(R Z2058 u103 103),(R Z3183 u61 61),Z945⟩,⟨Z1194,Z2356,Z3710,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2382,Z3833⟩,⟨Z525,Z1510,(R u60 Z2662 60),Z3995⟩,⟨Z790,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2898,(R u33 Z4099 33)⟩,⟨Z1005,Z2201,(R u64 (R u60 Z3282 60) 64),Z1005⟩⟩,⟨⟨Z287,Z1341,Z2470,Z3877⟩,⟨Z578,Z1540,(R Z2697 u124 124),Z4022⟩,⟨Z864,Z1866,(R u57 Z2953 57),Z4139⟩,⟨(R Z1075 u69 69),(R u60 Z2235 60),Z3439,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),Z1397,Z2580,Z3955⟩,⟨Z691,Z1582,Z2790,Z4045⟩,⟨Z907,(R u101 Z1940 101),(R u60 Z3076 60),Z4158⟩,⟨(R u71 Z1158 71),Z2264,Z3575,(R u71 Z1158 71)⟩⟩,⟨⟨Z476,Z1428,(R (R Z2642 u113 113) u123 123),Z3975⟩,⟨(R u71 Z740 71),Z1646,Z2833,Z4067⟩,⟨Z958,Z2117,(R u125 Z3251 125),Z958⟩,⟨Z1212,Z2362,Z3718,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1221,Z2369,Z3776⟩,⟨Z481,(R Z1444 u124 124),(R u60 Z2649 60),Z3981⟩,⟨(R u71 Z751 71),(R Z1658 u128 128),Z2843,Z4074⟩,⟨Z973,Z2161,(R u64 (R u60 Z3265 60) 64),Z973⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),Z1312,Z2414,Z3859⟩,⟨Z538,Z1519,Z2674,(R u33 Z4003 33)⟩,⟨Z797,(R Z1843 u35 35),(R Z2911 u128 128),Z4108⟩,⟨Z1017,(R Z2221 u123 123),Z3335,Z1017⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1365,Z2483,Z3941⟩,⟨Z594,Z1546,(R u101 Z2742 101),Z4030⟩,⟨Z891,(R u101 Z1891 101),(R u60 (R u57 Z3001 57) 60),Z4145⟩,⟨Z1122,(R u60 Z2240 60),Z3515,Z1122⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1406,(R (R Z2591 u113 113) u122 122),Z3961⟩,⟨Z700,Z1588,Z2795,(R u33 Z4051 33)⟩,⟨Z913,Z2051,(R u125 (R u121 Z3142 121) 125),Z4167⟩,⟨(R u71 Z1172 71),(R u125 (R u101 Z2310 101) 125),Z3596,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1225,Z2374,Z3784⟩,⟨Z486,Z1500,(R u60 Z2655 60),(R u33 Z3985 33)⟩,⟨Z769,Z1753,(R Z2855 u103 103),(R u33 Z4079 33)⟩,⟨Z994,(R (R Z2167 u105 105) u122 122),(R u64 (R u60 Z3271 60) 64),Z994⟩⟩,⟨⟨Z184,Z1328,(R Z2434 u103 103),Z3863⟩,⟨Z569,Z1529,Z2680,Z4011⟩,⟨Z802,Z1848,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u61 61),Z4113⟩,⟨Z1021,Z2225,Z3351,Z1021⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1389 u89 89) u123 123),(R Z2487 u128 128),Z3945⟩,⟨Z598,Z1560,Z2768,Z4035⟩,⟨Z897,(R u101 Z1932 101),(R u57 Z3012 57),Z4149⟩,⟨Z1128,Z2251,Z3564,Z1128⟩⟩,⟨⟨Z456,(R u60 Z1412 60),(R Z2616 u49 49),Z3965⟩,⟨Z704,Z1605,Z2801,Z4058⟩,⟨Z922,Z2055,(R u125 Z3155 125),Z922⟩,⟨Z1182,Z2341,Z3689,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1231,Z2379,Z3792⟩,⟨Z493,Z1506,Z2659,Z3992⟩,⟨Z785,(R Z1761 u97 97),Z2889,(R u33 Z4091 33)⟩,⟨Z999,(R Z2193 u41 41),(R u64 (R u60 Z3277 60) 64),Z999⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1337 u89 89) u122 122),Z2465,Z3874⟩,⟨Z573,Z1537,Z2689,Z4017⟩,⟨(R u65 Z840 65),Z1860,(R u60 (R u57 Z2950 57) 60),Z4135⟩,⟨Z1051,(R u60 Z2231 60),Z3388,Z1051⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1393 u89 89) u123 123),(R (R Z2564 u34 34) u49 49),Z3952⟩,⟨(R Z651 u69 69),Z1568,Z2783,Z4042⟩,⟨Z904,(R u101 Z1937 101),(R u64 (R u60 Z3057 60) 64),Z4154⟩,⟨(R u7 Z1139 7),Z2258,Z3570,(R u7 Z1139 7)⟩⟩,⟨⟨Z470,Z1423,Z2630,Z3972⟩,⟨(R u71 Z733 71),Z1637,Z2811,Z4063⟩,⟨Z948,(R Z2059 u103 103),(R u125 Z3194 125),Z948⟩,⟨Z1195,Z2358,Z3712,Z1195⟩⟩⟩,⟨⟨⟨Z141,Z1288,Z2388,Z3835⟩,⟨Z526,Z1512,Z2663,Z3997⟩,⟨Z791,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2906 u128 128),(R u33 Z4101 33)⟩,⟨Z1008,(R (R Z2217 u105 105) u123 123),(R u64 (R u60 Z3283 60) 64),Z1008⟩⟩,⟨⟨Z289,Z1358,Z2472,Z3879⟩,⟨Z579,Z1541,(R Z2698 u124 124),Z4025⟩,⟨Z875,Z1867,(R u57 Z2954 57),Z4140⟩,⟨Z1076,Z2236,Z3469,Z1076⟩⟩,⟨⟨(R u71 Z369 71),(R u60 Z1398 60),Z2583,Z3956⟩,⟨Z695,Z1583,Z2791,Z4046⟩,⟨Z908,(R u101 Z1941 101),(R u125 (R u121 Z3132 121) 125),Z4160⟩,⟨(R u71 Z1161 71),Z2267,Z3577,(R u71 Z1161 71)⟩⟩,⟨⟨Z477,Z1431,(R (R Z2644 u113 113) u123 123),Z3976⟩,⟨(R u71 Z742 71),(R Z1654 u128 128),Z2834,Z4070⟩,⟨Z961,(R (R Z2138 u34 34) u41 41),(R u125 Z3252 125),Z961⟩,⟨Z1213,Z2365,Z3722,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1222,Z2370,Z3780⟩,⟨Z482,(R Z1469 u61 61),Z2650,Z3982⟩,⟨Z754,Z1749,Z2845,Z4075⟩,⟨Z976,(R (R Z2164 u105 105) u122 122),(R u64 Z3267 64),Z976⟩⟩,⟨⟨Z179,Z1313,Z2415,Z3860⟩,⟨(R Z541 u67 67),Z1520,Z2676,Z4008⟩,⟨Z798,(R Z1844 u34 34),(R u57 Z2914 57),Z4109⟩,⟨Z1018,(R (R Z2222 u105 105) u123 123),Z3337,Z1018⟩⟩,⟨⟨(R u71 Z320 71),Z1366,(R Z2484 u128 128),Z3942⟩,⟨Z595,Z1551,Z2753,Z4032⟩,⟨Z892,(R u101 Z1892 101),(R u60 (R u57 Z3002 57) 60),Z4146⟩,⟨Z1124,(R u60 Z2242 60),Z3539,Z1124⟩⟩,⟨⟨Z440,Z1408,(R (R Z2592 u113 113) u122 122),Z3962⟩,⟨Z701,Z1589,Z2796,Z4053⟩,⟨Z915,Z2052,(R u125 (R u121 Z3143 121) 125),Z915⟩,⟨(R u71 Z1174 71),(R u125 (R u101 Z2316 101) 125),Z3620,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1226,Z2375,Z3786⟩,⟨Z487,Z1501,(R u60 Z2656 60),Z3987⟩,⟨Z770,Z1755,(R Z2856 u103 103),(R u33 Z4085 33)⟩,⟨Z995,(R (R Z2168 u105 105) u122 122),(R u64 Z3272 64),Z995⟩⟩,⟨⟨Z185,Z1331,Z2435,Z3864⟩,⟨Z570,Z1530,Z2683,Z4013⟩,⟨Z803,Z1849,(R u60 (R u57 Z2947 57) 60),Z4132⟩,⟨Z1022,(R u60 Z2226 60),Z3353,Z1022⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1390 u89 89) u123 123),Z2541,(R u33 Z3946 33)⟩,⟨Z599,Z1564,Z2771,(R u33 Z4036 33)⟩,⟨Z899,(R u101 Z1933 101),(R u57 Z3013 57),Z4151⟩,⟨Z1129,Z2253,Z3566,Z1129⟩⟩,⟨⟨Z459,(R u60 Z1414 60),(R (R Z2618 u35 35) u49 49),(R u33 Z3966 33)⟩,⟨(R u7 Z710 7),Z1606,Z2804,Z4059⟩,⟨Z924,Z2056,Z3158,Z924⟩,⟨Z1183,Z2342,Z3707,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2380,Z3824⟩,⟨Z503,Z1507,Z2660,Z3993⟩,⟨Z787,(R Z1763 u97 97),Z2892,(R u33 Z4093 33)⟩,⟨Z1000,(R (R Z2194 u35 35) u41 41),(R u64 Z3279 64),Z1000⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1338 u89 89) u122 122),Z2466,Z3875⟩,⟨Z576,Z1538,Z2692,Z4019⟩,⟨(R u65 Z843 65),Z1861,(R u57 Z2951 57),Z4136⟩,⟨(R Z1073 u69 69),Z2232,Z3433,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1394,(R (R Z2565 u34 34) u49 49),Z3953⟩,⟨Z652,Z1580,Z2784,Z4043⟩,⟨Z905,(R u101 Z1938 101),(R u64 (R u60 Z3058 60) 64),Z4156⟩,⟨(R u7 Z1146 7),Z2260,Z3572,(R u7 Z1146 7)⟩⟩,⟨⟨Z472,Z1425,Z2639,Z3973⟩,⟨(R u71 Z736 71),Z1643,Z2824,Z4064⟩,⟨Z952,(R Z2060 u103 103),(R (R Z3210 u122 122) u128 128),Z952⟩,⟨Z1206,Z2359,Z3713,Z1206⟩⟩⟩,⟨⟨⟨Z158,Z1309,Z2409,Z3839⟩,⟨Z529,Z1513,(R u60 Z2664 60),Z3998⟩,⟨Z794,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2907 u128 128),Z4105⟩,⟨Z1009,(R Z2218 u105 105),Z3318,Z1009⟩⟩,⟨⟨Z293,Z1362,Z2476,Z3881⟩,⟨Z583,Z1542,(R u101 Z2729 101),Z4026⟩,⟨Z877,Z1868,(R u57 Z2955 57),Z4141⟩,⟨Z1080,(R u60 Z2237 60),Z3508,Z1080⟩⟩,⟨⟨Z386,Z1399,Z2586,Z3958⟩,⟨Z697,Z1584,Z2792,Z4048⟩,⟨Z910,Z2011,(R u125 (R u121 Z3136 121) 125),Z4161⟩,⟨(R u71 Z1163 71),(R Z2270 u124 124),Z3579,(R u71 Z1163 71)⟩⟩,⟨⟨Z478,Z1432,(R (R Z2646 u113 113) u123 123),Z3978⟩,⟨(R u71 Z746 71),(R Z1655 u128 128),Z2837,Z4071⟩,⟨(R Z966 u67 67),(R Z2140 u41 41),(R u125 Z3253 125),(R Z966 u67 67)⟩,⟨Z1215,Z2366,Z3756,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1223,Z2372,Z3782⟩,⟨Z484,(R Z1470 u61 61),Z2651,Z3983⟩,⟨Z758,Z1750,Z2850,Z4077⟩,⟨Z987,(R Z2165 u105 105),(R u64 (R u60 Z3269 60) 64),Z987⟩⟩,⟨⟨Z181,Z1314,Z2418,Z3861⟩,⟨(R Z545 u67 67),Z1527,Z2677,Z4009⟩,⟨Z800,Z1845,(R u57 Z2918 57),Z4110⟩,⟨Z1019,Z2223,Z3339,Z1019⟩⟩,⟨⟨(R u71 Z321 71),Z1384,(R Z2485 u128 128),Z3943⟩,⟨Z596,Z1553,Z2764,Z4033⟩,⟨Z894,(R u101 Z1901 101),(R u60 (R u57 Z3003 57) 60),Z4147⟩,⟨Z1126,(R u60 Z2243 60),Z3550,Z1126⟩⟩,⟨⟨Z452,(R u60 Z1409 60),Z2594,Z3963⟩,⟨Z702,Z1597,Z2797,Z4056⟩,⟨Z916,Z2053,(R u125 (R u121 Z3144 121) 125),Z916⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3653,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1227,Z2376,Z3789⟩,⟨Z488,Z1504,Z2657,Z3990⟩,⟨Z771,Z1757,(R Z2858 u103 103),(R u33 Z4087 33)⟩,⟨Z996,Z2170,(R u64 (R u60 Z3275 60) 64),Z996⟩⟩,⟨⟨Z186,(R Z1335 u89 89),Z2462,Z3866⟩,⟨Z571,Z1531,Z2685,Z4015⟩,⟨Z804,Z1856,(R u60 (R u57 Z2948 57) 60),Z4133⟩,⟨Z1023,Z2227,Z3382,Z1023⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1391 u89 89) u123 123),(R (R Z2562 u34 34) u49 49),Z3948⟩,⟨Z628,Z1565,Z2780,Z4038⟩,⟨Z902,(R u101 Z1934 101),(R u57 Z3014 57),Z4152⟩,⟨(R u7 Z1135 7),Z2254,Z3568,(R u7 Z1135 7)⟩⟩,⟨⟨Z467,Z1421,(R Z2619 u35 35),Z3968⟩,⟨(R u7 Z722 7),Z1634,Z2805,Z4060⟩,⟨Z926,Z2057,(R u64 Z3173 64),Z926⟩,⟨Z1193,Z2348,Z3708,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z1242 57),Z2381,Z3830⟩,⟨Z522,Z1509,(R u60 Z2661 60),Z3994⟩,⟨Z788,Z1799,Z2895,(R u33 Z4095 33)⟩,⟨Z1002,(R Z2195 u35 35),(R u64 (R u60 Z3281 60) 64),Z1002⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1339 u89 89) u122 122),Z2468,Z3876⟩,⟨Z577,Z1539,(R Z2694 u124 124),(R u33 Z4020 33)⟩,⟨(R (R Z859 u89 89) u113 113),Z1865,(R u57 Z2952 57),Z4138⟩,⟨(R Z1074 u69 69),(R u60 Z2233 60),Z3437,(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),Z1396,(R Z2567 u34 34),Z3954⟩,⟨Z682,Z1581,Z2786,Z4044⟩,⟨Z906,(R u101 Z1939 101),(R u64 (R u60 Z3069 60) 64),Z4157⟩,⟨Z1151,Z2262,Z3574,Z1151⟩⟩,⟨⟨Z473,Z1426,(R (R Z2641 u113 113) u123 123),Z3974⟩,⟨(R u71 Z739 71),Z1644,(R (R Z2830 u39 39) u53 53),(R u33 Z4065 33)⟩,⟨Z954,(R Z2061 u103 103),Z3211,Z954⟩,⟨Z1210,Z2361,Z3716,Z1210⟩⟩⟩,⟨⟨⟨Z161,Z1310,Z2411,Z3854⟩,⟨Z531,Z1517,(R u60 Z2665 60),Z4000⟩,⟨Z795,Z1818,(R Z2909 u128 128),Z4106⟩,⟨Z1011,(R (R Z2219 u105 105) u123 123),Z3331,Z1011⟩⟩,⟨⟨(R Z296 u69 69),Z1363,Z2479,Z3939⟩,⟨Z588,Z1544,(R u101 Z2736 101),Z4028⟩,⟨Z879,Z1869,(R u57 Z2956 57),Z4142⟩,⟨Z1083,Z2238,Z3509,Z1083⟩⟩,⟨⟨(R u65 Z415 65),(R u60 Z1403 60),(R (R Z2588 u113 113) u122 122),Z3959⟩,⟨Z698,Z1585,Z2793,Z4049⟩,⟨Z911,(R (R Z2035 u38 38) u39 39),(R u125 (R u121 Z3137 121) 125),Z4163⟩,⟨(R u71 Z1165 71),(R Z2273 u124 124),Z3589,(R u71 Z1165 71)⟩⟩,⟨⟨Z479,Z1434,Z2647,Z3979⟩,⟨(R u71 Z748 71),(R Z1656 u128 128),Z2839,Z4072⟩,⟨(R Z969 u67 67),(R (R Z2141 u34 34) u41 41),Z3257,(R Z969 u67 67)⟩,⟨Z1217,Z2367,Z3763,Z1217⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446945 ok2446945)
