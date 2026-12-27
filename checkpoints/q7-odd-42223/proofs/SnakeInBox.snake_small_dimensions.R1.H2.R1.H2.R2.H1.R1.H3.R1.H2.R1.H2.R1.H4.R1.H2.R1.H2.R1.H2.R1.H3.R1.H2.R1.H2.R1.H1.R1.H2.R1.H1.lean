import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2264135 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303352131776) (lf 155653) (lf 155653)) (lf 53328528777233) (lf 35737953443865) (lf 122060556427418)) (node (node (lf 95118293049477) (lf 3522851) (lf 95118293049477) (lf 95118293049477)) (lf 56628540137507) (lf 9371810785588483047582) (lf 9445746397716005191888)) (node (node (lf 47830433718291) (lf 3195211) (lf 47830433718291) (lf 47830433718291)) (lf 96218878664867) (lf 114912455614661) (lf 16040960235)) (node (node (lf 102815008792731) (lf 3539313) (lf 102815008792731) (lf 102815008792731)) (lf 62125695672361) (lf 5839151123) (lf 132507057856721))) (node (node (node (lf 78582687194285503361908741) (lf 3522821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677893785) (lf 35738222026781) (lf 6241755165)) (node (node (lf 5435957261) (lf 3309867) (lf 5435957261) (lf 5435957261)) (lf 1035923583082487970) (lf 96718788228421268288241712) (lf 7315726405)) (node (node (lf 118209782145171) (lf 3539285) (lf 118209782145171) (lf 118209782145171)) (lf 26941055082509) (lf 1794253) (lf 892973)) (node (node (lf 85837127663781805736280084) (lf 3539325) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 132504104607919) (lf 48934106587159) (lf 1666396739890462770))) (node (node (node (lf 22541666230281) (lf 3358995) (lf 22541666230281) (lf 22541666230281)) (lf 6644097059) (lf 35738356211743) (lf 69825364418591)) (node (node (lf 7674638256168252833928) (lf 3522871) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339370061833) (lf 598085) (lf 130857454854342)) (node (node (lf 31337759285257) (lf 3375457) (lf 31337759285257) (lf 31337759285257)) (lf 1062944631225090188) (lf 15906513101) (lf 69826438324327)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 3691405347) (lf 999917878962077846) (lf 69826438225983))) (node (node (node (lf 900803498022609028) (lf 3244315) (lf 900803498022609028) (lf 900803498022609028)) (lf 10773096719422698307588) (lf 106115691405471) (lf 53332690018337)) (node (node (lf 15944596496389) (lf 3440961) (lf 15944596496389) (lf 15944596496389)) (lf 1044931881915957412) (lf 15436677319) (lf 62129453998121)) (node (node (lf 720660063086346376) (lf 3506535) (lf 720660063086346376) (lf 720660063086346376)) (lf 16040468655) (lf 12396644407632368042000) (lf 1974385)) (node (node (lf 10671579287) (lf 1835104) (lf 10671579287) (lf 10671579287)) (lf 93694038668630720082395158) (lf 119311441666201) (lf 8658083953)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (lf 53330676293657) (lf 11584834534455804051498) (lf 53332555816989)) (node (node (lf 918828892453707908) (lf 3227943) (lf 918828892453707908) (lf 918828892453707908)) (lf 10847144912193109418018) (lf 35738356260913) (lf 9445746397715736690848)) (node (node (lf 47832446984211) (lf 3342667) (lf 47832446984211) (lf 47832446984211)) (lf 129205167038635) (lf 119310502125705) (lf 1941613)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 35737416572945) (lf 6241804309) (lf 9445818464107210014928))) (node (node (node (lf 13221568645) (lf 3211529) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 4094124061) (lf 123160135155868)) (node (node (lf 5436088337) (lf 3440941) (lf 5436088337) (lf 5436088337)) (lf 26940786663461) (lf 96718788228420168508112928) (lf 1603340847951921188)) (node (node (lf 963870386419859607) (lf 3490135) (lf 963870386419859607) (lf 963870386419859607)) (lf 90673421184014633310388236) (lf 1679437) (lf 132507057627309)) (node (node (lf 88521223397517) (lf 3441023) (lf 88521223397517) (lf 88521223397517)) (lf 106114751766673) (lf 103366625961301253300994070) (lf 7986798679))) (node (node (node (lf 9740205143287027277828) (lf 3178773) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 11208532131) (lf 34638576148527) (lf 12913288357382577635358)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (lf 89462576903014139050622984) (lf 5167947781) (lf 1071984270166769830)) (node (node (lf 84628054144109948558278664) (lf 3514795) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3288719399) (lf 15906611405) (lf 13503584177088541540398)) (node (node (lf 6375612447) (lf 1409068) (lf 6375612447) (lf 6375612447)) (lf 11289668611578869858322) (lf 5973401673) (lf 14093889002892771967038))) (node (node (node (lf 24740957921293) (lf 3391773) (lf 24740957921293) (lf 24740957921293)) (lf 11611218085) (lf 140200686117047) (lf 106390194929469984315408416)) (node (node (lf 10182728842672787832836) (lf 3547567) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1400875) (lf 40136939708425) (lf 132506789159081)) (node (node (lf 972865490711117960) (lf 3457387) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819226791) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 14966579351) (lf 2080894) (lf 14966579351) (lf 14966579351)) (lf 93696104730989123407757334) (lf 119311374549144) (lf 70927023743041)))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (lf 87046201075363972919787536) (lf 11584834533905444192282) (lf 794717)) (node (node (lf 1302673) (lf 3375401) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 35738356228129) (lf 811043)) (node (node (lf 87421443301523) (lf 3244369) (lf 87421443301523) (lf 87421443301523)) (lf 1053944579064430763) (lf 7969930299079227113608) (lf 7315742765)) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (lf 91880723694654925561987088) (lf 5973254165) (lf 9445818464106941382832))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (lf 123708011454609) (lf 4094009373) (lf 53332690034775)) (node (node (lf 11879456909) (lf 3211569) (lf 11879456909) (lf 11879456909)) (lf 26940786663433) (lf 140750441922736) (lf 1892455)) (node (node (lf 13745439023113) (lf 3391835) (lf 13745439023113) (lf 13745439023113)) (lf 97318390292645) (lf 5436448781) (lf 131957301805228)) (node (node (lf 88521223348365) (lf 102264782405656) (lf 88521223348365) (lf 88521223348365)) (lf 132504104607913) (lf 103367511432038389123694614) (lf 7315628093))) (node (node (node (lf 92919001325701) (lf 3277079) (lf 92919001325701) (lf 92919001325701)) (lf 1351717) (lf 69823216705567) (lf 123710025162911)) (node (node (lf 10134659219) (lf 3244349) (lf 10134659219) (lf 10134659219)) (lf 89464347826477860678582280) (lf 13691822212) (lf 7047274569)) (node (node (lf 84628054252200188107194376) (lf 3424613) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 4228243499) (lf 1712209) (lf 140203907735783)) (node (node (lf 4228112407) (lf 117660227125306) (lf 4228112407) (lf 4228112407)) (lf 34638441930803) (lf 48934106505241) (lf 141304358756543))) (node (node (node (lf 42334217805837) (lf 3522847) (lf 42334217805837) (lf 42334217805837)) (lf 774711505958748292) (lf 105015911309471) (lf 123710025212065)) (node (node (lf 86321931657349) (lf 3342663) (lf 86321931657349) (lf 86321931657349)) (lf 58827831877675) (lf 57729796874309) (lf 1925227)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 1450033) (lf 123709085524113) (lf 111225898279994892218925104)) (node (lf 35736342749213) (lf 12752183462) (lf 6241869907) (lf 8657838145)))) (node (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (lf 106113677910169) (lf 104466155389082) (lf 6510321693)) (node (node (lf 1187857) (lf 3506473) (lf 1187857) (lf 1187857)) (lf 127005338427555) (lf 35738222010417) (lf 7315726435)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (lf 26941055131661) (lf 8560262142083443753096) (lf 7584194605)) (node (node (lf 18143888187405) (lf 3416479) (lf 18143888187405) (lf 18143888187405)) (lf 106114751783085) (lf 1531272257321074708) (lf 974899))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (lf 1335331) (lf 35738356244527) (lf 53332690001951)) (node (node (lf 14026940553) (lf 3408183) (lf 14026940553) (lf 14026940553)) (lf 31339370061861) (lf 140750441808032) (lf 108203214782563847118798886)) (node (node (lf 48930482233367) (lf 3244383) (lf 48930482233367) (lf 48930482233367)) (lf 792728653582860428) (lf 7315496973) (lf 62129856929839)) (node (node (lf 990879889489084564) (lf 100066832859176) (lf 990879889489084564) (lf 990879889489084564)) (lf 8855234388183685070992) (lf 122060287959238) (lf 208914457788476))) (node (node (node (lf 110511187435657) (lf 3473689) (lf 110511187435657) (lf 110511187435657)) (lf 24741763391493) (lf 96114251527134608588390430) (lf 1008928926708973726)) (node (node (lf 1220629) (lf 3326271) (lf 1220629) (lf 1220629)) (lf 128104447402149) (lf 179227241021511) (lf 57731273269289)) (node (node (lf 88520954929289) (lf 3359079) (lf 88520954929289) (lf 88520954929289)) (lf 7449600047) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (lf 34638307680279) (lf 53332287234073) (lf 140754602934462))) (node (node (node (lf 95117487743109) (lf 3326241) (lf 95117487743109) (lf 95117487743109)) (lf 30239724216359) (lf 140200551833775) (lf 123709890961617)) (node (node (lf 702645114753925252) (lf 3457353) (lf 702645114753925252) (lf 702645114753925252)) (lf 10994520702001000833058) (lf 99135754527527676485877828) (lf 7449960547)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 62125695688745) (lf 712787) (lf 141303419363561)) (node (lf 18143888220177) (lf 104465886920854) (lf 12765570287955625000986) (lf 141304358772929))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (lf 53330676293661) (lf 1405154423445192728) (lf 1810525)) (node (node (lf 112711552966797) (lf 3227941) (lf 112711552966797) (lf 112711552966797)) (lf 56628540203047) (lf 9371806279240076607646) (lf 8302034753247350751392)) (node (node (lf 30238650343447) (lf 3244363) (lf 30238650343447) (lf 30238650343447)) (lf 102816082665643) (lf 119311039013063) (lf 15906726059)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 35737416605713) (lf 6241853523) (lf 132507057856689))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (lf 123705863938201) (lf 4362575931) (lf 123709890977949)) (node (node (lf 2214731785) (lf 3326251) (lf 2214731785) (lf 2214731785)) (lf 1035927981531660455) (lf 96718788228421268288241696) (lf 7046996005)) (node (node (lf 118209782210711) (lf 3359063) (lf 118209782210711) (lf 118209782210711)) (lf 59926672416781) (lf 1925325) (lf 7315497005)) (node (node (lf 85837127663780156267462668) (lf 3359103) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106114751766697) (lf 52232641470487) (lf 8523800679))) (node (node (node (lf 40133852274697) (lf 3391763) (lf 40133852274697) (lf 40133852274697)) (lf 3422904355) (lf 69823350956087) (lf 12913153249393756520478)) (node (node (lf 1204243) (lf 3309881) (lf 1204243) (lf 1204243)) (lf 57728186064937) (lf 4899512325) (lf 130857454854310)) (node (node (lf 48930482233353) (lf 3408225) (lf 48930482233353) (lf 48930482233353)) (lf 1062946280693858444) (lf 14832738501) (lf 69826438324271)) (node (node (lf 2214846491) (lf 100067101294636) (lf 2214846491) (lf 2214846491)) (lf 3691405331) (lf 122060220711062) (lf 14093889002893308969054))) (node (node (node (lf 900812294115631236) (lf 3277083) (lf 900812294115631236) (lf 900812294115631236)) (lf 95119098552483) (lf 140200686117051) (lf 106390194929471084095537232)) (node (node (lf 1946361877) (lf 3473729) (lf 1946361877) (lf 1946361877)) (lf 1044928033423917192) (lf 15436792007) (lf 132506789404873)) (node (node (lf 972865490711134356) (lf 3539303) (lf 972865490711134356) (lf 972865490711134356)) (lf 11745452199) (lf 12396716465226405969936) (lf 62129856946257)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 93696104730989123407855654) (lf 123709622395033) (lf 8658083937)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 53330676293649) (lf 11584834534455804051482) (lf 761947)) (node (node (lf 253969) (lf 3260711) (lf 253969) (lf 253969)) (lf 96218610196643) (lf 35738356260897) (lf 9445746396616225063072)) (node (node (lf 47832447049751) (lf 3490125) (lf 47832447049751) (lf 47832447049751)) (lf 102816082649251) (lf 128106595147913) (lf 7584194667)) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (lf 62126769446953) (lf 5570600981) (lf 9445818464107210014896))) (node (node (node (lf 10000375941) (lf 3227913) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 35738221912093) (lf 121510666272924)) (node (node (lf 5436219409) (lf 3457325) (lf 5436219409) (lf 5436219409)) (lf 31338833174565) (lf 141300197744817) (lf 1603338648525766692)) (node (node (lf 963870386419851410) (lf 3539287) (lf 963870386419851410) (lf 963870386419851410)) (lf 90673421238059478307651596) (lf 5436448837) (lf 131957302051020)) (node (node (lf 121506840682651) (lf 3473791) (lf 121506840682651) (lf 121506840682651)) (lf 132504104607917) (lf 103367511432038939215151126) (lf 7986798647))) (node (node (node (lf 9740205152083120300036) (lf 3227925) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11476967587) (lf 34638576148511) (lf 123710025195735)) (node (node (lf 3422740499) (lf 3506491) (lf 3422740499) (lf 3422740499)) (lf 89464347826477860678582308) (lf 5167947781) (lf 130857387475110)) (node (node (lf 84628054252200188107210772) (lf 3539297) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4228259887) (lf 14832738445) (lf 13503584176538450182190)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 1351829) (lf 5973401625) (lf 14093884494345342271550))) (node (node (node (lf 24740957888517) (lf 3440925) (lf 24740957888517) (lf 24740957888517)) (lf 95119098552453) (lf 140200686117039) (lf 123710025212121)) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (lf 32438747504683) (lf 57729796874311) (lf 131957033582792)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 16040452263) (lf 123709085556881) (lf 111225898279995991999184976)) (node (lf 14966841503) (lf 93696104730988573316399126) (lf 123159866572952) (lf 70927023611969)))) (node (node (node (node (lf 872488965) (lf 3326211) (lf 872488965) (lf 872488965)) (lf 88521357631641) (lf 105015911211163) (lf 6510321693)) (node (node (lf 1433745) (lf 3408169) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 70922862583865) (lf 7181492323)) (node (node (lf 100615582834835) (lf 3293521) (lf 100615582834835) (lf 100615582834835)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 7315742765)) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (lf 91882494582086001678942224) (lf 6241689621) (lf 9445818463007429755056))) (node (node (node (lf 13221666949) (lf 3326221) (lf 13221666949) (lf 13221666949)) (lf 8264866511433774596240) (lf 11658630518499585654812) (lf 69825498701915)) (node (node (lf 14026940557) (lf 3309873) (lf 14026940557) (lf 14026940557)) (lf 57727649128487) (lf 140750441922720) (lf 61029942616135)) (node (node (lf 31337759301653) (lf 3490139) (lf 31337759301653) (lf 31337759301653)) (lf 95119232770189) (lf 6241755205) (lf 1957999)) (node (node (lf 121506572181645) (lf 1245208) (lf 121506572181645) (lf 121506572181645)) (lf 132503030800529) (lf 122610110881943) (lf 208915800096860))) (node (node (node (lf 110511187370117) (lf 3375385) (lf 110511187370117) (lf 110511187370117)) (lf 24741763391523) (lf 69823216672815) (lf 140202833862815)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (lf 89464347826477860678565896) (lf 1630279) (lf 7047274537)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (lf 7449468971) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 6375596055) (lf 1523770) (lf 6375596055) (lf 6375596055)) (lf 34638441930791) (lf 6510288969) (lf 140203773386943))) (node (node (node (lf 9887797112474236461060) (lf 3178785) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1368103) (lf 140200551866551) (lf 123710025179345)) (node (node (lf 10537345173) (lf 3375433) (lf 10537345173) (lf 10537345173)) (lf 32438747488291) (lf 44535120437257) (lf 7449976939)) (node (node (lf 32437673615379) (lf 3309935) (lf 32437673615379) (lf 32437673615379)) (lf 26941189365801) (lf 132505178546321) (lf 132507192107241)) (node (lf 35736342749209) (lf 12752183446) (lf 6241869851) (lf 70926084087873)))) (node (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 123705863954585) (lf 12550750362) (lf 761933)) (node (node (lf 1140957193) (lf 3522857) (lf 1140957193) (lf 1140957193)) (lf 127005875298467) (lf 35738222010401) (lf 7047241797)) (node (node (lf 118209782161559) (lf 3424597) (lf 118209782161559) (lf 118209782161559)) (lf 59926672416811) (lf 876621) (lf 7584194637)) (node (node (lf 33537319477269) (lf 3441021) (lf 33537319477269) (lf 33537319477269)) (lf 132503030849709) (lf 1531274456344330260) (lf 811091))) (node (node (node (lf 13745036271621) (lf 3260687) (lf 13745036271621) (lf 13745036271621)) (lf 2617548835) (lf 35738356244511) (lf 69825498701855)) (node (node (lf 11879587985) (lf 3424567) (lf 11879587985) (lf 11879587985)) (lf 26940786647049) (lf 1613893) (lf 108203214755541699262988326)) (node (node (lf 18143619751945) (lf 3277151) (lf 18143619751945) (lf 18143619751945)) (lf 1062946280693907620) (lf 100344827939109294114897932) (lf 69826572574823)) (node (node (lf 990879889489084556) (lf 126455112319016) (lf 990879889489084556) (lf 990879889489084556)) (lf 8855301943827497320592) (lf 999917878962077846) (lf 1711438234393477180))) (node (node (node (lf 110512261177481) (lf 3490073) (lf 110512261177481) (lf 110512261177481)) (lf 3020234789) (lf 96114251522628260181950494) (lf 1144037465621479582)) (node (node (lf 15944596496403) (lf 3350935) (lf 15944596496403) (lf 15944596496403)) (lf 97318121808009) (lf 179227241136199) (lf 7584161865)) (node (node (lf 119307817394327) (lf 3408231) (lf 119307817394327) (lf 119307817394327)) (lf 11879702699) (lf 53331750363153) (lf 1080995317913796782)) (node (node (lf 10805829783) (lf 131954818023496) (lf 10805829783) (lf 10805829783)) (lf 30239992635415) (lf 12691792317210438467608) (lf 1153061708313116862))) (node (node (node (lf 95118293082253) (lf 3359011) (lf 95118293082253) (lf 95118293082253)) (lf 56628003282983) (lf 140200551833759) (lf 141302345474265)) (node (node (lf 1237015) (lf 3490121) (lf 1237015) (lf 1237015)) (lf 10994736874783114616866) (lf 99135754527523827993837576) (lf 7449960491)) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 62126769446959) (lf 745555) (lf 141303419363537)) (node (lf 35736342732825) (lf 35737953558569) (lf 14967087323) (lf 141303419248833))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (lf 35736342700049) (lf 1531963) (lf 6510321755)) (node (node (lf 918820095555379332) (lf 3309861) (lf 918820095555379332) (lf 918820095555379332)) (lf 10846928735012546469922) (lf 1581121) (lf 9445746397716005191840)) (node (node (lf 47830836387863) (lf 3260747) (lf 47830836387863) (lf 47830836387863)) (lf 102815948431523) (lf 114912455614601) (lf 16040943787)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 62126769446957) (lf 5973368853) (lf 132507057660081))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 33539064438813) (lf 123709890863261)) (node (node (lf 5435957257) (lf 3375405) (lf 5435957257) (lf 5435957257)) (lf 1035927981531652258) (lf 96718788228421268288176160) (lf 7315431461)) (node (node (lf 819742003801809042) (lf 3408215) (lf 819742003801809042) (lf 819742003801809042)) (lf 59927477723173) (lf 1925339) (lf 7315497005)) (node (node (lf 85837127663781805736230924) (lf 3383707) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 97318390276241) (lf 52232641372183) (lf 8523800663))) (node (node (node (lf 40134926016521) (lf 3424531) (lf 40134926016521) (lf 40134926016521)) (lf 6644129827) (lf 69823350956079) (lf 12913288357932669026334)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (lf 57727649128457) (lf 4899512325) (lf 1071984270166769830)) (node (node (lf 48932092911641) (lf 3440993) (lf 48932092911641) (lf 48932092911641)) (lf 1433647) (lf 15906480325) (lf 69826438291503)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (lf 3959840803) (lf 1777753) (lf 14093889002893308969022))) (node (node (node (lf 1155085) (lf 3326235) (lf 1155085) (lf 1155085)) (lf 11342749859) (lf 106115691372719) (lf 106389051217826615441096736)) (node (node (lf 1677893637) (lf 3506497) (lf 1677893637) (lf 1677893637)) (lf 1044931881915957384) (lf 1646665) (lf 132506789404841)) (node (node (lf 972861642219094152) (lf 3359083) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819226795) (lf 12396716473473078722576) (lf 62129856913489)) (node (node (lf 14966579355) (lf 1884262) (lf 14966579355) (lf 14966579355)) (lf 93696104730989123407855638) (lf 123159866687688) (lf 8658083905)))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 1335443) (lf 1335443)) (lf 87046200935750735069642768) (lf 11584834534455803985946) (lf 6241869853)) (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (lf 100616656707747) (lf 70922862583869) (lf 843875)) (node (node (lf 10256777031044749778962) (lf 3178833) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 129205167022243) (lf 128107668906181) (lf 7584194667)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 62125695639569) (lf 6241853509) (lf 8892402629997261095088))) (node (node (node (lf 11074117765) (lf 3178765) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 4362575917) (lf 123160135041180)) (node (node (lf 9731940489) (lf 3522861) (lf 9731940489) (lf 9731940489)) (lf 57727112241189) (lf 141300197744801) (lf 1603340847549022244)) (node (node (lf 1253401) (lf 3227993) (lf 1253401) (lf 1253401)) (lf 90673421238057828838834188) (lf 6241787981) (lf 131957302050988)) (node (node (lf 86322065875085) (lf 3506559) (lf 86322065875085) (lf 86322065875085)) (lf 132503030833297) (lf 103367511405016791359471638) (lf 7986667575))) (node (node (node (lf 92918464454789) (lf 3211543) (lf 92918464454789) (lf 92918464454789)) (lf 11476983971) (lf 69823216705591) (lf 140202833862875)) (node (node (lf 5570224147) (lf 3522875) (lf 5570224147) (lf 5570224147)) (lf 89464347790445215167578120) (lf 565253) (lf 1908841)) (node (node (lf 84628054252196339615170568) (lf 3375461) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7449485359) (lf 15906480269) (lf 132507192090855)) (node (node (lf 4228112411) (lf 1490998) (lf 4228112411) (lf 4228112411)) (lf 1343636) (lf 53332287348809) (lf 141304358887647))) (node (node (node (lf 42333143932933) (lf 3490077) (lf 42333143932933) (lf 42333143932933)) (lf 11342749829) (lf 140200686117023) (lf 123710025212113)) (node (node (lf 10268876947) (lf 3211591) (lf 10268876947) (lf 10268876947)) (lf 32438613270563) (lf 44535120453641) (lf 128108541313192)) (node (node (lf 32437673631771) (lf 3211631) (lf 32437673631771) (lf 32437673631771)) (lf 16040583343) (lf 132505178579089) (lf 111225898279995991999184944)) (node (lf 1318945) (lf 105015642742935) (lf 1794139) (lf 8657969249)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (lf 106113677910173) (lf 12752216234) (lf 6510321741)) (node (node (lf 1433759) (lf 3424553) (lf 1433759) (lf 1433759)) (lf 127005875314855) (lf 35738356162593) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3342673) (lf 118207768879251) (lf 118207768879251)) (lf 1417261) (lf 8560262138234951729288) (lf 925805)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (lf 91882494649641645491191824) (lf 1531274456747098180) (lf 974947))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773776) (lf 1564735) (lf 53332690034719)) (node (node (lf 10805715081) (lf 3277107) (lf 10805715081) (lf 10805715081)) (lf 57728185999399) (lf 1153027620231053472) (lf 61029808136231)) (node (node (lf 18143619768329) (lf 3162463) (lf 18143619768329) (lf 18143619768329)) (lf 130303739125925) (lf 5167947789) (lf 62129856929895)) (node (node (lf 720662262378037388) (lf 100066027552796) (lf 720662262378037388) (lf 720662262378037388)) (lf 132504104607889) (lf 119311441649815) (lf 208915800096828))) (node (node (node (lf 110512261111941) (lf 3408153) (lf 110512261111941) (lf 110512261111941)) (lf 2751766563) (lf 69823216672799) (lf 140202699612375)) (node (node (lf 10403111059) (lf 3326269) (lf 10403111059) (lf 10403111059)) (lf 97318121824421) (lf 56630687899719) (lf 62129454243913)) (node (node (lf 84122774184073) (lf 3506533) (lf 84122774184073) (lf 84122774184073)) (lf 4228243495) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 6375858207) (lf 1572928) (lf 6375858207) (lf 6375858207)) (lf 34638441930775) (lf 6510288921) (lf 140754603065566))) (node (node (node (lf 9887797121270329483268) (lf 3244321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239321546787) (lf 140200551866543) (lf 123710025113761)) (node (node (lf 10268876933) (lf 3408201) (lf 10268876933) (lf 10268876933)) (lf 58827026554915) (lf 48933703852041) (lf 7315742819)) (node (node (lf 50029859659795) (lf 3342703) (lf 50029859659795) (lf 50029859659795)) (lf 35737416622125) (lf 132506252353681) (lf 141303419363565)) (node (lf 53328528793625) (lf 12282282134) (lf 6376087579) (lf 141304358904033)))) (node (node (node (node (lf 4630683653) (lf 3490053) (lf 4630683653) (lf 4630683653)) (lf 123708011454623) (lf 104466155389082) (lf 6241755165)) (node (node (lf 2214731789) (lf 3195179) (lf 2214731789) (lf 2214731789)) (lf 127005875364007) (lf 35738221944865) (lf 7315677253)) (node (node (lf 100615985488019) (lf 3473749) (lf 100615985488019) (lf 100615985488019)) (lf 59926403964965) (lf 876635) (lf 7584194605)) (node (node (lf 51131384602653) (lf 3473789) (lf 51131384602653) (lf 51131384602653)) (lf 106114751783081) (lf 1531274456746983444) (lf 811059))) (node (node (node (lf 22541666164741) (lf 3293455) (lf 22541666164741) (lf 22541666164741)) (lf 6644080675) (lf 69823350956091) (lf 69825364451415)) (node (node (lf 14027071633) (lf 3473719) (lf 14027071633) (lf 14027071633)) (lf 57727649128485) (lf 5167980613) (lf 108203214782563847118569510)) (node (node (lf 31338296188949) (lf 3318163) (lf 31338296188949) (lf 31338296188949)) (lf 8707655931444491223180) (lf 14027432133) (lf 62129856897071)) (node (node (lf 990878240020267148) (lf 131952670539816) (lf 990878240020267148) (lf 990878240020267148)) (lf 8855301943827497287824) (lf 122060287959190) (lf 2089087))) (node (node (node (lf 110512261243017) (lf 3522841) (lf 110512261243017) (lf 110512261243017)) (lf 2751766533) (lf 106115691405495) (lf 1144036915530088606)) (node (node (lf 1677893651) (lf 3375425) (lf 1677893651) (lf 1677893651)) (lf 128104447385737) (lf 127008023060679) (lf 7584161833)) (node (node (lf 119307280507017) (lf 3424615) (lf 119307280507017) (lf 119307280507017)) (lf 11879702695) (lf 62127843385361) (lf 1144046262788374702)) (node (node (lf 12819112095) (lf 1638472) (lf 12819112095) (lf 12819112095)) (lf 34638307581975) (lf 123709622509769) (lf 140203706269886))) (node (node (node (lf 112710479126669) (lf 3391779) (lf 112710479126669) (lf 112710479126669)) (lf 56628540153895) (lf 7084410014100092207262) (lf 123709890961569)) (node (node (lf 17044108140563) (lf 3539273) (lf 17044108140563) (lf 17044108140563)) (lf 10994736881380318609451) (lf 99135754527527676485877768) (lf 7181459499)) (node (node (lf 10404369013426501148690) (lf 3457393) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737416605737) (lf 679955) (lf 141303419363505)) (node (lf 53328528777241) (lf 35737953558553) (lf 14832853147) (lf 141304291786976))))) (node (node (node (node (node (lf 141839281831940) (lf 3195139) (lf 141839281831940) (lf 141839281831940)) (lf 53328528744465) (lf 34638710399019) (lf 6510321755)) (node (node (lf 918828891648401540) (lf 3211559) (lf 918828891648401540) (lf 918828891648401540)) (lf 10847144907794660253730) (lf 35738356260921) (lf 9445746397716005126304)) (node (node (lf 47832447000599) (lf 3293515) (lf 47832447000599) (lf 47832447000599)) (lf 129204227498147) (lf 128107668906183) (lf 130857723322538)) (node (node (lf 120409073885339) (lf 3424627) (lf 120409073885339) (lf 120409073885339)) (lf 62125695672337) (lf 6241804357) (lf 141303419117745))) (node (node (node (lf 11074084997) (lf 3178761) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 4094124077) (lf 123160135155916)) (node (node (lf 3288604689) (lf 3391789) (lf 3288604689) (lf 3288604689)) (lf 1384489) (lf 96718788228421268019740704) (lf 1603340847951921220)) (node (node (lf 963857191877664914) (lf 3424599) (lf 963857191877664914) (lf 963857191877664914)) (lf 90673421238059478307651620) (lf 15705260236) (lf 132507057873069)) (node (node (lf 88521223397525) (lf 3408255) (lf 88521223397525) (lf 88521223397525)) (lf 132503030833321) (lf 103367511432038939215151174) (lf 8523800631))) (node (node (node (lf 40134926082057) (lf 3490067) (lf 40134926082057) (lf 40134926082057)) (lf 87650737709102135901454371) (lf 69823350956063) (lf 12913288357932668993566)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (lf 57728185999369) (lf 630853) (lf 127558852591782)) (node (node (lf 84626873552489231146975240) (lf 3490145) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3288719403) (lf 13758931085) (lf 13503521126143666995246)) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (lf 3959840787) (lf 6510288983) (lf 14093889002893308837950))) (node (node (node (lf 24740152582149) (lf 3375389) (lf 24740152582149) (lf 24740152582149)) (lf 11611185315) (lf 106115691372703) (lf 106390194929471084095537184)) (node (node (lf 1946329093) (lf 3522881) (lf 1946329093) (lf 1946329093)) (lf 1044931881915941000) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 972865490711134344) (lf 3391851) (lf 972865490711134344) (lf 972865490711134344)) (lf 16040452267) (lf 132505178579145) (lf 62129856716849)) (node (node (lf 12819095703) (lf 1966192) (lf 12819095703) (lf 12819095703)) (lf 93696104703966975552176150) (lf 123159866687640) (lf 70927023743073)))) (node (node (node (node (lf 10872832132) (lf 3285391) (lf 10872832132) (lf 10872832132)) (lf 87046201075363972919820304) (lf 11584825526706189451290) (lf 6510321741)) (node (node (lf 148437157003280) (lf 3326247) (lf 148437157003280) (lf 148437157003280)) (lf 127004935774371) (lf 35738356228145) (lf 876643)) (node (node (lf 10256777044239291965458) (lf 3211601) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1053937981860438178) (lf 8560262142083443769540) (lf 893035)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 62126769446929) (lf 6241853461) (lf 9445818464107209818288))) (node (node (node (lf 13221601413) (lf 3195149) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 4362575901) (lf 1826911)) (node (node (lf 10805715085) (lf 3178801) (lf 10805715085) (lf 10805715085)) (lf 31339370061863) (lf 106115624206496) (lf 1603340847951675428)) (node (node (lf 18143619768341) (lf 3359067) (lf 18143619768341) (lf 18143619768341)) (lf 90673421238059478307602444) (lf 7315529805) (lf 130307833036972)) (node (node (lf 121506572230805) (lf 3539327) (lf 121506572230805) (lf 121506572230805)) (lf 106114751733905) (lf 103367511432038939215052822) (lf 8657936477))) (node (node (node (lf 110510650499205) (lf 3227927) (lf 110510650499205) (lf 110510650499205)) (lf 93469629776035) (lf 69823216705583) (lf 140202833862871)) (node (node (lf 82814444134824463330082835) (lf 3195197) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 89464347826474012186542088) (lf 112713432342661) (lf 7584161895)) (node (node (lf 84628054252200188107210760) (lf 3391845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3154468903) (lf 8707854109071898083468) (lf 140203907735787)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (lf 1499191) (lf 53332287348761) (lf 141304358887615))) (node (node (node (lf 42334217674757) (lf 3522845) (lf 42334217674757) (lf 42334217674757)) (lf 11611185285) (lf 105015911309487) (lf 141302345490653)) (node (node (lf 10537312403) (lf 3227975) (lf 10537312403) (lf 10537312403)) (lf 58826892337187) (lf 57729259986953) (lf 131957033337000)) (node (node (lf 32437539397651) (lf 3244399) (lf 32437539397651) (lf 32437539397651)) (lf 8781505959783715651750) (lf 132506252353737) (lf 111225898279995991998988336)) (node (lf 18144022470681) (lf 104465886920854) (lf 6376104027) (lf 8657969217)))) (node (node (node (node (lf 2483134469) (lf 3424517) (lf 2483134469) (lf 2483134469)) (lf 123705863954589) (lf 12752216218) (lf 53332555702301)) (node (node (lf 11678236816) (lf 3457321) (lf 11678236816) (lf 11678236816)) (lf 100617059360931) (lf 70922862583841) (lf 7181459491)) (node (node (lf 100615985504407) (lf 3375445) (lf 100615985504407) (lf 100615985504407)) (lf 26941055131685) (lf 8560262142083443769480) (lf 7584194637)) (node (node (lf 18143888236557) (lf 3391869) (lf 18143888236557) (lf 18143888236557)) (lf 97318524526761) (lf 1531274456747098132) (lf 974931))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624741008) (lf 35738356244535) (lf 69825498701911)) (node (node (lf 11879456905) (lf 3359031) (lf 11879456905) (lf 11879456905)) (lf 57727112241161) (lf 1153027620231053472) (lf 108203214782563847118798918)) (node (node (lf 31338296188951) (lf 3211615) (lf 31338296188951) (lf 31338296188951)) (lf 130303739076749) (lf 7315628109) (lf 69826572574827)) (node (node (lf 8117288054694580748428) (lf 1277980) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7084346957107568115856) (lf 122609976533143) (lf 208915799965756))) (node (node (node (lf 92919001391241) (lf 3424537) (lf 92919001391241) (lf 92919001391241)) (lf 3020202019) (lf 96114251527134608856825886) (lf 140202699579551)) (node (node (lf 84672462880915) (lf 3277119) (lf 84672462880915) (lf 84672462880915)) (lf 92919941079177) (lf 179226167279687) (lf 62129454243881)) (node (node (lf 119307280507029) (lf 3539301) (lf 119307280507029) (lf 119307280507029)) (lf 7449468967) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 86441664369572614550798358) (lf 139650862661696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 65425170178103) (lf 5973286937) (lf 140754603065534))) (node (node (node (lf 86321394720901) (lf 3277089) (lf 86321394720901) (lf 86321394720901)) (lf 56627600613411) (lf 140200551866527) (lf 141302345490593)) (node (node (lf 10537312389) (lf 3424585) (lf 10537312389) (lf 10537312389)) (lf 58827831894059) (lf 57729796874249) (lf 7315742763)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 35737416622121) (lf 1008921229187940496) (lf 132507192107185)) (node (lf 53330676293663) (lf 104465886920854) (lf 6107586587) (lf 141304358904001)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 35738222026797) (lf 761885)) (node (node (lf 3288473613) (lf 3244331) (lf 3288473613) (lf 3288473613)) (lf 819750800968704162) (lf 96716463925156082222497824) (lf 6644342821)) (node (node (lf 118208171532435) (lf 3490133) (lf 118208171532435) (lf 118208171532435)) (lf 33538393350181) (lf 181426532859980) (lf 893005)) (node (node (lf 85837127537679366701088780) (lf 3506557) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 132503030849705) (lf 1761367) (lf 679987))) (node (node (node (lf 40133852209157) (lf 3326223) (lf 40133852209157) (lf 40133852209157)) (lf 2886000675) (lf 35738356211759) (lf 69825364451359)) (node (node (lf 14027202705) (lf 3506487) (lf 14027202705) (lf 14027202705)) (lf 57728185999397) (lf 5167980613) (lf 108203214782563297027211302)) (node (node (lf 48930482233365) (lf 3342687) (lf 48930482233365) (lf 48930482233365)) (lf 1062946280693907596) (lf 14832771277) (lf 69826572574767)) (node (node (lf 990879889489035404) (lf 1376296) (lf 990879889489035404) (lf 990879889489035404)) (lf 3959873587) (lf 118761685827734) (lf 69826975096895))) (node (node (node (lf 756688309946753156) (lf 3195163) (lf 756688309946753156) (lf 756688309946753156)) (lf 3020201989) (lf 106115691405487) (lf 1843297)) (node (node (lf 1946329107) (lf 3408193) (lf 1946329107) (lf 1946329107)) (lf 792726454291169416) (lf 14362935495) (lf 7047028777)) (node (node (lf 88520954912905) (lf 3457383) (lf 88520954912905) (lf 88520954912905)) (lf 12819243183) (lf 62128917192721) (lf 1144045712696983726)) (node (node (lf 14966595743) (lf 1753174) (lf 14966595743) (lf 14966595743)) (lf 65425170161687) (lf 123709622509721) (lf 2105473))) (node (node (node (lf 112711552868493) (lf 3457315) (lf 112711552868493) (lf 112711552868493)) (lf 30239724199971) (lf 9371810785588751483038) (lf 123709890896033)) (node (node (lf 30238247673875) (lf 3162443) (lf 30238247673875) (lf 30238247673875)) (lf 10994736881380318601250) (lf 99135754527527676485861384) (lf 13355938164705535475754)) (node (node (lf 87421711769747) (lf 3482023) (lf 87421711769747) (lf 87421711769747)) (lf 26941055115281) (lf 6107619411) (lf 141303419347177)) (node (lf 35736342732817) (lf 31339772715033) (lf 14967070875) (lf 141304291655872))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ae30486310ccd 0x185e2aa86170cd1 0x27b62d5879f07c9 0x27be08586390882) (w 0x27c6141873d0d71 0x1eb408385cf0b59 0x1b9414a82e493e7 0x994136800e93eb)) (q (w 0x89c10b809693ef 0x27e6209833e842f 0x22be41a8991115d 0x27ee2ba83b30f21) (w 0x147c404898d1205 0x266448c49fd800e 0x239e41188e693ff 0x25fc4a94a01893e))) (q (q (w 0x202640588089407 0x5bc418880b800e 0x28160d281a100ea 0x23c4038993106d) (w 0x5bc0b68a07800e 0x28260d281a100d6 0x9c2505c98f11c1 0x22da506c009001a)) (q (w 0x26944ac4a0f934a 0x1ae4508c94d12b3 0x1a3412d827d0d52 0x15d43434a138f56) (w 0x285e4cc8996942b 0x128c3db8a1991be 0x28764cc88de9437 0x286a50fca190945)))) (q (q (q (w 0x92c1894a218412 0x247a511c343067e 0x15c1724a25903e 0x9341524a278766) (w 0x28ae03d80c09453 0x20fa516c6190ccd 0x23c441fc08f102a 0x28c603d8342945f)) (q (w 0x209a519c6030f65 0x23c02588351322 0x28de4c187a0946b 0x1eda51cc22d012d) (w 0x26944ca4a3b8c3e 0x1e843db8983147b 0x29064cc8854947f 0x26a4521c98f124d))) (q (q (w 0x1b1a523c5ab148b 0x263c45d4a49852a 0x1f0a525c9a91177 0x7ec2544a4d8c5e) (w 0x294631b8666949f 0x294e0f080d50249 0x29564ae898f1351 0x268a52bc401094d)) (q (w 0x5ac20549a3934a 0x184c101866694b3 0x230641188c094b7 0x25da4aec98f12b9) (w 0x285c4bc4a5d9346 0x265c4cc894294bf 0x251a530c667132f 0x298e47289479292))))) (q (q (q (q (w 0x28642544a658cce 0xfd40f3812694cf 0x264c4804a6987e2 0x23c28f883714d7) (w 0x29be39e873514db 0x22de45b89a510a5 0x63a538c44d0f8d 0x268c4a04a7383ca)) (q (w 0x222e4b8888a94eb 0x277a53bc3b10f21 0x263c4a84a798bc2 0x278253dc8a912a3) (w 0x15bc28b4a7d8bc6 0x2a062bc87a094ff 0x227250eca1d10d1 0x9a416f489d9326))) (q (q (w 0x26644534a838746 0x217e4c9885e914f 0x15e42cc4a85909a 0x206640c8944950f) (w 0x145c28a853d09a1 0xcbc53d86ae8a7b 0x118c20b4a7b8e42 0x253e4cc894e9513)) (q (w 0xe7404b4a8b92f2 0x26744bf88aa951b 0x21be411886e9157 0x25a547c46507dd) (w 0x2a4e1af8a9183ba 0x2a3a54ac949133d 0x25fc48e4a8f8522 0x118404b4a9792a6)))) (q (q (q (w 0xcec2a680849533 0xa341fa4a9b8672 0xe8c13482e6953b 0x2a864bf899c953f) (w 0x2a8e19788ab0f69 0x21ae48d898f10d5 0x1aea552c4350839 0x1c843da4aa79422)) (q (w 0x2aae26e85be9553 0xfca556c29505c5 0xe9c1734aaf88f6 0x1c243c64ab184d2) (w 0x21a64cc88689567 0x25a50eca1d0349 0xe7c1724ab586ca 0x2ae6182833a956f))) (q (q (w 0xfca55dc291012d 0x18443344abd88ba 0x9241734abf8fda 0x11b404b4ac185ca) (w 0x268c4ca4ac388d6 0xfca563c7c7158b 0xe5c04b4ac988e6 0x2ad60ee8ab4872f)) (q (w 0x764565c4170836 0x2b3e31b87c6959b 0x242254cc45f1531 0xc1420d4815902a) (w 0x2094462840a95a3 0x2b4e13182de904b 0x1f6256ac263049d 0x11dc04b4ad78c9e)))))) (q (q (q (q (q (w 0x207c4364ad988ea 0x2b6e237841490db 0x2b761df84370815 0x170a56fc9010a3d) (w 0x182c2cd4ae189ba 0xda41724ae38af6 0x2b6e1818ada95cb 0x2b9e0c08471082d)) (q (w 0xf92574cadb012e 0x246a575c7a7089a 0x2bb64cd891b931e 0x1edc577ca190949) (w 0xd841724af1886e 0x1ec5744af386d6 0x2bde3cc87c695eb 0x279434687a30d71))) (q (q (w 0x16aa57cc273052a 0x17fc32d4afb8af2 0x1be43534afd83ca 0x17fc3ee4aff8de6) (w 0x1b9c26f4b01882e 0x157c3b84b0389c6 0x281a583c38f160b 0xf8c08482830502)) (q (w 0x46c5554b0987ca 0x201447f851e9617 0x2ec1b08096900b 0x2c362b9809691ff) (w 0x2c3e1da83a1012d 0x2652588c39f012d 0x28f44624b13941e 0x2c5622184a0947b)))) (q (q (q (w 0x16e258bc117012d 0x1d343604b198c96 0x2c7608c85bc9637 0x235a58fc0bb012d) (w 0x116c46bc83b12e2 0x117420b4b21811e 0x248e4d289229647 0x1fc41048a670f69)) (q (w 0x110c3f484a0964b 0x1b4c13e82ca964f 0x1ed450c84a09653 0x1ed2596c4371657) (w 0x9f41f14b2f958e 0x46c1fa4b318f56 0x28e610d8a389667 0x216a59aca0b10ad))) (q (q (w 0x9341894b379292 0x11241f14b3986c6 0x20c1a14b3b84f2 0x2cfe13986ba967b) (w 0x203e28f880f1209 0xb4a482c41f0941 0xa341f84b4184b2 0x2d1637487929687)) (q (w 0x6fa0acc15905bd 0x11c0a84b478442 0x2d225a5c5d71693 0x10d41f84b4983fa) (w 0x2d3e08d83f2969b 0x2a1a5a8c4c10b39 0x18bc3324b538982 0x2d462e98b508ccb))))) (q (q (q (q (w 0x2d56355879b0b31 0x2d5e34687190d51 0x52a5acc61316a1 0x1aba5adc5d50412) (w 0x260a5aec4c10db6 0x16645408917134a 0x260e34685790f52 0x224a540c68d0d4d)) (q (w 0x290448c4b5f929e 0x225c4bf88589233 0x2d860fd84a29483 0x2d82481c9030a3d) (w 0x4841fa4b638842 0x2d9e2ac866896cb 0x282e2538a0b1129 0x216c168881f1131))) (q (q (w 0x298c334481f84e6 0x3ec21a83f296d3 0x2d260718b4896d7 0xfc244ac98f1129) (w 0xd6c1884b6d852a 0x2dc647384a496df 0x23c48689911069 0x225a5bac56316e7)) (q (w 0x7940c9481b9036 0x20de41b808e912f 0x215a411c82310b9 0x1c543da4857931e) (w 0x216e54a885a90bb 0x19a24a9caa112a5 0x254c3534aa183fa 0x22be457808e96ef)))) (q (q (q (w 0xe6404b43918722 0x135435d4b798752 0x41c3d683e496f7 0x2dfe1468a6896fb) (w 0x1ed45c0ca5f0ee1 0x2e1613b86ba9707 0x1ee45c3caed0b2d 0x2a062608a809713)) (q (w 0x2cb25c5c27307e9 0x3fc5034b2d8846 0x18442cb4b8d8206 0x1a4c34a89fc971f) (w 0x2e4e02e85149723 0x1e743dc89530d51 0x2e3c57687b6972b 0x16f428485c2972f))) (q (q (w 0xfcc1b48a908a13 0x156c27e4a9187ea 0x2ca45af86a89733 0x12a2594c68d0da6) (w 0xfe25cdc14f166a 0x242428f4b9d84e6 0x2e7e30c87b69213 0x2d4012815f00c1)) (q (w 0x199c40c89269743 0x249e3a886c09033 0x532415c98d1055 0x3ec2d64ba381fe) (w 0x2e9e02e82e4974b 0x1a5d4c1070299 0x6fa401c9911006 0x1f1a5d5c07b043e))))))) (q (q (q (q (q (q (w 0x266c3d94bad8fc6 0x15fc31885a6975f 0x1d4437186c29763 0x2ed602d82e49767) (w 0x1d4c3614bb78766 0x60c0dc4bb98526 0x2ef6182824e9777 0x2efe13183050671)) (q (w 0x16f25e0c705061d 0x2f1607d8bc38c5e 0x18a631685210c51 0x134c316c5790b59) (w 0x247c54a87ba978f 0x2a5602b80c0923f 0x25a5e4c11b02cd 0x2a3223dc47908f6))) (q (q (w 0x10d45984a8d875e 0x2f3625d850e9797 0x2f3e2338465012d 0x143a526c7331499) (w 0x16e25e8c5430a7e 0x79c04b4bd38bf6 0x1524380852697ab 0xfc25ebc7910f26)) (q (w 0x44c0b04bd98522 0x2f362698bcc97b7 0xfcc1f881171575 0x2f762bc8b889577) (w 0x16f25efc5790b2d 0x162c3554be1822a 0x10d420a4be38f36 0x3ac088816297cb)))) (q (q (q (w 0x2fa626e85b897cf 0x2fae3a787270f1d 0x1e425f6c1950c55 0x12d25f7c6e30ea2) (w 0x1ca43c74bf1886a 0x2fd603d81b497e7 0x105a515c5731455 0x8945154bf78bfa)) (q (w 0x25c441d4bf98756 0x115c46b808e9077 0x17021bcc379071a 0x244241445789ba) (w 0x264443945c18126 0x139c2d348d7906a 0x235c04744e78cc6 0x2fee5f1859491af))) (q (q (w 0x1ecc39987090f1d 0x18f45364bfd8f8a 0x63c20b4bff8c82 0x300e02e81689803) (w 0x1eda602c11b0b75 0x193c3ee4c07970e 0x15242a5833e9813 0x303609183f29817)) (q (w 0x5a42a5802b0111 0x228a044c057152a 0xce240ac51f102a 0x15bc3414a958826) (w 0x264c4b64c0f8bc6 0x240628f87471202 0x5ec003880910c1 0x2186183824e9013))))) (q (q (q (q (w 0x1052515c0591455 0x9cc1f34c11860a 0xe6c04b4c1381f6 0x269451b439b875a) (w 0x305609083f2946f 0x2312549c0bb1525 0x23a446648c5934a 0x305e13e82ce919b)) (q (w 0xb7a60cc4c109f5 0x201c0034c1b809a 0x274608389d0900f 0x29ae28f8a6b126d) (w 0xac0604c1d8c86 0x20ee41d808e983f 0x16aa5c9c4dd1725 0x1b02610c579020e))) (q (q (w 0x1a3435c4c2389ba 0x2f02613c73b184b 0xd8c5144bc186ce 0x30a623987dc9453) (w 0x2baa5dcc6e51771 0x1ba45db4aeb877e 0x2f9e1098be6976f 0x2c1a4f8c7ab13e1)) (q (w 0x172c6104b078fe6 0x284e3698a129843 0x27ba5a4c5d31691 0x108c57849ef8f5a) (w 0xde61c5837895e3 0x2822273c5cd09cd 0x1ea45844a09884a 0x204e40980069613)))) (q (q (q (w 0x1a406c80d000d 0x207401040079022 0x205e40b80209023 0x23a010c8210041) (w 0x20d4047481d9072 0x23e41e808e9043 0x33a41ac843019d 0x21140674839908e)) (q (w 0x33e42080ce907b 0x91a0ebc87103ad 0x21fc123484190fa 0x211643d82469087) (w 0xf22123c881048d 0x241c28f43c9916a 0x14ee485853a8a3f 0x17e2423c9310bf1))) (q (q (w 0x24bc2fc48719266 0x21ee4b386fe8bf3 0x1bfa43ec9690dfd 0x26143d046ff92ca) (w 0x22064c387a090ff 0x1e8245ac98b0f41 0x269406747a19312 0x21164d28844819f)) (q (w 0x1bfa2fcc9a50bf1 0x25fc47c46ff934a 0x241e4bf895e91f3 0x210a485c97f12f9) (w 0x25fc43e484392fe 0x23ee4a488fa90fb 0x2042494c9491251 0x252441c48119292)))))) (q (q (q (q (q (w 0x14ee4a4853a9073 0x231a438c94910e1 0x266441a48c79332 0x21064cc8840906b) (w 0x21ea423c999108d 0x266443f487b9332 0x23de4c788f690ff 0x20f240bc98f102d)) (q (w 0x263c440483d931e 0x22b647488ac9103 0x8244dc8e91135 0x23a40eb402191d2) (w 0x91e474824683af 0x24d2474c99111d5 0x26444b548eb9322 0x20864c88820925f))) (q (q (w 0x233a417c993105d 0x264c40348cf9326 0x24c64c98ade900f 0x212a477c98d11dd) (w 0x2634427484b931a 0x220e4c68882909f 0x24b2444c98d1111 0x25c4406492d931a)) (q (w 0x244e49e8912901b 0x23a003c93d000d 0x24f428f408f927a 0x20ce46d88328a3f) (w 0x21e2432c8db10c9 0x236c447487991b6 0x228e46d88a2911f 0x236246ac8db11a9)))) (q (q (q (w 0x236c40948d991b6 0x236e3d68c209027 0x3a499c7270a4d 0x60420c4935831a) (w 0x28da49eca99012e 0x1a3c51b49498d22 0xe641d4893c92bf 0x25962398414927b)) (q (w 0x259e0c084710831 0x30249ac935082d 0x10724b4c0590ae6 0x45c1f9496b88e6) (w 0x25c622e84af16f2 0x25f634587d10d05 0x1e4a4bfc83f127d 0x29b24c2c5750fea))) (q (q (w 0x1a2a4c3c37b0e1a 0xce24c4c5750fea 0x354095498b80f6 0x80c0d0498d83c2) (w 0x1d5c360498f8c32 0x264e3d383e29323 0xee24ccc25b05a5 0x96c5ab49a58122)) (q (w 0x2d5e51784da95bf 0x308613a8253059d 0x16b2615c3810ee1 0x1672616c8bf1252) (w 0x9d45c644c38986 0x30c61758a06985f 0xf8c617c279185d 0x1e9c1df83ff15d6))))) (q (q (q (q (w 0x268c3e24c33889a 0x24161be8904986b 0x19a261bca0f1661 0x15645a584ff0b26) (w 0x8242ea80470dc2 0x6ec07781929873 0x228417d4c3b837e 0x1b7c60c4c3d800e)) (q (w 0x30fe2aa8a6c9833 0x1bec04789730e8d 0x310e38c8b5c9883 0x311607b80ef001d) (w 0x1cfc1f18a4b0f89 0x165a623c7a704f2 0x1a41974c498afa 0x3fc0674c4b86fe))) (q (q (w 0x1ccc50940cf8afa 0x313e01e82ce989b 0x314617686951089 0x5440a580411719) (w 0x1b841694c5387fe 0x81c0a84c55808e 0x18ec5364c578082 0x5ec2084c598c66)) (q (w 0x20ec450886305f6 0x1a3435d4c5b811e 0x317e47b897a98bb 0x1eac13e86d318b9) (w 0x207447784d898c3 0x1914475887298c7 0x17bc02081c9041e 0x165c0a6814b11b6)))) (q (q (q (w 0x22fc4ff8b371252 0x15e42e583ff1172 0x1cec3e24873820e 0x1e945674c658f46) (w 0x18143078908959f 0x1f0c52285a698cf 0x215c2008c3898d3 0x23944a388e111ee)) (q (w 0x3400580f89873 0x31b61b482a098d7 0x175407186130b2d 0x2a2e545876c98df) (w 0x214a638c9ff0b39 0x30e42534c739246 0x30e6200838b0412 0x79c63ac0d1024d))) (q (q (w 0x1d6a63bc3f107ea 0x96c3544c798e02 0x31f621e8ace98f7 0x31fe42a89ff16a1) (w 0x23d2640c9570d55 0x31fc5a44c83929e 0x24525a4c0e30c26 0x20144864c7f9026)) (q (w 0x111c40e4c858ac6 0x1ccc3604c87888a 0x3ec1fc4c8989a6 0x20144164c8b84e6) (w 0xcbc193807305e2 0x32360b7840e900b 0x27825b1c43d16c5 0x29743b64c8f8d06)))))))) (q (q (q (q (q (q (q (w 0x25404883bc94bb 0x324e3d289de9923 0x1db264ac4510f8d 0x165a64bc7370e16) (w 0x1aa264cc57b0c0a 0x1f0a385c70b0d1e 0xa2264dc73b0f46 0x10d43e24c9d9112)) (q (w 0x32862338b0e993f 0x218a651c43d18c9 0x17d40bd82871116 0x3fc0818357047e) (w 0x102c65187c70f8a 0x268c57583e30812 0x128c46e8a0f118a 0x222e3d38437077e))) (q (q (w 0x1b0a651c26f0799 0x131c4984ca58e66 0x201a653c70b0d5e 0x1f12654c599099a) (w 0x32b62278cab8e7e 0x9543488be3146d 0x32c631d8c94995f 0x1f1a107c8d7041d)) (q (w 0x3252659c1c70392 0x18cc2fc4c9583a6 0x165a65ac57b0c0a 0x52a65bc57b0bde) (w 0x52a65cc1f303a6 0x128a64accb3192a 0x165a65dc1f30876 0x14cc2cc419d833a)))) (q (q (q (w 0x32f649885338b2e 0x242440983c51291 0x14b4295859c9293 0x33063028666997f) (w 0x240a482c43d1209 0x201c40588370e72 0x330e07b800e8e73 0x3316165801505a1)) (q (w 0x542100c2010cd1 0x2e72663c041040a 0x9543544b9d886a 0x115422988369993) (w 0x33361b884b49997 0xca2667c56f0d0d 0x7e40a84cd180e6 0x15a43434cd38082))) (q (q (w 0x335e1bf82d299ab 0x1f1a66cc2090945 0x2dcc2b04cdb8c5e 0x1db43b8835719bb) (w 0x33861e3880a99bf 0x27f2671c46907e1 0x1c5c4984ce581ba 0xf92653c70b194e)) (q (w 0x9640394ce78896 0xb42674c3270656 0xa241684c8b9916 0x1bec17d4ceb8082) (w 0xb4c11d82d099db 0x33c6299890899df 0x33ce01e825d05a5 0x193c50a847b0fb5))))) (q (q (q (q (w 0x33de645814e99eb 0xf9267cc2051039 0xb2a67dc3e3185e 0x2d0267ec25304ea) (w 0x2d0667e880b007a 0x328625c8ca10965 0x2f3a670c3c519c1 0x1cd435b4cff9462)) (q (w 0x33263488cc89a03 0x340e1c680a90ee1 0x341630d871b0f65 0xfca683c1cb0815) (w 0x30345bc4d0988d2 0x1cdc3e24d0b895e 0x7d4081814e9a1b 0xe2410284a89a1f))) (q (q (w 0x344e3a187c49a23 0xe5268ac57b0b29 0x113420843959166 0x346622687c49a2f) (w 0x27fc266825d16a9 0x33fc2574b55929e 0x346e14d86c299ff 0x227441b4d1d8dc6)) (q (w 0xddc22284a09a3f 0x240c348880a9a43 0x349613983f09a47 0x339a693c74f0fa9) (w 0x2cea673c3bf0206 0x1a3c3534b3b877e 0x34ae1a689009a53 0x102a696c1c50299)))) (q (q (q (w 0x10a451d41c38386 0xd5c1a682ca9a5f 0xf1c2be887e9a63 0x8f611e82ce9a67) (w 0x34d61e2869110fd 0x227469bc96d0e8d 0x10ec0e184a29a73 0x7140e986668387)) (q (w 0x34f60e5817a9a77 0x12cc25c83a91585 0x13f626d84fc9a7f 0x31ea6a0c07b037d) (w 0x1fd467a4d438d1e 0x2c961be8b2499eb 0x35164cd891b0b29 0x351e4cd891b0b39))) (q (q (w 0x20726a4ca170f6d 0x31926a5c44b0892 0xefc2268b311496 0x28863088a209a9b) (w 0x16626a7c5d5171d 0x9443cd83cd01b2 0x246c4a886af0d4e 0x354e47b899a9aa3)) (q (w 0x18442ac87b309fe 0x2b3c5258b7c9aab 0x199a6abc44d077e 0x18dc5c785ab025e) (w 0x356630885790f4a 0x1b7402384c11aa9 0x29ba6aac5d50e2a 0x1dc43b6855f0aaa)))))) (q (q (q (q (q (w 0x15640fe8abe94df 0x7bc0d04d5b8bae 0x81c55f4d5d82da 0x2f7a6afc5d50abe) (w 0xe2c5274bdf8b96 0x23e647c891c949f 0x17543088d470f65 0x2a1e2e58a869ac3)) (q (w 0x26d26b1c1211555 0x24a445f49b59986 0x1c741c08b829acb 0x35a66a287b69acf) (w 0x2d2a6b5c57b0c16 0x35b620080e303f6 0x1bdc0bd88651211 0x32437bc4090816))) (q (q (w 0x1e6c2ca4d6f8816 0x130436f8d718d4e 0x35d648c814c9ae7 0xdac14f4d778b32) (w 0x35ee3908c7a9af3 0x2e326bec3ab0971 0x351c6974d7f86fe 0x204a6c0c0e30c3e)) (q (w 0x2f8c4848caf04ba 0x1c3c3cf87970afa 0x35cc6b585950e3e 0x265426086df16a2) (w 0x1edc4cd89511236 0x355a657c5d30c22 0x32243e14d5787fe 0x1e9449189a30b4e)))) (q (q (q (w 0x1e9431b87c29913 0x280c4ce87b49b07 0x361e6bd87211b0b 0x25126c4c3ab0969) (w 0x297c3b64d8b90ae 0x299c3dd4d8d8f6a 0x175440c88da9b1f 0xeb42b68bf29033)) (q (w 0xf041e188068adb 0xe0438c8b2897e7 0x4045034d9184b6 0xc341274d93820a) (w 0x15fc2c089fc9b2b 0x350e3888d428aff 0xfc41f9829d162d 0x22f26cccbcf1b2f))) (q (q (w 0x15bc28c4d9b920e 0x367e0ed81249b3b 0x1adc13d8a2f09ad 0x9cc5a64a2f8d72) (w 0x1d44178836969b 0x36860d081a5039a 0x33626d1c4bb0a21 0xecc5884cd98fd6)) (q (w 0x3696126830e9623 0x35965be8d6511b5 0x36926d3c183082d 0x2a5c3574da586c6) (w 0x36a626086df16a2 0x135a6d5c5670a9d 0x15f435d880711da 0x1f5a6d6c7970af2))))) (q (q (q (q (w 0x1ed26d7c36906d6 0x1c742528db19432 0x2e1c6974db3870a 0x2dc25c3c0e30c3e) (w 0x128a5b8c9a103da 0x266a6dac44103ee 0xe2c62a4db79102 0x24a44b04c558802)) (q (w 0x36ee0fe814a9b73 0x36f62d58c730295 0x7ec2cb89190295 0x1a9c54b85949b7f) (w 0x370e4ff89249b83 0x8946e2c3af0971 0x25744d48d829b8f 0x295a6e5c6b71b93))) (q (q (w 0x27fc2cb4a578412 0x373e38c876c9b9b 0x37463cf879719f5 0x16ba6d7cdaf08f9) (w 0x1e6c3564dd389a6 0x2df43cf85aa9bab 0x30fa6ebc1070b9e 0x332417c4c3f8abe)) (q (w 0x37662bc85a685f3 0x376e0b480d10255 0x3776410882d00e5 0x10d407d8a470f91) (w 0x2b3a3e4c3f107ea 0x1f12523c8bb1352 0x150c2684ddf8ece 0x378e460894a9bc3)))) (q (q (q (w 0x16e40f480d10249 0x36e42d74de58b7e 0x379e21684a08b5f 0x14446f4c4bb0d4d) (w 0x1ed42218a1e9bd7 0x37b630187b6943f 0x1af2613c6cf184d 0x37c66328def94aa)) (q (w 0x250a6f9ca170f69 0x23e427f4dcd9b9a 0x1f3c1b6847e91f3 0x37de0fe8a2c9beb) (w 0x37e6014803505c5 0x37ee2518b35029d 0x1eda6fec70f14d9 0x18445cb4a6194c2))) (q (q (w 0x1cdc5364b978af2 0x261c3da4dff8e7e 0x1c3638687b4930f 0x3806222844714d9) (w 0x1eea701c7e10f69 0x381630c8b819702 0x29b2703c9071239 0x4aa704c6390c62)) (q (w 0x1cec6f84e0b83d2 0xe2410584a89be3 0x383e0f684ae9c1b 0x181c4814e11886a) (w 0x14de3db87b50a6e 0x13e63538c8309f1 0x320e632873b14b9 0x13fa709cbf307cd))))))) (q (q (q (q (q (q (w 0x29b262fc77118be 0x3944034e158c16 0x38660a68e1781ba 0x18b252eca5d0f89) (w 0x386e3d5810709aa 0x38763e28a4b07d1 0x387e387825513f9 0x29d63e38a750ccd)) (q (w 0x199a710c79f0b59 0x824711c5d50c22 0x37461ff8dd09c4b 0x389e07d84d30b7d) (w 0x4926aac7ed1aa9 0x9d45034e2983d2 0x24c0304a0784f2 0x18443f887b69c57))) (q (q (w 0x320a717ca171c5b 0x24ec3244e318d9e 0x1f9458a4e33901e 0x13a62748a34962b) (w 0x38d610487f10951 0xce271bc7130f69 0x9cc1714e399452 0x38f61b882e49c77)) (q (w 0x54271fcac50f89 0x285c3dc4e4183da 0x39162a887909c87 0x2cc413e879d0d71) (w 0x1f540f587d69c8f 0x1fd43ea4e498ea2 0x39245864e4b8c9e 0x152c0434b0d97de)))) (q (q (q (w 0x25a2a5c1b9036a 0x23a44864e4d842a 0x393e1d38b3c91d3 0xb82728c74d0d85) (w 0x1d346114e538762 0x39361128e4c9cab 0x395e1a683490d71 0x39660b481db02c9)) (q (w 0x1eda72dc11702cd 0x45c1fb4e5d8c1a 0xe745e7809707ef 0x1a3c6914e5f875e) (w 0x398613982de9a47 0x182630486330ccd 0x1664731c79b0d4d 0x399e38787b49ccb))) (q (q (w 0x102a734c0d30c01 0xda41274e6b884a 0x336c3004e6d86ca 0x11c2ec81508c03) (w 0x1b9c26e86c89cdf 0x39c60ec8b1e8d93 0x18dc6e5879b18d1 0x31a626a87a50b9a)) (q (w 0xb8a6e5c61914c1 0x2f7a739c2e1016e 0xa42684e758c3e 0x39de30887b68053) (w 0x36344ca848f1869 0x39e63d1873b0f6a 0x39ee0b1802502cd 0x1f6273ec29b07e9))))) (q (q (q (q (w 0xbdc40e4e7f8c9a 0x7840934e819206 0x8242008e6e9d07 0x218c0bd840a9cdf) (w 0x1fac5674e859076 0x30fc3b386fe9d0f 0x3a2e02d82e69d13 0x1ed2746c05d05cd)) (q (w 0x4741f946f78dee 0x1a3436786b89d1f 0xefc22683ea9d23 0x1cec6e48e909d27) (w 0x26544ac8e909b93 0x285c5544e958e76 0x3a6642d81489d2f 0x3a3e5e78e8f012d))) (q (q (w 0x1ecc74ac7a31d29 0x3a763d18c269d37 0x2b3a74dc7151d35 0x248c4d18afb07aa) (w 0x199a74fc7a50c6e 0x1b3c3544dcd9b9a 0x162c51f4ea18d1a 0x1ecc4cd89510d5a)) (q (w 0x3a9638a8ea09d47 0x11ac753c7550fad 0x3aae22e84b09d53 0x2422756c365061d) (w 0x370c57d4eaf8e3e 0x37263d28dc89d63 0x3a92759ce4d095d 0x1f2275ac7151b0a)))) (q (q (q (w 0x18dc6e4873b04e6 0x1b123e4c5790f52 0x15142684dc98e66 0x2f7a75cc5131d6f) (w 0x248c4ff8afb0266 0x184433389411286 0x10b45544ebb8b9e 0x3afe1048eba9d7b)) (q (w 0x2e3a760c49114c1 0x3aec09e81371d62 0x187c60341378af2 0x247c2cb4eb181c6) (w 0x363248fc0e30c3e 0x11345674ebb8e2a 0x1e9431b81369d87 0x38c638a8e309d8b))) (q (q (w 0x373610186131b99 0x1e8c22287450f89 0x1afc11f82849d8f 0x1c3c3a086ff1112) (w 0x1e8c4ac8a6d103a 0x29342dc4ec98d1a 0x1eca526c4dd1846 0x1c54308876d14be)) (q (w 0x25641398e909d97 0x1db421a897707e2 0x1cec38a86cf1c62 0x79c6fa4ecd8f46) (w 0xa5436183f107ea 0x3a0e06a8e829beb 0x3b3e2a880390a25 0x3b12768c29507e9)))))) (q (q (q (q (q (w 0xb92762c5cf0fc6 0xfc2769c2e1004e 0x25aa76ac29108f2 0x265c3dd4ed79d06) (w 0x7f430c89978cd2 0x3b6e4a987ba9db3 0x265e30c8203132d 0x3b6e3088edb1501)) (q (w 0x266c48d89511ae1 0x95c4fe4d718f72 0x15643f68ed89dbb 0x24a44aa4edf8bb2) (w 0x187c0718b889dc3 0x24a43d04ee38af2 0x2a1c099862c9dcb 0x256c4b089ff1252))) (q (q (w 0xfd40f383f08267 0x1a3409986ba9dcf 0x4ce26a84c10da2 0x27f2774c4c10d55) (w 0x14da775c4bf098a 0x1a345bd45379cce 0x60c0de4b7b8da2 0x156c10586689ddb)) (q (w 0x3bc609085c29ddf 0x2dfa779c62f14e9 0x1b4462e4b7f801a 0x3bd674b89a698bb) (w 0x319277bc28f0d85 0x25445ae4ef9958a 0x1f9c6344efb9336 0xb9a634c6d50e76)))) (q (q (q (w 0x3bfe1d78efd809a 0x2c8c780ce8307e5 0x23e647c85949e07 0x3c16148846f07e1) (w 0x3c1e5e78c0d012d 0x3c264ae89a918c9 0x141e2e185070b79 0xfc260dc26b1835)) (q (w 0x3bc40074f0b88ba 0x13602d804d09c2 0x106a786c3af1d15 0x2429289351d5a) (w 0x14420c6c18d001a 0x63a49ac5b70b66 0x105c060854f0356 0xd40138331066a))) (q (q (w 0x1aa2198c0790012 0x293a19ac68d0da2 0x1da4744454f8802 0x15c09581668ed3) (w 0x2cd40a54a4f8122 0x3ab64a987b89d13 0x36ee08385cf1b75 0x4a2787c7ed0f75)) (q (w 0xc2420d4f1183ce 0x3c5605a80629e27 0x59278bc89b0595 0x166407d803901b2) (w 0x23ec51285ad09f6 0x1aac4a689551246 0x15e434686d10982 0x30da78cc5c909aa))))) (q (q (q (q (w 0x166261bc3bf086e 0x172426086bb1c0e 0x381e346857909aa 0x105278dc5fb0cb9) (w 0xd942404f1d8606 0x36fe30f8dbe9e3f 0x2df4790c8c11169 0x1b5c1c582ca9e47)) (q (w 0x242426b8d009e4b 0x9341504d0191e2 0x15f44098d009e4f 0x178c6ce4d018af6) (w 0x3cae17684109e53 0x2b3272ac6e31ca9 0x1fac63e4acd8122 0x3aa63fb8ea898fb))) (q (q (w 0x2a02749c7a71d25 0xe9460d4a818da2 0x263e217898e9837 0x3142067c3c3019d) (w 0x10046634c51878a 0x34462008d10998f 0x3892727c7291c9d 0x172470d4e258fe2)) (q (w 0x3cb62148b9e9c37 0x3ad2718c7e11c61 0x17845854f2f8fc2 0x3cae1e28f2a9617) (w 0x30e2499c7291265 0x171c5cb4c398fe6 0x265e2178996972f 0x363275dc7e11d75)))) (q (q (q (w 0x1fbc6d94f318fc2 0x28863f88a209b67 0x375a723c7ab1c8d 0x1f9450f4dd78f5a) (w 0x27b63d689ec943f 0x4da76dc6d11db5 0x171c74f41378baa 0x3afe3f88ebe9d3f)) (q (w 0x4ca300c7970c01 0x1ea478c41338ba2 0x35662e38d589e33 0x3b2a73cc7e11cf1) (w 0xffc67d4ecb8fda 0x2d061ff8b4099f7 0x36b2445c7e91115 0x1f9c3e44dad8f36))) (q (q (w 0x261e1c789868f93 0x1cc23f3c7e71bbd 0x158a396c72d0a46 0x14ac410890d0e76) (w 0x2a440e88ef09b2 0x2bec0e886670cc6 0x251c2738acf06b2 0x266c48d8595133e)) (q (w 0x15e43d286370b4e 0x268c6c185c71246 0x18443f187b7132a 0x33e06e80ce89cf) (w 0x3a6a398c7f1132d 0x10b46d949978fc2 0x4ce3d481329b67 0x36fa6acc7e31ab1))))))))) (q (q (q (q (q (q (q (q (w 0xff44454dbf81c6 0x1f262e387c89117 0x5824c3c7ef130d 0x1d343834ddf80ae) (w 0x329274dc3090e4e 0x3c7c20d4ca584e6 0x282e50582d09e3f 0x2ef24ccc6df1331)) (q (w 0x2bdc5984f3384c6 0x2d765af8b5c9e6b 0x2e34476855d09f9 0x53c0728e17020e) (w 0x9d442b88f702a2 0x282c470827d04f2 0x11c20085d7094e 0xf9227ec6e10716))) (q (q (w 0x235c10646e1916e 0x93c1b2847e916f 0x301a46bcee707e2 0x3cde30f85790b92) (w 0x1edc38f860714d9 0x43a79cce670f6a 0x43a79dc83b10a2 0x88c5dd4f3d818a)) (q (w 0x2dc5ea4f3f81da 0x2f5625c84b306be 0x3a7a0c187082d 0x1ba42bb4f4384ce) (w 0x3d1650b87b28aef 0x1c847a3c4c11ae1 0x20960b588249e93 0x12e425983b51585)))) (q (q (q (w 0x81c020814e9e97 0x1f1c1ac87c29e9b 0x1c8412d8aa29e9f 0x3d4e308859c9ea3) (w 0x1e2a7aac2eb0819 0x2a2a2a0c7910a82 0x117c20c4a8b8e76 0x3d6623184149eaf)) (q (w 0x2d52624c0dd1891 0x61c5684b5581ca 0x264e226899295a3 0x279a022c0451731) (w 0x2e664f489e10fea 0x12027adc7150d5d 0x39b419c8f5d927a 0x1b3c4dd4f5f860a))) (q (q (w 0x1b744f14f61937a 0x3d724f1cf610da6 0xcdc3834f5d86be 0x2ba42408e6d06da) (w 0x2a6456c841b03c6 0x2b44041807b0a4e 0x137c3654f61860a 0x270471889ba9ec7)) (q (w 0x1c544f349bb937a 0x1c2412886a8937b 0xe5a4e0c33f0672 0x3d965df8397874a) (w 0x3042799c28f1e65 0x41c3214f619ec2 0x327664e8c869ecf 0xf8a7b4c2670681))))) (q (q (q (q (w 0x6ea7b5c79d0f2a 0x1f844eb4f6d8a92 0x99c19c49d78fde 0x3dbe7b08305127a) (w 0x93a7b8c29b07e1 0x3dce182829b04ce 0xb427afcf5f1821 0x29040a64f759136)) (q (w 0x290602385d705a2 0x24c04884811821 0xef27bbcf731ede 0xef619c824f06ba) (w 0x3d841828f7704ce 0x27327bbcf6f1e66 0x3fc1f04f799ee6 0x20ac4058bf30092))) (q (q (w 0x8327bdc911121e 0x1240e2882b10ea 0x20f61e180cf107a 0xf861f4879907c1) (w 0x200c4138049026a 0x1dc44bb897b107a 0x1a9c2c38f7b0ac2 0x239c46084a71ed6)) (q (w 0x15f407f883887d3 0x202c5f988bf0092 0x24444878f7b1056 0xfa44c087710ac2) (w 0x9742668f5a87d3 0x21e410645878dba 0x158439c8915019e 0xf843b8876d038a)))) (q (q (q (w 0x224444a8a0f12f6 0x161c1f48a0b05a2 0x1c541c587ef0dba 0x1844305861b07f6) (w 0x1dc47bd8560841b 0x226c4bd82d1198a 0x25344ab8951141e 0xe2c3f786dd041a)) (q (w 0x184430d83fb0e2a 0xce405d81bf01b2 0x8e40ca82730492 0x1ce2106c6030132) (w 0x25ec449876d16aa 0x354416881c501fe 0x17140238a4109fa 0x2784079897d1366))) (q (q (w 0x13041fd838b0dba 0x289444c43e981b2 0x8341f481be89fb 0x180c30d860b0c22) (w 0x26438a87ef0472 0x3d1446f420d84e6 0xf8409a82d087d3 0x237c45c8893094e)) (q (w 0xfec07989b31e8a 0x106c0b5820d079a 0x3ddc1398f79082a 0x93c1de80bb017e) (w 0xc147b082670672 0x1b743b08f6f1e66 0x83638a838b0fde 0x27921decc11086a)))))) (q (q (q (q (q (w 0xa8c4b289e91d9a 0xc14133824f1cda 0x3d94608838b0fde 0x3d84182841b0302) (w 0x25944dd43bd877a 0x93c73683710546 0x99c21a83050672 0x20f607983cc9073)) (q (w 0x6047b283bd137d 0x279c7b083050836 0x275456885270e4e 0xc141338339127a) (w 0xc147b08f691ec2 0x93c1ae82a2877b 0xc147b082670672 0x279a43cc2a710eb))) (q (q (w 0xc147b08f690e52 0x1ca441c497d877a 0x20e61828bbf067e 0x3d941a081811ed9) (w 0x20e4549887504c6 0xc147b088791822 0x320c4f24839877a 0x279a43ac9e713d2)) (q (w 0xdc4384887513ae 0x3dbc13383390682 0x259c7b2896513c6 0x21d67b083051072) (w 0x21e61cd8729067d 0x30424b2ca8b1d41 0x259c43c8875086a 0xc147b083bd1072)))) (q (q (q (w 0xce46488f5e9073 0xc144be876104ce 0x3dcc7b78f331ec2 0x8344ea48759072) (w 0x3dbc20a89bf086a 0x279c18288391e66 0x21d420a847710f2 0x8361828f61077a)) (q (w 0x10b46f38a191551 0x10b43088d8e877b 0x3b9c78280969073 0x21e646388b890eb) (w 0x259e1e180ff07cd 0x29b24becdb11629 0x3141f349bb8706 0x278e1c484a493af))) (q (q (w 0x1a3426a8aa71501 0x2b3c70886669417 0xefc4c94a418c6e 0x2a2e13483cc9327) (w 0x9ae135802b0685 0x38d2553c27d07c1 0x44c1fa4ad186fa 0x36c670b88369923)) (q (w 0xa7a708c42d1b0d 0x1a444224f5f849a 0x3d9657687b29ec3 0x3da626087150b2a) (w 0x6727b6c0f50799 0x884257419b8336 0x3dbe13e8c26833b 0x29b27b9c71d0f69))))) (q (q (q (q (w 0x178c031452d8a5a 0x1c6c31087ba9eef 0x3dee1c584a09ef3 0x3df607b80810379) (w 0x1eea7bfc23b07cd 0x13542d3471b8e36 0x2bbe57787ba9f03 0x1e003888504c1)) (q (w 0x802442c81311e1 0x222464342018abe 0x12f625e85949f07 0x146c40382fd048d) (w 0x243228dc7950f32 0x175c4ee492f925e 0x5ec542810e9f0b 0x1b7463d4a858192))) (q (q (w 0x1b743544f878e32 0x3e1e3ca8f869f13 0x3e2e05c80bf05c9 0x1b1a7c6cf651a9d) (w 0x3e3e14a86e709ba 0x2b5660d8ad5001d 0xce46058031037d 0x18447b44f918106)) (q (w 0x16e27cac7971f27 0x1d443614e299c52 0x8243f984a89f2f 0x92414f4f99870a) (w 0x3e760e8814e9f37 0x21725b3c7f316cd 0x13842dc4f9f8fde 0x3e8e3aa80969f43)))) (q (q (q (w 0x11ec3ec87d70cae 0x18443f68f8c9f4b 0x3e9e37189269f1b 0x3ea63a886e30f11) (w 0x149a534c29b14d1 0x17745f44beb97d6 0x3eae3a88e4a97d3 0x198a7d6c0d90299)) (q (w 0x17743444faf8ac6 0x76c05782369f63 0x1a9a0dec1b9037a 0x11cc1fc42378e12) (w 0x277c3d489e49f67 0x2a160e58a849f6b 0x1b2a7dbc1d51641 0x1fbc4f34fb98eae))) (q (q (w 0x1b943a886c49f77 0x1b2c58186c29f7b 0x3f0660a800e9f7f 0xb226e4c4d31b91) (w 0x2dda5cec4a1173a 0x174c2ca4fc38982 0x25a7e2c7970982 0x11ec6cb4fc780b2)) (q (w 0x171c2e989d89b2f 0x3e562e98f9493b3 0x20b27e1cfc31f3d 0x11ec55d4fc991d6) (w 0x25c23d8c0c9577 0x3f3614d86c69f97 0x3f3e3c480bf0f15 0x28ae1d6821f1455))))))) (q (q (q (q (q (q (w 0x306c1d28ad3001d 0x1a9c54b859a95a7 0x3a54bc7970f2a 0x5847e8c0f101d6) (w 0x87c04b4fd3843e 0x10fc1bd84a09fab 0x46402b80969faf 0x5927ecc16302d2)) (q (w 0x19543ea4fdb822a 0x24ce49989c89fbb 0x25a7cac7ed1f29 0x5827efc22b0432) (w 0x3dc400740238046 0x15062a085269fc3 0x397a7f1c60b1009 0x45c5574e5f852a))) (q (q (w 0xc0c0c080969fcb 0x6fa7f3c415082e 0x60c06b4fe980fa 0x324e64989e89fd7) (w 0x144a534c00d14d1 0x235a7f6c027006a 0x29827f7c29504ca 0x17543088a210f7e)) (q (w 0x35ba7f8c2090fe2 0x2bf47784d079a0e 0x2a4257ec12101ae 0x60c0da4d6f843e) (w 0x3c10f807b1fe7 0x35ba7fac20d15d2 0x24043e14d6f82b6 0x254c3574ff79e9e)))) (q (q (q (w 0x3fee30f8f689ff3 0x27244e9826f1fe9 0x3fd62168423079a 0x1fac4df89dd195e) (w 0x27a407989d513c2 0x3fd60798ff49ffb 0x3fd47fe84e714f1 0x3ff64f489d513c2)) (q (w 0x3b47ffc0f5001d 0x1fac2178caea003 0x40160138062a007 0x401e04881dd02c2) (w 0x27544f49003137d 0x3ff44db89dd13c2 0xfcc21a8acea007 0x248c4d18afb01f6))) (q (q (w 0x184c804c6671282 0x80c8018a790c6e 0x27a43f58ffd136e 0x3ff62e289e113aa) (w 0x27dc55686e70bc9 0xfd408d811302ba 0x199a556cffd052a 0x2fec5a8500383ee)) (q (w 0x402e260894f13fe 0x129a806c081001d 0x403e40e8c8706ee 0x3762808c2551015) (w 0x7fc40e4dd98c6e 0xe24643501383e2 0x347e68f82faa02b 0x391639983711c89))))) (q (q (q (q (w 0x405e101842f1b95 0x2fd60c18bf5012d 0x6d280cc0a3116d 0xe2445b501b8426) (w 0x3c9a80ec4a10946 0x10541f88f2786c6 0xfd463683f2a03f 0x40861cd834298db)) (q (w 0x408e2178ff5136d 0x1d0462c502589ce 0x1fac3e28ec7204f 0x336e66d85c2a053) (w 0x139a109c2131fa9 0x87c0b04fd5885e 0x27dc1e6502b80ae 0x2a748008afd205b))) (q (q (w 0x139a57ec4e10bca 0x409453c502f9fea 0x2ab67fe8aad15fa 0x2ab408981572059) (w 0xb9a556c9d51ffa 0x2ab44f04afd9622 0x26b44948dd8955b 0xb7a63ecc7d09aa)) (q (w 0x16b27fec263072e 0x27a22c0c581018a 0x22044644aad955a 0x33063198cc0a05b) (w 0x5940b180b51521 0x26da819c11b2063 0x40944ef5035885e 0x139c4ef5025a066)))) (q (q (q (w 0x40965569024a06f 0x1b429a8dad0b35 0x12940d290290586 0x21bc48d8bad0946) (w 0x266c4ac89a311ce 0x10bc5cf89951342 0x59c0f6821f136e 0x139404b8fc70132)) (q (w 0xa5c21a84710472 0xfcc63684e104e6 0x1ac408d85bf07ea 0x1b630889bf0fd6) (w 0x15e40798dcd136d 0x1b44ef86370b8e 0x409406c87eb155a 0x373607989b680db))) (q (q (w 0x46c4d18bc31759 0x139c3db89df132a 0x274c21e84230c22 0x1b63f58aad00da) (w 0x2f0e34686d31af5 0x2752812c113001d 0x4054254406d80da 0x405669090130946)) (q (w 0x406a036c06d13c1 0x40cc4ef501b8302 0x4002814c0f3205e 0x40be08d90331cfa) (w 0x80c30985c72011 0x18dc3f59029136e 0x2794804d02f13be 0x27844ea806d155a)))))) (q (q (q (q (q (w 0x40a608d85be80db 0x2dec2e684d50b5d 0x17362e38a5a8b5f 0x22da81cc2730b5d) (w 0x111447384a9013a 0x2a8c1de89a1088e 0x1f941be8ebd0e42 0x277463e89d2813b)) (q (w 0x3ec81c82de98fb 0x9b472c81651622 0x27dc16f503981ea 0x44c2d7903b84e6) (w 0x39640b28b1101f6 0x40fe54e800ea07b 0x45c2d78b112075 0x40f4076903f01f6))) (q (q (w 0x277c31b89dd2072 0x2a4472d503993ca 0x396e58883b3022e 0x40ee076811302c9) (w 0x40f672d89f705cd 0x276a634cc6913cd 0x277c4f28c690f92 0x1b427090292072)) (q (w 0x27724edc9e1155a 0x2a747ff4c698da2 0xb9a7ffc11b2066 0x1ba472d853d04da) (w 0x27943e489e69cb7 0x138c72d89e113be 0x2ab4036903b1ffe 0x40244f047c993b6)))) (q (q (q (w 0x21d23e4caad0f92 0x279463e800f051a 0x15c02889d913be 0x138481489e100ba) (w 0x2ab403687c900ba 0x44c548816293b3 0x15c55689d901da 0x3a4ecc06d0f92)) (q (w 0xfd443a81131fde 0x14402b89d9052a 0x27a44ea806d0f92 0x1f2647a84fa80db) (w 0x27324ecc0811391 0x10f44e549db8886 0x268c79a49cb8886 0x13343554aad941e))) (q (q (w 0xf940848a0698fb 0x3fac0074e5b87c6 0x212c0744f35841a 0x3ffe05488b69097) (w 0x1b1c36082491af1 0x40261be8de69af3 0x1362814cd051bfd 0x1fac4ea4885910a)) (q (w 0x40fe08a8feaa073 0x2724137820d001e 0x32bc211842d13a6 0x3cc1e685e513ba) (w 0x3cd407d89eca083 0x2724460892904de 0x10b44d789ad13a6 0x18dc2738acf0846))))) (q (q (q (q (w 0x27341e6904114f2 0x40e42e2806d01e6 0x26fc4ea806d13b6 0x41061fd89cc9e6b) (w 0x41164df904393aa 0x165279ac06d1e6a 0x3cd44f047b18f62 0x411e03689cc9e6b)) (q (w 0x110c21782031435 0x27344db90498c26 0x1fac79a806d2086 0x286e2178a1a9e6b) (w 0x27844ea8f35137d 0x412e13e8b7a9e6b 0x1b2a81fc0eb207d 0xf8413987c50e66))) (q (q (w 0x283c26e845701f6 0x97463e504d9346 0x14f401a851498fb 0x1aec5088c7ca09f) (w 0x16ec42684d317e6 0x2a9c1e180fb021a 0x1b4c13e859f1662 0x406c1cd484d8d1a)) (q (w 0x3c13780810686 0x26f44e9903f041a 0x1ecc4e484230e12 0x239c50b90090f6e) (w 0x406e07989af134e 0x16e448384d30d75 0x1b4c346884d117a 0x18bc22189e504fa)))) (q (q (q (w 0x41344ee484d8c76 0x18443db8caf132a 0x834651800ea09b 0x108c21689d31392) (w 0x18bc4268be1209a 0x410c308901b0f8e 0x40e479a806d025a 0x26fc07990470886)) (q (w 0x3cd650382ca909b 0x31400e86a50d42 0x2e3c2ca87b313da 0x226c4ff8a171252) (w 0x7dc105849d1182 0x29d44d789a7135a 0x15e430884e7159e 0x110c4ef86370b8e))) (q (q (w 0x411c81c806d2086 0x12764db89bf109a 0x2ae2426d0392091 0x21348234ab984ce) (w 0x127624e806d2086 0x23c3f388b30725 0xd343e247e78156 0x127624e89be909b)) (q (w 0x3092459c27d1325 0x12744ea4c2584fa 0x269c24d8d48893b 0x126e3f587c714ea) (w 0x1fac24d84871d81 0x60c78985268937 0x264c52587c69d83 0x16ee08c85baa037)))))))) (q (q (q (q (q (q (q (w 0x328a823c3c30219 0x78c0c74ca381ea 0x15e42be810ca093 0x41366ff87c4821b) (w 0x286a4e2c4231389 0x80c3f590518c32 0x25d42ab883ea0a7 0x30fe61f87471202)) (q (w 0x4156101842f0945 0x283c5568bc5154d 0x1054824841a978b 0x127624e89e0a093) (w 0xfec1c5871512f9 0x1f9c33450578fca 0x2d9c53184a4a0b3 0x2ac3344a63870a))) (q (q (w 0x1f9a105c20b094e 0x129c82dc669069a 0x400e31d9002a0bb 0x27943748c6513cd) (w 0x279a82fc6c905c6 0xdc41c282e70dd2 0x26541df8824a0c3 0x45475e89d301ae)) (q (w 0x27244fb842d207e 0x26dc22180f3079a 0x418e6e683cc904b 0x2096412906584d2) (w 0x27244ef842d09cd 0x40e4412906520cf 0x41a64ea8825939a 0x3912835c0d90799)))) (q (q (q (w 0x1cc43e284a50d9a 0x1c844d188e71aa2 0x26544d0899b0982 0x10bc5318b9f13ce) (w 0x80c30989dd1392 0x246c5ac4a638886 0x2e7c1e6899b01b2 0x298c4ee842f04d2)) (q (w 0x17847ea89de94c7 0x27344ea85c514c6 0x27da722d03920d2 0x12948308fd597c2) (w 0x239c3e3862f0cc2 0x1edc4ca89a11346 0x198602e8443085a 0x277a834d0651391))) (q (q (w 0x1f9c56790611faa 0x1f142528669069a 0x267c4d188e7128e 0x18bc31d89951342) (w 0x1742179017173e 0x80c30982a714c6 0x1b9c71c4a638886 0x694560905f00ca)) (q (w 0x364800873306e2 0x21bc1e687c5094a 0x268413489a311ce 0x19845cf89c9132a) (w 0x277c4ee842f00ba 0x80c53185c70ba6 0x40e422188250c26 0x1202330ce45139a))))) (q (q (q (q (w 0x304420d8e6d03c6 0x19844ea4825860a 0x1b624e806d0ffe 0x254448d8dd50b29) (w 0x198612b8806893b 0x2782531c49d1335 0x1a3451b406d80da 0x2c265f98b089bab)) (q (w 0x132471cc0e70b35 0x3f563908a1e9c8b 0xda81cc8ed09b1 0x40e43165061899e) (w 0x3c9613e8f24a073 0x27a2836cf6d001d 0x3964588406d80da 0x41c631987c6a0df))) (q (q (w 0x1f12839c63b15ed 0x18042cb505da0ba 0x41d631d8dfe8c03 0x41de30785550cd1) (w 0xe4a83cc4c70b39 0x15f451b48af915e 0x41f601e8150a0f7 0x41fe57483ad1461)) (q (w 0x26ea840c61f1435 0x41d43e349bb9c6e 0x24547d750758f8a 0x26ca7d7c83f18b2) (w 0xdf46d0508380da 0x348468880190a6a 0x6942ce84a90946 0x215c43489ff11c2)))) (q (q (q (w 0x3686071840110aa 0x2082842c6e31845 0x243c48689311a26 0x14bc24e4d138ac6) (w 0x2b844f250878a56 0x421684289e495c3 0x2422844c6df2015 0x4c6ee508b91aa)) (q (w 0x423e5f98cfaa11b 0x8243f5863b14e9 0x157c5b484a6a123 0x8346224b69871e) (w 0x3b9c58882dea127 0x425e03481a4a12b 0x532744ce89094d 0xb22639c62d18e6))) (q (q (w 0xd9c5115099826a 0x42761748326a137 0x41763f5900320b9 0x285c3198d0520e9) (w 0x237c53a8b691346 0xe2c52b861111ba 0x26fc3f582090baa 0x53c1628cc8a13f)) (q (w 0x26844cd882312a2 0x1c7c62c50a18f66 0x43c85090a38de6 0x17543f580dd1c2e) (w 0x18ec1bb83890412 0x344c33450a18c22 0x3d146d484c71286 0x18ec31985d51ac2)))))) (q (q (q (q (q (w 0x428485186110f8e 0x214441b87c51d0e 0xe243e3863b1076 0x1fac1048a5706ee) (w 0x19a42978dfc90a3 0x18443d990031a27 0x26b450b89471982 0x8242ea8851134e)) (q (w 0x1fac52b83770712 0x36a621189d290a3 0x3fac6d3811f1e3d 0xf34137800f0306) (w 0x27244ef820d188a 0x3a1e6d487eb159e 0x18448488d130f65 0x26b450b89471982))) (q (q (w 0x21441e78e87134e 0xe241bb82090baa 0x427c66c87eb14ae 0x9dc4094851936e) (w 0x33cc69882cb0e8e 0x24241b886cd12e6 0x14bc3c787890a3e 0x1ccc37987090aa2)) (q (w 0x1f143d98c490cd2 0x251c66089e70c22 0x268c4ff8a17112a 0x237446f88e111ca) (w 0x1fac10485d510a2 0x8244df9051213e 0x10b4510452f8fd6 0x1ffc4d9852f10a3)))) (q (q (q (w 0x251c712452f80da 0x1ecc765899f0f82 0x18443f587150dba 0x1c7c8438bae94af) (w 0x298e53187b2975f 0x158c3878d138982 0x33043348baf14da 0x3a1e41f89150c22)) (q (w 0x1c7c3878cb514d9 0x285c62487b302f2 0x3a1c4a0894313fe 0x18442ea883710be) (w 0x3c7e04c8ae89d97 0x1fac2448a571d96 0x26dc1048445088e 0x110c4e6843d13a6))) (q (q (w 0x38341c58e869d97 0x267c47389471c6a 0x272476587b71342 0x175422284470c22) (w 0x3a1a765c7eb0412 0x237c4a18e0d0a9e 0x111c765842f1c5e 0x1fac10485d5088a)) (q (w 0x299c3db4ecb937e 0xdf4308842d14cf 0x3b2c4df82090fd6 0x14be036852f1366) (w 0x1c5483a8ac50f65 0x1fac53a863316d2 0x268c50b8bfc958b 0x1d7a5b4c8dd11be))))) (q (q (q (q (w 0x1e4c18483030dca 0x1ecc384878f0676 0x2da482e89a7142e 0x2ebc56289e7074e) (w 0x184415386690aa2 0x15da562c9c90fd6 0x2cf43c7878b1462 0x1ccc1b88709137a)) (q (w 0x285c3e284a70f66 0x252c4a189a311ce 0x26dc1348ac51282 0x286c21189c913a6) (w 0x175410486111442 0x26ca2bbc7eb1366 0x21522bbc57710a2 0x2d6c4db898f10d2))) (q (q (w 0x105c07d8c4502d6 0xf3406c83f31686 0x27244e989cd04d2 0x10f422184351366) (w 0x3e6404c8e869463 0x239c4a38f05012e 0x274c4d0899f181a 0x10b43db89cd20ce)) (q (w 0x26cc2ea82090c22 0x111c2228a31062a 0x15dc21a8443087a 0x1b43ff87eb0a5e) (w 0x1f1482d84a48a5f 0x267c4d188e7128e 0x108c3db89951342 0x1ffe14688d68aef)))) (q (q (q (w 0x1c244de907f136d 0x18447178f45085e 0xd344a190589463 0x424c4db842f094a) (w 0x28c446f89a70f8a 0x27244df8269079a 0x18441048a750c76 0x274a518c5d50fd6)) (q (w 0x29d431d8a310aee 0xff420089cd0c22 0x1fac84185d50412 0xdd41c18e868aef) (w 0x267c4738947094a 0x36cc3db863b1342 0x824308842d14ea 0x1fac2bb90830baa))) (q (q (w 0x1ae427584d68aef 0x202c47786950d7e 0x2644f28011190e 0xa547e08c490cd2) (w 0x246c4a3809704e6 0xfc45a18f0512b2 0x26544cd899f181a 0x29843db89df0f82)) (q (w 0x274c4df86111d8a 0x26cc2ea8401139a 0x110c21e8491090e 0x1b42978577086a) (w 0x1ccc559452f8fd6 0x268c50b87c50f66 0x16f22bbc8dd11be 0x39483e46958242))))))) (q (q (q (q (q (q (w 0x2b165228af69567 0x2da61a4834d1c39 0x14be3de84850a5d 0x2ebe24287bd2105) (w 0x279a5fec6e513c9 0x265c02686cd15fa 0x25c4ac868d0d72 0xa54148899513ca)) (q (w 0x2d0c60687b704e6 0x10d424387c107e2 0x97c330404d8c5e 0xd3405587e7106e) (w 0x1f142528c490cd2 0x268c473891b128e 0x26544d0899b133e 0x82430887eb0f6e))) (q (q (w 0x28c44e946618baa 0x134330842d0846 0x27344df89df0c76 0xff42008ec50936) (w 0x9443f58baf0baa 0x2be2026c6110a5e 0xaec4df8a3509ee 0x19a40a780ab002a)) (q (w 0x208c4a380fb1c6a 0xfc41f9895911ce 0x26544d0899f0f82 0x1fac3db8a61139a) (w 0x111422184350412 0x20944e1449b888e 0x10f44e944f7936a 0x3d14352859c8cc3)))) (q (q (q (w 0x3ec5ad885513fe 0x105c06984f707e6 0x10bc1e680d90cc2 0x10d4221849b085a) (w 0x175430887bd090a 0x26da24dc2510fd6 0x274c27bc9c92126 0x214421183cd0cc3)) (q (w 0x2ebc24d90531442 0x1362978251009a 0x26ca24dcc45136d 0x31c442a452f8802) (w 0x21461df89d28fcf 0x3f606e80fd1d11 0x27824dac70f0d51 0x6f406b4a31809a))) (q (q (w 0x17d462d41bd8306 0x34440648af98df6 0x102420587c70f8a 0x239c5758b3b19ce) (w 0x268450788c51346 0x108c3f28401132a 0x341c5754afd877e 0x2d6e46e8a0f118a)) (q (w 0x2bf450782751325 0x1f1257ec401132a 0x283c4d18993194a 0x316e1028836975f) (w 0x285c204831b0f69 0x44c1f94c71918e 0x9bc133800f194b 0x9340074e1d9392))))) (q (q (q (q (w 0xf3407a83f1082a 0x9bc7a14e35994a 0x387471a89d29d0f 0x3b2e80083cc9d13) (w 0x270c4dc8269104a 0x26cc74490431396 0x10f421a87bd090a 0x15f40be48258886)) (q (w 0xcc6ce49b98bee 0x1b4c63d49c3804a 0xba420a49cb8d1a 0x1c844d088ad064e) (w 0x274c71a82511552 0x10d4243848f087a 0x26fa247c9b3104a 0x123c4ed482593ee))) (q (q (w 0x96c38c8964891f 0x18b46dc86bc92cb 0x300235ec5c909aa 0x1b3c75d4c018a4a) (w 0x1b447034db98e76 0x2ffc2e484bc9c0f 0x182c3db44bd8af2 0x1aec5e686a69d13)) (q (w 0x26544cd895912a2 0x2a025e6c68d0f6a 0x94483547b18f62 0x18b46e487c49e87) (w 0x37264ca89231346 0x3e062bc85c91f01 0x320a7ccc61b1261 0x28ea641ce790932)))) (q (q (q (w 0x1c546414a3b885e 0x25445404c838d9e 0x41463da90039336 0x277c82cc5df1809) (w 0x130435582ab16f6 0x1f1c31789bf0d1a 0x266c4ac89a312a2 0x1ac427284e1132a)) (q (w 0x3c0318bdaa0b7 0x20f413782671756 0x26dc4e4822301e6 0x41747fa8deca0bb) (w 0x416c51d8ebd136e 0x2cfa6f6ca3109ca 0x46c60283f509a6 0x30145ff89de967f))) (q (q (w 0x1aec25284d303fe 0x1aa426382ab0572 0xaae317868d0d4e 0x2ffa15cc1ff13c5) (w 0x10bc15582b90e3e 0x9bc13390248557 0x88c079883d02c6 0x277c15589b713c7)) (q (w 0x27744e485e3167e 0x18bc3a089bf1786 0x25443e387c51d8e 0x266c4ac89a311ce) (w 0x1a3451889951342 0x26dc2f189e28557 0x3af44f1c9dd1392 0x28c46f682ab1476)))))) (q (q (q (q (q (w 0x2cfe36989be8557 0xae425e42ab8556 0x26ca15cc42f0c3e 0x277a155c48f0556) (w 0x1c7c82c851f0c7a 0x1f14540862f0e82 0x266c4d189510f8e 0x1ac427284e1132a)) (q (w 0x28ec75e9068897b 0x28c420188c3097a 0xa9c4d983cf091e 0x40ec81e44038556) (w 0x279c2f1805d0dd2 0x1ba453f44bd93ba 0xaac20184bc9187 0x26cc2478a311906))) (q (q (w 0x40cc54e90008557 0x1292201c5df0236 0x29fe21581ff0706 0x187630e84c70b29) (w 0x3d6a6f6c42f1e6d 0x361626087151b0a 0x187c812cd451475 0x3cc6f689b6a07b)) (q (w 0x96c7fc4ded81b2 0x35a27fccebd0e42 0x26dc7fa905d0c06 0x13942bc85c9207a) (w 0x277c2ef902ea0b7 0x130436f8ff920b6 0x419e51889e5137e 0x27dc4ef8ded0799)))) (q (q (q (w 0x279414a83f50226 0x37b651890670806 0xdf4833c25b064d 0xc1445689c90e42) (w 0x28ec46b82e91342 0x26dc14d824f085e 0x1ef424283cb2002 0x45c7e3507581e6)) (q (w 0x178c51c816302d2 0xe2c5b887b4a0fb 0x142c4f389bd02d2 0x1b0c36584230dc6) (w 0xfc4237836d13a6 0x27742f1907d053a 0x28c44f289bf20ea 0x123c4d982ab1bda))) (q (q (w 0x41d681789e496e3 0x27744fb86e71ce5 0x44c7df836d012e 0xa541f883f51dce) (w 0x2dc47dfc40313ca 0x26cc51882ab1bda 0x2dc630d8bfe8557 0x2e2e4ac8b8b18b9)) (q (w 0x5a262ec3851b9d 0x1214822508380ae 0x400a848c2ab210f 0x277a84fcebd0e42) (w 0x17142ef903d0af2 0x15e42e4903ca143 0x428c2dc89dea147 0x268c3e3862f2142))))) (q (q (q (q (w 0x20f44db8a3b132a 0x130484f89c904d2 0x429627284e11462 0x28e4853c11902cd) (w 0x42a6173835d1622 0x1ab4399825120be 0x266c4d189510f8a 0x12ec75e8721132a)) (q (w 0x2ac479484e31392 0x279c34686e91186 0x17451885e31906 0xb8a794d0a513ba) (w 0x1ba402e85e32152 0x26cc79489e4a0bf 0x37ca794c48f2122 0x1f1452e89a70932))) (q (q (w 0x37ce731859a8933 0x398e11180f302d1 0x3614848c42d1391 0x429636d825104d2) (w 0x1c40590131b65 0x1a442cd80e701be 0x246c4a886a70f36 0x187c217899b1b0a)) (q (w 0x1b6c38a84c11476 0x1cfc85290632153 0x410c38a86db0932 0xb9a855d087090a) (w 0x4004007805120de 0x1ccc5f089f71dee 0x268c3e387c50c5e 0x428451d89df132a)))) (q (q (q (w 0x421c3728a312146 0x34ac1a98326a0df 0x1ab430d868f1202 0x22b44a8849d0f8a) (w 0x26844cd8d6b1346 0x3af42168721132a 0x20f412882691392 0x25a695d0870b8a)) (q (w 0xb5c5f386c50ea6 0x410c26f883d104a 0x15c37284e5090a 0x26dc3588d2b1cc6) (w 0x130485589e720de 0xb82850d0871462 0x454149839f13ee 0x34ac0b190a11fb2))) (q (q (w 0x41bc4db822301e6 0x130485589e70dca 0x34ae84386b11462 0x28e425282931c79) (w 0xa3c1714e3d83da 0x5a4076900113ee 0x10bc4d088e71c7a 0x17473189b71476)) (q (w 0x34ac4ee85e30dce 0x3ca44d990871462 0xaae3f2848f0556 0x266c48d89511cc9) (w 0x34ae38a84c10f6a 0x41426c2c6db1b09 0x1f944de8c83090e 0x10b427b4e3d8ec2)))))))))) (q (q (q (q (q (w 0x3646228d2b1fde 0xf344db86db090a 0x126439f90a91e53 0x1ef44de90a50db6) (w 0x10d42eb87610fca 0x10044df829507e2 0xff44e68e3d13ca 0x121c73c44998556)) (q (w 0x320e3f286cf1906 0x3af471eca8b1391 0x172c3168925142e 0x277c63b80fb09a6) (w 0x1b9c7c783f51492 0x26f464189e5052a 0xff44e68401137e 0x27743b0812d0fca))) (q (q (w 0x3a24cc2ab0932 0x4144068870904d6 0x10d424383f31686 0x31dc1398132890f) (w 0x336a099c12d13be 0x34451d89951346 0x1f94622800f136e 0xa3418288d69907)) (q (w 0x1c2419d826b1906 0x9a43de848520a2 0x427c4e48133090e 0x273420089bf0fca) (w 0x1982099c2ab07fa 0x427c0998423085e 0x9a41d383cd0fca 0x139484f84e11392)))) (q (q (q (w 0x279c3f28401137e 0x4ce15589e50932 0x4430f90971469 0x31140a4800f136e) (w 0xfcc5a180fb01a2 0x26fc21a84470922 0x3641fe89cd0802 0x26dc5bf8c4484d7)) (q (w 0x15f45e68eb10bba 0x24244438813050a 0x95c12f84c71262 0x26fc09686a90d4e) (w 0x121e390868d139a 0x68403881cf1d91 0x7ec30f8a7f034a 0x3b1c4d0886f11ce))) (q (q (w 0x1f9475e89951346 0x3b9c58882e08cc3 0x26dc622828d04ca 0x32dc24386b30cc2) (w 0x9ac3e287c70e82 0x26fc37483fd139a 0x279c4ee856f0802 0x208c06c8a310932)) (q (w 0x254448d89a110de 0x26544d18ec71336 0x272415587e51d7a 0x121e5a18fc084d7) (w 0x27dc007828d05c1 0x129431783710d2a 0x277c24384350f8e 0x17140a285cb1386))))) (q (q (q (q (w 0x26844d188e704d6 0x28c44e48ebd132a 0x1ba43f283fd139a 0x279c20089bf13ba) (w 0x272421682ab0932 0x14245ef89de84d7 0xfcc4cd81eb1236 0x26dc0688a3b0c3e)) (q (w 0xa44622800f012e 0xb8402a805b051a 0xf2c13583a71562 0x1f941fe89cd01b2) (w 0x10044df89dd0dd2 0x9ae155849913ce 0x3f0416b84e30a25 0x21d44e9466187e2))) (q (q (w 0x144c4a4809905ae 0x138c2bc863d17fe 0x1ace25d89dd13be 0x18bc35985dd0d29) (w 0x10d43e287c70e82 0x268c4ee89e50cc2 0x2092330c4bb0186 0x1ace4db83cd1b4e)) (q (w 0x1ba45888e8b012d 0x4740bf80d691af 0x235c14882e09387 0x19825e6c6e91622) (w 0x9b435684c7099a 0xf341288265104a 0x266c4d189511d8e 0x27243908ebd132a)))) (q (q (w 0x1a343f283fd139a 0x15bc20089bf0dd2 0x28c424c89e713ba 0x198615589e504d6) (w 0x47406b81e307e5 0xb8402a828d001e 0x9a41d38ab1179a 0x2774374826b0cc2)) (w 0x10044df89e50266 0x12644f383fd139a 0x1338556 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1623493642814782324740),(16,130868728892618215167950853),(17,5903647236803349553285),(20,13691822217),(34,812120101421584147896101838865),(38,1008876143438995521),(54,1144037463540572278),(68,36724304899068945175001638352756875409),(71,222654191878160),(78,21103441705357831103340311973686640664),(103,1860016884418813971),(126,21269432945554720837013209443542966291),(134,1252046328155013143),(153,1035897741202956345),(155,38689980096170375785160729),(172,53198971810228306418278551),(198,120409074008211),(205,12544182331973774352413),(206,869299193499590809),(222,554663635604321151516067135635),(225,6491148538201230329121889887600671),(235,130869688240410236721250326),(256,871548477452536442068228349969),(261,58492522502551436845083440972464324625),(262,102815948365981),(263,29016581061176261829951504),(265,95668317429913),(267,123706736386205),(283,1603411766451912772),(286,732891938980962653814986661896),(291,130869835760325128897200163),(341,572022028224634904),(348,31060478086759127419655180134246166059326139342877),(380,7221275663808243071165450747732009),(408,296760788041313190439944448717391366594693),(410,1603340847884607524),(444,38085332565780143012126750),(456,19344621101943065130811408),(458,122105640140007374858846224),(459,97318390276254),(461,132503030833310),(478,4722659250934043246637),(484,14757656497436265562130),(496,11437260579666835849238),(500,176480207077468),(507,855784545655709849),(513,1013428125940654233),(555,8523395679932774949014),(573,140200551833744),(579,968378385771602052),(583,4722938475760677494808),(588,572022031445925945),(589,10872856604),(590,15532644949406639489060),(606,8301859084820108148808),(609,12544200349671623917573),(627,69825498636348),(628,175808341246192966649061122052),(635,102814336778268),(636,267426484172910318936398544964),(638,2793769),(643,1049460773398061206),(644,999917328266346633),(653,4828646308878836265798295416990124239537455108),(655,222658218901580),(662,32039965719553882877837328),(663,83567246254121),(665,1531272257321148436),(667,1783634368238723132),(669,129661279064764051601522700),(670,8560262138234951237764),(672,77380144857965164930744496),(677,51989713908682455394680964),(679,792320314938127971691268382745),(694,9445818464105129156753),(699,53340161966051278317704282376560672830),(703,3911101602428839280644),(704,103367511405016790553763859),(707,195720653381637),(727,292184982690296558075722907670),(733,8191327264457341788313),(736,1144019321196298385),(742,106390194929471083759804445),(764,15237433993832704917530),(768,520007953307687208185576295438433829502996),(772,871548477969045275582340005917),(779,871548477452536439868466921501),(782,1531272257321148445),(788,15034196124),(790,12618104419557713690646),(818,106393699810843989130215456),(842,999917878961954963),(857,855786743470030876),(862,292187098568775833105358700566),(868,8781690628810659405990),(880,84931392538783061891235862),(891,4237569003643144633210505622566048453951193106),(895,15237506060223909740586),(901,1603343596932366372),(902,1711438234729144380),(909,14020102018900144267324),(918,16108069036),(920,3984933617468998950941),(924,2292187135104995111894308496736260),(948,68623687437347062049255885942741614622),(976,1927605518277951538),(984,881516070466283640244278951997),(996,125732122559045669837373448),(1011,1265562078732124180),(1023,76773873933023404409258147),(1025,213857293451268),(1026,3345258796717459880927393157022775789674954756),(1027,216056316706820),(1028,27202085455049552476389380),(1029,218255339962372),(1030,220454363217924),(1031,220459195646028),(1032,129659803073003585993244677),(1033,224852409729028),(1034,164384102629452),(1035,127241951433774327643832325),(1036,316941969976585269987223273497),(1037,3481897),(1038,217706389553168),(1039,84933200508853469307019272),(1040,213858098855952),(1041,3547417),(1042,11074158632),(1045,3252489),(1047,3219725),(1049,3350797),(1050,126033542186047456325828627),(1051,215507366297616),(1052,316945294633148060426872135712),(1053,220455168622608),(1054,11007139993),(1055,224853215133712),(1056,126034132481866612198375459),(1057,128451984121095870547787811),(1058,124825206662251983023669283),(1059,15385007946422381330458),(1061,14646840908510499323908),(1062,115457138711701983852896303),(1063,3252503),(1064,12482699315),(1067,3449113),(1069,3121433),(1070,208915800137788),(1071,3219739),(1072,1058441031329284259),(1074,3350811),(1076,3416349),(1077,2793757),(1078,3514653),(1079,3547421),(1080,15827729804191410569242),(1081,51676294157459448710409509743437750292),(1082,842273746974982288),(1084,2580791),(1085,15385080012813586153514),(1086,15680227917992938979370),(1087,1878065922376876082),(1088,1896080320886358066),(1089,3252517),(1090,3763460089244863840260),(1092,3252519),(1093,21103786506321093292463018965465268249),(1095,3350823),(1098,3449129),(1099,1004422576154566802),(1101,3547433),(1102,3219755),(1105,3350827),(1107,3416365),(1109,3121453),(1110,3547437),(1111,33851730937318615227285520),(1113,93696436957031684236566569),(1114,1945619916787433522),(1115,29015916919841163728584720),(1117,3449143),(1120,3547447),(1121,72846082639502610793832584),(1122,3383611),(1123,3416379),(1126,3547451),(1127,3219773),(1130,3350845),(1131,8892235962721959706782),(1132,3350847),(1133,1540282755446136857),(1139,3547457),(1140,2761031),(1141,3187039),(1143,3252551),(1147,3449161),(1148,257519336712206529777726160904),(1149,3514697),(1151,131403519107230),(1152,33854018603831622046941230),(1153,217710416576588),(1154,792320315454636805206386778153),(1155,3481959),(1156,224307486343244),(1157,3481969),(1161,3318097),(1164,2793753),(1165,3449173),(1167,38689611120749906065858585),(1169,3383639),(1171,1148550411701772486),(1172,3514711),(1174,3252569),(1175,3006801),(1176,216061149134924),(1177,132507057733676),(1178,67405547480326508163293320),(1182,7121285482900595490973),(1187,3514721),(1188,8376927352197266237892986669252612),(1191,3416421),(1192,3449189),(1193,3121509),(1196,3383655),(1198,3449191),(1199,1860051524471373874),(1202,316951037621262706498148343849),(1203,93696104703966974746763283),(1204,72845197015620544632070284),(1205,1148520721598988442),(1208,7121285486199130292377),(1214,316951037436619601736622334000),(1215,192967377928208),(1217,3800425643784695857172),(1218,77077913394053208400593041),(1219,940868585332049364775074144286),(1220,77077913344507014825640081),(1221,6494033130150792765585),(1222,117659959255191),(1223,10478187518766954528788),(1224,1148547113166889158),(1225,11437553315291949621286),(1227,572019281995989030),(1228,89463204128345290954842120),(1233,3383679),(1234,8855234388183685071007),(1242,1603340298196107300),(1244,1270060728543592475),(1245,63140926171064950437033200548648951838),(1246,1966189),(1248,107600891978832145730568290),(1249,824246153520513171),(1250,837764093053476908),(1253,1603340847884378153),(1256,7896044164967907401751),(1259,767558489734897463723427012627),(1260,86321126219820),(1261,100064081485887),(1265,8301859076018578751516),(1269,871548476862213607912668135453),(1270,6937351635686232000508412083757078),(1271,6937351636592926365221033232228383),(1272,108203030288100962167349295),(1273,103366736637259346346434585),(1274,8892371075659052949640),(1275,11342749842),(1276,71333670855769177309012108),(1277,77380144857964064948953233),(1278,3911115109376611991556),(1279,3416405),(1280,130868618329269356407947296),(1281,3481957),(1282,3166831054731258442075770483596567635896172548),(1283,16624242828372074685399044),(1284,47189459978138878384724701075998933008),(1285,35667296643782473851412518),(1286,94569275629715),(1287,3383607),(1288,2941285),(1289,4058770141604397555753),(1290,77380144799411771899379857),(1291,3416445),(1292,3121473),(1293,38689020721345760545996829),(1294,97019691495217125602263052),(1295,38387379562251362446532640),(1296,3578961118364319547417),(1297,71335257271255916770336908),(1298,3514709),(1299,8892375571561427706001),(1300,126456052408487),(1301,8892235962171398496401),(1302,106390194929471083826642973),(1303,487303957775044286251988678992109318160400),(1304,123153826103361),(1305,208922041385068),(1306,21762362033678585266511876),(1307,1860051523867394098),(1308,123706736386201),(1309,208915799744541),(1310,3121467),(1311,38689980100672875565383730),(1312,63477776684808270942304339710398103639),(1313,3449175),(1314,3137879),(1315,11474451344425143164990),(1316,1044962120432017577),(1317,3137847),(1318,7748454942596602562964509944701046),(1319,534854781218009700555769921681),(1320,871548477969045276132096270368),(1321,100065961246871),(1322,3137895),(1323,314470925711851822011832934425),(1324,11585253370320728318002),(1325,106390194929471083826913309),(1326,2596462901704873439102631173144624),(1327,3121521),(1328,38689205319407381657387040),(1329,4722852922212842242084),(1330,97021019827457707991564320),(1331,38689020721344661034500128),(1332,1040449173949014168),(1333,192971404951628),(1334,3911115109377417396240),(1335,61147084234342491280401618561539637278),(1336,115457138711701986000461879),(1337,1004422574141300882),(1338,2596462901704283071225881262800928),(1339,77380144857964063808299177),(1340,119310501748822),(1341,31434580337416751982870540),(1342,119310501748832),(1343,96718788228421267281387537),(1344,195720318345289),(1345,869289847181066376),(1346,3320801272524366372887),(1347,1531271706625384468),(1348,140200686084250),(1349,11611218068),(1350,106114751733918),(1351,869295345141883030),(1352,100616119697552),(1353,12819243169),(1354,57733107761610763644657804),(1355,4390811535483408515092),(1356,106115691405456),(1357,53199119402195294268555396),(1358,100616656674966),(1359,1044941228033253512),(1360,871548476862218111511825719321),(1361,38689610994630423795236876),(1362,102815746965567),(1363,93695551328666912121233430),(1364,208915799703597),(1365,1040450275608436886),(1366,8376952117345392167856703013314601),(1367,140200014766230),(1368,1085495065156329608),(1369,84628054252205136379322373),(1370,105014837387408),(1371,8892375574860164022408),(1372,1062952328209211555),(1373,1148518521636069520),(1374,106115422937238),(1375,12987016787981637386272),(1376,1044931881915932808),(1377,140200686117008),(1378,12655042965142352937011),(1379,14056995514745889734718),(1380,140200283398294),(1381,102815142985872),(1382,12550676639),(1383,14093889002891899494462),(1384,792310943992116007042155880473),(1385,6383334649109794660488),(1386,6383339154360031658129),(1387,1153061707440644286),(1388,140200551866512),(1389,102816619552941),(1390,11584848045254686203930),(1391,13134590744420610842665),(1392,999917328266346598),(1393,186923084185620),(1394,8560149534498828394632),(1395,102816619421853),(1396,842273747243344016),(1397,11437553315291949621270),(1398,3121493),(1399,316945294448680622989116833824),(1400,38689020721344111211577376),(1401,1076487866035806344),(1402,842273747243344013),(1403,14093889002891697963059),(1404,1924897468066966571041068945483894158144175643283077349392),(1405,12618104422856315822102),(1406,518611431075428588034196626674230690545689),(1407,1603342497420738628),(1408,1148548761561579707),(1409,128107467563177),(1410,911162558709718157058575302673),(1411,111225344855152483302383633),(1412,65304613094953068791244397255640350724),(1413,1040449724912951449),(1414,77380661380308376332140718),(1415,132504104607902),(1416,132503030800542),(1417,3121463),(1418,96718751334932021089067056),(1419,824254399589310608),(1420,1013430327178879174),(1421,1085496718383702214),(1422,999917878961758361),(1423,97318457319582),(1424,38083487868852574695440400),(1425,106115422937242),(1426,267424367335114770484927209497),(1427,792320012706673068034981552176),(1428,32644797411105990808772644),(1429,38689611017156119520280624),(1430,38689611017154469984395312),(1431,38690312232146991783067708),(1432,93695551328666912121307177),(1433,118209782268057),(1434,2629913),(1435,3514649),(1436,128655344099495),(1437,93696104717478324525719593),(1438,8707786537483153735837),(1439,11275149415),(1440,8052849504587070771455789512204306),(1441,104465886945443),(1442,77380144848943669944123561),(1443,8117436673482216865932),(1444,3578997143861528338457),(1445,84627500849882925092773908),(1446,12281438247),(1447,118210252169369),(1448,1531277205794529300),(1449,1531272257656659988),(1450,15385052980216275869701),(1451,3763523139640452431888),(1452,1531277204519100436),(1453,3579442485919117898575356131170024358949568540),(1454,1337631218984362020),(1455,2924841),(1456,792320313167227029817275949081),(1457,792320315454636805206386647065),(1458,118209782268051),(1459,871543943390394556651951104032),(1460,2596462901702991627983592171626518),(1461,12281438231),(1462,127006345191593),(1463,1053944579265757355),(1464,38387305910401200451600400),(1465,185270796533776),(1466,33852911664062715025145872),(1467,1715930838636183620),(1468,106114751766686),(1469,13208400238162756575270),(1470,93694961032856553415655449),(1471,963870936913961112),(1472,316946806196426608513775009840),(1473,38689795678274731679121456),(1474,886400735277397600362400391203),(1475,4722762844720790216729),(1476,3984911099470996275220),(1477,124828343059146262188728390),(1478,16624427273292065200537604),(1479,1531277205526167572),(1480,3800475185030400983044),(1481,574474001664461016664517189785),(1482,3984965144864071508004),(1483,576514084456333332),(1484,141295700803680),(1485,21269432945554116374103402128552935432),(1486,3568522156496467175739251217884720559699558408),(1487,1711438233655017501),(1488,109961968525449),(1489,693273020434127523765565939720),(1490,103368729025234195102449734),(1491,8560194570494699421849),(1492,693273021577830176428195479560),(1493,8117346601489669456017),(1494,14093884494344469856318),(1495,68626101373391317588275203953333305399),(1496,103367511445551387431854150),(1497,1148550411634417830),(1498,8560194570494699421841),(1499,1085478022457639057),(1500,132506654728361),(1501,8117409653533988520083),(1502,842268249215500451),(1503,6899875012220888047756),(1504,131403183644834),(1505,195719982325801),(1506,68625776815223577904348698005928861737),(1507,12618469227620272365590),(1508,7969961814378463568008),(1509,93698798140271469724581929),(1510,8892235967669762031774),(1511,106115691372688),(1512,8560284664479895593158),(1513,995415928669397190),(1514,1153027618217582729),(1515,77380144830936419401334960),(1516,104465886994601),(1517,6752228991040648011912),(1518,3984911099471331819540),(1519,1531274456679522324),(1520,999917878961709203),(1521,1603338647518871573),(1522,12550750271),(1523,972864941223780499),(1524,1040455223880638665),(1525,633902378027427675967910707373),(1526,121510666272797),(1527,77380661380308376802107568),(1528,1153027619291398207),(1529,216057726263300),(1530,463042169349179571497212215443),(1531,121510733267131),(1532,72845197092188885391384712),(1533,881516070503195146088406614037),(1534,132506788896870),(1535,38387305910397901178519568),(1536,8670825501387631329426),(1537,7969898756287098986644),(1538,8191327264457341984921),(1539,4722780862419378339860),(1540,1148548761964437694),(1541,995408229403304106),(1542,118210252169375),(1543,72846082666534654119772313),(1544,104466155413667),(1545,93697912912762798707499058),(1546,118210252169363),(1547,732891939128536614101445804040),(1548,12101460469257546833928),(1549,779215655408902277),(1550,32040076422541273759055902),(1551,62870636594532526574338181),(1552,732891937394538162075562434568),(1553,1071984270166909129),(1554,108203214782563847118446633),(1555,13208440778807485194278),(1556,1148548761762881719),(1557,911162558709718157057434427433),(1558,93998336303003415255498774),(1559,16624242828369326241873924),(1560,146090526637718666236546646020),(1561,767561209928672056132652630020),(1562,15237587135463301169214),(1563,124825391197256061586694185),(1564,34155733401262084925497369),(1565,66498963696978244198965388),(1566,32038231518424479794610180),(1567,274854729019146898384798203934),(1568,33854018585786434057388048),(1569,1603343594650181668),(1570,10872922261),(1571,2596462900191834353465305770352681),(1572,1531274456746631187),(1573,742796666782169733297973993489),(1574,8818030112621461872681),(1575,732891937394475107832152924165),(1576,124825391170226766032961571),(1577,46524764840704485379734106967715774468),(1578,89464679944441726964629529),(1579,693275741697817789794676277265),(1580,38387305919409498479771664),(1581,14462540113055049826329),(1582,111225898279995991730429997),(1583,21269940112270350409158223820442959880),(1584,1612345296145539113),(1585,3763460089245669244944),(1586,14093889002892973367358),(1587,224307486400605),(1588,13422633063),(1589,89620667891861),(1590,1035928530884771990),(1591,1531277205123080217),(1592,1032480680677901330956035694637),(1593,2393542236974530709957986289352712),(1594,963857191877664917),(1595,963870936712544405),(1596,1080995318115123374),(1597,13134568226422138445865),(1598,1603338648525545477),(1599,185269991129092),(1600,1945612220205924388),(1602,33853834064321745101848592),(1603,1783495275789672464),(1604,8377209640306557322774308088111186),(1605,6004063715208016312357434540875784),(1606,94902890714777103984992275),(1607,8191345279406278180960),(1608,100616455266451),(1609,17047404663),(1610,519997982231509345931538905589624137261076),(1611,111225898343048035982704688),(1612,1531277205727543316),(1613,14093889002892973367390),(1614,2576118579079145463128063090114576),(1615,14094172730220193169518),(1616,1153054008711504032),(1617,11611086981),(1618,104465886814355),(1619,14500744185532438495268),(1620,118789505959469288377188370),(1621,115457138711701987275554863),(1622,115457138711701987275530287),(1623,576514083516809257),(1624,115457138711701986201788447),(1625,14093889002893308338207),(1626,1860056471602683930),(1627,1531276106215915540),(1628,693275137234948523123475161108),(1629,792320313167218022068265410585),(1630,118789506040538483340754964),(1631,1531272257254039572),(1632,106390195064580722116984864),(1633,89070979162258),(1634,89464347826477860678582277),(1635,84628054292737532555853841),(1636,1603340847951454243),(1637,1765480877145907216),(1638,1153027620230922289),(1639,77380144799411771899715744),(1640,408383371633673369426913821555890445221892),(1641,693273020434064475570141560849),(1642,77380144799411771899748512),(1643,732891937394493123879929782280),(1644,792320012116377258776055971865),(1645,945851177082421079851427348542),(1646,29017208385604198326321168),(1647,4103511359879034376755541690397597659153285136),(1648,218257017954308),(1649,140200686051494),(1650,32039854976013205904728068),(1651,93696104717478324525588505),(1652,408383371633673373053801974378318516158480),(1653,3300910478728064138229404720645039149384146961),(1654,10994759392781251469346),(1655,89464347826477860678557704),(1656,123322977864093342745903124),(1657,89464347826477860678475781),(1658,631422266597839331568943292576),(1659,3300891437206360514393712126707431712506454024),(1660,14610114065644726239257),(1661,6287839149721668752245907385352196),(1662,732891937394538163725098360867),(1663,584366035965796955240942272669),(1664,3991994022591623291395634710691846022148407300),(1665,911162558709718157054817083409),(1666,208915800137805),(1667,52174409840056924993158278359130800151),(1668,140200686051478),(1669,7932969250889076678816),(1670,115457138711701987275923518),(1671,693275741697817797491660365832),(1672,96718788228420167501291537),(1673,4722852922212842283044),(1674,1531274456948473924),(1675,94905362578485730380955674),(1676,115457138711701987074203703),(1677,1071984270166646947),(1678,8892402627246401446051),(1679,32038231518424479794708496),(1680,792320315454636805756142608425),(1681,445905846233350148),(1682,12752183335),(1683,1153061708514549982),(1684,1603340848153296964),(1685,38689795660251536606855188),(1686,693273020434028447872634224648),(1687,208915799695389),(1688,89464606297072073175277604),(1689,1878065922376687635),(1690,1878065921302945827),(1691,14462751817976563679278),(1692,11031657420266587078702),(1693,106390194929469984315006999),(1694,10404368996933625372690),(1695,1153061705292816544),(1696,8117346603139205333137),(1697,1603340298195673129),(1698,1715922041469288516),(1699,1715922041469173780),(1700,229256765079612),(1701,1783460091014864912),(1702,316951037621258178709802115113),(1703,1531277205123047444),(1704,1896074823730921540),(1705,3121481),(1706,508960089106096153),(1707,316951037030890310756991311897),(1708,106398091230327483512053785),(1709,12987016787980630335513),(1710,703177749821822150881258446868),(1711,1585329197751148561),(1712,4722852924960278781972),(1713,8523368657784315240595),(1714,28412966773666577981521945),(1715,38689795660247137687805993),(1716,4722780862419378405436),(1717,576510785988624444),(1718,10330505479787026554905),(1719,977381735259152537),(1720,3984965144865950695484),(1721,107606942218111462241017897),(1722,103064173001319434529439752),(1723,217902232402538437629331013640),(1724,8560329690579020873893),(1725,1603338648525578281),(1726,1153054008711422112),(1727,1115653860228999157785186401443844),(1728,4722762837024208822297),(1729,14093889002892771991639),(1730,576522879609831460),(1731,4722834911110988406825),(1732,9445818439365110898848),(1733,2892057),(1734,38689795687284131567730736),(1735,316945294448680621889336770592),(1736,4169428062209994760233),(1737,26295833830209098598187012),(1738,1058448727910678691),(1739,1148544910854660240),(1740,1040437629076840592),(1741,2941239),(1742,72846340934460285912645768),(1743,819743653069250706),(1744,382498650643161218816556551968098170937369),(1745,7969930299079226622021),(1746,128654404575399),(1747,104466155282579),(1748,12482781245),(1749,72846488485888830138253452),(1750,886396504000045374724523704324),(1751,633902376219525147458331271326),(1752,1697253593662961655824),(1753,508942496181887008),(1754,792320314347832161333569576991),(1755,1715936335791538226),(1756,572019281995726896),(1757,693275741660924309344107044884),(1758,19608019702233996458672799008914849812),(1759,26599393590314694261022742),(1760,32644834493765666227241028),(1761,2810197),(1762,1153027618821636241),(1763,1153027618821611665),(1764,518628879485035634105387958449840637591574),(1765,38689205319405180754853917),(1766,10268876828),(1767,111225898279995991730290733),(1768,767547911855336759653988171780),(1769,103370499912668569821437974),(1770,1860051524202938418),(1771,6937351636593147726148268479406105),(1772,103367843581523604913446982),(1773,534854781217969167059612000392),(1774,22971287808256118655918084),(1775,6235720156976914792593),(1776,14832672900),(1777,2892087),(1778,7969961822626277163157),(1779,96718788228421268019740717),(1780,1603389776487841890),(1781,7221072671868525058069826462613602),(1782,453132300513987945079364984897),(1783,115759001155155279460483110),(1784,2596462901704873412078282348150822),(1785,107606942218118059579179028),(1786,77682044239927205229420713),(1787,106390194929471083826618393),(1788,1044943426788049029),(1789,21269432945554720984623190829835665416),(1790,4021795573819674705936),(1791,38387564236874176417480720),(1792,38387305887873854989656080),(1793,1711437684973338684),(1794,2596428236361126799462843017461789),(1795,4353895519990728409108),(1796,32040113316027771239383056),(1797,1004420376862843026),(1798,792320314347832161333569462289),(1799,106115624206369),(1800,4722834911111323951145),(1801,973114566983012863045458378756),(1802,3911128620176299507728),(1803,216056316764181),(1804,973105498932561097358330478600),(1805,12618036865012607672345),(1806,855784545588551724),(1807,32946549340728026881736708),(1808,103367511405016790554009622),(1809,12987084341976450203673),(1810,1585320401457127449),(1811,118761684787223),(1812,65289927250954462520598674),(1813,900816142943199364),(1814,208913719369788),(1815,229254684483644),(1816,572019281995743280),(1817,38085074455495893823619102),(1818,855786745819857049),(1819,1711438234326106157),(1820,12544200346372753563653),(1821,1044928033289469991),(1822,11342610476),(1823,14056995514745889865790),(1824,84630747620963331917119496),(1825,229255422902332),(1826,12544200346373357543429),(1827,7261870194180952373618037546737705),(1828,1153061708514517151),(1829,1148550412104376535),(1830,106114550341789),(1831,8892253976570713374877),(1832,1085496718383702182),(1833,8892375584755768672420),(1834,1085496718316462281),(1835,108203214755541699262816303),(1836,972864940955304072),(1837,421969742859624679213267400062469937430532),(1838,1711438233252364317),(1839,8523265057399088947353),(1840,792726454156722215),(1841,1013428673951506568),(1842,107606942218118059310743572),(1843,208915800088636),(1844,999920078253367443),(1845,94902964501753399024525338),(1846,105015105847459),(1847,84628386370172851560062996),(1848,97318457319579),(1849,1044928033423917201),(1850,1531271704008138772),(1851,208915800006716),(1853,972865490711134341),(1854,127005875265686),(1855,1153061707440677054),(1856,119686976898087566174306320),(1857,117658147291287),(1858,427409607925309256478187207586675196837904),(1859,11611185298),(1860,208915799957564),(1862,8560194570494699405465),(1863,869295345074593936),(1864,13208400243661858463782),(1865,11437553315291882373142),(1866,1715941284600668198),(1867,229256764817453),(1868,115153431089379335219609608),(1869,1085496718316232877),(1870,1612358493171146790),(1871,124826313813703816762564663),(1872,1603343596999467044),(1873,2596440615761298269807713569767445),(1874,195720653889572),(1875,1153061708514181295),(1876,140203907358895),(1877,1153027620029784240),(1878,196270074069052),(1879,224307687800922),(1880,4722762844720857325593),(1881,869299193499730077),(1882,576522881623097380),(1883,15906414724),(1884,71637415038276216533614724),(1885,4685981961960238317616),(1886,208915799744557),(1887,35666890770368058398023705),(1888,8043699253277296402579),(1889,115457138711690440658608183),(1890,572010484828938265),(1891,14093889002892301967407),(1893,11007180953),(1894,6752084861556571824176),(1895,8560194582591138570249),(1896,127005875314838),(1897,1044931881915957381),(1898,140200014897321),(1899,77076917049169904617586839),(1900,316945294633251656413246365721),(1901,4722852928260760215612),(1902,32039854976019254023962628),(1903,34156139337722495504719897),(1904,2924887),(1905,3984893084521254330393),(1906,1544799549951459378),(1907,12282282143),(1908,1603338648525807652),(1909,3911115107729693491218),(1910,8117409651884117090444),(1911,871548476862218111511356252177),(1912,999917328065290387),(1913,4523294292652128203156230259589152),(1914,210565067145261),(1915,1071984270166532259),(1916,14056995514745554264126),(1917,1715933587683483684),(1918,8560081976655388745861),(1919,8560158537849054044293),(1920,963874786144116888),(1921,7896075762741926092952),(1922,102816619552937),(1923,968380035039084688),(1924,13245338775502333993022),(1925,106115422937254),(1926,8560194579840548241553),(1927,14020034462157290307644),(1928,963875335832797335),(1929,129205167038618),(1930,900812295256481924),(1931,130870057148278909912268836),(1932,7969682547216201883684),(1933,1144036915731415198),(1934,104466155430061),(1935,842273747243343889),(1936,1400684361875603506),(1937,2393566995775759166459895710367769),(1938,732894659211671279964430606372),(1939,126455314186407),(1940,345765269962151199096834324332612099252252),(1941,11584834533905108590618),(1942,1711438233655009309),(1943,572019281995726884),(1944,38387564232380474274054192),(1945,1040434329870999715),(1946,402911603534287470364420850797956930076676),(1947,4722758336173427630100),(1948,114852675666754793533325328),(1949,25993897577256564964868112),(1950,10256777044239291965461),(1951,8302025727902194278547),(1952,120409275457693),(1953,303125),(1954,229256765210716),(1955,3984965144865950736444),(1956,3837337146880715882541),(1957,1153061708514205856),(1958,693275741697817789794676293649),(1959,14093889002893308837935),(1960,4722636725238586744844),(1961,1531277205526052884),(1962,94902964506261946588569626),(1963,869297544165146778),(1964,140200686084266),(1965,1603343596730744868),(1966,5152204988946528782006610696585373),(1967,819750801170038951),(1968,15237235807957752774691),(1969,1071983719270121638),(1970,187475323355228),(1971,866587045224723671739441291287),(1972,4722875440210979209289),(1973,11437427216151650689062),(1974,11007107205),(1975,108203546859990918711664681),(1976,127006345191587),(1977,1711438234728759341),(1978,130870057148278909912268808),(1979,68010083996939740725190788),(1980,14020102018899137495069),(1981,792320314938127972792055300137),(1982,990887036314665093),(1983,767558489734897463723360018454),(1984,12618104427804520800329),(1985,1328631713425252368),(1986,13422501913),(1987,1603346895869419561),(1988,13134590746619298521124),(1989,1044950023857815697),(1990,4169450602749931757588),(1991,1040449724912951465),(1992,61963942288379895728021637),(1993,4722875442959758278729),(1994,65428525949001),(1995,1148550411701772454),(1996,216061149159514),(1997,819750800968704165),(1998,693273020692386448246155976712),(1999,208914793111612),(2000,1035949974583173320),(2001,1148550412170936464),(2002,9445881516149850955920),(2003,1148550411634417862),(2004,77380661380311127124738249),(2005,1148550411634614487),(2006,84630304899105562887897096),(2007,32154463441854623898315459030581878920089226690576),(2008,77379554490086765215948960),(2009,1148520721598955670),(2010,15436791927),(2011,38084668482993489803853840),(2012,1148547113099509926),(2013,16107184193),(2014,9408924972108949561510),(2015,8301859084820108066888),(2016,968378385771544708),(2017,34156139369261437664370748),(2018,1531289300758134857),(2019,905319193217540233),(2020,2875661),(2021,1148536114761810064),(2022,1044962120432017571),(2023,9445818464107210014865),(2024,89070979195029),(2025,5977452229146098933896),(2026,38385793119740826197794848),(2027,792320314938127971692275228719),(2028,65289927142860925175013524),(2029,7969961797884983795848),(2030,1153061708313092311),(2031,106114550341785),(2032,1040435979809341572),(2033,3345258797215920379346736609361703437280083972),(2034,140200014766233),(2035,855786745148711056),(2036,8117490718327281189009),(2037,842259452048605331),(2038,8560226109437932511365),(2039,76775312806084401725513891),(2040,38387785534738921180037145),(2041,6899802945829347680396),(2042,824245053739769917),(2043,63473233261631437767684383914425270348),(2044,4722834894618649534505),(2045,4722875438011553226781),(2046,6383334649110935617672),(2047,29017208250474767954706456),(2048,10872889493),(2049,209464213692489),(2050,900812295524974729),(2051,495233748120887898629110677652),(2052,96718788228421268019716137),(2053,126034354054492170345848868),(2054,779211806514233485),(2055,65803276479377540093433181158271860752),(2056,1787951594537631748),(2057,1783461189653897245),(2058,8032626523361516124688867651821597),(2059,4722803383716452769821),(2060,29015916919841163728584713),(2061,2596462901704172246628106840236070),(2062,3568293472288817682704936829769882106421542936),(2063,1035932380450709672),(2064,8892393588158826266764),(2065,100615582130237),(2066,38689020824939547897372701),(2067,314470321470447076363901190160),(2068,940873120169098639565979369488),(2069,6235706646178032681105),(2070,1418698760385085490),(2071,1040450275608289433),(2072,972878135094853780),(2073,972895729294188692),(2074,10469515325),(2075,117656267792444),(2076,970648358311206203257147424790),(2077,972878135094829192),(2078,4722762844721394491421),(2079,968376734759198867),(2080,100059920670761),(2081,105565330546729),(2082,105565331456057),(2083,84023517550923424750305303),(2084,981887534513750162),(2085,108203214751029301864751145),(2086,63473233261631437804505800172007309328),(2087,8560262138234951475336),(2088,576520132844134460),(2089,4685909879624370159645),(2090,96718788372538105765756957),(2091,4685981937218273861673),(2092,8302034750497363517593),(2093,37388249478402326516353524023373078572),(2094,557139515978021808894088937500),(2095,72846082634999009220264089),(2096,61964864585039088589013125),(2097,11007107100),(2098,95119098454044),(2099,90673421238059478307651625),(2100,92919000563740),(2101,1343509),(2102,90170826367122),(2104,115457138711701986202050622),(2105,115457138711690438980821023),(2106,972895729294188646),(2107,106390195001530327132381216),(2108,1531274456747057172),(2109,1860051523867131923),(2110,8301940157311391834260),(2111,72846488337257945927811229),(2112,4722659250934043115549),(2113,7969754636150751002769),(2114,1085498366510047334),(2115,100066832949305),(2116,126034095777554940245123108),(2117,174279707279436),(2118,22971287808256118655918089),(2119,7971754532725062734998929022255108),(2120,11543257149),(2121,102815948316821),(2122,8892154895179686641800),(2124,6003731906473917047625348626456599),(2125,591806674035683027318484590732),(2126,90675745743992145096056868),(2127,576517382051733549),(2129,4722758336173964795933),(2131,7969961801734012739720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2264135,get4 s2264135 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2264135 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277c75e85cb1b91 0x20941348b651392 0x10d407d8b1105c2 0xa541f883f51dce) (w 0x10044df81330dca 0x279c3f283fd139a 0x3202099c2ab0932 0x1ac12f803f0042)) (q (w 0xa167c1828484d7 0x28ea155c625037d 0x10bc2a784999432 0xfc440f814e8cc3) (w 0x36c240fc4350916 0x1a347084c8184f6 0x37260fd90809907 0x407242dc85b0295))) (q (q (w 0x384669084a30392 0x39e631186251d81 0x3372565c07b1595 0x307266ec041008e) (w 0x40c3a0861b0c16 0x2a9c3e287b7020e 0x283c4d18aad142e 0x301a60ec8dd11be)) (q (w 0x283c5538139025e 0x182c2bd87b7132a 0x2ab47b38aa68273 0x1b6426b4aad941e) (w 0x2a9c72386bf020e 0x26bc4d588c1120e 0x29b437986f50f8a 0x26543da87b70c36)))) (q (q (q (w 0x23c449f8139155a 0x128c68881f3107e 0x28c432f8c1d1a42 0x4e613e84430266) (w 0x1c341c781f31c29 0x2c9c7eb84a30f6e 0x1dba37acd050886 0x11c16849ab8ac2)) (q (w 0x12427a8d72955b 0x242c66282d10ee2 0x267444d891b12a2 0x1c543d989a11336) (w 0x1bfc4a782f889eb 0x325c347897712f2 0x10f41c58e011bfe 0x11142238837113a))) (q (q (w 0x1dc46598ffe85f3 0x268c473890b094e 0x1cfc4ca89a1133a 0x2c9e3d9838b14ba) (w 0x30760c18e790371 0x50c09d8cbf19b9 0x331464e82d0998b 0x110c36e8cc91706)) (q (w 0x246c44d8447088a 0x12a4688899b12a2 0xe2c3da89a111ce 0x15f42cd4c9d8e2a) (w 0x186c2638e17100e 0x1dc40208cdd106e 0x242c67982d11992 0x267444d891b12a2))))) (q (q (q (q (w 0x337636e89a11336 0x385c0478041028d 0xa2407d8887111a 0x25441398cc907f2) (w 0x26844cd8cdd1046 0x2d7462a48878dba 0x2ffc0f98b5696bb 0x23dc3e384a709f6)) (q (w 0x26844cd89a311ce 0x7cc07e48f7932a 0x182c4818a6d1016 0x154c2ae88f70f66) (w 0x13045ae8c5f04aa 0x1cdc09985d7008e 0xe2c36e8a5d0e7e 0x814847883681fb))) (q (q (w 0x226c2538cf303e6 0x26544d08a0f11ce 0x3fc1e183e48aa7 0x253c2c38cc91016) (w 0x1b7446e88df141e 0x22342a9828891ef 0x81466282d1011e 0x129c664877103e6)) (q (w 0x226c48d89511216 0x26844cd899d11ce 0xe2c0998a310cbe 0x33ac2b045538dba) (w 0x240c447890f11ee 0x197c07e89091262 0x341439b81331462 0x1cfc2a987b30c16)))) (q (q (q (w 0x161c470889514ba 0x1dc446f894f1992 0xe2c36e88e31216 0x40a430587b281fb) (w 0x1cfc0f982050aa6 0xa1a2a9ca5d094e 0x2402446c409047e 0x102c3e287c70bea)) (q (w 0x283c46289a31676 0x38443e348f7877e 0x26544d089a311ce 0x187c6d08d6c96bb) (w 0x1be43564c5583f6 0x25d4266825d0e8e 0x20fc41b908f0f8a 0xddc50789a312a2))) (q (q (w 0x26544cd81f3040a 0x4cc3da8a1f12fa 0x7cc67c4c5f8886 0x38c42d8a3a99bb) (w 0x1f9462a485b83f6 0x104c0da4c558bae 0x1edc733852c99d7 0x344465d8d2109fe)) (q (w 0x1f9446e88f3132a 0x21540a6452d808e 0x27fc4a787b099f3 0x15e426a84fb11ea) (w 0x23dc29647b18982 0x3a2e07d8aa69b43 0x33bc41b8d931c31 0x239c411889b1a22)))))) (q (q (q (q (q (w 0x3b061ab89009c33 0x26bc27d85a50f8d 0xd4c67645a591fa 0x202c404889f081a) (w 0x3b260f98a6c99db 0x3b1c05386f316e1 0x1ed43db87c70f8a 0x285c4d484a10946)) (q (w 0x24ac4928a4311ce 0x110c3f281331c36 0xf841e08286814f 0x2074507888916fa) (w 0x3af45b48383132a 0x41c22187e5077a 0x2dc646e8e108de7 0x2d8a70dc205115d))) (q (q (w 0x36125b1cd6d166a 0x110c1424d6d84a2 0x268c61387c50476 0x26541c7837b12b2) (w 0x1c543da8f2f1b72 0x17245a9423b8e76 0x309e0f98c5a850b 0x1a9c06e80e51a45)) (q (w 0x175c26086db1cca 0x248c5d28b8a98b7 0x7cc50f4b8b89aa 0x386a379c7210de6) (w 0x1f9458a84a316d2 0x186c7604b698886 0x35241f087c51cce 0x237c50789a3142e)))) (q (q (q (w 0x1f940998b6911ba 0x2e2c48b4ba58886 0x26fa5a9c57916a6 0x279c7668e1b8716) (w 0x276c7184ec18fca 0x386e76089e71c36 0x38c630d871f0f65 0x344470ace150f6d)) (q (w 0x187c41584f49d83 0xfc47ff8c8704e6 0x12a421a84470152 0x27344d088e70942) (w 0x415c3da8b830e7e 0x13d636e838b1d76 0x3cfc643d00d037d 0x27342218b270c06))) (q (q (w 0x424c7fa8223041a 0x10bc4e489d3136e 0x1b7427a842d0846 0x28c432f89bd1366) (w 0x13d64df87e50266 0x1ecc3058f1f05f1 0x122c4e488871a0a 0x32744e989cd085a)) (q (w 0x10f42218445088e 0x19844db838b086a 0x3f42a942f98dba 0x197c4de86dd05f2) (w 0xe2c3f281331462 0x279c4df84f51c36 0x38d465289f681fb 0x26cc4e989cd0917))))) (q (q (q (q (w 0x13d6221843d086a 0x3f22a9c05d1cc5 0x37b47df44f589ea 0x3ccc76548879462) (w 0x90451f4b2784d2 0x264c1df810d050e 0x273459389d315d6 0x20744278889110e)) (q (w 0xe144f289b31392 0x31943e284a10e7e 0x7c450789a311ce 0x286c4ca89a103fe) (w 0x4cc217861f1476 0xe141de410d854e 0x26cc83289c9050f 0x1f9409984f5021a))) (q (q (w 0x5ac20b410d81fa 0x21bc443c1a109eb 0x187c51d8a1b9342 0x2c9e0fd80e3085e) (w 0x32764e484f71515 0x279464e842d0475 0x274c4e68b2716da 0x110c21e8435054e)) (q (w 0x149c04082aa8477 0xdbe181836e8557 0x43407e87e50475 0x3c10b82aa8477) (w 0x10546d383030612 0x3d72155c20d1e82 0x20420d833903c6 0x39e4293800f0612)))) (q (q (q (w 0x2c9e10686230c4a 0x3f270dc5930295 0xa1c0868dc9193a 0x398e09987e50476) (w 0x1ffe1e687ff1889 0x1f1465680ff15f1 0x2bac20584090f8e 0xefc50788c51346)) (q (w 0x23744ca86f495f3 0x264c11f84088deb 0x1bd450788c515f2 0xefc44581f3040a) (w 0x274c21187ff139a 0x27244db82691cc6 0x3f415387bd090a 0x1f9411d8dc9050e))) (q (q (w 0x129a07ec133021a 0x29b2086c205071e 0x279a11dccb9196e 0x178c2a940fd81fa) (w 0x7ec071814a871f 0x1bd65f983e48aa7 0x25a3ffc1ff0951 0x1e6c2cd488b8246)) (q (w 0x398e02b82de95f3 0x377a1b1c3631ebd 0x1f8c5674ddf8456 0x3af63f28ebc9d77) (w 0x3e025bdc7a916f5 0x1fdc7a54f1f8f52 0x381e3d48e069e67 0x2e4a79fc7a31edd))))))) (q (q (q (q (q (q (w 0x1eb48254b938bc2 0x37663d28dd89e97 0x30925cfc7e3173d 0xfec7924c258da6) (w 0x3d763f890549e4b 0xef2505c6d11415 0x79c8034f5f8fca 0x3dbe3f890169ecf)) (q (w 0x42322d7c7a90b5d 0x113480d409b8136 0x1af63d486bc9f03 0x311a6e4c7e51b91) (w 0x1f944be4c4788a6 0x20e63f8883892fb 0x259266dc79719b5 0x1e8c6f849658da6))) (q (q (w 0x1ec636887b09be3 0x9aa766c7e11d99 0x1eb4791426b898a 0x3c8e3f09028898b) (w 0x146a198c0910661 0x1eb472d451b913a 0x3e0e21689ba9cb7 0x2e4a680c7971a01)) (q (w 0x171c6ec4b938dce 0x30963d58c249bb3 0x3e02505c7a91415 0x174c8054f818f4e) (w 0x3fd63f290809f7f 0x1ec24b2c38112c9 0x38413547b18b92 0x9ae290833081c3)))) (q (q (q (w 0x3e0a198c7e31e71 0x15e46804f3986ea 0x3e0e3b080fc9a03 0x190c26385790b35) (w 0x166c26085da9fff 0x176e2bd863d196e 0x20fc49f8fff14d9 0x1c5c6f945db8bb6)) (q (w 0x15ec4384717898e 0x72c57b83e49be7 0x2bde4d18a0f039e 0x1672655c9a31955) (w 0x22344c94fff8992 0x3f44643488d877e 0x27847ca89dc990f 0x279481785df14f2))) (q (q (w 0x1e8c3de89cd1926 0x26cc7c187a70f4a 0x26f452b82f89f07 0x1d8407e87a30fd2) (w 0xbe67c184010716 0x6fa52bc1211fd5 0x3da44f08603042e 0x19844db85d71872)) (q (w 0x7cc3058f229873 0x25ec25387b30eda 0x255c4a888e71336 0x13c01b84bb0d4e) (w 0x2ba404c8c3913ba 0x3c743808115b6 0x8344de86dd14ae 0xbe414389c909ee))))) (q (q (q (q (w 0x1ef464987970f2a 0x19844db84010716 0x1d8407e87e91f06 0x285c4de87b485f3) (w 0x10f421184a111be 0xe2c20082f913a6 0xbe63b08f830fd2 0x175c7b4861f1e51)) (q (w 0x21d473986e713ba 0x1b347e14661852a 0x1b2476989bd13ba 0x108c007836d06be) (w 0x19844e98fef08fe 0x2d941f88ee713ee 0x279417c89bf052a 0x1fa43de84851926))) (q (q (w 0x1e8c3cb87951f06 0x1e9c4e6876101fa 0x316a17cc76101fa 0x1c542eb8f690c36) (w 0x1b2612883cc8cc3 0x1fa651887a71399 0x30d243ac5dd09c1 0x20941e64adb8f4e)) (q (w 0xff43708552986b 0x72c0648f3a8dc3 0x20c73485268397 0x12040dd8c1d03d6) (w 0x106c1b28309042e 0x324a1b2c1831b4e 0x1ef44ed89b3169e 0x1a3435b49db886a)))) (q (q (q (w 0x387471a4c398d9a 0x12f4260903c9c3b 0x39a62bc84bd0b92 0x27947348bc3137d) (w 0x2d3c4ef82f91462 0x266c4a884351c3a 0x110c4e689b31476 0x122791c43d13a6)) (q (w 0x1ac0cc82c91e6e 0x9cc41584a91896 0xdf43908f5104b6 0x2db44df83f1202a) (w 0x239c456889b1e46 0x277c2178a3b1342 0x110c4e68e1d169e 0x10d421e89d31366))) (q (q (w 0x94404e88248333 0x6642168e35194a 0x197c4d989cd1c3a 0x274c22184351462) (w 0x276c3f2848f087a 0x122e245901e8333 0x26fc247c37d1ebd 0x4cc70e848b16da)) (q (w 0x28ec3178ac68917 0x3cc27089b720b2 0x177c0b3903300b2 0x41f24edca310236) (w 0x24b42ed89dd01b2 0x3b1c80a87410572 0x239c48d87c50f8e 0x26844cd89bf1346)))))) (q (q (q (q (q (w 0x28ec73481f1132a 0xbe42178ff50c3e 0x279404c865f0266 0x28c451c89db13be) (w 0x122c2378471012e 0x41a482d42b99366 0x41f44ee909f0982 0x277c15c89b701e6)) (q (w 0x11c404b89e513b6 0x664245846f1472 0x303a15cc9b31462 0x134429085430cba) (w 0x41f48178d9d01ea 0x277437185e31f8e 0x28e415c86b11bda 0x1ef4245847108de))) (q (q (w 0xbe44f38a310332 0x1c7c35342b99366 0x1a3436984c70917 0x1f1c763874117fe) (w 0x26fc4d189510f8a 0x39a40ff89951336 0x4cc17c8ff51476 0x176e4f289b31462)) (q (w 0x237c82e894f1785 0x197c3178e11181e 0x26cc4db822313ca 0x3c7c4f1492d937e) (w 0x26b447389292012 0x180c49687c7135e 0x4cc4df8b5d0f6e 0xbe44f38a310cbe)))) (q (q (q (w 0x176c4f284231366 0x427c834492d93a6 0x6642ed892d097a 0xae44d982f91462) (w 0x142403144bd93ca 0x11fc4ed81670ca2 0x40cc1b480f51472 0x2d3c2ef840307ea)) (q (w 0x121425e89df0236 0x26cc51881990f7a 0x400483e40638572 0x1b0a201c29b053a) (w 0xfc4773847f06da 0x37b44ee86e30806 0x28c43de84850d62 0xae403182f913ce))) (q (q (w 0x39145ff40639366 0xae641b85791612 0x100e5989047154d 0x417c25ed09f13b9) (w 0x26fc4578be1104a 0xae44ef85df0806 0x1d043179013109e 0x1f143e38ec7162a)) (q (w 0x283c4d188e71236 0x7fc4ca89a11336 0x3fd430f8a3b03e2 0x279c5188133085e) (w 0x35ea15cc9b305f2 0x2f1436989c9129a 0x177c81f88251d0e 0x307474344038d1a))))) (q (q (q (q (w 0x1742f188c28bb7 0x427c04e89dd137e 0x138c2ed89c9085a 0x88c1e682510806) (w 0x279415c89b701e6 0x279c518865f0266 0x68a04ec9b305f2 0x5f4073859b0032)) (q (w 0x15e451f83c317e6 0x1d1c28e86f90c86 0x20dc49d886312e6 0x2c541a6883b011e) (w 0x21bc48d87c50f8e 0x26844cd89a311ce 0x28ec0f881ff132a 0xbe42178ff50c3e))) (q (q (w 0x5f6518865f0266 0x265445b89a31965 0x3af450f838306ea 0x272421687211ebe) (w 0x3cc11183cd0bb6 0x274358817d136e 0x26cc518865f0266 0x188c293409d880a)) (q (w 0x27340cc809c82fb 0x283c5b8409d80c6 0xefc13e8b311f02 0x41a41c784bc869b) (w 0xae44db834d137e 0x28c432f81330332 0x108c03189cd1366 0x310215cc09d13a6)))) (q (q (q (w 0x10243e28b150692 0x23144d188e71326 0x7fc4ca89a1141e 0xbe47fa8a3b03e2) (w 0xd3621183bf0266 0x241471b88f711b9 0x3ddc0b0438f8846 0x9bc0dc80d502c6)) (q (w 0x272441e8bab1d0e 0x1edc301861b071e 0x4cc17c82a716ba 0x88c07984230cbe) (w 0x28c44d9834d136e 0x237c46281c2871f 0xdd46388995116e 0x3d7c75e8a1f0706))) (q (q (w 0xe3c4df90690e42 0x4cc0cc82b9069a 0xefc4d98a310cbe 0x274c2118063139a) (w 0x223c4ba4063813a 0xd5c37d888d0e8e 0x268c4c984090f8a 0x2761df8a0f118a)) (q (w 0x190c20485792059 0x1d1c28e86fb0df2 0x18a0ccc7c50f8e 0x408c65740638fca) (w 0x27844ee89bf0fd6 0x40bc2ef85e11da2 0x324c4f289cd0236 0x18c3d187a71366)))))))) (q (q (q (q (q (q (q (w 0x1b4c64140638f7a 0x1c7c38788f68387 0x1f94250897d11ba 0x3c8459842b98f4e) (w 0xe2468f434d8d1a 0x37bc3e2438f86fa 0xd601a800e8807 0x2c9225ec3890ffd)) (q (w 0x178e200842d0e42 0x380237cc42d1fa9 0x1ed47338e5d0e3e 0x53c1c48855142e) (w 0x10043f28dfb1736 0x3ec40f47eb83f6 0x100421a848907e6 0x248c7108b7c8913))) (q (q (w 0x1e9c5d7481f941e 0x207e083881e911b 0x6d2349c6930d6d 0x85c03d85db152a) (w 0x11c4237839b012e 0x26dc27b89c90556 0x3f426090a31ff2 0x324c4ef86df0fca)) (q (w 0x3bac2d2488f8f7a 0x128c6fd88e70202 0x11c36f84010fca 0x354c3da48b78ba2) (w 0x230e25f871f09f6 0x27244db84f70555 0x2416216842f11ef 0xf32447c88f13b9)))) (q (q (q (w 0x26dc27b81ed0bb6 0x27243f287eb1bf6 0x1fae0318401091e 0x3a1c1b2ce7906c9) (w 0x276e27b892d879a 0x1fac4f1c42f136e 0x110c083848f1392 0x277c2e8888f139a)) (q (w 0x11c20087bd090a 0x223e4ee8063137e 0x130462a8ff911ed 0x241436f87e500c6) (w 0x10d44ee89bf1473 0x262e675898a958f 0x85c04b8e8700f6 0x11c42378a570736))) (q (q (w 0x28e44f389b709ee 0x123c4e482f91b92 0x223c4ee80630802 0x3a1a237c9bf158e) (w 0x13dc07d83cd1fd6 0x175c6e487eb136e 0x100424789c9008e 0x273422189dd00c6)) (q (w 0x1ef44f189bf08de 0x110c24789c9090a 0x18c200846f139a 0x428c64e446f937e) (w 0x11c63f284c1213e 0x175c84f885b1939 0x1e8c3f280630266 0x2db44f283f301f6))))) (q (q (q (q (w 0x29223f5c9dd086a 0x3f423889e50dca 0x1ef44ef8c9309be 0x2094739447193ba) (w 0xa5437281211116 0x327242dc2a71da2 0x1e8c84f81331b92 0xbe44f3885b13ca)) (q (w 0x223e78287e500c6 0x11c24f1c68d1bd1 0x11c64ee87eb111e 0x1f9484f47eb88de) (w 0x1d1c28e8642911f 0x25cc49d888f0de6 0x23c41d87c70f8a 0x7cc10283751346))) (q (q (w 0x1be41438f5f132a 0xff43f2842d1d7a 0xa1e3d3844300c6 0x3c7be80811529) (w 0x8341558365164e 0x37241d389b709ee 0xff43de848501fa 0x27343d3844300c6)) (q (w 0xa1c07ec9c904d2 0x1fac4e682a70cbe 0x190a143c9dd08de 0x37ec47385a503a6) (w 0x24c449b8c270946 0x3b1c3e3871f0e1e 0x1b7c20087a320a2 0x1f942608d6b008e)))) (q (q (q (w 0x239c2d241d38bae 0x10f43f284a31bf6 0x2bfc76043658846 0x239c4a78a171a42) (w 0x154427f88fd11ea 0x186c1b281ed0d06 0x35a431786410c06 0x17a42bc87c70f8a)) (q (w 0x4b43de89df1926 0x14b44d18047087a 0x1b7c26087e51ad6 0x10044ee85d70846) (w 0xf144fe436580c6 0x102c7188e670196 0x237c5428a1716aa 0x100421184a31bf6))) (q (q (w 0x1d0c461880e8197 0x24ec477883b09b6 0x1f1c3e286431272 0x6e406c8d7688df) (w 0x35a40b58a850c06 0x11bc3cc87970816 0x32c0f681f3040a 0x268c0e983650b3e)) (q (w 0x26dc6b5852d118a 0x1f942eb8b630982 0x11c36f84230cbe 0x10f4031840113ba) (w 0x22da065c28713a6 0x1edc2f785a31a6a 0x268c50b87c71cce 0x128c6fd88dd11be)))))) (q (q (q (q (q (w 0x1004211843d0fca 0x277c64985d1008e 0x32a0e9c0630f7a 0x1c3c6d040cb879e) (w 0x4e462f8d6b0e3e 0x10f43f285d70982 0x415c3d386df0802 0x26fc06589cd0846)) (q (w 0xa1c4e989dd00c6 0xe7c41282e08197 0xa54372885b0242 0x324c1b2c9e51da2) (w 0xa9c3de81330f46 0x33b21cfc2f913ce 0x2aa432080dd01ca 0x34d43e387c5150e))) (q (q (w 0x23144d189ff142e 0x11be2bc88dd11be 0x22bc3a283490805 0x1f94368909f09aa) (w 0x2b40db440385f2 0x3a0c63b8ed300c2 0x3b4414a86e513ea 0x8141b8840313ca)) (q (w 0x32ec25184a103da 0x15e46b4860308de 0x4b43de89df1926 0xbe44f382a7087a) (w 0x36044db84231ad6 0x277403185d70982 0x32e2201c39f0fca 0x24ec1e6864301b2)))) (q (q (q (w 0x399c4e4880f04d2 0x215c3e38aa91c62 0x237c47089a3142e 0x14b63f2806311ba) (w 0x22bc7638a551cad 0x1f9434686d1213e 0x3b4c71545a385f2 0xa54372885b13ea)) (q (w 0x8141b885a313ca 0x14b465d84a30942 0x279c153843d025a 0x13042118d6b05f2) (w 0x1f944ee80630bae 0x14b6201859f073e 0x100c29687a306c9 0xd9617c89e7054e))) (q (q (w 0x11bc3798cbb1749 0xbe421e8107014e 0x108c2608d6b1b02 0x1e9c1fe85d70fca) (w 0x128c38f8b5a814f 0x108c21e87e5143e 0x190c7c04403877e 0x22bc40783491276)) (q (w 0x26545548e311cce 0x10f43f285a3013a 0xd263d382f90846 0x29b44d18ec70139) (w 0x2c5438f870f11ba 0x7cc102834912fa 0xff43d380a70806 0x36046b58365139a))))) (q (q (q (q (w 0x18c17c85d70982 0x108c21e87e513ba 0xa1c4e980cb054e 0x324c518409d8cbe) (w 0x53a053c09d0f7a 0x26844118e6f1e7a 0x38348078331109e 0x10042ec82090fca)) (q (w 0x32e2228447008e 0x2254198838919ed 0x237c4708a1710ae 0x10042ec82090196) (w 0x10d41e780470dbe 0x17642448445088e 0x18c4df80470dbe 0x280c11b40cb8b3e))) (q (q (w 0x1e547e2891d20fe 0x18442608e8713ce 0x13dc52b82f9009a 0x29c0659053136e) (w 0x27244ee86df0802 0x2744f089bf0bc6 0x41cc087404d80c6 0x1c7c30380c51a0e)) (q (w 0x1ed43db8e6f109e 0x268c50b88570a6e 0x237446f88e1118a 0x414c66c8dfb0b3e) (w 0x274c21e842303a6 0x8243f283cf009a 0x100404e89e10bb2 0x277403189bf008e)))) (q (q (q (w 0x29e74383cc809b 0x13604e804d0fd1 0xe7c51040c588e2 0x10f421180cb80c6) (w 0x2744f080c513a6 0x13604e87e9009a 0x276305857b180d 0x208c44d8c8b0299)) (q (w 0x1c943898908818b 0x319476388ae821f 0x43c3218b2e83a7 0xdd441d883f1276) (w 0x128c25081f3040a 0x106a11bca210fca 0xcc1e642878e06 0x2df45628dd68663))) (q (q (w 0x27c0d24349948e 0xd2631b8348813f 0x18b407d81351739 0x226c68884a918c6) (w 0x26544d0892311ce 0xdf40e18aa904b6 0x274c4828eb111ee 0x10d421e8447088a)) (q (w 0x172c3f2804d09ca 0x4cc4ef857900c6 0x3b021b2c7bd1926 0x111e3f280631c62) (w 0x301c51f83c51c2d 0x399c3a08e3e88e3 0x202c2668a868913 0x664080812f078a))))))) (q (q (q (q (q (q (w 0x248c4d1891b0c5a 0x6662e589951336 0x6647188e671d81 0x2074631893f12ea) (w 0x34842518cbb107e 0x13427280631a22 0x4cc4ef82f90fca 0x33c20ccc7bd1926)) (q (w 0x103479582f11c2e 0x3a296c5790b96 0x30460e8537809e 0x8345748227075a) (w 0x26dc2b78af509ee 0x122453645a39392 0x1a34238860b0c36 0x128c65d8199184e))) (q (q (w 0x172c3f28d111a42 0x4cc4ef857900c6 0x202a0ccc7bd1926 0x11bc266869d1a66) (w 0x1ed4733863d1206 0x285c69a87c71c62 0x66446e88df1346 0x37244ef85790fca)) (q (w 0x1ef4649813300c6 0x168c4e981998846 0x18c1b28dc9091e 0x197c17c89e7009a) (w 0xd963de8c930266 0xfcc4e98e83082d 0x18c0968435087a 0x369c1f680d688df)))) (q (q (q (w 0x25c4fb8bb70306 0x12267828ae7079a 0x5ec4f283c71ba9 0x14b43c8885f1bea) (w 0x18f43998c27107e 0x1f1c3e284a31976 0x23144d188e71236 0x26844cd83710706)) (q (w 0x2aa47af8375132a 0x277c2bc87e5090a 0x13417c89e70dd2 0x324c09980631b92) (w 0x38f44e984230f7a 0x37244db8c450912 0xd944df8b7f08de 0x1342b78063025a))) (q (q (w 0x324c09982f913ce 0x1ad41f043658f7a 0x26545078adb103e 0x1f942168aa90de6) (w 0x11be03181070886 0x283c32088dd16d1 0x108c1df8aeb1aca 0x424c496452d93a6)) (q (w 0x123c0cc89c913a6 0x37244db8485137e 0x4cc03189cd0886 0x197c1b287bd1926) (w 0x11bc07e852c8333 0x110c0838199054e 0x172c0998365139a 0x18c3de89df1926))))) (q (q (q (q (w 0x133c014419985f2 0x3f342878517001e 0xd9626e8d630dc6 0x135c0a382b10d75) (w 0x40540d088ef0396 0x208c4378d110952 0x26544d0895911ce 0x7ec51d80e30c3e)) (q (w 0x100436981c311ee 0x1f9402684e500c6 0x72e34687a3120a 0x121c606826d1799) (w 0xd944f281cb137e 0x110c22289d3139a 0x279c2b78435087a 0x1342ee859f05f2))) (q (q (w 0xe3c2fa840c8397 0x1f1c3a082770c86 0x25644d18a2f0d76 0x108c3d187e5118a) (w 0x20fc47884d7127e 0x111a158c04d09ca 0x32ec15889951cce 0x18c6888d210942)) (q (w 0x1e8c099868d0fca 0x2e12158c4230da6 0x240c477880b09ae 0x38c43db8e670c16) (w 0x253c50b8d3318fa 0xac446e88df12b2 0x1b4c2d189d30846 0x1f9402684e5091e)))) (q (q (q (w 0x1a3432f82f913ce 0x18c3d181331b92 0x12241e58bcc8563 0x2b8a1c7c9bf15ce) (w 0x4fc4038443899a 0x28fc2388f2b078e 0x309c305857b0bea 0x246c3e384a3046e)) (q (w 0x266c46289a311ce 0x3d7c1ba89951342 0x4cc3f280631552 0xa34622413f8846) (w 0x9a41d382e1079a 0xe3c4e9813f1392 0x26dc15889bf0dd2 0x1e8c34681331b92))) (q (q (w 0x15bc031836513ca 0x17742cf82f913ce 0x2722099c1cb009a 0x100a09fc9b713b6) (w 0x182c1bb83891d92 0x38c43db8e670572 0x274c2118afd0272 0x1ef4242848f027e)) (q (w 0x37243d382f90fca 0x4e603189cd07fa 0xf045f98e170885 0x15ec3a3868d147e) (w 0x1f1411b851d0c16 0x268c473891b12ea 0x26544d0899b107e 0xdd40f98205184e)))))) (q (q (q (q (q (w 0x10b437c8aa91ebe 0x18c1fe82f90fca 0x2334204413f8f4e 0x74c45789af068e) (w 0x2c542518cbb040a 0x108c03183fd0fca 0x339c37b41d3877e 0x285c699860b0c36)) (q (w 0x237c2bb8a0f118a 0x1f9434681d311ba 0x18c1fe8dc90f4e 0x27241d3804d0dd2) (w 0x108c4df82f913ce 0x2c6429341d3877e 0x74c4f284dd1caa 0x3f413489d31c9e))) (q (q (w 0x4e44df813f1392 0x27341fe8dc9136e 0x167c2ee81cb0266 0x1342b780630332) (w 0x41fa07ec2f913ce 0x1ecc52b87091d0e 0x10b450b8c451392 0x3dbc5308943136e)) (q (w 0x10f43df89d31c46 0x18442ea82090fca 0x13747e6806313c2 0x279c37187bd1926) (w 0x1e9c4e6804d05f2 0x4ce51887a313ca 0x13dc4db8a57014d 0x10042f190531392)))) (q (q (q (w 0x324c3d389cd00c6 0x414c4db41398f7a 0x4e44df838f073e 0x273417c89e7009a) (w 0x10044df404d8f4e 0x274c2118ff10196 0x1e9c4e68133009a 0x18c07e89e11462)) (q (w 0x18e146800e809b 0x277a065caab13c9 0x17142ee86e1020e 0x4ce2e78a5081fb) (w 0xf9414182811719 0x174558413987c6 0x6662a4862a827f 0x34520e5c6e90f21))) (q (q (w 0x2fcc51b41d38c16 0x3a642480e8846f 0x271209fc6e9027d 0x9bc8104281885a) (w 0x2b2c60e426f8102 0x1a9a158c0ef1dda 0x74c69186ab1c3e 0xa2e145824e8573)) (q (w 0x53a17cc05b0181 0xbb420443658576 0x348c3554389878a 0xe7e30d871a871f) (w 0x2644e48fe7136d 0x399c5364403886a 0x110e2018e89087b 0x111630d871f0f75))))) (q (q (q (q (w 0xb141c744438886 0x28dc1ef814f0576 0x164c2c48d2317e6 0x20dc07280dd0c16) (w 0xbf43878ea2871f 0x10143488255048e 0xb144da8a6c848f 0x191c0a7825510e2)) (q (w 0x1e543cb87ad07be 0x228441d893b048e 0x2fcc06e8a07011e 0x208c41b8e1701ca) (w 0x28fc278823c888f 0x41c324857b1ad6 0x158c023814f07be 0x385c22386691c46))) (q (q (w 0x3741c78a0717e6 0xde44a3889b01ca 0x20ec49d8837080a 0x8f64118821121a) (w 0x208c1ef83650a35 0x281c5f98e17048e 0x22840bc823d0c36 0x20ec047883710c6)) (q (w 0x267c47389510952 0x110c4ca89a11336 0x26fc07280dd080a 0x8f6201804d193a) (w 0x29b412a870f0d59 0x5e443888371c2e 0x24ec43186910c8e 0x101441d88371c2e)))) (q (q (q (w 0x5e664e89bf01ba 0x2fcc12382550a35 0x20dc70b81791142 0x267c4a88a07011e) (w 0x16443db89a11336 0x17542e5858f0b0a 0x10142018b21047a 0x32744df80e501ba)) (q (w 0x23dc4f04179809a 0x17543088a60847b 0x10d40bc81d5047a 0x331c59a8d1082f3) (w 0x3a24222843c848f 0x41c3d68dbc86cb 0x332438782fc86f3 0x12a415d82c51ec2))) (q (q (w 0x2acc1ee83d9171a 0x208c4a8814b02a2 0x26544d0899b11ce 0x23c450840506ca) (w 0x5e464e89bf048e 0x2742998a6c8577 0x100e31788da871f 0x101412382bb1641)) (q (w 0x13464e89bf02f2 0x91e3058df282f3 0x8f215dc4f5019d 0x5e621a81790baa) (w 0x10f671789431c45 0x10d40bc81d5047a 0x285c73b823c82f3 0x5e41a584a911be))))))))) (q (q (q (q (q (q (q (q (w 0x32744df4179886a 0x5e60bc84010887 0x38c21a8a1b1476 0x221a0bcc1790c3e) (w 0x1d22222c61f10d2 0x1a5c440887d0f56 0x3942c48e1717e6 0x11be5cc87d6888f)) (q (w 0x2e3411c8bc113d2 0x54404d832d002a 0x11c617483150296 0x1a5c0a383df1101) (w 0x20dc5f98807146a 0x5600a832c87bf 0x22041ec81470136 0x1a3c43e87490f56))) (q (q (w 0x11c42eb858307be 0x242408782e9088e 0x182c3088435082a 0x20fc4ba88370c36) (w 0x22b415dc4350576 0x26844cd899d1046 0x182c30d89bb132a 0xd2c1c18385009a)) (q (w 0xf66220817906fa 0x385c6ee82570659 0x22b4411847101ca 0x11ba196c2e9106e) (w 0x201c11c83df9782 0x33c20a8837062a 0x265421a841702d6 0x111c0728ffe888f)))) (q (q (q (w 0x266c48d89a1065a 0xcb64f48435082a 0x1a3c43e873308dd 0xba44ce890908e3) (w 0x267c0b58247021e 0x27a421a893f0c8e 0x9041f34489907e 0x111c4f442418f2a)) (q (w 0x1324037853a888f 0x175c2b28489088e 0x191c123810f065a 0x105449f891502d6) (w 0x267c21a883f082e 0xcb63ee89e880df 0x326470b82391782 0x20dc317893f0c92))) (q (q (w 0x246c4a38e23107e 0xc5421a899b133e 0x1c943dd44478baa 0x123e74489bb0913) (w 0x1bc21a84470829 0x53c07284e880df 0x1eb45ef85ad0b2a 0x1bc2bc85cb020e)) (q (w 0x266c49188231236 0xf6424789951342 0xe0c1c2804d0882 0x1be0bc837d0696) (w 0xf321ecc3df0829 0x111e20a83d90496 0x12c41484711261 0x11c620a82e913d2))))) (q (q (q (q (w 0xba423880130029 0x51c2eb8721082a 0x267441188ad0296 0x27a422380d91342) (w 0x2c840e88aa9062a 0x10d4308860b0c36 0x215200ac34b080a 0x30401c81471a92)) (q (w 0x6b40d385270ad6 0xc3407c8097030e 0x34c24d800b0616 0x111c0e081d101b2) (w 0x278420b84151642 0x101421a812d13d2 0x251c7db8e2283a3 0x540e887b7133e))) (q (q (w 0xdc418a8405009a 0xdf41a58383070a 0x273200ac06f02f2 0x111c24d824d1f66) (w 0x105c20a8e8313d2 0x7460c089b680df 0xaec04c8447812e 0xf64185841710ae)) (q (w 0x10d420a831513d2 0x238c47088dd0f6e 0x12a446f8a17114e 0x10fc0268179002a) (w 0x18446a442bb8882 0x12a446f82bb08e3 0x2e6456b42bb802a 0x1be4f489e100de)))) (q (q (q (w 0x13409682bb08e2 0x237c0bc8315086a 0x20e215dc0150952 0x1c84195448f8e42) (w 0x13264198ab300e6 0x2e64274cad713bd 0x1344f089e909eb 0x12a446f8471086a)) (q (w 0x10441d4471802a 0x41c3228b9b1276 0x13421f844111b6 0x12a42e588dd1246) (w 0x132626489088a37 0x22e046808b08b5 0xba448484c911b2 0x116e2028435082a))) (q (q (w 0x132630d87251b1d 0x229c026851b08b5 0x38dc74488e110ae 0x132425488df142e) (w 0x172c15d8179002a 0x5e400a848f08e2 0x278460489de8577 0x1ccc238c9e908b7)) (q (w 0x11046ee80a10ede 0x5c471890b087e 0x1054174832b064e 0x12a446f88a7086a) (w 0x23640458072891f 0x123c484808b9066 0xcac1938017080a 0x229c21a841505d2)))))) (q (q (q (q (q (w 0x123e02684a911be 0x236c28dca6b0c89 0x22a28ec04d0882 0xcac1938909002e) (w 0x101421a841505d2 0x1c7441c848f0a3a 0x3a2471b84c90576 0x237c49188a7142e)) (q (w 0x13400a84a911ba 0x3d845c6401582f2 0x175c025814707ba 0x2fcc41389b9123e) (w 0x20dc4108b2110be 0xc64191832100d6 0x21bc0d081a5039a 0x38c4ca89a11046))) (q (q (w 0x13451d834b0c3e 0xdf41c18015080a 0x1c846c7404b82f2 0x5430f81790096) (w 0x1db42788560802b 0x12e04683590ede 0x22e04683591355 0x126a046c3fd1399)) (q (w 0x105435983f1049a 0x7363828da4828f 0x63c2ff8b990fb1 0x73420e81e101aa) (w 0x27a456483f108b6 0x26fc5a18bc0839b 0x6840b5841d08e2 0x1c743dd89a110de)))) (q (q (q (w 0x65418a8435039a 0x1f5a0e6c61f01c6 0x26fc5cc8b7f1782 0x6840b5841d13d2) (w 0x247c490871d10de 0x167c2bc85cb17be 0xc5421a812d039a 0x2340a3861f01c6)) (q (w 0x10d40bc80150802 0x32fc53541cd809a 0x15ec48d887d0c92 0x247c4cd899d0f36) (w 0xaee30f80e30f76 0x32644dc8865021d 0x21bc48d898f171e 0x38ca190c9a11336))) (q (q (w 0x1c9438983211d12 0x1754071804d0576 0x250c334843d172e 0x187c2ea80e31c5e) (w 0x294590835906a2 0x19a41f980fb0292 0x10f442a894303aa 0x187c0e685d51c5e)) (q (w 0x1004046814701c6 0x1340bc801507fa 0xc9a00ac405086a 0x22b4405832b002e) (w 0x2964ca89a1019e 0x3a2471b8f990f75 0x91c4cf4179814a 0x8e40bc810f1d12))))) (q (q (q (q (w 0x10541ec816b05d2 0x73618a89e9082e 0x5e411c8bc108e1 0x105c20a816b05d2) (w 0x191c0e6871d062a 0x309c41f883b1276 0x82410281f319ba 0x2fcc7bf4179809a)) (q (w 0x33746138017014a 0x283c456832b064e 0x29b2052c9951342 0x3a2471b87bb0c36) (w 0x29610281f3014a 0x385c5f98241147d 0x8ec613860b01ca 0x208c48d88db0a3a))) (q (q (w 0x26844cd8a0f1246 0x12441048205132a 0x41c2e58579087e 0x1c943898e150f5a) (w 0x10540b582e9014a 0x41c10281f3082e 0x124421f81790f5a 0x29621a8015092a)) (q (w 0x191c045824718b5 0x20b441788eb121e 0x1dbc00b853100e6 0x2544485832b064e) (w 0x26744cf88ad1236 0xd6438e89a11336 0x5c039417986a2 0x1ed20e6c32b064e)))) (q (q (q (w 0x2c8420b816b02f2 0xc54037871d080a 0x16a20bcc12d086a 0x2a1c2758645025e) (w 0x243c025808b1ad6 0x1cc416882f11d6 0x1dbc3b680170a62 0x246c485832b064e)) (q (w 0x266c4ce8923115a 0x15e438e89951342 0x1ed41a883590b96 0x1bc38e81791642) (w 0x10d4026812d014a 0x8140f981fb080a 0xc5400a84950412 0x186c29a8594802f))) (q (q (w 0x268445690668097 0x5c104823c80df 0x5621a801503f6 0x29ca00bc61b0911) (w 0x52045cc291602 0x424c05340a5a122 0x29621a80a51b4e 0x4182053c72904dd)) (q (w 0x279c6aa89dd009e 0x149c0408ae9014e 0x330c00789cd1d0e 0x6046d38f410886) (w 0x10541848c11082e 0x540529034814f 0x3ecc1bc89cc802b 0x3a0c2bc85cb0c5e))))))) (q (q (q (q (q (q (w 0x9341858097142a 0x3c4f38ad709ea 0x6bc0d3812d13c2 0x10546d380d901ee) (w 0x3fa2052c4170302 0x149c10b80970c4a 0x27841ef830b061a 0x105c0c084151e82)) (q (w 0xc5411e40a5814a 0x10d40268195014a 0x6844358bde814b 0x2784071861f09ea) (w 0x5e620b816b136e 0x5e20d7c5ff14e5 0x1f7c21a804d014a 0x123424987ef0fe2))) (q (q (w 0x5402689e9092e 0x189403e8c3a802b 0x1d3c10b80970a4e 0x3dc24340a58eaa) (w 0x30544df8825079a 0x8ee24d83cc82f3 0x1ccc3b686dd02f1 0x8ea137c59f08b6)) (q (w 0xaee4df882516fe 0xbc41768e17071d 0xcac02581cc861b 0x814613882f061a) (w 0x266c48d89a1115a 0x2792025c4230f6a 0x26fa186cb6d0d9e 0x242c3b6830d0dba)))) (q (q (q (w 0x1c741c287b5133a 0x167c22d84f50e66 0xbe2190c9c90cbe 0x70c4df42f99622) (w 0x1f434585e905f2 0x149c04b85690c4a 0x1d3c32989e5042e 0x1f5c73f87510eaa)) (q (w 0x197c5cc89e70fb2 0x1f743998e908387 0x27947da8afb0c5e 0x26fc13980fb16da) (w 0x12a420083f107e6 0x2684491895911ce 0xe143da804b132a 0x15e42e581c30e3a))) (q (q (w 0x4b44e4832113be 0x70e0ca8423009a 0x26f43da8a5f04dd 0x5e427a87f50716) (w 0x197c026859f15ae 0x39fc32980a484df 0x2e644f387d90fae 0x3bc1e640a58cbe)) (q (w 0x6544df82bb04d2 0xc8e3b089bc8577 0x331406280e51c31 0x266c48d85cb1706) (w 0x1ed44d088e70952 0xc8c36e84010716 0x9bc4ef80a50576 0x134096865f0386))))) (q (q (q (q (w 0x2964e689d30846 0x121c7e5826d1df9 0x9be2008ad0818b 0x135425d850f13b9) (w 0x3ec2bc85ad0b2a 0x277c2f384e31f6a 0xc8e4f280c507e6 0xfe4007811d012d)) (q (w 0x288c150808100f6 0x20744e4880b0472 0x10047068ab304de 0x1d543a78323137e) (w 0x1de43ba877d0ea2 0x246c4008c490ef6 0x1f7449188e71046 0x26544d0899b0fb2))) (q (q (w 0x184453087b70c5e 0x2944f082090baa 0x274c2118485025a 0x1c1419e40a5939a) (w 0x3f2c3ad83a50e02 0x26fc1348b6d1daa 0xc8422d87610a9e 0x4764ef865f09ea)) (q (w 0x19a432480a112fd 0x4744f085d5087a 0x6845ef806502e2 0x21bc48d8947034a) (w 0x26844cd899f11ce 0x7ec0718d2f0c3e 0x1344e680a5136e 0x10e421a89d30846)))) (q (q (q (w 0x544e984370876 0x189403e81b6814b 0x31d46df89b7042e 0x25c09680fb1d06) (w 0x1d3c03ec52707e6 0x172c3298755023b 0x13d43ec87d70af2 0x27844f38ad71cfe)) (q (w 0x1fbc249804d139a 0x10d405287df0fe2 0x27a400a89d3086e 0x194c7d14015809a) (w 0x2963fa87d90fae 0x9be10b86251429 0x1e3c190c7291391 0x255a195c37106fa))) (q (q (w 0x1b4c5e1825b1e2e 0xde61cd878e8697 0xe3e293852914d9 0x385c5f9824110fd) (w 0x1ae427784d68483 0x370c78f43a58d7e 0x1d3c29343d9850a 0xff630981a087bf)) (q (w 0x314221cc0790679 0xb2a129c25304ee 0x165a13bc6dd04b6 0xd9c3ad44438af6) (w 0x1344f443678e0a 0x7ec07181a088e3 0x123671789e08913 0x5e00b8e891e71)))))) (q (q (q (q (q (w 0x123e4e483851731 0x12461cf8e89130d 0x2854311826f07bd 0x189466a43df842e) (w 0x124e3ea874f0a4e 0x278224ac0151441 0x7cc24844978baa 0x1a12264c4a30942)) (q (w 0x27ea275cccf0bd2 0x424c15544ef8dd2 0x24dc70b8cbc8557 0x73c37e82450c8a) (w 0x27fc20584090bea 0x91626288b9118e 0x85c50a86230925 0xcac5f589c88927))) (q (q (w 0x13c6250900906e2 0x149c28ec7271391 0xdc4195837d0f1e 0x224c84c85a88657) (w 0x3f8c3dc4529924a 0x229c50b88571566 0x5424f88df11c2 0x2f0c3a4452d86fa)) (q (w 0x229445486ff12a2 0x25d434782f119d2 0x309c41f8a6d105e 0x14c60f9872106fa) (w 0x285c3dc861b0a59 0xdf400a849f11be 0x222414485288a5b 0xbac5e18cdd18c6)))) (q (q (q (w 0x285c037895105da 0x7cc2bc837d1336 0x172c390825b0a5a 0xa2670b8ca880df) (w 0x1fbc1c2871d1655 0x153e34684c48a77 0xefc1f282451ac9 0x9162e58579020e)) (q (w 0x31822b2c47307e1 0x3dea2b5cb311b36 0x1eb412245778fde 0x60c73c82b0848b) (w 0x161636b8ade8563 0xfe021803f0271 0x3ec2021c47b0149 0x2963fa856f0c9e))) (q (q (w 0x33d42f489890085 0x168e02d85128b23 0x2e4435c86fb1085 0x16b60ee847c8b4b) (w 0x41e22f1c62f1ac9 0x1534293460f8c1e 0xbe43a789850c8b 0x26242f484ef0dd2)) (q (w 0x194c04b8b110aea 0x3a1217cc4eb0c9a 0x301c3cf840b039e 0x1edc4ca88c5013a) (w 0x126624c84a289d7 0x1e7c2e180fb0dc1 0x3f42de4647802a 0x191c37084e101f6))))) (q (q (q (q (w 0x1eac32780150f3e 0x1c845c440fd93ca 0x23b2323c61f01c6 0x4e47b583a517e6) (w 0x191c45780130506 0x21bc24f8151034a 0x283c4ac88e71046 0x165c08189171242)) (q (w 0x2643d580fd1b7e 0x3eac56c873313ca 0x542cf8ad71c96 0x187c4f380e303f6) (w 0x41c6df43a5854e 0xe944ef86478af2 0x277401f8150874b 0x24840528a0f1046))) (q (q (w 0x1eac2cb81dd122e 0x1d544f280fd08fa 0x121427a8e4b1f56 0x38c0fd8015009a) (w 0xefc30f89e70cbe 0xfe4ef89cd13a6 0x391c24f82c502a1 0x283c4ac88e71046)) (q (w 0x3f42cb89171242 0x279407181fb002a 0xb1643a85bc81fb 0x7ec00a87ef0931) (w 0x170c28384e08933 0x4e0098a0489eb 0x170a341c3470811 0x1c3c1c742c5858a)))) (q (q (q (w 0x12243dc837702e2 0x21bc50b849f1aba 0x30e44b1895b11ce 0x144437484d3137e) (w 0x54290854317ae 0xe3e30f80e303f6 0x25444368c7d1409 0x102411c88c91196)) (q (w 0xc4e19e82e90626 0x25c23d87590fad 0x122648c8552867b 0x1e4234bc5731689) (w 0x1d443728b111f16 0x1ad63fa848c8d67 0x237c35a849913cd 0x7ec00a808d0946))) (q (q (w 0x11cc22244998fbe 0x285c24c8d2f13a6 0x1f7c0fd84a311be 0x2722222c0e3002a) (w 0x18e401c80171562 0x246c4ef81491336 0xfcc19180c501f6 0x10044df8ed5025a)) (q (w 0x7ec21e8613092e 0x5e1b889e101c6 0x35741a38319115d 0x23144378409034a) (w 0x2e1c4ca89a10f3e 0x5a062c0e31a5e 0x11cc6148b6d0ef2 0x154405580c513a6)))))))) (q (q (q (q (w 0x250c31784a50cd2 0x1d8446f892510aa 0x1214400848d087a 0x26fc3ef81fb002a) (w 0x125c24c84450802 0x255a00bc9e10c26 0x38c73a43199402 0xd1e42a89ff0647)) (q (w 0x363a21eca650945 0xf7c4db44458e2a 0x13842e181e7012e 0xf7e3aa864f0fea) (w 0xf7c0528217136d 0x1fd47258ad70eaa 0xf7e24a89e0814b 0xfe4e683a5007d))) (q (q (w 0x16c0048eb71b39 0x2c4404b81250f26 0x27740f3856f0dd2 0xfc2e285d70b7a) (w 0x2b5c32787610b3e 0x4b47d580a50fea 0xfe1ef8e4b0eaa 0x17144608e8b0b79)) (q (w 0x26fc61280fd12c6 0x5430f89cd13ca 0x392c05287330c9e 0x12544f0803f1f56) (w 0x279482889dc807f 0x237c50b885c814b 0x1bd426686a681fb 0x26544cd8a0f12a2)))) (q (q (q (w 0x3f5c0f98c270922 0x3ec07e84a30942 0x1a3405285dd0b7a 0x27944f386cf0f56) (w 0x193c00a89bd139a 0x316a052c03f1f76 0x27fc4a78a17073e 0x280c48d8e64824b)) (q (w 0x13ec4cd899d0276 0x4340f98b5706ca 0x237c47a84a31fae 0x130436d8d6b024a) (w 0x279c4ee85d7002a 0x2fa47dd89bd139a 0xfc2cf80a50d62 0xfe24a89e10c9e))) (w 0x85c137817d1429 0x3ec244859c814b 0x13844ee85c30982 0x10d81c6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1623493642814782324740),(9,25942680000358469157484711801623082073261445586953),(10,4362592281),(11,77682892758559571031859225),(16,130868728892618215167950853),(17,5903647236803349553285),(20,13691822217),(26,108312969625746),(31,77076953920075175331037209),(33,1148550411231617168),(34,812120101421584147896101838865),(37,11693217458680963060908971788123503946587059748889),(38,1040449),(49,824251651749724292),(54,1144037463540572278),(55,285106634689713641373423547692816323289597558510526480),(62,21376970576561074531888863428742697078605505560601),(68,36724304899068945175001638352756875409),(69,631421358132416032390180462738),(70,100059920670745),(71,222654191878160),(77,2804112281281264459785),(78,576510785988558868),(79,703177749821777115434740514833),(82,633898146528836140625825079441),(83,3854120866560344525623500243959833),(98,11693262065616874853042359355658942192346145693712),(101,972895730502123622),(103,1860016884418813971),(112,31435687200606319370510341),(116,14314799515183727394820),(126,176480207118396),(134,38219808106123008595110081005856464921),(135,224307687669805),(142,1563325811126930008525378650599708833852010811703601594393),(153,871548477969045276132028710937),(155,38689980096170375785160729),(156,51509978416033109481407974467386343428),(159,1085478022726099097),(163,855786745818841116),(172,53198971810228306418278551),(188,968378385771503656),(198,120409074008211),(204,130306960736412),(205,12544182331973774352413),(206,869299193499590809),(215,122606016749714),(222,554663635604321151516067135635),(225,2843651298515760301910969929312292756556857369),(229,77380144857950869198864553),(230,49851485795126144171606686325478227984),(232,102815008776220),(233,186923084349508),(235,130869688240410236721250326),(256,871548477452536442068228349969),(261,58492522502551436845083440972464324625),(262,102815948365981),(263,29016581061176261829951504),(265,95668317429913),(283,124836090547531035598839812),(285,11007180828),(286,855786739980402716),(288,567656292637257446815500011034428169166852),(290,2555821320844077509561875821944857),(291,235851553136666),(297,15237474508084322050083),(309,4219248810406530747288944932692101),(315,89464679867871187718971430),(320,102266124640317),(322,186922815791124),(323,130307900006554),(324,118789505959469288377229330),(325,788223404620939427),(341,1013414382313775261),(344,1013412732106678419),(348,7221379649562027008760442112851972),(349,7896030717397790031912),(354,1035951624253268118),(380,42540468476321348239317806291818381464),(390,855784545856659561),(393,3582229337693246820465354735145546333996135838428846313217189520186640857257941827600),(396,107899027756591402088529952),(400,132507057627180),(401,186922815430681),(405,633898146676378560314212753449),(406,130856783429758),(408,13221789829),(410,1603340847884607524),(414,9445881510650145128592),(419,154487222411289),(420,316951037030890312406325977113),(421,3800281507154599682086),(422,292184982136750103632722411561),(433,100067035119783),(435,131957436235947),(439,71938096872088344611627174),(444,77380144857966262831390878),(452,11584834534455804010531),(455,57902698690805768804331778692593152981480363263371580139405105935050627817488),(456,19344621101943065130811408),(458,122105640140007374858846224),(459,97318390276254),(461,132503030833310),(478,4722659250934043246637),(484,14757656497436265562130),(492,463922444504735764),(495,1008842054685884441),(496,11437260579666835849238),(500,176480207077468),(507,855784545655709849),(510,85837312131222542831796244),(513,1540353673946128409),(540,71333117390393272100331653),(542,21269615559050744104914389037461471264),(545,1531274456948473876),(546,316946805605955140175805153312),(547,842268798232952860),(555,8523395679932774949014),(557,1148548759614652502),(567,9408911438765246775392),(568,2080833),(573,140200551833744),(579,968378385771602052),(581,1603338648525840452),(583,9482401142298292789297),(584,114852675738815137290002462),(585,633902378027459208859870273681),(587,15033114649),(589,10872856604),(590,15532644949406639489060),(606,792320313167218020417991319569),(609,12544200349671623917573),(610,242662544862056434120058617881),(612,7708107969702572889072747543986201),(627,69825498636348),(628,1153061707440439382),(629,1427377015293296794768756872795762959843475472),(631,77380144857960215047643281),(632,29232887589131532364319356944669152062439158120489),(634,1049465171914449046),(635,102814336778268),(636,267426484172910318936398544964),(638,2793769),(643,1049460773398061206),(644,999917328266346633),(653,38085074460002242498494494),(654,132507057872940),(655,222658218901580),(660,38000090825421656986538873960277338408330891370521),(662,9866117373255715851506317063739866825275222466576),(663,83567246254121),(664,94294625142589515954200104803511562855958872909357072),(665,1531272257321148436),(667,905312595342401673),(669,4169256928723025199149),(670,8560262138234951237764),(672,77380144857965164930744496),(677,51989713908682455394680964),(679,255041945254910236869049860121),(681,84628054292745779161538582),(690,140200283398310),(693,31132422678500987499855913),(694,9445818464105129156753),(699,96718234826099057001693225),(703,3911101602428839280644),(704,103367511405016790553763859),(706,1603343596663447593),(707,195720653381637),(712,5172611207969499804204537115574424),(721,70125372288515545213771921),(722,318055458698229378802318810305425890917779585531789316),(726,7084410014100092207265),(727,31133418946813199529590806),(733,8191327264457341788313),(736,1144019321196298385),(742,106390194929471083759804445),(749,68008977214819914432618644),(753,67400824456238368865796121),(764,15237433993832704917530),(768,520007953307687208185576295438433829502996),(772,871548477969045275582340005917),(775,1531277205526126612),(779,871548477452536439868466921501),(782,1531272257321148445),(788,15034196124),(790,12618104419557713690646),(802,130307833151629),(803,26599578057755433101402137),(816,881516071388733438319091327001),(818,106393699810843989130215456),(833,94902964506261946789929007),(841,108203214782565496453390406),(842,999917878961954963),(843,77380144848939819975647377),(857,633902378027486201320039497873),(862,33249297426088229165383702),(868,1212453),(895,15237506060223909740586),(901,1603343596932366372),(902,1711438234729144380),(907,107606942240636057716105236),(918,16108069036),(920,3984933617468998950941),(924,2292187135104995111894308496736260),(948,68623687437347062049255885942741614622),(976,1927605518277951538),(984,463918595274416136),(996,125732122559045669837373448),(1011,1265562078732124180),(1023,792320313167218020418461081617),(1025,213857293451268),(1026,3345258796717459880927393157022775789674954756),(1027,216056316706820),(1028,27202085455049552476389380),(1029,218255339962372),(1030,220454363217924),(1031,220459195646028),(1032,129659803073003585993244677),(1033,224852409729028),(1034,164384102629452),(1035,127241951433774327643832325),(1036,316941969976585269987223273497),(1037,3481897),(1038,217706389553168),(1040,213858098855952),(1041,3547417),(1042,11074158632),(1045,3252489),(1049,3350797),(1050,126033542186047456325828627),(1051,215507366297616),(1052,32644576090710052696334368),(1053,220455168622608),(1054,11007139993),(1055,224853215133712),(1056,126034132481866612198375459),(1057,128451984121095870547787811),(1058,124825206662251983023669283),(1059,15385007946422381330458),(1061,14646840908510499323908),(1062,115457138711701983852896303),(1064,12482699315),(1067,3449113),(1069,8892371093251708797097),(1070,208915800137788),(1072,1058441031329284259),(1074,3350811),(1079,3547421),(1081,51676294157459448710409509743437750292),(1084,2580791),(1085,15385080012813586153514),(1086,15680227917992938979370),(1087,1878065922376876082),(1088,1896080320886358066),(1089,3252517),(1090,3763460089244863840260),(1093,968374536876777616),(1094,8377209640306557322756713955655735),(1098,3449129),(1099,1004422576154566802),(1101,3547433),(1102,3219755),(1105,3350827),(1107,3416365),(1109,3121453),(1110,3547437),(1113,93696436957031684236566569),(1114,1945619916787433522),(1117,3449143),(1120,3547447),(1122,3383611),(1123,3416379),(1126,3547451),(1127,3219773),(1130,3350845),(1131,8892235962721959706782),(1132,3350847),(1133,1540282755446136857),(1139,3547457),(1140,2761031),(1143,3252551),(1148,257519336712206529777726160904),(1149,3514697),(1151,131403519107230),(1152,33854018603831622046941230),(1153,217710416576588),(1155,3481959),(1156,224307486343244),(1157,3481969),(1161,3318097),(1165,3449173),(1167,38689611120749906065858585),(1169,3383639),(1171,1148550411701772486),(1172,3514711),(1175,3006801),(1176,216061149134924),(1177,132507057733676),(1178,67405547480326508163293320),(1182,7121285482900595490973),(1187,3514721),(1188,8376927352197266237892986669252612),(1191,3416421),(1192,3449189),(1193,3121509),(1196,3383655),(1198,3449191),(1199,1860051524471373874),(1202,4722938502151640817705),(1203,93696104703966974746763283),(1204,72845197015620544632070284),(1205,1148520721598988442),(1208,7121285486199130292377),(1217,3800425643784695857172),(1219,940868585332049364775074144286),(1221,31739111645767935249352579615189770380),(1222,117659959255191),(1224,1148547113166889158),(1225,11437553315291949621286),(1227,572019281995989030),(1228,89463204128345290954842120),(1233,3383679),(1234,8855234388183685071007),(1246,1966189),(1248,107600891978832145730568290),(1249,824246153520513171),(1253,1603340847884378153),(1256,7896044164967907401751),(1259,767558489734897463723427012627),(1260,86321126219820),(1265,1603389776487841895),(1269,871548476862213607912668135453),(1270,6937351635686232000508412083757078),(1271,6937351636592926365221033232228383),(1272,108203030288100962167349295),(1273,103366736637259346346434585),(1275,11342749842),(1276,71333670855769177309012108),(1277,77380144857964064948953233),(1278,3911115109376611991556),(1279,3416405),(1281,3481957),(1282,3166831054731258442075770483596567635896172548),(1283,16624242828372074685399044),(1284,47189459978138878384724701075998933008),(1285,486445390443913254),(1286,94569275629715),(1287,3383607),(1288,2941285),(1289,4058770141604397555753),(1291,3416445),(1292,3121473),(1294,97019691495217125602263052),(1297,71335257271255916770336908),(1298,3514709),(1299,8892375571561427706001),(1300,126456052408487),(1301,8892235962171398496401),(1302,106390194929471083826642973),(1303,487303957775044286251988678992109318160400),(1305,208922041385068),(1306,21762362033678585266511876),(1307,1860051523867394098),(1309,208915799744541),(1310,3121467),(1311,38689980100672875565383730),(1312,63477776684808270942304339710398103639),(1313,3449175),(1314,3137879),(1316,1044962120432017577),(1317,3137847),(1318,7748454942596602562964509944701046),(1319,534854781218009700555769921681),(1321,100065961246871),(1324,11585253370320728318002),(1325,106390194929471083826913309),(1326,2596462901704873439102631173144624),(1327,3121521),(1328,38689205319407381657387040),(1329,4722852922212842242084),(1331,38689020721344661034500128),(1332,1040449173949014168),(1334,3911115109377417396240),(1335,61147084234342491280401618561539637278),(1336,115457138711701986000461879),(1338,2596462901704283071225881262800928),(1339,77380144857964063808299177),(1340,119310501748822),(1341,31434580337416751982870540),(1342,119310501748832),(1343,96718788228421267281387537),(1344,195720318345289),(1345,869289847181066376),(1347,1531271706625384468),(1348,140200686084250),(1349,11611218068),(1350,106114751733918),(1351,869295345141883030),(1352,100616119697552),(1353,12819243169),(1355,4390811535483408515092),(1356,106115691405456),(1357,53199119402195294268555396),(1358,100616656674966),(1359,1044941228033253512),(1360,871548476862218111511825719321),(1361,38689610994630423795236876),(1362,102815746965567),(1363,93695551328666912121233430),(1364,208915799703597),(1366,732891938021731965830582026265),(1367,140200014766230),(1369,84628054252205136379322373),(1370,105014837387408),(1371,8892375574860164022408),(1372,1062952328209211555),(1373,1148518521636069520),(1374,106115422937238),(1375,12987016787981637386272),(1376,1044931881915932808),(1377,140200686117008),(1380,140200283398294),(1382,12550676639),(1383,14093889002891899494462),(1385,6383334649109794660488),(1386,6383339154360031658129),(1387,1153061707440644286),(1388,140200551866512),(1390,11584848045254686203930),(1392,999917328266346598),(1394,8560149534498828394632),(1395,102816619421853),(1397,11437553315291949621270),(1398,3121493),(1399,316945294448680622989116833824),(1400,38689020721344111211577376),(1401,1076487866035806344),(1403,8376952117345945426060427621818395),(1404,1531278305306116116),(1405,12618104422856315822102),(1409,128107467563177),(1410,911162558709718157058575302673),(1411,111225344855152483302383633),(1413,1040449724912951449),(1414,77380661380308376332140718),(1415,132504104607902),(1416,132503030800542),(1417,3121463),(1419,824254399589310608),(1421,1085496718383702214),(1422,999917878961758361),(1423,97318457319582),(1424,38083487868852574695440400),(1425,106115422937242),(1428,32644797411105990808772644),(1430,38689611017154469984395312),(1432,93695551328666912121307177),(1433,118209782268057),(1435,3514649),(1436,128655344099495),(1437,93696104717478324525719593),(1438,8707786537483153735837),(1439,11275149415),(1440,8052849504587070771455789512204306),(1441,104465886945443),(1443,8117436673482216865932),(1444,3578997143861528338457),(1445,84627500849882925092773908),(1446,12281438247),(1447,118210252169369),(1448,1531277205794529300),(1449,55312710142889826166841364),(1450,15385052980216275869701),(1451,3763523139640452431888),(1452,1531277204519100436),(1455,2924841),(1456,792320313167227029817275949081),(1458,118209782268051),(1459,871543943390394556651951104032),(1461,12281438231),(1462,127006345191593),(1463,1053944579265757355),(1465,185270796533776),(1466,33852911664062715025145872),(1467,1715930838636183620),(1468,106114751766686),(1469,1612345297286537254),(1470,93694961032856553415655449),(1472,316946806196426608513775009840),(1473,38689795678274731679121456),(1475,4722762844720790216729),(1476,3984911099470996275220),(1477,1022593785159866996892843524169),(1478,16624427273292065200537604),(1479,1531277205526167572),(1481,8523364146487770816665),(1482,3984965144864071508004),(1483,576514084456333332),(1484,141295700803680),(1487,1711437683899203613),(1488,109961968525449),(1489,693273020434127523765565939720),(1491,8560194570494699421849),(1492,693273021577830176428195479560),(1494,14093884494344469856318),(1496,103367511445551387431854150),(1497,1148550411634417830),(1498,8560194570494699421841),(1499,1085478022457639057),(1500,132506654728361),(1501,8117409653533988520083),(1502,842268249215500451),(1503,6899875012220888047756),(1504,131403183644834),(1505,195719982325801),(1507,12618469227620272365590),(1508,7969961814378463568008),(1509,93698798140271469724581929),(1510,8892235967669762031774),(1511,106115691372688),(1512,8560284664479895593158),(1513,995415928669397190),(1514,1153027618217582729),(1515,77380144830936419401334960),(1516,104465886994601),(1517,6752228991040648011912),(1518,3984911099471331819540),(1519,1531274456679522324),(1520,999917878961709203),(1521,1603338647518871573),(1522,12550750271),(1523,972864941223780499),(1524,1040455223880638665),(1526,121510666272797),(1527,77380661380308376802107568),(1528,1153027619291398207),(1530,463042169349179571497212215443),(1531,121510733267131),(1532,72845197092188885391384712),(1533,881516070503195146088406614037),(1534,132506788896870),(1535,38387305910397901178519568),(1536,8670825501387631329426),(1537,7969898756287098986644),(1538,8191327264457341984921),(1539,4722780862419378339860),(1541,995408229403304106),(1542,118210252169375),(1544,104466155413667),(1545,93697912912762798707499058),(1546,118210252169363),(1547,732891939128536614101445804040),(1548,12101460469257546833928),(1549,779215655408902277),(1551,62870636594532526574338181),(1552,732891937394538162075562434568),(1553,1071984270166909129),(1554,1612349146650828841),(1555,1765446791144415257),(1556,1148548761762881719),(1557,911162558709718157057434427433),(1558,93998336303003415255498774),(1559,16624242828369326241873924),(1560,146090526637718666236546646020),(1561,767561209928672056132652630020),(1562,9933307944),(1563,124825391197256061586694185),(1566,32038231518424479794610180),(1567,274854729019146898384798203934),(1569,1603343594650181668),(1570,10872922261),(1571,316951037621046507327889727529),(1572,1531274456746631187),(1573,742796666782169733297973993489),(1574,8818030112621461872681),(1575,732891937394475107832152924165),(1576,124825391170226766032961571),(1577,46524764840704485379734106967715774468),(1579,693275741697817789794676277265),(1580,38387305919409498479771664),(1582,111225898279995991730429997),(1584,1612345296145539113),(1585,3763460089245669244944),(1586,14093889002892973367358),(1587,224307486400605),(1588,13422633063),(1589,89620667891861),(1590,1035928530884771990),(1591,1531277205123080217),(1593,2393542236974530709957986289352712),(1594,963857191877664917),(1595,963870936712544405),(1596,1080995318115123374),(1597,13134568226422138445865),(1598,1603338648525545477),(1599,185269991129092),(1600,255028041021438563209288261648),(1602,33853834064321745101848592),(1603,66497303381925219215286418),(1604,8377209640306557322774308088111186),(1606,94902890714777103984992275),(1607,8191345279406278180960),(1608,100616455266451),(1609,17047404663),(1610,519997982231509345931538905589624137261076),(1611,111225898343048035982704688),(1612,1531277205727543316),(1613,14093889002892973367390),(1614,102815678955548),(1615,14094172730220193169518),(1616,1153054008711504032),(1617,11611086981),(1618,104465886814355),(1619,14500744185532438495268),(1621,124826313813715363379527727),(1622,115457138711701987275530287),(1623,576514083516809257),(1624,115457138711701986201788447),(1625,14093889002893308338207),(1626,1860056471602683930),(1627,1531276106215915540),(1630,118789506040538483340754964),(1631,1531272257254039572),(1632,106390195064580722116984864),(1636,1603340847951454243),(1637,1765480877145907216),(1638,1153027620230922289),(1640,408383371633673369426913821555890445221892),(1641,693273020434064475570141560849),(1643,732891937394493123879929782280),(1645,945851177082421079851427061822),(1646,1783461189653897241),(1647,4103511359879034376755541690397597659153285136),(1648,218257017954308),(1649,140200686051494),(1650,32039854976013205904728068),(1651,93696104717478324525588505),(1654,3501368096495293340445253474417172755804995588),(1655,89464347826477860678557704),(1657,89464347826477860678475781),(1660,125731532119093731555180552),(1661,6287839149721668752245907385352196),(1662,732891937394538163725098360867),(1663,584366035965796955240942272669),(1664,59485244981182859578353124869625102340),(1665,911162558709718157054817083409),(1666,208915800137805),(1668,140200686051478),(1669,7932969250889076678816),(1670,115457138711701987275923518),(1671,693275741697817797491660365832),(1673,4722852922212842283044),(1675,94905362578485730380955674),(1676,115457138711701987074203703),(1677,1071984270166646947),(1678,8892402627246401446051),(1681,445905846233350148),(1682,12752183335),(1683,1153061708514549982),(1684,1603340848153296964),(1685,38689795660251536606855188),(1686,693273020434028447872634224648),(1687,208915799695389),(1688,89464606297072073175277604),(1689,1878065922376687635),(1690,1878065921302945827),(1691,14462751817976563679278),(1692,11031657420266587078702),(1693,106390194929469984315006999),(1694,10404368996933625372690),(1695,1153061705292816544),(1696,8117346603139205333137),(1697,1603340298195673129),(1698,1715922041469288516),(1699,1715922041469173780),(1700,229256765079612),(1701,1783460091014864912),(1702,316951037621258178709802115113),(1703,1531277205123047444),(1704,1896074823730921540),(1707,316951037030890310756991311897),(1708,106398091230327483512053785),(1709,12987016787980630335513),(1710,703177749821822150881258446868),(1711,1585329197751148561),(1712,4722852924960278781972),(1713,8523368657784315240595),(1714,28412966773666577981521945),(1715,38689795660247137687805993),(1717,576510785988624444),(1718,743164314844209212),(1719,977381735259152537),(1720,3984965144865950695484),(1721,107606942218111462241017897),(1722,103064173001319434529439752),(1724,8560329690579020873893),(1725,1603338648525578281),(1726,1153054008711422112),(1727,1115653860228999157785186401443844),(1728,4722762837024208822297),(1729,14093889002892771991639),(1730,576522879609831460),(1731,4722834911110988406825),(1732,9445818439365110898848),(1733,2892057),(1734,38689795687284131567730736),(1735,316945294448680621889336770592),(1736,4169428062209994760233),(1737,26295833830209098598187012),(1738,1058448727910678691),(1739,1148544910854660240),(1740,1040437629076840592),(1743,819743653069250706),(1745,7969930299079226622021),(1746,128654404575399),(1747,104466155282579),(1748,12482781245),(1749,72846488485888830138253452),(1750,886396504000045374724523704324),(1751,633902376219525147458331271326),(1752,1697253593662961655824),(1753,508942496181887008),(1754,792320314347832161333569576991),(1755,1715936335791538226),(1756,572019281995726896),(1757,693275741660924309344107044884),(1758,19608019702233996458672799008914849812),(1759,26599393590314694261022742),(1760,32644834493765666227241028),(1762,1153027618821636241),(1763,1153027618821611665),(1765,38689205319405180754853917),(1766,10268876828),(1767,111225898279995991730290733),(1768,767547911855336759653988171780),(1769,103370499912668569821437974),(1772,1540300898059345990),(1773,534854781217969167059612000392),(1774,22971287808256118655918084),(1775,7121204404911619604625),(1776,14832672900),(1777,2892087),(1778,7969961822626277163157),(1779,96718788228421268019740717),(1781,7221072671868525058069826462613602),(1784,316951037621262706499624878118),(1787,106390194929471083826618393),(1788,1044943426788049029),(1790,4021795573819674705936),(1791,38387564236874176417480720),(1793,1711437684973338684),(1794,2596428236361126799462843017461789),(1795,463918595274227732),(1796,32040113316027771239383056),(1797,1004420376862843026),(1798,792320314347832161333569462289),(1799,106115624206369),(1801,973114566983012863045458378756),(1803,216056316764181),(1805,693274532772056730207464398870),(1806,855786745819766828),(1809,12987084341976450203673),(1810,1585320401457127449),(1811,118761684787223),(1812,65289927250954462520598674),(1814,208913719369788),(1816,25502416973),(1820,12544200346372753563653),(1821,1044928033289469991),(1822,11342610476),(1824,84630747620963331917119496),(1825,229255422902332),(1828,1153061708514517151),(1829,1148550412104376535),(1830,106114550341789),(1832,1085496718383702182),(1833,8892375584755768672420),(1834,1085496718316462281),(1835,108203214755541699262816303),(1836,972864940955304072),(1837,51509349559822499632578216524083494916),(1838,1711438233252364317),(1839,8523265057399088947353),(1840,792726454156722215),(1841,6494015113553259995281),(1842,107606942218118059310743572),(1845,94902964501753399024525338),(1846,105015105847459),(1848,97318457319579),(1849,1044928033423917201),(1851,208915800006716),(1853,972865490711134341),(1854,127005875265686),(1856,119686976898087566174306320),(1857,117658147291287),(1858,427409607925309256478187207586675196837904),(1859,11611185298),(1862,8560194570494699405465),(1863,869295345074593936),(1864,13208400243661858463782),(1865,11437553315291882373142),(1866,1715941284600668198),(1867,229256764817453),(1868,115153431089379335219609608),(1869,1085496718316232877),(1870,1612358493171146790),(1871,124826313813703816762564663),(1872,1603343596999467044),(1874,195720653889572),(1875,1153061708514181295),(1876,140203907358895),(1877,1153027620029784240),(1878,196270074069052),(1879,224307687800922),(1881,869299193499730077),(1882,576522881623097380),(1883,15906414724),(1884,71637415038276216533614724),(1885,1720444883154165822),(1887,35666890770368058398023705),(1889,115457138711690440658608183),(1890,572010484828938265),(1893,11007180953),(1894,824228558381310000),(1895,8560194582591138570249),(1896,127005875314838),(1897,1044931881915957381),(1898,140200014897321),(1899,77076917049169904617586839),(1900,316945294633251656413246365721),(1901,4722852928260760215612),(1902,32039854976019254023962628),(1903,34156139337722495504719897),(1904,2924887),(1905,3984893084521254330393),(1906,1544799549951459378),(1907,12282282143),(1908,1603338648525807652),(1911,871548476862218111511356252177),(1912,999917328065290387),(1913,4523294292652128203156230259589152),(1914,210565067145261),(1915,1071984270166532259),(1916,14056995514745554264126),(1917,1715933587683483684),(1919,8560158537849054044293),(1920,963874786144116888),(1921,7896075762741926092952),(1923,968380035039084688),(1924,13245338775502333993022),(1925,106115422937254),(1926,8560194579840548241553),(1927,14020034462157290307644),(1928,963875335832797335),(1929,129205167038618),(1930,900812295256481924),(1932,7969682547216201883684),(1933,1144036915731415198),(1934,104466155430061),(1935,1540287703718486089),(1938,89464680079549716725309476),(1939,126455314186407),(1942,1711438233655009309),(1943,572019281995726884),(1944,38387564232380474274054192),(1945,140203907358880),(1946,402911603534287470364420850797956930076676),(1951,13208440776058034642985),(1952,120409275457693),(1953,303125),(1954,229256765210716),(1955,3984965144865950736444),(1956,3837337146880715882541),(1957,13208332675371313324073),(1958,693275741697817789794676293649),(1959,14093889002893308837935),(1960,4722636725238586744844),(1961,1531277205526052884),(1962,94902964506261946588569626),(1963,869297544165146778),(1964,140200686084266),(1965,1603343596730744868),(1966,11806353092076257083421),(1969,1071983719270121638),(1970,187475323355228),(1971,60453338393663073563123860),(1972,4722875440210979209289),(1973,11437427216151650689062),(1974,11007107205),(1975,436900846807556125),(1976,127006345191587),(1977,1711438234728759341),(1978,130870057148278909912268808),(1980,14020102018899137495069),(1986,13422501913),(1987,1603346895869419561),(1988,13134590746619298521124),(1990,4169450602749931757588),(1991,1040449724912951465),(1992,61963942288379895728021637),(1993,4722875442959758278729),(1995,1148550411701772454),(1997,819750800968704165),(1998,693273020692386448246155976712),(1999,208914793111612),(2000,1035949974583173320),(2002,9445881516149850955920),(2003,1148550411634417862),(2004,77380661380311127124738249),(2005,1148550411634614487),(2006,84630304899105562887897096),(2007,32154463441854623898315459030581878920089226690576),(2010,15436791927),(2012,1148547113099509926),(2013,16107184193),(2014,9408924972108949561510),(2015,15385052985167501140004),(2016,968378385771544708),(2019,905319193217540233),(2020,2875661),(2021,1148536114761810064),(2022,1044962120432017571),(2023,9445818464107210014865),(2024,89070979195029),(2025,5977452229146098933896),(2027,792320314938127971692275228719),(2028,65289927142860925175013524),(2029,7969961797884983795848),(2030,1153061708313092311),(2031,106114550341785),(2032,1040435979809341572),(2034,140200014766233),(2037,842259452048605331),(2038,8560226109437932511365),(2041,6899802945829347680396),(2043,63473233261631437767684383914425270348),(2045,4722875438011553226781),(2046,6383334649110935617672),(2048,10872889493),(2049,209464213692489),(2050,900812295524974729),(2056,1787951594537631748),(2060,29015916919841163728584713),(2063,1035932380450709672),(2066,38689020824939547897372701),(2067,314470321470447076363901190160),(2069,6235706646178032681105),(2072,972878135094853780),(2073,972895729294188692),(2075,117656267792444),(2076,970648358311206203257147424790),(2077,972878135094829192),(2080,100059920670761),(2081,105565330546729),(2082,105565331456057),(2084,981887534513750162),(2086,63473233261631437804505800172007309328),(2087,8560262138234951475336),(2097,11007107100),(2101,1343509),(2102,90170826367122),(2104,115457138711701986202050622),(2106,972895729294188646),(2107,106390195001530327132381216),(2109,1860051523867131923),(2113,7969754636150751002769),(2114,1085498366510047334),(2115,100066832949305),(2116,126034095777554940245123108),(2117,174279707279436),(2121,102815948316821),(2122,8892154895179686641800),(2125,591806674035683027318484590732),(2126,90675745743992145096056868),(2131,7969961801734012739720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2264135 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fc4ac86d30d6d 0x36fc5db88530f2e 0x134c07d83ed0aa6 0x4342ee85b90b7a) (w 0x2794346873315ae 0x2944db861f1f56 0x349c72587551f4a 0x37f2086c7f50c9e)) (q (w 0x35743dc83770a72 0x21bc50b849f034a 0x258c4ad85ed11ce 0x541c786b70a4e) (w 0x187c07181fb0d1a 0x332450241258da6 0x131c266886f12a2 0x1ee454b89a11336))) (q (q (w 0x1c7c189417d8c3e 0x2724743817d0e12 0x5f63cc861f13a6 0x5f41be83191785) (w 0x2edc4df86d3024a 0xfb454980b5015e 0x1a2434089dd09a6 0x175c34a85b90b7a)) (q (w 0x7ec071810d0b8a 0x2642ba80a5136e 0x27944e98fa50d1a 0x193c6938fab002a) (w 0x11cc72587550e66 0xf7c01f87f515ae 0x239c4cd84c8807f 0x43600a895712a2)))) (q (q (q (w 0x285c42b8e1b0f75 0x5425188df11c2 0x208c7d683cc824b 0xdec2488a351342) (w 0x5f600a84a10aee 0x5f446f8a171f3d 0x2a0409281f3040a 0x1a9c2668ea104a2)) (q (w 0x496367868d021a 0xf3413082391889 0xdec4db8cdd1106 0x12842bb81fb070a) (w 0x1eec4d088e70946 0x16f407d81250b1a 0x277412884cd0bba 0x1b3c5408ea10d4e))) (q (q (w 0x26f432780150d1a 0xfc7dd89e7021a 0x21745768660824b 0x1b6c6b586a70f36) (w 0x2fa44ee85d70982 0x279c086812513ca 0x193c01f8fbb137a 0x128c50c87ba821b)) (q (w 0x26f44f082090c22 0x434092cfbb002a 0x2b64753403f807e 0xa0c613410d812e) (w 0x23044ff828907c2 0x24ac49283c30782 0x5446d8d651b7a 0x1eb408385cb0af2))))) (q (q (q (q (w 0x1d540528ad882fb 0x1fd469387d50fb2 0x85e39087b8840b 0xbe424f86030726) (w 0x2a9c14189bf19ba 0x4b40be80e51016 0x89c04980990ec2 0x239c3fa8653021a)) (q (w 0x24ac46083e1142e 0xf0c14488b1020e 0x15e446d892513fe 0x8143178d650782) (w 0x13432f824513a6 0x542e58647136e 0x3d8a0bec03f13be 0x9864f287511766))) (q (q (w 0x23041f0827302fa 0x81431788db1256 0x91408389b713a6 0x197c00a804d0c8e) (w 0x5f601f89df0b96 0x182c13d8ced0d71 0xc8c5ef8bc31b26 0x27fc4a78d3516aa)) (q (w 0x237446f88c512b2 0x1b4c34685cb0af2 0x364a102c1050202 0x9be67782d104f6) (w 0x20246c982f70819 0x224c46289491a6a 0x182c266826f1122 0x15e45ef8a870a66)))) (q (q (q (w 0x41408086d30b96 0x226c679826e820b 0x7ec09a81051242 0x1b4c00a8205093e) (w 0x2424740887a820b 0x202c30587af19da 0x2f7c2998bc31026 0x34d46998b5509e2)) (q (w 0x239c46689ff129e 0x36f4495892503e6 0xcac0828dbf15f6 0x274c27789bf0da6) (w 0x1fd400a87d708e6 0x15d404c85cb0af2 0x3ed40be89cd0086 0xf644ee864d0d1a))) (q (q (w 0xfc4ef89e50c5e 0x1d3c3e9807c820b 0x172c2bc864d020a 0x10c048809313be) (w 0x1f601f817d139a 0xf140a880130349 0x1c7c51b882310de 0x2e2448b89210e42)) (q (w 0x274c0fd861f0646 0x1f640528473136e 0x15e43fa807d1a4e 0x24c04c89df0b96) (w 0x3ed40be89cd0086 0x4e4f2868d007e 0x1d84026811d08dd 0x277c2e585790cbe)))))) (q (q (q (q (q (w 0x1f602180910126 0x1b3436989fb137d 0x180c7a389dc820b 0x272417c84ef0e42) (w 0x24c3fa82bb137e 0x4c4137411d844e 0x238449188950b56 0x3204168413591ba)) (q (w 0x24ac492889b1a6a 0x7cc09d812f15f6 0x4741958135093e 0x1f4c23989d3020a) (w 0x4b4317864d00fa 0x172c2bc87f5002a 0x10c2ba809913be 0xfc7da817d139a))) (q (q (w 0x38c4db80e513ca 0x38c4db84930026 0x10c04987f50026 0x3d52009c17d139a) (w 0x14a4298816b118e 0x26dc24d852d036e 0x182c30f861b04b6 0x26fc5c489c90c06)) (q (w 0xdc405d839b0162 0x27ec26982730e12 0x1b0c68d87890f22 0x1d8400a804d124e) (w 0xfc4ef85cb0af2 0x10c2ba80910132 0x11cc4e987d50c5e 0x1fd400987510fae)))) (q (q (q (w 0x248203ec17d139a 0xa1402382731eea 0x137c4ee832b0d96 0x1b3437286e3137e) (w 0x15d401f89df00fa 0x19340be89cd0086 0x1fd400987510faa 0x14a4453880480fb)) (q (w 0x1ee4296860b0c36 0x13944e4806f04b6 0x1c241b8839b137e 0x27ec26984df04e6) (w 0x249c36187890f22 0xfc4ef85cb0af2 0x10c2ba80910132 0x11cc4e987d50c5e))) (q (q (w 0x1fd400987510fae 0x394071817d139a 0x13f42ca406f80fa 0x11c301827305a2) (w 0x164419586cb0982 0x1b8c08e84df13ba 0x26dc113806f0d9a 0x1f54326807d01c6)) (q (w 0x10c2ba80130ea2 0x15e42e5817d139a 0x1fd401f812d13be 0x176c4c5401387be) (w 0x1284113807b06e2 0x3f484982ab15b2 0x14ec12289c913a6 0x197c00a804d139a))))) (q (q (q (q (w 0x1be4db803f13be 0x15dc1c282bb1391 0x21744d088e70942 0x172c48f89b700de) (w 0x279c4ef89bd0af2 0xfc00a812d1f76 0x4e00981250026 0x13a201fc6db1a55)) (q (w 0x1f9c0a4406f8fea 0x277401c85d70982 0x7ec071861f05be 0xfb44db8825176e) (w 0x349c05280fb0242 0x277c3278fab058a 0xecc3fa8ed500de 0x3ae2037c9bf0086))) (q (q (w 0x16c34b86e904da 0x1f61d9809111ae 0x2e2c0a088f309f5 0x135436884c116a6) (w 0x1ea4271807d13ba 0x172c2bc859f0d62 0x279414a86b2814b 0x2442ba806f014a)) (q (w 0x26fc76a87f50086 0x250a021c08d0802 0x1f643178e251a92 0x10c4f087f10c22) (w 0x1e7c341406f8026 0x2654462859709d6 0x3f63db899b1236 0x2962082c5eb1f41)))) (q (q (q (w 0x134c35f80d70f32 0x1f44fb827307da 0x36408288d7176e 0x19a4062855101fa) (w 0x251c39984a51892 0x23144ac88e71236 0x26844cd899f0faa 0x29843db862f132a)) (q (w 0x4b4037847313a6 0x82424b8761002a 0x10c4f087f10c22 0x1a347e580910132) (w 0x26fc76a885b13ca 0x1be009808d0802 0x158a03ec7211db5 0x19a426384cd18fe))) (q (q (w 0x1c244a38c51093a 0x266c4cf80c31392 0x9a4139878d132a 0x15cc3db825113ee) (w 0x139446b8bb70dd2 0x1f443e789d3020a 0x5c4db817908e6 0x2441d989e500de)) (q (w 0x4b47e5885b0132 0x1d8404689bf1daa 0x184410484970802 0x4c02189e10fe2) (w 0x18bc7da8ebe80df 0x26fc04687d916da 0x154405240c58802 0x251c3a8866913ca))))))) (q (q (q (q (q (q (w 0x1edc317899f0faa 0x3b54062847b14c2 0x82424b808d137e 0x10c4f087f10c22) (w 0x4c200806f13be 0x130431c8b74814b 0x19a41ba8383098e 0x251c25285951c4a)) (q (w 0x266c4cf88e71236 0x272439087bb1342 0x29400b89b70576 0x1fc403789df0af2) (w 0x125c4f082090c22 0x5409687610086 0x5e009808d0802 0x4841f68ad51391))) (q (q (w 0x1d6c1628c5d0e0a 0x279c4df86b10d9e 0x162433040438e66 0x246c6958d6b1ae2) (w 0x130442e899b12a2 0x2774037c5d70db6 0x242c02189e517d2 0x2b5c3ea885d133a)) (q (w 0x5c4f389bd1f76 0x10044df8ed51f96 0x10e3278013011a 0x36341b88439091d) (w 0x1d6c63c826d0e0a 0x2db42438733061a 0x279c7dd8ed508b6 0x1cf45b940a593be)))) (q (q (q (w 0x31743b8856103e6 0x272424784c71b66 0x1a343678ad30d4e 0x16f434a89e507da) (w 0x242c2ee8f8f00b6 0x266c4ce89dd12a2 0x10c052885d00de 0x277c7e5864f0132)) (q (w 0x26fc76a8015009a 0x26f47dd808d0802 0x197c009801713ce 0x1cf40f981c28087) (w 0x274c3678d8d1b66 0x545b6814713ca 0xaec4e48385137e 0x3eec2bc891f136e))) (q (q (w 0x167c04685cb137a 0x279c09684010086 0x20c2037c013002e 0x13340e6840919c2) (w 0x12c543853305d6 0x4f446288ad1236 0x26544d0899b03e6 0x274c04c885d1b66)) (q (w 0xe14037847308f6 0x247c4db82bb1392 0x10c2cf85790b96 0x2342008015025a) (w 0x5c4f389bd1f76 0x3ed474840438026 0xa541f689e509ea 0x16c16f82e704e6))))) (q (q (q (q (w 0x27243ec826908f6 0xe14317876713ba 0x389455f8b6706e2 0x25644738947094a) (w 0x3c3c4ca89a1133e 0x278440082090c22 0x26f44f38043092e 0x2344df80171f76)) (q (w 0x5424280130802 0x53a009c04d13d2 0x16f200bd08910aa 0x10b464e40438caa) (w 0x4c217842313a6 0x180c10480168097 0x3fac0de89e101f6 0x4b41288e870562))) (q (q (w 0x11c2eb9093090a 0x11cc053823c802f 0x23a42b1406f879e 0x1aec334871f09ae) (w 0x253c48389470d52 0x1b4c45c88bd117e 0x1eac13e8aa70d1a 0x27743b08bb313ca)) (q (w 0xe2c1f484a6814b 0x1fc405289e7137a 0x180c1b180990412 0x2b644f0849701f6) (w 0xac47f581bd0836 0x3a1c00b81831b4e 0x12c4df83cd04a2 0x424c00a812d0b3e)))) (q (q (q (w 0x108c4e9806f139a 0x10bc21689b71392 0x4a200ac4850026 0x60c6d380d708ee) (w 0x1bc00a83cd1d0e 0x26dc4e489d32126 0x4b4217842d0846 0x235c39540158026)) (q (w 0xa4423c83f8802f 0x288c03d80968097 0x36a4239814680df 0x54200808d085e) (w 0x4e02689e90026 0x53a00ac4c71c11 0x29612b84f3171a 0x3d72053c2951f79))) (q (q (w 0x1fc421b8f2d1432 0x10fc1ba8de6818b 0x4760e38f9c81fb 0x1b61168fdf00d9) (w 0xa044e38427139d 0x4a65af86ae824b 0xdf412d87211332 0xe0413b412f8dbe)) (q (w 0x169c0858c62826b 0x3b40b0413b8b56 0x1cba0a0c111027b 0x3e5a0a3c5210a4a) (w 0xd4c3e2414f8dca 0x36ea0bcc44f0812 0x2edc23d417d81c6 0xc0c7ab41b787e2)))))) (q (q (q (q (q (w 0x24f419f41bd9c9a 0x7c44c341c38612 0x1fbc72e84a10946 0x7ce39a8692839b) (w 0x1f1a0fdc7211a25 0x816228840b039e 0x93a104c45f1e39 0x15cc3c842278622)) (q (w 0x9be38787b2847b 0x9de38e84310f75 0x1ee213dcb770f65 0x233c21942819b6e) (w 0xa264a98bc28507 0x27fc6a780e50481 0x24ac49288371182 0x236c22a8453040e))) (q (q (w 0x15e41a481071032 0x90630887a70c6e 0x5f2155c0d3082d 0x2514099417d868e) (w 0xac60f284168267 0x43656c810d0fb2 0xaee45a88c107cd 0x130a162c6d91559)) (q (w 0x1f8c12042f781ca 0x7a449a81268483 0x38c512859c824f 0xbe630f87b3133e) (w 0xaee346827d0575 0x1c8c19785350d5d 0xc4672188b8861b 0xc4e0a980d11b3d)))) (q (q (q (w 0x3de453689870ffd 0xcd218cc70d1cba 0x3ab2195cb7b1422 0x3bd475d43478e42) (w 0x5bc61843498fc6 0xd96205840902da 0x12e4258822b1531 0xd1e1a38bc286f7)) (q (w 0xe3e30c87ed04ed 0x16fa1c9c469169d 0x151c268439f822a 0x17fc44b402f805e) (w 0x17437382e2874b 0x19a405582d287b3 0x22121efc2070082 0x4062d585a70202))) (q (q (w 0xfa638a86db0d4d 0x1ed21fccd3905f5 0x2aea21cc40b147a 0xfa2227c28d1cc6) (w 0x174c7a4445192a2 0x340898c6c88b7 0x12260768bda88df 0x148408280170685)) (q (w 0x30040c781af061e 0x2d0c60a8b23082a 0x303454684af0462 0x4ca00bc3f31116) (w 0x119c54641059236 0x202a099c4b90966 0x184c55041af899a 0x9d41768844891b))))) (q (q (q (q (w 0x5b4205448f8d22 0x124e1d084b08923 0x69224ace8720d9 0x7bc0a5449783f2) (w 0x5bc06741ef8206 0x12662138f72819f 0x18543348207107d 0x18cc31d8c3f1202)) (q (w 0x302251c74712ea 0x114c6554027804e 0x130e38e8c2a894f 0xcfa264c6070f65) (w 0x39340de83030352 0x6f61da8a988353 0x124a268c4b30972 0x13441128e4d1532))) (q (q (w 0x13a650783ea8927 0x12e425983a91531 0x13be2f08bc889d7 0x56e7ef815b151d) (w 0x1dc2278c99f0f65 0x13ce2af838d871a 0x46c2778a8f1fbd 0x172401f44f580ba)) (q (w 0x13ee4a9885c807f 0x10ca069c0d30749 0x81c33443a591a2 0x13f60238c16840f) (w 0x110a1d2c80b0749 0x1fb47c945298c16 0x1ac4270452d8ba6 0x14c635886ea89c3)))) (q (q (q (w 0x138a29ac6b10ebd 0x1d444f244e38d62 0x14ee36089e48a73 0x27922a3c6c713c9) (w 0x1b144f245538d86 0x176e36589e48b23 0x1d6a152c6b10549 0x1ac415046078d62)) (q (w 0xa8e35882a28543 0x279230ac6b11451 0x1ac437646478dc6 0x19a637389e48cab) (w 0x279214ac29513c9 0x1d5c4f246838e9a 0x1a563ac89e48d27 0x2792359c75313c9))) (q (q (w 0xa6c4f244dd89ba 0xa3e14789e48537 0x2792149c29313c9 0xa644f2429d853a) (w 0x1ad652489e48533 0x279235bcbef13c9 0x26444f246bf9772 0x1b0e68d89e48d83)) (q (w 0x2792362cd1d13c9 0x36644f246c79ac6 0x1b5e64489e48d97 0x2792370ce4913c9) (w 0x39544f246e39ca2 0x1b9e61189e48dcb 0x2792375cb0d13c9 0x29344f246ed9616)))))))) (q (q (q (q (q (q (q (w 0x1bd674d89e48de7 0x3c9a22bc45713c9 0x3dc44f246f78d62 0x1bf65c989e48df3) (w 0x2792382cfcd13c9 0x3ee44f2470d9f4e 0x1c6e7f089e48e27 0x3ed2392cfa913c9)) (q (w 0x365c4f247438d62 0x1d2653489e48e8f 0x27923a6ce5f13c9 0x35e44f247519cfa) (w 0x1d5e358901e8ea7 0x27923accb6d13c9 0x3bdc4f2475b9da2 0x1d9e58d89e48ebf))) (q (q (w 0x27923b7c88d13c9 0xcf44f240a7814e 0x1de67cb89e4867b 0x27920a7c14f13c9) (w 0x1ac41b343d987b2 0x11be358846e86cf 0x9ea00bc6b1002d 0x130438a852d0f36)) (q (w 0x9ee30887ed0db6 0x16fa296c79f1711 0x15cc2d145bf9c52 0x32cc33345a38dd2) (w 0x9ac04b46b18c76 0x3e441a189f90606 0x2040c081ab16f2 0xd920d5c53f0a92)))) (q (q (q (w 0xc54396426b884a 0xc14106904886cb 0xc2c145472d801a 0xdec10c8b788517) (w 0x172c316430b89d6 0xd740ed8b1e8efb 0x3b8454047998966 0x1ebe26a87a90c5a)) (q (w 0x2d5a3dfc293012d 0xfdc54647e58aba 0xc7c3b643f78956 0x11947ef431f864a) (w 0x105a192cca10962 0x11ec23e47e79532 0x3f3c0f58ad906be 0x1e2e3eb87d50f16))) (q (q (w 0x1f523f4c38904d5 0x13741cf47eb8a72 0x207e10c8b0e8fff 0x96c6214325864a) (w 0x20a630f8f48904f 0x20b630f8f650645 0x15da417c3ff1165 0x3ab4357457787f6)) (q (w 0x1f5a418c4c10dbe 0x2f3c3ac48498a72 0xfca427c295176e 0xb9a42bcddf179e) (w 0xd747cd485b80ae 0x1b8458786ea90bf 0x8ac56146eb9d52 0x420a431cf330962))))) (q (q (q (q (w 0xefc51b48698456 0x21b614783d890d7 0x2c00680f90799 0x53e147814e90e3) (w 0x9941478bfd1ca5 0x21ee3748e8c90eb 0x2b22441c0571575 0x13746f248858226)) (q (w 0x22260ed83f2910f 0xfa2446c3a30961 0x223e260859b0f36 0x3f7c1488159151d) (w 0xeac3fb886282b3 0x225e2b3872490c7 0x151a3b7c44d0edd 0x8a44f048a589ba))) (q (q (w 0x1fe63fc89e08453 0x278233dc67b13c1 0x19ac4f047fb8ff6 0x88e11189e08cd7) (w 0x27823fac7f513c1 0x15a44f046258c4a 0x19be33789e08ad3 0x2782327c64f13c1)) (q (w 0x194c4f0464d8c9a 0x19de33b89e08ca7 0x2782328c65113c1 0x19c44f0466d8cda) (w 0x15be2b789e08ce3 0x27822b8c57113c1 0x15d44f046758cea 0x19e633c89e08aeb)))) (q (q (q (w 0x278233fc67f13c1 0x17744f046738ce6 0x177e2ef89e08bbb 0x2782117c22f13c1) (w 0x188c4f0467d8cfa 0x192e32589e08c47 0x278210ec21d13c1 0x8c44f0421b8436)) (q (w 0x8b611689e08463 0x2782345c68b13c1 0x1a144f046818d02 0x1a1e34389e08d0b) (w 0x18a2344c68913c1 0x197c32c46298cbe 0x196e32f865a8cb3 0x189a400c65f1001))) (q (q (w 0x197c11a46278cbe 0x8ce32f8232846b 0x17aa2f3c65f0bcd 0x197c2f245eb8cbe) (w 0x197e32f87fc8bcb 0x1b23fec7a313d1 0x1f8442e406d8126 0x22be3d38a709153)) (q (w 0x1ffa458c7a71a31 0x77444447ff8bc2 0x22d63d38af69113 0x129a247c257091d) (w 0x1b6427e44a78f4e 0x22e239808a89fb 0xd32278c71509e1 0x1eac15d434d8f56)))))) (q (q (q (q (q (w 0x90676282408577 0x4e209dc7ad0275 0x10943f441398f56 0x73621781cc8db3) (w 0x169218cc7ef0631 0x1f8c2514005800a 0x29f4117868a8947 0x2c3c35987908b4b)) (q (w 0x193c60248b7812e 0x232e2b787929187 0x16c2467c28f05c5 0x177428748d181f6) (w 0x16c16f48e389ba 0x2d0c7738bcf151a 0x1a22474c265051a 0x7ca475c5710462))) (q (q (w 0x24dc477893109ae 0x12c20f9c6491272 0x16e247bc7f70762 0x6ea482c64f0bbe) (w 0x119c5bc41938326 0x64a487c4b30972 0xc1c39585210a92 0x119c5e7807b0672)) (q (w 0x64e1068cff095e 0x328248cc5710a21 0x2544d24325864a 0xf9c4e889b0924f) (w 0x1344ea492d9326 0x24de1188bce926b 0x24e62bc853317fd 0xa8249ec5690d15)))) (q (q (q (w 0x17242cb42a18492 0x28c107493f8af2 0x8c41da84b48147 0x5bc06d81a092e7) (w 0x8c410e88b681b7 0x2f4401441a18ff6 0x684471868b0a2e 0x15bc32385dd09ba)) (q (w 0x196e2ff865a8053 0x22de02c8bcf169d 0x238e08d822f02ce 0x1f724bec2251a81) (w 0xac61cb84770562 0x1e321cbcb110f21 0x232a4bfc7930f9e 0xdcc6bf48cb8dd2))) (q (q (w 0x13f41628c2104b2 0x1a224c2c27d008e 0x15bc28b49878aea 0x87411880969313) (w 0x263e2178b609317 0x13ac258888916f1 0x1824642499188ba 0x26962ee86808c13)) (q (w 0x1caa4d5c4dd17a5 0xcfa290c5210a4a 0x3cc5a349b1a136 0xcec0578ab4936b) (w 0x2b0c25849b98686 0x26ee10e823116f2 0x11fe359853908fd 0x2a32315c5430c55))))) (q (q (q (q (w 0x271625884b3043a 0x271e0b7817113f9 0x273e5e782310265 0x2a322bfc57f0b55) (w 0x274625884b3159a 0x271c30687c10bf1 0x8146ff8ddd04d6 0x1e6c0508cad0032)) (q (w 0xc343578f310f3a 0x3d447c38d431992 0xe0436e8d671b0e 0x109c3f0871904b6) (w 0x1a2200cc9a3118a 0x4e2102c6850a7e 0x109c3da426b8132 0x87432886888f83))) (q (q (w 0x1fac3708658938f 0x2c4442d809693b7 0x278632687ea90b7 0x2c3a4f2ca990829) (w 0x22266508eab1112 0x1d3c693865306f1 0x1f5c2ba847a93eb 0xddc21f84a093f3)) (q (w 0x27ee6da8e0d103a 0x3ac81589c3012d 0x44c42b49c38226 0x1c4476e485781da) (w 0xa4c55b4a018e46 0x46c0368a909423 0x15c46d1406d89de 0x15443b18dea942b)))) (q (q (q (w 0x28663fd8d7c8ec7 0x3c1a50dc7210f75 0x313a50fcbcf17b2 0x2a6425a4a2184ba) (w 0xf0413a88409453 0x28c64058d2304aa 0x39c2668af918f9 0xbf41a883e2946b)) (q (w 0x2284518824304ea 0x1c7c28f890313fa 0x90e50b826f0f66 0x6263f38189012d) (w 0x2ce05980ad0a25 0x13f21f1c2951e15 0xffc12d8bc316be 0x28f622987c49473))) (q (q (w 0x28e0a580a30299 0x2a740aa81171ff9 0x2a2c1348871051a 0x273e3fd89ce948f) (w 0xec44e787fb0961 0x2a60548662939f 0xbac5364a4994ea 0x180c5dd4a4d85e2)) (q (w 0x280600d8a0094a3 0x9cc1ee8dd30b21 0x2a6054866694ab 0x12ba333c39d1fbd) (w 0x15bc3c44a578762 0x296653e8c028f13 0x1a2a532c1a10d0d 0x78c5874a698ade))))))) (q (q (q (q (q (q (w 0x12cc25c81b914d7 0x15bc2f44a7181e6 0x2292539c6870d0a 0x87c5fa4a75851e) (w 0x369c56c847508ee 0xdd440e40eb81d6 0xdb42d64a858706 0x1f543ec847b15b2)) (q (w 0x8b410d8096950f 0x2a563f089e8951f 0x1b2a54bc85713ed 0x1d3454b82df00ae) (w 0x2e5c4ef474d852a 0x2a8630f8d48952f 0x3982555c5fb0cb1 0x2f3c2558df100ae))) (q (q (w 0x2ab63ef874d086a 0xfdc1f7815d05bd 0x1af407d83f282bb 0x1cec556815d04e6) (w 0x27a44f384d50daa 0x1fe43fd89dd13be 0x2d3c2f2874d0bbe 0xfb48008dde82bb)) (q (w 0x12ac02b82df051a 0x5820aec15d179e 0x521f7c28d2002 0x3a442ca87350e7a) (w 0x248c4ac891b0b56 0x184c1c789951336 0x1dc03c89b71392 0x279c04c850d006e)))) (q (q (q (w 0x3c46b80971dfe 0x3ec089811702ae 0x9cc148828d07de 0x29f402e815b0b8a) (w 0x15e43a684f50e86 0xb7a00ac15d14f2 0x57402e801507ee 0xde3fd89e6802b)) (q (w 0xb7c02b8bcf095d 0x58a0adc3f702b2 0x40047ef8869162e 0x540ad828d0522) (w 0x4cc3338158802b 0x29f40b34015802a 0x29e44ee415980ba 0x1a343688ee882b7))) (q (q (w 0x13543168ee102bb 0xfde7ef816087df 0xa9c00a88571049 0x226044868a802b) (w 0x230a27ac3670fb9 0x13ec353450d8bbe 0x1b3c34687ef0e2a 0x196c564819089f7)) (q (w 0x35c77881e30bfe 0x40cc2ef811b1386 0x199e00a89d48b57 0x59a35ecb4f13bd) (w 0x1d3602b86d5845a 0x215e0f584e11809 0x1d34548809702b2 0x177c5998291052a))))) (q (q (q (q (w 0x1d3635e89df0236 0xa4414a8857012d 0x59c02e80571666 0x215e35e89df0236) (w 0x21a64ef80f52065 0x57c54e903b001d 0x277c42b811b2066 0x3dbc4db415f90d2)) (q (w 0x1344f4847b1fa6 0x1d34333811b153a 0x18bc4ef815f0b8a 0x46c2e180510d7a) (w 0x46c54e800f13be 0x3b42d5466793be 0x1af43338b650522 0x13843ad45ab93be))) (q (q (w 0x46c0af85e10b56 0x1e74205415f93be 0x1fc46a28e768b57 0x5c40b68a6c8ccf) (w 0x202c0738a088d7b 0x17453e89888e9b 0x14cc65b851a8eb7 0x93c84a83668a37)) (q (w 0x6cc3454533851a 0x15c06081690112 0x9447304089845a 0x11c242bcf191c0e) (w 0x3f1c36a48699fca 0x1b561f68369012e 0x176a461c5df2065 0x2b4c55d498989be)))) (q (q (q (w 0x27a4441800d051a 0x220e00a89d5009a 0x44c55d80570279 0x275402689e9092a) (w 0x1a09ec883002a 0x39c75a8a3f078a 0x279c3f9868d152e 0x2abc061831511ae)) (q (w 0x167c64882950e86 0x57c2bc89d30842 0x84c4db822d0c26 0x2aec09e81130096) (w 0x275402689e9110a 0x26fc13489bf002a 0x15c2f2903a8097 0x27a409e8abb045a))) (q (q (w 0x167c00a89d5009a 0x12e4df804b02be 0x26fc02588830929 0xce01981688097) (w 0x3d602880f502d1 0x14c438c8e3b1415 0x89a09ec9dd0ec2 0x18c2b242138e26)) (q (w 0x275402689e9110a 0x149432c4063802a 0x14cc4008b6f0faa 0x57c2cf8a59049e) (w 0x2ec14680570122 0x13ea05dcabb089e 0x2ec0ab85110976 0x3b2c54e844f017e)))))) (q (q (q (q (q (w 0x2aec02b8761027a 0x274c20f804d13d2 0x272400a89d500c6 0x2ee0af859f09c6) (w 0x324426f8213001d 0x18c05d829507b2 0x57c2cf8f6d1daa 0x544ea804d13d2)) (q (w 0x2094031c04b137e 0x1cd403589fc8177 0x3a44197830d13d6 0x3144453894f128e) (w 0x237446f88e512b2 0x7b411687f3094a 0x400481d81610b8a 0x9441c287190d9e))) (q (q (w 0x9cc06189c9083e 0x44c7e989b71922 0x10d42cf8743001a 0x44c64883f3052a) (w 0x57c55d80570176 0x274c031804d13d2 0x12c4df801513aa 0x2ec44288248177)) (q (w 0x275402689e900c6 0x27f2031c9bf002a 0x160400d82570bde 0x3c7c39187110b2a) (w 0x282c260828502ba 0x15d404485c50af2 0x253c4948abb0766 0x2dec4ad896113fe)))) (q (q (q (w 0x275402689e909aa 0x167c3a189c9002a 0x1d6a00dc27302be 0x289c55d40bb8dd2) (w 0x544ea804d13d2 0x9442e283ee817f 0x15d407d90950112 0x2aec1fa80570766)) (q (w 0x2e6405d89dd0036 0x544ea804d13d2 0x57c2cf84e30e86 0x209484a401b93ce) (w 0x18c4f38abb00ae 0x275402689e91922 0x2802044c9bf002a 0x215c505815d0b02))) (q (q (w 0x2c4404b80570bca 0x253c4948bb11fca 0xa445bd895b12c2 0x174c26a808904e6) (w 0x275402689e909ca 0x167c3a189c9002a 0x18c00d89e702be 0xfca00dc9bf0096)) (q (w 0x168c0898eb712fe 0x25c412826d0ae6 0x27a47f28bcd1622 0x138c00a89d5009a) (w 0x2fc148815f0b3e 0x279c00d89dd0dd2 0x2fa00dc9bf00c6 0x279c00d829517fa))))) (q (q (q (q (w 0x1ad200dc9bf00c6 0x12e5fe884f09be 0x27a405381b709bd 0x2d9402589d5009a) (w 0x3b9c58882e1104a 0x26fc4f38bfd052a 0xa5463b8a8a8097 0x197c2a48c8e80af)) (q (w 0x16d41a18bd50e56 0x2e43ae85db0b6e 0x98c43080b5015a 0x15c5b2800f15a6) (w 0x306c1fa83f108d2 0x1d841d182950126 0x15c5e783f080af 0x266c4544057852a))) (q (q (w 0x1c64732891b00c7 0x18a044c4c10db6 0x35b2031c08912a2 0x18c06c83cd152a) (w 0x1d6423489e9084e 0x15c4e483e313a6 0x26cc2eb89bf0096 0x2a345da404b8036)) (q (w 0x19a41f88467179e 0x12c4ee4057852a 0x2752025c9bf00ae 0x26cc02580578026) (w 0x15c4d9404b8036 0x3b32044c01b00c7 0x29e1d889e706e2 0x95c4918e090afd)))) (q (q (q (w 0x1cf439a855f0aaa 0x36345c18eb5132a 0x274c2e784270932 0x1f644b587df0ff2) (w 0x7844ef874309ea 0x119c07d812303d2 0x34244f386cf0e3a 0xe8c4e483b106e2)) (q (w 0xe74747800f0022 0x2a342338b43075e 0x26fc4d980a713d2 0x26cc02b804b0036) (w 0x1dfc0c940a78036 0x345238dc70686 0x1f7c03e87fa8173 0x27744388dc70a62))) (q (q (w 0x7f474c8b9e80fb 0x2724213807c817f 0x274c05a80ad0172 0xb844748f0b00c2) (w 0x12c00d800b05be 0x1f604489bf014e 0x31da05cc62f0d11 0x311401280f916ca)) (q (w 0x6c16f807d079a 0x279a03ec9bf014e 0x27745db81239e5e 0x2f3c07d842707de) (w 0x3c2c1f883f513a6 0x12c67187fd13d2 0x172c13489c904a2 0x1f44128b6513be))))))))) (q (q (q (q (q (q (q (q (w 0x6c4d989bf0112 0x172c3908ee280fb 0x1fec09189e8827b 0x31944f441238ff2) (w 0x12620c9c43508d2 0x11744e941b79df2 0x3a5445441e1895e 0x89e4c584b68427)) (q (w 0x3b5c56442638ff2 0x109c3648eb4852b 0xa5454589d31392 0x1fb4684801b18ea) (w 0x29c03e829104c6 0x22402589bf08d2 0x185c0e781f2852b 0x37dc6ad879707fa))) (q (q (w 0x126c5c7844303fa 0x246c4a383cd01b2 0x266c4cf895910de 0x17543f689951342) (w 0x26f43dd41cf8c22 0x18444f387ed039e 0x126c21489d283e7 0x1b340f983cd1eb2)) (q (w 0x305424388251dfe 0x279c27a82950b3e 0x1ef4146801b1366 0x29c03e829104c6) (w 0x22402589bf08d2 0x26fc23488f70122 0x76c25741f38112 0x1f41488d09012e)))) (q (q (q (w 0x2244df8469014e 0x16bc34b89dc873b 0xa544f387f7028e 0x2a2454585251672) (w 0x277c7418c750cb2 0x98c02582730036 0x29c03e829108d2 0x2244df8d0901f6)) (q (w 0xe740f9862f0122 0xf8e23484b0852b 0x39da11dc4290475 0x2a220e7c23b039e) (w 0x73c4e98eb30116 0x1f7c3fb87cd13ce 0x209477f86cd07c6 0xa542cf8c15090e))) (q (q (w 0x11a4131839d03e6 0x12c00d89b30f7a 0xa341488089014e 0x5a045c9bf00fa) (w 0x30542578825015e 0x12c00d845d1d66 0x287c03e8291014e 0x1ae200bc9bf0112)) (q (w 0x1e6c65f8179204e 0x301c6fb848d0f3e 0xf3436680d90936 0x23142ea80991dfe) (w 0x246c4ca89a312b2 0x1edc4cf89471336 0x73e11d87e30c22 0x18bc5e684e11de1))))) (q (q (q (q (w 0x10d40c98bad13ce 0x268c0e7800f090e 0x8ec30887b7132a 0x64e3f18a1f0122) (w 0x207453684cb1015 0x1ab431987450e82 0x25446588bad0f8a 0x26544cd89a318a2)) (q (w 0x2aa43468721086a 0x27240618c15084e 0x64c1288269104a 0x9cc00d89b30fc6) (w 0x12c3fe807d051a 0x26fc0448a1f0132 0x22c4f4801713a6 0x27742f3904e8327))) (q (q (w 0xb644e487210656 0x9cc128826905ae 0x3c0a0e7c9df09c6 0x139c11d89d308ba) (w 0x6c0c989df039e 0x1f414680890096 0x64e04589e9137e 0x26f454a882d0935)) (q (w 0x73e4e783cd13ce 0x8ec4e7821313cd 0x73c4ef801713a6 0x9cc025801b1366) (w 0x64c04589e9051a 0x5e04489bf00fa 0x782045c1230265 0x64c4c580a7084e)))) (q (q (q (w 0x2724044807d0522 0x22c4df801704d2 0x64c4c5801704a2 0x12c044807d0522) (w 0x17c43dc4017937e 0x23244628881132a 0x17cc2fb82808097 0x12ba025c04b0816)) (q (w 0xefc3f4407d886a 0x22e03580690113 0x62053c7e1036d 0x26844cd88ad12a2) (w 0x6621388a9132a 0x15e42e386370dad 0x315c6c58d5e8247 0x64e3fa88488267))) (q (q (w 0x29d20dbca7d0da9 0x191c45241cf8cd2 0x1fd435b41e18536 0x2ae055839083e7) (w 0x25a11dc21d161d 0x1e6425841db83b6 0x12cc11d84b084c7 0x3f1c277423b8ff6)) (q (w 0xa3658784b48503 0x41ea148c4d718c1 0x18bc64742958786 0x1db4055876a85b3) (w 0x2a3416d81408157 0xcae1e083a485b7 0xae21c8c3c313ad 0x1e6c2be839d8916)))))) (q (q (q (q (q (w 0xf8e29c87dc874b 0x107e11583b50181 0x110e3eb81eb0cb1 0x8de31c8237106d) (w 0x113e1378eaf0f65 0xfe2243c1e50cb5 0x5e420486fb047e 0x75a11fc3bf1162)) (q (w 0x40e08188b50c76 0x196209dce090275 0x5a20f2c5ff03ca 0x40a1fcca7d045e) (w 0x1052081c1f508aa 0x3ec22b41f586c6 0x5c4e6448b8c5e 0x13d62ec89b2892b))) (q (q (w 0x262227dc3871609 0x592299c29b0d8a 0x349a2b2c1631e2a 0x1652221c74f0886) (w 0x18cc3e1457f8c0a 0x13042638d008b03 0x8e440945af8d1a 0xd7c04b45b59212)) (q (w 0x12cc25c85c103ce 0x184412d81fa8b6f 0x16522ecc7e30ba6 0x18447a245e78b8e) (w 0x17c64038cca8bdf 0x19042e58db11271 0x1e441af87d68be7 0x80c6c7435f8eaa)))) (q (q (q (w 0x145405e80328bef 0xfc2019c5170a7a 0x18642fb453d88f6 0x20dc12e88068bef) (w 0x181639389f48bff 0x19662e485791ed1 0x1ecc31786030d09 0x1e9c22687e10f8e)) (q (w 0x13fa32dc9a91336 0x1b6c2eb8c190fca 0x27e43024697808e 0xeac4e446058e9e) (w 0x37430d8d228d5b 0x16540e983e901ca 0x15e44ff894f050a 0xe942ca43e98982))) (q (q (w 0x253c5aa83a48d6b 0x23e427f88f513fe 0x11c36f85d70982 0x253c5aa86b48d6f) (w 0x1b7c2eb84c113fe 0x1e6c228899a8d6b 0x1f8438a8f690f66 0x39467244518982)) (q (w 0x332c5038e128d73 0x1eca36ac7a708aa 0x292c3e546d78c22 0x20da37dc44d1166) (w 0x323a389cf4f0152 0x2b643ee47238ae2 0xefc22684088e4f 0x1d0e54786888e7b))))) (q (q (q (q (w 0x7160e481c513d9 0x1eea0e4c431123d 0x1c7638e84c314be 0x28b23acc5c71481) (w 0x2b04152419b8336 0x1e662e58c728eb7 0x9cc36e877913cd 0x3b0a3e1c27d0d9a)) (q (w 0xcba3eecdd9148a 0x268446288ad0116 0x8a44db47e5932a 0x6ec03d87e68fd3) (w 0x213e1148623030e 0x41c2e58d7517bd 0x15bc0d084d090af 0x275445289df09ce))) (q (q (w 0x1b3413e8273009a 0x1b7c4ee86dd13ce 0x1fea430c7c313d2 0x65436e89e70c52) (w 0x1f0c4f4804d13aa 0x85a314c43110c2 0x113421287210fca 0xacc156862913a6)) (q (w 0x18a630187c313d2 0x1dba341c6830a4d 0x41c4d947e58fc6 0xa40da89df01e6) (w 0x5ac3f287fb0452 0x283c4628aeb0816 0x85c197899500ca 0x1344ea83bf084e)))) (q (q (q (w 0x124c4ea47e58e42 0x13742c84861809a 0x3aec3e289df0e66 0x1fec3d989951346) (w 0x21c602689d50fbe 0x109c3f288ab042d 0x1e9c438886113a6 0x29523f2c7210c06)) (q (w 0x18dc2e78d830e66 0x2b844ef48838f4e 0x6744d98a531106 0x105c2438181161e) (w 0x1ecc4ca89231346 0x274c43087df0ff6 0x1c843f28435089a 0x27543018273079e))) (q (q (w 0x18a44db89e9009a 0xab415a86cd04fa 0x1b744f387c30566 0x102a0c0c6df13ba) (w 0x11342138aeb10f2 0x124c4e942ad877e 0x1344ea816b055a 0x51c3818644855b)) (q (w 0x15cc11287930376 0x18a63f3841b076a 0x8a453989290805 0x109c5758349117e) (w 0xab431489d3089a 0x1344ea89b3020e 0x29c2156c9df062a 0x229415643498442))))))) (q (q (q (q (q (q (w 0x27a402689d50692 0x18dc2e78dca855b 0x4f21a4c7e303fa 0x22944ef413d8862) (w 0x16922e7c13d0807 0x277c27385a58ade 0x10c42e789b3114a 0xab44db804d13aa)) (q (w 0x48c4ca42ad93d2 0x22944ef86110f66 0x27543fd87210fbe 0x279c0c082ad009a) (w 0x27a436f89dd0dba 0x9f436682b50f86 0x5fc037418184e6 0x3a1c19b81b90d66))) (q (q (w 0x8844da85530dc6 0x355c4d9883d01e6 0x9cc4db88a513be 0x1fec3ef83ab04fa) (w 0x5fe02689d513a6 0x265446289a3047d 0x11343d38f2d0852 0x269c2bd887e847f)) (q (w 0xefc3d38633115e 0x2bac0668d3c855b 0x2304466887f0822 0x228c4d789a705f6) (w 0x240448488b110ca 0x1a64387871f055a 0x8fc0bf860310e2 0x9cc4e983bf089a)))) (q (q (q (w 0x1b3413e827504f2 0x1b7c4ee87a7056a 0x1fec3ef81811392 0x1344ea86dd13ce) (w 0x3faa0bfc7c313d2 0x3eba11fc9b709ee 0x18dc2d0810b1492 0x17142ce410b8f4e)) (q (w 0x42c4ef80cb01ce 0x1fec3ef89dd0c32 0x27fc02689d513ce 0x3ec4d68947134e) (w 0x83411f800e8217 0x27f4008810b136e 0xf741ed887f019a 0x9f413a827901f6))) (q (q (w 0x3364d389c90f4e 0x208c15a85d51e99 0x8247ef410b935e 0x42c4d9807d047f) (w 0xad43cf83e51996 0x27243fd83ab0f4e 0x33449889af1182 0x27544f3870f0e3e)) (q (w 0x5fc34c86a1009a 0x27a436e86df0302 0x8fc25740cd8f86 0x27fc30c8e388217) (w 0x29443db423f934e 0x26dc21984f70352 0x4455c800f047e 0x33443f83c313fa))))) (q (q (q (q (w 0x1c3c38f890911aa 0x9d438486990d42 0x1fec3ef83ab0f4e 0x5fc20286dd13ce) (w 0x1f0c4f4804d13aa 0x269c50b81811392 0x12b43ba836e8023 0x1fea066c1a91c9a)) (q (w 0xeac066423f8c22 0x149c21a8f40819b 0x1bd4384872910e2 0xab602689d5047e) (w 0xc46d581ab0369 0x20c106800f006a 0x3fca1b7c3ab167a 0x3be041836f01de))) (q (q (w 0x118422f909317e9 0xc40da436f9b4e 0xdbc00780810686 0xab40778527030e) (w 0x1bd41d5820d019a 0x3a018c04d13aa 0x3a1c55c83430056 0x100a040ce87079a)) (q (w 0x31647fb40cd8482 0x1c3c38f80110132 0x1f425788711532 0x8fc3ef83ab04f2) (w 0x27740c089c902fe 0x9f436687a70dbe 0x1344ea87fb04e6 0x1f0c4f486dd13ce)))) (q (q (q (w 0x33606689b28023 0x27a402689d50216 0x27543fd83ab095a 0x26ca085c9e9009a) (w 0x15ec4ff896918de 0x1f1c54c89a700fe 0x18cc293807d095e 0x26dc08580110bda)) (q (w 0x1fec0bf86f50062 0x1b3413e82730fbe 0xeac36f89dd0f4e 0x1344ea81811392) (w 0x1b744f387c313d2 0x275418580cc8023 0x27a413989c9009a 0x38c42b89de8063))) (q (q (w 0x213c4db80290c3e 0x15bc3c987290a4e 0x26cc37a83ab0062 0x27a402689d50616) (w 0x2ef400740319392 0x151c269877c80ff 0x41c5be88bf1252 0xefc65189b30806)) (q (w 0x172c61640cd93a6 0x42e2bc810716fa 0x42c4d98fdf1af9 0xc044ef854709a6) (w 0x334007824f114a 0xefc02689d50f4e 0x3a1c4f489d3089a 0x4401889c904e6)))))) (q (q (q (q (q (w 0x279c36f89dd0302 0x1b3415a82b70dba 0x42a066c7c304fa 0x144a0bfc7a709a6) (w 0x1a1c2e08de100be 0x18dc2b781a1096a 0x164439987cb0c5e 0x2df445d89a902fe)) (q (w 0xeac3d383cf025a 0x11341df804d13aa 0x17e00489e913a6 0x35f47ef86b30aa5) (w 0x26cc02f840282ff 0xa9c01880cd02fe 0xad4366827d04e6 0x272436f89dd056e))) (q (q (w 0x27a402689d50302 0x4436e89e70f86 0xc621a84b08023 0x1a2202fc44d0f95) (w 0x29f40d085a50bf6 0x385c47640cd8ade 0x41c70b903882ff 0x8fe3fb86ea8303)) (q (w 0x34ec45a8cb303ad 0x75e4d1863b08aa 0x1ffc0298751001d 0x27744ef84ef0236) (w 0x20ec43b8210855b 0xad62b787428423 0xade2b980590a31 0x38c2180c4311d2d)))) (q (q (q (w 0x193c3f5436f942e 0x15b44e443ab8fea 0x100e3f88cae87bb 0x10462b786470341) (w 0x373a230cbcf0961 0x3b942d3456d8702 0x1b9c39987c48b43 0xe5604783948b4f)) (q (w 0x8bc2e7ca191391 0x59c06881688bdb 0xc7418d82ca82cf 0x285c40d84090f72) (w 0x2cc445c88bd118e 0xc6e21383bf04fa 0x14c218ec3391391 0xce616f82e100ba))) (q (q (w 0x3a72181c3031391 0x351c3dc45319e12 0x10d41358a988c53 0x191655c89c884d7) (w 0xf8234cc0dd1745 0x47440e46eb8daa 0x2a9c1bf83731016 0x26141628c2104b2)) (q (w 0x47613e804709fa 0x396a12cc04119ad 0x82e1df84370416 0x27fc4a78bfb1ea5) (w 0x98c55e42c58c22 0x27221bfc45d1e16 0x9a44e443a98752 0xe9e1d389c884d3))))) (q (q (q (q (w 0x2722133c2671391 0xcec4e443438686 0x20e04189c88677 0x272219fc33f1391) (w 0x288c4e443418682 0xc3e18a830e89fb 0xee21ddc3150775 0xc541db43b9862a)) (q (w 0x21e18a8086876f 0x2722138c31504e1 0xc144e443a38746 0x1ca618a872e860b) (w 0x272219bc3371391 0xc244e44307860e 0xe661cc89c88613 0x27221d6c3ad1391))) (q (q (w 0x1e44e443338666 0x1ee03d89c880f3 0x2722397ca9b1391 0x2a7c4e447439506) (w 0x1f0e5fc89c88efb 0x2f021cdc39b1391 0x2efc4e447cb862a 0x20ee4b889c88fcb)) (q (w 0x2722427cc0b1391 0x342c4e4485796f2 0x21c66be89c890c3 0x369243bcd3f1391) (w 0xc540c64879862a 0x220e60889c8831b 0x2722453c9c11391 0x28ac4e4420d841a)))) (q (q (q (w 0x22d65fa89c89157 0x2722466ce871391 0x4fc4e448dd990e 0x239678989c8827f) (w 0x492037c06f1391 0xc542a54125862a 0x23a618a8a0c8a97 0x27220a3c315028d)) (q (w 0x70c4e442098412 0x6ae0d589c88387 0x2722275c4eb1391 0x6a44e446f58dea) (w 0x223644689c88353 0x2722431c8631391 0x1cb44e448f7921e 0x23e665189c88e5b))) (q (q (w 0x249a185c30b1391 0x26e44e44315862a 0x247e4c889c8921f 0x2722493c97d1391) (w 0x3ac4e449399362 0xde61bc89c881d7 0x27224b0c9bb1391 0x18144e442b18562)) (q (w 0x3be07789c88c0b 0x2722040c0811391 0x36244e4407f80fe 0x84e154821292d7) (w 0x1a5a4b8c64513a5 0x1c5441646978982 0x1a644fe497d8fc2 0x74c6648d290c36)))))))) (q (q (q (q (q (q (q (w 0x253c35a8b55166e 0x175c449889913fe 0x30620e9c4c1008e 0xe2c222489989a6) (w 0x19140588340888b 0x186450e8f5c8683 0x13342d7497f8406 0x4160828bde8b5f)) (q (w 0x26162be80df0b2d 0xb92221c5250885 0x194c15a475b8eb6 0x12cc40f837a9313) (w 0x207c0de837a903f 0x7ee2e981fa837b 0xdee38f861b0f71 0x2dca40fc369096d))) (q (q (w 0x694050856302f2 0xd2621883489323 0x134654c823109a1 0x12d2087c83f021d) (w 0x26c61da82250b82 0x17a2114c229037d 0x26d634586870c96 0xae213fc27f1085)) (q (w 0x253c4ff8b550d32 0x1c842188e429087 0x26ee06289cc9373 0x3e22141c2831995) (w 0x270638a885d12a6 0x8347e88bbb11b9 0x2a645fb852691bb 0x23940da807b0106)))) (q (q (q (w 0x14740e140838306 0x6d40c381ab0a4e 0x3f44041800f13b2 0x274c110820d11ba) (w 0x10b474b41ab9366 0x23763f089648387 0x11c1ff86990239 0x2d3c0db8b32823b)) (q (w 0x1c843d9496590d2 0x1ffc00749c3942e 0x9447ad49c9839e 0x273e06c8593079a) (w 0x275e3fc822f10ed 0x8ac600830f1075 0xa7414d8117082a 0x3c2c55e86cb194a))) (q (q (w 0x10b450d411788ba 0x1fec268823a9077 0x27b6374823c89a3 0x117478586f70829) (w 0x1fec4c5896a93eb 0x165412e83a492d7 0x253c4ff8611058a 0xe96456909c84bb)) (q (w 0x7324fcc8611e01 0x3f5c7bc83190882 0x1a220e6c8e11336 0x2aa18cc68b1e36) (w 0x263420d40ab83aa 0xc5c31d87688883 0x1da65ea8162862f 0x1b2111c223136d))))) (q (q (q (q (w 0x18440fd406d916e 0x1e6c34d859883f7 0x7ce2b781f28b33 0x22de721894314b5) (w 0x14f2470c7f50d11 0x26da29ec097052e 0x280606c80f316b2 0x43a505c6111e1d)) (q (w 0x1ee4175817102da 0x23244cd84090816 0x1b61c9806c821f 0x41c40bd8865089d) (w 0x5ee1df844d1a2e 0x5a40b085b31c15 0x188c31285268727 0x1b4426084f88b67))) (q (q (w 0xbac35e44f98d1a 0x1aa235ec4091cd6 0x2522388c68f0e22 0x12e2432c4c7099a) (w 0x194458e4949845e 0x2a3c2ef8fd8941b 0xfcc14e81da9433 0xbc44fe41db87e2)) (q (w 0x24d44f44a1b85da 0x277426a84f8943b 0x192c4d244f993be 0x1e3c32a86b2934b) (w 0x24d45cc4a1f8f26 0x64a511c7610ff6 0x289e49a89e9086a 0x102c17d81711029)))) (q (q (q (w 0x2ce418e48158812 0x7d2515c7430746 0x7d62d388a5086a 0x1ab40ce88ab179d) (w 0x159608a8564833b 0x2932520c6df13b9 0x2916197832700e2 0x279a523c42713a5)) (q (w 0x24dc11d4a498dba 0x22ca525c7fb1942 0x1a22526c7b91626 0x35a325c5dd0c96) (w 0x3b408a8be1090e 0xd842574a5182b6 0x11c4d9436186da 0x297e3fd8ca094ab))) (q (q (w 0x131445c89ff0b31 0x172c2bc812d125a 0x1364348817e8b33 0x42c262859902ff) (w 0x441df844d07fe 0x277c2bc8a5f139a 0x1fec20880291926 0x11c44ea8a4109ca)) (q (w 0x274c36e89e70da6 0x319c2ca459993d2 0x1a44347869b1026 0x1f8c227469b8f36) (w 0x5ec1a984a2925b 0x2eb465888b104de 0x1a6c43f85890fc6 0x175407180e501ba)))))) (q (q (q (q (q (w 0x231c22683bf0f4e 0x1eca0bdca1713fe 0x5ec2ce86a10fc6 0x27fc50b89471352) (w 0x264c45c88bf1176 0x1b4c4f4801107fe 0x166430885d513a6 0x18ec4c844a38dba)) (q (w 0x23144d1886f1db2 0x1e5c35084c714c2 0x38c4ca89a10f3e 0x2e1c6c081fd0852) (w 0x16263f185d51e5a 0x3934112846503b5 0x222c21390368c77 0xfcc14e83b50d5a))) (q (q (w 0x1ba34dc3f1095e 0x3fb437382710eea 0x1b940f08c45079a 0x1be31d8ca109ba) (w 0x27fc49489471ab1 0x277c75d89a7135a 0x1194255857300de 0x1a6c21a8bcf08ce)) (q (w 0x16244db863b1942 0x166430884a3139a 0x13944f486cd13a6 0x1b4c23889d51482) (w 0x1be15386dd13ce 0x11747598ae7161d 0xcc4289446593aa 0x3f042b9804f1fda)))) (q (q (q (w 0x4144ef84dd1116 0x11944db81fd01c6 0x18443f1829d0536 0x292c22e8abd1e16) (w 0xa7c452404f93aa 0x31ac3a983cc853f 0xe8411984ae8663 0x134414f8093012a)) (q (w 0x119422f829e88cb 0x5f44ef84dd0662 0x26dc4e6812d09a2 0x544767848c853f) (w 0x3d1425d88551286 0x7f42ea80e305f2 0x334c304848c82a3 0x248448d8823128a))) (q (q (w 0xa217cc6a11ea6 0xa7c4ea40298ff6 0x1bc02789cd07fe 0x290436986dd13ce) (w 0xa9c36689e908e2 0x27a412084d0853f 0x268c0fa4331939a 0x18443f187b3132a)) (q (w 0x1c8419889df0052 0x1bc02789cd0f4e 0x279c3668a410da6 0x11c44ea82a70dba) (w 0x20c29b404f93d2 0x83411289270f86 0x3ba041c19509ee 0x1ab449985270352))))) (q (q (q (q (w 0x61c04187e681df 0xa7c02786f501de 0x11c44ea8a4100de 0x13e36e89e70da6) (w 0x277c26e86ed0ea5 0x1ecc4ca806f8246 0x134439087df0c22 0x10140d5883d0926)) (q (w 0x1b4c52089e90d9a 0x275415386dd13ce 0x20e02789b308e2 0x16dc0da80230a95) (w 0x12ca011c22101e6 0x21c401184b914d6 0x1b744f383251362 0x26cc23889d50442))) (q (q (w 0x1d4a011c083009e 0x277c0ad84dd20ea 0x27a421384e7107a 0x1f744ef40ef89ca) (w 0x23343a987ff09a6 0x3bc0ce89cd107a 0x1b3401187df1446 0x11c44ea8a4113d2)) (q (w 0xa9c36e89e70da6 0x20c4e9804f1366 0x1acc1b485908047 0x1b347ef83a10962) (w 0x1b744f3804f1366 0x20e23889d50da6 0x264c04582c3065d 0x268450788c5115a)))) (q (q (q (w 0x96c3908217132a 0x10a4226808310e2 0x275436e89e70c3e 0x8c4db89e908e2) (w 0xbc28940838022 0x8ac02c83b512d2 0x20c4e686cb0ae6 0x274c3698a410d9a)) (q (w 0x279c02789b3037a 0x20e23889d50dba 0xbac17682111411 0x58c1938c4b01b2) (w 0x7a41b8886f115a 0xc645eb89a10382 0x1a2412d8721042e 0x173c53e85a5019a))) (q (q (w 0x277c27384110ade 0x274c214808309ba 0x27a4366861f037a 0x1b744f386d31482) (w 0x13c4d98023136e 0x3a4a041c47113aa 0x273400888af0916 0x56c50789a320ea)) (q (w 0x3cb4273899513be 0x290427289e90852 0x26dc02789b30da6 0x20c51187df0046) (w 0x1bca066c6dd13ce 0x26544ef815b1346 0x1e9c27287b709ce 0x1dd404040ef939a))))))) (q (q (w 0x67635687ff210a 0x48c48b89410335 0x277c2bc86370b8e 0x45c0778431033a) (w 0x288c30980cd13a6 0x8c4db80830fbe 0x1b4c4f3804f1366 0x11c452089d50dba)) (w 0x11c6cd13d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,38825129235623703467079932898611558949924265811972),(3,1623493642814782324740),(8,57728051781671),(9,532505),(10,106115154387097),(11,1499176),(12,572019279042813993),(13,12282175528),(16,130868728892618215167950853),(17,17046511657),(19,62870636617056572025176197),(20,8892299027961759973472),(23,1613965),(24,140750441807935),(25,70125667436420721680720008),(26,108312969625746),(27,141300197097568),(31,4722875437461193326612),(33,1148538315999994006),(34,812120101421584147896101838865),(37,292186493884451039965960691762),(38,1040449),(43,1572889),(47,115457101777677043888513079),(49,1573016),(54,7933005281335362920566),(55,68626101299127005891458745628464300129),(60,79724056453164),(61,86321394720812),(62,106114684551231),(63,6899829971275268259884),(64,1062952328208990252),(67,918813498284212269),(68,6368830138247560158016380206186500),(69,777445085235297870851608911885),(70,100059920670745),(71,222654191878160),(77,2804112281281264459785),(78,576510785988558868),(79,703177749821777115434740514833),(81,381132203472411016442488642173822348476436),(82,209528913890043116777088943918326694712204143639003140),(83,4685981958109129039917),(84,106390194929471084095537169),(85,4103511359879074951480687860600971261949345832),(89,8560194582591139094669),(92,9445705857618749947999),(93,8892235975916099149920),(95,2576106206629965279043452898803720),(98,3578961116714783662109),(101,972895730502123622),(103,15237276347500620619795),(105,122608030015637),(109,703177749821822151431014260755),(112,31435687200606319370510341),(116,14314799515183727394820),(117,9408681737044121247788),(122,972870438983245957),(126,96718788228417969417740333),(128,465525886129820184426455963180520165285892),(129,8783305935543935155219036171919385),(130,316951037030912844146747318292),(133,292180145990749787346994348057),(134,1153061708514156688),(135,8518839833241494167083893158813712),(139,7121285486197989384294),(142,421999322097139948265607842705718850691097),(145,124830150740991241658048599),(146,105565599014957),(147,552184129080373470053316837512),(148,1337628469936816164),(151,22065405257925772062302216),(153,279803768576500777978368786449),(154,10920981429183293235238),(155,38689980096170375785160729),(156,6287802011520527106848753769906180),(157,3813571725621935593004091963422971602145755152),(158,47831775944729),(159,1085478022457532460),(160,720663361822548104),(163,15906594861),(167,1148550407473356902),(168,38551689132355839468137494805693571097),(172,7416352313939464470624),(173,119307279974472),(174,195719982555172),(175,100616656592982),(179,972865490711109768),(188,7748657933629921552881087796363311),(189,4650225383838898076868638332421429302200049685),(190,3579060194257251049497),(191,3763581686987041742869),(192,56826890396704752056054633761385685013),(196,869297544097849488),(198,120409073803309),(201,1148550408882143328),(204,130306960736412),(208,72846340857886445178503264),(215,218257688903698),(219,60755569916121824711876704),(222,1153054008711536793),(225,229256764858413),(226,6937351633872806265005031616159775),(228,38689611120749905059225625),(229,77380144857950869198864553),(230,1039908322795204026672100073501),(231,968384432145981542),(232,102815008776220),(233,735369028169897039172198539289),(235,4828673540440661577922127191709574680302510111),(237,855784545320042598),(240,8892299027961089384550),(242,122609909063777),(247,693273020434127527064704851988),(249,9408924955614798200928),(250,519990008628287507937249913081517292044390),(253,576514083516686372),(256,871548477452536442068228349969),(258,9445732883617581105248),(259,871548476862218111511825686545),(260,106115422871596),(261,2157993202285453410726467378371196177924489823142549897220),(263,29016581061176261829951504),(264,29016581061176261829918736),(265,38387564200828884912250917),(267,208913383784493),(269,88521357598816),(270,106113677910112),(273,88520954478620),(275,9445602264932790157408),(276,8117436673481881256032),(278,88520954880096),(279,106113677860960),(280,106113677795424),(281,5940563246247708852321),(282,7084274890716363227233),(283,562166078254244499391303566593258739073028),(285,132504104714336),(286,77380144857964063338397841),(287,1148550409621086310),(288,572010484828921881),(289,38093843212686609394933325065889231778199604707332),(290,2555821320844077509561875821944857),(291,235851553136666),(297,15237474508084322050083),(300,732891937394493123879929847825),(302,15385052985167232663593),(304,1148550410493280358),(305,1153027620230979735),(307,11074297900),(308,11342749740),(309,51511499814668610936778105333970313220),(311,208915800088668),(312,756695457980252205),(315,14020102018900144005149),(317,7584096329),(319,1052278654104520846009797214243),(320,64987179219658349439336601),(321,2576024495031623095462907978416144),(322,186922815791124),(323,130307900006554),(324,209463877673001),(325,842269348928454819),(326,9445818439365110792350),(327,92919941062758),(328,108210888596563415215300649),(329,96218610196582),(330,1860051523867172883),(332,96218475946086),(333,100616522457190),(334,100617059360870),(336,783718705347731559),(337,819750800968704103),(338,819750800901554279),(341,104466155217043),(342,6752228991037560504392),(344,9408911437119402352684),(346,633898146086073738915277381728),(347,72846340893919642593206417),(348,7221379649562027008760442112851972),(349,31132865373336608673439766),(354,15385052985167232663588),(364,8117540284311662231647),(365,58337201705007008334422163),(379,12544200349671623958533),(380,6428530768589028526797938362161118199282197544145453010067476),(384,229256764694557),(385,102816082649132),(386,102815814148140),(387,129204093214764),(388,129205167022124),(389,1153027620029538348),(390,881503981244931430407744102436),(391,1053937981793255469),(392,170981306630204),(393,100066363891861),(394,1080961228623568941),(395,4605276765716302872258742716428656098310201381),(397,2109625642235448025571922387771433),(398,792727003912568876),(399,911162558709727164255414100005),(400,132507057627180),(401,186922815430681),(405,1298225260849953479494164990279684),(406,130856783429758),(409,94019318292524),(410,1603340847884607524),(411,130303202009132),(412,72542043191991303742365799),(413,1062946280492531756),(414,9445881484260188225638),(415,1062946280492335148),(416,71333523205248796226363436),(417,1062946280089681964),(419,463921343180939305),(420,4685909891717856993305),(421,3800281507154599682086),(422,31132865400358756529094697),(431,9445881516150992011439),(432,131404592963744),(433,100067035119783),(434,16108068909),(435,131957435752551),(439,27985444941),(444,77380144857966262831267884),(445,25501999164),(447,140750441898167),(452,11584834534455804010531),(454,911162558709718157057434394641),(455,1711429987317686301),(456,93696104703966974746730515),(457,67404329779018469718769800),(458,33852284353152725176008720),(459,77380144857964063808102558),(460,106114751782956),(461,132503030710316),(462,7221379649562395997685111832330244),(463,972895730300821651),(465,106114751733804),(466,130872529246178565155037220),(467,132503030800428),(468,106114751537196),(469,1148550410559864928),(470,132503030603820),(475,7084346957107299483693),(476,8855234388183416438829),(477,8855301943827497091117),(478,4722659250934043246637),(484,14757656497436265562130),(492,7416352317238737576038),(494,9445818464105128927276),(495,3925334070533581607396636953800405213100843025),(496,11437260579666835849238),(497,1148550411030347878),(500,15385093512616009605145),(503,35667112104275345685118998),(507,7121226922909756457096),(508,7416460396481895006304),(510,85837312131222542831796244),(513,436889300391919657),(527,72845455346594921403482248),(540,38689611003644221059383322),(542,21269615559050744104914389037461471264),(544,963873136809689239),(545,9445881516151193387105),(546,316946805605955140175805095968),(547,842268798232952860),(551,1837677563767128154),(552,572019281257758793),(555,8191327264457543041126),(557,3837359667077875990573),(560,1153027619761291408),(567,824251101054394471),(573,140200551833744),(575,72846599040244785240850534),(579,139652943274081),(580,824246703007883400),(582,106390194929467784754864153),(583,124823767838736630331809827),(584,94902964506261946789781533),(586,442408),(587,703177749821687039593298403340),(588,1711438234728751149),(589,10872856604),(590,15532644949406639489060),(595,15237587135462965174319),(606,792320313167218020417991319569),(609,111225898279992691584770089),(610,242662544862056434120058617881),(612,1711438234393518171),(616,132504104689760),(622,118210990497894),(624,13423403111),(625,14362927207),(627,69825498636348),(628,124825944586065274565083158),(629,1153027620029595692),(631,7933005275836261277832),(632,235304079204444),(633,911162558709718157058575245329),(634,83569393999945),(635,102814336778268),(636,7896107242853703024720),(637,911162558709718157058575278097),(638,71335257271255916770066476),(643,1049460773398061206),(644,999917328266346633),(646,9408807860375689306208),(653,6896331258171544282511513995165716),(654,132507057872940),(655,222658218901580),(656,16108069083),(660,186923084349460),(662,3984911099469519806484),(663,83567246254121),(664,4722938502151640956966),(665,8892402617899344486502),(666,1144045712696524903),(668,140203907735654),(669,130857454583910),(670,1148518521233457296),(672,77380144857965164930744496),(675,127556637737062),(679,255041945254910236869049860121),(681,130857454321766),(690,534855084113542883418353852548),(692,132505178579040),(693,31132422678500987499855913),(694,111225898279995991730266153),(695,132505178546272),(696,114912455172192),(698,132505178087520),(699,96718234826099057001685033),(703,12544222869320035352644),(704,115457138711701987074515035),(706,1603343596663447593),(707,195720653381637),(720,292183471422314553749837234226),(721,8892235975917911220369),(723,7748454937760345490329931776573502),(725,11585001168741595570202),(726,7084410014100092207265),(727,108203030288100961160831010),(729,128657692794976),(730,6014115999072938770436),(733,8191327264457341788313),(735,7969961822626277163154),(736,1144019321196298385),(742,106390194929471083759804445),(743,1085473623806574636),(748,572010483889315881),(749,130855172620390),(750,119311441666144),(751,119311441272928),(753,67400824456238368865796121),(754,119311374549089),(755,12544222869869724057668),(757,119310434631777),(758,1085473623336812588),(759,229256765210721),(760,38385719310234436111564804),(761,6896333734051585923732026389897232),(763,316945294633148062626432286749),(764,15237433993832704917530),(767,13904159725234159616147472),(768,520007953307687208185576295438433829502996),(770,77380661380310574146781228),(771,1080995317913337959),(775,1531277205526126612),(778,100067035111527),(779,871548477452536439868466921501),(782,1531272257321148445),(785,121510732996704),(786,121509793472608),(787,121510666272865),(788,3984911099470056751124),(789,121510666215580),(790,12618104419557713690646),(802,1062952328209129516),(803,132506789159014),(805,77379333097628834548940896),(806,140202699612256),(807,140202699579488),(808,122609976205408),(809,140202699120736),(810,128106527785063),(812,576522880885121097),(813,69789662610405076845129225944647032887),(815,141304291786849),(816,881516071388733438319091327001),(818,106393699810843989130215456),(819,29319845722926171793399868),(820,128106594902118),(821,122610379333728),(822,122610379268192),(823,141302211256416),(824,122610378874976),(825,122610110832736),(826,122609573568608),(827,141302210764896),(828,121510599204960),(829,141302077005920),(830,121510598811744),(831,121510061940832),(832,9445732885817342951520),(833,1085498916467212390),(834,9445732885817342558304),(835,9445732885816805687392),(836,9445732883617782431840),(837,9445723876418527690848),(841,140203773485158),(842,140203772993638),(843,6652910155277407963938611938967577),(844,84628054252212832490905608),(854,132504104607788),(856,7748752017072907241802323309821983),(857,132507191599206),(858,1878051627047657497),(859,414375151082479641),(860,3911115109376612048917),(862,52174348958161561623996222775486554128),(863,132502896582758),(864,1148547113166618726),(865,1071984266945257574),(866,8892402610752518905958),(867,7969961824275611672678),(868,1212453),(869,869295343665283174),(874,51510160858682525777925392121121079300),(875,208915800096865),(876,777445085198363844808911486980),(880,1153061708513927270),(881,1085496718383169638),(882,1085496717242605670),(883,1071984269093052518),(885,51510160841351062479952819752490106884),(889,7748454938063093782830976095666278),(890,1085496715362746412),(891,94019519832167),(892,104465886896230),(893,2576158206762293985638467903086633),(894,7933005282983690838118),(895,15237506060223909740586),(898,1044943977483362406),(901,1603343596932366372),(902,1148550409621127270),(904,1603340298195673124),(905,533626229108555371966696229086666397777950),(907,107606942240636057716105236),(909,855784544313311334),(910,316946806048798606130158084137),(913,67103500528892382568128608),(914,77380661380311125581176934),(915,1148548761762881680),(916,130307833036845),(918,119859318120492),(919,53199008694704855395106860),(920,3984933617468998950941),(924,2292187135104995111894308496736260),(926,11585127268431583174698),(929,869287647956238380),(931,1148518520562253926),(932,963870936511217766),(934,540415588130428418858223601302723918708752),(936,100616253915238),(937,8560181062994285076582),(939,855786745819889767),(940,7748752036719759636511760218554455),(941,70124412945220525681082471),(943,1071984266005733478),(945,59155027310614887743848137279115378769),(947,1085496718383431782),(948,77379222318058808989089929),(951,1022608594870200251660183732279),(956,1148550411701239910),(958,1044941227764547628),(964,77380144857966264442232928),(965,77380661380312226972106944),(972,292180145990722748704585056264),(976,1927605518277951538),(983,3984960639067233001494),(984,463918595274416136),(991,761200156850913382),(992,1711438234393206829),(996,125732122559045669837373448),(997,131403116462125),(1010,6899875010021461950508),(1011,106115422699664),(1012,106113677393948),(1013,1153061708514443366),(1018,141304358903904),(1020,141304358510688),(1021,141303418986592),(1022,17046626407),(1023,968384431072108646),(1024,141303351869537),(1025,213857293451268),(1026,3345258796717459880927393157022775789674954756),(1027,216056316706820),(1028,27202085455049552476389380),(1029,218255339962372),(1030,220454363217924),(1031,220459195646028),(1032,129659803073003585993244677),(1033,224852409729028),(1034,427412266665259512823777056977336614010909),(1035,127241951433774327643832325),(1036,316941969976585269987223273497),(1037,3481897),(1038,217706389553168),(1039,9445602257236141596832),(1040,213858098855952),(1041,3547417),(1042,11074158632),(1043,1603343594650181673),(1044,3837319124234996654109),(1045,3252489),(1046,576520131770032153),(1047,93696436957031684169343001),(1048,3984911091223182516260),(1049,3350797),(1050,126033542186047456325828627),(1051,215507366297616),(1052,32644576090710052696334368),(1053,1711438233319514157),(1054,11007139993),(1055,224853215133712),(1056,126034132481866612198375459),(1057,567637513113566328311248011565992840994824),(1058,124825206662251983023669283),(1059,15385007946422381330458),(1060,1153061708514181222),(1061,14646840908510499323908),(1062,115457138711701983852896303),(1063,995408229403279404),(1064,12482699315),(1067,106114751643692),(1069,72846340704750863910158489),(1070,208915800137788),(1071,819752450236145829),(1072,7932969250889076572204),(1073,1148550409083887660),(1074,1022574139672517851304826462226),(1076,100615985504321),(1077,15237542083521692524599),(1078,7416352316139158839398),(1079,3547421),(1080,1153054008711315500),(1081,51676294157459448710409509743437750292),(1082,1085473624411103334),(1083,1153061705292709932),(1084,128654337433645),(1085,8892235963821471334553),(1086,15680227917992938979370),(1087,1878065922376876082),(1088,1896080320886358066),(1089,104466155331628),(1090,1148520721598849171),(1091,65289927264465261402693734),(1092,1153054008711536823),(1094,1153027620230996012),(1095,13135613066483088302100),(1098,3449129),(1099,77380661380311125379850342),(1100,12101960377062723493896),(1101,3547433),(1102,3219755),(1105,3350827),(1106,1044953324540182630),(1107,107600891965304851758071852),(1108,208915733028924),(1109,8892235953375036973100),(1110,3547437),(1111,14093889002891697938487),(1112,14093889002892771680311),(1113,93696436957031684236566569),(1114,463042168869555217831149330476),(1115,2596415853635818984324789850046493),(1117,3449143),(1120,3547447),(1121,968374535467466848),(1122,3383611),(1125,77380144848939819975647328),(1126,11074158636),(1127,8560050448709150900326),(1128,103368729025237493637333062),(1130,3350845),(1131,8892235962721959706782),(1132,3350847),(1133,1540282755446136857),(1134,572019281995604009),(1136,77077913330994016383402080),(1137,65289927264471310797054048),(1138,129205166882860),(1139,3547457),(1140,92370050900013),(1141,77379443782593027605930080),(1143,3252551),(1147,1153027619761160236),(1148,10268745772),(1149,3514697),(1151,131403519107230),(1152,33854018603831622046941230),(1153,217710416576588),(1154,1148536115768270944),(1155,3481959),(1156,224307486343244),(1157,3481969),(1159,8707723487087766544428),(1161,3318097),(1164,65289410742128094764662880),(1165,3449173),(1167,1153027620029784108),(1169,3383639),(1172,3514711),(1174,15054254601830893584474),(1175,3006801),(1176,216061149134924),(1177,132507057733676),(1178,1572991),(1179,869299743725199456),(1180,72242025639121463295442988),(1182,77380144776890474221011040),(1183,1531274456679915540),(1187,3514721),(1188,1153027619291340896),(1191,3416421),(1192,3449189),(1193,3121509),(1196,3383655),(1198,3449191),(1199,1860051524471373874),(1200,9445881489757947297836),(1202,7933005275835791048769),(1203,93696104703966974746763283),(1204,72845197015620544632070284),(1205,8892199942721368752172),(1208,1062946280021901356),(1209,9445818439365110669408),(1214,572019280921731097),(1215,240180014953599022960417603596),(1217,3800425643784695857172),(1218,1531274456746663955),(1219,77380144785897670455730272),(1220,5192928280800613703011138469568608),(1221,106114550341728),(1222,117659959255191),(1223,96718788228421268019585049),(1225,11437553315291949621286),(1227,572019281995989030),(1228,89463204128345290954842120),(1233,3383679),(1234,77379370009135229238321248),(1237,8154447287659701805158),(1242,633891799114804268322138554464),(1244,229254348775453),(1245,6715051727732219510813),(1246,1966189),(1248,4722875443507634708516),(1249,229256765079597),(1250,1153027620230996064),(1251,77379222417164391754752096),(1252,7933005268139209949286),(1253,1603340847884378153),(1255,1603343596730949653),(1256,1153027620231143593),(1259,1148524018119999532),(1260,86321126219820),(1261,77380661380301230378369121),(1264,9445881516150118727776),(1265,1603389776487841895),(1266,106115422830736),(1269,871548476862213607912668135453),(1270,77380144857947019230388369),(1271,6937351636592926365221033232228383),(1272,108203030288100962167349295),(1273,103366736637259346346434585),(1274,869297544702001255),(1275,11342749842),(1276,58337681383400570451329068),(1277,8032626523360409320044445078839337),(1278,3911115109376611991556),(1279,3416405),(1280,1531307995945508937),(1281,3481957),(1282,3166831054731258442075770483596567635896172548),(1283,16624242828372074685399044),(1284,47189459978138878384724701075998933008),(1285,1711429988056309820),(1286,972895727683575904),(1287,3383607),(1288,8892375574860163776614),(1289,4058770141604397555753),(1290,65289410742100056613847109),(1291,3416445),(1292,7932883670949271076960),(1293,27203635112165480195047428),(1294,2080960),(1295,633898146602546543632504447144),(1296,89464347826474012186451973),(1297,17248952416),(1298,3514709),(1299,1085473070158446655),(1300,9445602263283522601104),(1301,579414275919304368436798357548),(1302,106390194929471083826642973),(1303,487303957775044286251988678992109318160400),(1304,8458747756317574252873705974808580),(1305,208922041385068),(1306,107606942200097060577058821),(1307,1860051523867394098),(1308,3800358072196555677721),(1309,208915799744541),(1310,115457138711701987074170927),(1311,38689980100672875565383730),(1312,13422633001),(1313,3449175),(1314,408356786708634687487125243530309047394320),(1315,12482748461),(1316,16106987561),(1317,132504104656992),(1318,2576133445845482112215359924133929),(1319,534854781218009700555769921681),(1320,76774722334612211303628872),(1321,100065961246871),(1322,83567782993929),(1323,1085473625820438688),(1324,7416352313939464454240),(1325,106390194929471083826913309),(1326,2596462901704873439102631173144624),(1328,38689205319407381657387040),(1329,4722852922212842242084),(1330,5192893615759652064746497064616032),(1331,38689020721344661034500128),(1332,77380144776890473952575584),(1334,3911115109377417396240),(1335,61147084234342491280401618561539637278),(1339,77380144857964063808299177),(1340,119310501748822),(1341,31434580337416751982870540),(1342,119310501748832),(1343,96718788228421267281387537),(1344,195720318345289),(1346,1783461189855322142),(1347,9445881505702946807952),(1350,106114751733918),(1351,95668317397088),(1353,12819243169),(1354,17046708337),(1356,106115691405456),(1360,229256764817437),(1361,38689610994630423795236876),(1362,102815746965567),(1364,208915799703597),(1365,1004424227301081185),(1369,84628054252205136379322373),(1374,106115422937238),(1375,12987016787981637386272),(1376,1044931881915932808),(1382,12550676639),(1383,14093889002891899494462),(1390,11584848045254686203930),(1392,999917328266346598),(1394,8560149534498828394632),(1397,11437553315291949621270),(1399,316945294448680622989116833824),(1400,38689020721344111211577376),(1401,1076487866035806344),(1404,1531278305306116116),(1405,12618104422856315822102),(1409,128107467563177),(1410,911162558709718157058575302673),(1411,111225344855152483302383633),(1415,132504104607902),(1416,132503030800542),(1424,38083487868852574695440400),(1428,32644797411105990808772644),(1430,38689611017154469984395312),(1432,93695551328666912121307177),(1433,118209782268057),(1436,128655344099495),(1437,93696104717478324525719593),(1439,11275149415),(1440,8052849504587070771455789512204306),(1444,3578997143861528338457),(1445,84627500849882925092773908),(1446,12281438247),(1447,118210252169369),(1448,1531277205794529300),(1450,15385052980216275869701),(1451,3763523139640452431888),(1458,118209782268051),(1461,12281438231),(1466,33852911664062715025145872),(1470,93694961032856553415655449),(1472,316946806196426608513775009840),(1475,4722762844720790216729),(1476,3984911099470996275220),(1478,16624427273292065200537604),(1479,1531277205526167572),(1482,3984965144864071508004),(1483,576514084456333332),(1484,141295700803680),(1487,1711437683899203613),(1488,109961968525449),(1491,8560194570494699421849),(1492,693273021577830176428195479560),(1505,195719982325801),(1507,12618469227620272365590),(1509,93698798140271469724581929),(1511,106115691372688),(1518,3984911099471331819540),(1520,999917878961709203),(1521,1603338647518871573),(1522,12550750271),(1523,972864941223780499),(1526,121510666272797),(1528,1153027619291398207),(1534,132506788896870),(1535,38387305910397901178519568),(1538,8191327264457341984921),(1539,4722780862419378339860),(1542,118210252169375),(1545,93697912912762798707499058),(1546,118210252169363),(1548,12101460469257546833928),(1551,62870636594532526574338181),(1552,732891937394538162075562434568),(1554,1612349146650828841),(1556,1148548761762881719),(1559,16624242828369326241873924),(1561,767561209928672056132652630020),(1562,9933307944),(1563,124825391197256061586694185),(1566,32038231518424479794610180),(1571,316951037621046507327889727529),(1572,1531274456746631187),(1573,742796666782169733297973993489),(1574,8818030112621461872681),(1577,46524764840704485379734106967715774468),(1579,693275741697817789794676277265),(1580,38387305919409498479771664),(1582,111225898279995991730429997),(1586,14093889002892973367358),(1588,13422633063),(1591,1531277205123080217),(1597,13134568226422138445865),(1598,1603338648525545477),(1602,33853834064321745101848592),(1606,94902890714777103984992275),(1607,8191345279406278180960),(1608,100616455266451),(1609,17047404663),(1610,519997982231509345931538905589624137261076),(1611,111225898343048035982704688),(1612,1531277205727543316),(1613,14093889002892973367390),(1614,102815678955548),(1615,14094172730220193169518),(1618,104465886814355),(1619,14500744185532438495268),(1622,115457138711701987275530287),(1623,576514083516809257),(1626,1860056471602683930),(1630,118789506040538483340754964),(1632,106390195064580722116984864),(1636,1603340847951454243),(1637,1765480877145907216),(1638,1153027620230922289),(1640,408383371633673369426913821555890445221892),(1641,693273020434064475570141560849),(1645,945851177082421079851427061822),(1647,4103511359879034376755541690397597659153285136),(1651,93696104717478324525588505),(1657,89464347826477860678475781),(1660,125731532119093731555180552),(1661,6287839149721668752245907385352196),(1662,732891937394538163725098360867),(1664,59485244981182859578353124869625102340),(1665,911162558709718157054817083409),(1666,208915800137805),(1668,140200686051478),(1670,115457138711701987275923518),(1671,693275741697817797491660365832),(1681,445905846233350148),(1682,12752183335),(1684,1603340848153296964),(1686,693273020434028447872634224648),(1687,208915799695389),(1688,89464606297072073175277604),(1691,14462751817976563679278),(1693,106390194929469984315006999),(1697,1603340298195673129),(1701,1783460091014864912),(1702,316951037621258178709802115113),(1703,1531277205123047444),(1704,1896074823730921540),(1708,106398091230327483512053785),(1710,703177749821822150881258446868),(1711,1585329197751148561),(1712,4722852924960278781972),(1714,28412966773666577981521945),(1715,38689795660247137687805993),(1717,576510785988624444),(1719,977381735259152537),(1720,3984965144865950695484),(1721,107606942218111462241017897),(1725,1603338648525578281),(1728,4722762837024208822297),(1730,576522879609831460),(1734,38689795687284131567730736),(1735,316945294448680621889336770592),(1736,4169428062209994760233),(1738,1058448727910678691),(1750,886396504000045374724523704324),(1751,633902376219525147458331271326),(1755,1715936335791538226),(1756,572019281995726896),(1760,32644834493765666227241028),(1762,1153027618821636241),(1766,10268876828),(1768,767547911855336759653988171780),(1773,534854781217969167059612000392),(1777,2892087),(1778,7969961822626277163157),(1779,96718788228421268019740717),(1787,106390194929471083826618393),(1788,1044943426788049029),(1791,38387564236874176417480720),(1793,1711437684973338684),(1794,2596428236361126799462843017461789),(1799,106115624206369),(1803,216056316764181),(1806,855786745819766828),(1809,12987084341976450203673),(1811,118761684787223),(1814,208913719369788),(1822,11342610476),(1824,84630747620963331917119496),(1825,229255422902332),(1833,8892375584755768672420),(1835,108203214755541699262816303),(1836,972864940955304072),(1842,107606942218118059310743572),(1846,105015105847459),(1848,97318457319579),(1849,1044928033423917201),(1853,972865490711134341),(1857,117658147291287),(1858,427409607925309256478187207586675196837904),(1862,8560194570494699405465),(1863,869295345074593936),(1864,13208400243661858463782),(1865,11437553315291882373142),(1867,229256764817453),(1870,1612358493171146790),(1871,124826313813703816762564663),(1872,1603343596999467044),(1874,195720653889572),(1882,576522881623097380),(1885,1720444883154165822),(1889,115457138711690440658608183),(1890,572010484828938265),(1894,824228558381310000),(1897,1044931881915957381),(1901,4722852928260760215612),(1903,34156139337722495504719897),(1905,3984893084521254330393),(1911,871548476862218111511356252177),(1913,4523294292652128203156230259589152),(1917,1715933587683483684),(1923,968380035039084688),(1925,106115422937254),(1926,8560194579840548241553),(1928,963875335832797335),(1938,89464680079549716725309476),(1942,1711438233655009309),(1944,38387564232380474274054192),(1945,140203907358880),(1946,402911603534287470364420850797956930076676),(1951,13208440776058034642985),(1953,303125),(1954,229256765210716),(1956,3837337146880715882541),(1957,13208332675371313324073),(1958,693275741697817789794676293649),(1961,1531277205526052884),(1966,11806353092076257083421),(1971,60453338393663073563123860),(1973,11437427216151650689062),(1975,436900846807556125),(1986,13422501913),(1987,1603346895869419561),(1988,13134590746619298521124),(1990,4169450602749931757588),(2007,32154463441854623898315459030581878920089226690576),(2013,16107184193),(2015,15385052985167501140004),(2019,905319193217540233),(2020,2875661),(2025,5977452229146098933896),(2029,7969961797884983795848),(2030,1153061708313092311),(2031,106114550341785),(2034,140200014766233),(2038,8560226109437932511365),(2045,4722875438011553226781),(2048,10872889493),(2049,209464213692489),(2050,900812295524974729),(2056,1787951594537631748),(2060,29015916919841163728584713),(2066,38689020824939547897372701),(2072,972878135094853780),(2073,972895729294188692),(2080,100059920670761),(2081,105565330546729),(2082,105565331456057),(2084,981887534513750162),(2086,63473233261631437804505800172007309328),(2087,8560262138234951475336),(2097,11007107100),(2101,1343509),(2104,115457138711701986202050622),(2106,972895729294188646),(2107,106390195001530327132381216),(2114,1085498366510047334),(2115,100066832949305),(2117,174279707279436),(2131,7969961801734012739720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2264135 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c44ea88631491 0x1282027c023085e 0x20e24285f7144e 0x27ec24e8985035d) (w 0xdc415e81f30b8e 0x266c473891b0106 0x273411c87bb1342 0x187c36686e713be)) (q (w 0x8c29c86c52082 0x191406289d28107 0x80c53340cd83e6 0x29f44c440ef8c3e) (w 0xdc41cd80ef1446 0x20c3848721019a 0x1b343bc8299139a 0x14e43629041009e))) (q (q (w 0x1a2a041ca490046 0x29f454787250332 0x1f7c3f889e10ade 0x1de414c81950106) (w 0x20e01186cd1492 0x20c4ea8fdf1e65 0x292436687790532 0x44c81840838046)) (q (w 0x2e641b880ef210e 0x3c44b878d0fbe 0x1ef42b38545099e 0x275480085390ec2) (w 0x171c33340cd847e 0x187c3b087bd1732 0x2a4c34540ef8af2 0x3bc22188490f22)))) (q (q (q (w 0x1b9436089df0a02 0x14e40ca862b0a4e 0x3be11f89d50976 0x1c2431785c7116d) (w 0x1e2c3f587f113be 0x187c29c89e11fba 0x171c812419993aa 0x277a0cdc61f0af2)) (q (w 0x1f7c5cc819b0dce 0x275406680ef0332 0x1d843de84bb047e 0x18bc53040cd8a72) (w 0x3be10187df0c3e 0x3164e690410189 0xf8c393847b13a6 0x1ef45cc85c701de))) (q (q (w 0x277c01185390ec2 0x18bc820843c81df 0x80c2e3833d086a 0x1b8442487eb0fe2) (w 0x1b9c4ef80ef13c2 0x14e4366823f13aa 0xeda0ccc61f0046 0x15bc329839b06be)) (q (w 0x66e24289db03e6 0x66e0cd823f13a9 0x1fdc2e38f6f13a9 0x1ef4317819b1732) (w 0x3120cdc9df0ec2 0x2e643fb89d50e8e 0x1c9c4e987610f7a 0x33415b81990336))))) (q (q (q (q (w 0x1b34153804f0106 0x1fac0118a490a72 0x33415b81990336 0x1b3415380230106) (w 0x3a0ccc04f1492 0x13743ff851500a6 0x1b3415380cd0332 0x20c524804f0046)) (q (w 0x1b841af80968107 0x80c3f88aee819b 0xed43eb89d5086a 0x1c941b88709019a) (w 0x2c82066c5390f22 0x27ac0ea8351148a 0x251c252832714b6 0xfec15f88e7115a))) (q (q (w 0x1eec6c789a1133e 0x80c30f80230f7a 0x1f7c1b883ad0e42 0x26401187f713aa) (w 0x21f41ac84a48333 0x208434882f506ee 0x158c488890d1016 0x14ac0738639190a)) (q (w 0x165c4c28a5b13d6 0x239c48d89470b2a 0x26844cd899d133e 0x1e3438487bb0e62) (w 0x1d8436680990332 0x1f7c2bc861f0a72 0x8c3fb89d50406 0x3343fb89d501de)))) (q (q (q (w 0x13c27286cd0a06 0x171430f80231492 0x20c53e85e114f2 0x13e0118a490e1a) (w 0x1eb44fd83911095 0x20e4e690410022 0x18c4614880513a5 0x22b426985a90c5e)) (q (w 0x2684289837d1246 0x14e42b988ab132a 0x1a8c26389e70f76 0x1b3436e86a1099a) (w 0x15e42e289b70046 0x29f43f8861114f2 0x3ec02c80990976 0x35bc3a3805902c2))) (q (q (w 0x13c4db80f30046 0x246c0418596819b 0x26844cd8a0f11ce 0x1a8426687bb132a) (w 0x1714027812d019a 0x1fc43088a790af2 0x108c716408394fa 0x1eb41df8880819b)) (q (w 0x2754092808281cf 0x1dc317841f1852 0x3ec00784d30b52 0x15cc7e984890a26) (w 0x26dc6b7874700b2 0x279c29c8533009e 0x31ec7c486cd0046 0x178400d825b1786)))))) (q (q (q (q (q (w 0x12ec4a88a430e42 0x29f4308891b0b2a 0x1de53c85790b8a 0x13c2928b39114d) (w 0x39c405789b70322 0x25c7e384891fa6 0x35c652829d03c6 0x2334089846f1922)) (q (w 0xf3400d82a704ce 0x2e3c4e680d900ee 0x171453e857901ce 0x1de4e989511236) (w 0x20e02c822d02d1 0x40cc461840302b5 0xf32077c01b13be 0x11bc4664125919a))) (q (q (w 0x64600d82a7079a 0x8a44f38ffb136d 0x15e42f285ed0cf6 0x27742e287df0b3e) (w 0x23d444c85c28333 0x230c3088fbf090e 0x17144ee819913be 0x40c401c8059015a)) (q (w 0x44c06b84890046 0x12e412888cd08d2 0xea411583cd095e 0x6660c8801b0d96) (w 0x26f427e8b990c09 0x66e4f487090e2a 0x187c0cec1bf136d 0x2dc0cd8d710c06)))) (q (q (q (w 0x17941168489015a 0x6c27284c10dbe 0x40c42e287470126 0x3bc2cf81910226) (w 0x233444289d30846 0x275449a89e9079a 0x16ac03b41918332 0x38b44ca899b118a)) (q (w 0x3bc0c889dd14fa 0x5ac21a89d30846 0x35c65288852062 0x27541e688cd0226) (w 0x3be0cc893513d2 0x982041ca7d0105 0x6463a8829b0236 0x1f7c4ea81ed10ed))) (q (q (w 0x274c79680cd140a 0x31f4384871f0c8a 0x2640c8868d1502 0x27a47f2853d0736) (w 0x400411c80d9173e 0x290407989b70c3e 0x21bc13d89e70036 0x266c48e8a031242)) (q (w 0x3bc4ee8a011236 0x274c4fa81168333 0xa9c217842913aa 0x287208bc9b70036) (w 0x66e70e847308ba 0x28146d684c70b35 0x25445998a3504e6 0x277c4ac886f1236))))) (q (q (q (q (w 0x26544d0899b0132 0x80c716853d172e 0x27544f488690fe2 0x187c11c80d9126a) (w 0x13940cd89d3136e 0x3cc80081170332 0x6a600d86d301de 0x11a442b8153095d)) (q (w 0x277a0d5cfe51a12 0x27a43fe84e700da 0x45c0cc81a90356 0x2752036c0ef01e6) (w 0x1f7c3f889e910ee 0x54c4ef8b9709ce 0x36403687510236 0x3bc0799001022e))) (q (q (w 0x5c40b6873880db 0x103451a8717078e 0x231448d89510812 0x21746c689951336) (w 0x26f417486dd0716 0x93c21a89e71f76 0x6c14d86f90322 0x46e30f823901b2)) (q (w 0xa142cd8a1513b9 0x138c0aa81570af2 0x36459983f513be 0x24fc28689de82ab) (w 0x166a0abc9dd09c2 0xa046d684e3142a 0x55c2728a7d00b2 0x254451a815504e6)))) (q (q (q (w 0x26544cd89591236 0x3cc4db823901b2 0x400429e822d0126 0x24620aac01b0da6) (w 0xa044b484e3005e 0x1e4c32a8a7d00b2 0x3eec38485750736 0x55469787b90fbe)) (q (w 0x264049822d0236 0x27544f488690a7a 0x187c00d82a7126a 0x40041338117136e) (w 0x66c4e980ef01e6 0x84c750402f80da 0x22a44cd89511d9a 0x1f1c6868bfe80b3))) (q (q (w 0x1be436584350132 0x277c6498cad00b2 0x1c5c4ee8a7d11c6 0x268c48d8951111e) (w 0x1f8445489951336 0x27a401189e7137a 0x1b401781ab0bda 0x26dc30f80d90036)) (q (w 0x3bc0799001022e 0x98200dc19b13a6 0x64c1d586e11b5e 0x1b648289de805f) (w 0x395c777816d107d 0x25644a3890915ba 0x267c387871f118a 0x3b6c6b58af1132a))))))) (q (q (q (q (q (q (w 0x1fc41018e2d0ba6 0x1eac260861f085e 0x38f2077c6d10d1a 0x121401740f3a002) (w 0x45e02689e91446 0x149a08dc9d3018a 0x288c08689e107ba 0x100c0aac6f50a72)) (q (w 0x1344f4842f0236 0x1fc42118cae8237 0x2334075811713a6 0x6c08d89b7107a) (w 0x274a08dc04d13d2 0x574075894d186e 0x273441e8251119a 0x55e02689e90036))) (q (q (w 0x3d2c4ef84031209 0x9440ae894d12b2 0x55c4db842f079a 0x26fc822811b09c2) (w 0x121402689e901e6 0x2774800801b139a 0x33041a28a6c81e7 0xe40b081ed1fbe)) (q (w 0x170c2698c19008a 0x277c08a80d7090e 0x1c3c38f86b10eb2 0x298c47a8943134e) (w 0x130430885d31f7e 0x9443d38a410fc6 0xf344f489bf001e 0x218c3568e3d11f2)))) (q (q (q (w 0x277407989d50bda 0x116800801b139a 0x1d62079c59f14a1 0x248c52189411352) (w 0x211c1378c848237 0x2a44d38a1706de 0x18dc3f187590cc6 0x742cb40a98af2)) (q (w 0x27fc1628ec30486 0x283c4d18e9f196a 0x5ac05489411286 0x46c57d80fb01ae) (w 0x277c2e386370af2 0x30c3f1861101e6 0x8c00782510f4e 0x1ab447c83cd13d2))) (q (q (w 0x6c4e685ed10c6 0x26fc27290010ec2 0x26da054c045027e 0x28ec4e980f381d6) (w 0x8da066c7f1019a 0x27ac7ae8d23087e 0x10bc1018f6f097a 0x82c4e980eb136e)) (q (w 0x16542cb801d098e 0x239c48d894713de 0x266c4cf8a0f1246 0x1eb406689951342) (w 0x15e430887f10186 0x40041e688cd0b8e 0x4fc82289d5137e 0x2a449a89e9008a))))) (q (q (q (q (w 0x1e3200ec01b139a 0x1414499839b0eaa 0x35c0ec8fc70a16 0x58c1cf81650086) (w 0x23344ef8a79022a 0x11480083cd003a 0x76054893513d2 0x27a43278a8711c1)) (q (w 0x29f451180a9126a 0x742b790010106 0x15e41a64043808a 0x45c4e983bf086e) (w 0x277c51189cd021a 0x27a400e80830086 0x2a449a89d5208a 0x4004022813f137e))) (q (q (w 0x134c036401d8036 0x99c1e640438af2 0x10c2b54045803a 0x26ec511802f069a) (w 0x27344e983bf086e 0x1214821804d13d2 0x554032897e805f 0x93c1cd82a3063a)) (q (w 0x10540c584351cda 0xbc18290490836 0x3400d82a72086 0x10bc242804501b2) (w 0x74133883d136e 0x274a017c04d13d2 0x10e21a84371106 0x2a040d1886f12ad)))) (q (q (q (w 0x106c384806502d6 0x2a618286450fca 0x1b426085c91305 0x2a44e983bf01de) (w 0xe9c0a789dd09c2 0x27a401789bf027e 0x6c4e6804d085e 0x26dc022861f01b2)) (q (w 0xbe00e8267107a 0x2a04796870912e1 0x247448d8a031336 0x93a036c61f16a2) (w 0x2a618282090546 0x25644a88c7d1b59 0x3cb451f89951336 0x2a44e983bf0852))) (q (q (w 0x4fc4df802304fa 0x8e4346806d13ba 0x1e9c356861f04ce 0x17b43f1801b139a) (w 0x1bca011c86313d2 0x56c4ee89a30c8e 0x139c657899513be 0x1b63f184291e5a)) (q (w 0x277c50084dd13b9 0x26544cd81231236 0x1dd4384853b0dae 0x274c0de86450efe) (w 0x8c43a89bf00da 0x1ab44f487a70fc6 0xbc4ea85ed10c6 0x20f44db804501b2)))))) (q (q (q (q (q (w 0x6c4e6801d04ce 0x14841a08096803b 0xa64396841b0316 0x2c006830500fe) (w 0x2c146a5402384ce 0x161c4eb880b0fda 0x5bc4df89d50dba 0x103c1ec89e9086e)) (q (w 0xc1c59c873d0812 0xefc11c89e705d2 0x2654462801b139a 0x2674485899b12a2) (w 0x10a430f89bd0f72 0x26dc00e802313a6 0x32a017c267107a 0x277c0ad88570232))) (q (q (w 0x1fb40628b9713aa 0x30f2022c9dd0852 0x1cf464b873f0212 0x28344f489df1d26) (w 0x6c4e6885713ae 0x10c2bb406d86e2 0x2a540368f308087 0x10c4ea89d713d2)) (q (w 0x1b742c3804514fa 0x93c139828f137e 0x6c4e68371005e 0x26544628a0f0472) (w 0x267448589a111ce 0x279c4a8888f13ba 0x26f43dc899b1236 0x8c4e984290c3e)))) (q (q (q (w 0x99c41e89b7003a 0x1cf4174872e805f 0x275c25789e90b82 0x120a022c83d045e) (w 0x12bc25c8e6d0fa2 0x32c2dc81530232 0x2e5c4ef815b09ba 0x6c4e680450fda)) (q (w 0x27744ca88c50016 0x246c4f38951111e 0x187c4de87b91336 0x7401189d30852) (w 0x364017883d136e 0x26fa017c267079a 0xbc4ea804310da 0xf3406c888f13ba))) (q (q (w 0x239c4f3801b139a 0x266c4a8891b1342 0x10a430f89bd0f72 0x26dc00e802313a6) (w 0x281a011c267107a 0x7c40ff82cb0b0e 0x734222889512a2 0x30c07589b70c3e)) (q (w 0x274c1e68251119a 0x410c1c586dd165a 0x27a44f3801b139a 0x744ea8fbb126a) (w 0xbc71e89be805f 0x8c800801d137a 0x103c2248c3c805f 0x35a021c3bf0b56))))) (q (q (q (q (w 0x10c0b585f511a2 0x204c43288f109b2 0x1ffc2c386af13be 0x2774462892312a2) (w 0x1a4434789951336 0x21746c287950f36 0x10e06186dd1382 0x1fb454a896110ed)) (q (w 0x36144ee40458fbe 0x12bc231865f0106 0x8240c48fdf0752 0x11402189d30616) (w 0x26fc00789bd04a2 0xbc71e88f9079a 0x744f3801b139a 0x2772017c0232002))) (q (q (w 0x187c04187b31df6 0x22d423189b70cbe 0x3f7c04883a9095e 0x279c18582090312) (w 0x2334128801d137a 0x10bc0794043879a 0x1b649a89d513d2 0x279c03680450085)) (q (w 0x10e1e688cd003a 0x171c40180e90b2d 0x277c2c38cc90af2 0x266c3ff8a2512a2) (w 0x184436b89dd09e2 0x1b74061812d04f6 0xccc19b870680db 0x6e40da83610b66)))) (q (q (q (w 0x58c5f3898d012e 0xf343ff808314fa 0x177c2b2407f8442 0x1fc377875309be) (w 0x26dc4ea804500da 0x10c4e984290846 0x26f413488cd137e 0x6c01783cd11f2)) (q (w 0x8c800801d13ce 0xe8c29086448047 0x274c017c0a90e5a 0x10e217842913aa) (w 0x120432282b10545 0x62c2908e6d0c0e 0xbc127841b0a4a 0x274c182872d1106))) (q (q (w 0x1a9c00f8d0110d6 0x254438b8ea1111e 0x26544cd89591236 0x1b3c34680430f76) (w 0x26dc06c89bd0c3e 0x3c41e83cd0472 0x1eac00e89e7119a 0x23e400d89cd0046)) (q (w 0x275436b89d6803f 0x266c74e8f2513d2 0x254413e89591136 0x3a944df894d12ae) (w 0xf344de825104d2 0x6c4e6801f01da 0x6e011801d13ce 0x279c7dd804513a9)))))))) (q (q (q (q (q (q (q (w 0x6e00e801b003f 0x14e2011c4dd0a21 0x15d41bc87930caa 0x279c04889e91732) (w 0x1b4c0278a40805f 0x2e644f089328087 0xef2022c9e913ce 0x290422d404f86fa)) (q (w 0x1b6308842713ba 0x202c17883c71919 0xc9a03fc81d14da 0xf1466488450566) (w 0x2a612d869105da 0xcc4e487bf1bf1 0x17453c86fd1cb2 0x73c26e86692002))) (q (q (w 0xe8c18e403393be 0x22c24b86d88187 0x5e474240c5877e 0x3a63fd8972819b) (w 0x3ae1d887fb1291 0x1ed2077c64f13d1 0x1fd44f440f39b6e 0x2a3410c90a68213)) (q (w 0x139402e815b1d1a 0x7f40d2410d8b3e 0x4a4165411781c6 0x4664ee8a410982) (w 0x48e1f8826307e5 0x1242094c64d13d1 0x17241f7413f8876 0x54e3348ba6829f)))) (q (q (q (w 0x27520aac2d510bd 0x175c17b408d811a 0x576549890e82af 0x27b20b2cbfd1421) (w 0x9a406141898766 0x62e2ea848c8187 0x1eba0c8c3c5091d 0x1ea40a741938b92)) (q (w 0x6662bd857e829f 0x15b20cdca7d0569 0x1b7426141a38dba 0x45e30981168353) (w 0x3b8a09fc421027d 0x1eb408541ab8b96 0x6be0e381c48217 0x29920dfc7a30df5))) (q (q (w 0x10c441441c58ff6 0x75621785f6839b 0x11120ecc4531099 0x109404541f38fde) (w 0x82e2e483e88117 0x1d8a106c01310e5 0x109404442138eca 0x75e3d381d68113)) (q (w 0x1c4a0c0c7ad0301 0xffc0e942198d62 0x43e213810e83a7 0x472114c4250d79) (w 0x1fdc4f4411d8bae 0x8fe23989e8846f 0x27a2121c7cd13d1 0x1f3c4f442618fa6))))) (q (q (q (q (w 0xa0629c89e884c7 0x27a2142c74f13d1 0x1f444f442998eaa 0xa8e23489e8853f) (w 0x27a2158c46313d1 0x195c4f442b38d2a 0xaf623c89e8856b 0x27a215fc46b13d1)) (q (w 0x11dc4f442c388da 0xbd623a89e8858b 0x27a217bc69313d1 0x194c4f443078ff2) (w 0xc663ed89e88617 0x27a2192c7d713d1 0x1f544f443318fb2 0xcf63de865c8667))) (q (q (w 0x14d21a0c7bd0eb9 0x1ef424143458f7a 0xd7e3de865e86b3 0x26da0c1c183136d) (w 0x6b44db4185830a 0x61e0c389b6835b 0x26da110c221136d 0x8944db421f843e)) (q (w 0x6c60d889b6844b 0x26da0d3c1a7136d 0x3c44db40f781ee 0xd864ec89b681e3) (w 0x26da0d9c1b3136d 0x8544db407b80f6 0xdde31189b6842b 0x26da1bcc625136d)))) (q (q (q (w 0x6ec4db41b98372 0x6d60da89b68377 0x2120c7c195031d 0x65407c4085832a) (w 0x8d60ca823481f3 0xc920cac1950465 0x2c440e542338532 0x29e22680a68397)) (q (w 0x15e407386910301 0x115441180a28723 0x3bc26f439b88a6 0xe7e17b83330bb6) (w 0xe9e02980f102d1 0x23921d5c5790bcd 0x34b45a543ad8306 0xcb21d9c5d7008e))) (q (q (w 0x17445d443b5847e 0x326c0558c64876f 0x25644d1890b13e2 0x2ae39d8995133a) (w 0x1e221dec23f0649 0x3ec57043c58c8e 0x1ec0dd43d98c5e 0xf8e2f084e287bb)) (q (w 0x12e211ec6470479 0x201c69b43e98442 0x1cf41c488b105e2 0x113446289a302f2) (w 0xfbe3f484b882f3 0x8dc58782c30649 0x1adc4d943fb8502 0x12e2201c9dd137e)))))) (q (q (q (q (q (w 0x2f425c44058cfe 0x277c0d589b2817b 0x2441ac80e8881f 0xc6c4df40e98126) (w 0x172c4d9431b93a6 0x10a4207441193be 0xf3220fc70913a6 0x7ac0cd8dcd1ece)) (q (w 0x6d401680868843 0x291c5ee4087879a 0x21c20880d913be 0xe8458781e30842) (w 0x1fa425c88710762 0x1fec2a487090c06 0x8ec52584d101d2 0x7740a3887083c7))) (q (q (w 0x1d0a0eec23b0ff6 0x1ba43948e3d1742 0x15bc32385188847 0x275452589cc887b) (w 0x10064df840107fe 0x51c00d443f9366 0x2c3a221c54917da 0x8ec25c83a10842)) (q (w 0x10fc22183a1845e 0x15245f644219446 0xfb41a3839e8887 0x19ac04b81630106) (w 0x37341928333057a 0x149c22187010446 0x21a400d842d028e 0x10844ea8935208a)))) (q (q (q (w 0x15243018a23137e 0x7745f643ed887e 0x15241d084b9161e 0x5a0eec22f0ff6) (w 0xc62210c3ed054e 0x7ac1cb443f8532 0x2ff419983250cda 0x1e441d889348887)) (q (w 0x12e449a444597fa 0x110c22287850cfe 0xe5a222ca2307da 0x3d410dc21b0cfe) (w 0x26ca1cbc9350212 0x79c0b0408d811a 0xc645f68b1101e2 0x19ac33d89350f22))) (q (q (w 0x1441cb867d0cf2 0x10841f68549011a 0x207c15243978a4a 0xec43c88ed30cfe) (w 0x10841f683970ff6 0x4aa005c00b088a 0xa960b481610bbe 0xe5e25c8bed0fd1)) (q (w 0x1e0c3bf85250a92 0x2fb411144458016 0x3ba231c08d08b7 0x39ec0f4812b126a) (w 0x7a604680090d12 0x3c40b081e70255 0x177c49a8bed0632 0x14423181e90cd6))))) (q (q (q (q (w 0xfb42a48445011a 0x1dfc00485250842 0x29da004c00b0f02 0x2e374856f0ff6) (w 0x14634489350615 0x3c633589350665 0x86c3c88b1100a2 0x2fb46e6405187da)) (q (w 0x21a0f4c265079a 0x2f840b18bed131a 0x19e40f4800f01da 0x86c028866d0aea) (w 0x152400483ed0a4a 0x3ac51184210a3a 0xafc04b400987da 0xb741e640518586))) (q (q (w 0x3c45f68dcd02d2 0x1494004877f01d6 0x149422d854907da 0xec41cb40098a92) (w 0x1494004808d0ff6 0x2621083ed0a92 0x2232043c7290b9d 0x1e44211872906d2)) (q (w 0xec4043898b0cfe 0xfb42a4808d0ff6 0x6a043c0090842 0x21c00485490e52) (w 0x21e39482688013 0x234076c98b0b9d 0xdac21087290036 0x1524380808705c2)))) (q (q (q (w 0x243b9877707da 0xa6411d89348013 0x3b4031408786da 0x1524394801d010e) (w 0x10a4526401d8e02 0x1ca4438408793a6 0x1e445f6867f0a4a 0x742a483b107de)) (q (w 0x1e1420240f18ff6 0x29047a441e98ff6 0x17144df89dd148e 0x2c3c11d81eb0d12) (w 0x7a43c881a10d5a 0x1fec00e860309a2 0x78c1fd40f181e2 0x1ab4014814717da))) (q (q (w 0x15242b786470f22 0xe5a0d0c7fb003a 0x134420f41e38a4a 0x7a62a487290bda) (w 0x1ad426080470f91 0x86e4d989bf13ba 0x33e211dcf851365 0x38c35a804701f6)) (q (w 0x26cc4df89dd0b86 0xddc0f4821b09a6 0x245fe86cd0bf6 0x1ca42f6823b0c06) (w 0x149c0d080f10a92 0x3c43c181e30a92 0x3c63fd85490342 0x291c4df826b13a1))))))) (q (q (q (q (q (q (w 0x27341bb89331472 0x55c2ce8a4b01c6 0x35c43cf8a0f144a 0x13046e0894d12aa) (w 0x26cc4ee868d1502 0x1fec00487090c06 0x3c4634823b01e2 0x55c07581dc82af)) (q (w 0x180c18d89cc82af 0x7400580f10012 0x10a418841a189a2 0x26cc4e689d3105e) (w 0x1ab407683ef057e 0x1fec07881a10bda 0x2c4df84d1086a 0x2cfc3018709003a))) (q (q (w 0x7400580f11496 0x19c421f898a81db 0x105c04341a18ff6 0x17ec2fe83770632) (w 0x3332043c7090c06 0x24cc5f6834b0fd2 0x292c4e6827d010e 0x3c4076800b137e)) (q (w 0x1fec0048549003a 0x288c00e8332810f 0x21c0ab401d8bf6 0x74076c935010f) (w 0xb2c139839e803b 0xd1c520825b06fa 0x12fc4fe40f1885a 0x97c02583e50192)))) (q (q (q (w 0x10dc56e86a704ae 0x1a3419a87ab077e 0x5c22189cd0da2 0x244ee80f1137e) (w 0x149c38086f11446 0x231450780ed0a92 0x25444d0889b132a 0x275421687b91336)) (q (w 0x180c00e8933010e 0x66c03140098e12 0x26fc0e580950616 0x152429387011446) (w 0x15bc00e808701da 0x6dc03140c98012 0x154c1ae830b08fa 0x191c3c88333064a))) (q (q (w 0x242b780c9068e 0x1c04511860313a6 0x10b407685490a4e 0x74499808713aa) (w 0x373422081628013 0x19ac0778bed00c6 0x241de83330ce2 0x1c0438180ed010e)) (q (w 0x1524511801d0a4e 0x7607783328013 0x2c3a043c2bd0649 0x8a2064c3190616) (w 0x132c11440ed889a 0x982044c44d0112 0x1a243c785fb067a 0x60c20b40f18012))))) (q (q (q (q (w 0x6de181841482af 0x23dc257835f0545 0x8dc19241dd8752 0x9c1a141e38502) (w 0x9e03c85490a7e 0x277203cc2810649 0xd920f4c9e70db6 0xa0419942618012)) (q (w 0x177c18585ba84d7 0x78e02881e285bb 0xcfc19d802d0109 0xc6e0e884168623) (w 0x6da1b2c2810659 0xb1418d41b785ea 0x122414e8fc68637 0x8c46e2436b9922))) (q (q (w 0x12cc1cc898a872f 0x153404243998962 0xef61128096873f 0x854112885708c1) (w 0xa8c091440591ee 0x108622387e6883f 0x12ba211c64703e9 0xe40a4443f844a)) (q (w 0x25c11284b48883 0x110e0db831b10ae 0xa360e887e90519 0x37420ecc1d90729) (w 0x315c5c78c330506 0x281c0ec82d08507 0x281c09886ea85a3 0x1e3a098c28305a2)))) (q (q (q (w 0x2c3a222c6870012 0x88425984b90586 0x3c43454447846e 0x29f43b483f881e3) (w 0x2dc80243f9845e 0x23dc49b839888b7 0x118602884b48733 0xcf2231c2b10649)) (q (w 0x3640dc44658bba 0x9c182800e88cf 0x61c0c18627109e 0x9e03d819d036a) (w 0x12ca099c5d50265 0x1fa418383058562 0x11ae0e88a8c88d3 0x1a02236c30b0335))) (q (q (w 0x8f40f1446f8012 0xbd4119423d846e 0x11c616280968467 0xd5c80c447386da) (w 0x4d4169876d038e 0x237c44989790952 0x3eec36e8e97009e 0x96c216872113ce)) (q (w 0x17240d741c786fa 0x6bc00e89de835f 0x289c140849f2032 0x288c4ea812d1652) (w 0x53c23f85da835f 0x3ec4ef84df047e 0x21a41fa88c307e2 0xc9c1a781af139a)))))) (q (q (q (q (q (w 0x283c49188e7115a 0x4bc357894d12ae 0x46452084c104e6 0x10b43908dcd13ba) (w 0x26fc0e3837d04b6 0x466096801b13aa 0x149c14283470789 0x180c1bb83790012)) (q (w 0x88c53e856f0d16 0x4b40e38a23085a 0x6c4ea89bf0232 0x15f463e839c8233) (w 0x4be4a789ff0f36 0x53e0db831b012d 0x18a0d7c2bd0631 0x6c29741198232))) (q (q (w 0xc6e08c81c793aa 0x2f0c08982bd0e35 0x20c4a88163012e 0x27744cd8a7d074e) (w 0x279c11186591076 0x349416641139f76 0x1a2c6478039053e 0x36144ee8a7d02d2)) (q (w 0xdf412d81130c06 0x15444498223085a 0x1b740e189790352 0x277c4ea8fbb13ce) (w 0x3c2089cdcd1186 0x19b404b8169016e 0xc9419980870cd6 0xddc1bc8527050a)))) (q (q (q (w 0x672043ca230446 0x27742608a7b00ca 0x29a2078c25b1482 0x21c07881a994fa) (w 0x21a446181131446 0xdf41118dcd208a 0xc6c4ea842d0232 0x26fc4ea81190a5e)) (q (w 0x3c604a846c810f 0x44e0cd8299035d 0x27742608af90d55 0x209c66f41199482) (w 0x22b44a882cb061a 0x26844cd889312f2 0x9dc4e181ff03e2 0x10bc36e87ef03e6))) (q (q (w 0x1c841be825b0c3e 0x6be2e48f488337 0x1b8c1e285450e51 0x7fe1408647087a) (w 0x6bc4ee8a7d068e 0xb2c16982730072 0x96c30f89b91126 0x10bc418429f8036)) (q (w 0x187c00d872104b6 0x7fc13e89cc857b 0xe415e89dd12ca 0xb2c16985df04e6) (w 0x26e414f889313be 0xdf40cd89e70086 0x187c217801b04b6 0x1a220ffc9d5010e))))) (q (q (q (q (w 0x66c00d429f8aa2 0x21c0ff810913ce 0x24bc3a5410993aa 0x209c2c283530ac2) (w 0x312c193830d1a86 0x26844cd88ad12a2 0x1c744bc8c5d1076 0x96c30f89b90fde)) (q (w 0x1c6436e842b06fa 0x66e4ea80870036 0xfb41ae8a8f0351 0x191c1e287910aa6) (w 0x6a62b7801b068e 0x138c49e85430a21 0xa042938a8f1f8e 0x4a40d482850532))) (q (q (w 0x277453e856f0226 0x6c82189df035e 0x138483a41138c3e 0x3bc2ef8965180a) (w 0x279c5cc80430226 0x6c434842b0336 0x275404381092086 0x21e4ea80131366)) (q (w 0x283c4a78f6b1af5 0x96c16588911126 0x44e32385528213 0xf843ce80111af5) (w 0x21e04389be8337 0x6a61118dcd14b1 0x16b423e81e702b1 0x3bc00e833106da)))) (q (q (q (w 0x74239833083ff 0x6c4d9428581de 0x232a18dc013057b 0x261a199c56f08de) (w 0x138416e422d845a 0xc6e18d89d485bb 0xf340dc818313ed 0x31c12f8d22869f)) (q (w 0x10dc21c8d8501e6 0x186c1a789d3077e 0x6bc01f8d6b0c06 0x27740f484c10b92) (w 0x1c841118dcd14b2 0x15e43f78761085a 0x376c0ac403f8f5a 0x19a2063c05d14fa))) (q (q (w 0x145c28886cd13c6 0x12941ea85b109a6 0x31c0f686751b1e 0x29f43d6862f0616) (w 0x84c5c0415980ba 0x1b34581868d1d22 0xb7c1738273051e 0x293c4fb80950776)) (q (w 0x29640b380c72002 0x27343d687610e42 0x31e02e8a7d13be 0x3174173c7330659) (w 0x1fbc41d899d1216 0x1b34579832c86af 0x2a3c252843506ae 0x1740ac80c703da))))))))) (q (q (q (q (q (q (q (q (w 0x248c4ac88e712a2 0x26544d0899b13ba 0xfc30f883b0cb2 0x1fbc4ef89cd0af2) (w 0x10b43908087070a 0x2ff429d403f93aa 0x58c07d81930502 0xa045fe8790818f)) (q (w 0x1a3426a85a082b3 0xd3c4e983bf02b2 0xc2c339866b1622 0x9aa0acc7ad0c5e) (w 0x9aa0c9c1af0da2 0x180c343855109f2 0x172406381590326 0x373452c89dd09be))) (q (q (w 0x277c2bc87210446 0x1d9c5888540818f 0x1b4418581290502 0x6bc0c984df0d9a) (w 0xa02094c9df09ca 0x3c405d81cb09c6 0x187c09489dd0ade 0x279c5cc89cd018e)) (q (w 0x2754043842d007e 0xfe04382a7002e 0x3d450c8e6d001d 0x177c1118dcd0177) (w 0x36405d40c793ee 0x2544252888f03da 0x26844cd88e71236 0x177c063861f04ee)))) (q (q (q (w 0x1fbc1c289f7085a 0xb9c6c640bb886a 0xe143f786db0176 0x177c216872117c2) (w 0xb7423e40bb81de 0xcc414282990502 0x279c5cc822d003a 0x177c07784e50176)) (q (w 0x337a00ec59f02be 0x1aec2528a7f03e2 0x84c19684d3086a 0x1a9c62e84c70e66) (w 0x256447389511216 0x26544d0899b133a 0x1fbc36782771702 0x1a342168721070a))) (q (q (w 0xa140ff40bb8c3e 0x2ec4f38b99045a 0xcc02e87ab0352 0x27544e6801d13ba) (w 0x3bc043859f02be 0x26cc18d803f0bbe 0xa7a00ec9d50026 0x23d446d84ff0c5e)) (q (w 0x11c260820b124a 0x172c09689dd0bd2 0x110a01fc6dd13be 0x24a40c040878562) (w 0x131445f820d0d22 0x41c15d85cb16fa 0xcc205dc3ff0af2 0x31e25a88570616))))) (q (q (q (q (w 0xc1c27280bb086a 0xbc23040bb8fd2 0xfc4f380450d5a 0x41c2bc82bb0176) (w 0x743f4830713be 0xfba022c9bf07fe 0x7418382c310ae 0xefc02280ef0662)) (q (w 0x74183808713a6 0x1441984045857a 0xc1c043c5dd11d6 0x107c4e640bb81de) (w 0x74183804501e3 0x3d9c22d82a4808b 0xfbc1fc84b311d2 0x4a63f48dcd079a))) (q (q (w 0x111412280ef13bd 0xa042a889d3148e 0x279c27f84350562 0xdc41c088fb096a) (w 0x74c35782d312aa 0x11c2608a390bae 0x7418389dd1482 0x5661ff872104b6)) (q (w 0x28940c0851b11b5 0x2554491819112be 0x172c2bc87ad129a 0x390c492415f877e) (w 0x64e2e585930302 0x2164536881b04b1 0x64c5c480a30c16 0x1c443578cc9098e)))) (q (q (q (w 0x914224844b02be 0x364423489d3148e 0x1c8412d84850dba 0x172c2bc810707fe) (w 0xa3420b415f93be 0x12d20c9c3070562 0xaec21a82810192 0x274c52383bf048a)) (q (w 0x15e40af89e70326 0x139405d89df020e 0x4a44d983ff02b2 0x1fa418383cf137e) (w 0xc1c0788045003a 0x37c5044045803a 0x352c22482111016 0x20a05dc1910896))) (q (q (w 0xfc4365829b2002 0x277421a80bb139a 0x1abc26384c10452 0x25446258a350e22) (w 0x231443788ad1236 0xd1c4ca89a11336 0x2e5418289d30f72 0x1c84218822f0086)) (q (w 0x121415e89b304b6 0x2ee30f801d060e 0xac40db898b018d 0x21c4ee40c7860e) (w 0x277c0778307111e 0x277411d8d72810f 0x1a0402881a08193 0x17742b788eb0d12)))))) (q (q (q (q (q (w 0x254404389e70192 0x277c4cd80ef1236 0x187c18381ab0f72 0x21e21480e3025a) (w 0x15440288a1f044d 0x1ab41838403005e 0x23045e5402f803a 0x30944c58963096a)) (q (w 0x1e3c32387330532 0x1ab4017856f0f26 0x21c3848715137a 0xffc06389d3077e) (w 0x74183841f139a 0x26fc05d812d0c3e 0x249446d402f808a 0x18bc0778e4313be))) (q (q (w 0x21c4e982b10662 0x10c4390861f060e 0x17744758f06810f 0xd1c4ef829d01de) (w 0x273415183f1027a 0x10c441889dd010e 0x2ec017825b0e42 0x7418389bf0c3e)) (q (w 0x21445be402f808a 0xe5a022c4350562 0x74028802f060e 0x2a3418384b1010f) (w 0xbe017801d0616 0x167412f81431021 0x20dc0cb84c7100e 0xbc41758a090452)))) (q (q (q (w 0x10242058d5d05da 0x267c46280cf10de 0x1ee448d89951342 0xefc071861f021e) (w 0x87447f40bb8e42 0x18a2063c4b30962 0x38c30f85d70982 0x21c0638318819f)) (q (w 0x7600e8307005e 0x1ec1ee80d30339 0x21e2f189de805f 0x22b41aa809b065d) (w 0x7dc2aa813505a6 0x75438e88931342 0x70c027883b03e6 0x1c6436e842d0c22))) (q (q (w 0xe2c3f982bd04b6 0x13e00e89bf13aa 0x239c19284351bcd 0x20ec59489a10502) (w 0xaf41be825b0e42 0x279c30887f1139a 0x744ea804f137e 0x274a027c9d5210e)) (q (w 0xc9c21a82e9082a 0x268447388ad1bce 0x1c8441d842d165a 0x184415e837d04b6) (w 0x1f7c4df801d139a 0x2754843804f13aa 0xb24263809a809f 0xfc44ef82730756))))) (q (q (q (q (w 0xc9c21a8351169e 0x226c48d8de7065e 0x266c0fb88e7115a 0x26cc0ea88391342) (w 0x1fc4390842d1076 0xaf412d837d0c22 0x26e02789d5003a 0x279a063c04f002e)) (q (w 0x34e39982810346 0xed420e8b4f03c9 0x18d412340df847e 0x202c653883f02ee) (w 0x1d2c4b7896d12ea 0x1b742c38b070346 0x272c4ce890b133e 0x266c4a889950152))) (q (q (w 0x22b419382eb05e2 0x1fc4308883b1342 0x96c216872106fa 0x1e545e3853a81df) (w 0x3ec4ef85c500ee 0x14c0b084ef02d2 0x191c3629001001e 0x1b41b580ef13ce)) (q (w 0x248c43480df13a6 0x22b419382e9132a 0x96c216837d1342 0x266c4a889cb01a6) (w 0x20ec4ce890b0e42 0x26cc00e87f10c22 0x31c02789d5038e 0x26a027c04f002e)))) (q (q (q (w 0x171c4f54053a086 0x2a421d89df00fe 0x87c4e9806b00e2 0x26544628b4f01be) (w 0x10d4197899f128e 0x22b4193835105d2 0x239c252825b0e42 0x10b40f6837d1342)) (q (w 0x266c4a88bc301a6 0x184441d899d1216 0x26cc04c801d0fe2 0x12945e1843503b6) (w 0x26844cd88e712a2 0x18443f8842d1076 0xdf402781ed003a 0x26fc02989d5057a))) (q (q (w 0x10bc3dd404f80ae 0x2bea029c7f10c32 0x106a02bcd3b0c72 0x282c0c189a1074a) (w 0x1c61e68251001e 0x5ac0f680650369 0x184421c8af11546 0x1c44e98437077e)) (q (w 0xf34128826d04ca 0xe1438c801d0fe6 0x27540278dcd085a 0x275400989b30636) (w 0x4e02782a7092a 0x148c10f8627069d 0xb1417a830f012e 0x6340c184170836))))))) (q (q (q (q (q (q (w 0x37341e689f704ca 0xb9413983ea80e3 0x4444ef8b110f5a 0x17437480fb022a) (w 0x7ec0b589dd01ae 0x274c21b83bf0872 0xf3412889f700e2 0x3734216872113ce)) (q (w 0x265450782a7092a 0x27543f886111076 0x7418d804f0026 0x2b943ad401380c6) (w 0x14641f1851280ef 0x129455289d280ff 0xdc4147861515e2 0x994560816b05c6))) (q (q (w 0x80c06c900107fa 0xa9c00b84950856 0x2a1204dc6190fe2 0xe0c176816f0e9a) (w 0x102456e813f06ea 0x10ac57883bf086e 0x5940c484708153 0x50203cc28100f2)) (q (w 0x8cc3ad8b11159a 0x5c03c83cd13ee 0x279c37488e70136 0x21bc05489d300ba) (w 0x14c4ca88c51342 0x12543f886190e42 0x74101804f054e 0x58203cc31b0026)))) (q (q (q (w 0x25420e823501aa 0x1dc4fb86150126 0x17443d82e50eb6 0xa9c00b89e70dd2) (w 0x29e425d83aa812b 0x2c443c38e5900fe 0x279c374805d012a 0x29fc1ba8b7480ff)) (q (w 0x18bc1968435094a 0x173439880570c3a 0xcc3d685c70af2 0x274c03c807f0502) (w 0x10ac101809b0152 0x279c374805d09ca 0x18643f882a7092a 0x239c4ca8923118a))) (q (q (w 0x266c48d89a110de 0x4c029899f128e 0x7418d804f0e42 0x95c2d780f280af) (w 0x1a343678ea50d4e 0x18bc2e640798e32 0xf5c03c80330662 0x251c252843507a2)) (q (w 0x267c4ac88e712a2 0x7544ca89a11336 0xa9c24a880100a6 0x4c2158203009e) (w 0x743f987190ec2 0x18c18d8057070a 0xb1417a885a80af 0x274c3178251065a))))) (q (q (q (q (w 0x28b424e8bfd0502 0x174c2608a810152 0x231430c87f10406 0x25444d0886f132a) (w 0x14c4cf89471336 0x12544ee89e70e42 0x3840524079854e 0x1a3436883350d4e)) (q (w 0x3f421a862f06ca 0x263c3988df71dde 0x1e44d984f5011a 0x239c4118951128e) (w 0x18644d0899b133e 0x5c3f8872100a6 0xa9c4f389dd092a 0x156470240538406))) (q (q (w 0xe143b081e913ba 0x15c02987190fe6 0xc6c215801d009e 0x16bc63740138026) (w 0x14e07d8440809f 0x12da009c01313a9 0xec411b86e900ee 0x291c1288eb480af)) (q (w 0x279c3f6807120c6 0x5402e822100ae 0x1ba403b84b080af 0x17400a83b1046e) (w 0xad40f240798026 0x105c19c832d151a 0xac420a83670c2a 0x95c2d7886b13a6)))) (q (q (q (w 0x254475086a704a2 0xe3c4ca899b12b2 0x5434689cd0f56 0x1c6400e801300ae) (w 0x15e03c89e70d9e 0x1e6009844713cd 0x1fe2128619068d 0x279c11b81bd13a6)) (q (w 0x1e4009801d137e 0x3f1c1c9407980ae 0x12bc3ab832d06b6 0x704158841511d2) (w 0x29bc4e98733079a 0x1f040d182211b9a 0x266c4bd838f0992 0xe043f68ea512a2))) (q (q (w 0x15c00e89bf04b6 0x1e436787190026 0x1c8480187b880af 0x111c4ee84310c32) (w 0x279c13d89dc80f3 0x74009805700f2 0xcc40ef83bc80af 0x8dc1588233096a)) (q (w 0x12e4112805080f3 0x352c09c408d8962 0x199418c4095877e 0x6243c880510aa2) (w 0x26e1d882370dd2 0x1ccc37f844914d9 0x1a404d8a1b0176 0x183c6ae89dd099a)))))) (q (q (q (q (q (w 0x33c2948f53022e 0x246c4ca85d501c6 0x36c4cf89471336 0x1c843dc89a110de) (w 0x1a34218861903fa 0x23402b89b3092a 0x4c11b89bf0762 0xac44e8409b803a)) (q (w 0x8dc4df809b13a6 0x202c04a409b8026 0xdc403c89d304a6 0x2ca412c89671442) (w 0x27343d583ff04fa 0x1b4c12d8237083e 0x31341924079941e 0x274c1588889139a))) (q (q (w 0x255c44d807900fe 0x1c8404d8bc3129a 0x4c00e82371366 0x854259407980ae) (w 0x2341d78a8d00a2 0x256412b85ae80ff 0x35c44ca8eb5146e 0x1a342138499077e)) (q (w 0x2563d586cf0e32 0x2a3461a81a7095d 0xac420b81d10306 0x1754308809513a6) (w 0x1fc3ef89b3092a 0x95c0274095937e 0x246c4a88ea50d4e 0xe3c4ca899b12b2)))) (q (q (q (w 0x1c6436780951366 0xd2a027c68d13ce 0x273413e89b307fe 0x13c4f38381083e) (w 0x74009805700f2 0x26e144838e812b 0x45a083f11399 0x1bdc419832900e6)) (q (w 0x1054484890305d2 0x274c39a85550562 0x13240d184fb0ee2 0x226c4cd897b0932) (w 0xe044ab8951115a 0x26f44f38bc30136 0x1b4c04a87df1366 0x1e402782a704b6))) (q (q (w 0x602b8013003a 0x277c26e904f0219 0x1714009801d0b8e 0x2f40f1404f80ba) (w 0xa045fe83b10f22 0x4c4df8001046e 0x9cc21a84e880af 0xefc0a984af132a)) (q (w 0x274c16d80fb0932 0x1743d68c3502c2 0xcc6e6906300e2 0x12543ef80010442) (w 0x279c00e827b13ba 0x4c4df807f00ae 0x11426e89de80e3 0x12ec50781b50166))))) (q (q (q (q (w 0x126c531899502d6 0x12641df843904a2 0x274c5238f0d0ebe 0xac402884ad04c6) (w 0x1fc3ef8719086a 0x304c2a340458cd2 0x19a424a84dd0b86 0xe445cb4073937e)) (q (w 0x248c039807993be 0xefc4ca899b141e 0x12544e98a470932 0x1ce2ea827b13ba) (w 0x21e421089f71ce5 0x25a04ac41502ae 0x151c08f82d5087e 0x26e61a83cd0b86))) (q (q (w 0x3e344ef80d909ba 0x25403987970f5a 0x1c6415982f70486 0x175402286690fbe) (w 0x1254308827b13ba 0x1ce4df89e700fe 0x277c16a8e0f1031 0x18bc1e686e70aa6)) (q (w 0x1cc3af832d0936 0x175402286690fbe 0x1254308827b13ba 0x1164df89e700fe) (w 0x73c26e849b0135 0x248c03c89bf0cd2 0x291c24c89951336 0x98c121809513a6)))) (q (q (q (w 0x12543ef82b305ee 0x279c13d89dd0cd2 0x1ce4df807f0baa 0x285c158849913a5) (w 0x27cc3178925065a 0x134c3d68579026e 0x1cc373853b13be 0x19a403889b3008a)) (q (w 0x1f7c24a827b13ba 0x26fc000801d00fe 0x11602b89e70026 0x257c09d84490451) (w 0x1eb42bc82010c3a 0x27743348033009e 0xefc30c800104f6 0x246c4ca8923118a))) (q (q (w 0xe3c4cf89471336 0xacc1fb4071803a 0x7945c7832d01b2 0x13c2cf8579131a) (w 0xcc02e82b1082e 0x1c44ee89d30cd2 0x4c00a800104f6 0x741c7899b1236)) (q (w 0x15c4f389bf092a 0x15c4f387ed008a 0x14c289404f803a 0x18bc25d84dd15c2) (w 0x388c2ce855113be 0x38c2ea8abf0646 0x3b7c4ee81fd0c32 0x246c4a3866900a7)))))))) (q (q (q (q (w 0x266c4cf89dd1046 0x10c41c78edf1342 0x26fc3f687191366 0x15c4f38045009e) (w 0x8f2022c001003a 0x118c4e9806d07f6 0x4c00e82370502 0x13e4f380450002)) (q (w 0x176c1d38249001d 0x58202bc4dd0bc2 0xb0c15f8fc70256 0x79455581b880db) (w 0x1c6257832d062a 0x15c03882a300d9 0x8846e683cd11d2 0x9ec4ee8761054e))) (q (q (w 0x18444e1897901a6 0x1fb402280010026 0x350a02bc04f003a 0x25bc3a586d712a6) (w 0x96c1ff8b411a62 0x1b630889c31126 0x23a401a81270659 0x126c16683cd0072)) (q (w 0xfc414d83f304e6 0x312403689cd0546 0x154402b89b30baa 0x289426181a301a6) (w 0x13c44ee889312f2 0x4308827b1386 0x1b7438c825b054e 0x743f680450702)))) (w 0x2bc013009e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8456560685),(2,38825129235623703467079932898611558949924265811972),(3,1623493642814782324740),(4,132507057758304),(5,8892402610753190043744),(8,57728051781671),(9,1572990),(10,106115154387097),(11,1499176),(12,572019279042813993),(13,1253420),(14,1032288),(15,16107184172),(16,130868728892618215167950853),(17,65289927296000907107434598),(19,463042773332419982548969816092),(20,8892299027961759973472),(23,67405731848665510044860444),(24,140750441807935),(25,905316444102508630),(26,108312969625746),(27,141300197097568),(31,5192826757323836219082737088536601),(33,84119686291485),(34,8456085544),(37,292186493884451039965960691762),(38,1040449),(39,8456634413),(40,106115691053182),(41,3925393985488087837667505541041425763887456281),(43,8456085532),(44,55313042229330145402388521),(47,115457101777677043888513079),(49,1573016),(55,68626101299127005891458745628464300129),(59,70124745013636549728862311),(61,79724055724060),(62,106114684551231),(64,1062952328208990252),(65,905307647674294368),(66,918813498284212253),(67,67405509929233091091906585),(68,52174774963041756249470765216838164496),(69,94902964501756147803594765),(70,1153027619291119644),(71,222654191878160),(78,576510785988558868),(79,703177749821777115434740514833),(81,381132203472411016442488642173822348476436),(83,4685981958108927680557),(85,4248466205995733841753084057267147926025895976),(92,9445705857618749947999),(93,153522700935644896943302451216),(95,2576106206629965279043452898803720),(97,869288197913411628),(98,3501603572225509628808199503749375972031496196),(100,107606942632475614650269737),(101,972895730502123622),(102,285875019632780511080013467649087630212397223307788304),(103,486428895957196825),(115,15532599910661183987767),(116,72844901912763455643836512),(117,1085473624411021408),(118,52174774963043871869655090817893900304),(121,38689980145712170373972018),(122,972870438983245957),(123,10000310300),(124,684629066775560221),(128,465525886129820184426455963180520165285892),(129,8783305935543935155219036171919385),(130,316951037030912844146747318292),(132,257510268587846184557500244006),(133,26296719400042470801031193),(137,1085498365570236518),(139,10478187516018175451148),(140,107606942632442624804683796),(141,849285204114397718962043060311),(142,51513589123186028840949018470851616793),(145,140750441922743),(146,9933307948),(151,15385052980219094794281),(152,389116148660431352363004780936434037608126983651768566126466253259263916198044594232533057540),(153,34155733324687694637465617),(158,47831775944729),(163,15906594861),(167,842252303611559964),(168,38551689132355839468137494805693571097),(170,100067437764773),(173,119307279974472),(174,1062954526427062316),(179,972865490711109768),(188,37726438434179688316670673492043699473259757191172),(189,4650225383838898076868638332421429302200049685),(190,3579060194257251049497),(191,3763581686987041742869),(192,6936836650816463591846118689021973),(193,102814740275228),(194,120406926319644),(195,120409073868828),(197,12987084341975510655001),(199,981871590588432413),(202,5940563244048148340765),(204,1531277205727543364),(205,7221305360464768093784686664687638),(206,990879888884989980),(209,13577380161132322725929),(212,905316444102459420),(213,486436592538591257),(214,85222151528476),(216,88520686411804),(217,121506035245084),(218,720660612707876892),(220,990879889287708700),(221,990879889287643164),(222,1153054008711536793),(223,314470019238978642115173998633),(226,596757224824436216000735395936),(228,38689611120749905059225625),(230,468422744657469469),(231,968384432145981542),(233,89766727071520634597351449),(235,589437688042072946522922381185440081698847),(236,519972726879284738191320734830855626932240),(237,855784545320042598),(238,72542670444336904839897132),(240,8892299027961089384550),(244,16107765865),(247,693273020434127527064704851988),(250,519990008628287507937249913081517292044390),(253,576514083516686372),(256,871548477452536442068228349969),(258,9445732883617581105248),(259,871548476862218111511825686545),(260,106115422871596),(263,29016581061176261829951504),(267,208913383784493),(268,65139920545477950679528348277180956760),(269,60452489771344549284347974),(270,106113677910112),(272,106113677860892),(274,106113677795356),(279,106113677860960),(280,106113677795424),(283,141303418986622),(285,13423018073),(286,72846562187290133308358758),(288,572010484828921881),(300,732891937394493123879929847825),(302,15385052985167232663593),(304,130306959736877),(307,11074297900),(308,11342749740),(311,208915800088668),(312,756695457980252205),(317,7584096329),(319,1052278654104520846009797214243),(320,132507191197798),(321,17075617224254921858528200133984743036432045931808875746590724),(323,130307900006554),(325,842269348928454819),(326,633898145016045481351954825244),(327,92919941062758),(328,108210888596563415215300649),(329,96218610196582),(330,1860051523867172883),(333,100616522457190),(334,100617059360870),(336,783718705347731559),(337,106115691372670),(341,104466155217043),(342,6752228991037560504392),(344,106115691405438),(347,72846340893919642593206417),(348,7221379649562027008760442112851972),(350,360472),(360,157160550185817333071472778809034418959351728910206096139433869316),(364,8117540284311662231647),(365,58337201705007008334422163),(371,122058542399599),(380,6428530768589028526797938362161118199282197544145453010067476),(384,229256764694557),(385,102816082649132),(388,129205167022124),(390,881503981244931430407744102436),(392,71334150421572197374328861),(393,100066363891861),(395,4605276765716302872258742716428656098310201381),(398,792727003912568876),(399,911162558709727164255414100005),(400,132507057627180),(401,186922815430681),(405,1298225260849953479494164990279684),(406,130856783429758),(409,633898146086073738915411730528),(411,130303202009132),(413,1062946280492531756),(414,1004422578033639551),(415,1062946280492335148),(416,1080995317913337983),(417,1062946280089681964),(418,1076488965479981159),(419,463921343180939305),(420,4685909891717856993305),(422,31132865400358756529094697),(423,8117409658481992171548),(428,7047494005754975993983),(431,141303351337057),(432,77524495597596),(433,100067035119783),(435,131957435752551),(439,27985444941),(443,121510732496924),(444,121509792972828),(445,25501999164),(447,140750441898167),(452,11584834534455804010531),(454,911162558709718157057434394641),(455,1711429987317686301),(458,33852284353152725176008720),(460,1153027619760635948),(461,4828284214876796706821401898642592912178855956),(463,1067432285987438621),(464,77380144655266892512755740),(465,106114751733804),(467,7969898751338826735644),(468,106114751537196),(470,1058448726634627100),(473,84627500849882925025665044),(475,693272718829866438707034357768),(476,8855234388183416438829),(482,77380144857966262361047136),(484,14757656497436265562130),(492,968384427649130519),(495,3925334070533581607396636953800405213100843025),(496,11437260579666835849238),(500,1153027619291340828),(503,1153027619290873884),(512,1085459875615940633),(513,900812294652133456),(514,1153027619760209948),(519,963853890389245981),(520,14362542169),(527,140750441865342),(528,869297544097824796),(529,519991504009782765967606929864460107432038),(540,38689611003644221059383322),(546,633898146676396574720172228704),(551,1837677563767128154),(552,572019281257758793),(555,8191327264457543041126),(562,67405658201323344516604000),(563,990879889286725653),(565,7121285482900326932508),(586,442408),(588,1711438234728751149),(589,10872856604),(595,15237587135462965174319),(609,111225898279992691584770089),(610,242662544862056434120058617881),(616,132504104689760),(622,118210990497894),(624,13423403111),(627,69825498636348),(629,1153027620029595692),(632,235304079204444),(633,911162558709718157058575245329),(635,102814336778268),(638,71335257271255916770066476),(643,1049460773398061206),(644,999917328266346633),(655,222658218901580),(656,16108069083),(660,186923084349460),(662,3984911099469519806484),(664,4722938502151640956966),(675,127556637737062),(679,255041945254910236869049860121),(681,130857454321766),(692,132505178579040),(693,31132422678500987499855913),(695,132505178546272),(696,114912455172192),(704,115457138711701987074515035),(707,195720653381637),(721,8892235975917911220369),(723,7748454937760345490329931776573502),(727,108203030288100961160831010),(730,6014115999072938770436),(735,7969961822626277163154),(748,572010483889315881),(749,130855172620390),(750,119311441666144),(751,119311441272928),(757,119310434631777),(759,229256765210721),(760,38385719310234436111564804),(761,6896333734051585923732026389897232),(764,15237433993832704917530),(767,13904159725234159616147472),(768,520007953307687208185576295438433829502996),(775,1531277205526126612),(778,100067035111527),(779,871548477452536439868466921501),(787,121510666272865),(790,12618104419557713690646),(803,132506789159014),(805,77379333097628834548940896),(808,122609976205408),(810,128106527785063),(812,576522880885121097),(813,69789662610405076845129225944647032887),(816,881516071388733438319091327001),(820,128106594902118),(823,141302211256416),(827,141302210764896),(829,141302077005920),(833,1085498916467212390),(834,9445732885817342558304),(835,9445732885816805687392),(837,9445723876418527690848),(843,6652910155277407963938611938967577),(844,84628054252212832490905608),(854,132504104607788),(856,7748752017072907241802323309821983),(857,132507191599206),(858,1878051627047657497),(859,414375151082479641),(860,3911115109376612048917),(863,132502896582758),(865,1071984266945257574),(867,7969961824275611672678),(868,1212453),(869,869295343665283174),(874,51510160858682525777925392121121079300),(875,208915800096865),(882,1085496717242605670),(883,1071984269093052518),(891,94019519832167),(898,1044943977483362406),(901,1603343596932366372),(904,1603340298195673124),(907,107606942240636057716105236),(913,67103500528892382568128608),(918,119859318120492),(926,11585127268431583174698),(929,869287647956238380),(932,963870936511217766),(940,7748752036719759636511760218554455),(943,1071984266005733478),(951,1022608594870200251660183732279),(958,1044941227764547628),(972,292180145990722748704585056264),(976,1927605518277951538),(984,463918595274416136),(997,131403116462125),(1011,106115422699664),(1012,106113677393948),(1021,141303418986592),(1027,216056316706820),(1028,27202085455049552476389380),(1029,218255339962372),(1030,220454363217924),(1031,220459195646028),(1033,224852409729028),(1034,427412266665259512823777056977336614010909),(1035,127241951433774327643832325),(1038,217706389553168),(1040,213858098855952),(1041,3547417),(1042,11074158632),(1043,1603343594650181673),(1045,3252489),(1046,576520131770032153),(1047,93696436957031684169343001),(1049,3350797),(1050,126033542186047456325828627),(1056,126034132481866612198375459),(1057,567637513113566328311248011565992840994824),(1067,106114751643692),(1070,208915800137788),(1072,7932969250889076572204),(1077,15237542083521692524599),(1079,3547421),(1082,1085473624411103334),(1085,8892235963821471334553),(1087,1878065922376876082),(1088,1896080320886358066),(1091,65289927264465261402693734),(1094,1153027620230996012),(1095,13135613066483088302100),(1101,3547433),(1102,3219755),(1105,3350827),(1106,1044953324540182630),(1108,208915733028924),(1110,3547437),(1111,14093889002891697938487),(1112,14093889002892771680311),(1113,93696436957031684236566569),(1117,3449143),(1120,3547447),(1122,3383611),(1126,11074158636),(1127,8560050448709150900326),(1130,3350845),(1131,8892235962721959706782),(1132,3350847),(1133,1540282755446136857),(1134,572019281995604009),(1140,92370050900013),(1143,3252551),(1149,3514697),(1152,33854018603831622046941230),(1153,217710416576588),(1155,3481959),(1156,224307486343244),(1157,3481969),(1161,3318097),(1165,3449173),(1167,1153027620029784108),(1169,3383639),(1172,3514711),(1174,15054254601830893584474),(1176,216061149134924),(1177,132507057733676),(1178,1572991),(1180,72242025639121463295442988),(1187,3514721),(1191,3416421),(1192,3449189),(1196,3383655),(1198,3449191),(1205,8892199942721368752172),(1214,572019280921731097),(1218,1531274456746663955),(1221,106114550341728),(1225,11437553315291949621286),(1227,572019281995989030),(1228,89463204128345290954842120),(1233,3383679),(1234,77379370009135229238321248),(1237,8154447287659701805158),(1242,633891799114804268322138554464),(1246,1966189),(1250,1153027620230996064),(1251,77379222417164391754752096),(1255,1603343596730949653),(1266,106115422830736),(1272,108203030288100962167349295),(1275,11342749842),(1276,58337681383400570451329068),(1278,3911115109376611991556),(1279,3416405),(1281,3481957),(1282,3166831054731258442075770483596567635896172548),(1283,16624242828372074685399044),(1287,3383607),(1289,4058770141604397555753),(1291,3416445),(1295,633898146602546543632504447144),(1298,3514709),(1300,9445602263283522601104),(1301,579414275919304368436798357548),(1302,106390194929471083826642973),(1303,487303957775044286251988678992109318160400),(1304,8458747756317574252873705974808580),(1305,208922041385068),(1306,107606942200097060577058821),(1310,115457138711701987074170927),(1312,13422633001),(1315,12482748461),(1317,132504104656992),(1321,100065961246871),(1322,83567782993929),(1323,1085473625820438688),(1326,2596462901704873439102631173144624),(1329,4722852922212842242084),(1342,119310501748832),(1344,195720318345289),(1350,106114751733918),(1356,106115691405456),(1360,229256764817437),(1364,208915799703597),(1369,84628054252205136379322373),(1374,106115422937238),(1376,1044931881915932808),(1382,12550676639),(1383,14093889002891899494462),(1392,999917328266346598),(1397,11437553315291949621270),(1405,12618104422856315822102),(1415,132504104607902),(1428,32644797411105990808772644),(1432,93695551328666912121307177),(1437,93696104717478324525719593),(1444,3578997143861528338457),(1446,12281438247),(1450,15385052980216275869701),(1451,3763523139640452431888),(1458,118209782268051),(1461,12281438231),(1470,93694961032856553415655449),(1472,316946806196426608513775009840),(1475,4722762844720790216729),(1478,16624427273292065200537604),(1482,3984965144864071508004),(1488,109961968525449),(1505,195719982325801),(1511,106115691372688),(1521,1603338647518871573),(1522,12550750271),(1526,121510666272797),(1528,1153027619291398207),(1534,132506788896870),(1539,4722780862419378339860),(1542,118210252169375),(1546,118210252169363),(1548,12101460469257546833928),(1551,62870636594532526574338181),(1552,732891937394538162075562434568),(1554,1612349146650828841),(1559,16624242828369326241873924),(1561,767561209928672056132652630020),(1562,9933307944),(1571,316951037621046507327889727529),(1572,1531274456746631187),(1573,742796666782169733297973993489),(1577,46524764840704485379734106967715774468),(1579,693275741697817789794676277265),(1580,38387305919409498479771664),(1586,14093889002892973367358),(1591,1531277205123080217),(1602,33853834064321745101848592),(1607,8191345279406278180960),(1610,519997982231509345931538905589624137261076),(1611,111225898343048035982704688),(1612,1531277205727543316),(1613,14093889002892973367390),(1614,102815678955548),(1615,14094172730220193169518),(1622,115457138711701987275530287),(1623,576514083516809257),(1626,1860056471602683930),(1630,118789506040538483340754964),(1632,106390195064580722116984864),(1636,1603340847951454243),(1637,1765480877145907216),(1640,408383371633673369426913821555890445221892),(1641,693273020434064475570141560849),(1645,945851177082421079851427061822),(1651,93696104717478324525588505),(1657,89464347826477860678475781),(1661,6287839149721668752245907385352196),(1662,732891937394538163725098360867),(1665,911162558709718157054817083409),(1666,208915800137805),(1670,115457138711701987275923518),(1671,693275741697817797491660365832),(1681,445905846233350148),(1684,1603340848153296964),(1697,1603340298195673129),(1701,1783460091014864912),(1702,316951037621258178709802115113),(1703,1531277205123047444),(1704,1896074823730921540),(1708,106398091230327483512053785),(1710,703177749821822150881258446868),(1711,1585329197751148561),(1712,4722852924960278781972),(1714,28412966773666577981521945),(1715,38689795660247137687805993),(1720,3984965144865950695484),(1721,107606942218111462241017897),(1725,1603338648525578281),(1728,4722762837024208822297),(1730,576522879609831460),(1738,1058448727910678691),(1750,886396504000045374724523704324),(1756,572019281995726896),(1766,10268876828),(1768,767547911855336759653988171780),(1777,2892087),(1778,7969961822626277163157),(1787,106390194929471083826618393),(1791,38387564236874176417480720),(1793,1711437684973338684),(1803,216056316764181),(1809,12987084341976450203673),(1811,118761684787223),(1822,11342610476),(1824,84630747620963331917119496),(1833,8892375584755768672420),(1842,107606942218118059310743572),(1846,105015105847459),(1857,117658147291287),(1863,869295345074593936),(1865,11437553315291882373142),(1870,1612358493171146790),(1872,1603343596999467044),(1874,195720653889572),(1882,576522881623097380),(1885,1720444883154165822),(1890,572010484828938265),(1894,824228558381310000),(1901,4722852928260760215612),(1913,4523294292652128203156230259589152),(1923,968380035039084688),(1925,106115422937254),(1926,8560194579840548241553),(1928,963875335832797335),(1942,1711438233655009309),(1946,402911603534287470364420850797956930076676),(1951,13208440776058034642985),(1953,303125),(1954,229256765210716),(1958,693275741697817789794676293649),(1973,11437427216151650689062),(1987,1603346895869419561),(1988,13134590746619298521124),(1990,4169450602749931757588),(2007,32154463441854623898315459030581878920089226690576),(2020,2875661),(2029,7969961797884983795848),(2038,8560226109437932511365),(2048,10872889493),(2056,1787951594537631748),(2086,63473233261631437804505800172007309328),(2087,8560262138234951475336),(2097,11007107100),(2101,1343509),(2104,115457138711701986202050622),(2107,106390195001530327132381216),(2114,1085498366510047334),(2117,174279707279436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2264135 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c16683d308b1 0x102c2fc80490c6a 0x236417f817118de 0x25d4415889d1262) (w 0x1e6c3a5896f12da 0x1c2c664835300d6 0x68c193832f1f12 0x289446288ad12a2)) (q (w 0x25e42ac855f0aaa 0x26544d0899b1126 0xc045ca8b8109e2 0x15c2188619071e) (w 0x4c242801d0fda 0x1b7438c825b0002 0x6022804f0702 0x11614086ad0479))) (q (q (w 0x2d406187031455 0xac4028815d015e 0x9a41d1888d0972 0xea411280268093) (w 0x29043698044804f 0x232027c0010026 0x26fa028c2370d5a 0x97202bc4af0746)) (q (w 0x415e406d8982 0x1c75281ce80e3 0x15e42be895113be 0x35847c6899b099a) (w 0x26fc24d82390f66 0x9ec4ee861101b2 0x19247e48074800f 0x13344378d5d022e)))) (q (q (q (w 0x360404e81ab1342 0x250c6fb84291e5a 0x1ce30885d51e8a 0x2045668521031d) (w 0xac420b82ab00ae 0x7f483b807313a6 0x3d144a18d5f000e 0x18442ea89e7137a)) (q (w 0x12406c87df046e 0x744df83a31c7a 0x1e03880130002 0x1b45aa89071b59) (w 0x2cc41a688b9117a 0x4a024c3ff04fa 0x14600089e700a2 0x23b41bd80051261))) (q (q (w 0xc12a8a17120e 0x22e445e857b09ae 0x2cc41a6856b0092 0xac44e98429077e) (w 0x5f45a485d5086a 0x12c413e87ab07fe 0x745a489dd008a 0x27341ff804f0d5a)) (q (w 0x44f38237083e 0x14400380710026 0x16013814e8007 0x16bc128906b1f19) (w 0x25446a88cc91d42 0x1b5c7a2899b12b6 0x1fb438a86110baa 0x3d0c7c440278dba))))) (q (q (q (q (w 0x33ec6e887951f1a 0x161c664880b1a96 0x266c48d89511892 0x22e42ea83bf0dae) (w 0x18447a289431abe 0x11636e87ed0e2a 0x1144e984f70009 0x3a3c11281dc800b)) (q (w 0xa6c24d83cd119a 0x273415183f1053a 0x400e8027000a 0x1d8400380710026) (w 0xd9c57040058006 0x274c1588415065a 0x185c07d862f00e6 0x21544a1814b145a))) (q (q (w 0x4cc2f789dd13be 0x38c2ea827b02fa 0x7f43f687150ec2 0x4003801307fe) (w 0x7403880050006 0x18bc173876c804f 0x5240a58e230582 0x17bc42a894312f2)) (q (w 0x1fb438a80d90baa 0xa8c1f980fb0dba 0x289419189de808b 0xf3446684f10242) (w 0x273415183f3008a 0x1430c81fd004e 0x400e80030fda 0x600380710026)))) (q (q (q (w 0x17456780770065 0x26544ee89a30dd2 0x295c03e86d703f6 0x1f8c39080150762) (w 0x191c03740038002 0x266c4ee89511786 0x26fc36b85d9132a 0x94439087e30006)) (q (w 0x27541108dcd079a 0x3f6a001c001009a 0x21ec56088252002 0x56c4ee86e900ba) (w 0x1f8c2738edb13be 0x161d887210002 0xcc4ee86c903f5 0x1443a900109ce))) (q (q (w 0x26fc00184310fc6 0x16000804d13aa 0x274c287877b0379 0x3b432386e709ba) (w 0x131c4ee815b13be 0x265446285d909ce 0x26844568c4b068e 0x1abc25d8711172a)) (q (w 0x2544390804304b6 0x1f8c30c87b71336 0x2003c4310002 0x1c00240138112) (w 0xc000804d13aa 0x176427382ac800b 0xd1c365822b0002 0x18640028495139a)))))) (q (q (q (q (q (w 0x1344ea80030862 0x82001c9e70002 0x1334072803b00ce 0xe24066880904be) (w 0xefc22684390096 0x1e9c39089d3148e 0x89454c40058002 0x2792003c4b90962)) (q (w 0x394c786849b049a 0x1da00ac6e9079a 0x60c20b87e700b6 0x1ba40028015104a) (w 0x1c843468a8113ba 0x161d88017092a 0x168c458842113a5 0x277437384dd0e66))) (q (q (w 0x298c0fd86bf0976 0x2ff424d83cd04a2 0x1ac4624800510ea 0x268c48d8951128e) (w 0x266c4cf89df118a 0x1b5c12089951342 0x12543d386110baa 0x1c8400189b3137e)) (q (w 0x402689d50fc6 0x291c1df8178800b 0x1e9c0fa87a713a6 0x298c26682a7079e) (w 0x184462489a304b6 0x35644ef86470baa 0x2654491899f128e 0x2f0c48d80031366)))) (q (q (q (w 0x1f8c36b899b12a2 0x142ec89dd0e42 0x15cc78340158002 0x151c138829d1fda) (w 0x2734382849b079a 0x191c4ef84dd002a 0x25444a38bc31ab2 0x267c4ee89231236)) (q (w 0x1b5c2ec89951336 0x1f8c39080031366 0xa9c000804d13aa 0xbbc13f4005800a) (w 0x2434405882104ae 0x1a42b18c851222 0x14b4307879b00d6 0x62c6608c490d62))) (q (q (w 0x38c0e480cf022e 0x26cc0fe87210baa 0x268c4ce86190006 0x246c4d0886f132a) (w 0x2aa44cf89471336 0x1e9c3f180050862 0x2fa00ac4950002 0x2b840a882c701f6)) (q (w 0x18bc32384dd1af6 0x72471180c90f36 0x7f439085d501c6 0x254448d834913be) (w 0x2aa44cf89471336 0x421883470fc6 0x26cc00280150c32 0x108a001c9e70006))))) (q (q (q (q (w 0xf645754005879e 0x564d18a0f115e 0x200ecc990b69 0x4540074021926a) (w 0x40042ef816301ea 0x11600180ea804f 0x29f432382b70d95 0x130400989dd139a)) (q (w 0x312c6a186af0976 0x266c46288ad12a2 0xd1c5ca89951342 0x274c390861f042e) (w 0x10c12d81bd148e 0x1fec02283a1137e 0x4e01089b30006 0x10e3fd83b107dd))) (q (q (w 0x51c0f584650d15 0x1e3c25a84450012 0x284c594873306e2 0x843fd87210002) (w 0x11612d80030ade 0xde41bb86830789 0xc01087fb04c2 0xa3423380a28093)) (q (w 0x121421a845308aa 0xf92025c7e90ff6 0x2bac4e9804b0336 0x249441188c1129e) (w 0x71431788db1256 0x277c20881070092 0x100402286470052 0x27343d38043137e)))) (q (q (q (w 0x4b40008a4b0fd2 0xc2b780210026 0x1ccc02f89d2808b 0xccc005862f09a2) (w 0x2c3c4d189bf092a 0x271c4ca87a3068e 0x103c3dc80290bba 0x1c8402284310c3e)) (q (w 0x1fec009812d0002 0x2e001856f0042 0x226c4e6811d137d 0x292c0218a0f1046) (w 0x2a040e6894d12ae 0xeca022c7210da2 0x136c5ab88ed1c2e 0x236c2f480b88093))) (q (q (w 0x30642a880490b3e 0x248c41188fb09fe 0x255c4aa825906e6 0x74c4cc8c21129a) (w 0x96c52080470d5e 0x10c20089cd137e 0x1fec3908a4b0fd2 0x4b411d80450982)) (q (w 0x4c010800b13ba 0x10c406740038006 0x277400987210006 0xc5a001c9e70016) (w 0x27c43b6876b0b02 0x1a343678ea51936 0xc3f087190e76 0x25444ca89a312b2))))))) (q (q (q (q (q (q (w 0x1e9c4ce890b1336 0xb6c61a400b8002 0x8846e6906307d2 0x402689d5137e) (w 0x1c45889d28027 0x151c37381550e66 0x13740e7849b079a 0x4c4d98d5913be)) (q (w 0x125400b800b0cd2 0x248c3b0835f137e 0x266c48d89951346 0x1f8436b899f128e) (w 0x1344ea80030e32 0x88425940138002 0x3e3470b82188043 0x10d401089b30baa))) (q (q (w 0x1e6c39f8c590f8e 0x13cc0d187110aaa 0x130c7c38d7b1992 0x251c009825b0dba) (w 0x267c4d189511216 0x1b5c4ca899b133a 0x1344ea87190c22 0x1d84000835f0fc2)) (q (w 0xc7c70140138006 0x25344bb89951d4a 0x439d87e10e32 0x105a010c0030d9e) (w 0x319421a807d08d6 0x29c4e980211346 0x1344ea80030fc2 0x41c74940218002)))) (q (q (q (w 0x154c373827313be 0x283c4d187c50e66 0x1f8424c844d132a 0x10e00087a70006) (w 0x22941e682d7209d 0x19a42ee84dd110e 0xa2c6ca8340808b 0x126c1e5828f0ebe)) (q (w 0x35c78884168093 0x1140248c350306 0x84334804313a6 0x125400b81a91366) (w 0x1fa40018761137e 0x402689d50026 0xd8c5f281088087 0x2602024c2a704e6))) (q (q (w 0x1c640d18a5d0736 0x1e9c00186dd0702 0x22b4668404b8002 0x1e644958041007a) (w 0x228c26c82ff0c5a 0x24c448488ed1066 0xe0468287b30c16 0x248c0c0403d8b96)) (q (w 0xc0d1804b12ee 0xf2025c1070b96 0x12c39f87370d72 0x67401682710472) (w 0x34143d986030c16 0x237415387e10e32 0x1e9c001801904b6 0x106a016c1070002))))) (q (q (q (q (w 0x176c00681830f96 0x362ee84dd0b7e 0x12c4c0889b19f9 0xc36e83810346) (w 0x9c412589e48097 0x37341d38083079a 0x124006404f8fd2 0x177402789b307fe)) (q (w 0xa9c02689d50026 0x274c36e838111ba 0xc00080430032 0x29f4027400d879e) (w 0x236c12c85f28093 0x266c491889b1236 0x8e401e89951342 0x1e9c3f080d90936))) (q (q (w 0x17ca01ec10707fe 0x246c46d825919fa 0x26844cd89231136 0xf41e6802d132a) (w 0xffc025873f0e6e 0x139438c800d13be 0x96c46e87e90fc2 0x1244d986dd0702)) (q (w 0xa9c001801913a6 0x1344ea80130086 0x8c741400d8002 0x6d447480350cf6) (w 0x2dc1e68571033a 0x12bc24d83b90162 0x117455e829b053a 0x344e6837f1e16)))) (q (q (q (w 0x237400c89d30092 0xc3b08043054e 0x1344ea80130fd2 0x32f4476400d8002) (w 0x18f426c868f13fe 0x359408584c51172 0x172c2bc800116fa 0x14c01989b28027)) (q (w 0x1c64273800b0cd2 0x266c48d89a11046 0x1f8442e899f128e 0x4001800d0862) (w 0x17c2005c495137e 0xa5412b825f070e 0x1a3475a8db918ca 0x1f8442e89951346))) (q (q (w 0x8e00087a70006 0x59c00789f7119d 0x8bc53e805d01ea 0xec40b402d8cd2) (w 0x2ec045825f099a 0x23144cd844d018a 0x21744d0886f132a 0x400184310fc2)) (q (w 0x16e2019c0e30c3e 0x10d44e2807d0cee 0x106201ac04d13aa 0x115c3738a530f96) (w 0x10d401a8a8d0ca2 0x137401989d30b4e 0x4f44ef85dd039e 0x8c334802d1366)))))) (q (q (q (q (q (w 0x125400b87a70016 0x268c02689d5137e 0x10c43f0885d132a 0x2e00680010006) (w 0x147c0ba8cb50ac1 0x22844058913011e 0x1c4439f82ff113e 0x33240d18327061a)) (q (w 0x646b38c4b0b0e 0x2c12d83810dba 0x22b44ca84e50e32 0x242c4cd89511342) (w 0x10c43f0885d133a 0x2e0008003001a 0x277c1a786030cb1 0x9946c28027148e))) (q (q (w 0x26fc6e6906304a2 0x6ea006c27b0fd2 0x12bc16f8413015a 0xa2c1278421075e) (w 0xd3c1e5849b051e 0x180c4cd8e03148e 0x26cc2eb84511aa2 0x1c643f48021001a)) (q (w 0x1d840f4804d13aa 0x43f0827b0982 0x1254001800b13ba 0x41ac447400d937e) (w 0x266c128891b12a2 0x10c430f87b51b0a 0x43f08719001a 0x36001800b13ba)))) (q (q (q (w 0x17142ef8a551831 0x190464789df09b6 0x1f1a010c0010c5e 0x672011c7a71996) (w 0x12bc24d80970162 0x3c2c22e86c3053a 0x23bc0108023139a 0x37fc48189310382)) (q (w 0x182c2a8855d0e66 0x130c0d18c970c06 0x25ec3f48d050f66 0x10c44d188fb1336) (w 0x25344aa895113a6 0x209c00c86ef1b0a 0xa9c46e825b0702 0x1c643f0827b001a))) (q (q (w 0x7a4000804d13aa 0x2c4ee80030ec2 0x1b3c05586d68007 0x43f180030e2a) (w 0xc00d400b8d1a 0x246c03e8600801b 0x269c0d881ad0366 0x1b5c7a280851336)) (q (w 0xcec38489330642 0x3c3430a80550186 0x9a4729877d01b2 0x1f8c4ee86e91c7a) (w 0x1344ea80030746 0x175430880170002 0x664f3800d1366 0x13842f58de51c79))))) (q (q (q (q (w 0x5c001801909ca 0x26cc24a824113be 0x12ba00cc001001a 0x235c28481df03d6) (w 0x16f403e8ef28043 0x34401085eb1742 0xa4c01281fd01f2 0x21d4729877d0936)) (q (w 0x645fe8e3d04d2 0xc1d187e313ce 0x1e9c308804d13aa 0x125412089df0baa) (w 0x66000800d1366 0xc47c6831319b5 0x268c71e80d90972 0x1b5c4ee899509ba))) (q (q (w 0x1c5413d800b06be 0x9044ef80190ec2 0x3424a80171366 0x275400183a30fc6) (w 0x2e4df8001009a 0xf9c1f083c30da9 0xe540fc809e8033 0xa441e440219aba)) (q (w 0x8e403880d11da 0xe8c446815d0971 0x8c40ed402784d2 0x3094323402d90c2) (w 0x15bc3c787930e66 0x228c17d840c8063 0x3434826890902da 0x2641d484af086a)))) (q (q (q (w 0xce0008cad0006 0xd621486210c1a 0x18fc1e385ff1729 0x32b42148033102a) (w 0x10d468687c70132 0x400183a9095e 0x14c41474033806a 0x3b3201ac00104e6)) (q (w 0xee0008e9d055e 0xf614e86b30225 0x1c2438a8037004d 0x402689d50006) (w 0x15402d839e804f 0xba43a180c30676 0x23144c9873d04e6 0x33c4ca89dd141e))) (q (q (w 0x12541d180270f72 0xc15e89bf04d2 0x187c000804d13aa 0x9d440a40438852) (w 0x283c4628b3b1326 0x422687a70006 0x1ccc0df4049877e 0x4643c786430052)) (q (w 0x203c12885691276 0xba40b8833b0622 0x1ab401b873d0816 0x35744a683bf089a) (w 0x277c30f80e310ce 0x273402489170646 0x402689d51496 0x12e00182bd0852)))))))) (q (q (q (q (q (q (q (w 0x8ec6798cd31719 0xc4010801104ea 0x257459d8aeb1326 0x224402588c91176) (w 0x1e9c024885310ce 0x1ab452580e9139a 0x1c3c38f89bd006e 0x187c02187090e2a)) (q (w 0x1344ea89d30852 0xc15e80e30002 0x279c3f080148043 0x1344ea882f0052) (w 0x283c00182bd0002 0x3e40128c1e802b 0x12ac5e783cd0ae2 0x1b1c01688cd095a))) (q (q (w 0x292c4f3839900b2 0x27742ee8015139a 0x1ee406789df132a 0xc15e80210356) (w 0x10c000804d13aa 0x864e984290c3e 0x3194447804513b9 0x266c4d1891b12a2)) (q (w 0x1ecc03e89df132a 0x7c4c589e7105a 0x38c10484d1004e 0xc4df89b30746) (w 0x187c000804d13aa 0xa60108025879e 0x1344ea84d11379 0x1940cf40438002)))) (q (q (q (w 0xc0c20b833f02d6 0x8744c5885708be 0x1344ea800303da 0x215c51440458002) (w 0x1a1434586510ae2 0x2fc43e340498bba 0x8144e3862f10ae 0x1244d58bed0a7e)) (q (w 0x223c4ee85dd008a 0x21bc48d89511e7e 0x26844cd89591346 0x25f43d989df132a) (w 0x275400189e70fc2 0x43d3861f009a 0x9e47b5404981c6 0x10d45018b570d4e))) (q (q (w 0x247466981ef076e 0x22e442a865512d6 0x1ad43c98a1f0b3a 0x86c2a884ed0982) (w 0x100c11d8a4113ba 0x38c01482a70c3e 0x275400186ad1366 0xd12025c001009a)) (q (w 0x94419d83030612 0x191c4a7868d0d52 0x1e3c3c9895b0d9a 0x1ab4025856f0062) (w 0x1344ea80030092 0xa44d980430002 0x15c416c40498042 0x12e21a8a990f8e))))) (q (q (q (q (w 0x3cfc1e78a530195 0x16e2027c00112b2 0x13c20b804b0cde 0x1144ee85dd09ba) (w 0x246c4a88f3f111e 0x266c4ac89a310de 0x1ecc4ef89951342 0x1243ef8037105a)) (q (w 0x1e9c30f804d13aa 0x26cc02180e30002 0x12a022c0210052 0x1cac22f85491316) (w 0x17740278287082e 0x246c4a8888f13ba 0x277c4ca899b1346 0x279c3f0897d0f66))) (q (q (w 0x1e9c30f804d13aa 0x1264d980e30002 0x1ad44da88551c81 0x277410d855109da) (w 0x187c201823b1482 0x27543fd80e3054e 0x24cc0048001009a 0xa44d980430092)) (q (w 0x12e02280030042 0x52c31781ed0d0d 0x2484491882311b6 0x277c1918107122e) (w 0x12c2b789a50822 0x1243fd80091266 0x27540018043008a 0xa40108001009a)))) (q (q (q (w 0xb2014c9b301c6 0x20b413989df132e 0x1f7c01b89bd1e16 0x187c001891f1496) (w 0x1344ea845d1366 0x844e680438002 0x15e42a740218052 0x26fc1d184b88053)) (q (w 0x275401087e90006 0x23ca022c001009a 0x43f08d4d0ede 0x253c09786608093) (w 0x339c45c804b93fe 0x114430580490d2e 0xfc26085d70b3e 0x843f489dd0dde))) (q (q (w 0x1e9c4d9804d13aa 0x311c6a686dd054e 0xefc00080450fc2 0x22ec1c68cfa807f) (w 0x1a2c32d85870aa2 0x542ee894d12ee 0x1344ea80210fd2 0xefc22687a71366)) (q (w 0x1b7400087e1137a 0x1264f3803f008a 0x4c085817f0989 0xefc000844d0af2) (w 0x1244ca8a328027 0x139400989df002a 0x26f43f08d4d007e 0x1144d9800113ce)))))) (q (q (q (q (q (w 0x287c3288358807f 0x275400186ad0d0e 0x210a024c001009a 0x186c47e88f51046) (w 0x2904153840309fe 0x26cc4ee80470982 0x1240f5833c809f 0x12600089b50d0e)) (q (w 0x19541bc83770d05 0x15443c787930092 0xa9c1e7823b009e 0xc35684b5008a) (w 0x1344ea80210fd2 0x230445940498002 0xc43c989630c8e 0xc35680490ade))) (q (q (w 0x114000804d13aa 0x1544027403193a6 0x843f4823b136a 0x114000804d13aa) (w 0xc01889330012 0x21a022c9d3007e 0x1142b786870c96 0xfc01880091266)) (q (w 0xc4e9844d077e 0x1344ea80210fd2 0x3a004c9b30002 0xd840c181870e5a) (w 0x22007c19d0372 0x843f4800309d6 0x26000804d13aa 0x141c334802913bd)))) (q (q (q (w 0x2440f381eb00c2 0xd41ac874305c2 0x3dc24d84af1cda 0x26fc1d18e3d04d2) (w 0x26cc01087e90006 0x2401b87df079e 0x4226804d13aa 0x12a014c9d3077e)) (q (w 0xc62eb84c10dba 0x23d46738b7d0d2d 0x114430580311172 0x353422687a70bae) (w 0xfe00083bf188e 0x83c45d89a91929 0x1e9c6298d031866 0x3742c982b8808b))) (q (q (w 0x311c4d98021008a 0x26f466487df077e 0xdc2c386dd0ff6 0x402689d50012) (w 0x5cc32188ae808b 0x22e445d88351352 0x27f449d80ff15d6 0x160c2c78d29101e)) (q (w 0x341430580450b1a 0x265466485870f66 0x214c48b894d12ee 0x277400989df002a) (w 0xa436e8d4d007e 0x26f401b87df1366 0x1344ea80090ff6 0x264e983bf0002))))) (q (q (q (q (w 0xddc29383ad0249 0x1fa427b800f06f2 0x27540018009001f 0x260008021009a) (w 0x6e403d8bcf13f1 0x1c14009c49b033a 0x277c21a8860802b 0x134c00a87b118ca)) (q (w 0x23d44cd8c191152 0x130402380311aa2 0x26cc3f489dd0dde 0x26f43058603054e) (w 0x292c4f386dd003e 0x402689d50006 0x2f3c0178722802b 0xa63f4802d0bba))) (q (q (w 0x1fa401487490025 0x31945a68e9c8027 0xa64d189590002 0x4c4ee85d70029) (w 0x180c4d989a30052 0x2754525801f13ce 0x560018001009a 0xaa425784350a61)) (q (w 0x1cec752876d06e2 0x3992014c6dd0002 0x4c4ee84c10bae 0x25344bb89cf0052) (w 0x7c36e8015122e 0xc52589e7137a 0x402689d50fd2 0x8400ac6031366)))) (q (q (q (w 0xbe00489cd092a 0x402018c5d71ae5 0x1b1c3ca89df0c7a 0xf3412888cd1f12) (w 0x2424294857b01b2 0x31246a88813098e 0x33242c380030002 0x254401889dd0dba)) (q (w 0x13742dc403f9236 0x1bc401f85cb13be 0xddc33d866f0a4e 0xc44ee801306f2) (w 0x25e448d89510052 0x1ecc7a2899b124a 0x279c4de8399003e 0x27543f480031496))) (q (q (w 0x4e4d98001009a 0x273424a8021005e 0x84001800f0012 0x6c000804d13aa) (w 0x5400940098006 0x1344ea8003001e 0x26cc1ff89cd0002 0x2e1a007c009001a)) (q (w 0xcc5028797028a 0xb45e784ad0132 0xec51a8cc90e2e 0x268c437891b12a2) (w 0x266c21488c512b2 0x274c4ef89951342 0x38c021882d0f66 0x26f436e800f0c3e))))))) (q (q (q (q (q (q (w 0x292c00f839913ce 0x275400183ff139a 0x344d98009009a 0x39c4d440098002) (w 0x277c3468c650af2 0x7ac03085090cd2 0xb841ac809103ce 0xdc01a8e6d0e86)) (q (w 0x1f425789d30fbe 0x32741f780f70936 0x38f41d184950fd2 0x9a4000804d13aa) (w 0x26fc001800d002e 0xd64257400f8012 0x2140f680930122 0x1942a6802b034a))) (q (q (w 0x1cf417480c30676 0x26544d088c510de 0x187c4e984290f72 0x9a406c800f004a) (w 0x5c1d180271c7a 0xc0048495137e 0x34000804d13aa 0x10ca005c00b0013)) (q (w 0xf7c469869f10d6 0xae4098880d0b16 0xffc026800301ca 0x265444988551172) (w 0x269c3d389430d62 0x184448d8c490bde 0x266c4a88cc90baa 0x2400087e30dae)))) (q (q (q (w 0x1334141400f8016 0x175402680031ac2 0x266c48d800b07fe 0x2400087e30dae) (w 0x4c42ab82068027 0x312400980e5001e 0x269c4cd86b11236 0x22e442a88931286)) (q (w 0x13400185ef0dae 0x242ea86110fc6 0x2c1ff80010f4e 0xf7c0ec8f34801f) (w 0x43d380090006 0x86200ac89307fe 0x1f8c70b89fd0c66 0x242ea86110002))) (q (q (w 0x374072871f0e1e 0x21fc4a78be2802f 0x1a4412a83c1002a 0x1f8c02686b1002e) (w 0x242ea800b0c22 0x37407280010f4e 0x2204619832a802f 0x1a74352858b07be)) (q (w 0x26a4460889b04ba 0xc00b89af134e 0x175430887e3009a 0xffc00087a70012) (w 0x374072800f0016 0x1e841ed82ce8037 0x1a942c580411e9a 0x27fc12e81310d3a))))) (q (q (q (q (w 0x268c411889b0206 0x252c4a18947141e 0x39406e801b1282 0x17543f1804d0006) (w 0xffc00087a70012 0x422a00dc00f0016 0x2cec229843320e2 0x22e442a8c571f5e)) (q (w 0x43d380090006 0x15ac480401f87fe 0x135c20382f31162 0x23544768a310866) (w 0x1e7c498890313fa 0x31246a78c99125a 0x7c4ff8a1716aa 0x1f8c02680030d62))) (q (q (w 0x9043d385d50c22 0x2c1ff80010012 0x6c007871f0e1e 0x27fc5aa8282801f) (w 0x269c41188c1003f 0x40268003135e 0x2c1ff80090baa 0x283c411801e8043)) (q (w 0x3c4a0894b1286 0x134001801b0042 0xffc00485d50002 0x144e9400f8016) (w 0x43d38993000b 0x234c0cc880e803f 0x1b5c13784330d42 0x9e1b7817b004b)))) (q (q (q (w 0x7c45c89ff142e 0x18443f1804d0006 0x277c1ff85d5054e 0x1b4c00889dd0482) (w 0xd7c3b089cd001e 0x344d980090002 0x264c01240298016 0x23044ff8a1706de)) (q (w 0x13400189af134e 0x2430880010fc6 0xa2012c00b0022 0xa9c3f1801f1bc6) (w 0x444ee824113be 0x1d8400780250da6 0x2c1ff800106be 0x344d985d5139a))) (q (q (w 0x1a842ce40298012 0xae45c89ff1e8a 0x1b4c0128029003e 0x1f8c4ee800f0022) (w 0xffc2ea82a70c22 0x273412089df0016 0xd7c3b0800d1366 0xb42014c0090002)) (q (w 0x343c34c81d919e6 0x215444989a7005b 0x1b402386b70ab6 0x1e9c1ff80290dbe) (w 0x1f8c0268003139a 0x26cc2ea800b0c22 0x41af8761001a 0x14fc31340298012)))))) (q (q (q (q (q (w 0x61401c819d0182 0x12b406b82cf00f6 0x30540908273179e 0xf3412888cd16ca) (w 0x3582017c0030012 0x43f1871f098e 0x1d147d740318012 0x1e8c3588a2f0e82)) (q (w 0x44ee81e10d1a 0xce4ef87610012 0x30642f58e270299 0xc401984e5008e) (w 0xbc06c849b18ae 0x23d44a1875913be 0x1f8c4ad88551126 0x26cc2ea800b0c22))) (q (q (w 0xd7c00186ad001a 0x24e201ac0090002 0x2f3c84286e500f6 0x30541b482a108ba) (w 0x2bea01bc6ad16ca 0x18dc08d8ebb16d6 0x233401b89df0f4a 0x184400087e3079a)) (q (w 0x26cc2ea800b054e 0xc3568009001a 0x36400e849a8073 0x1c244ee8039003b) (w 0xdbc5aa8c4904de 0x27fc50b85ef0d6a 0x2c30887e3006a 0xd7c00689b30baa)))) (q (q (q (w 0xba01ac0090002 0x9bc6ac89df003a 0x2d5449489471892 0x226c4ff8a1706de) (w 0xd44d789a7135a 0x175400586110fc6 0xd7c356800d1366 0x7600180090002)) (q (w 0x61474782250369 0x23344998337007a 0x290400183cd0072 0x1d22017c00b0da6) (w 0x1c2401b403583c2 0x251c6ac86d713be 0x26b44ff8a171252 0xf3401788cd134e))) (q (q (w 0x290436980350936 0xa9c00480010fc6 0xc00689b30016 0x24cc29184fc805f) (w 0x1ec0ce81850c4e 0x11745e784ad01ae 0x2d9460a812106d2 0x1ab400483cd119a)) (q (w 0xa5c1f840358006 0xca01bcbcf1e0e 0x256c4a184c1134e 0xd0c38485ef1ac2) (w 0x99c01b809900f6 0xd406c849b0062 0xbc00e8ec513be 0x1f8c1af86ad0052))))) (q (q (q (q (w 0x175400586110002 0xc004800d1366 0x2074664880a803b 0x129c4a880e501ba) (w 0x266c00986b11abe 0x21544a189a7132a 0x1b742f786d71172 0x18443f189e7137a)) (q (w 0x43d380090baa 0x4e005800d1366 0x156c42a88930059 0x8403680470d6e) (w 0x134001801b001e 0x242ea86110fc6 0x2c1ff80010f4e 0x264c00389d2801f))) (q (q (w 0x1e00186ad0002 0x27fc50b8947004d 0xc00388b9117e 0x430887e3009a) (w 0x3c01286d30022 0xffc00e80130ec2 0x26cc2ea89cd0016 0x1a00dc009001a)) (q (w 0x3c008801b0056 0x27341ff80130ec2 0x2c30880010fc6 0x2400689b30baa) (w 0xc00e8405003a 0x281c5c68018800f 0x129c2c384f31992 0x283c4f389bd0dba)))) (q (q (q (w 0x31244ce890b12a2 0x75c3d3899b1236 0x2c1ff86110fc6 0x1754000899f128e) (w 0x26844ca800d1366 0x8c002400f8012 0x1a7c2c580f310d6 0x5c00a8d711992)) (q (w 0x139c153804d01ca 0x268c4ac8a17195e 0x266c48d8c4912a2 0x2c1ff81d70f4e) (w 0x26542ea899f128e 0x43f187b71342 0x163b080090c22 0x114c36a82551719))) (q (q (w 0x1e7c2668cfb002a 0x146038c570b3a 0x268c5078a17009a 0x266c48d8c491046) (w 0x2c1ff81d70f4e 0x26542ea899f128e 0x43f187b71342 0x163b080090c22)) (q (w 0x1400886d3003d 0xa9c4e683ff001e 0x139c4ef800d1366 0x283c0058caf13ba) (w 0x1c3db89951346 0x2430880010fc6 0x41af84048023 0x4e00880030012))))))))) (q (q (q (q (q (w 0xc401b80990065 0x101401a80d90936 0x251c0088013005e 0x26544cf89591346) (w 0x139c65787b713be 0x43f18003000e 0x26cc2ea800b0c22 0x1b5a003c009001a)) (q (w 0x43f189bd001e 0x4044488400f8012 0x3fc61785630596 0x52c559818b03b2) (w 0x224c4a18cd303de 0x1f8c026800310aa 0x38c01881fd0baa 0xffc5a480010f4e))) (q (q (w 0x28f2008c00b0012 0x9d442082fd06a6 0x1a943cf89fd1146 0x3264137844f1a46) (w 0x9742f7898518de 0x444ff8a1716aa 0x2c30887e30006 0x38c01880090baa)) (q (w 0x62a008c0010f4e 0x334c64c826f190a 0x208c4ff8a17128e 0x1f8c4d789a7135a) (w 0xc42ea86110002 0x2c0048b4901c6 0x54438782f88027 0x1f8c36686d309ba)))) (q (q (q (w 0x7f42ea86110002 0x245a480e30062 0x10a400840158016 0x1d840098015000a) (w 0xffc5a489dd001e 0x4144ef800b139a 0x1c071861103fa 0x26cc00480010fc6)) (q (w 0x37fc64f4005801a 0x269c35882010246 0x17bc3cb857b1286 0x279c1af89bd1f1a) (w 0x184400280310baa 0x43f1800701c6 0x3e00689b30012 0x1bdc260908513b9))) (q (q (w 0x1c243ba831d1ac2 0x6544668081015e 0x3c2c2578c0d182a 0x10a44e9891f08ba) (w 0x4144ef800b054e 0x1c071861103fa 0x26cc00480010fc6 0x3c3568005001a)) (q (w 0x133403a40058006 0x2842b189151066 0x246c0c581170b3a 0x26844cd894310de) (w 0x1465787b71542 0x38c018800f0ec2 0xc4d985d5000e 0x2430880010fc6))))) (q (w 0x34031800d0016 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h61 h90 h92 h94 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2264135 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3316 u124 124) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,Z773,Z1411,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z290,Z3486,Z290,Z290⟩,Z932,Z1604,Z2482⟩,⟨⟨Z497,Z3663,Z497,Z497⟩,Z1050,Z1845,(R u101 Z2729 101)⟩,⟨⟨Z628,Z3832,Z628,Z628⟩,Z1195,(R u57 Z2080 57),Z2897⟩⟩,⟨⟨⟨Z61,Z3338,Z61,Z61⟩,Z796,Z1503,(R u62 Z2349 62)⟩,⟨⟨(R u7 Z338 7),Z3524,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z966 u67 67),Z1628,(R u50 Z2553 50)⟩,⟨⟨Z535,Z3715,Z535,Z535⟩,Z1088,(R u101 Z1891 101),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z675,Z3879,Z675,Z675⟩,Z1217,Z2174,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨⟨Z158,Z3401,Z158,Z158⟩,(R u1 Z827 1),Z1559,Z2401⟩,⟨⟨Z386,Z3579,Z386,Z386⟩,Z987,(R u50 (R u42 Z1726 42) 50),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z560,Z3758,Z560,Z560⟩,(R Z1127 u94 94),(R u101 Z1934 101),Z2817⟩,⟨⟨Z705,Z3998,Z705,Z705⟩,(R u57 Z1250 57),(R Z2221 u123 123),Z3231⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3445,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z885 u26 26),Z1582,Z2442⟩,⟨⟨Z451,Z3616,Z451,Z451⟩,(R Z1018 u92 92),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2666⟩,⟨⟨(R Z593 u92 92),Z3791,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z1165 71),(R Z2033 u39 39),Z2859⟩,⟨⟨(R u71 Z742 71),(R (R Z4150 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1362,Z2258,(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,Z777,(R Z1469 u61 61),Z2333⟩,⟨⟨(R Z298 u69 69),Z3501,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z943 u3 3),Z1608,Z2486⟩,⟨⟨Z509,Z3670,Z509,Z509⟩,Z1058,Z1853,Z2753⟩,⟨⟨Z637,Z3840,Z637,Z637⟩,Z1199,(R u42 Z2124 42),Z2906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R u65 Z65 65),(R u65 Z65 65)⟩,Z800,(R u62 Z1510 62),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨(R u7 Z343 7),Z3530,(R u7 Z343 7),(R u7 Z343 7)⟩,Z971,Z1632,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R Z544 u67 67),Z3722,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1099,Z1905,Z2795⟩,⟨⟨Z680,Z3883,Z680,Z680⟩,Z1222,Z2192,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3412,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u65 Z840 65),Z1564,(R Z2408 u39 39)⟩,⟨⟨(R u1 Z398 1),Z3593,(R u1 Z398 1),(R u1 Z398 1)⟩,Z991,(R u42 Z1730 42),(R Z2645 u123 123)⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,(R u7 Z1135 7),(R u101 Z1939 101),(R Z2831 u39 39)⟩,⟨⟨(R u7 Z714 7),(R (R Z4014 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1256 u26 26),(R u42 Z2225 42),(R Z3235 u61 61)⟩⟩,⟨⟨⟨Z261,Z3452,Z261,Z261⟩,(R u90 Z901 90),Z1586,Z2461⟩,⟨⟨(R Z461 u26 26),Z3620,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1023,Z1822,Z2692⟩,⟨⟨(R Z598 u92 92),Z3806,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u71 Z1172 71),Z2051,Z2875⟩,⟨⟨(R u71 Z749 71),(R (R Z4166 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1366,(R (R Z2273 u106 106) u124 124),Z3273⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z35,Z35⟩,Z783,(R Z1473 u61 61),(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨(R u71 Z320 71),Z3508,(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,Z1612,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z520,Z3691,Z520,Z520⟩,(R Z1073 u69 69),Z1866,(R u50 Z2760 50)⟩,⟨⟨(R Z649 u69 69),Z3866,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1203,(R u42 Z2132 42),Z2910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,Z804,(R u62 Z1520 62),Z2383⟩,⟨⟨(R u71 Z363 71),Z3546,(R u71 Z363 71),(R u71 Z363 71)⟩,Z976,(R (R Z1654 u92 92) u94 94),Z2594⟩,⟨⟨Z548,Z3735,Z548,Z548⟩,Z1103,(R u37 Z1909 37),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z689,Z3944,Z689,Z689⟩,Z1226,Z2196,(R u62 Z3178 62)⟩⟩,⟨⟨⟨Z181,Z3427,Z181,Z181⟩,Z864,Z1569,Z2415⟩,⟨⟨(R u65 Z415 65),Z3601,(R u65 Z415 65),(R u65 Z415 65)⟩,Z995,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u50 Z2650 50)⟩,⟨⟨Z572,Z3778,Z572,Z572⟩,(R u7 Z1143 7),Z2011,Z2837⟩,⟨⟨(R u7 Z722 7),Z4057,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1342,Z2232,Z3247⟩⟩,⟨⟨⟨Z267,Z3467,Z267,Z267⟩,(R Z913 u114 114),Z1591,Z2465⟩,⟨⟨Z477,Z3651,Z477,Z477⟩,Z1032,Z1830,Z2700⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,Z1182,Z2055,Z2885⟩,⟨Z761,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2281 37),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3333,(R u1 Z42 1),(R u1 Z42 1)⟩,Z790,(R (R Z1497 u94 94) u125 125),(R u62 Z2345 62)⟩,⟨⟨Z334,Z3514,Z334,Z334⟩,Z956,Z1617,(R u50 Z2542 50)⟩,⟨⟨Z526,Z3708,Z526,Z526⟩,Z1079,Z1870,(R u50 Z2766 50)⟩,⟨⟨Z663,Z3875,Z663,Z663⟩,Z1210,(R (R u42 Z2141 42) u58 58),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,Z811,Z1555,Z2389⟩,⟨⟨(R u71 Z367 71),Z3574,(R u71 Z367 71),(R u71 Z367 71)⟩,Z981,(R (R Z1658 u92 92) u94 94),Z2616⟩,⟨⟨Z553,Z3753,Z553,Z553⟩,(R Z1123 u94 94),(R u37 Z1915 37),Z2810⟩,⟨⟨(R Z701 u94 94),Z3982,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1231,(R (R Z2217 u105 105) u123 123),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨⟨Z185,Z3436,Z185,Z185⟩,Z876,Z1578,(R Z2430 u103 103)⟩,⟨⟨Z440,Z3612,Z440,Z440⟩,Z1000,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2657⟩,⟨⟨Z577,Z3784,Z577,Z577⟩,(R u7 Z1149 7),Z2028,Z2850⟩,⟨⟨(R u71 Z733 71),Z4106,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1353,Z2241,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z285,Z3475,Z285,Z285⟩,Z922,Z1597,Z2472⟩,⟨⟨(R Z488 u106 106),Z3656,(R Z488 u106 106),(R Z488 u106 106)⟩,(R Z1044 u5 5),Z1839,(R u37 Z2712 37)⟩,⟨⟨(R Z620 u5 5),Z3827,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1189,(R u57 (R u42 Z2067 42) 57),Z2890⟩,⟨Z769,(R (R Z1393 u89 89) u123 123),(R Z2299 u61 61),Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,Z774,(R (R Z1418 u26 26) u60 60),Z2329⟩,⟨⟨Z293,Z3491,Z293,Z293⟩,Z935,Z1605,Z2483⟩,⟨⟨Z499,Z3665,Z499,Z499⟩,Z1051,Z1849,(R u101 Z2736 101)⟩,⟨⟨Z631,Z3833,Z631,Z631⟩,Z1196,(R u42 Z2118 42),Z2898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,Z797,(R u62 Z1504 62),Z2359⟩,⟨⟨(R u7 Z339 7),Z3525,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z968 u67 67),Z1629,(R u50 Z2557 50)⟩,⟨⟨Z538,Z3716,Z538,Z538⟩,Z1092,(R u101 Z1892 101),(R u50 Z2772 50)⟩,⟨⟨Z677,Z3880,Z677,Z677⟩,Z1219,Z2183,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z159,Z3403,Z159,Z159⟩,(R u1 Z828 1),Z1560,(R Z2404 u39 39)⟩,⟨⟨Z387,Z3586,Z387,Z387⟩,Z988,(R u42 Z1727 42),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z564,Z3759,Z564,Z564⟩,(R Z1128 u94 94),(R u101 Z1936 101),Z2821⟩,⟨⟨(R u7 Z707 7),Z4000,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z1251 57),(R (R Z2222 u105 105) u123 123),(R Z3232 u61 61)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3446,(R Z190 u67 67),(R Z190 u67 67)⟩,Z891,Z1583,Z2456⟩,⟨⟨(R u42 Z453 42),Z3617,(R u42 Z453 42),(R u42 Z453 42)⟩,(R Z1020 u92 92),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2679⟩,⟨⟨(R Z595 u92 92),Z3792,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u71 Z1167 71),(R Z2034 u39 39),Z2862⟩,⟨⟨(R u71 Z745 71),Z4158,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1363,Z2267,(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R u65 Z22 65),(R u65 Z22 65)⟩,Z778,(R Z1470 u61 61),(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨(R u7 Z304 7),Z3503,(R u7 Z304 7),(R u7 Z304 7)⟩,Z944,Z1609,Z2487⟩,⟨⟨Z512,Z3677,Z512,Z512⟩,Z1060,Z1854,(R u50 Z2754 50)⟩,⟨⟨Z641,Z3841,Z641,Z641⟩,Z1200,(R u42 Z2126 42),Z2907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,(R u65 Z66 65),(R u65 Z66 65)⟩,Z801,Z1514,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨(R u7 Z344 7),Z3531,(R u7 Z344 7),(R u7 Z344 7)⟩,Z972,Z1641,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R Z545 u67 67),Z3724,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1100,(R u37 Z1906 37),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z682,Z3884,Z682,Z682⟩,Z1223,Z2193,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3415,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u65 Z843 65),Z1565,Z2409⟩,⟨⟨(R u1 Z401 1),Z3595,(R u1 Z401 1),(R u1 Z401 1)⟩,Z992,(R u50 Z1731 50),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z569,Z3764,Z569,Z569⟩,(R u7 Z1137 7),(R u101 Z1940 101),(R Z2832 u39 39)⟩,⟨⟨(R u7 Z716 7),Z4034,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u122 (R u90 Z1334 90) 122),(R u42 Z2227 42),(R Z3237 u61 61)⟩⟩,⟨⟨⟨Z264,Z3454,Z264,Z264⟩,Z902,Z1588,Z2462⟩,⟨⟨Z467,Z3642,Z467,Z467⟩,Z1025,Z1824,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z599,Z3818,Z599,Z599⟩,(R u71 Z1174 71),Z2052,Z2880⟩,⟨(R u71 Z751 71),Z1367,(R (R Z2275 u106 106) u124 124),Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3327,(R u1 Z36 1),(R u1 Z36 1)⟩,Z785,Z1487,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z321 71),Z3509,(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,Z1613,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3694,Z522,Z522⟩,(R Z1075 u69 69),Z1867,(R u62 Z2762 62)⟩,⟨⟨(R Z651 u69 69),Z3868,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1205,(R u42 Z2135 42),Z2911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R u65 Z70 65),(R u65 Z70 65)⟩,Z806,(R Z1521 u26 26),Z2385⟩,⟨⟨(R u71 Z364 71),Z3550,(R u71 Z364 71),(R u71 Z364 71)⟩,Z977,(R (R Z1655 u92 92) u94 94),Z2600⟩,⟨⟨Z549,Z3739,Z549,Z549⟩,Z1108,(R u37 Z1910 37),Z2806⟩,⟨⟨Z696,(R (R Z3957 u60 60) u124 124),Z696,Z696⟩,Z1227,Z2203,(R u62 (R (R Z3179 u58 58) u61 61) 62)⟩⟩,⟨⟨⟨Z182,Z3432,Z182,Z182⟩,Z865,Z1571,Z2418⟩,⟨⟨(R u65 Z418 65),Z3602,(R u65 Z418 65),(R u65 Z418 65)⟩,Z996,Z1765,(R u50 Z2651 50)⟩,⟨⟨Z573,Z3780,Z573,Z573⟩,(R u7 Z1145 7),Z2023,Z2839⟩,⟨⟨(R u7 Z723 7),(R (R Z4062 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1346,(R u42 Z2234 42),Z3257⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3469,(R Z269 u5 5),(R Z269 u5 5)⟩,Z917,Z1592,Z2466⟩,⟨⟨(R u90 Z478 90),Z3652,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1034,Z1831,(R u37 Z2703 37)⟩,⟨⟨Z611,Z3824,Z611,Z611⟩,Z1183,Z2056,Z2886⟩,⟨Z764,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2285 37),Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3335,(R u1 Z43 1),(R u1 Z43 1)⟩,Z791,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨(R u7 Z335 7),Z3515,(R u7 Z335 7),(R u7 Z335 7)⟩,Z958,Z1618,(R u50 Z2544 50)⟩,⟨⟨Z529,Z3710,Z529,Z529⟩,Z1080,(R u37 Z1876 37),(R u62 Z2767 62)⟩,⟨⟨Z664,Z3876,Z664,Z664⟩,Z1212,(R (R u42 Z2142 42) u58 58),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z152,Z3386,Z152,Z152⟩,(R u1 Z814 1),Z1556,Z2392⟩,⟨⟨(R u71 Z368 71),Z3575,(R u71 Z368 71),(R u71 Z368 71)⟩,Z982,Z1712,Z2618⟩,⟨⟨Z557,Z3754,Z557,Z557⟩,(R Z1124 u94 94),Z1931,Z2811⟩,⟨⟨(R Z702 u94 94),Z3994,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1232,(R Z2218 u105 105),(R u62 (R Z3184 u58 58) 62)⟩⟩,⟨⟨⟨Z186,Z3437,Z186,Z186⟩,(R u50 Z877 50),Z1579,(R Z2432 u103 103)⟩,⟨⟨Z441,Z3613,Z441,Z441⟩,Z1008,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u50 Z2659 50)⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,(R u71 Z1158 71),Z2029,(R Z2855 u103 103)⟩,⟨⟨(R u71 Z736 71),Z4110,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1355,(R Z2248 u60 60),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z287,Z3477,Z287,Z287⟩,Z924,Z1598,Z2473⟩,⟨⟨Z493,Z3658,Z493,Z493⟩,(R Z1046 u5 5),Z1842,(R u37 Z2716 37)⟩,⟨⟨(R Z621 u5 5),Z3828,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1191,(R u57 (R u42 Z2070 42) 57),Z2893⟩,⟨Z770,Z1399,(R u101 Z2304 101),Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,Z775,Z1447,(R u42 Z2330 42)⟩,⟨⟨(R Z295 u69 69),Z3495,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z938 u3 3),Z1606,Z2484⟩,⟨⟨Z500,Z3666,Z500,Z500⟩,Z1054,Z1851,(R u101 Z2742 101)⟩,⟨⟨Z632,Z3835,Z632,Z632⟩,Z1197,(R u42 Z2121 42),Z2901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R u65 Z63 65),(R u65 Z63 65)⟩,Z798,Z1508,Z2370⟩,⟨⟨(R u7 Z341 7),Z3527,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z969 u67 67),Z1630,(R u50 Z2560 50)⟩,⟨⟨(R Z540 u67 67),Z3718,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1094,(R u101 Z1901 101),(R u62 Z2773 62)⟩,⟨⟨Z678,Z3881,Z678,Z678⟩,Z1220,Z2188,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z160,Z3405,Z160,Z160⟩,(R u1 Z830 1),Z1562,(R Z2406 u39 39)⟩,⟨⟨(R u1 Z389 1),Z3589,(R u1 Z389 1),(R u1 Z389 1)⟩,Z989,(R u50 Z1728 50),(R Z2643 u113 113)⟩,⟨⟨Z565,Z3760,Z565,Z565⟩,Z1129,(R u101 Z1937 101),Z2824⟩,⟨⟨(R u7 Z710 7),Z4001,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z1253 57),Z2223,(R Z3233 u61 61)⟩⟩,⟨⟨⟨Z247,Z3449,Z247,Z247⟩,(R u90 Z892 90),Z1584,Z2457⟩,⟨⟨(R u42 Z455 42),Z3618,(R u42 Z455 42),(R u42 Z455 42)⟩,(R Z1021 u92 92),Z1818,Z2680⟩,⟨⟨(R Z596 u92 92),Z3801,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u71 Z1169 71),(R Z2036 u39 39),Z2865⟩,⟨⟨(R u71 Z746 71),(R (R Z4159 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1364,(R (R Z2270 u106 106) u124 124),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R u65 Z31 65),(R u65 Z31 65)⟩,Z780,(R Z1471 u61 61),(R u62 Z2339 62)⟩,⟨⟨(R u7 Z305 7),Z3505,(R u7 Z305 7),(R u7 Z305 7)⟩,Z945,Z1610,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z515 u3 3),Z3689,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1067,Z1858,(R u62 Z2755 62)⟩,⟨⟨Z644,Z3854,Z644,Z644⟩,Z1201,(R u42 Z2128 42),Z2908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R u65 Z67 65),(R u65 Z67 65)⟩,Z802,(R u62 Z1515 62),(R (R Z2381 u106 106) u126 126)⟩,⟨⟨(R u71 Z361 71),Z3534,(R u71 Z361 71),(R u71 Z361 71)⟩,Z974,Z1642,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z546,Z3727,Z546,Z546⟩,Z1101,(R u37 Z1907 37),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z683,Z3885,Z683,Z683⟩,Z1224,Z2194,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z179,Z3424,Z179,Z179⟩,(R u65 Z849 65),Z1566,Z2411⟩,⟨⟨(R u1 Z402 1),Z3596,(R u1 Z402 1),(R u1 Z402 1)⟩,Z993,(R u50 (R u42 Z1732 42) 50),Z2647⟩,⟨⟨Z570,Z3775,Z570,Z570⟩,(R u7 Z1139 7),(R u101 Z1941 101),Z2833⟩,⟨⟨(R u7 Z719 7),(R (R Z4047 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),Z2228,Z3245⟩⟩,⟨⟨⟨Z265,Z3456,Z265,Z265⟩,(R u90 Z904 90),Z1589,Z2463⟩,⟨⟨(R u90 Z469 90),Z3644,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1028,Z1825,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z602,Z3820,Z602,Z602⟩,(R u71 Z1175 71),Z2053,Z2881⟩,⟨Z758,Z1384,Z2276,(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,Z787,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u62 Z2343 62)⟩,⟨⟨(R u71 Z330 71),Z3510,(R u71 Z330 71),(R u71 Z330 71)⟩,Z952,Z1614,(R u57 Z2503 57)⟩,⟨⟨Z523,Z3696,Z523,Z523⟩,Z1076,Z1868,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z652,Z3873,Z652,Z652⟩,Z1206,(R (R u42 Z2138 42) u58 58),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,Z808,Z1553,Z2386⟩,⟨⟨(R u71 Z365 71),Z3559,(R u71 Z365 71),(R u71 Z365 71)⟩,Z979,(R Z1656 u94 94),Z2613⟩,⟨⟨Z551,Z3750,Z551,Z551⟩,Z1109,(R u37 Z1912 37),Z2807⟩,⟨⟨(R Z699 u94 94),Z3963,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1228,Z2205,(R u62 (R (R Z3180 u58 58) u61 61) 62)⟩⟩,⟨⟨⟨Z183,Z3433,Z183,Z183⟩,(R u50 Z868 50),Z1572,Z2420⟩,⟨⟨(R u65 Z424 65),Z3604,(R u65 Z424 65),(R u65 Z424 65)⟩,Z997,Z1773,Z2653⟩,⟨⟨Z574,Z3782,Z574,Z574⟩,(R u7 Z1146 7),Z2025,Z2841⟩,⟨⟨(R u7 Z725 7),(R (R Z4076 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1347,(R u42 Z2236 42),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3471,(R Z270 u5 5),(R Z270 u5 5)⟩,Z919,Z1594,Z2470⟩,⟨⟨(R u90 Z480 90),Z3653,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1036,Z1836,(R u37 Z2706 37)⟩,⟨⟨Z612,Z3825,Z612,Z612⟩,Z1184,Z2057,Z2887⟩,⟨Z765,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2291 37),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3336,(R u1 Z44 1),(R u1 Z44 1)⟩,Z794,(R (R Z1499 u89 89) u125 125),(R u42 Z2347 42)⟩,⟨⟨(R u7 Z336 7),Z3519,(R u7 Z336 7),(R u7 Z336 7)⟩,Z961,Z1620,(R u50 Z2547 50)⟩,⟨⟨Z531,Z3712,Z531,Z531⟩,Z1083,(R u37 Z1885 37),(R u62 Z2768 62)⟩,⟨⟨Z668,Z3877,Z668,Z668⟩,Z1213,(R (R u42 Z2143 42) u58 58),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z155,Z3388,Z155,Z155⟩,(R u1 Z821 1),Z1557,Z2394⟩,⟨⟨(R u71 Z369 71),Z3577,(R u71 Z369 71),(R u71 Z369 71)⟩,Z983,(R u42 Z1723 42),Z2619⟩,⟨⟨Z558,Z3756,Z558,Z558⟩,Z1125,(R u101 Z1932 101),Z2813⟩,⟨⟨(R Z703 u94 94),Z3995,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1233,(R (R Z2219 u105 105) u123 123),Z3211⟩⟩,⟨⟨⟨Z187,Z3439,Z187,Z187⟩,(R u50 Z880 50),Z1580,(R Z2434 u103 103)⟩,⟨⟨(R u42 Z444 42),Z3614,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1012,Z1799,(R u50 Z2660 50)⟩,⟨⟨Z581,Z3787,Z581,Z581⟩,(R u71 Z1161 71),Z2030,(R Z2856 u103 103)⟩,⟨⟨(R u71 Z739 71),(R (R Z4111 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1358,Z2254,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z288,Z3479,Z288,Z288⟩,Z926,Z1600,Z2474⟩,⟨⟨Z494,Z3660,Z494,Z494⟩,(R Z1047 u5 5),Z1843,(R u37 Z2719 37)⟩,⟨⟨(R Z625 u5 5),Z3829,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1193,(R u57 (R u42 Z2074 42) 57),Z2894⟩,⟨Z771,Z1400,(R u101 Z2311 101),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3319,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z776,Z1449,(R u62 Z2332 62)⟩,⟨⟨(R Z296 u69 69),Z3500,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z940 u3 3),Z1607,Z2485⟩,⟨⟨Z503,Z3668,Z503,Z503⟩,Z1056,Z1852,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z635,Z3837,Z635,Z635⟩,Z1198,(R u42 Z2122 42),Z2905⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R u65 Z64 65),(R u65 Z64 65)⟩,Z799,(R u62 Z1509 62),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨(R u7 Z342 7),Z3528,(R u7 Z342 7),(R u7 Z342 7)⟩,Z970,Z1631,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R Z541 u67 67),Z3719,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1098,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2783⟩,⟨⟨Z679,Z3882,Z679,Z679⟩,Z1221,Z2191,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z161,Z3408,Z161,Z161⟩,Z833,Z1563,(R Z2407 u39 39)⟩,⟨⟨(R u1 Z392 1),Z3591,(R u1 Z392 1),(R u1 Z392 1)⟩,Z990,(R u50 (R u42 Z1729 42) 50),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z567,Z3762,Z567,Z567⟩,(R u7 Z1132 7),(R u101 Z1938 101),(R Z2829 u39 39)⟩,⟨⟨(R u7 Z713 7),Z4002,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u57 Z1254 57),(R u42 Z2224 42),(R Z3234 u61 61)⟩⟩,⟨⟨⟨Z259,Z3451,Z259,Z259⟩,(R u90 Z895 90),Z1585,Z2458⟩,⟨⟨(R u42 Z458 42),Z3619,(R u42 Z458 42),(R u42 Z458 42)⟩,(R Z1022 u92 92),Z1819,Z2683⟩,⟨⟨(R Z597 u92 92),Z3803,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u71 Z1171 71),Z2049,Z2869⟩,⟨⟨(R u71 Z748 71),(R (R Z4162 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1365,(R (R Z2272 u106 106) u124 124),Z3272⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3324,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z782,(R Z1472 u61 61),(R u42 Z2340 42)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3506,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z947,Z1611,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z519 u3 3),Z3690,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1072 u69 69),Z1865,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R Z647 u69 69),Z3861,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1202,(R u42 Z2130 42),Z2909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R u65 Z68 65),(R u65 Z68 65)⟩,Z803,(R u62 Z1516 62),Z2382⟩,⟨⟨(R u71 Z362 71),Z3545,(R u71 Z362 71),(R u71 Z362 71)⟩,Z975,(R (R Z1653 u92 92) u94 94),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z547,Z3733,Z547,Z547⟩,Z1102,(R u37 Z1908 37),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z685,Z3886,Z685,Z685⟩,Z1225,Z2195,(R u62 Z3172 62)⟩⟩,⟨⟨⟨Z180,Z3425,Z180,Z180⟩,(R (R Z859 u89 89) u113 113),Z1568,Z2414⟩,⟨⟨Z410,Z3599,Z410,Z410⟩,Z994,Z1751,(R u50 Z2648 50)⟩,⟨⟨Z571,Z3776,Z571,Z571⟩,(R u7 Z1141 7),Z1957,Z2834⟩,⟨⟨(R u7 Z720 7),Z4050,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1341,Z2230,Z3246⟩⟩,⟨⟨⟨Z266,Z3458,Z266,Z266⟩,(R u90 Z907 90),Z1590,Z2464⟩,⟨⟨(R u90 Z472 90),Z3645,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1030,Z1828,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z605,Z3821,Z605,Z605⟩,Z1177,Z2054,Z2883⟩,⟨Z759,(R (R Z1388 u89 89) u92 92),(R u37 Z2278 37),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3332,(R u1 Z41 1),(R u1 Z41 1)⟩,Z788,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2344⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3512,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z954,Z1616,(R u57 Z2506 57)⟩,⟨⟨Z525,Z3707,Z525,Z525⟩,Z1077,Z1869,(R u50 Z2765 50)⟩,⟨⟨Z654,Z3874,Z654,Z654⟩,Z1209,(R (R u42 Z2140 42) u58 58),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z87,Z3384,Z87,Z87⟩,Z809,Z1554,Z2388⟩,⟨⟨(R u71 Z366 71),Z3572,(R u71 Z366 71),(R u71 Z366 71)⟩,Z980,(R Z1657 u92 92),Z2615⟩,⟨⟨Z552,Z3752,Z552,Z552⟩,Z1121,(R u37 Z1913 37),Z2808⟩,⟨⟨Z700,(R (R Z3977 u60 60) u124 124),Z700,Z700⟩,Z1229,Z2214,(R u62 (R (R Z3181 u58 58) u61 61) 62)⟩⟩,⟨⟨⟨Z184,Z3434,Z184,Z184⟩,(R u50 Z871 50),Z1577,Z2427⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3610,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z999,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2654⟩,⟨⟨Z576,Z3783,Z576,Z576⟩,(R u7 Z1148 7),Z2026,Z2843⟩,⟨⟨Z728,Z4078,Z728,Z728⟩,Z1348,(R u42 Z2238 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z284,Z3472,Z284,Z284⟩,Z921,Z1595,Z2471⟩,⟨⟨(R u90 Z483 90),Z3654,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1038,Z1837,(R u37 Z2710 37)⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,Z1187,(R Z2059 u103 103),Z2889⟩,⟨Z768,(R (R Z1392 u92 92) u123 123),(R u37 Z2294 37),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,Z795,Z1502,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨(R u7 Z337 7),Z3521,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z964 u67 67),Z1627,(R u50 Z2551 50)⟩,⟨⟨Z532,Z3713,Z532,Z532⟩,Z1087,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z674,Z3878,Z674,Z674⟩,Z1215,Z2170,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z156,Z3390,Z156,Z156⟩,(R u1 Z823 1),Z1558,Z2398⟩,⟨⟨(R u71 Z370 71),Z3578,(R u71 Z370 71),(R u71 Z370 71)⟩,Z985,(R u50 Z1724 50),Z2620⟩,⟨⟨Z559,Z3757,Z559,Z559⟩,(R Z1126 u94 94),(R u101 Z1933 101),Z2815⟩,⟨⟨(R Z704 u94 94),(R (R Z3996 u60 60) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u57 Z1248 57),(R (R Z2220 u105 105) u123 123),Z3230⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3443,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u50 Z883 50),Z1581,Z2435⟩,⟨⟨(R u42 Z447 42),Z3615,(R u42 Z447 42),(R u42 Z447 42)⟩,(R Z1017 u92 92),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u50 Z2663 50)⟩,⟨⟨Z583,Z3789,Z583,Z583⟩,(R u71 Z1163 71),Z2031,(R Z2858 u103 103)⟩,⟨⟨(R u71 Z740 71),(R (R Z4144 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1360,Z2256,Z3264⟩⟩,⟨⟨⟨Z289,Z3483,Z289,Z289⟩,Z928,Z1603,Z2476⟩,⟨⟨Z496,Z3661,Z496,Z496⟩,(R Z1049 u5 5),Z1844,(R Z2722 u61 61)⟩,⟨⟨Z626,Z3830,Z626,Z626⟩,Z1194,(R u57 Z2076 57),Z2896⟩,⟨Z772,Z1402,(R u101 Z2317 101),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
