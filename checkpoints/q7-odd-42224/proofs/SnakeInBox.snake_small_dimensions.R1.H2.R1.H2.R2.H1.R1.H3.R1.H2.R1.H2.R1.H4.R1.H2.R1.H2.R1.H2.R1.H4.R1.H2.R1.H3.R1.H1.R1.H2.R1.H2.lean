import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2267796 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 93696104730989123407855654) (lf 57731139051561) (lf 102264782405656)) (node (lf 14027202705) (lf 12953567408) (lf 8121147479) (lf 109963377180726)) (node (lf 14966579355) (lf 909391) (lf 3277083) (lf 139651399532616)) (node (lf 32438613270563) (lf 68725718605909) (lf 3359079) (lf 32438613270563))) (node (node (lf 1155205) (lf 66524816023577) (lf 59930565189677) (lf 11544002604)) (node (lf 47832447000599) (lf 55531042086981) (lf 69826438225983) (lf 12482936890)) (node (lf 106113677893777) (lf 5704933395) (lf 3506487) (lf 15435874388)) (node (lf 129754184654988) (lf 122610245099679) (lf 3473785) (lf 129754184654988))) (node (node (lf 110512261243017) (lf 35738356244535) (lf 140203907735787) (lf 17046929534)) (node (lf 84628054252200188107210760) (lf 99135754527527676485877828) (lf 8389599297) (lf 123158187999296)) (node (lf 55528088969221) (lf 118761685827734) (lf 3408201) (lf 139653010145376)) (node (lf 35737416605737) (lf 1013430876934635680) (lf 11275395112) (lf 35737416605737))) (node (node (lf 1187975) (lf 105015911309471) (lf 1085498367919587504) (lf 139649252048936)) (node (lf 14832378013) (lf 1925315) (lf 3482023) (lf 15436636262)) (node (lf 127005875298467) (lf 66526963769417) (lf 3359063) (lf 127005875298467)) (node (lf 106114751733905) (lf 130857454854310) (lf 819207) (lf 106114751733905)))) (node (node (node (lf 1597573) (lf 104465886920854) (lf 132506789404841) (lf 109961363914776)) (node (lf 10403111059) (lf 12953452704) (lf 7986798679) (lf 117659958689846)) (node (lf 8191210140627843104918) (lf 1958095) (lf 3309861) (lf 819279)) (node (lf 102816082665643) (lf 123709890977949) (lf 3539303) (lf 102816082665643))) (node (node (lf 581639) (lf 94905178124558541550600218) (lf 68726792429613) (lf 1278019)) (node (lf 118208171548823) (lf 112163408068740) (lf 17114710206) (lf 126456320278586)) (node (lf 123705863905425) (lf 12544200349672429731908) (lf 3440955) (lf 17046683732)) (node (lf 7449468971) (lf 1843297) (lf 3219847) (lf 7449468971))) (node (node (lf 95118293082253) (lf 69823216672815) (lf 140203773485287) (lf 13087604776)) (node (lf 10805780617) (lf 8560262142083443769540) (lf 8121098337) (lf 12885884992)) (node (lf 56627600613411) (lf 66526426882133) (lf 3162443) (lf 1015908)) (node (lf 97318524526761) (lf 6913024035) (lf 12483354682) (lf 97318524526761))) (node (node (lf 1433735) (lf 140200551833775) (lf 974947) (lf 13087637548)) (node (lf 2214846491) (lf 7315628109) (lf 3211529) (lf 1015875)) (node (lf 1384489) (lf 123709622509721) (lf 3539287) (lf 1384489)) (node (lf 7084346957107568115856) (lf 1908841) (lf 16107044871) (lf 7084346957107568115856)))) (node (node (node (lf 1597587) (lf 104465886920854) (lf 7181459499) (lf 123155503644696)) (node (lf 1253509) (lf 811075) (lf 8523849851) (lf 12214796342)) (node (lf 10625756967207516225552) (lf 132506252353741) (lf 3506473) (lf 1695864)) (node (lf 1053944579064430763) (lf 69825498701911) (lf 3482023) (lf 1053944579064430763))) (node (node (lf 1630343) (lf 12752216218) (lf 131957302050988) (lf 1278036)) (node (lf 6715326495144419672198) (lf 98531217785703672605851654) (lf 8523849841) (lf 139650460008506)) (node (lf 2617548835) (lf 1761367) (lf 3408193) (lf 14362280022)) (node (lf 11879702695) (lf 123710025212065) (lf 3441021) (lf 11879702695))) (node (node (lf 918820095555379332) (lf 106115691405471) (lf 132507192107241) (lf 11274977320)) (node (lf 102815008792731) (lf 8560262142083443753096) (lf 3195139) (lf 1597519)) (node (lf 56628540137507) (lf 48934106505241) (lf 3342667) (lf 15436054630)) (node (lf 132503030849705) (lf 13134550210374361710628) (lf 13422878792) (lf 132503030849705))) (node (node (lf 2214731785) (lf 9371810785588483047582) (lf 1007699) (lf 126455380754476)) (node (lf 6375596059) (lf 14832738501) (lf 3260687) (lf 13422420040)) (node (lf 89464347826474012186542088) (lf 1794139) (lf 3318163) (lf 89464347826474012186542088)) (node (lf 3691405347) (lf 66528037642343) (lf 1015815) (lf 3691405347)))) (node (node (node (lf 4630585349) (lf 66524279136297) (lf 16040943787) (lf 10201530392)) (node (lf 30238247673875) (lf 55530505183301) (lf 8255135803) (lf 12482797626)) (node (lf 123705863954585) (lf 132505178546321) (lf 3359031) (lf 17047347326)) (node (lf 96768634470540) (lf 140202833862871) (lf 3252619) (lf 96768634470540))) (node (node (lf 40134926082057) (lf 68723839311931) (lf 69826438324327) (lf 15436316774)) (node (lf 18143619768329) (lf 8486430125394151096454) (lf 8523817057) (lf 12885549120)) (node (lf 24741763391523) (lf 103367511432038939215052822) (lf 3211591) (lf 126458870415456)) (node (lf 12819226791) (lf 8302034753247350751392) (lf 10200743943) (lf 12819226791))) (node (node (lf 385055) (lf 140200686117047) (lf 132507191877809) (lf 126455112319016)) (node (lf 10805813403) (lf 12175328519692063703106) (lf 3293443) (lf 15033983072)) (node (lf 127004935774371) (lf 53332287332377) (lf 3424597) (lf 139654083887216)) (node (lf 132503030833321) (lf 108203214782563847118798886) (lf 1106004) (lf 132503030833321))) (node (node (lf 10805715081) (lf 4362592289) (lf 679987) (lf 139649520484396)) (node (lf 12819112095) (lf 15906480269) (lf 3473689) (lf 13422592072)) (node (lf 127555161366694) (lf 14967087323) (lf 3424613) (lf 127555161366694)) (node (lf 1499191) (lf 66528037642341) (lf 10470227992) (lf 1499191))))) (node (node (node (node (lf 1106053) (lf 93696104730989123407855638) (lf 66528037642281) (lf 105563317338136)) (node (lf 7674638256168252833928) (lf 12953567392) (lf 8121147447) (lf 12214460470)) (node (lf 12819095703) (lf 1712335) (lf 3178785) (lf 688207)) (node (lf 58827831894059) (lf 68725987057749) (lf 3408231) (lf 58827831894059))) (node (node (lf 73735) (lf 66524279021593) (lf 68727060930661) (lf 12215091254)) (node (lf 47832446984211) (lf 55531042021381) (lf 115457101795695841518534718) (lf 117660227125306)) (node (lf 123705863938193) (lf 6107619411) (lf 3522871) (lf 16107044948)) (node (lf 1433647) (lf 140202699612319) (lf 3506553) (lf 1433647))) (node (node (lf 6198790635083801870468) (lf 34638576148527) (lf 140203907735783) (lf 100066832859176)) (node (lf 10330573028833030774792) (lf 99135754527523827993837576) (lf 8389533793) (lf 12885721152)) (node (lf 10773096719422698307588) (lf 122060220711062) (lf 3457353) (lf 15435874404)) (node (lf 26941055115281) (lf 6913040483) (lf 11543830572) (lf 26941055115281))) (node (node (lf 1302673) (lf 140200551866551) (lf 1085498367919390896) (lf 100067101294636)) (node (lf 14832345229) (lf 1925339) (lf 3514795) (lf 16107044931)) (node (lf 127005875364007) (lf 66526963769369) (lf 3408215) (lf 127005875364007)) (node (lf 132504104607913) (lf 1071984270166769830) (lf 1106020) (lf 132504104607913)))) (node (node (node (lf 1204359) (lf 12752183462) (lf 132506789159081) (lf 10201194520)) (node (lf 1253523) (lf 565315) (lf 7986798647) (lf 123157516910646)) (node (lf 1318945) (lf 1712209) (lf 3375401) (lf 15435874383)) (node (lf 102815948431523) (lf 123709890863261) (lf 3391851) (lf 102815948431523))) (node (node (lf 1122439) (lf 94905178124557991190806554) (lf 59930162339885) (lf 1597596)) (node (lf 118209782161559) (lf 1630279) (lf 17114579134) (lf 131953878499386)) (node (lf 123708011454617) (lf 1531274456747122770) (lf 3522875) (lf 14362116182)) (node (lf 7449468967) (lf 53332690051105) (lf 3375485) (lf 7449468967))) (node (node (lf 112710479126669) (lf 69823216672799) (lf 140203773452463) (lf 109962437656616)) (node (lf 972865490711134344) (lf 7969930299079227113608) (lf 8121098305) (lf 12885917760)) (node (lf 30239724216359) (lf 48934106603545) (lf 3195211) (lf 17046683748)) (node (lf 106114751783085) (lf 59930162520133) (lf 12885426183) (lf 106114751783085))) (node (node (lf 1433759) (lf 140200551833759) (lf 974931) (lf 11543412780)) (node (lf 2214846487) (lf 14832771277) (lf 3162383) (lf 1597564)) (node (lf 57728185999399) (lf 123709622395033) (lf 3277149) (lf 57728185999399)) (node (lf 8855234388183685070992) (lf 66527500755045) (lf 16107233392) (lf 8855234388183685070992)))) (node (node (node (lf 1597603) (lf 35737953558553) (lf 109412288176133265261609002) (lf 10201366552)) (node (lf 1286277) (lf 1614019) (lf 8389615675) (lf 12214829110)) (node (lf 106113677910173) (lf 132505178579089) (lf 3522857) (lf 1015887)) (node (lf 1417261) (lf 105785658228184424664121374) (lf 3359091) (lf 1417261))) (node (node (lf 1122313) (lf 104466155389082) (lf 130307833036972) (lf 14362574934)) (node (lf 7895918115861830975622) (lf 98531217821735768159698950) (lf 8523849825) (lf 12885450816)) (node (lf 87650737709102135901454371) (lf 103367511432038939215151174) (lf 3522881) (lf 14362312790)) (node (lf 12819243183) (lf 123710025179297) (lf 3473789) (lf 12819243183))) (node (node (lf 918828891648401540) (lf 140200686117051) (lf 132507192107217) (lf 117659019165736)) (node (lf 102814874558611) (lf 647245) (lf 3227907) (lf 1597524)) (node (lf 56628540203047) (lf 66526426882073) (lf 3244369) (lf 139653412798566)) (node (lf 132504104607919) (lf 13134568226422339960868) (lf 1105999) (lf 132504104607919))) (node (node (lf 3288473609) (lf 9371806279240076607646) (lf 1007667) (lf 131952938975276)) (node (lf 4228112407) (lf 15906480325) (lf 3293455) (lf 13422461000)) (node (lf 89464347826477860678582280) (lf 6376104027) (lf 3514795) (lf 89464347826477860678582280)) (node (lf 3691405331) (lf 66527500755017) (lf 1106044) (lf 3691405331)))) (node (node (node (lf 4630814725) (lf 66524279136281) (lf 130857723322538) (lf 10201563160)) (node (lf 47830433718291) (lf 55531042054213) (lf 8389501021) (lf 13087752250)) (node (lf 123708011454623) (lf 132506252353681) (lf 3408183) (lf 14362001492)) (node (lf 129754184655018) (lf 123710025162911) (lf 3375481) (lf 129754184655018))) (node (node (lf 79791760605864921497911300) (lf 68723570860077) (lf 61030076833839) (lf 16107405424)) (node (lf 48929945346057) (lf 8486466157489704943750) (lf 8523817025) (lf 13893107776)) (node (lf 55528088969251) (lf 122060287959238) (lf 3227975) (lf 131956428636256)) (node (lf 16040583343) (lf 1013431976714764448) (lf 10201653272) (lf 16040583343))) (node (node (lf 647199) (lf 140200686117039) (lf 132507057856689) (lf 131952670539816)) (node (lf 10537361549) (lf 1794253) (lf 3326211) (lf 819267)) (node (lf 100617059377319) (lf 66526426865737) (lf 3473749) (lf 1015928)) (node (lf 106114751766673) (lf 108203214755541699262988326) (lf 14362001415) (lf 106114751766673))) (node (node (lf 11879456905) (lf 4362575905) (lf 13651140118577370775602) (lf 102266795671606)) (node (lf 14966595743) (lf 663631) (lf 3490073) (lf 131954818023496)) (node (lf 1044931881915957384) (lf 14967070875) (lf 3457381) (lf 1044931881915957384)) (node (lf 34638307680279) (lf 62129454227497) (lf 92369177608216) (lf 34638307680279))))) (node (node (node (node (lf 1204357) (lf 93696104703966975552176150) (lf 66527500509225) (lf 10201096216)) (node (lf 5570224147) (lf 106115624206496) (lf 8523800679) (lf 13893025846)) (node (lf 14966579351) (lf 1695943) (lf 3244321) (lf 1695828)) (node (lf 10994736874783114616866) (lf 68725718556749) (lf 3457383) (lf 10994736874783114616866))) (node (node (lf 188423) (lf 94905178124558541550665770) (lf 62129722662957) (lf 12483526714)) (node (lf 47832447049751) (lf 97926681079912863791333380) (lf 140203773386943) (lf 123157785346106)) (node (lf 123708011454621) (lf 5839151123) (lf 3359035) (lf 983124)) (node (lf 3288719399) (lf 140202699579551) (lf 3539321) (lf 3288719399))) (node (node (lf 7379382255801213173892) (lf 34638576148511) (lf 132507192058031) (lf 102265856147496)) (node (lf 10805780631) (lf 99135754527527676485877768) (lf 8389533761) (lf 126456722931776)) (node (lf 1368103) (lf 1777753) (lf 3490121) (lf 16107044964)) (node (lf 62125695672361) (lf 7181475939) (lf 12214919222) (lf 62125695672361))) (node (node (lf 1433745) (lf 140200551866543) (lf 1085498367650955440) (lf 102266124582956)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 3547567) (lf 983107)) (node (lf 6715398561535624495238) (lf 66526426767385) (lf 3473751) (lf 6715398561535624495238)) (node (lf 132503030800529) (lf 127558852591782) (lf 15435874311) (lf 132503030800529)))) (node (node (node (lf 1335431) (lf 12752183446) (lf 128108541313192) (lf 10201235480)) (node (lf 1286291) (lf 581699) (lf 7986667575) (lf 126456051843126)) (node (lf 35736342749209) (lf 53331750363153) (lf 3408169) (lf 16107044943)) (node (lf 129204227498147) (lf 123160135155916) (lf 3285391) (lf 129204227498147))) (node (node (lf 1237127) (lf 105015911211163) (lf 132507057873069) (lf 13423050824)) (node (lf 118208171532435) (lf 56630687899719) (lf 140203706269886) (lf 12483231802)) (node (lf 123708011454609) (lf 1531272257522516036) (lf 3211583) (lf 126458199326806)) (node (lf 7449600047) (lf 123710025212121) (lf 3391869) (lf 7449600047))) (node (node (lf 95118293049477) (lf 96114251527134608856825886) (lf 9372022478413690945710) (lf 11274936360)) (node (lf 1269787) (lf 8560226109437932765320) (lf 8120967233) (lf 139650862661696)) (node (lf 56628003282983) (lf 66526963769431) (lf 3244363) (lf 131956831289446)) (node (lf 132503030849709) (lf 13134568226422340206660) (lf 12886007872) (lf 132503030849709))) (node (node (lf 927837191354318982) (lf 7084410014100092207262) (lf 974899) (lf 117659287601196)) (node (lf 4228128799) (lf 15906513101) (lf 3211535) (lf 17046683715)) (node (lf 57727112241161) (lf 119311374549144) (lf 3162463) (lf 57727112241161)) (node (lf 8855301943827497287824) (lf 57731273498697) (lf 983047) (lf 8855301943827497287824)))) (node (node (node (lf 873787397950718084) (lf 66524816023607) (lf 16040960235) (lf 126454038577176)) (node (lf 85772108710020) (lf 1630403) (lf 8523833403) (lf 139650191573046)) (node (lf 123705863954589) (lf 132506252353737) (lf 3244331) (lf 1695868)) (node (lf 59926672416811) (lf 123710025195735) (lf 3391859) (lf 59926672416811))) (node (node (lf 22541666164741) (lf 12550750362) (lf 131957301805228) (lf 15033663584)) (node (lf 7896026205551422750854) (lf 127008023060679) (lf 8523849793) (lf 13087801408)) (node (lf 11476983971) (lf 103367511432038939215151126) (lf 3547567) (lf 139652339056726)) (node (lf 16040468655) (lf 123710025113761) (lf 3383707) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 106115691372719) (lf 132507192107185) (lf 123156577386536)) (node (lf 120409073885339) (lf 745551) (lf 3252619) (lf 14362001475)) (node (lf 96218610196643) (lf 53332287332425) (lf 3375445) (lf 16107110512)) (node (lf 106114751766697) (lf 1892455) (lf 1695879) (lf 106114751766697))) (node (node (lf 3288604689) (lf 1581121) (lf 811091) (lf 11543707692)) (node (lf 6375858207) (lf 15906611405) (lf 3326223) (lf 117661166649416)) (node (lf 89464347826477860678565896) (lf 6241869851) (lf 3375461) (lf 89464347826477860678565896)) (node (lf 3959840803) (lf 66527500754985) (lf 17046683655) (lf 3959840803)))) (node (node (node (lf 1122437) (lf 35737953443865) (lf 1941613) (lf 139648178307096)) (node (lf 30238650343447) (lf 46734143692805) (lf 14020088513050138345532) (lf 109963645616186)) (node (lf 106113677893785) (lf 5839167571) (lf 3424567) (lf 15033172052)) (node (lf 1062946280693907596) (lf 140202833862815) (lf 3408249) (lf 1062946280693907596))) (node (node (lf 92919001391241) (lf 68723839311917) (lf 110621361578709332567638062) (lf 1278072)) (node (lf 10330573028833030774806) (lf 1646665) (lf 8389599345) (lf 12885590080)) (node (lf 24741763391493) (lf 999917878962077846) (lf 3342663) (lf 15033368672)) (node (lf 1450033) (lf 1013431976714698912) (lf 1277959) (lf 1450033))) (node (node (lf 647215) (lf 140200686117023) (lf 132507057660081) (lf 11275272232)) (node (lf 14832345243) (lf 1925325) (lf 3350935) (lf 1597540)) (node (lf 127005875314855) (lf 48933972287513) (lf 3490133) (lf 17046683768)) (node (lf 132504104607917) (lf 108203214782563847118569510) (lf 14362402902) (lf 132504104607917))) (node (node (lf 14026940553) (lf 96716463925156082222497824) (lf 8523817079) (lf 105565330604086)) (node (lf 10671579287) (lf 647239) (lf 3522841) (lf 13422755912)) (node (lf 127555161366664) (lf 122060556427418) (lf 3506533) (lf 127555161366664)) (node (lf 34638307581975) (lf 66527500738633) (lf 94568200896536) (lf 34638307581975))))) (node (node (node (node (lf 1335429) (lf 93696104730989123407757334) (lf 132506789404873) (lf 13087473688)) (node (lf 1237139) (lf 106115624206496) (lf 8523800631) (lf 12214501430)) (node (lf 14966841503) (lf 1827023) (lf 3359011) (lf 14362001487)) (node (lf 96218878664867) (lf 12839492374438441861196) (lf 3506535) (lf 96218878664867))) (node (node (lf 319495) (lf 94905178124558541550665754) (lf 68726792429645) (lf 12886179904)) (node (lf 100615985504407) (lf 918844288368394372) (lf 17114710238) (lf 12483067962)) (node (lf 106113677861009) (lf 51132995625029) (lf 3391803) (lf 1015892)) (node (lf 7449485359) (lf 9371950412022486253726) (lf 3187075) (lf 7449485359))) (node (node (lf 7379454313395251101828) (lf 69823216705591) (lf 140203907735727) (lf 105564391079976)) (node (lf 88520954929289) (lf 99135754527527676485861384) (lf 8389402689) (lf 131954281152576)) (node (lf 30239321546787) (lf 48934106603593) (lf 3539273) (lf 983140)) (node (lf 91882494649641645491191824) (lf 6778806307) (lf 12482723847) (lf 91882494649641645491191824))) (node (node (lf 1302663) (lf 140200551866527) (lf 1085497268139327664) (lf 105564659515436)) (node (lf 1302559) (lf 6241755205) (lf 3383707) (lf 1597560)) (node (lf 8486322024707362447494) (lf 123709622509769) (lf 3490135) (lf 8486322024707362447494)) (node (lf 132504104607889) (lf 130857387475110) (lf 15436144742) (lf 132504104607889)))) (node (node (node (lf 1335443) (lf 12282282134) (lf 7449960491) (lf 117657945423896)) (node (lf 1286297) (lf 680003) (lf 13872496543862660726840) (lf 131953610063926)) (node (lf 35736342700049) (lf 101553901350691461298487312) (lf 3457321) (lf 983119)) (node (lf 102816082649251) (lf 1826911) (lf 3309935) (lf 102816082649251))) (node (node (lf 1368199) (lf 12752216234) (lf 132507057627309) (lf 1695900)) (node (lf 118209782210711) (lf 98530627489893313900199942) (lf 8523849849) (lf 12483264570)) (node (lf 1335331) (lf 1531274456747122756) (lf 3375425) (lf 131955757547606)) (node (lf 11879702699) (lf 123710025212113) (lf 3416479) (lf 11879702699))) (node (node (lf 112711552966797) (lf 106115691405487) (lf 1974385) (lf 13892911144)) (node (lf 1270064574955216914) (lf 8560262142083443769480) (lf 3187075) (lf 13423370312)) (node (lf 56628540153895) (lf 66526426882121) (lf 3260747) (lf 15436021862)) (node (lf 106114751783081) (lf 13134568226422340206628) (lf 1597575) (lf 106114751783081))) (node (node (lf 1187857) (lf 9371810785588751483038) (lf 1007715) (lf 123156845821996)) (node (lf 6375612447) (lf 14027432077) (lf 3244303) (lf 17047249022)) (node (lf 89464347826477860678582308) (lf 123159866572952) (lf 3211615) (lf 89464347826477860678582308)) (node (lf 3959873587) (lf 57731273498665) (lf 1106040) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 31339772715033) (lf 15906726059) (lf 131951596797976)) (node (lf 1237015) (lf 1613893) (lf 8255266875) (lf 105565599039546)) (node (lf 106113677910169) (lf 123709085524113) (lf 3309873) (lf 17046683727)) (node (lf 59926403964965) (lf 140202833862875) (lf 3539315) (lf 59926403964965))) (node (node (lf 22541666230281) (lf 35738222026797) (lf 1957999) (lf 1278052)) (node (lf 1253401) (lf 7896134315035445444742) (lf 8523817073) (lf 109964048269376)) (node (lf 11409866915) (lf 103367511405016791359471638) (lf 3178821) (lf 15033204832)) (node (lf 12819226795) (lf 1013431976714764496) (lf 3441023) (lf 12819226795))) (node (node (lf 647185) (lf 106115691372703) (lf 132507192074417) (lf 11275108392)) (node (lf 981886983952621714) (lf 876623) (lf 3285391) (lf 14362894422)) (node (lf 100616656707747) (lf 66526963769429) (lf 3391829) (lf 16107143280)) (node (lf 97318390276241) (lf 108203214782563847118798918) (lf 688135) (lf 97318390276241))) (node (node (lf 10805715085) (lf 4362592313) (lf 811059) (lf 11543740460)) (node (lf 10805829783) (lf 14832738445) (lf 3375385) (lf 123158724870216)) (node (lf 96768366002312) (lf 6376087579) (lf 3391845) (lf 96768366002312)) (node (lf 3959840787) (lf 57731273269289) (lf 17046757502) (lf 3959840787)))) (node (node (node (lf 13221568645) (lf 66524816023593) (lf 68726792478821) (lf 11275567144)) (node (lf 47830836387863) (lf 55530236715013) (lf 2089087) (lf 13893058618)) (node (lf 123705863938201) (lf 6107603027) (lf 3473719) (lf 819284)) (node (lf 129753983303820) (lf 140202699612375) (lf 3449251) (lf 129753983303820))) (node (node (lf 110512261177481) (lf 1564735) (lf 132507192090855) (lf 1278076)) (node (lf 10330573028832560988168) (lf 57729259970569) (lf 8389599329) (lf 117660629778496)) (node (lf 55528357437477) (lf 122060287959190) (lf 3375433) (lf 15033401440)) (node (lf 26941189365801) (lf 1013431976446263456) (lf 1278087) (lf 26941189365801))) (node (node (lf 9961593105864873607174) (lf 105015911309487) (lf 1085498367919587536) (lf 11275305000)) (node (lf 10805813389) (lf 1794243) (lf 3416479) (lf 15435874371)) (node (lf 100617059360931) (lf 66526426865689) (lf 3539285) (lf 17046683772)) (node (lf 132503030833297) (lf 130857454854342) (lf 15033491552) (lf 132503030833297))) (node (node (lf 11879587985) (lf 106115624206496) (lf 8121147495) (lf 13087719478)) (node (lf 12819095707) (lf 778319) (lf 3244315) (lf 13422788680)) (node (lf 1400875) (lf 1810525) (lf 3539301) (lf 1400875)) (node (lf 93694038668630720082395158) (lf 66527500738601) (lf 100065759117336) (lf 93694038668630720082395158))))))
set_option maxRecDepth 524288 in
private def p2267796 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15c4000453b8b3214ea2a5c5a90a9513462d484d08a6b169c2b645138a6a144a277c5af09dd104e2d784128a4f16bc29345458ae6159a2a1c5730a89141e2c8858489e716442a141338b6a04ca23dc59708f513be2ca847a8827162c20941338a0e04ca02fc4f300bd1366277805e800313640004303860620323fcc0250ff1155e1a485568eef0fbc3bb47bf869620ea2c9c69f0b251ee61f587be887b07bc3dc4393860210f2152c28b05490c3e17f83928077008c01d42b380520aca158c02905610abe01482ae836b0bec1874047861206d2015c02b008d010e0158042808b00ac02240b3805a02ca05ac02d016902c601680b082cf00bc0b34165805e0592153c293054d0e9e18383a685770a5415d42b7852a0ada226c30908990ae614a82b880f300ac03c483f87860f6241ec259050d0f7e15a83de90770c74050833489e313c402f44d189a2000241cc29b058520de0a78170906b0ffc2018744831b06340cd47738b421dcc1e9452b8a6a14aa292c5b50a4903e603f80f8900f101424744ff88b212b227ac5b509e907360ef81cd00d9134e0c5822e85ef033c00084d309fd015640382f700420152419c34906be183a418c0af041920be105815b0efd1d6625e84af0eb120b6223846290570bac17a8462901f203c25687af03ce0c6c231482987fa123a34dc69b04a61f140688230904f110c23044eb80be13ac2d38502904b0194031827290131124254458d8b92202435144f18b1a13c22bbc47d0aed208e1ab835f0c21208624084830d11205e2178462901b203440b42a985260aa234dc2530509164e34d85930c49207e203844308c92076220842d08c520261b3880890370c741954819863a167a3d6c20d0416029c3d6481788ca119c17a841505c920561bc833a90270bc417582c89023095c12a806c90130e641df83171011203e1d7839d0f8a118a406c293052a0b223e8c7af0fa11e6e0f0879a901709a4135806c90131ebc2554807807a020a181c30906061192402c31d066d200e0c581989003062c09b47ff8886101c1f047fd812e0cda3c7c099017d15463c783288193110c1ef407980f20074064804485b3154416c476987860fbc3b487ed079d1fee238832a8ff3027404c87748fef051410747eb85361faa2cfc49d0b3e0caa3fac14502e51e9e0ab87848ec7028424682028b670ab41ed457b83b6072c03644fd8b6615ea272c4e509f913b6276805e8203040406b44e789ce123405087628a1f1e9c28744e189c2143a3f9c779091d1fc62cd848e835f06bc0c8476b82ba082a2abc4810ed5137e2ab84df0b3a123c234846b07a21e7c196457789061a522a6c54d05b1155e2ab85770fd11fbe04786408fdb1e6428647eb87860f321d5c3ab01791fa61e887e788ea0cb23f2c0ab04191f8e1ae87e18072030a3efc47f06b61f761f9848e818f031c0bb47db82ae082a2a7c13d02e9135e16c84d70a9d1f6602781a08faf052c121820089f715cc27d446f893a11bc1e747d58916053c100476987de053c0b745618b6a15822a4c5490ed218b41fe86368f9b0e6425347698ed218d42a483e90c5e16fc31f84bd095e130431d86410c4e0c543e6844308ca1f4e3e2825d0fa30e7425647cf820e01b23d4c11b025a1ea23e6c63907d618da3e5c0a700d907460e8806c8a93152431a8769897e18fa2a4c769090218cc23f863908fa19042a483990c76110c25347c98982189a3b4c7690c821f1e257863e8ed3123c3b48633069218c23e2c1e703a601b23b4c7690c6a0d5c31847c3863201b23b4c3990ed2152431d47698ed21f0631384c10c7d1da61a2862f0b7e129c255844704ba1da40364549897a18fa0dac07f036a01b2267c4cf0a920b623dfc3c3079d1ef618e83348f77111c0e884648b3f16c42acc59f0ab11ee624382470405097e12f806d01a20984118425f8312097a3dbc125050d152e2a582d884bf097c1174237846e1aba3dac26504ce01b23d9c399095509460c58234849f093c12841c9839201b23d8c61f011e17ea3d7c25b04ba01b23d6c15b00d91eae135820c8f53111c03647a789c216822d9c5910b651e960ab820e8f470f0c1f583d08f430964254425184a201b23cfc57b0b22156a3cec15b0f3903e60d980f900d91e7612a82088ecb1d942bb479b839e01b23ccc5af0aed1e5e1a48795863a0cb23c9c79303aa076436347938cce078c3394791865a1e3e3b8859c8da71b4c00a478d8bb21c1403645798b3e15e23c5c69b0b9200523c4c1e308c91e1e02f82d909da16a42a547858416083c08180b28a47139429147838b02166a28ec59f0a391e060a783d88b270e2c1c482e48a7b0d4c37a44f58b2611ea26ec53d00be137427a477f823604b4036477d87120ef22aec1e5007a05ea271c4e30ab916b62d785ac8ef70c6c1de47798a32166a3bbc48b078604fc0a783cf07b215d42c0c5b50b0114662da85188eeb000402f84d10b5213b226ac00109a7135426947738b2215ea299c4e50a651dc62d785568edf0dfc195476d80020b6426985990a991dae18e848f0b3a137c2ab832a8ed30c6c09683be8ecf0c6c0f2846489b7000426e84da8ecb16bc2ce47638a32080a116c22d03391d86091811500d90b86170801487f30cd423c8202869b0d341b1860e87e30fe43a183f10e890fe61fc83eb0e99) (q (ReplayFast.packedGroup 6 0x123c300859b0142146410346698d5a12bc35884c10d2e096433d8219097a1aac25f86a5072e0e6425286a308c60d24334848f0cca16743cc88868c4b1ab425e86ab0b921a7c25f86a509821a5c25786b108ae11cc34e86a7062a207c35483c308fe102c32283e90c4a0e5c1cc86a306921edc23186690cca221c3cc859d091e088c143812b0c0119a634f881d0cd11ede2e4869f08ae111c3d0c77f050d189634f85c9095a1104223877f0b26214222bc1e70f8a115c3e844738d5a12fc35284c10d2e11cc300812b051111ce35684bf0d4a12f435584c10d2e12bc358869f0b9211cc22187d30d5a12bc35884c10d2e12fc35287a10f6e18923d0c69f0b92096c3bf828888e71ab425f86a5097a1aac2608697095e1ac44178645044600e41ad83e90d3e172435487df0b3616942ce85190ac2139428985ad0f4219ec457814f0d4605cc1cc81bd0f5208fc12d87af0faa1dfc239877b06fe12723d4c2870f5212b23d0c2590f420a1c08580c2905f0fa4356869f0b92078c20486a70d521fac3cc859d0fbe086c33d8259105d22de0928288916b10a435348b38ade0c3a3bac14b028e1dd2450c217114122c623c8336883f107c09d876c915f122c05082ad100919a6217866890770f3441d82c08ab7141c2ad47a188ae1e82456c12102262044456488191020b1a456c57b050122a61a088a9067522ae17882a89153041404380b0914f0c7419948a585820f5c2c0853e85970f4401982ca914711d41eb48a188f211ac303489f82420784144489d863a0cac199889b8ee2158a3cfc3cd0f3e0ca244cc33509ee02f244bc67b09261a4a44ac46b063a0c841ed889389a214e4157488381a608c20f2c763110616d20e8c1e503a120be417828685970a5c165489181ee02c23e5c811041608340b187ca90f3108443c488f813e026c3ba4425827e07142128768911b07c40f984d0911702841a987f3040d205e0ef8313102d22260ee8288910f10a441c4885879a11d419448838a8a14823cac34b0f292206279855a90370d2c40d47e78fce0f3243fc2450486136243ec08d0ae121ee3a087010e6a0c541b383c090f30f1441c41db85060a240ed87ae90ef00d405f46d181261b4243ac1f5078e13ba0fbc1f7064213ba0d5c1ab034e05ba075c0eb017d21ce1e283cc8faf07bc3eb485783de027442b48718882129a437c54d078e1352436c16107c121ae3cc8771054605043f4451783de1f520e3c517038d21a603a80c2863f0c7c194486786ca1bca432c2590419218e31a808d01260052430c037017d03a607680e90455212618f832a8db70f1c42445e18e121b6c2f0878690bf135c3b6484585122114141454f90be135401a854e90bf04e40a3816e8c0f0804303820290bb0964141485b87320ef242cc035028205d2207c0930b5d04c60ba813102e50616207818490af091410147058e2a004c00480110b5d16ee38285ba90ab070c0ba485386220ef2428c3150779213e0de8284909b0cd4425c0970419212609d83ce8b9f1f64009438789ae0e1a00bc16f002e05ca29bc08d012616a2267c03902e10f261e483da854b0b6426784db0a6e07d42e782a48ad7152c26bc32b05ce0cb21c3c4d70ad60e1a423c28f05160cb21b9c31f06e60caa275c4eb0221193e19682a309a115b63278009002600442b6484584ae1f12421c16f028a0f820f6c06b00c607b2420c6d30c7916ee00485ba8daf051404b82108d771aec36b464980121922011c025004602fa161c2c307a220ee3cc8540907304fc1e7480d8416083c08187bf810e02ca29ac68500260024008859889ef158427b45038ee20cba077c0a1063a0d2c10b851b0a421dc427d8545065602fc05e85b506e600dc0778111061e14d428146ef89b214ec15846eb8916053c1f786e787860f6a370c40105361fa2334c0090cd118ae004862a8303085c06180bd006e1fe2099c181079204ca36ec03502e11b66190832a8daf004c00880090b2d1b4e049808d0b4d1b4604685948d9f100441c46b581ca023406b467f848e121c0f78217087a181c1004669802600443c54649802600442c245bb802616ea303c14b0c0d18ae00980110b4d181e0a387f88bef0a7419745e38a42151419b45df828e04e40b844dd85fa137414641eb80c607aa2ecc13f02e9175624382008a7b0774142426184c214f43044261869e0d94307423381a2098411945d384c608ba2dfc1cb03b616fa2e8c3c509e9173e1e384f48b7f093c03680d1046516ee00885948b1b1a7c2c645b5891a1efa00ac5df002916be2f985b48b5316ec2d745a78bde16a22ccc5c50b4d165e2e685988b2b176436945918bba165a2c5c5e70b2916162df85908ae7178c2c545718bee16122b6c5c10ae5159e2e18570860b17442b642e58baa0b9215dc5d30acd0a56018829485730c1415d42b7860a0ada159c30505710a3617e828c85630bf415842af85fa0aba146c28d05650ac614682b0855f0a3415742e58b9e0b92009c01305c9002600482e48023004417240158db200522dac6eb002916be30380148b531b9c00a45a78cfe00522ccc6b50029165e36b80148b2b1b8400a45918c5600522c5c6dd0029161637780148ae7192400a45718cd200522b6c6cf0029159e368801485bf0b7c00a4295852a0052149c2930029017e2b8805e8003) (ReplayFast.packedGroup 6 0x7422e7c19d0b9d16fe0ce88448af706742bd4013833a004a2ccc19d102103e60ce80f88b1f06744054509833a1ed2236c19d0f5d10d60ce87ac839b06740e6441b833a1f12127c19d0efd05ee0ce824e80db06740364081833a1d8203ec07d010205ea199c3890869042e08580bc860f0d7437e414384361d8a000c0010a12050a177c2ad066509c6049862e84a31dd4102423386fe155a116c08d0c5d081e0a781fe83db07bc12841d7832610ca0e4c35b05361dcc24741b98f321a7a0cfc1f3013208120cec7110e2a12bc183871882cf149c28d40d5883600340c581b9045a03540b3822f04ce0674103841b033e1a14364419f897a08b20b3c1670baa106c0eb80d5031606e40cc819f026e10bc0d881ed04e2134a0b3c00d031606e406a8167046607240cec1cd085e06720e4c18b02ce174c116841b0eb216643aa4167801a062c0dc82ef01aa00340c581b909a6200c07c81670392067c068858e82cf06e40c5822d01aa059c236842f033d11b632384c50cb5081e10386c682cf05a40c581b9033204dc0d8816681ab062c0dc819f0372062c00681990b7e11b406a822d0d3712f436440d588da003406a8013085a06e40c582ef0d8d11b606a8013085a08b4342820789821d520ffc20708da07fa342c4c5045919ee28981728bab062c0b081368b33131425886cc845b08b43ad458f85ea039229ac47708d20802116c18b0a6a08b43ab45358372062c06a87eb033d106e006818b03720bbe2df8198845b132c25b86cb045a1d7a0dcc1b909a5075e0ac88008393003440181d703910bb63b287a284bf0adc1f341b983160034024824f0f6a08d407f825f037209c2128c2470ba9035606a825084ff03843478691097a1a4a116c253045d03862e2868501c20494090868b045a1ebc34a84b30d2508b607086850b8a044c3e28280836f1194176846081c30bbc29e81b705de077407085c50d0a093c02480e5045a0354217842d0a6906de17781dd0b8a1a142c7841b04fe209407f806d01b606dc0cc458f85de03840ee85c50d0a0394010804f009202342cc818d0a6a09fc0dc87cf06f90bbe17781e70511156614d835b0fcd0bbe14486850b8a106c34a80e10f8a0a0c07f810701ca008402982ef077a19ec349441b8af20e3408987c48833017c2c7438d85120a0c0f387ae835f10a414d85588323078c14440e1883621bc07085c50d0a1a4c348888b0d36064416e82e3082e1064407838c832306440d781b70509106e437866301ba023c2ff869311021a4420d838b097e1a2a20dc41b0a6919ee259868a88371a4c343837f05c608d41c6867b112e08ec348835f0836222e25786948837110420d87cd083a2064344486f90de0bd4216853511030e243458693097e1a42437c1dd01c60682417c417045d09be3db820b026e06dc1374473878611cc41c45d9880217623f5c42f085a1c1221ac0d506f90a3e147882e8863086c3f542a588620b7421a428b85160a92417c4751129153e10b854e8c0f085c303429985160a621fcc48d07f11dd60138774905b0a3c45047eb891a222a3e8c025111d189624487d08b6700342d941f5885e1892099c1f502651a7e1f687ea89bb00a426e462b880e1a7a29bc08f0a6d0ae6388862a856700c415c401180620aca004c719001200423ecc7630a4611ea2adc3c3063a0ab41a3829b07b6156c19647d38a2605ba27ec4fd0939004638c8013002215c23e8c5610b02228c19b47c385360cb23c2c5010f090ade01882b68f4f220419446e787da1b9a2d9c00f0f4d0c361f683c30b650a7e18682c685330a6414f876c8f6f083c081820a8b63041c1a1457985120a0412d85c88ab312742d885590af22212324c38906f91406016802f041d13c60ad8269041502ce0ae820e81130224059430984b2082c143815b0b910c1e1848307094d03f601f817c819f13c42808787019e125c11340b381fa02ca2a6c54d03061362015c02b0195007600e80ca803f007c154462f8c5e19220dcc1b7037204da16fc2df0b220a5401683428163004400982950b220e641a1833b06d202c20c6c42d03191ea612c82808d4311b423b86a1091d1e860a281768d4b0f1443746a382de143e287848e8d431d941e7444b8896096c25441a5834e06941ec45c98242172234fc43f07bd1a760f181788cd310fc1f0462583b21f622e4c11300d9164e40f84570f85163608e828888af110c253810709510ed635684c1097e1a9425e86ab095e1ac422b858d0d2e1a7c2e483b50f8a0e7425543b58b1a107434b85c90d3e0a1c3d4877f076a20b22c6c6970d3e172412d877f03b622d4332445788ae1a82239c765091d115e35684af0d62130434b84bd0d5612fc352869f0b92115c0f387c50f5e046c1ce84ad08821164239445788ae1ab425786b109821a5c25e86ab097e1a942c6839d0d3e17242c98465088e12943d045938d3e172418d87af00da111c254458d88ae1ab425786b109821a5c25e86ab097e1a9434f85c90b1a0c6c3d787a88b1b1ab425786b109821a5c25e86ab097e1a9434f85c908ca1104223877f08e7164c1de43dd855a1f7c3c183dc88af1ab425786b109821a5c25e86ab097e1a9434f85c907d2115c239869d08160c5440f86450d521a9c23f83c30c4a08fc12c825b0cf61dfc10c814f0cd20efc2c6834506d6))) (q (ReplayFast.packedGroup 6 0x26c1f7849307860d2c18e852f0a6214942c087710f3221d4435881b10de1f441c0814d030a0f620a4c02d0e620ea406c88c301e2028431e86ad02920e3c2da85690a4607fc0a281530e9e110c3ff825e82a717b4016873101b218f446183a901e21ab40a4838f0e8e1b943878152829317bc43884a70956111c0a4850882a71234050834b063a03642da81e5113215a42b181f303e2148c3b8864f03fe054c1a3402d86821d6c3e783410eb600b440085f307321f340798871088e0c6c31f812304ee1eb41de434185220d0440088c10683130401687cd088e0e6443885ef074a0cce31e81498bde020413b888f0ef500b601681490f9e1d6a0a4c02d0521040e3c1848e805b052408187150059052626386d48207200439e402d84ea0e643e687b3088e00b431f80ff0be602c413b8508805b111c016836706660d040408148805b111c1cc833100220d0c016810300da1d940a4407d888610240e8807d08c903ce2c780f289330be415c4411871e07921d1c48d11610e1e1d184aa86670c541cc8760852313043bf40b187320cc419987b30f9a099c05840f1891a124c1a5831d014207bc10181e50fb2146c17f829101e1012e16d804a84f306f413c81c108c60ae4216867486ef125c24c8386861f0e3c25283350ac2166c24783e90ece202a078c5270ee2089c112837701e21044187856b0add1926205876684db21441b683ba81ff1ecc1cc85f3094e06ec220826d010203fc3df86490e091f4e1af83590e790ed61da86ae8f7f0e2c429476581021dec1c48277016311040584149898218f206cc8c301b205243af455987fa123c3b285588d6b1ecc4004149816e036444b814881131a4c11880890419052635a814909960d2c06c823f0eae1d243e98481095612a41c784430f7e1ef23e9c7d3047e212a405c65f0fe30ffc3a447d3899603643a48693047e1d5c240834b095612a41c784430b6a1efe3a8856107d61fc20a4c0d90eb504ce09c814902651dce31f838b0e7d1ad611f80d90d6a036439f86d5899a1d6a35ac7b30e6519b617f824089ef0d2c198880b09ee008a177c1a911360bba2edc7070bb5198e1f7886f027e1f4c2bf4279837a0704231842f0ce909de040838b0ef5036626080d884830bf4453870681e712ac254839d01e50366461875d01b21ab4120823f098e1a4439e87b309560e740c7c20d016e1efa025c38b00961ad206cc4c111861d7413c8277098a131c260863d047e08c4068822f1106024c06e80d9016e1cf42d385ef0eaa1ecc4648135031e01b43bd8089063a0d2c1c787730cda1a422d0c0d5012621f22c8c09311461642108c2310b420cc404488830cc6084404985668bb71b542ed8786919708bc10581351081084e11082130d2123263d987308d4b0e3c2da466d8142123444c45a18cf219bc3d9866c883f0c7c35283d1083e0f3211bc5a1047a08da18fc381063d231e2058464918b002c00185a8918712ec25a41518402080c0a981510ff12306263873c917f07bc3b144b5896a1d6a458c0a10a321584458876291430fcc1f586f8911f0e2415c4427884e0f32440c08f0a9107261fe81c888e711fc23941ed891607b23ecc48d0fb1219e280888e88e70fbc23946ef89122202352c2910d4907b61f781ec8ab712242ad42ef89120bba014c0290ddd0c36244830c90470ea4411480f807a05da238c88d04050e1e23883868ffb203c30d47c390ce18522aac31d0f8614542aa46e7883a117a28ac2ad0ac21ff43734347821a22820d4c3470f85061626a82f70a2a08a40d48184881f103c31f48bd807205ca457c8af0c2d200e40180b7096a225a45dc40b03a203f40ad817881fb102c0e880fd00d922e60ab8840900712ec3fbc8030c311b9e2c087f70dcd22d6047863685df0c741a382ee915f023c31d455b87da156a456c3c307de20e2451c31d06920caa450c10f09d9225e30d82210eb5225610e821f0c311fee11e82390ff51b4e3698674881f023420746d38da618f23fdc63d0cea1ab4369c0d50da50e1e1c387fa911f1edc0e88176845705fc11545038afa138c19744e98a061672174c035018500ee274803a85cf0b9c17483d290470d8c411860c8fbf14e415846658122023c2c245a18cee08e433241ed829e20fa013c14f03d90096012802703fd0bb63ef829b05d913ce27985a091170fb437e48818f7a0ce415686f28f870c743e1486f87860fbc4434867811e18e2422c08f0c6920460478630901f023c31f4633811e18ca108c211026a08ba377c2fd0ddd202e0128029100a176a401c08f0c791c46007871090031304266873e8f9f130426587568413057410447cb8632207a3d5c0a70f551f160f384668f6b049c08b806c8f5f19d4217842d05710e7e1cf84a6816309c405847ad87121c123d1c5010b1e10d23cdc23f086e0e3c256478586be219a3bfc4c50ea9112622483e68e5b1dfc23f84810e591dfe39884890e9d1dce13182108ec30d9c1df4719880a0ffc37c471588861f32388c1610f091a1620380c88807101420186fa868300b40188340874b163c25584a9074a03ce223806c818303cc060419d88860f8206ac19d01a918be0ce879a8af306742bc438d833a0e32058c19d01610c260ce83088bab06744564593833a164a2e4c19d0b91076e0ce81da8ba706743e541d1833a) (q (ReplayFast.packedGroup 6 0x11043e6837f0b3a1dc42c8405380a609e42e680690be612f444485ea80a701a403380610006002c13d814301ae08f407282dd00a5050e2f984bd0bd60034001800b095e15c426085cd0b8609ec3c5823b092601a403082db072e014c1de82df01ca03340a1823f09fe0a120a1c24f03de089c294851d028609b211ec5f3097a17ac0068003001612bc2b884c10b9a170c13d878b0476093c03483a900ce0b9406b83110f7e039442d82f90bba09f411f84a508c6078c11e85c084fb01a42f984c10506173213dc5f300d20034001800b098212bc2e6857104a60a0a034c06900ce018400680030016047c09288c50b2e00643c64279898217ca13bc381109109b6006853680e71a8c039817084bf00e441b42518b6a02841d5424f8a02171211ec6d10a6e085c07841bb837611320e9c239024217240bd81d284730a0c14481e702f507961f4817883bf18e40f281de84530ffc09841e58e861d3c3a887210c7207941ff83f10cb2078c45b823883cb18e43e1835f03ca1a3410d8483047a123c2ce87710f3209441c18739024a08a419387e70852108c33888890e9908a61c0838504360d7c241848f0b3a1dc42cd8519049e08fc38586df0bca08a42778203078e0f1404c876d05460cb2114c1ef0d52094c114425183ca1a343e18639047a086c1af8483091e16743b885e706560cbc15182510cb212bc3a9889f08d909462cd8519047e1c2c2f3882d00de11b4114424f8926124435482530ea508f6141874f0c7204943a88239897e1ce20e9c1d3050107960f28750846f0a2414182570c5d07960f2874f0bce12bc25f84bd0ea61ce43a6825905020a0c0e9824e845312bc3a9421186aa06ba0f2c6c50c72023c39080190c29077e0ef808f0c29077e36280190e41053610d847f07e60ab40a641a98f3216b4237418f897e1b2a0a9c3fd0d9104061bd810081fb09643f2402b85120a04093817a803b007401540c581fa10a427e4087818a021c448414b8786053c0a9402981420c742cd8561066e16d42d284e50a3208143b1814f029603d44308028830b07bc42b825083071e643b886e082db0fdc45e415388f6148c102414d814215841d186250f360ce20a4c31908c904c61b1848e821f0d94414410d88120672085c4af0d9503fe16d82e3086503f6200888681e71b0c333813f0c8d03b63f683d281b308dc365866704761a5a060c58b07d615ca05cc0b90c8e088c30140b98442087c2fd40b389020ab41f983da816303b4060409f869e11fc081830c81130c0420c839280fb00b400c806389821c9a016c7250033006401688c300c61ac411c875e80c7006446186410032230c3af88c3003200b411e8064803300b405b80190442084c03186ad0472225a031c2631195012e0d0804900d900ee0f7814280330064044863e803301f40168019046e00ec04485f310021f3c07980630246077c18d804b103a1c141cb877c807701f401d88008137123c3bc814280770064016827501121abc34981ef00fa0d7c06c84cb04f6026c39980a10076050a04dc0ff0ead006603e8801013e0062044c4c100f900661d4802d118602dc00c81f904c60844255823d07320222040c38b07120b9200cc02d013601f426087cf0032020435a409f80fa0354260840e8137002c001800d0be608f42b340818a1209941cc8277016101f601687fb0eb500ee29084fb017900b6461802d0ebe130401d40658b4219e201dc02d11861d72016c02d04421d6c148802d04421d6c4608213043a088432e84f10e8e14040798063007601943a7815d00f901961a5848900ca155437e406580c603f201dc65d0a0203cc27887310732027a016c0650f9e0194400810d00ca042c01d835f098200b43a88443094e0e3c2548481063a17cc079830f012e02cc32f87f1091e166c2ce85610ee2229c0d482ab0d0a1bfa016c10b021a0194240835f07d6123c2ce87710f2e0a8c451837f0352211c01d831d0786166c04d826304d200b42b0866d0b4a144c29985810982133406c80b70be61abc37f80f300de18fc1bb808110ea09b418784a50fa219240d2865f04fa02e4098410d80ca13043a4410b80ca00b42608732807701944008065005a04343e780198e921ccc410869301420d7c05b8019071e129c221875107d6155c247837f0b4a09b4272810a803313dc050831d06be036419a889903ca15a42b18561021e07cc0f884e50a461dc42cd80bf03fe1e5c423848f0032134415f816d007504362608064813712ac254838f086e15842c083350dae0f62032c75b052223040328443094e0e5c2f781490d2203cc18d8747005a1cc404d83e90812101c32e82b70dfa09e41f381a90072051433d855e813705243488065088621b442040658bde052434880f300ca026c04fc8710665026e01685ef02921a440798063013612940c7409b805a1cc43a3874f071e0bbc37e839707861cb42f781490d2203cc18d806f06960c74372870f0bda036425482630d5a124c324865d07de09e404d87bd113215a42b1810d0a561dc43cc887503ee21ac40d84d710de136c26a83810936061416c854d0825026e1f780d902a609f405c809b0abe144c42c81308137027c04d83ef09260d2c18e881b0f2a135c1c082a30262142c2868525051621d417b87d1030608a2098c13102e605343e84153813e) (ReplayFast.packedGroup 6 0xa041d181050955011e389870f097e011c16b805700ba0b4c16a805b0e1e11fc17e82ff0e0603e43838349114e159428380950bc103f608d806c81f31c3c38980f906220efa07cc0f90de20b5c02b805d05a60b5402d87030e1e011c23f835b02b2178207cc70f0e2603e41b3870f0482093c19980fc849f0f04255871684830c5c0968078807f055c3ed87b7066e0e8c01f817682ab166c18640c9810e0eb2023c70f0e260ef4387870305ae0b54169805d00b6015c064834506920d5c1ad85db0de208f4034831507c60b3c00f82f105e60e741cd845f08ce0e2c02340c98e1e032407ec1550e2d032617d870f0e1203f437883fd0e060a6c17e82c10a7e158412080c907760c04017824e84831c3c38182ff0e0e1204120424f86220e7c43882ba81fb032438783e70e250326064824e81f3130435c40c9819203e4384870f0e061c4c17e82fb07fa0a6c160853f0a86130425785610b461ae438b80fd005e1e2432640c981f21c24387870305fa0bec234847d01921c5c378802f07fa0a6c373883a81f31c24387870305fa0bec1f4806901821bc4326829b05820eec29f85410a8615843b885a301fa11a4235847d076620ec1948717083a0dfc01783af08c603e425640fd8e1e1c4c381827d100e19b40aa84c10c16086438b86b901fa1a0a1f9c31107390cee11e836706750f9e25f8314849f093c37840c980d21c3c16b82d505a6017402d805708fa120438b85db047a03221f1c0690e1e1c0c16b82d505a6017402d805706920d5c1f185da849f0eec18a870f0e26055426087170d7200bc127832b04ba0e1c25643e5847a0d9c16443e3847a0d9c1ebc31505910f060aa870e877f12bc38b43bd897a1c321ddc70f097e1c4a04ac3eb0786025213ec2fd05f6088c13e43b385ae0b54169805d00b6015c23e848107661c5a1dcc2230fc10ede18a846687670c442ed43a980da0cac0ae84648053085c0144185842e06121bbc4890a29054624581508297122c0a5435189260dda0a6c3510299097e1fb825e864f1224193409f87da027a1b7c3a906dd01e61df807887630ee403c43af877a01e21d6c3bb00f10e761db807887370f0403c4129825201e2096c12d00f1045608a80788233046403c411b823601e21cac39500f10e261c48078825704ac03c4399876601e21b4c36900f10d9e1b3807886d70dac03c431b863601e218bc31700f10c5618a8078872f0ec403c4393875e01e21c5c39b00f10e1e1ce807886cb0e5c03c4311873201e2180c31100f10b161c58078823f047c03c4123824601e215fc3ad00f1049609280788577004c116827105750ad611e803084fb10141b28039058a13cc247415986020bf417d83c307da0a6c4524155895e1c4a08bc3650fb9025617e830107ad01e639f8095108a1cf403c83e70e8101e638e861100f2006436081dd072618d2063c3a502b6031c3ce4079908a184403c83870d8101e639e873f02aa01e4105825907e501e60aa807907c61cf439f84af0e8200bc13e81e301820a2c08b415580f20f8c39f873d02b212bc3a0815504fb0f8c39e868b090601e438e866f0e7e195413e82bf0e6e0cac15a8429061e1bda0acc07902c2218a0aac15910c501e60aa840707c6078c0bb869d081601e41444155880e0f8c31a886307ca05543a08355071910260a2869c880f1954337873f0e7a11fc42286110e3a1f4c1fa8223091e16743cc886f0e6d0fce257874087e3153c0b9803709b10f9e257873e82b30564060869c87cb1cfc257873c821b056408643e38e7e025639e84bd0e75003e003800f01290f861c68281024e0cca1efc02f0951045e13c81b7086503de07b811706550f563c8848e879300bc25343c7818201821c3c0190e390a96199838700d909560bd823081ef0d1c1408255074901fe14181b101ee01fc036423783260a92001c003046d074e00181d28473000c11c402b800600aa025c00300950eae00188ba874b000c3da43a3800618ba1c9c0030af10e36001838c8613000c184437b8006175215ac00305690d5600185c883b7000c0ed427b800609ea0e8c00303a10d1e00185be8683000c2bd429380060a4a170c00305c10cde001859881f3000c07c4333800611b2197c0030869073600181cc808f000c023432b8006106a0bdc00302f501b6001806c864f0d3c3ee430f843204fc0e4430d86be123a17cc2af0791038633e862301c21a3a177c5a900321652172c0c101ae00c20efc44704b612b2001c0030bdd06ee1ea81ba821b04340ef419d833a077a171c3df03bd0b7e3b581de85bb1c440ef42db8f96077a104c20903bd0b6640481de857f112c0ef42b58b26077a064c0c903bd0ace31581de851719a40ef427d88ae077a13dc5d303bd09e641381de84db210c0ef424f903e077a0b1c16303bd05660ac81de82c305840ef423d856a077a0aec44503bd050e21f81de81af05740ef40c18812077a040c3d5081901a620381de80cf0f9c0ef406187c6077a029c3e103bd00c61f281de805f110c0ef401587aa0aca008c3d5089900361ea8010801708fc28b40038006002c0068585001a000c005802f002a12fc2f9402f849e120c018802f001a000c0058053010217cc2ca84af0ae2023c22488c504360d7c03080c1091d01860298003010217cc006800b095e15c425e85eb0b2a)))) (q (q (ReplayFast.packedGroup 6 0x77c07e807880fb2044306872500fa088c38f80210cd611cc214872680fb204430687250ca2027c03e80630d7a021c10d8687061218c2043c00d0de61c940b18087062a12fc393408780c61af403e809f02c6003437986510816204430687250e3e0fac23f8465010e10dc0578131091e0d141a9871b0622083c12082a5060502be1f583c308fe166c2c0840907b101f632888110c1a058c0f1807d0d79027e328872502c61ca404f81e30345027e39286510e5212e40b1800d0de61ca42058315016607d423286bd082a06ec06f408788161eea042c5a50b3a144c3cc82cb02e900360b182bd013e1c6c057868701921af40428651001a078c13f400d857a027c38d80af001a021c1b788a8810f02bc34380c90d7a058c15e809f0e36021432881e3001a0a24454808707320d0a064c0c900fa1832064c09f0e36230c3948725015e0af40068257099a0da418880c90679095e46187290e4a058c266836906222054438833d0b76021c1758078815f1c9405782d2816712ec39240af813e1c6c0b180af0e521c9c2578724815f2194057832b0f51027e15e87250e3e0f0c1a7809f04ae1ca403186bd10ca096404b820b028a02cc2c385450dde0e3c255406380c61c9212bc72503461c9404f81630972063c318409f8e4a027c0a6c729095e1c9a04fc71f0e4a1a1c15d8651013e051416083270b360534306825705a7018c35e42578e4a058c0f1872704ae203c13e42c18d0e1c941608162813f1c7c39282bb0ca2058c04f82c1842a086c35e860d03c60f8215dc219029e027a0b1c1630e490a6612e8333074608ae096828883430cdc096800282c708ac39140df85020a0c08d83a280ef217412c816306a9014606b80c103b205e2010c0210e49013e08d812d06820ccc14040218e4e07dc02781fd04561c8c0ee81a11112008403b80df00a1083e1a2820e809f013c115c4bd0e4d013e393822b03fa0684027863084571c8c0ee81f683fb1c9c39281fd097a1c8a107c82307e507f639284af0e5212fc107836503fa130411586bc839b0734231428f823604b4036427f8b1a18c213ec333025d09de18a82ce810b1c9410c83f508fe1c9c13b871f07861c940b480810de608640a783f508fe175c2cd859d0a3216043cc81ed110e10dc33581dd08c2107410786db079a0dc41cf8729092210e40af81f309ea02141024277895e1ca424786f30e4a0d843c2860d04df04ac1c64257849e0a1a128c14f0072097c0b685df027a06fc0e180e6849f0474318422b8c6204941c483ae841f10bc21685ba83fb114c18d84ad066607de26086bc83eb102c1db41eb862212aa0f2c1d108c906961a9871a834712ec35e419b8eb2088c257872900321b343a583ff061a15dc25f8641031f04941a3418d862a01a41b3823d030a0f941cd82cf1026007a0b1c16304150616096811b075104be257872880e301c40974047808e0fc20c0c047030905fe023841e82c3011c3b64151808e05420afc0470531033e02380ce82b3011c3ba4135808e21fa097c04709d504460238606821b011c3c34105808e152a02fc04700bd03de02384d881d3011c33f40e7808e1fe206ac12d066d030e23e82190fe60864013409580d607aa02ec0f7068d01661bd804b85060a2412b834080030234049808f00ba02542e586030b2e1acc06a86970002191c36586c30d9202e40c783ff009619f402c859d061a12bc23f84bd0d9a0b743638311079101662e586030d66035434b804b0cfa0d7c3b8805908d611f423f832d0d9a0b7414d831106761ada02cc0470c060d7c3b8827707fe21ac2e586b301aa1a5c025867d092604bc186859b0b4a160427285130186039c02c81a301d205140b083c303ee06941ec816d08760a3c42f40e9825e1acc30185cb101a1edc107826f00da025c1888123017e02f401c81110d6e14141b3831709aa0ec41bf86d881cf011c301835f07fe172c35980d50d2e012c33e830d0b4a030c27287710a4e124c0738137101a1edc107826f02fe061c03680970622048c05f80bd007213ac35b80e906ce0c5c23c876f0761039e023860306be0ffc43580d50d2e124c09786b30b9604d40b0815f078607dc26884ed01ce01b40248199039a036e25e86c68187144c2728037017e030c04b80750fea083a025c04707fe0d7c249812f03de120c186859b0b4a167428c852509ca144c3b8886b10ae1f5c13b818109d601d401b80bf02e602640a281fd05ee08ac09b401b831e1b22000c095011e0174000801b083a023404985970d961b0c21187930d8e06342e781a10336036c02480e3030e0df41d0806c8037000420e8095011e017404680930b2e1b2406a86970d66180c35f86cb0d86108c2d987930cfa066c10d801b026a079200dc04703de120418e835f0aae0f5418683cb0b3616942ce84ef0ac213943b8825106a1000604780950c06017404680930b2e1b2436584bd0d961b243c986c7000212bc36640018d8606340fa86bb01aa1a5c24986c906be05a409786b30b96043423f8105000212fc2ce8365061a086c33e84f102ae1edc253817908a2012a000c3c308fe1dc43cc87b90fce07dc00d8000820b0fac36140f9803203e204ac019011e186c00c808f012903e630c84c10c350256260861880bb17f400c866680af016c12c805700b709fc311405790ca) (q (ReplayFast.packedGroup 6 0x71c365812b096e076c3af41cf808a12dc26581c7030e00840e281770d961d7c09581da838f12f4022c1d304c2011426081cf0d85011601081870256074c022874503da160c3ac879903b609b2022c187004204ac0e98261038e07b41c68044838f120c10c83f50b02166c0e3848e84c3074c0c380210e5e1cac0f6858309821e6435f886f047b04ac11ac88902ed077626086be83a71ccc3a481cf8786040c0e3c3490019061e0c38357102200820c3c1870b3616040f6819d916a00820c3c3f50432120c247416b80ea0ee202fc05f038d04de1fa82190906143a010c13707ea086424180210b36059e186800c804300842c081ed0e91008609b84bd095e130425f802102060d7c00640bb817605c2010c14f07ea0864241847707861d143a586c30042166c28c8535040a08fc05081eb0e55045e0b6801711250086247811706a61be4010872a826f186c09b84c10c0504de309861b0786040c25e84af097e185c30e860d10660d6c01086088207086408140df8532037a066c81702ed018e1a28261002a0d3403140ad862a073a018c03107fe02b43a580bf895e1d22056c031106a0fa40a78145033901861c4827e808b12bc3a5404381420d2c05f40318e8e0fec3aa828b0eba12d436480cd02ee077420086fd02d60fa40a7814503f205a43698031011618640218731047a01840ae8045050a09cc05685b0808b12d402286c8808700143ae86ad092a091c0f784b50d92077424381f9016e1d8c28e85b7026e018421b84a3071e0e4418a8185050a0ebc41288ab00860b3209bc4870556074c39240318516053c1f4816b0e8e0fec3aa84010dfa03343698177028a1d74356824703de12d4364848702ce169c09b82b5030e1cc401887250556074c30c83a51111074e18e80a10ec60d2c2f14167812618f2066c74708021bf41fd8755051605ac1f4814f028a0b0431e875b0eba023c15a8731032612d43648619014203340b386ad087a12cc290812503761514352872482cf095411a81e70632048423380e501fe105c24c40cd896a1b24066816703a61ab20b3c49103de091c11d843d02ce089a160c74708021bf41fd8755051605ac0a7863d0eb61d741bf82cb05821ab2165c4b503a61b22160c747096a1b2411d82a50b56146421e84b3031a1cc404780a10c310aee0a182b8854b1244214849c852b004c138822d05290a2e0a783e9028a1d1c1fd819d0ea90a1e00c861284ff1dcc38241cf839e01e213ec40106ba0a6c3b8879910d609f20fdc03908020d7414d87a7058e15043b8879910d607ea13ec1fb065109e618583ae84ef07740bb426d90de05da12bc283051209741d14105884210ac08240c387ea030a02ec11500b9093e289826c841f0d9c18881eb04820cca0bbc1770ced064621885190ac20644102420187fe086c241814f03da1bac0cf82af0a720264268888d035a04ec1028073025d07ee23a8321084e05fa0bbc6210cea12bc33c84c10cce12fc0bb8673024a0e320d0c1bd02e5040e24183f50206120c1fa878082ef12f433a412986560a1208dc4050446133a071c28301c60a0203fc07f0501038e08d832a80af07e402b4083828a20fc06b404586aa18f2007c65d1172003a01fc28f050d003e0078840805b0e3c03c400f81c619740168083000e05dc01f8045113e003a071c08301c500b60418619005a19741d188b90f6d038e30c802d805a1b22041c65d01c61d5404180d7018204a2041c65d01c61d5404186fd00061b2425a875d0f560eaa041c65d01c61d54055874700061b2425a875d0342056c3d581d100da00f404187248343197400186c9096a1d7407187550f4600f4433412980061b2425a875d0aba1e8a020c40b0081038e32e80030d9213143ad40838f42156a02ac129007a020c02a80e30735055e26b8373020a22ca020c04106d609da055c08b0c6602ac3d286648123022c00186b70122132c37d409183420244182815710cd068600186b7007a1e8c461870080ab01541cd40c780820dac06540038006068406341f783ee1d74258875a83ef12dc0efc7590ebd073e094811900d906ee1d783ad062a0db20dbc185075d068e18a845e81470c9405183348343073c1d2419188f207ec19a416382560a1a0a6c1e303420a0205ec4af0c8101c605e8071017d04c610b813f10de1fb412f412f8142027407b80e70a760be204cc88d08e2080404c814709a103f60a086dc8193006439440af8e5202bc3af40b3892608ec24e40af8c821fbc30e80190d9a1d7425f8759024a0642043c0c101ae0a2a03ec7710f322212031c40b07ad0176091806c80430d9c043400d8e4a1c9c0fb87270e4a04bc031805d0e4e00343928163004200bc03e832b04ba12b425f838680fb00bc306871f0cd612fc03e80af06220e7c43884ad0b7609f4189882b025a0eba03ec07d04f102be38d8353090200bc1f480c100d2123c32886f3056e169409f80390a2605c40a2806680fb00bc0db846508660c6c19982d880c7058c3938725095e1ca4127838c80bb1c9c006872502c6018c306807d0ca2086402e868680fb058c392800d0e4e018c30681e3095e0f8439440638436088c343865105be0964097400d801a018c35e400d90221834392800d0de6058c03e834506a6208c38d80870299027e08d838b00f1021e18a83110482) (ReplayFast.packedGroup 6 0xd9c1ca807883370c643e2419984761ab20cbc6fd08021d1a0cac3af03270e2402b406180c2015a0c7c1390d9505762338463010205720c5c35f034900ee123803a83130c54232418787d60fd432b417f827e0bb20bbc1e303e905ce1e28421079d017602e8056826f04dc35b4171896a1b220b6c4af0cb905660ac864682d712fc32f40938126015a046c08d00ad058e13a8161819202e20acc0190ca104f61e182e4823f047c02b412789ce16aa004c0c90eba187400481de824b049402b40df831e015a064c08f00ad02f630d8733117e1aba057c13d01c5015e318863f0c7a12f431e87c100ae18ec057861f018218fc31e81e3017a1904017846507be0ccc25f831a817b1f1c31e40af8c7618fc02b863d015e087c11182190c4e17e4311827b03ce049c41e80bc815f18dc057863d0c7618fc02b84bf095e19041ef8057005e18f41ff85490b3a1e643b8825d06660cac16d831b0c5a118c1ad829b083a1f9a057c7c10c79027624b85d080af18fc31e87c90c7a18fc257863f0c7a190425f863f0c7a12f431d805701c60ccc096823480af18f431485bd013a17e405780570c4600d406f861e80af18f42a4859d0f3218fc02b861f10de18da057c63d0446086c30f80570c45027631f863d097a09bc31d40438072085c3c7804280131d743af84bf0c821d743af80af0cc20324366819b0b4a13942ce874b07fe088c37685f5031e15dc34a872900120af414d827d00720e143c2808b8f321dc4435878f02fd01961cd83af072a0db2005c3ff044608040a780fc80130064366812500161d743af819b06be088c37685f50e02022c43d8735058a0e24159800880171d743af819b0b36146400c86cd04461bb42fa803500ca027400586b0827b05ec09682388273186c00c8726826f182400c86f2808b011432d412b802604aa04dc4830436026a097c2a30fd104ae116827105dd045e14d803906ba143428887710f3209f443584fb063e1b6c43983850f1e0582081c2870d8503fe258804680ab064c02a404f809e05da07bc1cd02ed03d60fe817680a301440bb404b809605da079c19301fd03660c980d88197064c07940b58fd605da058c19902ed02a62698176813b14f40bb409583b605da044c34102ed0126024817680ef072c0bb404d809a05da03ac18b02ed01ce0ea817680d7064c0f4405f885a05da02cc1d902ed011e3aa8017915e005c3ab403f806e215200bc723002e1a3c01f863b00321b1c03b8758807f1c8c022865b04460fd423f830d0b3a1e6401f886f0e8900fe0bb80170d1e1c8c00c86c700b218ea00bc7230032011432d822306be1b8c2f48483007e0fd40a7801d061a166c2d2851909ca144c01a8017007205b40d3816b00be02740588206802f17a437180450cb600d41118483029e0fd4186859b0a32067c2d2851309ca160400e835f008e1f5429a81ff03e20f6c050809d055e045c29c81a7002e1342023c5e90dc6011432d80350446120c0a783f5061a166c28c85a50a2613942c08561003a0d7c0d68047013a005c097803710d205ca00bc01905d2005c03a805e808f053c0cf820503e201ac43b84d0806b088c241814f07ea0c342cd8519033e169428984e50b02158400e835f0086011c0b88073035600d40978207040a22340354047829e067c09e813909a214e4023853503fe0f6c05082ae808f04e40a7819f027a13440d6806b040a027407381c3008d01ae0d6852d0a72006423b81ef07b60abc2da84a101ea0932021c14f0072097c128816d0bbe04f410381c3037e135405880f6807f00fc39180450cb6088c04485a509ca025437d803900d6010c397406b8e460d7c022865b044602242d284e50c76025437d80390f1e100c2d185430b3a1dc4289859b0a32006436384bf024a0c44035829d0bee0b1c1bf827880d70064363831100d6011432d80390906088c1af86e3015201bc19981ea8153044411f80b1050a05640d0406b83de01ac355409580321b1c24180450cb6088c1af86e30bd20af4045872f097e083a045c5a509ca166c2b080a1005220140f881f3056214e4021803509a1022624180450cb6088c41a830c80d7094c25540458c761d5401f8045011e185c391801904ae1b1a022c7550eae011436384bf02490116047861700321c8a019c18902ed00860e281c3011100060008626803b00840c3803306d2086400e8311033a07b42c4852303d608fc1038097067d00ae11d849303de053c3ea851b0a3e149c2d684e1044a12740cb819502dd007600e802b0976042a015c01d0d9a13043af401d8042086400e85190b36220200ec033030e008410c8045003a1d643a4401d82560da40b4806b0056079c19580a9003900ae095816903f2058c015823f104a081c04b801c80d70da418a809f0656058c015823f0a2e1a9a022c3c3020600341ad80450e0212bc37f4045804201ac0c3812b00660da40228079062a00fa035c44f03ed01160c38033071607b42c18799004204ac10c803f11120cac0bb8163005621bc11f85170d5d00fe3ac87568067011425b84cb038e113c0c3802102d207e4365875f03a600fc019808b016900ce241821907ea053c0108187038e1ccc035804509961b2c09581cf019600cc3938173069204da035c36b0e4e0f7437f403f80d6097404a803e83a700840c380450996))) (q (q (ReplayFast.packedGroup 6 0x5a402f806b000a000c17a841d06fe030c00380d8818705a426086c3019606a40b740c1800a01ac18a80c1040e07a400440c18cbe1304323407d87d20146035800306fe155c0064041800a00ac0288284802701ac002800305ea075c00983e906fe155c07a4013802608b41388293052a0c5423282c904ee0dac020400580b201f438f800500d6000c1bf80830aae1caa002c07d00d6228438c80050cad01f6035807d11420ff438c802f000a192a03ec06b000601f402c80830dea08cc379407d80d601f41ad800c80fb01ac001841d06fe02ec247859d00fa0a6c006407d883a0dfc03e800c817711a4235800d05361e7a057c6ff0e921c9c1fe835b053601f42ce848f08d211ac3cf408789020c742a8848e8107040c004406b8106006639280c90031001e18a806908ca00240f8805303620afc0b2806b000e01ec15482348107020c0c9874705ea0ae43d7875b06fe021c01d86fd078602ec35681990926031405740bb839a20ba057c0550cb9020e0b88083010f1d6c0018059007600ac008865d0e8e037c348814f03261ebc3318125109d01461cb8051051d00ae02c80110076037c01581870cba0fbc3a3402b80b20044043823f005609dc10940ab8c361d6c34986af06be030a015c0af001a0164008803b04ea000c07980c9005602ea043c0ab03b200f4195822a80570dfc227808701c200ac34c86010b8e00d205dc41d0c361d6c3a480b50d2611cc09f88ad029e15d42bf85190a2602ec0ff40ab82da197a053c1ef0135021e114869081070324006803b0106228444587468107024401d848500061074043848f095e16740418748810f024401d841d06fe1d1c37e869f0536140a01dc03b010e116c109409181220c1c30c403b80b20c540348465031a00ec10f40918f0a0d6c304408780aa003413a8059083a0dfc22780af010e11940c2827703ce0cac06f80e101c600f40838079068a0244049c75b0cbe1d240d686fe81231244257865d0e8e1bf40cc8197035d021e22e821280b31154109805905ea10540c980c704fd020e0dc86fe8033186400c86c880c7197c00e869280b30bd420a81930571000e00181270192003c02ac1e3042500f60ec81d500d9004620583150f11003e0d286030bfe085430c4005818200240f88393020e0792001c12705ea00f40938169001e11fc002800300aa024417a841d010e0fac04981d700b20034031843708a205e40ad80830022160c3cc81f30d3e073c1d58136812705a40078091082a018a043c61304421b0a031c4af0011001600180550122049c0b4800f05ea0de41c98041082a001423281d1095e07a2002c12702d2003c17a800300aa0de4020805f082a021c048837f000a0de403184af0205018e17a80410b66024c170400588160fa40b4800f000a0a9c257810303e2018c08b80d9076a130424986c30d6e06bc0064091912e1b2a02ac14d024d01460e381ea808304ac35d400380aa049c17a837f001a000c01ec051010e075a001c0ab02d2003c1a484810662000c00a804101220ab4053822503a6073c03681d1007a05f4228800880ab049c02a8169001e000c0f980a79006042a02ac127014e07440b4800f00060bd41bc8393057e037402a832e81bb017c05a80c789821aea053c12702d2003c055848106fe04640538209018e0244156834f001a03740848225871e2272093c0c9047102e60938225017109360e581f28473087430c81270172037c02d421d843a056432e81270449087610e8223042e1b2406f8690846b0c5403482d0844b088c06f86428077037c057800d083a0dfc227827501c20494144823503c6032405f803b024e1d6c398819909222062093c219043617ea01dc2f5032600ec02f8224817f20cc398834b0c3100ee1bf844f01c200ec3ad87470d5a1cc40cc8619054a091c0f781268077121c25780bf0c36197c357873307fe00ec3bc830c84531d6c356802b0cb9089615c84af0e0907ee37285ed0e8e1bf432e81fb0c31087e017832b03b207c20b7c50d02dd084e0928288833306643ad4211853604fc26f401f8592007c167414980d20522107c02f078d068e03481a282cb077c08b816481d70d7401c80eb0fc506560ca83af03fa1aea0cac1230329081e0e888c6840b017c07b4201838e07c2072c1c700d9015e0728056822b045402b41238246015a0fec2c500ad01260248056809b013402b40dd81ba015a090c12100ad047608e805681a3034402b40d381a6015a0fbc49f04e5004624f801083eb127c1d34009894e00220f9c4ab001107c6254800883d712b400441e9870e00220efc2650011076e133800883b3097400441d584b600220e9c2690011073e1358008839b094c00441cb84b200220e3c4470011070e2208008805f00bc0044157894a002208bc2630011010e1ae804281df085c08b4071908e055a011c02300e100a62468028813300640774025804a02620c8c48d0321060e1ac8182834f0d6c2ac409b86a6026a010c1a7004106b6241830e815b0dac05641ab844608a2051c48d0145069610981a4832f1c640cb41a58cfa086c364419186a602840c841a186ca002203fc20b00fe0832076c0ed02dd040e1888008811f09d402b871f011e040a04ac383092608ec37e81970421013e3aa82910d92130c0fb804f0129044e0898056833b) (ReplayFast.packedGroup 6 0x76401e812d002601742398017063600bc1958006802707640e581cd047e12f41ff810300260cac355868f014e1cba009c1cb020620840ab803d025a076411f84bd044604fc1ff8429002611cc24786a10b3616942ce85190a261e644438049013e0adc0338145023614d434040498d1e1d8c3974005801200cc0078005097a011413b804900fe015e007823f039a072c01e86450c8604b418d81ef075e01e40038003005e119c0c3808101360d9c3294049801e12f4022827700fe06840f4803d02ae0c6c06682050ad90016019800f00be00d4007800503e607a4044807e800b003c0e681d9000a00f2009c34506a61e1439783150025001600782750092038400b807d063603dc002805680bf12f4019405d868a09043c240098012003c06480350bfd00263fe87b100ba00cc007805f0192049414284bd0c2e01f4004405f801e0494031813f07fe08642148483047e07340ec803d00de032430285b90c0212f40f7823b0926185c03e831b0656001c1c781030c1e004c1a2848f0b36167428c85250ac21e640d487d70406089c05182e7014a0dd4067405d801e049404682128067003c019803500b500ce019800f024a018c006865d0eb6032430c821700be017439880a1063a01b43aa80590d5a06640f7849301e2052c11f802f00120a1202cc1cd00b208c2036c00d0e620d2c18e80a1042e1d6c214813f0bda1b9413a83fb011e1ab40cc849301e2090c122806d02e60f4c150859f00460e0427c810d09c200fa036c1ef06960c7424685750afa158404e84e300e216d202fc21700c61d6c214813f0bda1b9400786fd032e00e414d813106ba03bc1e981750afa06f40e28543050a1d54163823f039a00bc18586ad0332001c07881030e6100ce0078033006a1a4202ec10306ce090401e81f280671fdc007800d00321ab40f78033020607cc00781d90112084a019c65d001e1cc40928033047e0a1404481e903e500ce10b80990ec500660e68032801f003c06480f90019003e0078019016a1b1c05681030106017c02e80af00da0c6c0ca40af839e20c2056c0c9001a02d43638063015a1b2c214800f00321afc057840b062a03141d5811503d206ea05ac69b0d95003e0318019015a0324301800f0d9219f4241800d01821adc36580c30d7e1a6c363840b062a02d406281bb022a048c0728206818b02b40c981fd009a1aec0e1845e816b1b24241838f03d216d40e88561016a0552061c6c902060d9c25e86c708160c5403c839d022a064c0e8830281831b24365810f0b3a1dc421481a6815f1b241a4831d0662018c35b82b707fa1a6c14d86c7027a0f342ba8377015d02d636483e907d6054c01781890d6d017e0ad805e815f035c107403183fe11dc01888868107070c0414019803202bc32381630cb902be00c81610d92032444a4019819200640ac85fa803302bc0648019098204e2057c6cb0192018c00c80b5015d02ee0de80ba816b180c06d844f08520ffc09f800d06be11cc01780b50d6e0c540348465037a02ec186848105c61afa05dc24f0b4902d6214835f08e60ffc09f8039053607241e98469090202ec2bf857d05860e142898543051a00fc163853b0aa606d2057c0c9003202b4260818e815b000400640a983be080204fc14900a5023e09281cd0505023614181d90111021e1b381f480d707340f8406380c61d22025c04b01aa01aa009c0130735021608e8283051207641954007875e001c231407f824a0a1203ec437003a00ba02cc0d1024a04a2019c03300b202240368121050901ee01784650636014a031c747097e018a03bc12100d901ae140828300ee0a3a031c08f0d8601843a3808f0d8601ac01e81d9025a0a24195806280d712bc3a34063897a1d12030c1250505015e092808d075e040402b405f83a6082a02cc1db00b100ce0ef803280b303441184053807a0102028c405042101360018236808300bc0f8403b8d2600d60e5807e806700cc117402b809201340bd80a90b5e034c12a4013800601e4231837903ea055a008c0c90eb6186c05c80130eb6186c05c80110cbe1bfc0bf872680271c9c3ad80110dd217c4001801306d6063c30d81770cbe007e01a801581be1a4a009c061062a00440018013003e005401d81770055004e18a840b00260054015803b8d96063c461811f020601e2009c40b0cbe0c541e1875b07d611fc00986cb0057197c09f875b07d611fc01580df08c61a4c0de832b029e027c35183490e65004e09f83150eb6230c0e08013010a123a015c75b086e070c03188c301be1b2a00fc813003d004e18a875b06be0d2430d8733020602b40e38463036607aa008c01102860182008c7270eb6000c1bf801108fa068c37f83fd06b60a6c274848e80231c9c3ad800306fe068c37f83fd06b60a6c04380830e65000e00280070006230c3654003800e1ff40038727032602d43a482f50e0a105400980110cbe01ac001841d06be11cc01d4013800e01ac001841d06fe02ba003c005095e01aa002c0590106064c03580070e660774002802b008200260f581e90655001e0028315002601f4232800703ce0cac01e81e903d5001e060800700d60fd40284007800a0c5423281bd00d6014c004814503620afc0f4806d00f608d414b800707fe1d2426086c2800f017c001841d000e1d2409f80ec800f)) (q (ReplayFast.packedGroup 6 0x1a440068001000a230c364800701be013a001c001000e1b4c0008619000a230c3648125000e1ab412381ef0026002c00187af00220c541d7819d001100460008013000e002c3d780030022003400288c30d92049404880650616005a005c0010d5a004400288c30d92001c0318277002a0c5400584670b1201a42918026802b001446180010d9204940038277050a00440b481f9001a024400b830b08c6119c00a808103fa064c15d4015800a01941d78015020e07d200bc6190dfa00e4031829b032e05a42f686e503f60b1c1c285470a8213940454015800a230c00086c9000e09dc1d7815d071607da009c00501fe0032008c005118600043648125000e19740398288801b1d6c000c00d0022000400240118026004400382190096016a008c011002e0054003823d0ead005e00a80070eae005c13b802b016201d4207401780c6004c1ff861b06be001423e81670b46150c2ce886b0b36146400a8125000e230c37486af0eae09dc03f8347047e038405580bd004a03a4053818d0a7200dc14686cf0dfd005625b8004802700140098001800e230c0004013800a12bc003865f001f01cc109400b862a118c233843703da01a2003c007000a12dc003875b09620012003c047002e1c94031800b001e004c00a80070dfa02dc0488019053617b4372842901be049402a821d0d22197409f819700720f4c07785d90aea15fc2be803f037e15842728543058e1b3c185801b066216d41b6802c803703ac26e40198bda1b9421483ed0d3e15d42bf80df00aa146427285130d22010c32e4007801e0014257872500160c5400a8013016e003c002806301be0494348848700aa197410e800700d2063439880bf014200640db838f0b6a15a42b184e50a461e6400d80310405006e13a82490496008a00cc00b009a07f40c982bb0345001e031813f00160c5400a800f085200143bb8769086e06f42318285000e000c0798107010e0e6a00bc011001d00560028171095e003a009c00f0fee00462578004801f1d6c00b87270eb6018c005800f0cbe1ff405b80b906be004402886fe8023004c3fe875b00c6002c007865f000a230c36580110dd217c418a818d00d206dc399838f008a0052009c00b001e197c3ad87fd000a1ba42f888c3003e1b2a007c00b000a230c02a86ca8017002c25c800480170014259875a800b001400784bf0015003e007800b09860012007c0130eaa003c13b80328017004c007800500c600743fe803b03f2002c3ab84c90eb5002e00c86af0eb61a4c00681ef090606ac2d185430b4a144c272859b0b0214642ce822306c60ffc37485f100421bfc014800b0035008643587d70536060c01c813b0f1e0a7c0738180803b008432f401b805e09dc04f4013800a004c2648013000a130c3ad4013800a00f425f803d0eae1c9c00e801b001e004c30d8063027e0014020841d00921bfc0c1859d006a06ac24186928083003c020803a809301a40cd80528083007410c8483003600bc007806307fe04fc0b4800506ae024c24780690176027a01ec7550eb6003c00d8063000a0074392802f00d61ab404a821f013d007600e80570009008601e800e803b0124007401b801e001403180c90082016400d84bf09921d5a00dc275089e00d407084bf029e007410c813f08fe0fac2f8861b06c606ac23986a30b3610840de85190042006c42b86ae80b300140208057801e00f40b5404180c6003c064804100921d5401a805b0c32085c21240498cba00f601981e1074600f408982828083032400780630c321d6c214804910de15d42bf85130a320fbc09f85ed0dca00d4348848b042e053c3b4803f033e03f40de801b0d5a04cc26a80408093003c32e81e3006501060f7813502a100ce1408289024200f200dc1cd01520a140f980fb00ed004e042800f800a006c26380c9031d00262088730800b0014030800e800b001400781d90746084a002c00f00c600cc00480050026093432f80410d25004e00980090066001432f822300c60ffc37485f1001e0e3c081873306a61204247859b0ac2011434981cb041a025c3de8726808b0ffc240822306a6123c2ce879910f2166c2b0813f0142028c0c88339066a051c0a78475064620e41e8810502be1f7a009c00f006a002401980050cbe018c1ff800f0d26004c020c1f30906088c1ff86e9047e073401e86af00de01740f7848f0b36167428c87710f3204440a0812f0e4d004e34984830cbe088c1c781e90206022439983530142123c2cd85190ac20fe411f807e800b0024019800f000a004c02080350c8501060318429001e120c10d8049008a015c0f581c7005e0a3c0c3828508b20ebc03c837f068a123c2ce85ad008202cc3224057801e07641958056808b12f402240498436120c1c781e90206194c1a984bd008a0cac024848f0b3615842da865080930fa41f5807a808312f402c8044802700140048033001e01241268033001200140248063001e004c25e822308520e3c081805f008200cc00481030315017e11183ff0e5e0d4c240848f0b3616742b08799110e11d44264049801e018c00981f300c6003c25e838f0206012400982230852017c3448353008311cc020405f801e018c009807d03e10126410822307fe1a3c39783530142123c2cd859d0ac21e6419a8475110d004e25e82230852) (ReplayFast.packedGroup 1 0x1400184b90001000e3ad800109660012000c0010e4a0004001865d000e0014461800f0d91000e00080030192186410b80088007032400080030013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267796 : (runProg 6 (evenMask 217) (s2267796,get4 s2267796 0) p2267796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h64 h74 h90 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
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
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267796 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1363,Z2663,Z3944⟩,⟨(R u71 Z370 71),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z3002 57),Z4038⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3446,Z4113⟩,⟨Z1028,Z2335,Z3784,Z1028⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1413,Z2760,(R Z3961 u14 14)⟩,⟨Z503,Z1729,Z3231,(R Z4056 u106 106)⟩,⟨Z798,(R u57 Z2074 57),Z3578,(R Z4135 u106 106)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2421,Z3862,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨Z187,Z1554,Z2834,(R Z3979 u14 14)⟩,⟨Z571,Z1839,(R u64 Z3277 64),Z4072⟩,⟨Z880,(R (R Z2220 u105 105) u123 123),Z3653,Z4152⟩,⟨Z1193,(R Z2487 u128 128),Z3900,Z1193⟩⟩,⟨⟨(R u71 Z319 71),Z1591,(R Z2907 u128 128),Z3998⟩,⟨(R u74 Z691 74),(R u101 Z1899 101),Z3335,Z4094⟩,⟨Z958,Z2240,Z3716,Z958⟩,⟨Z1225,(R (R Z2642 u113 113) u123 123),(R Z3927 u114 114),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1388 u89 89) u92 92),Z2680,Z3948⟩,⟨(R u65 Z424 65),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z3013 57),Z4042⟩,⟨Z754,(R u101 (R u71 Z2000 71) 101),Z3495,(R Z4120 u114 114)⟩,⟨Z1051,Z2359,Z3792,Z1051⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1471,Z2771,(R Z3966 u14 14)⟩,⟨Z526,(R (R Z1763 u106 106) u114 114),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4060⟩,⟨Z802,(R Z2138 u58 58),Z3593,(R Z4139 u106 106)⟩,⟨(R u7 Z1145 7),Z2435,Z3868,(R u7 Z1145 7)⟩⟩,⟨⟨Z287,Z1571,Z2843,Z3986⟩,⟨(R u74 Z583 74),Z1865,(R u64 Z3281 64),(R Z4076 u124 124)⟩,⟨Z921,Z2226,Z3661,(R (R Z4156 u114 114) u126 126)⟩,⟨Z1209,(R u57 Z2503 57),Z3908,Z1209⟩⟩,⟨⟨(R u71 Z328 71),Z1597,(R u57 Z2920 57),Z4004⟩,⟨(R u7 Z707 7),(R u37 Z1913 37),Z3352,(R Z4099 u126 126)⟩,⟨Z970,Z2256,Z3724,Z970⟩,⟨Z1229,Z2647,Z3931,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1393 u89 89) u123 123),(R u37 Z2719 37),Z3953⟩,⟨(R u90 (R u74 Z480 74) 90),(R u37 (R u1 Z1678 1) 37),(R u57 Z3106 57),(R Z4047 u124 124)⟩,⟨(R Z782 u14 14),Z2051,Z3514,(R Z4127 u124 124)⟩,⟨(R Z1073 u69 69),Z2388,Z3830,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2801 u114 114) u126 126),(R (R Z3971 u14 14) u106 106)⟩,⟨Z540,Z1788,(R u64 Z3266 64),Z4064⟩,⟨(R u1 Z814 1),Z2170,Z3615,(R Z4144 u124 124)⟩,⟨(R u71 Z1161 71),Z2465,Z3876,(R u71 Z1161 71)⟩⟩,⟨⟨(R Z295 u69 69),Z1582,Z2886,(R Z3990 u106 106)⟩,⟨Z628,Z1870,Z3319,Z4083⟩,⟨Z932,Z2232,Z3670,(R Z4160 u126 126)⟩,⟨Z1215,(R Z2565 u58 58),Z3916,Z1215⟩⟩,⟨⟨(R u7 Z339 7),Z1604,(R u57 Z2924 57),Z4012⟩,⟨(R u7 Z720 7),(R u101 Z1936 101),Z3386,Z4103⟩,⟨Z994,Z2276,Z3756,Z994⟩,⟨(R u57 Z1250 57),Z2652,(R Z3935 u126 126),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1403,(R u101 Z2742 101),(R Z3957 u124 124)⟩,⟨Z496,Z1724,(R u57 Z3124 57),Z4051⟩,⟨Z791,Z2056,Z3572,Z4131⟩,⟨(R (R Z1123 u82 82) u94 94),Z2414,Z3854,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨Z161,Z1504,Z2817,(R Z3975 u14 14)⟩,⟨Z551,Z1814,(R u64 Z3270 64),Z4068⟩,⟨Z865,Z2195,Z3644,Z4148⟩,⟨(R u71 Z1172 71),Z2483,Z3895,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1586,Z2895,Z3994⟩,⟨(R u74 Z679 74),(R u37 (R Z1888 u5 5) 37),Z3325,Z4090⟩,⟨Z947,Z2236,Z3710,Z4164⟩,⟨Z1221,Z2616,(R Z3922 u106 106),Z1221⟩⟩,⟨⟨(R u71 Z365 71),(R u64 Z1616 64),(R u57 Z2928 57),Z4016⟩,⟨(R u71 Z739 71),(R u101 Z1941 101),Z3436,(R Z4108 u114 114)⟩,⟨(R (R Z1018 u82 82) u92 92),(R u101 Z2304 101),Z3778,(R (R Z1018 u82 82) u92 92)⟩,⟨Z1341,Z2658,(R Z3939 u14 14),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1364,Z2665,Z3945⟩,⟨Z386,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z3003 57),Z4039⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),Z3469,(R Z4114 u106 106)⟩,⟨Z1038,Z2341,Z3786,Z1038⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1414,Z2764,(R Z3963 u14 14)⟩,⟨Z509,Z1732,Z3237,Z4057⟩,⟨Z799,(R u57 Z2076 57),Z3579,(R Z4136 u106 106)⟩,⟨Z1129,Z2424,Z3863,Z1129⟩⟩,⟨⟨Z188,Z1564,Z2837,Z3982⟩,⟨(R Z572 u10 10),Z1842,(R u64 Z3278 64),(R Z4073 u114 114)⟩,⟨(R Z885 u26 26),(R (R Z2222 u105 105) u123 123),Z3656,(R Z4153 u114 114)⟩,⟨Z1194,(R u57 Z2490 57),Z3902,Z1194⟩⟩,⟨⟨(R u71 Z320 71),Z1592,(R Z2909 u128 128),Z4000⟩,⟨(R u74 Z696 74),(R u101 Z1901 101),Z3337,Z4095⟩,⟨Z961,Z2242,Z3718,Z961⟩,⟨Z1226,(R Z2643 u113 113),(R Z3928 u114 114),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2692,Z3949⟩,⟨(R u90 (R u74 Z469 74) 90),(R u37 (R u1 Z1666 1) 37),(R u57 Z3014 57),Z4043⟩,⟨Z758,Z2011,Z3508,Z4122⟩,⟨Z1054,Z2370,Z3803,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1473,Z2772,(R Z3967 u14 14)⟩,⟨Z529,Z1765,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4061⟩,⟨Z803,(R (R Z2140 u10 10) u58 58),Z3596,(R Z4141 u114 114)⟩,⟨(R u7 Z1148 7),Z2439,Z3873,(R u7 Z1148 7)⟩⟩,⟨⟨Z288,Z1572,Z2850,Z3987⟩,⟨(R Z597 u92 92),Z1866,(R u64 Z3282 64),(R Z4077 u126 126)⟩,⟨Z922,Z2227,Z3663,(R Z4157 u114 114)⟩,⟨Z1210,Z2547,Z3909,Z1210⟩⟩,⟨⟨(R u71 Z330 71),Z1598,(R u57 Z2921 57),(R Z4008 u106 106)⟩,⟨(R u7 Z710 7),(R u101 Z1933 101),Z3382,(R Z4100 u126 126)⟩,⟨Z979,Z2267,Z3746,Z979⟩,⟨Z1231,Z2649,Z3932,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1400,Z2722,(R Z3954 u114 114)⟩,⟨(R u90 (R u74 Z483 74) 90),(R u101 (R u65 Z1692 65) 101),(R u57 Z3112 57),(R Z4048 u126 126)⟩,⟨Z787,Z2053,Z3515,(R Z4128 u126 126)⟩,⟨Z1076,Z2406,Z3833,Z1076⟩⟩,⟨⟨Z141,(R (R Z1497 u94 94) u125 125),(R (R Z2804 u114 114) u126 126),(R Z3972 u14 14)⟩,⟨Z541,Z1791,(R u64 Z3267 64),Z4065⟩,⟨Z833,Z2191,Z3619,(R Z4145 u126 126)⟩,⟨(R u71 Z1163 71),Z2468,Z3877,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1583,Z2888,Z3991⟩,⟨Z631,(R u37 Z1873 37),Z3321,(R Z4086 u106 106)⟩,⟨Z935,Z2233,Z3691,Z4161⟩,⟨Z1217,(R Z2567 u58 58),Z3919,Z1217⟩⟩,⟨⟨(R u7 Z340 7),Z1605,(R u57 Z2925 57),Z4013⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),Z3388,(R Z4105 u106 106)⟩,⟨Z995,(R u37 Z2278 37),Z3763,Z995⟩,⟨(R u57 Z1251 57),Z2655,(R Z3936 u126 126),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1404,(R (R Z2748 u113 113) u125 125),(R Z3958 u126 126)⟩,⟨Z497,Z1726,(R u64 Z3172 64),Z4052⟩,⟨Z794,Z2057,Z3574,(R Z4132 u106 106)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2415,Z3858,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨Z164,Z1509,Z2819,(R Z3976 u14 14)⟩,⟨Z555,Z1817,(R u64 Z3271 64),Z4069⟩,⟨Z868,(R (R Z2217 u105 105) u123 123),Z3645,Z4149⟩,⟨(R u71 Z1175 71),(R Z2484 u128 128),Z3896,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1588,Z2898,Z3995⟩,⟨(R u74 Z683 74),(R u101 Z1891 101),Z3327,(R Z4091 u114 114)⟩,⟨Z948,Z2237,Z3712,(R (R Z4165 u124 124) u126 126)⟩,⟨Z1222,Z2618,Z3923,Z1222⟩⟩,⟨⟨(R u71 Z366 71),(R u64 Z1622 64),(R (R u57 Z2929 57) u58 58),Z4034⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),Z3437,Z4110⟩,⟨(R Z1021 u92 92),(R u101 Z2317 101),Z3780,(R Z1021 u92 92)⟩,⟨Z1353,Z2660,Z3940,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1365,Z2667,Z3946⟩,⟨(R u1 Z402 1),(R (R Z1656 u94 94) u128 128),(R u57 Z3010 57),Z4040⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3471,(R Z4115 u106 106)⟩,⟨(R Z1046 u5 5),Z2346,Z3789,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1469,Z2766,(R Z3964 u14 14)⟩,⟨Z512,Z1735,Z3257,Z4058⟩,⟨Z800,(R u57 Z2080 57),Z3589,(R (R Z4137 u106 106) u124 124)⟩,⟨(R u7 Z1135 7),Z2427,Z3864,(R u7 Z1135 7)⟩⟩,⟨⟨Z189,Z1565,Z2839,Z3983⟩,⟨(R u74 Z573 74),Z1843,(R u64 Z3279 64),Z4074⟩,⟨Z917,Z2223,Z3658,(R Z4154 u114 114)⟩,⟨Z1195,(R u57 Z2493 57),Z3906,Z1195⟩⟩,⟨⟨(R u71 Z321 71),Z1594,(R Z2910 u128 128),Z4001⟩,⟨(R Z702 u94 94),(R u101 (R Z1904 u69 69) 101),Z3339,(R Z4097 u124 124)⟩,⟨Z964,Z2243,Z3721,Z964⟩,⟨Z1227,(R (R Z2644 u113 113) u123 123),Z3929,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2697 u114 114) u124 124),(R Z3951 u106 106)⟩,⟨(R u90 (R u74 Z472 74) 90),(R u37 (R u1 Z1672 1) 37),(R u57 Z3015 57),Z4045⟩,⟨Z764,Z2029,Z3509,Z4124⟩,⟨Z1056,(R (R Z2376 u106 106) u126 126),Z3823,Z1056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1487,Z2783,(R Z3968 u14 14)⟩,⟨Z532,Z1773,(R (R Z3262 u123 123) u128 128),(R Z4062 u124 124)⟩,⟨Z804,(R (R Z2141 u10 10) u58 58),Z3608,Z4142⟩,⟨(R u7 Z1149 7),Z2462,Z3874,(R u7 Z1149 7)⟩⟩,⟨⟨Z290,Z1577,Z2858,Z3988⟩,⟨Z599,Z1867,(R u64 Z3283 64),Z4078⟩,⟨Z924,Z2229,Z3665,Z4158⟩,⟨Z1212,(R Z2562 u58 58),Z3910,Z1212⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1600,(R u57 Z2922 57),Z4009⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),Z3384,Z4101⟩,⟨Z980,(R (R Z2273 u106 106) u124 124),Z3750,Z980⟩,⟨Z1233,Z2650,(R Z3933 u124 124),Z1233⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1401,(R u101 Z2729 101),Z3955⟩,⟨(R (R u74 Z488 74) u106 106),(R u101 (R u65 Z1698 65) 101),(R u57 Z3118 57),Z4049⟩,⟨Z788,Z2054,Z3521,(R Z4129 u126 126)⟩,⟨Z1080,Z2409,Z3835,Z1080⟩⟩,⟨⟨Z155,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2805 u114 114) u126 126),(R Z3973 u14 14)⟩,⟨Z545,Z1799,(R u64 Z3268 64),Z4066⟩,⟨(R u65 Z849 65),Z2193,Z3620,Z4146⟩,⟨(R u71 Z1165 71),Z2470,Z3881,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1584,Z2889,Z3992⟩,⟨Z635,(R u37 Z1879 37),Z3322,Z4087⟩,⟨Z944,Z2234,Z3707,(R Z4162 u124 124)⟩,⟨Z1219,Z2594,Z3920,Z1219⟩⟩,⟨⟨(R u7 Z342 7),Z1606,(R u57 Z2926 57),(R Z4014 u124 124)⟩,⟨(R u7 Z725 7),(R u101 Z1939 101),Z3390,Z4106⟩,⟨Z996,(R u37 Z2285 37),Z3775,Z996⟩,⟨(R u57 Z1253 57),Z2656,Z3937,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1411,Z2753,Z3959⟩,⟨Z499,Z1727,(R Z3183 u58 58),Z4053⟩,⟨Z796,(R u57 Z2067 57),Z3575,(R Z4133 u106 106)⟩,⟨(R Z1126 u94 94),Z2418,Z3859,(R Z1126 u94 94)⟩⟩,⟨⟨Z184,Z1515,Z2830,(R (R Z3977 u14 14) u124 124)⟩,⟨(R Z569 u10 10),Z1818,(R u64 Z3275 64),(R Z4070 u106 106)⟩,⟨Z876,(R Z2218 u105 105),Z3651,(R Z4150 u124 124)⟩,⟨Z1182,(R Z2485 u128 128),(R Z3897 u14 14),Z1182⟩⟩,⟨⟨(R u7 Z316 7),Z1589,Z2901,(R Z3996 u124 124)⟩,⟨(R u74 Z685 74),(R u101 Z1892 101),Z3328,(R Z4092 u114 114)⟩,⟨Z952,Z2238,Z3713,(R Z4166 u124 124)⟩,⟨Z1223,Z2619,Z3924,Z1223⟩⟩,⟨⟨(R u71 Z367 71),Z1627,(R u57 Z3000 57),Z4035⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3439,(R Z4111 u124 124)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z2325 u105 105) u125 125),Z3782,(R (R Z1022 u82 82) u92 92)⟩,⟨Z1358,Z2661,Z3941,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1366,Z2679,Z3947⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1657 u92 92) u128 128),(R u57 Z3012 57),(R Z4041 u106 106)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3477,Z4116⟩,⟨Z1050,(R Z2353 u14 14),Z3791,Z1050⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1470,Z2770,(R Z3965 u14 14)⟩,⟨Z525,(R Z1761 u114 114),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4059 u114 114)⟩,⟨Z801,Z2122,Z3591,(R (R Z4138 u106 106) u126 126)⟩,⟨(R u7 Z1139 7),Z2434,Z3866,(R u7 Z1139 7)⟩⟩,⟨⟨Z190,Z1566,Z2841,Z3984⟩,⟨Z577,Z1844,(R u64 Z3280 64),Z4075⟩,⟨Z919,Z2225,Z3660,(R (R Z4155 u114 114) u124 124)⟩,⟨Z1206,(R u57 Z2497 57),Z3907,Z1206⟩⟩,⟨⟨(R u71 Z327 71),Z1595,(R Z2911 u128 128),Z4002⟩,⟨Z705,(R u37 Z1910 37),Z3341,(R Z4098 u124 124)⟩,⟨Z968,Z2254,Z3722,Z968⟩,⟨Z1228,(R (R Z2646 u113 113) u123 123),Z3930,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2716 37),Z3952⟩,⟨(R u90 (R u74 Z478 74) 90),(R u37 (R u1 Z1677 1) 37),(R Z3076 u58 58),Z4046⟩,⟨Z775,Z2035,Z3512,(R Z4126 u124 124)⟩,⟨Z1060,Z2382,Z3824,Z1060⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2795,(R Z3970 u14 14)⟩,⟨Z538,Z1787,(R u64 Z3265 64),(R Z4063 u126 126)⟩,⟨Z811,(R (R Z2143 u10 10) u58 58),Z3614,Z4143⟩,⟨(R u71 Z1158 71),Z2463,Z3875,(R u71 Z1158 71)⟩⟩,⟨⟨Z293,Z1581,Z2859,Z3989⟩,⟨(R (R Z621 u5 5) u14 14),Z1869,Z3318,Z4080⟩,⟨Z926,Z2231,Z3666,(R Z4159 u124 124)⟩,⟨Z1213,(R Z2563 u58 58),Z3914,Z1213⟩⟩,⟨⟨Z334,Z1603,(R u57 Z2923 57),Z4010⟩,⟨(R u7 Z714 7),(R u101 Z1935 101),Z3385,Z4102⟩,⟨Z992,(R (R Z2275 u106 106) u124 124),Z3752,Z992⟩,⟨(R u57 Z1248 57),Z2651,(R Z3934 u124 124),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1402,(R u101 Z2736 101),Z3956⟩,⟨Z493,Z1712,(R u57 Z3123 57),Z4050⟩,⟨Z790,Z2055,Z3550,Z4130⟩,⟨Z1083,Z2411,Z3841,Z1083⟩⟩,⟨⟨Z158,Z1502,Z2806,(R (R Z3974 u14 14) u114 114)⟩,⟨Z546,Z1813,(R u64 Z3269 64),Z4067⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2194,Z3632,(R Z4147 u114 114)⟩,⟨(R u71 Z1169 71),(R Z2482 u128 128),Z3883,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1585,Z2892,(R Z3993 u114 114)⟩,⟨(R Z651 u69 69),(R u37 Z1880 37),Z3324,Z4088⟩,⟨Z945,Z2235,Z3708,(R Z4163 u126 126)⟩,⟨Z1220,Z2615,(R Z3921 u106 106),Z1220⟩⟩,⟨⟨(R u71 Z362 71),(R u64 Z1613 64),(R u57 Z2927 57),(R Z4015 u126 126)⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),Z3432,Z4107⟩,⟨(R (R Z1017 u82 82) u92 92),(R u37 Z2291 37),Z3776,(R (R Z1017 u82 82) u92 92)⟩,⟨(R u57 Z1254 57),Z2657,Z3938,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1412,Z2758,(R Z3960 u14 14)⟩,⟨Z500,Z1728,Z3211,Z4055⟩,⟨Z797,(R u57 Z2070 57),Z3577,(R (R Z4134 u106 106) u114 114)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2420,Z3861,(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨Z186,Z1553,Z2833,(R (R Z3978 u14 14) u126 126)⟩,⟨(R Z570 u10 10),Z1834,(R u64 Z3276 64),Z4071⟩,⟨Z877,(R (R Z2219 u105 105) u123 123),Z3652,(R Z4151 u126 126)⟩,⟨Z1183,(R Z2486 u128 128),(R Z3898 u14 14),Z1183⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1590,(R Z2906 u128 128),(R Z3997 u126 126)⟩,⟨(R u74 Z689 74),(R u101 Z1898 101),Z3331,Z4093⟩,⟨Z954,Z2239,Z3715,(R Z4167 u126 126)⟩,⟨Z1224,(R (R Z2641 u113 113) u123 123),Z3926,Z1224⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1653 u92 92) u94 94),(R u57 Z3001 57),Z4037⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3445,(R Z4112 u126 126)⟩,⟨Z1023,Z2329,Z3783,Z1023⟩,⟨Z1362,Z2662,Z3943,Z1362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267796 ok2267796)
