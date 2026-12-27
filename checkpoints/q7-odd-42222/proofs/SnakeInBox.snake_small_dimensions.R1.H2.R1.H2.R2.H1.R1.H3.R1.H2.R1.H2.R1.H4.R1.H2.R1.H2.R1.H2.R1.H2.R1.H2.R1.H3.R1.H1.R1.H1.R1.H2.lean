import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2292839 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 909391) (lf 3522847)) (node (lf 112711552868493) (lf 106114751783081) (lf 8523604055) (lf 3375457)) (node (lf 84023517546408279781031942) (lf 106115557187757) (lf 130857723322538) (lf 15435874311)) (node (lf 14966579355) (lf 112163408068740) (lf 8255135803) (lf 13087719478))) (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 5704933395) (lf 3473717)) (node (lf 1140957193) (lf 3691405347) (lf 1585337443753263136) (lf 3244397)) (node (lf 1261025489527685140) (lf 140200686117051) (lf 16040943847) (lf 10201366552)) (node (lf 6644080675) (lf 12101532530700077023300) (lf 1153061708313116862) (lf 12483067962))) (node (node (lf 1105927) (lf 59927477723149) (lf 122610110881991) (lf 3211591)) (node (lf 1204243) (lf 11437512784544503578646) (lf 108203214782563847118798886) (lf 3539321)) (node (lf 10404369013426501148690) (lf 106115691421857) (lf 1153052362061512880) (lf 126455112319016)) (node (lf 55528894308389) (lf 876621) (lf 3350935) (lf 1597524))) (node (node (lf 79790579942186610048679940) (lf 11879702699) (lf 104576584825608357357961242) (lf 3227987)) (node (lf 46732801155093) (lf 105565532897432) (lf 57731273269289) (lf 12214919222)) (node (lf 10478164998019837231116) (lf 811075) (lf 974903) (lf 12214255668)) (node (lf 56628540153895) (lf 6241755205) (lf 3244303) (lf 1695828)))) (node (node (node (lf 1204357) (lf 10920940892388331929608) (lf 1958095) (lf 3211559)) (node (lf 253969) (lf 11879686313) (lf 122610245099679) (lf 3375461)) (node (lf 118208171548823) (lf 1564735) (lf 1639370194860736556) (lf 92369177608216)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 140753327849660) (lf 117659958689846))) (node (node (lf 4630683653) (lf 58827831877675) (lf 46734814781461) (lf 3408183)) (node (lf 5435957257) (lf 33538661720085) (lf 6913024035) (lf 3342703)) (node (lf 88520954929289) (lf 140200686117039) (lf 17114718383) (lf 11274715176)) (node (lf 11476967587) (lf 12101532530700077006856) (lf 2105599) (lf 1597632))) (node (node (lf 581639) (lf 103915460010125) (lf 999917878962077846) (lf 3408201)) (node (lf 10403111059) (lf 101717107859607) (lf 130857454854342) (lf 3359103)) (node (lf 120409073868947) (lf 106115557171377) (lf 974931) (lf 102266124582956)) (node (lf 55528894275589) (lf 1794253) (lf 3482023) (lf 1597540))) (node (node (lf 110511187370117) (lf 11745452199) (lf 122060556427418) (lf 3424597)) (node (lf 46732801122309) (lf 94905178124558541550665754) (lf 7047028777) (lf 1572999)) (node (lf 6375612447) (lf 46734412161093) (lf 7986798679) (lf 1597492)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3195157) (lf 15436734566)))) (node (node (node (lf 1335431) (lf 128104447402149) (lf 5436416017) (lf 3522857)) (node (lf 1302673) (lf 12953460905) (lf 1144036915261587614) (lf 3506533)) (node (lf 118209782210711) (lf 69823216705583) (lf 1941677) (lf 102264782405656)) (node (lf 2214797329) (lf 8486430125394151096454) (lf 115457138711704186634747998) (lf 12886425658))) (node (node (lf 10000343173) (lf 129205167038635) (lf 1531270608053633044) (lf 3359035)) (node (lf 10805715085) (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3506547)) (node (lf 7969822190145161576596) (lf 140200551866551) (lf 17248936173) (lf 11274838056)) (node (lf 29139809902627) (lf 128107668971721) (lf 3162371) (lf 1572948))) (node (node (lf 1630343) (lf 8707709976289488437388) (lf 122060220711062) (lf 3195211)) (node (lf 3556941843) (lf 104465954168982) (lf 1071984270166769830) (lf 10201653272)) (node (lf 1812111373) (lf 9445602264933595545776) (lf 1007667) (lf 109962706092076)) (node (lf 94569074278532) (lf 1794243) (lf 3178761) (lf 13422420040))) (node (node (lf 110512261177481) (lf 16040452263) (lf 6241869909) (lf 3359063)) (node (lf 10201768068) (lf 104466222637210) (lf 15638012073) (lf 13422878792)) (node (lf 6375596055) (lf 55530236715013) (lf 206716776923240) (lf 688180)) (node (lf 127005338443943) (lf 15906480325) (lf 3375385) (lf 819284)))) (node (node (node (lf 873787397950718084) (lf 6789194545579406164104) (lf 14027399313) (lf 3359023)) (node (lf 1433759) (lf 3959857203) (lf 1585337443887579216) (lf 3457383)) (node (lf 1253401) (lf 11732412989545260630046) (lf 69826438324327) (lf 109961363914776)) (node (lf 106113677910169) (lf 40136939708425) (lf 115457138711701987074490430) (lf 12482895930))) (node (node (lf 13221601413) (lf 1053944579064422562) (lf 12618104422856248672326) (lf 3547567)) (node (lf 11879587985) (lf 34638307680279) (lf 61029942616163) (lf 3424633)) (node (lf 1269787) (lf 140200551833759) (lf 17248919785) (lf 13892911144)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 3252619) (lf 17047224446))) (node (node (lf 40134925950981) (lf 4228243495) (lf 14564262040) (lf 3440973)) (node (lf 3556974613) (lf 106115288719529) (lf 57731273498697) (lf 11543830572)) (node (lf 6241624085) (lf 9445602263833815416992) (lf 13651140118577370775602) (lf 117659287601196)) (node (lf 30239321546787) (lf 1679437) (lf 3195149) (lf 13422592072))) (node (node (lf 3020038157) (lf 26941189365801) (lf 6241820749) (lf 3359067)) (node (lf 47832447000599) (lf 4094124085) (lf 7449960491) (lf 14362001415)) (node (lf 12819112095) (lf 97926681079912863791333380) (lf 8523833451) (lf 17046683700)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 3195163) (lf 126458199326806))))) (node (node (node (node (lf 286739) (lf 10920688686960707141640) (lf 1712335) (lf 3391779)) (node (lf 94567664820356) (lf 11879702697) (lf 8523603999) (lf 3440993)) (node (lf 100615582834835) (lf 12953559227) (lf 1941613) (lf 15436144742)) (node (lf 12819095703) (lf 1630279) (lf 1941725) (lf 109963377180726))) (node (node (lf 4630585349) (lf 1400875) (lf 6107619411) (lf 3506485)) (node (lf 5435957261) (lf 3691405331) (lf 6913040483) (lf 3211631)) (node (lf 1261021641035644936) (lf 106115691372719) (lf 17114718443) (lf 126454038577176)) (node (lf 2886000675) (lf 12101424440460528091144) (lf 140203706269886) (lf 126456320278586))) (node (node (lf 73735) (lf 90673421238059478307651596) (lf 122610110881943) (lf 3227975)) (node (lf 5570207763) (lf 11437512780695877238806) (lf 108203214755541699262988326) (lf 3187075)) (node (lf 102815008776339) (lf 141300197744829) (lf 1153051262549885104) (lf 139649252048936)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 3391749) (lf 14362001475))) (node (node (lf 79791760533807327459983364) (lf 11879702695) (lf 14967087323) (lf 3277139)) (node (lf 3556941829) (lf 101717040758936) (lf 7047258185) (lf 12482723847)) (node (lf 10478164998020239884300) (lf 1614019) (lf 8523800679) (lf 12482723892)) (node (lf 30239724199971) (lf 7315497029) (lf 3260687) (lf 819279)))) (node (node (node (lf 1335429) (lf 10920940892388331913224) (lf 1712209) (lf 3309863)) (node (lf 385055) (lf 106114751766673) (lf 140202699579551) (lf 3391845)) (node (lf 118209782161559) (lf 34638576148527) (lf 1941739) (lf 94568200896536)) (node (lf 2214846489) (lf 98531217821735768159698950) (lf 2089087) (lf 12214632502))) (node (node (lf 4630814725) (lf 10994520702001000833058) (lf 51132995510293) (lf 3424567)) (node (lf 3288604689) (lf 11363464594523139899412) (lf 57731139018789) (lf 3482023)) (node (lf 119309428007049) (lf 140200686117023) (lf 140203773452463) (lf 100066832859176)) (node (lf 11476983971) (lf 119311039013063) (lf 17249067201) (lf 13423345736))) (node (node (lf 1122439) (lf 8707709976289488486564) (lf 122060287959190) (lf 3457353)) (node (lf 84672462880915) (lf 105015642742935) (lf 130857454854310) (lf 3383707)) (node (lf 119857371898002) (lf 106115557105825) (lf 974899) (lf 12886310956)) (node (lf 95119098552453) (lf 1925325) (lf 3514795) (lf 15436636262))) (node (node (lf 110512261111941) (lf 12819226795) (lf 1810525) (lf 3473749)) (node (lf 83418980840614172431630340) (lf 94905178115550791936065562) (lf 15638257865) (lf 1105987)) (node (lf 2080595991) (lf 55530505183301) (lf 7986798647) (lf 13422362676)) (node (lf 100616656707747) (lf 14832771277) (lf 3162391) (lf 17046683727)))) (node (node (node (lf 1335443) (lf 97318121824393) (lf 12396576851988690042896) (lf 3244331)) (node (lf 1433745) (lf 11879653521) (lf 6376103969) (lf 3539301)) (node (lf 6715326495144419672198) (lf 69823216705567) (lf 15906480301) (lf 12886147096)) (node (lf 270361) (lf 8486466157489704943750) (lf 115457138711704186634747966) (lf 12482797626))) (node (node (lf 11074084997) (lf 837765199746654370) (lf 1531274456545656852) (lf 3195197)) (node (lf 14026940557) (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 3252619)) (node (lf 7969822186296669536392) (lf 140200551866543) (lf 16040960209) (lf 13087604776)) (node (lf 55528088969251) (lf 119311039013001) (lf 3187075) (lf 14362869846))) (node (node (lf 1122313) (lf 4228259887) (lf 119311441666201) (lf 3244363)) (node (lf 5704425491) (lf 101167352037526) (lf 130857387475110) (lf 11274616839)) (node (lf 4093911061) (lf 9445602264933595545760) (lf 811091) (lf 11543371820)) (node (lf 94569275629700) (lf 1925315) (lf 3211529) (lf 13893173320))) (node (node (lf 110512261243017) (lf 16040583343) (lf 6241820749) (lf 3408215)) (node (lf 1237015) (lf 103366643761306) (lf 128108541313192) (lf 1695879)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 25233981558) (lf 14362001460)) (node (lf 127005875314855) (lf 13758931085) (lf 3408153) (lf 15435874388)))) (node (node (node (lf 1089541) (lf 8560118009301034123428) (lf 941365585509941392) (lf 3178801)) (node (lf 1695903) (lf 3557187619) (lf 1585318752055590944) (lf 3539303)) (node (lf 18143619768341) (lf 106115691405495) (lf 69826438324271) (lf 13892780056)) (node (lf 106113677861009) (lf 44535120453641) (lf 140754603065566) (lf 13893058618))) (node (node (lf 11074183301) (lf 1417261) (lf 12618104422856248672278) (lf 3178821)) (node (lf 14027071633) (lf 34638307581975) (lf 61029808365639) (lf 3449251)) (node (lf 3959676955) (lf 9371806279240076607646) (lf 1153052362330144976) (lf 11274977320)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 3260675) (lf 13422362691))) (node (node (lf 22541666230281) (lf 7449468967) (lf 1794139) (lf 3457357)) (node (lf 5704458261) (lf 106115288719513) (lf 57731273498665) (lf 425991)) (node (lf 10478020867438598586380) (lf 565315) (lf 1040503) (lf 11543543852)) (node (lf 56627600613411) (lf 5436448837) (lf 3244301) (lf 126457259802696))) (node (node (lf 3020005381) (lf 26941055115281) (lf 14832845004) (lf 3162463)) (node (lf 47832446984211) (lf 4094124077) (lf 109412288176133265261609002) (lf 14362402902)) (node (lf 14966595743) (lf 97926681115943859833552900) (lf 8523833435) (lf 102266795671606)) (node (lf 8486285992611741450374) (lf 663631) (lf 3244315) (lf 139652339056726))))) (node (node (node (node (lf 9518817198302440767492) (lf 10920940892388331929636) (lf 1695943) (lf 3457315)) (node (lf 112159850864772) (lf 12953460911) (lf 105785658223678075989245982) (lf 3490145)) (node (lf 118207768879251) (lf 12685107373) (lf 59930565189677) (lf 17046683655)) (node (lf 14966579351) (lf 56630687899719) (lf 1941693) (lf 13893025846))) (node (node (lf 2483134469) (lf 32438747504683) (lf 5839151123) (lf 3522869)) (node (lf 2214731785) (lf 3959840803) (lf 7181475939) (lf 3285391)) (node (lf 1261025489527685128) (lf 106115691372703) (lf 17114718439) (lf 139648178307096)) (node (lf 87650737709102135901454371) (lf 12101532526851584983048) (lf 2105473) (lf 139650460008506))) (node (node (lf 188423) (lf 90673421238057828838834188) (lf 122609976533143) (lf 3260743)) (node (lf 1812127763) (lf 11437512784544503480342) (lf 108203214782563847118569510) (lf 3219847)) (node (lf 120407194820755) (lf 106115691389089) (lf 1007735) (lf 11543150636)) (node (lf 55528894341157) (lf 1695949) (lf 3416479) (lf 14362894422))) (node (node (lf 79791760605864921497911300) (lf 12819243183) (lf 14832853147) (lf 3375445)) (node (lf 5704425477) (lf 1531963) (lf 7047258153) (lf 12483354682)) (node (lf 2214846487) (lf 1630403) (lf 8523800663) (lf 1572916)) (node (lf 56628540137507) (lf 7315628109) (lf 3293455) (lf 1695844)))) (node (node (node (lf 1597573) (lf 97318121824421) (lf 5436448841) (lf 3326247)) (node (lf 9961593105864873607174) (lf 12953460909) (lf 1004422578034032798) (lf 3424613)) (node (lf 100615985488019) (lf 34638576148511) (lf 15906726061) (lf 10200973336)) (node (lf 270367) (lf 127008023060679) (lf 69827243663423) (lf 126456051843126))) (node (node (lf 78582687194285503361908741) (lf 102816082665643) (lf 1531274456545771588) (lf 3506487)) (node (lf 5436088337) (lf 1387141674136125476) (lf 59930162274341) (lf 3359091)) (node (lf 6789122479188201341064) (lf 105015911309487) (lf 9372022478413690945710) (lf 102265856147496)) (node (lf 1351717) (lf 128107668906183) (lf 17249067201) (lf 1572943))) (node (node (lf 1237127) (lf 8707655931444491223180) (lf 118761685827734) (lf 3490121)) (node (lf 1220629) (lf 855785096552431766) (lf 1071984270166769830) (lf 3441023)) (node (lf 119859250970779) (lf 141300197695649) (lf 1007715) (lf 11543273516)) (node (lf 94569275629730) (lf 1794255) (lf 3522821) (lf 17046683715))) (node (node (lf 92919001391241) (lf 16040452267) (lf 6241869909) (lf 3490133)) (node (lf 10201768082) (lf 94905178124557991190806554) (lf 15638257833) (lf 1597575)) (node (lf 6375596059) (lf 55531042054213) (lf 7986667575) (lf 647220)) (node (lf 127004935774371) (lf 15906513101) (lf 3211543) (lf 17047347326)))) (node (node (node (lf 1597587) (lf 101716168335497) (lf 14027432137) (lf 3457325)) (node (lf 1302663) (lf 12953460881) (lf 8657805393) (lf 3359079)) (node (lf 7895918115861830975622) (lf 69823216672815) (lf 15906480301) (lf 10201096216)) (node (lf 270353) (lf 1646665) (lf 115457138711704186634616894) (lf 13087752250))) (node (node (lf 13221568645) (lf 1053937981860438178) (lf 1761367) (lf 3277119)) (node (lf 10805715081) (lf 1387141674136010772) (lf 13134568226422339960868) (lf 3375481)) (node (lf 7969822190145161576584) (lf 140200551866527) (lf 16040960177) (lf 109962437656616)) (node (lf 55528357404707) (lf 8560262142083443769540) (lf 3195139) (lf 1572964))) (node (node (lf 22541666164741) (lf 7449485359) (lf 14564376776) (lf 3260747)) (node (lf 46732801122323) (lf 855785096552431766) (lf 1908841) (lf 11275395112)) (node (lf 6241394709) (lf 9445602264933595480224) (lf 811059) (lf 13892943916)) (node (lf 1368103) (lf 1925339) (lf 3227913) (lf 13422461000))) (node (node (lf 6198790635083801870468) (lf 8781505959783715651750) (lf 761941) (lf 3424599)) (node (lf 30238247673875) (lf 1548349) (lf 7449976939) (lf 688135)) (node (lf 10805829787) (lf 55531042021381) (lf 25233899624) (lf 819252)) (node (lf 127005875298467) (lf 15906611405) (lf 3490073) (lf 17046683732)))) (node (node (node (lf 872488965) (lf 8560081976655523119240) (lf 5839167571) (lf 3375413)) (node (lf 927837191354318982) (lf 3557187603) (lf 1585337443887579168) (lf 3359083)) (node (lf 13745439023113) (lf 106115691405487) (lf 13503516619794991923246) (lf 10201235480)) (node (lf 88521290481808) (lf 44535120437257) (lf 140754603065534) (lf 12482936890))) (node (node (lf 13221798021) (lf 59926672416781) (lf 12618104419007622332438) (lf 3195205)) (node (lf 14027202705) (lf 11437260579116744491030) (lf 61029808136231) (lf 3473785)) (node (lf 3959644179) (lf 106115691421881) (lf 1153052362330144944) (lf 117659019165736)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 3285391) (lf 13423370312))) (node (node (lf 40134926016521) (lf 7449600047) (lf 6376104027) (lf 3178833)) (node (lf 29138736029701) (lf 101717107875993) (lf 7047274569) (lf 1105972)) (node (lf 10478164982626674442252) (lf 581699) (lf 974951) (lf 126455380754476)) (node (lf 30239724216359) (lf 6241787981) (lf 3162383) (lf 139651399532616))) (node (node (lf 5167751181) (lf 1369121227842879504) (lf 1826911) (lf 3211615)) (node (lf 47832447049751) (lf 4094074925) (lf 16040960235) (lf 819207)) (node (lf 10671579287) (lf 112713432342661) (lf 8523833403) (lf 12886392886)) (node (lf 8486322024707295297670) (lf 647239) (lf 3490077) (lf 15435874404))))) (node (node (node (node (lf 1106053) (lf 10920940888539839889416) (lf 1827023) (lf 3522851)) (node (lf 112161729912964) (lf 106114751766697) (lf 140202699612375) (lf 3514795)) (node (lf 100615985504407) (lf 12953559213) (lf 59930162339885) (lf 17046757502)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 15906611389) (lf 12214501430))) (node (node (lf 2483200005) (lf 32438613270563) (lf 102157552558725185994768402) (lf 3359031)) (node (lf 3288473609) (lf 3959840787) (lf 6778806307) (lf 3309935)) (node (lf 1261025489527668744) (lf 140200686117047) (lf 16040911023) (lf 94569274638376)) (node (lf 11208532131) (lf 12101532530700077023240) (lf 1056895) (lf 1572931))) (node (node (lf 319495) (lf 90673421238059478307602444) (lf 122060287959238) (lf 3342663)) (node (lf 5570224147) (lf 105015777091751) (lf 131407143297191) (lf 3416479)) (node (lf 120409073901723) (lf 141300197744801) (lf 974947) (lf 100067101294636)) (node (lf 55528357404677) (lf 1679555) (lf 3449251) (lf 819267))) (node (node (lf 92919001325701) (lf 16040468655) (lf 14967070875) (lf 3391829)) (node (lf 5704687637) (lf 94905178124558541550665770) (lf 57731139051561) (lf 1572871)) (node (lf 4228128799) (lf 1613893) (lf 8523800631) (lf 548916)) (node (lf 56628540203047) (lf 100344827939109294114897932) (lf 3326223) (lf 15435874383)))) (node (node (node (lf 1204359) (lf 92919941079177) (lf 5436448785) (lf 3457321)) (node (lf 1187975) (lf 106114751733905) (lf 1144036915530023070) (lf 3457381)) (node (lf 118209782145171) (lf 69823216705591) (lf 1941709) (lf 100065759117336)) (node (lf 2214846489) (lf 7896134315035445444742) (lf 69826438225983) (lf 139650191573046))) (node (node (lf 9463472261) (lf 102815948431523) (lf 1531274456545771540) (lf 3522871)) (node (lf 5436219409) (lf 1387141674136125460) (lf 13134568226422340206660) (lf 3391859)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 16040960233) (lf 12886278184)) (node (lf 24741763391523) (lf 119310502109321) (lf 2105537) (lf 1695936))) (node (node (lf 1368199) (lf 8707709976289488486540) (lf 999917878962077846) (lf 3162443)) (node (lf 29138736029715) (lf 104465954168998) (lf 127558852591782) (lf 10200743943)) (node (lf 2214813717) (lf 7121298999747529801888) (lf 1007699) (lf 13087637548)) (node (lf 92370051022980) (lf 1925327) (lf 3547567) (lf 17047249022))) (node (node (lf 110511187435657) (lf 12819226791) (lf 761947) (lf 3539285)) (node (lf 10000416900) (lf 104466222637226) (lf 128108608430249) (lf 13422362631)) (node (lf 4228112407) (lf 46734143692805) (lf 206716776923240) (lf 1695796)) (node (lf 100617059377319) (lf 14832738501) (lf 3277079) (lf 14362001492)))) (node (node (node (lf 1597603) (lf 97318121808009) (lf 14027432081) (lf 3522861)) (node (lf 1433735) (lf 3691421747) (lf 6241787937) (lf 3408231)) (node (lf 7896026205551422750854) (lf 69823216672799) (lf 1957999) (lf 13087473688)) (node (lf 2214797329) (lf 44535120453701) (lf 115457138711704186097745982) (lf 109963645616186))) (node (node (lf 11074117765) (lf 1053944578930204834) (lf 47834326425623) (lf 3350935)) (node (lf 14026940553) (lf 1499191) (lf 1892455) (lf 3408249)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 16040730801) (lf 11274936360)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 3227907) (lf 15436611686))) (node (node (lf 40133852209157) (lf 7449468971) (lf 14564376728) (lf 3342667)) (node (lf 1677893637) (lf 104465886920854) (lf 7047274597) (lf 11543085063)) (node (lf 6241624097) (lf 9445602264933327044768) (lf 679987) (lf 11543412780)) (node (lf 25841275035683) (lf 1053962173398220994) (lf 3326217) (lf 117661166649416))) (node (node (lf 1155085) (lf 1450033) (lf 761933) (lf 3490135)) (node (lf 30238650343447) (lf 33539064504365) (lf 7449960547) (lf 1106004)) (node (lf 10805829783) (lf 97926090784102505085681668) (lf 25233981544) (lf 15435874356)) (node (lf 127005875364007) (lf 14832738445) (lf 3522841) (lf 14362116182)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 6107603027) (lf 3391797)) (node (lf 1187857) (lf 3959873587) (lf 1585337443887480864) (lf 3391851)) (node (lf 10330320810210796666888) (lf 106115691405471) (lf 13503584176538449985582) (lf 117657945423896)) (node (lf 2617548835) (lf 57729259970569) (lf 140754602934462) (lf 117660227125306))) (node (node (lf 7231862348606289805445) (lf 59926403915789) (lf 12618104422856248573974) (lf 3227973)) (node (lf 7674638256168252833928) (lf 11437512784544503578662) (lf 108203214782563847118798918) (lf 3506553)) (node (lf 6107389979) (lf 106115691421873) (lf 1153052362329948336) (lf 11275108392)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 3326211) (lf 688195))) (node (node (lf 40134926082057) (lf 91277957943850287122169894) (lf 6107586587) (lf 3342673)) (node (lf 46730922074117) (lf 106115288604825) (lf 7047274537) (lf 12214255623)) (node (lf 10478164998020239933460) (lf 680003) (lf 974935) (lf 139649520484396)) (node (lf 56628003282983) (lf 7315529805) (lf 3211535) (lf 688207))) (node (node (lf 9887797121270329483268) (lf 106114751783085) (lf 8523604059) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 1423171021246464044) (lf 16040943787) (lf 1106020)) (node (lf 12819095707) (lf 112163609419970) (lf 8255266875) (lf 12214362166)) (node (lf 1384489) (lf 778319) (lf 3522845) (lf 17046683748))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200e21d85570581 0x87a1e9c3d30031 0x187a402c4ed03e6 0x202635b88078d8e) (w 0x7f2405c6c70d6d 0x203610f8221034e 0xf0c2db86b30ca5 0x1b1c333480f800a)) (q (w 0x204e14b82ae9023 0x188440ac6ab0d1d 0x142dc85b6902f 0x1fc09e85db0b6f) (w 0x177a2dcc16302be 0x1404685b50d8a 0x206636586268bb7 0x1ad234ac6cb0d29))) (q (q (w 0x6a411c481b9032 0x19b240ec251049e 0x704156481f8b96 0xa4c036821e9043) (w 0x274036880c9047 0x203616f832b0522 0x18942ba85cf0d81 0x209e0d581fc904b)) (q (w 0xab2414c1c50559 0x17042f3482b8372 0x155416145c1811a 0x17422f3c56b0982) (w 0x23403285dd0d86 0xa440cc8356905b 0x1ab63568558905f 0x188a406c3271019)))) (q (q (q (w 0x1b1c2f94831903e 0x173c31248338c3e 0x20de0f084c0906b 0x19d636686bb0ce9) (w 0x1272315c6bb0c55 0x32408948398902 0x1a5435a483b82fa 0x1ae241fc4c1107b)) (q (w 0x1b2c36448418d76 0x18be2e7862e8d93 0x1942342c6870d09 0x2341e185df0d8a) (w 0x189c36585f09087 0xc3c2ca45f18242 0x21160c0814a8c4f 0x17aa340c6c90d01))) (q (q (w 0xa442a045eb8d86 0x2126148853c908f 0x1e563ca86e50031 0x272346c6bb0d19) (w 0x62425c6f70fc2 0xb7c3b247c18f82 0x213e40886b6909b 0x1d2a428c6b70ae9)) (q (w 0x15d2429c2890522 0x1b142fc4855909e 0x215e23a84328bf3 0x10c242cc38d099d) (w 0x171c341485b883a 0xfa41c045c78942 0xbc242ec3bd0776 0x69c0e8485f8642))))) (q (q (q (q (w 0x215a430c221043e 0x1b1c345485590aa 0x2196140809c90c7 0x1852405c80b0d15) (w 0x173c2ff46158d56 0xa040f7821e8bff 0x21a619182cc90cf 0x994435c1790139)) (q (w 0x21b60f7886884cb 0x21be34786ab0cd5 0x1afa438c31f0139 0x19b6336856f0b96) (w 0xeea439c8170965 0x6443ac36306ca 0x21e6193859c90ef 0x21ee25184d70965))) (q (q (w 0xac243ec2970561 0x7ac169487f906a 0xd640bc83509103 0x22161c6844c9107) (w 0x15c4443c5c90d79 0x1a94322468f8d1e 0x2226292859c8c8b 0x222e14485110a85)) (q (w 0x15842b8880910f9 0x223e135809c911b 0x10c2448c8310565 0x7bc04e48939062) (w 0x225e18d82d0912b 0x226610f81a70441 0x226e194832b0139 0xb42347c68f10f5)))) (q (q (q (w 0x5e4447489d8662 0x223e0ba82f105e6 0x21c244fc4810b29 0xcd404e4871863a) (w 0xbdc3a343358666 0x172c2fe48a18ef6 0x17f619682ee8b97 0x1142451c6510785)) (q (w 0x9bc10f48a5871a 0x17f611685fc914f 0x22a62b3830f0581 0x15da334c6bb0cd1) (w 0x205c15646bb89d2 0x1652455c4b3102f 0xb9a456c54b0aa2 0x15142cb48af8afa))) (q (q (w 0x107421d45458b32 0x604233848e8b2f 0x13d427b84ae8b33 0x22ce36285b49163) (w 0xf0a45ac4a30961 0x2722d9c5b30c9e 0x272133c0b904ce 0xa1404e464f8832)) (q (w 0x149443c48b7852a 0xa0e141809c9173 0x132245dc1070139 0x156c2b948bd8a42) (w 0x2306285853a917f 0x2e404e48c38a46 0x18d2463c17b118b 0xd5a31ac5e30d4a)))))) (q (q (q (q (q (w 0x23260cd828f05be 0x74a465c4650295 0xbc20e6c1cd0016 0x1b2c33841d38636) (w 0x233607082b48ce3 0x81a467c8090559 0x812468c1e109c2 0xb0a469c4db03c2)) (q (w 0xaba46ac045008e 0x15842ba48d79012 0x15ac0f082be91b3 0x237608582d291b7) (w 0x237e17b82991055 0x1afc2fac6870be9 0x238e2bb812111c3 0x17c2bb88e10245))) (q (q (w 0x9a40d5823891c3 0xf0c2de86548473 0x195646b85768b7b 0x150a472c1eb059d) (w 0x4a410c48e789e2 0x23ae148854291d3 0x11d421748ed882a 0x235e46b857291df)) (q (w 0x23c62ae84dd0ae9 0xb42479c0e10861 0x200247ac10b05ba 0x17c09348f78aba) (w 0xb4247dc19311f3 0xdb421948fd8216 0x216e1b6885a91ff 0x240625985530861)))) (q (q (q (w 0x39c481c47511fd 0x124e2498120920b 0x12ba483c10b0899 0x1a2c48049098946) (w 0x194c1e1468b8cce 0x242e2b0878e8ca7 0x10c2486c10f05a5 0x151c2a484b310de)) (q (w 0x1a2c2e286b70aea 0x1a2e06d88fa8b8b 0x10742ba884f085d 0x154c258490f8abe) (w 0x15bc40588b49223 0x24560f982ce9227 0x183a48bc81b0ae9 0x221c30745c98b92))) (q (q (w 0x221e06c82ae8c1f 0x714467c8cf0ae9 0x246e25184be9233 0x7041558833024d) (w 0x177c04642ab8532 0x173e2e785f68bbf 0x19522fbc6c1024e 0x64c250465585f2)) (q (w 0xa2c13f809c923b 0x3e42b682c08517 0x24860e087fe923f 0xac4491c557085d) (w 0x187e30f8667124b 0xb4a484c36d1211 0x70443e492783aa 0x3dc07a85da9253))))) (q (q (q (q (w 0x24b62a7842e9257 0x49a497c0730775 0x171c35c493181c2 0xb44137886a8b8f) (w 0x10441d346b985a6 0x21ae17c82ae874f 0xaba499c2970585 0xf0a49ac1271066)) (q (w 0x248c46b46578cae 0x1adc363866701ce 0x39c3fa49378ae6 0x24ee418842e9273) (w 0xa1c1a8493d855e 0x21b616c886c927f 0x10b24a0c5250991 0x1acc2ea484f909e))) (q (q (w 0x250e079843c8bab 0x18fa4a2c073043d 0x16c4002463f8d66 0x1c410f45b18d86) (w 0x149c26549478526 0x13fc11a494983e2 0x3cc23e844a9297 0x253e372809c929b)) (q (w 0x25462a585491279 0x2724a9c10b0269 0x8624aac3370672 0xa3c43249578596) (w 0x1b5427486f090cb 0x7140dc873e92b3 0xc94191809c92b7 0xfbc1f583b492bb)))) (q (q (q (w 0x23de2ad88f692bf 0x22524b0c463088d 0x225616882cf020e 0x12ca4b1c41d085d) (w 0x15ca214c5530852 0xef2427c41d109e 0x704467496580a6 0x259e14b856109ca)) (q (w 0x25a627585250a81 0x1e221c0c3630701 0xbc24b5c55f0ac2 0xa5c46d496d88ca) (w 0x25c60e0875a92df 0x178a485c55b1215 0x18d404645e38d4a 0x113e1c6844e8c6b))) (q (q (w 0x11224b9c5170a79 0x14f24bac6fb08fa 0x10b24bbc5ad0a4a 0x52c17849798852) (w 0x25f6271857492f7 0x152c2a4893b0561 0x187c36386b70ae6 0xfd429f461f81c2)) (q (w 0xc9c16a493b87d6 0x1c240e0872092ff 0x253e3cd894e9303 0x260e1fa83f7049d) (w 0x199c491c923055d 0x1adc31c86c70c4a 0x118c2cf46258d82 0x261631285748ccf))))))) (q (q (q (q (q (q (w 0x1ad24c3c11105a1 0x1b1435149898d92 0xf0e1e1851d0ca2 0x15d2328c6cb0d59) (w 0x155415846a389d2 0x1cc3d546ad8962 0x263608782d09317 0x9924c7c5550961)) (q (w 0x1b2c31842658172 0x1af440a84b48c63 0x264e1b683a09323 0x81a4cac5170981) (w 0x16d4002499783c2 0xc6631a83188b6b 0x18d600288b30bd9 0x24ba2f1c5e30119))) (q (q (w 0x3e421d48b3871a 0xe34264492f883a 0x266e25184c09333 0x267619385ad06ad) (w 0x166241dc04d1075 0x9b44a54599880e 0xe461b283909297 0xe3a296c4090a59)) (q (w 0xd941c9438f86ca 0x124620384908727 0xdfa246c4070919 0x101c247437f86c6) (w 0x7f602781fc891f 0x7ea0fcc04f03f1 0x9a441341fb809e 0x44e0268112904f)))) (q (q (q (w 0x45208bc04d022d 0x100c20d4115809a 0x1d602580748837 0x99a463c407118d) (w 0x13b44a442678812 0x3fe02280fe9293 0xe1a080c0450201 0x1241c443878092)) (q (w 0xe2e024838a8713 0x18a030c04300c1 0x10c03240638086 0xdde1ad837680cb) (w 0x12121bdc35b06f5 0x100428e448587fe 0xde61ad83788a3b 0x147a209c3fb0825))) (q (q (w 0xd7c213451f8802 0x7a602381e8884f 0x22a2433c2d910cd 0x135c45a48a9853e) (w 0x230e2d488c2916b 0x20ba4a3c4f1128d 0x10c416482f85be 0x217643a885c905b)) (q (w 0xf0a04dc09b111d 0x11449543c38802 0x223e16e889490eb 0x122dfc5bf0009) (w 0x170c01640058b76 0xb62e6802c8b77 0x2322e1c5e10119 0x179404645cd8bba))))) (q (q (q (q (w 0x5ce3008172811b 0x6922eec6030349 0x181c0d245e18c0a 0x97e30c825e834b) (w 0xf9a2f2c65b07cd 0x198c21343e78cb2 0x109e33084268c03 0x13ea230c67908c1)) (q (w 0x1a7427d46038d3e 0x1816357855889f7 0x97a2acc6b10ab1 0x1b2c230425f8d96) (w 0x13ee36584fa88c3 0x1a62303c6ab0c95 0x1aac2f046198d56 0x179635585e48bc3))) (q (q (w 0x19da325c6870c99 0x1b1c2dd464d8d0e 0x177636385dc8b77 0x1812301c6c70c05) (w 0x18e430b46058d8e 0x184631c86108c2f 0x5ca016c6390059 0x18e40d241738c72)) (q (w 0x18e6361867a834b 0x17622e6c6c30b99 0x1b142f445d98d8a 0x18ce36286328bd3) (w 0x16d231ec6c50c79 0x1b1445145b58d8a 0x190e35986428cb3 0x12213c6b3084d)))) (q (q (q (w 0x19fc04640058d4a 0x175e31b85d6811b 0x16fa306c6370c19 0xd8c00c45bf8c6e) (w 0xf1e1e3801886c7 0x621b2c3650031 0x1ef400c43d187a2 0x196e3a780188c6f)) (q (w 0x62330c7330031 0x1f2400c46638f9e 0x19e63e580188cef 0x6233dc7c50031) (w 0x1ea400c467f8ed2 0x1a663c080188d0f 0xf5a00cc7170031 0x341eb4015802a))) (q (q (w 0x5e00b83d6801b 0xe1a1ebc6ed07ad 0xd741c4438786ba 0xe2e1ae838a8713) (w 0xe221c3c3fd070d 0xff41c5438987fa 0xe4620283908717 0xe4a1c7c405071d)) (q (w 0x13c4134393880a 0xd9602883648d3b 0x18da1ebc6f307ad 0x1b6432d46378de2) (w 0x198636a86608cb7 0x19da331c7070cc5 0x1c0c33c46778dfe 0x19ee37d867a8cf3)))))) (q (q (q (q (q (w 0x19fa34fc6f70f81 0x1ba4343467f8dba 0x1a6637086988d0f 0x24ba00cc6d10031) (w 0x25404d46a58ada 0x1aae27488e08137 0x1a7a357c3291019 0x8c400686b1802a)) (q (w 0xf42118c7e1045e 0xa5c15f46b38292 0x1b1614b82c08d87 0xbc2363c4a70ca1) (w 0x51c0e946b38d66 0xa6c14e85b68d97 0x1bc20c80be8ddb 0x18a6403862880df))) (q (q (w 0xd3c145810705a1 0xd3e18d830105b6 0x81a379c567057d 0x21d237bc1d9035e) (w 0x1ac238bc1dd03b2 0x543ca46b1802e 0x1c5c15f4733802e 0xc3c2b3829f1152)) (q (w 0x5400b865a8e2f 0x1d3e1c184488cb7 0x13e404686a70a39 0x164c17682570ed3) (w 0x38415747818afa 0x5400686868f2b 0x3433f47a9802e 0x10ba3dec017002a)))) (q (q (q (w 0x5433b47c18842 0x143c006865a8f8b 0x1e4123465b8eaa 0x65c093407984f6) (w 0x120c421405b80b6 0x140c2c4424788fe 0xc1c28885888f93 0x5fc0c384688f97)) (q (w 0x203617183528f9f 0x2402399c00d0e65 0x10ba413c4e706da 0x130a249c6a50926) (w 0x207c24948958946 0x187431186710bea 0x2252249c0f9083a 0x228e2b581e109b6))) (q (q (w 0x23862e186430711 0x91a44fc565113d 0x195a495c411081a 0x267e236892f88e6) (w 0x10e24d0c36d0965 0x227a4d1c5910cea 0x36c47749a58afa 0x3400a869891df)) (q (w 0x12c24d3c785002e 0x1dbc3de49a9837a 0x17cc40888fe8f7b 0x26ae34984b28be7) (w 0x36c23a85f30d15 0x104c2d9865c8be7 0x128c26d84b08d17 0x186630c8620935b))))) (q (q (q (q (w 0x26be1c185170991 0x48a418c83111dd 0x25c2021c0450086 0x1ebc3d449718372) (w 0xd4c192828a8f53 0x4f4175428b86b2 0xac42ab88f29363 0x1a4c3488835103e)) (q (w 0x3435849b38966 0x26d602981268d63 0x10ba4dbc3130b29 0x16724dcc41f08da) (w 0x26ee19383550a6a 0x1982145c3070515 0x19860068017002a 0x19824dec5170995))) (q (q (w 0x120c4db46618e72 0xd8432849bf8afa 0xffc2c849c186be 0x5a42ca49c38802) (w 0xf841bc416982ce 0x16d4210842f0862 0x27162e685df0c76 0x26de2be8171136d)) (q (w 0x118231ac6350201 0x271e20f846d08fe 0x117620f845d085d 0x15f40b489b70241) (w 0x16bc2d487b8936f 0xd7c1ad84309393 0x11c422e84609397 0x16d222ec41f027e)))) (q (q (q (w 0x1962230c2a5054e 0x129432c49cd8a0a 0x2714218865106e6 0x177c4e580030842) (w 0x164425d83888007 0x107424084390ca2 0x26e433880030202 0x170c32185e30bde)) (q (w 0x177c23086c91386 0x272c2be86c91386 0x215c1ed84a08007 0x4042f6865908e6) (w 0x11864dc89cb018a 0xa9c21785bf125d 0x11841768557054a 0x164c4d282570a36))) (q (q (w 0x15438b80030622 0x64c47c8121024e 0x1a1431888191372 0x10c2be89c30d7e) (w 0x1b2436085cf136e 0x1adc40889cb0d6a 0x173c02d855b0ae6 0xe2ad85730d82)) (q (w 0xbb621783e10861 0x17c0d9837910a9 0x16fc0eb8209040a 0x195c2d9863b1396) (w 0x127a0ebc9b91396 0xde2230c3fb07fe 0x16fc31d82a50d8e 0x10ca2f1c6570b66)))))))) (q (q (q (q (q (q (q (w 0x2722363c3dd07b6 0x12a426140038006 0x270414f877e8e2f 0xe06d80028eff) (w 0x23e610280210411 0xe00185af0e25 0x1ab2497c1b30961 0x1ab628187a10382)) (q (w 0x271618b83150bbd 0xe00185af0f21 0x273e14c81c10561 0x1d824e8c7650f6a) (w 0x273c3ff49d38ac2 0x244447749cf8ef2 0x24463ba8745037a 0x1b724eac2990f29))) (q (q (w 0x101c45b86d911be 0xd6419585350b36 0x1f2c4dd82e3101a 0x1b0441a89cf13a2) (w 0x235a406c5890aee 0xe3417b87f70abe 0x144429284c90eb6 0x1ffc3ec87fd0532)) (q (w 0x139427484df0eea 0x20362c4880d09aa 0x177a2cbc55f0b2d 0x8f40b6865903ae) (w 0x12742a484210a0a 0x23bc488816302be 0x11d40c9805b1372 0x1afc34286110bfe)))) (q (q (q (w 0x1db44e585cf0086 0x6f4480837506e6 0x1adc40888630e8a 0x1b0441a89d50eea) (w 0x20d44e883070aee 0x203417a85770d82 0x157c1c687f683af 0x1ff414c88d71282)) (q (w 0x137c3ba87ff0fb2 0x75c26a84e509d2 0x75e06d880d05ea 0x143c00b800d0f89) (w 0xc443c0423d8fca 0x19642f185df027a 0x1e42aa8553094a 0x270c31888b50962))) (q (q (w 0x6f42ad857d0d92 0x164c12d820480f3 0x178e2be831104f2 0xdd42ef89cd00f1) (w 0x209c48085e306e6 0x218c3088617037a 0x10c36489b71386 0x1adc408845d1396)) (q (w 0x173c02d857d0d6a 0x10e2ad85730d82 0x1e614c89710561 0x1dd43a282fb0085) (w 0x20d42c4851100f2 0x1e62ad85730d82 0xc1c3a280430ee9 0x1e417a89d50eca))))) (q (q (q (q (w 0x156c2b986c1106a 0x1e628787a88087 0x10a2f1c27b0415 0x237c3ba404381b6) (w 0x1e062c485110eb6 0x1e0417a89d50ee9 0x1b0441a804309ca 0x10e0eb855b0ae6)) (q (w 0x16243b180e10d59 0x1b0435b883510c6 0x75e3d084e50aee 0x1d8c41a81c11199) (w 0x1e8427285770d82 0xc02181d705ea 0x75e07382b08087 0x15c23c0c70d0532))) (q (q (w 0x205435b84b10a8e 0x1e043d4c621100e 0x1c8438684e50382 0xab23c0c5890a06) (w 0xbd438682991302 0x1f162bb86c1106a 0x1e043e284e50e41 0xe00180430e22)) (q (w 0x1ec2021c7e10d61 0x237c3b846b18b5e 0x1d5c3f881bd0f52 0x1e062c485030a22) (w 0x221a3d4c47d0b29 0x1b0441a87710532 0x1c743c082f50aee 0x1f1627287f08f03)))) (q (q (q (w 0xc3ce86b10f02 0xc3618682c08007 0x812358c3870985 0x1cba0d7c1af03b2) (w 0x22e43a047818b5e 0x15842ae87430e56 0x1c9c17b88d70ab6 0x38414c872f0f96)) (q (w 0x1cec38487810e52 0x24ba001c0030e5a 0xd6c2164781894e 0xffc24c480d86be) (w 0xc9c168482787f6 0x24be28d85929223 0x24024a0c30f0b25 0x218c40883750386))) (q (q (w 0x24060fa84ca8387 0xaec10449b789d6 0x194c25385b69377 0x27362a984c29397) (w 0xc3614f80f70619 0x8124e7c4a5095d 0x12724e8c25b04aa 0x26a20b8c16502e2)) (q (w 0x13dc32849d5894a 0x275e326862c89ef 0x1b2421c89af0b21 0x16424d7c5650ce2) (w 0x16d24ecc5650902 0x27524edc2a10546 0x7dc45d49d58a0a 0xb6c4ae82cf05a2)))))) (q (q (q (q (q (w 0x21ae06c886a9177 0x15602a80d7024d 0x194a4d9c1c11365 0xac24eec3870c86) (w 0x26cc2aa85531126 0xa4c14148938382 0x26ce0d582348507 0x275e48f89d70d49)) (q (w 0x26ca4efc1c90561 0x10541fc49b384d2 0x16d4320838693c3 0x107421084c313c7) (w 0x17bc07f49e58a92 0xb0c15f800502de 0x270640c89c111aa 0x23ea4f3c1930241))) (q (q (w 0x224a4f4c6c10b9e 0x21bc216489381c2 0x19ca4f5c4af10df 0x10bc21c86739022) (w 0x2407849ed883a 0x120424c40ed81da 0x208614b882081e3 0xa5c07084930f29)) (q (w 0x27be1c1843e8927 0x27c621d854f113d 0x23ea4d6c1c11359 0x155c21d49f381b2) (w 0x16424fac0f9123e 0x15ec42149f78af6 0x27ee20e843893f3 0x27c24fcc57913f1)))) (q (q (q (w 0x18b4315864d0d9a 0x17c62f886c48c57 0x18b607981890269 0xb42326c36d1125) (w 0x263c156489382ee 0x27c61ed8842931f 0x4924fec9db0585 0x26ee2e786111376)) (q (w 0x1a062ca86810939 0x44a4ffc41b0a85 0x7642ed4a01830a 0xa2429e45db83ba) (w 0x281640585749407 0x15542604a07916a 0x127a46dc8db03c2 0x1672052c0a9014a))) (q (q (w 0x2826292859b030e 0x99a1bdc02306f5 0xc9c1a983511126 0x1d24356881c9417) (w 0xbf406c883510c6 0x2c42ba86c10d6e 0x1e8c04e855d09be 0x99c29285290a46)) (q (w 0xc9c2cf879b02f6 0x1cb43b182db0e22 0xbd443c8a0b05b2 0xa341aa42678dca) (w 0x99e17a832704ce 0x1e5c30184f112e5 0xdcc25685bf0cae 0x154c210841f06da))))) (q (q (q (q (w 0x10bc21982230a9e 0x1f2c288846b0496 0x277c43e81ad036e 0x1b0435b88351022) (w 0x1b8c3c987990ae6 0x158417a879d01b6 0x1cb43c88287052e 0x1e9444d86668447)) (q (w 0x105420c87330b4e 0x180e2d2879b0dca 0x1e4444d85230b39 0x1b9420c85a70f4a) (w 0x1e92333c5a50f36 0x199e33388c30b4e 0x1cb433386031115 0x16943e584d509ca))) (q (q (w 0x1ab63d084e30f2e 0x16942c486030a85 0x1d2417e87628c07 0x282432746ad8d5a) (w 0x13943d0464f92d2 0x230e27187a08dc7 0x1ab62b986ad0f21 0x28362d6889b0b39)) (q (w 0x230c3cb83b31109 0x3e43cf85af1116 0xb643bd821d01e6 0xa1c10d82df0e22) (w 0x36409143b389aa 0xb7c02987110766 0x173c26a821b043a 0x1e4414386ad0d82)))) (q (q (q (w 0x149c042881c8767 0x105420c853d0a42 0x1e5c2d785111116 0xecc0e587a109c6) (w 0x1e4426a82f5050e 0x72c17e87488397 0x12ac42b41cb8ec6 0x1c443ce80e110fa)) (q (w 0x16bc148835105be 0xc243d0879105ea 0x7cc3bd87630d86 0x1ad440c81cb03aa) (w 0x1adc40886c1106a 0x135c3d041cb8d5a 0x1b8c39681cb0f46 0x7cc274872c8397))) (q (q (w 0x13544cc84cb0f2e 0x1e7c3bd87a50a4a 0x157c2b0855b0f46 0x132a0e5c1cb0aba) (w 0x14844cc43b38a42 0x1ab60db85b68957 0x1b8e15685550965 0x10c2461c5a91111)) (q (w 0xb744024a0f86da 0x284e23a89369423 0xdda50ac80b0961 0x24922d8c5b10c76) (w 0x2044360883501ce 0x70450bc79d0d6e 0x286e23a879c9433 0x286627285771432))))))) (q (q (q (q (q (q (w 0x222445b83290c9d 0x285c2ba464f9412 0x286c32787a30aba 0x28642d285a70f4a) (w 0x13943c8879b0dca 0xdb42e248898382 0x70427280e7142f 0x183e30785749433)) (q (w 0x28643ce4a1d840a 0x222639688890f2e 0x2866237847f0931 0xac42ab88ef0f39) (w 0x1b0435b88351022 0x11ac2c44a1f81b2 0x1e74258842f0a06 0xac417a85550aae))) (q (q (w 0x20443608835056a 0x2832510c6b710c6 0x16b44b485250832 0x7cc085897e92d3) (w 0x156c3d1879f0f4a 0x1e724bfc55d0abe 0x41c16a4a0d926e 0xa044ae809d05ab)) (q (w 0x22e2511c2df051e 0x1dec3d288b98b56 0x15742b0855b0f46 0x283650d8791141a) (w 0x27024e5c4a51395 0x153c210821903aa 0x20443cb842f00e6 0xdb41ba81ad036e)))) (q (q (q (w 0x243c44686b50d6e 0x11d40e5857310aa 0xbf43a4828701ce 0x1e4416f8119141a) (w 0x1e7414b85611112 0x24143ce49c18ef6 0x15bc50dc6b71022 0x27044bf879709c6)) (q (w 0x25fe3c8888905be 0x150c20c895d06a1 0xa1c2d7851109e2 0xb7c4e0897f144b) (w 0x1d2417a879b0dca 0x22243c88a0d05fa 0x99e2d5826692ff 0xbd43cd86e51449))) (q (q (w 0xbf43a4888905b2 0xb4a4e0c791141a 0x287c2bb4a2583e6 0x28344bf87110396) (w 0x1f2c23584a0943f 0x75426185af0736 0x128c50f81ad0432 0x27043cb8a250f46)) (q (w 0xb6413387a50ab6 0x1e4417e8749050e 0x1a5447180f31112 0x14c35f86850d6a) (w 0x15dc36085cf024e 0x64c06c8a0d0396 0x12720e5c97f0e22 0x88a133c46f08fe))))) (q (q (q (q (w 0x1c440e5877b0b5e 0x283417e874912fe 0x72e44481ff0f22 0x158414b82fd1231) (w 0x138c3bd87490447 0x25dc3cb88790a22 0x1b9427689690a4a 0x169c3d285a50f36)) (q (w 0x1e4444481cb0522 0x246628785428dcb 0x15743cb8a1b0ae9 0x25a637287a309ae) (w 0x199c3a485110c05 0x288431281c505ea 0x15d43ce80e708ea 0x157426b896909e2))) (q (q (w 0x169414886e50f46 0x72e3c888890396 0x152c2aa8a150ae9 0x10c42a984ae8c07) (w 0xa7406782b08ccf 0xc9c1a846e58382 0x39c48748898b5a 0xdc05f889a92d3)) (q (w 0x233a4bfc0070066 0x1caa4e0c2970ac2 0xbec1744a0d8372 0x13bc1c684d0942b) (w 0x23160ba88c489a3 0x1de2423c5af108d 0x1ffc3ee87f5120a 0x39c06c871c9437)))) (q (q (q (w 0x2400981ce943f 0x1936273864c9443 0x4d201ac0350701 0x134a018c1310062) (w 0x5f408a4a278a42 0x28ae03882209453 0xb42516c0730441 0x13f4296410d821a)) (q (w 0x1024203859a945f 0x2574086809c9463 0x28ce2418594821b 0x28d62b389c50bbe) (w 0xca451bc5290b39 0x28ee18d83509473 0xe0251ec26b0469 0xf5423d4a3f87e2))) (q (q (w 0x3260648a289483 0xb4a4e6c9cd0879 0x2902514c04d009e 0x28bc2a04a418796) (w 0x106a522c5431487 0x14f42a083ed0176 0x2926281853c948f 0x292e1698183059d)) (q (w 0x29361b58371101d 0x127a527c4110751 0x43c2284a518822 0x295611484fa94a7) (w 0x240a44ac4d91129 0xc1c49f4a5781b6 0x7bc19682ce927f 0xe3e028838e865b)))))) (q (q (q (q (q (w 0x2776240847f13b9 0x21660f984ef10b1 0xeb622883ad0895 0x28aa52cc31b059d) (w 0x28f41794a5b851e 0x4c00483d50d66 0x110c1db41498292 0x72425943b7888a)) (q (w 0x3e44f3444386e2 0x14c06681328d67 0x10f41d2843101e6 0x1a44338864b103e) (w 0x13641b684b30d12 0xe961c2841d0946 0xe4221ec22d05dd 0x1441c9439180a2))) (q (q (w 0x1cce3cd87328727 0x1d6a3e5c5af0f95 0x13ac2554a3d8a22 0x26e048809a8957) (w 0x271a32dc5110cb5 0x16b451c49c78af6 0x242626c89089473 0x224a435c29910d5)) (q (w 0x28a435c43398672 0x193e2d4864e8d73 0x4322d8c35b0b61 0xffc4ee410d801e) (w 0x91e1ff82469127 0x11724d1c5651345 0x15ac46d445d8b02 0x27762b689f491b7)))) (q (q (q (w 0x200a2edc0470bb5 0xffc49548038ada 0x27d61ad8a4c9257 0x27921d2c5690749) (w 0x3c0a449e58aa6 0x213e2af884e8293 0x2792449c35d1125 0x7143af49e586be)) (q (w 0x39c20e893c949b 0x7544de4a5d88ea 0x297e16d82d0937b 0x298603185d70c8d) (w 0x298e2518a051351 0x29960df81b10b6d 0x2492533c50b134d 0x1adc41a8a699022))) (q (q (w 0x2343534a6b8d82 0x165412e859094db 0x29c6285858894df 0x199a43fc87f0d81) (w 0x135c2b7466786da 0x15041f6853c94e7 0x29de19082ee94eb 0xac206fc0df0385)) (q (w 0x38c3764a798c06 0x1bce18786f28ddb 0x21ea1d3c05d074d 0x25342ca480b9016) (w 0x15542a382be929b 0x20ce419812094f7 0xaf23e2c7c50e75 0x1dda15ec2c50a96))))) (q (q (q (q (w 0x1c82162c7fd0382 0x48253ec7f101c2 0x13943944a7f82de 0xcb404e4a818eea) (w 0x16ac2d04a839496 0x205c4d64a858642 0x3d416149ad8382 0x71448942a38546)) (q (w 0x2a143f685a70aba 0x101c20484d70f5e 0x2a1e2d787ae950b 0x2a162818a850edd) (w 0x244a544c5a91461 0x205c45a491389ae 0x1dbc0e2829905ee 0x13b43f48a850f36))) (q (q (w 0x1ebc14885410fca 0x1d5428184030812 0x16823cdc739150e 0x20944354817864e) (w 0x1e6e288879a950b 0x1322545c1c1040d 0x281a546c4050812 0x2a343f48a078aba)) (q (w 0x15041468755037a 0x140c20184090b4a 0x244a547c7e509ca 0x1fa43f28a918aba) (w 0xa343aa81bd151a 0x140c20184090a82 0x1ebc2d78a8f0fca 0x102440b4a8d8f36)))) (q (q (q (w 0xdb43f04407880e 0x218c27584b50fa6 0x15c448986b70fd2 0x15840de84d50b4e) (w 0xdb44c88574902f 0x2a2440b87ec9323 0x244a40bc7e50f0a 0x1fb42ad81bd0b4e)) (q (w 0x26443f04913880e 0x13ac0de87d30ab6 0x101c3f689130fd2 0xf341e7865b102e) (w 0x14e426a879b0a06 0x1fb229cc7e5151a 0x1fb232dc55b1512 0x1eba3cdc55b1462))) (q (q (w 0x75452c45398a72 0x6e446f8a1d0e66 0xf341e783c50ede 0x1d5413b879b05b6) (w 0x14e4204853f051a 0x1b0441a85af0806 0x1fb21e2c4d50aee 0xf142d285a7080e)) (q (w 0xf362d7853e878b 0x14e42018409051a 0xbd42c443cf8f5e 0x187c203c2b508d6) (w 0x1fb436085a7106a 0x16bc32d8a890aea 0x3841e787550372 0x1dbc3f087af0a72))))))))) (q (q (q (q (q (q (q (q (w 0x13543d783c50e36 0xf3e28c8658878b 0x135410281bd0fc9 0x196e146875504ee) (w 0x1bca38dc4370985 0x184432d46f3853e 0x13542d385710d82 0x134c3f4465b8ac2)) (q (w 0x1fb432d81d503c2 0x10242d7853f1512 0x1ebc29c84050806 0xf321e2c3c50f0a) (w 0x1ebc1e287390522 0xf1629c84030812 0x170a1e6c1e10579 0x14ea202c0630baa))) (q (q (w 0x100c29c83c5150e 0x6e415a43c58812 0x1026079843e8807 0xafa29cc1ab03f1) (w 0x1bb415a45d5853e 0x1bb60e08a788cb7 0x195239cc195093d 0x39c49446558532)) (q (w 0x5640a9849c8eab 0x5662df864682a7 0x204a3b7c0e7085d 0x1204315478585fa) (w 0x1e6e07982d28c57 0xf7624e83dd093d 0xd523d7c0b500e9 0xd1c16842c7858e)))) (q (q (q (w 0xbd43e44347869a 0x1f261be83b4869b 0x1aba04ec3c50139 0xf1443846af878a) (w 0x1f861e288b68fa7 0x223a35cc3c50d71 0xf1444d47e5878a 0xcd61e283348fd3)) (q (w 0x9923f6c3c512a9 0xf144ae4265878a 0xd3e1e2834e902f 0x5200bc3c5002d) (w 0xf140064015878a 0xa2e1e2828a801b 0x22ea141c3c50505 0xf143274871878a))) (q (q (w 0x4361e2810c8c9f 0x25fa447c3c51445 0xf14462489b878a 0x21961e28864916f) (w 0x111a1e2c3c51505 0x25c439348bb9402 0x149426548c592b6 0x75418482cc9227)) (q (w 0x13402782cc92ab 0x25fe505887892bb 0x167424585290139 0x1ee2500c7ed0b3e) (w 0x157c3d94a0b8ab6 0x143c20a853a9447 0x1e628580789463 0x18da541c55d0f6d))))) (q (q (q (q (w 0x13ac4cc4a87802e 0x2a363d58a898a4a 0x15743db87b50c9a 0x1ec4397855f0f66) (w 0x156c3fa464d9416 0x2a4e45c896a951f 0x19e254ac64d1512 0x2a5e00a8017001a)) (q (w 0x1dec02f82f90555 0x21e4190878b0f06 0x3640c985251186 0x1262155c64d0b56) (w 0x22e43c34a998826 0x15842ae864d0fe6 0x13943ec4a8f951e 0x24841584a9b89d2))) (q (q (w 0x152c477866f106a 0x2a3c070855b0a92 0x11d417c893c9243 0x20c641882b0953b) (w 0x20c254aca951241 0x3842a4854b058a 0x158454a82aa858b 0x157454782c51242)) (q (w 0x5400b867a8557 0x230c3a042c5801a 0x158439583270aba 0xaac2ad87430c9a) (w 0x1ffc2718a168557 0x13b4148821b035a 0x21643ee87f501c2 0x7cc3fd8a0b05b2)))) (q (q (q (w 0x156c48588f70abe 0x74410e464d8556 0x29d405b8511001a 0xa4c24385410a7a) (w 0x24042d48a010b36 0xc9c16c82ce9063 0x157c3fc485983e6 0xbe43c849018aba)) (q (w 0x14941d988309243 0xaac0f98a2309da 0x4434348318c9a 0x1df4418800f000e) (w 0x20c62ae87b70ac2 0x230c19082f90ef5 0x193441888591403 0xaaa50bc5610556))) (q (q (w 0x2166418864d10b2 0x3844a8c47512a1 0x158450b88590f0e 0x3c003867890b3) (w 0x2a3e2d5897e942f 0xb644728a1705ea 0x1e340708951064e 0x158441888590fe6)) (q (w 0xaae155864d0aba 0x139e2a384e71341 0x4cc132803b0431 0x2892326c0670062) (w 0xdb4216483185ba 0x152c45548598a92 0x7041b688ab8a8e 0x28a43f687e492a3)))))) (q (q (q (q (q (w 0x7d60fa84ce8fcb 0x201205ec0bd0a79 0x5c33b47ed8506 0x12ca4d0c00d002a) (w 0x204443184310552 0x62154c5490a8e 0x121c2cd4547802a 0x280e2768a02942f)) (q (w 0x27254ac10b112d 0x4b254fc19b0332 0xea42188053019a 0x10c62a4864b103e) (w 0x150a2d1c4870b45 0x122c04e4aa1852a 0x223e0f9888e9547 0x2a9616e81f30599))) (q (q (w 0x15242a58a9d0fe9 0x42c16d88970f4a 0x1c942af87fb1216 0x4c4066855b0556) (w 0xb6c2af87fb0216 0xaac392890b1416 0x12542bb454b8ab6 0x207c21886b710b2)) (q (w 0xdb4273869110c6 0x42c27487ff0382 0x1fd44858a0b05b6 0x1fec2a584530fba) (w 0x156c15587250abe 0x10c451287428863 0x242c0858a0b05b6 0xaac392855f0ff6)))) (q (q (q (w 0x7dc43444318ab6 0x10c43dc82db153e 0x1c9438387fb0216 0x157c2ad82ab1216) (w 0x157c3d98a890863 0x149450b8078892b 0x21642d2846b0b12 0x1a4435b881f0d76)) (q (w 0x1eac1b684e70552 0x10c417a87b1092a 0x704272855f0f66 0xdb454640798f6a) (w 0x10c403c88ab0f62 0x704272855f0f66 0x13a44a840798f6a 0x3400b85468553))) (q (q (w 0xb6c4ae8a8e892b 0x22e438744e7864e 0x10c445c80788a8f 0xbd42738a008a97) (w 0x1e2c154878689cf 0x2a4c2a58a890f06 0x1584155854709ce 0x1c4a03cc0790862)) (q (w 0xaa621882ab1172 0x42c41880790e5d 0x10c445c82a91446 0x285c533853c8553) (w 0x16a4504828314ea 0x139e370852509da 0x1caa2a3caa30b3d 0x1584154896b09ce))))) (q (q (q (q (w 0x2a0c03cc0790862 0xaa41938a5e8553 0xaac391810b11ee 0x24042ae85610f1a) (w 0xf41dc407980f2 0x25e447f42a98066 0xaae1b688631022 0x34c07281b30b6d)) (q (w 0x11d440889030556 0x139e32d82ac8863 0x27ea2a5c3fd11c1 0x34446b465b8902) (w 0x7043da46bb853a 0x11d407389250e0f 0x204436088350f62 0x1cbc3b285730d6e))) (q (q (w 0x21a63dc88598b4e 0xb3a44bc19514a1 0x22ae0f9889f0612 0x1ed2470c1cb0f41) (w 0x19b2480c7ab09c6 0x7cc46e466d89c6 0x1e6c21d490b85ba 0x19c436488ab0a9e)) (q (w 0x1e6e3d9848103e6 0x22ae23a80e712c5 0x1ecc3cd86650f62 0x1d943dc85a71216) (w 0x165a434c86905ba 0x13942b7490b8902 0xbbc13481fa92a3 0x6ac17741fb85ae)))) (q (q (q (w 0x143c3de496b85ae 0x114024843e92f3 0x7ee4b581fa93f7 0x1eac4b5c9050f69) (w 0x1adc40884530f62 0x28063dc85a70ae6 0x1ec44b4c47512d1 0x1edc26f8a010f66)) (q (w 0x280643487650e5e 0xd7c3e184810871 0x29410547c386ba 0x201c40889229413) (w 0x282e20684989247 0x128c1b6886f0965 0x153c3d4845090df 0x1ea423a876e8f53))) (q (q (w 0x1dbe43484530722 0x20443b7830911e9 0x15bc35a86b70d92 0x280422987ab09ba) (w 0x1ec42d388690f6e 0x15bc26b87b48edf 0x10bc40886b71403 0x169c23a80e7083a)) (q (w 0x25542614a178f66 0x10e42a785530b2a 0x1ec24aac6710d2a 0x1edc3b78a17942e) (w 0x28023b7c76510d2 0x1ecc2cb86710d6a 0x1dbc079810b0f62 0x1dbe2d388690f6e))))))) (q (q (q (q (q (q (w 0x42c229839108a1 0x1dbc23e84810f66 0x1a1435f476f90d2 0x2106420857290d3) (w 0x1ee24aac6c912a9 0xc140fd476f8ede 0x2be057849e83f7 0x10ea1f1c3e30b61)) (q (w 0x2d435c45b18902 0x280608581330262 0x2552511c0a50411 0x15bc35a86710812) (w 0x220432683648813 0x42c483890d154a 0x15ba326c1f305ba 0x11d426b849d10d2))) (q (q (w 0x112c3d887b508fa 0xe4403981350312 0xb743b7810b120e 0xe1420449078f6e) (w 0x18b424e440989ba 0x19a433886830b2e 0x18b623a88ab0cca 0x21643db8907142d)) (q (w 0x1ec2334c7650b4e 0x15bc48080730c5a 0x1ecc240879b0d6a 0x1d942d386690c9a) (w 0x216416e876f0dd2 0x19360e282b48c5b 0x1ee21d2c3a50ffd 0xdb443d462d8c5a)))) (q (q (q (w 0x23c41b6880a8cd3 0x18142c684c08d07 0x1d6c1b687508b1b 0xb0407d85da8edf) (w 0x24ac1d0479b857e 0x2ae05580ae9017 0xaf2057c1590711 0x204a0acc045008e)) (q (w 0x20444b5485981ce 0x1eac3d885730d6e 0x1e6a483c5a70eca 0x10bc0148195031a) (w 0x1074427849d115a 0x241c22987b30902 0x11d43be87a70f5a 0x204435a86c91032))) (q (q (w 0x15cc35f86850d6e 0x1e6e2d3862d0f62 0x1ed2495c42114c9 0x10ba218c5c30862) (w 0x249607389251256 0x1eb425084110861 0x1adc23a86e70f4e 0x1ec42b986bf0d0a)) (q (w 0x654218492b89d2 0x1e9c3d684e91256 0x1ec42b986b70dce 0x1e6c18a83170b4e) (w 0x1642218c62d0efa 0x27142a589c7079e 0xf6c0ca814f13f2 0x196c24e8499085e))))) (q (q (q (q (w 0x1ecc240841d109e 0xc5421887ab08a6 0x1e9c3d6879b062e 0x19c423a877d0dce) (w 0x1adc40886b50d92 0x1ec42b986bf0d0a 0x53e39785a70c5a 0x15442c9851709a5)) (q (w 0x3cc15e82c103aa 0x18a15ec38d089e 0xaf21e7c20911f2 0xeea15ec6c91032) (w 0x1bca218c85d007a 0x7844cd479b83c2 0x10b40ee89f0909f 0x15ec15f8195031a))) (q (q (w 0x127424c854f0af2 0x63623a8595115a 0x29ec079874f0985 0x1d3e0f084df079a) (w 0x1d3c3db82bd120d 0x63423e84810f66 0x1df437387a70f5a 0x1ad436486951032)) (q (w 0x1afc34286b71022 0x1ec42d3862d0ae6 0x170c4928764831b 0x1e9c3d6849d032a) (w 0x204436088350dce 0x15cc35f86850d6e 0xc5c3d884750b4e 0x18b43be818d062a)))) (q (q (q (w 0x1284051815c857b 0x170c21081950282 0x39c492842f0bf6 0x11fc3b280a388ea) (w 0xc3c18b8315057a 0x17fc4088685031a 0x1b0435b86bf106a 0x1df439787b10ae6)) (q (w 0x169c3d687a70dce 0x10a0a7c14f0c5a 0x3543e0418d8a16 0x107421080fe857b) (w 0x1aa420785c08bf7 0x1b121e1c51d0786 0x1d3e40c86c9129a 0x284a316c62d0ef9))) (q (q (w 0x15123e0c5a705fa 0x267a1ffc40107fe 0x2240b88a350af2 0x16d42f780ff0116) (w 0x1562002c5bf000a 0x138c2b74089903e 0xa5c0cf81d68117 0x215c015800481ff)) (q (w 0x11d407382bd10fa 0x1e9c3d6811901fe 0x1b0441a86c90dce 0x1afc34286b71022) (w 0x1ad440c86c50d86 0x204445585a70ae6 0x3fe2d385730d6e 0x13ea0ebc4d71235)))))) (q (q (q (q (q (w 0x182411581e90a32 0x16d416186570c26 0x12b400285bf0b6e 0x154c3da81b706e6) (w 0x26e4217802b0a9e 0x39c15e887d10ae 0x7fc08c87c108ea 0x1b9c3d387ad029e)) (q (w 0x1ad43648819052e 0x1adc40886c1106a 0x169c2b986bf0d0a 0x18b407f830f062a) (w 0x15cc35b88111156 0x163d887650b4e 0x1ee202ec05d0bb5 0x23cc38a4005800a))) (q (q (w 0x3fe1af835b0f7e 0x53e2bd847f0b29 0x8ae2da85d300c9 0x10ca1afc80714d1) (w 0x14c10e44fb86e6 0x109e21386508ab3 0x197a092c0a50249 0xe7420980650bae)) (q (w 0x128409380a90d8e 0x18260c985d78866 0x1adc309c5a70ae5 0x1c4c070847506be) (w 0x1302316c0050f62 0x1c1c316425984b2 0x10cc01586088d8b 0x1afc34286c10b9e)))) (q (q (q (w 0x11d407086b71022 0x169c31687130d8a 0x18263d880050c26 0x1704123865f1531) (w 0x49c01185d6848f 0x13741c5461390ae 0x20721d1c3a30752 0x260c1fb893b04da)) (q (w 0x18b6276852c84db 0x164a32fc6751159 0x206436486f3137a 0x117c21081408ceb) (w 0x128c26d89a888bf 0x26cc1ea897a8d8b 0xd741b084be8d8f 0x1a54493889486bb))) (q (q (w 0x4de03681368e0f 0x13c41418a2b0139 0x1f040f7821a8f83 0x26aa40ec4f10506) (w 0x1ec0e38057005a 0x15e02f8208805b 0x68e17381a303d1 0x225600a800d150d)) (q (w 0x1c1a3cac2970f29 0x19941c286711286 0xb02383c41d10b6 0x44404e485b93b6) (w 0xa741574111809a 0x14e6134853891e7 0x2a52361c0790d85 0x1242a5490785b6))))) (q (q (q (q (w 0x22fe2d388be8a97 0x1f92459c4531165 0x159432d47e585ba 0x213e26d884e8cb7) (w 0x233a46bc07911ad 0x1e42f848cf80f2 0xf1651483c48be3 0x1aea1b0c3611395)) (q (w 0x1e449b46bb80f2 0x249e26d8a629237 0xf0a2a4c5490f51 0xdc401643c38802) (w 0xdc64068924805b 0x91a3a7c0790e9d 0xfb42c44247904e 0x13bc45943ed87d6))) (q (q (w 0x213e2b5884e8f53 0x2642459c55d124d 0x1364437492589c6 0xb606b802c89b3) (w 0x5b40b588ad0581 0x1bca437c6c91032 0x68e14f857d0346 0x5940b485510581)) (q (w 0x1e4c2be877e82cb 0x147430686a88eff 0x164c12d84f90346 0x18c436486f3115e) (w 0x130a0d1c29f1032 0x1f62306c049008e 0x25ba354c4dd09ae 0x172314c8210c52)))) (q (q (q (w 0xf41b1405d80b2 0x13c414188988f27 0x182603c8608924f 0x11a233ac5670ce9) (w 0x2772495c4511076 0x18ae315891f0cbe 0x4ec24188ad1429 0x314090465f8afa)) (q (w 0x120431540c5819e 0x79443a462b81f2 0x247e15f82c103ce 0x6600780070031) (w 0x1dca49bc4f10a81 0x2fa4a1c777071a 0x89c457494d80e2 0xd842594955854a))) (q (q (w 0x25ee27f89b292d7 0x21124c8c5610ae5 0xa0c4a6484588ce 0x267e07c8832929b) (w 0x57a4d5c16714fd 0x11d4487415f88ea 0x180c46749bd81b6 0x27c614c893c9397)) (q (w 0x15cc4c880790ec1 0x285603883b89427 0x97a50bc50b0479 0xa643bd425f844a) (w 0x11cc27d4a25852e 0x99405a821e89f7 0x28ae20c88e69453 0x28da41ec83d0ae9)))))))) (q (q (q (q (q (q (q (w 0x17c251ac09d066a 0x114437d4a5181f2 0x25aa533c05114c7 0x10ae239846d0856) (w 0x1ab2115c1b70455 0x267c409446d8392 0x1ab6419881288e7 0x147e2008a6d0a3d)) (q (w 0x1e82419ca9f0009 0x135c33b496b90f6 0x10ac15546798cf2 0x1adc06a80e910c6) (w 0xdb427185750b8a 0x138c46740e980f2 0x151412989f88857 0x3f42a5499f8b22))) (q (q (w 0x2ba534c43b0872 0x10742cb843901f6 0x29b640482b4815f 0xc4417382570b25) (w 0xc4606d86b284af 0xab2347c4d70d1d 0x29d614c81c505ee 0x1c3414c81b9119d)) (q (w 0x1c2417a83070e16 0xba40b6859494f7 0xc7421e416d8626 0x10f6240843e863b) (w 0x1ee22cac4190a81 0x21cc15946098c12 0x167c0c082f090e7 0x15a19ac335146a)))) (q (q (q (w 0x13942ba405789c2 0x13944128928946b 0x12ca541c56114ff 0x214c11044b387c6) (w 0x2502543c1ad038a 0x157c3b949418afa 0x28941564a8980f2 0xd440cd87d2951b)) (q (w 0x4142264a9386b2 0xa642be8650820b 0xfcc1c04a9580f2 0x121c00240398072) (w 0x23ca002c079088e 0x148429e40cf819e 0x14c42cf43f389d6 0x144c54b84870b46))) (q (q (w 0xc4c32f450d8a1a 0xd4c19288648627 0x11d448e451386b2 0x264049819c8a63) (w 0x121418a892e8133 0x18ec31c85cd0b66 0x3dc01183db06f2 0x1274298839d0152)) (q (w 0x48442b89b9125a 0x173c4088685024e 0x1b0435b86bf0d92 0x158406d85730d6a) (w 0x62c090437988ea 0x15f4313418b81ee 0xee409583b4873b 0x14c62d787b687b7))))) (q (q (q (q (w 0x28ea2d1c2f90f45 0x24143f945b38606 0x15bc35b88110c4f 0x138c3bb80790b4e) (w 0x1f9231cc7fd0fb6 0x74231dc5ad1192 0xd5a124c249006e 0x219c54f865f8b5e)) (q (w 0xb64148807309e2 0x200431c87030f6e 0x189a31cc7b70c76 0x3341598623103e) (w 0x2a1c10f82cb025a 0x20cc16c82910ffa 0x1b403c83270646 0xbe414c8703102e))) (q (q (w 0x1edc31c831b0f46 0x1da42c946278eee 0x1b24173825702da 0x169c2b786b50c62) (w 0x1f9c380862709aa 0x205c04f830900f2 0x1ddc17c82990e06 0x200418d87a30afa)) (q (w 0x5b63db8639064e 0x92612485af06b1 0x13c452d806f124e 0x20cc036816d0fb6) (w 0xc9c40b8323064a 0x1ddc03c87030c72 0x1be3db82d90522 0x296c14882491299)))) (q (q (q (w 0xc94493841909e2 0xb64381881700e2 0x28bc515416d8f6e 0x5b41a382498a82) (w 0xc8c4a384190596 0xb641488703102e 0x9220b6c4f10f6e 0x92620c809309e2)) (q (w 0xa641a3c5a711ad 0xbd418187a301b2 0x162c0b6853106a2 0x1edc16c82910eee) (w 0xe4a0b6c06f0e46 0xf415483bf0882 0x7442cf80710832 0x16b4278893f033a))) (q (q (w 0xce44728703103a 0x2004148899d064e 0x1edc16c806f02da 0x21ac2d987a282db) (w 0x13542ba86c1106a 0xb64148877700f2 0xaa603787230f6e 0xbd427186030855)) (q (w 0x140c27e852d1112 0x2d405d8a870a86 0x2643ed82d90eee 0x15063db8291148e) (w 0x14b41e584fd13fd 0x291c2a0809d0672 0x1ff438180990552 0x5b43db82d90522)))))) (q (q (q (q (q (w 0x2a1c215406f80de 0xa442a18099816e 0x1c0c40b87db05b2 0x1edc18d87a30532) (w 0x2643ed43398eee 0x1e8c14c8703102e 0xd6417a87770636 0xb64148806f06ae)) (q (w 0x290c3fe816d0f6e 0x26740b687fd0672 0xd6417a83570646 0x1edc16c829100de) (w 0x1be3db85af0552 0x235a04cc30f0345 0x86a0b6c77701b2 0xab42b881ad09aa))) (q (q (w 0x15f404c861d0d6a 0x2a7c3f4826f1002 0xd441ac87a30336 0x7fc03c87031526) (w 0x26616f8777052e 0x29d440386b70ae5 0xc0c18387a30eba 0x1e40b687230132)) (q (w 0xa5c3db82910ffa 0x1bc3c687770a62 0xd5c51b8a9e8133 0x169c40087030d5e) (w 0xa4429882df0132 0x135446c416d8f6e 0x29d440386b702da 0xc0c18387a30eba)))) (q (q (q (w 0x1e343bb87fd0f6e 0x66c3f4416d80de 0xb7c0b6835106b2 0x14c43db82910e06) (w 0x5b604c85a71002 0x15d40ea84d51451 0x201c40c86b70d86 0x1fa406c88130c3a)) (q (w 0x1c0c1a883590612 0x14c43db829100f2 0x2004037878d0eee 0x5b439180990b4e) (w 0x135448c8a968347 0x167c2918575090e 0x1fe4403859d0d6e 0x2ec06c84731026))) (q (q (w 0x1ddc3db829100f2 0x169c400806f0f1a 0x5b439185310132 0x5ec2cf42a98312) (w 0x1edc1a282a9033a 0x14c404c85a71002 0x21a0cec1a302da 0x253444d888b0a1e)) (q (w 0x1f6c10e84191456 0x15d44be81d509aa 0x14c40c86b70d86 0x21ac49a861d100e) (w 0x1fa43d180d90326 0xd5418483210656 0x1ff403c8703033a 0x14c414b87b70522))))) (q (q (q (q (w 0x2004037878d0eee 0x5b439180990b4e 0x6c112882c833b 0x143c03b8087048a) (w 0x1064515894d0a06 0x1de0ff809f0122 0xaa20d1c7e90a8d 0x28e40d180770682)) (q (w 0x1fe407b86150fb6 0x1ab449a86210856 0x64c43581c508e6 0xc1c3d1875d01b2) (w 0x5b4391819d0606 0x1c0c04c85a71002 0x1edc14887fd0fce 0x1ddc037878d052e))) (q (q (w 0xb7c54940778a62 0x204452b87f28133 0x1ff427188d90d6e 0x264391806f0f1a) (w 0xa44298807705ea 0x1ddc2d187030f6e 0xbe43bb406f80ee 0xcd4296416d80ee)) (q (w 0x2904515853d063a 0xbf43ae87cb0a22 0x1f6c278816d0f46 0x14c403b82f500de) (w 0x1edc3bb87030522 0x8d4286825080df 0x211424680131442 0x167c05884ff08ce)))) (q (q (q (w 0xbc404d8a390b3a 0xd54381833514ee 0x1de03787b70642 0x169c44680e70fe5) (w 0x1edc16d878d09ca 0x1ff403787410382 0x11d430f416d8eee 0x5b439187f30b4e)) (q (w 0x1ff403787410382 0x1adc51a416d8eee 0xa5c06c82b1100e 0x28ec549878d0e46) (w 0x1c0c03b880102da 0x1d040e087b700f2 0x1de3bb87fd00de 0xb4406c8a7f0f19))) (q (q (w 0xd4c54f81770e46 0x1ff4037874100f2 0x1c0c3f0831f050a 0x20020cec7770f6e) (w 0xa540ce816d066a 0xc0c3db870300ee 0x139446740778f6e 0x1e8c14c82f902db)) (q (w 0x1bc3a081c100ee 0x1edc2d787770ffa 0x1de2d5887880df 0xbba0cec45312a5) (w 0x17f454f42258636 0xd32154c307069e 0xd7c53c88cd08d6 0x15d436086b7106a))))))) (q (q (q (q (q (q (w 0x2114178431f89ca 0x252c17743358026 0xcd62ce859f066a 0x2a4c1a9828f0fa5) (w 0x1a1a147c2df0606 0x3c4a782d70636 0x13c0088007009a 0x1b8404b8095011e)) (q (w 0x6426f8a848673 0x1e416c82db0daa 0x22e436e895d00de 0x169c3748663064e) (w 0x1b840088007001e 0x39c46b434d8672 0x4400780070d3e 0xd3436e83390532))) (q (q (w 0xce619c86dd05f2 0x1a144b189750939 0x13435b86bf1022 0x11d434f434d80a2) (w 0xd3e008800f000e 0x6241a780e70699 0x1c34f86dd1322 0xd3619c8011001e)) (q (w 0x1341a680ef025d 0x4be003800f0096 0x1b042e786b30671 0x144026844c869b) (w 0x212c07086dc869f 0xd3404b8095011e 0x1bec19c85610ae6 0x440978019069e)))) (q (q (q (w 0x37606e89de825f 0x115a092c1970249 0x8721a6c12f086a 0x13c02584f10522) (w 0x440c98018869f 0x13f6148821888e7 0x299a27fc05f132d 0x2a0c115450d809a)) (q (w 0x143423e80a50dfe 0x1afc34286eb0082 0x21f4010812101ea 0x173c498883501c2) (w 0xce42b085730d82 0x1a7c22c83950dba 0x4bc003800f08e6 0x661a680110032))) (q (q (w 0x81a020c2df09f9 0x298a115ca1d014e 0x136028804d083a 0x114c37889050dfd) (w 0x204436e88ab0df6 0xce42b085730d6e 0x1c34f8019025e 0x10200cc011001e)) (q (w 0x259a020c04f0096 0x1bfc3e586d905fa 0x1bc2097c3390dba 0x4bc36a834f12fa) (w 0xbf441488070d6e 0x1b7436c81d1052e 0x4419c85610f96 0x1a1c097c6ff000e))))) (q (q (q (q (w 0x7460088007001e 0x270426a84cf0cf1 0x1b7437f82fd038a 0x4419c8051009e) (w 0x2562027c007001e 0x13541dc85430522 0x642d280510096 0xa3402786d88097)) (q (w 0x13e00c85a50a86 0x20d436e87550dfd 0xce42b085750d82 0x1b440d6804080a3) (w 0x215435b80db0556 0xdb419c85610aea 0x1b5427886ff0de2 0xfd4025804f00a2))) (q (q (w 0x1a7c23583eb07de 0x44007800703a2 0xbe442f894e8083 0xa5c073893d05ea) (w 0xce404b808f0dba 0x13404a88cb08d6 0x118c00c85a70cc6 0x3c00381d10d3e)) (q (w 0x1ba402083d70022 0x3e0e289c0800f 0x1ba40978a41000d 0x46402806e800f) (w 0xe4a00cc4b70721 0x14940374041896e 0x136264806e8097 0x1ba027c4cf00dd)))) (q (q (q (w 0x133403740518996 0x256269806e811f 0x1a7204bc4b703f9 0x13ac037412f896e) (w 0x7f625b84f283a3 0x1ba19cc4ef00dd 0x7cc037434d89da 0xd3e290806e83e7)) (q (w 0x1ba1c8c52b00dd 0xe3403743938a4e 0x7b60f6806e871b 0x1ba1ebc4c700dd) (w 0x7dc03741f183e2 0xfae442806e83ef 0x1ba1fac94900dd 0x25dc0374473936e))) (q (q (w 0x1326438806e898f 0x1ba265c9af00dd 0x230c03744cd8c9e 0xece1d9806e899f) (w 0x1ba255c4ab00dd 0x289c03744d39332 0x1346268806e89d7 0x1ba276c8a500dd)) (q (w 0x20c4037444f889e 0x13ce3d4806e89df 0x23da0fac1f500dd 0x1fb403744fd896e) (w 0x1486501806e8a1b 0x7ea292c88f00dd 0x12dc52241fb896e 0x14ae45e806e8a4f)))))) (q (q (q (q (q (w 0x1ba296ca1100dd 0x245403745318cea 0x151e489806e8a83 0x922037c3f300dd) (w 0x22ec2264249896e 0xd340f9804e87e7 0x13c420c8a14896f 0x17f606c89e68b47)) (q (w 0x5a624181690939 0x100a30ac0450c69 0xe1c38b440385fa 0x18d60de89248c4f) (w 0x27231cc26303f1 0x1c3e9409d800e 0x198e00388c68c9f 0x99233ac0070fc1))) (q (q (w 0x1c40b4265800e 0xf1e00383c68cf3 0x21da1e9c00707a5 0x1c1e8469d800e) (w 0xd8e003836287a3 0xa0a145c0070515 0x1c2644283800e 0x133600384cc8993)) (q (w 0x2192356c007116d 0x1c4bf46af800e 0x1436003850c8d67 0x1492368c007153d) (w 0x1c5474525800e 0x1b66003881c8dab 0x2a4a36ec0070f81 0x1c3c946e1800e)))) (q (q (q (w 0x1bae00388328dd3 0x2620d1c0070345 0x1c1544099800e 0xa3e003828e8553) (w 0x1012003c0070a25 0x234c5458253014e 0x1e4161896f02de 0x272202c1e1052e)) (q (w 0xd4c13181770172 0x98e18d8a3b0173 0x144e33886951399 0x1bc610d81f10139) (w 0x272159c2f90565 0x11ac3e546fb820e 0xd6414a86788dff 0x1c0e16d870186a6))) (q (q (w 0x18ea326c2fd0c99 0x19e41ab463b864e 0x150403686788e2f 0x1d0618180988e47) (w 0x1c0c1a883230da1 0x1d7613086ac8eab 0xd523b4c64f05e1 0x44e089818302ee)) (q (w 0x20d435b840706bd 0xbe415644078d82 0x64443a47778532 0x4d2091c1270246) (w 0xd3c29e41918da2 0xd342d782910a16 0x14061a785008f1b 0x74c1a982810d59))))) (q (q (q (q (w 0xb6418185b30636 0x1ab61c681048b67 0x1d543c9c1990ce9 0x1e8e025859c8eab) (w 0x15023d4c2df1289 0x7cc16c89470cf2 0x1b1e36382248f6f 0xcd209bc19b026d)) (q (w 0x8e412643358b5a 0x9362788a2c8473 0x68a138c271012d 0x1c8c00845ad9472) (w 0x7bc474886c8e47 0xe6445147c18da2 0x1574347839991a2 0x1f6e14c88ce8fa7))) (q (q (w 0xc623f0c9ab1465 0x120444f80a514de 0xa6c01087e10c2a 0x49c15a88130aa2) (w 0x21ac06c819311ae 0x1b242d380790bfa 0x1afc34285cf0d6a 0x22fc3608835019e)) (q (w 0xc661878530819f 0x10061fe8401097d 0x100225fc0790ae9 0xa443d44401907a) (w 0x1f8c26b84008a63 0x128c3f1440180f2 0x55415744018802 0x1864427415582ae)))) (q (q (q (w 0x1afc35146199042 0x1f8a3d4c0790c96 0x1ea41d087df06da 0xfee27483fb07fa) (w 0x1e642888a750ea5 0x133c1488321098e 0x20d4200834d0f5a 0xfec39b84bf0d82)) (q (w 0xff63f184e30fd6 0x6241aa83030f31 0x11842d7857d0612 0x1b2434289c307fe) (w 0x15cc2d386b50d7e 0x162c2d386090522 0xfec39b807907fa 0xff61c6804e87f7))) (q (q (w 0xc0c2d782910131 0x169c26687ea8133 0x118603c857287ff 0xfec3e883ff0f59) (w 0x21a441343ff8802 0x1e41ff84750ae6 0x10062d4860887ff 0x1002267c34f1181)) (q (w 0x24c37544018b5e 0x1e16c80068b53 0x25021cec5670739 0x114c35646098ace) (w 0x4de16f81368d5b 0x10f2298c4f10a61 0xb6c3aa443d8aca 0xcd619083348acb)))))))))) (q (q (q (q (w 0x1f02375c2df0e45 0x159c437472385be 0x18ae2b6862a8e6f 0x592270c4e109fd) (w 0xfec074416582ce 0x59e2be825681d3 0x102212bc56d14d1 0x15a438343fb8ac6)) (q (w 0x13fe2b5891e8813 0xde2057c56d015d 0xffc3ef43798326 0xfa400643ff8eda) (w 0xd421f4c3bd0776 0x159438145638522 0x36c4f485748acb 0x156c48b879a8ad3))) (q (q (w 0x15b620083508ad7 0x1c0e070887f0ae9 0x21d2383c3ff1059 0xffc2e1475387fe) (w 0x194e1ff86528b87 0x2322e6c3ff0b99 0xffc2ef408d87fe 0x17061ff85c08bbf)) (q (w 0x196232bc3ff0cad 0xffc2de465987fe 0x1d561ff88428b7b 0x176a3b6c3ff1389) (w 0xffc4fa45db87fe 0x28e1ff80a28f33 0x27e21b0c3ff06c1 0xffc02e479b87fe)))) (q (q (q (w 0x13fe1ff84fe80bb 0x1a2a3d4c3ff101d 0xffc4cf468b87fe 0xde61ff83788f5b) (w 0x48a202c3ff0809 0xffc067412387fe 0xffe31f8652819f 0x13943ff463f86ee)) (q (w 0x140c4d487fe8f83 0x1adc203855510c6 0x6e403c85750e06 0x1c0e3bc87c101c2) (w 0x3840e084070ae9 0x1ffc272877900f2 0x2724381875f0a22 0xf7e1ef85088e07))) (q (q (w 0x872284c467091d 0x9ac04e47d180e2 0x9e413d875284d7 0x138402b86f70376) (w 0x236202fc1e100be 0x20f442747df89be 0x1fc426f855d0a2e 0x1f8e23d8a708fc3)) (w 0x7e58606 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117405154332609020032),(2,66196658585723574263423029),(3,9445602263833748250784),(6,128657491853445),(7,3837377663882991411245),(8,6789226074625289551974),(10,128657491853459),(11,128657491853475),(12,13423403111),(22,31435797993676146548613125),(24,7969822190145161576581),(26,13691822217),(28,1613965),(32,14362927207),(33,128657491853396),(37,17114718310),(38,130857454583910),(39,127556637737062),(40,130857454321766),(42,1261030437799796741),(43,89464311009550906924777497),(45,1261030437329993745),(46,180759195041015678651917811721),(47,49183545469678380495379195807093956631),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(55,9445795944457456451686),(58,756688309946753156),(59,140203706032311),(60,974901),(68,12581228962302216781874),(69,1693423836555157577),(70,1823983139865886726),(71,1071984267951915110),(74,130855172620390),(75,819750800901554279),(76,106115422822553),(77,103366643687583),(78,11678236816),(81,263428731430819271829364433377888330888913589213839366),(82,1585337443886964745),(85,1585337443887226897),(87,465523227511552005697698957750849952071684),(92,633883637795520632512555835543),(94,9445804952208547651729),(98,10330415389651597729811),(100,117658147291287),(103,4685770265286538371078),(110,11363649242107861999621),(111,126034354072502717410123781),(116,3726625148993387397126),(118,1245333),(120,12987084358468990853200),(127,186927177818165),(128,10256777044239291965458),(130,972895730300821651),(134,7121271975400315183248),(136,968374536876777616),(137,633883637721706630220229042322),(138,963857191877664914),(139,963870386419851410),(145,5679238113732080662193582043627524),(146,106395802879281075750879249),(151,100067035111527),(155,7969862727489610219665),(164,986391685037916307),(167,14093889002893308813374),(169,1585337443887325205),(170,1387159816077983777),(172,170428463505415),(175,10478133472822848339988),(178,945879886487989168681169199135),(179,7748657933629921552881087796363311),(180,945892580209095124490755211295),(182,3726512548007385571364),(184,1585337443752861719),(185,130869688240410236721250326),(197,1261038134314082324),(198,130306759295060),(200,65289115531160426537730184),(206,64987179224166896868991112),(209,9445881501854723326096),(210,130869835760325128897200163),(215,89464347821974261319671843),(225,126034354072502717410082821),(229,102261359853621),(230,11544101029),(232,15638012006),(233,869298094726373530),(235,13208400242012121243718),(244,10847144907794660253730),(246,92919941062758),(248,96218610196582),(249,100616656707686),(250,1044943977483362406),(251,100617059360870),(252,819750800968704162),(253,57430876338232304010969191),(254,128106527785063),(273,468429890275156013),(274,869298094726373546),(277,89464864551480858167771153),(280,8043699253277296517204),(284,584378427566128469632441680012),(286,130307833151588),(291,3925105400616897789711045698909050197084602374),(292,77380624306646005100716135),(294,7416419876731041906841),(299,6936836652629852366313405983080464),(300,886400735498763035597200678959),(303,1022571720197425513278413840422),(305,633883637721729152618492911767),(306,12819243169),(307,1585337446102163488),(309,105014837362832),(310,5192881236963685159697925245632685),(312,1076460377708183655),(321,11879653534),(325,9445602261634725028000),(327,9445602263283052839065),(337,11437512780695071825939),(340,869297544702042265),(341,126034354072506568654004260),(345,11363460090923512528916),(350,1531274456545533971),(354,1053962173935091798),(355,633883637721720144869012594848),(362,7010591510957521100953),(374,1531270608053706772),(390,11437512782895235981337),(392,1261055730124251161),(393,115464000905005951034433567),(396,1022608594870200262658185715767),(398,869298094726308013),(399,5192589042912612108750612462772244),(406,842274297670394025),(410,1148524020469555372),(412,128106594902118),(419,571990141582065684),(422,15637749862),(423,16040943718),(430,13208400242012188368963),(431,15384998935372285378580),(432,30529029805961730265759748),(433,108312768168068),(434,109412279795844),(440,983027161250867909053357826054),(443,11953868503918762827780),(444,316942876375770539037487734790),(445,11953940565911115702281),(447,13691846853),(448,13691822212),(451,179226167279687),(452,179227241021511),(453,179227241136199),(454,118210990497894),(455,14362935495),(456,140203772993638),(457,16040452198),(460,7261835529744121383076156460572708),(462,14093889002891697938487),(465,99143944872889204272037896),(466,42207370322253648244171072669875773476),(467,12101532526851584761873),(470,1049460773398061206),(473,129208186880102),(475,67405547480326508163293320),(481,2251609940124593096610591969361926),(482,6899911046515465175184),(483,112710814679172),(486,11437445230550092947478),(487,6004246906456364983595830488530960),(488,120407396073604),(489,129203489095812),(491,131404995551334),(493,70125372288515545213903001),(494,1585337443887456288),(495,1639370194860777516),(497,269896318663066720822047588356),(499,126941195970631135958433804),(500,579426064126848921316006887557),(501,972895730502123622),(502,140751515787452),(505,7969961822626277163154),(506,11745435750),(509,455617247536205807101099565129),(510,1044953324540182630),(511,1463728159052103746),(512,2105397),(513,1387137825308483604),(514,28319894875150207070679122471971175489453024133124),(515,113950704294540783867166740),(516,455617246613751501028613234708),(521,1513254010118275088),(525,114912656949392),(531,68629447701101968165095974879946489874),(532,107598235323379625314517013),(533,3726571098651033485348),(536,8560262138234951475336),(542,1540300897388118038),(545,107598235323386771469148165),(551,8191327264457543041126),(558,15238541878790879404052),(559,10404346509174138716187),(560,25233981493),(566,119989614136321549866778630),(569,1071967224515027046),(578,12913288357382577635358),(582,122610177982622),(583,139652943790238),(584,139652943757470),(585,3210116307782828728345),(586,1053962173263577112),(597,129207046316134),(601,3969681025732441159598940848962295041592705028),(603,108863933456486),(607,25233784885),(611,9408902454660233035878),(612,869295343665283174),(613,8377209609176680551695859732635730),(614,140201223004262),(615,1153050712794071142),(616,8781618563517892575334),(617,1071984269093052518),(620,31133566511757491043901476),(624,89464311009554755215458329),(627,119997251088371914985734150),(629,129205905178726),(630,999917328266346598),(631,824251650810232934),(633,7933005282983690838118),(635,124826092412250233525387314),(637,1531279404348055572),(638,17046626407),(639,6287802012729674287392267459231748),(640,129758144053350),(644,139652943298715),(646,6789226070776260657254),(649,1022574139598789424553990078486),(654,1648378493627318318),(655,38085258972452033805811718),(656,9445804952204587901030),(658,7121267468501817434214),(659,77380624446275186205245543),(661,129208187142246),(662,6752301057431114416230),(664,905329639316308121),(668,100067035119783),(672,855785096552456294),(674,14093889002892771967038),(675,140203303157862),(676,945851177082421079851427061822),(677,3763460089245669244944),(684,8560081976655523119113),(689,9445602264933595545769),(690,1153027620096893081),(692,4353900022490844176409),(693,4685941425712281346089),(694,7121298999747529801781),(710,567650473553094936991126564805704426078246),(714,9445804950007443751057),(715,1540282755446382614),(716,17047478427),(721,905332389907341457),(724,1144002826306986102),(726,1153061706769375376),(728,12618144968447034540054),(729,1153027620029784233),(730,14499438098204019703812),(731,14647012050793696116740),(732,25942680000359466098801101315746341284417537884164),(733,126033025614159698469126149),(734,1806001730732261442),(735,15089733908562725355524),(736,1841997538375368710),(737,1783450743219552262),(738,3837377677627759034388),(739,1697927434437525536),(740,3481897),(741,3514653),(742,1751925545827958790),(743,3547417),(746,11437512784544772055078),(747,479174070493893844961984612910176693026820),(748,3219725),(749,163424709428498568361369796612),(750,126034132481866612198375459),(751,1765436344710070278),(752,128451984121095870547787811),(753,89464347776934416151093256),(754,128452353245149422426816524),(755,886458763938104537794700689430),(756,3219733),(757,3186967),(760,18740379584583234373206036),(761,454910296507883545),(762,3514649),(763,1697874653382606856),(764,3219739),(765,10256772556582583205911),(766,153935184863254),(767,3547421),(768,14757800630218742456338),(769,486445941139071012),(770,15385134061506068627506),(771,3481929),(772,14093889002892771680311),(774,13208400238713586335751),(775,19932299368),(776,3547433),(777,58492928527086650996336012318136803348),(778,212945636025510547506212257796),(779,3547437),(780,33249260523578037876727849),(783,4722780860768164544537),(786,13909259409475991150612),(787,7261909810680061145029287881261091),(788,31133566376635756515336233),(789,4722938487855238275097),(790,9372022478413892010153),(791,3547447),(792,3383611),(793,3219773),(794,35667296630261778424897577),(795,900808995714924616),(796,819752450236145826),(797,1148524020133863577),(798,3219781),(799,262470492258837264976979705860),(801,3252551),(802,3285319),(805,3514697),(806,1387164214124453908),(807,106115691405456),(808,15237560108916392214578),(809,1783483732595408962),(810,576517930867925012),(811,1837526928123854914),(812,1769972933713297474),(813,1540300897388240966),(815,869299194036617376),(816,1053962173263708200),(817,122607426191521),(819,881516070650823149021578207252),(820,13134545706773861965860),(822,1535797849597190217),(824,3383639),(825,2810197),(826,12953460894),(827,89070240825444),(828,106115691372688),(829,963859390498111574),(831,89070240825396),(832,316951037953367145274854064160),(833,463926292661215268),(834,3514721),(835,105563989098628),(837,32039854998554296940249104),(838,3449189),(839,4722897964257302315044),(842,3383655),(844,819744202422255670),(846,70125667436400930001584260),(847,89070240825428),(849,206716105465897),(850,12617996332616766644249),(852,13422633063),(853,4722695268184109531156),(854,968384431072108646),(855,106114751733918),(856,7261909810680061145035885890830374),(857,9445881489759759958199),(860,828762947555868816),(861,70372771143699),(865,1396149973036736550),(866,13134568225872583958569),(867,3914975527546114264750720766165138),(868,3383679),(869,8080543202379509981343),(872,106114550341785),(874,1148524020469530807),(876,7416419880579332604062),(878,7416419875631530279070),(880,77378373745328265700442265),(881,881506399096678750456002289700),(882,11363649242107258019859),(884,108312969625746),(885,7121267467952061620326),(886,93091273075476257856364564),(888,574459795310133832948575764582),(889,1396185707433091110),(891,89464347821972611783745544),(893,824254399589310608),(895,12953428061),(896,9445602263833815474336),(897,1143983580289245209),(899,21762362033678585266511876),(907,77378373727311667630702736),(909,7261394823392441142178132672167959),(913,58337423097463289532391577),(921,1053962173263855674),(923,124826313813684573161381915),(924,1585337443887480849),(928,9445602263283522674841),(935,8377170021389596912162386035007541),(937,163424709612943488351884935172),(938,262470491963644309505084358662),(942,97318255992987),(948,869298094726135952),(950,14462819345579271913478),(951,900814489178906668),(955,169328750534692),(959,15237848374478862467139),(960,13134568226422339739683),(962,1387138925357015060),(966,129205569658982),(969,106114751668377),(970,11363577188362450542617),(972,262473817026188621641226010630),(973,314473947251642101741538902022),(977,140754602672230),(980,262470491963644302907209203716),(982,4259616578595100570320607021079772953288245254),(983,756693258285949060),(987,905329640255856742),(990,128657491853364),(992,139646433304617),(993,1540348728828674115),(994,11275149396),(996,70125667467949770584670341),(997,14765531309),(999,120960977461407),(1000,70125113921492577663877265),(1001,7261835537299981668746872230322212),(1005,468407350555222052),(1007,206715098685481),(1008,1076416941427974185),(1009,1153050711854514364),(1010,9445791431512181711035),(1025,103374594981762692249214998),(1027,3416373),(1028,3088693),(1029,446471569044897287833360012694715732705286),(1030,186923151433795),(1032,3416405),(1033,1387141674270367764),(1034,3481957),(1036,3383607),(1037,3088695),(1039,3514709),(1040,11363649245956488470569),(1041,8560118005452541993105),(1042,20737605736),(1044,11363649245956354228269),(1045,11363464594523139973161),(1047,9445602264932320272537),(1050,3547445),(1051,886400735498763035597200613417),(1052,12987084358468990853152),(1053,100065961246871),(1055,113945612425733335698653222),(1056,28253880438),(1059,1071984268623225001),(1060,9445804952208547520681),(1062,101716168220724),(1063,13208364209366676987945),(1064,27918254184),(1065,11879653420),(1066,531481936339173396),(1067,186922681532436),(1068,1387155418501275701),(1069,7971754532725210340484412470247428),(1070,8560262138234951237764),(1072,70124486732195721007661188),(1073,3416421),(1075,8560158545546373832840),(1076,3088737),(1077,169328750534681),(1078,869295345141883030),(1081,2109620692288900978903601092263956),(1085,1603338098971279396),(1086,1387138925356941332),(1088,828762948092846230),(1089,9445602263833815416991),(1091,1387141674136125465),(1093,1153049061915730089),(1094,4722834887471018573844),(1096,12580949703387970306068),(1097,4685950428514630565959),(1098,1053962173263970376),(1099,1585337443887423505),(1100,8560118009301034098824),(1102,1148520721666203798),(1103,14093889002893577216062),(1104,6863008545114228703285),(1105,13208332683067693391913),(1107,70124745022643749386526856),(1108,1396185707433091094),(1109,186922815889461),(1110,14093889002891697963059),(1111,94905362591999278646181930),(1112,13134581738870691110980),(1113,486445391383207977),(1114,1603340847884836900),(1119,3080319),(1122,94569274712101),(1124,9445602264932320223377),(1126,11363577188362316185625),(1127,468407350152544292),(1129,89464311135655545251635236),(1130,1396180759362289671),(1131,576493741209436180),(1132,25233784887),(1133,886458763938104537795170590761),(1134,968375087236694169),(1135,1387141124380270633),(1136,12482723893),(1137,4722834874824755691540),(1139,9445795929614049476777),(1141,9445795942808658911401),(1142,77379960363486885071823017),(1143,186922681647129),(1144,25233776713),(1146,968378385771602073),(1148,10920940892388331929605),(1149,1261048030589820948),(1150,968378385838825625),(1151,12544240884268099248148),(1152,13423345769),(1153,1531279404348022804),(1154,1531279404348022837),(1155,968380035307593881),(1156,13134568225872584286281),(1157,1540300897388240918),(1158,968375087236694163),(1159,468424944620576788),(1160,1148524020201087126),(1165,576511335543046197),(1168,105565599014965),(1169,15384998935372755279892),(1170,4353918045686252249124),(1172,11363649243207575085076),(1173,67103500542410880582074520),(1174,1531291499445788692),(1176,10330559516384881221640),(1177,11437512780696078565398),(1179,9445804936813304217769),(1180,139646432878613),(1181,1153052361323290800),(1183,9445602264933327020201),(1185,905332933354242100),(1189,131403183644834),(1192,1693423836555157545),(1194,94905362591999278646140963),(1195,472948712347018595385354674312),(1197,92362533871653),(1199,8560284664479895593158),(1200,995415928669397190),(1202,8560262142083443769353),(1203,454896551404675113),(1204,57180443811893),(1205,13134919506641304371236),(1206,995415926924345531),(1208,94561557094437),(1209,1153051262549622895),(1212,130307833151540),(1213,131403183644839),(1214,206716105695305),(1216,756688303839027224),(1217,8154384221869138354346),(1218,35667149015776791229800468),(1219,968378385838825631),(1220,3137913),(1221,864784047456460872),(1222,968378385838825619),(1223,881506399244266231986502672420),(1224,25233981495),(1225,99135754586077220890550342),(1226,108207678930658481849253926),(1229,108203214782563847118823462),(1232,128657491853412),(1233,316951037953331116477499719750),(1234,14093889002891228201019),(1235,1053962173263822902),(1238,32644797613770723155132457),(1240,94905178115550791936065555),(1241,128654404575399),(1242,1261083214357930004),(1244,186923084324884),(1245,8782540868951955669640180626825224),(1246,57180443811865),(1247,14093889002893308551199),(1248,468407350286786596),(1251,1860056471199981594),(1252,2105470),(1253,3984965149811873849380),(1255,13134568228071808999492),(1256,10920972448372451778596),(1257,12214788148),(1258,13134563722822712401961),(1259,28412966877252667945926681),(1260,14093889002893577404503),(1261,14499438109751106387972),(1262,103374594981762692249215001),(1264,8707854107422362206348),(1265,212947450041573385342862540804),(1266,59485062437015105915108400262820184068),(1269,267426484283635825972804730948),(1270,35666780080896418228256788),(1271,12618469227620675018774),(1272,27808430166957160395087892),(1273,1261048031395258393),(1275,115457138711701987074490459),(1277,1540295950055694343),(1278,7971754532725210308949869229817860),(1280,7969961814929762885780),(1282,23958831208),(1283,486445941273698340),(1284,7140141079678108508152393915203601),(1285,12987084340327048912969),(1286,6715371477258046119973),(1287,12544240880419607224340),(1289,25234423936),(1291,15906586724),(1292,1585337446102163536),(1293,186934024011902),(1295,10200981525),(1297,7140141079678108508152393915219985),(1298,102266795630643),(1301,9445795925764081000593),(1304,1153052362061488329),(1306,206716105695273),(1308,17114341551),(1310,15905620012),(1311,15906414724),(1316,1153052362061250669),(1317,101167352037535),(1318,9371720677856370925605),(1319,12101532526851450347528),(1320,26296424220610443245461524),(1321,999917328065290387),(1322,1022575348745992497062811754541),(1323,1531279404348022809),(1324,869297544769233062),(1325,70125113998062017867710609),(1326,391859900852379698),(1327,869299193969320086),(1328,12064494896574430781444),(1330,119988322805682997972582406),(1333,13909259409475521249300),(1334,1697890048424574996),(1335,115457138711704186634616879),(1337,1693423836555173989),(1340,93091273075476257856323604),(1341,58337644422354027151843352),(1342,83569595031573),(1344,11275149364),(1345,454893802491289620),(1346,531481934594220057),(1347,70124486700650727842684965),(1348,1753207),(1350,11364032118995359801380),(1352,576520132844363812),(1354,15237582615918338859061),(1357,13422633001),(1360,9445795942808658911377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292839,get4 s2292839 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292839 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16420c6c50f0319 0x5e413547e79312 0x94412580b104d7 0xa2614488e68fd3) (w 0x1fae09e813f0f51 0xfee2d3848107f5 0x9223f6c09f09fd 0x1a2c25042498526)) (q (w 0x1fe632782ee8fe7 0x18a428b83090b39 0x1dc43c387f50c32 0xc843f0859c8c33) (w 0xbe43ce47e18f62 0x18643b887870fc2 0xa415a46198fea 0x6d43d447e18056))) (q (q (w 0x108407284290ffb 0x218c2168433083e 0x11e432b44299022 0x34c21685bf08e2) (w 0x273c2a984a7004e 0xdb42578667096a 0x14143fe447989c6 0x16a435c44a78a0e)) (q (w 0x24ca32bc19d0216 0x193c1aa466780f2 0xa840ec85dc8ffb 0xa862db83610366) (w 0x50e3b481430139 0xafc07a81d90b69 0x189a07ac9db10b6 0x3dc2e187530c86)))) (q (q (q (w 0x1204055436181f2 0x169c51180ab8b4e 0x2b424c45dd8902 0x12f41e187388c4f) (w 0xafc12d854f0872 0x15e440180fd115a 0x10d433887c30a8a 0x1a142bd881902b2)) (q (w 0x1b2444f85730d7e 0x200624085a70ac2 0x174030800103d1 0x174430583e10752) (w 0x173404682570f36 0xf0c26a84991002 0x12f43258685011e 0x75412d86bf0706))) (q (q (w 0x145c15f85730872 0x3ec2a7857b0af2 0x227c2a288ad01fa 0x1b240ac87c31006) (w 0x10d42b088190ce2 0x62d3862b0902 0x407ec6b50ae5 0x9c2000c5a70ac2)) (q (w 0x56629e80731132 0x1c3439480990ec9 0x4187825b8ec6 0x1c7404c87b084e3) (w 0xc3c13888e10e76 0x12ec4ec42718002 0x26439042bf8a9a 0x135c45587748787))))) (q (q (q (q (w 0x1adc40882bf0b1a 0x196c15c82bb0ae6 0x19c434a86c90b2e 0x424085a70ac2) (w 0x158407e8271083a 0x1c6c2c640fd8b4e 0x154c15f843884e3 0xafe36486710902)) (q (w 0x10ea138c2710585 0x9c415cc5570572 0x20643388695057e 0x137c2bb86b50d6e) (w 0x169c2b080fd03c2 0x276207ec0010902 0x10fc161854f097a 0x19c436482b90876))) (q (q (w 0x3e42b986b51032 0x12042d3856101fa 0xd3439f40fd8002 0x135428e84f50962) (w 0x1adc43181e9033e 0x234353860b0aa6 0x1a1436085cf024a 0xc5418b89fb0d7e)) (q (w 0x153c4ec8517011e 0x3f436485a70876 0x415c82c303aa 0x19c421f83831032) (w 0x3e42b088bf0d6a 0x35c355419f8902 0x10942a5819f0bb6 0x10ec21f81250586)))) (q (q (q (w 0x173c34287c30572 0x1b0435f88190ce2 0x158407c88bf0d6a 0xc5c24085a7086a) (w 0x35e07e8001062a 0x49624c8157093d 0x9140a985bb072e 0x176c30d827d00f6)) (q (w 0x17410580ab0b9a 0xc5418b84810b4e 0x2ac504407b8002 0x1ea0abc4810b4e) (w 0x27642a5851d09f2 0x10ec21f854f084a 0x1b2435b80fd0576 0x1a9c21a87c30c2e))) (q (q (w 0x1afc3428157011a 0x19c44fd86c10c22 0x15842d385730d6a 0x418a83170902) (w 0x196427b87ac80f7 0x126450c84770f36 0x1f0c36484370736 0x120433889fb086a)) (q (w 0x178427c851c833f 0x10e42a7855313b2 0x1b2402c85b5033e 0x23435384350f86) (w 0x166240867113f6 0x13e420981250489 0x744ec851d0782 0x16412b80630a9e)))))) (q (q (q (q (q (w 0x81c10280fb04fa 0x1974353807b0586 0x173404685d10c36 0xc5418b81570eda) (w 0x206435e80d701fa 0x1b0430886170d92 0xae44fd86bf0d0a 0x169c2b986b50ce2)) (q (w 0x762b084810002 0x9f40dd86f70b69 0xaec1e780598402 0x152c12b843d084a) (w 0x186c2e8876d0902 0x18e18b83150b9a 0x1ee0b0849702b5 0xdec17f807f0742))) (q (q (w 0x3ac1508437035e 0x17401082c30b6a 0x18cc2f4863d0bb2 0x108c0a08a65083a) (w 0x1ea010c4250bf2 0x9c01283a905fe 0x8242ed802b0376 0x14741e084f90042)) (q (w 0x276453280590282 0x170c2a784250846 0x173430d86330bf2 0x1e6a010c08d0d4e) (w 0x68424c860508ee 0x23e410485b50736 0x10e407d82bb00b2 0x186c03180210876)))) (q (q (q (w 0xc5c187876d0b9a 0x27ec21a87c3062a 0x56a010c4810572 0x6fc17f8739015a) (w 0x5040dd8027004a 0x962fc86330b6a 0x9432088970711 0x10ec21f84250846)) (q (w 0x842ee82bb03b2 0x3f40008317061e 0x1b2440c86b701ae 0x192c36086110bfe) (w 0x10d43e186bf0d0a 0x15cc35a867113f6 0x8624085610b4e 0x282a012c4f50a39))) (q (q (w 0x153c3cd825707ca 0x234353802513b2 0xc5c0108157003a 0x1b2407e8001062a) (w 0x1afc34286c10c22 0x19c44fd84350f86 0x15842d385730d6a 0x120439c401d8902)) (q (w 0x1f2c3ad40218b4e 0x1dd2012c4e50f6a 0x9627280250372 0x75415d89ef011d) (w 0x9623580248057 0x80c01080ad093a 0x3f426a85170056 0x29405585610002))))) (q (q (q (q (w 0x1262010c5a70902 0x82012c40f004a 0x1ad433886c10c22 0x15cc35f8685003a) (w 0x1962010c5a70ac2 0xe241018641004a 0x15e421d84390576 0x844ec854f0af6)) (q (w 0x424080ab014a 0x1b0430886c901fa 0x19c43e186bf0d0a 0x10d42d385730d6a) (w 0x8600e84e90ac2 0x126424f81550ee9 0x276428e83c10826 0x95c32e86a70a9e))) (q (q (w 0x13a401085cd011a 0x27ec15c801d09ca 0x19c436488350d0a 0x15cc35a86c10d7e) (w 0xc5c24085a70ac2 0x7607e8001062a 0x8643e81530559 0x20d406b830f04b6)) (q (w 0x1ad433882b90d82 0x15cc35f86850902 0x400e85a70ac2 0xae313849c804b) (w 0x1cb43c885af0ac5 0x1c2c37f849c80b3 0xa441aa81c50312 0x17618185af0786)))) (q (q (q (w 0x18e389870d0e12 0x7240db80af0f61 0xb7c42687b509c6 0xd5203dc56113f6) (w 0x2314146831d0da2 0x1ca403fc3030b5e 0x18c04c808d8e5e 0x35c00e86bf0d0a)) (q (w 0x169c2b085730612 0x2962408001004a 0x1ed4271898b150d 0x23403d80a50eca) (w 0x135407e830900c6 0x10d43e186bf0d0a 0x169c2b986b50ce2 0x7401285610902))) (q (q (w 0x1bc2031c00101ae 0x16bc148882f1192 0x1c443c8807b85be 0x940d680630e5a) (w 0x4187830909aa 0x9600e80d701fa 0x1c24386805d0041 0x1d8a02ec7130e22)) (q (w 0x1ec17a81ad1382 0xb7c04c8059069a 0x1ad433882b900ba 0x1b0441a86bf0d0a) (w 0x742b080250ade 0xc2418780fd01ae 0x1662d384810002 0x1d943a588290f69))))))) (q (q (q (q (q (q (w 0x18e3c882f5060a 0x16241f6896d08f5 0x7143a585111116 0x20d420087b50042) (w 0x15bc35f86850d82 0x18c3b2834d0ac2 0x19c415c80590f22 0x15bc36088350d6a)) (q (w 0xc3c07e8561004a 0x169c24080010612 0x1ca403f802080b3 0x17402c872f0e5a) (w 0x19c441a86850572 0x15bc35a86c10d7e 0x158406b801d004a 0xc3c18484810b4e))) (q (q (w 0xa0436840018002 0xe243218652803b 0x960f683fc8043 0x1c5a02cc45b0f51) (w 0xb7410c872300da 0x18e29286ea80bb 0xb7409b86fb0261 0x1ad42b7407b8da2)) (q (w 0xe1426e855d0a26 0x29600e8722811b 0x41c16588c90139 0x1abc19f82d48157) (w 0x29400382dd00ba 0x16bc055405d8b5e 0x2692055c05d03de 0x1c5a056c56f1312)))) (q (q (q (w 0x16bc16e806d0426 0x20fa02ec05d014a 0x1dc2057c56f0a9a 0x1524507879d152a) (w 0x1ad435b86c91022 0x10ba06bc4a30ade 0x1b2440884750a92 0x3ae2b786b50d6e)) (q (w 0x169c22a80d70fe2 0x35e27e8019019a 0x35c22a80eb0fa9 0x6418480cd0b4e) (w 0xc6c11084d509fa 0x4b4148824d06ae 0x294055805d026a 0xb74031863b0b5e))) (q (q (w 0x21cc1458a4c81af 0xa6425187f506da 0x1f743bc87a50ffe 0x88418d84d501ae) (w 0x18c1488357049a 0x16bc00382f50c76 0xb7402e812d019a 0xb3202ec0a50156)) (q (w 0xb74107806d0cf2 0xa6415940a580ba 0x21b4368812c8157 0x21b40c840d785ba) (w 0x2b62d380ac81d7 0x1fbc31d83fb0fe9 0x84403182dd11ba 0x1dd207dc7d500ba))))) (q (q (q (q (w 0x218c43d896b0156 0x3f636086b7106a 0x3ea075c2dd01d5 0xc9416a40fb89e2) (w 0x69c44c86af024b 0x115209bc05d05ba 0x27402081418b46 0x35c03d81070216)) (q (w 0x174031803d0076 0x197a01ec0fb10ce 0x54e02e820d05ba 0x15bc25c84270b85) (w 0x169c4d2859302ce 0x1adc174813f0276 0x187440386310d92 0xa64055857d05f2))) (q (q (w 0x19e418d809f0f3a 0x157402e81ad0612 0x4fe3fa86f500c6 0x33409f81530599) (w 0x40c3b880d71222 0x4dc01e869f0182 0xb7407d88670da2 0x1b44106865e807b)) (q (w 0x3ee16e805d03de 0xec106821110c1 0xa2c06b805d05ba 0xd0c16e81ef0da2) (w 0x16bc00340d781f6 0x35e0f786d101ae 0xec33d808d0c6d 0x8440ea83bb00f6)))) (q (q (q (w 0x7ac08186e901e6 0x1694031810b0082 0x1b4406b82cb06ae 0x17410682dd03de) (w 0x1ba404e80410282 0x35c08181070216 0x17403181ef03d6 0x87c27884548083)) (q (w 0x10416e81250d5e 0x242c33988aa80f7 0xe92046c76b0fba 0x3f2046c08d07f6) (w 0x39c1b6856f0132 0x1fec3fb87d70b4e 0x14c431d808d0ee6 0x18c2ae805d035a))) (q (q (w 0x494357821f09aa 0xf407580f30082 0x10446e807b05ba 0x19e432f403d85ba) (w 0x17410b812900da 0xf616e803d014a 0x10601e84dd0f55 0x8e202ec03d0f55)) (q (w 0x18e1e583f10102 0x248203dc03d0f65 0x1ed2040c03d05ca 0x1b244088549141e) (w 0x1042b786b50d6e 0x643d580cd0b4e 0x16a43d88657025a 0x1ee40f9809d00da)))))) (q (q (q (q (q (w 0xcb4169832f0612 0x2043c888f5113a 0xf416e876500f2 0x22740a6406d8216) (w 0x294c0bf84670a12 0x20616e810b0196 0xfc3a5806306fd 0xdb443981ad038a)) (q (w 0x1ec43d587b50946 0x10444e87910532 0x7cc13285a90162 0x1b446e88fd0d72) (w 0x39c229812d00f2 0x19c09987b10eca 0x18e01e810b05ba 0x7cc22980190101))) (q (q (w 0x1a1c486898d1402 0x42c440803d00c6 0x1841d1406385ba 0x1a8432385d307be) (w 0x6dc23685bf0b6a 0x12bc22188b1038a 0x181c40a84c110f6 0x128c332866b0d2a)) (q (w 0x18603c836d120a 0x1ed2040c03d0f69 0x274020809f00c2 0x1eac00c8451030e) (w 0x1b9c085811903fe 0x7544c680c10f4e 0xb7448681f303de 0xf403d87650f62)))) (q (q (q (w 0x7240db85b880c3 0x204405584fb038a 0x1a6c34b88350bfe 0x1ed426b84a30986) (w 0x27c1c1879108ea 0x62435c8105113a 0x1cc0ce84530cae 0x7540f987b100c2)) (q (w 0x1b408582dd121a 0x1d9403c87a70dce 0x1ec03180cd007a 0xb74132824c80c3) (w 0x674031803b11fa 0x215201dc2dd00ce 0xec02087ab06da 0x1a1c3d8876500f2))) (q (q (w 0xb74085888100c2 0xf403d8063019a 0x1ec08584ef0102 0x10614c88d68077) (w 0x151a030c1750195 0x2242031c4d509be 0x11a2033c8ab01ce 0x16bc293406d82fa)) (q (w 0x107424084ca80f7 0x2360f086668103 0xf8a012c3390049 0x263c14d829d0fc2) (w 0x7ca052c2ad0dc6 0x1b1a058c1d51336 0xbe43a48a59130e 0x22ac23a87591236))))) (q (q (q (q (w 0x16942b986b71022 0x3063ab874b00f2 0x35e0e9875d0449 0x3ae14c82f9068d) (w 0xd4c3af80d70e92 0x39c06083510d66 0x3063a587450eae 0x1d5a05cc0b906a1)) (q (w 0xc0c3a440fb81ce 0x1d2c07d88d70532 0xc0c3a540fd85ea 0x1e8c26b875a8207) (w 0x15d445f875f0b4a 0x42e15788070d6e 0x3f408187490532 0x1d1403c80c105ea))) (q (q (w 0x3063ab874501ce 0x1d2414c80e70215 0x1d1403c80fd0206 0x1d7a081c75705ea) (w 0x1d2c08186d5117e 0xbe415788070d6e 0x42e3ab80e70532 0x1d1206bc0d70e95)) (q (w 0xd4c06b87490216 0x40c3a585a506a2 0x1d64079890a81af 0x1d7c3ab898d05a2) (w 0x1ad4338874b0daa 0x35c3a280790ae6 0x1d2a060c0c10206 0x19d41ac40d78b5e)))) (q (q (q (w 0x1d2c060832501ae 0x1d1417c80ce8207 0x1d3436b819b0e16 0x1d24193875f0cf2) (w 0x304081874b0636 0x1d142d380fc8207 0x304193875f0206 0xe41df40c18e96)) (q (w 0x40e42086cc81fb 0x42e53c8503080d 0x1c9c3ad8971063d 0x1c2c070807905b2) (w 0x1d2c060874505b6 0x3063a585af0eae 0x4962b084df106d 0x138c2b782ab0d6d))) (q (q (w 0x7c01382068253 0x66c14a80be803f 0x135c502887a804f 0xa40118126825b) (w 0x135c266402986ee 0x214c278853c8267 0x119c0c0848c826f 0xb0c1158360827f)) (q (w 0x16d44ed825d0366 0xa8c1c3864101ea 0x15840f0884f1146 0x184402a80f589ca) (w 0x1b0440c86950b9e 0x64c2b08a350d6a 0x163c2d0875e8283 0x1a941e6847d0612)))))))) (q (q (q (q (q (q (q (w 0x213c07a851701f2 0x1adc3a686d701be 0x1ad434a86711032 0x137c2ba86c10c22) (w 0x37e06087470ac2 0x1d443b784e310a9 0x3d606087470ac2 0x18942ba84df0999)) (q (w 0x1d5c2b0847501ce 0x1d2c06087470e8a 0x3ee07d8744829b 0x68c26b8a3d1455) (w 0x1adc2668a390aea 0x3ec409880710a6 0x1d142b0814d0e4e 0x1d2c2d580c10e8e))) (q (q (w 0x138c51e84c681f7 0x53646c88f109aa 0x54e360883510b1 0x1d143ab8853029a) (w 0x5363a580c10e8e 0x1d142b081530d45 0x5563ab80c10e8e 0x1d440aa814d0e4d)) (q (w 0x1d2a07dc75f01f6 0x29743ac41338266 0x1d1414b875701f6 0x284a07dc0c10e8e) (w 0x54c07d80c10b4e 0x3043a387450eae 0x53607983ea81f7 0x1c9a00ec01d051d)))) (q (q (q (w 0x39c3a480991506 0x1d1c3ad874505f2 0x1d5c07d874b0182 0x64c0a6812082a7) (w 0x37c2ba86c10b9e 0x1d1c1ca856109ca 0x1c2c3ad80db0182 0x37e06b875702a6)) (q (w 0x243b4807110b9 0x1d241f583f31076 0xe3419c874505f2 0x3ec17a874b0182) (w 0x48606f872702a6 0x214c09184f10ab1 0x1b5c4f281d503ce 0x1a5406d83950e9a))) (q (q (w 0x15d436085cf0d6a 0x23bc06087470ac2 0x37c3938745036e 0x6b425783751022) (w 0x15d435b88630962 0x135c06087470ac2 0x1c2c3ad81210946 0x140c06fc75702a6)) (q (w 0x12b420387448247 0x1624235843301be 0x36c07d82f50246 0x135c2ba86b71022) (w 0x1d5c06b875b0242 0x1c2c06087470ac2 0x3742eb40d782a6 0x173c40886851506))))) (q (q (q (q (w 0x1adc35f8379106a 0xa5c45f85a70d82 0x3760c9847501c2 0x1d2406e83350ebd) (w 0x1d1c3a686d705f2 0x3ec17a874b0182 0x1d5c229870b086a 0x25a206bc74501ae)) (q (w 0x1d643a2875b0266 0x43af875701ae 0x35c3ac80c10e8e 0x39c07a875a8183) (w 0x3063a280c10eae 0x10206bc9b90f51 0x15f418c404185ee 0x1fbc000878681bf))) (q (q (w 0x3ee459872881eb 0x48639280010e3d 0x1a8a05ec0bd0835 0x1fac0b0412380f2) (w 0x71c0da8507047e 0x17fc40a86691212 0xdb4219866f0cd6 0x107c238842c8267)) (q (w 0x54e26f856a829b 0x138c1b6880d0851 0x55628385051022 0x27da0abc25d04b1) (w 0x141c32c415b88fe 0x36432641618a0a 0x5fe2d785b282fb 0x2ec03d84d51509)))) (q (q (q (w 0x1c1a883230cf2 0x1de403c85af0522 0x1b5401e87250f4a 0x238203dc17f05b2) (w 0xcac357418190d6 0x3020c8c35306b2 0x9a4028419d860e 0xd420cfc94b0466)) (q (w 0x64436883290502 0xc0418e419185be 0x68e18080c08343 0x3020d3c50b12f1) (w 0x17543b141af851a 0x1db42ed89fc8377 0x3020dfc567062e 0x191435841d98516))) (q (q (w 0x18542f784a903b6 0xac2ef41e98202 0xc3c457402b94de 0x138c3b541ef853e) (w 0x157405742018eea 0x25e44c8096815f 0x80e14c82f914b9 0xd92104c2fd14b9)) (q (w 0x83600b800d002a 0xc1c28887e906a1 0x10744d14211851a 0xe343fb42138902) (w 0x1fda10bc4e51536 0x139426a8a9b07fa 0x151a115c1d503c2 0x8e626a81e103aa)))))) (q (q (q (q (q (w 0x8ac11c80010ffd 0x5940b9422b89ca 0x120c18b81710e6e 0x15ba0b2c6c91032) (w 0x15740eb41718fce 0x1e244b3873c82e7 0x1b0a0ebc7f70ee6 0x134a0f1c30b03c6)) (q (w 0x1dc389423983a2 0x156c2ae87250096 0x16bc12487b680ef 0xc0c53d8710847f) (w 0x28ac2d687248493 0x22d42b785030b4e 0x241438c87b709ae 0x201c40f88150d6e))) (q (q (w 0x2ac38f86230c42 0xa6407381c500ce 0xbd4183870d0182 0xa44390871d00ee) (w 0x1c4c2d7817f0e22 0x6b44ab844880cf 0x120409480190e3e 0x1c6422c801108fa)) (q (w 0x15f411f80b50d02 0x1c9418486790b4e 0x1c36a83510312 0xa44388847500ce) (w 0x1c7403b82d902fe 0x4639087130b5e 0xd7a033c9810e19 0x254435b871d01ce)))) (q (q (q (w 0x11ac38480770b4e 0x8fe07384068157 0x1adc43188b50a06 0x1c7403b85750e1a) (w 0x95e38484e50b5e 0x1c942d780ab0b11 0x1c740748719099a 0x2ae38982570d9e)) (q (w 0xdcc25280d500b1 0x1e04376849506ea 0x142c28784b50962 0x20d443180ab0a06) (w 0x1c542ba86c10d6e 0x139438e80770d9e 0x19c124870d0e12 0x1c84008870909ca))) (q (q (w 0x9b43e540118e26 0x145418385af051a 0x218c0aa89ce80b3 0x15bc1b686b70852) (w 0x211c384406789c6 0x13b422881530756 0x164c0798517075a 0x1ad440c86c91152)) (q (w 0x162c09085670ae6 0x1c3c187857d0b4e 0xe7423e84590022 0x15cc35a86c90e9e) (w 0x162c09085670e1a 0x1c3c187857d0b4e 0x213c39040778022 0x2ae3ef86b50d2a))))) (q (q (q (q (w 0x7c4dd82530ea5 0x356308811d0236 0x15e02b88f913c5 0x236c2e780d511f5) (w 0x1a540f088190bce 0x1ed437f84a081ab 0x30406a81970822 0x7842f3861100be)) (q (w 0x46e34a8819109e 0x16d42e0801f00b5 0x106a08ec6410c8e 0x1ed42a1830707da) (w 0x30451e809f0b4a 0x17c06a811b03fa 0x94c08e8387072a 0x3dc254805704ee))) (q (q (w 0x213c262804501f2 0x236c2f3835d024a 0x173c30886850546 0x1b0435f88190d2a) (w 0x137c0ff85610d6a 0x137c2b0857503c2 0x158430740578156 0x28c3f8405f89be)) (q (w 0x169c0ad8153062a 0x17fc41a86c90ffe 0x1a1435b88110d82 0x1142b0835d0d7e) (w 0x236c0f085e702de 0x213c3ba881909be 0x28e3ef86b50d2a 0xbd4183882b0181)))) (q (q (q (w 0x35651c86d08157 0x9dc14689710409 0x78426f80d506aa 0x17c02b80ab0b56) (w 0x4942aa86c1106a 0x206426f88db0612 0x1ad434a884f0eea 0x213c3da80a30fbe)) (q (w 0x15e3ef86b50d2a 0x70400fc01f0809 0x28e18182f080bf 0x18bc308801f1251) (w 0x213c0e0869b106a 0x9ec28f401f83c2 0x1df401d872e8157 0x78402f89288077))) (q (q (w 0x23543608611106a 0xa5c03c86b51032 0x3562d5819080bf 0x30200ec01d0e81) (w 0x1e454240f7845a 0x46e06d890e81f3 0xa7c17c80e7068d 0x37600080dc823b)) (q (w 0x9e40ef815704bd 0x112a090c69513a2 0xc14060412588b2 0x56e28880c082a7) (w 0x3020c8c2510181 0x8ec11b41df8496 0x73611d81cc840b 0x8ca116c24f0181))))))) (q (q (q (q (q (q (w 0x8ec11a42338476 0x20e11d8082846b 0x30211bc2870181 0x8ec043422f845e) (w 0x92613f80c0810f 0x302125c23b1141 0x1f2c060424f9306 0x8c611880c084a3)) (q (w 0x302129c23b1365 0x8ec0a44257927e 0x7ee0fd80c08293 0x30212cc23b12f5) (w 0x148406041a18342 0x97e15480c084bb 0x302132c2890181 0x8ec0cf426d84da))) (q (q (w 0x84610880c0833f 0x10ba02cc0590181 0x25f2060c42101a6 0x30c300423b80f2) (w 0x1fdc24987208187 0x25e04b821e84e3 0x2fa00fc4db003d 0x1e4c37040fd81fa)) (q (w 0xa54327427786a6 0x28d213bc2770dc2 0x3643ff81c114da 0x5fc3c7427980f2) (w 0x36443588130f4a 0x117c0f1810084fb 0x17442fc85b50bd6 0x28403287070ba6)))) (q (q (q (w 0x5ac1cf802302c6 0x15d423a88ab018a 0x24c40af88ef10ae 0x207c35b87f50bfa) (w 0x201c40c85f50b96 0x1c1413e861d0c46 0x9e43a180790f9a 0x492050c7b901b2)) (q (w 0x17c451587fb01e6 0x118c184864f14a2 0x6bc06c811912da 0x1d0c0bf878f04a2) (w 0xbf40ad87f50e06 0x1e943dc840105ea 0x150a062c0a105f2 0xf2c1f6893b0c5a))) (q (q (w 0x404062847a8203 0x6843fa87030e86 0x56c12882f90f4a 0x10043dc82fd035e) (w 0x64c3bc80a105ea 0x12445186fc8143 0xc8c12483508093 0xb6c0ce81d90da2)) (q (w 0x1b0c18482ee818b 0x13ca080c1d5025e 0x1ab434e412586ce 0x9619c8073004a) (w 0x1dda097c4f10b29 0x1c920b1c1cb0382 0x11843bc416b8142 0xbd449c82b483c7))))) (q (q (q (q (w 0x1b0441a87790382 0x15943dc41e383c6 0x100439287ff03c6 0x78e3c787790142) (w 0x1f0418187db0f49 0x16942b282fd0372 0x1de405087250f72 0x1ee406287248373)) (q (w 0x78c0dc85a50142 0xf40b540a18f1e 0x1ee405087430f1e 0x286c09288568143) (w 0x188c2ba881f09ae 0xbe43fd88590c4a 0x1ee400e87a50406 0x1e420080e708ea))) (q (q (w 0x1ffc3fa80a10ef2 0x6e62298024824b 0x282007c4e3001d 0x39c09287431506) (w 0x5ac3ff87f50ef2 0x8dc0ce83588143 0x9400283e8824b 0x1cc27884ab071a)) (q (w 0x1e451a400588a6 0x5ae404864c804b 0x11e20f1c2fd068d 0xff439e415582aa) (w 0x9e603c89d28493 0x9f603c85670ec1 0x1cea130c2610469 0x135c503427f8c32)))) (q (q (q (w 0xa1e07c872c8503 0xa2606d82fd1309 0xa2e0e282fd1395 0x180c0d382fd119d) (w 0x140c25b8661037a 0x541b2823d02b6 0x8f6287800d002e 0xa362ba80e1080d)) (q (w 0x12c2147c0db08b9 0x13aa150c4a50a0a 0xa8e28585010a72 0x1d845128a0d119d) (w 0xabe0de86828553 0xace26b84df0e7d 0x55215cc1c7094d 0xa2a0aac81110c6))) (q (q (w 0x8a43d4428b8f8a 0x3242344227844e 0xa9401685b68193 0x1dd2016c555054e) (w 0x39c0f140fb81f6 0x1dc414587f083c7 0xa9641288cc8517 0xaee06d80d90ee1)) (q (w 0xafe3b887850f0d 0xafc3ba89930ed5 0x1afc41a864b0302 0xafe15d85750d82) (w 0x289439f842b0e69 0xafc5408a9b12b6 0xb0e18187fc857f 0x15ca102c20504e9)))))) (q (q (q (q (q (w 0x15842d386f31036 0xbb42bc802084eb 0x271c20e80810cb6 0x159409c87c514fa) (w 0x135418d830305e2 0x1ad433885af0f8e 0x25ca010c6b71022 0x237c4ec81af02b6)) (q (w 0x7fc01087a10afa 0x169c26f84e909aa 0x1ad436484e50b5e 0x42010c6c1106a) (w 0x1e8446f80c510d6 0x20627287b50b5e 0xff422882c904c5 0x20418181d30b32))) (q (q (w 0x20d401087f7042e 0x1f6405084d50d82 0x13943da85af09d2 0x8605088bf09be) (w 0x1f12040c8bf0141 0x1134229872101ba 0x1ad440c866701e6 0x43fb82170102)) (q (w 0x7fc010878b0456 0x13a43ec84df0142 0x2a0427287c70dfa 0x44a1402183fe) (w 0x106455040818ec2 0x8ae2828a54842f 0x68404e809b0585 0x16bc0d7815b042e)))) (q (q (q (w 0x14bc1ed409b8606 0x2f429d41a18a66 0x8a415389b0817b 0x8a62e187550b6e) (w 0x1fc4131c4751235 0x1fc2153c2f50b4e 0x36420142cd81ce 0x35606a80a085ab)) (q (w 0x293a172c40b12c9 0x199c36f40a7814e 0x1ea2023c045008e 0x1402176c0e301a2) (w 0x18c01042f18a16 0x1661e580588043 0x1a3a031c293025d 0x157c2b9412f8aba))) (q (q (w 0x1860bb80608527 0x8420bbc55f0b61 0xd6c31f42118b5e 0x8ae2bf822a85ff) (w 0x15a2180c5610c69 0x7040b6430589d2 0x1fe04c807e82db 0x2b2055c2550155)) (q (w 0xf2c13640ad8abe 0x5c62ad817084ab 0xa32080c2b70201 0x159c0b2426d80f2) (w 0xae0b4802a82cb 0x282099c2fb0265 0xcc4050428d8b56 0x12e02580a0860f))))) (q (q (q (q (w 0x282185c5230141 0xc9c05043158a52 0xc6619080a0862f 0x28218ec3910141) (w 0x121c050431f8916 0xc9619b80a08643 0x282193c3290141 0xccc05043298656)) (q (w 0xcb62d080a08657 0x282197c59d0141 0x166c05043318b3e 0xcce2c584908143) (w 0xcea19ac58b091d 0xc5419743378b16 0xa0e14189368673 0xcd219dc41d0859))) (q (q (w 0x221a19ac44d030a 0xc1c197433f85ea 0x20d406c82b48687 0x20d443180a486bb) (w 0x1f42052c6c10d6e 0x6a612c82350352 0x8626a80210491 0x165211aca730ee9)) (q (w 0x6bc0c8424983a2 0xfdc0948067035a 0xf642d7858908d6 0x67423a806684b3) (w 0x156c2d383d904b2 0x1ef43b58775034e 0x19e36d87670ee2 0x69e0c880b30835)))) (q (q (q (w 0x22c35b88111209 0xdde03c85a706c3 0x6b426a84070add 0x6bc1bcc1910a86) (w 0x246a1bdc0790b5e 0xfdc1bd837f85fa 0x11d42c483ed01ce 0x26841bdc2a70b4e)) (q (w 0xdde2d78377142e 0x159439d830302c5 0x33c3c38011007a 0x1efc2d782fd0446) (w 0x1b4416143858dea 0x27cc019871d004e 0x6441a6873b039e 0xfdc2a1822f01ee))) (q (q (w 0x9440d7824f07da 0x173c1c2805902a6 0x138c04586c1106a 0x10c3f8818d0b4e) (w 0x16bc033807906ee 0xfb41fb8378804f 0x1640a98251035e 0x16bc28780e700f2)) (q (w 0x1f542d3847506fe 0x9e0338027112a 0x1ca2019c34d11d5 0x19e35b8811120a) (w 0x6f407bc47b04a1 0x11d43c6812900ce 0x2f426a85a70ade 0x9c28583cb069e))))))))) (q (q (q (q (q (q (q (q (w 0x1f8a033c5af0ab6 0x16bc3ba82a70796 0xe12033c02700ce 0x15bc0a9c6c1106a) (w 0x3dc0c6c55b0b4e 0x135403387710fe2 0x142c1e5834f017a 0x92033c5af004e)) (q (w 0x1f5439a81c1047e 0x142c033876b0fb2 0x9e2d780270f1a 0x19e3ea80e70ed5) (w 0x1e0c16f80dd0e31 0x1bbc0038359017b 0x2f20e7c7d50f76 0x2f63dd86ef05b2))) (q (q (w 0x1c6405a8a870c3d 0x211a117c6d1013a 0x8bc04982730836 0x73c1a8817908ea) (w 0xa441a685a70792 0x9c3ec87d5017a 0x1040e540bd8b5e 0x1f6405e8303033a)) (q (w 0x2f63b580670b4e 0x20d43b581c10215 0x1cd454d89510d82 0x156c2d38067017a) (w 0x19e2d787d90faa 0x15bc36088350805 0x2f60ad80790b4e 0xb3403c89250319)))) (q (q (q (w 0x140c0ad895b017a 0x11d415540bd83fe 0x27c0b285da8217 0xc2432787870d86) (w 0x38c0b180a3018a 0x11ac23280d1143e 0x42c3df818d04a2 0x20d434282cd0382)) (q (w 0x1b0435b86bf1032 0x16bc2d3856f0d6a 0x25b42c440d180f2 0x1e1c3ce83030636) (w 0x1fc42d38a830caa 0x27c28d85de8217 0x194c2da81690b26 0xaf449683090c9e))) (q (q (w 0x2044342807f06e2 0x6c437e86c9106a 0x1adc35f89810f42 0xda41b786b50d82) (w 0x1954203835b06da 0x169c42a8123060a 0x16bc23a807903fe 0x16bc05e80d10216)) (q (w 0x23fc3ba40bd88b6 0x169c2b786b71022 0x3463b884750ab6 0x17ec1d381bf0581) (w 0x191c2f687610716 0x1c342df85b50aca 0x153c0ce81690db6 0x10b40de81b30aae))))) (q (q (q (q (w 0x16bc1b681290676 0x192c35a86c91032 0x204440686bf0d0a 0x156c2d3856f0d6e) (w 0x36c06987710eea 0x1dc423a80d101ca 0x19c0138a9b017a 0x6741088358817b)) (q (w 0x4a40aa884d035a 0x1b6c3ba870d0522 0x1adc408880d0e52 0x36c2ad85a70ade) (w 0x19c10085af08ea 0x240a068c771017a 0x169c3ba810b8cda 0x34403387710ab6))) (q (q (w 0x240c17e889081a3 0x1c72091c1c501ce 0x2ec0c9835905be 0xcc205841b0942) (w 0x42c35f873b0d0a 0x6bc0ce85af0116 0x15ca05dc25108d6 0x2cc0c881ad080e)) (q (w 0x1fc439f80330836 0x67403c85af0176 0x1b441ac40b3835e 0x287c39d82df07ea) (w 0x6740d780b301ce 0x54c04540b38b5e 0x169c03c87f109c6 0x2cc05dc2fd04c6)))) (q (q (q (w 0x2f406885a70792 0x1e82013c067004e 0x2ec0ad40b38082 0x19c06885a7004e) (w 0x1f41b585e4804f 0x1d2033c50708ee 0x115c1da83bb0832 0x44d38565096e)) (q (w 0x9c0e885af058a 0x2f623d85888177 0x12dc33084e5047a 0x5ec1aa40d18b5e) (w 0x2740898451030e 0x7e42d182910372 0x8e41fe839301a2 0xd8c1e386770176))) (q (q (w 0x16bc0e883d306ca 0x17dc45f40bb804e 0x34600882bb0326 0x14c03483fd03f2) (w 0x14ec1dc80330726 0x3420a850f06fa 0x16bc0e884ab071a 0x115c1da410b804e)) (q (w 0x14ec31c83d70aca 0x143c1be80330a86 0x7442d784cf001a 0x9a411981ae8253) (w 0x142c17887e50a7a 0x4a420a800d069e 0x22fa094c1d10b5e 0x14c08f85f50d7e)))))) (q (q (q (q (q (w 0x64c15d80f3077e 0x19e400882d708ae 0x9c2d781d10aca 0x289450f8346823f) (w 0xd1a0a9c08105fa 0x33404082fd144a 0x47c0a98069007e 0xdf40e687f9009e)) (q (w 0x16241fb8033042e 0x16bc2878543035e 0xfe013841503a2 0x1e7c4a880df0d69) (w 0x84c3fb87890e7a 0x47c07a85a70ab6 0x6bc130803e80d3 0x3420a850f0a86))) (q (q (w 0x2ec08581290766 0xfe01385af03a2 0xe0c1c683d700d1 0x1a628b802703a2) (w 0x9f42d381030b25 0x1e7c10487628177 0x2ec2a8857d0f3a 0x114c09583530612)) (q (w 0x6ac03a87f90da2 0x257c0d7804f0772 0x1624019854307de 0x5c20a850f042e) (w 0x16bc28b834f0726 0x9c0e881f50016 0x37e01381d1009a 0xf5c1788a31002d)))) (q (q (q (w 0x8207ac1d10356 0x201c35b85710526 0x20417e895b055a 0x1e22010c27d0b4e) (w 0x20414b87870426 0x47c01085510b4e 0x14ec1f781af0a2e 0x85c2c480330a86)) (q (w 0xecc00b84150a1e 0x37c1c1838d01ea 0x37e01385af03a2 0x47c03485510041) (w 0xcc10b838d0286 0xa140d7858907de 0x744287853b0a86 0x542d78027082a))) (q (q (w 0xfc01381d10766 0x67c0d7406981be 0x142c178806f0fca 0x1a41eb8a31041a) (w 0x37c01381d10b5e 0x15940fc804e80d3 0xe4c1f783b900ea 0x28c410b85890066)) (q (w 0x14ac00a84150a1e 0x37c01f800900d2 0xfe01381d10b5e 0xd441aa86d105c5) (w 0x1d8c41a816280d3 0x15f4360872d0f42 0xc242d380bb0ae6 0x15ca037c27d00d2))))) (q (q (q (q (w 0x3d62d380df8b8e 0x40e0c980770e21 0x102c07ac55b01e9 0x44608884ec8217) (w 0x169c06882e501bd 0x85c08884570ab6 0x11ac2c184630326 0x7440268393007e)) (q (w 0x16bc2b28011004e 0xed401a83bc823f 0xb2c16480b8806b 0x50e16387008253) (w 0x54e0c088570ee1 0x1b0435b88351022 0xee415d8367117e 0x11440bd809d016a))) (q (q (w 0xd422b81290286 0x94c29a8533044a 0x4408f82510b12 0xf541e485af0aca) (w 0x1341c9804f007e 0xee208fc02703a2 0x14d429983590f5e 0x14dc08984ec8287)) (q (w 0x118c1dd83b908ae 0x50c10b858900ea 0xb8c009800b0702 0xf242d781d103f2) (w 0x40c06f41438726 0x119420587690b4e 0x85c2c4803308d6 0x47c0a1827d0b5e)))) (q (q (q (w 0x744027803f009a 0x15e43454103804e 0x1a142c8849f07ba 0x1ad435f86c90efe) (w 0x2fc0c485a70ae6 0x1224179809d013e 0x44c228847d08ce 0xee451f80390012)) (q (w 0xe4c28b845b072a 0x47c0a1829104fa 0x13c1ea815b04a6 0x40c299803508ae) (w 0x16bc01f83c9009a 0x1b72004c02703a2 0x2410a820f1106 0xfc2d781430522))) (q (q (w 0x7440268393009e 0x25a2004c11f004e 0x1e843cf876309ca 0x2ec2be872d0f3a) (w 0xc240c1818709da 0xd641a982910cea 0x47c28b85af04ee 0x1341c980090da2)) (q (w 0xee201cc02703a2 0x1ba081c0350256 0x85c3fc81030a6e 0x7e400583810342) (w 0x2401c82df0a72 0x13428b8393023e 0x9c2d781d1009e 0x1dca004c03f0792))))))) (q (q (q (q (q (q (w 0x1fbc3c4879f023a 0x1dec10187608017 0x2e00580010f0e 0x2a01cc48113d9) (w 0x15441a3406f9496 0x20405d82fd143e 0x193c37082490a2e 0x9c004838d0016)) (q (w 0xb4c2d783510612 0x1b440bc83330192 0xf5c29a835906a2 0xe3401f85af0726) (w 0x160c0ad80270012 0x2e4168800a8103 0xa5433a87f90f9e 0x193c19b40b98b5e))) (q (q (w 0x9240bc826f0cf2 0x94c05c835906a2 0x7442d7808100a2 0x241c6803f07aa) (w 0x2062c1815b004e 0xe4c0bc8679066d 0x2e629e835906a2 0x1c0435c81291495)) (q (w 0x1da405c86750016 0x20410b858908ca 0xe3401f81d10b5e 0x54a040c0270012) (w 0xefc41a881106ce 0x14c36086b70816 0x115c0c982bb01be 0x156c2d380d1117e)))) (q (q (q (w 0x1da400585650022 0x85c2c4846b08ca 0xe3401f85af03a2 0x10205cc0270012) (w 0x196c3b9879f01c2 0x22fc14586b50ce2 0xc6c16b40418b4e 0x1b2c0a48253022a)) (q (w 0xb640088041044a 0xfc1ea85af0aca 0x9c004838d0706 0x2e40ad85030102) (w 0x1a41c980508083 0x154405d40518b5e 0x193c12485170042 0x16bc0e880510612))) (q (q (w 0x19d402080b902b6 0x1fe2010c0270012 0x841eb82530492 0xf5401385af0cea) (w 0x2e40ad8009007e 0x2440a387688043 0x18a010c03f0042 0x1da417980930352)) (q (w 0xd1417740518522 0x18c03881a901fa 0x51c1fa809d0832 0xf542d781d100a2) (w 0x8416f84570522 0x9c004838d007e 0x8605c815b0102 0x9c004838d0015))))) (q (q (q (q (w 0x1dd2004c0210082 0x21a441c4021854e 0x440c988bf007f 0xc0c2d3800b0992) (w 0x16bc2c3821708d6 0x146004802703a2 0x1fbc3b985a71235 0x2423582f500a2)) (q (w 0x16bc085803280a3 0x240c9858708d6 0x173c4da83b880d3 0x3d436083670816) (w 0x1ca4540895110aa 0x7440c982bb00d2 0x9c028838d08d6 0x2401085a70ab6))) (q (q (w 0x25844af847a80d3 0x114c034870c8103 0x1440e8838d0102 0xa640f14069804e) (w 0x67418180690396 0x1c72034c0090042 0x1dc43df86f5019e 0x20422982f500d2)) (q (w 0x1440e88009071a 0xf5c0374051804e 0x1f241e34069871a 0x132408681f508ae) (w 0xbc1dc406f8016 0x4c2017c37d07f2 0x1d4082810901de 0x169c0014081875e)))) (q (q (q (w 0x2041de84530007 0x1bc017808313c2 0xe4c04e830300d2 0xcc2a1834b0692) (w 0x240ce8051042e 0xbe2d7802703a2 0x26843de829902d9 0x2a037c7330cc2)) (q (w 0xc040c4c908a6 0xd2c0178069006a 0x150c019809d0692 0x9c0e885af042e) (w 0xe4c02880090606 0x1224088892a805f 0x1dca019c09d08ae 0x1adc23a80391246))) (q (q (w 0xaec45f855b0516 0x2a3201ac00b0022 0x9f42d385731012 0x242c2802e8073) (w 0x1324356800a805f 0x113a034c0ed01de 0x20400581090912 0x4744d340818992)) (q (w 0x20402187330f7a 0x47434c40818992 0x1ccc3de80170f6e 0x1d2021c06f0086) (w 0xcc027885d03da 0x20417a804307a2 0x106420a8393013a 0xc0c028834f005e)))))) (q (q (q (q (q (w 0xce01381d10012 0x51423481850195 0xc0c0348033002a 0x27420a834f0012) (w 0xbc1c980270832 0x614036401580a2 0x1edc52f80028067 0x11a40ba80038016)) (q (w 0x1f3c004830308a2 0xd3c00a800d0066 0xbc20c809d082a 0x10e0288393004e) (w 0x10c0bd84890005 0x5400687cf0066 0x10541a780090606 0xe4c0138419013a))) (q (q (w 0x2a001c051005e 0xf5c3e7803305ae 0x274001838d041a 0xe4c0178419082a) (w 0x241818027069e 0x1edc005400380a2 0x360048303004e 0xb4401a83491491)) (q (w 0x67417a85af14be 0xe3400683030016 0xc01381d10706 0x9c0e8804d0012) (w 0x256c01c400d8006 0x1443e7800c802b 0x812006c0510066 0xbe0fb84730646)))) (q (q (q (w 0x543b182750ec1 0x2c1c6808f03aa 0x2a00ac2f503a2 0xbc00a81f109a2) (w 0x3433a8249013a 0xc0c01385af07aa 0x360018009033a 0xbd403784ab0015)) (q (w 0x560cf82f08017 0x11cc00a820d0099 0x2124005401583a2 0x28c400680150b0a) (w 0x24181819d0006 0xe2d7802703a2 0xca433a85850a79 0xc2d7804b065e))) (q (q (w 0x1c3446f87108013 0xc4077400b8e12 0x20d44ee800b0262 0x1ad436088190ce2) (w 0x75c54482a90aea 0x3626a811708aa 0x3400981f90129 0xc641848321071e)) (q (w 0x924050847d062e 0xca433a8327013a 0xd0419e819d05ea 0xc2d7804b065e) (w 0x14fa006c009069a 0x2a009c50f082e 0x15d415f86c1106a 0x102c05b813504f2))))) (q (q (q (q (w 0x14fc1c18441088a 0x924037850b0546 0xd34006848d0026 0xcf41a0800909aa) (w 0xc6405082f5033a 0x19d4193809d062e 0xc025832f0652 0x4c3f180098b5e)) (q (w 0xca433a8327013a 0xc2d7804b065e 0x2541a681f88017 0x2c1068017009a) (w 0xc9c04e8013062e 0x12c19783290cea 0x92a005c5af0006 0xc043b0400d8d86))) (q (q (w 0x1dc43b587750e52 0x15d435a8819001a 0x1b0c0dd400d84f2 0xaa42ba86b51032) (w 0xd340ea800d04f2 0x140c026809509aa 0xc841288589071e 0xc24050800b08c6)) (q (w 0x27412483170632 0xcbc1948675064e 0x242d780030096 0x2e18b83308013) (w 0x3619483270139 0x2142009c27f0fe1 0xa200ac4e302aa 0x20244a840178a0e)))) (q (q (q (w 0xcba013c07902c6 0xd5a014c04b051a 0xcba017c295051a 0x103403340318096) (w 0xd602580a08067 0x5e5488017025d 0x15da014c00d0051 0xe62d38193007e)) (q (w 0x14fa01fc317065d 0x2a406f40438832 0x91c13d81950416 0xc4c26f855d0242) (w 0x1362d386c90c62 0x212027c5a701e1 0xde11681df006e 0xd635489c90069))) (q (q (w 0x19e28b80570095 0x74c07380eb0f41 0x842c484650fe2 0xbd44f840218eea) (w 0x39c23a841d0f42 0x1fc43fb80a30b12 0x2c190813f08c6 0x863ba8021062e)) (q (w 0xd419882170019 0x1fdc2ba832109aa 0xa5c03c82090c4a 0x1dd407380210f16) (w 0x67417a87f108ea 0x135410b803480d3 0x1e8417c86250aea 0x118c1988319001a)))))))) (q (q (q (q (q (w 0x39c23a80690b12 0xd63ba80790fe2 0xdc40b281dd0b85 0x1cfc184809f0d86) (w 0x206441a88110d0a 0x1afc00e896d0ed2 0x1e8435a86c10d6e 0x169c08e87211426)) (q (w 0x11ac23287f101ba 0x1dd43e386fd0b12 0x1fc2034c0210f16 0xc0c036c7a1023a) (w 0x843c5803500d2 0xdec3ba40218eea 0xacc47686a8806b 0xc6403f406989aa))) (q (q (w 0x189417c87a100df 0x39c03c8575080e 0xfdc0c840758eea 0x68c12881af035a) (w 0x3e4144826d0f42 0x2403480750e42 0x1dd403c803508ea 0x863f880211342)) (q (w 0x841ea83cb01ed 0xacc1858848806b 0x101c13688bf09aa 0x1a600487750042) (w 0xc2c3f285a70165 0xf541e584d50a7a 0x1a44ad82910042 0x1dd43f8872114fa)))) (q (q (q (w 0x1f943d04069806a 0x1a42ba862505ee 0x1e453e8475006a 0x841ea83cb0eea) (w 0xbd405e40358fe2 0x1dd403c85750c4a 0x11d401083d50796 0x56429840218fe2)) (q (w 0x1aa4148803d05be 0x82034c4d50566 0x1dd4004806901ce 0x22010c7f1006a) (w 0x28f401040358566 0x1d63ba82fd00d3 0x1e2a040c9c10ee9 0x256c03a80810aca))) (q (q (w 0x20601a877500d2 0x1e82041c3210fed 0xd404083030fb6 0x1dd4034895b00ea) (w 0x21603c82a48103 0x15d4360883505a9 0x1a40408721006a 0xd63ba80790e7e)) (q (w 0x352040c319065d 0x23e01a80210b0a 0x6c1a28087017d 0x27c03884ff012e) (w 0xc2400683270a66 0xcc405084d50d52 0xa4428783210aea 0x285c40c86b70012))))) (q (q (q (w 0x1e54138861d100e 0x1e43e382b7052e 0x1a403a80350042 0x6e04787210eea) (w 0x1ec18e866306a1 0xfc00582d9000e 0x29740414069862e 0x2c3d08299142e)) (q (w 0x8400d878b02fe 0x1fc403a8775006a 0x74036878a8037 0x1d40678721007a) (w 0x1f1c37e80350036 0x6e3da85af0eea 0x101c41a85030dd9 0x70427280250d82))) (q (q (w 0x86025825c803b 0x962af85610075 0x297a01ac5170161 0x72c3b1406d820e) (w 0x11d453584be80e3 0x7043d8807581ce 0x1ee00d84e50eca 0x1fca00ec0e10039)) (q (w 0x1a1402d89b90542 0x1afc2e7881110c6 0x64c2bb86c10d6e 0x17141b984750be6) (w 0x16e27281bd01b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523538487),(1,12953051238),(2,64987179260187996836380725),(3,9445602263833748250784),(4,1581158),(5,1153043563351040126),(6,106115691053182),(7,3726571098651167727661),(8,12282167320),(9,9445552713238905151572),(10,292184378042878769930342604806),(11,441052473105792196148068049638243262791705),(12,13423403111),(13,100),(14,9445187876034456133657),(15,2231320102577810059113947012988934),(16,9445795908168538964012),(18,105563384897576),(19,837739906213519401),(20,106112536789094),(21,65139920545477950679546374220562530310),(22,65965048911511183233666256540849610758),(23,7121298997546895679614),(24,140750240071782),(25,1914085372137644077),(26,886437308198323782052823760997),(27,71334150475618693183307820),(28,572014333455425561),(29,864775246866464808),(30,106115154387097),(31,1153052359444062334),(32,869298094457479270),(33,9445804952206467006609),(35,170436516552711),(36,1612345295138791431),(37,16040050790),(38,20741702108944230407325038050614014376054974170642255383396358),(39,1585336893997506640),(40,121508987920486),(42,1261030437799796741),(43,60480052191273),(44,112712895381548),(45,38689352852813278150467609),(46,900820542130692168),(47,7646725943238417530594296628322328),(48,88521357557907),(49,1153052359980818577),(50,9740205152083120300036),(51,131400095686697),(52,9445602263833748250750),(54,869299193969369241),(55,7121285469703300882469),(56,12483076154),(58,57180309332004),(59,869278299489525784),(60,974901),(61,1572905),(63,7121298999195692605477),(64,1153052359444095102),(66,3837305606288819126297),(68,12581228962302216781874),(69,1693423836555157577),(70,11437445226701668032534),(75,574459795531526292528778248295),(76,106115422822553),(77,1044945627422089260),(78,11678236816),(80,140753462083710),(81,106115624296602),(82,7646725942633327431491224695242758),(83,12101532526851450609681),(85,311994441502340579984106831878),(86,572014333119676475),(87,4722920486103931478054),(88,886420382720331309042683936869),(96,186923151433747),(97,14757800630218742456341),(98,1153027619761102892),(103,4685770265286538371078),(107,56494339966749690379687414271037194244),(110,38386531016524822453886982),(116,3726625148993387397126),(125,756664117938782253),(127,186927177818165),(128,93698687838170422283001909),(141,468424944620576793),(142,572003885880107061),(144,562195653982816239421316444114834006810660),(145,3726625148993387511853),(146,9445602261633785397292),(150,531481387657101348),(151,576517383930806308),(153,144296839433674815928748881571870226415622),(155,9445804952206466949164),(160,2089338279058619450611052665053190),(166,186923084324932),(167,14093889002893308813374),(170,1032472521535536174320018890758),(171,108203214755541699262930991),(173,1941548),(175,10478133472822848339988),(176,14499631789826468495405),(179,7748657933629921552881087796363311),(181,1697912588413018132),(184,4722938507099913388126),(185,1612349146651205702),(187,1540300897388216342),(190,1387164214124453913),(191,106115422937257),(192,169337273360409),(197,1261038134314082324),(200,8707709976288884260908),(206,12953559084),(210,130869835760325128897200163),(211,584370872443946759491641704492),(215,12953460780),(225,126034354072502717410082821),(232,15638012006),(236,9445602261634724921388),(244,32702415020820246295594439561001599910117067866116),(247,11585127268431583174698),(249,100616656707686),(253,57430876338229554023555116),(254,128106527785063),(267,9445795942808189149329),(273,468429890275156013),(275,1825605051164074658084740332044292),(276,234973840184036239229291368837585032954296635794440196),(277,124825649640847370432765997),(280,8043699253277161586732),(282,1693423836555173940),(283,106114751733804),(285,206714964615221),(294,7416419876731041906841),(296,14765531180),(298,633896634891856185739468734508),(299,9445602264933326987308),(300,321260619755728455628192598456515997220870),(301,31889327194136),(303,869297544701878316),(305,70374448922677),(306,9445795929614049419308),(307,1585337446102163488),(309,105014837387408),(316,1491063),(320,59380540940324),(321,9445804936813304160414),(323,6862945457335513186329),(326,17248559230),(327,15238541878790879404057),(336,13134563722822712401956),(343,3800484189480675549225),(348,269901457261869364899290955782),(349,204821),(374,262470491963644313353643532294),(383,32039855012065095822385156),(387,105015911309438),(390,11437512782895235981337),(392,1261055730124251161),(394,16040452222),(395,106115691372670),(396,106115691405438),(399,122609976205438),(400,122610245099646),(402,105015642808446),(403,106115691307134),(404,106115691176062),(405,105015911243902),(406,1153052361390276734),(407,140753461821566),(410,8228229760354912616575),(412,140750240473214),(415,1387212592636117017),(417,1153052359041409150),(422,15637749862),(430,1950091627557322777),(431,15384998935372285378580),(432,4722897963156716986421),(451,179226167279687),(460,7261835529744121383076156460572708),(462,14093889002891697938487),(475,67405547480326508163293320),(482,6899911046515465175184),(499,126941195970631135958433804),(506,11745435750),(509,6789226047682825085001),(511,1463728159052103746),(512,2105397),(515,113950704294540783867166740),(516,455617246613751501028613234708),(536,8560262138234951475336),(578,12913288357382577635358),(601,3969681025732441159598940848962295041592705028),(607,25233784885),(616,8781618563517892575334),(620,31133566511757491043901476),(624,89464311009554755215458329),(627,119997251088371914985734150),(631,824251650810232934),(646,6789226070776260657254),(662,6752301057431114416230),(664,905329639316308121),(672,855785096552456294),(690,1153027620096893081),(694,7121298999747529801781),(730,14499438098204019703812),(734,1806001730732261442),(737,1783450743219552262),(740,3481897),(743,3547417),(747,479174070493893844961984612910176693026820),(753,89464347776934416151093256),(761,454910296507883545),(766,153935184863254),(767,3547421),(768,14757800630218742456338),(772,14093889002892771680311),(774,13208400238713586335751),(776,3547433),(777,58492928527086650996336012318136803348),(779,3547437),(786,13909259409475991150612),(788,31133566376635756515336233),(792,3383611),(801,3252551),(805,3514697),(808,15237560108916392214578),(809,1783483732595408962),(820,13134545706773861965860),(824,3383639),(826,12953460894),(828,106115691372688),(831,89070240825396),(833,463926292661215268),(834,3514721),(838,3449189),(842,3383655),(861,70372771143699),(866,13134568225872583958569),(868,3383679),(872,106114550341785),(876,7416419880579332604062),(881,881506399096678750456002289700),(882,11363649242107258019859),(886,93091273075476257856364564),(889,1396185707433091110),(935,8377170021389596912162386035007541),(938,262470491963644309505084358662),(955,169328750534692),(972,262473817026188621641226010630),(980,262470491963644302907209203716),(994,11275149396),(1001,7261835537299981668746872230322212),(1014,6287906010875685696251216376569860),(1029,446471569044897287833360012694715732705286),(1030,186923151433795),(1032,3416405),(1036,3383607),(1039,3514709),(1040,11363649245956488470569),(1041,8560118005452541993105),(1044,11363649245956354228269),(1050,3547445),(1052,12987084358468990853152),(1062,101716168220724),(1065,11879653420),(1066,531481936339173396),(1067,186922681532436),(1073,3416421),(1085,1603338098971279396),(1086,1387138925356941332),(1094,4722834887471018573844),(1097,4685950428514630565959),(1105,13208332683067693391913),(1107,70124745022643749386526856),(1109,186922815889461),(1114,1603340847884836900),(1119,3080319),(1127,468407350152544292),(1129,89464311135655545251635236),(1137,4722834874824755691540),(1143,186922681647129),(1152,13423345769),(1153,1531279404348022804),(1154,1531279404348022837),(1155,968380035307593881),(1156,13134568225872584286281),(1174,1531291499445788692),(1192,1693423836555157545),(1194,94905362591999278646140963),(1200,995415928669397190),(1204,57180443811893),(1206,995415926924345531),(1223,881506399244266231986502672420),(1224,25233981495),(1226,108207678930658481849253926),(1238,32644797613770723155132457),(1244,186923084324884),(1246,57180443811865),(1247,14093889002893308551199),(1252,2105470),(1258,13134563722822712401961),(1259,28412966877252667945926681),(1269,267426484283635825972804730948),(1273,1261048031395258393),(1295,10200981525),(1306,206716105695273),(1323,1531279404348022809),(1325,70125113998062017867710609),(1328,12064494896574430781444),(1345,454893802491289620),(1352,576520132844363812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292839 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1eca03dc07b0e5d 0x72443d4083800a 0x40410e408786ea 0x1eac3c8807309e2) (w 0xbd417c81ad1032 0x189420386b506da 0x11d4073857510aa 0x214c3d884d700f2)) (q (w 0x27240ad80210eca 0x4dc01a821e811f 0x1a543d5807309e2 0x22ac07386650812) (w 0xb7401084d700f2 0x23c3be803b0f62 0x56c4e4885303fe 0x40410c40358eca))) (q (q (w 0x49c43e8053035a 0xcfc0c980d90302 0x214c15b829705c2 0x173c41a86b51032) (w 0x1d9403c85750d82 0x27240ad802109ae 0x6c03d80350e26 0x145c05882d6811f)) (q (w 0x17f4183834301e6 0x173c047877d0302 0x1ad43608695106a 0x135c01a87130aea) (w 0x56c3b2802100f2 0x8603d801b1392 0x1e0a01ac0830f55 0x229c04b405d80ba)))) (q (q (q (w 0x15c413180a48107 0x1d9426b8222811f 0x15d2048c01b0042 0xec4b48093814a) (w 0x941ca86e70122 0xbf40e2807b03fe 0x6c26b80210eca 0x61c1fa809c8123)) (q (w 0x12c01880630142 0x24603d89c90122 0xbf42ba80850149 0x2162ae84d7038a) (w 0x19424280a90935 0x1d92032c5d30cfa 0xe540488713010a 0x21600d80210dce))) (q (q (w 0xa7c3d989d70f61 0x9bc3be879109a2 0x11f404e83250656 0x18c0508309030e) (w 0x21402589c90062 0xc603d80910e26 0x12e122815105d5 0x18e03e840d07cd)) (q (w 0x6d412180a70451 0x12c0a8813b02ae 0x18c11382eb05ce 0x185c40f890301ca) (w 0x153c20f84210c62 0x1a2434986910d1a 0x11d4251890913d6 0x1604044404b86da))))) (q (q (q (q (w 0x52031c41f029a 0x8400d801588ea 0xc43d587a70dce 0x1ec403d81ff004a) (w 0x3640b5823a804b 0x8401287650e26 0x8601887ab0036 0xa34278808306ad)) (q (w 0x88c3c340258522 0x6c24d84750ee2 0x135c45a86910d0a 0xcb4205850308fa) (w 0x6b418a82830a7a 0x20c04b81890332 0xa342788025049a 0x1cc16f803d0522))) (q (q (w 0x2aa012c01b0042 0x141404688d302de 0x18844d688190b92 0x208400f86290c3a) (w 0x27200fc1c5052e 0xc5c368802f00da 0xc5401f402f85b6 0x88c395402f805e)) (q (w 0xbc394801b09ae 0x960108025051a 0x7c30e86950091 0x24a00fc01b1042) (w 0xbf403a801f0dbe 0x6c0de855d09ae 0x3433a8042803f 0x140c19780318652)))) (q (q (q (w 0x19c0de828d0502 0x8400f87610087 0xba00fc01b072a 0x9400f8049851a) (w 0x136200fc0210232 0x71423a81230aae 0x1dac111805c804b 0x1e1a02ec4d70e6a)) (q (w 0x941118067807a 0x8400f84d700ba 0xbc39540258036 0x135c1468223004a) (w 0x1a4a012c01b0042 0x89c33481e5034a 0x34c07282b90f52 0x12c28385050266))) (q (q (w 0x55403186970c92 0x135c251847506da 0x1dc414f82fb0aba 0x1d9c12d803d0ec2) (w 0x17401287290db6 0x8400d801f0232 0x841468012804b 0x135c03a81ff0027)) (q (w 0x124017c01b037a 0xabc3b840498042 0x6c01280490ed6 0xc9c19c401f803e) (w 0xbf41ae4025851a 0x88c38740498d82 0x15d2025c4d70022 0x135c02580d902d6)))))) (q (q (q (q (q (w 0x16d4032404b8aba 0x3044dc81270316 0xaec23a8a570622 0x22d40da81c70ee2) (w 0x173c0c987670db6 0x1adc43188110d82 0x135c2ba86bf0d0a 0x12c3b0855d0e1a)) (q (w 0x19202ec01b003e 0xa3c093837502c2 0x295c18880db10ae 0xc343b8819308ea) (w 0x173c35a88190ece 0x1a1435b88110d82 0x157426b85750d7e 0x574120815e80c7))) (q (q (w 0x4e43b882bb08d6 0xc6418180a30b12 0x17428180630ec6 0x17fc0c9828d0ec2) (w 0x1c3426b85750d82 0x7c00d80210096 0x2c4167405d8aba 0xc5c16c803f0a2e)) (q (w 0x15d435a869500ba 0x1ca4146855d09ae 0x8400d801f0096 0x15740248a348097) (w 0x440174049837a 0xbe00f801b0092 0x6f41cc80430ed5 0x36c06080d68087)))) (q (q (q (w 0x13040ed877108ea 0x10c3b0803f0a2e 0x1844408819300aa 0x141c28286950b9e) (w 0x4b435a86c10d6e 0x1d9c3868a3501f6 0x7fc0de802f0db6 0x128c010828d0096)) (q (w 0x157400d84d7003e 0xbe033873a803f 0x7e00f80090041 0xa340e882170051) (w 0xc601881fc8053 0x1a0c008805f0e1d 0x139400e81c1097e 0xa60ad8028807f))) (q (q (w 0x10e18487ed0019 0x49412b819b0019 0x1bc038400d851a 0x1adc312835f05f2) (w 0x39c26b82790aea 0xb7c006404988ea 0x1cec0248008801b 0xa34062801b0e52)) (q (w 0x126010801f001a 0x13940e080750025 0xa3406280090036 0x124010801f001a) (w 0x14f4018832e8027 0x15c28b815b035e 0xc600f8021051a 0x12400987610012))))) (q (q (q (q (w 0x8414680c5001a 0x145c040400d803e 0x1c4320838702e6 0x21c17c81b70b6a) (w 0x25a4312835f120a 0x1834431828d143e 0x203425186b50d2a 0x15d435b88110182)) (q (w 0x4e23a827909ae 0x16d419781e51329 0x8c2ab80650086 0x23bc0c588551372) (w 0x64c08d812714ae 0x4c38687610576 0x1a14306880d0182 0x206434a85cf1022))) (q (q (w 0x1ad436086b70d7e 0xa3425184d70aea 0x6c004827908ea 0xc7c0a540138042) (w 0x28c0fd810f0642 0x135c4de82870e7a 0x2c0ce8069062e 0x1a43948009051a)) (q (w 0xa3400d80130022 0x4e00f8021033a 0x6444b683f70461 0x6040d6831905de) (w 0x15d4360883510fa 0x240ad825109ae 0x287c11b80690f0e 0x1dc439d871d00f2)))) (q (q (q (w 0x674146801b0026 0x1d82009c01f0042 0x84146803f0062 0x84004801b03fe) (w 0xedc0fd40318026 0x2d402c841507de 0x941aa847b013a 0xc7c014867504a2)) (q (w 0x26f43b587730642 0x44005801d0be6 0x6741468031062e 0x13940ff801f0042) (w 0x2e00d800d0026 0x27cc2aa829b0965 0x1b9437682b100aa 0x20d42e788630023))) (q (q (w 0x7040c986c10d6e 0x1c7437a8a1f097e 0x4c272800b0ee2 0x1d2005c01b001a) (w 0x1f4c02f400d8382 0x184435a869509ca 0x3a009c1c10d82 0x1ecc00287ab05fa)) (q (w 0x1600d800b0002 0x1cc286810709dd 0xc24056400f85ba 0x1e4400789010a82) (w 0x7cc16e8823078a 0xd34002877d0076 0x5ca002c00b0e5e 0x102c28b84991126))))))) (q (q (q (q (q (q (w 0x11d427885430a7a 0xa8428185070ed6 0x1a542d78a910cd2 0x1a1435b88630d6a) (w 0x135c2d3856f0d7e 0x2c2ad801b0012 0x1394002400f8522 0xaa002c01b09ae)) (q (w 0x762da847f08de 0x154414d80e30ca6 0x233c15a84e70542 0x218c34280330d76) (w 0x1afc35e86c9106a 0x23c35a86c10d6e 0x1e9c37380050ae2 0x6c0e285a70ab6))) (q (q (w 0xa002c00b05fa 0x7e005801b09ae 0x76071801d05d9 0x7402281770df1) (w 0xd6c2838787120e 0xa5c14d829d00e2 0xa844c785510aae 0x20a415a87770dc6)) (q (w 0x1b2441a88630d0a 0x1b0435b86bf0ce2 0x156c00f85710d6a 0x169c131801b038a) (w 0x1600282fd0016 0x1e9c37380cf0e25 0x20d40be871c803b 0x2426b85710d82)))) (q (q (q (w 0x156c1318005003a 0x2c17e801b0b4e 0x1dac3cc880a800b 0x75425e813d0a62) (w 0x53c174895509f2 0x59c379839d0c12 0xbec187829f03de 0x1b6c0ff825b0afa)) (q (w 0x1b2431888190ece 0x15c435f864b0d6a 0x2426b855b0b4e 0x2c08c801b0eca) (w 0x8c530401d800a 0x1f4c103838704f6 0x78445188d3025e 0x400e8729037a))) (q (q (w 0x1b0430886b50d2a 0x135c2ad85a70ae2 0x1400587650012 0x178a00ec1190036) (w 0x11d417f87550046 0x1afc342804d08de 0x26fc36086110242 0x156c2b886b50d92)) (q (w 0x543b8401f8b4e 0x1c40978507003e 0xc0c0de86c513aa 0x1d8401e85650e52) (w 0x16bc3b386db003a 0x15c435b88630946 0x2426b855b0b4e 0x6c002800b0eca))))) (q (q (q (q (w 0x5c28383fe803b 0x1d9c54882a1001e 0x1adc43186c10b9e 0x2426b855b0ae2) (w 0x5e00d800b0eca 0x64c23a80db0bad 0x1b042e781c70ee2 0x7438686b71022)) (q (w 0x169c2b886bf0d0a 0x1d9400484d70ab6 0x7e005801b000a 0x7fc00f800f0ee1) (w 0x502007c0050eca 0x3c39481bd09c2 0x18443b386db0002 0x156c2d385710d82))) (q (q (w 0x2c3b2800909ae 0x1400e870d0036 0xd5c0668060801f 0x7ac33c81270cfe) (w 0x296c36c805300d6 0x13c40d682210436 0x173c2d7876b002e 0x135c2ad85710d82)) (q (w 0xb64148801b0012 0x238a00bc00b0eca 0x194430080c3018e 0x128c32985bd005a) (w 0x7e26b85710d6a 0xfec00f85190455 0x15f400b80150066 0x1b6c16c817f00e2)))) (q (q (q (w 0x1af435a84a30ece 0x1afc342819304ce 0x135c2ad85a70ae2 0x6c00587650012) (w 0x1ca402d8770802b 0x1c340078761002a 0x2c3b385a7003a 0x184a002c01b000a)) (q (w 0x1afc2e788110d0a 0x169c45f86c10d6e 0x3e06d819308ea 0x4940cd826b006d) (w 0x16bc04c825504ae 0x10c410e401584a2 0x5cc260838303aa 0x13c422981370a2e))) (q (q (w 0x1ecc0ad840100e6 0x2c2ad80050f56 0x5e00d84d70946 0x15b200ec0990f2d) (w 0x7403984f10106 0xadc0028853033a 0x214c00b811d05be 0x1ad434a8001000a)) (q (w 0x5e00585a71322 0x400b80090069 0x37438940178016 0x264435a8819008e) (w 0x7615b800b0b4e 0x13c403b809b0e21 0x7e002800b0e32 0x2064023801d01ba)))))) (q (q (q (q (q (w 0x169c4c882b70d6a 0x204400b80ff0016 0x2c2d389910d6e 0x264435b8811120a) (w 0x5e00585a70036 0x135c0ea80af02e1 0x4dc296821f0a2e 0x1cc27882dd0902)) (q (w 0x1df401d815b0802 0x169c00d80050f56 0x13c4041401d8016 0x16bc001825700e6) (w 0x7416f803d0f06 0x1c4a00ec0050016 0x7a010c00b001e 0x214c00e8021001e))) (q (q (w 0xd8400b80050016 0x2c2d3855b0036 0x1d3c184807e802f 0x474446892d0e5a) (w 0x439e845301ce 0x1ad42d780c50e56 0x14128846b1022 0x169c26b856f0d6e)) (q (w 0x2c39780030ab6 0x3c384401d8036 0x6b40d3400f8016 0x7f407482590a86) (w 0x6bc007801d0e6a 0x6740ad85af0006 0x5c39886d30e5e 0x169c2ad80050036)))) (q (q (q (w 0x56c00a400f8016 0x21343b28015833a 0x170c0f38760802f 0x65c0c78643000e) (w 0x13c25083870312 0x145c20581730982 0x4dc13286950d0a 0x8d43b586b50d7e)) (q (w 0x128c26b86db0e1a 0x9442d7800308d6 0x1400d819d02b6 0x8400585a70ab6) (w 0x760028853002e 0x1c3200bc005002d 0x944235843301b6 0x1adc408836d000a))) (q (q (w 0x156c2d3801b0116 0x5c010801f8016 0x1ca40028853003a 0xb7c00a400f801e) (w 0x1c3c34015835e 0x1e7425086090312 0x99404d85170816 0x67400584f1026e)) (q (w 0x14128846b02b6 0x111a003c7b10b5e 0x76200bc961066a 0x20e43c3818905b2) (w 0x116400b87ef0002 0x1a1400a80070032 0x15c435a86bf0d92 0x16bc001846b09ae))))) (q (q (q (q (w 0x3c3d8873b04a2 0x169c2ad801b000a 0x3940e140038016 0x36006801a800f) (w 0x14f400b83b103f9 0x145c1c187730a7e 0x1d8402b88a30002 0x944028815b0b5e)) (q (w 0x254435a869503fe 0x156c00d85a70006 0x3400281af0016 0x600d800309ca) (w 0x1274471848303d1 0x7c0c980db0072 0x1042d785650e1a 0x304003800d033a))) (q (q (w 0x1400082b708ea 0x204435a869509ca 0x254435f86850d6e 0x156c00d85a70006) (w 0x11ac12840018016 0x20440028001101a 0x169c00189510d6e 0x6005855b0036)) (q (w 0x1394000800d0ec9 0x1dc4000c01b0006 0x360e08010800f 0x3e00d8a830005) (w 0x5fc39d87c50019 0x218c3ce800f0f0e 0x1adc17c88350b9e 0x64c45f80cf0d82)))) (q (q (w 0x1ec437a871d143e 0x6c000800b000e 0x400487b0801b 0x15c400980028013) (w 0x6c003800909ae 0x46400585a70ab6 0x97c0134003801a 0xc3c3802f000e)) (q (w 0x1400d800d0f62 0xe00585a70002 0x180010f7d 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h32 h44 h48 h56 h58 h60 h120 h122 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292839 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4161,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u37 (R u7 Z1974 7) 37),Z3467⟩,⟨Z289,Z1213,(R u48 Z2388 48),Z3758⟩,⟨Z519,Z1528,(R (R Z2748 u113 113) u125 125),Z3929⟩,⟨(R u71 Z746 71),(R (R Z1763 u106 106) u114 114),(R u57 Z3124 57),Z4037⟩⟩,⟨⟨(R u1 Z38 1),Z1022,(R u57 Z2074 57),Z3568⟩,⟨(R u7 Z335 7),(R u57 Z1250 57),(R u48 (R Z2461 u44 44) 48),Z3813⟩,⟨(R (R Z569 u28 28) u44 44),Z1583,(R u120 Z2833 120),(R Z3954 u114 114)⟩,⟨(R u1 Z821 1),(R Z1839 u44 44),(R Z3262 u123 123),(R Z4059 u114 114)⟩⟩,⟨⟨Z88,Z1096,Z2201,Z3644⟩,⟨Z387,(R Z1364 u28 28),Z2616,Z3864⟩,⟨(R Z625 u5 5),Z1635,(R u120 Z2910 120),Z3994⟩,⟨Z879,(R u37 Z1876 37),Z3328,(R Z4086 u106 106)⟩⟩,⟨⟨Z162,(R u71 Z1158 71),Z2299,Z3701⟩,⟨Z456,(R (R Z1443 u90 90) u124 124),Z2657,Z3906⟩,⟨(R u14 Z677 14),(R u37 (R u1 Z1678 1) 37),(R u60 (R u57 Z3003 57) 60),(R Z4017 u90 90)⟩,⟨Z926,(R u37 Z1910 37),Z3385,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z995 u28 28),(R u101 (R u71 Z2000 71) 101),Z3500⟩,⟨(R u7 Z304 7),(R u120 Z1221 120),Z2421,Z3775⟩,⟨Z526,Z1553,(R (R Z2777 u56 56) u62 62),Z3940⟩,⟨Z758,Z1788,(R u126 (R Z3208 u125 125) 126),Z4042⟩⟩,⟨⟨(R u1 Z44 1),Z1032,Z2126,Z3574⟩,⟨(R u7 Z341 7),Z1305,(R u57 Z2503 57),Z3825⟩,⟨Z577,Z1588,(R u120 Z2841 120),(R Z3981 u90 90)⟩,⟨(R u65 Z843 65),(R Z1844 u44 44),(R u126 (R u120 Z3292 120) 126),(R Z4066 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1119,(R Z2218 u105 105),Z3653⟩,⟨(R u65 Z424 65),Z1375,(R (R Z2641 u113 113) u123 123),Z3880⟩,⟨Z644,Z1643,(R u57 Z2921 57),Z4001⟩,⟨Z884,(R u101 Z1891 101),Z3335,(R Z4092 u114 114)⟩⟩,⟨⟨Z182,(R u71 Z1167 71),(R (R Z2325 u105 105) u125 125),Z3710⟩,⟨Z460,Z1470,(R u60 Z2667 60),(R Z3910 u32 32)⟩,⟨(R u7 Z714 7),Z1723,(R u57 Z3013 57),(R Z4021 u90 90)⟩,⟨Z940,(R u101 Z1932 101),Z3413,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1000,(R u48 Z2029 48),Z3515⟩,⟨(R u71 Z320 71),(R u120 Z1226 120),(R Z2433 u112 112),Z3782⟩,⟨Z538,Z1568,(R u126 (R u120 Z2794 120) 126),Z3944⟩,⟨(R u14 Z769 14),Z1814,Z3232,(R Z4050 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),Z1058,(R (R Z2141 u44 44) u58 58),Z3589⟩,⟨(R u71 Z362 71),(R (R Z1312 u28 28) u58 58),(R Z2563 u58 58),Z3840⟩,⟨Z595,Z1592,(R u120 Z2887 120),Z3985⟩,⟨Z866,Z1861,Z3317,(R (R Z4070 u32 32) u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1128,(R (R Z2222 u105 105) u123 123),Z3663⟩,⟨(R u14 Z446 14),(R (R Z1390 u89 89) u123 123),(R Z2645 u123 123),Z3896⟩,⟨(R u14 Z657 14),Z1654,(R u57 Z2925 57),Z4005⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1898 101),Z3351,Z4103⟩⟩,⟨⟨Z186,(R u71 Z1174 71),(R u14 Z2336 14),Z3716⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z1496 u89 89) u125 125),(R u120 Z2692 120),Z3916⟩,⟨(R u7 Z723 7),Z1728,(R u60 (R (R Z3074 u28 28) u58 58) 60),(R (R Z4025 u90 90) u106 106)⟩,⟨Z950,(R u101 Z1937 101),Z3432,(R (R Z4134 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1017,(R u120 Z2056 120),Z3536⟩,⟨(R u71 Z330 71),(R u57 Z1242 57),(R u48 (R Z2456 u44 44) 48),Z3789⟩,⟨Z546,(R Z1574 u32 32),Z2817,Z3948⟩,⟨Z790,Z1822,Z3236,Z4054⟩⟩,⟨⟨(R u65 Z68 65),(R Z1075 u69 69),(R Z2191 u44 44),Z3620⟩,⟨(R u71 Z368 71),Z1353,Z2595,Z3860⟩,⟨Z599,Z1598,(R u120 Z2896 120),Z3989⟩,⟨Z875,Z1867,Z3322,(R Z4078 u32 32)⟩⟩,⟨⟨Z157,(R u7 Z1146 7),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3674⟩,⟨(R u14 Z452 14),Z1425,Z2650,Z3902⟩,⟨(R u14 Z671 14),Z1658,(R (R u57 Z2929 57) u58 58),Z4009⟩,⟨Z919,Z1905,Z3373,(R Z4108 u114 114)⟩⟩,⟨⟨(R u14 Z261 14),Z1183,(R u14 Z2347 14),Z3733⟩,⟨Z503,(R u14 Z1506 14),(R u37 Z2716 37),Z3923⟩,⟨(R u71 Z739 71),Z1735,(R u57 Z3116 57),(R Z4033 u90 90)⟩,⟨Z964,Z1957,Z3443,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),Z3479⟩,⟨(R (R Z294 u69 69) u78 78),(R u120 Z1215 120),(R u48 Z2392 48),Z3760⟩,⟨Z522,(R u126 Z1530 126),Z2753,Z3930⟩,⟨(R u71 Z748 71),Z1765,(R u126 (R u122 Z3201 122) 126),Z4038⟩⟩,⟨⟨(R u1 Z39 1),Z1023,(R u57 Z2076 57),Z3569⟩,⟨(R u7 Z338 7),(R u57 Z1251 57),(R u57 Z2490 57),Z3820⟩,⟨(R (R Z570 u28 28) u44 44),Z1584,(R u120 Z2834 120),Z3955⟩,⟨(R u1 Z823 1),(R Z1840 u44 44),(R (R Z3263 u123 123) u125 125),Z4060⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1100,Z2203,Z3645⟩,⟨(R u1 Z396 1),(R Z1365 u28 28),Z2618,Z3866⟩,⟨Z637,Z1636,(R u120 Z2911 120),Z3998⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),Z3330,Z4087⟩⟩,⟨⟨Z163,(R u71 Z1161 71),(R u101 Z2304 101),Z3703⟩,⟨(R u14 Z457 14),(R (R Z1444 u90 90) u124 124),(R u60 Z2661 60),Z3907⟩,⟨(R u14 Z678 14),(R u101 (R u65 Z1692 65) 101),(R u57 Z3010 57),(R Z4018 u90 90)⟩,⟨Z928,(R u37 Z1911 37),Z3386,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z996 u28 28),Z2011,Z3505⟩,⟨(R u7 Z314 7),Z1222,Z2427,Z3776⟩,⟨Z529,Z1564,(R u126 (R u120 Z2781 120) 126),Z3941⟩,⟨(R u14 Z759 14),Z1791,Z3211,(R Z4044 u114 114)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1044 u5 5),Z2135,Z3575⟩,⟨(R u7 Z342 7),(R Z1309 u28 28),Z2557,Z3830⟩,⟨Z592,Z1589,Z2850,Z3982⟩,⟨(R u65 Z849 65),Z1849,(R u126 Z3294 126),(R Z4067 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1124,(R (R Z2219 u105 105) u123 123),Z3656⟩,⟨(R (R Z436 u89 89) u105 105),Z1384,(R (R Z2642 u113 113) u123 123),Z3881⟩,⟨(R (R Z647 u69 69) u78 78),Z1646,(R u57 Z2922 57),(R Z4002 u32 32)⟩,⟨Z902,(R u101 Z1892 101),Z3337,Z4094⟩⟩,⟨⟨Z183,(R u71 Z1169 71),Z2329,Z3712⟩,⟨Z464,Z1472,(R u120 Z2679 120),Z3913⟩,⟨(R u7 Z716 7),Z1724,(R u57 Z3014 57),(R Z4022 u90 90)⟩,⟨Z945,(R u101 Z1933 101),Z3422,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1002,(R Z2034 u56 56),Z3521⟩,⟨(R u71 Z321 71),(R u120 Z1227 120),(R u48 Z2439 48),Z3783⟩,⟨Z540,Z1569,(R u120 Z2795 120),(R Z3945 u32 32)⟩,⟨(R u48 (R u14 Z771 14) 48),Z1817,Z3233,Z4051⟩⟩,⟨⟨(R u65 Z64 65),(R Z1070 u69 69),(R (R Z2143 u44 44) u58 58),Z3599⟩,⟨(R u71 Z364 71),(R Z1313 u58 58),(R Z2565 u58 58),Z3854⟩,⟨Z596,Z1594,(R u120 Z2888 120),Z3986⟩,⟨Z868,Z1862,Z3318,(R Z4071 u32 32)⟩⟩,⟨⟨Z141,(R u7 Z1137 7),Z2258,Z3665⟩,⟨(R u14 Z447 14),(R (R Z1391 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3899⟩,⟨(R u14 Z664 14),Z1655,(R u57 Z2926 57),Z4006⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1899 101),Z3352,Z4104⟩⟩,⟨⟨Z187,(R u71 Z1175 71),(R u48 Z2340 48),Z3718⟩,⟨Z493,(R (R Z1498 u89 89) u125 125),(R (R Z2697 u114 114) u124 124),Z3920⟩,⟨Z728,Z1729,(R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60),(R Z4026 u90 90)⟩,⟨Z952,(R u101 Z1938 101),Z3433,(R Z4135 u106 106)⟩⟩⟩,⟨⟨⟨Z35,Z1018,(R Z2059 u112 112),Z3545⟩,⟨(R u71 Z331 71),(R u57 Z1244 57),(R u48 (R Z2457 u44 44) 48),Z3792⟩,⟨Z547,Z1580,Z2821,Z3950⟩,⟨Z801,Z1825,(R (R Z3258 u123 123) u125 125),Z4055⟩⟩,⟨⟨(R u65 Z69 65),Z1076,(R Z2193 u44 44),Z3632⟩,⟨(R u71 Z369 71),Z1358,Z2606,Z3861⟩,⟨(R u14 Z602 14),Z1605,(R u120 Z2906 120),(R Z3990 u106 106)⟩,⟨Z876,Z1868,Z3323,Z4079⟩⟩,⟨⟨Z158,(R u7 Z1148 7),Z2276,Z3675⟩,⟨(R u14 Z453 14),Z1426,Z2651,(R Z3903 u90 90)⟩,⟨(R u14 Z673 14),(R u37 (R u1 Z1666 1) 37),(R u60 (R u57 Z3000 57) 60),(R Z4011 u114 114)⟩,⟨Z921,(R u37 Z1906 37),Z3375,Z4109⟩⟩,⟨⟨(R u14 Z264 14),Z1194,(R (R (R Z2377 u78 78) u106 106) u112 112),Z3750⟩,⟨Z509,(R u14 Z1508 14),Z2722,Z3924⟩,⟨(R u71 Z740 71),Z1737,(R u57 Z3117 57),Z4034⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),Z3445,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z992 u28 28),(R u101 (R u71 Z1997 71) 101),Z3483⟩,⟨(R (R Z295 u69 69) u78 78),(R u120 Z1217 120),Z2408,Z3762⟩,⟨Z523,(R u126 Z1535 126),Z2760,Z3937⟩,⟨(R u71 Z749 71),Z1773,(R u126 (R u122 Z3202 122) 126),Z4040⟩⟩,⟨⟨(R u1 Z41 1),Z1025,(R u57 Z2080 57),Z3570⟩,⟨(R u7 Z339 7),(R u57 Z1253 57),(R u57 Z2493 57),Z3823⟩,⟨(R (R Z571 u28 28) u44 44),Z1585,(R u120 Z2837 120),Z3959⟩,⟨Z833,(R Z1842 u44 44),Z3264,Z4064⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1101,Z2214,Z3647⟩,⟨(R u1 Z398 1),(R Z1366 u28 28),Z2619,Z3868⟩,⟨Z638,Z1638,(R u57 Z2919 57),(R Z3999 u90 90)⟩,⟨Z882,(R u101 Z1889 101),Z3331,Z4088⟩⟩,⟨⟨Z164,(R u71 Z1163 71),(R u101 Z2311 101),Z3707⟩,⟨(R u14 Z458 14),Z1447,(R u60 Z2662 60),Z3908⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R u57 Z3011 57),(R (R Z4019 u32 32) u90 90)⟩,⟨Z932,(R u37 Z1913 37),Z3388,(R Z4121 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z997,(R u48 Z2022 48),Z3506⟩,⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1223 120),(R Z2430 u112 112),Z3778⟩,⟨Z531,Z1565,(R u120 Z2783 120),(R Z3942 u90 90)⟩,⟨(R u48 (R u14 Z762 14) 48),Z1799,Z3226,Z4045⟩⟩,⟨⟨Z61,Z1051,(R (R Z2138 u44 44) u58 58),Z3578⟩,⟨(R u7 Z343 7),(R (R Z1310 u28 28) u58 58),Z2560,Z3833⟩,⟨Z593,Z1590,Z2858,Z3983⟩,⟨Z864,Z1852,(R u120 Z3299 120),(R Z4068 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1125,(R (R Z2220 u105 105) u123 123),Z3658⟩,⟨Z440,(R Z1388 u89 89),(R Z2643 u113 113),Z3883⟩,⟨(R (R Z649 u69 69) u78 78),Z1651,(R u57 Z2923 57),Z4003⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 Z1895 101),Z3338,Z4101⟩⟩,⟨⟨Z184,(R u71 Z1171 71),(R u48 Z2330 48),Z3713⟩,⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z1473,(R u120 Z2680 120),Z3914⟩,⟨(R u7 Z720 7),Z1726,(R u57 Z3015 57),(R Z4023 u90 90)⟩,⟨Z947,(R u101 Z1934 101),Z3424,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1004,(R u120 Z2049 120),Z3531⟩,⟨(R u71 Z327 71),(R u120 Z1228 120),(R u48 Z2449 48),Z3784⟩,⟨Z541,Z1571,(R u126 Z2799 126),Z3946⟩,⟨(R u48 (R u14 Z773 14) 48),Z1818,Z3234,Z4052⟩⟩,⟨⟨(R u65 Z65 65),(R Z1072 u69 69),Z2170,Z3610⟩,⟨(R u71 Z365 71),(R (R Z1314 u28 28) u58 58),(R Z2567 u58 58),Z3858⟩,⟨Z597,Z1595,(R u120 Z2889 120),Z3987⟩,⟨Z871,Z1865,Z3319,(R (R Z4073 u32 32) u114 114)⟩⟩,⟨⟨Z155,(R u7 Z1139 7),(R (R (R Z2270 u106 106) u112 112) u124 124),Z3666⟩,⟨Z450,(R Z1392 u123 123),Z2647,Z3900⟩,⟨(R u14 Z665 14),Z1656,(R u57 Z2927 57),Z4007⟩,⟨Z917,(R u101 Z1901 101),Z3353,(R Z4105 u106 106)⟩⟩,⟨⟨Z188,Z1177,(R u48 (R u14 Z2342 14) 48),Z3719⟩,⟨Z496,Z1500,(R u37 Z2703 37),(R Z3921 u106 106)⟩,⟨(R u71 Z733 71),Z1732,(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),(R (R Z4028 u90 90) u114 114)⟩,⟨Z958,(R u101 Z1939 101),Z3437,(R Z4139 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1019,(R u57 Z2067 57),Z3563⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1245 57),(R u48 (R Z2458 u44 44) 48),Z3801⟩,⟨Z548,Z1581,(R Z2829 u56 56),(R Z3951 u106 106)⟩,⟨(R (R Z806 u78 78) u112 112),Z1831,(R (R Z3259 u123 123) u125 125),(R Z4056 u106 106)⟩⟩,⟨⟨(R u65 Z71 65),Z1092,(R Z2194 u44 44),Z3633⟩,⟨(R u71 Z370 71),(R Z1362 u28 28),Z2613,Z3862⟩,⟨(R u14 Z605 14),Z1633,(R u120 Z2907 120),Z3991⟩,⟨Z877,Z1869,Z3324,Z4080⟩⟩,⟨⟨Z160,(R u7 Z1149 7),(R u37 Z2278 37),Z3689⟩,⟨Z454,Z1428,(R u60 Z2655 60),(R Z3904 u90 90)⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1672 1) 37),(R u60 (R u57 Z3001 57) 60),Z4012⟩,⟨Z922,(R u37 Z1907 37),Z3382,Z4113⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z1206 u32 32) u56 56),Z2382,Z3752⟩,⟨Z512,(R u14 Z1517 14),(R u101 Z2729 101),(R Z3927 u114 114)⟩,⟨(R u71 Z742 71),Z1751,(R u57 Z3118 57),(R Z4035 u32 32)⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),Z3456,(R Z4153 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z994 u28 28),(R u101 (R u71 Z1999 71) 101),Z3486⟩,⟨(R (R Z298 u69 69) u78 78),Z1219,Z2420,Z3763⟩,⟨Z525,(R u126 Z1541 126),Z2772,Z3938⟩,⟨(R u71 Z751 71),Z1787,(R u126 Z3204 126),(R Z4041 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),Z1028,Z2086,Z3572⟩,⟨(R u7 Z340 7),(R u57 Z1254 57),(R u57 Z2497 57),Z3824⟩,⟨(R (R Z572 u28 28) u44 44),Z1586,(R u120 Z2839 120),Z3980⟩,⟨(R u65 Z840 65),(R Z1843 u44 44),(R u60 (R u48 Z3270 48) 60),(R Z4065 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1102,(R (R Z2217 u105 105) u123 123),Z3651⟩,⟨(R u1 Z402 1),Z1372,Z2639,Z3875⟩,⟨Z641,Z1642,(R u57 Z2920 57),Z4000⟩,⟨Z883,(R u101 Z1890 101),Z3333,(R Z4091 u114 114)⟩⟩,⟨⟨Z181,(R u71 Z1165 71),(R u101 Z2317 101),Z3708⟩,⟨(R u14 Z459 14),Z1469,Z2663,(R Z3909 u32 32)⟩,⟨(R u7 Z713 7),Z1712,(R u57 Z3012 57),(R Z4020 u90 90)⟩,⟨Z935,Z1931,Z3390,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z999,(R u48 Z2026 48),Z3512⟩,⟨(R u71 Z319 71),Z1225,(R Z2432 u112 112),Z3780⟩,⟨Z535,Z1566,(R u126 (R u120 Z2793 120) 126),Z3943⟩,⟨(R u48 Z765 48),Z1813,Z3231,Z4049⟩⟩,⟨⟨(R u65 Z62 65),Z1054,(R (R Z2140 u44 44) u58 58),Z3579⟩,⟨(R u7 Z344 7),(R (R Z1311 u28 28) u58 58),(R Z2562 u58 58),Z3835⟩,⟨Z594,Z1591,(R u120 Z2886 120),(R Z3984 u32 32)⟩,⟨Z865,Z1859,(R u126 (R u120 Z3305 120) 126),(R Z4069 u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1126,(R Z2221 u123 123),Z3661⟩,⟨Z443,(R (R Z1389 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3895⟩,⟨(R u14 Z653 14),Z1653,(R u57 Z2924 57),Z4004⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1896 101),Z3339,Z4102⟩⟩,⟨⟨Z185,(R u71 Z1172 71),(R u48 (R u14 Z2333 14) 48),Z3715⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z1495 u89 89) u125 125),Z2683,Z3915⟩,⟨(R u7 Z722 7),Z1727,(R u60 (R (R Z3073 u44 44) u58 58) 60),(R Z4024 u90 90)⟩,⟨Z948,(R u101 Z1936 101),Z3427,(R Z4132 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1008,(R u120 Z2053 120),Z3534⟩,⟨(R u71 Z328 71),(R u57 Z1239 57),(R u48 Z2450 48),Z3786⟩,⟨Z545,Z1572,Z2806,Z3947⟩,⟨(R u48 Z776 48),Z1819,Z3235,Z4053⟩⟩,⟨⟨(R u65 Z67 65),(R Z1074 u69 69),Z2185,Z3613⟩,⟨(R u71 Z367 71),Z1341,Z2594,Z3859⟩,⟨Z598,Z1597,(R u120 Z2895 120),Z3988⟩,⟨Z873,Z1866,Z3321,(R Z4074 u32 32)⟩⟩,⟨⟨Z156,(R u7 Z1145 7),(R (R (R Z2272 u106 106) u112 112) u124 124),Z3670⟩,⟨(R u14 Z451 14),(R (R Z1393 u89 89) u123 123),(R u60 Z2649 60),Z3901⟩,⟨(R u14 Z668 14),Z1657,(R u57 Z2928 57),(R Z4008 u106 106)⟩,⟨Z918,(R u101 (R Z1904 u69 69) 101),Z3359,Z4106⟩⟩,⟨⟨Z247,Z1182,(R u48 (R u14 Z2344 14) 48),Z3722⟩,⟨Z499,Z1505,(R u37 Z2712 37),(R Z3922 u106 106)⟩,⟨(R u71 Z736 71),Z1734,(R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60),(R Z4029 u90 90)⟩,⟨Z961,(R u101 Z1940 101),Z3439,(R Z4141 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1021,(R u57 Z2070 57),Z3564⟩,⟨Z334,(R u57 Z1248 57),(R u48 (R Z2460 u44 44) 48),Z3803⟩,⟨(R Z567 u28 28),Z1582,(R Z2830 u56 56),Z3952⟩,⟨(R u1 Z814 1),Z1834,(R (R Z3260 u123 123) u125 125),Z4057⟩⟩,⟨⟨Z87,Z1095,(R Z2195 u44 44),Z3635⟩,⟨Z386,(R Z1363 u28 28),Z2615,Z3863⟩,⟨(R u14 Z609 14),Z1634,(R u120 Z2909 120),(R Z3993 u114 114)⟩,⟨Z878,Z1870,Z3327,(R Z4085 u106 106)⟩⟩,⟨⟨Z161,Z1151,(R u37 Z2294 37),Z3696⟩,⟨Z455,Z1437,(R u60 Z2656 60),Z3905⟩,⟨(R u14 Z675 14),(R u37 (R u1 Z1677 1) 37),(R u60 (R u57 Z3002 57) 60),Z4016⟩,⟨Z924,(R u37 Z1908 37),Z3384,(R Z4114 u106 106)⟩⟩,⟨⟨(R Z270 u5 5),Z1210,(R u48 Z2385 48),Z3756⟩,⟨Z515,(R (R Z1522 u32 32) u62 62),(R u101 Z2742 101),(R Z3928 u114 114)⟩,⟨(R u71 Z745 71),(R (R Z1759 u106 106) u114 114),(R u57 Z3123 57),Z4036⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z3458,(R Z4157 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
