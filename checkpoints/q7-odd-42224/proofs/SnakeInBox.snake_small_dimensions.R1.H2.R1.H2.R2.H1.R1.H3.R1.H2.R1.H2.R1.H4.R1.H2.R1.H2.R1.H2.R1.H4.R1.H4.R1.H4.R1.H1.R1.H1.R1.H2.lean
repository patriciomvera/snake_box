import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1892455) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 2056379) (lf 11611185315) (lf 11611185315)) (node (lf 4362543129) (lf 3383707) (lf 4362543129) (lf 4362543129)) (lf 14832787653)) (node (node (lf 14027202705) (lf 16175145191) (lf 14027202705) (lf 14027202705)) (node (lf 8560118009301034123428) (lf 140753327849660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738221912093) (lf 92369177608216) (lf 35738221912093) (lf 35738221912093)) (lf 1777753)) (node (node (lf 1220741) (lf 16175177933) (lf 1220741) (lf 1220741)) (node (lf 62126769446953) (lf 3424537) (lf 62126769446953) (lf 62126769446953)) (node (lf 11806208975238779568176) (lf 105564391079976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 14698569883)) (node (node (lf 120409073901723) (lf 2056419) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442500244) (lf 3375457) (lf 103366442500244) (lf 103366442500244)) (node (lf 15436792007) (lf 131954281152576) (lf 15436792007) (lf 15436792007)) (lf 12986944728738600517664))) (node (node (node (lf 10000375941) (lf 9076843046387410583718) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 16846119099) (lf 11342749829) (lf 11342749829)) (node (lf 12416639129) (lf 1376296) (lf 12416639129) (lf 12416639129)) (lf 118761350267028)) (node (node (lf 10403111059) (lf 16175145161) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 17249067249) (lf 102816082649251) (lf 102816082649251)) (node (lf 12685107357) (lf 117657945423896) (lf 12685107357) (lf 12685107357)) (lf 6510288969)) (node (node (lf 963870386419859607) (lf 132507192090855) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1466531) (lf 3359031) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 105564659515436) (lf 141300197728441) (lf 141300197728441)) (lf 15101305051)) (node (node (lf 10671579287) (lf 1728691) (lf 10671579287) (lf 10671579287)) (node (lf 1499191) (lf 3359079) (lf 1499191) (lf 1499191)) (node (lf 1925339) (lf 131954818023496) (lf 1925339) (lf 1925339)) (lf 1859747))) (node (node (node (lf 92919001325701) (lf 7584161895) (lf 92919001325701) (lf 92919001325701)) (node (lf 127004935774371) (lf 17248919773) (lf 127004935774371) (lf 127004935774371)) (node (lf 864792845495894168) (lf 1572928) (lf 864792845495894168) (lf 864792845495894168)) (lf 188022797303895)) (node (node (lf 10268876947) (lf 15906726059) (lf 10268876947) (lf 10268876947)) (node (lf 8707709976289488486564) (lf 17248952513) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12684992669) (lf 100066027552796) (lf 12684992669) (lf 12684992669)) (lf 14564384969)) (node (node (lf 88520954929301) (lf 13577312605488510992432) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 3359035) (lf 12550824083) (lf 12550824083)) (node (lf 13758963909) (lf 109963377180726) (lf 13758963909) (lf 13758963909)) (lf 1810637)) (node (node (lf 53330676293661) (lf 17114783927) (lf 53330676293661) (lf 53330676293661)) (node (lf 170428463513655) (lf 3457393) (lf 170428463513655) (lf 170428463513655)) (node (lf 62128917192777) (lf 139652339056726) (lf 62128917192777) (lf 62128917192777)) (lf 15906709701))) (node (node (node (lf 918828892453707908) (lf 7584161865) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1035927981531652258) (lf 140754267504860) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9224218816401005428890) (lf 1884262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076798002144061571222)) (node (node (lf 10268876933) (lf 16175177963) (lf 10268876933) (lf 10268876933)) (node (lf 12819226795) (lf 3482023) (lf 12819226795) (lf 12819226795)) (node (lf 69823350956087) (lf 123155772080156) (lf 69823350956087) (lf 69823350956087)) (lf 14564270233)) (node (node (lf 7969822190145161560200) (lf 9445818464107210014896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685090981) (lf 3490121) (lf 12685090981) (lf 12685090981)) (node (lf 1613957) (lf 109963645616186) (lf 1613957) (lf 1613957)) (lf 140202833862875)) (node (node (lf 8338730055520019054755) (lf 206715166064696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362543159) (lf 3449251) (lf 4362543159) (lf 4362543159)) (lf 1794259) (lf 129757943185572)))) (node (node (node (node (lf 1335429) (lf 196819964199015) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 17114816747) (lf 1351843) (lf 1351843)) (node (lf 3825541145) (lf 3441023) (lf 3825541145) (lf 3825541145)) (lf 14832672917)) (node (node (lf 7674638256168252833928) (lf 15638257865) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8560081976655523119240) (lf 2089087) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953559227) (lf 100065759117336) (lf 12953559227) (lf 12953559227)) (lf 6510288983)) (node (node (lf 100615582834835) (lf 1941709) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849705) (lf 3522841) (lf 132503030849705) (lf 132503030849705)) (node (lf 11806208975238779568160) (lf 109962437656616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16846119067)) (node (node (lf 120409073868947) (lf 2056403) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167016476820) (lf 3440993) (lf 101167016476820) (lf 101167016476820)) (node (lf 1477237858288402505) (lf 117661166649416) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 9445746397716005191840))) (node (node (node (lf 11074183301) (lf 9076870068535266164902) (lf 11074183301) (lf 11074183301)) (node (lf 1417381) (lf 17249034477) (lf 1417381) (lf 1417381)) (node (lf 12953526441) (lf 1409068) (lf 12953526441) (lf 12953526441)) (lf 120960373522580)) (node (node (lf 12013756563) (lf 16175145129) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 17249067233) (lf 129205167022243) (lf 129205167022243)) (node (lf 1581245) (lf 139648178307096) (lf 1581245) (lf 1581245)) (lf 6510288921)) (node (node (lf 963870386419851410) (lf 140203773485287) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466515) (lf 3424567) (lf 1466515) (lf 1466515)) (node (lf 141300197695665) (lf 109962706092076) (lf 141300197695665) (lf 141300197695665)) (lf 1810651)) (node (node (lf 14966579351) (lf 1126035161941164210) (lf 14966579351) (lf 14966579351)) (node (lf 170428463513655) (lf 3424615) (lf 170428463513655) (lf 170428463513655)) (node (lf 15705260236) (lf 139651399532616) (lf 15705260236) (lf 15705260236)) (lf 15638225093))) (node (node (node (lf 110512261243017) (lf 62129454243881) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 17248919741) (lf 127005875314855) (lf 127005875314855)) (node (lf 1414164371881811994) (lf 1638472) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 135804250415255)) (node (node (lf 10268876947) (lf 16040943787) (lf 10268876947) (lf 10268876947)) (node (lf 8707709976289488437388) (lf 17248821441) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1564735) (lf 102265050841116) (lf 1564735) (lf 1564735)) (lf 14564384921)) (node (node (lf 101715094446217) (lf 13577312604388730732592) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416606373) (lf 3375425) (lf 12416606373) (lf 12416606373)) (node (lf 13758963909) (lf 117659958689846) (lf 13758963909) (lf 13758963909)) (lf 1810589)) (node (node (lf 53330676293657) (lf 16577781975) (lf 53330676293657) (lf 53330676293657)) (node (lf 9076653869361651925142) (lf 3482023) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1080987069898653896) (lf 15637979301))) (node (node (node (lf 1302673) (lf 7584161833) (lf 1302673) (lf 1302673)) (node (lf 1384489) (lf 140754267504828) (lf 1384489) (lf 1384489)) (node (lf 1548349) (lf 1966192) (lf 1548349) (lf 1548349)) (lf 9076770979996205891734)) (node (node (lf 10268876933) (lf 16175177963) (lf 10268876933) (lf 10268876933)) (node (lf 35737416605737) (lf 3514795) (lf 35737416605737) (lf 35737416605737)) (node (lf 69823216705591) (lf 126454307012636) (lf 69823216705591) (lf 69823216705591)) (lf 1008925627905540248)) (node (node (lf 1269787) (lf 2023651) (lf 1269787) (lf 1269787)) (node (lf 12685090965) (lf 3359063) (lf 12685090965) (lf 12685090965)) (node (lf 127008023060679) (lf 117660227125306) (lf 127008023060679) (lf 127008023060679)) (lf 140202833862871)) (node (node (lf 1351717) (lf 2089211) (lf 1351717) (lf 1351717)) (node (lf 3825655849) (lf 3473785) (lf 3825655849) (lf 3825655849)) (lf 1728659) (lf 127558517031076)))) (node (node (node (node (lf 1335443) (lf 24025825383) (lf 1335443) (lf 1335443)) (node (lf 11342749829) (lf 17114816731) (lf 11342749829) (lf 11342749829)) (node (lf 12953526455) (lf 1245208) (lf 12953526455) (lf 12953526455)) (lf 120960776290500)) (node (node (lf 10134659219) (lf 15638257833) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 210015244632126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12685107357) (lf 105563317338136) (lf 12685107357) (lf 12685107357)) (lf 5973401673)) (node (node (lf 118209782161559) (lf 1941677) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499315) (lf 3424553) (lf 1499315) (lf 1499315)) (node (lf 11806208975238511067168) (lf 117659019165736) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9224371956933029675162)) (node (node (lf 1286173) (lf 1859795) (lf 1286173) (lf 1286173)) (node (lf 103366039732372) (lf 3490145) (lf 103366039732372) (lf 103366039732372)) (node (lf 12101532535098593321028) (lf 123158724870216) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1892579))) (node (node (node (lf 13221666949) (lf 9076870067985174806694) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 17249034461) (lf 11611185285) (lf 11611185285)) (node (lf 12953526425) (lf 1490998) (lf 12953526425) (lf 12953526425)) (lf 120960776175764)) (node (node (lf 7748434236364146507923) (lf 15638012073) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 17249067201) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1548461) (lf 92369446043676) (lf 1548461) (lf 1548461)) (lf 5973286937)) (node (node (lf 10330573028833030774804) (lf 1144046262788374702) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12282388643) (lf 3473719) (lf 12282388643) (lf 12282388643)) (node (lf 141300197695649) (lf 102266795671606) (lf 141300197695649) (lf 141300197695649)) (lf 14832853149)) (node (node (lf 35736342732825) (lf 17114783975) (lf 35736342732825) (lf 35736342732825)) (node (lf 170428463513655) (lf 3457383) (lf 170428463513655) (lf 170428463513655)) (node (lf 14832738501) (lf 123159664394326) (lf 14832738501) (lf 14832738501)) (lf 15906660517))) (node (node (node (lf 900812294115631236) (lf 7047274569) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 127005875298467) (lf 17248788669) (lf 127005875298467) (lf 127005875298467)) (node (lf 9224227824150620029098) (lf 1753174) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076798002144061571270)) (node (node (lf 10537312403) (lf 9224444023324234498218) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 1157564758318907584) (lf 16040468655) (lf 16040468655)) (node (lf 35738356244535) (lf 109961632350236) (lf 35738356244535) (lf 35738356244535)) (lf 15101272265)) (node (node (lf 7969822190145161576596) (lf 141303419314353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416606357) (lf 3440961) (lf 12416606357) (lf 12416606357)) (node (lf 1646789) (lf 131953610063926) (lf 1646789) (lf 1646789)) (lf 1826911)) (node (node (lf 11476983971) (lf 16577781943) (lf 11476983971) (lf 11476983971)) (node (lf 1515577) (lf 3375481) (lf 1515577) (lf 1515577)) (lf 1008921229187940496) (lf 15906414757))) (node (node (node (lf 11678236816) (lf 62129453998121) (lf 11678236816) (lf 11678236816)) (node (lf 10920940896786848227364) (lf 140754267373756) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 35738222026797) (lf 2080894) (lf 35738222026797) (lf 35738222026797)) (lf 9076798002144061472918)) (node (node (lf 1253525) (lf 1941739) (lf 1253525) (lf 1253525)) (node (lf 62125695672361) (lf 3547567) (lf 62125695672361) (lf 62125695672361)) (node (lf 1581121) (lf 131951865233436) (lf 1581121) (lf 1581121)) (lf 16846135515)) (node (node (lf 102814874558611) (lf 2023635) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416491669) (lf 3424599) (lf 12416491669) (lf 12416491669)) (node (lf 14362935495) (lf 109964048269376) (lf 14362935495) (lf 14362935495)) (lf 140202699612375)) (node (node (lf 11342749859) (lf 2056427) (lf 11342749859) (lf 11342749859)) (node (lf 3825655833) (lf 3506553) (lf 3825655833) (lf 3825655833)) (lf 14430134419) (lf 129757540286628)))) (node (node (node (node (lf 10872832132) (lf 8781695141208057757862) (lf 10872832132) (lf 10872832132)) (node (lf 1384613) (lf 16846250171) (lf 1384613) (lf 1384613)) (node (lf 12416639145) (lf 1277980) (lf 12416639145) (lf 12416639145)) (lf 120960776290452)) (node (node (lf 10403094675) (lf 132506789404841) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 210015244501054) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1548475) (lf 109961363914776) (lf 1548475) (lf 1548475)) (lf 5973401625)) (node (node (lf 819742003801809042) (lf 69826572574823) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1532083) (lf 3457321) (lf 1532083) (lf 1532083)) (node (lf 11806208974138999439392) (lf 102266124582956) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1810525)) (node (node (lf 10805829783) (lf 1859763) (lf 10805829783) (lf 10805829783)) (node (lf 103366442385556) (lf 3514795) (lf 103366442385556) (lf 103366442385556)) (node (lf 8560262138234951729288) (lf 126457259802696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925347))) (node (node (node (lf 13221798021) (lf 1908841) (lf 13221798021) (lf 13221798021)) (node (lf 1351813) (lf 17249034429) (lf 1351813) (lf 1351813)) (node (lf 12416524441) (lf 1523770) (lf 12416524441) (lf 12416524441)) (lf 1761367)) (node (node (lf 1220629) (lf 1080992019110232232) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 17248952545) (lf 1417261) (lf 1417261)) (node (lf 1548445) (lf 94568469331996) (lf 1548445) (lf 1548445)) (lf 15101272279)) (node (node (lf 1261056277933719577) (lf 1974385) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12282388627) (lf 3522871) (lf 12282388627) (lf 12282388627)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (lf 1843421)) (node (node (lf 53328528777241) (lf 17114783959) (lf 53328528777241) (lf 53328528777241)) (node (lf 20804206647) (lf 3441009) (lf 20804206647) (lf 20804206647)) (node (lf 15906480325) (lf 131955757547606) (lf 15906480325) (lf 15906480325)) (lf 15235326117))) (node (node (node (lf 900812294652502148) (lf 7047274537) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 819750800968704162) (lf 15906611389) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 9224227824150620029082) (lf 1835104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8191327264458147414166)) (node (node (lf 1220755) (lf 1941613) (lf 1220755) (lf 1220755)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (node (lf 69823350956091) (lf 117658213859356) (lf 69823350956091) (lf 69823350956091)) (lf 15101272217)) (node (node (lf 7969822186296669536392) (lf 9445818464107210014928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12013838485) (lf 3506497) (lf 12013838485) (lf 12013838485)) (node (lf 1679557) (lf 105565599039546) (lf 1679557) (lf 1679557)) (lf 69825498701911)) (node (node (lf 12013887651) (lf 16577650871) (lf 12013887651) (lf 12013887651)) (node (lf 35737953558569) (lf 3424633) (lf 35737953558569) (lf 35737953558569)) (lf 1761491) (lf 129757943185604))) (node (node (node (lf 10805715081) (lf 7047028777) (lf 10805715081) (lf 10805715081)) (node (lf 10920940896786848227364) (lf 137454792966332) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 35738222026781) (lf 85772107743256) (lf 35738222026781) (lf 35738222026781)) (lf 9076798001593970114710)) (node (node (lf 1286293) (lf 1974509) (lf 1286293) (lf 1286293)) (node (lf 62126769446957) (lf 3383707) (lf 62126769446957) (lf 62126769446957)) (node (lf 96716463925156082222497824) (lf 100066832859176) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 14832853147)) (node (node (lf 120409073885339) (lf 2023603) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442500260) (lf 3539287) (lf 103366442500260) (lf 103366442500260)) (node (lf 15436677319) (lf 117660629778496) (lf 15436677319) (lf 15436677319)) (lf 1843297)) (node (node (lf 11342749859) (lf 2056411) (lf 11342749859) (lf 11342749859)) (node (lf 4362543145) (lf 3539321) (lf 4362543145) (lf 4362543145)) (lf 14698569875) (lf 129757942939812)))))
set_option maxRecDepth 524288 in
private def p2471845 : Prog := (q (q (ReplayFast.packedGroup 6 0x9c016c38d00ee099c14980de804f00b41b48029004e0ea401b813e805b00241cb8043064e04040148027055e08fc1b2807300ee021c04583a906860d2c065803702f602ec0708145052a0b4c0c58187057e07bc0dd82d104d6064c0164077871a07fc13381e902b2038c017c037000d00260218327020200a4013820f005e0da4157823f045609541b2834300e606ac13c82f7056e0b540a281430176046c1a5808b016602c406f80e7001201dc0658006805f00a40138043064e00bc0368335025e00fc09f80e6805f083c0148027005e08941b38247054a016e18182b705d6080a017c13d0546093c15a81cf041e010c19381010052009c1a1822f018207940a282d305aa0afc15b82f704f206840d3836302ee09cc017818506a207cc0f880c507560a3c06f402781ba04cc09b83590502049c07080df022e009c1d4404380b6036c1ae8029007a037409980e101c6049c1d48359026e04d41b5835104e2010c07940dd818a031c1c4835080b7036c1ae80dd06ca00a402d836b05520da401e813f01c6039c13480cb01920a540cf413f8052021c1d48343019605ec07f821b0182038408d82950282061c16a81a10725036e014803d0256036a06ec029007a073c0db818704d205ec04e405b8052016c01e817703660372089c2bd059d016e1b181d7054e0c0c15b82dd03be016a06ec187052a036e07080e701960ea202dc36306da0642016c0e101c6046c09383a906b200b402d8112813b0ea4071402f859204e4076402980520374017825b04ba097c04e810f010e042c19381fd03f20d74107822b06d2036c14a818301c9036e07a829f023604b409780db06960cd40c380bf00da068406cc13f028d0276017825d04b6037401481eb06a203d41a1809d053e046c096812b024e036c06c834b06ba0d640c381f9017604d40d0820f028204fe1bd827881a70be417b409d868600bc12f81eb01ea071c14a81cf03a60d9419a80d306ba044401e80e500f6022c04e834a81a70d0c01781eb01ea0ac4156810d06d20dac19382e3043606ac1b1827904e60bd41b382bf048e0df204ec36500e202ec090814705aa0b5c15b82bb058a0b940698367042e0272069c36504e609b41b1836d03da0daa017c0dd005207ac1a8802f021a043c1ae8343027e0a7c1bc80d503ce034c1d4817b04d504fe07a811b025a049c1a58359017604d41c28140805f037401481eb06a203d4193802f06d20abc15482b106ca0dac1ae811100e604e404380d5053e046c026c385028500be19380dd005207ac1a880f5009a0d74088802f010e0aac1b281ab00e6035414f811b025a049c1a58359017e04d409f82d5056e0bdc13c820f042207e40f2836681ab0de40f381fd02b20604034826a809b037401481eb0292042c14f82e306f20d8c0f3817704d6034c06580c9009a07f2017c36b049e0c9c06e802903d60d4407a835d056a04e40e7829f023604b4097834b066a02fc03683868053090c11e816b05260a440bc80d5005200dc0c581f501c900a61488243047a05ac0bc80d5051609141a5823f06d20a4c0f580f507520394020803d000e0c9c01781e9005209ac15682b3021609cc1b5836506860d9c0d5821b048e0dfc13c40d581aa032c064819f831601360ac800680530c9c0bc835101ea0444043804d06d609bc0ee81c50052067c0af81e5044a07ec13581d582b201a6065805f8192001a014c0690052011a026c36906ba02fc0bc805e805f0c9c1a8836302f203d40d382e302160d7405f805f06d60aac1b281bb00e6061c017803f009a0cd41608121056e0b540a3405f827203b416482cb057e0adc1698303028a0504153806d023a075419a835900be0712171c327034e03d41a1811104360ab4159827906d60d94146c2f503ae0afc16d819083d703d40848105020e0c9c1ae834301ba07ac138827504ee0dac1b38363042e069c13c82f7056e0bbc1468237047e0da4060824704a10a360848327020a0d7406e81eb04e20dac13b8363034e03d4083834304ea0d9c10b827905ee0adc171828d04ba0a7c1d280db045e061c15781ba851b071c0e7836500e607b60eb81e081bb0984131827d04fe0a2c146816b02ae07f406e818a83d70e9c1078107068604141ae8109064e031407a81ed075609940f381eb06f2062c06d829e875709ac0bb817b06c6069c13c82f7056e0b541d481fd03020a7c08d812d025e0d2c19a80bb00da051a1d4c083011e001a1d3c0c5072e07b41d2837903ce07dc0c0826a874b041c1a1810506ba042419380f5053e046c096812f01b603641a5833503f202ec036826503ca051c0c3836705aa068410b8393856e0bdc13c41ed818a08f41c9829303d207b407283a3806e0e860208006819f033c003439784c209f413f8396873f05dc0cc439d83a60a7a1c6c1fb03f20a4c06f80e7019603241c6439b86060be4165439785160e5c0b5439983220c0c17c82dc872f055c0fb4395848605aa1c9c243018a05ac0bc826a8723069c1b1438f806605ec0c3438d801a001a1c5c03f01c90e2609a835885d30c041744387827e0e16075838385a60e0618082c886ff0bd415f837d85d2080a1bdc2f705f20b521bcc1cb03a205aa1bbc12b0535021603e8085000d0db61b681a303520d8a1b6c36d034a0d921bac1a303560ca21b9c1550309) (q (ReplayFast.packedGroup 6 0xcb607f830881bf031c06f432b82020c12193c0070072023c073413d82aa04f414842c582aa04f41624073807601ca174c26701c500c6065803101c508ee0f382e8844f05e411d41fb844a07ea10ec1cb005905be113816e81db0e04076416f83ca05ba0a1c0710242050a02dc13900b5003e00780068427072c138405b848e084c02d821c863f02ec0908140826f04e409b834c82cf0ea40724013802605541168166827b023c041813c8527088c149413d827a001a06fc12701bd05b6114816c85df0484177428d851a09e217bc12101760ae2177c0ff0176051a12cc281053507ce0ac81f2811b056404681fc8043008412c42eb835a0c4a174c23d03f9033611281e504be0334135404f8356013a149c1e502aa0a4c0f7417d82fa09aa150c1d104860512144c1e904d5055e0ab818a84f7087c10d8368830309940c081fc830b05dc13d400d830a00340c3427b83620dca13bc1d30661025e0aa818c80eb01d404b425b810e0bda08fc135023d04fe085807c81e30e0407841318262091413f829e813f086c0f8813f013d07ae1cc81ea8417056410542418106039211cc103067d08c611c81f8833b08c40ce416d83de05540dc82ee82a709ec050c1cb0531019605780650141000614480008233079415040d183ca054a056c23f0481018e095816c80b30164025401f803e0052002c1550311000603180d1000a00040b4825b015a0462049c09304ea082201ac035000d08261128208814f0224053407d819201f208bc281018e049c08b416f810e05ba05cc02f030d02b605c80ac81b7020c06d404584c6062a014c04504ee06cc014405980b2019c02b42418442066e0f281f680d705ec0034047833606540358025008d08ee0e58186832709fc0e5829c816302c411d824106f2064a161c02d03f9028605082ea856f04ac15b416d847e0a6c0b6826103ed075607181d505850816174820484130794104430384d2061a180c1a905710bfe0b58159041d0b2e04382ca85f3062c0fa829e85ef08ac0b7405d81a2017408b42f380ce011a178c15503f60bbe132818885db04ec075839b043905fe0bf80cb04d50af6077830c809f09e417f82bd009d0bae03682c085cf08fc14c40d980da0362172c29d025f04bc18340c1817a03041a4411f823e01c40a142ad855a0c72070c0c5020a0382171c245053d0a96122830a851707a4003415382a6088c0fb425384fa08f414f419383260a7210ec2470549027e10e809e823b08dc12940a381760a2a050c0a1065e047419940a1823e04841a340538146014c05042dd86a206b419142db865606b41b542d985b20e4419342d9834a06b41944199835606a41934197832e0664139815e84b70a2416c8116841709a40c54207840e096c10542d980c6001a0dfc27f037d0b5e17382d8858f0bcc17842bf85e60bb2143c121057d06fe0bc82c681030324040407983d201e20cec2870229065e0cb825d033906f60de81bf022d0b4617a82c986020b2407742cf85ee0be417742cb8216039a163c1cb03890b160c4826901c90b0e071826903110af615e82c2858302fc08080d8857f06ac08080bf05710aee095803d01c109ee13d831c827f04fc16342b980e2036215bc0870216037a153c08b01c90a8611081f8852b08940fc4151833e09f41318150851704740a0425583ca089412a416382e2058a0f8c1ad04f105b60f8829b02da067a107c1cb041d037618082da81ab037419d80d5010e0ea4196817b006e085c14a81cf067209e40d081a90516062214ac0d5075200dc0bd82950315035606a829501ba0cec06a8155066a08540e78339035209e214ac0dd0676055419a821504f2069414a8177066d0a560d081ad030e00f418f40d5852a07f412d826104ca07a406a83a303150a5606e833b047e08f4121833d02d60de41088179030a068413c40dd83ca03740ac808f008207f4149c23d04860a3e0b58379041f05e40c540dd83ca03741d4817b006e0a3c0c4818b03420de411e81f7041e09e2147c3a9006e05ec043832d02aa0cd410f8279034206a40c381cf067103760f2828f01ba09e2148c1e502aa088c0fd40dd83ca03740e78379067208f40d4828b03f90a3e10781fb03f2055411f833504320cf2145c1550669037603481a105160cdc0d381a5063e0cd411180dc85170794139817704d6061413e827f04e3055c0b5425f811205640fd425580fe07e20f9c03b031105461bc8151030907c6150829d047609040c940ed827603b20f7c15503ed07b604380e2819f08fc1b040cd819a033a0f5c1d7054d07761328186833f09f40c9c27f02d50206096808101c905be11f81f8829305bc0b68298828b09ec14c413f85720bea09ec17b031103ce0aa81fa81bb055403981fa80fb01f406f40db8192037a059c179030d02c614d82a104fa0de2039c26503d201cc0c44077819600c407040738066001a021c10d021e0d02016c23d072900a60bb819a801300a4004835d0256009c1d480df00ee039a013c0cb006e0382004c043064e00a4004836b05560aa41b2836900e606ac080802d010e0ea41a180cb006e086c070827906f6009a016c00906d6010c193810105560d940d5807305520da4014802d041e09e417b82b705aa009c06f80e7019601de06483a0804f046c0968147017e0d2a004c0290012) (ReplayFast.packedGroup 6 0x24e016829a8043008412b407582f206240e4818680cf01d411a404982f209fc0f7402580ce009406380488103056c0b0822280bb02ec0408360807f00fc183404b82ee06c4002401b812608940f280cd04be017200ac0150036012a057c0c9051101860958060815705c40d48164810b010404682670109028e06580370109025604582a503f90136080804d06a10236046830a810b0a9c1854081815e0302022c081061500d604381d48047091c04a401d803a021410b80fb015609e40d0802302c200f418180350616028c1884035807a04b4040803501c9008e0428311003a00f407d80ab0046028c1c0830b05a604b408f804501a90076182821701f602ac00e4085815601dc18280fb042e007613c81ab0232069c00e808480ef04ac03b40ab81f60b4204ac09501f603a415e4095842e0b3415f820280b708dc12280c504a100760b0801d05b202540448371027a02ac0a2401d82c206140af801d05b6016c0cf835d06b2002412c409580b6067c1af809506b502160d68161001602141b7818506d1033e0648240818b02f418540c3825a0c2a045c08b061502160ad82e680bb05dc0bd806b02ba021402e40ad815a084c11140958246033a02bc02d01ed015604c805e804300840ba401f80aa007c02b4079818a099412e817702f605e41d481f903fa09c40aa8159000e05740ab8095018601e2077c07f00b903ae000836e81c3000418a40dd80020ca2025c17b02ee012a067c0d102a1031e0bb81af030d02260448200818708cc10640ab827a0a82054c12b01c1029e00582ba80c303440ed405d83d201f2021c1c1038900d60c4801902c2003c0c6401d835e05dc1378194803306240b0838e802f0794112825f04ee001a000c0c302760c3c15181330272010c067824f014e048c14080c7022a0004092837901560e8c16581d7018604ec1878281034604cc09c8043019e0a8c12780a7018e00040948125038e005c14980f3043603ec1464017834603f40c880dd05c20bd40f0806f01a90006061813b061e0a8c09981390086033c12780a7024603bc07580c70526048c0ce8281022a045c15b824504860434000805d075200d2000c16b00020184003801901b6020c054814b029a09b400e8173002d043602081ec81df048c06380ee814f0a040ec80a7018e03ac077829a819f0a040c780e9021a0d8406781e5044208a409280a7018e05741bc81150492081c0b78074821b031c08682b10635043609180eb03ce03be0de802c8087010c07e81d70346064407782de8087068c02180fb042e0b4413c4043818604ec09c804281e70c84149834080870c3c021832106820434197404381e6042c021832481e7021c06f40c383ae068c0f540b1856202c2053c12702560d5a052c23f053d0266065817c804f009c003407d845a03ca026c1350099004609580108073021c0e64011804e01f404281fa8007021c08780030022029c01c80a501860262018c10f006103de0b0829880ef043406d8076814703dc09a80230706028a03bc077064d098611f800b024e0a6a0cac1b50329088e00582e6816304ac058420182f207241b941ef818a088c13541e384220a1a0a2c14502d5074610c8342833f03ec176400b84fe09f41308271058609f413f827104c6002c0cf81d10316020c017409f817a027a005c27f04fa098c005816b03a2062a0e1c2fd023107060e081c304d500c604380308233040c08c41df840207940f7415182a2076e0b0829c802706e4009404583a601120a8c08902a106ee0ef81ba83b3077c15a417583be05d20b9c1df02e5073e0f183168393072418b41af835e0c5a0dbc1d9062d06d60ed8316831306dc18b4161839e0c5a0adc2af062d04f6155831681a30acc18b4089836a0c5a039c24301a1011e117815b008d00ce0dc813c80270554039801300fe02240b0800702ee00cc0c442bb83ca09aa031c22100c5046610f81f0821308fc08c40398212031401c429582420b0212dc1e904b504a6094839c828b08f40a24231807a08c2149c10d05750a460bb822f04d509de048820684eb049c075411382260c620a4c1490631024e0498318827b04f418c413f827e0c620b7c16f06310336066831884e70a4c18c420984120c6208cc119063102b6056831881a3034418c425584aa0c62136c291063102460488318812b025418c415b82b60c62125c24b06310926124831884a709b418c422f84e60c62112c2250631088e13a83188403088c18c409984020262106c20d0631081e103831883cb079418c4161840205820afc20102bd0886110831882af080411740138372004a098c26302ae067a022c25302620b8c138804484b3048c07540a78022029a118c1770366061a114c22903dd07ee1d080e683db094c17f411383ca0a52028c159011e0ba40fe402580a2009417940ef822603ba0f3c12304b1041e062810703d903ae140829c80b3016402b4023826a03aa00bc0170045066e05f831a82930524121819a824b0a04093829e801b0cc413b800c806b031c092838a801b061c0068034839b079c118407382aa08b4079807305e100ee0ac803b031900e601c808f01c5018e1588062819b09d4066409f8206027a09fc1e503f504c60e68130816f04ac09f4075816e01d210dc21b064103e607c8322865f049c06f80770751))) (q (ReplayFast.packedGroup 6 0xd4200ac00b02da012c1b740038006002a008c00b0372025a001c03d06120004005831b0062000c087805f0139002e005832b0019002e18280150022005c17580890016031402b4017801a001c0078017002a033200bc0010422043200ac305000e003400881ab001e005c00d831b0612021c0a48039025208fc0a980148037078c000401780360002008c001060a0044003800f001a040403681210636084405f8147040a0b4a003c0c9025e002c01f813501ca0a7c00381f5031500460408001060a06ac0068101002e003c00883090037085c17b40178002040406481ab049e021c0a48039001e08fc008825b03fe0e8c0aa8271020e03940508127026e050c00482d5042a0e4a008c00b025e04d4052400f8186005a006c311001a02a4082812b001d003602280770002006c123800d0422004416e83510646002c08f811905fa0bec16b82c700b60ddc0b180d08023000400d802300220004108830501fa0b440f84011801a00441a1401b81620c6a00ac27103fd003603b804d008a0054058812b001a006c082800f0151006e08b801f00360194000821100de013a00dc1550035007e0aa80eb003706140258379006e0ea411d4017854a009c0518085051500560958155026a00fc003818a802700040098308801b042c006400f81b60e8a006c08701de003413383a301c50036043807c800f05ec028400180360034000800f0066048c0ae801506f200040918015024a001c138803d03160a3c0bd83a9048604b2003c001007a002c0f28179039605fc05380af0416001a00ac1e5047a019a007c00d024a002c00081e5036605dc0f9809902810036012808b000200ac0b0818900320204006803b005e05740078145007a02e403a8015019e03a407a8311024e04bc1848137063e0b4c16a80d304f2002418781a501da0d4a00ac03b030e016400a801e801f00040b081890076020400c81e5044a005c016811304aa003c0fb4017844a00040c481690166001c00b809100fe0082017c00102c208c2015c0e1001600040f281b3045e05dc14881f300a9009603b8000804304c405a805280370794012801a800300040f28021004b090c11e804902d50086000801b8016006c09d817b00f20ea40844001800200840b08305018a0034012815d0016031407b82a5001a0bac040816100560514066804d05ca0434188402b8016031407b812503ca089412f8209005a02440638043000e00ac0df4021860a0084127808b008e04940f2802f00ba0514031827900c2020c047806b0192029a031c0fd01aa03ec08f4061849e051403182fb058e01141a080ab06b9017600581e5044a097c0438113027e08f4138817902fe0502010c125005e0c6c0948020808b002c156812b012500be0aa81df04da00b40bc820f01ae029a013c2a5011a011404a4001811600040b0830501020034175804d01f2009c0438083011e0514035802f061203cc02e811b025e0364188402780020134182800d05d60204045802706a20d541a7821900c5009e000804d01f2022c006830505d6020401381450222037c18d806304f2030417a404d80160182013c0fd001a0bac040816103ca089418d825f004e013410c831100c70324086803f025e0392026c00b06ba04e407882d3027a0024172400d83be0224039823d02d5000602680b7060a023c041806b017a01ec023808b00020cfc1a88103043e027c06e83550376018c00682f7069d0006047808300f6002c0568001019603740dd83450172087c04f813506de0bdc031835e81bb002c0f2822f01320ea2065c1e5000e0d8c0658290817b020c1d18272816f0c14026826d02120514023808b03ca02dc19f835106aa046416780aa816f09b40848145015a000413c82fd05ae045406e40ab82e202ac05e814f016d0376084800b03ca0dbc117817705220264057800707460564105823b06f102de08e81fc809b021c026406581ba0c8a026c305027e08940f281f9047a09c40e58109063609b412f80470116002c0138133053a0b9413a811b00de0c440328219009a0c3a013c12b021602dc013408b81160794152808d03fa0116152800b0186028c14f8007030601120a4c22b0635011e0d08375033205dc023804a828b0c6c13d81d081c303841864141815e001a096c1e503fa019c1384033807a00ca091c03d03ca089412f810f010e00c402f80e28087048c06381c902f2010a08fc011067d04560b1831281f7040c07d8322818303041a7401182160042075c0eb06a903060768356804b06bc0608115004a073a049c1930125028613f80a08193047c06480cb000e099c0ac808f043a07f208fc0c90196001c1d1820a815705040554067824a04b408f80670419050616b81c2827b04840a181410102066a07cc0d501f20c9209dc1e503dd045e0568239064502b607d80fd06410086040800b015a08fc11081490492008208ac177035e045c0608115032d02ce0e480b2826b074c183413385460762098c2a3049904b6125831c82530aa418e412584a60c72091c2850639047e141831c822f09bc18e411583620e7a086c06d052903ce09882f881d3002c02b40ab843202aa028c26902cd000e1158002807308ac01c40418082014205cc06b0171035608080fd069d0336040831a818f06dc18e40c5827a0c72060c1b50639) (q (ReplayFast.packedGroup 3 0xf403a8003049e001c005803d000a062400a400380160004002803d00ea0624001809b0102001e00c8161005a0ea400881dd02ae07e2002c00b0002003c0038009042200340388121017e004c07f82ef05ee0c0416981a1034600140af836300520b241a84005801600f40088005058a0a5c0bd83a90301004e005800d007a004c07a832d0062021c04e80e700d2010414b820a8027000400580130012003c00680bf000e0484108803d06020ae41a181a1002b043c01a40138026002a004c00b0002003c003803d001a0484001821701fe02ec17b83010342068c113802d002a057c1b4800906c609840148359003a) (ReplayFast.packedGroup 0 0x2c00080050312))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471845 : (runProg 5 (evenMask 217) (s2471845,get4 s2471845 0) p2471845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  intro h3 h58 h64 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u69 := Z3894
  have u97 := (R u3 Z3912 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u90 := (R (R u3 Z3903 3) u26 26)
  have u106 := (R (R u3 Z3921 3) u42 42)
  have u114 := (R (R u3 Z3927 3) u50 50)
  have u126 := (R (R u3 Z3935 3) u62 62)
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z895 90),(R u126 (R u121 Z3138 121) 126),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u60 Z1413 60),Z3881,(R u60 Z1413 60),(R u60 Z1413 60)⟩,(R u106 Z2148 106)⟩,⟨⟨(R u71 Z370 71),(R u114 Z2674 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1018,(R u126 (R Z3210 u122 122) 126),Z1018,Z1018⟩,⟨Z1514,Z3940,Z1514,Z1514⟩,Z2223⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R u126 Z2793 126),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨Z1200,Z3434,Z1200,Z1200⟩,⟨(R Z1628 u64 64),Z3984,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u101 Z2320 101)⟩,⟨⟨Z641,(R u121 Z2939 121),Z641,Z641⟩,⟨(R (R u90 Z1337 90) u122 122),Z3758,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z4075,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R Z2458 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z906 114),(R u121 Z3150 121),(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R u90 Z1423 90),(R u3 Z3899 3),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R u65 Z424 65),(R u114 Z2685 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1060,(R u126 Z3292 126),Z1060,Z1060⟩,⟨(R u126 Z1536 126),Z3952,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u60 Z2240 60)⟩,⟨⟨(R Z544 u67 67),Z2833,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3572,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1645,Z4002,Z1645,Z1645⟩,(R u106 Z2356 106)⟩,⟨⟨(R u71 Z742 71),(R u121 Z2944 121),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1341,Z3784,Z1341,Z1341⟩,⟨(R u101 Z1901 101),Z4110,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u114 Z2523 114) 121)⟩⟩,⟨⟨⟨Z181,(R u60 Z2652 60),Z181,Z181⟩,⟨Z947,(R u126 Z3198 126),Z947,Z947⟩,⟨(R Z1445 u124 124),(R u3 Z3909 3),(R Z1445 u124 124),(R Z1445 u124 124)⟩,(R (R (R Z2193 u11 11) u41 41) u59 59)⟩,⟨⟨(R u90 Z469 90),(R u101 Z2736 101),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1124,(R u126 Z3305 126),Z1124,Z1124⟩,⟨(R u126 Z1546 126),Z3963,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u106 Z2251 106)⟩,⟨⟨Z573,(R Z2881 u64 64),Z573,Z573⟩,⟨(R u121 Z1280 121),Z3589,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z1749 106),Z4038,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u126 (R u106 Z2372 106) 126)⟩,⟨⟨Z774,(R u121 Z3038 121),Z774,Z774⟩,⟨(R (R (R Z1366 u11 11) u19 19) u59 59),Z3829,(R (R (R Z1366 u11 11) u19 19) u59 59),(R (R (R Z1366 u11 11) u19 19) u59 59)⟩,⟨Z2028,Z4146,Z2028,Z2028⟩,(R u114 Z2579 114)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R u60 Z2664 60),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z969 u67 67),(R u126 (R Z3205 u122 122) 126),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1498,(R u3 Z3929 3),Z1498,Z1498⟩,Z2219⟩,⟨⟨(R u90 Z480 90),(R u114 Z2780 114),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u71 Z1169 71),Z3335,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1560,Z3973,Z1560,Z1560⟩,(R u106 Z2264 106)⟩,⟨⟨Z598,Z2907,Z598,Z598⟩,⟨(R u90 Z1325 90),Z3658,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u114 (R u106 Z1758 106) 114),Z4053,(R u114 (R u106 Z1758 106) 114),(R u114 (R u106 Z1758 106) 114)⟩,Z2411⟩,⟨⟨Z859,(R (R u60 (R Z3077 u59 59) 60) u64 64),Z859,Z859⟩,⟨(R u60 Z1401 60),Z3861,(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u121 (R u106 Z2096 106) 121),(R (R u114 Z2589 114) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2616 u19 19) u49 49) u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 (R u90 Z899 90) 114),(R u121 Z3142 121),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨(R u60 Z1414 60),Z3883,(R u60 Z1414 60),(R u60 Z1414 60)⟩,(R u106 Z2161 106)⟩,⟨⟨Z386,(R u114 Z2676 114),Z386,Z386⟩,⟨Z1019,Z3211,Z1019,Z1019⟩,⟨(R u126 Z1530 126),Z3943,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u60 Z2229 60)⟩,⟨⟨Z522,(R u126 (R u114 Z2796 114) 126),Z522,Z522⟩,⟨Z1215,Z3439,Z1215,Z1215⟩,⟨(R Z1629 u64 64),Z3987,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u101 Z2322 101)⟩,⟨⟨Z644,(R u121 Z2940 121),Z644,Z644⟩,⟨(R (R u90 Z1338 90) u122 122),Z3760,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z1843 u4 4) u35 35),Z4106,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,Z2484⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 (R u90 Z908 90) 114),(R u126 Z3186 126),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨(R u90 Z1431 90),(R u3 Z3901 3),(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u65 Z430 65),(R u114 Z2686 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1067,(R u126 Z3293 126),Z1067,Z1067⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3959,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,(R u60 Z2242 60)⟩,⟨⟨(R Z545 u67 67),Z2843,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3575,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1650,Z4005,Z1650,Z1650⟩,(R u126 (R u106 Z2361 106) 126)⟩,⟨⟨(R u71 Z749 71),(R (R u121 Z2945 121) u122 122),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1363 u19 19) u25 25) u59 59),Z3787,(R (R (R Z1363 u19 19) u25 25) u59 59),(R (R (R Z1363 u19 19) u25 25) u59 59)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4113,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,(R u114 Z2570 114)⟩⟩,⟨⟨⟨Z187,Z2654,Z187,Z187⟩,⟨Z952,(R u126 Z3199 126),Z952,Z952⟩,⟨(R (R Z1470 u25 25) u61 61),(R u3 Z3915 3),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2206⟩,⟨⟨(R u106 Z470 106),(R u101 Z2742 101),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1128,(R u126 Z3306 126),Z1128,Z1128⟩,⟨Z1553,Z3964,Z1553,Z1553⟩,(R u106 Z2253 106)⟩,⟨⟨Z586,(R Z2885 u64 64),Z586,Z586⟩,⟨(R u90 Z1316 90),Z3614,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u114 Z1750 114),Z4042,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u126 (R u106 Z2374 106) 126)⟩,⟨⟨Z777,(R u121 Z3039 121),Z777,Z777⟩,⟨Z1390,Z3830,Z1390,Z1390⟩,(R Z2058 u103 103),(R u114 Z2583 114)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u60 Z2665 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z970,(R u126 (R Z3206 u122 122) 126),Z970,Z970⟩,⟨Z1500,(R u3 Z3931 3),Z1500,Z1500⟩,Z2220⟩,⟨⟨(R u106 Z481 106),(R u126 Z2781 126),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1193,Z3337,Z1193,Z1193⟩,⟨Z1566,Z3975,Z1566,Z1566⟩,(R Z2274 u124 124)⟩,⟨⟨Z599,(R u121 Z2936 121),Z599,Z599⟩,⟨(R u90 Z1326 90),Z3716,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z1799,Z4057,Z1799,Z1799⟩,Z2414⟩,⟨⟨Z864,(R u126 (R u121 Z3132 121) 126),Z864,Z864⟩,⟨(R u60 Z1403 60),Z3862,(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R u121 (R u106 Z2100 106) 121),(R (R u114 Z2591 114) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z2618 u19 19) u35 35) u49 49) u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z904 90),(R u121 Z3143 121),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u90 Z1421 90),(R u3 Z3895 3),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨(R u65 Z415 65),(R u114 Z2677 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1020,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1020,Z1020⟩,⟨(R u90 Z1532 90),Z3945,(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u60 Z2231 60)⟩,⟨⟨Z529,(R u126 (R u114 Z2797 114) 126),Z529,Z529⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3510,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z1631 u64 64),Z3991,(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2325⟩,⟨⟨Z652,(R u121 Z2942 121),Z652,Z652⟩,⟨(R (R u90 Z1339 90) u122 122),Z3762,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z1844 u4 4),Z4107,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u121 (R u114 Z2516 114) 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2646,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 Z909 114),(R u126 Z3187 126),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u90 Z1432 90),(R u3 Z3905 3),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨Z436,(R u114 Z2689 114),Z436,Z436⟩,⟨(R Z1072 u69 69),(R u126 Z3294 126),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3960,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,(R u60 Z2243 60)⟩,⟨⟨(R Z569 u11 11),(R Z2856 u103 103),(R Z569 u11 11),(R Z569 u11 11)⟩,⟨(R u121 Z1276 121),Z3577,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1651,Z4034,Z1651,Z1651⟩,(R u126 Z2365 126)⟩,⟨⟨Z770,(R u121 Z3036 121),Z770,Z770⟩,⟨(R (R (R Z1364 u11 11) u25 25) u59 59),Z3789,(R (R (R Z1364 u11 11) u25 25) u59 59),(R (R (R Z1364 u11 11) u25 25) u59 59)⟩,⟨(R u101 Z1936 101),Z4140,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u114 Z2574 114)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u60 Z2655 60),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z958,(R u126 Z3200 126),Z958,Z958⟩,⟨Z1495,(R u3 Z3923 3),Z1495,Z1495⟩,Z2217⟩,⟨⟨(R u106 Z473 106),Z2748,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1165 71),(R Z3315 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1554,Z3968,Z1554,Z1554⟩,(R u106 Z2260 106)⟩,⟨⟨Z595,Z2903,Z595,Z595⟩,⟨(R u90 Z1317 90),Z3616,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z4046,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,Z2382⟩,⟨⟨(R u65 Z849 65),(R u121 Z3040 121),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1394,Z3858,Z1394,Z1394⟩,(R Z2059 u103 103),(R u114 Z2586 114)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2666,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z992 u19 19),(R u126 (R Z3207 u122 122) 126),(R Z992 u19 19),(R Z992 u19 19)⟩,⟨Z1502,(R u3 Z3937 3),Z1502,Z1502⟩,Z2221⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R u126 (R u114 Z2784 114) 126),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1195,Z3339,Z1195,Z1195⟩,⟨Z1606,Z3976,Z1606,Z1606⟩,(R u101 Z2310 101)⟩,⟨⟨Z631,(R u121 Z2937 121),Z631,Z631⟩,⟨(R u90 Z1328 90),Z3719,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z4067,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,Z2420⟩,⟨⟨(R u90 Z892 90),(R u126 (R u121 Z3136 121) 126),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u60 Z1404 60),Z3863,(R u60 Z1404 60),(R u60 Z1404 60)⟩,(R u121 Z2106 121),(R (R u114 Z2592 114) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2643,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u114 (R u90 Z905 90) 114),(R u121 Z3149 121),(R u114 (R u90 Z905 90) 114),(R u114 (R u90 Z905 90) 114)⟩,⟨(R u90 Z1422 90),(R u3 Z3897 3),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨(R u65 Z418 65),Z2680,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1022,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1022,Z1022⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3948,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,(R u60 Z2233 60)⟩,⟨⟨(R Z540 u67 67),Z2811,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z3512,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z1632 u64 64),Z4001,(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2329⟩,⟨⟨(R u71 Z736 71),(R u121 Z2943 121),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u90 Z1340 90) u122 122),Z3763,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z1868,Z4109,Z1868,Z1868⟩,(R u121 (R u114 Z2519 114) 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 (R u90 Z910 90) 114),(R u126 Z3188 126),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨(R u90 Z1434 90),(R u3 Z3907 3),(R u90 Z1434 90),(R u90 Z1434 90)⟩,Z2170⟩,⟨⟨Z440,(R Z2698 u124 124),Z440,Z440⟩,⟨Z1076,(R u126 Z3304 126),Z1076,Z1076⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3961,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,(R u106 Z2250 106)⟩,⟨⟨(R (R Z571 u4 4) u11 11),Z2859,(R (R Z571 u4 4) u11 11),(R (R Z571 u4 4) u11 11)⟩,⟨(R u121 Z1277 121),Z3579,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1712,Z4035,Z1712,Z1712⟩,(R u126 (R u106 Z2367 106) 126)⟩,⟨⟨Z771,(R u121 Z3037 121),Z771,Z771⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u25 25) u59 59),Z3828,(R (R (R (R Z1365 u11 11) u19 19) u25 25) u59 59),(R (R (R (R Z1365 u11 11) u19 19) u25 25) u59 59)⟩,⟨(R u101 Z1937 101),Z4143,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u114 Z2577 114)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R u60 Z2656 60),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z964 u67 67),(R u126 Z3204 126),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1496,(R u3 Z3925 3),Z1496,Z1496⟩,Z2218⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z2753,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u71 Z1167 71),Z3333,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1557,Z3972,Z1557,Z1557⟩,(R u106 Z2262 106)⟩,⟨⟨Z596,Z2906,Z596,Z596⟩,⟨(R u90 Z1322 90),Z3618,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z4050,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,Z2388⟩,⟨⟨(R u65 Z854 65),(R u121 Z3041 121),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1399,Z3860,Z1399,Z1399⟩,(R u121 (R u106 Z2093 106) 121),(R (R u114 Z2588 114) u122 122)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R u60 Z2667 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z996 u4 4),(R u126 (R Z3209 u122 122) 126),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z1503,Z3939,Z1503,Z1503⟩,Z2222⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R u126 (R u114 Z2790 114) 126),(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨Z1197,Z3341,Z1197,Z1197⟩,⟨Z1627,Z3982,Z1627,Z1627⟩,(R u101 Z2311 101)⟩,⟨⟨Z635,(R u121 Z2938 121),Z635,Z635⟩,⟨(R (R u90 Z1336 90) u122 122),Z3724,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z4071,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,Z2435⟩,⟨⟨(R u114 Z894 114),(R u126 (R u121 Z3137 121) 126),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u60 Z1412 60),Z3864,(R u60 Z1412 60),(R u60 Z1412 60)⟩,(R u121 Z2109 121),(R (R u114 Z2593 114) u122 122)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471845 ok2471845)
