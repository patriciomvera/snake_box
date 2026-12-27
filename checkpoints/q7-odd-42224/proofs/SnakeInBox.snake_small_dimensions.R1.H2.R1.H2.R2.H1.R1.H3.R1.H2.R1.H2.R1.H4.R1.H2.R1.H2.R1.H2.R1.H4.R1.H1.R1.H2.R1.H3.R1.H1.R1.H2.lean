import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1218371 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 127004935774371) (lf 14698602707) (lf 3277083)) (node (lf 1543675923) (lf 11879702701) (lf 14832853149) (lf 3359079)) (node (lf 18143619751945) (lf 3825541145) (lf 15638257865) (lf 18143619751945)) (node (lf 2214797329) (lf 55531042054213) (lf 958549) (lf 2214797329))) (node (node (lf 11074183301) (lf 89464347826477860678565896) (lf 990910679573217428) (lf 3375413)) (node (lf 15944596496389) (lf 12550840499) (lf 7181492323) (lf 3506553)) (node (lf 7969822190145161576596) (lf 9224227824150620029098) (lf 1639370194860736556) (lf 7969822190145161576596)) (node (lf 15235080355) (lf 1026932878649892996) (lf 1007707) (lf 15235080355))) (node (node (lf 110512261177481) (lf 1053937981860438178) (lf 9076798002144061472918) (lf 3522881)) (node (lf 86321931657349) (lf 103916265447589) (lf 1062977070778040516) (lf 98967589650476)) (node (lf 18143888236565) (lf 12685107373) (lf 7449960495) (lf 18143888236565)) (node (lf 55528894275589) (lf 128107668906183) (lf 3162371) (lf 55528894275589))) (node (node (lf 1433759) (lf 7449485359) (lf 119311240331416) (lf 3391829)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 9076870068535266394278) (lf 47832446984211)) (node (lf 10805829787) (lf 34638576148511) (lf 811091) (lf 10805829787)) (node (lf 125906229502117) (lf 7315628109) (lf 3162383) (lf 125906229502117)))) (node (node (node (lf 10872832132) (lf 100617059360931) (lf 1744981) (lf 3277089)) (node (lf 10134659219) (lf 11879686289) (lf 14832738461) (lf 3285391)) (node (lf 119307280507029) (lf 101717107974313) (lf 15638241449) (lf 119307280507029)) (node (lf 88521290514576) (lf 11953868503918762827780) (lf 7852433461) (lf 88521290514576))) (node (node (lf 1122313) (lf 8560081976655523119240) (lf 1761367) (lf 3522869)) (node (lf 46732801155093) (lf 12282388643) (lf 15772459235) (lf 3416479)) (node (lf 1269787) (lf 4094124085) (lf 15906726117) (lf 1269787)) (node (lf 24741763391523) (lf 179227241021511) (lf 2056379) (lf 24741763391523))) (node (node (lf 9887797112474236461060) (lf 59926672416811) (lf 48934106603545) (lf 3342661)) (node (lf 117108257235077) (lf 846776247694688404) (lf 1062977070777794724) (lf 102266661453876)) (node (lf 121506572181645) (lf 12685058205) (lf 1958125) (lf 121506572181645)) (node (lf 99517145063587) (lf 7969930299079227113608) (lf 3252619) (lf 99517145063587))) (node (node (lf 3288473613) (lf 11745452199) (lf 14832853203) (lf 3244381)) (node (lf 10256777044239291965458) (lf 1515577) (lf 9076870067985174806694) (lf 10256777044239291965458)) (node (lf 10671579287) (lf 105015911309487) (lf 2056439) (lf 10671579287)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 3293455) (lf 8412490009117514285188)))) (node (node (node (lf 4630618117) (lf 1035923583082487970) (lf 102762089264516544363790356) (lf 3227943)) (node (lf 14161207443) (lf 3959857203) (lf 6376054815) (lf 3359091)) (node (lf 119309428007063) (lf 101717040857256) (lf 7449976939) (lf 119309428007063)) (node (lf 2885984291) (lf 125908377215173) (lf 206715971502168) (lf 2885984291))) (node (node (lf 40134926082057) (lf 1400875) (lf 12617969311018801217558) (lf 3522871)) (node (lf 46732801122309) (lf 1482805) (lf 15772442787) (lf 1245208)) (node (lf 10404369013426501148690) (lf 33539064438813) (lf 1941709) (lf 10404369013426501148690)) (node (lf 55528894275619) (lf 15436677319) (lf 137454792966332) (lf 55528894275619))) (node (node (lf 95118293049477) (lf 90673421184014633310388236) (lf 5973385241) (lf 3342663)) (node (lf 117110136348821) (lf 11437260579666835947558) (lf 61029808136231) (lf 1523770)) (node (lf 8117414157133615939724) (lf 4228341815) (lf 1071986469257216176) (lf 8117414157133615939724)) (node (lf 125906229436579) (lf 181426532859980) (lf 3350935) (lf 125906229436579))) (node (node (lf 3288604689) (lf 16040583343) (lf 14698569883) (lf 3244383)) (node (lf 100615985504407) (lf 3825655849) (lf 7047274569) (lf 100615985504407)) (node (lf 14966579351) (lf 4228358177) (lf 2056419) (lf 14966579351)) (node (lf 30239321546787) (lf 14027399313) (lf 3211543) (lf 30239321546787)))) (node (node (node (lf 10000343173) (lf 89462576903014139050622984) (lf 102762974726248130400518164) (lf 3457321)) (node (lf 46730922074131) (lf 3691405347) (lf 1859683) (lf 3408249)) (node (lf 119309428072601) (lf 94905178124558541550665754) (lf 9224444023324234498218) (lf 119309428072601)) (node (lf 11208532131) (lf 125907840311429) (lf 206715166064696) (lf 11208532131))) (node (node (lf 110511187370117) (lf 102815948431523) (lf 9076798002144061571270) (lf 3350935)) (node (lf 117108257235091) (lf 93091568025198314593337364) (lf 107598678076773038304280612) (lf 94569274638376)) (node (lf 120409073868947) (lf 103916399665325) (lf 130307497500845) (lf 120409073868947)) (node (lf 29139809902597) (lf 99135754527523827993837576) (lf 210014909087838) (lf 29139809902597))) (node (node (lf 918828892453732493) (lf 8707709976289488486540) (lf 119311441666201) (lf 3195211)) (node (lf 1237015) (lf 105015777091735) (lf 13208364209916567142438) (lf 125358553464916)) (node (lf 2214846487) (lf 516151) (lf 958515) (lf 2214846487)) (node (lf 99517145063557) (lf 1679437) (lf 3522821) (lf 99517145063557))) (node (node (lf 11879587985) (lf 3288703017) (lf 51132995575837) (lf 3514795)) (node (lf 819742003801809042) (lf 3825639465) (lf 7047028777) (lf 819742003801809042)) (node (lf 2214846489) (lf 1441185969377509408) (lf 1859763) (lf 2214846489)) (node (lf 10846928735012546469922) (lf 5704933395) (lf 3490073) (lf 10846928735012546469922))))) (node (node (node (node (lf 1204357) (lf 100617059377319) (lf 14430134419) (lf 3522845)) (node (lf 1812111379) (lf 11879702697) (lf 14832804045) (lf 3244397)) (node (lf 48930482233365) (lf 466985) (lf 15638257833) (lf 48930482233365)) (node (lf 10625473221738958618640) (lf 46734143692805) (lf 958517) (lf 10625473221738958618640))) (node (node (lf 13221666949) (lf 101716168335525) (lf 972894631594852500) (lf 3391797)) (node (lf 29139004497941) (lf 12148170915) (lf 6913024035) (lf 3539321)) (node (lf 7969822186296669536392) (lf 9224227824150620029082) (lf 15906726117) (lf 7969822186296669536392)) (node (lf 15235113123) (lf 1026937276964839556) (lf 1007675) (lf 15235113123))) (node (node (lf 110512261243017) (lf 1417261) (lf 9076798001593970114710) (lf 3547567)) (node (lf 99516339658901) (lf 846777897163571364) (lf 1062977070778040484) (lf 102266124582956)) (node (lf 51129505521691) (lf 12685107357) (lf 7449927727) (lf 51129505521691)) (node (lf 88253503491431971867082756) (lf 119310502125705) (lf 3187075) (lf 88253503491431971867082756))) (node (node (lf 11678236816) (lf 7449468971) (lf 6376104027) (lf 3359063)) (node (lf 47832447049751) (lf 9076626847213796245654) (lf 8781695141208057757862) (lf 47832447049751)) (node (lf 10805829783) (lf 4228341815) (lf 811059) (lf 10805829783)) (node (lf 125905692565637) (lf 7315496973) (lf 3211535) (lf 125905692565637)))) (node (node (node (lf 1089541) (lf 127005875298467) (lf 48933972369477) (lf 3178789)) (node (lf 10403094675) (lf 11879653521) (lf 995415378645057692) (lf 3309935)) (node (lf 88520954929289) (lf 101717107974297) (lf 128108474212521) (lf 88520954929289)) (node (lf 88521290481808) (lf 11953940561512800755716) (lf 16577781975) (lf 88521290481808))) (node (node (lf 22541666164741) (lf 8560118005452542083208) (lf 52232641372183) (lf 3359031)) (node (lf 29139004465157) (lf 12282388627) (lf 15369789603) (lf 3359103)) (node (lf 32437539397651) (lf 4094124077) (lf 15906726061) (lf 32437539397651)) (node (lf 29139809902627) (lf 179227241136199) (lf 16846250171) (lf 29139809902627))) (node (node (lf 86321394720901) (lf 59927477755949) (lf 5973401673) (lf 3211591)) (node (lf 117110136316053) (lf 846777897163456660) (lf 1892455) (lf 116560312827956)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 1958121) (lf 6936696433977169445004)) (node (lf 125905424130211) (lf 8560262138234951729288) (lf 3285391) (lf 125905424130211))) (node (node (lf 2214731785) (lf 12819226795) (lf 14967070931) (lf 3277149)) (node (lf 87421443301523) (lf 3825655861) (lf 1908841) (lf 87421443301523)) (node (lf 12819095707) (lf 105015911309471) (lf 2023651) (lf 12819095707)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 3326223) (lf 8412526040113556504708)))) (node (node (node (lf 2483200005) (lf 1384489) (lf 102762974726248130400632852) (lf 3309863)) (node (lf 7748434236364146507923) (lf 3557187619) (lf 1576312102422495262) (lf 3391859)) (node (lf 101715094446217) (lf 101717040857240) (lf 7449960547) (lf 101715094446217)) (node (lf 2886000675) (lf 117111478853765) (lf 206715971502136) (lf 2886000675))) (node (node (lf 84122371432581) (lf 10994736874783114616866) (lf 12617996333166656798742) (lf 3359035)) (node (lf 83418980732527781374738436) (lf 33538661720085) (lf 1053968771944571042) (lf 94568469331996)) (node (lf 102815008792731) (lf 4094074925) (lf 1941677) (lf 102815008792731)) (node (lf 29140078370853) (lf 15436792007) (lf 8255299679) (lf 29140078370853))) (node (node (lf 112710479093893) (lf 90673421238059478307602444) (lf 5973286937) (lf 3457353)) (node (lf 117110136283269) (lf 11437260579666835947542) (lf 13208364209916567371846) (lf 1638472)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 1007733) (lf 8117414155484147122316)) (node (lf 99517413531813) (lf 1794253) (lf 3416479) (lf 99517413531813))) (node (node (lf 5436088337) (lf 1450033) (lf 9224371956933029675162) (lf 3277151)) (node (lf 118209782161559) (lf 3825655833) (lf 7047274537) (lf 118209782161559)) (node (lf 14966841503) (lf 4094042145) (lf 2056403) (lf 14966841503)) (node (lf 30239724216359) (lf 1728595) (lf 3227927) (lf 30239724216359)))) (node (node (node (lf 13221568645) (lf 89464347826477860678582308) (lf 121510599237843) (lf 3522857)) (node (lf 29139004465171) (lf 3691405331) (lf 6913040483) (lf 3424633)) (node (lf 119309428007049) (lf 94905178124557991190806554) (lf 1941613) (lf 119309428007049)) (node (lf 11476967587) (lf 125908377182341) (lf 1693417238545760312) (lf 11476967587))) (node (node (lf 110512261111941) (lf 129204227498147) (lf 8191327264458147414166) (lf 3375425)) (node (lf 99516339626131) (lf 93091568007182266614972436) (lf 107598382910851810972958756) (lf 98967321215016)) (node (lf 981871590655615122) (lf 103916399665309) (lf 15906480301) (lf 981871590655615122)) (node (lf 55528894308389) (lf 99135754527527676485877768) (lf 210014909087806) (lf 55528894308389))) (node (node (lf 148437157003280) (lf 8707709974640019669132) (lf 119311307448473) (lf 3244363)) (node (lf 30238247673875) (lf 135802505339063) (lf 128108608643271) (lf 1753174)) (node (lf 4228128799) (lf 516143) (lf 1007715) (lf 4228128799)) (node (lf 125906229469349) (lf 5436448837) (lf 3547567) (lf 125906229469349))) (node (node (lf 14027071633) (lf 3288702993) (lf 1567303803656044572) (lf 3195235)) (node (lf 963870386419851410) (lf 3825639449) (lf 15638257893) (lf 963870386419851410)) (node (lf 18143888220177) (lf 1441184869865881632) (lf 1728691) (lf 18143888220177)) (node (lf 10847144907794660253730) (lf 14430150867) (lf 3522841) (lf 10847144907794660253730))))) (node (node (node (node (lf 1335429) (lf 127005338443943) (lf 14698569875) (lf 3178785)) (node (lf 3422740499) (lf 97318390276241) (lf 121510330736797) (lf 3211631)) (node (lf 84628054252200188107210772) (lf 466969) (lf 128108608430249) (lf 84628054252200188107210772)) (node (lf 88521357631641) (lf 55531042086981) (lf 7852564565) (lf 88521357631641))) (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 990909030104334484) (lf 3424565)) (node (lf 46731190542357) (lf 12148170899) (lf 13060772241828668530722) (lf 3187075)) (node (lf 7969822190145161576584) (lf 9224218816401005428890) (lf 1941739) (lf 7969822190145161576584)) (node (lf 8338730055520019054755) (lf 1630279) (lf 2056427) (lf 8338730055520019054755))) (node (node (lf 900812294115631236) (lf 26941055131685) (lf 1777753) (lf 3178821)) (node (lf 117108525703317) (lf 846777897163571348) (lf 1044961022799544484) (lf 1409068)) (node (lf 85835946946058649289785356) (lf 103915996946589) (lf 1648378493627318318) (lf 85835946946058649289785356)) (node (lf 88255274378863047984037892) (lf 128107668906181) (lf 3195139) (lf 88255274378863047984037892))) (node (node (lf 1187857) (lf 7449468967) (lf 104576584825608357357961242) (lf 3359067)) (node (lf 10256632915856673923090) (lf 9076653869361651826838) (lf 9076843046387410583718) (lf 10256632915856673923090)) (node (lf 12819112095) (lf 4228341807) (lf 679987) (lf 12819112095)) (node (lf 125906229436549) (lf 14832771277) (lf 3244303) (lf 125906229436549)))) (node (node (node (lf 2483101701) (lf 127005875364007) (lf 46734814781461) (lf 3309861)) (node (lf 14161191059) (lf 1466419) (lf 1826911) (lf 3342703)) (node (lf 119307817394327) (lf 101717107875993) (lf 15638012073) (lf 119307817394327)) (node (lf 1335331) (lf 117111747322053) (lf 16577781943) (lf 1335331))) (node (node (lf 22541666230281) (lf 8560118009301034123400) (lf 12617996333166656897094) (lf 3408183)) (node (lf 46731190509573) (lf 12550824099) (lf 15772475619) (lf 3383707)) (node (lf 50031738724379) (lf 4094124061) (lf 1941733) (lf 50031738724379)) (node (lf 55528088969251) (lf 127008023060679) (lf 16846119099) (lf 55528088969251))) (node (node (lf 95118293082253) (lf 90671650296583557193433100) (lf 5973401625) (lf 3227975)) (node (lf 99516339626117) (lf 1499191) (lf 61029942616103) (lf 1474612)) (node (lf 8117288054694580748428) (lf 851282596235411612) (lf 1941737) (lf 8117288054694580748428)) (node (lf 99517413499043) (lf 8560262142083443769480) (lf 3293443) (lf 99517413499043))) (node (node (lf 3288473609) (lf 12819226791) (lf 16846151899) (lf 3162463)) (node (lf 100615582834835) (lf 31339772813353) (lf 7047274597) (lf 100615582834835)) (node (lf 14966579355) (lf 105015844126878) (lf 2023635) (lf 14966579355)) (node (lf 8412526040113757855876) (lf 15906480269) (lf 3391763) (lf 8412526040113757855876)))) (node (node (node (lf 4630814725) (lf 26940786663461) (lf 102762974708232082422267924) (lf 3326247)) (node (lf 1220629) (lf 3557187603) (lf 14967062686) (lf 3252619)) (node (lf 119307280490633) (lf 101717040758936) (lf 7449960491) (lf 119307280490633)) (node (lf 3422871587) (lf 125907571875973) (lf 206715971371064) (lf 3422871587))) (node (node (lf 92918464454789) (lf 102816082665643) (lf 119311441748167) (lf 3391803)) (node (lf 86321931657363) (lf 93089501971846011145191444) (lf 1876069) (lf 102265050841116)) (node (lf 102814874558611) (lf 4094074909) (lf 15906480301) (lf 102814874558611)) (node (lf 24741763391493) (lf 1646665) (lf 8255168575) (lf 24741763391493))) (node (node (lf 112711552966797) (lf 130303739076749) (lf 119311441764553) (lf 3490121)) (node (lf 6641530511650192507012) (lf 11437260579666835849238) (lf 13208364209916567371814) (lf 125357748158536)) (node (lf 8117414157133615890572) (lf 4228341791) (lf 958563) (lf 8117414157133615890572)) (node (lf 95119098552453) (lf 1925339) (lf 3449251) (lf 95119098552453))) (node (node (lf 10805715085) (lf 3288719405) (lf 1810525) (lf 3318163)) (node (lf 118209782145171) (lf 466999) (lf 7047258185) (lf 118209782145171)) (node (lf 1318945) (lf 1441185969646010416) (lf 2056371) (lf 1318945)) (node (lf 56628540153895) (lf 5839167571) (lf 3277079) (lf 56628540153895)))) (node (node (node (lf 11074117765) (lf 89464347826474012186542088) (lf 121510599237829) (lf 3309867)) (node (lf 46731190509587) (lf 3959840803) (lf 7181475939) (lf 3449251)) (node (lf 6789122479188201341064) (lf 105016045559979) (lf 59930565189677) (lf 6789122479188201341064)) (node (lf 15235063971) (lf 1026937276964864197) (lf 2056315) (lf 15235063971))) (node (node (lf 92919001391241) (lf 129205167038635) (lf 9076798002144061571222) (lf 3408193)) (node (lf 117108525670547) (lf 93091568025198314593222676) (lf 107598678058756990325784612) (lf 1376296)) (node (lf 981886983952629915) (lf 12685107381) (lf 1957999) (lf 981886983952629915)) (node (lf 55528088969221) (lf 110514274869385) (lf 210014908956734) (lf 55528088969221))) (node (node (lf 1302673) (lf 8707709976289488437388) (lf 119311374647496) (lf 3260747)) (node (lf 30238650343447) (lf 7010591510958326464662) (lf 128108608413863) (lf 1867876)) (node (lf 6375612447) (lf 516127) (lf 1007699) (lf 6375612447)) (node (lf 125905424130181) (lf 6241755205) (lf 3383707) (lf 125905424130181))) (node (node (lf 7674638256168252833928) (lf 3288670225) (lf 14832853205) (lf 3391845)) (node (lf 1253401) (lf 466997) (lf 128108608659657) (lf 1253401)) (node (lf 2214830105) (lf 1613893) (lf 1126035161941164210) (lf 2214830105)) (node (lf 10847144912193109418018) (lf 14698586323) (lf 3195163) (lf 10847144912193109418018))))) (node (node (node (node (lf 1335443) (lf 127005875314855) (lf 981902380739747986) (lf 3244321)) (node (lf 82814444134824463330082835) (lf 11879686313) (lf 14832803997) (lf 3244399)) (node (lf 84628054252200188107194376) (lf 3825541145) (lf 15638241481) (lf 84628054252200188107194376)) (node (lf 88521223381137) (lf 55531042021381) (lf 7852564533) (lf 88521223381137))) (node (node (lf 7231862348606289805445) (lf 8560118009301034123428) (lf 990910679573102740) (lf 3473717)) (node (lf 46730922074117) (lf 12550856883) (lf 15504023779) (lf 3219847)) (node (lf 7969822190145161560200) (lf 1548349) (lf 15906726061) (lf 7969822190145161560200)) (node (lf 1351717) (lf 56630687899719) (lf 2056411) (lf 1351717))) (node (node (lf 1155085) (lf 26941055131661) (lf 5973401685) (lf 3227973)) (node (lf 99516071190661) (lf 828761849185206420) (lf 1062975421309026468) (lf 125355869110316)) (node (lf 121506572230805) (lf 12685058221) (lf 16040943847) (lf 121506572230805)) (node (lf 95119098552483) (lf 128107668971721) (lf 3227907) (lf 95119098552483))) (node (node (lf 2214731789) (lf 12819243183) (lf 14967087323) (lf 3178845)) (node (lf 10256777031044749778962) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 10256777031044749778962)) (node (lf 14966595743) (lf 4228341791) (lf 13651140117477859147826) (lf 14966595743)) (node (lf 8412526040113757855906) (lf 14832738501) (lf 3260687) (lf 8412526040113757855906)))) (node (node (node (lf 4630585349) (lf 819750800968704162) (lf 102762974726248130400632900) (lf 3211559)) (node (lf 10403111059) (lf 3691421747) (lf 6376087639) (lf 3482023)) (node (lf 119307280507017) (lf 101716973658265) (lf 1925227) (lf 119307280507017)) (node (lf 2617548835) (lf 112713432342661) (lf 16577650871) (lf 2617548835))) (node (node (lf 40134926016521) (lf 8560118009301034107016) (lf 12617996333166656897046) (lf 3424567)) (node (lf 46732801187861) (lf 12550824083) (lf 15504007331) (lf 3441023)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 15906676909) (lf 10404368998033204142098)) (node (lf 29140078338083) (lf 14362935495) (lf 2056413) (lf 29140078338083))) (node (node (lf 112710479126669) (lf 90673421238059478307651620) (lf 5973385289) (lf 3293511)) (node (lf 117108525670533) (lf 30239992635415) (lf 61029808365607) (lf 1490998)) (node (lf 8117414157133615939732) (lf 1564735) (lf 1941681) (lf 8117414157133615939732)) (node (lf 125905692565667) (lf 8560262142083443753096) (lf 3326211) (lf 125905692565667))) (node (node (lf 5435957257) (lf 16040452263) (lf 14967070875) (lf 3211615)) (node (lf 118207768879251) (lf 3825655861) (lf 57731273498697) (lf 118207768879251)) (node (lf 12819095703) (lf 105015575691422) (lf 2023603) (lf 12819095703)) (node (lf 1368103) (lf 14027432137) (lf 3178773) (lf 1368103)))) (node (node (node (lf 78582687194285503361908741) (lf 26940786663433) (lf 102762974726246480931749908) (lf 3424553)) (node (lf 29138736029715) (lf 3959873587) (lf 14967029918) (lf 3375481)) (node (lf 119309428007061) (lf 94905178124558541550665770) (lf 15772442795) (lf 119309428007061)) (node (lf 6644097059) (lf 125908377247941) (lf 1693417238545760312) (lf 6644097059))) (node (node (lf 92919001325701) (lf 129204361732267) (lf 118211661586583) (lf 3440955)) (node (lf 99516071190675) (lf 93091568025198314593337380) (lf 107598678076773038304280644) (lf 1277980)) (node (lf 120409073885339) (lf 4094009373) (lf 15906676909) (lf 120409073885339)) (node (lf 55528357437477) (lf 99135754527527676485877828) (lf 7449862207) (lf 55528357437477))) (node (node (lf 918828891648401540) (lf 8707709976289488486564) (lf 119311441764505) (lf 3162443)) (node (lf 7822230220957683957892) (lf 105015777091751) (lf 13208337187768711561254) (lf 1736788)) (node (lf 2214846491) (lf 516155) (lf 958547) (lf 2214846491)) (node (lf 125905692598437) (lf 15705260236) (lf 3482023) (lf 125905692598437))) (node (node (lf 10805715081) (lf 3288719401) (lf 51133398294557) (lf 3342687)) (node (lf 118209782210711) (lf 3825655833) (lf 7047258153) (lf 118209782210711)) (node (lf 2214846493) (lf 1441185969646010400) (lf 1859795) (lf 2214846493)) (node (lf 56628540137507) (lf 6107603027) (lf 3424537) (lf 56628540137507)))) (node (node (node (lf 13221601413) (lf 89464347826477860678582280) (lf 990910679573217476) (lf 3522861)) (node (lf 46732801122323) (lf 12282405043) (lf 6778806307) (lf 3473785)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 59930162339885) (lf 7969714099905612644488)) (node (lf 11476983971) (lf 954875284611965060) (lf 1007723) (lf 11476983971))) (node (node (lf 110511187435657) (lf 129205167022243) (lf 9076770979996205891734) (lf 3440961)) (node (lf 117110136283283) (lf 101716973740197) (lf 107598678076773038304034852) (lf 125355600674856)) (node (lf 1286173) (lf 103916399599773) (lf 7449960551) (lf 1286173)) (node (lf 55528894341157) (lf 119311039013063) (lf 210014103650366) (lf 55528894341157))) (node (node (lf 1433745) (lf 3288719399) (lf 119311374549144) (lf 3342667)) (node (lf 47832447000599) (lf 9076653869361651925158) (lf 9076870068535266394310) (lf 1884262)) (node (lf 6375596055) (lf 34638576148527) (lf 1007667) (lf 6375596055)) (node (lf 99517413499013) (lf 7315497029) (lf 3178765) (lf 99517413499013))) (node (node (lf 1204243) (lf 97318524526761) (lf 121510733455517) (lf 3457381)) (node (lf 18143619768341) (lf 3825639449) (lf 128108608659625) (lf 18143619768341)) (node (lf 2214830097) (lf 42336097181701) (lf 958565) (lf 2214830097)) (node (lf 100616656707747) (lf 14295916691) (lf 3244315) (lf 100616656707747))))))
set_option maxRecDepth 524288 in
private def p1218371 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1eda3d0c4ed0f411e9617e87a48ebf0a9c3af477b854e1dea39ac5810e691d8e15187628f230a5c3c847478a121d1a391c0430e451d0e2bf87428e9f0a8c3a74827901a1b5a382c58b075a137a251c3ad0945179e2f3805a8de708c43cb45c58b8a000234ec03504491a4634f86f3097d18ce356863284cf01e413346858d5a1a42140c2890502018a32cc03f0e090f461e885450cb21a9c34246618e361a5a07bc58f01ee0b82314c6a30d32190c35486290cc21a7415c462388a2188a412c2a7067e2082411c2a7104316ac11e83208c4702a431186a9103f1a642ca452f8a5e132240ec491091e1c7a40dc40d081d1ff63fe86dc8883110402d4819889e1b4a220c5e10d4a181221dc43b0ada110240bc58b075a1102344c029023d179e34485e6885710ac26b481588a21ac2409c1a7045120460dd86c6901f0a3c3d8480d888e1b6a382c3f10e091a0e026814a8c8f191c341472987ea111c3948594881b158420684bc901703bc21e480987ea104a403c2e105be03c43b748058a7a16ea2dcc53d0b711afe0df81b30d7d200e1fa84309003036421e47ff81b2123421e47fd8a5e09723fdc1dd09851fe611c81a48fef0a2c020822c8feb140427047f3809a061c0aa45c18d4a170400046478d2a191a394c729081d1fc621f8441080212523f7c5810b2a1a643548661015e1a74374465f8cbe0f423f6c2a106720b223f5c29106520ae23dfc5890f7d1f9e1fd87e68eff11543bf47e9890e108239ec2e305c209b439e46f98df216523f3c43d0786110a3f2c4230af60b22251c0430795128625084a30c491f8e2ae84128fc3037406d85c88fbf06ec3eec28f0575188e31186610fb70aec34ec565082517ee06f82d28bef1a742fb45db8bb617ea2f1c5e300b519f613c867c8fb3160c33185968faf034416246198ae6107c08b84248baf175c30c47d581de024a3e9c53b0f711f461fa85970e52104a3aac1e105911bd627d84c28cfb0c0c3aa87928c2f1bd430b45d38b0a19f42e986990b2d1f3e07a82e28f970cb43e547cd82d604f232dc65b07a11f2e0be83768cfb1614330867d0f891f262b985690f8f03cc21f47c5897a158420a473387021cca3e1c34f05bd1f06079830d05c11efe05484148dd31ba42ca47bd83fe0b7a2cdc5830dd2166a3ddc397098d197619583748b970f442e5865c8f73015412e435f83e60d7c16845f98cf217e23dbc341047a096a3d6c4a709fe1eb23dac4530b311ece253858b075a13f427247b183ea0b42374c6e90571198e37482b68bdf11f43d841ed8d5a198a0f3c1e7000a07b2059c0010166170435285ee8f630ff4212439b83ba0e6c26247af82ea0dda3d6c1cb09851eae25484c08f530324211465780720e4c1e545c38b86195c1e847a781e60eb421f47a58b061e8e1488329056d1e862bf849b09711e7e1d98505075d1e761d687570aee13923cdc06d00d60de23ccc5110a2612da0b6c16d08de12521dbc3f5085d01be1dc806f076d1e5e2d183168f2b157c2de479389f2166a3c8c36305a51e3e3af878d80c604ce099836b06451d7e11a875e8f170e442604789826a1c923c3c65907a11d7e1b483208e5f1d7c1bd85590e5d1e160ed82c68e8b1d542ca42ef85de1d123c1c23906491e06062877f890e0fec210477d86860c8a3acc45b0eb11dae191832502ca1daa3bdc20306d20b723bcc0bb05891dde22d86d68eeb19fc3a1477386660ca43614771845a0664117476f8406018a3b6c23904ad1dae13580628ed3072c11547458b061d123b3c6e90b251d9625384c08e8b164c37487448ec70d1c3b0c1cd05911d3e0e6874e8ebf0dec39682bc8ebb08c428c475b840e08aa3acc44508b21b5c39986da8e8f075c3a3467f8cfe164c2ebc5d70d3d1d5e1d6858b087d1d5637b837a8ea70d44368475183a61d3e1a382c28e9b15ac261474b8ad20c8a3a4c1ff05520b8a3a2c5830e891d1e143822e8e8b0a3c17782ba8e87126c27684bc8e83189c25e42e58ade0b9239fc1ff05520b72133c2670e7b059403142838506018a301c5db0c051bae375867c8e771aa433e473983920b0a39bc52d09851cd6223873387ea10522fec6a70bf90fbe05f872487470f341e583ef07451cc615280b705891cbe15a872d8dce18f2395c45b0172048a394c6ef0d311c9e286822a8e4b0ffc04947238a160c3c0ed822a8d57154c35583748e430d8c2de471f80b60f442f186a70cb11c761bb86fb05a51bf637e83748e230a9405f82c48d5716ec38886aa8c63176c318471b8d5a1aaa38cc5a90af91a6e34e869a8e2f05a404780f88b7312342dc4715890e16c2389c6af0c5f1a7431747118d5a18ea387c5db0c511c361fd84388e1702e41ff84208bbb17741f986918d22159a384c0d105911946026825c8bd719442e8c05b0ba217aa383c1b3056d1c16026807c8e0714bc0f084c28e0314bc26146ff8c561a5a340c6ad0d011bf616886fb8c7618ae356862a8df30ddc37bc69b0deb1a7431f45c98002016c2e286a70bc5171e00085c90b8d189e31386f38d1e19fa378c28f057119062ed86408ddf1aa433046ed870a189600083d10b8e1a5432d45d58baa1892375c6a90d311ba634c86e78d52188a372c33f063e096220cc503040e08b2208c4110aae1062371c42f0aca0b4a225c6db08961b4a370c391083d) (q (ReplayFast.packedGroup 6 0x1084461c0bf00110906135824091830cf41614041808208ba45fc2a904160b8a00cc1210032049245ec00504211f3e17d837685cb0aac3e742dd85ca0b72330c2f50b2a0d64330426d84d609b40d2433186620c62375c5630dd6165a429c49d10a5175e10d85d70b2d1bae37584b88eb70c343ad48bb83de08a245cc30d01e2049245bc12702c6048a45ac30d040e08b4093812302c60a0a3a0c421083e02541be874105790986130825f09a922ce2b184f70376198c2c948b181360ae2457c4fb0ec91cd605783810e6922b60dd84be915713ec42c48a9891214c42d848a78a8e12b438248a58a8e12b427047b9850e1ee2451c4f30b2522863d881f50ac6135244fc6eb0b2d2276139822c9137196c0c785c690a307cc0f885c88e270a8c42846318aca10c22efc28d0bbd085614782f10c821c3c318821506e9139e27284df03de14f438984e691330314213421585a2085415b45e382ea047204bc5e30b9a171434980970571006e00d8025045513660f784d8912f0fec370489581020392449c2f50b252246154858d04160b9a2a6c54d0b61177e0d382c8887f16c42b884c281f310fc21c8171011203e22ecc33506ed03de21d843f0fe215ec0b980f6809317642ef8048911b167c446488f87f6107a446c5a10e3d222e06182c4911300a4443c273044922162b084d2910712b42be48818192108c00d812290ff11f421047a987261ea243ec1db10ed21ee25384e490f3036424686a690ef142439b4875824a048c0c380d690e702540ba812690e30abc09a83228d5b0bac05786ac85070a2c14146ad866a0d64356486f851e0d64169486d8ece0ae2050c02b0142041a435c55f0b75215628e885490d30a7c18582e290cf08fc0d248658552218e155800890c30a6414d85c484df15dc211420f84de083a1a2c0f508061d5a05dc34501760b22404c29f058d1126224880890bf0fac0aa485d812a1cd242dc6d3075a1b6a42cc4a70e05215624e882a8cc319842de435586aa21541bb429d853a127c2b3485784ca098410d485582ae0c621afc29706bd0d8614b80dd06c1214e32d849f0b8d1f1613b835b06e906f639d86ef070e06f43e240cd8d6e02ec066800890a30a9400441ad893e06b2427c4a709fa130a426c12f0d791bde37b8374909712ac263484180a2009a41fc6f70b2920ee110818f043d1b1e2d1829706310d861b082d2825f04bc36b467b891a16f20bdc02d02f6041a337c52d0d8d04be09786d0835b06b425c412f825e1ac22e5c839082611461ee85ca860f086c006821e825f16042288307107604bc04a80a50b2a1a8c320867b0ce61adc36281550a6601542d885a50cdd1f2e36281e10db919ee322867386ae1972337c5a707ad19ae16482cb053e0c52322c34706921aca2fec65f0b86173c322829d0cf60e2a097c30708a216042d185950d2e1a8c34c86330e3619042ed86ef10820d5c2de85bb107e1f2c41c86670a86150433584930cde17f431a83dd0aca0fe409743dd88260f7420a466b8b020fd439a841307ba172e2e5866b08f5199e2c088390bb2179c333867309260fd439a841307ba11ea424c17906aa0dda423c27706a60dd2422c5370b61210e0168181020d1f562e2866f092504be09787d49083168c0ad8367020920fe13e818106f120f60bc815f020920ee2c08451060e1654351870f106e1b3241cc3f708c6104a41bc0a90fd50d9e2d1815f06cd056e0ad815d0b7920be194882e906b09143cb436786ce16f2239c129091a11ca419c5a50a5216c2418c3570f9520be3f58357105d20460d98810905f1cb41bb482d86b60d742e6482b836e12e2321c17d0d6d187613682108c030a7c161431b8b9a190c1d442338936135a02dc05b0bce18743008233025e0c6a414c3f908251c4e38985ba904314cc2d848078c7a1b9c38347d58b4616ec18d82630a2a1a2e02d868b0a891e3e29585188ef30a943bc46c38002187411942538aee10e2023c04704a5197613c865c8bd717ac1d544c58d861acc19586b487d3131426183e9073d1b0e19683370d8505a636e84f70d79023e0b4808f01f519de2b984208ca30cfc32845d18ba219da3c3c2a70472071c0ff81a50ad60b8c16f80f106d2018c01e828504491d2e157882107ad113636d844d0d611ab6147866505721b9c31646a98b5a11ca229c6b108a61b4a353c43b087a162c1d846a5855e0ab4004469581721f52349c293052a171a32ac5ad0caa0c8a347c56f0e9519ee24f86848cf30ab419246758ae6108a336c57b0849199614782d289cf0a3c16844e389c615ac273465582720022329c2590c9f149c1eb4639867e1e3a2abc5810aad173e31c85ce8c2b18e430a405b8cea016a000c6750001193633a864e8c231a5430845f38d2a17ca321c6950c99129635384a48c6b1a9c3c345c58d4e17122ecc6a50bb1187e352866c802f190c00b461b8c86186a2f6c6430c3d159e3548566810f1aa404345e98d5218d22f2c6790ca91786347865288cb1ab423245678d26159a252c67b094911963328464810f17b4043405b8bd2016a2ecc5e100b517362f2805a802f176400b40018b9a00022e7c5cf00011f4618688068f8b16143e246e98b061ba23c7c2a70f1d18a62c486288aaf111c3e8440d8aae10323cec58b0f391fde28687f68caf116c32b47b78a56) (ReplayFast.packedGroup 6 0x165435186410f8a1a842f2861b02a2110413e802f00e620ec10f83bb03fa0eac326861282a3160c2ca86a30c821f1438786970e360d740ae815b0b7e1e542cf86e9056e151404f889f0d0d021e35d86cd066a0ca419986b70da21b142d48087051218e2043c3350d6e0ca436883330d8a0a9c2d48327081211142c185950d321bbc351870f0c821af42c686d308ba13e421480f3125a1e34026808701ca0d3c1bc82730a66097437281a702a2052c23a80950fb5039615385a90efa20941708137022e23641eb408786521b442d483350d6e0c9c15383330d8a1e3403285830b2a1a6437786a30c361c3c34b871b01fa0dcc1b880e502ba055c0ac815b0b7e1e542ae859f0b4214f40c182b3037206ac1ee80870c49060e2d482a70f1a01342c1858d0bae0aec0f7809505ce1fcc0a5831f090212241eb84ad0f1d039607281830b7e16f430486050aba167c2d085e70b86215c15983dc81cb060c30486050bce187c24985a1107216ec1598856810b225407280850dd1204647382b68ee7106c41046d5908a22141f386f4883711f4241841b11060f5a30cc487018a05542d285a700a6186448c83eb074119be24385830b62146c299852d0cde1b5440888b309711aee17e83030d751b262c688be8d831dcc364832b0d81014e2d385a507ae1224029815491e70a9c47946f5910a14b41cf80250de9082e2c680b7018e0424004820b10d124e618682070b1a140c272857905c624de467810f0831185e1e887c50c2e215a3d1c72d0f4524ae086892a8d530ff43544789854e03b43c44935836624d2499c187126524d617c87a30e5a19ca3c6c20d0f1924ce019804b126305540138489073908362c6820d06d20b9a497c8ef029d24b608c892b830e1cf2457c40301ea024c0b688ae92230aac20180f51222024a494c309040e0a7c25781c905bd220e2d28882923f12bc48f4927826a024a492c1bf0d89220607984571102002246cc4890fe51ece0608922868b1e9c1a284fd0f66082c2968009072a2362491c187023d2266186820705b9210606088408e03075c38040b3810602ca20cc28308311966243889885130a240c38658923f082c272476983fe1da202fc05f031100fe01f891e924300fc031491f830e049a010c2670239006601b80190246099c01082248fef1fdc031491d82ea24123cfc5a90c711ad6274879f09c1058e19a83290d6901d60a7815302c601d40c5491b890216c236ac4f909ee1b5248cc39707ad245e1c8888481ab022406a45eb8bd60ee235fc1ef069e0b7235cc6bf10221ae248ac1d7094e1c02489c3fb0dc124460b6843c921f107c0118420921b12b42d585268dc31154370490b86fa2212484c47d09060f5a479c40311e524161ab8904920f0a9c171490586520dda481c3410b6123fe1a488fe92030bd41a883748f8302bc3f5460d8b1e0a9c3e042f785ee17ea0e1c0010c1a070a128c51b04a1239e473813891ff030c47b48fd8aea045c16148fb83a2079447cc3ff001121360ba884c8867036421948f7853e0c2c16248f5867a0b12129c25309d123ce09a887105b2024a474c1f505a91a4614b88e8889f113c1c086910b2d19fe2bf84ed0cfe1e82478c2eb051e0d64168462d860a0dd22f4c5e90c5923be24488ed89020f5a37ec1ef0df91ffe14782eb056d1eee46788d700c51e0e39686f08c0f181c0c146798ac60b42331c62b0e3621bc3ff85bc84ab16a412a465384021fe229cc893051e198a29ac48f0b7909561568239067e0c84192816b04aa00143c182810a6909b60e785390f75095611c80050f060cfc1568055009a0f5c25886790b5605ac31c836f04da09c412a85188c9f14ec327453584b214d4329472f814605f439748eb829e054c03a805691d30d8c16848e781561a4a3c1c33f026e16b4352878291cb02a420948e3814e06f2414c0991051238611f86798b5619e2291c5230985202e201880a85bf233c16f81a504d60db244fc1b90356171a415c57f0936227c41544418882060a46fc7950f611fe615684af038e1fe246ec13702a5149e11e852711b7151c28c46a9826e1aa246cc577098122d63c5839108b609ba3d3c58f0f4d0bb62c382ec906f0bec41b48678962219a2dcc58b0b711f7e28188b48fb716243ed46eb8ab21baa3c3c30d0f0d1ca62c087288f4f11643d347b98a6a1ee2176c2ed0fbd1ab62c486ac90870c0442148378b1220da001c5ad00051a76142869c8077142c01d47c78b1e1f1a37ac4a70de9219e156886681770a9405d48d3888e0eda34ac4030d290b962c782e4915f163c46948a78a02229a442c52d115d19be299866e8fd3031c32ac1d9058d11ae44088b701f50f5611e8324857b03143f442b58a5a1e2a120c17308d6125209cc2b50ab20af2001c139055e001c00183d50caa0904192487b83da1a0444284308d3b075434e47ab8722142c3d544ff89fe21ea46bc2a704060da416f48d58af610e2277c49903de1392119c4ef0465234e20180f50885234619f813502a5233e171816f05bd23360b6844285e70bcc3674887834e221a465c3ff0f7a15ec16347bd839207640044705884610841f383a0806b0a1401a81d5045d0aa615487bc8b730eb438285b9087123261ad85430b7500ee01d81dd045d1ce61518738918f16a4150833d06451cde0ed8736918b))) (q (q (ReplayFast.packedGroup 6 0x4741fa8175120a1b443bd83990d6e0cd405787ef06ee0dec3ac86e902720f7423b834f04e600542b18693034e0b74117865b03de13ac29f84d4873310041cc45e38db6160c22282fd0b2a1a842f286a30e1e190434b86810c660c3410982cd0da6117427883a701661adc19a809b0512123c24883ab09b20ddc1ba817502fe047401483bb07720f6c00a84a109ae09842a5c18f0b9113661a785b709b20b721d5c33505fa026c2c185950d461c3c34b871b0d0204e43ec80ab0abe158c14988c909ae0e0e2e2860f03f10a2638d854a8167102417e858301fa04fc14486d10b460d5c14883290f4a0c643f58317032202ca16bc583088a0bf42ca86990dde1a8c38786410d2e1c6c34086df061a163c22b84590e921b5c1d886d309e20b5c04a87eb0da20a9c3bd860d06d6018c1a780650636104c20a83dd07060eac35b8335013611dc1bb83750b3612840bb8261052617221d5c3ab0bb302d400442d7861a163c3a482ab001200dc08e8175120a1b44153860d05ae0d3c2ec86b68b87010c14f830d0b0215fc36c850b03b61da40b182c68a9707b4340842d0aba15842de86bf09ad0e660c2806285130c3406284010ef61e24144836b00c50a2618684010e7e0e640c282888983121c2d483430b62053c2988525026e0f5a200c03d030e04721d5c0c105ad0aae15588ae87331dbc16e431b87e6157433d844285af03cc2c7830d05c624ac45781ff0513047401b800880971af401086df0096111418184f30b321a8c320830b053e23fc01786b7016e031c08480090e9e1b1419b82790ce60dd4368834f067a0b740cc82c285030a9c483861d05c109a62d482a704d109c6446868482b714b42d8404b8042111435d804b01e6042436686bd0b06165435186410e1e056c22285830b2a1a8c30d86410d2e18cc35e86df09e603f409f811b00d61b4436285a9068618e43f984870501012e35d8021088a1b3435e85830b2a1a8c320870f0096056e35b8335013603943e2815a8097111435d86cd0b061654351861b0c821a5c31986bd0dbe13cc07e813f02361b4415385a9009601ac362863904e20a06144845c80d70ccc13c831f036606e43e2835d044201ac220404b854e1b342c7804b05021b1208dc5a305220ca4482884706aa11041ab807106e9012e1a5858f125a116422b85a90ebe095410882e3022e046c479804b00110a0635e8673063e1b441a785a9068609a60f38268833b06741344271890e031422d834b0fe608fc496815500a2011408e8619104108fe2b4882083cf0d0c2d4877d064204dc11f88a907ad067e09a868300c5014e29685070985012e02983b10b1e04cc13483690636012a0cec2e7033e0c82027c3430b5204cc2c782d706d2018c0ce8867125e23bc09b804f02a906761a185a903ce06740cd857d080209c40aa8833009f013c1eb42718b52001424488ef073e09c212ec537050209721b9c481029d0c7e199820b84f20dd2025c3430b520ec403189330096052c013816d026e0c7c1cc844307ae15dc294820b098509a6173832104d2084218dc3430b520074012814b02aa05b409b831f0912110c1eb857704e2079c295828104b109c629484c10417152c28c40218b1a008414f830b0416081c49b8868845b09c435a420b888a1af4181820b0b32165427c85810eee1b4a105c3030042082c10fc6a30c8200ba0fec1df001100be47b8347067a00bc36241b9860606ae13c837a83070cf447b8163816e019e0638008805f19cc3684021805e0c34103858d088a1b342c182fd0b2a1a8c320870f00421adc0ae804702c603cc22b89070dae1f0436840218d9a160c22282fd0b2a1a8c3878641005e0084023806702c70ebc49c4067861a081c07982e511321b241a7800906ee030401b85e280431b3418682070b1a0ca419980670da20084362845d0b52241c3fc86390a0a03b401a800882bb0c34103858d066a0ccc0b186b3054e241c3fc87bb01da1a7400440b3802602ca023c30d040e163402185050eb608b40d38273056e0dd414687c280430c34103858d01e60b9444c89070d921b0400481d5018200dc0108224805f111435d86cd0d7a160c2ca86a30c821c3c01786d708b6019c3e280470d6e026c072815b82a21d141bb815784fa20b20a8c17702fe1732072c89f1021026e14a809b0dd1011e2c185950d46190435e87c50d2e18cc07e813f008e1b4414885a306ae24141aa808786ea01c42204047818a1b4c2c185950d461c3c32086bd0f12011c3a2867d06ee09cc13e86c5105a0cfc12a80090016014434982b7034e06ec3fe40478b06165435186990e7617b40ba85a90686121c33785b102aa09e40d9851b008d019e2c6832706520ccc36886c50b520a9c3b9402f8d76111436685830b2a1a8c38786bd010e00bc35b87ef015e11d409c87eb037606cc36885a90dba1b141a08844805f1aec22286cd0b06165435186410d7a1f14204869703da163426582cd01fa00bc22e86db076a019c3a2837704fa0d74416831b0be602144014067827e11142c185950d4619043e285ed099603f40a8844100ca09f40338375069e0d5c36882a70b520d0c31c83210d8a08c40d9824c805f04fc35d84450d9a160c2ca86a30c821af416680fd085203cc22c86d3005e19f41bb89050d8a0d3c368833f01ca1e7a017c4f90b06) (ReplayFast.packedGroup 6 0x11617c80e4806707b42198288805f03cc07b40058042011436f86bd00660514002830b053e032c1628327058e1af4181802f11ea18ec31f86d10c661a6c2d18357021e15642bf83190dba04a40e881e5001203b4392410f8d7a0c0c2ca85930896245c0b44005828a0c0c36b88270b0216543518641061600bc00280b7018e1b440d5800880671b342c186bd0606011436f8021006601a42c984eb09f205a436984a7056901a635e830301fa1a5c35186330c821c3c30d81b90d6e046c062848703061b4433b86c5068601ac0ad816880671b342c186bd0606011436f80210dae00cc2ca8593103220341a2816880671b3435e83030b1a03f434b86a30c661904387861b03721adc08d86d1054e16a41a181330066043c362875f04aa18e42ec806902ad043e35b83430b521af4181806b063e05a41a784a702b621c42be8481080d00ce35e86a30c821b3438781b90d6e03f418186970c66046c36883430c3600cc08785d90da6095427c806b0d890516185829f01e605143648162830703142998114800b0c2c14f858d03060cf42d482c3000e0014257819b041a15f41928471080d0396320870f01c908463968138841b03cc3648008841316042c186ca83730c0c2c180e4821f0eb43e4810e80670a9c0198144833f019431c410f81e60a9c3d3881702da013e120832280670d0c15385a90266163c0798911021e1e043f8820d075a018c0c3811f006600244488255009d011601080fd0d7a0c0c022819f0da20824366830b016e031c06580090dae160445186a30c8206ae339874f0d89067e0108045012a1af418184f3033e1b3418580b7018e032c00486d70356155c22384750b520cf43a7815b0b621b1436e851b105506ae26581ab0db5067e18184f301fa160c45186a30c821c3c30d80e50d6e01ac2ec82550d89011635e830309e603f4022819f0da208243668211114616642bf8827089606e436e42118606087a104c3030b06228c34b86a30c66190438780e50235067e35e82a7033e1b3418588f4833f0a9c18184f301fa160c45186a30c821c3c30d80e50d6e01ac3628255067e16a403486390ebe04cc0abc187033e049c019800880d30cfc15385a90c721d7c09981870fe6067c240848900120f5c01987b305b22092022c6bd060613cc26580fd01e6067418586cd0b06228c34b86a30c661904387861b00d21b1407286b70236011436840e5866a055c07282951161055e3e2815106ee055c1bd419d8b1e03cc07b8145024606741d841b98a5a04220d5c2a70b1e03cc07b8281120e0b841d88007000a08240cc836b00c624844608874833b00e443241458b1e03cc091812100ee1cf208ac487069619dc2d841098a0e22d2030c3370371011619f8255054e163c022810905ce018408a406984f206cc0348131844205d4344410f8b1e0114084810e822b0a9c0ce4061842215cc2d68061092a10f2087c34304d104261b5836900c6248449140878b521daa034c3330355017e3d18904808b03cc2c783b10f8e1fc421d857b00c201740c28241023e0b9c45e80448097071c112827f050a018a01ac16500be0db2010c04b061a00d414f802101da04243de82c6804300d4010804b061a01a40218087016e031c3de800903fe1c9a043c021009600d403484590db6116c36b83f50b860ed414f86df061a111440481a703a6076c3de86c50dba01fc27685910d2e1a6438d873b0f421d0c1ef851d070e0b1419e86d10b460d5c29a85fc80d30a7c36f830d088a0ec436984f100d21b6c22e83a701960b1416381a7039207640ed80090dba1c942bf85910d2e1a64340873b04661d0c0f7837d05ba23fc19e85ef0f9901a6186858f0e92058c14f82ab0caa002201ac0210dbe012c1868445059a1b342c182fd0b2a1a5c351869903da1c6c320870f0c061bbc08a80d901e603b40788109021a043c36d82d708b61b5c1fa88d3091e124401a86b7066a02bc04d87eb0dd204e43ac855f0526005446485c70b9217fc0a8813106f601a40a240358b06111417e85950d46190434b871b01fa04fc01a86d10b460d5c19489051192021a01ac30d0706111401a807c870713ac27686dd0ed200ec004407d854e04fc2c182fd0b2a1a8c3208697061a0b3407e807d001207fc3c386c504c20d3c154856907060a0c112438383360d0c190426186ee0dd40388275088101f609f86810426002c03e835b0b6e16d401d86dd09361a1426a8293052a0e0a01dc283007501f61bb837504e601c401d84410dba126c1304035861a0ccc36285a90f0e18e40268285001201f41e3803485af1b6c3668583088a0bf42ca86a30e1e1a5c34081ed04261b4c22e84f1074e10c42b084d703de0a0c11281a70f4a0eac36884c10d6d04562c1844505fa165434c86ef0d461c3c34b871b0d021b7c10982cd05ae1b6c20080950fd61b4408a83b508b61d6436b83f508260f742f185d90d6e0cd404d84770dd204e42af85630526005446485c70b9e171432d86490c1e14fc1c581f909da13522ecc0c10bb1178e186877b03fe1cfc1b587f6822b100408a86db0b06111417e85950d46190434b8681061a084c16686d308ba13c41d380c5019202e414486b70012136419a83ab03fe221c1ba44018db6160c22282fd0b2a1a6437786a30e1e190434b8681061a178c22d80430dae)) (q (ReplayFast.packedGroup 6 0x168c1af87910d2202cc33040f18542026c1648499034e12f2076c58b027e1af436b85810b2a1a8c32080850d321bbc34b871b0636162c36986d70b0203b436e8381081e11d40a7816d088615dc2b984df0a9216c2076c6f5110a122442f403f88ba1af436b803f0da503963aa85750da90216193820b0c8900fe22285810b2a1a5c351861b085213e401786df0b161a842f286990dde190438d862b06b204fc27d83490dba0e0404283a5086a136c26e83b900de00fc04d86d106be1e4434880b382be085c220837881370a8438c403f86b21114330803f0b460a8436840858636103c23a854d029e15cc466402f8d0218ac1ac81f50f6200f447488a105320a6c0af854301ce17c42fa802f0b8901f616882d301c2214203dc53d03de138a039c0511261012e33085bf0b3e1a2a023c6990dde1a5c31585c510c20fe41698081082500fe2c584450cc216fc2ce853d0afa10d4274403d8c561c6c46f403b868e1d52017c5e704fa0c1a010c403124d00660df8138800b0e540f188408003000414f8005061a008400c8037007a00cc017858d040e21a43dd80ed12520022019c043006e032c16381c903b623e4382402f800a0064000802f0b1e010c014803b0ad6010c14f830d009500be0028019007a000414f830d004200bc05b80ed0e7a0482017c021000a0c3400c8043076200bc0148001006600ee36f86d70da61b6c36e88270afe13b41d383810b220ee42f0869e806700dc14f830d03b60b0c01d80088033000414f8005061a008401980350032163410388cf083100d606582c70fd207240044019804200141868001053e00d400c858f07661fa4286830d00660f2c1d1830d0ed20e540044019806a0084002830d000200cc01f83b300f60a7c186850d00320e8c0ec822e807f0c34079803f033900d60108005061a0004019829f008e163c36f86d70da61b6c3de882709e216041fa83a7058e0b0c2c880c3018e1a5c00481ed03fe10c406c833d006a0492033c5850e65012e0ed8509058e031c1f4404787620084002830d000200cc01786df0dae1b4c36d882709e216041d385910d2e07b440180d9024600fe3a48066807707fc15484ab05be0c740d24033816e03b40914019861a0a0c14580f10e7a22e2000c005061a008436682fd0b0600042c68207003200cc01f8595104e011c01d8072808f03143ef403f803200cc36d82070b1a160c17e830d0d461a64320870f0dde00fc35b815d008e1b4c1d784ff0dba1cd436b807301da03c403e8175024e025406481390096002203ec90506ee0834368407382ae049201fc30d030a00ee07884188067081c2c6830d006e00f401980ed01e20024031821f055100ce2c686c910c60b8a000c6df0d9a160c17e8005061a008401d86b7000200cc01f83b30896010c0d586dd09da164c351870f00e500ce19a858305fa0c3436b8827103202bc0798043024a05d441786d10c1a0d3c13383770c7a18fc373869b0272164c0d384eb045d000636f858305fa0014186821300420b342ca86a30e1e000436b803f0db60ecc01986d300e701cc07680f102c501ce021830d02461cac04a80c900121fac116403385fa160c2ca86a10bca1a5c340833501360b3427883a700660eac247807300520ee41dd83db002a128426984d70a7e226a039c58300660e9c27882fd0b2a1a8c320869703da01cc06c843110f615942db859b10e60dda039c6a30c821a5c34084d90f5e049201fc30d0b1e03cc0ce83fb0e9202e4440400185fa160c2ca86990dde1a8c38786410d2e1c6c3408335013602bc3f786e9027211e423b855f0ac6159414988c9082a00542e085cf00021a4c305865f0c26054429f81f90e8a0ddc26a882d09da09ec0e2403b8d9a160c17e8005061a00840a2803b104e112c32c8183018a010c1c8803f057a1b1445b81270dba018c2b68175037e235c02f86d08077008400281450db604fc36f86cd0b060bf418680fd0b2a1a5c351863303da1904387803b0306031405982bd0d8a03642bd83f30ada0ccc217843109220e9c13086d3069e00fc3e8403b804200140a286db0dbe1b3418686d707ea08cc2488073010a01f401d86dc80fb0bf42c18043030a03c42ca86a30e1e0c34276807d012a176409c81ff0097012c492407d85fa160c021818501e20c3407b85950d461904093807d02ea2414368408586520ccc36886c50b52095431c85d9007d01ce01080050d9a1b5c119849107ea0bf42c185950d42179435186410d2e1a040f6813f061a0b3407e86d309e20e9c21880d909b2061401483b907760e0436e80e506ee021403985f30c0d03963668327066603943624185861a048c09280950bb205d40c38185105e1cfc03183690da108ce17e85830b2a1a5c0f6830d00660edc36980d90086048c09280950bb205d4417822d8bc61b420a2c58f028900ce27883a70065087e257822c841b0a9c3e14019840e163418680f305ca22643a4801900110516186819d016a05120b1c0430a1a0a0c32b816283570e4428583ca82c71dc40044157920e00d601a82dc806700cc2c8407b80860c342858769079a0f2c1ca800910ca03b4092807b0e79051618680f3033a1d24060800880770c3402180f70a161da400480c1116e00ea07bc0ed016a048a019c0330d2d03960eb85090e8e1ee42978037073d) (ReplayFast.packedGroup 6 0x1adc368886f00fa036436d804f028b2064005402580021b3c35e835905e21b5c2c0820f0dbe0a3c07b86c505620c442b68577007e14dc0a584fd109e1d940a28025039e0ef400480910245052e2b9858105e20d6440c86d502961652107c20f1145085e25d8555097d083e37f880e841b161c456413b864204ec192420b85460022103c3590cc507e625782ad0e3106e61a48487033105963ab83ad0371052e3518327042901762c4805c827705ac09d40b58b120592037c5a9068602d4157813510e20c9411e823500de052c0a7805511d907d6157813507aa0f5a0f4c5a906862114240848900a2078c3db83d6839b07343b6405d866a02bc3c1837680af0dbc037805d00ae052a0e2c28d0af6200416941b981b205fa0d2c3490186008415082c903a20794004407d851e0d6443780d901c6048403e817504fa0de20bfc58b05aa0b4c0f7855f0f2a16ec246853d04a5013e40b875702da15ec02740058072001208dc3ad0b1613f4253814500a5012e2b788d4804302d4010403f8002111401f811b08ae116c36786bd0d6e1b6c369835905e213e42cc86970d4600f4320870f02fe06e436680cb0096123c17884450b321a8c320870f03721b341ac806b0d8a1b7c34c873b0d2e1c6c3198347034a1b740de8909104215d42b9859d0b52169c16484250b761b441eb81a706fa0cb41ec857f0f32185a0dec3590b4a14ac25685270a8e1b4428c8297065a1bca0d2c347033214dc0f084a7083a131a025c6cf05e213e42cc83590d2e00f438d81ed0c561b8c2de87950b7e038c2a982d104ca012a0cec583066a1be208dc6bd00021b3c1788359007e1adc36b84450b02165434b86a30c820114366806b0d8a0d1c08d83b508b21b6c01e86df008e12440c386dd02d202761ac82f10b021654351864102fe01ac36280450d9a0d1c34b862b0d3202742ab81bd08ea01f44108297015b16a4368409d86b20bc42c085950d4619040bf8095015a0274428812482ff09f40bf8378830f13f442c404785e216042ca869706b200f41fa871b03da18ac33087950b7e10b42ce82d10a7a0e941d4882103de07c4271864b08ea13ac02380ad0aad046e22e80fd00021b3c17884450dae16042ca86970d46186c21486d309f200bc36f858b06b2190403586c5008a1b3435085e50d321cec37786330c56046c36e8381030a1b4414b85a3065a1a441af8355120209f410b85ea830b0d1c2d4882108ea103c20883f3012a03c208dc3470daa078447e80e480d709e419b8374807f1af400086cf05e200fc222845b0da613e42cc86a30c36190434b863306b2031409f80fd090e06140ce86cd00d6160c10a811b0d8a0c9c0c386d0833b121c1a487d7059606642ba82a30cda009441081e88333056c41985730b4e246421241878b5220820c2c487018a116c08c8311069218642d8815502b60fb4292809f0bde0f5a04fc01f074100fe22280010d9e1af417886d70b021654351861b0e1e190434b86330c560d6401f813f01fa027c366828f042a203c332811b064e1b7c36885a9030a116436d80e3016605a436e81bb05da02c403e827d0f3608820c2c4450016117204fc13f018602141658779058a0a8415186d1001219740ef86c4801703f400086cf05e21b5c2c085950d46186c34b84290da613e401786df0d321cec377870f0c8218cc1ac813f042a046c18f83270da21b142d482550bb20084004800b0daa1b740dd8381089e0bb425e809f0ab6198440d83e108c6214a0b2c329042900861578020822f0a8447a411181b21b8a010c0ef004103de1998807063d01be0b2836e807f0ba400086cf0d7a0d6422286d70b02165434b80fd022e04640888311007e116436d803d0dbe04fc3518641010a01bc0b488ab01ed01be07e82e9022e000436786d706220464088806f007d04962c085950d2e18ac1ac82d10bbe055a037c0010d9e116436d806f0d7a0d6422285810b2a1a5c01e86df07ea04fc3518641010a1a6439d871b03da18ac092856f0ad20b240d380b30dba055c0f781f303e2057429e84e3074a10b4401848f0b660b3c2b3851307a2058e2c083850e520f8425f415d8b7e16ec247855f0ab6167c16984bd01c20e1c37641578b02165434b871b0c560d64168815d0f29049636786bd06b211142c085950d2e00f436f83f5027e1a8c32080850e3607b43158699024a1b740ab83a5085a058c36882970b461a442dd856703de14f424c84e082c70d642c085950d2e00f436f813f0d46190404282a10b520b2445481a702ba07bc45283d702bf04dc1b9415d8b02165434c873b0d46186c34b871b0c560d6416886790436157c37584bd04fa09dc2dd8511070a20720abc73b0d9e05740ab86d082bb0a5c2d1869109de159a0abc2a10b520b2445481a7028a126425684b907ae146c48d414589ca137c0cc820e824b04fc04284a70e0603de362865d01e71b44076c5a90167056c23a890b0e5101be35e8359088a16042ca8697007a140436f403d8d0218ac0fa84f3007a23a433c842a807f117435e84450dae16042ca86970d46186c21486d309f200bc36f858b027e0d6401f80ed074a10d436983590dae16042ca86a30c82021403786dd094e039404d86c50cba1b42037c4f906b216042ca86a30c82021435085e50d321cec34b862b07020ee403780f10da2)))) (q (q (ReplayFast.packedGroup 6 0x16e187804306b2045c36885a3052e1a443c885bb0ace07bc06c84cf023a1b7c0ba8505113a0de200dc00b0086160422280010d9e0bd42ca86970c560d6407e828f0cca23c40f7809d066a0ccc19486b70d8a1b4412a806f0bb200240ea8051004e1edc1e2838f07ae016c00d40738dae1604222800b00021b6c22c80730d9a0c3c01c86d101630cf415087390e621fa400440398d9e0bd42ca86a30c821a5c38d86330c560d6407e85a3052e1a443c885bb06ce099404286b7065a0ddc18c8151025600e2039c6d70b02111400086cf05ea165434b862b06b2002c07e828f0cca23c404e833506660ca403986b70d8a01bc368409d8b021654351864106ea0ddc374825f00e20564057844080e70c9c19a833306521adc36286d104aa00240f48072811f0d04410407d87fa21fa025c2651119011e1fd8457055e03bc0478694806b0c3c06583fb0f02108423e809d0162011c01a856f0546012c21e8009021607643d4807d044a0ec426e822e806b0c3c01a40b182ce125204ec30f0196049c0908037006603bc105409b8a06026a03ec127116e01e40c44073818201cc086807c80bb0bac02e407d818201f204dc4a70e6d02462548522811f05b4353408d851e17741034073806e075403940858692030c1878085059607643894085861e222a03ec1d5006e0144013807d00e5016e08c805a80fb04641cc839d04fe1f4a034c2eb06b21a5c351862b0c821c3c47883750ffe07bc139881280b70d0c0af4047861e02dc20180ef0246010c353403f866e0dda017c3470ec60b2c38881fc8017002c02d86cd01961af400086cf05e200fc01786df008e1b141a381830d6e01a448481bd0c6e1a6c45581690dba15fc2c940698cee2082023c02f0dbe002c02d86cd01961af400086cf05e20d6413c80470ab215fc36e84a703721adc03583370c761aac315853d05a207bc29684fb02121384271858b075d011e01786df0016016c36686bd00021b3c1788359007e01a435b806b0c7e1a6c023889280d30af424383490ae60ff42d888a900cf14941eb402f8016016c36680cb0d7a000436782f106b200fc07e84cb09e600bc2a985590afe1ec436e862b0c5e14b40dc863b0d2e1abc08486b70b3216f41d8806b08961234025803b0d89016e00586bd00021b3c1788359007e01a42c1820f11261b7c023c16909f2043c08d86d2807b0ccc38340398be6039a012c6b7019a1de40fe82ca801703f400086cf0d7a1b5c2c0802f0dbe0bc401f802500161b3401e86dd02d2164c34c86ef00fa1b6c41380850d8a0d1c01c80950186019c02386b6807300fc00086cf0d7a1b6c04286c5068e0fd42c082f10b261a5c38d80fd005e1b7c1ac812503de07cc0f8808d076a00e4023c09d0922011a01cc6c50ec61af400086cf05e2164c351861b0c821a5c319862b0d320d6401f86b7011e1b442d182970f2219842b380d901c60384247849d00b609f43cd8379044205d40d3811f017600e4004408f8ec61fb403781fc811b1b6c36983af07021ca423a823f104215c42ce880509d102162c082f10b261a6439d86a30c36190434b81ed0c560d6413c81b710aa01ac1bc815702c6088435b817503e600a43cd80c3023e2074088407d8b020bc42c986990e761bbc34b871b0c560d640b2858b10321b4c1c0807d0da2026c0c284990d8a06dc25e407d8b461e4443c8660807b1b5c2c086bd0d9e0bc41ac84b5094e00f436d88270b2a1a8c34c86410dde013c36287cb068e14dc0c384c701ca0df442e404f80d619cc04280f2807b1b5c01e88ab0d89002e01280fd00021b3c35e86d70b0200bc36f82f1007e0ac4188800b0dba05a40dd859305de1a5c3518095015e02c431586410d6e21bc03e80d90db61d5c0a2400b81fa000436786bd0dae160401786df05e20d6400586db104e165435180b5042a1b4419380ec801703f400086cf0d7a1b5c2c0802f0dbe0bc408d88190b2a002c35180450d6d009607e80010d9e1af436b8581005e1b7c1788359007e0fcc2b980250d9a013c04a80b70186031c35b8009011a1b740b485930d461a6432086ef00d61b141a3874f1042044c23a84690916105c209855707ce0f941c0881910b60f22046c5730dae160435e86cf05e20d640468827080e165423486a302b619041a3806b0d89023636b811b007a1b141a386d4809f009436685730ada15ec2bb80fd00021b3c35e86d70b0200bc36f82f106b200fc02786dd02d2164c34b86a30d3218ac38d86410c361cec04686db104e023c362834710420b240928475034e07bc0f8872902ba0e0429e87f50da5023e2b9857b0d9e0bc41ac806b0ce602cc35b86d1012203ec047816f0ef902362bd82f106b2100c04680b30d8a0d1c3b181fd059102ce13c81b702620de2046c71b0c56036421b817e809f1b5c2c086bd0d9e0bc41ac803b0d8a00f436d88270b2a1a8c320806b010a02ca01ec5810d7a1b3c1788359023600f440c883e807b01ac33986b7034a1b42017c2f106b213cc45186970d4600f430d802e804b1b5c2c086bd00021b3c1788359051e03dc362820f0dbe009404a808d009e1b740b481bb05dd013e29b814b109e073c0f18008804b000436786bd06b20bc436b8581041e1b7c15883110ae600fc01286dd02d206ec2c9853905de1a5c3518327066a0ca4058862b0c82) (q (ReplayFast.packedGroup 6 0x1654351870f106e1b4434c86ef0bb61a5c38d862b015220a431188e5089210442ae83f7002a005c36788f110de0374330818f0fa9005e0d383330d8a0cd435b83270b52000435882a7026618e4032804d04ba1b740d885c70ce220b42de883d09250036036800d012d00161c887e511f6108a000c0010d9e002c00d86cd003e1b4414b8085000a0c3c065802f098a0d6417a8017006a00840198127024605d406c871c80430c3c06588cb054a0a8c004803708d5005e17a8085003e0c3c065802f098a1b1435b86d106b2111422b845b0db60ebc36980170dbe168c04d85030dba15fc2ca86970c561c6c348807b0b75005e17a82970b460d6427885990d2e1a8c31586330e36190434887910f2e0cc41aa88c90b760dd41bb81f701b2038428a8247048a04b40a0827b02ea04742e4871f00520dfc00b401b80021b3c175828f000a0d6400585830042116c021801b0da20ca428680691126016c36e84ed0dbe009c35b803900b20a1c299805d00121c2c48485a500a501760e382010451014e194845b095a151c28c8551046208ec11b83f10f2e00240318633017203ac31d891d023d00e6194845b051e0d6406483930f52109c13786750ada242445285250a8e14640f7823111e217a43cb402788b6031415e865900fa15b41ff838d07260f5c45282010011006e00580210086001422d858300021b3c2d4803900361adc02984eb00b61b7427686df004e01641a088210a662424256823d11b5016636e82eb05620d6410986c5037e1ffc31085d50c5618fc478837506ee07bc139825f04f605dc11485cd03d618440c681fa804f16a4021845b01920e4c3d4842704de0f3c2b684831212149c1f888a500b208140138063044622da02dc04308b60e440d5805b110a1b7a02dc4cb0766011e1fd86e10a5a1eac48440218b06000436782eb051e0ac4002835900161b4c02386d10b460ca4010805b0d6e014c27584f109ea1b7c36e84a7073614b443b8915110a1eb40d3834d072e00243ff80b90c4201f40cc863307ae16bc3cb85470eb9016e00280010d9e0d6407e813f0f02060c36d844b0d8a165433086a30922190413040478da6160c00086cf05d6001400585a90036008401c86b700a613ac27884f50dbe1b74253852d10ee0e6c3d681a700121ffc02386e70896207a029c58305d60a3c1ac88930a721a5c351862b0c821c3c33288f106ea0ddc15c8081031e097c0bb80710156172201cc5a9018a121c1a1807d0b62008e29880668043160c175828f06b2111422b85950db61a5c351862b0c821c3c33288f101c2038c374837506ee1ffc009825f00e2152a00dc327066a0ccc35b86c5090e2082002c01b0dae0004367835900160bd42c080050d9a0c3c00f86d1052e00842868043010a1adc19680b500460e8c01c88270b2a1a5c351862b0c821a441ba81ef113900e63678359061e007c36882970b02008428682f5010a1adc19680b500a60d1c36280230dba168c21483ad00721b7c24d84ed11261a5c35186990c661a14320873b0f2e102c1ba8249096d014e18787390165008e0218297061e0bd40ed8723045e07bc13982d10df62402010c6cf003e1b4414b85a30b020bd41ac82131032165434b86990c561c6c377873b00721a443c886610b7610a41fa80e103de123c29e8265075e159c26781970a261b7c0fd84e30c1e13ac31a85c5094a0f740098162803f0c3c05840058dae160400086cf05ea006c1ac800b051e027402180050da2168c194850d00d2224c2ca8827003e1adc05786ad05720364310862b0e3623c42dd81ef099a016a00fc6d70b02000436782f5001600143688329013a010c28680690b2a209c22388930b460ed400d835900421b7427686df10b6162c25188a70746139c1c7801f004612642bb83d7011a10e4240863b02da0ddc0ba814c80431b4419480430dae160436782f50a1601a42ca882700421b141a581d700b90086194850b027e168c14782f506b203f403987ff0572069c04a80210a5a014c3a685770af212ac00480ef101605b4049405d8a1614b4029843f095223ba010c50b072a14b42644005813a0004367828f0dae160417a801b0016001436e80210d6e02bc35683350dd20ae406c88270c421b9c315869911e2224c0f784eb09da016e3ce86de804300043678359001603f409f80210d8a0ccc0df87ff0c421754315863f0cca0ddc0ac826080430d0c021806f04aa176400481d500a21edc013838f07ae04dc2408152800b010c367828f05621b5c2c082f506b203f4285800500d21654223882700421adc05786ad00ba0ae406c817502ee18842ea811f0c5618fc478837503de09cc12f822902a207742f980d700fe039a010c5a9068600840ad848109120f5c29484a900b6130c0e58008800b0cd419986b70d8a01bc12a80050011027600086cf051e1b5c2c082f506b2002c07e88190b2a1a5c315866511e20274193833506660ca435b86c50da201bc12a85d9001200dc0ea81e900a2009c3dc839c816b076401b822f045609cc37e40b38e620022039c6210baa18cc31f835504c1016e25485290ff5006e22286d700021b3c1ac800b05ea16042ca86970d461a6431586330e361904377807308520fd422e801b0d9a0c3c02d8095016e030c06384130d6e002439c8327067a0ddc36881430d8d) (ReplayFast.packedGroup 6 0x440d38035004a1af440a85810b2a1a8c3208039027e1a6437786970e3618ac150802d05920c2404a86cf001e05e40c0802680731adc321803e806b0ba430082f28067009435e8409002a1b341ab83590da21b3c1848011034e00b2015c0250d7a102400a86cd00021ac436281d3102a0c142c085950d2e1a8c34c862b0e3619042ed86ef0066004401c802b0d9e014c36885a3052e1e4434883610b7616f417b80d901b607bc0c782650db6070c02e80130302199a019c35900721b3a012c409002a1b3400086b1060200d40128327068e1b1413c88150b021bdc2ca4025806a000435883010426102400a86cd102a16042ca86a30c82009432e806b0da21adc00885a9034e06dc33586dd019a056c477814711c1009600088150b021ac418085950d46190401a82130812005436686c5002200ac0d386b700a6009433586d1062a033401d8033109a0de201bc13500ea234404980550ae610140fa40358812005436683570da20cf401a81a70812005436683570da20a841ae835b00021ac418088150b02165435186990bb61bbc01b86c5036a06dc0d485a90dba0b240ad809508ea210c41485c8806f000420480150d9a0d5c36886b1006a00ac0d382130d6e0954066866a806b1024008403382921204477864f0476096a016c2a11181004601a80330002205418285810b2a1a8c320801106920cf435b88310da100462c08033060a000440a85950d46190401a801102fa20c436882a100561b1419b806106ee1af41a78359118e1b3c18481170586022c3de402b860a160400088150b2a1a8c32088310da216a40be85db014a041408386990dde1a5c38d862b104211d44148413006e11242b283f700561af401c86cf06b2037433082d10f3616ec24982650ba100ae0be810502f600ac1ae882d0be60d64074402b86f216f413b883d0ba2124a008c58100660c1400088150b2a1a6437786970e3618ac01a805b00221b3c1ac802b001e06040bc802d004f009c2dd85bd0cce09942a082d10aca172a013c55f0aba009c16883dd009616fa016c0a7013203fc16982d50abe0a642dd82650b91003e367835904861adc2c083050b2a1a6437786a30bb619041bc837704ea09ec19586d10b5222a40168095019a041c082818d01ba1f84333800f0cc2157420a402d85420b243de81d9026a21c4192826b00ad00ae36783590b020c1440a85950d321bbc351861b0c821a5c38d86bd062a09e433983790da206040bc82a1022e01941618095019a009c0e885bb02d20162008c6b70b020c1400088150b2a1a6439d86ef0d46186c2f685db0c821a5c14f80690d7a013c13c8673069e0d741ad86d1118e16a409a8321046200b4421802b06e2093c126851b07c616c4024847500221042015c6670d6e231c09a812900d21af414f8581020e00ac0f380cd00120b240f286dd02d221542e98385111a1c7c02483f708ca11d4021402d8d7a160404a80a701320b240cd800903ca1b740b485d70442103401685c9035a127c0ca851f04e101a614f83090e720334162404f8b020c1400088150b2a1a6437786a30c36190434b871b0d7a09e41bc818102f2019403481010062199c01385bb119214f402c86df09d605a4027858d094e216c26f40698d7a086411081ef09d605a427c84f30dbe013c2c684a710b61392032c5810b7a16fc2ae859f0b4201940808451006d019610c822104ca13cc345405b8b0200cc1828001102a165434c86ef0d46176c32086970e3618ac01a86c500b61b3c1ac80530da2168c14b83610f221a442dd85bd0bf603640f782650db6009418a81d300ba060407f866680bb1234182881506f209cc02e82c9012a041c3cd866680bb15bc2bd81c5088611841e083c3045100963a7802480a70a84029405b8d8a00d414f80530da20d5c01a86c5053e014c36885a300721af435b858100660c1400088150b2a1a6437786a30c36190434b871b0b7616f401d837902ea06040bc812f090212241eb805909d605a4254870280b3088442b81010ccd00ee2c08305102a165434b871b0b4616ec29e85bd0d8a00e435e86990dde1a8c2ed827304fa09dc01d8095107a199a01dc6c50a66168c01c86bd053e160440a82c90ec600ec3e581df02d20024471807f00b21b6c1fa8491053a172202cc58f0556244423083c1077e1542029c6b70b5209544108017019a120416481f503f9010e2d482a1064216c4118825080730a7c1848750806f154c3f14035802a1b32019c0010d61008629681db0a1210fa00fc58f1221006e295823d04ad005e244853b0b610056158820900020bf435886d7015220542ca86970d461a6438d86410e1e176c37788370da2005c37486f1027218a42b286cf07ba1efc00a86930036190c3e78745020e01b4416401b8cd211d42d4813f068611ec0ad84630dba1e540df882d033e1b1200bc0010d620bf440a85950d461c3c41b86d10b521a6437785db0c821a5c38d862b01520ac4193833506661adc362801708ea056c36e801b034e07040d881bb0d7a007c18986cf06b223c443781ef004206043f082650b7616fc013c55d0b3e172a010c10711120de200fc1bb0d7a069c2d48639050a14cc328401b8d6e20dc36880a90fba0aec367855f0aca18e41ee87bf00ca0e1c3498669105a11ec23185bc802f000435882fd102a))) (q (q (ReplayFast.packedGroup 6 0x233c171801101b2114c08240198d620c1436d844d010216542cc81070d9e15fc27580290ed21b72004c6b1001e1b5c10980030d9a0064193833d06921b4435b806300121b3c01382c70af2009643e8024804f000c36686b106921adc19e86d1064e084c0ed80258dba006e2bf83050b4620c431d863f004a1a6c27688928013000c366800f0dae018c00c83490d6e0cf436880850132002436e857f0d620c14043802b0b29006638880090f7a0142006c2130019005e484806c80271af427980bd02d1003635e85970f2613cc0b480bd0da5000e06580030d7a0bf42c1800d0a3614cc29685250a62019c36286dd02d21ae448483fd066601e4222841f00820df42b1820d0c4e00f2006c6bd001a1af40098019002e1b4200cc0370176242200bc01705fa160c148804f0d6e02342d385a507ae006404a805b10da00d40b440198696121c35e8199022a1b740b4844503761f62009c2fd0b060034121801711461a5c35186330e361c3c02286b7090e023401b8012801b1b140d982790b06000449a86b10da200fc2d486b706861c52001c2fd0196000c00d86c5001a1adc24380010d6200cc00c86dd004e1114226889708a5009e013804d0da216a438a4019890e0bf40df8019012602541be8427084a11142b9804d0e2900ce28d852d012e1b72006c0010d62028c00d86c50666003422684530032011c36e401985fa160c27687670031006e2998287002e00cc35b805d068200dc484848308fa000400d86b1034e07540e3805900120d3c3a5405d80661adc368804f8b06000402e86b0806714cc00b82fd0b06121c1a5808d006e00042b885a70b4a1b44358809d07ae0a4436e87b909da069c43687d90206017a00bc33506521adc36885a90119000e065800300660cd419486b7002e1b42019c0cb000614cc17e858300661654351870f0d2e1c6c31980010d62090c00686b7002e0234009c6d10b3a0a443d2835700261faa019c0010152114c019807e800702a43628003009e022403f800108a5022600186c501120004358804d004e02b42d840898d8a0ccc24386b700020034358407f80fe242405a8001089901fe2228001089a223c05a806a809f169c23e85b100021ac4026803308a50136199800d004e1adc1a186d080670ff423e8445089a243c03e80b3015602c404480f900660022001c6c506660ac4292853100ce24241fe80030d6e0004358800d088a114c226890f00fa035405940038d8a14b436e81bf0a62019c1fe852512120bf42c180030da21e9431086e70e361a64026804f088a1652026c0a905fa160c05780010b4616542228453016e1132001c53100ce0ff429289090a5a0d0c09b80030d52013406280ab0d1e05cc24b404d8686002402d85ef00fe0e4c0164017868616a438a84870172005c295805b009a0f5a065c00f0dad0326003823904aa04ea063c3fb015615f204bc1bf0cfd009e17f8583065e025c13d8026812f160c148832f05fe1654351870f056e06bc32086e91092025c1a982750c59007e265801e8097132c025406980d21b7a062c1f90dbd030e20d86de8183220c36f40bd922e1b7a019c0330dbd02ee48686de8173194c36f40b78b721b7a05ac8a70dbd02ce3ab86de81630eb436f40af895e1b7a055c58b0dbd02a628186de814f163436f40a589c61b7a04fc4cb076102361a58714804b0d8c012401d87a601fc09b801d11d5020e15283ee80f7168c390405181a60b2a015c6a30c8220c200fc2ab00f6007a006c17d0146160c17d859500561ba43a286a306ba0d6c149870f0bb604e40068106809b04dc0a9804d00a21a92009c08d00261e5c18c85bb0a2a064404186c2813b142438040198666006204bc0130566025a04dc2a30ec101a6222844d0b160fec1d687570e1a05c424a846d08ce014c03482a30af9023e2d4808e81330a7c1848784812715fc2768774811b0d9418b82630b75022e05f87ec810f111400f844c810b0a7c184865481030a5c1a882f6802b0cfc157801480ff11fc46e407b88aa0ec203cc6eb0fb10156244853b00aa055412c815302c201e40c5406f859201bc16240758ea61b3a026c153029e013404340738a0e1e2a038c5a9067a16c2037c1d3062901b620f806b871a0f5a034c577095e014a032c2a106761c22031c0d31185017617d817d014620ba02bc0df0c5607b402b404f809e108202dc0bd019e002202cc2fb02fa028c108837680af18c42fd4053921e2312027c90f017a002201bc5a91205005601b848508fe0052012c2970c5618cc38d86910f2e16ec1328515004a151430a868c8097145c0d184b2809318ac38d886b0bf5009614b85a3004a1a42021c33d01e100ae17d802a807f0bec01f40418b0e1d0201fc3350e5d00f617c803c802f0d2c00b401b8682006a01dc3390399005619f8014806b12ac13640338b1a247a016c3eb013d00ae0be819c804f06043a24025862e064c0fd401583ea16ac1eb40118a1a0a0c0088203044d004628682830082018a007c00f0812005436680010d620d240088025068e1b1401c863f0d3620542c08594804b0d5c19e86d080230c14358400f804a1af420480150d9a0004358802b006600440d38035102a16042ca86970d4618cc3208039027e003c03486d10d9e0cac14b88351201003e00086b1005600cc20480150d9a) (ReplayFast.packedGroup 5 0x1b141a38007013607f4335400b80021ac400186cd0542001c0658013000a1a6439d86a30bb60ed400486c5068e1af418180bf002a022c1ff871100de1adc32181a70f9615fc005844501420034484808e801b15fc1508409068e0c0c287852b104601c416d80c3008619fc1ef83890c8e1482005c34700fa108c00b837d10460b6c0214005801e1b5c003801300061b3400486c5068e1af418185930b3215fc22286dd0f96001429b83911096018a004c0070d7a0c0c00886dd0016003c35886d700121b4419583570b4619cc31d863f0c661c6c34d85bb0a7a003448480190da6244c22680130b3100361ab800f0dae0c0c2d285290952146411887970ab2003403984528013003c36b800700161ac400886dd0d7a0c0c00186cd0b520cf40ad84871212002429484a90c7e1a6c03986d3003313e43da4011800e1af427b857f04860c0c00186cd0016164c00786b10d461b5c32086730da216a419e800900ca03442438715003a008a004c6b70c860182003c001001e1b5c00186cd000e002436e81db10fa14b42848091004e15dc26489090722117c02940098d62000c366800906121b3c00386db089a15fc06f830506b2165434b862b00ae012416a83a50a7a07bc26880a90149001e00186cd00120c2436786b10426006435b8007064e0cf436880110ae20092008c0030d9a002418486cf000e0cf4368829700ea0b0419380190d6e1ac400786d707f60c14109801b1062168c36e863b0a5a142404886330e361324484831900f611cc48c40078d62002400c86b70022190c00186cd001e1b5c003806306121b3c18282c900de076c36286dd066e15fc1ac83770c7e1a6c2ca859308a613b4034401180061b3418486cf042615e4150887d0da2004436e401980061b34358800f0dae001c03183fb00120c243678305090e0d243bf842500421b4c1be802d0dba13d43da835902a6055434b86a30d3205840ba818b0c56190439d828300ee0ddc1bc8019051a15d415f82d10a9a22ea00cc0030d9a0d2400786d70e1201bc0d386c50496085a003c00f0dae000c36682a30392001c1a48708800f000c36680270dba15fc15186b1001e1b5c00483090d9e0c1432180190da2001c2d480c709da0d6444986a30c8200e41bc86c504e614cc01d4007867a009c0e482a3000e0fec2b58571096202bc02581a1121201c4192813b0a9a153c38b846f0452110c3f3809e80331adc00186cd004e1b741098011865a006a004c6b1060a084c00186cd00121ce415181c9064e0cf41a482c70da21adc3218095106218ec31f862b0bee1a6c00c80110d9e006c36e8027895621f2008c1ff0b1e)) (q (ReplayFast.packedGroup 3 0x1c35e80050da600c427c80030d9a00243628347060600bc335800d062a069c15f81e103be0ffc382845f01ea163c041800b0d46186c10e81ef05ce05ac00885a70b4a16a41eb813d06da09ac02a40118a66163c2d8801f0185002e00086b1000a1b4c00386bd06060062002c00100161b4400380cb0026001434c873b0d46190400186cd00121b141a386bd06061ac400a802f0cd6003418a81a7057e1f2c1ff857f002210941be8743097a029c24c80c10afa169c0354011890e004200ac0030d9a0344008c8310d6d002e06580030d9a00243628347054216a4000800b001a018c064847d011d003600186cd0012) (ReplayFast.packedGroup 1 0x70d7a000c3668303000a1b4c00086b108a6003c01886d7001202540688643020e17e4350801880130004358800f0dae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1218371 : (runProg 6 (evenMask 217) (s1218371,get4 s1218371 0) p1218371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  intro h48 h120 h122 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3925 u48 48) u112 112)
  have u67 := (R (R Z3926 u48 48) u112 112)
  have u32 := (R (R (R Z4072 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4089 u48 48) u112 112)
  have u97 := (R (R Z4090 u48 48) u112 112)
  have u39 := (R (R Z4118 u48 48) u112 112)
  have u103 := (R (R Z4119 u48 48) u112 112)
  have u60 := (R (R (R Z4150 u48 48) u112 112) u124 124)
  have u63 := (R (R (R Z4152 u48 48) u112 112) u127 127)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have good : Claims4 f s1218371 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z947,(R u121 Z2102 121),Z3446⟩,⟨(R u1 Z389 1),(R u120 Z1212 120),(R u126 Z2365 126),Z3784⟩,⟨Z557,(R u32 Z1411 32),(R u120 Z2679 120),Z557⟩,⟨(R u32 Z775 32),Z1726,(R u60 (R u57 Z2949 57) 60),(R u32 Z775 32)⟩⟩,⟨⟨(R u65 Z69 65),Z996,(R Z2166 u122 122),Z3563⟩,⟨Z451,(R u121 Z1268 121),(R u57 Z2499 57),Z3863⟩,⟨Z595,Z1495,(R (R Z2777 u56 56) u62 62),Z595⟩,⟨(R u65 Z853 65),(R Z1761 u97 97),(R u63 (R u57 Z3117 57) 63),(R u65 Z853 65)⟩⟩,⟨⟨Z186,(R Z1072 u69 69),Z2221,Z3619⟩,⟨Z477,Z1325,(R Z2588 u122 122),Z3999⟩,⟨Z653,(R u126 Z1535 126),(R u63 Z2821 63),Z653⟩,⟨Z884,Z1852,Z3317,Z884⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1139 7),(R (R Z2275 u112 112) u124 124),Z3708⟩,⟨Z509,Z1390,Z2642,Z509⟩,⟨(R u71 Z733 71),Z1565,(R u57 Z2926 57),(R u71 Z733 71)⟩,⟨Z908,(R u37 Z1913 37),Z3382,Z908⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z954,Z2117,Z3472⟩,⟨(R u65 Z415 65),(R u120 Z1224 120),(R u126 Z2375 126),Z3823⟩,⟨Z576,Z1422,(R u120 Z2686 120),Z576⟩,⟨(R (R Z808 u96 96) u112 112),(R Z1734 u33 33),(R u57 Z2956 57),(R (R Z808 u96 96) u112 112)⟩⟩,⟨⟨Z141,Z1019,Z2170,Z3570⟩,⟨Z456,(R u121 Z1276 121),(R u121 Z2519 121),Z3875⟩,⟨Z599,(R u32 Z1501 32),(R u126 Z2784 126),Z599⟩,⟨Z865,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u126 (R u121 Z3138 121) 126),Z865⟩⟩,⟨⟨(R Z269 u5 5),Z1080,Z2227,Z3641⟩,⟨Z481,(R Z1339 u122 122),(R Z2593 u122 122),Z4018⟩,⟨Z696,(R u126 Z1545 126),(R u128 (R u120 Z2887 120) 128),Z696⟩,⟨Z892,Z1866,Z3322,Z892⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1167 71),(R u101 Z2307 101),Z3745⟩,⟨(R Z519 u3 3),Z1394,Z2646,(R Z519 u3 3)⟩,⟨(R u71 Z742 71),Z1590,(R u121 Z2935 121),(R u71 Z742 71)⟩,⟨Z913,(R u101 Z1937 101),Z3388,Z913⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z966 u67 67),Z2139,Z3501⟩,⟨(R u65 Z428 65),(R u57 Z1242 57),(R u63 Z2401 63),Z3833⟩,⟨Z582,(R (R Z1442 u96 96) u124 124),(R u37 Z2703 37),Z582⟩,⟨(R u1 Z817 1),Z1752,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R u1 Z817 1)⟩⟩,⟨⟨Z161,Z1023,(R Z2194 u59 59),Z3579⟩,⟨Z460,Z1288,(R u121 Z2532 121),(R (R Z3953 u48 48) u112 112)⟩,⟨(R Z625 u5 5),Z1508,(R u126 (R u120 Z2793 120) 126),(R Z625 u5 5)⟩,⟨Z873,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u126 (R Z3209 u122 122) 126),Z873⟩⟩,⟨⟨Z290,Z1099,(R u60 Z2239 60),Z3651⟩,⟨Z485,(R Z1363 u59 59),Z2613,(R (R Z4058 u48 48) u112 112)⟩,⟨Z702,(R u32 Z1554 32),(R u120 Z2908 120),Z702⟩,⟨Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3328,Z899⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1175 71),(R u101 Z2320 101),Z3753⟩,⟨Z525,(R u32 Z1399 32),(R u60 Z2655 60),Z525⟩,⟨(R u71 Z749 71),(R u32 Z1609 32),(R u121 Z2939 121),(R u71 Z749 71)⟩,⟨Z919,(R u120 Z2056 120),Z3424,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z991,Z2143,Z3512⟩,⟨Z444,(R u57 Z1250 57),Z2488,Z3859⟩,⟨Z591,Z1470,Z2748,Z591⟩,⟨(R u65 Z840 65),Z1757,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R u65 Z840 65)⟩⟩,⟨⟨Z182,Z1054,Z2217,Z3613⟩,⟨Z470,Z1311,Z2563,Z3980⟩,⟨Z644,Z1531,Z2798,Z644⟩,⟨Z878,Z1842,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z878⟩⟩,⟨⟨(R Z297 u69 69),Z1126,Z2258,Z3663⟩,⟨Z493,Z1373,(R Z2619 u59 59),Z4134⟩,⟨(R u7 Z710 7),(R u63 (R u32 Z1560 32) 63),(R u57 Z2918 57),(R u7 Z710 7)⟩,⟨Z904,Z1905,Z3338,Z904⟩⟩,⟨⟨(R u71 Z368 71),(R u32 Z1193 32),Z2347,Z3763⟩,⟨(R Z540 u67 67),(R u32 Z1405 32),(R u60 Z2667 60),(R Z540 u67 67)⟩,⟨(R u32 Z764 32),(R (R u32 Z1631 32) u64 64),(R u121 Z2943 121),(R u32 Z764 32)⟩,⟨(R Z938 u3 3),(R u57 Z2074 57),Z3437,(R Z938 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z948,(R u121 Z2106 121),Z3458⟩,⟨(R u1 Z392 1),(R u120 Z1215 120),(R u126 Z2372 126),Z3813⟩,⟨Z559,(R u60 (R u32 Z1412 32) 60),(R u120 Z2680 120),Z559⟩,⟨(R Z780 u48 48),Z1727,(R u60 (R u57 Z2950 57) 60),(R Z780 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z998,(R Z2167 u122 122),Z3564⟩,⟨Z452,(R u121 Z1270 121),(R u57 Z2503 57),Z3864⟩,⟨Z596,Z1496,(R u120 Z2780 120),Z596⟩,⟨(R u65 Z856 65),(R Z1763 u97 97),(R u63 (R u57 Z3118 57) 63),(R u65 Z856 65)⟩⟩,⟨⟨Z187,Z1076,Z2222,Z3620⟩,⟨Z478,(R Z1336 u122 122),(R Z2589 u122 122),Z4001⟩,⟨Z656,(R u126 Z1536 126),(R u63 Z2824 63),Z656⟩,⟨Z885,Z1853,Z3318,Z885⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1145 7),(R u37 Z2278 37),Z3716⟩,⟨Z512,Z1391,Z2643,Z512⟩,⟨(R u71 Z736 71),(R u63 Z1566 63),(R u57 Z2927 57),(R u71 Z736 71)⟩,⟨Z909,(R u37 Z1915 37),Z3384,Z909⟩⟩⟩,⟨⟨⟨Z35,Z958,Z2119,Z3488⟩,⟨(R u65 Z418 65),(R u120 Z1227 120),(R Z2377 u112 112),Z3824⟩,⟨Z577,Z1423,Z2689,Z577⟩,⟨(R (R Z809 u96 96) u112 112),(R Z1735 u33 33),(R u121 Z3039 121),(R (R Z809 u96 96) u112 112)⟩⟩,⟨⟨Z155,Z1020,Z2188,Z3572⟩,⟨Z457,(R u121 Z1277 121),(R u121 Z2523 121),Z3880⟩,⟨Z605,(R u32 Z1502 32),(R u126 Z2788 126),Z605⟩,⟨Z866,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z3149 121),Z866⟩⟩,⟨⟨Z284,Z1091,(R u60 Z2231 60),Z3644⟩,⟨Z482,(R Z1340 u122 122),Z2594,Z4025⟩,⟨Z699,(R u126 Z1546 126),(R u128 (R u120 Z2890 120) 128),Z699⟩,⟨Z894,Z1868,Z3324,Z894⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1169 71),(R u101 Z2313 101),Z3746⟩,⟨Z520,(R u32 Z1395 32),Z2647,Z520⟩,⟨(R u71 Z745 71),Z1591,(R u121 Z2936 121),(R u71 Z745 71)⟩,⟨Z915,(R u101 Z1938 101),Z3390,Z915⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z970,Z2140,Z3505⟩,⟨Z436,(R u57 Z1244 57),(R (R Z2404 u39 39) u48 48),Z3835⟩,⟨Z586,(R (R Z1443 u96 96) u124 124),(R u37 Z2712 37),Z586⟩,⟨(R u1 Z823 1),Z1753,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R u1 Z823 1)⟩⟩,⟨⟨Z178,(R Z1046 u5 5),(R Z2195 u59 59),Z3589⟩,⟨Z462,Z1305,(R Z2537 u97 97),Z3961⟩,⟨Z628,(R u32 Z1511 32),(R u126 (R u120 Z2794 120) 126),Z628⟩,⟨Z875,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u63 Z3225 63),Z875⟩⟩,⟨⟨Z291,Z1102,(R u60 Z2243 60),Z3656⟩,⟨Z486,(R Z1364 u59 59),(R Z2615 u59 59),(R (R Z4107 u48 48) u112 112)⟩,⟨Z703,(R u32 Z1555 32),(R u57 Z2915 57),Z703⟩,⟨Z901,(R u101 Z1891 101),Z3331,Z901⟩⟩,⟨⟨(R u7 Z343 7),Z1182,Z2325,Z3754⟩,⟨Z529,(R u32 Z1400 32),(R u60 Z2656 60),Z529⟩,⟨(R u71 Z751 71),(R u32 Z1620 32),(R u121 Z2940 121),(R u71 Z751 71)⟩,⟨Z922,Z2064,Z3425,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z992,Z2144,Z3515⟩,⟨Z446,(R u57 Z1251 57),(R u57 Z2490 57),Z3860⟩,⟨Z592,Z1473,Z2753,Z592⟩,⟨(R u65 Z843 65),Z1758,(R (R u60 Z3078 60) u64 64),(R u65 Z843 65)⟩⟩,⟨⟨Z183,Z1056,Z2218,Z3614⟩,⟨Z472,Z1312,Z2564,Z3981⟩,⟨(R Z647 u69 69),Z1532,(R u126 Z2799 126),(R Z647 u69 69)⟩,⟨Z879,Z1843,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z879⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1127,Z2264,Z3665⟩,⟨Z496,Z1374,Z2623,(R (R Z4140 u48 48) u112 112)⟩,⟨(R u7 Z713 7),(R u63 (R u32 Z1562 32) 63),(R u57 Z2923 57),(R u7 Z713 7)⟩,⟨Z905,(R u37 Z1906 37),Z3339,Z905⟩⟩,⟨⟨(R u71 Z369 71),(R u32 Z1196 32),(R (R Z2353 u48 48) u62 62),Z3767⟩,⟨(R Z545 u67 67),(R u32 Z1406 32),(R u120 Z2674 120),(R Z545 u67 67)⟩,⟨Z769,(R (R u32 Z1632 32) u64 64),(R u121 Z2944 121),Z769⟩,⟨(R Z940 u3 3),(R u121 Z2093 121),Z3439,(R Z940 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z950,(R u121 Z2109 121),Z3469⟩,⟨(R u1 Z401 1),Z1220,Z2373,Z3820⟩,⟨Z569,(R u60 (R u32 Z1413 32) 60),Z2683,Z569⟩,⟨Z785,Z1729,(R u57 Z2954 57),Z785⟩⟩,⟨⟨(R u65 Z71 65),Z1017,(R Z2168 u122 122),Z3566⟩,⟨Z453,(R u121 Z1271 121),(R Z2511 u33 33),Z3866⟩,⟨Z597,Z1498,(R u126 (R u120 Z2781 120) 126),Z597⟩,⟨Z859,Z1765,(R u126 (R u121 Z3136 121) 126),Z859⟩⟩,⟨⟨(R Z190 u67 67),Z1077,Z2223,Z3632⟩,⟨Z479,(R Z1337 u122 122),(R Z2591 u122 122),(R (R Z4010 u48 48) u112 112)⟩,⟨Z673,Z1543,(R (R Z2829 u39 39) u56 56),Z673⟩,⟨Z887,Z1858,Z3319,Z887⟩⟩,⟨⟨Z334,(R u7 Z1148 7),Z2299,Z3733⟩,⟨(R Z514 u3 3),Z1392,Z2644,(R Z514 u3 3)⟩,⟨(R u71 Z739 71),(R u63 Z1568 63),(R u57 Z2928 57),(R u71 Z739 71)⟩,⟨Z910,(R u101 Z1933 101),Z3385,Z910⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z961,Z2126,Z3495⟩,⟨(R u65 Z422 65),Z1235,Z2382,Z3825⟩,⟨Z579,Z1428,(R u120 Z2692 120),Z579⟩,⟨Z811,Z1749,(R u121 Z3040 121),Z811⟩⟩,⟨⟨Z158,Z1021,(R Z2191 u59 59),Z3574⟩,⟨Z458,(R u121 Z1279 121),(R u121 Z2525 121),Z3881⟩,⟨Z609,(R u32 Z1503 32),(R u126 (R u120 Z2790 120) 126),Z609⟩,⟨Z868,Z1799,(R u121 Z3150 121),Z868⟩⟩,⟨⟨Z287,Z1097,(R u60 Z2233 60),Z3645⟩,⟨Z483,Z1341,Z2601,(R (R Z4027 u48 48) u112 112)⟩,⟨Z700,(R Z1547 u96 96),(R u128 (R u120 Z2896 120) 128),Z700⟩,⟨Z895,Z1869,Z3325,Z895⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1172 71),(R u101 Z2316 101),Z3750⟩,⟨Z522,Z1396,(R u60 Z2649 60),Z522⟩,⟨(R u71 Z746 71),(R (R Z1603 u96 96) u127 127),(R u121 Z2937 121),(R u71 Z746 71)⟩,⟨Z916,(R u101 Z1941 101),Z3403,Z916⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z971,Z2141,Z3506⟩,⟨Z440,(R u57 Z1245 57),(R (R (R Z2432 u103 103) u112 112) u127 127),Z3854⟩,⟨Z587,(R (R Z1445 u96 96) u124 124),(R u37 Z2716 37),Z587⟩,⟨(R u1 Z825 1),Z1754,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R u1 Z825 1)⟩⟩,⟨⟨Z179,Z1051,Z2198,Z3591⟩,⟨Z467,Z1309,Z2541,Z3964⟩,⟨Z631,(R u32 Z1512 32),(R u120 Z2795 120),Z631⟩,⟨Z876,Z1818,(R u63 Z3227 63),Z876⟩⟩,⟨⟨Z293,Z1121,Z2251,Z3658⟩,⟨Z487,(R Z1366 u59 59),(R Z2616 u59 59),Z4108⟩,⟨Z704,(R u32 Z1556 32),(R u57 Z2916 57),Z704⟩,⟨Z902,(R u101 Z1901 101),Z3333,Z902⟩⟩,⟨⟨(R u71 Z362 71),(R u32 Z1184 32),Z2329,Z3756⟩,⟨Z535,(R u60 (R u32 Z1401 32) 60),(R u60 Z2661 60),Z535⟩,⟨Z758,(R (R u32 Z1628 32) u64 64),(R u121 Z2941 121),Z758⟩,⟨Z926,(R u57 Z2067 57),Z3427,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z994,Z2154,Z3524⟩,⟨Z447,(R u57 Z1253 57),(R u57 Z2493 57),Z3861⟩,⟨Z593,Z1475,Z2760,Z593⟩,⟨(R u65 Z847 65),(R Z1759 u97 97),Z3105,(R u65 Z847 65)⟩⟩,⟨⟨Z184,Z1058,Z2219,Z3615⟩,⟨Z473,Z1314,Z2565,(R (R Z3992 u48 48) u112 112)⟩,⟨(R Z649 u69 69),(R u126 Z1533 126),Z2806,(R Z649 u69 69)⟩,⟨Z880,Z1848,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z880⟩⟩,⟨⟨(R u71 Z320 71),Z1128,(R (R Z2270 u112 112) u124 124),Z3666⟩,⟨Z499,Z1388,Z2630,(R (R Z4147 u48 48) u112 112)⟩,⟨(R u7 Z714 7),(R u63 (R u32 Z1563 32) 63),(R u57 Z2924 57),(R u7 Z714 7)⟩,⟨Z906,(R u37 Z1910 37),Z3341,Z906⟩⟩,⟨⟨Z386,(R u32 Z1199 32),(R u126 Z2361 126),Z3776⟩,⟨Z546,(R u60 (R u32 Z1407 32) 60),Z2676,Z546⟩,⟨(R u32 Z770 32),Z1712,(R (R u121 Z2945 121) u122 122),(R u32 Z770 32)⟩,⟨(R Z943 u3 3),(R u121 Z2096 121),Z3443,(R Z943 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z952,(R Z2112 u97 97),Z3471⟩,⟨Z410,(R u120 Z1221 120),(R u126 Z2374 126),Z3821⟩,⟨Z572,(R u60 Z1414 60),(R u120 Z2685 120),Z572⟩,⟨Z795,Z1732,(R u57 Z2955 57),Z795⟩⟩,⟨⟨Z87,Z1018,(R Z2169 u122 122),Z3568⟩,⟨Z455,(R u121 Z1274 121),(R u121 Z2516 121),Z3868⟩,⟨Z598,Z1500,(R u120 Z2783 120),Z598⟩,⟨Z864,Z1773,(R u126 (R u121 Z3137 121) 126),Z864⟩⟩,⟨⟨Z247,Z1079,(R u60 Z2226 60),Z3635⟩,⟨Z480,(R Z1338 u122 122),(R Z2592 u122 122),Z4011⟩,⟨Z685,(R u126 Z1544 126),(R u120 Z2833 120),Z685⟩,⟨Z891,Z1861,Z3321,Z891⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1163 71),(R u101 Z2304 101),Z3742⟩,⟨(R Z515 u3 3),Z1393,Z2645,(R Z515 u3 3)⟩,⟨(R u71 Z740 71),(R u63 Z1569 63),(R (R u57 Z2929 57) u59 59),(R u71 Z740 71)⟩,⟨Z912,(R u101 Z1936 101),Z3386,Z912⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z964 u67 67),Z2138,Z3500⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),(R u63 Z2394 63),Z3830⟩,⟨Z581,Z1434,Z2700,Z581⟩,⟨(R u1 Z814 1),Z1751,(R u121 Z3041 121),(R u1 Z814 1)⟩⟩,⟨⟨Z160,Z1022,(R Z2193 u59 59),Z3575⟩,⟨Z459,(R u121 Z1280 121),(R u121 Z2529 121),Z3883⟩,⟨(R Z621 u5 5),Z1505,(R u120 Z2792 120),(R Z621 u5 5)⟩,⟨Z869,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u128 (R u126 Z3187 126) 128),Z869⟩⟩,⟨⟨Z288,Z1098,(R u60 Z2237 60),Z3649⟩,⟨Z484,Z1355,Z2607,(R (R Z4043 u48 48) u112 112)⟩,⟨Z701,Z1553,(R u128 (R u120 Z2900 120) 128),Z701⟩,⟨Z897,Z1870,Z3327,Z897⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1174 71),(R u101 Z2317 101),Z3752⟩,⟨Z523,(R u60 Z1398 60),Z2650,Z523⟩,⟨(R u71 Z748 71),(R (R Z1604 u96 96) u127 127),(R u121 Z2938 121),(R u71 Z748 71)⟩,⟨Z917,(R u120 Z2049 120),Z3412,Z917⟩⟩⟩,⟨⟨⟨Z61,Z976,Z2142,Z3510⟩,⟨Z443,(R u57 Z1248 57),(R (R (R Z2433 u103 103) u112 112) u127 127),Z3858⟩,⟨Z588,Z1469,(R u101 Z2745 101),Z588⟩,⟨(R u1 Z827 1),Z1755,(R u60 (R Z3076 u59 59) 60),(R u1 Z827 1)⟩⟩,⟨⟨Z181,Z1053,Z2211,Z3593⟩,⟨Z469,Z1310,Z2562,(R (R Z3973 u48 48) u112 112)⟩,⟨Z635,(R u32 Z1514 32),(R u126 Z2797 126),Z635⟩,⟨Z877,Z1839,(R u63 Z3231 63),Z877⟩⟩,⟨⟨(R Z296 u69 69),Z1124,Z2253,Z3661⟩,⟨Z491,Z1372,(R Z2618 u59 59),(R (R Z4133 u48 48) u112 112)⟩,⟨(R u7 Z707 7),(R u63 (R u32 Z1557 32) 63),(R u57 Z2917 57),(R u7 Z707 7)⟩,⟨Z903,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3335,Z903⟩⟩,⟨⟨(R u71 Z365 71),(R u32 Z1187 32),Z2336,Z3757⟩,⟨Z538,(R u60 Z1404 60),(R u60 Z2662 60),Z538⟩,⟨(R u32 Z761 32),(R (R u32 Z1629 32) u64 64),(R u121 Z2942 121),(R u32 Z761 32)⟩,⟨Z932,(R u57 Z2070 57),Z3434,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z995,(R Z2164 u122 122),Z3534⟩,⟨Z450,(R u121 Z1265 121),(R u57 Z2497 57),Z3862⟩,⟨Z594,Z1487,Z2772,Z594⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),(R u63 (R u57 Z3116 57) 63),(R u65 Z849 65)⟩⟩,⟨⟨Z185,Z1067,Z2220,Z3616⟩,⟨Z476,Z1316,Z2567,Z3993⟩,⟨Z652,Z1534,(R u63 Z2817 63),Z652⟩,⟨Z882,Z1849,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z882⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1135 7),(R (R Z2274 u112 112) u124 124),Z3670⟩,⟨Z503,Z1389,Z2641,(R (R Z4148 u48 48) u112 112)⟩,⟨(R u7 Z723 7),Z1564,(R u57 Z2925 57),(R u7 Z723 7)⟩,⟨Z907,(R u37 Z1911 37),Z3372,Z907⟩⟩,⟨⟨Z387,Z1209,Z2362,Z3780⟩,⟨Z547,(R u60 Z1410 60),Z2677,Z547⟩,⟨(R u32 Z772 32),Z1725,(R u60 (R u57 Z2948 57) 60),(R u32 Z772 32)⟩,⟨Z945,(R u121 Z2100 121),Z3445,Z945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1218371 ok1218371)
