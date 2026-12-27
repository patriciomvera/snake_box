import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104465886920854) (lf 1139548160517701820) (lf 13087801408)) (node (lf 29139004497941) (lf 140200686117051) (lf 3473717) (lf 139654889193596)) (node (lf 53328528777241) (lf 12544200348022960848916) (lf 3441021) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 68726792429613) (lf 12214255656) (lf 8707709976289488486540))) (node (node (lf 11074117765) (lf 9224227824150620029082) (lf 8389402689) (lf 819267)) (node (lf 30238650343447) (lf 4362592305) (lf 3178821) (lf 30238650343447)) (node (lf 29139809902627) (lf 53332555817045) (lf 1106004) (lf 29139809902627)) (node (lf 35737416622125) (lf 958547) (lf 105564659515436) (lf 35737416622125))) (node (node (lf 24740957888517) (lf 68723570810909) (lf 3227913) (lf 1695856)) (node (lf 102815008776339) (lf 55531042021381) (lf 3539285) (lf 102815008776339)) (node (lf 30239321546787) (lf 122610177917086) (lf 11543085080) (lf 30239321546787)) (node (lf 3691405347) (lf 7852564565) (lf 12080283700) (lf 3691405347))) (node (node (lf 2214731785) (lf 103915996946589) (lf 3277083) (lf 16912449622)) (node (lf 4228128799) (lf 14832738445) (lf 3457383) (lf 4228128799)) (node (lf 102815948431523) (lf 13208400238163494748198) (lf 94568469331996) (lf 102815948431523)) (node (lf 93091568025196665124454420) (lf 16980599019) (lf 12214648886) (lf 93091568025196665124454420)))) (node (node (node (lf 1597573) (lf 31339772715033) (lf 140204578824415) (lf 12885688384)) (node (lf 46732801155093) (lf 140200686117039) (lf 3408183) (lf 46732801155093)) (node (lf 106113677910173) (lf 12618104422856248672326) (lf 10470088732) (lf 106113677910173)) (node (lf 7449485359) (lf 139104127393965) (lf 1695784) (lf 7449485359))) (node (node (lf 73735) (lf 1548349) (lf 3227907) (lf 1597552)) (node (lf 10330428900450345598996) (lf 869299194305052832) (lf 3342663) (lf 10330428900450345598996)) (node (lf 55528357437477) (lf 68725987057749) (lf 1106016) (lf 55528357437477)) (node (lf 62125695672361) (lf 974899) (lf 11543429164) (lf 62125695672361))) (node (node (lf 95118293082253) (lf 139101174472891) (lf 3244303) (lf 17047347326)) (node (lf 1286173) (lf 12175328519692063703106) (lf 3277149) (lf 1286173)) (node (lf 56628540137507) (lf 6913040483) (lf 12885426200) (lf 56628540137507)) (node (lf 12550840499) (lf 8523800663) (lf 12080431156) (lf 12550840499))) (node (node (lf 96767761850508) (lf 7084401006900703232156) (lf 3522845) (lf 917600)) (node (lf 10805829783) (lf 647239) (lf 3195245) (lf 10805829783)) (node (lf 1417261) (lf 15906726115) (lf 105563585773596) (lf 1417261)) (node (lf 103366241173652) (lf 17114816731) (lf 105565599039546) (lf 103366241173652)))) (node (node (node (lf 1597587) (lf 35737953443865) (lf 140203706269886) (lf 138551351017536)) (node (lf 99516339626117) (lf 140200551866551) (lf 3359035) (lf 99516339626117)) (node (lf 87650737709102135901454371) (lf 6241869851) (lf 12214919222) (lf 87650737709102135901454371)) (node (lf 11879702699) (lf 62129856897071) (lf 819240) (lf 11879702699))) (node (node (lf 1237127) (lf 33539064504365) (lf 3350935) (lf 17047249022)) (node (lf 1269787) (lf 106115489988768) (lf 3260747) (lf 1269787)) (node (lf 55528894341157) (lf 139103053766813) (lf 917511) (lf 55528894341157)) (node (lf 106114751766673) (lf 811059) (lf 11543642156) (lf 106114751766673))) (node (node (lf 1187975) (lf 139100906021037) (lf 3358995) (lf 835668)) (node (lf 88521223397525) (lf 1794243) (lf 3514795) (lf 88521223397525)) (node (lf 10920724719606218145828) (lf 128658095751330) (lf 704536) (lf 10920724719606218145828)) (node (lf 12282388643) (lf 2056315) (lf 102266795671606) (lf 12282388643))) (node (node (lf 12013707411) (lf 34638576148527) (lf 3457321) (lf 917604)) (node (lf 12819095707) (lf 1958095) (lf 3359091) (lf 12819095707)) (node (lf 90673421238059478307602444) (lf 1941613) (lf 10469769244) (lf 90673421238059478307602444)) (node (lf 93694038668630720082395158) (lf 2072701) (lf 12482953274) (lf 93694038668630720082395158)))) (node (node (node (lf 1409359877) (lf 102816351084699) (lf 8523751489) (lf 704579)) (node (lf 1237015) (lf 140200551833759) (lf 3350935) (lf 1237015)) (node (lf 15235080355) (lf 14832853147) (lf 1105987) (lf 15235080355)) (node (lf 12819226791) (lf 7584194641) (lf 17046683688) (lf 12819226791))) (node (node (lf 9739988966106397196292) (lf 35738221977645) (lf 3514795) (lf 786511)) (node (lf 10404369013426501148690) (lf 811075) (lf 3391829) (lf 10404369013426501148690)) (node (lf 98967590576290) (lf 138553297944732) (lf 17046683655) (lf 98967590576290)) (node (lf 3959857203) (lf 137454121795762) (lf 102266661453876) (lf 3959857203))) (node (node (lf 1433735) (lf 139101174472885) (lf 3424537) (lf 786518)) (node (lf 121506840682645) (lf 6241755205) (lf 3506533) (lf 121506840682645)) (node (lf 32438613270563) (lf 13134604253569890156580) (lf 917528) (lf 32438613270563)) (node (lf 93089501971846011145191444) (lf 8523833403) (lf 12214501430) (lf 93089501971846011145191444))) (node (node (lf 1220629) (lf 96114251522628260181950494) (lf 3457325) (lf 16912449638)) (node (lf 14966841503) (lf 6107603027) (lf 3449251) (lf 14966841503)) (node (lf 130303739125925) (lf 68727060930661) (lf 138548935098396) (lf 130303739125925)) (node (lf 93696104730989123407757334) (lf 139104127525053) (lf 12483166266) (lf 93696104730989123407757334))))) (node (node (node (node (lf 1106053) (lf 31339772813353) (lf 139104060407996) (lf 13893107776)) (node (lf 46731190542357) (lf 106115691372719) (lf 3506485) (lf 46731190542357)) (node (lf 35736342700049) (lf 12544308438262509879316) (lf 3473789) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 59930162339885) (lf 12482723880) (lf 8707709976289488437388))) (node (node (lf 11074183301) (lf 9224227824150619963546) (lf 7584096321) (lf 1597540)) (node (lf 47830836387863) (lf 4362592289) (lf 3342661) (lf 47830836387863)) (node (lf 55528088969251) (lf 68725718605909) (lf 704519) (lf 55528088969251)) (node (lf 35737416622121) (lf 958515) (lf 13087637548) (lf 35737416622121))) (node (node (lf 42334217805837) (lf 106115557187765) (lf 3178765) (lf 16912449615)) (node (lf 120409073868947) (lf 11953940561512599404548) (lf 3359063) (lf 120409073868947)) (node (lf 56627600613411) (lf 6510338141) (lf 12080021528) (lf 56627600613411)) (node (lf 3691405331) (lf 7852564533) (lf 12080300084) (lf 3691405331))) (node (node (lf 3288473609) (lf 139100905971885) (lf 3391773) (lf 17046683734)) (node (lf 4228112407) (lf 15906480269) (lf 3506535) (lf 4228112407)) (node (lf 129205167038635) (lf 7449976939) (lf 98966515908636) (lf 129205167038635)) (node (lf 93091568025198314593222676) (lf 16980599003) (lf 12214730806) (lf 93091568025198314593222676)))) (node (node (node (lf 1204359) (lf 35737953542185) (lf 140204511707358) (lf 12885721152)) (node (lf 46732801187861) (lf 140200686117023) (lf 3473719) (lf 46732801187861)) (node (lf 106113677893777) (lf 12618104422856248672278) (lf 1105960) (lf 106113677893777)) (node (lf 4228243499) (lf 130307833036972) (lf 688168) (lf 4228243499))) (node (node (lf 188423) (lf 35738222026805) (lf 3252619) (lf 16912449603)) (node (lf 10330428896601853558792) (lf 106115624304816) (lf 3162443) (lf 10330428896601853558792)) (node (lf 55528894308389) (lf 53332555767837) (lf 819207) (lf 55528894308389)) (node (lf 62126769446957) (lf 1007715) (lf 11543511084) (lf 62126769446957))) (node (node (lf 95118293049477) (lf 103916399665309) (lf 3260687) (lf 704596)) (node (lf 85835946946058649289785356) (lf 1679555) (lf 3318163) (lf 85835946946058649289785356)) (node (lf 56628540203047) (lf 7181475939) (lf 548888) (lf 56628540203047)) (node (lf 12148170915) (lf 7986798679) (lf 12080513076) (lf 12148170915))) (node (node (lf 82814444134824463330082835) (lf 1564735) (lf 3359011) (lf 16912449632)) (node (lf 12819112095) (lf 778319) (lf 3285391) (lf 12819112095)) (node (lf 59927477755949) (lf 15906726059) (lf 13087506460) (lf 59927477755949)) (node (lf 99517749035156) (lf 17114816699) (lf 13087752250) (lf 99517749035156)))) (node (node (node (lf 1597603) (lf 94905178124558541550665770) (lf 8523849841) (lf 139650862661696)) (node (lf 85771907383428) (lf 140200551866543) (lf 3211583) (lf 85771907383428)) (node (lf 11208532131) (lf 14967087323) (lf 12483354682) (lf 11208532131)) (node (lf 11879702695) (lf 110621361578709332567638062) (lf 835624) (lf 11879702695))) (node (node (lf 1368199) (lf 33539064504349) (lf 3416479) (lf 688207)) (node (lf 32437539397651) (lf 565315) (lf 3342667) (lf 32437539397651)) (node (lf 55528894275589) (lf 139103053652125) (lf 1106032) (lf 55528894275589)) (node (lf 97318457409680) (lf 679987) (lf 138550008840236) (lf 97318457409680))) (node (node (lf 1302673) (lf 139100906021021) (lf 3490067) (lf 917588)) (node (lf 88521223397517) (lf 1925315) (lf 3375461) (lf 88521223397517)) (node (lf 10920724715757726105608) (lf 59930162520133) (lf 786456) (lf 10920724715757726105608)) (node (lf 12550824099) (lf 8389615675) (lf 105565330604086) (lf 12550824099))) (node (node (lf 14161191059) (lf 34638576148511) (lf 3506473) (lf 16912449636)) (node (lf 14966579355) (lf 62128917192721) (lf 3391859) (lf 14966579355)) (node (lf 97318390292645) (lf 62129722712165) (lf 10469802012) (lf 97318390292645)) (node (lf 93696104730989123407855654) (lf 68727732019261) (lf 12483035194) (lf 93696104730989123407855654)))) (node (node (node (lf 2483101701) (lf 138001260044443) (lf 8523620417) (lf 1597526)) (node (lf 17044108140563) (lf 9371810785588751483038) (lf 3408193) (lf 17044108140563)) (node (lf 15235113123) (lf 14967070931) (lf 1597575) (lf 15235113123)) (node (lf 16040452263) (lf 974965) (lf 98967589650476) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 35738221977629) (lf 3547567) (lf 1695840)) (node (lf 102815008792731) (lf 1728707) (lf 3424597) (lf 102815008792731)) (node (lf 94569074278532) (lf 138553297830044) (lf 17046757502) (lf 94569074278532)) (node (lf 3557187619) (lf 8389566565) (lf 105565196386356) (lf 3557187619))) (node (node (lf 1433759) (lf 106115557073053) (lf 3490073) (lf 819286)) (node (lf 6936696433977169445004) (lf 7315497029) (lf 3539301) (lf 6936696433977169445004)) (node (lf 58827831877675) (lf 13134604257418382180388) (lf 16912449560) (lf 58827831877675)) (node (lf 93091568025198314593337380) (lf 8255266875) (lf 12214517814) (lf 93091568025198314593337380))) (node (node (lf 46730922074131) (lf 106115691405495) (lf 3375413) (lf 17046683750)) (node (lf 35736342749209) (lf 5704933395) (lf 3187075) (lf 35736342749209)) (node (lf 97318390243469) (lf 62129722662989) (lf 139648446742556) (lf 97318390243469)) (node (lf 104465887019174) (lf 139105000063196) (lf 138550948364346) (lf 104465887019174))))) (node (node (node (node (lf 1204357) (lf 31339772813337) (lf 2089087) (lf 12885590080)) (node (lf 29138736029701) (lf 106115691372703) (lf 3522869) (lf 29138736029701)) (node (lf 53328528744465) (lf 12544308434414017740820) (lf 3383707) (lf 53328528744465)) (node (lf 3288719399) (lf 110016824881924623630434348) (lf 12885426216) (lf 3288719399))) (node (node (lf 90169886736517) (lf 9224218816401005428890) (lf 3187075) (lf 1597542)) (node (lf 47832447000599) (lf 96716463925156082222497824) (lf 3211591) (lf 47832447000599)) (node (lf 29140078370853) (lf 51133398294557) (lf 1106006) (lf 29140078370853)) (node (lf 35737416605737) (lf 974947) (lf 13892943916) (lf 35737416605737))) (node (node (lf 9887797112474236461060) (lf 106115557187757) (lf 3162383) (lf 16913129596)) (node (lf 981871590655615122) (lf 12027664488512300269574) (lf 3408215) (lf 981871590655615122)) (node (lf 30239724216359) (lf 53332690051105) (lf 12214255640) (lf 30239724216359)) (node (lf 3959840803) (lf 7852433461) (lf 12080382004) (lf 3959840803))) (node (node (lf 10805715085) (lf 139100905971869) (lf 3440925) (lf 819296)) (node (lf 6375858207) (lf 129757137707148) (lf 3539303) (lf 6375858207)) (node (lf 1053937981860438178) (lf 109412288176133265261609002) (lf 100066027552796) (lf 1053937981860438178)) (node (lf 99517816152213) (lf 16980598971) (lf 138550679928886) (lf 99517816152213)))) (node (node (node (lf 1335431) (lf 35737953542169) (lf 140204511707326) (lf 12885737536)) (node (lf 46732801122309) (lf 105015911309487) (lf 3506487) (lf 46732801122309)) (node (lf 88521290514576) (lf 12618104419007622332438) (lf 11543830572) (lf 88521290514576)) (node (lf 4228243495) (lf 1957999) (lf 704552) (lf 4228243495))) (node (node (lf 319495) (lf 35738222026797) (lf 3285391) (lf 16913031292)) (node (lf 10330428900450345598984) (lf 106115624304800) (lf 3195211) (lf 10330428900450345598984)) (node (lf 55528088969221) (lf 68725718556701) (lf 1106020) (lf 55528088969221)) (node (lf 62126769446953) (lf 1007699) (lf 11543543852) (lf 62126769446953))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 3293455) (lf 786516)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 3408225) (lf 85837127663781805736280084)) (node (lf 95668720124038) (lf 6778806307) (lf 1597464) (lf 95668720124038)) (node (lf 12148170899) (lf 7986798647) (lf 138550545711156) (lf 12148170899))) (node (node (lf 10134659219) (lf 35738356244535) (lf 3375401) (lf 17046683744)) (node (lf 14966595743) (lf 909391) (lf 3309935) (lf 14966595743)) (node (lf 90673421238059478307651620) (lf 16846282987) (lf 10469670940) (lf 90673421238059478307651620)) (node (lf 846776247694688404) (lf 16846250171) (lf 13893058618) (lf 846776247694688404)))) (node (node (node (lf 873787397950718084) (lf 94905178124558541550665754) (lf 8523849825) (lf 688195)) (node (lf 98966516703378) (lf 140200551866527) (lf 3244351) (lf 98966516703378)) (node (lf 11476967587) (lf 14832853203) (lf 12885426183) (lf 11476967587)) (node (lf 16040468655) (lf 131407344681134) (lf 917544) (lf 16040468655))) (node (node (lf 22541666164741) (lf 68723570860085) (lf 3449251) (lf 1695828)) (node (lf 50031738724379) (lf 581699) (lf 3178833) (lf 50031738724379)) (node (lf 99517413499043) (lf 138553297944780) (lf 16912449543) (lf 99517413499043)) (node (lf 1466419) (lf 111830139851395718072385586) (lf 139649520484396) (lf 1466419))) (node (node (lf 1433745) (lf 106115557138605) (lf 3375385) (lf 16912449620)) (node (lf 121506840682651) (lf 1925339) (lf 3391845) (lf 121506840682651)) (node (lf 10920724719606218129416) (lf 13134604257418382426148) (lf 819224) (lf 10920724719606218129416)) (node (lf 12550824083) (lf 8523833451) (lf 13087719478) (lf 12550824083))) (node (node (lf 10403111059) (lf 69823216705591) (lf 3522857) (lf 17046683748)) (node (lf 12819095703) (lf 12396716465226540220432) (lf 3539315) (lf 12819095703)) (node (lf 130304007577771) (lf 68726792478821) (lf 10469818396) (lf 130304007577771)) (node (lf 93696104730989123407855638) (lf 8389369917) (lf 12483067962) (lf 93696104730989123407855638)))) (node (node (node (lf 4630585349) (lf 7010609527555859234970) (lf 8389533793) (lf 786499)) (node (lf 30238247673875) (lf 1581121) (lf 3440961) (lf 30238247673875)) (node (lf 1351717) (lf 14967070875) (lf 1105999) (lf 1351717)) (node (lf 16040583343) (lf 1007733) (lf 100067101294636) (lf 16040583343))) (node (node (lf 1155085) (lf 33538661785629) (lf 3178761) (lf 819279)) (node (lf 102814874558611) (lf 1859779) (lf 3473749) (lf 102814874558611)) (node (lf 98967590576260) (lf 1826911) (lf 10469212184) (lf 98967590576260)) (node (lf 3557187603) (lf 8389566549) (lf 13087703092) (lf 3557187603))) (node (node (lf 927837191354318982) (lf 139101174472877) (lf 3522841) (lf 835670)) (node (lf 8117414157133615939724) (lf 6241755149) (lf 3359079) (lf 8117414157133615939724)) (node (lf 58827831861283) (lf 13208400242012121219142) (lf 17046683672) (lf 58827831861283)) (node (lf 93091568025198314593337364) (lf 8255135803) (lf 12214599734) (lf 93091568025198314593337364))) (node (node (lf 46732801122323) (lf 106115691405487) (lf 3391797) (lf 16912449648)) (node (lf 18143888220177) (lf 119860928987282) (lf 3219847) (lf 18143888220177)) (node (lf 130304007577765) (lf 62129722662957) (lf 11543085096) (lf 130304007577765)) (node (lf 104465887019158) (lf 139105000063164) (lf 139650460008506) (lf 104465887019158))))) (node (node (node (node (lf 1335429) (lf 35737953558553) (lf 69826438225983) (lf 12885606464)) (node (lf 46730922074117) (lf 140200686117047) (lf 3359031) (lf 46730922074117)) (node (lf 53330676293657) (lf 12544308438262509764628) (lf 1105944) (lf 53330676293657)) (node (lf 4228259887) (lf 139104127639725) (lf 1597480) (lf 4228259887))) (node (node (lf 1105927) (lf 9224227823600260169882) (lf 3195139) (lf 917571)) (node (lf 86871553228934) (lf 106115691323553) (lf 3227975) (lf 86871553228934)) (node (lf 24741763391493) (lf 53332555767885) (lf 786439) (lf 24741763391493)) (node (lf 26941055115281) (lf 974931) (lf 11543412780) (lf 26941055115281))) (node (node (lf 95117487743109) (lf 106115557187741) (lf 3211535) (lf 17046683727)) (node (lf 981886983952621714) (lf 12027736546106338197510) (lf 3490135) (lf 981886983952621714)) (node (lf 56628540153895) (lf 12986944728738600452128) (lf 12482723864) (lf 56628540153895)) (node (lf 12282405043) (lf 8523800679) (lf 12080414772) (lf 12282405043))) (node (node (lf 11879587985) (lf 139100905906333) (lf 3490077) (lf 835680)) (node (lf 10805829787) (lf 663631) (lf 3359083) (lf 10805829787)) (node (lf 1053944579064422562) (lf 16040960235) (lf 102265050841116) (lf 1053944579064422562)) (node (lf 103366241173668) (lf 17114816747) (lf 139650191573046) (lf 103366241173668)))) (node (node (node (lf 1335443) (lf 31339638497305) (lf 140204511576254) (lf 12885819456)) (node (lf 99516339626131) (lf 105015911309471) (lf 3522871) (lf 99516339626131)) (node (lf 1335331) (lf 12618104422856248573974) (lf 12080701492) (lf 1335331)) (node (lf 7449600047) (lf 69826572574823) (lf 786472) (lf 7449600047))) (node (node (lf 581639) (lf 35738222026781) (lf 3326211) (lf 17046683715)) (node (lf 10330428900450345582600) (lf 869299194305052832) (lf 3244363) (lf 10330428900450345582600)) (node (lf 29140078338053) (lf 105181121531399715726917660) (lf 1106022) (lf 29140078338053)) (node (lf 106114751783085) (lf 811091) (lf 11543560236) (lf 106114751783085))) (node (node (lf 9961593105864873607174) (lf 103916399599773) (lf 3326223) (lf 819284)) (node (lf 85837127663781805736230924) (lf 1925325) (lf 3440993) (lf 85837127663781805736230924)) (node (lf 22542605918217) (lf 6913024035) (lf 688152) (lf 22542605918217)) (node (lf 12550856883) (lf 7986667575) (lf 139650057355316) (lf 12550856883))) (node (node (lf 10403094675) (lf 35738356244527) (lf 3408169) (lf 835684)) (node (lf 10671579287) (lf 1827023) (lf 3482023) (lf 10671579287)) (node (lf 90673421238059478307651596) (lf 16040943787) (lf 10469687324) (lf 90673421238059478307651596)) (node (lf 103366241058964) (lf 16846119099) (lf 12482936890) (lf 103366241058964)))) (node (node (node (lf 872488965) (lf 105015911211163) (lf 8523751521) (lf 1597524)) (node (lf 98966516703364) (lf 140200551833775) (lf 3277119) (lf 98966516703364)) (node (lf 15235063971) (lf 16846135515) (lf 12886007872) (lf 15235063971)) (node (lf 16040452267) (lf 7584211053) (lf 16912449576) (lf 16040452267))) (node (node (lf 22541666230281) (lf 68723570860077) (lf 3482023) (lf 704591)) (node (lf 10404368998033204142098) (lf 680003) (lf 3375445) (lf 10404368998033204142098)) (node (lf 99517413499013) (lf 121510666272924) (lf 16912539772) (lf 99517413499013)) (node (lf 3691421747) (lf 2056371) (lf 100067638165556) (lf 3691421747))) (node (node (lf 1302663) (lf 106115557138589) (lf 3408153) (lf 17046683732)) (node (lf 121506572230805) (lf 1053962173398220994) (lf 3457381) (lf 121506572230805)) (node (lf 32438747504683) (lf 13134568224772871192612) (lf 835608) (lf 32438747504683)) (node (lf 1482805) (lf 8523833435) (lf 13893025846) (lf 1482805))) (node (node (lf 12013723795) (lf 96114251527134608856825886) (lf 3440941) (lf 917606)) (node (lf 14966579351) (lf 5839167571) (lf 3252619) (lf 14966579351)) (node (lf 103915460059301) (lf 59930565189677) (lf 10469900316) (lf 103915460059301)) (node (lf 93696104703966975552176150) (lf 114852565098911132447113276) (lf 12483084346) (lf 93696104703966975552176150)))) (node (node (node (lf 4630814725) (lf 9224227824150620029098) (lf 8389533761) (lf 1597536)) (node (lf 47830433718291) (lf 4362592317) (lf 3547567) (lf 47830433718291)) (node (lf 24741763391523) (lf 1810525) (lf 1695879) (lf 24741763391523)) (node (lf 1450033) (lf 958563) (lf 102266124582956) (lf 1450033))) (node (node (lf 24740957921293) (lf 68723570810925) (lf 3211529) (lf 917583)) (node (lf 120409073885339) (lf 55531042086981) (lf 3490133) (lf 120409073885339)) (node (lf 1368103) (lf 69825498701911) (lf 327704) (lf 1368103)) (node (lf 3959873587) (lf 8389566517) (lf 13893009460) (lf 3959873587))) (node (node (lf 1140957193) (lf 139101174472861) (lf 3195163) (lf 917590)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3408231) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 13208400242012121219110) (lf 10469310492) (lf 102816082665643)) (node (lf 93091568007182266614972436) (lf 17114833147) (lf 12214632502) (lf 93091568007182266614972436))) (node (node (lf 15944596496389) (lf 106115691405471) (lf 3424565) (lf 17046683760)) (node (lf 35736342732825) (lf 46734814781461) (lf 3416479) (lf 35736342732825)) (node (lf 6936768500368374268044) (lf 68727060930605) (lf 12080021544) (lf 6936768500368374268044)) (node (lf 100617260679318) (lf 139104999932092) (lf 12885450816) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e0a5839106bd 0x1a16198833305ad 0xc0618083a1060d 0x602169c2d30029) (w 0x11f210bc24f042e 0x10d423f430789fe 0x10a427b84ae8d0f 0x12e2344c0010592)) (q (w 0x13bc26b468b89fe 0x10a2347c4810d1b 0x111a214c0010856 0x4027842709fa) (w 0x1a4627c849c8857 0x1a4e002800f0275 0x540a6806d03fd 0x1a5e28284868d2b))) (q (q (w 0x59a26ec50509b9 0x59e0c18181022a 0x140234cc439097d 0xfdc0ee869b8d0e) (w 0x4ac0ed469d8372 0x1a8603c81e88d3f 0x76a351c13103b5 0x10c422746a5824a)) (q (w 0x1240c14431809e 0xd7c1d881f68093 0x13ec21e444f879a 0xee027803b088a) (w 0x120a21ec4f10769 0x13fc22b44f18d32 0x121223ec47d0d4f 0xf941dc44858876)))) (q (q (q (w 0x1aae0e381fc8d53 0xff2247c43b091d 0x3d405346ad87be 0x12b2357c1fb03fe) (w 0x13c164844709fa 0x121c28284548d63 0x3ce07980c4890f 0x52359c69708d9)) (q (w 0x1722f5c5eb0a26 0x5235ac5210c6a 0x7240f346178c2e 0x1ae6183849a8d6f) (w 0x7a223bc4f908ed 0x11dc23f46bb84b2 0x117e27e845e88ef 0x88235ec2f70609))) (q (q (w 0x13fc26a46bf8502 0x11e627784788d83 0x1202234c43b08d1 0xa0c10046c3886e) (w 0x135c27784bc8d8b 0x1b2613f805c8d8f 0x140a365c2870819 0xfac113450389de)) (q (w 0xf0c1e2864e844f 0x1b3e1ef83fa8d9b 0x7f2368c26303cd 0x13fc23146d38532) (w 0x1b5609a86d088c7 0x171a0f6c13503d9 0x1b3636685c10782 0xc1236bc4f103c1))))) (q (q (q (q (w 0xa2c02e46d989e2 0xf8c16b46db8512 0xa440fe46dd87c2 0x1b2613e86c88dbf) (w 0x119a370c1c703d1 0xa3410f44398872 0x119e25682c8851b 0x882146c15f0519)) (q (w 0xa3402e80bb051e 0xa3e27c84ba851b 0x1a3c0ed44ad8a02 0x13e61a483548977) (w 0x1b8e0dc822b03b5 0x109621284ab0591 0x12ae033819500b9 0x1ab2372c25907fd))) (q (q (w 0x19c02e46e784b2 0x13ac24b46e981da 0x13c13c84978896 0x1bc18c80c48dd7) (w 0x4e4003813c8ddb 0x73c13d82208273 0x130e28284c2827b 0x1bbe1e2808903c5)) (q (w 0x7ca378c14702a1 0x1a92379c3cd028e 0xd52352c2310372 0x140426b83f70756) (w 0x11fc2408435086e 0xa9434884588757 0x7ec04c826b0152 0x134422d445983fe)))) (q (q (q (w 0xb2421684b088b7 0x49e0938154885b 0x16d434283890805 0x8a411982310af6) (w 0xc120aac6490c62 0x1a8c2da44b18112 0xf841c481550cea 0x6e431886490dba)) (q (w 0x1a461f283df0bfa 0x198a37ac25d0805 0x97c20146f785ee 0xf417246858d0a) (w 0x19b41958101019e 0x157423f843508ca 0x22c1e281b903ba 0x173c0aa86850af6))) (q (q (w 0x17f431886490dba 0xf61ef83e107ca 0xc7c21ac6f70605 0x120c26884bf007a) (w 0x1a142bd808b03ba 0x173c0aa83c50372 0x17f431886490dba 0xf61ef83e107ca)) (q (w 0x55633684230cfd 0xf7c01e84658c26 0xd641d78304807b 0xd241be835488ff) (w 0x1bde33d867f097f 0x2a237cc3490cf5 0x1be41aa46fb820e 0xd161a280a88df3)))))) (q (q (q (q (q (w 0x4c421b84d70df1 0x1a4433a85b50902 0x1b7401e83710712 0x173c1e286310c92) (w 0x83c2cc403d87be 0x173c01e83df0aba 0x1b04237403d87be 0x1a9e35384b88d23)) (q (w 0x7a2257c4af0591 0x51c2f381ff00da 0x10d237cc3b7027e 0x1bd40f4831f00f2) (w 0xe2401e8259076e 0xf7c31886490dba 0x10d623784330972 0x135421a86f70b69))) (q (q (w 0xf041ef846f0866 0x1bc435785e68867 0x14ec1db867b0df2 0x54409f803d04b2) (w 0x4741ef86750866 0x43402a81668867 0xe2437a868505c2 0x3ac33f81a90b6a)) (q (w 0xf941f082ab0562 0xf7c31886490dba 0xf42198259033e 0xf412c83b703ce) (w 0x7fc0cc81fc80ab 0xedc007806d0d2a 0x59e08986ae81d7 0x8242f380eb002a)))) (q (q (q (w 0x79c0f480230aba 0x14ec31883b700aa 0x166401e825907be 0xf61ef846507be) (w 0x78202ac43708e1 0x11f405744338d1e 0xf7c01e8656886b 0x111e223804e886f)) (q (w 0x135a21dc43b08b9 0x6bc02e445d8a06 0xf3c0fa44b98362 0x12b418144d5814a) (w 0x11c2256c3bd07ee 0xecc18144718d86 0x78a281c1df09af 0x6dc0ef4685841a))) (q (q (w 0x10aa361c12b0d2b 0xc0a36ec0a1013a 0xca418146f7875a 0x95c0f746f9877a) (w 0x12c61e284b08dfb 0x1bfe0dc822b03b9 0x1c06057847d03b9 0xd24378869106a9)) (q (w 0x1c0e04487008d23 0xc0a164c4b30591 0x1c0a259c1dd09e2 0x13dc2204703878a) (w 0x6e411a81e08883 0x1c1e1b781648e0b 0x1c261d483a70965 0xce619d82cd0671))))) (q (q (q (q (w 0x164219dc2f70619 0x172385c131024a 0xc0a386c2850506 0xbfc1ac470f85ee) (w 0x11c40a842ff875e 0xa04157447183be 0xc6411042af848a 0x6dc3794711862e)) (q (w 0x1c5609585ac8e27 0x87611183b70439 0x13a111c4eb0895 0x19c2225c277092e) (w 0x4ac2aa44978256 0xb840c044eb8a7e 0x135c0ee42e185be 0xc5c189840e89af))) (q (q (w 0x1c5e1db840e862f 0x87a38cc3ed043d 0x141421e416182c2 0x12462828490887b) (w 0x13a213c4270001 0x29418542238446 0xd241af471b85ee 0x1bb238fc38f0e3b)) (q (w 0x65c38340d781ae 0xd0617783408ddb 0xbf21a8c2bd06a1 0xbc41ca42fd8576) (w 0x536019814c872b 0x1b52053c031014d 0xbbc37446d58396 0x12ae17884aa8dd3)))) (q (q (q (w 0xb1a162c02f0589 0xa401c42c7805e 0xb0e15982c28073 0xe4a173c2e705e9) (w 0xefc38242f585da 0x1a0e1e686828727 0xea17fc3a105fd 0xeec1d5403b8052)) (q (w 0xeae1cd87088743 0x11fa146c1cf0519 0xac36e447f8782 0x3ae00880ea8dbb) (w 0x13a000c42f0001 0x1114027442f8892 0x13e226804e888b 0x1aa224c45300d5))) (q (q (w 0x11ac088406b88a2 0xd9627383648223 0xed2226c4f30769 0x141403543b589ea) (w 0x446282811080d7 0x13821b2c50506c9 0x1344263445189de 0x1126268844888a7)) (q (w 0x11d2226c4ff0899 0x13ec222446b893e 0x11d627e84e8888b 0x119a213c4fd084d) (w 0x13dc253446789fa 0x13e265804e893f 0x52000c4990001 0xb2c00a42bd857a))))))) (q (q (q (q (q (q (w 0xaee15d80148597 0x52168c2d10029 0x161c00a44998b46 0x131e3188014894f) (w 0x52265c6230029 0x189400a44d18ad6 0x139e30d801489c3 0x52274c5bd0029)) (q (w 0x175400a44ef8c02 0x13d62a6801489e7 0x5227bc62d0029 0x18a400a44fb8c3e) (w 0x4600882d6802b 0xb5a004c00905ad 0x146c16b40138026 0xb1615a82c485af))) (q (q (w 0xb12163c2b5058d 0xba416342c585d2 0xb5e28f82d6858f 0x129a24cc50d0931) (w 0x14ec26344a78a16 0x132e29684ca898f 0x1382268c50909a1 0x149427344e18a5e)) (q (w 0x13f6290861689cf 0x13ba274c50f09d1 0x144427944ef8a2e 0x13d628384f489e7) (w 0x13ea27bc53709ed 0x14cc00a44fb8a52 0x13fe1e7871a802b 0x3aa146c24f0519)))) (q (q (q (w 0x4427740eb8016 0x141e00884fc8a0b 0x892061c0c305a1 0xfbc16880c303aa) (w 0x14260db81f48187 0xfbc06181d30449 0x2ec10e40c38632 0x6c4285c6c900ba)) (q (w 0x1afa286c245035e 0xfac10f450f87d6 0x147e0e782910a37 0x6ee0dd81bd0851) (w 0x89e0e78291044d 0x774290c3070911 0x6ca284c1b70a12 0xf0425f452580a6))) (q (q (w 0xcf420745298252 0x14b626a84ff04d6 0x141a297c6970986 0x442f545078026) (w 0xf8c1c4853b8026 0x15361ff840307c2 0x15ae37986b302a1 0x12622c3c6970de5)) (q (w 0x222d1c0110026 0x100c1f083e30712 0x23c0f445bd87fe 0x16f42a645d5839a) (w 0x72c09a81e68a9b 0xf1404481dc826b 0x15362f6854c83bb 0x180c2de80130a09))))) (q (q (q (q (w 0xf8c2018389070e 0x24274450587fe 0x168a300c0130022 0xfc0b845a38012) (w 0x27403541a7834e 0xd3c088406b85f6 0x414057411182b2 0x14840ef4603806e)) (q (w 0x186e12e854c8c2f 0xc0a29dc0090a75 0x116c34c84ff068a 0xbdc23d84830986) (w 0x127c1634345814a 0x51c01b861f885e 0xc34055827304e2 0x130c22d84d503ee))) (q (q (w 0x82423d84830d2e 0x9c605283cf037e 0x8c09d800f02cd 0xc360ca839482cf) (w 0x24a311c1c703cd 0xc0a312c00f000e 0x532314c0830656 0x18b60ff81990226)) (q (w 0xc2c318c4c308a9 0x13ca35fc2f70df6 0x175c00980090022 0x1c1e03680a68e0b) (w 0x1c260fd81ff01ea 0xd5238dc3670729 0x16fc30047218252 0x188c0b381e88b7f)))) (q (q (q (w 0x59e0e385130a9a 0xb9e17384250969 0xd7425ac4510901 0x127c0dd82c503be) (w 0xac01480aa8a27 0x1c8e13385768c03 0x18a238ac1250e29 0x26c224472585ee)) (q (w 0x10a421882fb0166 0x55c0ad84af0592 0x26e04481b902b2 0x112633387250cb9) (w 0x1c961aa83490bed 0xac415682850971 0x56c2128442850b 0x56e0b8816d008a))) (q (q (w 0x5b402180410135 0x11e424181a702e2 0x49410786ef0902 0x77c1d984b08087) (w 0x136c26c84850d32 0x9941ff409b86b2 0xece0048506834f 0x109617c83210605)) (q (w 0x141e1b9834b06a9 0x4a431182550b65 0x442534727823a 0x12ba394c0090026) (w 0x4dc0f7472b86f6 0x16262c487288e5b 0x141c1ad82bf08cd 0xc1416c82c28e53)))))) (q (q (q (q (q (w 0x128421382fb0606 0x1bfa223c445088e 0xacc18244a18112 0x132419746ff856e) (w 0xb64182442d885a 0xaf41dc42d98606 0x24427a42bd8576 0xb642164305811e)) (q (w 0xdc08180ae885b 0x48e09183548e5f 0x1cc60d481ad0b41 0x7f2399c1b903b9) (w 0x14142d047358132 0x1cde09f835e8a0b 0x4c00480110029 0x1cee1c487398c82))) (q (q (w 0x7ea1d9c6350765 0x119a31ac1c7050e 0xdee283872906f6 0xb22139c27303e9) (w 0xeb41ed83dd05b2 0x49e01a81268593 0x13ca091c34d0245 0x24427d4467839a)) (q (w 0x1582283c571011e 0x7f2394c25704aa 0xd34214473d850e 0x284139434d895e) (w 0xd40554273837e 0xac40d886da895f 0xd2c39046db855a 0x1260d880488e7f)))) (q (q (q (w 0x1d062ba808f09c1 0x174a3a1c2870559 0x7aa3a2c2090422 0x24427941eb838e) (w 0x2443a044f38aca 0x96c2cd47418aea 0x114c24647478ac6 0x1b6e12a86da891b)) (q (w 0x1c823a4c25703d1 0x7340f4474b8702 0x1d3e12b85668e9b 0x1a4423683a30b0d) (w 0x1a422c3c1290de2 0x1a4609481a906fa 0x1d46051809f0855 0x2ba39fc3770e7d))) (q (q (w 0x198201ac03500fe 0x165a03fc3c10e1e 0x1d4e2f2855b0412 0x1d5605480a50cc1) (w 0x2540e385e50ea6 0x404064807900e2 0x130421d855b0cd6 0x10ec080875480e3)) (q (w 0x66c1ca47538982 0x10441db836d03f6 0x1a041b6c287081e 0xcf421184170c22) (w 0x19ca3aac67d068e 0x1d5e266868b00fe 0x5341c8810f0ea1 0x7fc09f819906be))))) (q (q (q (q (w 0x2a401a809903fa 0x130403884dd0876 0xd2403f83cb096e 0xbcc33c86730cc2) (w 0x18ac29a867d0eaa 0xcac2cb87570c86 0x156c03c866b0202 0xd541cc8754806b)) (q (w 0x12f4147868d099e 0xd241e0807f0e4e 0x173430886790ce6 0x404041820f0422) (w 0xd52038c67d0656 0x1aaa087c12b0732 0x71c0f582f38c5a 0x2a404c810f0b9a))) (q (q (w 0x130425e843b0d1a 0x19cc1a483c100fe 0xd43ab87550cf2 0x404041859700e2) (w 0xd6335867d0656 0xcac041875300fd 0x17942cb82090ce6 0x26a01ac66b006a)) (q (w 0x77a038c3c10256 0xec41d7807f8db2 0xf04107812b00e2 0x26e0e381fa80e3) (w 0x13fa087c0230125 0x8821c8c4d5091a 0x58205ec1d5017a 0x7403f416183a6)))) (q (q (q (w 0x4cc0ef401d8036 0x7c258407f8786 0x115c183868b03be 0x76042801d015e) (w 0x7e0cc819b0819 0x216083820d0e05 0xee2057c1010151 0x18c4054413387be)) (q (w 0xf8429d419b8616 0x17bc1e085f48733 0x133e21e847a891b 0x1c92038c08900e1) (w 0x2242844535891a 0x2241a286c28a13 0xc2434584c48c57 0x16e412c86e0898b))) (q (q (w 0x25a316c0790112 0xe6204ac095000a 0x100c1fe83310666 0x1b442dc40978bda) (w 0x1c8408e812b0b3e 0xe521ccc48d06aa 0x1a3c39046438512 0x83c1be834903c6)) (q (w 0x17dc2c185f50e16 0x9742cf8229091a 0x159c12c85b90102 0x159e2fc854704be) (w 0xff404b80eb0125 0x12f4346839906e2 0x71c18f80230e1e 0x18b40b386e10c46)))))))) (q (q (q (q (q (q (q (w 0x159c2a385f1091a 0x17d42fb83490bde 0xe24189853a812f 0xf4356840b070e) (w 0x17b41c6838f0bfa 0x6d435040eb8c36 0x123c34581f70e1e 0x3ac1af84e509be)) (q (w 0x1a442cf861b063e 0x17440a380a50412 0x159c2a3848d012e 0x17c41e585ef0bf2) (w 0x25e2fa85f70692 0xff4075c4170079 0x12f4346853506e2 0x59e2fc85670be6))) (q (q (w 0x1c3c18f80eb07fd 0x16e4095808902ce 0x17cc24685f5012e 0x17e42b385470be2) (w 0x167a04bc5830bde 0x6dc34f40eb8a9a 0x25c21185e882cf 0x425140978be6)) (q (w 0xd140ee42c38586 0x13e21a2c1b70112 0x25c2fc438f8256 0xe661eb86b0812f) (w 0xc221b9c3730e55 0xf541cc43d785ee 0x111422180448733 0xf5625c82aa808b)))) (q (q (q (w 0x110e3a182870212 0x18aa222c71703f9 0x71c3a4448d8412 0x13961c687368947) (w 0x25c2fd841d0be5 0x1c341ea40978bf2 0x11121eac10b0212 0x1b4a222c0e901da)) (q (w 0x1a1229ac3b701ee 0x83404080ff086a 0x1ec0438426886b 0x72c0e685ea8a77) (w 0x53e0a780aa8a9b 0x5060a281410855 0xc4c18b86430815 0xaac22284aa828b))) (q (q (w 0x172215c287055a 0xd7a222c10b0212 0x2e20c2c189030a 0x2e606580cf0622) (w 0x7da065c34b0699 0xf14259414f829e 0x1b9419880928313 0xd2e003800f07c6)) (q (w 0xd3604580810a9d 0xd7e21084230cf9 0x19b433584130cd1 0x12ce196870e8827) (w 0x852077c0ef014d 0x118435880b707b6 0x3b420745678446 0xbc4177840a81db))))) (q (q (q (q (w 0xbc6345870e85df 0xaa612384450551 0x8822c1c31f07fd 0x17ae1f281c9049a) (w 0xcda2f6c4f90cc9 0x1d407745f185aa 0x3be0ae836480eb 0x576018803303fd)) (q (w 0xd9601880330401 0xdf4098843309f1 0x186e16785f08867 0xfec1fe8265066d) (w 0xe5416782d506ce 0xf7c207840b033a 0xcb404184ac8c57 0xa2422244ad85ee))) (q (q (w 0x1822144c2b10556 0x1032316c41d083e 0x7ea321c3eb0522 0x160207ac1ff01ea) (w 0x15fa34fc205041e 0x1a8634f85b70412 0x12fe1e18131097d 0x1b4612f83330805)) (q (w 0x73c09e807503f9 0x57435746d38492 0x9ec1f286d28d5f 0x9ec0e781fa8da7) (w 0x7641d181e28db3 0x78e19f839083b3 0x9f4112811502c9 0xb9406a80c48723)))) (q (q (q (w 0x5cc0bc822100d2 0x11e023800502ee 0x131a034c43b0151 0x5de32480130022) (w 0x2ba172c45d07ed 0xe1c1fe40af814a 0x1c0e235815088bb 0x7da38bc48f0769)) (q (w 0x6dc1e280890c2e 0x192400481768c2f 0x15360e4854c82ef 0x1cea2d1c5a50b45) (w 0x1ca43a345a5870e 0x1c9e2d285b08e4b 0x1aa024c25b0091 0x714088406b8386))) (q (q (w 0x7161e284a08223 0x1b0a250c2110e5d 0xeec3a546c38406 0x59e1e181668e53) (w 0xd12285c2470a15 0x96c2214345878a 0x10d611d84348887 0x185a246c3c10919)) (q (w 0xe741644617840a 0x761e2801c8593 0x1422395c02b0ea1 0xb40a04509878a) (w 0xf5612d83d48283 0x140a0a2c2d50289 0xf041bd4503878a 0x53e104814e86f7)))))) (q (q (q (q (q (w 0x111a021c23d0085 0x1ec03544478dfe 0x1ee10681c480d7 0x59a0e2c3c30d85) (w 0xf0c1c741678406 0xd161028344871f 0x512284c2050a11 0xbdc0c4414587d2)) (q (w 0xd82361c32b0116 0xf340a381c5096a 0x121c0fc44b58692 0x121c0fa46ff815a) (w 0x1c661b58718890f 0x1cbe1f780bf0441 0xfda39bc15f02fd 0xf4c1df83930d36))) (q (q (w 0xe4e11f83810262 0x13b21dfc68b0a05 0xdc056404f809e 0x119e0e5846689db) (w 0x13ca097c12f0375 0x6ee0f781e70396 0xa9c14580c701b5 0x105c2f38289081a)) (q (w 0xb7c198838b06ce 0x10742f283fd034e 0xedc2f185110bae 0x8409b81e50392) (w 0x3242ea81bb08ce 0xbf409941e58bba 0x13cc20e85e50696 0x105c2f342a78192)))) (q (q (q (w 0x6ec08b85dd054e 0x7940f484f30bc6 0x8720ddc0c90baa 0xa0428d41e584fa) (w 0xa9e044830284fb 0xffa1a5c1c903d1 0xf7c279c3fd05be 0xe241c380128a37)) (q (w 0x13560db84d48baf 0x6b62c781ad0cd1 0x125e2ca84970b95 0x2a234dc3c90b85) (w 0x107c334447d88fa 0x7c239dc3f106be 0x16520f8c1f90752 0x1acc37841f9883e))) (q (q (w 0x193c0448554883f 0x1d0e07180a88d67 0x12ee09584bb071d 0x4ac1c7868f0dc5) (w 0x70c04e81f68dc7 0x694092816c813b 0x1c4e101871282db 0x54e095820302a5)) (q (w 0x964311810f0dc1 0xe4220842e821f 0x110612681e8885f 0x18ea3a3c12503b1) (w 0xbbc1ef8645083a 0x18ea177c6410c92 0xbbe1778641082e 0x1c7a31dc1130d5d))))) (q (q (q (q (w 0xe441104641828e 0x5060a081f68723 0x12a2322c0a50a11 0x9241fe40018002) (w 0x1c7e0e781fe8c93 0x19723a4c4f103bd 0x1bea3a5c3c9078e 0x37a37dc089041a)) (q (w 0x1340bf82e10046 0x176177805c809b 0xa32170c2ef0d91 0xbbc386428d85de) (w 0x4e17780128d93 0x1432285c2ef0a15 0xbbc25c450d85de 0x16f617785bc8973))) (q (q (w 0x22008c2ef0021 0xbbc36d400985de 0xa1617782848db7 0x110a222c2ef0889) (w 0xbbc1ea444385de 0xaa617782a887ab 0x175a144c2ef0511 0x75427d42ef85de)) (q (w 0x1c2c38a857c83ab 0x1c361e586788baf 0x19823a8c3cb0bb5 0xf3c32e470d8e1a) (w 0xf343a847538bc2 0x196c1e5866e8ea3 0x199c1e586588eab 0x164c1e5858c8eaf)))) (q (q (q (w 0x15bc1e585748eb3 0x181c1e5860c8adf 0x1d463a887528eb7 0xd541b886cf0e19) (w 0xe941cd87550256 0x19441e5864a874b 0x1d4e1e685dc8c97 0x1d7619883870b11)) (q (w 0x1d2c33d83cb0cc5 0xc0c18f83a48ebf 0x120c24086990d1a 0x224210812b03be) (w 0xe6c32587590eaa 0x1d7c10683a70752 0x4ac3a443a58eae 0x1d543ac80890606))) (q (q (w 0xe9c1d4839b0c96 0x10dc1ff831f074f 0x1d2611483a98e96 0x1d243a5c20f0eb1) (w 0x1c3419483a68e93 0x1d2c3a483a78c96 0xf561ea82848e1b 0x15ba1d2c3a50eb5)) (q (w 0xeac1d4832b04be 0xe94386864b0112 0x1d5c3a583a70e96 0xe9e21586ca874b) (w 0x13821d4c1cf0dbd 0xeae00880130012 0x44004801309f5 0x4400984e68857))))))) (q (q (q (q (q (q (w 0xcc41ff456f8012 0x1b7e05f842a8c97 0x1c3619883330e09 0xa323a4c3df074d) (w 0x155a0aec1cf02ba 0xa92146c5510796 0xf7c206474b8d72 0x16ac1c3842a8eab)) (q (w 0x157c3ae857c8eb3 0x1d7619885a48eb7 0x132a3afc25107f9 0x1d8600480110026) (w 0xa323b1c01109e9 0xfac05e428d874a 0x240098762874b 0xa3434d85ce8ec7))) (q (q (w 0x8ee11d81d88d37 0xac017833b0a45 0x187e174861e8a47 0x1c3a19fc33f07ad) (w 0x13ea3b2c32b0116 0x8e40b64767826e 0xac017830e82db 0x1da61998176861f)) (q (w 0xf14183868b09ad 0x1d7e1f2875e89af 0x1ca23b5c24d03cd 0xf1432847298692) (w 0x1c7c14d476d8b92 0xcc02b805906ca 0xb041ac40318062 0xa6e0e486a88067)))) (q (q (q (w 0x1102000c001058d 0x4b401944418392 0x4b60a3871c8067 0x25a354c2fb0311) (w 0xe7c1ad471f849a 0x1d9c0f7435786ae 0xd6e2b885070baa 0x1aa203fc08d00fd)) (q (w 0x13c4180407d80fa 0x1fe04682c100fe 0x1bca180c4a5058d 0xc0419d439f883e) (w 0x1854258854a8603 0x1f2159c2b70566 0x484223407d837a 0x6c044812b006e))) (q (q (w 0x6f618383be8243 0xade19983890801 0x1bba183c711066d 0xcba097c1dd025e) (w 0xc1a188c2d90622 0x19a2183c3ff09e6 0x2da197c41b0832 0x1a1205bc2f905f6)) (q (w 0x69409282a50d72 0xe7437b433b841a 0xffc1f280ea877f 0x11600b804481d7) (w 0xac014802d0dfd 0x23c04880148057 0x8c08a82bc805b 0x1b8403786230062))))) (q (q (q (q (w 0xd6e36a835a8063 0x5321dfc42d077d 0xc410f44018332 0x71c1f2824d0bd6) (w 0x106604884f68063 0x15fa20dc46308ad 0x1daa20fc5430422 0x10642bc442d8392)) (q (w 0x1b408984fa8833 0x1aac37081fb0046 0xd2439044638c46 0x1cc01182ba89e3) (w 0x1ce14d842d0882 0xaee011806d0125 0x10662bc808f0831 0xdc40df871f07f9))) (q (q (w 0x6940948587073e 0x18561c487048a97 0xefa0eec1b703b9 0x20c05443ad875a) (w 0x2c411043bf81fe 0x119e0e384668443 0x6ea324c3e50c91 0xbc30f41bb84ae)) (q (w 0x16063a285808c3f 0x142215bc267056d 0xf141534509851a 0x185e1468616854f) (w 0x19121e3c3c70c81 0xb7c3ad4641879e 0xcfe1e4833e8c8b 0xca1e4c3c50ec9)))) (q (q (q (w 0x71c23140338782 0xd6e131835a88c7 0x12ea342c20b0dc5 0xae406544bb8786) (w 0x11602f80448197 0x11a02fc2390675 0xa4090404780a6 0xae61ce83ac8243)) (q (w 0x4b219dc28d0a25 0xf0c342412d879a 0xa60148044873b 0x482022c2cd008d) (w 0x9442b04047878a 0x4c15e412184a6 0x121c1df40098012 0x1c5c3794013840e))) (q (q (w 0x148438942bd8692 0x81c2c043ad82ce 0xdac1124207853a 0x107e106841e844b) (w 0x16c0cc87070d55 0x1aba0ccc1c70e12 0x1c22243c1c70baa 0x52436e45138226)) (q (w 0x7d60f981f50296 0x89211dc08b0475 0xf8c008422587da 0x118e23185dc8a43) (w 0xbf4376811b0771 0x1cbc05e840d043e 0xc7407940bd87d6 0xd0416a839481e7)))))) (q (q (q (q (q (w 0x103c206801f01ee 0x46e0e381fb0d56 0x160617483d70c6d 0x1ca4094870309b5) (w 0x1aa6353870e8d0b 0x2240ee80a508f9 0x384071819a88fb 0x38607087428d5f)) (q (w 0x180235cc0e50d5d 0xaca300c5230c62 0xad614682b5098a 0x1bba262c2eb0b01) (w 0x834092816d08ee 0x18c607086ea82db 0x17ee1ef83eb0bf5 0x15ba36ec32b0199))) (q (q (w 0x146c1ff836f0e22 0x1984126821f0eaa 0x72439d85fb04d6 0x19822fdc5c3012e) (w 0x50c08846e38e76 0x4a40a84111823e 0x260088008823f 0x176a008c2f90605)) (q (w 0x1b8c01e85c30236 0x17ec136826b065e 0x176e1af866a8287 0x2942f145fb8e76) (w 0x16940e480bc8dc7 0x69c1fe80970662 0x9ac13285e304da 0xcf435f40bd807a)))) (q (q (q (w 0x19a42bb840f0106 0x1d44197803d017a 0xbf205ec6e304d6 0x3c08c83b90636) (w 0x46c05e4119829a 0x2f6197803d04d6 0x69c1fe83670e19 0x108c2ee46e384ca)) (q (w 0x2205ec0bd014a 0x13cc1b7800985ae 0x17ac126821f063a 0x18a42ee46f38392) (w 0x66c22b839b0d16 0x159407f8083077e 0x1bcc04b826d0dc6 0x9ac207840d067a))) (q (q (w 0x2f4197803d05ee 0xefc20d86dc817b 0x2f21cdc1070106 0xcbc01e826b0236) (w 0xdbc0cb8394817b 0xc1e1268306832f 0xcc4004c3670011 0x10340d384f307fa)) (q (w 0x241fe436f84ca 0xffc18b800989e6 0xd9c2df441b881a 0x172a36ec51b07fa) (w 0x2f42e286e38846 0x1d5205ec1430bf6 0x46a0a1c64b0dba 0x165c01e820704d6))))) (q (q (q (q (w 0xcbc39d80bd0422 0x14b205ec0bd083e 0x11ec2618697036e 0x108c32f452d83ba) (w 0x10e405c46f38cb2 0xfc097845f0906 0x9e437584950926 0x2942ee403f8112)) (q (w 0xf4207833d0336 0xa34197826b0bf6 0x2f4106808905ee 0x69401d40b98de6) (w 0x4c4161412f80c6 0x4bc0b7817102b2 0x5a413480c90052 0xa611581d7053a))) (q (q (w 0x11c25085ed0c3d 0x160436783710b1e 0x1a64346831f0612 0x62438084c308b6) (w 0x6e423d84830902 0x25c115826f00f6 0x66c04c80b90752 0x22414686af078a)) (q (w 0x103c19e82f7041a 0xcbc13585fb007a 0x1bb2023c0bd0de6 0x94411380a7001e) (w 0xea420d807501ee 0x1d62078755039e 0x178a023c2a3008d 0x1afc05280b98846)))) (q (q (q (w 0xcf41468089008e 0x9ac2fd803d081e 0x1bcc05e820d065e 0xb241a780ee825f) (w 0x10c439586b10c3e 0x108c391857c81df 0xdc401480ef006e 0x160435e83ff0d9e)) (q (w 0xc7c19383210612 0x1b0c261869908f2 0x12040c4801d0e02 0x1ec0dc847b0906) (w 0x1d404b822b04de 0x41c35f809f025e 0x180435782b5008e 0xe3419e86f305ee))) (q (q (w 0x17ec01e8755081e 0xa341068089078a 0x11e135832f017a 0x13cc1fe871902ed) (w 0x17ac1268307017e 0xcbc33140bd8392 0x116c31840bf808e 0x10d40c58483006e)) (q (w 0x494021816d0dde 0x11c31786470a72 0x3be1e28089065e 0x4be07f80830199) (w 0x2240acc1b90311 0x94c18f85cf0bfa 0xf41fe83fb04ca 0xcbc39d80470d02))))))))) (q (q (q (q (q (q (q (q (w 0xbf20b7c0bf05ee 0x66e0e383b90baa 0x5dc13683690bce 0x13cc05e83310bfa) (w 0x2f61358265034e 0x6d40dc87190bf9 0xc7c198818902ee 0x83601e83ff09e6)) (q (w 0x74054809f0051 0x12c416c82a30e02 0x120422d869908f2 0x9bc03d81b90906) (w 0x94c13385fd0b6a 0x2241e286b9041a 0x9ac05e85cf0d36 0xf431786470a72))) (q (q (w 0x2fc17b873b0d02 0xcbc2bd816f06e2 0x8442cc401d808e 0xcbc023801d0053) (w 0x1c3c1e08674803b 0x2641df84570d16 0x17f413685e70d56 0x1cec340826b049a)) (q (w 0x20c19780bf008e 0x1cd41df4099803a 0x6242f38457036a 0x2642e7847d09ae) (w 0x9ac1fe83fb063e 0x1cec0238681007a 0x3fc19780bf05ee 0xe6a05ec01d0106)))) (q (q (q (w 0xc405885e7014a 0x1a04135829d0bd6 0x2fc197873b008e 0xaec3704031803a) (w 0x9b42f386ab0c46 0x9ac19780310bfa 0x19b400e80c9008e 0x19b2018c32f008e)) (q (w 0x11c01880990656 0x4ba018c01d065e 0x6e423485fd0442 0xa9c0c484c1036a) (w 0xf413583ff063e 0x2fc17b873b0d02 0xc42e7801d0106 0xfa04cc047065e))) (q (q (w 0x3bc0c5832500fa 0x18bc323853902da 0x3fc23e832f008e 0x16d41508599017e) (w 0x1cec34085fd04a2 0x1a6c35c80bd06e2 0xc42e7808305ee 0xcbc02380bf003a)) (q (w 0x1b0c336403f8132 0xc42e7803f0372 0x7405f832f008e 0xa7c19780470052) (w 0xa60cc814c803b 0xc62e486410bc1 0xfe33884230cc9 0x16942d8854b0ced))))) (q (q (q (q (w 0x163a023c5e30b2a 0x3e41a0407d8846 0xe2c1b387550816 0x266197803d02d2) (w 0x11c04c84230eb1 0xff42798331007e 0xcbc01e8265034e 0x102a023c01d0bf6)) (q (w 0xcc414c80090682 0xf40d3841b0133 0x11c0e38265065e 0x108c2bb40478bf6) (w 0x11e02380b18ae2 0x11c2e284230b96 0x6dc0dc85d0808f 0x178c320865e817b))) (q (q (w 0x196205fc01d008e 0x108c2ee80ef8c82 0x2fe02380bf003a 0x4be1ed83dd0571) (w 0x132405b83110311 0x8540ab822308c2 0x6e41e2812f0426 0x1d61488074816f)) (q (w 0x94c14881cf0835 0x17c07d80b6825f 0x742d5858f0942 0x11ec24883c50112) (w 0x120c34c82b308b6 0x17c2c6415780f6 0x68c2be405f8b52 0x28c16c85670342)))) (q (q (q (w 0x18c02f82f7013e 0x1bec0428425054a 0x22400e8157020e 0x116c24881b9078a) (w 0x13142918687093a 0xacc23d84c3051a 0x17e03d84830d32 0x99c1fe875d07fd)) (q (w 0x11c1f8809700be 0xcbc01e80bf025e 0x40c05b405f8bf6 0x2240d582a501f6) (w 0x120c34c847b0922 0x108c29386390c3a 0x7403d8687093a 0xffc1988758810b))) (q (q (w 0x16ac13382b707fa 0x17c04b8423010a 0x17ec01e83f1025e 0x2c405f8047065e) (w 0x11c10881f8808f 0xdbc132809880bf 0x107c2af81c7034e 0xcbc02f8597007a)) (q (w 0x11e02382070422 0x1a2c12685830e1d 0x6fc052801280bf 0x17c04b4085803a) (w 0xefc04283a308ae 0x7405283cf0026 0x17e197803d0106 0x1c089809303d5)))))) (q (q (q (q (q (w 0x7fc14b814d001e 0x12ca003c1c70d56 0x1a2c042c083077a 0x1d2c03d409988ae) (w 0xa9403181f480f7 0x1c0403f849b0912 0x171203fc1b709ae 0x5c22340a381de)) (q (w 0x5240a58063019e 0x28415284390d32 0x1224241870103e6 0x7740db85090936) (w 0x18dc2e183c509ae 0x7407f802b0106 0x115c1d182f0802f 0x5c05280af0026))) (q (q (w 0x4e041801d0146 0x18dc30c807f0b85 0x5e04180ff003a 0x4c00b86a9015d) (w 0x20c00e80a30656 0xae018865c802f 0x177432c805f0cd5 0x178c02f865e8063)) (q (w 0x1cec018835f0846 0x28c2ee4031808e 0x5c1e0801280bf 0xac02f832b0172) (w 0x11c00e87510062 0x116408c862a8027 0xf408d8297035a 0x20c39d832f0cd6)))) (q (q (q (w 0x4c0e3804701fe 0x3c1a88132802f 0xd0405382d50636 0x46c3158299000e) (w 0x11c064835f007a 0x5c00981c7065e 0x17140d6807a800f 0x1b0c32f4017803a)) (q (w 0x5c37181b90846 0x176c01e8075012e 0x3fc009873b000e 0x1652003c32f008e) (w 0x1e003821100fa 0x1c009c32f02a9 0x50c0e4841a800f 0x1b740e48008802f))) (q (q (w 0x5c14a83410816 0x1c11483ff0662 0x262fd832f007a 0x5e3ac84230e4d) (w 0x146c0048097045a 0x8a41ff833107fa 0x17ec197803d000e 0x2411c80168013)) (q (w 0xffc1fe851b0662 0xcbc01e80070452 0xa4c38d40098bf6 0xcdc18983170816) (w 0x8a41fe83ff0a36 0xcbc2fd803d000e 0x8bc05840178012 0x5c0048007012e))))) (q (q (q (q (w 0x131a003c32f02aa 0xbd2004c091011e 0x36a00bc2ed009e 0x4e4011802104b6) (w 0x16840948584803b 0xf8c06340218c16 0x6a408f402b87ca 0x11e1f283fe8063)) (q (w 0x13e16682d50715 0xbba02fc43707fd 0x1ee20183ff07c6 0x1c2203ec083015d) (w 0x792014c1c70052 0x1fe127844502be 0x28e0b1850d0301 0x6e4098823103b5))) (q (q (w 0x2de12585688163 0x7b205cc7450b09 0x26403e40bf8396 0xed424781f68133) (w 0x7dc1d18628818f 0x115422b86970d16 0x3be17b80a500fa 0x3ee0df82730281)) (q (w 0xbca07fc3c30d45 0x4041a34103838e 0xd240a380c6820f 0x4660928150818f) (w 0x2042f482530ad1 0x8a40ed81d90372 0x47e05e81da8237 0xffa034c0a500d1)))) (q (q (q (w 0xe04172412f87be 0x5c2099c3bb0e52 0x4940d481e108ee 0x6e41ec843c824b) (w 0x18401d4139851a 0x3840c6814f0036 0x7dc0ef80ab0152 0x1a5c242843b09aa)) (q (w 0x6dc14684b70982 0xc0200dc0a50112 0x27c000403b813e 0x1382000c30b0612) (w 0x175409a87410e5a 0x1834003855680c3 0x2ae20e8676813f 0x194404f82590cf2))) (q (q (w 0x175431d41418cce 0x7a40f385750e82 0x40a0a1c141038e 0x50c064809300da) (w 0x5040f381e90046 0x39c1564103838e 0x34415640c5818a 0x138408a821d018a)) (q (w 0xedc0f381e90046 0x6440b240c587de 0x1bc10e82ab02e6 0x79c1f680c5001e) (w 0x155a007c3b703d2 0x199a037c5930412 0x1972062c677083a 0x6fc333865103c6))))))) (q (q (q (q (q (q (w 0x155c08185e104ea 0x40c21b85e100de 0x3c2fb80c50cf2 0x105c206867a801f) (w 0xaac03381b3032a 0x5a4156800f0cee 0x1124353807c801f 0x3c333406f8cba)) (q (w 0xf040378666801f 0x40c2f082090ca2 0x1842ba406f8b26 0x155c00785af00de) (w 0x8941c8400f8cde 0x1104216827f01ae 0xf841d540618392 0x5141a0406f87c6))) (q (q (w 0x19ec145812f0c56 0x2ac33c800f082e 0x1942007c6670cee 0x95c2ba8229095a) (w 0xdfc12185f707a6 0x16bc12c86790cee 0x155c32e800f04aa 0x2ae07e84ec801f)) (q (w 0x9f2035c0b300d5 0x6a409340c58392 0x1944007809e81a3 0x57c0698180801f) (w 0xffa03fc44500fe 0x164a04fc3e50492 0x155c00785c9041e 0xe2411885ae81a7)))) (q (q (q (w 0x11c201806f0bee 0x3c2e4822907fe 0xab40d882e080df 0x105c21b40d78562) (w 0x15d412f83ff01cf 0x17dc0dc865d0d86 0x1724003860d013e 0x34c2ab8677001e)) (q (w 0x19e2037c65100de 0x1be33b806f083a 0x120c34c870f0cb9 0x40e12e845c81fb) (w 0x3c2e480890ca1 0x9ec0e7821e824f 0x178403a85f68283 0x3c2e481dd0e66))) (q (q (w 0x19443b680fd0ca2 0x49c33d831f001e 0x107433c843700de 0x17da07ec677082e) (w 0x16bc3aa82310502 0x146c1d5810306ce 0x51407e82290d5a 0x183433c867b086e)) (q (w 0x1724211841d082e 0x155c0378677001e 0xfac206400f81a6 0x3e007866680df) (w 0xc27d84170a65 0xd92069c00d0016 0x144406984c7050e 0x34e00680030016))))) (q (q (q (q (w 0x34c27784230a65 0x34001800b09f6 0x40c19882d681a7 0x10a207ec2b707fe) (w 0x125405480ad0032 0x9c2258277020a 0x1b9200cc5190a3a 0x145c18f8537007a)) (q (w 0x9e00383030df2 0x12fa008c3230021 0x143a054c0ff0d1e 0x1ba056c1c90486) (w 0xf4c27b406f8502 0xedc2a680c701fa 0x34001800b036a 0x38400c40fd81a6))) (q (q (w 0x1a0c0e081c3037e 0x137421d81f703e2 0x9c25b84c10d2e 0x134407e81e900f2) (w 0x105c07784990e4a 0x540a383490d22 0x1c2778209001e 0xf0417b80a5079e)) (q (w 0x13ec069848d09d2 0x132c0058003001a 0x16402b86b5094e 0x34001800b00a2) (w 0xc006800b09ce 0x34005800309ea 0x864022805c8007 0x60c10b815f0436)))) (q (q (q (w 0x2ec06a84b9009a 0xc12782df0096 0x3611e87468017 0x5616f83310e71) (w 0x1ba200cc00300b9 0xc25540278006 0x13600186c8808b 0xb2a028c0030a15)) (q (w 0xc28640578006 0x17600180c280b3 0xb42061c00305a5 0xc25c40d38006) (w 0x38600186da81ab 0x111207ec0030509 0xc22140ff8006 0x49e00182a8820b))) (q (q (w 0xe9a0a1c0030511 0xc3a441498006 0x1ce00180728297 0x1fa051c0030145) (w 0xc1ea407f8006 0xe00180d6829f 0x35e16f83190e71 0x10c206ec0ff01b9)) (q (w 0x12a40c28153006e 0x120416284dd00aa 0x11c405280a108f6 0x22430b8695096a) (w 0x80c0db83c5051a 0x5a01bc1470692 0xd8c16d843d0732 0xe3c1ac82ff00c6)))))) (q (q (q (q (q (w 0x15434686f102a6 0xf1431f85310c4e 0x38c1a481d7092e 0x80c0db828d03ee) (w 0x1374096818f028e 0x5e2ca86970e26 0x54c0c38063085d 0x7dc38980e30de2)) (q (w 0x51c10181b7051a 0xfcc1fe867c8143 0xbfc1b8843d07a2 0x11b423786c1071e) (w 0x18fc298848b0142 0x75c24b83c5051a 0x2342ca8349036e 0x11d41c240e38452))) (q (q (w 0x113401c83f3087e 0x18c244836305b6 0xd6417f812d02d6 0x1bc40a980a1071e) (w 0x38c02a868d08a2 0xf14146863f0a62 0x80c0db81d7092e 0x2342ca81470692)) (q (w 0x11ec00b84808073 0x5e2ca803902ce 0x15434680330141 0x1a5423d84810d2e) (w 0xf1431f8531002e 0xd2410181d7092e 0x18fc29880370b2a 0x5e0eb84970b2a)))) (q (q (q (w 0x64c07480670031 0x72c2834039855a 0x18e2b886fd03ce 0x1bbc046c20f0b1d) (w 0x12fc00740a18aa6 0x236046855281c7 0xffc27d83890a41 0x97403d85bd0dea)) (q (w 0x177413a864080f7 0x54e101869081d3 0x8cc09c847b0141 0x3c2b880970692) (w 0xbdc1e2814f0da6 0xc7c075414f8cb2 0x71400d82710e1e 0x196417b814f0bba))) (q (q (w 0x2241e285270c72 0x163c107812b0c9a 0x182433285530b56 0x25c18f809e829f) (w 0x71400d82710e1e 0x83c17b8089078a 0x4e426984be82ab 0x3c04b86690692)) (q (w 0x5542c741578da6 0x196417b81570bba 0xf142938639029e 0x193430485530cca) (w 0xbdc0ab80e8829f 0x97404b85ab0cb2 0x154c0a782290492 0x182432683c50cca))))) (q (q (q (q (w 0x1c3c18f812e81d3 0xf14296801b0452 0xdf425d414f8112 0x16ac0dc86690cca) (w 0x8a412e8097001e 0x17740a480750b1e 0x193431c8659029e 0x2342a984370c12)) (q (w 0x23633580e90cda 0x234074c0070aa5 0x74c0ea408d8c9a 0x4660d481188293) (w 0x53e0dc823303b5 0xf841fe83690335 0x10ac04685c504b2 0x55633583330662))) (q (q (w 0x3c34882090aa5 0x19941e081550bba 0x16ac2c7864d0cd2 0x171433580c906b6) (w 0x1a440074155811a 0x3720abc3c10412 0x118c07a82830056 0x199408981570bba)) (q (w 0x141c326866905c6 0xf8435d842b0aa6 0x69c20183b707c6 0x18c1ad85ab02aa) (w 0x964064858f0baa 0xae04685c50cd6 0x8c031c6930125 0xf8435d81e700f6)))) (q (q (q (w 0x19ac12c83ff076e 0x1ee015808d0b8a 0x82403580ab01f5 0x1b82035c697014a) (w 0x25c03585dd0052 0x16ac36a835100e6 0xd2433480330a52 0x10ec346800f0eae)) (q (w 0x1c3c25b84c1097a 0x187431c86650782 0x1934041831f04b2 0x186c2c786590ae2) (w 0x171403d802b0aa6 0x1932015c66b011a 0xae015860901d2 0x103408a81730dd9))) (q (q (w 0xa0406280338556 0xf4c04b82430d6e 0xfac019406b87a2 0xce35b8281018a) (w 0x103c20883e70619 0x1a142d581af004e 0xab41048147033e 0x1ce01584630556)) (q (w 0x6fc15e82f70cb1 0xa1c2ee87530412 0xcc04b807304d6 0x1ac2c7800f077a) (w 0x193400386090cda 0xcb409940738056 0x95c12a85710b56 0x19b403580730452)))))))) (q (q (q (q (q (q (q (w 0x193400386090056 0x104a039c00f0b1e 0x101403dc02b07e2 0x154c3328073011b) (w 0x38c34780a080e7 0x4c4015823f0c9a 0x2862d586690cca 0x28605080730b89)) (q (w 0x1cc2e2820f0aa5 0x28c36f40ab8b1e 0x1962051c0a101b6 0x1ccc2418699010a) (w 0xac11a80ab0aa6 0x31632680730b8a 0x149c32c82f704e1 0x2ac399858f0c72))) (q (q (w 0x19342a98089046a 0x4142ee80730b8a 0x18b405080c50ae2 0x1ee03d802b0cd2) (w 0x28a062c17300b1 0x1fc06f801d0016 0x31409b804b048a 0x3a005c0a10046)) (q (w 0x147c2ee8553006e 0x1714332800b02f2 0x18e4293811d026e 0xe9427d864d0b1e) (w 0x284122828102c2 0x17cc046866d07d6 0x35439b400b80f6 0x76122810901fe)))) (q (q (q (w 0x166122805902fd 0x1640af8175024d 0xe9427d804b0016 0xfac122828102c2) (w 0x17cc050808d0cda 0x14bc32c407f80f6 0x154c33281c508f6 0x36c2e281b500f2)) (q (w 0x177405d80ad0a1e 0x1fc024815d0032 0x2c00e805902be 0x163c1d284fb0096) (w 0xa040b0864d0156 0x19b41f580a1048a 0x2e03d85f3011a 0x17cc05082450005))) (q (q (w 0x9c207400380f6 0x19b414083eb0006 0x17cc050815f011a 0xfac076400380f6) (w 0x19941bc83a08033 0x194012811d0dde 0x154c04a8019021a 0xa0433480ab055e)) (q (w 0x1934196808d0cda 0xc03d85f30142 0x2c2b885c50482 0x103a001c0730056) (w 0x14001821d01e6 0xa04050824507d6 0x1ec2f9808d0cda 0x35415540038016))))) (q (q (q (q (w 0x13ec0a4850f0182 0x91414081610006 0x17cc046866d07d6 0x19a431680a100f6) (w 0xbb41ae40038056 0x14c028400b85d2 0xf0c058401980b6 0x961e780ee803b)) (q (w 0x6a013c3cd018d 0xba41eb401b840a 0x138c229863305d6 0xf2c31e83490016) (w 0x1682005c637001e 0x4d2015c541000e 0x24404784f504c2 0x13ba024c02b000e))) (q (q (w 0xac1308049026a 0x1492024c08f0122 0x8242b5404b80b6 0x1460df8275028e) (w 0xdea029c00b02b5 0x2c02140598016 0x19600580ca8087 0xb9a039c00b0d11)) (q (w 0x2c1b9407b8016 0x6e005801a80ff 0x1852005c00b006d 0xf7c3724037870e) (w 0x23e12b85d4811b 0x2562a7820f0b15 0x532050c3d30d39 0xa051c20103a2)))) (q (q (q (w 0x2b632980ab883a 0x108c32b81450c09 0xffc0018653082e 0xe1c1d9826307c6) (w 0x2c605686550712 0xa05dc2630d59 0x2ac32a40c1882e 0x194c06086570176)) (q (w 0x17c41c540b18162 0x2cc05a80728177 0x192403086e48167 0x186058865507ca) (w 0x2d632984230c99 0xe2a062c4230005 0xf9403084f30e32 0x96405881c90c92))) (q (q (w 0x2d430280ad0caa 0x153c028800e80c3 0x6a4094809b0bb2 0x193c329858b0b4e) (w 0x6cc0c980610bde 0x1143aa865700ce 0xaac058804b055a 0x195405a860504b2)) (q (w 0xe7c0074045815a 0x169c0d481290412 0x71c2ec854f0162 0x162c329864f036a) (w 0x161a025c04504d6 0xdf424385d90412 0x194c2c581a90c9e 0x4ec089826b0b4e)))))) (q (q (q (q (q (w 0x8c049854f008a 0x12c0f386930d76 0x1814056865504b2 0x8e00780b1016a) (w 0x11632184e50db1 0x3a025c3310ed1 0x1bbc240868d09f2 0x4ac2ae820f0782)) (q (w 0xf41fe867506e2 0x123433140518d02 0x8cc2fe813d0bce 0xc33a855d00a2) (w 0x15ec27981770632 0xffc1fe83870096 0x2ba028c681007a 0x71c21d85e70412))) (q (q (w 0xd4438783b90982 0x1442e786d50cc6 0x5dc18a8003063e 0x20c33a83c109e6) (w 0xffc081804b0af6 0x166432b8681086e 0x179c10486f08097 0xa9c03c85cf0dc2)) (q (w 0x136423586990e1e 0x4a427881a909b6 0x19d433f82f70782 0x16d432b800f0cc6) (w 0xffc1b8831f0096 0x1a0421b859907fa 0x3c05486748097 0x16d40dc867f041e)))) (q (q (q (w 0x96412e85fd0b9e 0x1a0402582290492 0x6ec2b2404b8b32 0x1863a785e880a3) (w 0x1860308243016d 0x10ca033c32f0079 0xc4c1a040938462 0xf0c0dc8092815b)) (q (w 0xf2404586d68127 0x10441f48340815f 0x1502058c2870d96 0x1c541e1814f041e) (w 0x8ec2d340b78b5a 0x25c04f85a10416 0x168205bc715016e 0x15842cf825f073a))) (q (q (w 0x136c24280b70242 0x16b41fc8371071e 0x2ea05bc57d001e 0x31e04f864905be) (w 0x1d5420580f90159 0xff419885a306ce 0x169a065c12f0a36 0x12342d3402b8056)) (q (w 0x16b4001857d0b52 0x1c3c2d340dd8a82 0x120c18f86990b52 0x8a405b81d907f6) (w 0xf0c2da84370296 0x175c06e859d0b5a 0x1504040857d041e 0x16c40018561082e))))) (q (q (q (q (w 0xf6426781de816f 0x167c04482f70372 0x16a436985a70692 0x97c0a585b5001e) (w 0x15f42eb820f016e 0xa341e180dd0b3a 0x32a05bc5ad0a82 0x16c420b85b5086e)) (q (w 0x2dc2cd800304b2 0x7a403181e68197 0xff2031c259076e 0x18c1ff84f30176) (w 0x2dc2cd82590196 0x1304104806880c7 0x20c1e0870f0b3a 0x16a42d3810f0656))) (q (q (w 0x40405b859b0b5a 0x150400180cb0ac2 0xac2be8063000a 0x1405585b2800b) (w 0xe415540058b62 0x103414583408057 0x1b642ec40398816 0x162c0188691027e)) (q (w 0x1214235801d0bde 0x1b342e084bf09b6 0x3c302864f0046 0x170200ec653000a) (w 0x7600e8023012a 0x18e17d82f900e5 0x2ba034c25d0009 0x5142df4073878a)))) (q (q (q (w 0x974081851b07fe 0xdf43af80048107 0x1c2e0409586e2 0x14d41b640af8b76) (w 0x2c62db86cb0162 0xf4c00280830b99 0x6fc013869107a2 0x2bc2e58209014a)) (q (w 0x16e42e386cd0162 0x170417b80af00de 0x1cf2037c57f0b86 0xa1c02d80f70146) (w 0x7ec03b80a680b7 0xb541ca801f0d8a 0xdb4204805b0682 0x1c742e3401f850e))) (q (q (w 0x6fc0fb848b08a2 0x103c18e834080b7 0xa041238019043a 0x158c02d809707d6) (w 0x1a840528147004a 0xe340cb801f0b6e 0x1704057857f00de 0xc2e485c30796)) (q (w 0x105c2e540198a86 0x6600c85cf0006 0x960f7817b01b5 0x16e02b80d30669) (w 0xce404780250122 0xac406a80f1026a 0x16a012c255055a 0x23c06c81ef026e))))))) (q (q (q (q (q (q (w 0x9419c8255026a 0x6e411986c2804b 0x1be003855480b7 0x1de33f832f0c1d) (w 0x18604b80610695 0xc7c19581a70a79 0x23e11880a88107 0x12026c04d0555)) (q (w 0xd34049409184c6 0x151c2a180050a7a 0x1b4c12c825d04be 0x1572051c0c50a92) (w 0xc0a580a7882e 0x7a428980288153 0x150c057c1c703ce 0xff42a38371073a))) (q (q (w 0x1524009806700ea 0x14fc2a780a30152 0x7c36540138ab2 0x3c0098554803f) (w 0xc1ef80a68027 0x17419b40678ab2 0x27c09b838902f2 0x17635b80c70c92)) (q (w 0x1d637284f3066d 0x51426e83c70ab9 0xc141818075096e 0x79c0f781cb00f2) (w 0x1b94001808304b2 0xf04009854500ce 0x1e62a7855105ee 0x15741c681450071)))) (q (q (q (w 0x134c26e83c7025a 0x1b9403c811d09f2 0x19c12c83fd06e2 0x153c1e080130a8a) (w 0x156400785550a7e 0x1e601185c080cf 0xff41f083e30e71 0x197a041c25f0da2)) (q (w 0x83c0ec40a38792 0x2040eb8595092e 0x1652053c4c1090a 0x35c09e85e3038a) (w 0x25c1f2875f0206 0x8f411980eb000a 0x20433880a70452 0x130424280070c1e))) (q (q (w 0x2a61f1864a814f 0x20a051c0a70145 0x20e12f80a90e4e 0x1b9412c814500e9) (w 0x2c60ce8394814f 0x13fc20380e504ed 0xec40df8361058a 0x63c24984a5000e)) (q (w 0x14ec2578426816f 0x2740fb81c1016e 0xd7c307409d828e 0x4cc00740b78006) (w 0x1433880bb8b2a 0x1cf4015822904aa 0xca40e382870c6a 0x29401340c580d6))))) (q (q (q (q (w 0x824338865f05ee 0x6fc013c00f0b2a 0x156401980c7812e 0xcc04b40cb84aa) (w 0x1405d8229046e 0x3142f186710196 0xca41de80b700d6 0xce329867d0006)) (q (w 0xc01984150cfd 0x954002406b8cfa 0x2ee12d8004816f 0x12062c1370009) (w 0x99c00240cb8712 0x36e0b4838a81af 0x1206ec3870009 0x5ec00240e382fa))) (q (q (w 0x35606a800481cb 0x12074c1690e61 0x3f400240e181c2 0x3b6082800481d7) (w 0x12010c1690041 0x40c00240bf817e 0x3c609a800481df 0x7201bc0370009)) (q (w 0x5a4027401d82d2 0x160128004809f 0x165410481e30cbd 0x17e40df82750ab2) (w 0x1dc064825900ba 0x10040fe4025880a 0x43c312806d03fe 0x942f181c70dc2)))) (q (q (q (w 0x101403b82590192 0xb40898486804b 0x17612c84a30c46 0xee414d83d1018d) (w 0x79c08b86710782 0x101403b82590396 0x96405485d505fa 0x942bb805d0bc6)) (q (w 0x9a036c40500ee 0x1aec03081b507b2 0x19c41e0806d005a 0x942bb805d0bc6) (w 0x15642028077065e 0x13c19b40258cfa 0x9e097851b07fa 0x1c3078083014d))) (q (q (w 0xe61b38038805b 0xb401380a9002a 0x183c12c86ad011a 0x19fc01e8559000e) (w 0x131a00ac67d004a 0x7a40f781cd018a 0xf84077402581e2 0x156c01a8418805b)) (q (w 0x176037860a807b 0x244030c41d0c21 0xc30781ef00db 0xb04043847e80df) (w 0x3143a684ee80ef 0x183c03680bf00de 0x108c2ac406f8006 0x21e00380838006)))))) (q (q (q (w 0x1c29f406f80de 0x1be0378022811b 0x9202ec05d0c9d 0x1ce40718143082e) (w 0xedc001807507fa 0x2fc02b80c301a6 0x7a40e681ef018a 0x139a02bc06f016e)) (q (w 0x50c135802503c6 0x13f40da80030556 0x129c23384f50412 0x7a40e681ef018a) (w 0x9603780b7017e 0x39406a810901bd 0x1405b81ef004a 0x139a002c06f00ae))) (q (w 0xc00284d10132 0x119c27a820909fa 0x2fc02b84f7094e 0x7bc06281e9039a) (w 0x2c06f016e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,465525886129820184124039968757640413102084),(1,96),(2,12147916844),(3,5704785945),(4,9371761230047985442942),(5,2089338278755760747854397173866502),(6,93089354384378223936118804),(7,102),(8,12544348983853698424852),(9,16980041752),(10,815219709791969365),(11,4132534598803600629813),(12,1474612),(13,103065206158632138276511769),(14,5637668909),(15,140204511338679),(16,105557411602469),(17,1482836),(19,9408979025749167276077),(20,100617461973141),(21,869299194304979095),(22,139103993077804),(24,89464680070537568997154854),(25,140204645458032),(26,1134975281522778137),(27,9335119974267701608492),(28,9408965507806614208705),(29,970648358311206202707257008147),(30,9297974253752610160725),(31,819265),(33,1204362756497131427831292435307499367887478790),(34,886442144270618195633099300962),(35,139102986404027),(36,7084364962158684577836),(37,1144020416680919065),(38,869298094457880720),(39,15906594861),(40,869294795787780124),(41,27404360062709431466254141568975897514718521327620),(42,3481897),(44,973128469445673671771711619108),(45,29319661241961990626648093),(46,1572964),(47,139102986403966),(48,1135012666797727808),(49,262468981064669255242208034820),(50,30529029805961730265759748),(51,139101174407192),(52,139101174472748),(53,16912916592),(54,58035413025975724067520556),(56,3726625146244608368665),(57,240186664894157129163659837469),(59,107606942186582413068673029),(60,688180),(61,33853834064321745101799440),(62,693275741661054914284801466393),(63,14610330273066020192322),(65,532504),(66,12544348967910376710169),(67,696385),(70,5704785960),(71,279805582444859064885677801517),(73,34155954888288459867660308),(74,1139513517646127205),(75,1523770),(76,309514329482587029066072956953),(77,104465887043750),(78,17979716056042475715293206304911595374596517907385658288291846),(79,139102986444987),(80,2535588435189964611970150275915796),(81,76468690598193702895853593),(83,9408979025749503025308),(84,139102919295133),(85,1024113),(86,14967087262),(87,12617965749),(88,16040935615),(89,2150123604822501335320604474130436),(90,688193),(91,106115557138476),(92,864791188308697113),(93,106115556941868),(94,102266795630643),(96,1040497),(101,139104127393836),(104,89464679867869538182963205),(106,106114751643692),(107,139100905775148),(109,130307833036845),(110,139104127639596),(112,1148524019999572012),(115,139105066164321),(116,864753254150807593),(117,869298094457749548),(118,1148524020133765164),(120,103366241050668),(131,106389051217826614903808025),(136,15237474508084322050083),(140,89464679867873936498040870),(141,51180409762775086089909533531787526169),(143,762627285965543622970643488804),(145,13134604257418381959203),(146,19276098118579677124379543765635989516),(156,124826276870676622862671925),(158,9224241334949502181530),(160,9224241334949502181546),(169,287236245069096510037441224745),(172,227806659927713057956761608212),(222,126033911278571412229750804),(236,11363464596172608667668),(248,11437260579666835849238),(259,100059920670745),(326,974901),(327,3449173),(355,21878325319),(391,1540295950055694343),(395,140202565394622),(407,1040449),(413,36264802969235900677618880493144134458382225555460),(415,12618144956902162473030),(418,29319661241962540315353113),(427,1603340847750348836),(438,140202632290487),(455,13134568225872584024105),(457,37782658519623655907237908),(470,31133566376635756515336233),(473,128657491853396),(484,12544222867120810532893),(530,12544308441011691626516),(539,16980598910),(540,3514653),(541,3547417),(551,886458763938100008356550066198),(557,3514649),(562,17047224446),(565,3547433),(572,3481901),(578,3547445),(582,250093207596888775321025060889),(587,12080513061),(591,3252551),(602,31133566412661804620914708),(605,267426182052009765736313929769),(607,13134590743870720876589),(609,3383639),(622,3383655),(629,3557072920),(632,107598678076772488548032553),(633,139104999809212),(641,841892317396752659698623479828),(642,9335043398780787884076),(653,140204712763580),(695,128657491853398),(708,128657491853352),(769,84628386293598462681448465),(788,102762974748764479068282905),(802,9335119975907707912220),(804,139104060186811),(834,309516143387694676285791215654),(838,3481957),(840,287236245069096510587331256361),(842,93091568007183366327926804),(843,3383607),(844,3514709),(847,100059383767065),(848,100067638190105),(850,93091568020694714965925929),(857,6711320597),(865,240186664894157130813128720413),(867,2924885),(870,1474677),(873,139101174456503),(876,106115422937254),(882,1139548159443738805),(883,1148557009039663285),(887,93090424327065744601022489),(901,3557138469),(903,12544308438262644121620),(912,107598678076771388835078185),(915,1139541012483276844),(924,128657491853424),(927,13134604256868626178089),(944,128657491853412),(945,128657491853336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2294978,get4 s2294978 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2294978 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x102a012c0870045 0x37430983170162 0x13cc19b831307fa 0x1b428280050092) (w 0x94001860f0046 0x94001860f082e 0xc012860f01ce 0xc012860f00c2)) (q (w 0x15ec1048098804b 0x166400485e70cc6 0x29a004c0290096 0x10740354029886e) (w 0x364014403d807a 0x24070803d00be 0x3c401180050006 0x52004c025016e))) (q (q (w 0xc0118415082e 0x19c01e40098012 0x3c400480230006 0x160028025016e) (w 0x194c3388017001d 0x19fc01980098b96 0x5e20e83f1082a 0x3b403d81070aed)) (q (w 0x5641c9837505f2 0x180c04b82350142 0x137c22b84cd008a 0x83c03881bd057e) (w 0xf1431385950112 0x15641a4828d0652 0x125c007836d067a 0xfc401985cb0ce2)))) (q (q (q (w 0x5c2f1860f0ca6 0x1054210841d0cfe 0x196c1a28554802f 0xbc095800a804b) (w 0xa005c089096a 0x7c2b2402f802e 0x15a401480190016 0x15cc29e856d000e)) (q (w 0xf7c202800f0abe 0x15ea005c02f0af2 0x2e2bb800b0182 0xc23280170095) (w 0x8e400e401f8aba 0xa605d800a803b 0x964019c08d0b09 0x11600b8596807b))) (q (q (w 0x140414780850a7d 0x163419683d307ee 0x95c121800b012e 0xef41bf808d0b0a) (w 0x142ca803d0b2e 0x165201ec58b0452 0x2ac2ca40498182 0x2a401c85888097)) (q (w 0x10dc373851b004e 0x12400f804b0b2e 0x162c0198005007a 0x694074860e804f) (w 0xe6198800a8067 0xb74240847900a5 0x5643528043024a 0xf60d481b90462))))) (q (q (q (q (w 0x7f2006c0810019 0xae0e3809b0056 0x33406780410165 0x10e00380b48083) (w 0x2e2024c0b50c09 0xef4008404b840e 0x36107800c8023 0x46a029c1b9011d)) (q (w 0xc3c00040438086 0x15e143801e8003 0x7a02fc281003d 0x103400f40618516) (w 0x1be207801e80db 0x2a00fc40b003d 0x95c00540758666 0x21612f800a80f7))) (q (q (w 0x2a043c2650015 0x424005408d8216 0x2e06b800a811f 0x272048c0c9066d) (w 0x2c40374099879a 0x1b1c314409b803e 0x182c1be83c109e2 0x107430880870b0a)) (q (w 0x14307860705ee 0x113a043c0030a92 0x137422d81f10132 0x11b423986970986) (w 0x840a84099828e 0x12c0a380a50132 0xcc30380af0ba6 0x152400285ff0a2a)))) (q (q (q (w 0x860078585010e 0x192019c31f0a09 0xe3c1aa80590076 0x130c34c868d0022) (w 0xa3423d84830902 0x46044812b078a 0x136434c83f50e1d 0x77c0ec83b106aa)) (q (w 0x1c416082bf0022 0x4ac1e285ff0a2a 0x842dd820f0112 0x4630385850c1e) (w 0x17a4023831f0a05 0x1a640ef80430372 0xf1426d84d9090a 0x1c3a01dc20f0112))) (q (q (w 0x130c34c80010686 0x181c0ef847b0906 0xc1d883af0582 0xe3c1aa83570246) (w 0x17fc00886110076 0x22409583c5051a 0x842dd8585041e 0x10dc00583fc8003)) (q (w 0xb1c303833f00b6 0xca008c0210b76 0xf1402d870f0016 0xe5c19d40338112) (w 0xd4c24f80110066 0x1094038807700fe 0xdf41b885ff0a2a 0x1a6423d84c30076)))))) (q (q (q (q (q (w 0x17a40dc81df0906 0x183c1bc8611012a 0xf14044820f0002 0x161401085bb0256) (w 0x12430585490006 0x100a008c09f0003 0x100a010c08500ea 0x62019c0850072)) (q (w 0x1ba01dc0970462 0x15c036404380ae 0x37401c8760808f 0x12e1fe83ff09e6) (w 0x7c03680610159 0x13cc027876106ce 0x105c21b86e507fa 0x182c12c8671000a))) (q (q (w 0x24200fc003007e 0x5c339403f809e 0x13200fc003003e 0x3ac047808d01aa) (w 0xae02b802a809b 0xc02bc4170ce1 0x10c18983fa80b3 0x196a02cc3e300b2)) (q (w 0x8a4034870b00e6 0x1642ef81b70006 0xcc00f85c70c9e 0x196a019c3e307fa) (w 0x83c2aa40598d86 0x7c2e3859100b7 0x8cc0dc800300b2 0x1d8401086490bea)))) (q (q (q (w 0x193c00f85c70066 0xb5416780908067 0xf841fd83fd010a 0x1f427540338066) (w 0x121421d85df0d2a 0xf2404b84c1027a 0x1b3418c808b0466 0xffc001804b0c9e)) (q (w 0xb4065876107c6 0x8a4019801f0b8e 0x1acc00d870e8097 0xdac0a085df0aaa) (w 0xf1418f80750ec2 0x13c11e801107ca 0x196c025803b003a 0xcc14e801f0b8e))) (q (q (w 0x7c2e3805b0452 0x942e340118b22 0x15c021401b803e 0xc189801b0bbe) (w 0x193c1f1801107fe 0xcc06e80cb0ec2 0x6c327401d80d2 0xf200dc0030022)) (q (w 0x1b6432d85f505ee 0x10940688119027e 0x116c34c80550c06 0x22437784830902) (w 0x83c310852b078a 0x193c338801f0b8e 0xdc4001801b0bbe 0x7438580110066))))) (q (q (q (q (w 0x164400f85c70aaa 0x6e02f806c8023 0x19ca008c01100b9 0x132008c011005e) (w 0x7e2f2801d8052 0xff4279836701b5 0xffc01c8726804b 0x2019c00b07fa)) (q (w 0xfc1ff403d8106 0x12201fc4f307fa 0x1e01e8001000e 0x2c1fe864507fd) (w 0xf621b83fc8017 0xeb2009c0130a89 0x64135805f0076 0x1261e181528087))) (q (q (w 0x12e0408093012d 0x6c34f803b023d 0x12a026c019008e 0x13401280850492) (w 0x14fc09883c3086e 0x12fc26d8485000e 0x11400c80110b2a 0x1a842a240458006)) (q (w 0x2f401d80430976 0xdc4023801b00da 0x44042803d004a 0x10dc00380450032) (w 0xc7c08880408037 0xe0c32483fb012e 0x1a3439f872106e2 0x11ec24184810872)))) (q (q (q (w 0x14c400681010102 0xf0c1a485590c4e 0x4a012c019047a 0x12426d8485001a) (w 0x10dc00d8025097e 0x6400380030022 0x5c33e400d808a 0x6e00b855a8027)) (q (w 0x4fc36c80170bc9 0x83c0298031012e 0x12426d846b0036 0x1140068013097e) (w 0x1c00180110032 0x1a42009c027001b 0xf0400a80510412 0x4c01f83f10046))) (q (q (w 0x10dc001801100ce 0x1c00682590056 0x1a141e086548027 0x51c00d82090d22) (w 0x6a403d802b00a2 0x34009802700d6 0x5e0088003000e 0x10742ad80350045)) (q (w 0x34009806b002e 0x2a006c00f0006 0x2e0068597086e 0x1d8c1d9848d0add) (w 0x3741ff8039006e 0x10dc01e801d0196 0x1c01480030022 0x1982009c019001a))))))) (q (q (q (w 0x195400f855b091a 0x4400c800b0026 0x2e00680070006 0xffc04883130135) (w 0x10dc01e80cb01ba 0x2c006800700d2 0x195401a855a800f 0x34002800b000e)) (q (w 0x18c09c4007805e 0x12ec23d83770222 0x25c01d86a50372 0xd2400c83c3000e) (w 0xafc16086d30022 0x15641078071001e 0x4400c85310c4e 0xcbc307867d0b2a))) (q (q (w 0x194c00485e3000e 0x5403c4009805e 0xfc4035400b83ae 0x105c00180090016) (w 0x1a004c003000e 0x1ce2005c003082e 0xcc1f187270042 0x28c2ac400d805a)) (q (w 0x64005867d001a 0xc0048001000a 0x60178007065e 0x1c00184170ca5) (w 0x2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h64 h92 h100 h122 h123 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1392 u92 92) u123 123),(R Z3209 u122 122),Z4066⟩,⟨Z452,Z1583,Z3568,Z4167⟩,⟨Z771,(R Z2139 u44 44),Z3876,Z771⟩,⟨Z1126,Z2771,(R Z3982 u84 84),Z1126⟩⟩,⟨⟨(R u65 Z67 65),Z1496,(R u64 Z3280 64),(R Z4091 u114 114)⟩,⟨Z499,(R u64 Z1615 64),Z3632,Z499⟩,⟨Z866,Z2330,(R Z3922 u106 106),Z866⟩,⟨Z1184,(R u57 Z2917 57),Z4002,Z1184⟩⟩,⟨⟨Z264,Z1519,Z3353,(R Z4125 u120 120)⟩,⟨Z637,Z1732,Z3715,Z637⟩,⟨Z919,(R (R Z2430 u107 107) u112 112),(R Z3941 u76 76),Z919⟩,⟨(R u57 Z1250 57),(R u57 Z2954 57),(R Z4025 u106 106),(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z339 7),Z1543,Z3446,(R Z4145 u107 107)⟩,⟨(R u7 Z713 7),(R u101 Z1940 101),Z3789,(R u7 Z713 7)⟩,⟨Z1054,(R Z2618 u52 52),Z3961,Z1054⟩,⟨Z1313,(R u121 Z3136 121),(R Z4045 u115 115),Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1402,Z3251,(R Z4072 u112 112)⟩,⟨Z456,Z1588,Z3574,Z456⟩,⟨Z787,(R Z2191 u44 44),Z3898,Z787⟩,⟨(R u7 Z1139 7),Z2799,(R Z3989 u84 84),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1500,Z3321,(R Z4096 u120 120)⟩,⟨(R Z569 u44 44),(R Z1653 u92 92),Z3651,(R Z569 u44 44)⟩,⟨Z877,Z2341,(R Z3926 u112 112),Z877⟩,⟨Z1195,(R u57 Z2922 57),(R Z4009 u107 107),Z1195⟩⟩,⟨⟨Z287,Z1530,Z3385,Z4131⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),Z3746,Z652⟩,⟨Z932,(R u57 Z2490 57),(R Z3945 u76 76),Z932⟩,⟨(R u121 Z1268 121),(R u57 Z3011 57),(R Z4029 u115 115),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z1547,Z3458,(R (R Z4149 u112 112) u120 120)⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z3811,(R u71 Z736 71)⟩,⟨Z1076,(R u101 Z2732 101),Z3965,Z1076⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z3143 121),Z4050,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1411,(R (R Z3262 u123 123) u128 128),Z4077⟩,⟨Z483,Z1592,Z3589,Z483⟩,⟨Z833,(R u37 Z2285 37),Z3906,Z833⟩,⟨(R u71 Z1158 71),Z2813,(R (R Z3993 u84 84) u114 114),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1505,Z3328,Z4102⟩,⟨Z599,(R (R Z1658 u92 92) u128 128),Z3666,Z599⟩,⟨Z882,Z2365,(R Z3931 u120 120),Z882⟩,⟨Z1222,(R u57 Z2927 57),(R Z4013 u120 120),Z1222⟩⟩,⟨⟨(R u71 Z319 71),Z1535,Z3401,(R (R Z4135 u106 106) u115 115)⟩,⟨Z679,(R u101 Z1898 101),Z3763,Z679⟩,⟨(R Z992 u52 52),(R (R Z2537 u114 114) u115 115),(R (R Z3952 u76 76) u107 107),(R Z992 u52 52)⟩,⟨(R u121 Z1276 121),Z3105,Z4034,(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z421 65),Z1564,Z3512,(R (R Z4154 u114 114) u120 120)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z2000 71) 101),Z3833,(R u71 Z745 71)⟩,⟨Z1102,Z2753,(R Z3973 u112 112),Z1102⟩,⟨Z1362,Z3158,(R Z4057 u107 107),Z1362⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1490,(R u64 Z3273 64),(R Z4087 u107 107)⟩,⟨Z493,Z1598,Z3613,Z493⟩,⟨(R u65 Z853 65),(R u101 Z2311 101),Z3913,(R u65 Z853 65)⟩,⟨(R u71 Z1172 71),(R u64 Z2873 64),(R Z3998 u84 84),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z163 u36 36),Z1511,Z3337,(R Z4118 u112 112)⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1678 1) 37),Z3708,(R Z625 u5 5)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z2378 u106 106) u112 112),Z3937,(R (R Z912 u84 84) u114 114)⟩,⟨(R u57 Z1242 57),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4018,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z328 71),Z1539,Z3434,(R (R Z4140 u107 107) u112 112)⟩,⟨Z691,(R u37 Z1910 37),Z3782,Z691⟩,⟨Z1028,(R Z2565 u52 52),(R (R Z3956 u76 76) u120 120),Z1028⟩,⟨Z1309,(R u57 Z3118 57),(R Z4041 u106 106),Z1309⟩⟩,⟨⟨Z440,Z1579,Z3531,(R Z4160 u115 115)⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),Z3861,(R u71 Z751 71)⟩,⟨Z1109,Z2764,Z3978,Z1109⟩,⟨Z1366,Z3204,(R Z4061 u120 120),Z1366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1396,(R (R Z3210 u122 122) u128 128),Z4069⟩,⟨Z453,Z1584,Z3569,Z453⟩,⟨Z775,(R Z2140 u44 44),Z3877,Z775⟩,⟨Z1128,Z2772,(R Z3983 u84 84),Z1128⟩⟩,⟨⟨(R u65 Z69 65),Z1497,(R u64 Z3284 64),(R Z4092 u114 114)⟩,⟨Z500,(R u64 Z1616 64),Z3641,Z500⟩,⟨Z868,Z2335,(R Z3923 u107 107),Z868⟩,⟨Z1187,(R u57 Z2918 57),Z4004,Z1187⟩⟩,⟨⟨Z267,Z1527,Z3372,Z4128⟩,⟨Z644,(R Z1735 u36 36),Z3716,Z644⟩,⟨Z921,(R u64 Z2438 64),(R Z3942 u76 76),Z921⟩,⟨(R u57 Z1251 57),(R u57 Z2955 57),(R Z4026 u107 107),(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z340 7),Z1544,Z3452,(R Z4146 u107 107)⟩,⟨(R u7 Z722 7),(R u101 Z1941 101),Z3791,(R u7 Z722 7)⟩,⟨Z1058,(R u37 Z2703 37),Z3962,Z1058⟩,⟨Z1314,(R u121 Z3137 121),(R Z4046 u120 120),Z1314⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1405,(R (R Z3258 u123 123) u128 128),(R Z4073 u114 114)⟩,⟨Z459,Z1589,Z3577,Z459⟩,⟨Z798,(R Z2193 u44 44),(R Z3900 u84 84),Z798⟩,⟨(R u7 Z1143 7),(R (R Z2802 u114 114) u120 120),(R (R Z3990 u84 84) u106 106),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1501,Z3322,Z4099⟩,⟨(R Z570 u44 44),(R (R Z1654 u92 92) u128 128),Z3661,(R Z570 u44 44)⟩,⟨Z879,Z2342,(R Z3927 u114 114),Z879⟩,⟨Z1197,(R u57 Z2923 57),(R Z4010 u112 112),Z1197⟩⟩,⟨⟨Z290,Z1532,Z3386,(R (R Z4132 u106 106) u107 107)⟩,⟨Z673,(R u101 Z1890 101),Z3756,Z673⟩,⟨Z935,(R u57 Z2493 57),(R Z3946 u76 76),Z935⟩,⟨(R u121 Z1270 121),(R u57 Z3013 57),(R Z4030 u120 120),(R u121 Z1270 121)⟩⟩,⟨⟨Z410,Z1553,Z3477,(R Z4151 u112 112)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z3823,(R u71 Z739 71)⟩,⟨Z1091,(R u101 Z2736 101),Z3967,Z1091⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z3144 121),Z4052,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1469,(R u64 Z3266 64),Z4078⟩,⟨(R (R Z488 u76 76) u106 106),Z1594,Z3608,(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z840 65),(R u101 Z2304 101),Z3908,(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z2830,(R (R Z3994 u84 84) u115 115),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1506,Z3331,(R Z4114 u106 106)⟩,⟨Z605,(R u37 (R u1 Z1666 1) 37),Z3670,Z605⟩,⟨Z884,Z2375,(R Z3932 u120 120),Z884⟩,⟨(R (R Z1231 u84 84) u120 120),(R u57 Z2928 57),Z4015,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1536,Z3408,(R (R Z4136 u106 106) u120 120)⟩,⟨Z680,(R u101 Z1899 101),Z3775,Z680⟩,⟨(R Z994 u52 52),Z2547,(R (R Z3953 u76 76) u112 112),(R Z994 u52 52)⟩,⟨(R u121 Z1279 121),(R u57 Z3112 57),Z4035,(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z422 65),Z1565,Z3514,(R Z4156 u114 114)⟩,⟨(R u71 Z746 71),Z2031,Z3835,(R u71 Z746 71)⟩,⟨Z1103,Z2754,(R Z3974 u114 114),Z1103⟩,⟨Z1363,Z3167,(R Z4058 u112 112),Z1363⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1493,(R u64 Z3274 64),(R Z4088 u107 107)⟩,⟨Z494,Z1603,Z3615,Z494⟩,⟨(R u65 Z856 65),(R u101 Z2313 101),Z3914,(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),(R u57 Z2914 57),Z3999,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z164 u36 36),Z1512,Z3339,(R Z4119 u112 112)⟩,⟨Z628,(R u101 (R u65 Z1703 65) 101),Z3710,Z628⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z2381 u106 106) u112 112),Z3938,(R (R Z913 u84 84) u114 114)⟩,⟨(R u57 Z1244 57),(R u57 Z2951 57),Z4019,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1540,Z3437,(R (R Z4141 u107 107) u114 114)⟩,⟨Z699,(R u37 Z1911 37),Z3783,Z699⟩,⟨Z1032,(R Z2567 u52 52),(R Z3958 u76 76),Z1032⟩,⟨Z1310,(R u57 Z3123 57),(R Z4042 u107 107),Z1310⟩⟩,⟨⟨Z444,Z1580,Z3563,(R Z4161 u115 115)⟩,⟨Z764,(R u57 Z2074 57),Z3866,Z764⟩,⟨Z1114,Z2765,Z3979,Z1114⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z3205 u122 122) u128 128),Z4063,(R (R Z1389 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1397,Z3211,(R Z4070 u106 106)⟩,⟨Z454,Z1585,Z3570,Z454⟩,⟨Z776,(R Z2141 u44 44),Z3881,Z776⟩,⟨(R u7 Z1135 7),Z2777,(R Z3984 u84 84),(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),Z1498,Z3318,(R Z4094 u115 115)⟩,⟨Z503,Z1627,Z3644,Z503⟩,⟨Z875,Z2336,(R Z3924 u107 107),Z875⟩,⟨Z1193,(R u57 Z2920 57),Z4007,Z1193⟩⟩,⟨⟨(R Z269 u5 5),Z1528,Z3382,Z4129⟩,⟨(R Z647 u69 69),(R Z1787 u36 36),Z3718,(R Z647 u69 69)⟩,⟨Z922,Z2439,(R Z3943 u76 76),Z922⟩,⟨(R u57 Z1253 57),(R u57 Z2956 57),(R Z4027 u112 112),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z362 71),Z1545,Z3454,(R (R Z4147 u112 112) u114 114)⟩,⟨(R u7 Z725 7),(R (R Z1957 u98 98) u104 104),Z3792,(R u7 Z725 7)⟩,⟨(R Z1072 u69 69),Z2722,Z3963,(R Z1072 u69 69)⟩,⟨Z1322,(R u121 Z3138 121),Z4048,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1406,(R (R Z3259 u123 123) u128 128),(R Z4074 u115 115)⟩,⟨Z460,Z1590,Z3578,Z460⟩,⟨(R (R Z806 u76 76) u112 112),(R Z2194 u44 44),Z3902,(R (R Z806 u76 76) u112 112)⟩,⟨(R u7 Z1146 7),Z2806,(R (R Z3991 u84 84) u107 107),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1502,Z3324,Z4100⟩,⟨(R Z571 u44 44),(R (R Z1655 u92 92) u128 128),Z3663,(R Z571 u44 44)⟩,⟨Z880,Z2348,(R Z3928 u114 114),Z880⟩,⟨Z1200,(R u57 Z2924 57),(R Z4011 u114 114),Z1200⟩⟩,⟨⟨Z293,Z1533,Z3388,(R (R Z4133 u106 106) u112 112)⟩,⟨Z675,(R u101 Z1891 101),Z3759,Z675⟩,⟨(R (R Z966 u84 84) u115 115),(R u57 Z2497 57),(R Z3947 u76 76),(R (R Z966 u84 84) u115 115)⟩,⟨(R u121 Z1271 121),(R u57 Z3014 57),Z4032,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z415 65),Z1554,Z3508,(R Z4152 u112 112)⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z3824,(R u71 Z740 71)⟩,⟨Z1098,(R u101 Z2740 101),(R Z3971 u106 106),Z1098⟩,⟨(R Z1339 u122 122),(R u121 Z3149 121),Z4055,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1470,(R u64 Z3267 64),(R Z4085 u106 106)⟩,⟨(R (R Z489 u76 76) u106 106),Z1595,Z3609,(R (R Z489 u76 76) u106 106)⟩,⟨(R u65 Z843 65),(R u101 Z2307 101),Z3909,(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),(R (R Z2855 u115 115) u120 120),(R (R Z3995 u84 84) u120 120),(R u71 Z1165 71)⟩⟩,⟨⟨Z155,Z1507,Z3333,(R Z4115 u106 106)⟩,⟨Z609,(R u37 (R u1 Z1672 1) 37),Z3689,Z609⟩,⟨Z895,(R (R Z2376 u106 106) u112 112),Z3935,Z895⟩,⟨Z1235,(R u57 Z2929 57),Z4016,Z1235⟩⟩,⟨⟨(R u71 Z321 71),Z1537,Z3432,(R Z4138 u106 106)⟩,⟨Z682,(R u101 Z1901 101),Z3776,Z682⟩,⟨(R Z996 u52 52),(R Z2563 u52 52),(R (R Z3954 u76 76) u114 114),(R Z996 u52 52)⟩,⟨(R u121 Z1280 121),(R u57 Z3116 57),Z4037,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z424 65),Z1566,Z3515,(R Z4157 u114 114)⟩,⟨(R u71 Z748 71),(R Z2034 u36 36),Z3841,(R u71 Z748 71)⟩,⟨Z1106,Z2758,(R Z3975 u115 115),Z1106⟩,⟨Z1364,(R u64 Z3174 64),(R Z4059 u114 114),Z1364⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1494,(R u64 Z3278 64),(R Z4089 u112 112)⟩,⟨Z496,Z1606,Z3616,Z496⟩,⟨Z864,(R u101 Z2317 101),Z3919,Z864⟩,⟨(R u71 Z1175 71),(R u57 Z2915 57),Z4000,(R u71 Z1175 71)⟩⟩,⟨⟨Z247,Z1517,Z3351,(R Z4120 u114 114)⟩,⟨Z631,(R u101 (R u65 Z1704 65) 101),Z3712,Z631⟩,⟨(R (R Z916 u84 84) u114 114),Z2382,(R Z3939 u76 76),(R (R Z916 u84 84) u114 114)⟩,⟨(R u57 Z1245 57),(R u57 Z2952 57),Z4021,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1541,Z3439,(R (R Z4142 u107 107) u115 115)⟩,⟨Z702,(R u37 Z1914 37),Z3784,Z702⟩,⟨Z1041,(R Z2615 u52 52),(R Z3959 u76 76),Z1041⟩,⟨Z1311,(R u57 Z3124 57),(R Z4043 u112 112),Z1311⟩⟩,⟨⟨Z450,Z1581,Z3564,(R Z4163 u120 120)⟩,⟨Z769,(R (R Z2112 u106 106) u107 107),Z3868,Z769⟩,⟨Z1115,Z2766,(R Z3980 u84 84),Z1115⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z3206 u122 122) u128 128),Z4064,(R (R Z1390 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1400,Z3231,(R Z4071 u107 107)⟩,⟨Z455,Z1586,Z3572,Z455⟩,⟨Z777,(R Z2143 u44 44),(R Z3896 u76 76),Z777⟩,⟨(R u7 Z1137 7),Z2788,(R Z3986 u84 84),(R u7 Z1137 7)⟩⟩,⟨⟨Z88,Z1499,Z3319,(R Z4095 u120 120)⟩,⟨(R (R Z541 u76 76) u107 107),Z1640,Z3645,(R (R Z541 u76 76) u107 107)⟩,⟨Z876,Z2340,(R Z3925 u112 112),Z876⟩,⟨Z1194,(R u57 Z2921 57),(R Z4008 u106 106),Z1194⟩⟩,⟨⟨Z285,Z1529,Z3384,Z4130⟩,⟨(R Z651 u69 69),(R Z1788 u36 36),Z3722,(R Z651 u69 69)⟩,⟨Z926,(R Z2457 u44 44),(R Z3944 u76 76),Z926⟩,⟨(R u121 Z1265 121),(R u57 Z3010 57),(R Z4028 u114 114),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1546,Z3456,(R (R Z4148 u112 112) u115 115)⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1962 7) 37),Z3801,(R u71 Z733 71)⟩,⟨(R Z1075 u69 69),(R u101 Z2729 101),Z3964,(R Z1075 u69 69)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z3142 121),Z4049,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1408,(R (R Z3260 u123 123) u128 128),(R Z4075 u120 120)⟩,⟨Z472,Z1591,Z3579,Z472⟩,⟨Z811,(R Z2195 u44 44),Z3904,Z811⟩,⟨(R u7 Z1149 7),Z2811,(R (R Z3992 u84 84) u112 112),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1503,Z3327,Z4101⟩,⟨(R Z572 u44 44),(R Z1656 u128 128),Z3665,(R Z572 u44 44)⟩,⟨Z881,Z2353,(R Z3930 u115 115),Z881⟩,⟨Z1210,(R u57 Z2926 57),(R Z4012 u115 115),Z1210⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1534,Z3390,(R (R Z4134 u106 106) u114 114)⟩,⟨Z678,(R u101 Z1892 101),Z3760,Z678⟩,⟨Z973,(R u57 Z2503 57),(R (R Z3951 u76 76) u106 106),Z973⟩,⟨(R u121 Z1274 121),(R u57 Z3015 57),Z4033,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z418 65),Z1555,Z3509,(R (R Z4153 u114 114) u115 115)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1999 71) 101),Z3830,(R u71 Z742 71)⟩,⟨Z1100,(R u101 Z2742 101),(R Z3972 u107 107),Z1100⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z3150 121),(R Z4056 u106 106),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1487,(R u64 Z3272 64),(R Z4086 u106 106)⟩,⟨(R (R Z492 u76 76) u106 106),Z1597,Z3610,(R (R Z492 u76 76) u106 106)⟩,⟨(R u65 Z847 65),(R u101 Z2310 101),Z3910,(R u65 Z847 65)⟩,⟨(R u71 Z1171 71),(R u64 Z2861 64),(R Z3997 u84 84),(R u71 Z1171 71)⟩⟩,⟨⟨Z158,Z1509,Z3335,(R Z4116 u107 107)⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1677 1) 37),Z3707,(R Z621 u5 5)⟩,⟨Z907,(R (R Z2377 u106 106) u112 112),Z3936,Z907⟩,⟨(R u57 Z1239 57),(R u121 Z2941 121),Z4017,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1538,Z3433,(R Z4139 u106 106)⟩,⟨Z685,(R u101 (R Z1904 u69 69) 101),Z3780,Z685⟩,⟨Z1025,(R Z2564 u52 52),(R (R Z3955 u76 76) u115 115),Z1025⟩,⟨Z1288,(R u57 Z3117 57),Z4040,Z1288⟩⟩,⟨⟨(R u65 Z427 65),Z1577,Z3530,(R (R Z4158 u115 115) u120 120)⟩,⟨(R u71 Z749 71),(R u57 Z2067 57),Z3854,(R u71 Z749 71)⟩,⟨Z1107,Z2760,(R Z3976 u120 120),Z1107⟩,⟨Z1365,Z3183,(R Z4060 u115 115),Z1365⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1495,(R u64 Z3279 64),(R Z4090 u112 112)⟩,⟨Z497,(R u64 Z1610 64),Z3620,Z497⟩,⟨Z865,Z2329,Z3920,Z865⟩,⟨Z1182,(R u57 Z2916 57),Z4001,Z1182⟩⟩,⟨⟨Z261,Z1518,Z3352,(R Z4124 u120 120)⟩,⟨Z635,Z1729,Z3713,Z635⟩,⟨Z917,Z2388,(R (R Z3940 u76 76) u84 84),Z917⟩,⟨(R u57 Z1248 57),(R u57 Z2953 57),Z4024,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z335 7),Z1542,Z3443,(R (R Z4143 u107 107) u120 120)⟩,⟨Z704,(R u101 Z1939 101),Z3786,Z704⟩,⟨Z1051,(R Z2616 u52 52),(R Z3960 u84 84),Z1051⟩,⟨Z1312,(R u121 Z3132 121),(R Z4044 u114 114),Z1312⟩⟩,⟨⟨Z451,Z1582,Z3566,(R Z4164 u120 120)⟩,⟨Z770,Z2126,Z3875,Z770⟩,⟨Z1123,Z2768,(R Z3981 u84 84),Z1123⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z3207 u122 122) u128 128),Z4065,(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
