import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2462742 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128457) (lf 7315497029) (lf 139104396091621)) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 990910679573217476) (lf 958547)) (node (node (lf 18143619768341) (lf 10469629980) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311917) (lf 8265136760400524181660) (lf 69827243663455)) (node (node (lf 12819095703) (lf 13423370312) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 13208364209366475784230) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 778319) (lf 62129856929895)) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (lf 131953275011216) (lf 5973286937) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 1695784) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592315) (lf 123710025179297) (lf 1729453183866896448)) (node (node (lf 123156108132496) (lf 17047249022) (lf 123156108132496) (lf 123156108132496)) (lf 6912811079) (lf 62129454227529) (lf 3522857))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 123709085524113) (lf 140203907735727)) (node (node (lf 82814444134824463330082835) (lf 15435874311) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548437) (lf 14967070931) (lf 8389615723)) (node (node (lf 85837127663781805736280084) (lf 15033794604) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 15369789603) (lf 3522821)) (node (node (lf 24741763391523) (lf 15435874383) (lf 24741763391523) (lf 24741763391523)) (lf 119311039013063) (lf 7449960547) (lf 3506487))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (lf 11879702699) (lf 51132995625029) (lf 111225898279995991999184944)) (node (node (lf 10537312389) (lf 647192) (lf 10537312389) (lf 10537312389)) (lf 138001394393243) (lf 139103322218715) (lf 2072701)) (node (node (lf 2214846487) (lf 131953878499386) (lf 2214846487) (lf 2214846487)) (lf 11806492703664571285536) (lf 107598678076773038304034852) (lf 3391763)) (node (node (lf 56627600613411) (lf 16107962480) (lf 56627600613411) (lf 56627600613411)) (lf 12175328519692063703106) (lf 68726792478765) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 14832771277) (lf 139104396091565)) (node (node (lf 1302663) (lf 3473791) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 990910679573102740) (lf 1007667)) (node (node (lf 18143619751945) (lf 125354795368476) (lf 18143619751945) (lf 18143619751945)) (lf 12685107373) (lf 69825364451359) (lf 14093889002893577273406)) (node (node (lf 18144022470681) (lf 14228676692) (lf 18144022470681) (lf 18144022470681)) (lf 117111747322053) (lf 9076870068535266394278) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 1827023) (lf 62129856897071)) (node (node (lf 14026940557) (lf 1105987) (lf 14026940557) (lf 14026940557)) (lf 417811) (lf 14564368585) (lf 8389566565)) (node (node (lf 120409073885339) (lf 15435874344) (lf 120409073885339) (lf 120409073885339)) (lf 4362592287) (lf 1013431976714764448) (lf 3227907)) (node (node (lf 6644097059) (lf 15034024008) (lf 6644097059) (lf 6644097059)) (lf 1035941177349128326) (lf 132506789404901) (lf 3375405))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486540) (lf 1728595) (lf 8855513644349823500462)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228276263) (lf 16846119067) (lf 8523833435)) (node (node (lf 88521223397525) (lf 138550008840236) (lf 88521223397525) (lf 88521223397525)) (lf 139650795946142) (lf 8634112179769926238370) (lf 3227913)) (node (node (lf 55528088969221) (lf 16912449615) (lf 55528088969221) (lf 55528088969221)) (lf 8560262142083443769540) (lf 16040960235) (lf 3440955))) (node (node (node (lf 9887797121270329483268) (lf 3539315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 102762974726248130400632852) (lf 111225898279994892218925104)) (node (node (lf 954848892909928580) (lf 15301640216) (lf 954848892909928580) (lf 954848892909928580)) (lf 9224227824150620029082) (lf 139103053766813) (lf 114852675792889672658419772)) (node (node (lf 4228112411) (lf 1597504) (lf 4228112411) (lf 4228112411)) (lf 680003) (lf 128108474179749) (lf 3408153)) (node (node (lf 6912532515) (lf 131956697071716) (lf 6912532515) (lf 6912532515)) (lf 1925325) (lf 68727060930637) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 13758931085) (lf 130307497500845)) (node (node (lf 1695919) (lf 1105944) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 1540282755513466950) (lf 13651140117477859147826)) (node (node (lf 10330573011789929414664) (lf 139648446742556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139100906021037) (lf 123710025195679) (lf 1148555360443678910)) (node (node (lf 35736342732825) (lf 15302418532) (lf 35736342732825) (lf 35736342732825)) (lf 125907571875973) (lf 9076870067985174806694) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 62127843418129) (lf 69826438291503)) (node (node (lf 11879587985) (lf 1105999) (lf 11879587985) (lf 11879587985)) (lf 1466515) (lf 6376104027) (lf 2023655)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (lf 4228341791) (lf 1859683) (lf 3326211)) (node (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 44535120437257) (lf 15638257865) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 745555) (lf 62129856946281)) (node (node (lf 46731190509587) (lf 10469212184) (lf 46731190509587) (lf 46731190509587)) (lf 170428463464470) (lf 51133398294557) (lf 16980599003)) (node (node (lf 121506572181645) (lf 13087752250) (lf 121506572181645) (lf 121506572181645)) (lf 70922862583857) (lf 55531981545509) (lf 3162383)) (node (node (lf 125905692565667) (lf 15034122324) (lf 125905692565667) (lf 125905692565667)) (lf 8560262142083443769480) (lf 16040943787) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 119311307530437) (lf 132507057856721)) (node (node (lf 1677910035) (lf 17046683672) (lf 1677910035) (lf 1677910035)) (lf 1548349) (lf 139103322218701) (lf 114852675792886373586534460)) (node (node (lf 6375858207) (lf 14227767360) (lf 6375858207) (lf 6375858207)) (lf 1728707) (lf 1062975421309026468) (lf 3522841)) (node (node (lf 95668720124038) (lf 138553901154406) (lf 95668720124038) (lf 95668720124038)) (lf 1925315) (lf 59930162339885) (lf 3490121)))) (node (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 5435957261) (lf 1105960) (lf 5435957261) (lf 5435957261)) (lf 132503030833297) (lf 1540282755110715414) (lf 2023603)) (node (node (lf 32437673631771) (lf 548904) (lf 32437673631771) (lf 32437673631771)) (lf 16980091037) (lf 123710025212121) (lf 70927023841393)) (node (node (lf 10625612834976808796176) (lf 16107724912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8412634141899923931268) (lf 57731273498665) (lf 3408169))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 1204243) (lf 1835015) (lf 1204243) (lf 1204243)) (lf 1466533) (lf 14967087323) (lf 1908953)) (node (node (lf 33537319477269) (lf 109962706092076) (lf 33537319477269) (lf 33537319477269)) (lf 8523341871) (lf 7181492323) (lf 3449251)) (node (node (lf 15235080355) (lf 1835087) (lf 15235080355) (lf 15235080355)) (lf 99135754527523827993837576) (lf 1080992019110461640) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468971) (lf 14295916691) (lf 62129856716849)) (node (node (lf 46731190509573) (lf 524312) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124558541550665770) (lf 68725718491165) (lf 17114816699)) (node (node (lf 8117414155484147122316) (lf 116560715481146) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11806492703664705601584) (lf 107598678076773038304280612) (lf 3293455)) (node (node (lf 15369281669) (lf 138552693194836) (lf 15369281669) (lf 15369281669)) (lf 745549) (lf 62129722712165) (lf 3473729))) (node (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (lf 35737416622125) (lf 121510599237829) (lf 1085498367650955440)) (node (node (lf 188435) (lf 10469507100) (lf 188435) (lf 188435)) (lf 33539064438813) (lf 121510330736797) (lf 139104999932092)) (node (node (lf 12819112095) (lf 16107044928) (lf 12819112095) (lf 12819112095)) (lf 55530505183301) (lf 13208364209916567371846) (lf 3326235)) (node (node (lf 57727112241189) (lf 139654889193596) (lf 57727112241189) (lf 57727112241189)) (lf 5436448837) (lf 132507057873069) (lf 3244363))))) (node (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 5167947789) (lf 132507057823949)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 990910679573217428) (lf 958515)) (node (node (lf 13745439023113) (lf 13892812828) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311901) (lf 1826911) (lf 69826438225983)) (node (node (lf 14966841503) (lf 1695811) (lf 14966841503) (lf 14966841503)) (lf 46734412128261) (lf 131407277777123) (lf 3522847))) (node (node (node (lf 78582687194285503361908741) (lf 3211615) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 909391) (lf 69826572574827)) (node (node (lf 82209907429036952849055752) (lf 524295) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 48933972287513) (lf 1859763)) (node (node (lf 10404369013426501156891) (lf 14227767336) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738356244511) (lf 123709890961617) (lf 3162371)) (node (node (lf 1335331) (lf 13422420040) (lf 1335331) (lf 1335331)) (lf 98531217785703672605851654) (lf 62129454227497) (lf 3195179))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 132505178546321) (lf 140203773485287)) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (lf 1351829) (lf 16846151899) (lf 8389615707)) (node (node (lf 85837127663781805736280076) (lf 125355869110316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015844126878) (lf 15772475619) (lf 3547567)) (node (node (lf 55528088969251) (lf 15436734566) (lf 55528088969251) (lf 55528088969251)) (lf 128107132035269) (lf 7449960491) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3424627) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 51132995510293) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 1695768) (lf 117108525670533) (lf 117108525670533)) (lf 105015911211163) (lf 123709890977949) (lf 68727731888189)) (node (node (lf 4228128799) (lf 138550948364346) (lf 4228128799) (lf 4228128799)) (lf 1597507) (lf 130307766132963) (lf 3424531)) (node (node (lf 3154452519) (lf 16913268860) (lf 3154452519) (lf 3154452519)) (lf 1695949) (lf 68727060930661) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 15906513101) (lf 132507057627309)) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 6376071191) (lf 811091)) (node (node (lf 48930482233353) (lf 126454307012636) (lf 48930482233353) (lf 48930482233353)) (lf 12685107357) (lf 8523603999) (lf 14093889002892771967038)) (node (node (lf 35736342749213) (lf 1835075) (lf 35736342749213) (lf 35736342749213)) (lf 125907840344261) (lf 8781695141208057757862) (lf 3326241))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (lf 837765199746654370) (lf 1958095) (lf 69826572574767)) (node (node (lf 10805715081) (lf 1597575) (lf 10805715081) (lf 10805715081)) (lf 3959840787) (lf 15101272265) (lf 8389566549)) (node (node (lf 120409073868947) (lf 16107044904) (lf 120409073868947) (lf 120409073868947)) (lf 8523358271) (lf 1013431976714698912) (lf 3252619)) (node (node (lf 6644129827) (lf 125357748158536) (lf 6644129827) (lf 6644129827)) (lf 1646665) (lf 15638257893) (lf 3391789))) (node (node (node (lf 40133852209157) (lf 3244399) (lf 40133852209157) (lf 40133852209157)) (lf 8707709974640019669132) (lf 696403) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 4228177943) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 88521223397517) (lf 139649520484396) (lf 88521223397517) (lf 88521223397517)) (lf 35738356260897) (lf 1876069) (lf 3326217)) (node (node (lf 55528357404677) (lf 16913129596) (lf 55528357404677) (lf 55528357404677)) (lf 7969930299079227113608) (lf 16846266603) (lf 3277117))) (node (node (node (lf 9887797121271134814221) (lf 3252619) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12819226795) (lf 102762974708232082422267924) (lf 132507192107241)) (node (node (lf 1237015) (lf 15435874328) (lf 1237015) (lf 1237015)) (lf 9224227824150619963546) (lf 123709890928845) (lf 114852675792889672658288700)) (node (node (lf 6375596059) (lf 13422362688) (lf 6375596059) (lf 6375596059)) (lf 811075) (lf 1062977070778040516) (lf 3424537)) (node (node (lf 6912598055) (lf 138553766936676) (lf 6912598055) (lf 6912598055)) (lf 1794255) (lf 68727060930605) (lf 3408201)))) (node (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (lf 58827026571307) (lf 15906611405) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 10469212167) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494582086001678942224) (lf 1540282755513466902) (lf 2056439)) (node (node (lf 10330573015638421454856) (lf 11543085096) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 139100906021021) (lf 140202833862815) (lf 1148555360443547838)) (node (node (lf 35736342732817) (lf 15435874371) (lf 35736342732817) (lf 35736342732817)) (lf 125908377247941) (lf 1908841) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238059478307651620) (lf 62127843385361) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 6241869851) (lf 17114783975)) (node (node (lf 18143888236565) (lf 11543248940) (lf 18143888236565) (lf 18143888236565)) (lf 8523341883) (lf 6913040483) (lf 3350935)) (node (node (lf 15235063971) (lf 139651399532616) (lf 15235063971) (lf 15235063971)) (lf 48933703852041) (lf 16175145189) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 679955) (lf 70926084202605)) (node (node (lf 15944596496389) (lf 327704) (lf 15944596496389) (lf 15944596496389)) (lf 170427658059798) (lf 68725718605853) (lf 16980598971)) (node (node (lf 6936696433977169445004) (lf 109963645616186) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 70922862583841) (lf 59930430971973) (lf 3211535)) (node (node (lf 15369281699) (lf 125358553464916) (lf 15369281699) (lf 15369281699)) (lf 8560262142083443753096) (lf 15772442795) (lf 3375425))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 119311307530389) (lf 1085498367919587536)) (node (node (lf 2080579607) (lf 10469310492) (lf 2080579607) (lf 2080579607)) (lf 35738222026797) (lf 123709890863261) (lf 139104127525053)) (node (node (lf 86441664369572614550798358) (lf 1835072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1859779) (lf 1062977070777794724) (lf 3195163)) (node (node (lf 126455515504774) (lf 139653412798566) (lf 126455515504774) (lf 126455515504774)) (lf 1925339) (lf 68726792233005) (lf 3539273)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609451) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 2214731785) (lf 11543085063) (lf 2214731785) (lf 2214731785)) (lf 97318457409680) (lf 1777753) (lf 2056419)) (node (node (lf 32437539397651) (lf 1597480) (lf 32437539397651) (lf 32437539397651)) (lf 139100905906333) (lf 123710025212113) (lf 70927023841345)) (node (node (lf 123705863954589) (lf 16912449603) (lf 123705863954589) (lf 123705863954589)) (lf 8412670170696942895236) (lf 62129454243913) (lf 3424553))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 1543675923) (lf 1835143) (lf 1543675923) (lf 1543675923)) (lf 1466517) (lf 14832853203) (lf 16510681304)) (node (node (lf 51129505521685) (lf 11543371820) (lf 51129505521685) (lf 51129505521685)) (lf 8523341855) (lf 6913024035) (lf 3482023)) (node (node (lf 15235113123) (lf 1835215) (lf 15235113123) (lf 15235113123)) (lf 99135754527527676485877768) (lf 1925227) (lf 3408183))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (lf 4228243495) (lf 14698569875) (lf 70926084186193)) (node (node (lf 10537312403) (lf 548888) (lf 10537312403) (lf 10537312403)) (lf 94905178124558541550665754) (lf 12839352759550854397980) (lf 16846250171)) (node (node (lf 8117414157133615890572) (lf 15033909306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11806492703664705601568) (lf 107598382910851810972958756) (lf 3326223)) (node (node (lf 1026915284114751620) (lf 139652204838996) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 745551) (lf 68727060930667) (lf 3506497))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 121510599237781) (lf 1085497268139327664)) (node (node (lf 253975) (lf 10469531676) (lf 253975) (lf 253975)) (lf 68723570860077) (lf 139103053717661) (lf 1139548160517701820)) (node (node (lf 14966595743) (lf 16912449600) (lf 14966595743) (lf 14966595743)) (lf 55531042054213) (lf 13208364209916567371814) (lf 3375389)) (node (lf 26940786663433) (lf 6241787981) (lf 139104127639781) (lf 3260747))))) (node (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 7315496973) (lf 132507057823917)) (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 972894631594852500) (lf 1007715)) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (lf 68723570745373) (lf 8523604059) (lf 14093889002893577404510)) (node (node (lf 8191210140627843104918) (lf 1597519) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042021381) (lf 131407143526567) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (lf 129204227498147) (lf 1712335) (lf 62129856929839)) (node (node (lf 10805715085) (lf 1105984) (lf 10805715085) (lf 10805715085)) (lf 483379) (lf 123709622493385) (lf 1728691)) (node (node (lf 102815008792731) (lf 1835048) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956091) (lf 1013431976714764496) (lf 3187075)) (node (node (lf 2617548835) (lf 13893173320) (lf 2617548835) (lf 2617548835)) (lf 927851487757353094) (lf 57731139051561) (lf 3309867))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (lf 6936768500368374268044) (lf 132506252353681) (lf 140203773485231)) (node (node (lf 12013707411) (lf 16107044871) (lf 12013707411) (lf 12013707411)) (lf 12684927125) (lf 14967070875) (lf 8389615675)) (node (node (lf 85837127663780156267462668) (lf 126455380754476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139650796044462) (lf 15504007331) (lf 3383707)) (node (node (lf 24741763391493) (lf 16107044943) (lf 24741763391493) (lf 24741763391493)) (lf 128107668971721) (lf 7181459499) (lf 3359035))) (node (node (node (lf 24740957888517) (lf 3473779) (lf 24740957888517) (lf 24740957888517)) (lf 12819243183) (lf 102762974726248130400632900) (lf 111225898279995991998988336)) (node (node (lf 14295474325) (lf 14227767320) (lf 14295474325) (lf 14295474325)) (lf 7010609527555859234970) (lf 139103053766869) (lf 68726792364093)) (node (node (lf 6375612447) (lf 139650460008506) (lf 6375612447) (lf 6375612447)) (lf 565315) (lf 130307766132933) (lf 3490067)) (node (node (lf 56628003282983) (lf 17047486590) (lf 56628003282983) (lf 56628003282983)) (lf 1679555) (lf 62129722662989) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 14832738501) (lf 139104127590605)) (node (node (lf 1433759) (lf 3342721) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 6376022087) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 131951865233436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980091067) (lf 12913288357382577569822) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 1835203) (lf 35736342749209) (lf 35736342749209)) (lf 125908377215173) (lf 9076843046387410583718) (lf 3457315))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 1712209) (lf 69826438324327)) (node (node (lf 11879456905) (lf 13422362631) (lf 11879456905) (lf 11879456905)) (lf 1532083) (lf 123159866671304) (lf 7852564565)) (node (node (lf 981871590655615122) (lf 16912449576) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 87650737709102135901454371) (lf 126457259802696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 40136939708425) (lf 128108608659657) (lf 3440941))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488437388) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 15944596496403) (lf 17046683655) (lf 15944596496403) (lf 15944596496403)) (lf 1396149972701069334) (lf 1810525) (lf 17114833147)) (node (node (lf 121506572230805) (lf 12482773050) (lf 121506572230805) (lf 121506572230805)) (lf 70922862583869) (lf 59930430972003) (lf 3178765)) (node (node (lf 10773348923200854310916) (lf 17046683727) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8560226109437932765320) (lf 15906726059) (lf 3326269))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 102762974726246480931749908) (lf 132507192107217)) (node (node (lf 17044108140563) (lf 16107044888) (lf 17044108140563) (lf 17044108140563)) (lf 9224218816401005428890) (lf 139103322218709) (lf 114852675792889672121417788)) (node (node (lf 4228112407) (lf 647232) (lf 4228112407) (lf 4228112407)) (lf 1614019) (lf 1062977070778040484) (lf 3473689)) (node (node (lf 88859811084653856798556166) (lf 139653278580836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1925327) (lf 68726792429645) (lf 3424585)))) (node (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438613270563) (lf 14832738445) (lf 9298240007368016167116)) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (lf 91882494649641645491191824) (lf 1540279456575832086) (lf 2023651)) (node (node (lf 10330573015638421438472) (lf 12482723880) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12684992669) (lf 1008928926708908190) (lf 1148555359906676926)) (node (node (lf 35736342700049) (lf 15436636262) (lf 35736342700049) (lf 35736342700049)) (lf 125908377182341) (lf 62129454243941) (lf 3309863))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (lf 90673421238059478307651596) (lf 12396576851988690042896) (lf 110621361578709332567638062)) (node (node (lf 14027202705) (lf 14227767303) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 6376087635) (lf 2023657)) (node (node (lf 51129237069845) (lf 11543273516) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705583) (lf 7181475939) (lf 3391749)) (node (node (lf 11476983971) (lf 14227767375) (lf 11476983971) (lf 11476983971)) (lf 99135754527527676485877828) (lf 15638241481) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 6107586579) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 11543085080) (lf 46731190542357) (lf 46731190542357)) (lf 170428463366166) (lf 68725718556749) (lf 17114816747)) (node (node (lf 8117414157133615939732) (lf 12482895930) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221944865) (lf 59930162274341) (lf 3244303)) (node (node (lf 11611185285) (lf 126458065109076) (lf 11611185285) (lf 11611185285)) (lf 647245) (lf 9224444023324234498218) (lf 3408193))) (node (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 121510330785941) (lf 1085498367919587504)) (node (node (lf 2080579607) (lf 94568469331996) (lf 2080579607) (lf 2080579607)) (lf 35738222026781) (lf 139103322218653) (lf 139105000063196)) (node (node (lf 10805829787) (lf 15301640256) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 1892455) (lf 3244315)) (node (node (lf 26940786663461) (lf 138554572243056) (lf 26940786663461) (lf 26940786663461)) (lf 1053962173398220994) (lf 132507057873125) (lf 3162443)))) (node (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318601250) (lf 663631) (lf 9298240007367613317292)) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (lf 131953275027628) (lf 5973385289) (lf 2056403)) (node (node (lf 50031738724379) (lf 13422362664) (lf 50031738724379) (lf 50031738724379)) (lf 1135011022429847708) (lf 123710025212065) (lf 70927023743041)) (node (node (lf 123705863938193) (lf 16913031292) (lf 123705863938193) (lf 123705863938193)) (lf 8412670172895966150788) (lf 62129454243881) (lf 3457321))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (lf 95119232770189) (lf 132505178579089) (lf 140203907735783)) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (lf 12685041813) (lf 16846135515) (lf 2056315)) (node (node (lf 51129505521677) (lf 13892943916) (lf 51129505521677) (lf 51129505521677)) (lf 96114251527134608856825886) (lf 15504023779) (lf 3490053)) (node (node (lf 8338730055520019054755) (lf 15301640271) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 99135754527527676485861384) (lf 7449976939) (lf 3424567))) (node (node (node (lf 109960357789828) (lf 3539313) (lf 109960357789828) (lf 109960357789828)) (lf 7449468967) (lf 981901281160872082) (lf 70926084186161)) (node (node (lf 117108525670547) (lf 1597464) (lf 117108525670547) (lf 117108525670547)) (lf 94905178115550791936065562) (lf 12839492372788972978204) (lf 16846119099)) (node (node (lf 1302559) (lf 125356808634426) (lf 1302559) (lf 1302559)) (lf 96718788228421268288176160) (lf 107598678058756990325784612) (lf 3490065)) (node (node (lf 1368103) (lf 15302656100) (lf 1368103) (lf 1368103)) (lf 876623) (lf 68726792478821) (lf 3522881))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (lf 62125695688745) (lf 119311307415701) (lf 1007733)) (node (node (lf 10134634630) (lf 13087506460) (lf 10134634630) (lf 10134634630)) (lf 68723570860061) (lf 139103053652125) (lf 139104060407996)) (node (node (lf 12819095707) (lf 17046683712) (lf 12819095707) (lf 12819095707)) (lf 46734143692805) (lf 13208337187768711561254) (lf 3391773)) (node (lf 26940786647049) (lf 5436448781) (lf 130307900350637) (lf 3342667))))) (node (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (lf 89464347790445215167578120) (lf 14027432133) (lf 139104396091597)) (node (node (lf 1695889) (lf 3441023) (lf 1695889) (lf 1695889)) (lf 35737416605713) (lf 990909030104334484) (lf 1007699)) (node (node (lf 48930482233367) (lf 15033663516) (lf 48930482233367) (lf 48930482233367)) (lf 11658900734477227884572) (lf 6376087583) (lf 14093889002893577404478)) (node (node (lf 1318945) (lf 14227767363) (lf 1318945) (lf 1318945)) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 1695943) (lf 69826572574823)) (node (node (lf 11879456909) (lf 1597447) (lf 11879456909) (lf 11879456909)) (lf 417827) (lf 15101272277) (lf 1126035161941164210)) (node (node (lf 102814874558611) (lf 15301640232) (lf 102814874558611) (lf 102814874558611)) (lf 4362592303) (lf 8302034753247350751392) (lf 3195139)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (lf 8486430125394151096454) (lf 62129453998121) (lf 3326251))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 8855378520966094717072) (lf 140203773452463)) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (lf 103366039732372) (lf 14698569883) (lf 8523833451)) (node (node (lf 85837127663781805736230924) (lf 131952938975276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139650796044446) (lf 15772442787) (lf 3178761)) (node (node (lf 55528357437477) (lf 16107823216) (lf 55528357437477) (lf 55528357437477)) (lf 128107668906121) (lf 109412288176133265261609002) (lf 3391803))) (node (node (node (lf 9887797112474236461060) (lf 3506547) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 102762089264516544363790356) (lf 111225898279995991730552880)) (node (node (lf 14295408773) (lf 1835032) (lf 14295408773) (lf 14295408773)) (lf 9224227824150620029098) (lf 121510733455517) (lf 114852675792889672658419804)) (node (node (lf 2080595991) (lf 548928) (lf 2080595991) (lf 2080595991)) (lf 581699) (lf 130307766132901) (lf 3375385)) (node (node (lf 6912548903) (lf 126459138850916) (lf 6912548903) (lf 6912548903)) (lf 1794253) (lf 62129722662957) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1695903) (lf 196615) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 6375923735) (lf 679987)) (node (node (lf 10330573015638421454868) (lf 138548935098396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103916399599773) (lf 140202833862875) (lf 1148555360443678942)) (node (node (lf 18143888220177) (lf 15301640259) (lf 18143888220177) (lf 18143888220177)) (lf 117111478853765) (lf 9076870068535266164902) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 14026940553) (lf 13422878792) (lf 14026940553) (lf 14026940553)) (lf 1466531) (lf 1794139) (lf 2089207)) (node (node (lf 981886983952621714) (lf 17046683688) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341807) (lf 1013430876934635680) (lf 3293443)) (node (node (lf 11208532131) (lf 131954818023496) (lf 11208532131) (lf 11208532131)) (lf 44535120453641) (lf 16175145191) (lf 3457325))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 5704933395) (lf 1974385)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 170428463464486) (lf 68725718605909) (lf 16980599019)) (node (node (lf 88521223348365) (lf 12482797626) (lf 88521223348365) (lf 88521223348365)) (lf 35738356162593) (lf 59930162520133) (lf 3195149)) (node (node (lf 11611185315) (lf 17047347326) (lf 11611185315) (lf 11611185315)) (lf 8560262138234951729288) (lf 16040943843) (lf 3277119))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 102762974726248130400518164) (lf 132507192074449)) (node (node (lf 1677910035) (lf 16912449560) (lf 1677910035) (lf 1677910035)) (lf 9224227823600260169882) (lf 123709890928797) (lf 114852565098911132447113276)) (node (node (lf 6375596055) (lf 1695808) (lf 6375596055) (lf 6375596055)) (lf 1630403) (lf 1044961022799544484) (lf 3490073)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 1794243) (lf 68726792429613) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (lf 58827831877675) (lf 15906480269) (lf 9298240007368016167084)) (node (node (lf 1140957193) (lf 327687) (lf 1140957193) (lf 1140957193)) (lf 132503030849709) (lf 1540282755513368598) (lf 2023635)) (node (node (lf 1269787) (lf 524328) (lf 1269787) (lf 1269787)) (lf 16980091053) (lf 1144036915530023070) (lf 1148553160883421374)) (node (node (lf 10625473221738958618640) (lf 16107044931) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 7822338331541218279556) (lf 57731273498697) (lf 3375401))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (lf 90673421238059478307602444) (lf 12396716465226540220432) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548467) (lf 6376087579) (lf 2023641)) (node (node (lf 18143888187405) (lf 13087637548) (lf 18143888187405) (lf 18143888187405)) (lf 69823216705567) (lf 6778806307) (lf 3416479)) (node (node (lf 12013854883) (lf 14228774996) (lf 12013854883) (lf 12013854883)) (lf 99135164195684672269221896) (lf 16175145161) (lf 3326257))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243499) (lf 14698586323) (lf 62129856913457)) (node (node (lf 46730922074117) (lf 12482723864) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 68725718556701) (lf 17114816731)) (node (node (lf 8117414157133615939724) (lf 13893058618) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11806208975238779502624) (lf 107598678076773038304280644) (lf 3260687)) (node (node (lf 15369347237) (lf 131955623329876) (lf 15369347237) (lf 15369347237)) (lf 630851) (lf 1941613) (lf 3440961))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189365801) (lf 117112149942421) (lf 1085498367919390896)) (node (node (lf 204823) (lf 102265050841116) (lf 204823) (lf 204823)) (lf 68723839311931) (lf 139103053717709) (lf 139105000063164)) (node (node (lf 10805829783) (lf 15435874368) (lf 10805829783) (lf 10805829783)) (lf 46734412161093) (lf 57731273482311) (lf 3277083)) (node (node (lf 22542605918217) (lf 139654083887216) (lf 22542605918217) (lf 22542605918217)) (lf 1679437) (lf 139104396091627) (lf 3195211)))) (node (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (lf 96218878664867) (lf 647239) (lf 1957999)) (node (node (lf 3288604689) (lf 12482723847) (lf 3288604689) (lf 3288604689)) (lf 131953275027600) (lf 5973385241) (lf 2056371)) (node (node (lf 50031738707987) (lf 647208) (lf 50031738707987) (lf 50031738707987)) (lf 1564735) (lf 123710025179345) (lf 70926889525313)) (node (node (lf 88521290514576) (lf 17046683715) (lf 88521290514576) (lf 88521290514576)) (lf 1630279) (lf 57731273269289) (lf 3506473))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 130303739125925) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 1548453) (lf 14832853147) (lf 8523849851)) (node (node (lf 51129237020685) (lf 116559775957036) (lf 51129237020685) (lf 51129237020685)) (lf 140200551866543) (lf 15772459235) (lf 3514795)) (node (node (lf 1351717) (lf 15302516836) (lf 1351717) (lf 1351717)) (lf 114912455614661) (lf 7315742763) (lf 3473719))) (node (node (node (lf 109960827576454) (lf 3359091) (lf 109960827576454) (lf 109960827576454)) (lf 7449600047) (lf 1744981) (lf 111225898279995991999184976)) (node (node (lf 14295408787) (lf 13422362648) (lf 14295408787) (lf 14295408787)) (lf 94905178124557991190806554) (lf 123709890978005) (lf 9372081034554964132026)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (lf 11806492703664705503264) (lf 107598678076771388835266596) (lf 3358995)) (node (node (lf 2751782947) (lf 15436873830) (lf 2751782947) (lf 2751782947)) (lf 876635) (lf 59930565189677) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3539325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 121510330671253) (lf 958563)) (node (node (lf 10604437638) (lf 109961632350236) (lf 10604437638) (lf 10604437638)) (lf 35738221912093) (lf 9298167940976811344076) (lf 2089087)) (node (node (lf 14966579355) (lf 13422362691) (lf 14966579355) (lf 14966579355)) (lf 55530236715013) (lf 13208364209916567142438) (lf 3440925)) (node (lf 57727112224777) (lf 6241755205) (lf 139104127639725) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2462742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c35d89b112a603dc354832105a226ac3dc85b30e8a26bc3e9871f06b1291e520893905e2237c48e828114222a8418f83210656254c4d9830d0d5e1b6438889b10d76187c3548593135616ac2d989ad135e291c38f88430fba0d82550c2810d062a5e1ab8a958fa62a463a287b914652a2635084710add29061788317062a0c2454a89530642237c48e8a1111fe06444d886a913561ef452089a88f7b1a0c34b86bb0b6603dc4d782d1051a1ef450f835694831aa44d589a51302120c242840d148217f429f856d0d6a16cc35389af140e1c7c44089b281d70ac406f845912d6237c48e8a89058e0bc454889b10d5226ac55380eb12720c244a98321152e1d143e9835706b60a3438d8aa095531abc35d4aa7832223fc4d48aa5894e2a8e277848281d70a0435489ab05e203ac3a287d306ae0d84195871f154326cc4d489af0d5e129c543c5b30d7503ae17884590d061ee454b895301d60cac4d986af0db21a9c29e89ad03ce0b8607b82d281d711641788a9712a61ee43418a2b05a226b407586b10b562a1c17080c8952f1f143dc86830cfa0c8454b4a9181be0ac454482c705e224744b584590d0619f418b8319061a24e447f895305022a4419083570fa61d143dc87c5152f0b4454b82da9513116406f800f000a26944c082bf151226ac0ed86a913622a2c36786d1142e0fd4243840f0df92a2e37b86f90bfe285a544c2bf123a25ac22c80df03ae24e41408a9f154226c44d484a715162a2435d4aa193522a3e2538a8e953f0c0417982ff1362254c47f8a9d8da62a6e27d86f895331b3437b4a97822e03ac0644a95862e075c549c9b10d5226aa548c19111bd2a3e276848295171ac454589ac951b28ec1b04a8b8d061abc4d9871b03ce0cac5148358951315a42424a87915e26944c0853d0ada15bc353840f08ae0e941fa8a858b92161a541c2f106060b1c07288fe950321d442a4a7f94ee214a53ec6a70902172c20984bd07e929ee39f8706910319f42d589ad123a189c146870706be1cfe39f8880907b21b441e4a35855a28d23e1c7430f8529e608b82da94ef220c4404a75907a21b44434a738da61a9a538c7451026124a537c6270cc129b60c8836094d7074c0ec801494d3221c533c86d0f79205e43688169473115c35345778d061c4c18f8577146703dc16845778e1e1c4c139861f0aee26bc3dc87bf0e8a1cec429883f147226c45198593123a16742d189ad1356190c4d4853d115e26944c08a13074a299a519c70f0e2609cc30f8577115e26944c08a330d7624744d484a7134e0e9435689ab148e26b4321853d1426299e2c686f50df207c430682bf056e001c53383f4948f19fc41c4a338cfe187c4d78a47135229a44d386ad146626aa534c4ed094e1bd42928a638bae10b43314a47935e0a3448e4a398f7e1cec41f867f0d521aac4d589a71472164c519c5ab135a247441cc1e70af515de51989b11072164c2bb86ab134e1abc51cc6bb1423129c4d4473f91061f4a2bbc6af11be20e42c98a331362284431e89ad115e26944c0863b0c821c4c531831f13561cfc35d891d03ce15dc4a982ad0682024c4d484a7134e03dc51c82d50f721d144038a470196035416388ff03ae074c0ec822d002a049c1764a658c0a0a6412680a90cf51cfe508863d10721c4c4b58a6511be28cc4d889ad063e164c35d891d03ce15dc4a9830b061223fc49c819105020d5c3e987450f72292a2bbc49b0d8a0a9416787bb0f821cdc39f8861103626a425389a7089603dc34885770929299e353856f08ae0e5a532c8390b2628cc4d88a110c7a26b4457898105e2298c4d58a65127218140eb8a510ae61a8c2a082c7005e005406d88ff060625aa532c30112d5298e2cc891c94c321dc3b44a5f8d221bac42f888310e5297626b86ea94b7217c348405980fe01643a8886f0e8d296607282c694af15ec34682d294ab01b4126475b80fe1ccc3ad4839946626c4508863d135a187c3578713107225aa524c5b3149120e618f88df123a079c41c85b3135614cc2bd883f0e7629363df8a4a90730c7c35788df123a20e43a288070f2e079c35d849b149a1efc39d883f0af614c433f868b0d1a14cc4d58a5112720c041408a2b040a082c4d481bf0212129c2b789a714a70dd42354a518c0a293e0eb856c949b0c7c525c0f705a920e63dc883914052926302856c901f1cfc4074a478936291622584689487093412481b1045d290626f84eb07e928fe51d835a947b21dc3ea4a3b8faa21d643b88749473133445789a509ae26a447f8a05146f11142954a338d5e28ca51ac32112a528ce50886410e2628cc37a86f90cda0c341a181790a5626a2519c981134a18ec50c4a318a66071c0f385590af628be4168a2d910620e2515c28103ce0d5c514c2cf144f1f4c512c8830f71288e002800f03b528860d98548943f21b43eb4a1d800201fc39388710ea51cae00087298e561ca250dc85b1065286650989a88fbb1d0c3ee4a1789ca13dc1fa4a1590ee2022509c4e109e20fd2508c6af0e1d283e04180850685283606582c6941700041f0872910d61fe2504c4ed0de91ece3a8886f0f65281e36a86d707e928160ce819b01250fc61f880149407079c2bd846f8d1a0b3a233c4670d0211ba500c4e909fa0fd24ffc1eb0c5215ea4fec4930d1e0b424fdc38d0901) (ReplayFast.packedGroup 6 0x2da63dc820a8f7b183434d856d0ad60afc3de48098d9a20242d2892e90132dfc3498b691012126c35d4b698d9a0dec35689a1139e2b94367892f11e225f402a80d516f22df253ec35f143f287c3cd48098d9a24bc40486cd1342273c57286d312ca071c4a5861311e225f41908b7a90131b341bd88090e6e1e6453e831712fa252c497828111e201541064a7d8d9a2dfc34986bb14fa2da25c2c2f517091fe63fc83e0970b06441ad48098d5a20244178b6a97070a3402a820d022a2e063ce885b0ed92dfe366897d0b260dec35689a1139e2b9436989650d9e23c4497832100aa2de45bd80d516fb244450083190df92dee02a84a316d20bc418c83171222252c0c8828116a204525b4c9cf13422da2530ca6110112de62eb86070c2627dc4a58289038e08345bbc56116eb2ae43cc4b738a66155a5b4cb4b13c929f61bd86ad0bae1584419873b101a2da44f2485f8a66112c2358a7d100e220c42f4b7186f616842b04b6f830e2d740ab891096db14cc2f3855896d71574345846a96d3126c25589b316cf0dec54f4b658d262d8e2558b618b6a1aea5afc4a300aa04525aec19111e12c6636689a1139e2b94367869d16312d6e1c9857096b307141064b5785e60d623fdc81f0e5b0f8439687fa96ab01cc126432f83c60cbc1674b5390561dba509c69b0a7e284c37a4b5186ae2d3e50f876a969b1bbc342855896971bf437b86cf14252d260f382ce968f0a242f5871f16852d162b389f3059e079c4974b438d8a0c843748b4194760d6259fc03900760b4a59ec5590d0a1ba2567c6a9159d2cee2cc81e7040928463448a109673079c2cf8208966f2b8c37b840d15c92cd6195871d06b12cce27684a70911204e44188129663030c25f812c965f0284102820d04b601fc3a887250f0a1ffc0cb805508691f3e3ab884d0f9d2cb60bd8b2b8162024a594c53d071a16b42b74b278c762c9a31cc6390ce52c9e2fb8672964b18e42a185869647143c3874b2186560d6258fc45709012c76512887296371a6c3884b19942e0e242404b178162099c0494b158e4a1fd41f04b138d7e1ba2588c5c90c9609cc13682e695c71bf437c85f70c0e2b8a587c32b0c4e16745014b0d8896124a585c6cb05b12c263448708960f21e4405c86d10152c1619982d096071a243754b01887e14b257fc5410ad92bf63fb83e095f70c241744af985e6258a57bc9e30602250257ac33f0682024a579c1dd03792bc6199897c95df088c1764aed8da61b644fc4adf86920ba2399c7330ff905e617482ed02f22b7a575c3130df12ba62db86ba95cf1a842414ae58d9e2b8e36883f495c30c7c1744adf84d6024a56ec53d0ad52b6e18b8ad9839e0b1a56bc1d70c1e15b23bec8770ef92b56207840d0de92b4e36686f495a30c841ab4acf8d7e17bc3744acd945e15f2565c6b107512b2634a856c8f5f08dc3d786e8958f216c43d4ac5871a15ba561c36d06de0f3a560c83310b6203243ec82b10f92afe132817901252af6212842707a11e063a187808f5f21ec42d87ae9577215455cc877105d1eb62f782370f5a158255bc6090ded2ad63ea83569567115c2414ab187a20f3c203839c954f11fc2974aa18dee1bf43678a16953f112c235477390e21dca545c8770f5528f651e882e9507183c37b47a390e21e8a4c4c989002929f622586ad0d2129ae45b89b70125290622c80c88f5b1eb4418c86d106128d64a888a100291e4e4268792943319f4508ca7b06b1159e35885ab0d750d7639f835c88eb0c8451540eb81d6269c35589b108ea0c344a9831911fe25ac18b893905e21a0c46f891d03220a041908a9688eb03ac4d386ad13561aac4d889a5130211d435c8a110d361b3c36883f50c1a1bf4206856a88eb03ac4d386ad1356159c4c089a50d5626c423a869b0d9e1b441fa82c30c1a15c43dec40d0df9159e07589a70d5a26ac35589b1134a26043de8a350d261b3c35d856714321bf251ac6ad13561aac4d88a11934a260423a47bd81d6269c35689ab0d5626c44d28981058e1a7c23ac6f90dee17ec50c40eb915e26944c080eb148225ac46f891d08ea28443de869f0d4a0abc51a8aa7090a00541ca89ab0d5226c45458939153e2a823deca1108ea247446f896b148203ac45789a513020b1c5588a6b0d3a26ac35489b10df22a2c37b8a1709f624e42e688ff153e0644550831f06420b9c4a947b9944a1e5a23aca1108e915de2a0856e88eb260407588af01ce005415d82c30f7226942bb847508fe1ef44d586a91362285c36788818a8e1a9a3dec54114fa15c22bbc8df12d6039447f8191130203ac45780e7002a0aec16187b9123a2904440869d08ae1be44d886a9150626ac3de831f06420cac4a989b305d215dc549c17f0259220635d89a51302120444089b10df21bf436786d1081e0fd2440c9a513021aa44d585410b660e4c35389af140e1c7c4d9832b11011ee646f896b148203ac34186930d2a1a5c34c86af0d6a1adc4d9832b01ee0b443dc87450fa62ac416180e511fe06444d48a930df226c4541871b06b52a4e23f84ed0ade2a4a558c8af13020b1c241848514d610340188398955f0a0449c4a4185822902556c2d1021e2aae3dc88830ecd291e03f83e10ea621c43fb4a4192d60adc1788683148224e452388df123a0644553828111fe26a434b83190616)) (q (ReplayFast.packedGroup 6 0x1ec63ef87b08ebf21b43af475990da1d623f6c86d0fd91d7643b875c8ea321dc3a8472f90ee1cba3e3c8770f8d1d564158754814720ac051473590561cd23f8c82b10351fbe41587f0835b216c0d6478d90b621623c1c85b107d1d9642d87ee8183220c060469190ca1a423b1c8670d211d8643486908ebf218c348475d90c21a422e3c8450b8d06b63c681ac82e71e0c0b940c18ebe03023acc76301811d563b280c08ea31d8406040a38eba028a03fc75900fd1d063a8807e8e7b1d5403f40238e82008a39ac73d00451cbe39a802280031cbc00047318e620002597c41d165d0cf6146833c97072e9c5d44aa180722a8242fc6ad10bd2dae2d38b82968f1ab45b547ad8d521eb21f0c42307c114e61b585388a771ab429d4b3786da2cda588c42b16212b0e1808b4688eb0bcc23a4ab195862ac2518c5991461016601b805896e3127c5ea4b2d8d5a2dc2509c37314252b6e1578ada960b0a9458241ed807607b231ac4230c6918ce21186328c6f108c31b450d884214321c3c365070d015e01b8056874700f41d14435883a10d221bc41d086d2c5e2158b16959710a4596444786de2b2a1cbc36d072d016e01f805a80bf00fc02f40ff884a111a020c04101fd07ce02181f28c9310ac32441f1808607c222ec37108b90e661b6839887370db41cd464b8856192a510c373144115261b985488a2f10a428b4515885214521d4c36f07510e961b783a48c9b10ac32643a786de0e9a07ec04101f9017601f805c971f09b45ce4b31807e2e3a0a6c14d16612f663138bd78a6615ea5eac44b01ee124a3abc75700fd1c9e393800097a70dec1dc4bd183ce08225e7c225048d1f1644187c4957f02c455f4bcd8a8206f252dc88314b52f2e14c829701251fde11182e68eeb1b6c1734729844a06f21a3c12100021ca43ba4345868e02341a243e187c218cc3fb887110911cce10c83e10e661e9a25ec4bd09721c4a5e4c413082a0922419c8330dd5281e4ab8a06978f1a8434e85d4978b1b6c11382e6881310242098676978718142b94bc1836e1a9a5dfc50b0a0a291a5dec07f0ea221bc3c24bbb8c861c4258dc429084a14b2426c6bf0dd51f3e0ee82ce867b09f4147833d0f9e01fa3abc84d0ead0bae31e8b1b17290b96175869f05c92ee620984fe976f12f425f82e8976b01b40a94bb38c1619da5d7c6bf0e112ea65d48bae873b0db41ce4bb184ea19da5d7c6790cf6104c2e483f4975b187c3834bab86ea0f225d4c36d06de0f2238bc4410a591c5638b86930e292e9e21584250cf12e96375868708c92e8e2258494974317bc2f589e8973f14f45ca4a079142024a4a8c6d912a2281a5cec5d104592e6e09381548e4721bc39180008fc721ac3f14b9981ee04425cbc0ef02211d264358748972b1acc31e858697271acc2a286a697230ed424888130fd12e3e055802500b52e365558112971328b43cb47fd8ffa0f82581c68316052e1e1568309058d2dce0898b4f06c12dbe299859916762dd42ac4b5d8d6227ca5a5c4ef094a12225a1c48515cb1a941634ae38d521a2434686ef0f3a156229dc44b093a0dec2358ac10aad14e629c853b14152a5e19082a5152d2b1e3438468954303cc0778a1c94f30bdc5a14a1786f62dca500c68f08d121f635586ef10672c1c234482f8dd21fd654086688f7b0e842be47b38f6601fa3cecac710651dbe43e876e8ee31aa42f186e88ed721b43b547538d9a27944e786cf1342007c4ed8a1715ca1a743a98aa1081e129c24047438e861dc23a9c6cd13ca007c4ed869d0e730b04547411f8ea601fa00fc6cd1342273c57283f70da62594467899f119a273436886cf0d3e25f4497811f0e720b1c06588f106421e744888a0101b6038400a81a316fe1bf4571860d082e184c4fb89ed12960a3435682f3038e007c1ab818716de279429587ab82fe04ba3cec6d30d9a25945c3897c8f371f5c5338b488e731b34497897d0f7a26cc369896505e20c6418b891112961ce44f247458b621aea39cc69316ba12ac35d85b1171d1cde039824a823f1b34497897d1342273c3678b8914020c6408f828d15c627da08fcb8906321b344d086cf139e28044be8ae50da6259408f82f312961c9630986fc823f1b344be86d312ca047c392818715a11c961618b8906321b344d086cf139e2804572815b082e1bf208fc6cd12fa1b4c4b283210d9a1f4c3a287c505862e2418c89a10d9e273c5008ae50da6259435e811f129601cc0ac8117054a0b6a08fc7d50e6e20bc3d587d30e8a1f141618b8906321b344d086cf139e28040df892f15ca1b4c4b286bd13ca2e344fb811f13da1ab42d185e7046e1564030868d14f2056208fcb8906321b344d089cf15ca18345a5401f8bce168c3e987d50fae1d1439b87390ebe1eac417879b046608dc2ac8561041a085c04b801f0d161a34033874d0e4a1c8c3fa800107c203bc08f80c08e771cec3ce4b8f93e60a9423a4b8d8c0e2d2a5c5c07f0ffe21bc3a84b898d9a25f4369896512222e1e47882a5064203dc0c880d5093e2ab25bfc40b08121bf25bec69b0c1a0e2c2da856a96f7287c1064b7990da1e6a5a2c1d7058d20262d4856c8f7b1b3440489ed1342273c57286d312ca2d143de4b69854a0c840f38b6916912d162d989f70b5627cc49785930d7223c44be82a50642079c02a828d168a) (ReplayFast.packedGroup 6 0x1be2051cbf5014623dc498895911ae28c45ce8bee81472fd409e8003042a235447288d101462f125abc6b10e89085619082a5112a2f7447a413d827a08541f18087011e0fac03a831902b6055c06d812e842b085418c86f90dfa1b3c3688c0d0816105c0ad815701b604bc0bf852b12b508565ab88d511b6223c18c8321165e1f4c53b87c5144a0bcc15281310df21bf435e87530bae30645828c1b017e059c0e2821496af0c6419086f90dfa1af436786d10ea6308c5128a670fa6221c59787090a063094205852b16ad309600880131055308e1908c21854a28ca60fc5a70bae19a260ec0550b4e0a345968b750419306e14082f318320d6408b87d502ae2a2c030823698330a04179835905b61f1c3ea4bf1944a2d22506c1bf14192d5e4a08b2f85022d5a44eca770e0d225615282f306420a045f8413d965e04f45fa889d112a224424f8bee982f2d243dc820490ef0ccc1528877160930561528321152a0d6a4d0c321054a06445c287d30fae28943b589a097bf2f7c477831718271be437e86cf0da2184c608c013002221925efcbdf12c60c5c607c6f90dfa1b3c3688613181b004c0088a3497bf2f7c48783170df21bf436786d10c262f6e009801110b1268606a8115021e0124027898b137221de3d482ce8fb727c4397c5b113610be60098876827b04f448a88f317c2245a09ec13d165e0be446a893311ea126c5fa8bdb0956250217cc13d165e303447788d711a22364051c0a30956239a051c321054a0be414083590fa628945a488eb0d6226843ed87d51516238444788db11be0e9422582d1059e03ec07c81dd03be303c00f86f50e5e1cac39e819301451cbe06c806506fa01340e2872e8147175c0298063014608dc21981c711da18044744c0f94ee1b2c383861f0b2214c429e8a5b0d5a23a2606cb2f14622f8a3d4c1e30f512ffe25589e297c7253447c8be317fb12ac4b94bf38d5e1c4a5f1c97b01aa126c5ff4a3197ea126c51884ab17de241a518c28117ea126c5ed8bf311ed085615286cb16160b6c3848215068f12dc1a3413d965e2f8c46c8933122e127c09e894d05f223e209ecc07027a25323d4c1df154104f647c813d12f507fe35685e7146104f606a8c0b0d26111c37a80f717fa1d9c3d4880710a6044408780470bae1ad455883cf07a218041ba842d12f2119c142813d0cd207fc11b4c0b96c21aec2d885b712f20a14605897712ea071c3568b6e9817179c4ba4c0982222aac5824c07929a23e4600897a980b0a9435786b113f227c41998b490742112c07b8c038f821fc424a4c0181aa2ffe07b8bfd0ece044402a896a97fb03dc1528a25102628cc58282d316e20c7c00f81e70a062ff45aec6af16b92ff6389897c97f70a143344bf983be07041044be397c62cba5b6c1c70d5a2db25f1cbf517c62e7424f88d297ef0a243344b9d973a127c46a4b9d8502127c5ce88d697eb2f9447a82f311ed2f8e5f188f511ee2344479828117e70a941908bf1952a0d625f1cbe3178a2fbc5ef893097df064406a828106c21f5c3b58bed81ee043a5f5c5ab0a7a2fa62b7856d17cf103c1cb4be585ea0bfc4984be3922a2f864698bdf854a0c845eeca9517092f6e06a819117b60c844988953050201541b08b4f02292f6e1ad87d30fae28943b5810f022a012402a804f12fe268c4a989a1054a2a840ef82ce978b235446b8281173b0a9419083590fa61f64512878d169223ac5ce88e697531ac42d786ba973b1ac429786bb0ace10b42c985af11d223b42f38668965f25644728923120a24fc4b88afd85f229560c88281152d29060e3820c93430a944cec1e3059d266635986430b0d265648f89191439264634e8482931b262c4dc88b91439262613f85db148d26161878a549303088c3ba801292d30ad45e28010926f0ad45db84f9024e004436d82e892371b7426548fd8a7e1a9a441c2b505660fba1e3c6dd11060ba202fc3950ae615c401986a100be0f1c24248dd856a290245bc9270bc624aa459c6f10dd2134c26c86c10ff1229e25f86dd114e22ae15982ec91531a7424248a78dba0fbc44182b505d9162e2c586950b1d220e09583ee90ef0044430487186da121a437c6050bf2004c423486d8022218a435c163165d11d61528474802b231c00a4869917621a2433c8cb10cd2196448886490c722944314861916e262242dc8c310c1216644a885a908f22fc42c4845919e211a41fc899108920ae44e883e904f22bc41543f591660fd23e8c8b1104d00d601a87d086df01141b7436391520d8a223c427088d0ea621383a8874b109c1d243a7884e0e9a1d1c41f06ce0e8a1fac8ab07e9004e00983f4801300241fa401180220fd200ac999002921a64c6801490cf267400a486591ba0052431c969002921864ca801490b723f400a485993220052423c9a10029211648d8014907f24dc00a482b93020052413c98500291f46453801487df0fbc00a436f86de00521b1c36300290dc61b8801487cb0f9400a436d86da00521b9c37300291cc63e887308f9b1f443e647b78fa21eda3d3c7d10f4d1e2e3e8878a8ef31f443bc474b8fa21d2a03fc82700fd000641380008f2321ac3c847e790d61f9a410c87115f91c9e43887268e9f21c43a7474190de1d0240dc86f108d1f7e437882082e71f7c0b940238fbe008a3d0c7df0f41))) (q (q (ReplayFast.packedGroup 6 0x1c3a672c0db01c21f42671c7f90a6e1caa670c89311f6291a66fc2cb0415337613d832d06b12d1e55c8a15070a07245a34ca999520b6266dc2a516913366226846499af23144cb8a4699ab22e44c58a4699a70a2c0ca836099a30c544884ccf921a0c544a347fb920e0c544a044db8ff6136a0b3c16705b5333648380db01c221a2665c4d50bd21b9a664c36906ca1192648c537192131366268c75148d331e49d889b126a291a662c9bd131e22f45234cc398a61b443068c6099830a244894cbf8dfa181c2fb8cbd8da2318265dc2a5066628ca65cccb70e562d660248b58996f07040ef8204996b0b3c3d482d09967065439e4cb18a820dca657c5410ae130fe216843f1362015461f4cad809207241064cab841a06941054c8b9916162220cc07308310cc619882d096ff316c5bf85e5104117662f285d90aaa1ff4398844f019e11aa654c2ab0e55329e330866904ba2e2e5c58434994b272c00980090022219a651c6d105f326dc17c4c118da21b3c47180091821328630086f4980332646004c9f980a181c4bc4c9d887614aa64dc04f031e045264bc6090c26325a64cc6010c1a325e4e380130012004400a4c0193d226fc303801300123002436c86d1265325618f871099270a1414689329923070c2ac4c8f81b6038451a4c8d809e065408a4c1191c61b3c3688c10991707740df82049913073c5aa801289bb31b423483ff09b9006e102801b0415321e06d80e110c91896393872b023e18943fc4c859282075c4ee4c83864a2cba633c2a518cd320601c8037022531fe18c88f898fb1074211866698f70fec1fc846698f30c5c18c88f498ef0dc41b986a680430124010820c903f20841ffc46907fe11aa26ec72d103e137263ac36906ca11aa639c18d06460d6a638c28b032a0d7a637c18d02de043a636c44d096211a219bc6cb02de0cda635c16302ca1c220cccbbd033131a621184210e09319e1b4836b14b50cd636583350c561c1a5f0c46b070a1c9a5bfcc5b0ac20e0441040a3814624544698923125a0a9448b832116fe007c37c831917ba23ca5bfc8d30dfe2dfc5f088f306321bf437c86cf0da2318430386131256244c179877696ff064449288f306321bf437c86cf0da231845bf84170a56055c632c17f0a2d31864908c608f27187c2c447778d960c84152835b0fa628943e28a77160a0b3c58582db18be1c2438380ef01e609740d384b7024207b43c9877698c7126c54f4c618012004c008883e98bf0c9461a4c5d8c4e1c1262dc5d90a6a156262cc6230bb2198219bc3370e11315e2ac82050a6207742c4408d811a020c14f4c5594fe1982629c6cf0bf61bea17cc00905f131461928b84989f0c6437c4a6f8dfa1be42eb8a6f0ea530164b78c049847128c6114bdb80122f6a626c039006e0442625c39f1893187c2c34c47906e1572622c05512a6310e255895a9883071c2ac4c3f86f60ef261ec191120d30ee4098766987328542334abb9576198261bc53d0b5615b261ac6cb0fbd30ce2c3858d04e2192a618c711185f1e3430f866097bf1b2c19283590e7e1f7a09fc8d1027e08da3efc6270e0d028e0518bdf12f51e1607b844b093e1eec3e08a1516a61fc42348111021e2dc4258804f02ca066428687df0f0930b639e87e7074530ae0f38599184930a63f68856984f079c612c5330af9308e2d2837b168d2f7e0518bdf129930360048c0c983f126c25186bb0b62254a60dc5b10b11306630486fc85bf01fc3ab87a50eee086409082de982701542d3820c981f0454087804f15412f7e0518bdf11b1030622780ef0181018e1418063046d302e49e89470c0e301e0048c24980300444234be3889e11a25efcbdf180e0ccc3a986f912e224cc4be83190d5e23e45f18c0b12d6128c6004c0797be25c44998c0f12fa007c35786f906322f8c605896b0946301a607c97312e20a943658c0f12f228cc49987bb14ce2ae444387090a0614a45f184ab063225ac37e85d70c0225d40e386ad06f616942b04c0f92e228cc49982850f7e299c3c688870e12140c294852b17c612ac216831912d6307c37e4c0580260044004886297bf0c5c436c6f90da21bf430985ff12de28c4009886c912b078c31582cf14d21c1a051c0a312c62f7c4a4889511dd2fbe2f38b2c97bf0c8415288ef17be2f744874bdf93b20c8415288ef17be28cc24d831506420a9446588ef139223244ec87bb0f82299c3e38b530fe2221c4f184ab13620e9422580f716e2015460284950222140c08983a1019614ac0c6819513e205540ad811700da01cc35c80ff0c9e2fbc4fc8b950c7a1a6c3874bef8d961c1c16f82590b8601fc427863297bf0c8415288ef146623bc3e087f113c614a44d0c50316e104f63b2876c8147028c09e831b13422f4e4ab8a31181d26864d0831b11c628c460949a1863626825e2c0e102b52e762d28bd293431be437e86bd0d9e1b443a985d70c2618243078b9d146226825cec429084a14ac4dd49a1864200440098015108e0a342d18c210f7e299c3c688870cd21c2421685030a5621a209ec0a3027a255c5ce413d814604f44718b9c800300043d28218827b028c09e849b173a10a421289b7120614ac4d0413d814604f45cecbdf062e28c637c86fd0d9e1b443098008827b2c6c4dd40a3827a028c18c80e102b600ac10ac2c70d3e) (ReplayFast.packedGroup 6 0x2a1415782c101ca253437e8c3d01ee181c4a84aa7950a1aac354895912ba11f42a081d30add1a060b486bb122a2a1406586830d021ac44af81e701ee0b4c68087c112a62d4c3f8810f0926256c0c38503160105a654288a1093612844a9849f12b205a44b086bb088e256c21f83d107922cc45534169893e256424d8a8501ca05a447b4d718a8235be0e98ac482d3245433f894d03221aec35786b112ca257c38e81689adb255c36886cf1ab22d6c6064d5192ae13946a84d6b8d5e1b343534d69894e256a542ca8512b534de1d08d36966f180437b8b370d3615aa5f9cb49144e0d7a0b4c59d051a189c0b448418fe22102542c8d7150a2564356895d0d56258c6b486ab12c61ab44ae8d57063223dc4a6819101aa1a0c24f80f7021e1d9c512881314662dc418f832b0a062fcc4b24d699aae0c6447b831712622534178801f16ca254c46b891505020cac684819116a1359e3eb83569aaf255c6ab86d10d9e35646068d5f89e21bf26abc6f90dee13846ac4a85950a257435489631aae1a746af895b1acb13b437c4d5f950a257435489631abe13b44ad4d5f950a257448a86a912c6355c4a6831712620a040e388d708ae1a7434b867f12ae357c1ba84710dea1aec56a85d70b2630342ad85f7106e25843d08b3b182634826b1c5a500aa35861068b810225357e599895a9aaf2a144ae86a91aae258a6aec28d1825347e68f870e9ab3255c2fd860d18192a164ab8d5912b6129c6ae82c7150a2ccc2448d3309de137c2758571063a17f46064a85914235644ad84a711ae24546ae82c712ae0e341c989531abe1a8434b8457074a303407b84a11a02257c2d58a85186d3406341868103ce0e846804d5f871a254c02a839305e22534253895709062a3c55184df12c60c7447b8c0d0bfa14fc2b68c370b2616cc4af896103ce0a3438f8a6d143e082a4a8c68312ae044c3b38a2505a20b4c19581e712ca257c4a88b929abb1a9415882af090a0e5451a4d5b8a7a16326acc1d903ae074c48a8931146a11646ac8963129a235c180828112b606fc253848515460e342b488f712a606446ad8b790fae0d5c1958aa912c9356e02a8b390ace257a5bdcb7b06c135660ec81d3146a11646abca8f12b5355635284829aa313dc6064c9b8f1a1f6261fca25059d2ec655d88670fef0acc3fb4abb856a049c17445d9946633fc5b843a78d7616bc2db83a681eb03d449644d19576155a0b4c1e706560d7c2bd87830fb103d60b489eb0b6a26c464d85d881e31da450a876710261d0c25180d508960e845228a9f07fe2e8c268837d01e214e407a45d98f3e05a44f585b5136201542d589f1176227d42c9897b051a349a0b4cbb113ea164c4e4899b119205a44f885b11362326c41a85d910221d0c61f45d986f6128c35680d508ce11ac61184d10d1607242ec4c9b96a630fa0b4c54b176227d42c985750b7225ec1d58d5107020e1429980d51392266c4648191051a05a40e185551aa6127c64d4d53851a079c3b3876d144a28b439d89ff0416013c55082d305aa34e4194811e9937303c64d810f13fe18a40778a2d0e62214c40284350cc505a61468b3b0f3e2d4c24f8bec80d305040a3816900d21d3c08f4d51893e25ec0c886ad01aa353c54f45d98aae070c2ec4bb193c6164c2d785b70b6627c449689b113d6128c02a837b03ce2ec461fcd0912f52ec629986ad0ece1da43b68a2d15721cec3b2857b0aae082c61f861f0bae2ec26a7c8111a9b1d0c5f64d4b83ce2d242bf8d498f061efa6a3c02f07313516275843b0a5d350e26f850f0a5122a6454840d1321350602480d30229177e34487068647177c1914d3f892a125c229872b0a0d34f611481bc8a0f1fe4283873c9a77071c14285e716dd34e615382a90e4d2fc60e38b3b16de1e5c3418bf09a6f167c69b868d0d162d2467f84909a6f079c2be884310821f0c3f88b490d1e12425d9c299087a2eca69ac38d0ade34ce35084849a631b9c36086c30ff92a3654686f09a53258446b8d2912991c163828a7f0cbd34be0f3857b0c3e32541674d2992b234a44ad4d2d9502198207ac3a1094601543f9881d10860ee41dd8ba30afa15e41be8377086603c407a81e10c4934ae1948327023d34a614685930d7214a4297842d1a4a1e5c42986690bc625742da85ab12a6257c02a8d2783ce082a692c5031a47204c5b84d2192a616c44af4d1f8c3e15e268ecd1b0bde286c43d86e89a3717bc6204d198d6216342c38d1784e207c268ac46b14c20442689c1d7178534461bd85a51a1f155c34584649a1b15045284d0b887e1de6255852e8b7f0b6c05f812185b20b6c2df81210ef21ff2684c0d503222d7a683c6ab089a133c67986ea9a0b16ac5f3482f8bd60a144174d038946112c1d080f71a03300c1694cff8fe21f025f3c6b10a7a16342c3864703e2001c0d78c3717ce15ba678c90b01c233c254fc49f153d33f63578b6299f70c5406d82c699f3107420f8c7d18520eea536c28d14d9291624f8a4499ef29a45194cf5854a0ccc5a48a6918690f1629583c50a5133ce43c880b08c933564dc8cd499e3242c06d885a99df14f452843238a6a31020afc32302be0d6a676c0e101b62182155c2ab089e1d72675c25d04aa08120afc15f05b5296e2a88a5a99d314d42ab432f854a0cba198c2a501e60cc2673c63b0daa)) (q (ReplayFast.packedGroup 6 0x235c078896302d2227c4a789550b6a25742f1853316de06fc0e481c31aa629341938329075e1efc43d80f705a60a8c3448d390dd2047c178834b009e0b1c065810c949b079c46b8a4d075f16d44ae853301e2258c2f1828d03ce164c0b4873b14361e0c3c6820b0afa19a41d7895a9b331f7c3138c549b2f21d43cc4d958d2e12126c9c6c30dd52a161958a850c4e0a345084d918dce21d440a4d8f8f06203268fc5031a3d363625081129b1712a457447f58fea1bc26c4c5db1b11262613f8989148e362636086e89b0f18ac3118a469b0b0d6c5a781129b0713342404d818b360e841dd4bd98b2a2f626bfc7df0e0e31244af4d7d8b6e1a026bdcb13065628fa1d7c39f008e164c21683af12a616d4255895d079635e61ba85569aef0c041ac4d75837e0b1a6b9c37506f6256425380e509de12226b6c841092d03c6078895a9ab329dc5d64b6b986e2dac2b54d578e821d340334d5188961242690c5430d4d326e27284828c9b0a041ab42678b6615ac203867b0ce6099c3264bd38d1e32d25b5c031072d25462cb853312a12cc6281870e9633179c33047458d6212a43a24a6f97a624c24a8c81510322ae43b287830aba0ee40fb857c8e73187c387464b889611a42488a15102903c64a88a6f01e2256425384ed0d762cc434b87390df103c653780f112be1ac435d84ab12a6235c4a680f70c96257458c837b16d5310e40787c096d7228435886bb09560e944a988d70936112c0b4891500aa345406580d511ee13d437c869b0d3e163468c81af058d192e53780f112be1ac435d88a109560e9422f89510c0217ec29e85870b1a09c45f3864a81e3310c255895312a2175c5b5895d0c0225842cd8d57129a03c448a4b6b8b2e2daa621c9511886348464d895c9a43310c53786bb0d5e25944a6832b0d2625442eb89571a42165437c896109e213842fb8c0c993718044b0859d1229310e53786bb0d5e25944a6832b0d2625442eb8c9b0df20bc4690895d0c02183c4b08c431261348618b8915126234061408bf09937175c4ab84f109ea138460685f70bfe25844988bf518870a24313871d14562cd260fcac108c92dae24e83a1089605a4299837b0a76155c416883510261fbc24a83b90206235a537c59312a2253435c8a6f0c02355c6ac85ab0b6a15944b086f312be254c48a80f1163e2562078c169113e253c4aa831911ee235c0788d0894df29bc18b8a6f183e25644ae86b512a2175c4a6816912620c6448a88f711ae071c14080d503222dbc5b5895e94df310c60f895912ba1ae42c989510bae25344ab8bd30df224c4368801f0d9e3034303840b12c214bc144871d030e34043ea87d915721e3464d8a6f06f63482680c32b06bd326e498859302d23402621cc1f12b225742c989510bae25340b4895709e213d427088f7181a17dc2ff89611262310c4a9837b193620dc680c561038e245264dc9150e86342446b4c4382d216c448a8d3b12bd307e46b891509da254435c8b310df225742c985d7129a05a44ab8317058224c45478b33038e0a0422b8375081e2dbc2b08c0d12be20dc2fb85b10f42258460989529663255c34e86d10d9e12042078c0c960320dc553c7a118252546553895112b2129c27686f5058226424a8caa712a225744a6816916621ad418b8319122a24c447b88d7038e0a0406a819116d6257c69d8b01167625843cc85b71572308c4a94b6b8b6216bc60f895316d625820bdc17b0a2d2cc64ae844b154e05a4598895309561aec34986f5099a13d447b88d7093e03dc06a8be5832211a4530ca61021d2cc646b8b1986f605a418c88f701aa2a7c40887431a122452580c80d143620443d0859302d214cc2ae837b12a616dc48a8961051a2cea553c9570dee1bf436886cf09e230324a8caa712b2254448a4aa792ae284c25384ed0dea1a743498d6d090215a435d495192ae284c4a889610b6615b415f8d5692a3254446b4a85851a0cac3cd8b3492a3255c5098d57129a25444a985b5057e15b24a8cd5712a20c6447b4951894601542d3828d01aa06446848b6b0eda06fc39d8c370416079c4af416982d22564355895112c505a60b48a8508f7037c0738a3482d305a423d89630d5225742d985b512c2254c553871f12992a9e48a86ab12b22a1446b805501ca23dc065894d0606064453687d70ed6128408a4a2b9936198223dc47b12b22546356895d1602355c4ad447b954e25840b482af11ae11ec5808951163228ac4ae854103a635b451c8d58963325445e985ff1aa128ae4a689151262071c1428a8511ae11ec07288f70b261a0c33f819117ca2cc462189530b62257c5158b3b06561e5c4b28b19188b28945168d2e98872454609895b16f213b43eb86f9166a1d4a598c915150a032c24d84a916d6254a580c2c115092a9e0b48a850b66257435689590582255c4a886070bee354400986d10df1254637b86fd0d9e35420b4c16911ad11ce2498c3b021d05a6239896108f605a448a8a85019603dc35d89510f822d4c622811092a311cc4b0847b0d7603dc48a868311420b4c0ee81e712be15142c68c4307491a0625586ba88f72454341867f0d5e1ac44b2895f01ee16740f3862705a635242bd44738d022a9c4b18a8512ae11cc4ac86ad05822cdc4ae44738d022a9c4b18169122a2a1423984a708f612a44a98055122a) (ReplayFast.packedGroup 6 0x293416a4021875e00844a9858f06562e0a51ac2af056228d2340c3031519163e0108953075e22842c784470d02256a2c7c02112a60ebc2c78b8392ca256c47bc6af0d011dce69c811e8b1f235c07b802112a60ebc07889630d7e256c2c28961051a13444af86b10ee60b540ee858d0b1e14f430f895d0bc6168c62a477391ae03c44b186bf075e00844a9895b0b0a258407b84d112be1ac414684ab02d2227c4a789550f76289453388750fa6221c63883590e0e2ebc6bf83030c4618ac350854511ee2efc6478aa319962562268c1e709a21f7a2c2c4ab087e0f241e8802900b602ac0568d0b0a5a12e45c14021875e235c45083ab00420a34140896112620e9407b8d250b0a1a54358895f03ce167c1d082d50f7e29443c18c2512b916160788963075e00841468961075622841d28d251ad2259435f88d701ee1aec694895f0b0a161c2c6861f03ba199a2c2c8d7075e0eac010828d12c222841d28d250d7634a44af877312ba169407889631ad2259435f84a101ee01540b485310b0a163c30f8707111622143a187c31572044c16a819103ea256c47b8d730ab9161613a81dd0b0a0b5433a87bb0f82175c43a8b5316260d540894d698d5e1aec694895f05d718f41758b950b1e1514699c26f03e134a646b84a101ee079c16a895b0f82129c3f88be712b1349646b84a101ee0a344b08055063e0cac1a7896502261abc3b382eb144a204c4af81e707420b4c688c68f09292e7e2ee81c3141500861d583af0042169c2cf85a512c2257c4ae87738a7a1ac446b80f112c622841d280f7173e16342c3896503ba187c35f832b0ccf1c1c268ca6905a900861d784d10656259435786bb1ad2134419589650d5e0ebc46b802112c21aec24d80550756228444f894f12aa256468887f3103a199c4ae877312be2f9e07b83a117451dce1d28be68ccf0cac4b286af075e235c35d849b063e01546ce837b12be0ee41cf82ea89a300844b088d700aa0eac1d780f112c622841d280f70942048c0ee81e712be1ac42c7858d0c3e18f435189650d7e1c1c44587dd0e861e841ac8111041a0bc4506402191ae1284010447b81ca2a8a010c02112b235a423d832b12ca1abc1d786ba88f7235c1d7805508f61abc1d580f112c622841d280f70246199c0ee81e710ba257c2c6858f0a7a187c4ae85e30cc111ee01089591ad20ebc46b8055004225644b284d103ce257c358877303ba03c44b186bf0cce1fcc44587070c3e163c2c4839f0a8a0ee423d83751a65199e02a87dd0e861f0c3d0835902220b446ae82f101960a8c6ba44d191ae03dc0914021875e0084268866712c9315662a87068ccf03c44b186bf11ae01541d58169114203dc1d2812303ba079c4af86b10b1a163c298853d0c3e257438385e306f6221455c855689a3117c46b8055075603c44b1816911421abc1d280f7024607740f3895f17ce16342c7895d0a62187c1bd85e309a1048e10587b905a9008646b805501e2258c44f894f12aa0c9c19583291a221fcc42e80211092047c21986690cce0eec2ed83a10c6d00864aa894f113e235c02a8d1110220ebc010820b0f2e28940918d3905a61dce07b88d68247235c0b480d706fa2a7a010c77312aa253c44f88d700aa344440887f306562594194845f075603c44b1816903ce077c16582c912be191c08887670eda1cec6ae81230e4e0724010895d07720e7c5f34123889e030423484b309ae048a688c329064e1d0c3d08cdf041632ac0ca82cb023e0444323c0cf01ae1c9a1d7c8d701e2258c0b4889f129e25542c983af12be16c42d585af12a625744b080550bc60a34692831f064e0cac19489651a5223dc4ad864712b2128c1bd8c29085e10cc08f8d110e861e841058cab195a0b2c39380cf022134461bd8811106e34446748d9b899e291a614c66918520ef266fc7430f42337c08946478d62255c45084a709de039455184891322115c38886430c8e303450284070a5d34a6146819106062a3453684d309b21f543ec88750f1a36243348433148d34961d7895f0b5e258414680f112c616ac4ae85e311ae16c44a980550b2605a444f894f12aa34941058d5d195632b40df81c71262366c3ea87d70fb2285455c88750ed61e34334843312b61ea46948959094e367c47b8191060622cc0868da1819a1caa6cfc31515c934a6078896312c2178c46b805502d2117c2518d11022613340c38d289b37235c1d7895f0b62254c02a85930b5e25841468d251aba06fc10581e30b5625746568cab01e2258c0b4889f129e2554638835906be1ea41788303031a256c35c88f7023e35cc3938ae512b2128c067844f1a292b960728ae5154534961d7895f0b5e258414680f112c616ac4ae85e30b26235c3cb8b790fae215c1ac835f0cd20c0c0c3895b085a1ae447b852f0a5a13bc6928958875f164c46b889f129e25540f383af12c216dc2d9895312ba01546ce8d9b0fba1f0c3d08c71059e0b54104820b054e0aa407981c904f628726cdc593075e25842db89530b66257429981e71b35367629988d700aa079c44f894f12aa29346cdc8430f79293619483270f861e84104820b0392070c1458aa1023e34e416943af83ce164c46b828d075e254c02a820b0f2e2894526868d05c1293646b828d0b26079c1d7895300aa082c3cb8a2d0f790ebe14681e70b26)))) (q (q (q (ReplayFast.packedGroup 6 0x252a3b9c04f0ee52eae0888c8d0ee701243b94ac38d5e1ac44f98de5155a1c844d9829513b6127c07b87bb0f8228545a987f1148a043c5b884cd030e279428184ab0a512ab6357892e913f28cc3c7c7c30ec1073635781cd125d07de15283211559073635a86af037e0a544ed8de5093e03dc22586b113e62734466899f0d2a079c5d589ed0ada15bc1ba8ac3039a24440fb89f915ae18044a589f7038a07042ce897d032234ac087867f1aa507de35781cd12222b0c6f2829513b6127c07b844b0d562f944be41cd95861abc35889f31bca1c844d98bab13da1a540df86b50ade0e441c583750ada079c14a89db093e03dc22589cd119a267c3498699113e0b1c06d884512fa37ac0d189f90d5634542358d2b0092201c40881cd144a1d0c3c781f70e4537ae2fd8c4f09d23772695c1c1038a3454235804f100e2044512874303ee0b543938d2a913f0c6418589f912ca1aac152889f08d52b0e0df86b50d5e1ac44f98de50e4226cc14a89db119e111c34c80cb01aa0b1c4888319062a0c2c4be89f9129625945618de993ee33462c289e497571abc0df8de5052a276c34c81c712962eac06580d519a20b1a5d5c6b70d5e071c4a581c903861ac44f985990a660a544ed86ad1bca1c844d986b5037e127c07b844b119e111c4e688cd133e1a4c4be8bab1bd224440c88be5021e27e46a983170dee18244fb4de98d32038418a82c697571ab42a58ab1008e016c68a80af17552f9626b8be49bcb1abc4784d8f8a661ab422583a1093a0dec2be8d8f08d5378e3d0820496430764590856a827b04f40894c25945a309214ac2950d5e1ac44f9869701ce1adc497848511e20e3c6ef4de18d2a16d45624ddf8e4226ca6b7c22705d92a96057805a852b0a5407282950d2e2a9435789e4852b1abc14a89e4963b1b141908b1c95c70c5c186894b08ea2592446cb4f021d1ede0ed82c6852b1abc48882950f6e0bc4357869312fa0c0c6f147b7894e1abc46784470d6227cc34986b512fa24bc47881910e4226cc2c289f70b3a0a3454b80210f6e27b4299888d13f213b418686f8911b0a340c886970d521c7c2f18a6d151a1f542668ab91af212023dbc6951add1c860f38dde8cbb137c2758012852b1abc4888de11bca1abc4f68845094e1ac44f988cf0d2e24bc6db80df099a13b424286f113f20dd414a86af125e233c22381bf038e252c35a8b8712fa23c42c28965032227dc1468a96852b1aa40f385990a66157441688371062289451687a110f215ec59d820919d602746f382d305aa2c0c57183510cba17bc14a87210f6e22326f3c0f711e1379635784a7119e1a5c6db84ed13f20c0c4be4de39aca27e26f0c6af108a1abc25388f10d5e24bc35889f303ce1a5c06f8485071a26cc6efc59f02d120a63ad88290a1937764e78013002221126edc7d706bd36d629985970ab10f1e18d85ff0df904ae09582b5001e00141f983c71b6a0bb2050c0a1013e1992661c6fd19861be26ecc5fb0ded375e2f589ea96d714f42c38c3307d217245b543a5808a0e926eac53103ba1632612c5971849374e06f88689ba30c3c09381588f7b165c29987bc9b9f14cc2cb837b0d5a2f9c6b6855c9b9b0dec356855c9b9724240708dc09b931c7c4b94dc785e20c2c6e34763892a1fc43b1487d8896135c06a887c8a431174353451f8a42147c05b4d6d8fe220d2598c61f166115e61d080f71ada15e2687c6ef10f2202c4188d0e942f1ab450b4ba5942a21d45d24dc79b8a1ba2378c485090610341cc45cf8b9e1a9a376c6f10cfa1bb2318c5eb16250cb619686310e0d254e35f85e312a5371636280209b87035426b88329b83211c06d89089b7f1b4c156830d05d136f626686f89b770c0456748338d5620ca1cec40f073936e64bb8289128936de241848101be0db26dac26b045936ce32087109b631aa42f18daf8a6616542ac4dab8bc61afc6d586e69b5b10ac214870e9b57189c4398a2d1b5314cc2ca857a9b4f239c24f89d09b470f8c21284271b460f22561c6ab1585369628786d70e252c7615282f716922c743754da380520e725edc4d714892bee1568afa9207240c5ed4bdf8e3a2f7a595c1751655367636986dd1949364e135826f03792f3e2fc8bce83ef03bc15481f705a535fe56386e69ae70c5452c4d698d8217743744d2988d61a2c2ab4ce38a6a338a692c4d31b25342e34486e899df1c8c3f083868f6b1c9c3da45a98b5233ba681c4fd0c0e1bea647c411072d31c631e86b30e1e060c3884c438d1228ca500ca25142a28041684b83899a1bba010c02112292c861cb83e904cd0eb636085e10dd101661d6805892c31c6c59049538b2a3662010c0211299253e411850c9143078c0ef8a1c83ef07dc088489f98860b4a1d7c37d08d505a607b84a1074203c424a868f0d160b4c6a4857c81e3207440c87c30f060b4c346857c8043235c07889631142008438d871f12ca256c4b083af12b205a424d84ab12a60e942c7895f03ce167c1d08be71a06206434687830af9163e35785af05d505a61d7895901e2258c010871b12ca1abc38f896111ae05a435d85b70b6616bc4a9895d12be0dec25183a112a22f9a1d7c0f112c6008438d89650d5e1c7c4b0895b11ae227c4a78955094e362c35d89530b2616cc2d7805512ba257c0f3853301ee0e842be88430f86) (ReplayFast.packedGroup 6 0x151c45586db02fa0d246c9827304861752712c6130bfe004a711c1cf1ae5388630880129c3f09941a44e1d9c3a387c4f3859d13d1387e2cc85a313dd3876493892b0b2a24a270dc2b31b260d2270cce190b46169c4d54e1993d216944d74e178bc6158270ac6cd1c271bdc20986f8909f108c08f807f0e4e213c00d828d0c69384605280749c1f0ccc1674e0d800600344134aef8636183c36886fa91070c3c09486dd11062bba705c4a913f52d1e06b8b4697c7033c5f14e0989ea007c37c4e07880e1222702c0551481380e09481569c03074c1634dff8bee1bf26fec04f022537ee03f884e9aff285443a8d7e91571b6c45545f58bea15b26fcc6dd02520ba23bac5cd0ee937de2fb86f69beb0cac4f64def89ae112c24e8832977b2ef40cb4ded96f235744d840179362278c4fa85a7051a0154251845f139223244cd844113f20cac38e8d67031a06540c88ded1bde078c08f8df503ce26c402a89f1002e304c3cf8b53173137d63d48d3902222aae55582d0802f06fc00b81c917d627aa6f7c20b0f2e1e645128a77142a0b3c34186890d1e2c24383862309b937b606780d7020237ba6b3c28d00aa128c682c35f0fae1dac4e5c0f70225194e5bc8d66888325ec32986af0956110435d46538ca6272c4a4465388be194c01086d901ee0e944d8849f08961bfc4e4899b125a37b402a872113ea27c414685a71a0a27ac356837b1a2a032c06780d501ae2e1c48781bf03aa35845d8818d032a0c7c6f7c8a102452b4633f857c939725ec22f83a513621bfc4968ded00aa1c8414089f513e234144f581c71482179c5ba8b2c8ca70a944778321125a03dc4ec83a513621bfc4e4899b00aa37b439089f5146627c414685a70f7e289468281230e7627ac0ef8cad06f6128c02a87670f2e1fa410583bd03c610cc55081110226033c0c688a08883164c35784ab0b6e33f42d889f513d627c4496853303ce194c6f787970fa6201c6a981bf038e2524220896306422b42220c4ab1196272c36c82ad170e0c246fa890f01ea276407380df10ce088c17682e702fa053457a812d0882143c2924df586122e1c15686d91196272c64c80e110ce2ec41118341067e2bd41768a05088205342974ad183ce14cc14682a516921efc3e087830fe215ec3108ad1121e367c4ec86ad16e2112c24f84dc95a3064417a83568ca733f44f585b713ea16c44f881e70d5e164c2998def0f2e354c0e38949037e0a3410587d30196194c084890f170e258c17a8ad09bdf2894516857b0c3e03dc16a831f06422fce6f887108ca7032c2d889f119fa27ac2db89f5051a12ac2c986af037e071c4a48d9f062a2e1c4ec82c712c60a8c5b4832102122fcc4cd89c901ee164c2998def03ce0a34464844b093e03d43568b710a0637cc09182d5009e01243dd87bf142a2ae439d87831aa627fc2bd81c30ca618842ab84dd0702033c39585069be70c7c19087131be31b640104def83ce0a3440e88190f861e843c182d505a6082c4ff83290ee537b60e689f91afa24b44d883a50e42163c4f84deb8a66079c2cc857d108620f43e188871bd32c245a44a418b4a290259cc11315560b5253eca7d041529360f38055149a2ce26f2c7c3106d377632086749673079c02a87c30f422d2416a8b3904160a9c0e4828b04f62a826e7c6ad102220dc2358a0d0ab91e4e0ee87929b57182c2fc8ca4923704a448d4da3839a1aea6c3c75309ca1bd24c4c71f1311329e01d8ca689bb31d426e4be581aa2f925b5c6b116d5099e30182669ad31c646b443a7888e0e9a060c0cf018104ae005812a99db151c67649578db21b5436b89568c3b010c022858a8c2f109c215858a8543185c1f4861c853b0a7404282a093130a444c44ca798fa329a26ec42109b91dde38e87768c4b108c3124be58d562f92687c6ab1a1d2dfe3568b7e8ee700dc3b94579894215e2694c6ad1a5135fe3558d7e9af7108c6c34bd38e3635ea450c03b11410da61b48bd28a0f10842834bbf88422efa68ec6a91a39322618a8c889b3b12846e74ba58d562e926b4c6a91b5533be1b28cee85d71acc1754bb1861e2ec266bc9c519ad33864808ce090df182c4374995912e26524c0c2b31301254e38c8952950b1c745424be7893a2f9a2c2c5b70b090e9e02283a69a371aa468d4d078d86341a665c6ab1995030615480c082571b740954d3d8d5235a250bc597142d34ae6d18abc901314f44044cfb8b5e2aa2676c2b31a7932661588cfa98bf1c7462f4c0b981a302a64bc0e519d930362ff8c96980f17ec64c49998a86266249ec93d180d255e4ab8c0c99a31b6c6ce4a35855a28d2223c045088d0ea602283a895870c3c0ad815500e2049c4224aad939e00246ee42958d5a34ea0e6c6af12fa07343578de501ee0a544ed88cf088e1ac44f98aad03ce1c844d98ac30d061ab416989ed0f7e16d439d8d531bd12b0e35786b113e6379455687211366079c0e6829513b6127c07b89cd119a267c56180d71a561efc39d8d5313ee16dc6684d538b3a0a341024cd1955a379435786b113e6233c223872119a226ca695c2d305aa34e41938329023e1dcc145819502262e041014ac38d5e0a544ed8de501ee073435889f3155a079c24f89cd119a267c34a8ac305a60b54193832917561db439d87730412080c2c9859d0b320a044fb89ed14a2)) (q (ReplayFast.packedGroup 6 0x26cc1e989e48e6b072400d838500921cd43cf4759816a0c3c00680071106088c12181d110de25d229dc6ab0d52274a220c18702b50b365ff89f70e3625e2132c18706bd03b644e882c816b0034220830f0486001c441822303a2005c29080ed0eb22afc7168923016a182c71840b5924e24a42998917112e247c187875904ca09d418f83f70446387449588b7053e1c7c1668095016a06cc125841302b6032c46987790faa20ec42a835f13fe19a40c6875b100a14ec21a47799572285c48e877912491d66111824503660b32220c0ed002e0c3c00680071106088c12181d10fee0b9436c8125122e24bc195844104ea2f2c71040ed84460c3c15987590e9203b43fb869b1b551d66187822304861102076c00d01da14841878223048638c455f84130c16102c4f788ed13c21de4371c721135d03b629083f707d2005c716830f001a001c44182230486074415981a30262193c0e78245049609d404685d70826102c3a481bd0d2a1a6c5c382e705da032c0a482651c3e2bd408b8649012a14c407688d912ee25cc3bc84558e4225aa076c31f0c9e387438f84550d5203b42ac883710621f743d0885706be08143718b6f11d51b8e6ae818d194d115647489e713ba1de40cbc721135503b635480ed11d627540cb8ab90aae0dec4d6877913bd065e40a89df0a5e1c3c24d850317a903b60e4831f0a661aa438f81e701da1f4c3ea87d70fb2289455c887516f21e345a482d50aae082c63e8669055200e41d8878a81db079c4a985330e3e0d7c07687bb10761e645a482d5140615f44ff82a9007205843108367109d03b638f835f03ce14cc3548ab90aae0d940768a25145a2d2416a8a0313fe0aa401c816108462872076c5330d522ae42ab836510ea1c7c1ac835f03ce254c3cb8853041631f43308669006e0ec431086290eb21f043e187870f1603b40cb86e309b611543b040ed806e1b9c69886870e961d6c3aa80ed00ad1e2e1b286a90e3e33bc39881971a611e1e1b286a90e3e1a2415486e7032e33ba3acc1e716920b541548e2a8e93098c0f947478f722cea290c00d000e220c009830f044622ac09289810db6151c71682b3059a073c70d86b308c3003c29042cd839e088c15981bd1b2607ca120c00d04820acc36c8007110638b471b419789aa178c146871f0b46065c4168837106228943d088570416006c33482cd0869065e26784d50bc60a3438f85a30d521c8c2308a7d04161e5c5bc8a2510ae0b5433486610072058421a8625100a03043c581968e47168c35481c9070a385a230c03708c2217433484351006200416687490e5634e43e08057089e03bc3aa4461806e1f743e1835f08de155c23082cd086a19a442988570eb21c8c3a38057020a0b523acc2a901821d6402b81610e921e1c0cb42cd806e200c40087490e5634e402b80ef059909062a2824304460c3c1598241039e1cfe12281bd04c60a7a120c007061e00344418223048638b400b886f0566021404183490fee260417286bd07ee104c2058117088202542a281a3048202c40de815b03ba1cfa5c0c05509460dec1058799142a2ae4694478980aa128c1058b8102211cfe06585e3051a1c7c2d186a902621cfc3dd87bf0f8228945338a15157221d439d878d0fa6221c373820b003631f4334866106be00dc3c48de718b218ac3848c6b0a0612c466a85271af6126c63a89869bcf032c4cf89db099e23c40c686250552113c3aa4789806e04140b081970f0e1e243a4875700ae18ac1d983b11a52276a39fc73f05aa03dc472473f8bc6168c35482cf05aa379c39f80f711b51cfe01c828d0e3e3154211862b0e7e35ec08f875b099e34e46988d9700351cfe0b0816f06be1cfc5d7486f8a8a005c716830f001a001c441822304860744159800f131e22f44e981cf048a092c0de82750bae21bc0ee826313d2023414f80951c72386c4f68df513020fdc71e8e3b05a938f635f871f0d561eec5128a6710ea1f4c44386e706be1c1c2678c6b1af538ee07b88e89c730acc36c800d000e220c71bc00f172711745c943d3895616c41e94dab839e06f260dc6b1183536a65e484fe97ff1c7c38c897c802f090c111800d000e220c18780171b5638c200bc30f0446090c00b8441839e09121b4c49f1c6d005e003830f001a220c111824303a238b4719839d1c4a175c120892d12f627ac4ec8223061e23bc5ff897b002e0acc22089f10a66079c1b44bff863e0cac57687f6888315142d881bd04c60a7c05680b517fe0f4a1b4c2b30d5a25ec00b836913ea168c13a820b008e292c3dd87bf0f822ae43c187f10aae0dd471c89f11b52189c4fc844113c538e62a285b1037a098c14f80b5079a0f4c1cf849b1c6f112c71b43698f2e28941b489f11c6b079c52543698f322ae43cb8813144a09d44fa85a31c6a07244e485450b6206f40ee8263053e025405680b506d211bc2ab837507a60f3424d839f1c6f03dc24a4e3596de27c42a281bd03ba08143cb8799144a2ae423785589c670c3c11182431c6136ae7128daa9c63073c1254e2f900210d2716c2b31c45090e006800711060c3c0398243130138ae0b0884e9c43249c495892f12a624a20e8c1d11c42092a5adc1d10c222d6a714c925051a2782713c64f1c3216844934e218bfa3882121c223001a001c441830f056601cc036801315ea) (ReplayFast.packedGroup 6 0x39ca73bc9e1160f16cc5834e758b5a14f456b4e7385020bfc1ac4a3f8d560c0c51f884c9ce31f3c2c44e6f807200ec16a4e6d9ace121a735c02d07311b96372846497d71ac42d58bea9af71afc6658d7a9cd30a046bb4dd5854a1b2c3bc8dd50eb9345e2c68587035e345a722c2f11c8a1fea539c2ad14e5399e2ff80110012209a5f5c53d1a32163400381af17d5399616782d101f22282731c61f03ba162a71cc3850ab912fe038815b02a600cc25f8e389cc3250c1bd89389cbf078c1f04e5d824e2aec34e80c89bd3289453b8de89cb707640e9883e9cb31bc4018848496cf1ab45b34e57961a125c1d089a68a4326442904e5580120e5a538c44914e1394e1468bde9ca3131c22e4e4f8612252268dc5330b32346a229c45301761252348c7830d2121c61b888708e0314cc3ae457b8d0a1c042bd49518d5a254260fc53306f6307c2ae4e4d86362adc30486cf0da21bf427e8d929c9713a46c9495186f62542724cacd049938ae3698e2a9c8f0d641ad828b1779026e04d8bbc9c8b0a041ac4c2d883e30b2675c039007a2e8a5b5c1c30e551e763ce8560943f0f8466e8a1f19d516fe2d58b6a82cf059c2df4e4381be039c63b4e338012004c7194e418daa1b5c0094bbb8daa2eea71fc6d9157538e620684fe9c6f1bf43098c109c670044432427f864e09fc1ac4e318b66368a716c0090022004c4234e2b86221bda712c9410bfe364a6adc5ab1ab53886366871091fb23f46b34d2d9a5a1ba270fc7c516152af637c8e130dee244455e894a8a87190c2a185909c37002c001885a9c1f1b5447e44f789ee364a703c6d71ace15ba6f3c15502b205dc05281a09b5b381c2974dab8026004400a4d938022002400988689acf0e541c98d4787ea34c6008801306d934ae00880130012216a694c4f70c1a2b4a68ec5410d4d327e0098826991325e42fb8c9e98eb1d4c54d4c6b93a213d44824c3593622adc49c416d82da044a5eac71f13c12f2e31e8588974f12844d64af395e6082a5c9cb93123a165c4944b938b4a16644d6447988f215cc2b581b30d4614fc00883f5001231da59bc45718c1148624485650de9021e043852080d7021c03540b5810e02d2437c08710dd2cae0438e248cbb021c32e4017810e005a58dc08716552c1e0438b3695eb021c6444009810e0022008c087002128c60438a30926f021c49b4969810e25a2009c08700252afe0438abe95ab021c57a4acd810e2f2a509c087142505e604381788127021c0494a05810e281255ec4e9153b17fc5564a7d82a6056c25f812e945318441264a1d8bda136a4e7c3131539271e240802f0905270e240848315aa351a4dfc4a31351130e26186a69377168c2ac49b7833a056a4d2cb751ab9260e5ba855c930307ec089481b90361ffa490c4fb09ca13dc4814087810e24824b7c4a91a69238e1d084908e2b17a437641a5834a0b4a218c0e100e20562215c4310cd110a61468358884b17a426c86ec8837228416943ed8bd61ba21f5c30314d90f8e0f38bd886bb0d7461a409183a6076422c8370811f08fc1634087937625bc38a832b08561c741f183eb07da0244481808f010e238c0cf8191163612ac25389a51ace26da048c9bb11c61c544b7841b09561ae44d280910e42270a20dc0f708561c74195828d1306106c21284290a5a14940c384ef06be26dc3e987d7093e2894409876b05aa28cc5b8811303c6142c3b949538d560dec2f18465160e1b9a0f8c1b503e1185e0c380a28857238c30b89c7084a10ac33985af0b6e24844e18721134922ae2258951092122761808d1c909f075c5c34801824e374411e82ec8f17079c16a4779854a383a30bc9c70f1626fc30285b30ef1109e140830106561c6c3ac89610d0628a2048c427012210ac30b478b9242271c213809108561e2c4e185af0c2f1ac42c386170a8a07c23c5c5d70b321e2c0f3884f1002269439088e2900316dc400484f8a96175c4db8883109e2692441c53307422b3450b484f8b6e1adc695478b8f1626946be89ba9003109c043842509520f2455e838f00b51e2e3c589b71376023c04384250852129c2928b1b09de067a3c5c599142e0dec41a87ef11c6015425183a107711c564e781cd1b5a1b64214842b0e2a024404783428f130a1c523478783222a5a3bcc091010e0a6c5d3475992c21d3e51d8b128e6b0aa407782d28a4313f42748012873b13d437c4243894e368a120c4ab074907461808d7714762b3a035c2b3001a001c18788830446090c71680170a420fdc05a854500d6245c48c88971246073c122824b037a09d42eb860b03ba24ac39f88d3012a0744497832b1c7a292a0e8c2b3001e1b645c9406b8a4202d43ac8e330816182c003830f001a220c111824303a238b41ce85d7056615140e78245037a1cfc5c3827503ba02b4065806b12e225e446c85a3170225ac1e9897280d7073c5c380cb05660c3c1118243048a02d42a285210eb238cc305873f015a06f40ee82750816001c006888303a238b41ce85d700d6275c47682411c322e044d7424187a62782035c2430a4202d43ac8e33061e088c0e7824505661514305873f170e032c0568095037a077413a840b000e003444181d11c5a0e741fb8231034604c42d18241063e0cac19383290fee1b64478899f119a27344ed811f0e9e01ac39a8aa10f12))) (q (q (ReplayFast.packedGroup 6 0xa9417b86bf0e3621cc43f8a250f8a29dc3ee8b05065e0cc458582db175e1c1c66980bf0b8612dc16f41038dfe239c195845f042e278c35f871b0d56262c4dc81031cd20c043e987d5144a29dc43a8707109a0eb437484d5099e20842f5884901ee1e2c16a81e30c6505760e98afe82071bfc22f82ad11ce0cac10b89e31d4204c438d86ab117625040358ccd058e0754434812709fe061c07b8177035a1334081815c835b049c6f38dd1019201cc34e845b1d0105de22f8da682bb2234087898114021d9a081c45f11761bfc10b88e70656278c7508941026201ac66682ad058e0754434812709fe061c6d386ff11ce035c195845f042e278c750894100d60ab40988ccd058e075443480b9109e277435f871b0d56262c45c817702ba0d7c3e987d50fae289453b887516f22ebc38386e702062cec2ee85e30bda18cc1f0884b109212d43958d390a6e1d7a0aec94100d621a409380b905ae278c473898b117222ec4dc827504f60a2c11e88750dce17740d6815d0692021413581a10cfa05520d6c8b91372047c0d687a3043508f63dd8981187e03cc08f41778dfe239c195845f042e278c750806b055a04c466682c703aa21a40938e5d05ca08f40a98177008126063dd876913020b520d6c98b117226e408f88a1131a30fc69c8537035a1efa4e5cc390ed1199e2ff824c810f054427480871656089412544dd89ba243a12ac909128601ac6e0425184a20954333499d968a1a8c52847cd80d6213c52880e101b60dca385c0d71d3d19f64538da889bb0384433438380d6321a10bc8e7042e0cac1c14409841e08ca1c1c92501aa06441c1894105fe0a041ab87d70ed6369c5f6438381aa0644098831707fe0e0c38e89e1156e1b4c4ad82f5152d0ffe13a8e29156e182436986d10d9e1bf42808bc9082a10241368a428707369c189c0f71119085e1958925120e0c644c589b911ce1b844ce828107061c744f083131cee256c4ee82f3054a1ab43a389df1752126c54b8195031a1ee41ff8105160a1eec3e38a151616112c2ec821709b90ffe24d80f718110e0e6d389250502241c45c898b13721b844e58187032a06343dc83ff12b6028c36582f3165e0a9426684e909fa1f4c3ea8d93144a1f1453b8a150b760cbc43b82db0e12119c3ad84b707061ff21ffc9b9131624941408907139606540c687b90dc20c4c2bd89df07fe078c315867d11161f0c3d082d5020a080a33ec7070e1619f434487cd1d2d0ffe18989251172262c4dc873d023e30ec4ee86ad0b46179c73a8c13195a081465c8c3f089e1eec3df8a150f1a0ffc6534e758f2e1e645128b47187d30ee189864f124a22e44c589b91d0a0e7c07b8c3b1746012440e87c3187d30ee07b8ba3187604424e5c98b13720d7c3e987d7144a29dc3b589cb009e012465a88771cea1a2401087070c560c4a73ac7d314ee289445c898b137232d461f8b090a16047a446c88d06bd26766d38925120e250472689e10e3a0c642bd89df1c52262c4dc8eb5030e06540c687b91d7226741ac87d30faa1f5c5128b791ce9267648389411c9a278449288b9131626e4370899d0e0e18ac3ab87cb060e0b5c05184e909fa364c36785ff0ded3ae64c589b9111622143e187a11ceb304c4d48e7513ba168c5a38eb7840a083465a81e30ee5267633e86890d0e1b2c363830707fe1f2c4038757144a26723dcc0d7019e042408088a105aa1ee41014eb58e3a15ec4ef88b9131626e41af87d30faa1f5c5128a7715721dac5bc8c13135239d44ee86ad0b462d1c102820d18b6078c0ef804f181e191c65a80cf023e1a34584872b0a1226ec2ae84010ff13ac606d8eb09bb71dac6ed4eb391f6036c07083629d63038400a4eaf91e6244c03580db01c220fa756ca15158d040e0f1820302060b5261fcd39196929be37c86d314dd2b1e33e8ac68f9b30fc40346c78d961b1c36483070f9a1ff2755c2811481340e18c8d03182213f4754c6070df93a9e16386a3055e3462402c61318091d2e3a588049d4b03bc3984ea389fa13a46024aeb8da62baa3c4c3ad0f113a8638d8907187a28fe26b8a3e9d3f012408a4e9b8fc60e1a5dbc6f91c262eda189c6d306253a2674489dc976f2edc28047b38f660a4a681cd030df21bdc2748e9a9d3b14fc2b64e9b8bee38ca74cc4fd0c261bea74bc6870d8e1372658c5b50ae615b41c88cb09cdb1a7436e86db1cd902461c6809116513a561c68b43012302442424d5383ce354a749c05311411d1e3a38b489d231f941d14e8f8bde2f4a725ce630e0d37de5128dd486270c4c37c8df71c26392a348c5330d2137de6fb89e09937115c64d4e8d884610843854b0f8d521c6c14685e30eb115ee195857b161d13fe0a9815500e608f445384fe8cff2c0c5a4455b8ab619fc2b0417d85ce05f41764e8b881e1862744c60f186d320e7348c8312c53a1e4a482f712613a162d5853d0d62345c61985fb186d36be0f18c2c94eb06fc6d7417d82fa04b22bdc57b14ea1a245a44a758c4e16743ef857b14ea280a534c6cb0ef229a4384457b94ce221c3df878303ce16742bd87de800302fc0004e83874a2faa587c32b0c4e1c2c44588890f861e0c5874e81856a049c6b7801097af079c5eb4e7f83ce1de273ec5df059d38e60e48e389cf7075416344f789ca13da73cc1e70f7939ce0e38bef147a) (ReplayFast.packedGroup 6 0x1334267872306be061c0c6819519c2386c6bd8039006e00ec0914e1b80d63acc5c3815503aa049c1b147238b461aac3e987d5144a2ae46e08e6f051a168c35586bf18aa18ac6f486e7099e332c31187230ff137a62d1828d10fe21e443d87dd0f42202c418878d06be19a40c68c7b041600ec6e3cda71b830d941b585569b53168c14686ab126a226c6d38ccb0dce133c3fc87fd0e460d7c0c681950eb51c8e2d186ab0fa61f545128ab90e46324439580ef05520b426d3c87310fe28943ee87a106be32b40c68195187e047a0b3c6bf15b60a3435583590fa61f543eb8a250f8a29dc43a8b790e0e18c46658d8916261bac30f86510bae178c2678a75131e250c3fc81671212263c45e806b1b962e1c0df81d5040a083442381df009202e43954d9b848216fa63dc0370216042463d8b8a9b1f234c35580b514fa040c1958c8a99e7049c613815494eb1ac453a4c8b99160bc418082f7060623544688021055a01ac6438b8703aa30ec4324c8b851a1afc35883590fa61f543eb8a7710ea2de43838b130c3e175c2f1865111d229d62d5853d191630da05aca7d016a24b44fa857b13e117a602a820a816b29f405a89291256247c48c88970d7e1aac469832b0fbe28fc445888511e61f7455c88750c62244c18a85e905ee00841568eaf168a2e1c45b8a75124d17a635f8ccb06561aac59a827f06b61bac6c48291031a366a05aca7d0bd227bc4cb89c5118a040c476832b147e243408082f106020bdc4a38021055a02d4653ceb1170e075400a8c3b801630ea080c32b0d7e1aac65c8cdd06b6334c0c68101194e21cc58986eb09aa291c2de870711161f0c71a41018d56133c22686eb10e628943c58107020220ca65cc7d3194f289471a45e994fa17a25c5c04f00aa2e2a53fcc6914fe31f22f4c6bf020615ec4758adb121617a4178830105ee251401082ad188f02d470d8cf1170e075442d8c3b824e309c6e88155187301cc03681790dba2fb2613c4e309e62fb674086db002117a6195899313820a3435f86ab161e2cd43ac89e70fa61f542f485eb144a1f1443a89450dd6133c5f6816782ce00825f6c90b016a33c4427415f8d7e2c4c0af8120979333741ad81651c8d123e19587d3144a28b46f4878b091e309a3b7c76f021d2c460ca805116e528fe0c88a3e913b14cc44e4aff9a122d3c5364adb860629b451dca3b1091072e00484f302b5008e03281cb0096008c623435d8e3a0c9417a835c8c5b1cc431685050ff929f638d871d13e9297637a852b0da2145a4c0c44b093a2602521cdbb0bde21e44188a1694030a2458c498d89aa2efa3cecdbb0bde071c3ce49818d56135c679884891c70c0c6f7484b8bda2efa318c3010c612126355830314b92106225849d11c51b963728a168f47133c37547938b2e363a3c3c49d07422e8c420857e8ebf245433ec30b11e5199e2998599188112d61868e4e85bf244c0ea81cf107d040e0818924842f07743bc4033881e00ca081c8e70656040c10b894105020bc416f89e3061a0c640108787120d0b7e473832b0206085c4a082810d561c6c7508d7703a20c2c3e987d513ba008451288751b8e175c15f82de87ff065408f42df986e39fc4ef4217862e0c5475089e28207040c10b81c713ba0b7c38d871d1cee278a16fc103042e071c4ee81c1038a1bfc0df832b05be278c73b8b070af6277c3588c370b5614f42fd860d1b260ffc01086cb165e1f4c218ca2514ee1de43c9870687ff1b441568a731622131c2c48dbf05da09bc0f842df85020cac473898b117226e435583011aee1d643e987d50bae17842f98a2514ee21d461b8baf109a277c258878b047b3a943fe421788be040c0df832b11ce250410b89e3047a1c744f08e4d0c122adc4838c3d07fe38ac37e86d10042140415282f5082a0d5c12587d3041e387a11ec21713c6250422f8103037e0cac473823d15b62e1c163802105461a7c15882df156e3a644348e2900e210c44f180a314fa13a404686671b2508f610b89e3096a0b5c11e84cd14dd12d610b89e31282117c08181bf0656239c01082a505be04c47268ccd1c52021c0518431830e2a541af42df88be241c1ff826185ea1e1a11ec21713c6250408181bf0da62adc4f08e290af6277c130823d0d5a3a22130c131002e333211ec0cb0656239c61e835f0faa086e50a8a44842f250408181bf0656239c45c88bb13721aac38d86bf1d4204c464c8217199a21a45c3807100420bdc0bb884d0dd213342eb843102b6092c12682611635085e473832b1d4204c435f871b0d56250408181bf131622e44dc806b00420bdc15281770435040e37f845f0656239c4c589b9042e278c355871b0d7e3a84098810300420bdc11e8c830fa61f5451287c510ea213437484d5099e059e1528166847b1bfc22f821713c6040c01082f711ce0cac75081310d7e1c6c355898b117226e44a082df199a0a940bb884d0dd21354267823d05ee1c6c4c588b913720d646398cdd19a638a452385dd13ba16cc4ce417790e605dc51281df0ef10b7e4a086ff08be085c4f1810300420bdc473832b1d4204c435f871b0d56262c45c89b90346073c15281770437213437484d5099e086c11ec7d3144a1f140b3c1671609086e2eb82f70e36262c45c89b906b231cc66e8cd304ea38a452382470bba06ec52489dc82ef)) (q (ReplayFast.packedGroup 6 0xa2c0b28bbc80eb06346594017866e04ac05a86b10206117c19580ef05e2005c4f585ab00ea1f4c5128813010a054c083810482a714f468b839f06d1021622f8103016a04ac19b892d065629f407782f1002e01d43e98a2513ea0354621873280eb1bfc4f589f5125a0a3453e835f030e064448780751906028c4a484e309e6075c65285fd186d01d648789eb020e075c16181d903a6219c093815302aa105403a8cd1010a020c1a48aba820f0ab448789eb0a7a16ac3588c370ade0b1c20780db09ba334443786a70c360fcc22e4017825629f405a892d066e0cac4fa828d002e0d7c3e98509144a04166108020802f04ac4fa892d0b461ab407782f114fa0cdc195828d1392266c464845f030e06440c68195020e1eec3df87c114ce285455c873b110e32b408281c3002e008405186cb066a133408f86470e4e113c155855108d904162d1828d195a2d4c0ca818d0d5a1ee41068205020a042c0f188a11756047c2278be30eaa12cc5bf41078b4627244cd88c9060e00841978b0510ee047c0838e7519590c1e2d182f11392266c46482d7002e0d1c3cb879914ee2ae431285e50bce1b1c18387070f9618ac3ab46258b461ab44dd85610d1a0e1465a4347995a3ada00bc2ad121e06fc0e382c71292005c26e40ef825629f405a892d066e0cac4fa828d0d6203bc4f585ab0a7a0d643e98813144a127c07b8a331746312c50840ef851a0d643eb8b790fa629dc3e28a25133623242d18cad0c66142401086cb054a0cc43bc8b0505b61c240ef80ef068d1426319890f0fb21e3414685a318b21f5c5bc8cad0fa629dc51289c913362324156830b0c4a17942f38949002e137416381bf03aa0814106886703be013c05c8cb511421cac58485090ff1137648780db09b9195614683590fae2de42d18cad0fda1f4c51284a300aa0dec1de86550866284465a4625921e1f5c5bc828d0b4632b435687d90f1a1f5455c89c913361ac433086690c3e18944a480170e5e26c42d88c57037e2e1c64c84dc8e5f168c35687d515721f4c512837b0866155c364c68d1969189635686b1038e189460e872e8c671f643c6828d0b4631643eb8b79195a1f4c51289c9133623240c880d50c66179439986890d920b4416787f901de077c39547338fae1dac3e98a77144a27244cd88c90e0e1c24315849f01ee28cc2858baa8c671f5c5bc85a3195a1ab43ec878d0ed61f5455c89c913363244330862b093e303a312c5a30fb21e343eb8b790faa2ae414681c71402179c30f8c56866f04ac47740bf854a1b2c14683590fa61f543ec8a250f8a29dc55c878d18b21de41978b0505b20b6c383870903be0cdc25b80bf0c4a17942f387328c4b2cb433481c9086610bc312412b816a29f4095892b11da040c319879586020bdc181894700421c8e2e0890c8c67265c35f86ab0aea040c1958a3f121a18cc2d587230bae30dc56e815d03ae0b0c0ec82bf128e005473485f30bc21f4c3ea829110ea00843758127099a05640aa84111c211c8e486832b138a231435f86e90eb20a044a381770ccb17040104633865628fc4868997138a231435f86ab020627a42af8ba10bda17744a385c1004205dc14886eb0fa6133c66e8cd318e6335a2e0c2ad061601ac653455f86561afc35586e917a61d644398879031a065413d8a2514ee20c43ad811f187e1c1c4288385039218cc2e0855e8caf21cc43f8a770fba2f245d74291854a1afc51287c514ee0cbc16d8707175e12dc1f041678d7e1ba453c887310f22894418877903ea1582095c0b514fa363c0958103065628fc479816705e20c0417b89130042085e1568eaf03f230ec16f4167865628fc355857502ce085c2eb85eb186e075c48942178a7a16ac35f86b10dd21d644398289144a29dc489870703ae187c0fc8589042e00820b3ca3f123e225c35f86ab116e249c374887310fe21e451287c514ee1f74418870706b20d6c315865705120a440c6807f0f2a059c0fc80210ef20a9416c81a703d907e64898eaf170d059e0df82df0ab2158405c8537070a2652095c6bf0d5602d453e828d025610742118c6914fe221444485930b4621d43c689bd0c62199429e893b0bae293a095ca7d1b1e1afc56d828d016a1bfc195816705e20c0417b80210e4616ac29e82ad03f2175c2b58c3702ba075c01882c3105623d4095812718f60d7c0c3815302aa105449e80750db602140418ade83f3117c37f81030a7a16ac35f828d0d561ac443d8c7b06be061c0fc81d7109e30dc2b780cb0c2217f41ba802f072e30cc25583bf14961b9c26685270a062ebc4428a15153d292e355887910162a7a0fcc195031a169c14686bf126a226c24f80f71b521d9c4398ccb1c7a292c51981f903c61ee45d54da981ee127c44d8575144a204c5258daf174531ee29e85ab0d7e1ac43e98a2514ee1c1c30f858903ba292a43dc53d0a961afc56d828d0d56315430f86230c56161c2c481dd1b520d7c0c6819510f6332c37384cf198e338443781d7109e3264070836e90f721fc43c887b0f42202c3c6820b18f619a26d4c6bf18aa18ac3e987d50fae1f645128a7710ea2de43c68baf1996082c3348037171605bc16a47238d7e2b6c0818d7b0bc61c8a6bdc2ad1212250c0358dcb170e075461d88468e471afc56d828d0d56168c62a86230c5636a46f48ccb0dce) (q (ReplayFast.packedGroup 6 0xc3437b86f91c2617dc2708e3286930c5c3048ab70dfa13c460843478a660a040e3898316750cde6cd8566866b17fc2708902817f117c05f8e8304cd0cbe37b86f91c2617ec270890305fe24f2133c8ed04a223aa05fc0bf002d097627a8aea84a31c742bd40bf9c32040c476888f11b6238446f88e90e3a0cac12888d7017e0bc417a82f311a2235427a8e3707390946369830d0dee1be4709839d09c223447198e730bfe2352042c72113e1005e0818017010a112c47789c913362324496845f016a26c42518055074a0cac39080f713e21ac42d78e8313d61ab42d2837b1a2a035406780d7121e07b459c811303ba1d9c3b487430b1a289429886a31baa373c185802083db06340ca88a1024609ec0f68b6b00e907b6450811f1cea0822095c2750ce904061f48266810b005c0818085016a040418082f70606008447982ad032e07e475781210982144416f812900820322080c1030e361afc469891f1232225c355845f123a0cac51f8101074a112c07b812b12521ac47418167124e2dc4281850b02ee065c01082a5160a227c5338531110e2eb42c3419791e607e409082df09c6116c48d417781ee0cac35f871b03a236ec128828710e61cf4512879114660b5415381ec82570cac35f871b0d562f9c40e8815102e1f7443a888706b20d6c589884d175e1c1c196809f0b7a2632080c71b0d7e234c48e832b147e1aac2d785b31252249c5218100824323cc489831503f23abc0cb82de820314cc2258d9d113e06fc15281f90041021600b8085020216bc35885750d7e1c6c35581030c9e117c6be86bb074a3a0c24d812105e20c0417b8303004235ec195815f025625fc4568939089603dc0358d190a62227c153816717460e8c3f28d390c8e01241c28d1482cf207440b87c3110e392c16a412b85ee008415686b10d560dec2d2805505e2112c07b8d15019604ac163415f855a0bc41d288ff11ea112c07b80550b4a0dec68a80cb170e04ae0df8d170a62373c3a187a102260d54106412188be3a0c2ba86bf0e361aac195812b065e057c09085a5134625fc456855f089603dc2f685dd0a9a154c68387f90ffa1f9c1d184950ec6207415382a90fba1d0c398816701ae04420afc71b147e1aac08189bd117a263c4d5894300aa03dc18a8d7b00420a945828177181217643dd8a25109a033c28287c70fa613540af41218aea117c741832b065e1aac09583a50e3604844d1897f115a24e42af844b01ee17b42ee825d1a0e0cd43fc80210fce2c141d18c0284bb1c6c2af85dd0bda112c35f86ab070a153c2aa825d0fa6204c53b8b710e0e141450f425d81ee334c1ad8cdd031a30b408f8d390ec5059e02780f706b633740c68c2d0ee61d8a090c71b147e15d435f86ab00aa0dec683825d089603dc68a80cf066a00841528167160a17642f687bb0842142c3e3875d06d6048219ac3150d7e1c6c35582ad00d634642988dcf0fba1f0c1ac82d503ea07742ae858b1ab220b212ec71b06f6341c02a86bf0d5624ec44d89350abe112c07b85ed0bba0972197c71b147e1afc35588ff1126240447d8909089603dc2af805506f617b42ee8d0704bb34543fe80cf01ae1cc467181df054e1e3c16a412b8d7e1c6c1408e6903a21f4c3ea898f144a204c53b88750eb203dc4fe8707075a17cc16a850504ba0f82080c103002e02d404280170256040c2d9810105e20c0417b830300420a4439088ff060f24e40eb87cd19323832080c5b30d7e1c6c355844b093e370c19581011182264c4d680f7060e25141408e690eb22c443e985f30bc2289440982d513fa078c5df43079216294418a8d0d0d4633c45a241018e361c84080412b810a005c327832b02550aae0ea8b86832f309c6e8807317d904ae0958153832e279a095c71b147e1afc355810308be2e4c0a982f106020bdc01082ad052214cc09589a312fe22b40f380f70896127c16a87bb0f7e1f043e18b470eba1e0c3f88dcf054e0aa45eb8e57070218b2095c4a300aa04aa148c2ad1216311c4a241538e36054c4d68101934625fc456810082a7127c22586bf0e361aac02a837b1a0e1c8446089c1132603dc2af8d150bda177406780d70ff2338c39581df054e070c10487a10ec104ae1bd86ab08960e841dc87eb142a2ae437240ed832203543b78848810b040c22f808501da1ac45b18e8281db005c042810307520cac095858501d904ae2d9830105ee0c0c46a802111a2213c6868c8681db1afc38d88eb111e238446f81e70b3e0e8424e8d370a0a03b45e481078fa6289451680ef88de15f2076c3a110922604471887306fa0ddc0688a2d0a7215f2042c017065602142d786b10d7e1c6c35581030c9e35f435d88e911be0e9424d85a506f626043ce88d111aa0c5407682f700420ab40358c871a322e1c34d81d510ca309c40040ed8e361694355837b0f3a235446888e111b6223c2ba86bf1a0e195c5898d3d0bda2c543ff80ed11ae0a443e987e906b22f241458a69086e07ec1de40ed862a15d4156806b190e34641638531037e157450f80ec810b005c0818085016b35f42238584810b040c04282f106020bdc18180211af62e4c15686ab11d6237c46a88d10a66079c1bd806b190e0b1c0df855d105a28b43de408586561afc38d88eb111e238447488df0b32123c1bd83a106b20d6c66e89811bd6) (ReplayFast.packedGroup 6 0x40c37f845f002e019400080b5069100060328001002e040c22f892b11a602fc0108325011e12ac5ab892918be0a9467b408f817e008449586ff06ee0cdc0478928817f1b4c1868cc30dee384c27085fb18c1023e5ef828912260c5c20a4065811e00044938103002e117c03280b503b6247401084a306f61b2c07488f301aa02fc5d48929054a217a05fc0010206005c03280e911e6023c05a891d017e249a074c4f5063232fc1ce40bf86f6128c356819101aa353c63140658002040c00b8065004202fc17882f505e623cc48984f5073a13741e38cbc817f040c00b800100ca0084192892b0e3a023c22f82a517ba1c7437088f30eee13d430b40658da60974032830d0dee1be470984e10209023e00088d280cb1b4c1888e2b09ba17fc37c84e118c100060818017017e12ac5ab84b3016a00045b18b650b6a1a5456b806505e20cbc1ce8bf480cb023c186831900420da452a8064811f1be437b8e1309c217ec603801300220024542885a8003005c08180bf09562d5c25980b51c3a117c04780210d960c9400082f105ea0bcc28884f5073a1bf436786d10bae302c38e828d1b32251426e8a311656004442d4001864a1b2c08184ab16ae153435680e9000227bc29982a516921eec225875c80030c94365871d051a394c1ac88c113261f4c3eb87d9054a28943e28b790f1a225458582db0ef22c146568c59034e00022a6c9e71ca627a2074c281064a040c35680e913de14241b484f506321bf42eb8bf08a13064423a40e9838e0a0419286cb0e3a394c2f38b2f14fe230462a87d30faa1f5c3ec862b0f8a29dc5458ab916f21e3438482371882083433483fd0d1a2e2c0b582da811f1b4c12e830d0df21bdc70984e1055a04142ff8011001205f4074808e8967040c05f84ab16ae02d413343e183aa0052032c9471ca6251202bc1c705020c9438e85a30bce2cbc3ea87d70fb22a2c5bc878d00c608dc106866900ca0ff402b874b0869041630c85cd055a0bb40be8005001e030c3db40bf817e040c00b810505371bfc22f837706920cdc14d89ad150a26ba1bbc2f1082a0cbc0108bf505e613d41ce8c530dfa1b44306893c865f0bc4369825d065d0a6e22f86ff066e0ddc1f08021082a0a6c1b484f5073a314c37e86d10c1a301c008800900260a345ef885a882b183c0eb84dd1506284c2b886cf0da239521f0c6d304ba1bdc37c8e130bf6138460389030e3a2bfa1bbc319061a0c5c010829b06d32434729890a85370c940c88d0906ee1dac38e87d70c9a251a082c0bf0206005c22f81050536076c010836905e20bcc20a436988be076c0108369096623fc27a839d0dfa37fc368860707c112ce20a81db14aa008220ac6e1186a24e436786d109ba0f860088009193d0da618c831711fe295449c429b8206005c327845f03b6008414d82f505e60bc428884f5073a1bf46ff86d118150a6e22f81db00420c9432783e106d20a6c36786d11802357c71643e1854a0c9402a864f0d5a16941bd83e10a9a12cc27a839d0dfa37fc20a44b3896623d455b84dd0a1112ce02a84b28a9b015463c84b385022904548879686d30c6418b890912860644684828116a1076e369830d055a097455b86f90dee384c27085f70022002400981db01d20b1a082c103002e0da408282f10702008417a82f311fe24e427a839d09ba28c437e83c70da22cac008882687030bc4369825d0df21bdc70988ff09c20bfc49c8b2b1ccd04164d7828d0e3a26ac70c80bf0206005c1958b350fa61f543eb87d9144a1df45bc878d195a041414688ad12fe268c369830d04ba1be437b88ff099a175c0c880d50cd2051c04c83fd187e38ba1b4ce19017e040c00b836913d20e0417884b300420bd41798909128613d41ce84dd078e1b4471644b385e21b4c12e86f90dee384c48484e105fe38b42ff894287030a3438e810315fe2cd448487d309ea2bac5128cbb00410da6081801706f60da417884b30702008417a82f3121a251c27a839d09ba28c41e386d11b5512ce178837b0d5a0cac02a84a30206005c370845f0e3a0a3467c84b300421b2c17a851109ea028c37e81870bae0d7c60e8c290fa607242198a2518ce21da288c2f117ea137428483358df20cd437b45098d9e1b4448144dd89e21c92259c4a300aa0a3467c837b0d5a1b4c15686f90dee13342eb8c1d185206fc0e481c308660b1c0658b8108ce078c408880d0e86286c0888dc115410da61bd86ad00aa040c1b4838100420f8448684f506320e7437e86cf082b1b442eb8c0b0502071c5bb8a4087c30cac0c880d51a121d9c3b4876b144a285455c87d70ef2308c0fa83568703128c369830d04ba1be448684cd01aa272c68443779a122d3c628436986f60cac02a84a30e3a0a341ac8cf90faa1f5c5a387ed077a0ee41b386550e5d0d5614081c717e21d1c2eb82a50dee0c34010429b8dee1be470985f709c238b205fc0bf0206005c37f845f05360d262d9860114263a0c590856c8537040c00b80bf06aa235c68188d10692235417f82810656237c47088db0dfe23a435685a506f6071c1a388eb0d622ea42d7824108960a941b48357030e064c0c5829b0bae15844168837144a1ec47328065046d0a6e14d84f109c2148c31c8e3285371bd434d8c110b0e10ec31f8a5d0cf6020c14d43698fa637dc3ea43558da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c0c888f308f6367c3c7c45905bd154602b8925123a165c2a881870322129c47984a107420394277847b091214bc294844906ea10b42818b908aa314cc2cb878f0d521c6c44b8919094203dc1d0832b17a605a46c2835b0bda17740f481eb009601443e988131a7d059e25887bd02ce26b458789af0fce26a20b3c7bd00ae059c258445188f624320b3c3a51096205c4c58167037e071c58789df13c2241c3fd89410b5e039416383a70d4634620b3c0551002277c4f085af09421aa435f871b065603dc2a88d8502ce22e43e98873031a065466e86e91a7a17b466a8bbf08a2124a40bc84b00aa129c42f87e7161e015438d890d102e0cac07284ef030e07442448ccf04d2056a42fc71b174e242c07284ef065603dc24481d11b0a09a44a28187062a056a425c0550e36064440bc32b01ee12846c248018d521c6c2f18d5d1b2e2c4a3f3c4a717511d3e354871b0bc61d3c53647bd80ae1aa435f871b0f7a25fc456832b01ee1e2c3dd8a2514ce21d43e988870dd234f43e5ccd319ba212c5d747bd8e42015a3dbc45903aa0dc23c7c423084215e220cc43b0c1610623c4c6a906023a3a258c4b10ca300044e844b18ca206fc02b84b10002269c4ec89d312461c6c0e3893f0f120cac49180550482126c07b872113aa16bc2a887670222044c0658191120a0c54753465180ae12c400089b5130e269c4ec89d31246090402a871b0d52169419581d1127e1e2424d865103aa073c07b872110c2275405c86b10b5e345c2a885310ece1e5c4168113041215740c6819506fe22823c4cba90cbb1c844ea465186560154120849b01ee1c844ea86b10b5e15443b387970222044c10480cb03220774482858d062a1a8c163455181ee28942ef8e6305a912c62588001037e29f44ec89d31246275c35481c70bc60a3449f8b0f14f20c0c4ac8905170e136e0358c96896329f400089b5130e269c4ec89d31246275c2a886bf0d52178c6ae87970f3229dc55c887518b6184458986e706f20c0c26d84b106562eba2fac53f0be900c6018836c84e313b413845899866161c68b85c9186d13e634e86db0dba139e6b38480859f1afc195853d0b561ac44b087d30fae289453b8b790e0e187c2c481dd059e1a0c32b85d70ca229d2138ca870d263282114c04d1d25015e000805683e708a467685d504e207ca247c5330f1e2d2202bc8e500ae239a133c5c9035e306a083c1dd1835015e08388ef11a6129c276826705820c5c1868319151e264446a88d711a21a5c35d80570a4223a202bc32b06aa015c47585af11d9099e37c86fd0d3a30442078480820f041c473415d835a13e4273858a820f1c6c19588d3094e123c0ae842704ce23b405a85b311be159c35d88eb0d2a0e840f3859f14a223540838e6884cf193c32e853d04cd109e17b830111ae213c46a415d894e234c0728779058623442a083030cba23b42d98a490ace057446a88eb0bae079c213465d8e360cac327828d166a1edc13387d30d06286435885ab0b77289430f8e70891f129c38d832b11a623a435481d111aa19743db88ed016a2ea447587bd091e1a9422c82f1058e073c0ea8864891f23a446f85a50656074446a86a90d7e1c6c47088db111e123c66e835b12c2061c14586170f7a115c71985bb1cf20e8441d8deb10ea1e245e447bd91d21aa42418e59099a2e1c58e88d68f6f1c6c195864f1916099a32ec8d3065623a40e888d5094e1afc38d80e501ce1de416182c111a20c0c58788ed048202d446f85a50cba1f4c2478a7711d61c1c35885af0a8a312232ec71b06560d6c4b0818704ea35145e783991c66197458f405785020bd438e85a3166a015c3cec5e7038e1f543eb87d915722de43c6855b041a0ec433441d1850207423c8c6bf0e362cd43e98a770e0e188c5d787d90f1a1f5443a8a250bd6105437686690d0612c41fd843305a205bc66247898dd613645df477d862e2ada032c6a90e3601923bcc0e701be219201ec599113900ee01e803b0af91dde0c88a6d19820d822e9c5d3037615223b7caab0a99177e5128a770bbe28ca3b1c647017d1d6610f81bc8eab071c60e474b818e39423a3c009002631da399c68905a11cbe53b8a250c56078c73e4725844605f213cc2790e49008e06980228d8f04c43634037883a00da332c5970cc91c9618087888dcb1694526402386fe008a363c3151c3500de01b8b8a8ceb0cac4f246658d5a307a32bc71b0eb119563548b3c8c9b1c6c51f463f86d6338a0e8c71b03a118e62cb88828c6701ac561431b861e33ca043c31b010d18c638d86308c5b1ab471c46258b322f5a30bc4eb1b5918463548e168c1f0c3c61345bd807a30b22c5c30f17d915ee36686f88ac313a4577455f8a822d6a27bc4ed09ed15563578e208aa71acc5dd45438d66150a2a8c3ab1c4d0e9e1578e22848309041d34269882239aa0f8c26903e111b6345846c8327064c1b0454f9a720b422a6c19101aa043a259cc6f18da313220ac30105122d0431843ff8b82251a1e3c29112bd026e01b809a86d30c0417b8665128d0cde0eb81f8865f0bdc7294311946633fc5f3425d8ada2fa430885fd0011069e251819101aa29845b3417789562d5a081c319073903a62f78177031a2f4a05fc18d07fd023e24e8b6680cb189c2f186bf162621cc53b832b0e0d005e3ac89f08003) (ReplayFast.packedGroup 6 0x181c6c9447d830224940c0847d0146015470c88e3042a06fc714820d0f2e240e5128c20842b039418c84fb0429238e02a8833187a38a468241818146129c276880103021c7428887e711ba238c3fd86cf0da2264463082c11d51238e45e819105ea1c8454b82811289237618b8c188a2324ac4868055094203dc0c88b8d16090606051880103b6227402a81810fce22f40c88c510a221f4c5d38a2519b522f6390890a8a231b2c45e835b170a144245ec4ed094e1f4c3eb8a770ed61c2408a8503019614945998c9b132210ec1cc8a090bee002244ec8f318a203dc3e98895944a2c12400c4a702061a7423d418189420154365880103022432400ce1900aa0a3467c888b0322242444988fb0a2203dc400488b89da129c1af87d30fae29dc3b58709022a140c06585290a4a2ccc20380b301fd028e44580a30ca1222e00089a68147028c38e879d0002248c4e98055112a24fc17986530322241463581030632222a44ac31709ba2adc3678ca28ca70a043298a408f3b00044eb40a381460004491805509421e74081831909ea222e36786d10dfa181c17c479d920a06060c882f50301028e0ed86e10002248c4e989d71c320a34444890518d6040c18c80a30dfa1b3c368818705f20d7c309879d127d2226146826090671c744f041db83b61b4c1868833110b1bdc37c85f709ed20ce369830d03b6273c70986f70df2139408285ff09ed076e0008923134e128407b805513a2248c369810303b624144eb81910e3a0a3440b47fb924a24ac25384ed1412270c30385f7166d11fe156847e8e0f128c5af870b019e1cc232ec5f30bc21ff2226c4cf089a20ca2c4c2f7064a1aa435f871b0f76289453387c710ea1f4c44382db1a7a2c4c4268c51175e12dc50e4369838e0da223fc30b14b1059e3a087ff086d005e00b89e3002e00044ec816700ae1bfc49689b1074a1c844f886b10b5614f43f38588866f039c6e94017802e059c02b83370ace1eda23ec4a113510cde00b865d0d7e1c6c0b38057074a11fc0108325124a13e435885ab0a7a161c2c68d171a32187c2b781b7066e1c1c23e888b0fba3914163447f874a11fc3dbc4f9124911fe35885ab0a7a161c68b8d190ada15bc54482b308fd13e64d4872113bd11fe2e486a70dba359a19bc6bf0e3606441818a7b06b50cbe2cd859d12390b3e07b87fa802f19740b38057002e008417b8325094e1afc38d82cf08fe24ac19789290d6216ac29e84310fa62584628828911e60cdc489447f854a129c5438697146611ec51288f30fa62e12197c3250fbe2f7c44582890fba244c62881d71b3e23ca167c2f7064a129c35f871b065e1ac42d5853d0fce0b3c21887d31cd231444a3890d066f075c6cf432f85ee0c9419b832f13de0a941468a9512c10cbe19786e2866f129c2d98a870d2a1a5c528847b09f1005e32e816700ae005c180830305e2129c3db847f05221c8419b447f894e1ac42d5853d08fe23d457283a51a2d005e253871b002e1f9c2d98a870d2a1a5c528847b09f2247449488f30656128407b83a103220d6c3e987fb944a204c3fd44f989f225142ddc721127113e638d828109f226b45d3890b01ee01540c88b7289f30cac1408cb912c1005e253871b002e1ac42d5853d08fe13e4489892b051217ac19589610cae1f4c34185bb143113e625386b10b5614f423f86bf0e360b3c4a3832b05020d643e98a770e0e187c1d28586859f1c6c14682ce88ff0ab40eb884f0ade11dc23f84f90d4d005e35f871b002e24ac494862706561c1c44587dd12c20d6c1448191066f0cdc4894017802e26bc39089ee90bf064442f4017855a0a3400b8251135a251402a85a703ae213c4b080e701be1f5c42d8b79044615045794017851a1c6c2f58251135a27044c980170b4e0cac4b086830fa61f5c3ec8a2516f21e345ac8669086632d232ec16700ae1974441c0011245197674180010cba269a43dc00113ae21bc1808303127e241443bc06b192e213a437c28d0e362a1416789d490bf1f4c1ad45518aa2120a071c0e302b5212e305867a89631a0c168416782ce24b40b380570962278c4d8872113e203dc1958055094223244cd89c913d6129c3f38a7d13ea0a3440082f1102e061c0c8890f01ca13bc0ad82690911205e6ed8112900301542d2812303c60d646c28b110fa61f5c05f8a2516f232b461f436985022dea0b3c16709620da449347fb9a2228ca1b4c36905e20bdc180830300421e466bd89dc86d327744d5805700aa128438d86ff094e0da448480e509de12241348df501ee1c846c289e7030e1f9c0ad89e91c320c5414689430246078c3c84369832237d40c0c0f71b09059e258816705ee00841b4830306020bc44798eaf03f20b7c22c81271cb2237425380411bce060449b436982ce0bdc01084b106d2015a3dec9c71b6d0da618183690883241c17882ad14b2039457b806b03aa05744344369874a0c0c18082f1094e03dc3db80550b4a1c8425082910d621f9c3de80e515ca13bc1b48489037e0a3413484411ac11ef619586a90d7e1c6c44988fb120224342f1828d18aa048c30f862b03ba369c2c886e70d4215142668483138e037c42c47b7855a22bc49c88ff00d635cc3db847a8aa312044e380dd06d9059e0b384b100ae154449280e9894e1aa448f889712521f9c07488b71226)) (q (ReplayFast.packedGroup 6 0x1104010403d93c624944ee871b00ae1aa419580f71172262c4ef878b0f76289453388750fa6221c69e87cb162500de00b8251095200f435885b1006e2ca429e82c31a2e01140484037802e094425480e9006e24b417b830106060194010403781d2005c01e85b10d621bfc02b81db016a29f412884a9006e232c4e4899b119227d44f5828d065609c41af81870322243c57284ef01ca11ec0aa81d11696115c68b83bf18ca149a138c5a304e100de02b8017016a29f40ed86bf05ee0c041818795004235ec146832b0d52168c2f18a7f01ee315430f862b006e1b9c4398879144a20c47378dc6806f16c430e828d095213340e88c1b03ba0b5409187bf144a1e343e9866906be0fec0c6803683a31a842a287bc81d300f42ba805704a2074449680e9124d074602b8017016a29f40e889c9133623244fa89eb051a168c1958b3504e31f4c3eb87d9144a29dc2ef872f16f21e345198623195a0a9c58482a90e561414285873d0ff2179421541d18aea015c00b80b50952076c138899713d20cac0e88947064a1144486845915ca0e9c1f043258d520cac07b819106b62f4c3e987d50bda177451285df10ea0b546928e5e84e3015c146827100420cac1ac89030fa509c614680170d62015c25482ad06562c3c4b088bf0fa61f5407b8a250bbe21d451982d50c3e2c0c0ee84cd18361a6c2a28e4315cd00f600b81db016a0944254845f075209c401e82c58b6a0e341e783c9007e02bc74a80e700b509c616286bf14fa015c17b8301060600841e3832b01ee1e5426880659132244c479812109de0e9c22b8550807b0b1401e892712520194495403d80ae00f413880210656265c4e289e9054a162451942c586d227d201eca7d0d7e09c44f789e9007a079c19580f7128e0b542e08a2510be2432138ca85161e279a128c651002e02d43ce801709560004491825116ae27520c0c0010301076e13881db00ae0c3418b831900420d24492427183b6278c192835d058a005c1c684a90e3616d40ed82f100ae24944f08d1304e22504266828106560d643e987d5144a21d45818a3286bb076c4f1832503b6117c4928057131626e44ee80f7065607444a0830900420a942c48b04864b076c32842c5802e0b142da82f1064a12a435d82bf1bc10c96000835d13b10b160ed801700ae0bc4328874507a600841928315058a277a192c3250e3a0bc461e835b08fa0da21e9c30b0e3a0bc461e830906560d6c3e987d514ee21d41b483d30432250a1b4c92d04a227c210cc6bf0ee1076e0ed801704321d14178805710020c3418b80b500420da44f7892b121a14244a34369858a36e4196c26112150b167298cc117bd08660ed801704320afc2da84ab058234d2138c38d0b6a382c24486a1058a2b1210cc057002e02d453e845f05e20da401083250d9609c420a89f5132e271466789e918a21aa43e987d510ea34f4374884d1a4a17b426687fd162a1fe43d387e104321b2c25586b10b620b045738430843324ac02b8c510fae1dac3ea8ab90fa629dc3e2819113d223144cb86cb064a005c1d589ef1c3a0cb42998709043201246a080d30916043210cc3870aba070c10c8ca8882b09c41b4802100ae005c05a8a7d082a252418a890f111224b223ec6cb0fa61f5453b887518be1dc44f344158d960c94178841508fa0a341ac87d510ea1dc44a18315121111f6479831512251056365805718a21f5443a87711112249a138c36900420c941788017016a08c418e80e516960dd413889f513d207444954271802e02d453e828906b21f4c3ea8ab910ea09c44f5892d0bce168c0e3855a86d30bc400b80b506160da41bb8909121e243435485ef0512195a1b4c30905e2015c00b80b503220da425a8943128e1d3c4894369802e02d41b489f50f1227a21e9c6ff0d7e2b3c6fa87df13cd0da600b80b514fa0a241b087d90f1a1f5443a8ab90fa609c44f5892d0bce168c0e383690cd228042ad8047085a189c1ba83d313e109c651280570dfe2b3c31886831bea28ca0edc01709560bc41388021016a076c18b8001127e2d5c4eb828917be27520edc017016a0bc400081db13b2275c1aec86f1245076e1388021064a0bc400b8057016a29f40ed800113b224144eb853b062a105449f41db8002076a138c30d04e20d741bbc30b061223d21aec27100ae12d4184893f06561932138c271002e00044ec80b510f6248a138c057000227644e9830b0f12064448241db93b2248c4e9874f13ad028e02a80a28303275412889d681470bcc32940178656005c02b80a3030200840ed800112460d74138892486bb076c495871d124a0004491880111390a6e34e86cf0da2139a0edc1db05362c1c18b83190693241c57e89408537076c1d286ff1d0a1eda0edc6ff03b60d24138c4a704e1076e14d83a50dfe076c4008e8506ba26b412889ae86bb1b2c02a8511117a1c74146819106ba2e9c44541db874a1bfc3ce85bf06ee394c4ea41818302000449186d3061a359449241818da60c345838181074a1bfc74284f88303359414d86f91c261bdc27085fb05f1028e195801700ae076c01080a30302247447189af135213b423e88dd155d238e14689a908fb200413088fe8303028c0c0847d124a01544718c3d13ba241c17a865312820c5c46e8ab70d9e13da471c4fb06322a6c6ff86fd0da2) (ReplayFast.packedGroup 6 0x11cc40e80cb0e862d1416381130a92075402a858306e623dc457418186020c0c01b80ed88be0302056c15b03aa2ee425f80ad1309016607081d9058d007626a81a8803300dc18f8019030e064400e807506ee06540c682ad064e016407688cd133e252c48881fd0fee2aec162884501c22d12076c45f055a0c7c00c8191003a0ddc01b818700ea0ba43a580c10fee073435380ed120e22ec6668abb1cf60dca076c0370032061c0c8801d00ea0c7c156837708be03040e682e90e961a9c02c8327069206540c68da51be61c44281817f16e220743e180ed11f6224c09681fd01862d1416240ed855a0ddc1738221044e1fdc55d80ed0bae060410086490bc614f4162418186ee02d431e81810522051e390882681db0c6c35586e90dda1a2436084cd09aa2cfc3638a4681830ddc15688f500ff0734033407586ee1b6436d86dd13ca252c4888aad00d613cc039863302ae030c070884480d313cc0398bc4803b01a41188019069e06540c68191055a0b5c18f803708be0c9c02c801d112623340e6830b00cf1b646fc8abb0e220b9c22e8b8f03761a9a00ec6ab075a0c6c07b849f0eae01fc3a0875b104a1e943a687ff0a1a2dc440e881510321d0c3e187b1142a1d9400e85eb0be6197421b8cd719aa31341b38365016a04241db897e803b1aac1d686e90dda1a2426a82d3003a077c10e401d846a08cc00e806680b303dc24f8327032a063401b887310262dc46758ba30eae0d9c412850d07b20f7c02c4069863e00641a7832701ee127c01b8191007206540c682ad0cfa246417482e7022e083c03485f30bc2016418d807480b303dc24f844b064e0654355887310fe21e451288130e86202c5b88ceb00b212cc05f86c3099e035c3238d39028e297a034c919032a0634355806906360eb437684d500eb225c523406990e621fc51288130f6233ac11a823300ea02fc00e80691a720692034c87310fe03043d8872b046a00741194059893e00dc1948b7101ee14345d1882306ce208200cc0190d5601641b087d510ea0eb43e98813093e21d418d803706522dc407b850d1746208c4128367104213541b4405980320a0412982870d560ca4076806910e621fc43c88130e86202c225849f01ee291424a84650226035c02c40698d560c6c03481a98be61bb20a3c1a905a503b6194801904a60a1c3558037099e1354034887310fe204c3a1849f16e2320441440698502246444b8278803307ec03487d50032094c1b0406989ae0354355821a803307ec24f801880731b64497401989ae035400c83610faa285443a8ac710910066076803909ae0354170887f10f21d0c3c0880b022a051c233809d0032100c03442e181da00e426b80d510921bb456388110e861e0408a8147013a0064202806881db03b43438be483f70c9c194849f03f50b161bb879084031c8c4f041fd863634f452384d50bda1bb20fdc03703f6320446681cd0ece204c4d08df283f707ec01b831f069207f401b82011a9a21fa100c757104a0c6c286844b01ee11ca0fecc8d169e334a0fdc329093e0d7401b831f069207ec439887f10f2202c3a18a250d5607f466487431902047c06b8d39019e228417041fd99021d5c4128813099e14345b841fb86ba00dc18f834901ae033c0fd83d709aa228458186ed08022e943dd82e083f70c6c1ae8037063e032c1a48377055a1aac0fd86eb0dda1af436085d705d20b9c6708cc7024a049c1118b45198a178c66b8181006a0d8c52341fb83f632043b3881319d507ee231831b01ae033c06580370eae209428680f703f60d8469187d283f70c6c3ab88250a1a0ab43558b71103a20543a187c31572044c0fe81fb04020b4c1628773131e2d1449a435d893e00dc18f80cb0692334c3eb8b790516013c1bb82ad06ba2dca1b4c8750636285435586eb0dda2e9466486c108021cb21aec2cb1aea080a1a4c37711e624bc71f832b85be07e218dc6ab06350c9626a871486371b0c3d142c58c7e1572138c39f059d099e032863f0aba2e7c2ab42518db635ba10ac2ad0016036c6e88c390635076e6e880730b150606001807103aa3922083ce8706022be2074c89911e624543e68912815f23bc213830306020bdc46888d50706235a032c4cf19b1016e005800310c9015e2a08e42806f015c00b81db04a212a402d892500ca0cac01b8ba9106622ec4f08e29015e0d7c0c38c3d09f6039410a81d10906056c64d84891322116401583890df621a41338d92815f03dc4dc898b11721f4c1388a250bbe277416a861f0a7a041a032c01704a20ea401281db00b600dc37f8065106619d44ee89df1b161a4c55b835512810196128803703b6005c03280af0c9e362c34986f90dee13942fb892105fe302a057c01704a2076c254803701d2015c00b82510752009402d8c3d0dfe22e44c589b90cea278471489dd04e20d7a032c057002e09441d4802503b612a402d8037015e0194074c4fb01ca264454d4025895216d401240af84a200dc0ed80171b161a4c4424065987a1bfc33a835b0fa629dc74688b913162784714827113b9016e01b81db002e12ac05a8b57007a0604441403d895613b46b2869d0d9e1b44013c9c709020e246a34025871a0f3c1e480af00b6009c0128d34806f005c1288745002e0944254803703b60ea44f18065058a00f2032c2f70606))) (q (q (ReplayFast.packedGroup 6 0x2afc05384b91c0505ae18582ad0db222ec07b849f006e073400284f90752277c2db81e70f161eec3df87c1144a285439d878316a61fc43e98b710a061c3c389861f15aa189422189dd03520a041ab816b02222834101416b893e112c023810914a60f3201cc039024101260b7850c807305ac3558005006e052401081fd02ee15d401b80050292008424f845f1d0607ec4d7897f134622b438f821b00721f4c024804f144a0b3c61f8e9083f703dc24f844b0d56001402a80390e3e265c4e283ff13d20a041bd8653038e34540c681950f7100e607b849f000a36140c68195043a1f4c3eb8a2510260b3c3b58a3305aa00e41b38111055207ea10ec21b1cd20ffa0a4c6ab029107f607b830b03fa1c843c587bb144a2ae43e9821b07fe26bc68d8cfd13d1086e38f842883fb0a440dc89ee82d700dc0e68241016a163c0b541a18db20ab40d0416b8d56001401b816b01ee001436c82ad03fa22bc4d6878b0f821fc45b8850303431c3c389864115aa28140d041fd86160ab436c80f7093e001422f872100aa0a444618993138208c41408067067e2b5450280950342140c2ec8b71055220743ee87430f860d5c08882d5031a07ee06b88a08397178c53c41a9928222ec3e6419796923524615413d827a0ee2090c12111e505ae01081498d8a127c22580f7054a0b442ec889f0f761f04210836b0f8e28543f882d905b633ac0b54121924a06a400281210042225c48c891f12560a9438f8a91029104860d486ab000a24ac0dc81210a1e065a0dcc71f051217ac1ac87d30faa289443a8d0b146506ae0df8d9c83531aac0028925048202d40d4858f123a1d7c49482a5062106a607b8037039a001422f8241016a163c48e892917ce207440a87dd0e861f0c50a8ab914660b5415182a9054a0a9c0f580210352019c118834883531b6405a891d1132247c44b8919093e112c01b81cd000a0cfc56a8a05012a11140d0870d0352063405f89950c8e0eba0d4c357021e09d406586790cee0b1c2d985d7037e36d449341a58c8e2f820d0c1a109c628da0b5c4b702d617140d5850d1046191c40f41498d5600143e9887306b231cc0a441a18e1e18ec05684f319390526192831b1311006617882f305ea2af2002c03700320c844b2800513f2007c18f845f034a0ab46df830d029204a470981a10ded069601b80190642259400289f9003e0c7c156830d0df2384c37b84e103431dd455640ed8642256a00cc01901d9060630384fd15a5057e38886f9097a052e70986f70b9202b20a4c30d176d05062e8826d0c9100663578037003e0c7c389871100320ab46df830d05ce131470985d1015b0fd4056412d862e2a0a092c3191c1104060dc846081db00dc0e680050642258c156809901ee127c18f845f0e26140c5b8881d0e861534487830b00ce00cc5d840ad80221d1a055c5a3038e081204cc6cd0db2258a03fc43d0532212a01cc421007101be2d78b9480d3089c32440598b32346c0e38de3106d00e620f8d50800b001400cc3210041001618f8005137200dc0e689cd0842107c355845f093e006448080d509ae192a00cc6d90e220ab4185806711620ab41858df915760ba4173812504da17440498a050fee01b467281cb0fa1001635580370032001436c803913ca0b3405a89b300d200dc00c871f000a00e436c89e5059a02d44d9805509461b7436d8aad07ee233434d835106a60d34156845f061613cc193832900b227b42d2837b19be1fcc1de8167013201bc4a5803307361062037c1c70f5901667418100800b0d441a686ab063e00dc22f800513ca0b3405a89b3125e015402c80699222035426b8d0904361da202cc1cd125e0ab41858abb05d20b9c1078069108a00cc02c894a80d306ec3a586a680b3038402c82c713da06fc2f78a4104662a2c3cc400586a60d3438f82ad0d560c7c01b845f00d2001418481cd0e261c44037800f171e0bbc08b807f01aa135c0a0877f1016291203fc1cd0e2219f4483890d016a18f403ac8bd11fd01be0e682ad00ba0bbc5c781bb0d4e130422e405d898a2a4a002c2ad05d20b9c0e687130e2213140bf826d0ba204b4007822d000a002c06180c712d2024c5a282c70d4e01bc11c8a210b0618f435d89e10956017428f4069855a0c7c01b8131061637e455d82e9024a01a411881cd0e26069428a4069855a0c2c22f807e8067038473d401980320c0418182f1055a0c7c01b80330db21b6c36e8075119e27944a58911155a2814035822105ca052409382c703aa0f92019c01906020c0c17882ad063e00dc1738033119e27944a589110fee089c1108df9157621145568a0500d100ce156831f00320bc4174830106061aac01980ab01860bc447a82ad168a242424f845f05d21d2c1738227120e00dc1a481cd058e1a9c3888a210b0623dc0af40ab80320c0c01982f1060223d4076890680670ab418f801905e20ba417380371bf22aec09280ad0292052c05587f7044e08840d4803281db0d2c0d240ab86020c0c0764033917621a46c981a1163607540558033130902b6156831f00320bc41748125157637e417383030dc2117c0c087f7044206a445d8ccd10d2024c03880ac83530c7c00c82f10696060455d830106060696156831f05ce089c3fb845f05d21d2c07b849f089600dc1a481cd0d4e37cc388850316e2) (ReplayFast.packedGroup 6 0x73404289f51192266c4e4800500820084152892d0896127c07b8a330bb21efc3e085030e761e0c5a980751362278c67e817713d627c4356848f0c4a1af439c407580aa06b4089404193c60ab44fa803905e205bc48780f511ee048201ac03905ee00840428035018200e41818907055a00e417880a7006601ac24f80750db20c0418186ab000a117c45d82011c523334434871f170e049c55d81bf190a13fc1a085e3030e01045b7835f0192277c3e986a10b6209c468c40c1924a00d6042803905ee008403a82ad006e073436c830106061aac178800511ee1e540748cfd02ee164c38f828d1af60a442f18b6f037e0b1c065803511f6224c48081a501ee140c3c5870f185e1efa01ac03905ee008415682f10d560c041818cfd1af603a40bb829116de06fc16380cb0956001406d80e1018201ac7598ce5006a127c07b81a50f16223428187bb030e14a42668d7e818300e417b802106020c0c355803708be226c49a80c1127620ac0d2833f068200342818a050e2e024a03ac07500720c0c49289071352029c4df8055055a00e4178803300d60c0c002845f117608047148ccd10d203dc38f8b87024e205c0c384fe80eb00e417b830106061aac178800508be1e5438f80e9051a049447d8893120223fc03a844b093e03dc2d380551af6048c40b837b03c6077c0a3412580720bc40748125051a0ab4002845f00d600cc0b5803506c61f44413844b093e03dc39085a700aa048c1e3881703c6077c74180bf1af6191c1bd8d14824b0a3401c82f1000a117c44d8935127224ec092844b093e03dc2d38055078e048c40b8e8303c6077c7308147817e191c68a40e991e6085c4894085810a278c01c8037039a0bdc0108303010a03a422f81470b6e05220a9c61f0c49052615686d905e22bdc45d890700d600cc6668c77058e049c55d82ed09fe2b5411f8239016619ea0a3c03905ee0084180830308be12b45d484f903f224740d58928814f2bdc01c4085810a00e4178830306020bdc01080b5055a029c0fe8291024a01ac019816b028e0caa092c9390e42244a074c03901d2278c01c80e905e2117c181830105ee008436c82ad024a249c45f8909128600cc035884704aa32640938abb05da13fc56a823f047202cc33b867b0c7a16dc0a9412580720bdc0108301060616cc0d4890681d30214178830306020bdc01082c519fa16cc0fe80e9014e0a443908306807300e401b89e5007200dc24f814913f2049411a8910829300e401b814913ee24bc4cf89cd000a1aac166821b0fa61f543eb88750ed62de418d83251b1220843fe87e5144a127c00280f7059e07b43c583a283db0a3401b899f139a23342d38055195607b410542758df213742ff84e1155907b60f180bf0e0d069e2608516829300dc01c89e5006e00e40e6899f139a2334002845f1afa09044d984a3125e015422580f70e4227cc2d78e8313da1ab41bd85a5034e345448880cf01ae04940f689f90ca62ce40898149129600840ee8743062a0ab42c685311b9d069607b849f089600145b885d908e6207440a82a9054e1f0c50a81a505aa07ac05f426d81262b546d9421d8fa61f54512887505a21a243b84203893e08d44f140398406127c01c8235093e08744f14203893e080a129c0d50d562f6a101c203007208d601b801f01aa001407b876f0a9a08d4341876904a6008211ac005054a03dc3b74203807203540c8800504da080c13a80f513ea23dc1468235136109d610e8038840724ac496871f040509b610e80848407135c1ad82031d5a1f52129ca15061a36f4522423586ae2d3c684422d83ce1a3c3458b491a92160210ec44b01ee2f92101ca3b06b500e61018039120d060e6c985f713c100e610180388303168c3648c408073001401c8037003e060418c8c4f0dee384c274821d1c4a152c01b81cd003e08c430c85c90aaa1c3c0c18514843b277401b801f189e13a418c8e130dee17ec6c941818632193c0c0857b0dee13a42fb8c6100123004008801318160d5442d836f0b1d080e01c81b9806e007c09282150406243422f88f300ea242435681b91a7623fc0bb890a842b31e447a8e15066901d64798cfd1d0601d2101c037024a029e05388f283fb09042c741fb8b3a2db20dcc5e70ea900e601c890f13c6266c4e488c9000a24b404289f5051a05bc4b182a5093e03dc54b85d91466061c28187bb0f7e1f0450a873b16a606b44d888f7095633f45ab83c50b2627ac4f884cd0d5a2da40848a44835b0a3400280550b4e048c655811103c61d8a0b7c08513ea24b4156830b024223dc67e85b113d627c43568d3b129201ac019886702d7049c3078214824303dc24f844b125a0a344cd89c91192001422f89b10e4201542d389f11d0627ac356837b1a2a032c06780d7058e07b40df8d62810b24b412080b50b1e02144d8403982421aac002849f007223ec449890101ee241c053890d0e3e086c3e987d50fae289443a876b14660b546c4832506360aa415381e30ff2208439580bf0e15029e12080b50b1e01d201cc1210072029c3558037039a00140a488bb13c2008438f81b904361b64156830b12821f4c3ea806b0066289443a8ccd18ee28cc0d684cd1605029e3558037039a001422f81491176008436c830b02d62ea42d7863d0b1e31c425683c10e1e1c4433c851515aa)) (q (ReplayFast.packedGroup 6 0x38c2177c5ff10090b8629e856708e21a9a16fc2a50662106a0dcc8f918fe3a8c0dc42cf97fa09c2162c59f0bd10a6646c82710e420a62153c7610f860b4a136cad504da1c4c0bf82e884e325cc138897884ab22544a640b592f209544b580b512e50a665fe896a84bf079c3c5862505a6097c3b9425592e60a644b8825512ea032c1494299853225e212ac97904aa25c414cc4a704e1095622f897904820eac48b88d917d60952149c8d909460dec356844b01ee3454148c055122d0a1e1578ad884f3030c1744275951e13b434b85210d7509c648b88d9016a2ea44b582558e4225da127c1bf170e06a211cc5431a66154a11ac5eb060a1bb2110c7e31005085e37f81cd042d050636c82e702821c4210bc6d71645062e38f8d2506b20d6c0c58988842b00dc4ed801911e1080e2548025088e2d82100c6b3179507e637c86f71c2613942fd8c0483db1bf437c86d1165507a66b284a70d261aea0acc1cd0d6225dc07b815883731bf437c86d1191106b6560808e81570a140554159945a2894313859d03ce295a06ec0dd02b106ae2f78654835325d449981c7122d06963598d1683430c8466d416f83b205ba0b9c5a50502071c2f78a4116ea156a0b7c1d306e105b644080ac82d72ca40e981d906dd052636a8d2081d31b5c26540c18baa2f1c2a387bc813b058c0b64069884637ec31a404b810a05e200fc019003e008c49183170d9a385437b86f90bfe139463040238292007c4928023009623ca011c149125a008c01082f706420a945198a250fa6249425386c50f761f1c16d82d90f822d4c07b8897123e1bfc0e6801f046206441308b850232093c38f892b0f662ba404e8d8d1239012e0728231094e367c3c78aa280472494496801f029203a4479830303221bfc0e688990db2015c49386a901ee0ab41848023016a05dc49588b70e3e03d418f82e70e22088403440238292129c496801f01d223cc18181910dfe073444c86d900ae249c35480f704622474011892b116e1c7c07a831f02422bec16182df018e3962011c4a10292129c5548593125a0c0c0c880f7112e246437f81cd003e08c43278ba912520e840b485330182008c0f581e9009503a618482310262039419580e902b1015e156830903ae213c02b847f01be390c51c872480af0ab402b884e82bb30943f44159861e0ad40ae414b8bfa3a720a4c019124504f62f189d282430c7c19080210db20c241568b870fee390a028c6a914f1012e250819101ee0b3c3b387d3021e044c1ab80cd00a21ed4149402386fe012c09e401f803e006449188f312260644011892d02420a240a481258d9a1bfc0e6830d055a359437c815f09ca0d0428a814b0e1d048600c8923024a1bfc0e6892b1b161b3471887fa8047007c479891305fe064437f81cd0032248c01182890e3e17ac3bb87d30fb228943c689250486164c330861f01ee052409086d91929008e0c886ff039a0064491892b1b1624741d280f70942163c49483a102b21d9c4168873021e044c0288023024b129c4924023819a032c00c8923039a24ac6c5891d094203dc17f8191112e24646d18e310b26249c0b485ef0d5214cc0f581e90046155c1ba83790e621cac4ca848910a20ca426681250dde1b04283415981ee204c16784970a0637ca0a4c02117ea2a5a064cd290d9a1bfc30080c91b0e11e20a3c0d31b4104d6209861a824b0e8424b8579103a18d40b986c1026a1bba090c4b101e9041e34d8e068207207440c87c30f060b4c346858081eb0d6c3e987d5144a21d439986e8803f006400f86cd189e13ec49140c98d9a328200fc6ff0032007c0c381cd124624b4492891309de129c294852f0d76140c216859301ca11ec07b848908920dd41e1891d09422e4424983a1103224a43c687e70ace24ac45b871f17ed007e37f8019003e03240108923125a2494253824306420a9438f86c508f624ac22487e70b6628cc49489270f761aa438040c98dfe073400f80190db2248c4968899124a13bc253871f12560c2c07280b5034238c4244851304d226dc136401f803e00840838c14803f1bfc00c801f124624b449289130bd6090c25383010512164c23d836108fe11643ea81bf1cb62ae443a8655124d030618f8df30e22140c30f857880730a245008dd70cc1007e37f81cd0032248c49688991256249448984a70fce2ba47188929123a249c23f81a1074217bc35481bf094203dc28184971ada36d200cc037000a00e4060896505ee27e400f80188183001401b89e5006e001401c80c112220c0c4fc82ff12962bb417882751c55030601b80050182007c08189e48183001401b82ad00720bc44fc8301129601ac019884502d62792053c4f309c60fd2042c159014a0552020c66f0a4900160428041006e001400f803900420bcc17a8215120d02160208037000a007c01c82f1039a1b8404280a70406241a053c2ad0dee1be470a80b519fa138408285ff0159021601c82f1006e001400f81cd00821bdc37c8e1508be021428084ad097212ec554870f14e6158c33585830b71021601c8005070206e425182348083001401b801f00720bc437c84e9073a1bdc70a804100420bcc7124075981a302c2fb89468083001401b801f00720bc437c84e9073a073402083410a2a1c3c156814a80830ab40af40359a921892002c037006a) (ReplayFast.packedGroup 6 0x15d4324432b8b220102192c58d00810c462c3804085f718f402042ed8aea2882165c5750a910ad629e8040848715d41d441238b5e010202dc2cb001a000c00582170596048c2058413001a000c00588630a5e1494281805b0486218202dc187056a22bc091840f0826003424484810196112402d80f7094211ca15ac2cb0246102c2078045007e12ac1e5425b808a010c3588d5a8247048c44c424380322242091c00d0006002c431812311220034001800b011602240408045007e0064535838909520ad41e54123801a002c00188631122048c040808b011200641768a6a824702040458089001a002c00188631122006453588af00aa096c46385a7006e2114146872101ee128446188bb09d6090c2b38ad3117e232c35485e30e3e29e45038a350db20bec40b81870322048c30b42fb806e073400680030016211418f8df30e22140c30f85830cc21a9c538885285db0034001800b05cb129c43442cb801a000c0058868856b10e4434425b84b6233c01b88a484b70034001800b10d210ec12d8cfb00820a5c457827111310a5e022803f0b6e0f42138c7211121096e00680030016085e253886100b6006445241e389c213c41fa41b380aa2f42091cc9710b1047e47686e31255042e36c87110e26042c5c782e705ca0ad402e410b801e0acc02e82e881c70a5c6ee40c18d8a0bea05ec6c3089901064bb831112ee00dc4f980bd024a23ac02080e3128a03044f389f112ee00dc4f989c11326230401180f7038e0a04085871f13be27bc121826f0b2626b45d380551ac629040b983530f2e0dfc0918a2503c6153c05f410b92ee00dc4f980c100460104071894513e2116408f89e713be090c2c9810b060e26b43cc8e0481c7116422b80bd12ee00dc4f986d904b60ab4461830901c611fc5c3817d0446390a08fc0bd055a25dc181830112162514192832a818302f4461804108b205bc23f890b12ee096c01b89f30db2015c4a289f1060203044ef8977006e27cc67e88eb125226b407b8191174e047a060c0370e3e277c4f785b30485010605e8977006e27cc36c825b055a230c35380c1008215043de84a713bd010605e82ad12ee096c01b89f30db21a9c46185d30366277c253824309061ef406f82c10a8e05f417382170a1e0cfc0208648836702f4156897704b600dc4f986d90d4e230c192830b08fe121c17681b3024e00c2060c0bd055a25dc12d803713e61b64353853113e2230c26680c113ce1aa44ef84a7048611ec27584df11d624a42c9890b1a560644181854704e2390c18f848506ea0b2c4a28b87037e39642ae8d8b106e27bc3ee871f14d90b2e35481c70bde0a041538ab4818302f4156897704b600dc4f986d90d4e230c2a08e430182277a08fc28100aa2dca060c4a7068502f64af832d13e21b144bb82f706ba00dc4f98321054a230c4758929017a25144ef84a7146603dc3dd87c1144a1f1c5a987d305b2086c10789ef04de26b45d38055022604440c381910196350c30b890b1a560b2c277863b0bf2030205ec9df12ee00dc494828111d6257c19689f10d8a0bdc1ae8321054a27044c988c10486042c2c989ad00aa2e9c51980f7152e1eec3df87c1024606340ca87c70e762d4c0ef81e3023e0b6c5ac8111017a1c9a196c35d12ee257c1a4894511d624a414089df10020cb21a4c977006e27cc366835d062e1be437b8e1509ca0d221aec31112ed0d562f58bfa86a30a145ac434f86721cba17dc2fb07d90d3613e820a8697063c6fe41ad835a2fba0c0c28516b206021a4c5ff1a550d0e7078483090a137c6b343418bc6343a19ac831059d0cae18a80e3058d0c96072831193aa006447540e383aa073c42d407180e2038a165c6d70daa34aa12dc0370399042e0e68d7d125227cc67e8e1d13e633f44f389ef050a071c0e688eb075625dc00c89d5007a27c438f8301060e1f5440a879919a6086c1b080ab041a0c9c6f983290596042c28185bd092d058e2da896e81371e843ee8359040a08340b1825b01350c1e43a8ab9038e06aa167c6a90bc616842ab42a7957221d45a6404b856a049c0254299838207145054293898a1eaa0cbc3a1032d09c636a85cf0e21064e6c48d25084a291c4c4819284df1abc6c541fd8c22157429989ee82ef0e3c1c48d30807b1d4c138803d09da1294241869709120e2435281fd1412172438785130e22173437c830d094a13b4244838f090611643528ae70686022c1378871057e06f201ec97d02ee27cc01e8801125e23c4488819115c509d6177893284e30b0401e424187ea004c004801106da0dc424041fd9936120c34b80ac83f317c411b84030ab5079631481e50afd07a6147820a837306e44b984ed05361bd40fc860d0bf615943798b1f180906e64b98275058207a205ac53303ce0a9a04fc979122e2364167896b013e25c439089770fce25ca04fc973122e027c14c8976813f25e4120891711b20b3c4b5827112ea0dec35684a30b4a015405a88a312da259c35885af03fa2c944be844b01ee0a4c06a80d7019e23e40dc897b060e253412782ad06160b1c68b85310aba373c41687430f42204c0898209041a2c340b2809f11410c1e35f80f708961ab41528333160a227c2ec87bb0a6a14dc2828a15141613542324271922e0b3c138829912ee3a0c253897281931abc37f85b30192)))) (q (q (q (ReplayFast.packedGroup 6 0x92214c52f0049066e0cd8024884f138c012441b89c2009220cc4df004910562918024880b147401244038a360092200c51300490fee287802487f310ec01243f589d600921f8c4f300490fbe278802487cb10e401243e189de00920cec19d00490f1e27a8024870f1464012437389da00921b8c4a700490dbe2528024804f1a7436786d1004d0db620f841d09420eea19bc4ab00490326064862485cb00644da42ab928e24fc1378938852f0ebc1d2423d86660f82110c0e7055505f62508d8082d720343428a1b059d0216042802302a904861fc8387044210d2082c35d05f61c42012c02511cd03b622586911cf1032642187a11aa5009601289d1003225ca012c925004a03b425483fa804b041407686ff124a00940be83fa804b00944ee80ed124a1abc06440dd86060a342f186a914da2a343ea87d709b22ae443a8b790aae22cc6568e9a819303246e486a91a7603744a040ed804a277406486e111720d4c076892512e605ac14b85a30bc60a3406e894115ee071c18387d50f3221541b08e6914da19a443583fd07f21eb206ec0c90bc625cc354828d14f200840908337170e0754434845901ba05e44838c3d099a1a02090c28d0b4600dc4f280c90d5222e44c589b903460e9c0e78907187a0484181835b0faa1f5c43a8b791a4a34f4212821d195a08f214bc3df13c105ae1ef8bd481db0a5c0b5802513ba12a44d489250b4a1ae407683a501921aa44b9803713ca0bac4f08bd50bc629e401083090db20a8419b839d170e14c40df89a50ab10a861a983691472003a14bc6b909520e944b980371c520bac4f2416b924a25040b5828112e505ae4a0802513ba12a44d489250b4a015435c83a501921b8452089730f3200dc57b89e5060e0bac5ea40ed89520e9435182af0d720e72012c0ed004a05aa0c1c45902de2a220b5c35309520e9415a8363062225cc1eb839d006e0e6c54482af13ca172408386a6820b279401b897281db00941c0409182d6037c0484025924a090c01283fa819325cc4f1803711ce00644e882bd120e279407680c90542250417f8e29187a049454b802081db239c4b9803713c61d4c082877d1282193c4ee801913a203b40c1410593ba278c1508941052e0414076c30d004225cc01b88e713c60af461e892501da0b92082c973006e073414b88e713c60af461e89e5124a0a844a089dd0ea615ec70a86f709ee13942e481050e22008418f82e5814626a423a83ae857b0c6463a4297852e25ca150c973006e278c3a989e504620c5c2bd8e150dee3894272829793a200644734271838e2fba136cb011659096e17d870e831f0ffc173418393c627942bd86f71c2613940c1402789ee009a08ac1150222063c55042178bf62b4a0bec1cd1b162782007c00f044601ac0be404b84620a82001c003009507de001826c82df000c0b74177800605da018c0030061015e00180568243000c09041e3800615420e8c00303a105e600187bc8123000c048413d800632c2053c0031d29024e0018e428117000c63b408980060dca040c00306e101be00188a680b7000c1f2404580062afa021c00315a901060018acc807f000c58b403d80062b2a011c00302f100560018092801b0ad41b1856e801704f44eb4005800600dc422801f06e60dc400588671ad61b3400c886107e228d4002892104c20a04146882b0efa0052005c36f003221843708037108a008c006800b0d52211c0128827094200f2006c037108a0dbc38f8869002a161400688268017000c3708037108a008c00c886106e20db401e84a10936209c6db84850016133458e83d8807b006443082e500060dc400c8861006e03dc1b684850196325c42c819103ee002a006c00306e60dbc390806e8017000c15d884507ca0fbc1f88957000607343a3400580060dc41b98863003221844388d6b057a15ea001c00b00060034434800d0006002c10b8003001a002c41f8045007e218c01b81cd0082209c5b0803d002a00141a483af156100f621f8296800b000c006800b10c600dc0e6883f0082209c5b0884701160224040800510ce00f4535801910c90016146864f03ce00340058003006e21140e685e30d521c7c02c8b6f14f220ac0df8021055a0c244328b870282001407b8c97063e21640c8830301e90106006800b0006010c020872110c9010e006800b0006218c12d8015051a0eac02d808101fe00dc422808b011201140218271078e0fd428785250a5a133426f80a703c6061c535885910ce1ab418185e30e3e2a3212dc00d0016000c4318037108a09c41d14041917e096c02043ff8aea174a11cc239008106960d2804083fb15d40fe42e185c201020a0c575028105ae0b58040829305240204201840201021fdc57509f10fb62ba88bc80df01bc02043e1886201020e8c1d100810f7e5d4804083e715d40f943d996ae0102048c09100810f5e68b804087a73a0c02043cd8b7e01021e5cbeb00810f1e2a18040878b15d43a443c38aea38721e0c5a900810bae1758040877f30cc02043b7901201021d7c74500810eb663880408753163c02043a399f601021cecd1900810e6e61b8040871326640204383965201021c0c567008107be0f7804086ef190c02043698a8a01021b2c5750b710d8e2d5804086bb1acc02043538d6201021a4c5b100810d0e2d68040865b) (ReplayFast.packedGroup 6 0x241402e83030186031c16386a7037e14c402089d70016086c51e89ba808308940208677015209220afc9d90dee384c2ff82f8820b0ab4184812703dd00ce18489710db2248c156871305ce0ba4113825b020a00cc71f8860820b057c4ec853b13a61c4c482805d0186031c16386a7037e14c417688e5020a275c005871f137628f41f5425b90ee213c061805c848f00dc491812d13b2075c38f89d71c62181411d83b6825b1d4c09642458bae1824333893e811b079c02a81b3058a2fe40e282770506023211dc337045108b619b88e504531c844d342258c1617e417c42019c5627620edc03712e1021619b83a480d701ac18782ad192e02140ed81ef80662182094c4390df1021636e8129010901ce20d83ef00e503760d88030810f115c20c89fa80db0d7412d4013806e245a008c33716c100063a98037122e021c0e9801103ae1d4c01b8001037e01b4366869b01ba027c4b5864f1926169c46c80550946004c1b183cd0ad60e7c1ba83b9154e1fca009c753006e021c0e9801112d6027c2d381d719261b4c01081bf002503763a9803700da25c2008c001010e1b44367869b0b6a2df42b580110061005e00b80dc822b005c08a409b802e026a0c0c017030107b600b825e8377005c16f4193802e064a0c5c017031506d600b8298833f005c1334199802e282a0b3c01702cd061600b8228817f005c05f4175802e18fa0abc0170dc9054600b88a0829f005c6ab413d802e0662097c0171969049600b8a46822f005c3964101802e208207ec0170f5103a600b873c8163005c19e4091802e14e2046c0171541004e152833303ce305a000c6cf0da21d4c30680110012004c03682f90002218a043c6d300421d4c01b86d10d9e1a6c6028917013e183446c85710ada0e6c1c5840d0b26079c73f896b0f7e015439d86fd04160c5c6494073806e3012036c37306e20a6a01fc07d01220c5406d80e110c6073c0358917007e117c043897b00da04f44bc82af016203f4080812500e60894074824680e701ac18a801315ea01cc046410180d6040400984170816055c1498436820308942a385cb020206f2059c2a50a66123c3b0875d06661f0c41d8d2f12f90236046812f02ad02c622f815107e230141128547049609140de85cb078a0d4c080403f829e01b448b80db01c2218c035894d055e073c18a819b033a005410f824b048a0bbc0208045007e25ec05986950d360da4388897912fa0b3467a406d87ce245c06d80e110c601ac15781cf062a02c42a08561022e25ec3028979084e02cc07e8175036a055c036843708620cdc07f40fd81fa1abc5ff40fd929a073467a83528167053c0cd819d002a087c39f40b181b60384431806b129a25d4059897b0d8a1ab422583f307ce245c15781cf11b20c5409880cb013e03f432782a501ee185405a842706a60da4058817502ae01b40cf81b5030a00540f78758836b1304261419f929a0a9418f834514661bfc3c24175898e132435340b1829e0934058824a822f218c22f8117195d05660ac809e827b193c04f41258a820da41ff85470e6e004a08bc13d072d03a6394822504c6092c036829e8167036c0708863039e0c54043c08703d902c604680b10249024603e831501b6038400c803710ca23c40e7809111de021c2bd40918166006407080db10ca01ac46b80370d56234c36282f70bae0abc0e788f106420a940e6809102ea1eec51287c710ea1f4c16d86ef0436045c26688ed0c0a182c2fc88e91c8202b41fd80e90e1e112424782fa82eb0a941908b4906d21f3c0de4125843e0052059c0b301c2036c00c8865055e073c01b88f1062a049447786cd010e313a092c01900d6235c19088d3006e23c404881250495024636282f7054a0c8410781b503760242092c06b11ae1b1435582a511a608ec039806d1c8204940de8bcd06d223a4225848e824b0f140f7829f075a0052059c01901c2036c432806b11ae073c01b88f1062a091c1268b55041e06d40dd81511c821bec47782f70d8a234c19082a501230b643e487c514ce1f4c5a4821b11da048c100407d91aa00644994017887e005c4e48423083a01f44de8371016604942c989c50bc6024432f885310ae28b43f688e1123e18941d789a300aa0db2092c3df123e16dc4d1872111c102ce21e8da280fb02cc03e89c481670dc405941038dae115c20c8431090601e426580e502ea067a059c43d1c6101ee1a1807a80fb01f4211841f06e20e0448f81e70afe28b4429809118fa0a344b64091802e272438f896c80fb01f44de85a10b2a0ebc4d1407d80fa167448f407d8b2601ec4d185a7123d01ee1b78091071a0e0c1e783c903b22a9203cc431016610aa00bc017087a273200bc0170842108c20f896d11c203dc00f801903ce26d4081812509322554190822c802f238417289a3002e25b400c89b507ba01e403e807b07aa0f6c18c8ce103220c344aa83171276247c1b88381137a0c840514017802e27342bd8373087f26d44b6801911c110f601b896c802f25b400b82e592da00dc1a489cd1552238425482e4804f009c21dc3730df1099e354826683271c7c0c9418b8606062a033c067021506ce2cf81b2854f1aa415341fd8d5207f20f2c59d03c9086638c8218804f0dbc013443986e631aa012c52d004910de2958024886314a4012442b8a4a)) (q (ReplayFast.packedGroup 6 0xafc0534157856a0c441df83d70b920e6a0a7c123052e0baa03ec3ab0e420e041b883d280eb2354499807d006e24fc4a5891306e2368c03a894705560516390812280eb01d44a481450bc624cc38f88d51226324c3548037129601f449f83711b46164c0e68a7901ee008436c814f11ea11fc1f080e5037e12245b78375075e18445808938829f1c7c0c8830314da03d43ec831f186101d6499803711aa01f449f837112261d4c1b9843b01460c341608c7912622acc03a8c9304c1051646a807d127e0dc44898943040616ec1c041438d821884696409783ce178c2d186bf0e320f8c6b48a2d107a13344298887012d04be27286d108ae270a096c4e5163d04ae19b83d8825331e4487411d874a0caa080c101129d045e08d8750822b14cc2cb8dcc8103116404040c5818a09e202dc0df01ce016a087c28b1a4d03fe08b882481070dc44fc875306e60eac2a5810f0106368c33886f4810727e43a983730756152c087808313861bd4205894b08ae2a72041c9f913ee0eac2a58753022a0dc41b9810f0dea270c20580ff0106069c03c41158bce071c4ed8b2d106e1e8414281c7182623c2087c37106e6270c214842b08ae05ea085c1df022a03f4066811303120542084c0cb170d036606c838508da18b2082c1450286034c084818902a20822038c18711e208540c8891107c20c541b883a700e2078c22c884481e703cc16a832912f9013e02781e8818f0dc410a40c38b6e368a054c5ef0dd902961858b9a81470dcc37a40978c4e317432f805d8a0610b4215400b8016017404ac381010a0cdc1e5405d91ca25c40058037039a248c01a89d703ce167411d8b6102d2269a021c3210342289c597400b808625c401b800b127e276c49188e500ba274c04a89a700aa3aac3cc8ab91a3627643a98797145a28942cc8533050207345b48d2f12b21a0c18682450ded02560218971006e01fe0e685b7066e1aea02ec04312e200dc02e89da808725c4472892313a6275c2d1800b127e071c021895905e60a242f388b500fe269c6ae879915162ae4119823703f2156c108837f012a028c0ca8191031a053a04ac9d300860c844ac407f801624fc19b83d900cf0c845f84043801624fc4eb804305e20c3418589d9120a239438f89230b4629b418387d4808700dc4ed86d9039a275c005893f12462394021806706020252033c00b13ae010c36c82ad127e01fc18f806680ff0a2445a898700fe086c04ac12913b101fe2d181c70bce1f4c3ea87d7144a2a2c55c8b79046e07e42ad8cb716b208346098cef012e0aa409740438b4624fc14485e7130e04c417f819102160c7c0218357012a1f4c3ea87d7144a2ae45bc8b5903021a0c097406b823604740cc400b801600d64b8803713b600d402ec3df010a0ea201ac92311ca25c401b81cd0476017435d403385ee0a941908040801700d42eb81db13b601144ec803312b2002c4b882f703ae0e6c4eb82a50642248c020c79b043500d64b88041006a00dc4ed81cd008a276438f89d71246239402e86bb010a08ec175405d8b6e08a4091404180ba25c401a804513b20104019895906420a9401a804513b20bdc36286af124601ac374853b078208b4543406b90e621fc51287dd16920d6409182fb0255011618b8a98806b00d44ec83170c2617fc17c86d108361be201ac0350c0a01064eb892311ca00cc4ac82a512e20bdc1908a95043500d64b8853b0066256417b86c5006a275c38f86e910fe1f74190821b124500d6112803312b2248c15289d312e200dc19089db039a1b5c1fd806d0e1e2d2430f8034806725c403586d90dfe00cc15683090d5e248c387871312e2187c18f8043008a0b1c47284db120a064402089d3025a091c4ec830306b61f4c5128a2d00de01fc2c98a0306c501fe49189d7051a0ab418488e5058e136c48281910196368c24d831280df16cc532404191ca1abc4b8892300661b64387861f116a261c02089d700da18944218157134e08ec574404186120ab402282c709b624143578971124600cc36c8713063e1c3c30f806f06060102037c30913b202a420d857a808b1abc1848971124600cc36c871300860c7c387861f03aa075c0e78861008a01fc4ec80a9040215ec11f806e80ff274c4eb85a3051a0c24005871f00821984181885d120a1f740938265018501160eb89d3039e075443080330db21abc38980430e1e187c4b88923055a22d44c3806d19ce0b2c31288e50d4e210c0ab845b134e0be42db807e80831c7c146821b0bc6168c5154033855a0c24019825112e2031c02280a500ba1b6402083fb15f60be400780431766030c4eb89050e3e0c0c491821b0faa2ae443a8105037e075c4e9800b0b461952082c30304361f5c3b587d3144a1c7c16380cb11ca03dc0c8810f043a1e2c24d838113a502964b882ad06120292022c97100660ab41848045014b0c7c17486d900d501164b8804500d700dc4ed4045818e25c4202806b120a0c0c0c382ad061200cc12886d900820fec57d802305f201140528bb311ca275c07b871f06b608744e981d71451031e18482d70462276405484b914dd030e64b8bb4806700cc02e40a986122764369815e80bb076c4ed40418e1a0c2436c82ad05d200ce12d83090db213140af853b13a60ab4007817f0d5e248c019831f00861c341718971020a) (ReplayFast.packedGroup 6 0x1c8401080f309a225ac0ea81d704a215bc18f8391018a092c431404f92fa01cc4bd89171146236404f804f12e21aac050805d09360cdc4b580f700fa01542d380f3011e0dec40a87690fd62dc408983bd0a06061c0ef405d92fa01cc4bd8917013e01745b0812b012e03ca02ec97d00e625ec02786bb0b2602844b886ab122e228c46c809f12d6128c02a807d01e6023c1bd88150fd62dc402e83bc8143013c4b8897d00e625ec48b88d9099a042c35d80a10b2605a4079410b8d5625f404f8719066e25ac0b5807d01e50286355809f012e0f644b584a303d501ce036886d00e61b3c11586f6809f0dc4027897b00da06b40138373025e09d437e404f843223e41b8891711b2027c4be823101e607444398a25009e0084152812d1465013e4be809f122e086447c83710e3208c407981d110f220c43f6887f0f421d0c439834f144a025c1d7896b0dc21aec2c988d9055a0754110804f06ea0e641348611081e0fd40df824f044e07bc1118092809f0154354809f0bc61afc38c83711146259c02784a1014203dc381834b028e042c16a424187ea3012118c6bb0b26245c46c816987022d840f3816912d5074635f87190dc20dc42a585e30d52025c3b886e705e20bf4266802103a207bc15682210d4e09cc040421986e203a410c83e101ca09343528459091200c4163421987c203941b8848283df03cc35e869d0d36120c24089c70586086411883e90db607ba10cc6bd0d360f9c36e81ef873200841a482fd03de0862118c69d090205e412086df081e10440ea8223044d01d6207841309010116022807482c708c40b1407180e201d2084c10900e901be03780748443088403a4273854201d2007c00f00e9038e0718074826b08c409a42678462288a132c28700e906a611881a88297052c03a405780ae01d212ec25d00e9098e4ce807484bf292403a425b909e01d2128cb4500e909361d3807484971fdc03a42498abe01d2123c231053909166868074847f08c4649423d92d201d211dc231171d08e65c38074843f087c03a422d8462186a115c5ff00e9088e111807480ef08c403b4229846208aa113c24b00e908761268074842f08c418e41d5861201d20e7c1cf00e906ce0ea807481d30c5403a409d93ae25e400c88ec811b079c02a81b3011a0b145fc81c50f160a0c13b872b013a03a20f1c0cf172d0296139832c8007000c05241ad843a01d209fc36706d615f2096c32115e1011618b80450df2106c1774123855e3802036c31700e9019e1428b18800f001c03a88d9006e23c402283170af617fc113400791b200dc3a988f1024623941b983710146368c0038d29042e15940968e32800f236401b875302462394051837106e610ec11888f100da23a4033812b074a0b04244840f07321864003823880cf236401b812311ca1d4c05185d700da23b414488d3032a019c46b412391b200dc0e6806d11da048c46f833702562d8447486ad1a76234a091c45f11b200dc0e6875311e201b4476813f02460c3446988d70b4e02541528321031b12741d08d371662352a09fc06d11da236414480370ea623c447486ad06f6179c225849d11a6071c13881ad106e20d43d8880f08ca13342bd8c4f05e204fa091c15f031a089a036c06d11e200dc46c406d824601b41138b27082a2aa2036c6cd194223a456986070bee38cc1fd806d0a66175c37f82290856073419b837111be23942cb8a1703c620b2114c6070bee38cc1fd86cd0dfe19b40e6870e8247048c36686ff039a2b4c30385f70cd638cc1fd870e82471bfc1b9822711ca16dc46f849d039a16cc0918ce711d2234c1d085030d5a0dec455422788360fbc71941d783ae01d2112c60500e9084e18185e30d522a3414688d2840f18bc10985c683c316740f0820683db27dc01b809e81e727b401b8974817f0064474408986d2022201dc6a91a7601d42f185a30a66079c516857d06ce27fc5ec803b144a089407980f703da0b4c3c582a5004202c45b7820b037e07243cf8b871a7225f45a980cb017e0432112ca2d0c4a187c0f38bd9039a289407b82d30f160a9418f8bf2831f079c5168bd9039a28942a589f901ee0b4c3c5868305460a9418f8d3b0042026403a8309031e1a9a10ec001150508462f5835515021bb200fc01f11a5082622a88d882c305940b089fc82bb05745ce4201978601d20f7c23d10e5055e1a9836302ad07ae1bd86bf0e32178c4a986e70d160cd443c41e9944a28b42bf857d0c3e325423741e38742204c5168d1f1081023e1bd844b142a2ae4047846500ca0b3c06b80cf09aa05d20efc42d086d051e02a85a103920dfc3088837106a1e843f78cad0cb212841de40a1894203dc08880cb090a122422484cd1b22124a027c5a11922015425080f70222044c0278a3318aa0b5434681f50ab1013e25080550b420ce419d81470866013c14780a107761c141de82c91826214c2468a5a828f04f40a380e882d71274225837b08ca05ac4a94059850201620edc7d30faa289443a867e830309fc0c087d2815702ac69d87970d0631120d3c72b01f603a20cac30d087506363678dd883130e3c0738484810f0dbc0434181945a28944ff81eb064e11ba0bfc54105661a9a0bdc16f058d058e21d86fd0d3a1b3c745848082bf000437c40dd89062644244845901ba0b9a053c4a902c6))) (q (q (ReplayFast.packedGroup 6 0x2344005801911de1b14357801f054a0c840128337010a237c01e80950752022404e403d8b3e0632012c00b00320c84152801f11de135c36286ab11b6223c37f8da30b2600940d080410f7602743e38a15157221d42d982db0dde013c2f685dd00e203640e1806a804b007c005801911de1aac1d18095013a013c38f828d0395000e00b86ff00061d4c21d8007008a003e00c800a8007005c001800b06e20864012801f014201bc477890f0322003c34e86d50132329417a83f500ea22a402d806909020b0c12483af04d2101c113821d085210ac10f803c801f009403788ef002e000c0058219121e064400f8371001e008417a80690746022e44489f480d30c840d08a250fa60d5c14689f504de015e39089b0801f01bc47780170006002c1b880a1004a007c37f86af055a0884034800f00ae024c04089eb058e1bc40df80c313ea354c0c7879680df005c001800b06e20284012801f0dfe368c2c986af00de008415682210db2015c034800f012602040bc808b090a0b1c37883f506ea06fc061823d063e02be0578d530f2e1e645128ab90f1636c471d40af91da27a407b81fd1bca1e2a050c3fb020501a600b86af0db2015c1568371075e02840348093047101be00b8025003e000c005821906e21b1417b806f075e0e8c1c082a5064202244d788ed121a023e02a84a101ee28cc0c88b8c81131c7c10d87d30faa289443a8a330ee223a2037c025002e000c0058371043200fa034c2c30366073c0408e58807f0bdc362801f0dfe368c35782a5064200cc0d087bb0f7e1f1c3c182d905b600fc0348e3116c2047a034c6ff00de030c462890d00d227a2037c721115a23fc4d5806982320984312828b04f6170c034403f91da16cc13788e9032e237a012c003001625ec46c8917002e00941d7896b00aa0dc41c0821911f2259c37f8da30b2603dc250806f0ece1dec3cb887302260d2c088813b027204cc09b80cb019a00fc082406f802e00941d783a512d6236425080f7013e0dc41c089750bc6245c02a821911f2228c4b386ff1b46164c3578a250f8a204c017883710ba01bc06582c30576039c06f81110112218c3b4876d0e76023c0e480a100420a9436282fd05a607740fa81bd0656083c30f82dd0cc6046c21981ba81431b641394097854a1b1417e875d0dde11246c1408f8bc61aa464886111376316c106837f06f21a34345827d051e0b44249850702e21cac08b80b080df21fc41b8975013e099401f861106ea2d0c24281b3010100fe04f89750bc61aa40df824f058e00846aa86c505fa2e0a017c91712ce23643a187810f42044c1a58111027604e409981370196034c0668105049e06ec0104025922e23641b880170d5e00944ba8b6100fa25aa012c91711b2027c0478533013e178c3548917002e1bfc1b88da30b261abc6d88557037e0dd45a182bb01ce037c4318025090210641fa8e4102d9009635484490d3a115c00780210d8a02ca001c0170d5e000c00c809f12f6245c3558025089603dc390896b066e2d84027802f00de094c47c803f058e06fc6d8808f807620b2037c03b100d00be15182ad1b8a02d2012c019013e193c48b88a312ce117c095809512d63864027837b00aa128c3558019089603dc0478d15102a1da43cc87eb01aa033c06b8b7102260ef40b28433027a05441a6400388be005c46c888f11b6234c47786ab0006009424d8337010a1ae446f802f009e01741d4809d0bc60a3438f816b14f2135c01088d1007e08e202ec5a506f6079c73c83a10c721e4c41d815d12a217b42298a15157201340cf402f91be23bc46988d9002e1abc04a80af02960e842cf8097013a0894100824504be01bc13180e3005e323c34d86a303ee017204bc1e70c9e00cc01082ad0db205040f4831f0fa6086a012c8ef11a6236422f80170d5e1bfc01288e91c620e04057809d00661c7c01082ad04b6050401f831f11a2086c26b81da804b005c37f800311de1aac469845f004a027406183df11be079c04b8021054a1b1407640978472032c3c94025802e1bfc6d185930d56234c46c85e3051a1c7c53c8021055a08e436c803f11a2135c18182130fea1bb40c3842d10fe10a401287dd0802086c0a68ae0800723bc35588d311b6236422f80170dfe06fc0eb81b3039e013c43280b90006368c2c98071013a178c146871f16de0f6446f8b2d105a20dc4188a2510261f743d08857040a0834334818507660ca40b0835e80e31bfc06183df012e237a001c2c3037e23bc35588d308be126c19b80850d72237c2258071099a135c4688003013a0bac04bce79145e0452001c1bf0bc60a3438f8b6f14f20694010869b000501c61bd81bf0d56117c2328665101a0ea40d28a1b013a14c4167405d845e089a027c0bf12e9009e00c887d11f1005e027803700e2085449788f106e208646d189110b26005c4d9805d03da025c1c080f3004e020a04bc03711e201ce6ef892e80bb051447840278d520c0c02a8037133e0a345ff85e307d629e45bd87d70fb200840df81c90ed62de43c68109041619a4086843301f9005e0278037042a0dc46d185930432244422f88f1125e07344cf807107562d840958d8b01e607b4299801713f201b4013401797fe005a027c97d013e236448b807312f61c6435f804f0d2a1a6434983530d6a1adc67a809701ee) (ReplayFast.packedGroup 6 0xc01a806d014a189c027833711b2079c0ff89750b6a2d8422381590f2e214c102820b037e011c5648a6307a1029602783370006027c0e68b61122e0a544ba404f809e245a03ec065014a0362027c04f12d601f446c404f802625ac04f800312ea179c50b88370f421d0c4168a250b3623644b388a3009d01e6218807901d20052075c131042d01de0988076804b055401240e983360092073c19d004903961e3802481c3038401240e389f6009206fc3190049036e06d802481bb049c01240658e1e019206cc71300c9035e388806481ab100403240d386ee0192068c64500c9033e19f8064819b1c3403240c78daa0192062c6d900c9013e251804e80d71c7c03540c39aaa037205fc15f02c502ee2ed8142816b151c0f940b38b320d1a033c5a300cd02c6352817a815b1c7c1f540ab8da60652037c4cd07c201bc376405380a6043a054c035135d028e1ba80190016359c0bb89e9135e01540b940a1806a231204cc3fb00c9025e35084770ae1024e01a88ec811f00d44cb408d86160092045c57b01e50226140805b0faa35da042c15b0049020e47485a311d901fe4bc85a712d501d60f885d480e700d470c40718b3e0cbc4d7406f8606009201ec03d12d501b6140823f12f1007e07280248027004c48b801f00c901ae3eb887904fe10940c98329031501a61f0802480cb23c403289ed12fa085403485b5014e0e3402b82c30aed01a601a83a500e6055a032c97d006a27dc49785a30006071c14288cd0032085403289f9059a016c18087d50f322154669821b06c20fac6ae8b5906aa21ac09083fd0f5901961b88003125e1b843a98083032a0af46d189b3004a0084284834880bb0abc68e4059860202a202bc0df01ce00143bc405186520492027c05503c60232012c8f3006a243402889090b46009402788d100ae24141d788ff00060a142f381c711f2304c3cc8ab90ab60dd41b88059121e1c7c02dc301060d0166366843b08720b04244405791a2006447c4051804a013c04a8363056a1abc14b839d07ae0e24192800d020e06dc1704025809e234447981e7000623e400c890500a2243c02c890904060094479405180061abc4798035121a1b34028890904060092028c1e70b3a14cc055404f922200dc47c4045838e17bc18282a6806b000c01a864f008a013c04f80f3006e08540e6892f0106362c4d9404f809e00d432783df018e027a027c045006a193c04f80f3006e24bc0f38058808b193c04f8035006e08541b88e30800f001c477404191de00644ec4035808a00d201ec8df0032269a01ac04f00a21abc001864f013e007c1408057006a006446d888f00b6126c35c808505d6167c0f383a100ba010401e82050f2e28940f481a11be100f622583a103ce167c00c888f11b61aac1408301037e07142fa806b03d200f43cb88071c66082c1fb83f90c06014c339857300d2187c1ba85e10f0e019423580bb036901ae34d86d70ade15b42078e3280d306fc2fa81c50382112c1d081e70b3e006444788db0d560a04180864f03d21fa4403803d1c660fdc1fc86030ce615b42b9861f0a620dd441c878700ca11ac1da883d017603ec0cc81670d82081a01ec59f0742079c0f487d30dfe12bc1fd8df31a6e00f41ab81651a72253a02dc64f013e00d400c801f00061bfc718802f038e01c202bc64f013e007c14086ff029e0dc47188041038e1aa42f78b6e80a30144327809f125a23bc00c800b004e053a028c6af0c9e027c36680070032002c1b8843b0146028415b86070bee02b2027c0030c9e027c37f80eb123a237c14080190016053c1b88e311356079c0e38b6f00b2175c4d886cd0145011637f807e80831c84474403b889e0344234402f809e274a013c05711dd009647f83ed11a1005e00288648007005c00182f103aa01b40748021004a0dc415b82c1004e007c01783af07460e0401d8041011623ba020c2a5064200fc476808f135d00fe3628321054a022201dc0e90252333c484871f051a178c028402f802e009400182f100da03a40ea8021056e0b040138371005e00fc094402f802e009400182f100da03a40ea8021056e0b04013801f005e23bc0c88068805f005c012800305e201b407481d500420adc160802706e200fa013c6ff06e2368c2c986af013e23644bd88f9122e0a9407b802703ce0b4c3dd802f12ea2d84104402f90ea2ae435485330bc635e404b402791b21abc07b82a50d8a245c451809f0dfe0dc46d1859301420ebc1c0896b12ea015435485e30942009c06980cd0076112401786ef09a6136409d817502261d0c3b0402f90e621fc512802e807705241208482804f027c2f186a90d8a259c1b881110ece1da45128813157221d437784cd09a61364244848306ea1124674849306620402012c00303aa0084074806d05e2005c37f800b004a027c46c897b11f21b1426b80271b46164c48b803b025602544b5897509460dec1a0403b8d56027c357845516c225d42f186ef007621ca013c02511b2002c00180e911f203540ea802100da25ec362809f05e2126c19b802712d6175c2f182531bde25d4406865b03ae0e6c3b2829102f9009600b800b0032000c178806d03aa008407488d1004a112c042833711de1aac02086d70d7a1a6c15f86b9003e09741528321009e022424783a901390106005801905e2)) (q (ReplayFast.packedGroup 6 0x2446f83a103ce16742f586e100b2122409a806f0b9221d406b831f00f500de0318484800b00040018009006a00a408f85eb008e1c7c1b88da300261b8402e8005015a1f5443a806f090612244c8804900820154022805b01d6008e05a8080800b00040048035023e011c0098069000a00cc0104009808e01e401b808b00ad001600f80090096019c0468023009a014407380048097007c03f403180020fcc0274023855a01a400f8023011201241638031090d009640980ff004a3542024c459010500060008086804b01245d1402381b60092006c37d0045000603b807306a6003400086bb052e0f5c1ce832500c201b2006c35300e601dc006829707ad00361a9807300060ebc03b8035001a01d4025822d0b920e941884015812e0052008c0110029022e6b880148113048c00a4087812a0052042c17f0029020e058801480f3029c00a40018002005203bc2b5002901d61cd801480e70d8c00a400d801a0052033ce6d002901960b7801480c723f400a40619512005202fc5210029016e6b3801480b315c400a40558aca0052028c1d9002901360e9801480970e4c00a40458ad20052020c395002900de2da8014804701341dc400580460374002402b81f2069a00ac015005300dc0234019803e239200bc0db002d0056009804700320054015800700060a0401a802913ea02ac13080208053011c00a8019005200ac003800305fe06440208021050209840034041839a0a040e380ab018a010418f80d70c3e03dc02289b101920eba022c4a11ac501062f38281038e34041ab812b1bda1f5a015c015008e00a400c802b01261aa400181c7050217bc5b78b5d0bde1aa414081c716de0644050808f06060dc435d812b0b2602a402a8eab02e61e645bc837915162ae402287d700c608cc19184d306ae095c028402b8e3e178c14685a30d5229e401080c5000634ec02d808916ba215418f80670c3e035a00cc047002a00a400580190126006400380030bce168c17f8281038e1ab426b80450e3e084442a8a0100b221fc43c87b11062018c11981f9064609c40fd8259086a206c31b4015802600a400181c7008e0a0403280150082001c034803506e2368c03989f50bce007c24483750ab620dc3d08c131aa61f6a00ac0350052011c35480650006012c03b800b00d2007c02f80150e3e0dc402e8da315ce12241ba80a301660d241d28074802b002400f8069060200a42f78281038e0184010808d018a00ac0c380e901ce0d8400a87d5019e2a2c20482e680c317bc354828114f100ae0048301005217bc3548281038e0214163806104ce00ac11b87af000a2a2c35e86c503621f5401082e7063e39a202fc0290106017c04940778052117c00c809d0106017e38f805e802f038400b40658ea603940324073878604ac039406581be1be202fc301038e0a0401c883710fe06aa01fc621033100e63ee809b06c100be2e48064805300a44ba402d806a0dcc1b880be8053000c014803513d20a24016871f13d623a401780ab04c22572016c0370052000c01a89e9051223a41308021018a00bc05580f705fe064401a89e905120d843ec878d0fa628940e689eb17420dc46d185930072187c06b831f14661a0c07a4029805e00a44f580df01c6022a014c003005a00a401f8021011a0b1c13381bf006e073401a8927005e01a41b8848915ce030c35d837500620c7c0678593035e01e405780cd0692047201fc003060200d44f4803f124d00b600488e88053007c01740098006026401b8087055e0ac400b80190016015c352869f0d3210641fa8009006a00a402585c9072a01941c3848480530ab41578087006e006400583f50562005c20c8009006a01a402b86a50d3e1a64351809f0baa034c068802901b2283c03b83711b46062415c805f06c900a61578087006e006400582b1002e00d402b86a50806101406a8387002a12140168029048e02da04fc2af055a1a7c34c8229047609ac06b4099810e00641b9800a810f0abc00c800b0562005c35289c70032021a03acb5d01a6031c03a832a80bb0dc402e407f811a0b1a012c0dd004901ee3dd883b01dd01b61b48bc080bb1064559404f813201f2023c917000601744bd809f008e013c4ba86a91a75013e023804f0411011e023800b013e00d4036807f0b4601ec4ba406d800600d4036805d12f6027c2f588d9014a011c00583af070225ac4ba81a900aa29043cc879f15722d4c2ad837501da122406584a1173103b6266804500d10176023800b00ba0dc40dc405d92ea000c02e80470016027c01a80ed12d60ebc00981a900da0f8c5c48b3a81db25d446c891700aa000c01a806d00ba011c0058a410f2e02ac07b825480bb245c3a981cd008e002c04f8035000601b402e89750352179c076896b075e2fc459d831f0f2e035c516815281db027c001805d12ea179c48b85a3035200d403688d9008e002c60987990f3e2ae45a9855b06ea029402a80f709420444065837309110296023808786e2002a02ec8d9122e1d4c0e68047001606e4101896b074a1c841b182b5030601741ce404f8b6a011c005838d0952013c12183c8809f011c00580870b6a0e3425483e5180a14fc56282c31b2a2d82023c04f008e117c04a404f800600d448b806d11b2011c04f89750352179c136812b12d5011e48b809f0b3a) (q (ReplayFast.packedGroup 4 0x235c36280c1105e21cc21780248027003400480db008e005c0148005039a00d4062808500621172006c001000a011c0078029039a004401e83a10016127422580070d56024c001830105121c7c19780bb11a6223c46d84d7046a0844439887f10f210bc2198813145a1e843f6880b09220794006803b08ca141c1d8872b03820782004c001000a011c0078029039a004401e83a100161274049832f11a6000c00383010e3e0a2444781e700660084156808d058e02240df8051007221943f9884310fe02e4006857d0636007404840058002000c014800500260dc40048da3004e00b41b982c100bd0016000845f0006011c0148301000a236c4478093004600d40e6801300120a2438f801900ae01c446f82c30346010c0f3818100420e840628037010a006c0298449002a00ac07884990a0600bc03e40058002000c0238301000a015c00f81a3006a004c004828100e2047c38f85eb015a079c3e987d50fae1f645128a2d10ea2de43c68735027e109411a8351058a198426988ad007d00de000879716f228b4568806a804700040148035039a011c049871f0026000c0218021018a00c415683711b4600dc22c8065008a010402a802300b501160008029039a0dc402380930e3e004c001804300420ab40628035006200dc22c80650d42) (ReplayFast.packedGroup 1 0x8029008e000c002800b001e236c0498007039a0a2438f83010d56004401e88d3065e02ec24e83a1001a002406580bd0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462742 : (runProg 6 (evenMask 217) (s2462742,get4 s2462742 0) p2462742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h43 h48 h90 h92 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462742 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u37 Z1911 37),Z2790⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,(R Z2164 u122 122),(R u57 Z2917 57)⟩,⟨⟨Z547,Z3969,Z547,Z547⟩,Z1515,Z2377,Z3225⟩,⟨⟨(R u71 Z748 71),Z4080,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,(R Z2620 u59 59),Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨(R u7 Z343 7),Z3908,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1234 u84 84) u96 96),(R u43 Z2232 43),(R u121 Z2942 121)⟩,⟨⟨(R Z621 u5 5),(R Z3989 u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u27 Z1554 27),Z2468,(R (R Z3289 u48 48) u60 60)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4102,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u43 Z1773 43),Z2659,Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1115,Z2055,Z2841⟩,⟨⟨Z410,Z3929,Z410,Z410⟩,(R u92 (R u90 Z1326 90) 92),(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨⟨Z675,(R Z4010 u48 48),Z675,Z675⟩,Z1595,(R u121 Z2523 121),Z3338⟩,⟨⟨Z865,Z4122,Z865,Z865⟩,Z1849,(R u37 Z2712 37),Z3578⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,(R u71 Z1158 71),Z2122,Z2881⟩,⟨⟨(R u90 Z483 90),(R Z3949 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1483,Z2358,Z3158⟩,⟨⟨(R u7 Z710 7),Z4061,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1632 u28 28),Z2567,Z3403⟩,⟨⟨Z921,(R Z4149 u48 48),Z921,Z921⟩,(R u37 (R Z1888 u5 5) 37),Z2762,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z994 u28 28),(R u101 Z1933 101),Z2794⟩,⟨⟨(R u71 Z327 71),Z3884,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1197,(R Z2169 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z557,Z3974,Z557,Z557⟩,(R u90 Z1531 90),Z2398,(R Z3234 u59 59)⟩,⟨⟨Z759,Z4086,Z759,Z759⟩,Z1749,Z2642,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),Z2813⟩,⟨⟨(R u71 Z364 71),Z3913,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u27 Z1251 27) 57),(R u124 Z2263 124),(R u57 Z2951 57)⟩,⟨⟨Z635,(R Z3994 u84 84),Z635,Z635⟩,(R u27 Z1559 27),(R Z2484 u128 128),Z3321⟩,⟨⟨(R u1 Z827 1),(R Z4107 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1817 u107 107),Z2674,Z3527⟩⟩,⟨⟨⟨Z155,Z3820,Z155,Z155⟩,Z1126,Z2064,Z2855⟩,⟨⟨Z436,Z3935,Z436,Z436⟩,(R u27 Z1352 27),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z679,Z4015,Z679,Z679⟩,(R (R Z1604 u91 91) u96 96),Z2537,Z3353⟩,⟨⟨Z880,Z4128,Z880,Z880⟩,Z1865,(R u101 Z2729 101),Z3593⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3841,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),Z2140,Z2885⟩,⟨⟨(R Z488 u76 76),(R Z3954 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1496,Z2365,Z3180⟩,⟨⟨(R u7 Z719 7),(R Z4066 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2583,Z3433⟩,⟨⟨(R u27 Z932 27),Z4154,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u101 Z1892 101),Z2767,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u101 Z1938 101),Z2798⟩,⟨⟨(R u71 Z332 71),(R Z3896 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,(R (R u43 Z2191 43) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z570 u28 28),Z3979,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1535,Z2412,(R Z3259 u128 128)⟩,⟨⟨Z770,Z4092,Z770,Z770⟩,Z1754,Z2646,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2027,Z2824⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2278 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z652,Z4001,Z652,Z652⟩,(R u27 Z1565 27),Z2488,Z3327⟩,⟨⟨(R u65 Z843 65),Z4112,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1831,(R u124 Z2681 124),Z3534⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,(R u7 Z1135 7),(R u57 (R u43 Z2076 43) 57),Z2860⟩,⟨⟨Z447,(R Z3939 u76 76),Z447,Z447⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2336,(R u121 Z3137 121)⟩,⟨⟨Z696,Z4052,Z696,Z696⟩,Z1615,Z2551,Z3382⟩,⟨⟨Z897,(R Z4133 u48 48),Z897,Z897⟩,Z1869,(R u101 Z2742 101),Z3613⟩⟩,⟨⟨⟨Z290,Z3868,Z290,Z290⟩,(R u71 Z1174 71),Z2145,Z2897⟩,⟨⟨(R u43 Z497 43),(R Z3959 u76 76),(R u43 Z497 43),(R u43 Z497 43)⟩,Z1500,Z2369,Z3184⟩,⟨⟨(R u7 Z725 7),(R Z4070 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3439⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4160,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u101 Z1899 101),Z2772,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),Z1957,Z2802⟩,⟨⟨(R u7 Z338 7),(R Z3900 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1224,(R (R u43 Z2196 43) u59 59),(R u121 Z2938 121)⟩,⟨⟨Z602,(R Z3985 u84 84),Z602,Z602⟩,(R u90 Z1545 90),Z2462,Z3266⟩,⟨⟨(R Z782 u48 48),Z4096,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1761,Z2651,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,Z2048,Z2833⟩,⟨⟨Z387,(R Z3925 u48 48),Z387,Z387⟩,(R u92 (R u90 Z1316 90) 92),(R u101 Z2304 101),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z664,Z4005,Z664,Z664⟩,(R u27 Z1571 27),(R u57 Z2499 57),Z3333⟩,⟨⟨(R u65 Z853 65),(R Z4118 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1842,(R Z2696 u84 84),Z3572⟩⟩,⟨⟨⟨Z164,Z3829,Z164,Z164⟩,(R u7 Z1145 7),(R u121 Z2100 121),Z2869⟩,⟨⟨Z458,(R (R Z3945 u76 76) u96 96),Z458,Z458⟩,Z1469,Z2349,(R u121 Z3144 121)⟩,⟨⟨Z703,Z4056,Z703,Z703⟩,(R Z1628 u28 28),Z2563,Z3388⟩,⟨⟨(R u90 Z910 90),Z4138,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1875 37),Z2754,Z3617⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3876,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,Z2154,(R Z2910 u128 128)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R Z3965 u96 96),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,Z1508,Z2373,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4075 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1724,(R Z2615 u59 59),Z3449⟩,⟨⟨Z974,Z4167,Z974,Z974⟩,(R u37 Z1906 37),Z2783,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z991 u28 28),(R u37 Z1912 37),Z2791⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,(R Z2166 u122 122),(R u57 Z2918 57)⟩,⟨⟨Z548,Z3970,Z548,Z548⟩,Z1516,Z2382,Z3231⟩,⟨⟨(R u71 Z751 71),Z4082,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1730,Z2621,Z3467⟩⟩,⟨⟨⟨Z61,Z3752,Z61,Z61⟩,Z1054,(R u37 (R u7 Z1974 7) 37),Z2808⟩,⟨⟨Z360,(R Z3909 u96 96),Z360,Z360⟩,Z1235,Z2238,(R u121 Z2943 121)⟩,⟨⟨(R Z623 u5 5),(R Z3990 u84 84),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1556,Z2472,Z3317⟩,⟨⟨Z811,Z4103,Z811,Z811⟩,Z1788,Z2660,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2056,Z2843⟩,⟨⟨(R u65 Z418 65),Z3930,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u90 Z1328 90) 92),(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨⟨Z676,Z4011,Z676,Z676⟩,(R (R Z1600 u91 91) u96 96),(R u121 Z2525 121),Z3339⟩,⟨⟨Z868,Z4123,Z868,Z868⟩,Z1856,(R u37 Z2716 37),Z3579⟩⟩,⟨⟨⟨Z261,Z3837,Z261,Z261⟩,(R u71 Z1161 71),Z2135,Z2882⟩,⟨⟨Z484,(R Z3950 u76 76),Z484,Z484⟩,Z1487,Z2359,Z3168⟩,⟨⟨(R u7 Z713 7),Z4063,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1659,Z2568,Z3405⟩,⟨⟨(R u27 Z922 27),(R Z4151 u48 48),(R u27 Z922 27),(R u27 Z922 27)⟩,(R u101 Z1889 101),Z2764,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z995 u28 28),(R u101 Z1934 101),Z2795⟩,⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,(R u43 Z2177 43),(R u57 Z2926 57)⟩,⟨⟨Z564,Z3975,Z564,Z564⟩,(R u90 Z1532 90),(R u43 Z2401 43),(R Z3236 u59 59)⟩,⟨⟨Z761,(R Z4089 u48 48),Z761,Z761⟩,Z1750,Z2643,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),Z2815⟩,⟨⟨(R u71 Z365 71),Z3914,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1254 57),(R u124 Z2266 124),(R u57 Z2952 57)⟩,⟨⟨Z644,(R Z3995 u84 84),Z644,Z644⟩,(R u27 Z1560 27),(R Z2485 u128 128),Z3322⟩,⟨⟨(R u1 Z830 1),Z4108,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1818,(R u124 Z2675 124),Z3528⟩⟩,⟨⟨⟨Z156,Z3821,Z156,Z156⟩,Z1127,(R u57 (R u43 Z2067 43) 57),Z2856⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,(R u27 Z1358 27),Z2325,(R u57 Z3118 57)⟩,⟨⟨Z680,Z4016,Z680,Z680⟩,Z1609,Z2541,Z3359⟩,⟨⟨Z883,Z4129,Z883,Z883⟩,Z1866,(R u101 Z2734 101),Z3602⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3854,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u71 Z1169 71),Z2141,Z2886⟩,⟨⟨Z493,(R Z3955 u76 76),Z493,Z493⟩,Z1497,Z2366,Z3181⟩,⟨⟨(R u7 Z720 7),(R Z4067 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3434⟩,⟨⟨(R u27 Z935 27),Z4156,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u101 Z1895 101),Z2768,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1027,(R u101 Z1939 101),Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3897,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1205,(R (R u43 Z2193 43) u59 59),(R u121 Z2935 121)⟩,⟨⟨(R Z571 u28 28),(R Z3980 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1536,Z2418,(R Z3260 u128 128)⟩,⟨⟨Z772,Z4093,Z772,Z772⟩,Z1755,Z2647,Z3503⟩⟩,⟨⟨⟨Z87,Z3780,Z87,Z87⟩,Z1098,Z2030,Z2829⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),(R u37 Z2285 37),(R u121 Z3036 121)⟩,⟨⟨Z653,(R Z4002 u96 96),Z653,Z653⟩,(R u27 Z1566 27),(R u57 Z2490 57),Z3328⟩,⟨⟨(R u65 Z847 65),Z4113,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1836,(R u124 Z2684 124),Z3545⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,(R u7 Z1137 7),(R u57 (R u43 Z2080 43) 57),Z2861⟩,⟨⟨Z451,(R (R Z3940 u76 76) u84 84),Z451,Z451⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2339,(R u121 Z3138 121)⟩,⟨⟨Z699,Z4053,Z699,Z699⟩,Z1616,Z2553,Z3384⟩,⟨⟨(R u90 Z899 90),Z4134,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1870,(R u101 Z2745 101),Z3614⟩⟩,⟨⟨⟨Z293,Z3873,Z293,Z293⟩,(R u71 Z1175 71),Z2147,(R Z2906 u128 128)⟩,⟨⟨(R u27 Z499 27),(R Z3960 u84 84),(R u27 Z499 27),(R u27 Z499 27)⟩,Z1502,Z2370,Z3204⟩,⟨⟨Z728,(R (R Z4072 u48 48) u96 96),Z728,Z728⟩,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3443⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z4161,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u101 Z1901 101),Z2773,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1047 u5 5),Z1958,Z2803⟩,⟨⟨(R u7 Z339 7),Z3901,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1229 u84 84) u96 96),Z2223,(R u121 Z2939 121)⟩,⟨⟨Z605,(R Z3986 u84 84),Z605,Z605⟩,Z1546,Z2463,Z3268⟩,⟨⟨Z788,Z4099,Z788,Z788⟩,Z1762,Z2653,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2051,Z2834⟩,⟨⟨(R u1 Z389 1),(R Z3926 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u90 Z1317 90) 92),(R u101 Z2307 101),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z665,Z4006,Z665,Z665⟩,(R u27 Z1572 27),(R u57 Z2503 57),Z3335⟩,⟨⟨(R u65 Z856 65),(R Z4119 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1843,Z2700,Z3574⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3830,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u7 Z1146 7),(R u121 Z2109 121),Z2873⟩,⟨⟨(R u90 Z472 90),(R Z3946 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1470,(R Z2351 u48 48),(R u121 Z3149 121)⟩,⟨⟨Z704,(R Z4058 u48 48),Z704,Z704⟩,(R Z1629 u28 28),Z2564,Z3390⟩,⟨⟨(R Z913 u84 84),Z4139,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u37 Z1879 37),Z2755,Z3618⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3877,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,Z2156,(R Z2911 u128 128)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z3966,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,Z1509,Z2374,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z740 71),(R Z4077 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1726,(R Z2616 u59 59),Z3451⟩,⟨Z976,(R u37 Z1907 37),Z2784,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z992 u28 28),(R u37 Z1915 37),Z2792⟩,⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1195,(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,Z1520,(R u43 Z2394 43),(R Z3232 u59 59)⟩,⟨⟨Z754,Z4083,Z754,Z754⟩,Z1732,Z2633,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1056,(R u101 (R u71 Z1988 71) 101),Z2810⟩,⟨⟨(R u71 Z362 71),(R Z3910 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2260,(R u121 Z2944 121)⟩,⟨⟨Z628,(R (R Z3992 u48 48) u84 84),Z628,Z628⟩,Z1557,(R Z2482 u128 128),Z3318⟩,⟨⟨(R u1 Z814 1),Z4104,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1813 u107 107),Z2663,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1123,Z2057,Z2847⟩,⟨⟨(R u65 Z421 65),Z3931,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u90 Z1331 90),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z677,Z4012,Z677,Z677⟩,(R (R Z1601 u91 91) u96 96),(R u121 Z2529 121),Z3341⟩,⟨⟨Z876,Z4124,Z876,Z876⟩,Z1861,(R u37 Z2719 37),Z3589⟩⟩,⟨⟨⟨Z264,Z3839,Z264,Z264⟩,(R u71 Z1163 71),Z2138,Z2883⟩,⟨⟨(R u90 Z485 90),(R Z3951 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1494,Z2361,Z3178⟩,⟨⟨(R u7 Z714 7),Z4064,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2579,Z3408⟩,⟨⟨Z924,(R Z4152 u48 48),Z924,Z924⟩,(R u101 Z1890 101),Z2765,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z996 u28 28),(R u101 Z1936 101),Z2796⟩,⟨⟨(R u71 Z330 71),Z3892,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,(R u43 Z2181 43),(R u57 Z2927 57)⟩,⟨⟨(R Z567 u28 28),Z3976,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u90 Z1533 90),(R Z2406 u48 48),Z3257⟩,⟨⟨Z764,(R Z4090 u48 48),Z764,Z764⟩,Z1752,Z2644,Z3483⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),Z2011,Z2817⟩,⟨⟨(R u71 Z366 71),Z3915,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2271 u76 76) u107 107),(R u57 Z2954 57)⟩,⟨⟨(R Z647 u69 69),(R Z3997 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1562,(R Z2486 u128 128),Z3324⟩,⟨⟨Z833,Z4109,Z833,Z833⟩,Z1822,Z2676,Z3530⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,Z1128,(R u57 Z2070 57),Z2858⟩,⟨⟨Z441,Z3937,Z441,Z441⟩,(R (R u27 Z1362 27) u28 28),Z2329,(R u121 Z3132 121)⟩,⟨⟨Z685,(R Z4050 u96 96),Z685,Z685⟩,Z1610,Z2542,Z3372⟩,⟨⟨(R Z889 u26 26),Z4130,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1867,(R u101 Z2736 101),Z3604⟩⟩,⟨⟨⟨Z287,Z3861,Z287,Z287⟩,(R u71 Z1171 71),Z2142,Z2888⟩,⟨⟨Z494,(R Z3956 u76 76),Z494,Z494⟩,Z1498,Z2367,Z3182⟩,⟨⟨(R u7 Z722 7),(R Z4068 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3436⟩,⟨⟨Z940,Z4157,Z940,Z940⟩,(R u101 Z1896 101),Z2770,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,(R u101 Z1940 101),Z2800⟩,⟨⟨Z334,Z3898,Z334,Z334⟩,Z1206,(R (R u43 Z2194 43) u59 59),(R u121 Z2936 121)⟩,⟨⟨(R Z572 u28 28),(R Z3983 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u90 Z1543 90),(R Z2430 u107 107),(R Z3261 u128 128)⟩,⟨⟨Z775,Z4094,Z775,Z775⟩,Z1758,Z2648,Z3505⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,Z1100,(R Z2033 u48 48),Z2830⟩,⟨⟨(R u71 Z370 71),Z3921,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),(R u37 Z2287 37),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z659,Z4003,Z659,Z659⟩,Z1568,(R u57 Z2493 57),Z3330⟩,⟨⟨(R u65 Z849 65),Z4114,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1839,(R u124 Z2687 124),Z3546⟩⟩,⟨⟨⟨Z161,Z3827,Z161,Z161⟩,(R u7 Z1139 7),(R u57 Z2083 57),Z2862⟩,⟨⟨Z453,(R Z3941 u76 76),Z453,Z453⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2346,(R u121 Z3142 121)⟩,⟨⟨Z701,Z4054,Z701,Z701⟩,Z1620,Z2560,Z3385⟩,⟨⟨(R u90 Z907 90),Z4135,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1873 37),Z2748,Z3615⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3874,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,Z2150,(R Z2907 u128 128)⟩,⟨⟨(R u43 Z500 43),Z3961,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1503,Z2371,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z733 71),(R Z4073 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1712,Z2594,Z3445⟩,⟨⟨Z971,Z4163,Z971,Z971⟩,(R u101 (R Z1904 u69 69) 101),Z2780,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),Z2805⟩,⟨⟨(R u7 Z340 7),Z3902,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1230 u84 84) u96 96),(R u43 Z2225 43),(R u121 Z2940 121)⟩,⟨⟨Z609,(R Z3987 u84 84),Z609,Z609⟩,(R Z1550 u96 96),Z2465,Z3273⟩,⟨⟨Z799,Z4100,Z799,Z799⟩,Z1763,Z2654,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1108,Z2053,Z2837⟩,⟨⟨(R u1 Z392 1),Z3927,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u90 Z1320 90),(R u101 Z2310 101),Z3105⟩,⟨⟨Z667,Z4007,Z667,Z667⟩,Z1577,(R u121 Z2516 121),Z3336⟩,⟨⟨Z859,Z4120,Z859,Z859⟩,Z1844,(R u37 Z2703 37),Z3575⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3832,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u7 Z1148 7),(R Z2112 u107 107),Z2874⟩,⟨⟨Z473,(R Z3947 u76 76),Z473,Z473⟩,Z1472,(R Z2353 u48 48),(R u121 Z3150 121)⟩,⟨⟨Z705,Z4059,Z705,Z705⟩,Z1630,Z2565,Z3397⟩,⟨⟨Z917,(R Z4147 u48 48),Z917,Z917⟩,(R u37 Z1880 37),Z2758,Z3619⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1189,Z2158,(R u57 Z2915 57)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z3967,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1510,Z2375,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),(R Z4078 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1727,(R Z2618 u59 59),Z3452⟩,⟨Z982,(R u37 Z1909 37),Z2786,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,(R u101 Z1932 101),Z2793⟩,⟨⟨(R u71 Z322 71),Z3883,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1196,(R Z2168 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z553,(R Z3973 u48 48),Z553,Z553⟩,(R Z1525 u26 26),(R u43 Z2395 43),(R Z3233 u59 59)⟩,⟨⟨Z758,Z4085,Z758,Z758⟩,Z1734,Z2641,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),Z2811⟩,⟨⟨(R u71 Z363 71),Z3912,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 (R u27 Z1250 27) 57),(R u124 Z2261 124),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z631,(R Z3993 u84 84),Z631,Z631⟩,(R u27 Z1558 27),Z2483,Z3319⟩,⟨⟨(R u1 Z823 1),Z4105,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1814,Z2666,Z3525⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,Z1124,Z2060,Z2850⟩,⟨⟨(R u65 Z431 65),Z3932,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u90 Z1339 90) u122 122),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨⟨Z678,Z4013,Z678,Z678⟩,(R (R Z1602 u91 91) u96 96),(R u121 Z2532 121),Z3351⟩,⟨⟨Z877,Z4125,Z877,Z877⟩,Z1864,Z2722,Z3591⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3840,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),Z2139,Z2884⟩,⟨⟨(R u90 Z486 90),(R (R Z3953 u48 48) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1495,Z2362,Z3179⟩,⟨⟨(R u7 Z716 7),(R Z4065 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2580,Z3432⟩,⟨⟨(R u27 Z926 27),Z4153,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u101 Z1891 101),Z2766,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u101 Z1937 101),Z2797⟩,⟨⟨(R u71 Z331 71),(R Z3895 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,(R u43 Z2188 43),(R u57 Z2928 57)⟩,⟨⟨(R Z569 u28 28),Z3978,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1534,Z2411,(R Z3258 u128 128)⟩,⟨⟨Z769,Z4091,Z769,Z769⟩,Z1753,Z2645,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),Z2023,Z2819⟩,⟨⟨(R u71 Z367 71),Z3916,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2276,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R Z651 u69 69),(R Z3998 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u27 Z1564 27),(R Z2487 u128 128),Z3325⟩,⟨⟨(R u65 Z840 65),Z4110,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1825,(R u124 Z2678 124),Z3531⟩⟩,⟨⟨⟨Z158,Z3824,Z158,Z158⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z2859⟩,⟨⟨Z444,Z3938,Z444,Z444⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2335,(R u121 Z3136 121)⟩,⟨⟨Z689,Z4051,Z689,Z689⟩,Z1614,Z2547,Z3373⟩,⟨⟨(R u90 Z895 90),Z4131,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1868,(R u101 Z2738 101),Z3610⟩⟩,⟨⟨⟨Z289,Z3866,Z289,Z289⟩,(R u71 Z1172 71),Z2143,Z2891⟩,⟨⟨(R u27 Z496 27),(R Z3958 u76 76),(R u27 Z496 27),(R u27 Z496 27)⟩,Z1499,Z2368,Z3183⟩,⟨⟨(R u7 Z723 7),(R Z4069 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3437⟩,⟨⟨Z956,Z4158,Z956,Z956⟩,(R u101 Z1898 101),Z2771,Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,Z1032,(R u101 Z1941 101),Z2801⟩,⟨⟨(R u7 Z335 7),(R Z3899 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1212,(R (R u43 Z2195 43) u59 59),(R u121 Z2937 121)⟩,⟨⟨Z599,(R (R Z3984 u84 84) u96 96),Z599,Z599⟩,(R u90 Z1544 90),(R Z2434 u107 107),(R Z3262 u128 128)⟩,⟨⟨(R Z780 u48 48),Z4095,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1760,Z2650,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1102,(R Z2035 u48 48),Z2832⟩,⟨⟨Z386,Z3922,Z386,Z386⟩,(R u92 (R u90 Z1315 90) 92),(R u37 Z2291 37),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z663,Z4004,Z663,Z663⟩,Z1569,(R u57 Z2497 57),Z3331⟩,⟨⟨(R u65 Z851 65),Z4115,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1840,(R u124 Z2690 124),Z3551⟩⟩,⟨⟨⟨Z163,Z3828,Z163,Z163⟩,(R u7 Z1143 7),(R u121 Z2096 121),Z2866⟩,⟨⟨Z455,(R Z3944 u76 76),Z455,Z455⟩,Z1447,Z2348,(R u121 Z3143 121)⟩,⟨⟨Z702,Z4055,Z702,Z702⟩,(R Z1627 u28 28),Z2562,Z3386⟩,⟨⟨(R u90 Z908 90),Z4136,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1874 37),Z2753,Z3616⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3875,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1183,Z2152,(R Z2909 u128 128)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z3964,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,Z1504,Z2372,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z4074 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1723,Z2597,Z3446⟩,⟨⟨Z973,Z4164,Z973,Z973⟩,Z1905,Z2781,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1050,(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R u7 Z342 7),Z3907,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1233 u84 84) u96 96),(R u43 Z2227 43),(R u121 Z2941 121)⟩,⟨⟨Z618,(R Z3988 u84 84),Z618,Z618⟩,Z1553,Z2466,Z3279⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4101,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1765,Z2657,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1109,Z2054,Z2839⟩,⟨⟨(R u1 Z398 1),Z3928,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u90 Z1325 90) 92),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z670,Z4008,Z670,Z670⟩,Z1594,(R u121 Z2519 121),Z3337⟩,⟨⟨Z864,Z4121,Z864,Z864⟩,Z1845,(R u37 Z2710 37),Z3577⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3833,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u7 Z1149 7),Z2117,Z2880⟩,⟨⟨(R u90 Z476 90),(R Z3948 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1473,Z2356,Z3155⟩,⟨⟨(R u7 Z707 7),Z4060,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1631 u28 28),Z2566,Z3401⟩,⟨⟨(R u27 Z919 27),(R Z4148 u48 48),(R u27 Z919 27),(R u27 Z919 27)⟩,(R u37 Z1885 37),Z2760,Z3620⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3879,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2161,(R u57 Z2916 57)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z3968,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1514,Z2376,Z3211⟩,⟨⟨(R u71 Z746 71),Z4079,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1728,(R Z2619 u59 59),Z3454⟩,⟨Z986,(R u37 Z1910 37),Z2788,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462742 ok2462742)
