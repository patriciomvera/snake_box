import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2475000 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015642841255) (lf 69825498701915) (lf 3547567)) (node (lf 29139004465171) (lf 106115691372719) (lf 15638257865) (lf 14362402902)) (node (lf 12953297041) (lf 647245) (lf 132507192107241) (lf 123157516910646)) (node (lf 129204361715875) (lf 9003002017000365523092) (lf 139105067180253) (lf 125359358771296))) (node (node (lf 11074183301) (lf 532505) (lf 123710025212113) (lf 3391845)) (node (lf 118208171548823) (lf 106115691421873) (lf 1941613) (lf 116558433779736)) (node (lf 11476983971) (lf 15906513101) (lf 2023669) (lf 13087801408)) (node (lf 1433647) (lf 6510272585) (lf 1720444884832075838) (lf 1433647))) (node (node (lf 13490135177) (lf 68723570860077) (lf 1876069) (lf 3424627)) (node (lf 102815008792731) (lf 55530505183301) (lf 139104396091565) (lf 11543150636)) (node (lf 1026915284114751620) (lf 1712209) (lf 16980549861) (lf 14362894422)) (node (lf 62126769446929) (lf 16846135515) (lf 141304358772929) (lf 62126769446929))) (node (node (lf 1433759) (lf 139100905906333) (lf 1612349146650951718) (lf 3473791)) (node (lf 1302679) (lf 1630279) (lf 132507192058031) (lf 14362001460)) (node (lf 15637733541) (lf 14430150867) (lf 17114833147) (lf 15033172047)) (node (lf 132504104607889) (lf 139103322218709) (lf 3326223) (lf 132504104607889)))) (node (node (node (lf 1597573) (lf 1107986125593821334) (lf 140202833862875) (lf 3342663)) (node (lf 117108257235091) (lf 140200686117023) (lf 16175145161) (lf 17046757502)) (node (lf 15100747921) (lf 1695949) (lf 141303419347177) (lf 138550679928886)) (node (lf 1053937981860438178) (lf 5839151175) (lf 141304224522429) (lf 139653010145376))) (node (node (lf 319495) (lf 7010609527555859234970) (lf 1153045214564942032) (lf 3359079)) (node (lf 118209782210711) (lf 12953559217) (lf 68726792429613) (lf 126454038577176)) (node (lf 8338730055520019054755) (lf 15906611405) (lf 2007219) (lf 116561118134336)) (node (lf 11745452199) (lf 6510256201) (lf 140204578824383) (lf 11745452199))) (node (node (lf 95117487743109) (lf 68723839311925) (lf 1603340847750348836) (lf 3219847)) (node (lf 837756402579759250) (lf 117111747322053) (lf 139104127393965) (lf 11543371820)) (node (lf 11745419427) (lf 123709085556937) (lf 17114783959) (lf 13422420040)) (node (lf 132503030849709) (lf 14698569883) (lf 141303419248833) (lf 132503030849709))) (node (node (lf 1187981) (lf 1135012671898615964) (lf 131407143297191) (lf 425991)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 140203773452463) (lf 16107044916)) (node (lf 127555161342116) (lf 14430134419) (lf 17114816747) (lf 16912449615)) (node (lf 3959873587) (lf 139103322218653) (lf 3227943) (lf 3959873587)))) (node (node (node (lf 1597587) (lf 3691421721) (lf 140202699612375) (lf 3342673)) (node (lf 117108525670533) (lf 140200551866543) (lf 15906726115) (lf 100065759117336)) (node (lf 1008893188419813520) (lf 1794255) (lf 9445818464107210014896) (lf 109963645616186)) (node (lf 1417261) (lf 1108007568553951430) (lf 9445872513900345131228) (lf 1417261))) (node (node (lf 1368199) (lf 9224218816401005428890) (lf 6913024035) (lf 3195245)) (node (lf 1253401) (lf 565315) (lf 132507057873069) (lf 94568469331996)) (node (lf 55528357404677) (lf 663631) (lf 2023603) (lf 126456722931776)) (node (lf 16040452263) (lf 794697) (lf 9445881521099197104318) (lf 16040452263))) (node (node (lf 647185) (lf 68723570810909) (lf 8707908163813707907236) (lf 3441021)) (node (lf 10478164998020038606868) (lf 117111478853765) (lf 1957999) (lf 12482723892)) (node (lf 15503581351) (lf 132506252353737) (lf 16577650871) (lf 125357748158536)) (node (lf 12953460909) (lf 68725987057693) (lf 3227907) (lf 12953460909))) (node (node (lf 1712273) (lf 69823350956063) (lf 8781695141208057757862) (lf 12885426183)) (node (lf 14966841503) (lf 114912455614661) (lf 9372026984762097385646) (lf 105565330604086)) (node (lf 1400875) (lf 12544200348022960848916) (lf 16846119099) (lf 123159530176596)) (node (lf 12282388627) (lf 139103053652125) (lf 3326257) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 450585) (lf 9371950412022486253726) (lf 3342687)) (node (lf 954848893111279748) (lf 7084410014100092207262) (lf 16846282987) (lf 13087473688)) (node (lf 11208532131) (lf 1053962173398220994) (lf 1007715) (lf 117660227125306)) (node (lf 6936768500368374268044) (lf 1108007568553853078) (lf 9335178535360133824700) (lf 6936768500368374268044))) (node (node (lf 110511187370117) (lf 33539064504365) (lf 15772475619) (lf 3457393)) (node (lf 84122707067016) (lf 1630403) (lf 139104396091621) (lf 105563585773596)) (node (lf 11611185285) (lf 1712335) (lf 1859795) (lf 13423370312)) (node (lf 62125695688749) (lf 6241869851) (lf 141304359002337) (lf 62125695688749))) (node (node (lf 1302673) (lf 139100906021037) (lf 1892455) (lf 3359103)) (node (lf 12684861589) (lf 125908377182341) (lf 132507192090855) (lf 13422362676)) (node (lf 127005875364007) (lf 8855446076609906966672) (lf 8389615675) (lf 14227767375)) (node (lf 132504104607917) (lf 123709890977949) (lf 3547567) (lf 132504104607917))) (node (node (lf 12013707411) (lf 106115691405495) (lf 128108608659657) (lf 647175)) (node (lf 15100797081) (lf 8560226109437932765320) (lf 1657386792662171728) (lf 12214460470)) (node (lf 129204361732267) (lf 1098999269653364932) (lf 1711436586065559612) (lf 123159664394326)) (node (lf 4094074917) (lf 9298167940976811278492) (lf 3522869) (lf 4094074917))))) (node (node (node (node (lf 1106053) (lf 855784546461073558) (lf 69825498701855) (lf 3227973)) (node (lf 29139004497941) (lf 106115691372703) (lf 132506789388489) (lf 15033171975)) (node (lf 15100780689) (lf 745549) (lf 132507192107217) (lf 125356540198966)) (node (lf 129205167055019) (lf 1098999269653250196) (lf 139105067180221) (lf 126458870415456))) (node (node (lf 13221666949) (lf 1531963) (lf 15101321437) (lf 3424613)) (node (lf 118209782161559) (lf 12953575613) (lf 68727060930661) (lf 117657945423896)) (node (lf 12013854883) (lf 14832738501) (lf 2056437) (lf 109964048269376)) (node (lf 11879702699) (lf 794711) (lf 1720444884831944766) (lf 11879702699))) (node (node (lf 7379382255801213173892) (lf 68723570860061) (lf 1603340847750594628) (lf 3252619)) (node (lf 120407194820755) (lf 55531042054213) (lf 139104127590605) (lf 100067101294636)) (node (lf 1368103) (lf 62128917192781) (lf 16980549845) (lf 15033983072)) (node (lf 11215908654132681342992) (lf 14832853147) (lf 141304224686305) (lf 11215908654132681342992))) (node (node (lf 927837191354318982) (lf 864795044787617948) (lf 131407143526599) (lf 3539327)) (node (lf 1564831) (lf 56630687899719) (lf 140203907735727) (lf 15033172020)) (node (lf 11879620745) (lf 14698586323) (lf 16980599019) (lf 15034081376)) (node (lf 1466419) (lf 123709890928797) (lf 3522845) (lf 1466419)))) (node (node (node (lf 1204359) (lf 1107989974220062870) (lf 140202833862871) (lf 3195211)) (node (lf 117108525670547) (lf 105015911309487) (lf 1080992019110461640) (lf 85772107743256)) (node (lf 15101075609) (lf 1679555) (lf 132507057856721) (lf 139650191573046)) (node (lf 1053944579064430763) (lf 6376054855) (lf 139104664527037) (lf 1053944579064430763))) (node (node (lf 581639) (lf 9224227824150620029098) (lf 1859683) (lf 3408231)) (node (lf 6715326495144419672198) (lf 17248559293) (lf 110016824868412175078228012) (lf 131951596797976)) (node (lf 1351717) (lf 14832738445) (lf 2056439) (lf 117660629778496)) (node (lf 12819226795) (lf 794709) (lf 9445881521099734106334) (lf 12819226795))) (node (node (lf 774704907479523460) (lf 35738221912093) (lf 130307497435301) (lf 3375485)) (node (lf 981871590655615122) (lf 125907840344261) (lf 9298240007368016167116) (lf 123156845821996)) (node (lf 12282290339) (lf 132505178579145) (lf 17114783927) (lf 116561655005256)) (node (lf 12953460911) (lf 16846119067) (lf 1157564759124345056) (lf 12953460911))) (node (node (lf 1187977) (lf 1564735) (lf 135805189808295) (lf 1105972)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 9372026984762366017742) (lf 16912449588)) (node (lf 127554490237064) (lf 14698569875) (lf 17114816731) (lf 17046683727)) (node (lf 3959840803) (lf 139103053717709) (lf 3309863) (lf 3959840803)))) (node (node (node (lf 1597603) (lf 450613) (lf 140202699579551) (lf 3342675)) (node (lf 702645114753925252) (lf 140200551866527) (lf 16846266603) (lf 102264782405656)) (node (lf 1335331) (lf 1794243) (lf 9445818464107209818288) (lf 12482895930)) (node (lf 59926672416805) (lf 999917328870719638) (lf 9445872513900345131196) (lf 59926672416805))) (node (node (lf 1630343) (lf 9224227823600260169882) (lf 15504023779) (lf 3375473)) (node (lf 10268893333) (lf 581699) (lf 139104127639781) (lf 10469408796)) (node (lf 11611185315) (lf 647239) (lf 2056419) (lf 131954281152576)) (node (lf 16040583343) (lf 794649) (lf 9445881518900173848766) (lf 16040583343))) (node (node (lf 647215) (lf 68723570745373) (lf 9003056068993060733092) (lf 3473789)) (node (lf 10478164998020038557708) (lf 125907571875973) (lf 69826572574823) (lf 12885426228)) (node (lf 15503646887) (lf 123709085524113) (lf 2056315) (lf 131954818023496)) (node (lf 11879686289) (lf 68725718556701) (lf 3326211) (lf 11879686289))) (node (node (lf 14027202705) (lf 69823216705591) (lf 9076843046387410583718) (lf 12886007872)) (node (lf 12953313437) (lf 114912455614601) (lf 9372022478413690945710) (lf 12214362166)) (node (lf 32438613270563) (lf 121510330785989) (lf 2072701) (lf 126458065109076)) (node (lf 12550824099) (lf 9298167940976811344076) (lf 3375413) (lf 12550824099)))) (node (node (node (lf 10000343173) (lf 4362510361) (lf 1843297) (lf 3490145)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 16040943787) (lf 109961363914776)) (node (lf 11476967587) (lf 5436448837) (lf 1007667) (lf 123157785346106)) (node (lf 8707709976289488486564) (lf 9076798001593970114710) (lf 9445872510601273245884) (lf 8707709976289488486564))) (node (node (lf 13490004101) (lf 33539064504349) (lf 15504007331) (lf 3482023)) (node (lf 32437673631771) (lf 1728707) (lf 132507057823949) (lf 109961632350236)) (node (lf 15369347237) (lf 1695943) (lf 1859763) (lf 647235)) (node (lf 62126769446959) (lf 6107586587) (lf 141304359002305) (lf 62126769446959))) (node (node (lf 1433745) (lf 139100906021021) (lf 1612349146651181126) (lf 3383707)) (node (lf 6375596059) (lf 7822338331541218279556) (lf 140203907735787) (lf 647220)) (node (lf 8486322024707295297670) (lf 1728595) (lf 8523833451) (lf 14228774996)) (node (lf 12953460881) (lf 139103053766869) (lf 3162383) (lf 12953460881))) (node (node (lf 10403111059) (lf 106115691405487) (lf 15638257893) (lf 1105999)) (node (lf 15101075615) (lf 1044945627757707400) (lf 1657386792662171696) (lf 13893025846)) (node (lf 102815948431523) (lf 990909030104334484) (lf 14020088513050138345532) (lf 125358687682646)) (node (lf 11363464594523139899412) (lf 9298154428528259072156) (lf 3359035) (lf 11363464594523139899412))))) (node (node (node (node (lf 1204357) (lf 1107989974220161190) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 29139004465157) (lf 140200686117047) (lf 16175145189) (lf 15033491552)) (node (lf 15101075613) (lf 876623) (lf 132507192074417) (lf 126456051843126)) (node (lf 129205167022243) (lf 1761367) (lf 141304224719085) (lf 131956428636256))) (node (node (lf 13221798021) (lf 94905178124558541550665770) (lf 15101305041) (lf 3457381)) (node (lf 100615985488019) (lf 141300197744829) (lf 62129722662957) (lf 123155503644696)) (node (lf 15235080355) (lf 15906480325) (lf 2007267) (lf 12885549120)) (node (lf 12819243183) (lf 712777) (lf 1720444884026638398) (lf 12819243183))) (node (node (lf 1155085) (lf 35738221977645) (lf 1603340847750594596) (lf 3449251)) (node (lf 120409073901723) (lf 55530236715013) (lf 139104127590573) (lf 105564659515436)) (node (lf 56628540203047) (lf 62128917192721) (lf 16443547861) (lf 15436636262)) (node (lf 11879702701) (lf 14967070931) (lf 141304224686273) (lf 11879702701))) (node (node (lf 1187857) (lf 1135012671898730652) (lf 127008828350631) (lf 10200743943)) (node (lf 1826975) (lf 98530627489893313900199942) (lf 131407411994799) (lf 15301640244)) (node (lf 15637815461) (lf 14295916691) (lf 16980599003) (lf 15301640271)) (node (lf 3691421747) (lf 139103322218701) (lf 3162407) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 9076653868811560468630) (lf 123710025162911) (lf 3244363)) (node (lf 117108525703317) (lf 105015911309471) (lf 7449960491) (lf 94568200896536)) (node (lf 15101075601) (lf 1794253) (lf 132507057660081) (lf 105565599039546)) (node (lf 1053944578930204834) (lf 118211661586583) (lf 139104664395965) (lf 1053944578930204834))) (node (node (lf 1122439) (lf 9224227824150620029082) (lf 6913040483) (lf 3424615)) (node (lf 7895918115861830975622) (lf 17248559281) (lf 132507057873125) (lf 138548666662936)) (node (lf 55528357404707) (lf 15906480269) (lf 2023651) (lf 123158187999296)) (node (lf 16040452267) (lf 696393) (lf 9445881521099734106302) (lf 16040452267))) (node (node (lf 918820095555379332) (lf 33538661785629) (lf 9003074085041039229124) (lf 3391869)) (node (lf 981886983952629915) (lf 112713432342661) (lf 8855504637150434525356) (lf 131952938975276)) (node (lf 15503515811) (lf 132506252353741) (lf 16577781975) (lf 117661166649416)) (node (lf 16174686383) (lf 9224371956933029675162) (lf 1157564758318907584) (lf 16174686383))) (node (node (lf 11879456905) (lf 69823350956087) (lf 9076870068535266394310) (lf 12214919222)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 17046683700)) (node (lf 127555161342088) (lf 1744981) (lf 17114816699) (lf 17047347326)) (node (lf 12550856883) (lf 121510330736797) (lf 3244331) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 4362526745) (lf 8265145767599913156766) (lf 3424597)) (node (lf 954848893111279762) (lf 140200551833775) (lf 15906726059) (lf 105563317338136)) (node (lf 2617548835) (lf 1925315) (lf 9445818464106941382832) (lf 13893058618)) (node (lf 130303739125925) (lf 1108007568553951382) (lf 9445872513900345000124) (lf 130303739125925))) (node (node (lf 9731907717) (lf 1548349) (lf 15772459235) (lf 3408241)) (node (lf 84122774184073) (lf 680003) (lf 130307900350637) (lf 100066027552796)) (node (lf 15369281699) (lf 778319) (lf 2056403) (lf 138551351017536)) (node (lf 8781505959783715651750) (lf 598041) (lf 9408965512754617893054) (lf 8781505959783715651750))) (node (node (lf 9961593105864873607174) (lf 106115557187757) (lf 9003074083391570215076) (lf 3506557)) (node (lf 12684861595) (lf 125908377247941) (lf 62129856897071) (lf 548916)) (node (lf 100617059360931) (lf 132505178546321) (lf 8523849851) (lf 138551887888456)) (node (lf 16174686381) (lf 123709890978005) (lf 3350935) (lf 16174686381))) (node (node (lf 10134659219) (lf 69823216705583) (lf 9076870068535266164902) (lf 1597575)) (node (lf 15100797085) (lf 1044949476249747652) (lf 1974385) (lf 13087719478)) (node (lf 10994736874783114616866) (lf 121510330785941) (lf 1711436586065690716) (lf 131955623329876)) (node (lf 12550824083) (lf 8265136760400524181660) (lf 3424565) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 532533) (lf 6510338129) (lf 3514795)) (node (lf 118207768879251) (lf 9371806279240076607646) (lf 15772442795) (lf 10201194520)) (node (lf 12013838499) (lf 14027432133) (lf 811059) (lf 139650460008506)) (node (lf 8707709976289488486540) (lf 6510272597) (lf 2089087) (lf 8707709976289488486540))) (node (node (lf 10268844169) (lf 68723570860085) (lf 15772442787) (lf 3359091)) (node (lf 32437539397651) (lf 1859779) (lf 132507057823917) (lf 10469629980)) (node (lf 15369281669) (lf 1827023) (lf 1728691) (lf 1597519)) (node (lf 62126769446957) (lf 14967087323) (lf 141304358904033) (lf 62126769446957))) (node (node (lf 1302663) (lf 139101174472877) (lf 1612349146651181094) (lf 3408255)) (node (lf 6375858207) (lf 8412634141899923931268) (lf 132507192090799) (lf 1695796)) (node (lf 11879637157) (lf 5839167571) (lf 8523833435) (lf 14362001487)) (node (lf 16174817457) (lf 139103053766813) (lf 3211535) (lf 16174817457))) (node (node (lf 7748434236364146507923) (lf 106115691405471) (lf 132506789404873) (lf 1695879)) (node (lf 12953297049) (lf 1044949476249747592) (lf 1657386792661942320) (lf 116560447045686)) (node (lf 129204227498147) (lf 1098999269653364884) (lf 1711436585126035516) (lf 126458199326806)) (node (lf 1499191) (lf 9298167940976408625308) (lf 3440955) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 1107989974220161174) (lf 123710025195735) (lf 3293511)) (node (lf 46732801187861) (lf 140200686117039) (lf 15638241481) (lf 15436144742)) (node (lf 12953264273) (lf 12175328519692063703106) (lf 132507191877809) (lf 131953610063926)) (node (lf 837765199746654370) (lf 6376054867) (lf 141304224653501) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 94905178124558541550665754) (lf 17248821469) (lf 3539301)) (node (lf 118209782145171) (lf 17248559295) (lf 68727060930605) (lf 125354526933016)) (node (lf 15235113123) (lf 13758931085) (lf 2007251) (lf 13893107776)) (node (lf 16040468655) (lf 712729) (lf 141304358887615) (lf 16040468655))) (node (node (lf 24740957888517) (lf 35738221977629) (lf 1603336999258325028) (lf 3187075)) (node (lf 120409073868947) (lf 97926090784102505085681668) (lf 130307497500845) (lf 109962706092076)) (node (lf 10846928735012479320070) (lf 101553310987325458780586000) (lf 17114783975) (lf 17047249022)) (node (lf 106114751783085) (lf 14967070875) (lf 141304224555201) (lf 106114751783085))) (node (node (lf 5436219409) (lf 1135011022429847708) (lf 135805726941383) (lf 10201653272)) (node (lf 10671579287) (lf 127008023060679) (lf 140203773485231) (lf 15435874356)) (node (lf 96768164659336) (lf 14698602707) (lf 16980598971) (lf 16107044943)) (node (lf 3959857203) (lf 123709890863261) (lf 3211559) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 4362526773) (lf 140202833862815) (lf 3244369)) (node (lf 117108257235077) (lf 140200551866551) (lf 16040960235) (lf 10200973336)) (node (lf 864778000343957648) (lf 1925325) (lf 9445818464107210014928) (lf 13087752250)) (node (lf 1053944579064422562) (lf 122609976533143) (lf 139104127525053) (lf 1053944579064422562))) (node (node (lf 1237127) (lf 9224227824150619963546) (lf 7181475939) (lf 3457383)) (node (lf 7896026205551422750854) (lf 1153027620231151792) (lf 139104396091627) (lf 139648178307096)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 2023635) (lf 125357211287616)) (node (lf 12819226791) (lf 696345) (lf 9445881521099733975230) (lf 12819226791))) (node (node (lf 918828892453732493) (lf 68723570810925) (lf 9003074085041039229092) (lf 3416479)) (node (lf 1286173) (lf 125908377215173) (lf 9298226494919463764140) (lf 12214255668)) (node (lf 12282355879) (lf 132505178579089) (lf 16577781943) (lf 123158724870216)) (node (lf 132504104607919) (lf 1810525) (lf 3195139) (lf 132504104607919))) (node (node (lf 1450129) (lf 69823350956079) (lf 9076870068535266394278) (lf 12483354682)) (node (lf 14966579351) (lf 1646665) (lf 9372026984762365821102) (lf 102266795671606)) (node (lf 127555161325704) (lf 5704818709) (lf 16846250171) (lf 117661971955796)) (node (lf 12282388643) (lf 139103053717661) (lf 3178801) (lf 12282388643)))) (node (node (node (lf 1089541) (lf 532535) (lf 9371954918371161129118) (lf 3318163)) (node (lf 954848892909928580) (lf 140200551833759) (lf 16040943843) (lf 10201096216)) (node (lf 2885984291) (lf 1925339) (lf 9445818463007429755056) (lf 116560715481146)) (node (lf 130304812884133) (lf 1108003719927611542) (lf 9445872513899808129212) (lf 130304812884133))) (node (node (lf 10268778629) (lf 35738222026805) (lf 15369789603) (lf 3441009)) (node (lf 10268893321) (lf 1614019) (lf 139104127639725) (lf 102265050841116)) (node (lf 125905692565667) (lf 909391) (lf 2056371) (lf 139650862661696)) (node (lf 1450033) (lf 6241869907) (lf 141304359002353) (lf 1450033))) (node (node (lf 1187975) (lf 139101174472891) (lf 9003074085041038983332) (lf 3539325)) (node (lf 121506572230805) (lf 117111747289221) (lf 69826572574767) (lf 1597492)) (node (lf 127005875298467) (lf 132506252353681) (lf 8389615707) (lf 139651399532616)) (node (lf 106114751766673) (lf 139103322218715) (lf 3449251) (lf 106114751766673))) (node (node (lf 10403094675) (lf 69823216705567) (lf 9076870067985174806694) (lf 13422878792)) (node (lf 12953313433) (lf 936859236700815496) (lf 62129856946257) (lf 109963377180726)) (node (lf 102816082665643) (lf 121510330671253) (lf 1711436586065690684) (lf 139652204838996)) (node (lf 837769598262853778) (lf 9298167940976811344028) (lf 3473717) (lf 837769598262853778)))) (node (node (node (lf 13221568645) (lf 434201) (lf 1585320401457348688) (lf 3375461)) (node (lf 100615985504407) (lf 1581121) (lf 9224444023324234498218) (lf 13892780056)) (node (lf 15235063971) (lf 14832771277) (lf 1666398938913718322) (lf 12885450816)) (node (lf 8707709976289488437388) (lf 712789) (lf 1720444884832075870) (lf 8707709976289488437388))) (node (node (lf 13490069641) (lf 33539064438813) (lf 8634112179769926238370) (lf 3391859)) (node (lf 50031738724379) (lf 1613893) (lf 139104396091597) (lf 138548935098396)) (node (lf 125905692565637) (lf 1958095) (lf 9224480056518695862450) (lf 14228676692)) (node (lf 62125695672337) (lf 14832853203) (lf 141304358904001) (lf 62125695672337))) (node (node (lf 1433735) (lf 139101174472861) (lf 1612345298024710182) (lf 3441023)) (node (lf 1302683) (lf 8412670172895966150788) (lf 140203907735783) (lf 14227767348)) (node (lf 11208532105) (lf 102157552558725185994768402) (lf 8523833403) (lf 14362992726)) (node (lf 16174686353) (lf 123709890928845) (lf 3244303) (lf 16174686353))) (node (node (lf 1220629) (lf 140200686117051) (lf 16175145191) (lf 14228185172)) (node (lf 15100780697) (lf 1044949476249731208) (lf 1657386792527724592) (lf 117659958689846)) (node (lf 129205167038635) (lf 1098995421161226388) (lf 141304224768189) (lf 139652339056726)) (node (lf 4228309031) (lf 1826911) (lf 3350935) (lf 4228309031))))))
set_option maxRecDepth 524288 in
private def p2475000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c42d7833f0a6e1264102815309d9237e14a829700c5237633987270a960e7c395840b01460e54084853d1005232605080628b670dbc10f88cd02161ee22d8c5b30a5616c2459c3ad0e46122446445f5861e17d23dcc2130d210dbe1d5836e88af03f41fb445188ae14942284623803e059a1b7c21f0e5a1a941b787630d0a188c1fec2130e010fde1fe830d07ed188e14281070c46053c3dc46238a96081410585370146027c2d783bd08290dbe1e785bf04261c04142854b049e1e14253857d0ca2191431186570c0217e446e8781025e1124459836f03f523763428743075a0e7c3a78779090e0104051820701721f2c01082ad02dd223601d888c91b719bc03148d987fe0e5246bc49b031123560ef88d3807e05b2468c1e7047a07ea467c5550b45180e3218602919b084c37848cb808205b2464c04105fd231e2a3843b0a7d23162958521118712fc2c848c1872e0e641b38416917f0744157404d8656013245ec55907a215e245dc52f06f122e61f7837c9007082410381af100522de07283bd0846105a1c1c23d103d0dee1bd8527070522d629582049167146c28e857b1163189422248af80820bea456c2e710fa11b421c831889ff1f5c27f48ab82961f7240dc1d7038e018a2edc1c30bb60152312c81b0c4922a62518576863b0c7428b46898ac21a243a3c8a90d5d1a262b087470e6e1a243ab810b07621e223bbc42d08b51d1e2b088aa8d13158434487470eed1eb63d681fa9157087437648a9843e1bb2306c0a704110c1e30683068eff028c1cb46898ac21bb41cf86890efd1ede2998523090e113a3b6c0a3040d1a262b0876d0d1214dc2958213043e087438586af0e6e028c405820705061eda453c21f0d5d22960ee8516914702dc0b348458912145a3d3c21d0e6d1d1e2b087470eda21142b185350a461e9a450c14b040921a629a852310d1063e0d48121031d227e1698452913b221409e816b089e114c192801f05b51eee07c87ba9137028c104489988f605a244bc4450a3215da44ac53f04660d8c44a4571845608a42b8889581ce032a421c8430b260c8c422488787b6221a449c1ed04f208b2448c077111f0f0c065488d827a05aa445c06f00c5222616a8378910f0d8c1c048858a8a04f416c84529107136c440c4af0a1d21fe26c843908d921f62038367072121ee04f80628f831f042fd487986c60de243bc1cd00c521d62568873886a1132438c08f06fd21be01c82d105f521b626f815308dd1e9e3d3886890d70a142d6486985920de2433c1e1039e018a432c06f034e018a431c42d08890d161a284fe90c30bb424082e890bf15542bb47af83ce08f40fd87af0aed210e2cb8595095e12fc421485d8abe089242dc0fd01fe1cb2428c1b1034e05b22cdc1d110a1165e2cb85230b3521560bb885490b306bc0b6485789a613e230ec5bb0c392156145822a90a7084c37f429385220a4c03147cb83de1f2a428c13302cd213e04683ef0a8621361b0837c84fb09ec13e484b851e081a424c14f0516080a423c53906f921162b188438aca0c62420c543107f0fbc12f8594907b0a1c14480628c5305b408c816e8c17182c314483b84f2081a41cc14b041120de0a78062906b09243564833839a05b2418c1f503e60052417c13502d520b625c844e90570c9419185909053054c0b548278ac21642412c56d0465208e173854d072d20862aa84a90aed207e2ac857881a30344223481d8a5608b240dc63b0ca5206607182ae902f15141678452902b052c0f7820890270a142a585ac90230054407c2b705720bea406c7ad088d09f613e80629017053c400c80105022026298820a900f052c0f78202900b0694401c0e300c5200614082028fff072c0a7816c8bb317642f147fd8396018a3fdc6350c43193c31047f982de05b408c81408fef0d8c1be47f585fa0bec18e82de8fd7151429c84370fd60dfa3f9c2e708e51b3636681d103aa1cca366c6c503ba1b323f8c541098a164a3f7c08901711cfe39f80148fdb10b422347eb811200523f4c6450c451f9e387866f00291f962dc872c8fc7077428a47e1887a14fa3efc0eb0195182e32d86328bbb015418385dd0c92182a3eec205041203b405647db87de165230ec5610b25186e30e861a8fb30d841cb47d78f5218d23eac7d10c6518b6322862c8fa7026c10347d18cb619623e7c62d0c8a197a3e6c43308f611ba3e5c1f100291f261f7859887cf0f9c1ec83188f8f0e9c3a647c58bb217e23e1c36107211f0632d864a8f7f1c8c10e86d88f7b02241b2837c8f770424031463d8c7a147a3dcc0f700c5005e00b80008f6f041c03147b5807a1a6a3d9c12102b51ec607d810d00c51ebe2eb86508f53193c326479d8f3a1ea2068c61f0177196c314404781a6034402380bd0176000402a85cf0c9217723d4c5af0f521b623d6c5f70f5718ec31247a9843a084c39182850ded1e9e1ed83eb06311e9610986f68f470a1414782628f43000418385d10c8618323cfc3e10b2117d618b83fa8baf175c2fa45d58ab215da2e9c0010baa174a3cec54b0f361bda2edc5db0c8e17ba3cdc2130db11e6623f815302d90c5618a8014828b051426a845c8f2f1e541d183b10e991e563bc83a50e9d1e4e1d183b30d451e463b783a30ee11e3e16783788f1b085c3c5c21d0d9d085610782150d1d) (ReplayFast.packedGroup 6 0x1152323c1f304611916291853506fd11c6238852d08e9031e06383128c87004431846418e4e05fc004872702f605fc00886388c7f15643d740158d0a005231ec6670c7918ee336863a8c7319cc31c46358cd618d2318c67f0e7d18be34086308c2f1a1c31745ff8cee185a1a3c33b068d0c6633e83188b9f19ec2ff42b980660ae2176c0310b9d0bae19d82ec85d30cec17442b386760baa015c333056600aa18cc6750631004e00983188013002418c401180220c6200ac743002918f634c80148c771bd400a46398e42005231ac6d7002918c63a080148c5f1d1400a46178e7200522ffc73d00290c4e189801485730ae400a42bb85760052185c30b00290ade15b8014857b0af400a45f18bfe17c2303c6170c0d17a632185e88c0b190c30240018c92000230ac6490c61179632385e48a3f191428f45df8c9e177a309c63b0c71184631d862e8a3f190428f45df8c7e147a15ac613056901562ef8054808f08fc0234601801222722fdc2b7108517e615e87ea8beb203c3fa45ed891223521afc5b711050d1e15c886085cb07b442a42c783da21220a3c029028d0ad615a835e85630ac4163402b80560b9219cc331068d08be19c822e87ef0a3c1fb45e3867e21922e8c543110d0b6e15b82da808700b4021435986720d62056c02f015902be01780ae815700bc05545cf83521eca276c33f09d9056e018815a87cf0f9c3c84417867a105a16ec2b705b913ae19f84ea89df0cfc27744f1867e13c221fc2bd087d106619e8418882b0cf420a42ed85720bb2174c2b905d113ce19f84f285d70ae41754579835a235a06bc0d711211266269848d885a1172202c54d05ce11b21fdc2e7115d0fde2a5856d0b6900062e78000878300d40b343838cb617ea1b7c06f1009045e053820681bb196c31e401781ba005c08b86c486bb0ffc1c84117880a087c34640178c2a0fec00b81d1022d0c261cf83af0d450a362a880a9040d089629b85ae82eb0f041de85ae822f101408b857306da0c242fa83f702ea1674112857906de087c32b868b0cce1a4c34c8601010e079c2fc81fb025603ec3d8814f02ce0eb41cf869b0d4615443084225880a045c2b9836d07ee09541124175880a045c2b9836d07ee05d445385c10a96108c24c85af029e099629b8204844b109c1574175880a045c2b9836d06120fdc2e48423114e152c1ae85af005e14dc10341178ae60db418483f7021a16cc10f8666802f005c069c21f0d29005e00b83fb0ce615cc1b6830907ee07143dd404589c6144a00bc61507f6011400b86730e4215cc1b6830907ee087c34a87bb0212053c22b820b0f9602dc09c8166808b154424b4017808a069413583fb0d72021c12886730e3e1c84338857306da0c242fa83f70c2a037436681d311be018c39b828d01da1554386836f03ce192c32b865b0c0217ec32c85f9044a089c2d088d1017a135c24684d3022e1cc40ba854f02a617b410486430f96174400b404587f61ae4043857306da0c241fb83cf0c6a1c34132821f0d2a094433987bb03560e0c32b86010bc617e406988d1008a04ac0cc463587f619cc2b9836d06120fdc30a828b043e1eec34a43fb87f6041431a468381460e4a326c71511b518d61fd821f01fe1a5230cc1010b650fee1d5885b07e504962b7848f092a0fec2d64123824a048c29f457984a208f435b43fb8a6208aa1ccc0cb04590e4e1c9852f07310dbe1e7838306de1c7412883118aaa15e2184c30906220fea30ac371080a2332117c31f06b108a6117853704510fce1d583af0d490f9e1d5839f0ef10f661e083c304590dc6109821f0d210b7e15b82de86df1c3c1f386b686bb108c08687b1107a138c2d840dd843e0dbc06e83d9119a087c1b780dd07b20f3c34a8737075a1c8c12785550af21944322861500820f3c1d5839f0e5a1cac1a880a30aa222cc05c835d057e01fc1b8435d8e4e0d6c1ae872b014622dc1ca43d987b20db42b983ad07e61a6a22bc207040a027c41b43d9849e064420286af0c320d442e483cf0aaa15e4325865b0cb21a7c33386990ae612240ee851508ae13441ec83c10786168413582af0f62099c0d68851046600ec4184619880a0eac3524611807e00ec03187cb0bc3053c10244578a2a145c194848f063110162b9836d07e5037610f836d0ae6037439986ab07e7042c22b40dd843e03741d683ab0e461a6c085874e860709ac26885a081bb0e7c1e7836f060615cc1b680dd07561de4240854d05ce23741f983bf877e0ef41c840dd85de093c253857d0c9a193c31a864b0cb619641cf83ab094e1a0c3b087890f06155406e430385de0f3c12784a70afa193432786350c96196c32c836f043e106c181810b0ce21c9439b8555080a1cc41cf80dc880b087c1b783030216010433987270e4212042028497873e1caa202c54d05ce21f446e82fd115a0c64210835309ca23241cc430388360bbc1e7824f094e15f4326864f0c6a192c32d86590d5e199434e8555073e1a8c06e84970d510376269859f0b4213e427d80dd00ce06e402a85e10bfe1864308840506060d1a24bc69f0d32153424082e710fa23744568319092e11cc0a987b891bb0c8c18f82f48b670a0c140806286df0dbc10f85b30a96109c46e86950cce1a7c14284230b5e14dc102814f0f611ff60ed87fc91bb042c46e44998a96)) (q (ReplayFast.packedGroup 6 0x218a2ebc5f70bae1eac3288896802f005c39449518a9e055c102435d81761f44459876305c20d724a7c1a709dd253637582130e111f6e2a187da92970b241f6837892930b44048837e928f164c1948594928b0f6c1f587429287134c39f49418a6e23e249fc51506421442323c1850c8d24f62578596927709ec0c1822a927303f44894937830608a2323c56f0c8d244e1b886ce91ff12bc3a1488d81da081409481ab05350cfe19f88fe810f15bc04340a580160292401c90b100518064468600901311ec40448a1801a228245ec24311790f060e983c090e715144394907890e241a47cc5bf11f11dfe2a8877e905b1504416460d8aa218323dcc5511225190e2a086428f671ee43d945dd8b8a17721a3c033068d0bae01982ea856700cc15940af91d202ba49ac17f046124ce167837e926312dc2c940d781d2035a497c6d907421b82496c1530a9e220a494c1db11e91316262819e8fe709e40f68204878304e41e0407b8aa201ea016c4810a9e054c173802d08e6076c0e58928805b054c240802d0fe52236243888c805b14ec2968153090200b248ac487089921ce167848710e5186630c8914910711ec441492b8c5a197c39e49298a76249a00ec7ff029e072c494801d02d11fee252891b0ff6215a3eec90b0fb90ba601982e89253016c02187fe924f16cc1468062924b01b4021816a924707b40a7828b0409248612f83f10b2d247e102891d8a7a0e4248dc12f094a218a45fc25d117d00d60ed803502dd246610f891784321b3a48ac2af039603ca450c00f1141244e1b480a7073503b610480ed040908461088215842a1a523d6c4a5025e1eb44314911849e04bc0fd4099813213e2487c6250af924361bf837d06460b72485c02f0062082210dc4a31062086a455c169003a05b2450c1ef1155039e0f788a080f701ec073402d805a08140b6803f0b6524260f68279040a053c07949078076241609e816e8faf128c3eb4903864a0b7a46ac4a311aa086a016c02d006205b2480c279055d062624a818891f30a1c27185ac8437128c4314215842a1a42052c1f10b660292108c21b04221bc210dc21b11f102960528062867f0cfc19e85aa91ff018c41e80e50b5d23f624784f291f7134c32580bb0919084636982110d290296052820691f3085436748f7808205ba47ac03f02dd039e07380ac91e7194c309864b0fa2134c42b841d0b3d23c60f781570411007e00f82de91df07bc15c406d82d201b40b54087862e126c118807b0195020e04380830d4123b612882470e6918360f8860c901310cc09e8135057211ca101c8090405222e06f888a88eb153424082e708e9235e11f82268417076c0e585b300c6027c10547e781361fba38cc0a30aa21f6238ac07f03f519be10e870d11da1c6c10f869311ae1c5433783a30e320ec41d587110e2e1f9c08385b291db0874386821f02161a4a458c8b1104121562a7885491d7136c40947e78082028c05c87ef100e023c3f348e981c202e23cfc5430f3d239e0a9854f0409239602082fc91c7130413148e18a821132079c10101e5236e26c843908dd03ce07980628bf715042fd486b8a821652112c54b10d60a142a582af044a178a46bc2130ddd2356312885e8e3b1c742d048c9811a0dea460c52f06fd089607080e5044913fe27f857c916f006c010816a8b4f169c0d9829a9167134c3bb48af85ee0afc2214225844a081a284c5950a1216621c9c397072203bc03a80aa81e30e4c1cb88c10a7a03c414642db85b611322d2c36106f1100e26987390b4a156c20148ad887214fa453c3db06f915762ae859e913b0b4443848918a2e143c0d384f285b7009416d44fd813213f2305c56507b6165204cc60b08b5025604a80050131221e072841888a30b6401084508bf712e42c985fb0a66113209bc137027e0c52441c43308e521f629e837c905b1214416487b8a3e194243bc1a902420622432c1df10ed20ee0f6883a90c30df442dc02305b921562d98205040e056443d484983de07c415b44538a8a0b3c22988478a4a14e41bf48438b3e1f5427c483789ce16b23ebc85f0fae13ea418c7ab0ca615da412c5770fae13e240ec4d10b3d203e26d85690b5520162a7843b02ae11ba3adc3b50e9509c63ad82708deb15942b1869f00121bd23fac541097216423f5c5630aca09ba3f2c26f097e1cca3e5c5630aca1c7a3e3c6c1099212dc38f46f58d3e158c2b286f48f7316ec2e387888f671f9439b47b186620cdc27e47af8b8e17143c2479184d61ce23c7c4c50a82166226bc337066a167a13ac55f04ea135c2d0476389a6167a3a0c7410cb91c763ea84fa8c87158c259859884e30024321426f8e4e1c7202ac26f04e201523b0c4c309661c7e36e871e8e8b081410480ed00ea02b23a1c6fb00260024008863a8e831884222473f8ff613ea39ec55f0e73134c2d045dd84ba13042cb44038802100c2ee47218dba165c2ca84af097e159438fc0130022002431a471d8026004400486388e1f0b9c236853907211bd600980110c79190e00986428daf148c29a837c8d331494423467d8cfa1d8a343c63d074e18ba33fc015076618f233ec3a30ebd19ee33d87c70d3519ee1d283b50d4519de1d8869a8ceb151421a853e8ce307b414788248cb715143c7465983da0a3c2b6822a8c9f14c440e46498a8a) (ReplayFast.packedGroup 6 0x10fe02080371219049e24e8127087d17ae2f5802a92cf153c4bb46838aa21a0a219c545086523562a788d49137153c44d43a98a960ea23eec54f0fb90fee24083fa905f1584417488d83de2232341c5430d051b762a186dc92a3000c4b444338a9e10ca46ac00312d9226e23d896c913300344c8420b8a9e082a3eec1ef0fb9212e29889668c2f154430b425984b226da12dc56704b518062988600907f149c44c482f8a8620fa412c1ef12a11f5e2a889ba898f106c4d8433d87c20cf2106c54b04190fc62a5884a84db153c41741c18a820fc20ddc02f0152018a08ac5511135015626384b50e3d00a626984a30aaa217c46a87d7104a192c0e081bb066202ec3e884990b4200a408a826d00a9249e0088009124d1f5626487428f63135c3ea87b080ab01540a3482b84421e3216fc82b05bd26f628a8517095e13ca4c2c48910b623d40a7816891eb122442d88f500c51c3e2a6870e8f1b1e344de85511309271e14586be937b087433589c1137a261405180f902121afc4b187bb029e25a43bf49c58082054c240816d0a9e1adc29d8205034a1afa4e1c52d093d26161cf89848faf134c3eb4571835215c21ccc877062e15bc1cc49c1843a1a3a4dfc821095218963128862937b167414f89bc93770da4053839487e30fc44dd49bd844226e401c868e9377130c2cc49b9843a00e406949b7896e05fc0cd49b5886a113a4d9c4af12e126c61d983f30d41229e04785f88ba7150c1b188a6856b174c15a486190c216924d4c9a90de126ae10b89a8934f1e2c4d389a984261b4a4d3c2170f171e2c3784039934e1b4c10b8038934f084c01c473f89a61cfa4cdc13d1335269609c81330c7500e601c86cf007225fa4cdc1350c75259604489a881d308ac11880e9019517d62fa891d804a0bea303c53112390cf61ed896481e32434012837e8073181c01c8673134a26b42a880a301e20acc4d589a680730cf44cd8551014600e40788815056601044cf89af8fde023c15c49a5934a26b61d1872a9357010440a80b90fde26a604786389173150c45c49a787561ca2414c1530a9e11ec4048828867b153c19e899b134b054c2a780a301e218344bc881512d20ae24d0c0410912216c43789a093470104167848705f522e604688b8934318a4408499f843a26761d586de933708744ccc3a30dc10e86020848707420bf417d82d31022212404d80710f750cf6017803100ba017c46f833d0535236646c8762932b02344ca40f1814603c20b8c171025100e62a880a301e201ac05c80390565265e167848305e900e601c88ee80d7154405180b900d61eea4cac54307de098436b85989327159c2a1853e92671514499477f8a7a23bc3bf49918266059c0e281d300c5263e0a781668c0f181c39640018002179c0a3498d843a1b7a4c5c00b000600344c1496391be258c1014989843a1aca4c3c21d0dcd261610e86e08d6312fc38f4247848e1ac2303c21d0dc517ae30385ea9307087431a48f18a9e23c24c0c5670b2522b62b188ac905f10ec41747dd801e1f7241cc80b12e9185e0518719056601043f780b9011e23bc41c861692ff08743784883843e087434a46018a5214ec0a98601110525f610e872a92f70fac4b847f184ba1fc24b5c28511be25aa4b8c009002625c2438c54510e125e60a9820290e30b64438420b82a6082a0f0c1e10a2d25de0a9820b02d904fe16c813f0c9125d608380f700c525ce20a85b092e3004431e479990b61e624b7c2d106fd242e1f788c880e7143c0398510905f055c23943a9921620f422b43a1829620ba1cec3a1073a0ea43a643a18ede0e843a5496d82a6080c104836f12cd180623d860092d300dc05c836f0042059a41ac8350d291d6e1d7875a8d6f11dc1a3846e846f25a412382370d6d25ae2dd8561044925a6386823b0d71186612f861890cf219c01887f292cf14ec0a98473115623ba219c47b08662214441853e92cb0fac4af420d851e07b4106488382a623bc4414963829e018a12dc25b0459252e1b0894a91df07c4477496180120044009862e8d070f841b0853f0d0616924afc0110012004c00a42d585b20b544aec31912b7004400982b6907f16ec41f484b83da212a03ac07501251f760ab87dc92a70b441bd4927802617fa3f2c733095e1f92492c5b70fe9242625f834b0a1d23b60178033072d237e01780310405226629c837308a90cee1b0865a805b0cec01647fd86761ff2445c33b1115082e19d820a90cf0cec48440a586760292432c33b124d186619d861881e30cec07840f3867603ca2fdc33b0bf5215619d885490b70cec432400986760022008c33b0021206e19d881a80270cec00945b3867616ca1b7c33b06dd20f619d88de85270cec1494803867620f222bc33b08ad1eee19d88028ebf0cec43346bf86761eea13ec33b04f9018e19d8062849323b435f82490d711c9e40488988d3f11ec34f46fb86f2008c1be46dd86f20df4415885a8d3f10cc404860112491a0e1be8023109119f6167837a867b07b410440558bd2015219dc6dd06760cf43af433b8426087c37d833b0d3d0cf61c289530cfa1c9a03dc20500f6080a19dc33b067a1a0a4acc09b04111db62a8876c92ab14842c9467d874e255433e49578aa21f0a4aac10b0d3d254e10e86dc928706cc278473f894a1cfc48d48979286))) (q (q (ReplayFast.packedGroup 6 0x17c326800d0006002c3988279110922ee006800b000622164c586388f0720ac318473191be19b230bc6170f0622144c3810b0e611f7e2b685ad0b5e22ec2bc822b045207d43ef48bb801e07cc3ef822c90f706cc279483990ee01ea3bec54b0ac20a142dd85ae85cb09742b382e512e913c618b80e90a76127c4a184f104520184447477384f207b4115470584ba24c2130c2610f911b9e12e878e8d53028c41c46178c2e0eac3b946178dce21ec35482130e0a185c1d1877c900f16ec409474183e609e43a0889284b702cc40340c184fa018c060825a912b0d5402d84890a2a23f427648858d5221ee10f86e6906f152c083897512820ea2412c2571201203601b89048497052c12547e5813620e23e4c5430f911f4e2db88268f8315242d64791844e1f042bb4741829601ea39bc2cf12151cae32182d90ba20022341c47d09b214421f6c3ed05922322339c041090205aa320c0410aa2028c38c8815135e02e206ec1e70abe037201ac13d00690e5e23f884b11cd0da61b4809d072d08361e8820c8c7f0a143e94625855e041c13e460f8a4222ea301c2d10592256a2fdc569106d16a622984871346221409a82b88b4f1bac12186b28b47046435b451b92320f1e1b8868e86eb27441a9c22113810c6618c80130012004415b82bb06f109de2ac80dc84d3120c2fd4249901a07ea118c87b0af5083625382530af90656301860e830b0d5428a41638a960f1a06dc277044e036c2d1415d8a820eb448686a081a7095c4c040b587b625ea043c185045501de0ca80770da604ac0438135023204cc08d811f023a02d410680d30da61cbc362800f046a01fc339808d04d2098c1f0856702ba1cdc0b1821303f61bc428d851d0d061cac1188731049208dc48d424987c21ccc2e184890b221b741b187e4846f187c3e880bb11660e2c3b1423188fe153c41286b70e6609ac26884a50e8216820b1c5f70f56058c39984a51236112439882bf09021694118416382c611fc398415d8ace0574466420d810e047408f811b026604640078195041a01da05ac087023a047c08d81330232003c0ca8077016a106c106c6d3043e084c34a86f1011a00e4131856d02bb08342a5828f112902d63698087026a047c099819500ee08d403f812b0ce61cb405a86270fd21f1431b821303f61bc410f81e70d2a1c34046826907c2159c341872b0492164411b82eb02ba09b61d2872282bb047409a804105fa18a41a983a902b9092609986c5026a1cbc2e185b9074a1ccc39184a5008218a40db815d09f6134440240b58e5a1b4c39786c50ce62744046826904c60f842b382130de21a0c12485910b861ecc39984a5123611143988519100a23c441284d104d61c7405a81b70c51092633984a110c61cc411bc80511e22094136848f013e1e8c4a782e8810f1b4c010808680ef01dc0cac5210da6008410f82130d2a1bc404486390166205203bc1950e6e1b4c03b87330042034c04486390426046408e86f10a960ea440a85ed014608c639181cd874a1caa0cac1950e5e01dc3698021025616740698089011a00e431c81330d8a084c37881cd0b3a00e403f86730e6a12a431f870d0462092441086250e6108c64e38824832b1b4c010819480ef1b4c01080770266021a03bc6d3004201dc0cac135010f18e404480d280ef1b140ca80770da600840958141001e046408d811f023a024c39784a509ea01fc10986f104621cc4473854f11e203b405186b70366021c38685a7053618fc2d488c70e6a0dd42ca40878cb2021c277423184261bc4431861f0c4e1fa43e887c50ca207ec28d81e70aee1c3439a86590ace1cdc3c8822a832b065436940778da601dc362824d0d72065604680d280ef1b4c01081330c7201dc03c808b049208dc2b38231032a16641ed83eb0c8124d603b807912691e7e186831709991afe2b38594839b1ccc2e183e10b2e16542b287e482c71fb443182bf094212a439a85c30a861e7a0aec16302ba04ac39787370e6219cc01c89d3116e07340078141038a1afa4e9c1b70ce623a435f885b038a1ccc44b86c4839b1cdc398815d02561cbc0db88b70c7204cc36288970e66073433989d10d7e00e24e8c695138b087c3694897894a225a4a7c15300720104051879902da253c4e249cf87c20de23cfc3e10f3e273629a8378923f02ec3e8849911661ce43b1814305c209ac1ff891e939702440458638936b052c44c42658a9609942d6486d8a9611fc43640af815e02e2492c0e1015921160a988e70a7611ca338c4b51369045e0f88116889b0b54226424b826a05a2123c5611249091612282470d81091612582450d6513b61aa884489d3152c031883d09d216b20f2c1e503ce1bba24dc95f095e1e1214cc0e30531105601f82f8878f0a3c10241ad893606b427640eb8ce203ac1e384148fbf0f1c3ef49c9893621da0f5c4d70aaa1da20b9c1eb02e6217249ac56f12690b6e16d844e8f1b1e344c649bb8dce0b9c37049938aa2264a4aec6fb06f20b244ae49b78aaa22a2486c5350ac6159448648a78ac60cf225dc12f114d113625d844c9363050c24c48b186fa0de437d808b056d229e25488b088a70b3c2438817114e114a4c8c48910b618a24bbc1550405254e047895292db0b64047837a92d3009415b490d85aa0de247fc4bf11fd127604580910c79) (ReplayFast.packedGroup 6 0x150c10e872d009a1b2c0bc830d062e15941ed83630426087c38086a504b61e0409781e309ea12941bc84cd057e1664224823504ae1c6c0f382d683c71b2c09783db0aca150c3c287af0b2a16440f1823509420cf416b8862867b0774466839685af189c3e281fb00fe174a12dc4dd086505e60bc88ba833b159c12b88251126072c43d41838a860cf44ae4179809a08743c381791161015e2b1805708fe127a0bcc72d04b605e44af860305ae0ff4424857107121e5a0bcc25b0e5a150c2b1818300ae084c380820b02a611bc24d81790d3e07c442488ad0c45060e12d86cb07fa158c15f872d07121de40ce837706e60e1c1c585890f661ebc3cb88730f02060c48d82370ee6157c38d41838f02246c11b855f10fe060c38d438b86ee0dcc1c385630a86034c2c9871b09ba10fc1c580b910fe0aa404d814f030222b40b344dd871200cc4d1879687170e243bc82bf0f0204bc3f6887f05460aa40a787c1036a1e2426e855f046e1e121c3c5430966123c24a843f11d221fc3fe8281029e06d20cec3890ef2158c187872d0a860e2c1c384a10966123c24a8781085a246c30f85870b2a204c12b87890e36157c0ce45878e5a1ecc2c3877311be1c6a1c3c5630e5a150c2cc859104ae1ecc38d855f03ce0e1a3e0c06109ce1f044b9425b8e5a096c1fe478f896621ca339c4770b8a0774257847f0a21096e24d854306fe02240478015119a096a2efc5b308ad126e297853d10fe041c140845687171ebc24d8590864f233407342618b8a230a026c21d0e5a1e1c458854304ba013419e88bb04c214d42b2895f09920de40e88327033e04cc3de88ac84c31cb4026833d04ba150c2ca85990f6613244af8261027204cc3de801484c30ff41b1854304ba166426484a10f1e0744453878505ca1c6c2af83790f020afc0ce81530ce6059c01b82dc833b0e242168779046e110a0bcc46f03de14fa026c72d096e158c130854304ba166410f86a503a221fc08381790336067409c804c871319040068718870f1de43cb88730f0210b41c387630cba19842ef8611071222ca1c3c42d070e0e2c2ef862b1165237e2af87d101ba0e1c3b148a784ba150c2e284c10bba229c2c948db843a1cb2055c0e1015508b613e822c83c7078c0f3871b0ace095c13c822b112624040d1887a91ab0abc466c28110fd232612b8624918f1ffc43f48b1916222ee10f86a491630874458872c87cf1aa41f348b187ce084c35487008ae3041c26f44d982a619ca181c23b03f5055e0ab84d906060812155c2ab01fa15c443f481b8c4a03dc40d461981fa01ea001c0030c311aa600186a885cb000c17240c18006030241bc003106d1f9600187e48c07000c30148ad800625a22d4c0030b511896001862489d3000c274489b800622c2229c00308a5225600189909123000c47a488b800626121d0c0030741221600189a08417000c105487f800625d2336c0030cd9089600182248c9b000c326454f8006153a016c00300591ff600187fc90f7000c44548658006219219fc003067d03ce00180f29093000c4244137800604da26fc00309bd216e001885a818f000c063481b8006206a15bc003056d0af600182bc8627000c18948118006204218ac00306290aee00182ba8617000c18545b3800616ca1b7c00306dd20f6001883c8527000c14948038006200a22bc00308ad178e00185e28ebf000c3af427d800609f22fcc0030bf1018e001806290db212c374485584261ba2425c21f0d55211637889390d691e0e00188290c7a0a7c1858313062a167401c87830a86106c19e83189053087c31a441589120d5420a467f88ee11bc0a982b28c63000c31e82b705760ebc33f86310a86273a411c4e3050e16c222cc45910f513c622c84f08d07116444a412788b2049a0d6c4590359185e34186168b47168c30b46738ce6185a1cbc3970c2d2026436861689d313a430b4805908a185a3eec87f0c2d1f3622c89bc8e1f1c3c30b479991ce185a398c92d0c2d1c9e41486168d6f23c430b469f915a185a105c20b0c2d1a1e3ee86168d0b1f3430b46018c02185a340c84b0c2d19b63cc86168cd725e430b44338866185a1fdc3fb0c2d199e46a86168c9b259c30b454f9136185a2a6c6b70c2d151e393861689e71a7c30b402d805a185a23ac4750c2d13ae404861689cb11644484405880a185a270c8db0c2d137e42a861689b3201430b448b9046185a0acc1590c2d05460a8861688d311a430b414d829a185a0abc1570c2d0b9e17386168903138430b447f89b2185a231c4630c2d11f62728616887710ec30b415382a6185a235c46b0c2d11ee2a3861688f3153430b447788fe185a239c47b0c2d11c6240861688df153c30b446d88f2185a233c47d0c2d0bb622c82ec82b711640ad446588ee185a21cc4710c2d0bae2378616856711cc30b429b88da185a111c45909d5082626f861680bf119c30b405d88ca185a02bc4390c2d00ce22c82ea80631164279402f88b2122a006c4590565002e15f82dd0886120421686168007000c109866a800719b402f8057044600bc2a5805d00060a6c46f40038cda00bc2a88681001a000c005864d0d0d00be45d866d005e19ac019821f0cce1c643268680805f19b4018800d000600bc0058631041214f4476839f0d0119361d1810b0d09015e336805d00ae)) (q (ReplayFast.packedGroup 6 0x198c3e281fb00fe01f408380a70cf5172e08b8207013619ea2e4c2d5064605742b285630a6615041388011002600244568915075a17fa21fc2d5087e1b7c10f82130b9a1a8221fc3230756042c21f4455821a16ca191c5650ec205742b285630986004400480130d120b54138882b0c720c8c109899a82bb05742b285630e3e1504299876108aa0b2c36c82d5075a1b7a2e1c717075a1c420aec5c30aca158c0ae832304261d0a191c21f0b921bd20aec5c30a8214cc26184550646087c10982cb0b960b541d6815d0b9b172437e45cb8dee1a6c2e4c1070a5614dc2ef45c385aa1a242e185c7905626322e1c2d50aca158c13784c30f6e16e22e0c6df0b7b084c37e45b98e5216261d687228aef0ecc34742d58b120b5424385770db116061378011002600243c145778b12160416ac5630aca0b54299857711c116de06780928b1316241d8824a8b1315044864587843e1a2a2c0c5630aca0b5429a85410b0e0e041f58011002600242c045878a66158c2b282d50aee19242c481350b0d162604484870795161e29985630aca0b542bb86490042160624385fe8aef15042c0890c8797087c34d43c987920f2c29f457183b624a43da816e89af077415744bb877a0f141bc44ab86c2218224dc349066e0052229c2e7072101c60388014889b060c04284af0b2110fe19a85968867092c00a83510972140c36e852f0b5510c61a885168003000436d4429810a109e1258594884b15643c840db8abe036a211c30d0899108612784ba8837122421944178b7e208a029c5c500a5103e20d85ca8223106c08843f988360fe21fac41b07e9103620d85cc86b3106c1ac440b8836105a00ac429002904260848014821b043400a40f581ea005207cc0f9002903ee07d8014880f101c00a43d787ae0052204c42700290f561ea801487fb109400a435786ae00521a8c35100290fa6211801487cb108400a43e3881a00521f0c40f00290f7e2048014869b102c00a4349869a005219bc3df00290cd61f2801486670d2400a43318b7a0052182c3e3002903fe07f80148207040c00a430187d20052172c5c90029092e1f0801483d7170c00a41938b7200520b1c5c10029041608280148217171c00a409988fe2202029c5b70b8626e2028c2570b8a077431240018aee014c00080510e9211c40b1849a810b14d42b185650305020623c82e70565014e10f869c80a3087439283b1002a087c085869c800300043b58099085a1d94215821f0426087434e86f90e4a152c14280e7020e0ea429481f10b9e04f413b85708003026421687650862146400084d70cc2184410f8213043a1a7437c872500a61d9c02887690b8e00541d883a307561d243ae86410eb1000604c842d0eca10c428c821f0426087434e86f90e4a00043b481eb0cc21844028876700a7121421f405180a6014419a833706660cc442187b108c2129c0a381c30bca17ba000c21d0e4a084c37c821f0d3a026421687650862146428e842b0e760c1418080530cf20cd419b8333066215cc001819d0d7a1c4c11d824b0ece210c26b87b10cc619843e2861108c2051c2f386150956064c0fd808501020002125c82d090a1f9425c8135115a238204cc335066e0ff4316865f01321d9c10f8213043a1a7437c872503ba20dc3b581eb0b3e171446484528133092c3b283fd043e1a74315862112361b24316865f066a0cdc19983310132084c10e84a30df21c943b482e504ba1c4c4b5876b0abe1d8a125c24b0aef0874392424b843e1a7412584870ae31d2427ec3b109bb042c00a44538abe1c4a125c4530ece092c24dc2130df1092e19b83330662092c0db84fc88a7121410f8213043a1a7437c8725087f0774125c24b101a1f942e7443383ba232a1fec333066e116a1f9c25510350fc616785f887cf003c0038092845f14844604137926a04dc33841d383a60714031403990fe053c451880a802b1b8c1f38771043e087410986a50e5a1c041f883890f2e00cc07b80410fce00e44da8885002a0b444a98107045e0bda1f8c3f105561e5a1f8c15308de028c30688150406254400a43e786da087410983f30e5a0f9c380439988f20b9c1c94339891223da18dc1f112b100e601c86e2856311bc3f9419586360ac40ca8338871713442324277890e227a075c1e904ed01361cc8772807322ec075803901ee1b2c10988bb01d61c043c48039009a202c0838062809b013404d809f01460e2c1d087810f2e121c3fe824b120e00521d0c24f085a12ea1c5c0a30f2a0aae238816380821932075c8bb04261c040758163043a1cb4142820b0f321a04238879682c7028c335821d050a1cb2075c8bb04261c04075821d0d521cb2075c8db04261c0445d803307fa013436582ab0742194407584a7071503ae1098701050a152c02686cb049e15dc19e85530e36204c2d781ed02c6272407543a18a960e841c5c38b0f090aae2a5804d0b7e1e1425382ab0ca20e863f4891b07421e02155c2850a96013419e871b03da0fc40b1863f05550ff645d82130e021d3c00687970e320eb43b8438b843a20dc396438782a607742f685b3072d0dde191831f05fd0dce16785450082114c4d18135027a00cc408836101120dfa1b4c8f900c50cf611e85d4809b013437142d791aa096e07b875e83c70b9c1b44179841216aa026c7871162) (ReplayFast.packedGroup 6 0x97c07089250222032420383cc847308e4122c12f049101d637d807506f908de03d864e845f080c492810d01c20014007814102ce222c02141d3855e041413341bd804a188a0d6c2830b661ff4469409b89120e2201bc1d5067100a6014831b0dbd00a604d80b303a6026c04780890c6a052c0f7808d035a00dc3728115007204243dd82030d6e0ea407c857f06de14b429586ed00c626d4094816d058e1b04122812b0052098c375842703d61ba40de88968137026c0e9c11500820b6204dc1ad006e1b9408a8385007202e4474809b01fe0424031814f045e18d40f789b50752091437681d300521bac2a1824b0dae0dec1be8699057e14bc0e28923111a06cc3688263025615342af85090fda08dc3744029874a1b64244847100521ba2117c1ad11d20424031814f01fe02e404d80370dca04541c2800705ee04ac4568139045e211c1bd86c1048a248c1e7824b066e0f5436886eb00121564254857b0ca21fa4431847d0a990bde0d688e90212018c0a780ff006e04541c2816502d6059c1a3885b06de178c0e282f7066e013c01382d105b10bde4a9802f08c9071629e852f08ad00de0d682f7006e04f418d86df011e21c44b681c506c620fc19b83050212002425a804e86370e7c08a42f78636045441582f70dbd0e2602085c8863706b4376831b029618d40f88388863706b4376854b063618d40f7838982120ea217bc68305b30e9436c41d3829e04541c2885102d605b409581b710b6074c0d286e90d82225c237854d0a761e62105c12b10c5080620a80251121071616c813d004d06b61d18114831f087436f882b0dd904560c781c5022a054c1c481ad041507160e2818f014608044a8877e8417063c2a880a304161dfc08487ba8417063c0e285510146254408482010f7507160c7855101461db429e81c5072a0f8c0848962838b063c051866b071206b64cf806b8072063c2a880a3102a071431c806b0072023c39485510146082c3b682030a7a053c1ca80e50359082e4a880e3029e06b60d68062838b063c03580390aa2028c0f880890e521eec0d6c3ab021101ae2a880a3102a00e40d6863903e201aa0d6c0a3006e02e20d0c1910281063e370803912f905960e2898e816f06b42a585b507ee15a40c7403d8f7e00e601c80b7007900e601c83ab09b903c631088628073231c105803901e21aa424480330a9e137c3f3816505ee137408385b306b20c2c18f860f01cd05963f38487007205840b282bf115a044c08d84dd0d520bbc1058039025607f4083887f0b6606840da84d108b60e8c3bd445b885a1fb430f80bb08b611740a383a30bd50aae0f382aa89bf1aa426f454f8066009419384df8ede0e8c26e432792a6137408382f7063e0d62078c4fd00721d2c3f283270bfe04f40784327807204d4078c6d90416003438c874d00721d4401788370eae0c9c290852f0a5603c4095807f0042022404685ff0d7604cc36383a10eaa01442e28711060617dc3d5886309420e8c2f343278072058418d84df064e17fa26fc03902c2082c01788370eae1d4401081390d8e0e843aa85430b8a0b5c26f82a30409137e01c853d01e10c0e0f38302807b00e40af803d0b66080a01cc64d00710e760118848855708e43d6420b841600e408384df0b6614a429e81f103de22b433580a305561374059837f0739114e39885e508a6153c300879905d200f40d981ba8d0b042407c80628d07010432089a300661792149c5490aa616ac03882928cf3064413144278a86109a14cc5210b5616bc149c83d052606cc14c467186ca0b4415d408188760534040466384261aca232c37d0d321484232464d839621fa324c2190d1d0186008801300c1135e2e284d684ef04f413b463f8b8a172a313c10b08aa03ec3fe82ae8563077422a82e5055d075e0a982b08093075c024819e881b014c206461984f218644494625890e205a2f0c5510b66178443244f7868213dc457461589120d4417f45f982a220ca2f7c47702a613822f3c543049616422f2c54f01361c9a21fc43f0d41040e08180628bbf0f5c19a82708bb7077c34141a3834a068c4e185fa817f0cd42c84001817a02fc00045d5869a0e422bfc0e30afd173e2a8891e89970c3418b84ca8b9b03ec08680628b9703343fa40c184ae12bc49e859307ea14a449d80c08b930d4417e45c386ae144a2bfc1ab00c510c624484308aa715241a685ae896f0954157827d821a09f2229c46f0b9d10fe1d3876e83830f5c19a858083130d8c1ea865a82f311ec0bc40e9819a190c0e0801080c3032c07480610311100e23c836108a50c8e097891b06e2189c02087c50e2a02ba16ac5430ac216ec2ca8705128905f60be84b70335057625b87d4815f21343de80ae819b033420182d50e52158c2b286890b020c8c299854102ba1622201c689043a0b5441586de800300043d0431d8002176a183c00108050b2e0008306808f000402340cd8b9210fc19185330a8203340aec2cb122903362bf815d05aa033436f83ad0db105761918533090a077418e88e0819b0b5406687a5075a16f2066c15d027a04d418582d5019a1d4c1d6877489df1cc40a9860d05d10336344825f046a057409582d50ac215942b185670aa614ac29a8537019a079c2e140cd8b9609ac2d982830502033427785cd0b9f054c34245cd8e72)))) (q (q (q (ReplayFast.packedGroup 6 0x15840bc831f048a16341124245897e251c069823504ba1a4c11881e703ba145c24286a7085a0b0c1224265850a0e4c132814f0b990e4e27185cc82f305e4299880882f305e41d283b1069a1a8a1aec33512e10cae2338404862f12bc25f858085e3158c37a80b510d10b1e441868e824b12f4118406184ae150c30e85670a8609fc2dd84370fbe049435f85310c9e0f6c03042bd90a61b82149c28d0a4614842d788030efa2464083868e851b1b4c014c22100521a3a12cc34d052500a610b80290d9d082e2a183eb0fa50656369802900ce1b3a09dc487027623da0c9c5930a4213820bfc3630cb5056e009800900220ae209bc43b0579024e09d8230810b18a40ad4067842e1b4a02ac3510662005200cc3b30032015408582210da501561d983a70dc20ebc36f83b50db20064058806700aa024a033c543010a092c2c884a10dc2019c376833b0dca169415f836105c226ec178842d002a110c203861f089a02ec45986e88127150c12585a5109a02141b083910fb20e4c2038075073a060c3f083b880cf150c12585a50a920d340c987c305e2005200cc3b50db20ebc36f83a70dc20ecc11086d300321bb40b1854f0ad215ac38f833710d100661d786df074e1b841b083b50db20ecc05880190dca151416781890cb60dfc18283370e3e10d443982770926024c03c867500ab154448c401980321bac11086d3075e1b7c1d386e106c20ed436c83b300aa019c37480fb0ebe04dc250847c826f217c48c865111161fa410540678aaa26dc32589190aa20d7202ac3a70dc20ed436c8221051a1b4a00cc2210da60ecc00c86d1020a169a00cc2350b3a1bac1d786df074e1b841b083b50db20ecc00c86e50a8a0b3c0c4865b06fe0c1419b86b30e3e094c2b78231026e01540bf8935090613c42364019846a1bac11086d30766096400c8253020a1aca00cc6eb0dd2128c1d983a70dc20ebc1da86d904421b4c146842d09a60b1c32e86610c42184c431844309f613e400c806703290b1e37482310da6074437585550b3a1ce413589190aa2248c163428d805a246212cc2e5020a03ec359875f04a612dc118425589de054c27941d983b208c2124c4af0d6108fe12a8230834b06942d641a790fe0a1c0e582ae82bb120c0f583510a2e143c0d3868480a71bf40468053132a174c0ae419f8af2061c0d482ea82e709741184127843e084c34580390d6901ee03d86630d6901ee35980390b0d01a601c896b0e8d0136313803903da09e42b387731126103c03d806902e621dc18783170966190c21a83f5009a21cc49783cb074a031e10f86a280d300e42b3877303ae189c093823e809b00e413c81ed0ace224c03d814f033a103c3a088650aa20a340ed81170196013403480c7079204e42c2819e847f07b4263879306c2264a0e6c0390e8d05ce37381d10276092419581ed04f2224c207825907b2037c00880ca82ab179c2b185650b021a22081c21d0dd103d6200855c800308fc2af88d702e60002074c0f50205014e2fe805301d2097c0aa40e984be150c1f786d301d221344d64053839a014c39183818db20b2610f82130d3600e437b40f387961b62029c5fd0a860fbc07980530fb613142cb85630aca0e042668013011a1c8410f849c80a717f4029851f02ab1b4c10f80ff0d2903a6046888280a703cc2fe81550da6014c20680e90e6617f407987eb0f9208c4266848f092a084c3788659076e02341dd89ca82ab03cc2fe815505920ede2a183ef109a0e8c3c981150dfd0d160df83448703150c29a85630aca180c1c042c98592023448983b707661bd21dbc2310b8a0edc0458091011a1f24266848f092a0c543b98577077707bc03f821f0d4e1a4c0a582ab08ea11bc3a243b7811a21b2164c7370aee03a639b82cf01d2062e10f849d026b04d41dd41558bfa0554427818a831b087c353418b842619220aac213133103ce2fe80f307da2742079c2c907da150c4a583ef0a3e03cc42081550a3503ce18786010bfe1714417854307de0a9c07941558a6e14d429583810e8a052c1db40f3861e055407983b682ab0b641c040f383161a1c11180f3055a05540da418b831606344bb800f124918062b385ff11261dcc0f68279107117fe1b88998839b07342fec7290bd715fc2e8c6a10b93087c36f457f807217022bdc2130dbd07360e683b1020907363698883109e0732224c4a5089103a61f7872b0c86150c2e8838101d2004c15d4449825e1122043c56f03e6021a28fc5430a3d154e0a888ca8a9f154c296c10d1005147e08584288a1313d436684890a21137e294887c863b13ec18e84f8846308c436182130d811316066886a891b0b9424682ae81c30384031448d81f61d7a207c77303da03cc0d48618846308c436041ad82a611c40d642318462103a23ec2e508610c76033831c88cb11bc0a986010409116e3cc89b1040910de2a185bb04ae251a20bc4170b99109e2df856911d5103e362821d0d810fde0a1848d02a50f8e338837a810311c404043bb886e1892118c21f04610ee61f7889a876f022c048830a87530f6c2b283630db90e261ed8878846300e434642278712089c1dc83bb04610e262fe83830a3e192c1db857a868f17143e642f78b660a942ed42d98a7a14bc1b28361124a081a163c2af081e1732131c8fb136d092612e84c48223) (ReplayFast.packedGroup 6 0x1943498867107609e449187f30d1602a405381bb01ce0f443fe863d120e1a9c01f88910d56128c2be86530f56184448d802a807f0b4401f80a7015207b42a880490d5a04e4010816104620dec32282ff05f60e84447823306aa0e3c05b86ae80cb0ecc10986910f26154402486ad07621a6c10e8695005a0eac350805307461564080868b07a222f432586570ca202ec3e287e9024e1a9c2168111046201ac078802b025604e410d88d1088e18f4355807f057e1f5c244837b06ee0ef41fc402b8d361a54118806b01e20744016842d0aa205940b3816f02860fdc244845f0d560b8401584a309aa13dc3ec860909fe06ec2f880650385049e34583610d3624cc243807f07ce0c0c078812b0ffe18942b8853b10c9040610986910aa201243568559043a1a540168361020208c408886a7031624ca088c4a9025e20c4431410186c201ac24e811102021782088c52903e2252415b837e81e300ec01f863d015f07c42f0406b8aa207bc073814b0bc20a0c01f889880a7084c1d183b307620eac08880530d5a1e4c34885510091014e10e8213028e02bc11d806b024e014c38440af842608740a381f9046a045437f86fd0e12014c37b86ef06c2150c35a804100a22274126870704620b540e883f30e1604ec38180af0112269431d816702f602040a1819b09321284078862a815f150c05785d3017223a4153887f128a027406589368223087410983a304a204440a08147822a1bc20a0c0fd024d0446128823d0ae6084c1d988350f261a44349868b0aa2219a069c6050bd200ac0a38460816b006434740a58a8a14e444e83f081070b3416f404d878e012600184c70006012433b80030f1e02d419d87928093270434a804d0d26150c00186a701061abc2af81110d3601242d980e70282034c0a1814f014a18f401d82d102fe1aac0ee848902de0b64010837e82ff12643c9862d06c206ec32f88d881a716cc073820504061a3c29e81f10c7a00ec168817f0d561e4c069837f037608c4010816482ff077424488aa828300b43c9404982221a6c4e0869503b600fc024815308e205b2024c9c10d2a020c088869b02821aac01f81db00b2013434986af0abe000c35385430f26247c178861f0c6605fc25084a5046209744da859907b6102c3eb863d027201220bfc4d310c613e4095841d02ce167c3e783f6828317142ed838682230ec40014083800619dc4e0869512d61a3c353825d04620a1402686930a86000c04186ab01a7039c3c9802d06c2045c155863d00fe25ba041c28501ce25ac12e85bb0ac2150c21388f9091202d419f892905b20504010837c809b095c02640038006042c16340038d1e0dc4347888302221aac06985410d4e150c35085290c4e000c0ce825d0d161a4c118808305561e641d681ad0d35034e44180d306e2000c0ce820b0b22085435384c3096605fc4b84225835a11920bfc225061219ec0bf86a0844b101c1b387d7079a03ec064421581a6082c2c884a11106085412e823106e2067434980030d1604443558441025e1e7c11282ab0606054c23785f30bee1f443d58445048a10ac28c8321002a03ec08682a307fe13a44b186af08320e3c1c5859e848b0dc423781530d561334247849110261abc2af854d048e00b425586a0844b01fc0418225109a0dec29783650cf60b4445086308417220c10a8371033a1a4c001868b02221aac29b8535019a1a9c12e8231044a0aac151879883f70c2435040d39106034c2c7821481a70c0434583350dea220c10587050462093412580830d42034c349830906e2079c08886ab048a1abc2af824703f604ac09786a7086a113c2438261875a1a6a123c3710aa217cc3e883ad0d3600b448f87630e721a9c1ff826b086a09dc3eb80e70c7909161a6877c844b01fc041824b06f9068e2a183888223068c0f585cb0d1e04441b8420f85ee06b2088c9c10d2a083c12b81eb0346177407d810d054608944b185290a6e14f40f8859104c204444d9422583ba043415185cd0bc2053c11742178c0e178210ac62706e1083e4e08695041e1a3a0d1c20b095e270434a81eb03ba10c40d1420f85620dc20d1c24b02f31a6c1d686a081a3121416d407383d615840688179041612bc26d835f0a2201cc1f281a300c616c41448297042905e62b081eb02f212fc257897107be083c1128594841f05e425f84af12e20f7c20b869503d6158426082170d22152c2d585af09c603a43d1417983d61a3c107835102f1083e0f5856101a2209c290851710b60f841b785ae81a315840f580d1041e12bc26d88270a4a148424f880f0b5a06ac1f0823980c6216c2e1420f81a207ac107854b118a1a444b8821707be105c34a420f83d61584068820f0b5614044138225882e220c149420f83d60f7c1f08971097e1a3c1078505086205e634d817906e1083e1a4817590b6144a068c20b09b615840f580d10d22152c0ba85ac81a307ac244869b01a21a54107868e81a303441e3420b87ae0d720bcc3b10d1e0874132869482eb0a1416340d18ac205e4177854b050a1df4213880709a2082c4b883c5082205d435182470bba0b8c36e868f0d4e08c43bb86a1085a0b0c09780d0841705e425f892104161a2c34786a10106089412385dd0b2e1a9c1188257085a0b0c34981e70471089625f820b12421a2c34780830d42)) (q (ReplayFast.packedGroup 6 0xc03a83c500e222e4037407180aa01d41e2800300e201140f583d70aca028c342806f0a861ef410a87f70df60a2c0598977062501be03781cc814707342e583a90f1a125c3944075808a07340f5805507ae172c00a835107521e342dc407180aa101c1b3855100e2000c051839480e301c402a83d7080e15941b383cd0aa207ac00a839101d203541a8800d090205642cb85950a1614941754071808a01c42a1807480e302c402a83d7080e15941b383cd03d616442ca81030cf20314038810e815315441cd87b90152032203ac0b1031e2742039c221138901be3c686d304021ca202ac05500de08440688045039a015418b81eb00e6179c2b3824b0b2e03fc3428679029101be068806f06de01140e68055062e01cc12581eb02aa23140ba8075040a081c0ac80e081a307ac02281cd00aa0c5c0398155069201d423b851680e7011402a807280eb011402a81eb00ea172c125818f097207ac02281cd0b96070412586d3110605740684075808a01540f58075061e12bc0aa807280eb01d41a88045039a01540f58581097e12242724073835607342e3807280eb01140e6805503d600341228581038212fc4628597047606ac2a185e70a6a067c42687d901b202cc03a423b80aa01140e6836d0475091602281cd03d60c3c2578155035608ee2e3858880e71b4c100888280ab0154257856309ba000c0e381eb00e61d6a119c10d0bc1069648c800281a312bc187843501a101ce0ee843080ab015402281eb00e60cd41a488c503ba145c289847708b200c40d884dd000605d4102891882eb14a429b859080e71c7c10f8213000600e43a1405580aa000c25f81a480ab12fc38f8213007223fa022c055008a01cc1ef8249043e13740014073882e0152022c05509ba01540f5807302ea01142e641a5843e1c7a0bac05502ea0d240d283e507ae1df410c8742834b01541ab88030ac207ac3e9823b0a420f841b44045839e011202ac56103d601541198335069223140d28685048908ce0ba823304de004400980091305069627181a50a2508ce02a856103d60f7c1eb807105321f4a0c1c21d0051015625f81750ac207ac1238183086601541eb85df00260024008839f046615243174183869a0f7c00980090022258415d839f030609c2123c4bf02ea091c1a683df12c20e94493424782ea15840f584330f3a0e941d685df04b21dba122c0730442274211dc5610b5e16c42908503104d03462a080d08473004c00480110e86084c31a417589b607ac0ba85b10a5a07ac26d856102ea16ac2a589a683572634394417583d6136c2b083e1095e05d43e985250a42127c2d681ab047105d625781eb07c20f940ba423385760ae41cf85d50c5d08c6109863a802f1b4c00b8734845f084c4bf422386c224ca041c2f505fa020c00f421583d6150c21488e30bcd082e01c87a4840307341b685c7042607e61cf814683cb03fc03d408d811a01ea0e6c6ed042607320f1c545059e16a4044836506fd020623c808083ab1cc41748385022a09520e9c30500f5073637687a7039a1c2a0e8c10500f5072e33786d08393090c40f41c78216179a0e1c27d091906ee1b0848a827704a409d408188e2010404081e3102101ee03d89890d7106d61098844834f121400e85cc833f0de437d82dd061a221c24d4085810a05b202cc05909da10541008902833b004c0088009105218f20cdc3e306f90666192832906f10286050823080d701ac118413b827608c20c8c191033d065e0c881d282cb05941184037806e08c20c5c191045d04fe09f8230830f26d41184181913208c20bfc3c1046105f645f823082f7177411841778b3608c20b0c1910ff105260e482308283071c1184139896a08c2099c191099d04a60e88230809f0644027404b8322012a093c191030d047626482308237066c11841138322099a088c4b10461040e26082308203065c11840f5827208c2078c1330461034e0ea8230816f1ba442588550e0e00e40818732814303343f8406592561262030c43d02920604094405382ee08c2017c16702d201040174049890e0dca01fc47903c60b9c020847101020122015c3a307620eac109802b022a1bfc37e86f7008200fc173847908e202040f1804990de204201fc3ab07620e8c0158213043a051c08a86f700821bf437f836100a600fc44e895305a2023c43885210a46150c1e780b911d21c0c384887f0ffa0124118813902ce00dc0a181b1035e1c1c1938263071e16d43854049825e12a44878862807f0eac1d883a30056084c10e8147022a1bfc37e86f701fa1ad40208053007e028404e87fd0c7622543148707090e1c0c024870b0a9201940c8891b0fd2194410687090a8601842dd81e5034e0c8c4a2887f054617ea032c147022a1bdc02082311132052443f40498dee1ff431d8629090e1c0c44a870702261bcc37f80490462269444c814305da098c24c87090c56150c12e817d0c4206640cd8945065a128400585a48093134c48d87fb0e7e187c1a1841d037202ec3e8859f01a603d42ad82ca807f010407e80b90fde1ad403f887f01ee18ec0e58149112a18a444c81670e0e121c118811d02361c0c48d82ab0fd21bbc328827b041a06d438480610ace095c49d82228057014c10e821307460ecc1d883ab0d361a5435087930d22154401680490d5a) (ReplayFast.packedGroup 6 0x5b2007c007090206041aa806301ca01142408181000e0d54031834b08fe003c00485650a0617142c8852701be0f32007c0450b8a001c2818175090206041aa80630a0e0d2c23f863f009a08ec0b98467003e003c0098011018615941b583cd01de01f2009c5c50302119c022847f000e0d2c28180570e3e004c1c3823080af15941898591029a0642007c091012e003c0d088f6803f150c2c885650631001e00f804d00ae162c2c184bf008a08ec12b818108ce001c4728181070e007412a8181070e0dc44cc801c800f0e1c23f815b00be11a4231836308360df429f80790b6e001c0fb401f83020e1c00f84690836146a00fc18100ae12fc022863f08ce007a02bc5c503090116026818108ce17142c78057039e011202bc01d030201641ed81bb07d601340b9825700ba049c02b826680bb01641ed83eb0ce6004a02cc18100b20074233804d047611e417383bf11ba033a02cc18100b20e1c15e405987460072026c18100ba159423385c5009a01d42cb8593078614a411681dd0a220abc24080e30b66089a026c04d030217140ee82af01c6119c02c851505e604140374059890211a42f68062809b01742b2804d03021714134846700b214842c980a9010601be1aa850d013101660c0846700b2149414d848110fe060423380590a4a0a6c24081910b8a0774037815f10322242037c04d0302119c2e2826900b2149414d806f0a06077417c8903004a05ba037c18108ce01640c8804d00ba149c292829b029a077424085290b8a09a4037859701220f0c060807d062600ec2fa816e803f0bd400f82fc80b302ac2e2804d030209a40a880e100b2018a070c0e309ad030602c80e0815701742e285650b2601340c0826908ce10e4281808281332064031405d8302119c2e280ab0132017406081208323149429082b28183158c25789550fb90176055804d0302119c2e2819308d211ac02e890902b6158c257805700ea185c060819103b1064e05580990302119c2e28193024309c400840ab8302171423381a90242064c055412188ce048423480571212004a0d4c1a90876060423385c5049a10e414d81210a42015c4a38012849b06042e2847f015506a60c085c50ac602ae1388012813301340c085c508ce02ac04c827b0327158c25781928133119c2e2809906aa0d2c004856308fe12bc02b80c10a2206a409381d88133119c2e28099049a002213dc00904e30d2c126c4bf030902ae0c082bb062a04dc15c82b70616093423c832b090219fc20a808100c602ac072839a849b099c00e404d830200742e2854304ca09c41f5804d0b2612bc13381bb83760934201404d8b8a060413883eb04ca0074295856300220024009804d074618bc0dd803f015501362e282d7009a087c131427184ca150c49e85950c062732133c3a312c109962a1860a84c7150c39083eb07b61f2c124859284bf0ec436c425d807216f2037c23b00de165a0c2c477114906060c281810591061636c8181876200720a3c4670309044e0ee839680ef01dc0fe814712ca044c0c0826c82d71ccc00e8734822725940a586d300ee09743918041026a13640b581670e5e12240db812f0e66225c089815701cd044e369896500ee01fc09a84d90e5e0aac0978897022509760fe8259874a051a101c3a10e5d06060a580410302059c04f836f04050236046884c84ab0d840dd8403073203bc2e98220849b03bc110424786660b3417f419f81ea18e2089c19f0e19033e06783f48197033c0894097819e025a027c0cf009d012e067804a8193033c0654095819e0322048c0cf012901ee048807a81fb03f403d424587de01ea11dc25f00f5022e045807a844f167414e42218b3a102a018c59d006107362da81cc842b16ac0e642118b5e0732107c5ad039908262d881cc82c7058c0e6420789ce0732100c291039907ae14481cc83c70a1c0e641e1852a07320efc4110399070e20981cc838309fc0e641af850a07320d3c4e30399069610481cc833f0a3c0e6418f8b7e07320c6c5bb0399062e23d81cc82f715ac0e6415d8ad207320acc5490399055e2a581cc82ab15b40e640c1818200720a4c1ef02ad01660ef8058827f155c113411f823e168a005c4410015028e15280a2827300e40d3411788de2012074c18301d1043e0ee847c820b11dc2fc4073886a01ca081c46f0bdd015e257805681ff154408b40e98da6084c0a340a5814a078a06cc331039903562a28189059e0d44241899710ea056c211853900a903461a681cc818b14dc45a40b3831a084c01c870281630d8c1ea837c8153073c1578481035e10e2051c5b305420d5c28b407586aa0782039c139027d01be1ee807a80ab151419b8888805302c410f80b4803b015400e8073000600a4158891880ab0434014401d80aa01cc0018029003a16cc48c4055855200a2022c4810a21007600e807300aa07ac1eb802902f6172c2e680a300e6069200ec01d008a01541eb807306ce159420383cd00ea000c23b800d123201bc054401d8052011403985cd0006007448c404580aa0f5c0f58351008a101c00a404580e6000c48c835100e601540f583d7005205ec2e5804503ba12241588387041e0d1c051c14f031501d6082802880e71374014406f8052095c0e1402980de00a410e806f935201cc03740718b8e2742037c04500aa))) (q (q (ReplayFast.packedGroup 6 0x16841ff84d10e1d0016002800700fa02d2003c0050032026c0048007004215cc1d080b71106146c15881d70195008600380050095001e0028007016e13740234007800a060c0b58057016d001600c802b0dd2001405a809b0012094c41086510fd20ec436c828d0952026c0ee848900820ce40b083a302560094370886307f5001601580b50056060c36986e90dd600641d186e104be077401c8051000e1714244804108360ce40708161010a06c407b82af000a00840128511012a02e417d82490b1e160c1c6838f0799006600c80b5003203f414640198012026c00c8555049e0e84410864b0fa202dc02680531106146c23781dd08ee054c0a4803111560682029c1d1008f002404d83a10306269c07483a5008d0136004801901360ec410f8213074202dc02680530d220e1c34d405381fa0136004809b0762087c1d082c7030608bc023c0470e45006600c802b0097087c056404788de11dc26c804101be0684336809f0ccd006605b8183003200e40da401983061cd400e8019011a06aa00cc3ab0039002602380190011011e10f8008802f022404786348013030c071804d002e15cc02380d9018600ac09480090096072c0e0823f10fe03dc037805300f207d411480f50192132c08d404b802e026c06180d9008e00ac00480b702520f441218559117a0eac1d8864b0ca219541d186df0db202ec3f4861b0dc201040ac803f085a086c095802f0286117c22e82e109ee03ac3e14009807204a414f818f00960ec436c80410912106c19c8009010a06c4080850881c70364061806981fa0136015868e802f036400b86eb009a018a00bc017008e03640b98068802f011c06c818d002e05f2004c1a503b2002202fc04108e2017a023c0e3016a030c071804707620e8c1d586d90dc200fc36f40e38056030a05ec0390df9017e47487fd00bd011e02380c3005602d2034c0690a35012e00b825b055d011e06c804701860ec410586d8808f026c06180ed016e00ac25280d901fa00e421686690daa1b3c02586eb04a60f44106864b0cae1944329865507560e8c05d85d90fd2184c30d86df0dc205144318443068a04ac0968131057e02f407181550c8a072c03f804681c7056405b80d90082030c04d80e301de050c156802e81df10b422e845f09a20b840e684f701d70ffc20f40e382b2036404d842d041e084426881c308ba1ff40a1802e817b09ac0e081cb03d203ac09f8425017a0ad2025c0c301da00ac1d586df009604ac4cc85430d120364020815906c22274071802f0246027631a809d0fdd038e0ac8689031a076c3fe803d01c5012e04d80c301da02dc01580d901fa063401c83ab0dbe150c25288630fd20e8c31b86e106c22274083887f009600f41b081590a861a24108820f03be134410384f90472180c1a083eb03320cba076c09b01b2010401c842d03ba063c244841b067202140a1812b034e144425088630c3e02ec22f82e1008224740b040e591d20bac2f1816c81c7070c10840e190b20212046c543048a02344d640df829607bc076889481b3060c06280c2819f18a445640c580561b4a061c0c3001e030c26e851a8187060c06140ab86a202ac21840c393a2030c4d4815700ee1a1402d814f03c2031422b84df07d2102410840c38356030618d89a88167079444140ad80061ab2004c18f08ce051c49f800880bb00e413c823f00ba1732007c1af02c600e40ab80fb0b9a053c4058205018a07c400780d1015902ae00880148137026c0c1872e815309ac39e81ac813702cc372409988aa0abc0a085cc80df0554100806e812f03a4441408389ba1b4a03ec4dd051901d60ae82108013062c0d2803d001201d203cc1f503e618d203ac1a5031e083a037c0530455018e10f86ac80bf154c43f405d83da053c11b892280b300fc12a4057803a013601c894c808b03440ac87c280871d6c1304017820e00f2008c011002e146a01ec1eb03c6018a00bc4dd0022269a009c48906a20b943f1401180260dd4008801305620a8c00b403188ee054c0b4401f8d5a087c375401783ba044c2e6810d01f60fa40a788011116059c0068043000a085c0564011802e0b9400881af0b9a0fa40d382088023005c158810103ba0ca400e801f0266112c008846f044a054c27785468023121415881dd05ca00740088139032e04341fe82f503da1784019401f803a004c0958017056208d408084ad0206007c10f84a1079e00c418886510fd2218c3724031803a1baa00fc6ad137e1a9a00bc12b00260ca400e801707aa074c0ce84ad0206044400f83530e6a1cbc12989be803f055c06c8493091e0fa410a4017803a005a009c01d0072005c0098039065200741ea81830e6a1b4c1378685095a040c088820303c1005e0c18016802703e442d8397022a0e14019809b074a00f2008c5b305020a841ab80310a29003e0ab81af042100260c5853302f605740ad829a800f003c2e28007034a062c344820f03d61d7c0f18063028e085400483bd03be16541748525003d00262e28007034a062c344820f03d61d7c0f18063002619cc004815b002204dc00fc4770535004e25f834f0a25003e003818b0b8a1a240d282a3041d001e003818108ce1714007875f028e1454031846702a210e41798104801f06041c380f70a35001e0c08467000e141c00782f308d2) (ReplayFast.packedGroup 6 0x22018c06f004600c405f402d821601ea004c02d0012146c26e822e805b1b3c03386cf0012086426e868e805701f428d400b85ca0d440ec802d0a2d0026015899d0012015404480870013146c00c800b043e0022005c00b058d011e023831880ab002402a822e811b0ec41c0405580aa1374015800880ab0dc4004400180aa0002039c0730001022e06a80008113114c0004087814a0002042c2230001020e09c80008103024c000407f844a000203ec13b000101ee050800080f3196c000407788ca0002038c135000101be066800080d3062400040658bca0002030c27700010126024800080bf13bc000405b88e6000202cc67d000100d601a800080af0cec000405389d60002028c907000101362288000808f12cc0004043827a000201fc483000100de16980008063130c000402f886a0002016c1250001008e2a0800080430b3c000401b890e000200cc545000100261468001001215140054013879e07240e9400b800211bc11281d48013245c34786cf00ce137400080a504bd0016253825310bd00060c18013005e00040d580bd0002084c0114001800200843694001800200e4017400180421b4c01780090136001400083a302521b841b0801b0dd6150c0b9802d016e00641d886d90082227404e80f10c5205dc0a184990c561884176811b094204743e3800b0345006601780050746006200dc02f0dc20014004809b003615541e88031006e02dc25188f30ae900de002800107621b64020841b006e046407a809c80630014017801987620062017c0210aee0012016c5c504c5006e00d80218056001200dc28d00360082011c0130dbd00860348004803b01ec045863c80370ecc00240198dc2008436c40138756001600480050b8e00643698013016500660e880138032004c00285ea800f155439c8471000d006600d801900260014000801d016e146c1d680f305ca026408780fb0202222a00ec3d30012155404d84a30aea146c32580430612173c016401b8032004c00080ad043e246437581730c4d006626e8013802600140d58017873e03a2009c00900e20016009800509ba0a3426e80410002087411780770fce1a144748165030e067a002c00503061b4c4418005800204a414f8013000a002404d80190946005c28d80b5043e1994349823d03ce0cf4325865307061f44309827501b602a418e84d308e21a043cc40178002017428d40138026006c0c186d3002e08ba00dc4dd0027060c00980190da6004c44180198002012c37581730216092c13287c70b2d004e00480050136128c2aa80010a3602d4441821f02520174349823d03ce0cf4325867b07060d842e781530c1a004c29481ef0c7a03d40de816700360dfa009c1530c1a000400485e10f3205fc135863d026e21740788170800b060c00980051351004e0098001016e034c00c8489008200dc3f380cf0c2900660098005002f060c136811480270dd4002c4dd016e0b9400080d3001200142aa801703a2043c00980ab094213441ff859f0cba1ea405a825110bd005e05a80b7043e1a6c28d8017074a1a8a00bc001002e003415883610aa21f641c880a7054615441b085cd01ce016c1f4863d0bc214a437d40178562034c23b8113006204040514005816e060c0b58057003a007a000c02f00460bbc00c8009002e1554002809b094a0ec41da803f016a19ec28d86970cca04bc1d08421049e0d8423c81d702a6175c28e842f11521a4c488864b0ca201fc1c187e908920afc16082c506fe0dec29481d3040a09ac000403f80460ec426e8018805f008c00c83b5075a1b7c12e86a0804700bc00c803f01e6008c00b804d049e090402386d0809b11c400480170aaa001404d88a90a36192c32880b502a611bc0d680bb0fd2116c08b84490a5214f447782bf116e0dfa01fc02f003200fc021874a808f075c28d403f8012005c04d851b016a0e8410f802d03f500be00c802f09ba002400b85550136001425283a3070203f410688f3005600fc370402f803213741d5857e8033006401783b5058d00be0ca8025874a025a00cc01906e9008e00b800901360e8405a40198136002400b89ab0f1600640ca821d07421084391807702a611bc238842b0082039200cc0090356171c06040178306005c00c86d30046005c00c81830da607f427e851a80330ec402583b1042613740c18258802f00640c186d3002e008e36780390169005e00c8183002e07f4041851a8033005c0c1821300460064391802f0ded006600c8025005f00e402540258012060c002809b0e6a06ac1258543110601dc32080b10d0a04241bd819b06fa137c15f860306b614bc0e2844900c2248c0d9861f0e1a047c21680dc8047005c109821f015a060c00c803903f2220a00cc78b09ba0dc200bc017003200ac36780390aed005e3cd8009074607f400c8005013612941d5857b042619a436a86eb0dc2150c1b08059085a0094095851b005e1b440118443057e0dfc2d281a3002e0fac02382388047026c21680050012129430f87e901761f4431b8499028a0d14011402f8012001426984f5013612942af827300ca1c740a181b7005d011e12b864701ae021a012c0050012026c252889710c606e40df861f0fd202ec3e886370932008e42b81ff06860c1a010c3fb0102008c02f401983060312003c555119e)) (q (ReplayFast.packedGroup 4 0xe426e8007009a000c00783af0b91003e003810b006201bc01180690496011c0e34007801e007c003800f80721372003c039000e002e007851a800f00840038309087d001e01c851b000e00dc4248232800f0074003825104a6014c01540078012006c00e803900421554017800b01220c4432580b50fa2087c10980070ec61a4413583ff0aa21f5c073863d00a200d4021803b048e04a40278026801700bc2aa8039003a21b40058351007e094c188864b0fa20054008810e802b0b9400a83ff01f61d7c40e8514805f008400e83d30ba100860048039005e00cc00e803d0042006c1fe82f4807b006403c80590a720d94020402f8072022c034801d06c2000401e8057079e021400c80b7005e02d201ec361000201a40b1804501a20564086815b007a01d2017c0090aaa0944188864b0fa21ce4135821f12e2146c01780ff008301842db4039809a00e41d58040809b1e4c02684c680a7006c094808100d6014449480af0c69013628d801d010a015c010801b00a616dc026803b00a200d419482ff03ba0d62029c01901fe1f5c14181af09760882005c03f001500760e880fd0039010604385c0803b0eac2e8807107661e4c00e808480130024029808900820192029c37500aa0024237807700be054c02d85b300a601b202ac37500fe) (ReplayFast.packedGroup 3 0x28001002e000a002c005000206aa002c18300021b4c01280010006002402487228007060c4e88001800e1374003800b000e13740008003070a19ea000c00709ba003c0638011001e001c001800103a2012c004800d0aaa001432587d10a3603cc10f8763075a15441ff87c30d4100060008003005205e2000c015000e00b4008800f00c60024003836100020064001800d0aaa00a428d855100ba255c3ec869307fe101c053876312e2197403987a90b6e004c4264015800e0742008c00709ba02dc003851b0006020a007c00709ba02d2003c08d0007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475000 : (runProg 6 (evenMask 217) (s2475000,get4 s2475000 0) p2475000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h80 h84 h90
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475000 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1378,Z2385,Z3620⟩,⟨Z446,Z1584,(R u84 Z2683 84),Z3924⟩,⟨(R u80 Z798 80),(R u37 Z1873 37),Z2886,Z4043⟩,⟨Z1062,Z2168,Z3192,Z4147⟩⟩,⟨⟨(R u65 Z69 65),(R u60 (R u28 Z1413 28) 60),Z2463,Z3776⟩,⟨Z526,Z1634,Z2753,Z3951⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R u121 Z2930 121),Z4066⟩,⟨Z1129,(R u44 Z2228 44),(R (R Z3233 u59 59) u64 64),Z1129⟩⟩,⟨⟨(R u84 Z187 84),Z1509,Z2541,Z3837⟩,⟨Z628,Z1724,Z2794,(R Z3999 u90 90)⟩,⟨(R Z915 u90 90),Z2011,(R u121 Z2977 121),Z4088⟩,⟨Z1202,(R u101 Z2310 101),Z3300,Z1202⟩⟩,⟨⟨(R u71 Z330 71),Z1546,(R (R Z2619 u52 52) u59 59),Z3884⟩,⟨(R u80 (R u71 Z736 71) 80),Z1765,Z2839,(R Z4026 u90 90)⟩,⟨(R u84 Z1000 84),(R u121 Z2093 121),(R u121 Z3132 121),Z4118⟩,⟨Z1228,Z2367,Z3390,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1391 u92 92),Z2411,Z3651⟩,⟨Z470,Z1589,(R u84 Z2692 84),Z3938⟩,⟨(R u80 Z802 80),(R u101 Z1889 101),Z2896,Z4048⟩,⟨(R Z1072 u69 69),(R u44 Z2172 44),Z3200,Z4152⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1494,(R Z2482 u108 108),Z3784⟩,⟨Z538,(R u80 Z1646 80),Z2771,Z3955⟩,⟨Z859,(R u101 Z1939 101),(R u121 Z2934 121),Z4070⟩,⟨(R u71 Z1167 71),(R u44 Z2234 44),Z3252,(R u71 Z1167 71)⟩⟩,⟨⟨Z285,Z1513,(R (R Z2567 u52 52) u58 58),Z3868⟩,⟨(R Z646 u69 69),Z1749,Z2799,Z4006⟩,⟨(R u84 Z944 84),Z2048,(R u121 Z3037 121),Z4103⟩,⟨Z1212,(R u101 Z2320 101),Z3310,Z1212⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z1552 u90 90),Z2639,(R Z3903 u90 90)⟩,⟨(R u71 Z745 71),Z1813,Z2850,(R Z4030 u90 90)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2106 121),(R u121 Z3142 121),Z4128⟩,⟨(R u57 Z1248 57),Z2371,Z3501,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1397 28),Z2420,Z3696⟩,⟨Z484,Z1594,(R u101 Z2732 101),Z3943⟩,⟨(R u80 Z806 80),(R u101 Z1895 101),Z2907,Z4053⟩,⟨Z1076,(R Z2217 u108 108),Z3205,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1498,(R u57 Z2503 57),Z3811⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z2783,Z3961⟩,⟨Z883,(R u37 (R u7 Z1962 7) 37),(R u121 Z2938 121),Z4074⟩,⟨(R u71 Z1174 71),(R u60 (R u44 Z2240 44) 60),Z3261,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1519,Z2590,Z3876⟩,⟨(R Z675 u16 16),Z1753,Z2806,(R Z4018 u90 90)⟩,⟨(R u84 Z950 84),Z2054,(R u121 Z3041 121),Z4108⟩,⟨(R u84 Z1219 84),Z2345,Z3321,(R u84 Z1219 84)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z1563,Z2643,Z3909⟩,⟨(R u71 Z751 71),Z1845,Z2857,Z4035⟩,⟨Z1023,(R Z2142 u58 58),(R u121 Z3150 121),Z4133⟩,⟨(R u121 Z1277 121),Z2375,Z3551,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 (R u28 Z1404 28) 60),Z2434,Z3757⟩,⟨(R Z492 u90 90),Z1600,(R u101 Z2740 101),Z3947⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4057⟩,⟨Z1123,(R Z2221 u108 108),Z3209,Z1123⟩⟩,⟨⟨Z182,Z1505,(R u121 Z2525 121),Z3829⟩,⟨(R (R Z596 u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),Z2790,Z3965⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z4080⟩,⟨Z1186,(R u37 Z2285 37),Z3293,Z1186⟩⟩,⟨⟨(R u71 Z320 71),Z1535,Z2594,Z3880⟩,⟨(R u80 Z690 80),Z1758,Z2833,(R Z4022 u90 90)⟩,⟨Z961,Z2061,(R u57 Z3112 57),Z4114⟩,⟨Z1223,Z2359,Z3339,Z1223⟩⟩,⟨⟨(R u65 Z421 65),Z1580,Z2676,Z3917⟩,⟨(R u80 Z791 80),Z1867,(R (R Z2880 u52 52) u64 64),Z4039⟩,⟨Z1053,(R Z2164 u108 108),(R (R Z3181 u58 58) u64 64),Z4140⟩,⟨(R u28 Z1299 28),Z2379,Z3570,(R u28 Z1299 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1388 u92 92),Z2392,Z3635⟩,⟨Z452,Z1585,Z2685,Z3925⟩,⟨(R u80 Z799 80),(R u37 Z1875 37),Z2888,Z4044⟩,⟨Z1064,(R Z2169 u108 108),Z3193,Z4148⟩⟩,⟨⟨(R u65 Z70 65),Z1447,(R u80 Z2465 80),Z3778⟩,⟨Z529,(R u80 Z1635 80),Z2764,Z3952⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),(R u121 Z2931 121),Z4067⟩,⟨(R u71 Z1158 71),(R u60 (R u44 Z2229 44) 60),(R (R Z3234 u59 59) u64 64),(R u71 Z1158 71)⟩⟩,⟨⟨Z189,Z1510,(R (R Z2562 u52 52) u58 58),Z3854⟩,⟨Z638,Z1726,Z2796,Z4000⟩,⟨Z917,Z2025,(R u121 Z2978 121),Z4090⟩,⟨(R Z1203 u20 20),(R u101 Z2311 101),Z3304,(R Z1203 u20 20)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1547 u90 90),Z2632,Z3886⟩,⟨(R u80 (R u71 Z739 71) 80),Z1773,Z2841,(R Z4027 u90 90)⟩,⟨(R u84 Z1008 84),(R u121 Z2096 121),(R u121 Z3136 121),Z4119⟩,⟨Z1235,Z2368,Z3458,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1392 u92 92),Z2414,Z3663⟩,⟨Z473,Z1590,(R Z2694 u124 124),Z3939⟩,⟨(R u80 Z803 80),(R u101 Z1890 101),Z2897,Z4049⟩,⟨(R Z1073 u69 69),(R u44 Z2175 44),Z3202,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1495,Z2488,Z3786⟩,⟨Z540,(R u80 Z1648 80),Z2778,Z3956⟩,⟨Z864,(R u101 Z1940 101),(R u121 Z2935 121),Z4071⟩,⟨(R u71 Z1169 71),(R u60 (R u44 Z2235 44) 60),Z3258,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z294 u69 69),Z1514,Z2586,Z3873⟩,⟨(R Z647 u69 69),Z1750,Z2800,Z4010⟩,⟨(R u84 Z945 84),Z2049,(R u121 Z3038 121),Z4105⟩,⟨(R u84 Z1213 84),(R u101 Z2322 101),(R Z3311 u124 124),(R u84 Z1213 84)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z1553,Z2640,(R Z3904 u90 90)⟩,⟨(R u71 Z746 71),Z1814,Z2853,(R Z4032 u90 90)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2109 121),(R u121 Z3143 121),Z4130⟩,⟨(R u57 Z1253 57),Z2372,Z3505,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u60 (R u28 Z1398 28) 60),Z2427,Z3706⟩,⟨(R Z487 u90 90),Z1595,(R u101 Z2734 101),Z3944⟩,⟨Z811,(R u101 Z1898 101),Z2909,Z4054⟩,⟨Z1089,(R Z2218 u108 108),Z3206,Z1089⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1499,(R u121 Z2516 121),Z3826⟩,⟨(R u80 Z573 80),(R u37 (R u1 Z1672 1) 37),Z2784,(R Z3962 u90 90)⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z4075⟩,⟨(R u71 Z1175 71),(R u60 (R u44 Z2242 44) 60),Z3262,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z316 7),Z1520,Z2591,Z3877⟩,⟨(R Z678 u16 16),Z1754,Z2811,(R Z4019 u90 90)⟩,⟨(R u84 Z952 84),Z2055,Z3105,Z4110⟩,⟨(R u84 Z1220 84),Z2348,Z3327,(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z370 71),Z1566,Z2644,Z3910⟩,⟨(R u80 Z787 80),Z1851,Z2858,Z4036⟩,⟨Z1028,Z2148,Z3158,Z4135⟩,⟨(R u121 Z1279 121),Z2376,Z3563,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1406 28),Z2435,Z3762⟩,⟨Z522,Z1603,(R u101 Z2742 101),Z3948⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u57 Z2925 57),Z4058⟩,⟨Z1124,Z2222,Z3210,Z1124⟩⟩,⟨⟨(R u84 Z183 84),Z1506,(R u121 Z2529 121),Z3830⟩,⟨Z602,(R u101 (R u65 Z1703 65) 101),Z2791,Z3968⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),Z4081⟩,⟨Z1191,(R u37 Z2294 37),Z3294,Z1191⟩⟩,⟨⟨(R u71 Z321 71),Z1536,(R (R Z2615 u52 52) u59 59),Z3881⟩,⟨(R u7 Z720 7),Z1760,Z2834,(R Z4023 u90 90)⟩,⟨Z969,Z2064,(R u57 Z3116 57),Z4115⟩,⟨(R u84 Z1225 84),Z2361,Z3382,(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z424 65),Z1581,(R u84 Z2677 84),Z3919⟩,⟨(R u80 Z794 80),(R Z1868 u108 108),(R (R Z2881 u52 52) u64 64),Z4040⟩,⟨Z1054,(R Z2165 u108 108),(R Z3183 u58 58),Z4141⟩,⟨(R Z1313 u58 58),Z2380,Z3589,(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1389 u92 92),Z2404,Z3645⟩,⟨Z457,Z1586,(R u84 Z2686 84),Z3926⟩,⟨(R u80 Z800 80),(R u37 Z1880 37),Z2892,Z4045⟩,⟨Z1067,Z2170,Z3195,Z4149⟩⟩,⟨⟨(R u65 Z71 65),Z1469,(R u80 Z2476 80),Z3780⟩,⟨Z531,Z1636,Z2766,Z3953⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),(R u121 Z2932 121),Z4068⟩,⟨(R u71 Z1163 71),(R u60 (R u44 Z2231 44) 60),(R (R Z3236 u59 59) u64 64),(R u71 Z1163 71)⟩⟩,⟨⟨Z247,Z1511,(R (R Z2563 u52 52) u58 58),Z3861⟩,⟨Z641,Z1728,Z2797,Z4002⟩,⟨Z935,Z2031,(R u121 Z2980 121),Z4094⟩,⟨(R u84 Z1209 84),(R u101 Z2313 101),Z3305,(R u84 Z1209 84)⟩⟩,⟨⟨Z334,(R Z1549 u90 90),Z2636,Z3895⟩,⟨(R u80 (R u71 Z740 71) 80),Z1787,Z2845,(R Z4028 u90 90)⟩,⟨(R u84 Z1009 84),(R u121 Z2100 121),(R u121 Z3137 121),Z4120⟩,⟨(R u57 Z1239 57),Z2369,Z3498,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1393,Z2415,Z3665⟩,⟨Z479,Z1591,(R u37 Z2716 37),Z3941⟩,⟨(R u80 Z804 80),(R u101 Z1891 101),Z2901,Z4050⟩,⟨(R Z1074 u69 69),Z2211,Z3203,(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1496,(R u57 Z2490 57),Z3787⟩,⟨Z541,(R u80 Z1652 80),Z2780,Z3958⟩,⟨Z871,(R u101 Z1941 101),(R u121 Z2936 121),Z4072⟩,⟨(R u71 Z1171 71),(R u60 (R u44 Z2237 44) 60),Z3259,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z295 u69 69),Z1517,Z2588,Z3874⟩,⟨(R Z649 u69 69),Z1751,Z2802,Z4013⟩,⟨(R u84 Z947 84),Z2051,(R u121 Z3039 121),Z4106⟩,⟨(R u84 Z1215 84),Z2325,(R Z3315 u124 124),(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1560,Z2641,Z3906⟩,⟨(R u71 Z748 71),Z1817,Z2855,(R Z4033 u90 90)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2117,(R u121 Z3144 121),Z4131⟩,⟨(R u121 Z1274 121),Z2373,Z3521,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1400 28),Z2430,Z3710⟩,⟨(R Z489 u90 90),Z1597,(R u101 Z2736 101),Z3945⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),Z2910,Z4055⟩,⟨Z1109,(R Z2219 u108 108),Z3207,Z1109⟩⟩,⟨⟨(R u84 Z179 84),Z1500,(R u121 Z2519 121),Z3827⟩,⟨Z574,(R u37 (R u1 Z1677 1) 37),Z2786,Z3963⟩,⟨(R u84 Z894 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z4077⟩,⟨Z1177,(R u60 (R u44 Z2243 44) 60),Z3263,Z1177⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1528,Z2592,Z3878⟩,⟨(R u80 Z681 80),Z1755,Z2813,(R Z4020 u90 90)⟩,⟨Z954,Z2056,(R u57 Z3106 57),Z4112⟩,⟨(R u84 Z1221 84),Z2356,Z3328,(R u84 Z1221 84)⟩⟩,⟨⟨(R u65 Z415 65),Z1568,Z2645,Z3914⟩,⟨(R u80 Z788 80),(R Z1865 u108 108),Z2859,Z4037⟩,⟨(R Z1046 u5 5),Z2150,(R (R Z3179 u58 58) u64 64),Z4136⟩,⟨(R u121 Z1280 121),Z2377,Z3566,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 (R u28 Z1407 28) 60),(R u44 Z2440 44),Z3763⟩,⟨Z523,Z1605,(R u101 Z2745 101),Z3949⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),(R u57 Z2927 57),Z4064⟩,⟨Z1126,(R u44 Z2224 44),Z3211,Z1126⟩⟩,⟨⟨(R u84 Z184 84),Z1507,(R u121 Z2532 121),Z3833⟩,⟨Z605,(R u101 (R u65 Z1704 65) 101),Z2792,Z3969⟩,⟨(R u84 Z906 84),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),Z4083⟩,⟨Z1197,(R u101 Z2304 101),Z3298,Z1197⟩⟩,⟨⟨(R u71 Z327 71),Z1541,(R (R Z2616 u52 52) u59 59),Z3882⟩,⟨(R u7 Z725 7),Z1761,Z2836,(R Z4024 u90 90)⟩,⟨(R u84 Z997 84),(R u57 Z2067 57),(R u57 Z3117 57),Z4116⟩,⟨(R u84 Z1226 84),Z2365,Z3384,(R u84 Z1226 84)⟩⟩,⟨⟨Z436,Z1582,Z2679,Z3920⟩,⟨(R u80 Z796 80),(R Z1869 u108 108),(R (R Z2884 u52 52) u64 64),Z4041⟩,⟨Z1056,(R Z2166 u108 108),(R (R Z3184 u58 58) u64 64),Z4142⟩,⟨Z1341,Z2381,Z3593,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1390 u92 92),Z2409,Z3649⟩,⟨Z459,Z1588,(R u84 Z2689 84),Z3930⟩,⟨(R u80 Z801 80),(R u37 (R Z1888 u5 5) 37),Z2895,Z4046⟩,⟨(R Z1070 u69 69),(R u44 Z2171 44),Z3199,Z4151⟩⟩,⟨⟨Z87,Z1470,(R u80 Z2477 80),Z3783⟩,⟨Z535,(R u80 Z1642 80),Z2768,Z3954⟩,⟨(R u65 Z856 65),(R u101 Z1938 101),(R u121 Z2933 121),Z4069⟩,⟨(R u71 Z1165 71),(R u60 (R u44 Z2233 44) 60),Z3246,(R u71 Z1165 71)⟩⟩,⟨⟨Z264,Z1512,(R (R Z2565 u52 52) u58 58),Z3866⟩,⟨Z644,Z1734,Z2798,Z4005⟩,⟨(R Z938 u20 20),Z2033,(R u121 Z3036 121),Z4102⟩,⟨Z1210,(R u101 Z2317 101),Z3306,Z1210⟩⟩,⟨⟨(R u7 Z344 7),(R Z1551 u90 90),Z2637,Z3896⟩,⟨(R u71 Z742 71),Z1799,Z2847,(R Z4029 u90 90)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z2102 121),(R u121 Z3138 121),Z4124⟩,⟨(R u57 Z1242 57),Z2370,Z3500,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1395 28),Z2418,Z3691⟩,⟨Z481,Z1592,(R u101 Z2729 101),(R Z3942 u90 90)⟩,⟨(R u80 Z805 80),(R u101 Z1892 101),Z2906,Z4052⟩,⟨(R Z1075 u69 69),Z2214,Z3204,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1497,(R u57 Z2493 57),Z3789⟩,⟨Z545,(R Z1654 u92 92),Z2781,Z3959⟩,⟨Z882,Z1957,(R u121 Z2937 121),Z4073⟩,⟨(R u71 Z1172 71),(R u60 (R u44 Z2239 44) 60),Z3260,(R u71 Z1172 71)⟩⟩,⟨⟨(R Z297 u69 69),Z1518,Z2589,Z3875⟩,⟨Z652,Z1752,Z2804,(R Z4017 u90 90)⟩,⟨(R u84 Z948 84),Z2053,(R u121 Z3040 121),Z4107⟩,⟨Z1217,Z2329,Z3319,Z1217⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z1562,Z2642,Z3908⟩,⟨(R u71 Z749 71),Z1818,Z2856,Z4034⟩,⟨(R (R u84 Z1022 84) u92 92),(R u44 Z2132 44),(R u121 Z3149 121),Z4132⟩,⟨(R u121 Z1276 121),Z2374,Z3545,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z35,(R u60 (R u28 Z1401 28) 60),Z2432,Z3756⟩,⟨(R Z491 u90 90),Z1598,(R u101 Z2738 101),Z3946⟩,⟨(R u1 Z817 1),(R u101 Z1901 101),Z2911,Z4056⟩,⟨Z1120,(R Z2220 u108 108),Z3208,Z1120⟩⟩,⟨⟨(R u84 Z181 84),Z1501,(R u121 Z2523 121),Z3828⟩,⟨(R u80 Z577 80),(R u101 (R u65 Z1692 65) 101),Z2788,Z3964⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z4078⟩,⟨Z1182,(R u37 Z2281 37),Z3292,Z1182⟩⟩,⟨⟨(R u71 Z319 71),Z1530,Z2593,Z3879⟩,⟨Z685,Z1756,Z2815,(R Z4021 u90 90)⟩,⟨Z958,Z2057,(R u57 Z3111 57),Z4113⟩,⟨Z1222,Z2358,Z3333,Z1222⟩⟩,⟨⟨(R u65 Z418 65),Z1569,Z2646,Z3916⟩,⟨(R u80 Z790 80),(R Z1866 u108 108),Z2862,Z4038⟩,⟨Z1051,Z2161,(R (R Z3180 u58 58) u64 64),Z4139⟩,⟨(R Z1282 u90 90),Z2378,Z3568,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 (R u28 Z1410 28) 60),(R (R Z2459 u16 16) u64 64),Z3775⟩,⟨Z525,Z1606,Z2748,Z3950⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4065⟩,⟨Z1128,(R u60 (R u44 Z2226 44) 60),(R (R Z3232 u59 59) u64 64),Z1128⟩⟩,⟨⟨(R u84 Z186 84),Z1508,Z2537,Z3835⟩,⟨Z609,Z1712,Z2793,Z3978⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),(R u121 Z2945 121),Z4086⟩,⟨Z1198,(R u101 Z2307 101),Z3299,Z1198⟩⟩,⟨⟨(R u71 Z328 71),Z1542,(R (R Z2618 u52 52) u59 59),Z3883⟩,⟨(R u80 (R u71 Z733 71) 80),Z1763,Z2837,(R Z4025 u90 90)⟩,⟨(R u84 Z999 84),Z2086,(R u57 Z3118 57),Z4117⟩,⟨(R u84 Z1227 84),Z2366,Z3385,(R u84 Z1227 84)⟩⟩,⟨⟨Z440,Z1583,(R u84 Z2680 84),Z3922⟩,⟨(R u80 Z797 80),(R Z1870 u108 108),(R (R Z2885 u52 52) u64 64),Z4042⟩,⟨Z1058,(R Z2167 u108 108),Z3188,Z4146⟩,⟨(R u28 Z1346 28),Z2382,Z3613,(R u28 Z1346 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475000 ok2475000)
