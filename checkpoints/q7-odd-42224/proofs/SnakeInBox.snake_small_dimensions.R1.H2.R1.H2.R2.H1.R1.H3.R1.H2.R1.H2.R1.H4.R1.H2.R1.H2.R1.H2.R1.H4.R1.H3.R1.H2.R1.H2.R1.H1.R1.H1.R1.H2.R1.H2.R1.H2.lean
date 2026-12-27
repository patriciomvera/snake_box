import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 155653) (lf 12416524441) (lf 108203214782563847118569510) (lf 3375461)) (node (lf 927837191354318982) (lf 119310502125705) (lf 909419) (lf 14228185172)) (node (lf 1286173) (lf 118761551593620) (lf 17181941996) (lf 11543371820)) (node (lf 88859811084653856798556166) (lf 123709890928797) (lf 3195179) (lf 15302516836))) (node (node (lf 11074084997) (lf 21475229728) (lf 57731273269289) (lf 3457393)) (node (lf 1220629) (lf 1053962173398220994) (lf 1657385142991847472) (lf 10201096216)) (node (lf 2214846493) (lf 136903762043093) (lf 3252619) (lf 14362001462)) (node (lf 8560118009301034123428) (lf 6376054815) (lf 3375425) (lf 136353804124246))) (node (node (lf 22541666164741) (lf 97926681079912863791333380) (lf 128108608430249) (lf 3187075)) (node (lf 954848893111279748) (lf 778319) (lf 7986798679) (lf 10469531676)) (node (lf 1008894837821472912) (lf 136904298930329) (lf 3244303) (lf 16643981370)) (node (lf 792728653582860428) (lf 141302345441441) (lf 3539273) (lf 792728653582860428))) (node (node (lf 1155085) (lf 98531217785703672605851654) (lf 7315742765) (lf 10469212167)) (node (lf 1261025489527685140) (lf 1008921229322190992) (lf 136904768684216) (lf 13087604776)) (node (lf 125905692598437) (lf 53332555816989) (lf 3195163) (lf 16644595832)) (node (lf 3288670225) (lf 13134568226422340206628) (lf 3359067) (lf 3288670225)))) (node (node (node (lf 548899) (lf 136351858360472) (lf 127558852591782) (lf 3359079)) (node (lf 5435957257) (lf 8560262142083443769480) (lf 7449960551) (lf 15301927012)) (node (lf 6241361941) (lf 52232641372183) (lf 8255299679) (lf 123156845821996)) (node (lf 126455515504774) (lf 139103053717709) (lf 3408183) (lf 16644694136))) (node (node (lf 13221666949) (lf 680003) (lf 66527500738633) (lf 3359091)) (node (lf 46730922074117) (lf 6241755205) (lf 974931) (lf 13892780056)) (node (lf 53328528777241) (lf 123709622509721) (lf 3326211) (lf 16643981366)) (node (lf 8560118009301034107016) (lf 1004422578034032798) (lf 3506497) (lf 136354475212896))) (node (node (lf 40133852274697) (lf 125907571875973) (lf 136904835670185) (lf 3416479)) (node (lf 47830836387863) (lf 1827023) (lf 206716307161192) (lf 13892812828)) (node (lf 2886000675) (lf 1794139) (lf 3490065) (lf 1695811)) (node (lf 7449485359) (lf 9445746397716005126304) (lf 3342667) (lf 7449485359))) (node (node (lf 139271) (lf 8486430125394151096454) (lf 8389501005) (lf 11543085063)) (node (lf 119309428007063) (lf 6107619411) (lf 8389615707) (lf 116559507521576)) (node (lf 11611185285) (lf 53332555767837) (lf 3178785) (lf 116561655005256)) (node (lf 97318390276241) (lf 129757943210180) (lf 3211615) (lf 97318390276241)))) (node (node (node (lf 13020217476) (lf 1024059) (lf 7047274597) (lf 3506535)) (node (lf 11879456905) (lf 1679555) (lf 7449976881) (lf 16644104312)) (node (lf 2214846487) (lf 122060287959238) (lf 210014909087838) (lf 138550008840236)) (node (lf 57727112241189) (lf 9298167940976811344076) (lf 3522871) (lf 123159530176596))) (node (node (lf 188423) (lf 1613893) (lf 8121032745) (lf 3252619)) (node (lf 10537345173) (lf 14832738501) (lf 1666398940256026706) (lf 125354526933016)) (node (lf 2214797329) (lf 123709622493385) (lf 3482023) (lf 13422362682)) (node (lf 10994736874783114616866) (lf 53332689952801) (lf 3211591) (lf 138553766936676))) (node (node (lf 79791760533807327459983364) (lf 8412670172896167502018) (lf 7449960547) (lf 3383707)) (node (lf 84023517438318590189256710) (lf 5436448841) (lf 25233924200) (lf 125354795368476)) (node (lf 24741763391523) (lf 6376087579) (lf 3211543) (lf 14362894422)) (node (lf 8781505959783715651750) (lf 7181475939) (lf 3424597) (lf 8781505959783715651750))) (node (node (lf 1187975) (lf 12101532530700077023300) (lf 130307900350637) (lf 475143)) (node (lf 7969714099905612644488) (lf 51132995510293) (lf 1007675) (lf 126455112319016)) (node (lf 1368103) (lf 105181121531399715726917660) (lf 3211559) (lf 126457259802696)) (node (lf 1351829) (lf 129757741613220) (lf 3342687) (lf 1351829)))) (node (node (node (lf 4630585349) (lf 1024029) (lf 8121032807) (lf 3285391)) (node (lf 1543675923) (lf 1925327) (lf 7047094321) (lf 92369177608216)) (node (lf 10671579287) (lf 999917878962077846) (lf 17249042656) (lf 13422362678)) (node (lf 10920940892388331929636) (lf 6510338139) (lf 3195197) (lf 138552693194836))) (node (node (lf 1237127) (lf 46734143692805) (lf 128108608659657) (lf 3449251)) (node (lf 14295441557) (lf 14832738445) (lf 8121147447) (lf 92369446043676)) (node (lf 87046200935750735069642768) (lf 119311307448473) (lf 3227913) (lf 14362001466)) (node (lf 3288703013) (lf 1585320401457250336) (lf 3408201) (lf 3288703013))) (node (node (lf 110512261111941) (lf 8412670172895966150788) (lf 15906726059) (lf 3506559)) (node (lf 18143619768341) (lf 5436416017) (lf 136904835801273) (lf 94569274638376)) (node (lf 55528088969221) (lf 14967070875) (lf 3408153) (lf 15302418532)) (node (lf 401455) (lf 1876069) (lf 3408215) (lf 401455))) (node (node (lf 1433735) (lf 12101532530700077006856) (lf 130307497500845) (lf 13422878792)) (node (lf 50031738707987) (lf 12544200348022960848916) (lf 8389615709) (lf 11543199788)) (node (lf 56628540153895) (lf 139103053766869) (lf 3408169) (lf 14228774996)) (node (lf 170432221601830) (lf 61029808136231) (lf 3473761) (lf 170432221601830))))) (node (node (node (node (lf 286725) (lf 16711622825) (lf 130857454854342) (lf 3391845)) (node (lf 1187857) (lf 8560262142083443769540) (lf 909415) (lf 14362402902)) (node (lf 2214830101) (lf 120960574849172) (lf 17181941980) (lf 13892943916)) (node (lf 88859811120685952352403462) (lf 139103322218701) (lf 3309867) (lf 15435874383))) (node (node (lf 13221568645) (lf 1597507) (lf 8121032805) (lf 3482023)) (node (lf 46730922074131) (lf 5436448837) (lf 1657384043480219696) (lf 13087473688)) (node (lf 2214846489) (lf 119311441764505) (lf 3260675) (lf 15033172022)) (node (lf 8560081976655523119240) (lf 105784551419033653416149022) (lf 3408193) (lf 138552827412566))) (node (node (lf 40133852209157) (lf 117111747322053) (lf 136904835899593) (lf 3219847)) (node (lf 1237015) (lf 909391) (lf 7986798647) (lf 13087506460)) (node (lf 1008894837687255184) (lf 136903761928345) (lf 3260687) (lf 16912449594)) (node (lf 1062944631225090188) (lf 9445746397716005191888) (lf 3195211) (lf 1062944631225090188))) (node (node (lf 9887797112474236461060) (lf 98531217821735768159698950) (lf 8389501029) (lf 10470088732)) (node (lf 1261021641035644936) (lf 5839167571) (lf 1153058409375531192) (lf 109962437656616)) (node (lf 11342749829) (lf 68725718605909) (lf 3244315) (lf 16912449603)) (node (lf 401449) (lf 13134550210374361710628) (lf 3178845) (lf 401449)))) (node (node (node (lf 9518817198302440767492) (lf 1414197357163397146) (lf 1071984270166769830) (lf 3408231)) (node (lf 5436088337) (lf 745549) (lf 7449927727) (lf 15435874311)) (node (lf 720662262378037388) (lf 12618104422856248672326) (lf 1720442135784570974) (lf 125355869110316)) (node (lf 1384489) (lf 121510330736797) (lf 3424567) (lf 16912449615))) (node (node (lf 13221798021) (lf 811075) (lf 66527500738601) (lf 3391859)) (node (lf 46731190509573) (lf 7315628109) (lf 1007715) (lf 116558433779736)) (node (lf 2214830097) (lf 136903762043081) (lf 3350935) (lf 16912449590)) (node (lf 1400875) (lf 1843297) (lf 3522881) (lf 138553498501216))) (node (node (lf 40134926016521) (lf 125908377247941) (lf 1117020815994978472) (lf 3441021)) (node (lf 47832447000599) (lf 1958095) (lf 206716307161192) (lf 116558702215196)) (node (lf 6644097059) (lf 6376104027) (lf 3490067) (lf 14227767363)) (node (lf 7449468967) (lf 9445746397715736690848) (lf 3178833) (lf 7449468967))) (node (node (lf 253969) (lf 1646665) (lf 8389500973) (lf 11543830572)) (node (lf 119309428007061) (lf 1744981) (lf 8389615675) (lf 117659019165736)) (node (lf 15369347237) (lf 68725987057693) (lf 3178789) (lf 117661166649416)) (node (lf 97318457376912) (lf 129757943210148) (lf 3244383) (lf 97318457376912)))) (node (node (node (lf 1089541) (lf 8389091357) (lf 66527500755045) (lf 3539303)) (node (lf 14026940553) (lf 1794253) (lf 7449944113) (lf 16912449543)) (node (lf 6375612447) (lf 999917878962077846) (lf 210014640652382) (lf 475190)) (node (lf 26940786663433) (lf 9298167940976811278492) (lf 3359035) (lf 125358553464916))) (node (node (lf 319495) (lf 46734412161093) (lf 7047028777) (lf 3375481)) (node (lf 117108525703317) (lf 15906480325) (lf 991351) (lf 126454038577176)) (node (lf 53328528744465) (lf 136904298930389) (lf 3547567) (lf 647226)) (node (lf 129204361732267) (lf 1585320401457348688) (lf 3227975) (lf 136354877866086))) (node (node (lf 79791760605864921497911300) (lf 7822338331541218279556) (lf 7449960491) (lf 3408255)) (node (lf 118208171548823) (lf 6510223437) (lf 141303956185305) (lf 126454307012636)) (node (lf 55528088969251) (lf 104576584825608357357961242) (lf 3227927) (lf 15033172035)) (node (lf 1450033) (lf 6778806307) (lf 3473749) (lf 1450033))) (node (node (lf 1302673) (lf 12101424440460528091144) (lf 139104127639725) (lf 1105978)) (node (lf 7969822190145161576596) (lf 1531274456545771588) (lf 8255266875) (lf 136350717116456)) (node (lf 30239321546787) (lf 123709890978005) (lf 3227943) (lf 136352864600136)) (node (lf 12416491669) (lf 1062977070777794724) (lf 3375457) (lf 12416491669)))) (node (node (node (lf 2483200005) (lf 1423205655862673436) (lf 7047274569) (lf 3375473)) (node (lf 1812127763) (lf 1794243) (lf 1657385143260479568) (lf 94568200896536)) (node (lf 14966579355) (lf 122060220711062) (lf 17249009888) (lf 647222)) (node (lf 10920940892388331929608) (lf 6510338135) (lf 3277117) (lf 123159664394326))) (node (node (lf 1368199) (lf 55530236715013) (lf 128108608659625) (lf 3473785)) (node (lf 10537312389) (lf 1695823) (lf 974951) (lf 94568469331996)) (node (lf 88521357631641) (lf 136903762026649) (lf 3326221) (lf 15033172026)) (node (lf 7315234853) (lf 1585320401323032608) (lf 3424585) (lf 7315234853))) (node (node (lf 110512261243017) (lf 1630279) (lf 130857723322538) (lf 3539327)) (node (lf 13745439023113) (lf 6510223377) (lf 140754200363224) (lf 11274731560)) (node (lf 10773096719422698307588) (lf 122060556427418) (lf 3424537) (lf 15435874371)) (node (lf 3288703017) (lf 55531981545509) (lf 3424599) (lf 3288703017))) (node (node (lf 1433759) (lf 114912455614661) (lf 139104127393965) (lf 1695751)) (node (lf 10404224882845128286226) (lf 1531274456545656852) (lf 8389501021) (lf 11543273516)) (node (lf 56628540137507) (lf 121510733455517) (lf 3424553) (lf 14362992726)) (node (lf 170432221601814) (lf 108203214782563847118798918) (lf 3490145) (lf 170432221601814))))) (node (node (node (node (lf 286739) (lf 16711622809) (lf 130857454854310) (lf 3424613)) (node (lf 2214731785) (lf 7969930299079227113608) (lf 7449927727) (lf 15033171975)) (node (lf 6241394717) (lf 990910679573102740) (lf 16980476124) (lf 116559775957036)) (node (lf 127005338443943) (lf 123709890863261) (lf 3391789) (lf 15436734566))) (node (node (lf 13221601413) (lf 565315) (lf 7047258185) (lf 3506545)) (node (lf 46731190509587) (lf 6241787981) (lf 1007735) (lf 109961363914776)) (node (lf 6509830175) (lf 123709622509769) (lf 3285391) (lf 15301640246)) (node (lf 8560118005452542083208) (lf 123710025195735) (lf 3440961) (lf 125359358771296))) (node (node (lf 40134925950981) (lf 125908377215173) (lf 136904835899561) (lf 3375485)) (node (lf 30238247673875) (lf 1712335) (lf 7986667575) (lf 109961632350236)) (node (lf 2617548835) (lf 9150593986187843240136) (lf 3293455) (lf 13422362691)) (node (lf 1062946280693858444) (lf 8302034753247350751392) (lf 3244363) (lf 1062946280693858444))) (node (node (lf 95118293049477) (lf 127008023060679) (lf 7315693645) (lf 11274616839)) (node (lf 1261025489527685128) (lf 6107603027) (lf 1024123) (lf 11274936360)) (node (lf 15369314469) (lf 53332555767885) (lf 3277083) (lf 16913031292)) (node (lf 3288670225) (lf 13134568224772871192612) (lf 3195229) (lf 3288670225)))) (node (node (node (lf 1106053) (lf 483373) (lf 130857387475110) (lf 3424615)) (node (lf 5436219409) (lf 12175328519692063703106) (lf 131407344681134) (lf 15436144742)) (node (lf 990878240020267148) (lf 12618104422856248672278) (lf 210014909153390) (lf 126455380754476)) (node (lf 26940786663461) (lf 139103053717661) (lf 3473719) (lf 16913129596))) (node (node (lf 7231862348606289805445) (lf 1614019) (lf 57731139051561) (lf 3424627)) (node (lf 10182728842672787832836) (lf 14027432133) (lf 1007699) (lf 117657945423896)) (node (lf 53328528777233) (lf 119311441666201) (lf 3416479) (lf 548922)) (node (lf 25841543503907) (lf 53332690051153) (lf 3547567) (lf 126459138850916))) (node (node (lf 40134926082057) (lf 117111747289221) (lf 1925227) (lf 3539325)) (node (lf 47832446984211) (lf 1712209) (lf 25233924214) (lf 117658213859356)) (node (lf 6644129827) (lf 6241869851) (lf 3195157) (lf 14228676692)) (node (lf 11879702699) (lf 9445746396616225063072) (lf 3375445) (lf 11879702699))) (node (node (lf 647185) (lf 44535120453701) (lf 7315497005) (lf 442375)) (node (lf 119309428072601) (lf 51132995624981) (lf 1007723) (lf 123156577386536)) (node (lf 125905692565637) (lf 68725718556749) (lf 3309861) (lf 123158724870216)) (node (lf 1515685) (lf 1062977070777794724) (lf 3277151) (lf 1515685)))) (node (node (node (lf 1409359877) (lf 368669) (lf 57731273498697) (lf 3391851)) (node (lf 14027071633) (lf 1925325) (lf 7449747505) (lf 16912539772)) (node (lf 6375596055) (lf 122060287959190) (lf 141304224751841) (lf 548918)) (node (lf 26940786647049) (lf 9298154428528259072156) (lf 3391803) (lf 126458065109076))) (node (node (lf 581639) (lf 55530505183301) (lf 66527500509225) (lf 3408249)) (node (lf 10268876933) (lf 13758931085) (lf 8121147495) (lf 136349643374616)) (node (lf 6509830169) (lf 123709622493337) (lf 3383707) (lf 1695802)) (node (lf 15704899755) (lf 1585320401457348640) (lf 3342663) (lf 138553901154406))) (node (node (lf 92919001325701) (lf 8412634141899923931268) (lf 109412288176133265261609002) (lf 3441023)) (node (lf 86871620378758) (lf 6510223433) (lf 141303956185273) (lf 136349911810076)) (node (lf 24741763391493) (lf 14967087323) (lf 3277079) (lf 15033983072)) (node (lf 3288719401) (lf 7181492323) (lf 3539285) (lf 3288719401))) (node (node (lf 1433745) (lf 12101532526851584983048) (lf 139104127590605) (lf 1105987)) (node (lf 7969822190145161560200) (lf 1531274456545771540) (lf 8255135803) (lf 138549740404776)) (node (lf 30239724216359) (lf 139103322218715) (lf 3309863) (lf 138551887888456)) (node (lf 12349374612) (lf 1892455) (lf 3408225) (lf 12349374612)))) (node (node (node (lf 4630683653) (lf 1564846) (lf 7047274537) (lf 3408241)) (node (lf 5570256915) (lf 1925315) (lf 1657385143260479536) (lf 10200989720)) (node (lf 14966579351) (lf 123709622509781) (lf 3195139) (lf 1695798)) (node (lf 10920940892388331913224) (lf 6510338079) (lf 3326269) (lf 125358687682646))) (node (node (lf 1630343) (lf 55531042086981) (lf 136904835915977) (lf 3506553)) (node (lf 14295474325) (lf 663631) (lf 974935) (lf 10469425180)) (node (lf 123705863938201) (lf 136904298930377) (lf 3162383) (lf 15301640250)) (node (lf 90673421184014633310388236) (lf 141302345490653) (lf 3457353) (lf 90673421184014633310388236))) (node (node (lf 6198790635083801870468) (lf 56630687899719) (lf 1941613) (lf 10200743943)) (node (lf 18143619768329) (lf 101553310987325458780586000) (lf 140754200363192) (lf 11274764328)) (node (lf 11611218085) (lf 1810525) (lf 3490073) (lf 15436636262)) (node (lf 3288703017) (lf 59930162274341) (lf 3490135) (lf 3288703017))) (node (node (lf 1695903) (lf 128106595147973) (lf 1067481769849749676) (lf 1695879)) (node (lf 10404368998033204142098) (lf 120960776315076) (lf 1711436586065690716) (lf 13087637548)) (node (lf 56628540203047) (lf 139103053766813) (lf 3457321) (lf 15033172047)) (node (lf 1396180759362191382) (lf 108203214782563847118798886) (lf 3514795) (lf 1396180759362191382))))) (node (node (node (node (lf 548883) (lf 136901614182553) (lf 1071984270166769830) (lf 3457381)) (node (lf 3288473609) (lf 8560262138234951729288) (lf 909359) (lf 15033491552)) (node (lf 51129237020685) (lf 1761367) (lf 140754468831452) (lf 117659287601196)) (node (lf 95668787273862) (lf 139103322218653) (lf 3359031) (lf 16643981391))) (node (node (lf 11074183301) (lf 581699) (lf 7047258153) (lf 3539313)) (node (lf 46731190542357) (lf 7315529805) (lf 974947) (lf 10201194520)) (node (lf 2214830105) (lf 136904298930391) (lf 3293443) (lf 15435874358)) (node (lf 8560118009301034123400) (lf 1008928926708908190) (lf 3473729) (lf 126458870415456))) (node (node (lf 22541666230281) (lf 117111478853765) (lf 128108474212521) (lf 3391869)) (node (lf 30238650343447) (lf 1695943) (lf 2039929) (lf 10469629980)) (node (lf 2885984291) (lf 9150593986187708924056) (lf 3326223) (lf 13423370312)) (node (lf 3288719399) (lf 9445746397716005191840) (lf 3260747) (lf 3288719399))) (node (node (lf 918820095555379332) (lf 7896134315035445444742) (lf 7315693613) (lf 11275395112)) (node (lf 1261025489527668744) (lf 5704933395) (lf 8389615723) (lf 13892911144)) (node (lf 125905424130181) (lf 68725987057749) (lf 3326235) (lf 13893173320)) (node (lf 401425) (lf 13134568226422339960868) (lf 3277149) (lf 401425)))) (node (node (node (lf 1597573) (lf 483357) (lf 1908841) (lf 3457383)) (node (lf 82209907429036952849055752) (lf 1695949) (lf 7449976913) (lf 16643981319)) (node (lf 990879889489035404) (lf 12618104419007622332438) (lf 210014909153374) (lf 136350985551916)) (node (lf 22542605918217) (lf 139103053652125) (lf 3506487) (lf 117661971955796))) (node (node (lf 73735) (lf 1630403) (lf 8121032777) (lf 3539315)) (node (lf 86321931657349) (lf 14832771277) (lf 811091) (lf 123155503644696)) (node (lf 6509830173) (lf 136903762043033) (lf 3449251) (lf 1597498)) (node (lf 58827831861283) (lf 53332690051105) (lf 3178821) (lf 136354743648356))) (node (node (lf 79790579942186610048679940) (lf 125908377182341) (lf 7449976939) (lf 3359103)) (node (lf 47832447049751) (lf 53331750395977) (lf 206716307161192) (lf 123155772080156)) (node (lf 1351717) (lf 6376087635) (lf 3277077) (lf 14362001475)) (node (lf 16040452263) (lf 6913040483) (lf 3391829) (lf 16040452263))) (node (node (lf 9961593105864873607174) (lf 44535120453641) (lf 139104127639781) (lf 1105974)) (node (lf 119309428007049) (lf 46734814781461) (lf 1007707) (lf 125355600674856)) (node (lf 15369281669) (lf 51132995575837) (lf 3162407) (lf 125357748158536)) (node (lf 1515669) (lf 127558718357668) (lf 3318163) (lf 1515669)))) (node (node (node (lf 2483101701) (lf 1024045) (lf 57731273498665) (lf 3457387)) (node (lf 14027202705) (lf 1794255) (lf 7315529777) (lf 85772107743256)) (node (lf 10805829787) (lf 118761685827734) (lf 17249042680) (lf 1597494)) (node (lf 10920688686960707141640) (lf 1826911) (lf 3522875) (lf 136353669906516))) (node (node (lf 1122439) (lf 55531042054213) (lf 136904835916005) (lf 3424633)) (node (lf 117108257235077) (lf 15906611405) (lf 8121147479) (lf 138548666662936)) (node (lf 6509830161) (lf 136903762026697) (lf 3178761) (lf 14227767354)) (node (lf 1417261) (lf 12986944728738600452128) (lf 3375433) (lf 138555109113976))) (node (node (lf 110511187370117) (lf 8412670170696942895236) (lf 16040960235) (lf 3473791)) (node (lf 1253401) (lf 53331750363153) (lf 141303956054201) (lf 138548935098396)) (node (lf 55528357437477) (lf 14832853147) (lf 3375385) (lf 15301640259)) (node (lf 3288719401) (lf 7181459491) (lf 3359063) (lf 3288719401))) (node (node (lf 1302663) (lf 12101532530700077023240) (lf 139104127590573) (lf 1597575)) (node (lf 1269787) (lf 1531270608053633044) (lf 2072701) (lf 11543167020)) (node (lf 56628003282983) (lf 123709890977949) (lf 3375401) (lf 14227767375)) (node (lf 170427993604118) (lf 61029942616103) (lf 3440993) (lf 170427993604118)))) (node (node (node (lf 9463472261) (lf 1564830) (lf 66527500755017) (lf 3441009)) (node (lf 10109185061857406386195) (lf 1925339) (lf 1657385143260282928) (lf 10201022488)) (node (lf 1318945) (lf 119311441764553) (lf 3227907) (lf 14227767350)) (node (lf 6789194545579406164104) (lf 6376087639) (lf 3350935) (lf 126458199326806))) (node (node (lf 1122313) (lf 55531042021381) (lf 136904835915945) (lf 3539321)) (node (lf 14295408773) (lf 647239) (lf 974903) (lf 10469457948)) (node (lf 1008894837821505688) (lf 123709622395033) (lf 3211535) (lf 15435874362)) (node (lf 130303739076749) (lf 141302345474209) (lf 3490121) (lf 130303739076749))) (node (node (lf 7379382255801213173892) (lf 98530627489893313900199942) (lf 7315742821) (lf 10201653272)) (node (lf 18143619751945) (lf 941365585509941392) (lf 140754200232120) (lf 11274838056)) (node (lf 95119098552453) (lf 53332555817045) (lf 3522841) (lf 16643981379)) (node (lf 401453) (lf 13134568226422340206660) (lf 3539287) (lf 401453))) (node (node (lf 1695919) (lf 128107668906183) (lf 1957999) (lf 14227767303)) (node (lf 14631026843) (lf 120960776315028) (lf 141304224653533) (lf 109962706092076)) (node (lf 88858040197222780681601030) (lf 139103322218709) (lf 3522857) (lf 15034081376)) (node (lf 1396180759362191382) (lf 108203214755541699262988326) (lf 3539297) (lf 1396180759362191382))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x148c00545298a52002a457c4c11169229601888a490db003c43647bf898a1efa41bc42f115d096641b82588fcf00bc3f3481d896a20723e0c4c30f810e8e195883a830700cc0c1417f806605fa0c0c03303010906112824085c30b041d14053805e014a028c02f00a1013e017804e84c700d41314261806a098212fc03504bd0b7615e82dc81a300c40684253845a094a02ec03700b9017e01b805e85bf0b1416f4187858a0b8206ac03901a900ee01d8186831300ec0c443a785920e9a128c22d04a10956116825484af08b412b448d859612321d4c2c90751099e117826684d308bc134411b8592046a08cc0390231238e24183cf07f92386132840290170b8c065830c8a87150c03741d184ca1ce20c2c18503a10a36146880b0bd1147628e800a8c5308dc13a452d86ce14b22cbc63b0fa20f9a2c9c5ad0b2d158e32885928a5b14b427e451f8ca218a210fc0fd0016147c2b1421d843e01ec10e48df8ff618ca040c73501011f2e27287c50f9613f246ec4b51031236e21484ce91b30e841cf880c91af0bbc17945698ad201ba136c3b304da0c2a46ac47f081915a629e86410ad1234e241873e8f9319443e4431984ca0c622a1c6190a85234639d839b0e71207e171881f09990bbe25782ef07c50fb60b083ec919f0b8c17a48cd88fe1432465c3550621232625682f2918f12a417a48c585c60c3a461c2d50945230621884ca90bb016442e48bf81860c52040c673010122f60618397062922ee272850e9173071c0fc48b78846132231bc6370c72187a29cc6310a71207e40f82f2916b106c12e82710616175c2db42b9840607d2033c2b900cd17262e4828c9167080c270488d8a32137a432c3cf082e219444683e0916311742824647863e2112296c52d0c8d22be16a84d1104f209c31b48ad8bee0eea455c2e3046e0bdc30383de91530d0c224805b050d227e1b382f488170a24205803f113d229e25682f4914b031c06287d2911708dc44548a38bae15da450c32709bd227e0b8819a913b032c2afc4c503f5156e31c855a8a6714cc2af453f8a7e01ba44dc25d11330f3c1fd45358a6a131406587c8907b10f426d457d907a15f2298c5310af9225e03785cb0c8214f244ac4b705c6133c40f82f48af718e42bd489390060eea3eac19d04421f542bd489185aa04d413c8221111f1f542dd482385aa0eea2e2c5c50519173e411887e8ab315642e7488d8c0615e2445c3cf07bd222611b842507cd221e09a80e0910b0da443f488387c612bc17b4881846e1f9243fc23705f521f611882fa90f7110c26d4879809a039a2e3c34109bd107e25a841f099d05560aa819c8a4b0a3429285c690ef05d40fc48758c7a15762fe855c90e709241f748718faa156a437c4a104e211fc12d840c90db21640b381a507d60fbc159802304a521ae21982d504ed21a613284390811219e018803303f9219620b81790331218e1bc830290c30dfc199830490bf1304241839b09420c2c30d85d78ca2175a42ec1670349216e122843907dd21660b3824f07dd02de05b83008f8b12cc265451389060e6c252444f83ce0b6c2514143897e1f1209fc13f00e6050a043c087010a08821acc44f08a20f7a08dc11b06b20e9a288c2e30619022613a808904e1129628984a50a21215e25984cc8ba318e42e84855897e07ea429c24507d12146241849a909f099418d482b9056128a2e1c5c30519213610687429097146c2814761816621123a6c39b0a1d1a8e32f86a300211a063a6868100211a4634887610021212625b84cc908f0cdc2704845871a0bfa421c16b108311dc1f5452d8a5a18d4266483f8682138a41ec5310c7520ee132831690730f3c20983e2906f08b411782868c0f181c31185d2906b18742514833858a0b1c14448318946173c324861c905f09141f7482d89460f9c415c61d0c071924301452f8a5e18dc266425985120a1c156825890530da44114827877614bc2fb47e585c60bda2d5c4230b551f5e3eb82208b5708843f285aa904b099420445618c8615822c2c6490b09208e1dd87ff8ffe173a410c4770a0116063218580903f1f3431a481d8826132a271c51509c5206e1a183390f2d206620c84ca902f1a043bc80808c0b18e4302472f8e5e19cc008481586860cb43d048138ff617ca408c7d90aed203e19084de8b0f161c3288556901b01bc146853f1017190c2e14393853e0e4a404c38105fd201e1c68502900b0dfc17f48038b5217ee2fe85fa90030cec27047ff8c9217d23f4c7fb0c35193e3f4864e8c1b18e430645918a6616423fec369025e0ed23fdc6510c9d1fe60f182208fef183431c86548feb18e431b4119823203523f9c48309391fc61cd83b48fdf19542c5c6390b151fb632a85db8c72176a3f5c13504411fa632885a08ab319242ac46298c5212c23f3c06f00a614f432085368a8f16d4295c06f0a56151a3f2c4cf0a6618fa3f1c6490c8d1f8619d84de8fbf1f6431947dd84061372304c6510c111f6e2d087d98ca2161a3ebc6370fab18e42d247d3801601bc28e86430a7d1486005851f8a42147a3e8c6230c0d1f3e29985aa8f9b19242e747cb8c8e192431a47c98b0e07ea3e3c7310e7a1cdc11b82f2853b0a7400847c582f207e23e1c4c501960c3a3e0c17d090a0ff23dfc0cf03f51ef612282fc8f771d043dcc20d0e1d) (ReplayFast.packedGroup 6 0x1e1249dc00f0c1d24e6018802f01c524de12d893588fe100a499c5a112631fec25248e589062392497c4770a0916e630185b88817102c281492d82ae0f82495c135024e1b3a494c20d0ded249e38e800f0c3122d60f18135116a0882205c14708161c4a2abc2e3110e0c342eb855691cb0b5425086270c3e189429988e48817051c20549258bf61892491c0a706d20bd2205c40b0d392486278874c923f10dc1f5491d89e2240a473c4430656138245ac5a90bf616942dd855b11cd102e0f185150e4604d427882210b4216942d385a90ff6156c2bd85bb0bc217ec48188b50e4e1c64205848d8e9a1c82205c43d0656099448c8725084e22c420541cf880610240e7848c88171274251847f059a102a48dc171081124661328869122f100c0e7803a922b142c3f6830a905b077423382d51059244e294891186be0d942e4490f859a0f22167c2d7059e23da486c4810b85242e2a585e10946128422e847f07d2100c118890984b609c23a6c4bd0e99241e1958905887a1382481c4bb09061432480c5270b66098243dc32b10f523fe2dd865491fb003c39748fb801e1a422c1c06f0a86160c2b281b111f303f410548f787320e7440648f5808e04cc07348f3809a10cc0ce48f181ce038402388a491db003c2f248eb85ce0bd2361c50f06a203f2120c4bf02ea121c0fc87ef0a19051e0a387410f72051c3db874104121b0c12081f5021e06fc282424181761a420a3c1470e860904463c20d0e211d6623388888d1310f42d7c32b09b5165602681e308662242120c2410517083c36b4241848218820a3c7590d12051c39b869f0a06145439d8135097e078c4634147828e090435141478a06051c120c065047302ec08741478a2a051c2698011026a078c11085a10fb2004409a81e304421a0444e8143097e13c40fc81710b4216942d487fb0ab616ec2fd850d08fe22d411c832b080a1e7a11cc4050ee1051e28a81b7047216242c6858f0fb2162c2ca87cd0a62152c2ee85a10caa23ac25f84f10a1a143c3aa82c309e212fc342875303c6121c24184810442048c098853d00de150c29585af0b0617b42da814705c2172417180cb061e0984026843304660b4413c414785160d2c1a8820b0362000c0b98147032e066402680df084e090417d48eb8eaa1e4211cc143113a145425f84f110aa07e443380c3018e05d447588ed0eaa12fc0fc817510aa031c061886709e2050c44e87530efa1e6c3d383a303c61db4110804d086604c406c87170a86199c11c85ed04ea16dc2dc87fb0f9a143c17d834b05c123b62d085a70ff61784286850f072e23b41cc85050586117423b81e309020c543a7879d084e128c22788ef85a62032476c515062a1e6a475c7910f1e1e5409a81e3074608843b485a10b4a01343fd85bb0a1e21ac474c39704b60c4a344c8e90d7e1cdc34f81270a0614540f182210b42168c2d285a90fb21f342ad85fb0d1123a634685030a2a1a1c10786cf026a078c11085a10b4a16a43ec855b0b7617ec44e814310aa22d436686d301860e8c36247598eb21be439b869f03b6140c28a873b026a12fc46347598eb21d96106869a8eb3140c28a87590b4216942d487d90ab616ec2fd8765041a1bfc3a3870911cf04d445a48e58b7617ec45a48c7844216842d285a90fb2156c2dd85fb02861cfc45a87310c8322740fd86410e7122d6026843305aa21e4456c27910170bc41dd47658286227442a80c3041a1c1c1d1870c8ebb11742514759841a1c243aac1350ff11d4639b8747841a1c1238bc4bf0dfb215433a81f88dc3083c3a146c3841e1b5234ac69f0d1b083c34b4689814e039c0708041008e1a241b483bb05f60af41128675118e07e2344c7530efa19d431c4687841e1b2a33ec04d10d519de10786b88ceb05d40b988a48cd7156c4564667857e151c13146438c86198e35d8651841a1afa324c3ef07d60acc1294643841e085437c464181860e8a31cc4bf03f118c63d2842b0dd918be37286df0fa518b629585f08c5708b41814623898a202a008c6870021188634a86208c3319bc30c46178d06185a30ac68d0c29183e331860e8bfb1a242fe45ef8cce17ba2f2c66b0bc9167e33c859e854319f4150422f807a08ba111c6750445099e163826684d30b1c1344263857e098a130c2bf04c1097e15f825e84c7089c1314261844e098212fc22704bd0a8633b82a0801f003c15040118eaa0042310c7650021186638b80108c2f1d4400846158eba0042307c6c3002117f63ac80108bdf1b8400845e58dfa00422cfc74700210a6e14d8010845f08bc008422384460042148c291002108b611680108a53167c294459d8b3e16722b3c59f0acd14ee2cf853a80df17bc037400b8bde002a291c6190a4515ce31885728aa718c42a945b38c6216ca2e1c6430b851476321851c8b5b190c2f245998c8616622a6c6430a9914f6320853c8adf19042b7457f8b5a15fa2a4c6390a9116ee31c85ba8a8b19242a245418c9215022cac6490b29027e2fe809e811f17f404745dd8bfa17722dfc5fd0b7d115631184548bc3188c31045bd8c46183a2a5c6230b790d4e3288352896318bc25845498c5a12c22a2c62b0961115630b84548a83185422a43538bc20d4a04fc54b013d023e2a4808e80df1514037453d8a7a01ba293c54100dd002e293800a8a47)) (q (ReplayFast.packedGroup 6 0x13a2302c92109f31fbc44e44e986ce0b5427e82790b76192a273c5d10c0a0f9c1ef814f095e07d405082f687c3050c3f7891c879310c44cf801f042e1be434f873709a218ec2f086350c061f34399872d0ce2131c0f1887d09460f2425684f909ce13a417a82f30142028c05482a3132a172439e83e10a510f264cf873709a218ec2f081e309460b3431a87e30c661fec463801f09fa0d9c39d83c9072e12cc28749ad91be143a4d5c111022a0ed24d4c0bb0d01269e1e98544934b0b9c2a249a3839607240cc48f987a20f7a229c45311f1268606381fa933f084400f499d8b8a0f4c290495792ae20324cdc0c701c1259e05389670d7d21f643e899988c61cf243ec2170df205ac4c280a110f9259e4b3872f00ca043a4cbc96703e9220e30187cd047e0564441499582d62612463c8c7003d264e240850c93231b3c4c0c0bb0021053628f814d04150db61b6846909f925c615e82c1076525be114822505e525b6433866c87c30f4c1f0487d88ba13ec43e83f0918f131c27b8516912f10e41f54869927225d4406401f813a1b7400f86f510d2103c21186ef10862552434c8690a061bd2434c6e90d3221a405080a70d7223fc4aa486989a218d43e6863f0a661f3c31987fb0cca1b9426384b309e2256444b820f0a36143c1d585e3010e25ba04ec01f08620272177c1f9113a05c443487a282ab01040aa415182a205cc0cc409d803e027417787988b9704c429342ef8d6e1d0c4c084d10c7e18d430187cf0c661fec3c587630d26172c05180a9118e1ec4259895912d60bba463c0a1098e26140b588c68b971adc3a1820f1302134431a87cd0c7e14cc31987fb0f161a4c4b884b309e225644b685ca931b01040ac819c92db04d43eb494980ca00b249fc19d028a066a44bc63f0a6618cc3fd84b312d9172e2f1850e85df14ac293852107a6054c17783e309e613d411e85c88307060c0cd41479292051c23285c28b03119422f83dd0b9214a417380a305ed0b7644b82dc837f1e340078620813b007c0df86ab013a140a0d8c3970a1d027621887370a0a02743c984770e8d02763a3845d0eee1d2c33f81b7013903e63bc893e813b12cc26586330ff6256431d85e10c6a180c31f857f0f9e175c2b187d909e2131c0f1891d0a3616ac4b5850f0946251c1d581230a7a172c04e88f307ce0a8c16e409d8a8617b429f85810a4e15cc2d984f102b2054c38b8521030606c40cd820b009a037407c809d04c20c3c17041bf837e140a486c4b70a2106fe00f81bf1219036e0b981fd01b6066a1f0c15307c1259e05d872e921b1a7c42b863f0afe1f3c263890d014226140a7843103c62632486c8570c7e14cc4b8863b0bc218d43e686330ff61ccc3968671098e10c40f1851b07561f5c0918127116212cc251849d12fe1204243853f0bc6170c2f5c4ef0a1d06fe00f8967037d179e251890d05b614fa0dfc4f109661a9c32e86a1098e10c40f1851b09960eac31987fb123a14344ac8481041e1a5c2f380a1037d179e25984cb0c7e1f3c10784f10c661fec11089630a1e18d43e6857f0fb20d2c2f385e3131e0b8404382e70bd606740cd85530ae605140c180d110a9263e1a582f50a4b25e429241bf8a0a261408781bf0ec9262e05d86a292cf007c4b384b3099a18fc2bf898a931b067406f8220931710c405084c703c626143eb814f01be06724c4c35f0769261e018802f01c9261610481f492cf259c00f4983857a0b0c250498182461f5a4bfc2a505460bea3ebc43103c61f5c26841d783ae128425181cb07ba06624bec2bd05820ee24bdc2d306ca0eca4b3c4b309e21334319863f0c6a1fec3e785330f9a24e44b689750a1e14344b5834b12cd25e617a82a905ed179e4ba82e30fca0bd415485258a4a179c1b845e3869614f42a185e30bda0b8417187e505ea0aa41b84967896613c44b3497786960b824bac229044a0bda48cc439123125ce2ae80e692e3011c4b7c13101cd17a62f482e092db13c44b1896501c125ae0f08131044125a6091811501c1259e4b084c712ba10c44ac84810a7e150c2e185ed05c2225415487e486970b941a582f492bb0eac28d4133826625721a9c2e506be0e641a9496589e2045428749638226143a4b0c2c30582142a4afc2290456147a4aec04703ca0b6c047495b89e20e7428742ef82a60f4c177851e921b128c24e82d3121925662788957890e14320a3c94907ce08f42e1401f828e1b7437486f50de61b6c00f850292ab083436c440b8dce102a00fc5150dda083c35c8955041a135c26a86d9125e1bbc47f80a1003d23fe08780650bdd007e34c820f0d7213c425f855704721bac061801f0dc60b5411b8425062e0c5412d839704e223fc28748d588fe101200fc4bf003e12bc18b883b04b61bc4208891d0906195c2de83fa847321542c38886803f13c425f801f0de20f3c48e805d8a92195200fc4bf04ca007c11882f70b9a1f643fd81f90a1a05c446a401f850e0a0c049805d003e08e24aac6b9041a1b642f78953817625460b481f48aaf12fc065839b0aad102e00785ee828f051c205872a929f0b542e74905867a2412205c14708161ca24a6c3b912971254252494988be0f441f049478902117c24e4945897a1e8203dc07b00e607aa4a1c7e90939250623785048817051c205871e927f003c340493d881a) (q (ReplayFast.packedGroup 6 0x58448f48d383b20882456c54b0bc209c425081d90ccd224616a839d0736120c24384810cce23dc1b282330776272c138462785aa04d40f380490c4a1284241873f044222442d3823712161cf2312c6270c3e189429985bb0bf622b407348af86ba22c23e0c4831206129427688f68b831704389460d89de20322f5c137044117064e784e1081e1cec25f860d07ea10dc21e843f0dba078c2e0865b0b2222ba2e0c1e30e761cc416a873d097e19c439687330f82121c24085c10b1a1f642f085a1094608842328125026e23dc2f5880c8b8312040f182d5097e19c4396873311a6143c3a6839d07321704457c8af10d7030c0fd45c185aa12fc2e08627094611944ab85c5009616cc131886a91a7120424381e3097e19c439687330a1213bc0fd80c3115e17fc31383b90946049409b8465101922be3e787eb04421a7c08f812f01e602c435f47c18e761cc416a84bf0942129430d839711a219ae3ec8613917e07ea306c4bf09c2103c39f848311de183422486dd02f219ac1fe460d8e7e120c25f89cf09c2103c39d86730e6209a4469860d115e1f02306c483097e184c30685910caa12941cb81fb01860c4a3e0c7370e620b544778483097e103c338872d0e661f041fe817102f21b74222873d046e265c48184a5095a13b41cb8313018607ec2c4858d0fb21f342a585a10f8e09e41b2808711ed265e32986590cae180c2df85e107c609e4250814f007e074c0cf48ef89560f3c481873d0cb611142c881430db9234e241873b0e722344289825d0cb2195c2ee85bd061612bc1fd48af897e0c5c4cf80c3072e1294451c65b0b2207ea42fc37905fd1f7616d88ee8c9f0c34256874c8c23193c3f541dd8056094a094c9cf0e76077436e88a30e620b543ee89bd09ba137c39f84450e7a04a434f87e1065e1cdc39c823705c6217c457412983ba1b743ee84dd088a1cf445187310c22077c37c89cf0e7605744cb89c50d7e04a439b485f939e0e6c39d47dd83ba080c36e461191461cc40ee86dd040626f439f841b139e1cec16a87dd088a1cf4308869f026a234c250861d0c4a180c2fd83b911a2203c39b885f1115234e0ee86dd0406234a308c1dd0dba080c4de873f09be228c398841b139e1cec16a861091a7234c4dec43f09b9200e40182209147077436e84490fb9221e110864f0a251f0e16a8433094111f6233849c83bb1c4c4e7873b08fa1cdc4e2850108ba077439e89c70b5f0de428141dd8df2078c213815703ba1cfc2ac873105aa128c313857f13921a7c10287e08ab30cdc41e447d8e26273c39d850113d61cc423e86bf025e1f0c23b873d0ab210f439f83cf137915662d7873905c6228c34f80cb014e248c2ac888691470d0c26d47c38c8611f64f587310a02279439e87c308fa1cd4281847b13b911f628089eb0e621cf43e1847d056f0adc28147c3884e1c4c0f1845708e61be40ab81dd0e7e10f434484db0806101439c834304b605c4171869f0332228c3e149eb8a0211740f189cf0e760b54219892509461afc30e89e50f9a180c39e89b313d30d7428149e78f9a0bd242fc45d0a0118463f0832f0e6e1ce4171885e8b9f0fec308860d0bba195418584ad0a1504a616a80a702520da42e749e58a060df44e3850093c71cdc4f0c33b0d3d277e17182f506161f342ec49dd86fa23f24edc3870a05273e4e789db0e6a0e0c1c3837511fa11cc32149db8a2a1402492c36905aa04bc49249c58a02140c23989c493b304d40f1804d01ce275e2ad85a5044126d628a89b4938b1cd41bc89c493ab059415c489f84ba227a4e9c1430fb71f6c11049bd883a078c24189bc91cb10740f1813511c9217e12e885e8b8f08142e349d186fe273e28a8502939b058c39749258776249425149cb8a9617e24e4c1e311e5271e39a846f08ea23f24e1c9c3060127161c488fc9387093c11644eb8e2613ac395464584221912459c449116527062f085a6937f1f640fc499f86420c42303c237085a21fc30383e6915722744cf86228fcb13c43a144c1846e0f3c260825d11561f942e685d30c12152c1fd848f04e126f625d817904420ff42de85a693771f640a149b984be26de2d985c48b03054c2c0496787fa0fec0bb854704bd23c62de858c90cb0bf417f802904a907760ab81dd08ce219244fc4c30842227c2578143133e0c2a44fc4c302f220c61ff866b8c2619362c8814287b30f6434f45d58fd2126a1ecc3d90e76078c207864509aa136438983c7079a0b3427485770c36128c231873d088610dc398873f009a05e40cd44e9872e1fec27284bf0a1d0f6639b8367026a085c37c83d90e7a110c398896705aa19ac43c43d98e6e1c4c10b86f906ce078c20783d908c613a425584ad0baa1cfc21e87310f8e0b5441845d588c604d40f187330e5a21940ac815312ce227c2e685d50c1214cc3e088f08c8b085c10c86f90d7e265c0b4872e89d3103c27486450e6210f439f4645879e118c10b86f9026a0d9c0f187330e5a13f438986450c9a2194304853302b2054c3e0896711e1142e25e839b0a1524de25e85d70ff60c2c49b850a922f245c20449b5864e136a071c2f70ab2038a4d9c237085a0f7c25782f29363029c4d7c12710f1267e2ee858e932b1fa425048c783ea21f60b5816f0bc9192e35e80bb0c311146228851e89d3118c213804d046e) (ReplayFast.packedGroup 6 0xf66329860307bd09be05180a90a39038e137873f03c603ec3a184370e7a118c3fb843d0e62013420787130e5a1ccc274819b131a038c2d185a50b4e1f34301855b0bc2128c16a82d90e7619d41ec87370666187c1f6c2190d7d0f6607d874308c61fdc02680d705d626cc072835d023e0f62071c7f704de1cfc21e8731009a103c38981e309d2066c0ba84370e7a263449f80fb0e8619c4396873312d608843f586750c8a0864091873b09b21afc29f83ed0a3a187c39b80a305ce038a30fc0bd101113a6137873f03c603ec3a184370e7a118c20787f70e2615dc2bd85a50c3e08843f584a30c8a047c39d82cd09aa136427483ca84df1c4c0bc840f0fee078c1378731009a066c4dd857684df110c39e83cf01f61d0c23181e30e2605e4261840f0fee050c4e985890b1a04d430185310b7a178439d819b07fe09bc25145b987be16e4138480b888a13823fbc69f040a1fda305c60b0f9a0bca3ffc46307cd1fde07d86450e8519ce21b84e08b83120c2e0464f888a1372320c231060506d624384811019057e0af8065038a070422c81b48c4f1fec481462593ce17d230dc32b089213822e0c9030fee10022d9c5fb04da0bca285c4110976120c44c449f8822238a24dc9030a1a24d439f4285897a120c44d426f84b600fc20782cd04de1cc4221833d0e7a0a1411883de87db08c411b8737066602f41c0830484a7094c23a82b10a0904a616a83b881f7273c39d812901f6135c1f68203040a1b7434f88b50b2a1cdc11889d901420c02249c3170622047406a446188f614121fdc4a50fd21f0a1f6c73101f6273c39d8203040a1b7434f871303c604d425f82210b421f640a186410e7d0fa645e81fa84e7240c25583fa84c712543ee84ed0a1907762d285f70c3e195411084a50e9a049409b8487090213bc40685e70fba0aac1d941a98b1e162c2ee86550c9d059e48f81dd07d103ee4e7873b0b8203ec0d4826302ce0e7409282730772126431385a1044109ce2f985ff0ff61f3c25284930441098e07d85c1139e1cec169826311a20cbc19583210d3e1cc439b8135084a106c21983650e7a1cfc36e83bb04e617fc37c82e98f9e077c1104263939e1cec16985c104c625ec1dc8737026a2782131c0fb0252170426986730be61f64131873706420cdc398826708361cfc24d840884c717cc3fd85d70b82273c39d82630e720b8c2a3873106860fb434f426386561cc42a384a9095a143a0d4c0fb0252170426989cf0e760d241cc81a905d217cc2fa82630f9a1ce419583210e621cdc212835f05ca1cf417989c704620fa2174c3b9076604d41af89e284c70ba41cc84ef0ff6142c24189370e7d06a61cc82d50c4e1cc42f98343066e1a7c39b81351311059e2e089cf0e76059c398834306560cdc34f873911a21cdc25e82e30352120c13184ed07aa01742854263826a19c4396873304c60fb6311871283531cc419b873706561ce417183430d3e04d4338872d0e6606a42e285b304c21894131c5df0bae1f3c2f988d30fba0ee20d4c4bd09da120428589150cb6196413087cf0bf616cc46983b905b6149a0b3c0fb0b82273c39d82d5084a106c219873d0e7e1b740b384ed090206a413986f903be127c30d87fb0a161ce4197869f026a098a139c47711dd098e11089c1093d06a622e8461123e058437c41678e7e1cf439d82d50ce21cb439985c50b8616cc0d488d107360cbc19082630d3e1cdc09a827311ee121c0ec88d302ce169a139c13505aa079c02482210b4a16a42ad85bb0bf6039c4058272835319c439981a90a7e04dc0f38803077106a639e848703b2129432b81678bc2127c22e8165123d03ee09485c109a6273c39d86710e5a1ccc0b383ed024a04d409781370d3e0d0c197833b0e621ce439b82d505c6151c2a485270a7e14e42b081a901f6170a2a4c48703b22654252454786ca08cc4bd83538ffe0bca07dc4bd09de0d7c1d985f30bae0d4c288809b01f506a617182d509da120428586530cb2195c3e685bf0bc212840d481e304f20bdc00a804e87db0fb416a82db05a61cc41a1832b066e1a7c39c87370c4e16842f988d3076a0d7c2a485470bb619544a582208a8f1cc41958739097a0cdc39b83430d3e19c439986250a22098406485468a930b8c25e86710e5a1ccc28986590caa177428880c9101a13b41ea85488c4f0b54398832b0e7212f419b873706861a7c16d86710e66175c3fd86250a220324313851304c11836276860c8c4f16d4295848709490fb61dc85f30fb20fb423f84830e7e126c202462586560cdc39c8737097a17e6171830a893705c431c871287db0ee449885f2835312840f186dd046208dc1f6873c82cf04a42e084d3139e1cec338872d0e662344197832b06421a7c3988737026a0b543138891035208c411b873d07d20fbc22e849b0c4a013436e81670e5d0fb6250849b03be11741f686f883531ccc3968671139e1cec09485c111a20cac39883210e6e0cbc34f813509a6189c44882d507320e7445688e50dba17e42a587d10bc209e4250803f03a6077c0ec81a90df214fc0a78161028e1cf22fcc2d5026a19c439687330b4e17e432b88d307760d943e048ad8e661cb4338889105aa0e741cd873f115a169c2fc83bb06ca234c33388f704e216ec30f84a10936078c0ef845d08be1b7437c873d11df)))) (q (q (ReplayFast.packedGroup 6 0x1e1421f8402932f265c31947358682137e28a84de85331cd431987fb0fb20b1c165871d03f205c4206829893bb146c280456d8a36201a00bc0170fcd002e005856d02b51b9e03f86e69393108c4b54299923a1e1214bc0bb00ca043203fc07f051f0a5c14c828f042223f2486c14f04620f9a03fc71d00fe1e243c68431097224344ee877f00fe1e2425c81e308621d2433d82bb09961fd44f8493d825e1f5a486c1e3058a0b244ff863f0f9e088408f890d0ef20dfc1e2833506620c743548767127a1dea486c9ff0c661f640f1863f0f9e088408f863b0bc2175c16282c905d627bc1e289e50ef6280419f8767116201fc3c481e308621d2433d82bb0946127404582d1090e120446c864d121a13bc4e44a01823e01fc3c483c983160f224f2c07f0f1212e44f249ef80fe1e24218829705320a3c1ae83870fa6040c09388950d5227bc3bd49ff80fe1e2425c88c093e327940ee877a80ff131c38e807f0f0a0f843a0407f83160b1c03f82cb13e127f626389fb84221d024fcc0b503e927de4f987ea93eb08844f9c5350b4124f60c582c700fe0b2c38e803b128624f24f8c03b081927064e084a093df0b1c16482cb06520c4c06181f702e205e449e49ed826e14aa4f5c17b0a39279616382c903f6030c18d4597846e165c26749e386fe0f0a4f0c603111520ce02d883283fb03140fe49dd8fbe132a4ecc51513b520ae21282d510551fce23381df0fe5273e19e83270121272e05881f49393044440649c78dd21e4c2158796938b129c0fc49b990aa22f428749b3813209ea4d6c1e30dd926a6272874c933b262c21286ee910f078c44349978ff6144a4cac6ed0dc61bac25786f0891b1234391498f931e109c20e87ac931f1bbc20886f09317109c219876e92f70cbc1a180908727080c4de42b7856e140214ac295072524c6054888291d7028c475457d886213442be88f2903f08dc40f464b8c9607d22b4c24f06050dae1b5812f0736204a09cc5690271161e2c381fa91ef21343884831879e12fc0bc8417106107fe072858703fd098e15e8262905b25d447b481f82ae20b2133c22704cd12de25b881e8c9f080c32741dd873607722f1c2c10bc523de160898e85df12fc17741d7884e075a416c4331059017625e805c859f0b041674257897a24c2129c25304ad06d616181b48fbb0af43ee427b806609ea46cc2c111b121b616088f684cf0b0413344c18822130204ec18b013918be332862e839f073c436428588220a124b5c4b90995222e20a888a8ccf00d43334957817a26a2476c0b113151c0e38188ec91fb1cd447e48fb8f1223ea134c03d04d11d060718740896322742c884b0929711cc280487190e203824a1c1790842074242ec2ad05bd17561cd88aa88af1754252426787360e644dc41cf888e21720d2c46f0a01059e20181cf052a115c0b34091807a099a02fc09100be069249dc5fb025112be20d8483095d0b5e16b8137077524de16b83b892630e6c3a684ad0615246e36880bb0bf9130605384c0922b0c0417f82b104a905fe0a4817e921712ec245850c8c4b04bc1b4862489c70cf427148f18572058c35148ef817623960b182b880bb13c402e8920912308b417e46258c4a0ed21f9c47707e5127e25d849e8fef101413f840c83430c744024091834202440d247d38d9224ea1a9c3530765173e21f84e0895f097425e839b0b9e12ac25789148c9b12cc4d688568bb30c741bf886485ef0bdc25783de86c30d841cc83b489f30b541d944db87a22672084c10302120eea24dc1990afa133a235c9c50df10fb607184d10e810ef60718741077a108c39e43bd81c61d041de84310db90ef60b2872f01c61d04207842f07de092439840fb86420bfa071c0e30dba03ec3a1830f8406191213dc17502e61f4a0e8c4c3019609740e8830f095e07f447883fe83a3130c2ef859103f9038e07187370936096c23587310fee1c4c07d87430ce21cb439981d102861cfc1328739097e139406588c503fe177c2ec85db02ea1f3c3f1865512d60db428688bb090223620e8c713097e03ec3a184e501c61cdc24d846b0e621fdc338872d0e6616243ec858b0fc6168432a836d12d6143445d89030902121c39f88d903a1038e38987f707da1ce407d874308d61cc424d833701c60ef446881e3113a1f642d082210432047c35f8381017a0f1413d830487db1c4c25f80fb0e861394071849b08d61cc419b82650e7e0c540618890877b1c4c25f80fb0e86139424d846b0e621fdc287865b0b22227439c82650c9a1cfa071c397093611ac398833701c6136c07d87430c9a1cfc132873909f20ef417f80bd07d9193638984c301f61d0c272850f0c9a196a451c3970621126e38984bf01f61d0c272849b0e7211ac398832b06220c5c1cb80c31146143a24dc7130fee032c26280e301f61d0c27288910e7e126c48d81fe893703ec3a184e501c61c4c262858b0caa126a448c1791122240a27cc0fb0e86139438987f70e7613e43a648e38b222272235c1e308d5235609a874d01ca22b6299865a9027143c40983b491370c84249489986aa0e9a235c43308d522463f781fe9013130c065825d118911ae3fb804d01c61c4c25f846b033626fc2bb446b8e2612fc07d874309ca05c40bc873f10121174231846b0e7a1be40b5891e90132354274c9430a19) (ReplayFast.packedGroup 6 0x207c39e418d8542215c31e85bf0c7e1f3c31987d913661bfc37b86f903f22904278818f031a193451f827882a307b407780ed01d60544196843910e6185a0a8c1510e6e1a0410687050e0326f4085415182a226f4085849b8e5e0844310415182a20e46398820d0dfd054642b86330fb225b431f857f0f9e10d424d81db041a085c11087130e661cbc3a18125026e07e40a88013109605d41ae8390893718cc3ec896d0c7a17ec3fd86f70e02179437c81f90026084443b895b02e61c44425835d05ae0e46521853e80a308fc1f140158856088424d819d024a04dc0ba85270a72014400a888286af08dc138827507620eb4110819511ad042e032810f021600b41ab8390948718d43e6896f0c661f6428e82e703f6026417a4a418542134431a86030c7e15fc3e786330ff61c2c33487010df61bfc4d98a3b07c612ac32649b38e1608dc37f49718c7a17ec4b886330fb20ed40fc81fb024a04dc4d948f791ee084410b86f8947f0ec41104a3b873a0e6411b860307c6235c25583d106ca0ebc28685c30442268c0f0853e8493092451d87b30d161d6c3c186f1099a28f63fa8a14947709244ee890b0e521d040a187ef124127761cd86db0dd21bcc42b86330fb2175c3fd842183f217e41fc84a4849303a412487b30f3e0cb4134831b0e7e0e5c278864c84930924210832d102a1c8420f86ea88431c643718773083f107c42b424981d203b4075826b04920d12205c84b071e0df44ee840a849309ac1348248883f26ec319424984921bcc20f863306361b743fd8a2684931084124831b0c66046c26483ed02161a4410680650e1d09263ec87fb02860c6c513871282db24540158300815f09240b680ae9473152c31d4a37841e1cea51ac39b0f3d28ce23f84a484db144c171826d096d1c7621c871c946320fc42484cb0ed6103c215871d0f3928be10c86d4945b1d0410887b691a3133431987fb11a227ba515c92111be1342514c1a90d95289e1cb8a1c93130e644c44a25873622ea511c163002128860b18680943f058c30b499789061292485c997099906c625681b106351226286890b091221b2284c4ab0a120ff249dc93b0cb12876278850e93e3215c46f89f094371e8c10c86cc94331b5419d86ca84530e5c18d4227844e08a43a7839b061504ee09d810a810b021409c4a1784ba1b1250ac1e308620772509c42b099128460b48010941f08643d54a0d8c1e282e107872e9413084439d48d1917608444684a0782d21c1a502c16f0c4124de3198856825b04b449b4a0386be170a2fcc39b0bf1240615f890094031fec2eb822704ae1d3a4ffc63d0bf618cc3fd85d707361d3412b84b7076613b42778261054626da4f8c6cd12421afa442c3690f9a221446b80a50156054c29041d58a4e075411049ef8f4624843a149e58a36141a46bc2370c061f3446b887e93bb11bc4ee49e3824a0ed24cec0b50d2124963d4851b03c610cc492845d043214043db436b8f3213941b547ed8e0e207c3ce4511873624843f685108b670b8c32986590f9a17742d94167881e059c4ce4251821e00b41c78250937b146c410494988e62772474c1630d21238e05e8844915b12f43c74853897a1daa420c00f0d4520fe21a84d0816f093c05b48338cce09da1c8c2b107212096127816d07e1202625f872a900312f43cd47d1897a1e8a057c0af129105860b088408f8702bc348407d8a6217840cc807d09391ef60f187c28f1b12ec25f87268f1312fc25e87208f0b12fc34e478189c210fc22482688eff1104412477b818623a23bcc37d071e23ea3b3c3890dcd1d2621784230edd1c76122885310c611bc23a800f0c2d1b9e0078010854310d4215876e8497093c12582a104591b2601c803d062d1aa63c883870d9519ee281847301f30df407c407d829e11741f5400f80fa003a311c10b021e0d5c07f460b8232046c18a45df872e04a2289c51b13d1137617e802905fd069e1bc838911f5025e3e883de8127024c04b81a6893311d42824455863e1ef2165c50307060dd44a588fa8593276436542c7886e059a159c2b30a0d0b163db87ab064e1e8a152c3b5054a0ee214cc32b06310a3e3cc86d707160dec0df41a9871a0de41c487d280fb01f425f871c80fb01f43c48299099901fe21784d080fb0a3c3c682c5059201fc3bf851500fa1de419989e280fb0a3c3c6807f0efe145437381a9137a01f43c241a984061b9a03ec07d00fe1dfc0d4828f0f1a145426e42bb9012238c2ef41a983521aa4147878d0a2a1b9c22284490f021d9c26089db0d9106a6147878d0a2a1b9c16282c9040e0d043bd883f137a0f0c3b384450f0a0d741bf825d0f021de4285823705c6182a03fc6e7058e0b2c03f89e482ff10fc103880081930e6c0d4407f80fa1b9c16382c5095e1d9c224877b0d5204d403f8779066e0a2401f871d01960394456851280ff01f425787670ef61aa409a8483073601fc3a4867b05760b8c31185131066196c32c865708ba1f3c2ee85fb0b7a0884469830d07720ed4046849901920d7c29387dd0ae613b41ea845502fe0ff2419c07d095e1d9c3bd86a9026a0e6c147878d0a2619642fd83b506ba1412311c39b0c461fb4289477b8dce11241a1883280fb0b1c164877b00fa2706197831080fb01f43bd40d59382088203ec2c700fa0b2406a831a93cb)) (q (ReplayFast.packedGroup 6 0x17407481ed83da1ae21b5c813065b13c407141ed841e1b72074c05d01d2131c1978343065a07b41f3836b0f1d0f9e097821907ce1e8a0f6ca190dae1b340f686c4865b139c1964625825e1fe2273c20f01c50f9e1b4839b076a17fc1a2c7cf0ff10cb64bd8343065e131c35e8a190cc21b1c36086cd0d8a0e6c171889f0da60afc368842d046e08140f182d503ba0d4c45784e685af04944f640e980ba03a416b8a2f0f6d0b5e49e88570c7a17ec31a87e30c661fec33086c10d961b5c2728367144a22ec2868a1b07320e7419681d58d8a0b5c2a740e980ba075407487870ebe1e5c36a812f068a1e841cd82e30ffa17cc2ff87d90f9e18943df8221015607844b8434580ba03a436a8797065a24943b940e980ba0f9c183834504d603a449e86ca87cf01741f3893d0d99219e464850c87cf24f41f345b3806200cc0fb43e7865a035c32883e70d75115e05a860e87cf1b1421a86cb0d8219842668635137a0f9c36841d58e5219b438a871b0e3e1af442b812f06d218fc31a863d0f9e17ec3fe839d07361c841968719086a0b5c0ea88850e4a08544de86f680bb017422b84ae80bb017419d832308ae16cc33dc6f30dd61bd41cd87f68b670cec19185b30cf6134c516467b864618563d182110e7116ce19c832306761ca43908719086a28ac389451182d21862269c8670736215c32686330fea1394500878b1429115e02e833b0ad90956012825480fb28440fa405d80ba01f40c6c0b102cf07d439d8011041a05a4384405d831a25ec1a1832f00ba265437186e90dd607b437a82c70dde08dc0b382d507360b8c1a9835d0a0a117422b847f0806025e269850280bb063403e897b06860cbc4398097016201743cc82170e0a07d40b4868080bb0174322877480bb18541cd81ed113e1ed415f87b103da1e2c349876305c60e6c07189ef0c42144402e85b3002603341e983d11225185632287a2857f10dc48b409790e625ec1a1832f0202035c05881f501c61fb433d88671242196c32c86570b2216fc2ee85e1041a18e40a182270bf2231c0b882bf012e277c3b74097812e05a44c585fd0c2a08dc0f182d510dd025e386870b122e10b404b47ed83ea1e3c3b5861702de05a43f6486780620324433409789a6025a439c1010c96094630c80e302d224a20c6c18d04a220e637a840b84221b72128c18d10e61b8c37986e910ae18d430186330ff61f6436d86df0dca01f405881f5029e102c3778429046e20e412848738de61ba4135832d0dd627740a8418d80fa02c40c6887303e921fe061855e90e71a443a081690f71206e40f870e831b02c40c6867a8fef1394326418d831a0cb413580b101d207d439c8617041a281a0c6c0b1068a063433dc1f50e6e1a0410681690e090636058818d0cf51dde50281f4831b215c31987d903ea07ec06189b302de05a4439818c8cf707d430c871302de05a4106818c8bd719fc3a587770f1e1e5c51e88568aa7212c4a48778800318f42fd80008a9f13941b681b487cf144c08ac2370f9a235c43f82f302a6056417385230a9e02b2075c2a305e503a6485815080030b5c4d5853f0a4e290c2a9800101a101f610280d701d61c8c074811500f90aae11e84b705560f9a2e9c4cd089726fc31941158e461bb408a87a88813022c09c4115899a18cc4dd87a70ff61f643fb873a80fb0d1437687a9099a18cc4dd87a70202112c03e825b095e1db43d48791022a1e94114c9bd0e1206c6106873a822b10d4266863f0f9e18f42df86330fb21a143be823704ea022439d84f110ee215431c81150c9901f63d484cd0c6a1f3431987fb0c7606c411486ed0f521db421a87910a3601f43d2823713d20bca03ec6ed0812100c4d6817108fe01f2225c44b095f28243d5444b8e76083438489bd089508a63d582291175045608a819302720882075c20501d50926280847b0cf507b61cd83670b6626a204bc23705c60e6c281850106ba11742d982f30e9a174c2558096821711cc37b40ef8e421c9c257871881d709241fa810b0dd21bcc075830702a209ac1a240eb82161ba437988570c7a16fc31a86030c661fec3ec86db0cca1b7c12480e901de03b407586eb065a1b8c0f689b303f21b740b884f10c9a14341cb847f03960c6c202825b081e17ac377823706b21c0616782708bd7083438086d884a308dc30183e711ae0f8c155835f09560f441e989c50b8a14340e585730301042e0858307068a092407782510f0e1d7c40d87290d221d0400985111242033c32d87cf0b2225c40f085ea93bf0b8c1cd892100ba196c329865907a21f342ee85f904c216444ef85b106ca280a4f3c20d0e81277e17189df047e0bca4efc1f903f605cc066851d0a4616c42a78261015a277a4b8c1f903f6033413d48158c6a25c44f3425184d60fd40a882510f261d44057868084a30fd413581510eee1d2c33f8a3d1425054618388570c66175c3fd8a010bf21d3415f826109da13bc4ff85b106ca170a085c24901de03b407581ed02a220543488741041a1c3c08589bd04a105460f680ef01da03ac0a88a410f1e1cdc340832d041a28fc3824a4190ae18cc3ec87fb14821c841a287390fef07e427881710a1a11fc3fb4a4183da03a407780ed01d60cb4439818d136628fe128810a93671cbc11784f106360e5c326425180ca0942439c20d0e62) (q (ReplayFast.packedGroup 6 0x81412886d30ce6241c36886c5103e1aec30780b512a1045607986cb002a000402e82050d821b1c33081150d9a0b8c07486d30ce6138436881e3081e10f40ee86c50b161efc0ea4115840a1b043638661060e078c07486d3120e0454362425184a2050a079c001002a017407980e307360f84136879f01620814270843d0fd909b60f1839707d21f642d08221023e02c410281f501ea0c44010822e84a3162c32a858d0b7a05e420e8509120503ce000801500ba038c278850f0cb6164442a80c30f9e078c110811f0162081407941d590060b5411b83fb0a8e04dc1a9835f0369056604882be822b10cc40182d507f6049409b854909061204333852b05aa244427c85f30bee1fec2dd850f04e208cc30640e98ea2050a00ac001002a1af2028c20511190056058820504a207d2000c001025e005436f86650db61ba43798369099a18cc31f863d0fb21fec3e785fb04421ff41b083bb073a22e41314015800201443cb86250b5217ec00a839b0ff9005602887a10002017400a87970c4a16a42fd85a10fb20fa43fe40af868a18fa028c93d0001005649e87288003017407480150daa1ae433086c10d96215c31986350c7a1fec3f185fb00021b5c2728367135222ec2868a1b083e0e5c1cc839d0da60c640ea4001802a1b2c36a88570c7a17ec31a87cd0c661fec3ec86c101d20004366839b0229000602e80e9002a1ae436586d510ae18cc3ec80d7060e107c36980af0da210ac0288397073a0c6400086c480a31b5421588570c6a180c360864d095612b40288513102902be00a89bd0cc5005605780150dd21bcc37588570736277433d86330c7a05442eb85fb04d90056057801502b100b601689a8807700ec202415991a228b200ac0af002a17aa016c52f0ca9005605780e9002a1e841cd875f0f0e00b432d86590b2217ec3df855f019a1a440fc884b00260d7413d8137076900b64908740802b02c406b88570c661f643fd815905ae0e6c20f879d0f3e10ac00a81f90e720e4430b817109e208343b580570a1a1c1c23f8065081a101413e802c802b10ac1cd82c110ae18cc3ec85b30c7e15fc3e78a010ff618d40a78a3b002a076c38381690c2d0b5e42b86330fb216cc31a860314021fec28784a5095612b427681f9058605d416b879d0856014440a888312210b5e42b86330ff612941618a3c82b3215c31e85fb0c6a1f343198a010ff61f6406b81150736107c3cf8739106608343b584390e0d04562d984a505860452057c0e9015e1bcc26686330fb201741f484cd0c661fec28784f10db9045628784a5095a13b427781f91096072c1ae83b3076a0bcc15182d70b9102be0578a2d01d202bc3cb805d01ae19ac3d78159072e0ff408a877304ca0c4208ac68f0ebe1e1c216823707d216242c687d90b160454298854b0b4219541d783ad147608840ca827887fb0e5c3d787b302f2105c1e781430b1a16f443783fe82b31ebc3cb868f0ebe1e1c18380d702b21ecc1fe87730916162c32a850f09e21d02245c89f10a90ff62a9881a82b313dc0bc8417079e26ec41886010fee097c2d885b50b32050c2c6858b0b7a19541fe850f091613c416b89d303b6086a028c15900a11fde20b888b08ba14141ae8143022a16223a8c58b0caa265a335c9bd0f7502be074805d015e1d443cc87f7072e230433586328ea301743a889c7099618cc3ec87fb0e6e22be27889b886331f6418c486b8f9218ca3a8c9bd0ea102be074805d10ae18cc3ec87fb015e0fa40c94833873a215c31987d9083e10d4000470d8f6a084439f419391761f9432640af90ae18cc3ec80e9083e017405781930e1a0e5c419431990d60c62419c8570c661f643e3c8bf10a91c3632684f103f6227c39f419390ae18cc3ec8193089722f442a4391873a18cc3ec800183f20b0431e85bf0c7e1f3c000419390ae18d43e6864d095a13c428987c6815f215c31987d9083e064c48c873f041a215438680c3015e26ca0c9c30701ae26f41c888570c7a16fc31f87cf083e10d445782c1073a112c000c17502e600041d783ad044207840c98832800318cc3ec85b3000207ea457c8570c7a17ec28984f8914707ec44fc0c3107502be02b80ae81d31ca442b86330ff603a4439c9210e2503a6074812d8e56084438940e98e421b6c394805d025a21cc39382651146215c31987fb01d1220e16b87d690e71ca442b83578c661fec48e8712825b1c8438f872910ae18f42df86350c7e1f3c31987fb0e3210d40748397025a1c941ab886f84b60c42096c9bd0dee083438940e98a1e13c4389405d80ba03a419d812d0d9e283c10a87678e12252442583790ecd04b6074833b06720c8c175805d10de21cc37286df0cca1b6c37986eb0dc60e6c097864d099a18cc31f863d0fb21f3c2fd81f90f7e088409682a5038e1832439c0e906760c8c19c805d05d621bc0978873110604bc442c39b1007078c4018128910704bc3eb87a090e71f5c3b9486f94321ae433086c70d821b343628a3d107d025e04b891681d303a402e80ab946e1b3a052c7a9099a18fc3e7812b0efa1d4c31987d90c6a02944418970814b133431f87cf025602ac052827b0ba504ae0f0812b044110e621c884287cf133431989bb05c61fec2eb87d9094a0c2c0fc847f04b60984425817102e6101c2d8835d081e290c055889481d3) (ReplayFast.packedGroup 6 0x2de1ff805d0d5e105c05b88f10d3102de358842703c6062c32e86a10d3a03a435980b703ea038c278844d08ba1194280846909aa1084352444d884e078c22684e90d4a11fc21e841f080511a621388d70b4617d430e865305620a541d681b50f7902de05b81690d45113616a88d7106902de358869b016e1a9421381e303161a7407486b3085b10f4210c917083f197435086a704b6099435685f90bb6077220bc3ff00ba105c4ea8698882f0ffc02e816f82de1a7407480e30d66247c23b876482df05bc35143ff80ba1abc00ec51b13d21ad400e869c87e711a40da43e1888a0fca08ac50d07c2143a020c04101cd03ce08a80f2802b032c00a4115883a04521fec36505a60eea1f3c8d304420bcc1ce894c87c30e740da43d1871e11821dbc2630a190ed625684ed10590ebe23b89e4875b13bc1cc850e8723110c1f5436b809609ea139c4830c121fec139405d80ba000439d8361040202c451181f486c3083c367435988520d62049c1cb0c19017602e8001012602e410082598c8a0962144c519101d024e02e800105120cec103817f0f02024c05c880b00590a26000805d051202e410081f502ba1d8432142898512000402e820f01720d5610089cd03e90a2602e832305d60a244f88a18851315b402e424392762482049c2070676016c22488a90512090c04943438f02186c4cf8317101604741d3829306f22192161c61b0e4105460a8861684fb0544310416d840205b212cc1f502c618820c6c0a103e90626100818782ba272a0b3c1f50162115a02ec05d048a0002049c18700ea062404940ad8d8a186c366405d80ba00040a8822f015a183c1a283970736270430b40ad82a208bc05880ad05720d0c02d844902ca09620a8c0b511c902b605888ef0572167c0a7815d02ca179405b85fc813310941ef405d8002091402e80010402035c0b388570c661f640fd801d01860da404c83071402054204cc2010132183c36681630159026604c818c803b215c31987fb0fb216cc31e85fb0c6a1f3431f87cf04fa25bc00e427d82a2089425b401d85620a540fc801d025e0d84110827d077500760fc801d03f50a561ce89e284c708841dd81c904c509f60e3826282a3215c31987fb01f61f642d9839b052a05443df813704f90ac609b8221011a0eea122c2010d0228844fc422982c607d20b3c99d02cd063610080b1143e07d20a8c8570c661fec2eb87d9073610840a8416d8162059e47481f4815b07d405a89b2813302c410081f502c626ca00ec0fb003a0bd425681d50a1a15540e58542803b03ec04c80d10aa215542a68543015a072c00e8866827721ac42b40fb85860b0425240b788ce077c415875880bb0004100825100af192c0b18618800300042578057000202e402e820502cd017602b80010ece000402b851b042a201c36740578002015c102805d0e12029639d820f00fb264403e405d840a08540c686ce80af000425780010d0a1c8c37687a90f22107c3d3805d04521e9431884cb0c6a1f3405b879b00ae02840588881014a1b3a02bc00100ba1c8c37687a90f3603ec1718685083e1e9c2e9817502e604ec1358057014b02941d083e680af00043768723099618fc3e786330ac61f6431a86850efa017439d84f110aa19342a280c3019e03341cf83d10b060784110811f01e2015c008413b8f361ea43b682370a2612da07dc4cb0c7e15fc3e786330fb2076c0ab821504420674367811f007e02c443f80f0816f1ea426586330fb21cec2788855117a1932028c0fb06020914134899f062e047444c402d82da07d2000c05d005a0144016800100ba038c3b080b7041e02e410281f502d2183a05bc20f041a1aea057c6c90172081418081f5005700ac116402d815e02dc33d8a2d005a134c30a402d8e5600b439040b7815e000405b813b0dbe199437986eb0ada1ae409782958736212432686330c7a13b427787d90ff617ec0fc87bf094a0ee40e587dc827702dc057800102761e842b686d5025e0e6c347875f0ff216842d487d90bf6212c3fd835d034e1d341db844d09de07ec0fc80cf02ea1f7209dc0b7015e000405c8a310c6618fc3fa87d90f9e16cc2b686250d9a1b1c3608a14816f02bc3908729109218cc3fd8872815f02bc41c80af00020174516812d083e02dc080812f04321ed405c82ff06020d7414a82b1037e0d541888265106e1dd205bc0b702371b5c10886be816f02dc46080b9083e18cc3ec83530e1a228c48a81ed01720bfc1bd80650c26046c09d83a6816f02e417f837b060202dc12586c905390d4e10b884c83db1c4410886f8815f000402e80af0ec207b2057c00100ba02bc3b082a18daa034e1078740815f000402e8353083e0dac1c880af09960a8421587ad017220ec13282ff01a60c441bc83a6815f04bc057439186a60dac05b8a0a86d71d8442b86330fb21fec3098a270d7d0d4e3b086bd04a3083c38940e984a203a200ac0c903f5000600084e700290d161b4812f06d50bce0da860d0a19005600080150d7202c410281f501c617bc0b4895485af129428784ef036909f6252850f090e12b42a3860c84db18342a241d585c60b9c0684015802a139c00041158906078c1cd839d044203542d082d505b60b4c30487fb12ce12ac24440f383c6120c4998220802b000402e801501e61b2c08a839b0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xfca01dc295076d009e0138a37033e009c367803b009723bc008403b804e067c025805d036200ea179c5770af21f6417942e9871e126214cc871044100ee376870900fa1c8c07487a7135a1d4c3be8299023e04c4091819705ea1c8c36787090dda1a143a9877d09ee0ba4286847f003e0df41c786e708e6140422d84d5036600ea17ac7530efa196c32985910afe23cc3b684390f4a109c179c9310df90ba625684f1068a086c4bc859b0b9a150c160c7d910ed065e05480a301be036413d81f71022065a14cc0e90f4e1d4c3be82210b42168c2d287d90af623cc3b684390f4a109c498819d008e1bf20cfc0270096067c140c7a910ae18fc3e781270a66029c07080e70c6a1f3431987fb0fb21a143be884b06ba0bd445388cf05ca1c8c063864d03f2021c28682e1039618b20e4c62d05c1067e01387a90096215c31a87cd0c661fec3ec86850ea61df427b819f0e460724098812304c6024e049850d0a1e178c13fc1cb03f1024e25683b503f225e404984a484c703640fd41c990ae0ba431f41af8a1e12b427684ef035e037c0dec525114d06be218819c833f009c3d4804b00ba215c31a87cd0c7e1f3c31987fb0fb21a1427b87090e461cec27889a110aa18e4286850f113a030c0b881cb0f3601f4104815d029a04c406c85e2829b0e5c11081d30c260c6c1a3827f0502068a031c19d1346037c2f1402780c6009c08ac20d01c501b62d485fb026a06f2035c0fb0df9009e031804b0392009c02480e280d304d447a81e113ad0126278806b00da01a41b4813503ce08842d085a50ff6156c490850d123a143c240839701fa039c07088f50092030c21686e30de20a6437540fd8ac60d7c1b283690152028c176895f12221714290856701fa0532013c04b00c607241af836506d2098c071800789e2001c01385a10b4616943fd87cd0ab603ec4ad850d12b21204434402789e204d411081d303c606bc10180570062088c08a865b0a6616440738639007e05c40cf802707fd088e36080bb044506be35c80bb0bdd00260d5820a800f13c409a82b9035e16842d285630ff6156c07d895b0a1a25644c382f30902001c0048582835f13c409a822111a6078c33286db0dbe1b9411c80c7018a045440685430a4e196c2b2859301fa082c0d78521002617ba131c04b00c607241af8365026a098c11085a10b4a1fec2ad898701c613c44af811484c7028415c82ed01520d7c1b280e309e207640f186e50cca1b6c36f81150cb6194c2c8854510aa07e40a588a48393072409a823383ce0b6c4498220839304d40e480310cd90726071813503fe08842788813073a0e64160842104c617cc2ff85f50ff614cc3e6850d01ce0bec0e485270a72014e112801903c606d4119805284c710840718135041e13c4409839b072e0eec131820300ae08e406182d5085b080c05688ef045e167c30b832b0625098e09a842101c607fc27b820f026a0884278881307320b040f183fd0db61b7c13182390cb6194c06285330f9a0f5c073801905f51086071813503fe083c11084f110260e741cc82c1014202a405182b9084217cc3ec85630ff614340e4854303c6159436d862f01fa18e40a4820a884304d405180a901c607fc10784f707af0eec11084f110260e741cc82c103b2078c1fe8495092e14ac31786df04c617241eb8653035e15020ffc5a10b4616942d487fb0f9a156c2fd898703fd0ae615c841f82c60ffe0ae85e483ff13c4409839907fa25bc08a41bd877626242d085a30b4a1fec3e6855b037900c6018802f006607fa1f2c1e30db50ebe07d82f2837b261c17d88a712fe089408a4063837a018c15041bd80c6012c09a84cd04a618cc31f863d0ff61f3c2fd81ad131203ec1b483650d8202da0d6c135099a18f42fd89890c661fec07d86350f9a18fc3e7896f07760b4c05b40638096146c1d787870ebe1a3c1f2870f03be040409a822113d204d42d485fb07fa26242d187cd0b0a16843fd81df052a0eec16d82f3022a12b427688eb0a020bd42e4845d015214ec2948063035a06f21f2c50312961de21d7c51b026a133412986330c7e18d431e87fb0f9e180c2fd822113120ffc1ae83650a0e077c22e80fb016e08ac37d83af07c90ffe09a84cd0c7e1f3c110810109ee077c266863d0bf604d41dd86350f9a18fc3e782210c661fec07d80eb092a1432075c96f095a03ac1a243e5844a0f943ab43e7810e0392131c29504c614341a2c4f109da13bc10d859d0b91094e347898710ea133205bc22103ce0f9a025c05d0d5e0ffc05b83690d2e05bc025869882df23b4478404b83c6062c02e86af07fe02dc1af836506ba05bc34e86b101d2109c359804b085a1a92025c42703c6062c357865d0d4213dc16a801f023e200c11080d5073a16940da857b009606720eec0e90d6502de1ff805d0d5e197435086a7016e02840ee8699040623b434b812f068a0e641ce839b0d5a186c35288230be617fc2fa87fb0f9e1f3411088d305f6079c11982f283bb02dc05083ff00ba1abc32e86a104a61ac421384210d4a1a9c350865d0142078c0ee86ad06561a7407486b3083e124a210c60708ca11a20eec2e303ba174417a425380ba1abc210818b01421a7407486b3086e0afc12d83ef046200a417d82530b9a24642eb85f90d59108602e816b0d3623b420bc2150d2d) (ReplayFast.packedGroup 6 0x1ee20d807a83bb080c05b41b9841e276435c409f813e001c0718515041e27640cb41918a2a20844ed8190835b083c4ec86c4832f190c0cf8503032e14020cfc38308f6141a085c51513b6140c28082b70d7a0dd449382150215065e23983750fa506462808503056e11bc1ba87d3042a1c0a0c7c1dd0d39060e2c58655119a100a0acc7ef10a9051e09185ca81fb24fc0c1409f804227f407e84c7000e0eac175872b013e1ec40a385a10fb21fec07184f105de143c44e8159072e0b143e341478f62035c37a81e30442047c09386d706a6007c3888377070a05ac0df8471123d027e4fe80070dea008439581e3098e0eac04f82210b421f643fd80e309e22154287889d01860e5c16283150f45027e4fe86f5084e008439580d703c61e2c3b1869305d6047c0918131031e16242c6858f0b161f3430185310caa263404f815301c6007c278895906ba14fc137851d05ce26941ed82f8813f109c0f1898d0262048c0cb819d033203740ba827b0a7e0b9c475809f069a051a0c7c4270f161d8c38b82f31319063644e87a2804327f435b8007068227f410280e3041e1b5c05289cb004218820c3c5b30cd90536112822b07bd04fe33980bb139e0b1a075c02f01be25fc0754115805e00cc0cd40fd93fa1bd43da80f381d21caa075c047009a0b72060c9610fd2260a05dc33d0886138205bc6450d6d02b61ba800e814b04f405880f480fb0d0426f88b30ee901ee036846713c21872036c1df08f901a61a086728093240c46f88dc8077189c31940318d8a085c0c386fe80531b440c3870a803b053c0c64017883e1b640b485ee800f001c0d88007002e1bb4175805d0d5e1d4c342870902ba00a43d484cd0c6618fc31a87d90ff61f3c3e6801d0f56067c14087230e7613c442a863913421434287889d018603140b8814503961e6c005814d003604c42f14029800e005c376870904060292013c1310a7d005e00381b100ba001c00b86af03161c2400e87ab0502082403e401d800e282200bc115000e27f43d5870905d6005c0a7872300ba1abc0c5801d03ea038c278836107a200444d6806501d21e9c013811f044216843ec87fb0c722274287850d02e21e6c1cb847f080a136430940278f56062c04e862306fa01ec02486e6803b001c071898106c1005e1758007004e27f43d54007835a0ac40038017005204d41298069099a0074319863f014e1fec3e780fb0076144c0184069835a0ac4003801700521d0410786d50aa61ee200ec4cd0c6618d43fd87cd01f625d400e405389da264a01dc13503720882014c13504a61d8c3c587b7099a18cc31f863d0ff61f3c2fd8221131206e400e80a7005200c631e85fb0c6a1f3401d80eb0775007609a863d0bf6262431f87cf0c661fec00e802986ca02da00ec6350f9a229c01d4017800e0ac402e801d0d6d001e0188007040600a436d85d50dd60ac437a81ad00ba038c10786b90bde004c10686d9002e0d74281829709ae182a00bc135041e08341a384f10dca1b7c33280170466028c0ff83d711a617cc31787d9028a18e200bc135046601b4469853d0a6e08844098399002e17cc2ff85f50ff614cc3e6850d01ce014c17d4017826a08cc03688d310460ff405b865b0a66005c0734031805204d40038203035a038c278820f00d200c41a380ad0b4216942d487d90ac61fec2ad85fb10aa21dc31c89610a1a01044c480c502e6063c073895f01760eec176845101f902ee29187dd0aca114a056c755005101a609a871b0cda1c5403488b501e6168438c87270ff610f448b8265091901a61f287ea80530174003869d04061a6415886b7035a053c17584e70d2e078c07188ed00521a8c110820d023e1a6c04e83d100ca0df4311884100f6012623981c4805313c412080e90d661a8432e85a10b4a1f643fd85bb10aa18e4490895b0a1a143c06181710322063c356847f09020e641d1840d0fba1a9412d8276800f06b40a7805d01c613c4034813f026a083c0fa864b0142175411c80c3000e02ec2f7822f0c2e0c6c30d83970b3e24ec287400780ba0ac40718069027e083c0d6814f03c2192c2ea81f5014204d417586b9015a0304014820d0c860f8448d894f00920d7c1b2800683c3083c0cac29503e904fe34c816f0d1901a61b380e3041e06b40a781f50142192c11182390aae030c03480bb045e185c18b832b116a167a034c13503c225f40508069056206b402e82eb027e030404e801306ba1c5c0ca89730b1d0a5614a86d686cf038c0d6814f00ba07d4476868c85630d9c2728369026a27f412982b086d3017417ac2110d3d0656034819500da1faa0d6c2eb035a0da41c7820305e90e3e1758027035a0da4071820f0dae045438889530c410da617589fd03590bd60d6802705ea1bd439585d50f460da445a80e90eea1a243da41e1826a17cc2ff87d90ff61f3c29987eb008207821b4c0270a310d1e4d087ef12b507860f0806a808302a402042f5804e06b402e89fd0d6d06b602e802703590a5605d8620835b0a5409a8253035a13941b382b1842200ec42b87408077204c1cc86330c7e18d431e87fb0f9e1f342fd896f007506b609a82530ec61e2c3db81ad10ae0d941af86330c7e18f43fd87cf0bf602da14ac6a10cba1adc35a84e506ce133429686330c7e18f43fd87cf0bf60eb428682b1052a)) (q (ReplayFast.packedGroup 6 0x2a406f80070756038c06380d90442234c0ef853f114a150c2cc85ed043607e4278814b0326147c17282e081c7008409d87b681c3037c00383ab024e029c04f88d30196031c2a185ed12ee143c16b836f114d024e266863f0f9e037c29980070756024c091899a8127133431a87cd0c661fec3ec8092817725e4306409f824e029c07040298052012435b80210f6e001c10086e10dae02c40fa8777029e05743d887110846119c2cb8775067e027a02fc4a504e613bc0fd830905c101264fd80bb099a18d43f184e50c661fec28682110c7e22ec1b68481090e1f3c06f847f0fb2012410b802905d60ef40f6872d0ce21cfc0ae88d90e721c4c071818308760d24470805e81c7133431f85330c6a1f3427286330ff6258445d87e306da143424084870f9e037c07180a90146180c3ec80eb0b6603cc3ab818306c613f42488263044103ce2d98463029a1f2c1b1818281d71c54336872508c61f2c1b182f109b60f7a071c969069621a206fc13103ce0882060c903079e0f6205dc02904320bd410b80a5842207b40c486be813f016c052406389da13bc031407d8a1a143c24385e280c712b40de40298042001c1d5802900fa1bd43b1878b0f6e078c21884cb0c6618fc31a863b0ff61f3c2bf87cd0bc2027c110812700c6121c24e850d0942129415383b5068a037c05bc1bb0339018e37a86930ec61e2c01087b700c61ec421884cb0c7e1f3c0f182210262048c09380d70c6a1f3431987fb000e0eac01381470b3215cc05b8711043605ac27889850a1e02842f140b78862132c31d85e10c6a1f3431f857f0c661fec3ec81550dfa03f407580df0946178c0dd81ae80c710c4265863f0f9e078c11081310246049c31d85e10c6a180c3e6857f0c661fec00383ab01c6143428784870bc6018c013815304dd027e010807d0dea00a43da8517016e1ec43f280210f6e10c4265863f0f9e078c11086b70c76178431e85bf0afe18cc3fd878b0d26001c1d5850d0a1e258c243809f08120214251819d08ba053c1f88897046202ea05bc0210f6e10c426581e30c76178431a86030f161d8c34980b7095a13bc06080e381c61194233834481c712ac49684a307be0a8c1a240c18862132c31d85e103c6251c31f87cf044218d43e686330ff6001c1d58103020a04ac09082f9112a08f42e185e905ad02de01087b70862132c31f87cf03c6088408f86b70c76178431e85bf0afe18cc3fd878b0d26001c1d5850d0a1e258c2438397013e0214204819d09460f7439580b7017709e43ba40b7867e0c641e387a306ba12da04fc397023e1e2c34983ab05d6040408181050256225429587a30be20ca417083c707960d24157839480fb102c04f84e50042145c00381e313f6230421886330c7e18d431d80c10ff615fc3e687e30bc21f5c286850f023e0e5c03e84fb12de045424381310246078c013854f0696037c49f826e813f102c27280290042145c00383ab03c6027c4fd88c1086218cc31f863d0c7603043fd87cf0afe16fc2f082190a1a143c110847f090e0e5c08f8963010a01f40cd819d091e05c40a7845d04221cfc44b83f1046210344848730810b00bc042409f93f6084427288c10c76178431f87cf0c661fec0f184310042145c003850f04420e5c08f899900fb1f2c251835d121d00ee08780650d2100a601480f30de900a6272802100521bcc36d8419007625aa014c02101d2107439483570995008604f8029000e01f4010809f0052001c10182eb027e02da010c09f0052001c03e8020815b056448e407d8a2a193a010c021013e00a410180070c8a02ec3ba407b8c8a1caa010c09f0052001c01083270406202a02fc3eb0c9211e4238800e8043008406b826b0052027c03d805f02e201f202fc445040605940e7805e80fb106c12e81d109d6170203dc30f0f4500a603d802900fa1eb2014c007005214541c9809e80fb01ec00380290a2a027c10188a1015a1e743b7807d0d620aec392407d8a2a171a03dc0070052027c03d807d0a2a080c1c980ad0ee101f6003809f01c601f20a8c127014e0a62071c0070a2a027c101839311421e0c345875b0f3e0b8c39380cb01c613c442a84b1115616242c787d90b160f4c1d087cd0aba168432a888112b209bc01383e70a7d01f628a83930b8e1aca03dc02900fa001c28a809f00f6080c450407b813e001c03d815105c60f3c10180ad0e320cb4258415183c21daa056c44909c501ee04f800700f6080c15d84c100ad01ee28a848300f61c1c0cf85010a06185c23980ac80fb001c0148515013e080c4508007013e00a40f084f702a201f40038515082a097413986010a02117444541e18892080c271407d8d4a081c03e415182a21ab20eec3df11f20f4c4e285c30ae206020c1c9a1036901b611b82710f9216da013c123004d00c611b888904f20f7c17b804307a6028c00540298052027c10180310c8a1ec2018c0e309e2027c10184c7000e0eac018806d0f6a10fc2e7872b139e0b140c1889c80db0c3c04f403181c6080c241891d0822195c2f0820f00da1914388815d032900a60718029013e080c00380310682173c05bc6450f6900c60ee809e8053027c10180070052078401840298f621ac410b8213005100c604f8203016e07fc3ba8213006107fe101891d0ca602dc301888b08c609f20f0c33d1165) (q (ReplayFast.packedGroup 6 0x133431a87cd0c7e14cc3e786330ff6049c053820f130e25d439980e10e25009e2598005099a18d43e6863f0a6624e44ba80050966133431f87cf01be18cc3fd80fb0c6a1f342998007075600a427b804880330074014800501ae009c394868f0ebe1e1c37984bf000e00bc00c83f501a61b541c3874109e200cc0f381d903be1c3c09f85050f5e1174239847b11f60d241d2835b0232213c18d877304b6109411b803f0a1a196c32986590b221f3430185bf03ba0b44018403f846e109427884bf090212542dc806d04e20f4c06380c50b6e158c2c14033800a00a4013801d0de61ca425f8007005e006406986d5070e00cc32d86590f9e16442df87bb0442215431c813f01ba030c0b887af0a0a11cc23d88fb074a1dfc18d877304b610943144033800a035c0148027003a1bcc39484bf000e00bc00c80d30daa1d04278838707ea0c1c1d587870ebe1a3c4ac850f072e279c387813f0f5e141422e847308f623ec1a4835b0232213c18d877304b6109411b80330b42168c2d287d90c0616ec0ee82d104e100ce06f82210246072200cc029004e006436a8729097e001c1c387b3075600143c3875f0d1e13dc3a084f1123a196c32987cf0b221f3406f87bb10aa268431c817b02fa229429f80a90b5a24bc3d78411079e08fc2a280c105f60b9423283708033009c01783070e52007400280a7024e1ecc3c3875f0d1e00a401981e703b2077c387803f0cb6194c32b85330b221f342de809f01ce031c062853f0a5616d402087e704be006428582fb00fa1eba020c7b30ebe1a3c02189eb020100fe24184bf000e0eac0028903094a13bc01f80c7039100fe2c3809e806700140538127090612fc00383ab02a2088406385a10b461fec3e68903094a12b427684ef12ee25e4146402f804e1ca425f8005003a1bcc3af868f00521e84065802f07ea1d0442a88ab0b1216342c787d90b160e7c1d087cd0c06152c2ee85a10caa231406f87bb12b206dc09f83af006a1ebc23282d1084a00c2017c0270e5200143d080cb0f6602b43a04027803a00a40028021095212f425f878d0f121b6c21f820300ae0b0c4da81270e321c8c16a882912450076014800501ae0bac0f1801d09661334003863f0f9e088408f8027070e0f22013c00503c612cc266863f0f9e088409384310c7617844c1818b0afe00bc31987d9005213dc35e86c101260b0406d826f004d007600281e30316007400384a7097612fc3c687890e2a19b438d87290e4604d445a87eb0e32168c2d285a70b5210f448c832b04ca1f34301855b0af617842fd872500820ff44c48427128e170c2b8803307be16041f14033884e08c41438283007e0b340eb80fc803b00a400e84bf02161ca200ec00503c6062c01484f701ae0bac0108729041203a43d9805f0f42018c36a83870e820274278811f044216842d287d90ff6156c2bd86390a1a05c423f80330ee621e400e88f280c7008407487b3000a078c09382210b4216943ec855b13621dcc19288a280bf0084394800503c600a427b80d705d6032c0a886d5070e027442a811f0fb500ce132840c805300a425f84b313f61caa002c05f0066001425984bf0f1a1e24394832f040a137c2e78673120e1c8c36d87250e321d0440f820f0dee1444325405f800a12cc25f87290066001425f820500f500ce3c2800580c600cc00285a50fea215c01086b50daa05b437940058066018c033809b000a017c0588201002e07d202fc029000e018c0198067000a04f41c3805e816b18cc266405f81361b6405888fe800b00a4019802100c6019c04d86b50d321a6c002841908461acc09f86b0800b1a7c34e80210d6a00a401980070756018c033809b0d361a6432e83870f8a18cc31a87d90ff618e442a8959123a2594359813f0d6200140f3805f0441026e106869f0dba02c41aa40678d2e1afc35c820d0d7608040ae845703e9017e4588066800b180c3fd84230d421a9c32e806f0a56150c2ba85f10aaa017c0ea8181000a05140a580d1055609b2033c7c50c6618ec3ec85e1016e00ee07984a28067018c00383ab0052062c0f18103007610c43e286330c7e18ec3ec85630ff60b043e7857f0bc216cc07d8221016e03cc09c8085016a12842518083033a24fc23f845d029e00cc2d986c10d761afc27888550a1e14141c183750fa6116c0d581b3041607ac1a8809b038a087c00980668077018c0148021000e1ad436a813d070e00ec3dd410383c6018c00383ab0052008435e87290cda13343898387086218cc31f863b09e21fec3e785e10a1e25641108113027502de08881fa816b03cc04280b7094500ee3e1803a80c7018c10782150d3e1b7437c820102ba07d405a872e80c7094406980070756078c21887c50c6618fc31a87d90ff60b043e787cd0b6603ec0958221041e040c08281210e5a225429585f112ee018c287405f8fb2120c02f8902827f10ec0b0413b81e604c645884a2822b083c34f40a5842e0292074c4bb01d1040626181f8814b086405240f3857a1022075c4bb04e5038e1908342806b00d448040bb856a0952019c3870a0900be01780330cca078c218819a80fb0d744974063895a02ea024c0630a1e25a403e4029804201243db8029099a18cc3ec872b113a1a4c3b1878b00421edc26686330fb218fc3e787fb0a6618d43e680e10126) (ReplayFast.packedGroup 6 0x16c1fa843d108e019c03480150082216c0f9871c8083078c4fb81e30fd6169c2f085a50af616843fd87d90b521e743a781e3026a109c4c6806b0106011c099844f00821f54030845d0e0e053c0e181c5039a07aa034c001026a006c13587210e361c541cd81e30fd616842d485d70ff617ec12b84a50e9a0a94130848109de26da033c0010036006419b804b002e1e6c4d6872313e60884471892a80c71e2437686eb002a1b6a02dc01b00320cdc00b88e30002012c495805b00c6078c07487eb13e61e7a031c721110e1c9a02dc79b135a27d439140578f4e03a439140198096006c02b832b0002018c00280190f221c7c25f81e30fd616843ec88a280af0004031804b00fa1e24010878f0e3e078c4fb404b802e006c19e8515107a274400c8062802f00044fd86f50036012c06b80170e56202401087991136096c132805b0f6a20c43d8401793f6006c025800101ae00143cc8057002d016e28c887a80af0994033404b8036011402580570a32156202bc04b000227ec3c487ab0dea1e8c3da872b02f2032c06481f68097012c4fd86f48097006c0008045066e27ec3d1872b03c627cc11081270c3e1b5a022c9fb008900660028018808b1e643e88020802f1bd400b87b4805300143824025800a1b2a00dc07b0036009401489e70e1e212c4a481a6804b01ec014837f0e82006c10787bb0daa0b2c05e861f07821a441818025021d01060ed81570fa900a6011801b8052006c03d82030082038c03d801b005200043a08041008a083c10180570c0a083436680bd05710116107804b0d9d0106101833309bd00a600d8741000a1a1c47786808037006c03d8029008100fe47180d30d7100a600d802900f600fc190800101ae238c44d8269086e210c321403f800201ec0148191007e00143c881e308660b54022813501aa096c24182c70f29006600c8794805300a403d801b0083001437487410642238c33b40298002006c03d80410e82016c19088e300520c8447180d701260d8202dc98b007e013400281e30f2619fc3a587910fd604d416a85950b4e1f5440180d5046a0f742f0839d0732113c0da4041803601ec3a083270a2a01042ec837f05660bf2020c005012d00fe0028768803701ec000801b0e8200fc0dc805a807f00fc0c88091057e01a4020405b8dda04d437586ed07361b8c0488995025210dc20185f30ff628ca020c0ef0e45006e03d80010e82006c371803f8ed6078c0d6876d0c222482014c20f0d89006e04a806d012a00a4026898b003600fc0a781e30faa067409a85770f3614d4391403f817a0e3417580410a06135c17f401b809a13c449581e30faa088402d85a10b4a16a43fd855b0af617ec07d80e70336006c01f848d0cea032c16c808f0f361b3408383ba812b00a44ec867709e201343c4851503c602540938196812b0dfc1998515044216842d287fb0ab6143c073839701420f1c1e18861055a025416f4029813a026c014407d900200843c8402980520084374807d0f1d027642980210ed1026e0148021012f083c1644069932a01a40748135146a200a03ec791026a221203dca2d000227ec3ba807b0f5601f404b880900421e641018288812f04d43d189ef073624ea03ec9fb00f61eac3ba800101ae1bd403e880900421e64049c89b04b6011203ec00113f601ec3d587a30e821814395407b93f600143cc83330c3e0a2c3a0406d8dda1bac09a839b048501a63b6879b0e46250c3d340678666124a031c0050dd1017e3fd87d9115d016e4eb80e480ab032444e404989ba2242022c1e30cfa223c3f5403f8e9e1c5401f87528083255c0fa403f81962352018c0050f2900be0028799005b084439b4029800a22b2013c447105d008e0028796802f03a43954009808a0daa000c005000200243cb86b50402005c39484bf00ba02e44fd88050f6d002610286ab040a07bc00486af13fa1adc0118027108a1a5a013c2050229008e102878504061a640c781e309b20c8419b86ad0d4a02441cd893507f5002610289fd13a21ada000c005001200043cb8729097e017419a86450f6e007647182a08003002400e80010c8a008c02e84bf0f1a05fc36d4023867602e439a86f510160bfc01180f5077e171a011c05b00aa2452000c009003a0cec0c5864500460004057878880470cec05c87350e5603a43da8069120a1f8417f8301122a0efc01180f4803b0014004871f097e017432287350f310066074871e8013001435586b500121a640b7869480130064359801d0ce6138421e80090059007632286b700321acc0c5833306420cdc35786ad01221a941cd8803025e1a5c1c6809680331e141fa818e802f0c8c19a89450001002605f86a2800b006425984cd0c661f640c380190966001426686330052005c01780270c7e1f3c01980df0ff6158c3ec800709ee00740ec81df00620022019c72d09e2257a018c0a9014612cc26686330ff603ec2b187d903f207ec45280c7029214fc2b08599043613c4361820a8013077c0e9821d0d7a1c4c37b838709e2247428687270c3211fc14b815f030a03dc004401d8142088408f80d9003a083442a86f70d7a0e1c08780650c3100760fd8712802f00bc00c84b3000a133431f87cf000e131c00e802909ee035c17586b9070e007c013811f014208844c281df002d00be00c84b3000a)))) (q (q (ReplayFast.packedGroup 6 0x2142824055890618243fd84a5083a120c16a82db05a60e6c1ce80d107aa21b4133805481470844107828e811b1aac04c86ac8113049409b80c080bf026402f4087812224ba041c50305d2069407c4009871a0ba405e800900f1016e20c87fb0fb2120c25c80eb03f61dec25240518192001a027c247017e0c02014c09905fd009e0978221010e023408480e6802b1be447b820f0d7600a41c68017098e02f402780511282231c00a82090dfe05940134051802e1bdc027869b0972133431980510fb2016c3834051817a0e3432386ff0606014405d829f021e043408b80fe809f0e34027407f897221b413f850c80a31be400a804f0d361bdc00b84b90e16236c31987d900b61c1c135805f013218e43fd8051039602a44d0863d0b7e18d430184290df619a410786bb017a0c0c11880bb06b2043c08682cf022e0294138808307f2199a02dc89d0ded005600a86f9060602f410786ba802b092c118804f0d361be437b805b0e0e13c400b84b90df601fc319863d0fb2158c3fd85bf03f618e4286850f018600540e5839706b60c6c07b825b0416022413a8149008602c203fc07f002d016e37b8017113a1f64319807e809f005c01587070dee000c01fc08f01720bfa003c31f000d00de0a780ae806b02140408048800f00fc0038311023a028a00dc37905f900560b8840f08fe0fdc00d4009817e016a001c4b9016a00541cd830709721f642eb87fb0b66089c2af874d094a033c06684ad09de13b423f81f9099a0c2c0b881cb0c7a096c1fc85bf0bf600dc3ee840f0766036c05b806f006a036429b8575055209e4004804f0006060206dc39b09721fec3a684cd0c7a17ec27787d90b660c1c2eb8227094a13b42af80cf03f2072c3ee81370771009608d81e705b2005c2178025098e036c09b895d10ae20dc31d835d0bc21d7428340db802e215c17580a703ce18ec2f0813080c7183c0b48062818b07ec0fc80c502e61472065c165105d00b61ce839910da119406540238e6e1d1c01687990492008c36540c9807e232a02ec05d1205013623680c8803b013400e4009809a002206cc04d0c190356026813881a701343e040d1809a259a065c04d0bcd032602685c2818f013429540c1809a14fa037c04d00dd02de026853c81630134452400f801e01a2035c03f00d502be0f1857c815b0214281401d89860072055c4bf00bd00d62628034802b131400a4055883a0152028c4bf00a102a625f8a1c814f021435440a587560502051c3ab074d00461e28010813f0f1c008409d879a004204dc3730021026618e8010812f0f04008409587020042049c13d002102461c38010811f0cd4008408586fe0042040c33100210136000878710ae18cc3fd80fa808b10d402682771472133a018c24d060500465048017002200c43914011898e1eac002879103621c2405580bd071a0114008407d863e001a02ec8df103100ae05c805c801b00340154049801a012203cc00d0c5501de006889080e300344e1406d801a08b2035c31f062101a624d8069001a0014340829105360a7431589570c1e083c47e4069801a0014340829d141606a2033c3ab109501862598016800f20ec003403f84ca001a01ec43b000d00e62208006806f101c003401b880a001a006c017003601e403b8071006e003401c8061102e00f432f8335017203c409e8a0c807b19bc25c84cd007a00fc341403d803601c403c807700c2205c18e803d00720c4c1cb864d09e20202030c2eb00cd006e034800d00c2003433784b9099a006c035868300da0c7c33c863d0bf6004401e80390bbe0c6a03dc2d504f1006e00d800d026a0042035c66f0972006c006806b002101d621184a080db19bc25c806900361b2400680110d0601ae00a866e80d300c43374067801a0186002868080bb0c8c17f403189720172003c0170e7e001c3d3803100ce018410786d280cf1c9c10887b503421e7c03386b3113a1f6449b406786fe0cd417f40078e7e083c1d587270e7e12e403380070f29019e36982110f6a0e341d584c71095018e05f81f480c302f4018405b9282093c431800e80af118c04c4055890a05dc200405189e21432025c0050d5500062638000808f108c3ff404580ca0a5c0b4810f008a261201ac30d0616033c01a4045822e050403a81e902bd0106389889d0e7100fe3ef889c805f013436240219072059410080a50329006600286ab003209143744019800a0084382803f0d96006401783870d5604f4058810f00ca1a02010c017000a1e4c259842b099618fc2bf87cf0c661fec3ec803f00320eac010871e807f0014011c20f0e6d008600b80fb085612cc0ab81db033208840ce8175016e021200dc00d0d45006600b84b300ba001c35540178002006400b801b034e0dfc4f389490e1d00760fc81fb02fa05ec452401b803200044258019002e006c0008331003900660008a2c802f008c000c0170002006c19588b28003006c00b8001066e22ca000c7890042000438f878f0196011400c805500f9006600d81e1002f006c00b8019066e00fc00d80410002035c02580191136099419b8017008e239c43d845500a207cc27f8390808f0004025801900360cdc02080d71136099402b878d04b6263c0f187eb0e82168427887d90ff603ac287844b0e4d010600d80190096005c000878900c6) (ReplayFast.packedGroup 6 0x15a4013c4f70005007604c88ae8007001c001801d0036009c017807b015a0c0c17f80bb012e01f2013c01b004701ec022401d8006001c10a8017098e006c00e895d041e11aa00ec01b003a009c011800e804f0334052401d8036021400b874905262194047809909a2002431987d9041e0102001c007005200e401a801b002e131c001881d0c6618fc31e85fb00a6005c01b8201001214cc3e787d90966083c01380330e261cbc009801c800700d400b801b0e4a000c3ce831f009e006c02d873c807300d400d80390012080401b4039817e005c42b863f0f9e04d411081d30c661f6401c84b300d201640b18247034605c418181f90e26083c03d4037817e08a40344029800e005c2598037009222dc00d80a508ba02140408017006e00a431a860300a2083c02f4051898e00bc4c2830508462432024c017000e00a400484c710ae04d431e85fb00921fc41ae80668093005c00d84c70092083c02940498036015439c831f00a2012202ac0370052006c02a831f00bf013c39740558012005c09a88570c7e14cc4c3863b0bc218cc2eb84b3044e0154375405b841e01ec03b40378dde00a40048037006b00d400d405380f6019a021c21500f500a600d801f8672013c0344007802e12cc00d809b003e1bd426586330fb200a43ba805300861b8405c8339002e022c39580030f46050c00340438672010a029c0290eea007c37a801b0d6e00dc04080438dc200bc0484037826a1f5c00b4029802e006c00f86f50966026c265863f0a6600a435b8037014226bc0174037802e007c37a80290d6e131c01b8984805300a400d80170966026c26586330e56000c3d1832301561d0a00fc09b002e006c25984cb0c7e1f3c054801f0442029c08f82010d6e04d4093802f004a0c0c05d807c803f02a404d87b10036029c00b82010d6e12cc26586330ff61f6439588b90eea18f42df863f0f9e1d8c34980df00a6010c3a1801509e2007c44e89a100be199c03f82350e01010e30487d90ec6005c14287a300b6007404c823b0086018a054c0170966026c26586330ff61f6400d80a704021cac00b84b30e86005400f831f07d1029e05f82588137005c21187b08053006c3708028812b049c0124093904e1332014c08f0052024601282fe811701ac17f408780520094182406588b202d2008c065002101ee1c6801080df0e2c008405f897e017a031c42f00f5007e00f80168077230c01d405d800a006402e80ce80c3026c0df405d816e032400740238712034200fc4b31439006e0028019802e131c00c84f70a2e008a00cc7370f32005c263820f041a004400d801900c202a200dc017041a083c00884c7004613c43cc84b30cfe007c38f801b0f26257402e89c90c6618fc31a87d90ff61f3c4d0889d0c72143c4ac80df018e01bc2f8857505c206041a789a6803f062c06b87990e6e12cc2638023041e083400881e312ba018c043801f0f26047c2d54083811e026c17f407d821e004203ac0c9019d01ae1bd801080c7024404a80da80c302441c6895d01060062022c00100cd00be05e8010805b024c008402981660042012c0950021006e4ae8086802b063435b4011804a1b4400a80010daa006c00884130c7617843f9401b8002215c36a40158236000436a88570036001436586350c0618cc30480010daa00943688011079e104c4ae80150a1602640408060804b194400286cb0d7e084401286d680370014280801b0a05004632880010daa018c42b863d0bf616fc31f87cf0c661f6400286cb00221ae410080750d2e1af425c86bf042222744d086d701be07ec36680c300fa1b140f7802905aa04d446988230cce0d7432082708053029c01440118d7e084436b802d00221b42016c0050d96009605880cf0c1d004635f82110dae078c00086d50862215c31d85e10c7e15fc3e786330ff61f6400286cb0d821984110811f005a009425182cd011612cc278850f12c60e5c1d8806f018203540538575131a031400880fd010200ba016c6bf00021b5442b86330ff612cc4ac402588be119422e81e300021b5442b863f0f9e088435f82110dae10c431d85e10c661fec3608661096613c4286850f12c6123c03586c5004a00b446c80d50cce0112035c0010daa12cc2878397000a1b2c03586cd0e9a0292031c0050d96194403140bf817e01a203ac0050d96000436a840f084610bc36880cb0d8901563fd8609082612d4241849f00aa05dc03a885103ca119406940db800a1e6206cc87d01620fc203cc0af03e201e200dc0cd1451005600d8014810f021c00a40d188c20052031c0630029033e4128014819b11cc00a40c988e20052032c065002902de23c8014816b071400a40b188ee0052057c169002902360e0801480c3285c366404b907e18dc3de400985ea1adc0048017098e012c34f820f0d2e0e34033400980120bd435b400980960184358808d08ee00540048416811b0294025406180c2083434f4061802a018400b8423099218ec2f0863d0b7e18cc3fd87d900960214175865d0d420294230845d08e6003c1a4869f09e22564287850d090202c4040808d0d4a0e8405784a303ce0ebc11a869d04e20c2442a40b180960294239808508c2003c42f80bd0d1902be03082d105b2236428740a9925e005200dc085014a118422e8473001e0f7c118801a814b)) (q (ReplayFast.packedGroup 4 0x2610c82110011004e00185690c410046001862100ea033c2b480b700c1002e00182eb005e188403a828f0ad10026001802f0e5e01d42b4801d0061000e00880170006002c0028019004e004c21580350f960d7400380150011004e00380090006009c009840a806b000c231800a806301ac47e4029800e0022013c21700050076017806f0061005605c82ff06060ce405d807d00f203b40b34013883e08040b3400b800613dc005873c80230864001400d8672013c3104007801a001c002801900860d4c006c005003201a4003800d049e017406c806b04321b82006c027002e003425c812c801b01a40578017000e0d74266863f0c6a1f3c3f18013001a08444cc84fc801b00340028743041e028c110801103a601940464013800a006406b8017099a18cc3ec896d0c7e1f3c3fd8007001a0d7427584e50e861d8c00a84f509e626840fc8221003a071c3ee8092801b001400c81350129002e10887b0800f001400c80bf00d215a40148007000a006405f80d7060600d4000800d0422002c0c589848017001400c8069017e15a439e87410606091c398842907da18d4301863f0f9e18cc3ec871309721cb433880bb006e08c400988d300ae011c1e783d30016056c0fe856b0ade060201bc11f024e01f201ac353005301a40028019017e) (q (ReplayFast.packedGroup 3 0xd7400940078046001c00b8028800f002439580e90036000400380290016021401f400b800e25742d78501001600440074007800e1d7c00a86df096600a400f8745086a1f1401986328007008400e806d0005001e000800680070364001402580e2000a010c0b1000500760678002802f0084001401188de000a005c4750005001e00380090e561edc35b80150dea007c3ba80b90972145c0058017042a0042005c1e3086a1a4c41f804b0c6618ec3eb848709021fec2f0812f024a00ec04483ad009a002a004c2170011005e05c8083011e009401680870056027404f885d00e60ea200ac003007a21640b2806d07dd) (ReplayFast.packedGroup 1 0x28019005202e4000808f004900060008003042a001a000c029000e02e400080090f6e04bc0068775106e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h44 h56 h58 h63 h89 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z1434 90),Z2619,Z3775⟩,⟨(R u71 (R Z333 u69 69) 71),Z1853,(R u63 (R u56 Z2808 56) 63),Z3922⟩,⟨Z652,(R (R Z2167 u105 105) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4006⟩,⟨Z940,Z2368,Z3519,Z4121⟩⟩,⟨⟨(R u65 Z64 65),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2657,Z3829⟩,⟨Z440,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2884 56) u64 64),Z3946⟩,⟨(R u32 Z761 32),Z2252,Z3322,(R Z4042 u91 91)⟩,⟨Z1018,(R u63 Z2401 63),Z3614,Z4144⟩⟩,⟨⟨Z155,Z1735,Z2683,Z3866⟩,⟨(R Z488 u73 73),(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57),Z3966⟩,⟨(R Z809 u96 96),Z2268,Z3385,(R Z4062 u93 93)⟩,⟨(R Z1123 u94 94),Z2480,Z3660,(R Z1123 u94 94)⟩⟩,⟨⟨Z247,Z1788,(R u56 Z2757 56),Z3897⟩,⟨(R (R Z569 u28 28) u44 44),(R Z2061 u120 120),(R (R Z3102 u122 122) u123 123),Z3986⟩,⟨Z903,Z2333,Z3443,Z4098⟩,⟨(R u32 Z1199 32),(R Z2563 u58 58),Z3733,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1445 u91 91) u96 96),(R (R Z2644 u113 113) u123 123),Z3784⟩,⟨(R u7 Z341 7),Z1869,(R u63 Z2817 63),Z3928⟩,⟨(R u30 Z671 30),Z2188,(R u63 Z3225 63),Z4010⟩,⟨(R (R Z969 u81 81) u91 91),Z2372,Z3574,Z4127⟩⟩,⟨⟨(R u65 Z70 65),(R u37 (R u1 Z1677 1) 37),Z2661,Z3833⟩,⟨Z455,(R u37 Z1910 37),(R u57 Z2921 57),Z3950⟩,⟨Z771,Z2256,Z3327,(R Z4047 u91 91)⟩,⟨Z1022,(R Z2434 u127 127),Z3618,Z4150⟩⟩,⟨⟨Z159,Z1754,Z2693,Z3875⟩,⟨Z500,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3970⟩,⟨(R u1 Z823 1),Z2276,Z3397,Z4082⟩,⟨(R u7 Z1139 7),Z2485,Z3670,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z303 7),Z1814,(R u56 Z2767 56),Z3901⟩,⟨Z582,(R u57 Z2076 57),(R u57 Z3111 57),Z3990⟩,⟨(R u90 Z907 90),Z2342,Z3469,Z4105⟩,⟨Z1220,(R (R Z2588 u113 113) u122 122),Z3752,Z1220⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u32 (R u30 Z1504 30) 32),(R u56 Z2648 56),Z3791⟩,⟨(R u71 Z366 71),(R u101 Z1890 101),(R u56 Z2863 56),Z3934⟩,⟨(R u7 Z710 7),(R (R Z2217 u105 105) u123 123),(R (R u63 (R Z3235 u31 31) 63) u64 64),Z4015⟩,⟨Z974,Z2376,Z3579,Z4133⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1712,(R u56 Z2665 56),Z3854⟩,⟨(R u90 Z478 90),(R u101 Z1936 101),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3954⟩,⟨(R u32 Z775 32),Z2260,Z3335,(R Z4053 u93 93)⟩,⟨(R Z1046 u5 5),Z2444,Z3644,Z4156⟩⟩,⟨⟨Z163,Z1759,(R u37 Z2712 37),Z3881⟩,⟨Z515,(R u56 Z2023 56),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3974⟩,⟨Z865,(R u37 Z2291 37),Z3424,Z4088⟩,⟨Z1177,(R u57 Z2493 57),Z3710,Z1177⟩⟩,⟨⟨(R u71 Z319 71),(R Z1839 u44 44),Z2786,(R Z3907 u93 93)⟩,⟨Z594,Z2135,(R u63 (R u57 Z3118 57) 63),Z3994⟩,⟨Z917,Z2353,Z3500,Z4109⟩,⟨(R u90 (R u89 Z1322 89) 90),(R (R Z2592 u113 113) u122 122),Z3757,(R u90 (R u89 Z1322 89) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u30 Z1516 30) 32),(R u56 Z2652 56),Z3823⟩,⟨(R u1 Z389 1),(R u101 Z1896 101),(R u56 Z2878 56),Z3940⟩,⟨(R u71 Z742 71),(R Z2221 u123 123),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4038 u91 91)⟩,⟨(R Z992 u28 28),(R u63 Z2385 63),Z3599,Z4138⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1727,Z2676,Z3861⟩,⟨(R u90 Z482 90),(R u101 Z1940 101),(R u57 Z3003 57),Z3960⟩,⟨Z780,Z2264,Z3353,(R Z4057 u93 93)⟩,⟨(R u30 Z1087 30),(R (R Z2460 u44 44) u64 64),Z3653,(R u30 Z1087 30)⟩⟩,⟨⟨Z183,Z1763,(R u101 Z2736 101),Z3885⟩,⟨Z547,(R u56 Z2030 56),Z3098,Z3980⟩,⟨Z880,(R u101 Z2317 101),Z3433,Z4092⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2541,Z3718,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1844 u44 44),Z2798,Z3916⟩,⟨Z618,(R Z2142 u58 58),(R u30 Z3168 30),(R Z4001 u93 93)⟩,⟨Z926,Z2361,Z3509,Z4115⟩,⟨(R (R (R Z1363 u25 25) u28 28) u31 31),Z2613,Z3761,(R (R (R Z1363 u25 25) u28 28) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u90 Z1435 90),(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨Z334,Z1865,(R u63 (R u56 Z2811 56) 63),Z3924⟩,⟨(R u30 Z664 30),(R (R Z2168 u105 105) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4007⟩,⟨Z943,Z2369,Z3524,Z4122⟩⟩,⟨⟨(R u65 Z65 65),Z1659,(R u56 Z2658 56),Z3830⟩,⟨Z444,(R u37 Z1906 37),(R (R u56 Z2885 56) u64 64),Z3947⟩,⟨(R u32 Z764 32),Z2253,Z3323,(R Z4043 u91 91)⟩,⟨Z1019,Z2404,Z3615,Z4145⟩⟩,⟨⟨Z156,Z1749,Z2687,Z3868⟩,⟨Z493,(R u37 (R u7 Z1974 7) 37),(R u57 Z3014 57),Z3967⟩,⟨(R Z810 u96 96),Z2269,Z3386,(R Z4063 u93 93)⟩,⟨(R Z1127 u94 94),Z2482,Z3663,(R Z1127 u94 94)⟩⟩,⟨⟨(R Z269 u5 5),Z1791,(R u56 Z2764 56),Z3898⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 Z2067 57),(R Z3104 u122 122),Z3987⟩,⟨(R u90 Z904 90),Z2335,Z3445,Z4099⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2565 u58 58),Z3742,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1473 u25 25) u31 31),(R Z2645 u123 123),Z3786⟩,⟨(R u7 Z343 7),(R u37 Z1875 37),(R u63 Z2824 63),Z3929⟩,⟨(R Z699 u94 94),(R Z2191 u44 44),(R (R u63 Z3232 63) u64 64),Z4011⟩,⟨Z970,Z2373,Z3575,Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1678 1) 37),Z2662,Z3835⟩,⟨Z458,(R u37 Z1913 37),(R u57 Z2923 57),Z3951⟩,⟨(R u32 Z772 32),Z2257,Z3328,(R Z4048 u91 91)⟩,⟨Z1023,Z2435,Z3619,Z4151⟩⟩,⟨⟨Z160,Z1755,(R Z2699 u120 120),Z3876⟩,⟨Z503,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3971⟩,⟨(R u1 Z827 1),(R u37 Z2278 37),Z3408,Z4085⟩,⟨(R u7 Z1148 7),Z2486,Z3689,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1818,(R u56 Z2768 56),Z3902⟩,⟨Z588,Z2117,(R u57 Z3112 57),Z3991⟩,⟨(R u90 Z908 90),Z2345,Z3488,Z4106⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2589 u113 113) u122 122),Z3753,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u30 Z1510 30),Z2649,Z3792⟩,⟨(R u71 Z367 71),(R u101 Z1891 101),(R u56 Z2866 56),Z3935⟩,⟨(R u7 Z714 7),(R Z2218 u105 105),(R (R u63 (R Z3236 u31 31) 63) u64 64),(R (R Z4034 u91 91) u93 93)⟩,⟨Z976,Z2379,Z3589,Z4134⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1723,(R u56 Z2666 56),Z3858⟩,⟨Z479,(R u101 Z1937 101),(R u63 (R u57 Z3000 57) 63),Z3955⟩,⟨Z776,Z2261,Z3339,(R Z4054 u93 93)⟩,⟨Z1053,(R (R Z2456 u44 44) u64 64),Z3645,Z4159⟩⟩,⟨⟨Z164,Z1760,(R u37 Z2716 37),Z3882⟩,⟨Z526,(R u56 Z2025 56),Z3095,Z3975⟩,⟨Z868,Z2299,Z3425,Z4089⟩,⟨Z1182,(R u57 Z2497 57),Z3712,Z1182⟩⟩,⟨⟨(R u71 Z320 71),(R Z1840 u44 44),Z2788,(R Z3908 u93 93)⟩,⟨Z595,(R (R Z2138 u44 44) u58 58),(R u57 Z3123 57),Z3996⟩,⟨Z919,Z2356,Z3501,Z4111⟩,⟨(R u90 Z1328 90),(R Z2593 u122 122),Z3758,(R u90 Z1328 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u30 (R Z1525 u26 26) 30),(R u56 Z2653 56),Z3826⟩,⟨(R u1 Z398 1),(R u101 Z1898 101),(R (R u56 Z2880 56) u64 64),Z3941⟩,⟨(R u71 Z746 71),(R (R Z2222 u105 105) u123 123),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4039 u91 91)⟩,⟨(R Z995 u28 28),(R u63 Z2388 63),Z3602,Z4140⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1728,Z2677,Z3862⟩,⟨(R u90 Z483 90),Z1958,(R u63 (R u57 Z3010 57) 63),Z3961⟩,⟨Z785,Z2265,Z3380,(R Z4058 u93 93)⟩,⟨(R u30 Z1094 30),(R (R Z2461 u44 44) u64 64),Z3654,(R u30 Z1094 30)⟩⟩,⟨⟨Z187,Z1765,(R (R Z2748 u113 113) u125 125),Z3886⟩,⟨Z548,(R u56 Z2031 56),(R (R Z3099 u122 122) u123 123),(R Z3982 u91 91)⟩,⟨(R Z885 u26 26),(R (R Z2325 u105 105) u125 125),Z3434,Z4093⟩,⟨(R u32 Z1193 32),Z2551,Z3719,(R u32 Z1193 32)⟩⟩,⟨⟨(R u71 Z330 71),Z1845,Z2799,Z3918⟩,⟨(R Z620 u5 5),(R (R Z2143 u44 44) u58 58),(R u30 Z3178 30),Z4003⟩,⟨Z932,Z2362,Z3510,Z4117⟩,⟨(R (R (R Z1364 u25 25) u28 28) u31 31),Z2615,Z3762,(R (R (R Z1364 u25 25) u28 28) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u90 Z1436 90),(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R u7 Z339 7),Z1866,(R u56 Z2813 56),Z3925⟩,⟨(R u30 Z668 30),(R Z2169 u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4008⟩,⟨Z950,Z2370,Z3528,Z4123⟩⟩,⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1666 1) 37),(R u56 Z2659 56),Z3831⟩,⟨Z447,(R u37 Z1907 37),(R u57 Z2919 57),Z3948⟩,⟨(R u32 Z768 32),Z2254,Z3324,(R Z4044 u91 91)⟩,⟨Z1020,Z2409,Z3616,Z4147⟩⟩,⟨⟨Z157,Z1752,Z2688,Z3873⟩,⟨Z496,(R u101 (R u71 Z1988 71) 101),(R u57 Z3015 57),Z3968⟩,⟨(R u1 Z814 1),Z2270,Z3388,Z4079⟩,⟨(R Z1128 u94 94),Z2483,Z3665,(R Z1128 u94 94)⟩⟩,⟨⟨Z290,Z1799,(R u56 Z2765 56),Z3899⟩,⟨(R (R Z571 u28 28) u44 44),(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z3988⟩,⟨(R u90 Z905 90),Z2340,Z3446,Z4100⟩,⟨(R u56 Z1201 56),(R Z2566 u58 58),Z3743,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u30 Z1502 30) 32),(R (R Z2646 u113 113) u123 123),Z3787⟩,⟨(R u7 Z344 7),(R u37 (R Z1888 u5 5) 37),(R (R Z2856 u120 120) u127 127),Z3930⟩,⟨(R Z703 u94 94),(R Z2193 u44 44),(R (R u63 (R Z3233 u31 31) 63) u64 64),Z4012⟩,⟨Z971,Z2374,Z3577,Z4129⟩⟩,⟨⟨Z87,(R u101 (R u65 Z1692 65) 101),Z2663,Z3837⟩,⟨(R Z461 u26 26),(R u101 Z1932 101),(R u57 Z2924 57),Z3952⟩,⟨Z773,Z2258,Z3331,(R Z4051 u93 93)⟩,⟨Z1024,Z2437,Z3620,Z4153⟩⟩,⟨⟨Z161,Z1756,Z2700,Z3879⟩,⟨Z509,Z2011,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3972⟩,⟨(R u1 Z830 1),(R u37 Z2285 37),Z3413,Z4086⟩,⟨(R u71 Z1158 71),Z2487,Z3707,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1819,(R u56 Z2769 56),(R Z3905 u91 91)⟩,⟨Z591,Z2124,(R u63 (R u57 Z3116 57) 63),Z3992⟩,⟨Z909,Z2346,Z3495,Z4107⟩,⟨(R u90 (R u89 Z1316 89) 90),(R Z2590 u113 113),Z3754,(R u90 (R u89 Z1316 89) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R u30 Z1514 30) 32),Z2650,Z3803⟩,⟨(R u71 Z369 71),(R u101 Z1892 101),(R u56 Z2869 56),Z3936⟩,⟨(R u7 Z723 7),(R (R Z2219 u105 105) u123 123),Z3302,(R Z4036 u91 91)⟩,⟨Z982,Z2380,Z3591,Z4135⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1724,Z2667,Z3859⟩,⟨(R u90 Z480 90),(R u101 Z1938 101),(R u57 Z3001 57),Z3957⟩,⟨(R u32 Z777 32),Z2262,Z3341,(R Z4055 u93 93)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2458 u44 44) u64 64),Z3651,Z4160⟩⟩,⟨⟨Z181,Z1761,Z2722,Z3883⟩,⟨(R (R Z540 u73 73) u91 91),(R u56 Z2028 56),Z3096,Z3977⟩,⟨Z876,(R u101 Z2304 101),Z3427,Z4090⟩,⟨(R u32 Z1187 32),(R u57 Z2499 57),Z3715,(R u32 Z1187 32)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1842 u44 44),Z2796,Z3913⟩,⟨Z598,(R (R Z2140 u44 44) u58 58),(R u57 Z3124 57),Z3997⟩,⟨Z922,Z2358,Z3505,Z4112⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z2594,Z3759,(R (R (R u90 Z1340 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R u56 Z2654 56),Z3827⟩,⟨(R u1 Z405 1),(R u101 Z1899 101),(R (R u56 Z2881 56) u64 64),(R Z3943 u91 91)⟩,⟨(R u71 Z749 71),Z2250,Z3319,(R Z4040 u91 91)⟩,⟨(R Z996 u28 28),(R u63 Z2392 63),Z3604,Z4141⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1729,Z2681,Z3863⟩,⟨(R u90 Z485 90),(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3011 57) 63),(R Z3963 u91 91)⟩,⟨Z797,Z2266,Z3382,(R Z4059 u93 93)⟩,⟨Z1099,Z2464,Z3656,Z1099⟩⟩,⟨⟨Z188,Z1773,Z2753,Z3895⟩,⟨Z551,Z2033,(R (R Z3100 u122 122) u123 123),(R Z3983 u93 93)⟩,⟨(R u90 Z901 90),Z2329,Z3437,Z4094⟩,⟨(R u56 Z1195 56),Z2560,Z3722,(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z331 71),Z1847,(R Z2802 u120 120),Z3920⟩,⟨(R Z621 u5 5),(R (R Z2164 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),Z4004⟩,⟨Z935,Z2365,Z3512,Z4118⟩,⟨(R (R Z1365 u25 25) u28 28),Z2616,Z3763,(R (R Z1365 u25 25) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1440,(R Z2643 u113 113),Z3780⟩,⟨(R u7 Z340 7),Z1868,(R u63 (R u56 Z2815 56) 63),Z3926⟩,⟨Z670,Z2170,(R (R Z3210 u94 94) u122 122),Z4009⟩,⟨(R (R Z964 u81 81) u91 91),Z2371,Z3572,Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R u37 (R u1 Z1672 1) 37),(R u56 Z2660 56),Z3832⟩,⟨Z453,(R u37 Z1908 37),(R u57 Z2920 57),Z3949⟩,⟨(R u32 Z770 32),Z2255,Z3325,(R Z4045 u91 91)⟩,⟨Z1021,(R Z2432 u127 127),Z3617,Z4148⟩⟩,⟨⟨Z158,Z1753,Z2689,Z3874⟩,⟨Z499,(R u101 (R u71 Z1997 71) 101),Z3052,Z3969⟩,⟨(R u1 Z817 1),Z2275,Z3390,Z4080⟩,⟨(R u7 Z1135 7),Z2484,Z3666,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z295 u69 69),Z1813,(R u56 Z2766 56),Z3900⟩,⟨(R (R Z572 u28 28) u44 44),(R u57 Z2074 57),(R u57 Z3110 57),Z3989⟩,⟨Z906,Z2341,Z3449,Z4104⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2567 u58 58),Z3746,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u30 Z1503 30) 32),Z2647,Z3789⟩,⟨Z360,(R u101 Z1889 101),(R u56 Z2862 56),Z3933⟩,⟨(R Z704 u94 94),(R Z2194 u44 44),(R (R u63 (R Z3234 u31 31) 63) u64 64),Z4014⟩,⟨Z973,Z2375,Z3578,Z4132⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 (R u65 Z1698 65) 101),(R u56 Z2664 56),Z3841⟩,⟨Z477,(R u101 Z1933 101),(R u57 Z2926 57),Z3953⟩,⟨(R u32 Z774 32),Z2259,Z3333,(R Z4052 u93 93)⟩,⟨Z1041,Z2439,Z3632,Z4155⟩⟩,⟨⟨Z162,Z1758,(R u37 Z2703 37),Z3880⟩,⟨Z512,Z2022,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3973⟩,⟨Z864,(R u37 Z2287 37),Z3417,Z4087⟩,⟨(R u71 Z1174 71),(R u57 Z2490 57),Z3708,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1825,Z2784,(R Z3906 u91 91)⟩,⟨Z592,Z2126,(R u63 (R u57 Z3117 57) 63),Z3993⟩,⟨(R u90 Z910 90),Z2347,Z3498,Z4108⟩,⟨(R u90 (R u89 Z1317 89) 90),(R (R Z2591 u113 113) u122 122),Z3756,(R u90 (R u89 Z1317 89) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u30 Z1515 30) 32),Z2651,Z3806⟩,⟨(R u71 Z370 71),(R u101 Z1895 101),(R u56 Z2875 56),Z3939⟩,⟨(R u71 Z733 71),(R (R Z2220 u105 105) u123 123),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4037 u91 91)⟩,⟨(R Z991 u28 28),Z2382,Z3596,Z4137⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1726,Z2675,Z3860⟩,⟨Z481,(R u101 Z1939 101),(R u57 Z3002 57),Z3958⟩,⟨(R u32 Z778 32),Z2263,Z3351,(R Z4056 u93 93)⟩,⟨Z1076,(R Z2459 u64 64),Z3652,Z4165⟩⟩,⟨⟨Z182,Z1762,(R u101 Z2729 101),Z3884⟩,⟨Z546,Z2029,Z3097,Z3978⟩,⟨Z877,(R u101 Z2311 101),Z3432,Z4091⟩,⟨(R u56 Z1189 56),(R u57 Z2506 57),Z3716,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1843 u44 44),Z2797,Z3914⟩,⟨Z599,(R (R Z2141 u44 44) u58 58),Z3158,(R Z4000 u91 91)⟩,⟨Z924,Z2359,Z3508,Z4114⟩,⟨(R (R (R Z1362 u25 25) u28 28) u31 31),Z2601,Z3760,(R (R (R Z1362 u25 25) u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),Z2655,Z3828⟩,⟨(R Z410 u25 25),(R u101 Z1901 101),(R (R u56 Z2883 56) u64 64),(R Z3944 u93 93)⟩,⟨Z758,Z2251,Z3321,(R Z4041 u91 91)⟩,⟨Z1017,(R u63 Z2394 63),Z3613,Z4142⟩⟩,⟨⟨Z141,Z1732,Z2682,Z3864⟩,⟨(R u90 Z486 90),(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3012 57) 63),(R Z3964 u93 93)⟩,⟨(R Z807 u96 96),Z2267,Z3384,(R Z4060 u93 93)⟩,⟨Z1121,Z2477,Z3658,Z1121⟩⟩,⟨⟨Z189,Z1787,(R u56 Z2754 56),Z3896⟩,⟨Z557,(R Z2060 u120 120),(R (R Z3101 u122 122) u123 123),Z3985⟩,⟨Z902,Z2330,Z3439,Z4097⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2562 u58 58),Z3724,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u71 Z332 71),Z1852,Z2806,Z3921⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R (R Z2166 u105 105) u122 122),Z3198,Z4005⟩,⟨Z938,Z2367,Z3515,Z4119⟩,⟨(R (R Z1366 u28 28) u31 31),Z2618,Z3764,(R (R Z1366 u28 28) u31 31)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
