import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1712265) (lf 3506487) (lf 9518817198302440767492)) (node (lf 117108525670533) (lf 16846119067) (lf 16644243480) (lf 117108525670533)) (node (lf 125906229436549) (lf 16712016101) (lf 14228652116) (lf 125906229436549)) (node (lf 99517749035156) (lf 827477) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 188423) (lf 15906480325) (lf 3490145) (lf 188423)) (node (lf 7896026205551489900678) (lf 69825498701911) (lf 12886278184) (lf 7896026205551489900678)) (node (lf 8486322024707295297670) (lf 68727060930605) (lf 2031811) (lf 8486322024707295297670)) (node (lf 31339772715033) (lf 17114816747) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 9961593105864873607174) (lf 132505178579089) (lf 3473789) (lf 9961593105864873607174)) (node (lf 14966595743) (lf 15772442787) (lf 13087703092) (lf 14966595743)) (node (lf 1053944579064422562) (lf 62129856897071) (lf 16913129596) (lf 1053944579064422562)) (node (lf 1135009372759752860) (lf 1148555359906676926) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 10134659219) (lf 14967038151) (lf 14362402902) (lf 10134659219)) (node (lf 12013838499) (lf 1908841) (lf 117659958689846) (lf 12013838499)) (node (lf 132504104607917) (lf 1085498367650955440) (lf 139653010145376) (lf 132504104607917)) (node (lf 1614019) (lf 3408153) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1204359) (lf 1695949) (lf 3227975) (lf 1204359)) (node (lf 7822230220957885309074) (lf 53332555767837) (lf 100066027552796) (lf 7822230220957885309074)) (node (lf 30239321546787) (lf 136905372803241) (lf 15436611686) (lf 30239321546787)) (node (lf 1396149973036613654) (lf 16712130791) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 1237127) (lf 647239) (lf 3424615) (lf 1237127)) (node (lf 10330428900450345598984) (lf 140202699612319) (lf 125355600674856) (lf 10330428900450345598984)) (node (lf 92919941079177) (lf 132507057823949) (lf 14228774996) (lf 92919941079177)) (node (lf 12953542837) (lf 2072701) (lf 12953542837) (lf 12953542837))) (node (node (lf 1695889) (lf 14430150867) (lf 3441023) (lf 1695889)) (node (lf 1318945) (lf 130307766132901) (lf 117659824472116) (lf 1318945)) (node (lf 8707655931444491223180) (lf 8855513644349823500462) (lf 125358553464916) (lf 8707655931444491223180)) (node (lf 69823216672799) (lf 70927023743073) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 15944596496403) (lf 1843413) (lf 2031623) (lf 15944596496403)) (node (lf 24741763391523) (lf 62129454227497) (lf 131953610063926) (lf 24741763391523)) (node (lf 132503030800529) (lf 2023635) (lf 16644882534) (lf 132503030800529)) (node (lf 15369609413) (lf 3359011) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 1597603) (lf 1794255) (lf 3178833) (lf 1597603)) (node (lf 47830836387863) (lf 121510733455517) (lf 117658213859356) (lf 47830836387863)) (node (lf 56628540153895) (lf 16040960235) (lf 17047224446) (lf 56628540153895)) (node (lf 135801968320663) (lf 17114783927) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 22541666164741) (lf 1695943) (lf 3457393) (lf 22541666164741)) (node (lf 720660063086346376) (lf 12986944728738600452128) (lf 12886310956) (lf 720660063086346376)) (node (lf 1044931881915957412) (lf 139104127590605) (lf 15301640271) (lf 1044931881915957412)) (node (lf 12953493677) (lf 2089087) (lf 12953493677) (lf 12953493677))) (node (node (lf 1695903) (lf 1744981) (lf 10470088732) (lf 1695903)) (node (lf 106113677910169) (lf 1062975421309026468) (lf 131953475846196) (lf 106113677910169)) (node (lf 12819226791) (lf 62129856946257) (lf 138552693194836) (lf 12819226791)) (node (lf 140200686117047) (lf 3350935) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 46732801187861) (lf 2040033) (lf 85772107743256) (lf 46732801187861)) (node (lf 125905424130211) (lf 136905372803303) (lf 12886425658) (lf 125905424130211)) (node (lf 12148170915) (lf 2056371) (lf 139654083887216) (lf 12148170915)) (node (lf 125908377182341) (lf 3391797) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 13221568645) (lf 1925339) (lf 3539287) (lf 13221568645)) (node (lf 100615985488019) (lf 139103053717661) (lf 138548935098396) (lf 100615985488019)) (node (lf 100617059360931) (lf 16846250155) (lf 15033983072) (lf 100617059360931)) (node (lf 1107986125593821334) (lf 16712122600) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 11342585993) (lf 62128917192781) (lf 3219847) (lf 11342585993)) (node (lf 981886983952629915) (lf 15101206689) (lf 138550008840236) (lf 981886983952629915)) (node (lf 32438747504683) (lf 9298226494919463764140) (lf 16107823216) (lf 32438747504683)) (node (lf 16980123805) (lf 14093889002892771967038) (lf 16980123805) (lf 16980123805))) (node (node (lf 2214731785) (lf 1761367) (lf 1572999) (lf 2214731785)) (node (lf 123708011454609) (lf 1612349146718330918) (lf 12886392886) (lf 123708011454609)) (node (lf 62125695672361) (lf 111225898279995991730552880) (lf 138552827412566) (lf 62125695672361)) (node (lf 140200551833759) (lf 3211535) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 117110136283283) (lf 14967087323) (lf 13087473688) (lf 117110136283283)) (node (lf 99517145063557) (lf 15638257833) (lf 138550948364346) (lf 99517145063557)) (node (lf 12282388627) (lf 1126035161941164210) (lf 12282388627) (lf 12282388627)) (node (lf 15503909063) (lf 3359031) (lf 15503909063) (lf 15503909063))))) (node (node (node (node (lf 1106053) (lf 1908873) (lf 3522871) (lf 1106053)) (node (lf 117110136283269) (lf 9224371956933029675162) (lf 138548666662936) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 136904835899561) (lf 14362869846) (lf 6641602578041397330052)) (node (lf 1396149973103861782) (lf 827445) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 319495) (lf 15906611405) (lf 3514795) (lf 319495)) (node (lf 1253401) (lf 53332690001951) (lf 13087604776) (lf 1253401)) (node (lf 1384489) (lf 132507057873125) (lf 16913031292) (lf 1384489)) (node (lf 31339638497305) (lf 17114816731) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 1187975) (lf 16175079633) (lf 3506557) (lf 1187975)) (node (lf 10671579287) (lf 1876069) (lf 12080242740) (lf 10671579287)) (node (lf 1417261) (lf 140203907735787) (lf 17047347326) (lf 1417261)) (node (lf 1564735) (lf 1148553160883421374) (lf 1564735) (lf 1564735))) (node (node (lf 12013707411) (lf 1761493) (lf 15033491552) (lf 12013707411)) (node (lf 11476983971) (lf 62129454243941) (lf 123157516910646) (lf 11476983971)) (node (lf 132503030833297) (lf 1085497268139327664) (lf 131956697071716) (lf 132503030833297)) (node (lf 1630403) (lf 3424537) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1335431) (lf 1679555) (lf 3342663) (lf 1335431)) (node (lf 7822230220957885309060) (lf 68725987057693) (lf 12886179868) (lf 7822230220957885309060)) (node (lf 56627600613411) (lf 16175145129) (lf 16107700336) (lf 56627600613411)) (node (lf 105015642841255) (lf 16712130775) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 1368199) (lf 778319) (lf 3457383) (lf 1368199)) (node (lf 10330428900450345582600) (lf 8265145767599913156766) (lf 16644374568) (lf 10330428900450345582600)) (node (lf 97318121824393) (lf 132507057823917) (lf 14362001487) (lf 97318121824393)) (node (lf 12953542829) (lf 1711438235534458972) (lf 12953542829) (lf 12953542829))) (node (node (lf 1302663) (lf 14698586323) (lf 3506559) (lf 1302663)) (node (lf 53328528777241) (lf 1062977070778040516) (lf 123157382692916) (lf 53328528777241)) (node (lf 11879702695) (lf 9372026984762097385646) (lf 126458065109076) (lf 11879702695)) (node (lf 106115691405495) (lf 70926889525345) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 15944596496389) (lf 16711950549) (lf 2031751) (lf 15944596496389)) (node (lf 29140078370853) (lf 132506789404901) (lf 16644489270) (lf 29140078370853)) (node (lf 132504104607889) (lf 2023603) (lf 138553901154406) (lf 132504104607889)) (node (lf 15369674949) (lf 3375401) (lf 15369674949) (lf 15369674949)))) (node (node (node (lf 873787397950718084) (lf 1925327) (lf 3359063) (lf 873787397950718084)) (node (lf 47832447000599) (lf 139103322218709) (lf 125354795368476) (lf 47832447000599)) (node (lf 100616656707747) (lf 16846266603) (lf 1695939) (lf 100616656707747)) (node (lf 855784546461073558) (lf 16577781975) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 22541666230281) (lf 1827023) (lf 3482023) (lf 22541666230281)) (node (lf 32437673631771) (lf 12987084341976450695200) (lf 116559775957036) (lf 32437673631771)) (node (lf 1044928033423917192) (lf 139104127590573) (lf 15302516836) (lf 1044928033423917192)) (node (lf 12953493661) (lf 1720445434923434078) (lf 12953493661) (lf 12953493661))) (node (node (lf 1695919) (lf 14295916741) (lf 11275395112) (lf 1695919)) (node (lf 123708011454623) (lf 1062977070777794724) (lf 16644472884) (lf 123708011454623)) (node (lf 16040452263) (lf 111225898279995991999184976) (lf 139652204838996) (lf 16040452263)) (node (lf 140200686117039) (lf 3449251) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 99516071190675) (lf 1843353) (lf 94568200896536) (lf 99516071190675)) (node (lf 125905692565667) (lf 16175145191) (lf 13893058618) (lf 125905692565667)) (node (lf 12148170899) (lf 1859795) (lf 16913465468) (lf 12148170899)) (node (lf 1630279) (lf 3473717) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074183301) (lf 1053962173398220994) (lf 3375457) (lf 11074183301)) (node (lf 118209782145171) (lf 8265136760400524181660) (lf 139648446742556) (lf 118209782145171)) (node (lf 127005875298467) (lf 9224444023324234498218) (lf 15302418532) (lf 127005875298467)) (node (lf 1107989974220062870) (lf 17114833147) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 11342651529) (lf 62128917192721) (lf 3375485) (lf 11342651529)) (node (lf 1286173) (lf 15504023779) (lf 100067638165556) (lf 1286173)) (node (lf 32438613270563) (lf 1957999) (lf 2031695) (lf 32438613270563)) (node (lf 16980025517) (lf 1148555360443678942) (lf 16980025517) (lf 16980025517))) (node (node (lf 5435957257) (lf 188022797295686) (lf 1597575) (lf 5435957257)) (node (lf 8264866511433774596240) (lf 9076870068535266394310) (lf 13087719478) (lf 8264866511433774596240)) (node (lf 106114751783081) (lf 111225898279994892218925104) (lf 131956428636256) (lf 106114751783081)) (node (lf 12953575601) (lf 3244303) (lf 12953575601) (lf 12953575601))) (node (node (lf 99516071190661) (lf 16846135515) (lf 13892780056) (lf 99516071190661)) (node (lf 125906229469349) (lf 136905372803301) (lf 1597632) (lf 125906229469349)) (node (lf 1482805) (lf 1024101) (lf 1482805) (lf 1482805)) (node (lf 8486466157489704943750) (lf 3408183) (lf 8486466157489704943750) (lf 8486466157489704943750))))) (node (node (node (node (lf 1204357) (lf 1044949476048404616) (lf 3522875) (lf 1204357)) (node (lf 6641530511650192507012) (lf 1810525) (lf 94568469331996) (lf 6641530511650192507012)) (node (lf 8412526040113556504708) (lf 15638241449) (lf 15033958496) (lf 8412526040113556504708)) (node (lf 1396146674501730326) (lf 696373) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 581639) (lf 8707854109071898083468) (lf 3539297) (lf 581639)) (node (lf 10330320810210796666888) (lf 69825498701855) (lf 13892911144) (lf 10330320810210796666888)) (node (lf 89464347826477860678582308) (lf 139104127639781) (lf 17047249022) (lf 89464347826477860678582308)) (node (lf 172627486793770) (lf 17114816699) (lf 172627486793770) (lf 172627486793770))) (node (node (lf 1302673) (lf 16174948497) (lf 3359103) (lf 1302673)) (node (lf 12819095703) (lf 130307766132963) (lf 13893009460) (lf 12819095703)) (node (lf 11611185293) (lf 140203907735783) (lf 117661971955796) (lf 11611185293)) (node (lf 69823216705591) (lf 70927023841393) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 7748434236364146507923) (lf 2040023) (lf 15301927012) (lf 7748434236364146507923)) (node (lf 8338730055520019054755) (lf 57731273498665) (lf 125356540198966) (lf 8338730055520019054755)) (node (lf 106114751733905) (lf 2056439) (lf 16644866148) (lf 106114751733905)) (node (lf 1728707) (lf 3490073) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335443) (lf 1794253) (lf 3162443) (lf 1335443)) (node (lf 1237015) (lf 139103322218715) (lf 13087506460) (lf 1237015)) (node (lf 30239724216359) (lf 16712016041) (lf 2031808) (lf 30239724216359)) (node (lf 100617327796375) (lf 16712130743) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1630343) (lf 909391) (lf 3506535) (lf 1630343)) (node (lf 88520954929289) (lf 1843297) (lf 138549740404776) (lf 88520954929289)) (node (lf 128104984289447) (lf 139104396091597) (lf 14362992726) (lf 128104984289447)) (node (lf 12953542813) (lf 16980484317) (lf 12953542813) (lf 12953542813))) (node (node (lf 1433735) (lf 14295916691) (lf 3539327) (lf 1433735)) (node (lf 53328528744465) (lf 1062977070778040484) (lf 125356405981236) (lf 53328528744465)) (node (lf 16040468655) (lf 9372022478413690945710) (lf 131955623329876) (lf 16040468655)) (node (lf 106115691372719) (lf 3187075) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 29139004497941) (lf 2040021) (lf 16912539772) (lf 29139004497941)) (node (lf 29140078338053) (lf 136904835916005) (lf 138550679928886) (lf 29140078338053)) (node (lf 7084346957107568115856) (lf 2056419) (lf 16644964464) (lf 7084346957107568115856)) (node (lf 15369543813) (lf 3457321) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 10000343173) (lf 1794243) (lf 3424599) (lf 10000343173)) (node (lf 100615582834835) (lf 139103053717709) (lf 131951865233436) (lf 100615582834835)) (node (lf 100617059377319) (lf 15906726059) (lf 14228676692) (lf 100617059377319)) (node (lf 1107989974220161190) (lf 16577781943) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 11342520453) (lf 1958095) (lf 3252619) (lf 11342520453)) (node (lf 32437539397651) (lf 12987084341976450596896) (lf 125355869110316) (lf 32437539397651)) (node (lf 1044931881915957384) (lf 8855504637150434525356) (lf 15436734566) (lf 1044931881915957384)) (node (lf 16980123829) (lf 1720445434923434046) (lf 16980123829) (lf 16980123829))) (node (node (lf 927837191354318982) (lf 14832804037) (lf 12080701492) (lf 927837191354318982)) (node (lf 106113677893777) (lf 1892455) (lf 138550545711156) (lf 106113677893777)) (node (lf 16040583343) (lf 111225898279995991999184944) (lf 125358687682646) (lf 16040583343)) (node (lf 140200686117023) (lf 3482023) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 117108257235091) (lf 2039961) (lf 98966247473176) (lf 117108257235091)) (node (lf 125906229436579) (lf 16712016103) (lf 116560715481146) (lf 125906229436579)) (node (lf 12550856883) (lf 1859763) (lf 17047683198) (lf 12550856883)) (node (lf 12027664488512300269574) (lf 3506485) (lf 12027664488512300269574) (lf 12027664488512300269574)))) (node (node (node (lf 13221666949) (lf 7315529805) (lf 3408225) (lf 13221666949)) (node (lf 118209782210711) (lf 1826911) (lf 98967321215016) (lf 118209782210711)) (node (lf 127005875364007) (lf 1941613) (lf 16107724912) (lf 127005875364007)) (node (lf 31339772813353) (lf 16980599019) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 6198790635083801870468) (lf 12396716465226540220432) (lf 3391869) (lf 6198790635083801870468)) (node (lf 10537312397) (lf 15772459235) (lf 102266661453876) (lf 10537312397)) (node (lf 837765199746654370) (lf 62129856929895) (lf 2031823) (lf 837765199746654370)) (node (lf 16980025501) (lf 1148555360443678910) (lf 16980025501) (lf 16980025501))) (node (node (lf 10805715081) (lf 188022797295638) (lf 1695879) (lf 10805715081)) (node (lf 1306066984232058915) (lf 9076870068535266394278) (lf 13893025846) (lf 1306066984232058915)) (node (lf 132503030849705) (lf 132507192107217) (lf 16644833376) (lf 132503030849705)) (node (lf 106115624206496) (lf 3326223) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 117108257235077) (lf 14832853147) (lf 116558433779736) (lf 117108257235077)) (node (lf 125905424130181) (lf 16175145189) (lf 1572943) (lf 125905424130181)) (node (lf 1387139475112755220) (lf 1024085) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1712325) (lf 3424567) (lf 1712325) (lf 1712325))))) (node (node (node (node (lf 1597573) (lf 12175328519692063703106) (lf 3547567) (lf 1597573)) (node (lf 7822122132367603810436) (lf 53332555816989) (lf 98966515908636) (lf 7822122132367603810436)) (node (lf 1368103) (lf 16712081641) (lf 15302393956) (lf 1368103)) (node (lf 11437260579666835849238) (lf 17114800375) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 1122439) (lf 663631) (lf 3359079) (lf 1122439)) (node (lf 10330428900450345598996) (lf 123710025195679) (lf 116559507521576) (lf 10330428900450345598996)) (node (lf 97318121824421) (lf 139104396091621) (lf 14227767375) (lf 97318121824421)) (node (lf 172627486793754) (lf 9372081034554964132026) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 1433745) (lf 8855446076609906966672) (lf 3383707) (lf 1433745)) (node (lf 14966579351) (lf 130307497681061) (lf 116560312827956) (lf 14966579351)) (node (lf 15906218149) (lf 140203907735727) (lf 123159530176596) (lf 15906218149)) (node (lf 69823216672815) (lf 70927023841377) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1220629) (lf 1761433) (lf 16107233392) (lf 1220629)) (node (lf 1351717) (lf 62129454243881) (lf 126456051843126) (lf 1351717)) (node (lf 132504104607913) (lf 2023651) (lf 138553766936676) (lf 132504104607913)) (node (lf 1859779) (lf 3522841) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597587) (lf 1925325) (lf 3195211) (lf 1597587)) (node (lf 47830433718291) (lf 139103053766869) (lf 116558702215196) (lf 47830433718291)) (node (lf 56628003282983) (lf 7449976939) (lf 16913006716) (lf 56628003282983)) (node (lf 135802505322663) (lf 17114783975) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 1122313) (lf 1712335) (lf 3375473) (lf 1122313)) (node (lf 10805780631) (lf 12987084341976450695248) (lf 98967589650476) (lf 10805780631)) (node (lf 792726454291169416) (lf 132507057627309) (lf 15034081376) (lf 792726454291169416)) (node (lf 16980123835) (lf 139105000063196) (lf 16980123835) (lf 16980123835))) (node (node (lf 1433759) (lf 14698569875) (lf 10201653272) (lf 1433759)) (node (lf 106113677910173) (lf 1044961022799544484) (lf 126455917625396) (lf 106113677910173)) (node (lf 11745452199) (lf 1974385) (lf 16644735060) (lf 11745452199)) (node (lf 106115691372703) (lf 3195139) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 46731190542357) (lf 1745049) (lf 17046757502) (lf 46731190542357)) (node (lf 99517145063587) (lf 15638257893) (lf 139650191573046) (lf 99517145063587)) (node (lf 12282405043) (lf 2056403) (lf 138554572243056) (lf 12282405043)) (node (lf 125908377247941) (lf 3375413) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074084997) (lf 1925315) (lf 3490135) (lf 11074084997)) (node (lf 100615985504407) (lf 121510330736797) (lf 16644276252) (lf 100615985504407)) (node (lf 127005875314855) (lf 16846282987) (lf 14362894422) (lf 127005875314855)) (node (lf 1107989974220161174) (lf 16577650871) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 92919001391241) (lf 1712209) (lf 3449251) (lf 92919001391241)) (node (lf 120407194820755) (lf 12987084341976316379168) (lf 16644407340) (lf 120407194820755)) (node (lf 1044931881915941000) (lf 9298240007368015970476) (lf 16107044943) (lf 1044931881915941000)) (node (lf 16980123821) (lf 1720445434923302974) (lf 16980123821) (lf 16980123821))) (node (node (lf 1187857) (lf 990909030104334484) (lf 12214919222) (lf 1187857)) (node (lf 106113677861009) (lf 1612349146718330950) (lf 139650057355316) (lf 106113677861009)) (node (lf 1450033) (lf 111225898279995991998988336) (lf 16644751446) (lf 1450033)) (node (lf 140200551833775) (lf 3547567) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 117108525670547) (lf 1117015867253227672) (lf 12886147096) (lf 117108525670547)) (node (lf 95119098552453) (lf 136904835915945) (lf 16644522042) (lf 95119098552453)) (node (lf 12282388643) (lf 1728691) (lf 139654889193596) (lf 12282388643)) (node (lf 12027736546106338197510) (lf 3522869) (lf 12027736546106338197510) (lf 12027736546106338197510)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 3440993) (lf 13221798021)) (node (lf 7895918115861830975622) (lf 53332690034775) (lf 100066832859176) (lf 7895918115861830975622)) (node (lf 8486285992611741450374) (lf 68727060930661) (lf 2031683) (lf 8486285992611741450374)) (node (lf 31339772813337) (lf 16980599003) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 95117487743109) (lf 16174948557) (lf 3416479) (lf 95117487743109)) (node (lf 10805829783) (lf 15369789603) (lf 12886376500) (lf 10805829783)) (node (lf 1053944579064430763) (lf 69826572574823) (lf 16912449615) (lf 1053944579064430763)) (node (lf 16979959965) (lf 1148555360443547838) (lf 16979959965) (lf 16979959965))) (node (node (lf 14027071633) (lf 1540282755446259734) (lf 14228185172) (lf 14027071633)) (node (lf 11208532131) (lf 9076843046387410583718) (lf 116560447045686) (lf 11208532131)) (node (lf 106114751766697) (lf 1085498367919587536) (lf 138553498501216) (lf 106114751766697)) (node (lf 581699) (lf 3375385) (lf 581699) (lf 581699))) (node (node (lf 117110136316053) (lf 14698569883) (lf 125354526933016) (lf 117110136316053)) (node (lf 125906229502117) (lf 132506789388457) (lf 1695936) (lf 125906229502117)) (node (lf 99517816152213) (lf 1024053) (lf 99517816152213) (lf 99517816152213)) (node (lf 1908945) (lf 3473719) (lf 1908945) (lf 1908945))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc941988460833705940ad81cd00aa025c0cd411d872a047206ac2eb0b6d016e06a805a819f059c098405b819e015202cc05b00b20ad2086c30d0731042617185168003043408480008be70e2c2ed43b7876e103c159451783be0cfc28b45cf861a13021a0c0bf01820d022e2c38d0b1b0c0c1cc4583805e04d22bfc0cb0afd160607d82cc86e310442c0825e86830dc40cb41838682060a28ac40109f3105c12e43b9832a06640e1808d0b060ee21ecc38d079d0bde2078410829b0d8c1af814d06990b5e1c482f70731022e1ec82d681130224002808a89ef097428a80a689e30afc07a85ae897b032c053441f883e13d41be84f9070a12f40da84f088730c04165441f84da13da0b4c3e70872101a0aec16902b90f460b7819483eb0b6416b810f07a207d208ec1cd032a065c08e85ce812305dc0bc81e0811f0244047800087c70f8c20f441185420eca12dc413088a096c20883b28ac706842914439882e1002157c439055d14960b7818086b7068426c433d82e605c422c423986b60d5411d82390679148e0e285c10b0a0f9a127c24f02e60de21a1c34307420eea290c1d10b89114e0b9845288df15040088007001e116a196c327075d004e1968327066214e40088007001e004a196c5630a660cb4008800708dd14760da81bd09150d66113822d06b1079e0f281e706f1146e138855e8a330cfc1d945178b1a0d52260c38d073110460f9833b05b508f61c684c0840f08f4103841088db0cc419284c508d9145620983de8a270e3427dc301073110261d9858104b50ed60da847683bf0cfc1da4041808210240ef44db87161306183839888c3001c23044a38372125a246c1b7096d037609d80dc88f309942a2446f801e10aa236c011001e001c22342f185e20e62232c387077d118e0da84ca88c300440078458827304e40004223857a0de2110c2230442095a22fc37704ad004e233801288bb118c289445b88da13ea227c44f08f1116623584da88a7115c260445188b2128a223c455091910d622f851488671184223443188a210d2215c4650865108e23784308463114c215421b88ba086a0f1c02d03c507ee11881fa83ef117421141df8452077a0fac22903e9077e0ef81f683eb077c0fa421b88b6086a008c0110435001e003821a801f003c10d40138a3a004a289c519002513ee291801288f311e400944db8a42004a260c4db0025128e27d8012891b130400944478a2e004a21ac48d002510ce28d801288631494009442b8946004a211c5130025085610a801283c7078c00941e583ca004a105c20b002507860f0801283cf079c0094409886a102220bc423082d0fa6219843087b710cc21540dd888e0fa406e404187b601022e6c3c90b99179618585e4847b089c11e41f7804a07da0fac02503e900f6013803c848f08bc123409f8052027a050c0290141047e015811e869308d41a44121805604821a5c23506950aae11982aa83f7078c0fd434d846a0d322f8c1d103b9101e049825c880b101c20245ef857e03922f6c09b032d17ae1cb809d032d0dc61b883be8b7f065c0ca80970b7d17a608a81948b4b023412e41cd839e073402a43c382ca169218bc39107820efc11a8371062e065408b834883af075c0ec805487830f0c1b283c08baf00d42eb45e781fa0b322f2c169082b00e409a43d38126032c12e82b307a610522efc32d075d10fe0c98129030110de089843e87cf024c0c142b781960ada1f1c43707c50f5e1eb83e687db0e6c1f6855304da15d2055c3e101550fb61cd85df0a210f561ea83ec8bbf06d42ef45e3836a14422f0c3650731177e1cd838509ad02b6056812e829f0c2c1b1414182260652071c14f01c605021f2c42307c917760f682ce8bb70bec1cc45d5851e1752209c4470825176606b816503b9175e07e81328bab092c12b45d3857607ac17782ce8ba303f40f882ce8b9f025c02a415d82ba0152206c323079b0af41654207879a103410345cd867e0a841dc45cb82a6053409a45c9838a060a2e3c1eb059517161c881968b87141c193850a8b830a841db442783a6075402a43d987b2109a2dfc11500a916f61c2837f0aa116ee26985b9870a153a2dac5b5098e0e0426645b785760b2a2dac383070a15222d9c367059916c6136847c8b5f07ac16745ad83a20e441de45a7822a169c0e685ab86d6066a2d4c11302ee064a2d3c1cd032516960ad805481bf04dc09a80df0209168e13a846a8b4306d42b943d387a6107a2cfc1f905bd164e03c85928b3b06d42b7459b84ea143228ac5150025166622f852900a9165e13a859584de153a2c9c24d00c916460b3813484cf09d413385568b1f059c1b044398766103e222841a87f315e41f543d9888e10ba1a0c0a707f2111c1ef433d86820cf4020820707b210e4207443f832a0664062809e84a70dcc12982ce85db0e2417683988843108c210443d887a10fc20e458d888a10ba214c4370851100e1eb84028b170c0c166458983e20b42222c4470889161e15082b28b0b11241fec43707f9160e12e85818892102e21b841487ef044416c43f187ae0fda1f0c3f1087e0f821eec1d1077d0f46205804107a20f722bfc28b056515f621f843c8af7111c2134579888e0fe21e7c309073100060008041079e10e41ec429f870e0e6210bc21700250a1e143829f0565) (ReplayFast.packedGroup 6 0x14ba0b0c1610a790126252853d09fe09c4297827508f6012426e8235098a09b413285290a5a0b0c2a1821f09d20e6c1be85408587004c1e481518ac60542024c0490a8608d4262816f098209c4297838d0026099417a852d0a6a060c1808532846b09b41c28528845f09942964169854205a2009c5390a7a08d41178013060e0d7a119c0eb02f905b608881868027004c29e4049846608d422540138a72084410980490a66004c1c3816184da0df4294405385f61302024c43d0a72058418382c30426082419c812300a60124117823506c205b4229c383036a13120b0c539045e08d427f8161060e0d82225c1d1078110f62528539087a08bc11a858f09fd10f6184853c87c30afc1f0442d843e08d411983bb0a850f86078858a87730f840be4353810e0d4a0b8c17108a50ed6066803301510e1e194832308dd0d6614783ae847300dc05841d9872207620c1c3c90771033e1ac8238811f09d40674023833e060a000c02300010086010808e868300242fb41d983b20d0216fc30508590b7618283b4855f0e342d540d5864e03520fdc53d08c100b601681fa84ef09b42a9838509ae0df4270421f870e09b42a9821f09ae178c1be8576843f0e1c0f9c26d070a154a094c0930979042624e84ef087a134425583830aca11ac28683c9055a0d3c05182df05ba0c140f9856903f60cfc28c844b082e108408480f101fa116410f81290072081413b8237049a0abc15a82850196095c03b8496825303f4078845908d614340f981fb060a155c29e82ad039a15841b384e30ab6091c10281290b4a064a10fc1eb0b750426182846b01460b8c10f85710212158422c457186ce16bc2dd456188d614f40e684e7022a17da2adc3310a370dfc2b9421f860a07b4216821f05a5139e2738195099705e422c42dd893a0b721b8c3970a7a11ac18282e30bee127c22c83750bb90b8e0b285b685bf1274150855705bb098c2dd41f9810211620f9c53d08d6045c17c81f90aae07cc0e6803902ca04d20f9c39503260654046837505be0b740f9833b06e107e617c8395022e07e417182df02ca056c26544ef893a134a171c11705f20b8c2cf44e7860a175a171c37506ce045c17c82e289c70c1416543cd83d60c141e644d18346134a265c375093f07342f58054893b10f413684c1060216d2243c0a3010d10f60518353010e10de269819f09d50d4e1a984bb034212721a9c19f0346127a084c00d021106660cc80c503290806107820080330064097408b81160d4a0a0c0090006002c2284029805200ac0cc4121887a0eaa084c177086d02960bb8140810f173c0528121010e0c3414f84ee814b048404385cf014a09b41c2860a814b048404385cf0bf204241328603014a09b426340a589760ec41be84d5090e0f24268816703720292243c37d09aa12ec15084f90372121a216c03503da0812171c609032a04d401c81cc8213173c090808704e2132a083c33f063e0b8c0848355038610bc0ca857b020e17ea090c087024211d21e9c1af083d0ed601a80fd026d087e10f8246824309b41c2847c810f021c09083b50905042618f81088243021c1be85b0810f0c342608087069e0c34090839904e20e1c1e983c90a0a06d42ad43d38ac214441e584e082430c3409083d3085a0a7c270c1b50aed0f4e090826d07a510b614f851087a70c3414f837d0aa50486090860702420ea413283d3085a06a420f81c504e209b42a281b3091e151c06585fc885b0c34280839906ce138407d842c89c316bc216c37b0a0d0f4e1be812082a306a420f4121824205440da82f784da14020a8c26d0aa10486043812104ca0544287851b0ab20a8420381a90816107c2248153838a17020a8c0870242099413882f702a206d4282415182a2054a17bc1b50a05080610c829a82a70a841e9851c82a30a2428e412184ca1384276812104da09c426f84e301960a8416b84e702a20cfc17b82b282a30a24090c1bd0911021e186839906ce09b409080870a1e14041c085070b861602043c0870b39048613681210b06021e1868399070e09c416b84c1010d0486136837d0a99033e1868399070e09c416b84c10a2215c4043c167010e03bc09081350bca08041b0836306220d340278155019d04860a98121048a013c0a880cf83ba06cc06d408782ce0c341cc836b04e209b416b84c1019e17d409b8035010d10a620985a487730a84214833f020e0ee2214c33f0bf610b4214808d0892065c0e185cc89df135c0cf84ee8c17137c0cf84c68997132c0cf84e28c13009c01581348c0f09b41be84de8c0b0df41bd85488b070df428041898702141a052c19f061a0994138826d098e132426584d7090e024c15081af00de032c12e841f083207141eb8403031202940838582868f074c1a383bc8bfb151c2a8848f05420a2c1db4585812607142fe85850b8117de0bc85f68c0713840cf84c88c0313140cf84dc8bef07342fb45f98bf213622fbc5f700a913a611a823307751346274819f09a1054e1b1836102a617fe188834c810f06040d98087001a0484027815101b6077227cc28907a510b6150833f0bf613e421645fd838a06222fdc2e305b117e625f819f08ed17de04c81968beb0c342dbc039026d16ae1c883970aea0a842ab455b8ac2157c1e2855a80e301c4036847c832716ac0c945178a7a)) (q (ReplayFast.packedGroup 6 0x9c40a442ed879614da16bc2d7070a149a16bc26d0a7502b60e68115015a169a013c3a3004d05260a4855c85230bf42d7425f860a177206bc16f0b4e035c0e68029087e02c20cdc2f90076066a129c1eb04a6095a118c2bb06f10526136854706fa052210bc34b0731085612681e704a505260a4850484170d2c17a83988293157c0a4846280f705bc03d414984161572013c0270292002a109c1eb01a9006600f801882770c941e640b3827602ca108c02903b904960ac8124841709b41c28546838f07a421c405980360212012c2a102d2024c0e381c904be016401240af84920e241bc4003800602ba0f3c0030729007e001801e81ef000c07b41e5800610b20f0c0030879073600182d68337000c148417180060cd2009c00300250576001819a8283000c109405b8006016a048c00301210476001811c819b000c0ae405580060782026c0030429012e00182168087000c0f2402b8006082a014c0030399009e00182108017000c02a4009861609140f34003805611ac18685a30016000c004817108ba00ac0138141019a108c1e4846b008600a4026804b089e08c41c58433010e148c136841f0b3206bc1be845a84630e64235402b805609b4235402b8016000c004802b0b46113a015c00300160024118802b086508c60058003001200a4021804d009616642288231034205c422e846b069a0bb408884bd06fa10c40dc845a869b002c0018009008601340258599070210aa013c02708cd0b5616a834c85530b5423741a78552069a178c2f1034d09ae13581a685230a440d3414d85aa053206ac0d5034d096e12d81a6823b04740d343938ba6069a08dc11b034d045e08b81a6871f0e3c0d343898726069a1a5c389034d0be617c81a685eb0bd40d342ef85de069a179c2f3034d047e16a811e86930b541a442db85b6069a1a2c345034d0c2616a834a85770aec0d3402d85aa00b2175c2eb034d0bb617681a6819b0a7c235402b84ca11aa013c00b00060024228846b061200ac013859080b3033402c402988ae127c235826d00521154005800900060e1421a417184e211aa014c457000605c4014449f871a11aa1eec37f09a50d360aa834c87370e441cd83dc890f087c08640af85ae02bc2d3446f848a011c18583610bfe053a0d3c569034e133c1c2826d0a950f9e17e85c682e705cc2c941a78ad209b42a58509036a0df42b541a5811e143209cc30507cd02d614583cb08dd02ce0d381a5016602d409c442788260972092c0eb0249023e132808f0a0506f60368128811f142c0de830904e209d4136850508ee021c2808427097e023c26082a109b20df424f8406837b129428484a10a160c1c13a81bd08ee121c1ad44a585e2142a0dec4a5097e130426c81110b3611dc136827104ca14042828503097a122c0de8428897b024c1e183df0af20612100c26d04e20802252c26d084d127e20c850f07ae0f0c28e4487847a142a1adc48706b6128224ec301053d11ee10f839888df0c841d54461848a0d821e1c06f02510cae17f832a872b040407a81e48553174c07a810103c5090605f809e81ef0dd40bc85d1042900fe07b803e843707bc1e140238126008a0a7c245029d079e01c820482930aa41df410b860e0a7a074c21b001e079a06ec0e90216037201fc03f0291058e1208163072904ee09d81a481db03b40be42d383d20b4a05ec1ef044a02f412b445381ce05f2194c4df07b21532055c0ab02f90b4e19482d28897020c03c845887870ca41654395865e0d8a03ac0750785007e00f81e086070e34225407b80f604040c041e7800e00440f34291872a0c0a0ebc39103ad041e1e2810684d70e541354041872e0a42012c025008105d61c8817484730f1c2e040d781ae08e20b8c16f02e1112e1ca8568802b0054097443d861605742168115026110b6185815d0b6e0152052c397014a0a42077c0ef09550cae195836288530df428742cd86020b32213c3850a01016602c80a887cf07b416942d9867e0b621f0c0f502021162178c38905e10b662bd82d8878701f422c431b857a0c6a1c3c37d0ae50d7e12885ba808308a402043418852065a07cc07300f61162077c0ef01f2116219cc017003e081219ac0790106079a191c1ad083d0c660b583628607045c0cd813485af035c068805485870ca419181fa841303f4078845883af00a40eb8208852309542f6845884d7045c05284e683f301dc0fc42238742088a0f8c007020507be0f881ef0436003c00881e084b30a4414b81fa82eb0e940ba837884ab05dc265423586320392009c0130785066e009819a845f004c1a042138026127a02dc01300b50476009811c82bb004c0ae40078026001a007c013001d00460098010839b004c0e641d78026075a108c013084d082600985be80ab004c02a41f7851e0a540fd416184c6155a028c39d073e07ea009c0130a7901261508514802713fc009822f04ea0964024853302c2114c2a0404986be01240b0854104220144181858d0b8a0f842f0836706d60da405083af0bce0b2c0da81b903ee095405c808900c9004e1af84f302c2150402482d70a6a0b0c009834f042608240db83350b1a17141c584dd036a14b40e284c504ea11ec19c838507fa14a4224826b04690d7e0b081af0a810ce626e860107cd0b0e0b085410a860e6c21642358b9a) (ReplayFast.packedGroup 6 0x80c0984035858208d41bc40138a1a01cc00184ab02ce004c0ad8165006a020c089812b024e04b40da84d30706159401d807908b208bc04c836706d216cc0b68517016e01940dc808880f3073c1b8803b003e07b409c8079005a0814198851706ce0dcc12382a7032e0a340618282810712ac03980350026073c0d68193018e030c0da84d307061594182803b003e08240cc83690b66145c1d68282806b00d42ba801302b6059c041852102de025e28d84d28107073c04140358026073c01a8193024e02b404b8564815b0dec2b94097839e15cc01d819706ce05b404840358ae6059c2b683c5067e057c25b83210026055c04c809d0aae00b401a8113031a064422c81070aca0b7c11b8357085e1114208826901230df42a74035813215cc1bd856504120c1401d8133033200d41b385b308b20b3c2f781e9062a0cda041c0c7062d01f6225852480e7143403984aa802b095422f801b002901ce181811705f201cc1e884d3070609ac2b24073839e00a40098414803b0c2c06681e50016007406f403b86ea01e412a401d848a0ce2001c4ab0a1a09d40918003003a03bc2698209006f0e0c2b2401d80e609bc2dd400384ce09cc0cd803b006e000c13a801d03ba059c2b6401d8052076c154856c800709d401d800303ba0074014400383b6000a01dc0830159000e01d80030b2e077400980970b5202c407c835e803b066c01b8575007600740b285d905c604bc0c783050306159201bc01d03ae07442ec401d806e007409780ad0316077203ac0750a9d007600980d1006e025c058836b02ba04b40b78375012201f400e82cf0b6902461b5815d025a05dc0bc816f06ea024422382cf070610aa01bc36b006e04ac0ae41c58ada0f242ba4037815a00dc10840fd860a094a021c24d0085020e0ad81cc80f303f412f402b80f2020c01541ab8aee06d40f984d682db0c142d740d7872e00a42f4814080e701cc04a80d681a70a4c1d740c98a0203242cb847c819303240e384a70a9e071426f816d0a9a034c13283010a8a0a7c0d585530ac609c20e3c54f038a137c0b6854d01a609942c681a904e209d42a2821f09ea0f2423e80870a4507162a7851301a506b60e78099032505b6280817b02d9034e280860501a506ae1cc821f079209c20b6c0490a9d0216042832c829b07f40a6407185e209d4024847d03e205b423e80490216154c0e384a7047a137c0e284f5035a123c03881ff035612ca0ffc11104660fbc2bc81850126136c2a241c78092042c2a9834f0652071427a81af0b7905b623e810b0aa605b4253808704e209942a28169069e0ca20b6c04908fa068c0858553060e0994260854509be05a41384049860e131c02480c9835213d2024c4c707320e2c2a284c109be01240e1827508fa024c085855302da129c04385c907fa11240da8551047209c2024c0c9098e0e641c585450982137c0858553035213d413a847d012605b42538167010e07741b085c900920ae20b6c4c707320e2c2a284c109be042c2a9827508fa0bc4088827103fe1612069c1b50aa1032626383990716151426084df05e2042c2a981c70192129c0d484f5038a09d40b6847c8193130426f810b0aa6059c0ee81b5035203242a884f5038a09d423e80870126172420083fd07ca11240548239005e034c06c85cb0015071e1cc838b0a8a130426f810b0aa60bc40e182d504ea0c4423e816d094e09d4043816708fa0e641c585450982137c085855302d2071a0ffc1b5078e15420b6c093034205b42008271082e07d6150825c83e3021c0d184a6838f0c2c12140f38602130426f847908fa032c03881bd0126008c1ef81c308260dfc2a8801f04ba0a7415084650aa5030602e800a80ab05bc181837880a307ac18685d5001d007e1b280850b1a014402a80f5003d02ce06081dc80ab01440e380f3003f021402a8051073e0e741b6830101660b2c007801e838f01441cf839d03e202ce042805506da071a042c0850a19022e04580b283df022c103400181160002010c08b0041051604581f4810b02140da85ba80ab0e741cf805105920cc4007805508da17841f0405580a20d941cf839d0662001c008833302f6040c2c6851680a30e7c1ce836d00a20514198800f0022001c02a8301059d0516028836d059901461cf836d0a2e01440f482d0817b03d403c802a810b0e741cf81ef06da08b414b839d073e07bc1b682d1044a0dbc0a2800d01ea004414a825704de07fc05e8084844b0e7c1ce836f0036001c14a8256828b0e7c1b7839d06020db40f782d104fe014414a802b04ae07fc03c8225028a040a14bc39f0602145a13fc305073a0e7c0f7836d045b0b2c136822c82a711140a9422d873e145a0f8c01103e108ae13f828106f1022e045853a8453034c005408b852e0994295822905c20c1c18082f50a6e022c2984229852e08ac11682290732102410f4297852e14fc155821f078e09c2155c399052e14fc138830705d9089e17782bb0b8d022e14b853f045a08a4113831f01150a5e16b84c3036a13f2121c24306c502f614b80bc8437083410d41bd833e06f206dc2ad01b50a6e156829a848f0ab41234149855a0aaa06cc0d90291034e0698148851b0a340a4427384e6052215cc2b90291090e1218148854f0a9c0a4429385260522134c26902910c3619285c684e3))) (q (q (ReplayFast.packedGroup 6 0x37a00dc1fb0442006c05e80de80c709b42b682e90aca009401c80630ae501a6137848080c70e4c15d806306f209340f383dc80c70aec1ee80ad0679016607081f900b100e6012826d04a201a42b682e90aca07ac15d8393044e007c28b803904961754137837900b3018c0bf805880d3084c136808b0a190096136850d01da00942b2800d011215ca000c28b078e0a840d0809301a205a42bf806b00d2072420d84250af20f5c000402584d2089c0f5830309d60294286805f01de15cc06a80b70a2e07142ea826f00ce12040d08563004a107c11981a900f903be18184eb014a0f1c1ee826f02a21202076c36704da143417082e505ce15942b685c7064e15cc13783670b8e0c74240805f04d20f1c131855705420f740d98053051604842bf40e384960aec08080f503520cf4225841f04ae0a1413d83ab06f2015421d80a502a613aa06fc37f00f903661c2807c81af151404984de81171594044c1b5010f0e0c03e4005800a014a037c111024a0fac2bd83f680bf144413b857480bb06cc029c49704da123c02983810925014e27d8049092a017424d805304e1017602e8499053e0c04249848b036a036202ec37d04da123a029c38d07160d2c244849104ea02242384049869e023c136807106fa09c41a7808f04ea035c024826d00e2014c02e847f0372124c065806f00be12a404383cf07b20e2c272855501260a8427b405f8092014c02e80d704ea11fc178830709b613042aa84e50542024c0d0805f080d01761a7808f05e2042c17d85db003e0cb4193836703720b2c100814c80a70d3c04780d700920bc413a84830ace014c2f984ed0ab2024c150808b04ba12b420c81a100b9012602480d9870601ca024c34f011e05ec13683810091035e1a7808f021606aa058c0b100e5034e1e5826d034a0df403840b1813a09b428080b108510346065858707c604a2066c1b50a15031e08884bc8187050c19b4005837e0012060c143020502fe0a1813e816f0ccc00240798a9a0df42b74001876a000403c8186816705541a440b183760012057c0ff000902b608082ef0bb902961b2836b06ce0d2c057855681470cfc1e4857b088a0ecc173833f04760a84152814480e301c42a6409f85c2085a04ec1b1000900461318090801f040419e40078022001c00781e2813306f403683b88117173c27682750906021c13680930aa2121c150825d08320f5c20183c30b920c8c24c408985420cfc203840b0892016a041c59b08ed01f603984d280f30724000818480e701cc26b84bf04ea09b4132827108ea131c26482a100f212ec1be8093080e135420c840306a617241e9407980f2144c266407984da0e04263407384da12742da4065852a177a030c1630009017e20c805d8806004a02dc3c90821015e0db8004802b03c400a40398072015a012c3ef07ea104c1f28421004900e6136803880af06e4286403f83e211f201cc1b90a0100de21b8480805b000c275401d85160ada00cc01f0461005615f816c800b001425c84b704da0df4259401382220612002c4b1002a001400a8013096e06e42428019014609b41c280f2803309c425b4015836a12ba009c4b704ea11ca004c2a104b500161c184b48007000c28685a1000612ac0028113001203ec006c37b0ac9002603e8090800712ac00281150a1a004c039800306be153c00481d1002a098c00c800d062e01140a483a3022a08641a485ac803312ac00281150016004c286800903a202cc255800300e6004c2868005001200540e88115062d00560e8835f0a9e044c08a85f100b600640ec800b00be017400a814f03c2051c082801d006e09840164037822a17c40ec800b00b607441c8839b077e0d0c1d183a503f60704071832f007d005617f832b06c604dc19382c702ea0702004c4ab00e6004c2868005002a00dc1af854f03d600e401480090077098c016403982260b7422c835f0a9e07ac2698115014a00b4004822f06ce0f9c193851a806f00dc26940158956000c03980130a1a00141ee8573036e005200cc37706d209341248241032d005608a835f07ba15cc184856d0aea153c2698481002a015c0e281b906be153c2698113035e00641c18373049a092c2b284590412145c2c4401989a6125c240806d02120d7c2a78113022a04f41c185650072007c1af854f022604540ee830500320ebc18d81f68033007c28b80f7003100e61b382af0a3211341f8845302d900661bc8197058e02fc0608136802b0454149800d031e062c01483830072159400f83af0a2e092c1bc82c5058e04da006c08b04520772002c0650b760194255850d002601cc0018481011215cc03c8193013200140bc817704aa003404e8019002a077414c80db052500360bc8083032500160c980d703ba090401d819300c20034002819506ce027c0db81050b8e0cc4028409f860a02b204cc48100f2064c2b98045007204bc09a8305013206541cb809f000a0034056c1b7020902660bc8263013d022e06c81dc80f315cc26980290132179402bc4d303a215d42b9856d038a042403c844d07e2101424681cb083e00a402b81c30ae611a428f84a300da03b40454099805200e409781350706159400f82c901a5022603283dc810709040ee4079838607440ef857480cb12ac286806501f615940da80ac80cb004c255803b825e) (ReplayFast.packedGroup 6 0x12ac00084eb013a05bc065800d0a3e11a400580590116065400e856d016a0c840ac844108860fa421082870afe0a8c067401d800e026c071811f008e013c01a400b800e032c14585870542106c20e83b7082611142be81c304ba14641d5808d0ada0c740cb809b0051000600380cb0a3e01d414581a10222024c000801d079615b404d818508020f9421080a9005e00ec11b823f048a0ac4059800b053a02b4050836706ba034200ec0070a3e024c08881a101960034145818507f60ffc200857d07b60f9421083ab07ee0ed400e8287043a0c3c1a881ee802b025c0488077002a00ac1b3836d06ea05c40c04011802215ca01ac14b01760772015c07701b100a61b380a48033017400c807304da16f200cc05d012d005e1b3836d06ea023c074400f802a014c031807501aa095c12680de800f082c286800f036a001c2dd400f80d6001e137820b000d002606983c90181001e28f80090606005c00340098a3e002400780710ae6005e03a80db018e02bc12585d500720062007c269000e003c03a80db0192038c057844b0ba9003e003807d006e1204275807501b6031c13180af01ce155c2ea808300ce0fbc0be40098a3e0ea4003c51b041614342b9800f00fa0274181800901160f4408d816f000e036c015804300aa005c03080c28013003c03e805d02de002403f807b023a14940d48045013e010c02a8035016e0204014804a806b01ec140804d005302540b9400980ba0c0c24080290aae09a40648008805305bc04e8303019a0924020809f0236039401a80290352011c05f4009819a0f1c14580cb0012106c2c3405580aa021a006c00d010d038e278808681c304ec043402b8056021a06fc209010d005600a80868033006404340db844e021a00fc01f010d03660b6808681ab03f4043407b80f6021a068c3e7010d033615d808681930bbc04340c78726021a057c517010d02962e38086813f03d4043409b85fa021a04cc2cb010d023e15e808681130c9c043407781f6021a03ac1eb010d01a618080868083021c02e816f089614940d4810107c2010404d8173039e027a007c069001e15ca003c08700e20aec17580750112001c16d8379049a069a007c50d00ee01f402e8099011e15b4134808700e2003415d83cb014a0c840ac80b508820fa4113839305de13c40158355001e010c19d8379002e001a052c087015e0e4a04cc05d04d213ac0008160811f021c15d82eb011201d404c816b011d01de043807d095603ec1c9405f854206f4049805e80530e5c0b78029028204641e8405380ee014a043c08704da02941c080c90b69021e052837b0036021c2b940c586fa1652029c05308b103062b980490add009e1c28026810f06d404380a5814a15241368564814b02941c284cc81730e7c1ac40a58aca09b405286050acd02960da8506813301c403a800b000e026204fc22b0101026603a80a480df01f41c282690a9d002e04f80990015015615d8054800f01c41b6806f00c2001c16d40b380de01840fd408f85e6118200dc01b0a19020e209809303e9017e21383de80370bdc00d8385097d006e10582650182087c1388083011e140c02f83cb0a1e147408684a1018a136400d80c680bf140c21480c1043e09c4128804907da1474066829d00be02cc1078219062202e41d740cd810609c427c84d9018b130418081888183020c138808f067e0f24132850305420df4287851d0512032c15980bd881e016a059c05f016602b205dc0bb01b502e605d829a810302ec05c40538102014a03bc07700a502de1d883a680bf0eec02f40ad877e017a052c3bd00bd02861e0805e813f075402f409983a6017a045c1d100bd01d61a2805e80e30e3c02f406f8746017a030c3a100bd01661c8805e80a30674037403d833e0262012c1a30049004e0ce801280570aec056402780e2140200dc35b0a19005e0158220801b0034013807d002e15b417381eb05760e3c1c9801b04960e8c1bc80390baa146a01cc0e104a201d402c401b804e01f400b856d05ce089c28b851a802f009c170812303d61034045803905760afc00d81fb047e0b4c01d80170182018401e401b804e006a01cc3e7064e15cc1ee802781160034170812300a2009c1f3809f0585009e028800d05c2048c1b3836d06ea0afc0b8850d03020db41b3834703d60af415d8101058e00e4013803d03f608fc01d409f89e2112c0f5824b04ae09f413c83a304c60f9c14883e10202093c0b98391071e028402280c5007a00ec1ae83c080a30034170856d05ce0e4c27882bb071e02b411383e1015e010c225833d0442014411180c2811709442cb4089841e086a012c06d0465003600680250a1902160dc805280d70e1c2a7400d813e0b9c03581a5001a01c406c8049019a01e2035c2e7034a009601281b50ae600340484039848a0c62012c5bb001b0b84136850d004a003417282e70aca15b40f5840d007215cc0fb80848073017c01c83dc807700ec102403983d6103413781b509e212042b9844b04c6155c134821504ae0a1401c806384b2014a01cc3c70542147c06580010afe0edc275841b038605bc1a0401b80fa146c1478084801b09a4136805f007215cc286801b001a0f1c0f58393044e0c7416180e307b9006e13680390ae615b417485650726089c031836f0626006c10680c3015e)) (q (ReplayFast.packedGroup 4 0xc0398385000e000c000826500d209d4136800500ae130423e803f09be035c0048487094e0444173801307f20492004c00300d2000413a826504da11f42a284c109be00fc00283c90a460f4a002c027000700040da807d0b7209bc00081b500de00040da85bb000e0004001808500ae007c004851f090201f42b680cb00da098c2ab8005005a00340d180eb004a02ac1f783f507e606bc018803307ca0f5420f80a7024a03740878020800b01b40658093037a00f401183df01ce03ac0e184130956097406c829d06ce02b2001c5bb000e0004004800504c615b41e484690aae120403e800305420214065800b056a028c02b83ef0049002e003833f01790016003800900160004131856d067e155c240807d09d612ac08882e700a20b6400283df0379002603a800101360022005c00101c2098c0918557090201f4016805f001d002600f808900ca026405c8016800300041388573012209a4000c00104ea001c00080690032002c0608483019600442a8828904ca11ec2ac8009067e016c2078586802309b4000400b800e000403480490032034c1bf80b104ca11ec1368079067e02d421d844508220df42a240018ae603142b98091002a025c0088019090212ac2ab800109d605bc00583cb078e15b402c808b003a0652005c0070902) (ReplayFast.packedGroup 0 0x3600040da800304e2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 5 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h58 h60 h92 h94 h100 h108 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u108 (R u100 Z1862 100) 108),Z3578,(R (R u1 Z18 1) u5 5)⟩,⟨Z484,(R u101 Z2322 101),(R Z3957 u60 60),Z484⟩,⟨Z910,(R u100 Z2687 100),(R Z4070 u32 32),Z910⟩,⟨(R (R Z1338 u92 92) u122 122),(R u58 (R u57 Z2954 57) 58),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1937 101),Z3762,(R u7 (R u1 Z99 1) 7)⟩,⟨Z544,Z2388,(R Z3984 u32 32),Z544⟩,⟨Z969,Z2768,(R Z4098 u60 60),Z969⟩,⟨Z1402,(R u121 Z3142 121),Z1402,Z1402⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2053,Z3877,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z740 71),(R u121 Z2532 121),Z4021,(R u71 Z740 71)⟩,⟨(R Z1075 u69 69),Z2813,Z4129,(R Z1075 u69 69)⟩,⟨(R u94 Z1551 94),(R Z3261 u128 128),(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R u65 Z415 65),(R u108 Z2201 108),Z3924,(R u65 Z415 65)⟩,⟨(R u65 Z845 65),Z2647,Z4042,(R u65 Z845 65)⟩,⟨Z1223,(R Z2910 u128 128),Z4152,Z1223⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3433,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1889 101),Z3645,(R u65 Z25 65)⟩,⟨Z489,Z2342,Z3963,Z489⟩,⟨Z919,Z2691,(R Z4074 u32 32),Z919⟩,⟨(R (R Z1367 u25 25) u59 59),(R u121 Z3027 121),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u7 Z1971 7) 37),Z3787,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z571 u44 44),Z2424,Z3993,(R Z571 u44 44)⟩,⟨Z999,Z2791,Z4115,Z999⟩,⟨(R u94 Z1527 94),Z3158,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z2093 121),Z3883,(R u71 Z322 71)⟩,⟨Z758,Z2580,Z4026,Z758⟩,⟨Z1125,Z2855,Z4134,Z1125⟩,⟨Z1572,Z3272,Z1572,Z1572⟩⟩,⟨⟨Z441,(R u108 (R u100 Z2260 100) 108),(R Z3933 u60 60),Z441⟩,⟨Z865,Z2660,Z4046,Z865⟩,⟨Z1227,(R u121 Z2937 121),(R Z4159 u60 60),Z1227⟩,⟨(R u100 Z1750 100),Z3477,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 Z1895 101),Z3689,(R u65 Z33 65)⟩,⟨Z500,Z2362,Z3972,Z500⟩,⟨Z926,(R u101 Z2729 101),(R Z4078 u32 32),Z926⟩,⟨Z1387,(R u121 Z3038 121),Z1387,Z1387⟩⟩,⟨⟨Z155,(R u101 (R u71 Z1997 71) 101),Z3829,Z155⟩,⟨(R Z593 u92 92),(R Z2457 u44 44),(R Z4002 u32 32),(R Z593 u92 92)⟩,⟨(R Z1018 u92 92),Z2796,Z4120,(R Z1018 u92 92)⟩,⟨(R u94 Z1537 94),Z3211,(R u94 Z1537 94),(R u94 Z1537 94)⟩⟩,⟨⟨(R u71 Z331 71),Z2117,Z3898,(R u71 Z331 71)⟩,⟨Z790,(R Z2592 u122 122),Z4030,Z790⟩,⟨(R u71 Z1172 71),Z2862,Z4138,(R u71 Z1172 71)⟩,⟨Z1586,Z3328,Z1586,Z1586⟩⟩,⟨⟨Z459,(R u108 (R u100 Z2266 100) 108),Z3939,Z459⟩,⟨Z894,Z2678,(R Z4050 u32 32),Z894⟩,⟨(R u121 Z1270 121),(R u121 Z2941 121),Z4164,(R u121 Z1270 121)⟩,⟨Z1758,Z3564,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1901 101),Z3724,(R u65 Z65 65)⟩,⟨Z531,Z2374,Z3978,Z531⟩,⟨Z954,(R u101 Z2746 101),Z4090,Z954⟩,⟨(R Z1391 u92 92),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u100 Z186 100),Z2025,Z3868,(R u100 Z186 100)⟩,⟨(R Z649 u69 69),(R u108 Z2479 108),Z4015,(R Z649 u69 69)⟩,⟨Z1025,Z2804,Z4125,Z1025⟩,⟨(R u94 Z1542 94),(R Z3236 u59 59),(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩,⟨⟨(R u7 Z339 7),Z2170,(R Z3910 u32 32),(R u7 Z339 7)⟩,⟨Z804,(R (R Z2616 u49 49) u59 59),(R Z4035 u32 32),Z804⟩,⟨Z1195,Z2884,Z4145,Z1195⟩,⟨Z1598,Z3384,Z1598,Z1598⟩⟩,⟨⟨Z476,(R u101 Z2304 101),Z3947,Z476⟩,⟨Z904,(R u100 Z2683 100),Z4063,Z904⟩,⟨(R u121 Z1277 121),(R (R u121 Z2945 121) u122 122),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z1799 100),Z3572,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u108 (R u100 Z1864 100) 108),Z3579,(R u65 Z19 65)⟩,⟨Z486,Z2325,Z3958,Z486⟩,⟨Z911,Z2688,(R Z4071 u32 32),Z911⟩,⟨(R (R Z1364 u25 25) u59 59),(R u58 (R u57 Z2955 57) 58),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1939 101),Z3763,(R u7 (R u1 Z100 1) 7)⟩,⟨Z546,Z2389,Z3986,Z546⟩,⟨Z970,Z2780,Z4100,Z970⟩,⟨Z1408,(R u121 Z3143 121),Z1408,Z1408⟩⟩,⟨⟨(R u71 Z319 71),(R u100 Z2054 100),Z3878,(R u71 Z319 71)⟩,⟨(R u71 Z742 71),Z2541,Z4023,(R u71 Z742 71)⟩,⟨Z1076,Z2834,Z4131,Z1076⟩,⟨Z1553,(R Z3262 u128 128),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z421 65),(R u108 (R u100 Z2251 100) 108),Z3926,(R u65 Z421 65)⟩,⟨(R u65 Z849 65),Z2648,Z4043,(R u65 Z849 65)⟩,⟨Z1224,(R Z2911 u128 128),Z4154,Z1224⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3434,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1890 101),Z3651,(R u65 Z26 65)⟩,⟨Z492,Z2345,(R Z3965 u32 32),Z492⟩,⟨Z921,(R u100 Z2692 100),(R Z4075 u32 32),Z921⟩,⟨Z1378,(R u121 Z3028 121),Z1378,Z1378⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u7 Z1973 7) 37),Z3789,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z572 u44 44),Z2430,(R Z3996 u60 60),(R Z572 u44 44)⟩,⟨Z1002,Z2792,Z4116,Z1002⟩,⟨(R u94 Z1528 94),(R (R Z3182 u30 30) u61 61),(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z2096 121),Z3885,(R u71 Z327 71)⟩,⟨Z771,(R Z2588 u122 122),Z4027,Z771⟩,⟨(R u71 Z1161 71),Z2857,Z4135,(R u71 Z1161 71)⟩,⟨Z1580,Z3278,Z1580,Z1580⟩⟩,⟨⟨Z451,(R u108 Z2261 108),(R Z3934 u60 60),Z451⟩,⟨Z875,Z2674,(R Z4047 u60 60),Z875⟩,⟨Z1228,(R u121 Z2938 121),Z4160,Z1228⟩,⟨(R u100 Z1752 100),Z3508,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1896 101),Z3716,(R (R u65 Z34 65) u69 69)⟩,⟨Z503,Z2367,Z3974,Z503⟩,⟨Z945,(R u101 Z2734 101),Z4084,Z945⟩,⟨(R Z1388 u92 92),(R u121 Z3039 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z158,(R u101 (R u71 Z1999 71) 101),Z3830,Z158⟩,⟨Z602,(R Z2458 u44 44),Z4008,Z602⟩,⟨(R Z1020 u92 92),Z2797,Z4121,(R Z1020 u92 92)⟩,⟨(R u94 Z1538 94),(R (R Z3232 u59 59) u61 61),(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨(R u71 Z332 71),(R u108 Z2145 108),Z3900,(R u71 Z332 71)⟩,⟨Z794,(R Z2593 u122 122),(R Z4031 u60 60),Z794⟩,⟨(R u71 Z1174 71),Z2880,Z4139,(R u71 Z1174 71)⟩,⟨Z1588,Z3333,Z1588,Z1588⟩⟩,⟨⟨Z469,(R u108 (R u100 Z2267 100) 108),Z3941,Z469⟩,⟨Z897,(R u100 Z2679 100),Z4055,Z897⟩,⟨(R u121 Z1271 121),(R u121 Z2942 121),(R Z4165 u60 60),(R u121 Z1271 121)⟩,⟨Z1765,Z3568,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 (R Z1904 u69 69) 101),Z3758,(R u65 Z69 65)⟩,⟨Z535,Z2377,Z3979,Z535⟩,⟨Z958,Z2748,Z4092,Z958⟩,⟨(R Z1392 u92 92),(R u121 Z3132 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u100 Z187 100),Z2031,Z3873,(R u100 Z187 100)⟩,⟨Z652,(R u121 Z2516 121),Z4017,Z652⟩,⟨Z1028,Z2806,(R Z4126 u60 60),Z1028⟩,⟨(R u94 Z1544 94),(R Z3258 u128 128),(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3914,(R u7 Z341 7)⟩,⟨Z806,Z2641,Z4037,Z806⟩,⟨Z1213,Z2885,Z4149,Z1213⟩,⟨(R u94 Z1634 94),Z3385,(R u94 Z1634 94),(R u94 Z1634 94)⟩⟩,⟨⟨Z480,(R u101 Z2310 101),Z3950,Z480⟩,⟨Z905,Z2684,(R Z4066 u32 32),Z905⟩,⟨Z1288,(R u58 (R u57 Z2951 57) 58),Z1288,Z1288⟩,⟨Z1817,Z3574,Z1817,Z1817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z1867 100),Z3596,(R u65 Z21 65)⟩,⟨Z487,Z2329,Z3961,Z487⟩,⟨Z915,(R u100 Z2689 100),(R Z4072 u32 32),Z915⟩,⟨(R (R Z1365 u25 25) u59 59),(R u58 (R u57 Z2956 57) 58),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1957,Z3764,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z568 u44 44),Z2392,Z3989,(R Z568 u44 44)⟩,⟨Z992,Z2784,Z4102,Z992⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z3144 121),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z2056 100),Z3880,(R u71 Z320 71)⟩,⟨(R u71 Z748 71),Z2568,Z4024,(R u71 Z748 71)⟩,⟨(R u94 Z1119 94),Z2837,Z4132,(R u94 Z1119 94)⟩,⟨Z1566,Z3266,Z1566,Z1566⟩⟩,⟨⟨Z436,(R u108 (R u100 Z2257 100) 108),Z3928,Z436⟩,⟨Z859,Z2651,Z4044,Z859⟩,⟨Z1225,(R u121 Z2935 121),(R Z4155 u60 60),Z1225⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3437,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1891 101),Z3661,(R u65 Z31 65)⟩,⟨Z493,Z2358,Z3967,Z493⟩,⟨Z922,(R u100 Z2693 100),(R (R Z4076 u32 32) u60 60),Z922⟩,⟨Z1381,(R u121 Z3029 121),Z1381,Z1381⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u7 Z1974 7) 37),Z3791,(R u71 (R u65 Z127 65) 71)⟩,⟨Z577,Z2435,Z3997,Z577⟩,⟨Z1003,Z2793,Z4117,Z1003⟩,⟨(R u94 Z1529 94),(R u94 Z3204 94),(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z2100 121),Z3886,(R u71 Z328 71)⟩,⟨Z776,(R Z2589 u122 122),Z4028,Z776⟩,⟨(R u71 Z1165 71),Z2858,Z4136,(R u71 Z1165 71)⟩,⟨Z1584,Z3318,Z1584,Z1584⟩⟩,⟨⟨Z452,(R u108 (R u100 Z2263 100) 108),Z3936,Z452⟩,⟨Z881,Z2675,Z4048,Z881⟩,⟨Z1229,(R u121 Z2939 121),(R Z4162 u60 60),Z1229⟩,⟨(R u100 Z1754 100),Z3512,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1898 101),Z3719,(R u65 Z63 65)⟩,⟨Z522,Z2372,Z3976,Z522⟩,⟨Z948,(R u101 Z2736 101),Z4086,Z948⟩,⟨(R Z1389 u92 92),(R u121 Z3040 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u100 Z183 100),(R u101 (R u71 Z2000 71) 101),Z3854,(R u100 Z183 100)⟩,⟨Z605,(R Z2460 u44 44),Z4011,Z605⟩,⟨(R Z1021 u92 92),Z2802,Z4123,(R Z1021 u92 92)⟩,⟨(R u94 Z1539 94),(R (R Z3233 u59 59) u61 61),(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u108 Z2154 108),Z3904,(R u71 (R Z333 u69 69) 71)⟩,⟨Z798,Z2594,Z4032,Z798⟩,⟨(R u71 Z1175 71),Z2881,Z4141,(R u71 Z1175 71)⟩,⟨Z1589,Z3335,Z1589,Z1589⟩⟩,⟨⟨Z470,(R u108 (R u100 Z2269 100) 108),Z3942,Z470⟩,⟨Z899,(R u100 Z2681 100),Z4056,Z899⟩,⟨(R u121 Z1274 121),(R u121 Z2943 121),(R Z4166 u60 60),(R u121 Z1274 121)⟩,⟨(R Z1787 u36 36),Z3569,(R Z1787 u36 36),(R Z1787 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1908 37),Z3759,(R u65 Z70 65)⟩,⟨Z538,Z2382,Z3981,Z538⟩,⟨Z961,Z2753,Z4096,Z961⟩,⟨Z1396,(R u121 Z3136 121),Z1396,Z1396⟩⟩,⟨⟨Z188,(R Z2034 u36 36),Z3874,Z188⟩,⟨(R u94 Z695 94),(R u121 Z2519 121),Z4018,(R u94 Z695 94)⟩,⟨(R Z1070 u69 69),Z2807,(R Z4127 u60 60),(R Z1070 u69 69)⟩,⟨(R u94 Z1545 94),(R Z3259 u128 128),(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3920,(R u71 Z365 71)⟩,⟨(R (R Z833 u25 25) u49 49),Z2642,Z4040,(R (R Z833 u25 25) u49 49)⟩,⟨Z1215,Z2888,(R Z4150 u60 60),Z1215⟩,⟨(R (R Z1657 u92 92) u128 128),Z3390,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨Z481,(R u101 Z2311 101),Z3951,Z481⟩,⟨Z906,(R u100 Z2685 100),(R Z4068 u32 32),Z906⟩,⟨(R (R Z1309 u25 25) u30 30),(R u58 (R u57 Z2952 57) 58),(R (R Z1309 u25 25) u30 30),(R (R Z1309 u25 25) u30 30)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z3575,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R Z1888 u5 5) 37),Z3620,(R u65 Z23 65)⟩,⟨Z488,Z2333,Z3962,Z488⟩,⟨Z917,(R u100 Z2690 100),(R Z4073 u32 32),Z917⟩,⟨(R Z1366 u59 59),(R u121 Z3026 121),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u7 Z1962 7) 37),Z3784,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z569 u44 44),Z2412,Z3990,(R Z569 u44 44)⟩,⟨Z997,Z2790,Z4114,Z997⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3155,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z2061,Z3881,(R u71 Z321 71)⟩,⟨(R u71 Z749 71),Z2574,Z4025,(R u71 Z749 71)⟩,⟨(R u94 Z1120 94),Z2841,Z4133,(R u94 Z1120 94)⟩,⟨Z1571,Z3267,Z1571,Z1571⟩⟩,⟨⟨Z440,(R u108 (R u100 Z2258 100) 108),Z3932,Z440⟩,⟨Z864,Z2654,Z4045,Z864⟩,⟨Z1226,(R u121 Z2936 121),Z4156,Z1226⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3439,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1892 101),Z3663,(R u65 Z32 65)⟩,⟨Z497,Z2361,Z3971,Z497⟩,⟨Z924,(R u37 Z2703 37),(R Z4077 u32 32),Z924⟩,⟨Z1385,(R u121 Z3036 121),Z1385,Z1385⟩⟩,⟨⟨Z141,(R u101 (R u71 Z1988 71) 101),Z3826,Z141⟩,⟨(R u108 Z579 108),(R Z2456 u44 44),Z3999,(R u108 Z579 108)⟩,⟨(R Z1017 u92 92),Z2795,Z4119,(R Z1017 u92 92)⟩,⟨(R u94 Z1530 94),(R (R Z3205 u122 122) u128 128),(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2109 121),Z3896,(R u71 Z330 71)⟩,⟨Z787,(R Z2591 u122 122),Z4029,Z787⟩,⟨(R u71 Z1167 71),Z2859,(R Z4137 u60 60),(R u71 Z1167 71)⟩,⟨Z1585,Z3319,Z1585,Z1585⟩⟩,⟨⟨Z453,(R u108 (R u100 Z2264 100) 108),Z3938,Z453⟩,⟨Z892,(R u100 Z2676 100),Z4049,Z892⟩,⟨(R u121 Z1265 121),(R u121 Z2940 121),Z4163,(R u121 Z1265 121)⟩,⟨Z1755,Z3563,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1899 101),Z3722,(R u65 Z64 65)⟩,⟨Z525,Z2373,(R Z3977 u60 60),Z525⟩,⟨Z952,(R u101 Z2740 101),Z4088,Z952⟩,⟨(R Z1390 u92 92),(R u121 Z3041 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z184,Z2011,Z3861,Z184⟩,⟨Z638,(R Z2461 u44 44),(R Z4014 u60 60),Z638⟩,⟨(R Z1022 u92 92),Z2803,Z4124,(R Z1022 u92 92)⟩,⟨(R u94 Z1541 94),(R (R Z3234 u59 59) u61 61),(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨Z334,(R Z2168 u122 122),Z3906,Z334⟩,⟨Z801,(R (R Z2615 u49 49) u59 59),Z4033,Z801⟩,⟨Z1182,Z2883,(R Z4144 u60 60),Z1182⟩,⟨Z1597,Z3339,Z1597,Z1597⟩⟩,⟨⟨Z473,(R u108 Z2272 108),(R Z3945 u32 32),Z473⟩,⟨Z902,Z2682,(R Z4062 u60 60),Z902⟩,⟨(R u121 Z1276 121),(R u121 Z2944 121),Z4167,(R u121 Z1276 121)⟩,⟨(R Z1788 u36 36),Z3570,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),Z3760,(R u65 Z71 65)⟩,⟨Z541,Z2383,Z3982,Z541⟩,⟨Z966,Z2764,(R Z4097 u60 60),Z966⟩,⟨Z1397,(R u121 Z3137 121),Z1397,Z1397⟩⟩,⟨⟨Z285,(R u100 Z2049 100),Z3875,Z285⟩,⟨(R u71 Z736 71),(R u121 Z2523 121),(R Z4019 u32 32),(R u71 Z736 71)⟩,⟨(R Z1073 u69 69),Z2811,Z4128,(R Z1073 u69 69)⟩,⟨(R u94 Z1546 94),(R Z3260 u128 128),(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2195 u44 44) u59 59),Z3922,(R u71 Z369 71)⟩,⟨(R u65 Z840 65),Z2644,Z4041,(R u65 Z840 65)⟩,⟨Z1219,(R Z2906 u128 128),Z4151,Z1219⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3432,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z482,(R u101 Z2320 101),Z3954,Z482⟩,⟨Z908,Z2686,(R Z4069 u32 32),Z908⟩,⟨Z1322,(R u58 (R u57 Z2953 57) 58),Z1322,Z1322⟩,⟨(R u108 (R u100 Z1861 100) 108),Z3577,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478474 ok2478474)
