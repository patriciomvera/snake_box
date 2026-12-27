import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2376026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449560) (lf 155653) (lf 155653)) (lf 10994736881380318601250) (lf 1843417) (lf 17114816699)) (node (node (lf 647215) (lf 1884224) (lf 647215) (lf 647215)) (lf 11584825526706189451290) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 18143619768329) (lf 14295801989) (lf 8781695141208057757862) (lf 3375425)) (node (lf 53328528777241) (lf 6510223377) (lf 202317522337872) (lf 3473779))) (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125925) (lf 1810525) (lf 141304224522429)) (node (node (lf 9731940489) (lf 17046683715) (lf 9731940489) (lf 9731940489)) (lf 68723570860061) (lf 53332555735073) (lf 3227925)) (node (lf 10404368998033204142098) (lf 1044949476048404616) (lf 15906726115) (lf 3293515)) (node (lf 2886000675) (lf 8043744303020015894674) (lf 679987) (lf 3441023))) (node (node (node (lf 73735) (lf 11543248940) (lf 73735) (lf 73735)) (lf 11745452199) (lf 68725718491165) (lf 141304358887647)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 139100905906333) (lf 1859683) (lf 3178785)) (node (lf 88521223348365) (lf 1925315) (lf 8389500973) (lf 3359067)) (node (lf 55528088969221) (lf 990910679573217428) (lf 8523800663) (lf 1105987))) (node (node (node (lf 24740957921293) (lf 13893058618) (lf 24740957921293) (lf 24740957921293)) (lf 12550824099) (lf 139103053717661) (lf 3187075)) (node (node (lf 117108525670533) (lf 139653278580836) (lf 117108525670533) (lf 117108525670533)) (lf 581699) (lf 107598382910851810972958756) (lf 3391789)) (node (lf 10805829783) (lf 15906480325) (lf 1957999) (lf 3391845)) (node (lf 126455515504774) (lf 9076798002144061472918) (lf 2056315) (lf 17046683655)))) (node (node (node (node (lf 548883) (lf 102265050841116) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 8255135771) (lf 2072701)) (node (node (lf 1433745) (lf 14227767363) (lf 1433745) (lf 1433745)) (lf 7010609527555859234970) (lf 140202833862871) (lf 3244301)) (node (lf 48930482233353) (lf 8412670172895966150788) (lf 1908841) (lf 3506497)) (node (lf 53330676293657) (lf 1008921229322190992) (lf 958563) (lf 3187075))) (node (node (node (lf 2483134469) (lf 548904) (lf 2483134469) (lf 2483134469)) (lf 6936768500368374268044) (lf 68725718605909) (lf 1153060609606779068)) (node (node (lf 14026940553) (lf 14362001487) (lf 14026940553) (lf 14026940553)) (lf 68723570745373) (lf 12986944727638820388896) (lf 3408153)) (node (lf 102814874558611) (lf 647245) (lf 16040943787) (lf 3342673)) (node (lf 11476967587) (lf 64327672045589) (lf 2023635) (lf 196615))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 123709890977949) (lf 9445881521099734106334)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 105015844126878) (lf 15504023779) (lf 3457315)) (node (lf 8117288054694580748428) (lf 5436448837) (lf 139104127639781) (lf 3277151)) (node (lf 11611185285) (lf 1761367) (lf 2023655) (lf 14227767303))) (node (node (node (lf 9887797121271134789636) (lf 125356808634426) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12013838485) (lf 9298167940976811278492) (lf 3260675)) (node (lf 1237015) (lf 1630403) (lf 130307766132933) (lf 3408183)) (node (lf 12819095707) (lf 15906480269) (lf 69826438324271) (lf 3539301)) (node (lf 57727112224777) (lf 48934106603545) (lf 8389615675) (lf 11543085080)))) (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 16846135515) (lf 14020088513050138345532)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 9224218816401005428890) (lf 140202699579551) (lf 3244303)) (node (lf 10330573015638421454856) (lf 8486466157489704943750) (lf 1908967) (lf 3227973)) (node (lf 123705863954589) (lf 5704933395) (lf 974947) (lf 3416479))) (node (node (node (lf 10000343173) (lf 14227767336) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 68725987057749) (lf 69827243663455)) (node (node (lf 1204243) (lf 15301640271) (lf 1204243) (lf 1204243)) (lf 12685107357) (lf 141302345490593) (lf 3522841)) (node (lf 981871590655615122) (lf 745539) (lf 7315742821) (lf 3490133)) (node (lf 15235080355) (lf 102762974708232082422267924) (lf 2056371) (lf 327687))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 483379) (lf 123709890928845) (lf 9445881518900173848766)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 175926223011872) (lf 15504007331) (lf 3424553)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 139104127590573) (lf 3408225)) (node (lf 1368103) (lf 103367511432038939215052822) (lf 16577781975) (lf 15033171975))) (node (node (node (lf 112710479093893) (lf 548928) (lf 112710479093893) (lf 112710479093893)) (lf 103366039732372) (lf 69825498701915) (lf 3350935)) (node (lf 5838659603) (lf 55531042086981) (lf 1062975421309026468) (lf 3522871)) (node (lf 14966841503) (lf 909391) (lf 1076488969238724782) (lf 3408241)) (node (lf 1333122667058085896) (lf 14564384981) (lf 8255266875) (lf 1597464)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 11068532865973856059404) (lf 14967070875) (lf 141304224768221)) (node (node (lf 1140957193) (lf 1884227) (lf 1140957193) (lf 1140957193)) (lf 35738222026781) (lf 1843297) (lf 3457297)) (node (lf 32437539397651) (lf 15638077639) (lf 7449960547) (lf 3162443)) (node (lf 123156108132496) (lf 14295916691) (lf 1007699) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1884200) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 68725987057693) (lf 1720444884832075870)) (node (node (lf 82814444134824463330082835) (lf 16913129596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100906021021) (lf 9445746397716005191840) (lf 3326235)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 8389501029) (lf 3424599)) (node (lf 24741763391523) (lf 121510330785941) (lf 1126035161941164210) (lf 12482723847))) (node (node (node (lf 9739988966106397196292) (lf 12482773050) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959840787) (lf 123709890863261) (lf 17249067233)) (node (node (lf 10537312403) (lf 138553498501216) (lf 10537312403) (lf 10537312403)) (lf 21475368992) (lf 55531981545509) (lf 3195179)) (node (lf 6375596059) (lf 14027432133) (lf 1135037413930598572) (lf 3514795)) (node (lf 10846892702916925472774) (lf 9076798002144061571270) (lf 2105577) (lf 1884167))) (node (node (node (lf 253969) (lf 14227767360) (lf 253969) (lf 253969)) (lf 170432221560854) (lf 69825364451415) (lf 3514795)) (node (lf 117657878806662) (lf 14295867589) (lf 131407143526599) (lf 3195197)) (node (lf 35736342749209) (lf 1958095) (lf 7449944145) (lf 3539313)) (node (lf 58827026571307) (lf 1777879) (lf 16980599003) (lf 14362001432))))) (node (node (node (node (node (lf 286725) (lf 17046683672) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 6376104027) (lf 16846250171)) (node (node (lf 9961593105864873607174) (lf 16912449600) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11585104750433446281258) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 48930482233367) (lf 15369543813) (lf 9076843046387410583718) (lf 3408193)) (node (lf 53330676293661) (lf 12396644407632502292496) (lf 202317388120144) (lf 3539315))) (node (node (node (lf 1089541) (lf 11543085096) (lf 1089541) (lf 1089541)) (lf 130303739125901) (lf 53332555817045) (lf 139104127525053)) (node (node (lf 10805715085) (lf 17047249022) (lf 10805715085) (lf 10805715085)) (lf 35738221912093) (lf 12986944728738600517712) (lf 3277077)) (node (lf 10404369013426501148690) (lf 1044953874094915720) (lf 16846266603) (lf 3342667)) (node (lf 6644129827) (lf 1744981) (lf 111830139851395718072385586) (lf 3473791))) (node (node (node (lf 188423) (lf 11543273516) (lf 188423) (lf 188423)) (lf 12819226795) (lf 105181121531399715726917660) (lf 141304358887615)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 1135011022429847708) (lf 7181475939) (lf 3244321)) (node (lf 121506840682645) (lf 1925339) (lf 68726792429645) (lf 3277149)) (node (lf 11611185315) (lf 972894631594852500) (lf 1040503) (lf 1597575))) (node (node (node (lf 24740957888517) (lf 116560715481146) (lf 24740957888517) (lf 24740957888517)) (lf 12550824083) (lf 139103053652125) (lf 3195139)) (node (node (lf 14295474325) (lf 16913318012) (lf 14295474325) (lf 14295474325)) (lf 680003) (lf 107598678058756990325784612) (lf 3457325)) (node (lf 12819112095) (lf 13758931085) (lf 8523735147) (lf 3424613)) (node (lf 22542605918217) (lf 9076798001593970114710) (lf 8523849851) (lf 17046757502)))) (node (node (node (node (lf 548899) (lf 10469507100) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 104576584825608357357961242) (lf 14020088513050675347548)) (node (node (lf 1695889) (lf 14228676692) (lf 1695889) (lf 1695889)) (lf 9224227824150620029098) (lf 123710025162911) (lf 3326221)) (node (lf 10330320810210796666888) (lf 1630279) (lf 7047258153) (lf 3522881)) (node (lf 53330676293649) (lf 1728595) (lf 958547) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1597480) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488486564) (lf 51133398294557) (lf 1139548160517701820)) (node (node (lf 11879587985) (lf 14362992726) (lf 11879587985) (lf 11879587985)) (lf 11658900734477227884572) (lf 141302345490653) (lf 3424537)) (node (lf 120407060603027) (lf 745549) (lf 15772442795) (lf 3375445)) (node (lf 15235063971) (lf 102762974726248130400632900) (lf 2023603) (lf 1105944))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 139103053766869) (lf 9445881521099734106302)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 139650796044462) (lf 15772459235) (lf 3260711)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 130307900350637) (lf 3318163)) (node (lf 15369347237) (lf 103367511432038939215151174) (lf 2023639) (lf 14228185172))) (node (node (node (lf 86321394720901) (lf 15436562490) (lf 86321394720901) (lf 86321394720901)) (lf 1548453) (lf 9298154428528259072156) (lf 3285391)) (node (lf 1677910035) (lf 1728707) (lf 1062977070778040516) (lf 3424567)) (node (lf 14966579355) (lf 663631) (lf 13503584176538449985582) (lf 3285391)) (node (lf 1333088032240467976) (lf 53332287348761) (lf 8523833451) (lf 12482723864)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 14832853147) (lf 114852565098911132447113276)) (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 9224227823600260169882) (lf 8265145767599913156766) (lf 3260687)) (node (lf 10330573015638421438472) (lf 14027382981) (lf 1908965) (lf 3211591)) (node (lf 123705863938193) (lf 5839151123) (lf 974931) (lf 3441021))) (node (node (node (lf 11074084997) (lf 14362001448) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 53332555767837) (lf 14093884496544902529118)) (node (node (lf 1543675923) (lf 1884239) (lf 1543675923) (lf 1543675923)) (lf 16980091067) (lf 141302345375905) (lf 3195163)) (node (lf 981886983952621714) (lf 12175328519692063703106) (lf 8389501035) (lf 3539285)) (node (lf 15235113123) (lf 102762974726246480931749908) (lf 1859795) (lf 1105960))) (node (node (node (lf 22541129293829) (lf 15436447788) (lf 22541129293829) (lf 22541129293829)) (lf 417827) (lf 139103322218709) (lf 9408965512754617893054)) (node (node (lf 46730922074117) (lf 139652339056726) (lf 46730922074117) (lf 46730922074117)) (lf 21475369020) (lf 15772442787) (lf 3457321)) (node (lf 2214846487) (lf 7315497029) (lf 130307497500845) (lf 3440993)) (node (lf 2751782947) (lf 103367511432038389123694614) (lf 2105591) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 1597504) (lf 112711552966797) (lf 112711552966797)) (lf 3422871575) (lf 69825498701911) (lf 3416479)) (node (lf 5838725143) (lf 55531042021381) (lf 1062977070777794724) (lf 3359035)) (node (lf 8191210140627843104918) (lf 1712335) (lf 1144045712696787118) (lf 3441009)) (node (lf 1333122667058069512) (lf 14564384981) (lf 8255135803) (lf 647192)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 11068532865973856010252) (lf 14698569883) (lf 141304224768189)) (node (node (lf 5435957261) (lf 1884355) (lf 5435957261) (lf 5435957261)) (lf 68723839311931) (lf 53332690051153) (lf 3490065)) (node (lf 50031738724379) (lf 15638077637) (lf 7449960491) (lf 3195211)) (node (lf 123156108116112) (lf 14698602707) (lf 1007667) (lf 3359103))) (node (node (node (lf 13221666949) (lf 16912449576) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 68725718556749) (lf 1720444884563640414)) (node (node (lf 10134659219) (lf 17046683727) (lf 10134659219) (lf 10134659219)) (lf 12684992669) (lf 9445746397716005126304) (lf 3391773)) (node (lf 85837127663781805736230924) (lf 1925325) (lf 7315693645) (lf 3473751)) (node (lf 55528088969251) (lf 117112149942421) (lf 8389566565) (lf 12483354682))) (node (node (node (lf 9740061023700435124228) (lf 12482797626) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532083) (lf 139103322218653) (lf 17249050849)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 175926223011872) (lf 59930162274341) (lf 3309867)) (node (lf 6375596055) (lf 14832771277) (lf 1067481769849749676) (lf 3539297)) (node (lf 127005338427555) (lf 8191327264458147414166) (lf 2105561) (lf 1884295))) (node (node (node (lf 385041) (lf 14362001472) (lf 385041) (lf 385041)) (lf 1396180759026647062) (lf 69825364451359) (lf 3547567)) (node (lf 117658348609670) (lf 15369609413) (lf 127008828350631) (lf 3277117)) (node (lf 53328528793625) (lf 1712209) (lf 7315726417) (lf 3359091)) (node (lf 32438613270563) (lf 15101272277) (lf 16980598971) (lf 15033171992))))) (node (node (node (node (node (lf 548869) (lf 10469310492) (lf 548869) (lf 548869)) (lf 102816082665643) (lf 6241869851) (lf 16846119099)) (node (node (lf 1187975) (lf 17046683712) (lf 1187975) (lf 1187975)) (lf 11585104750433446281242) (lf 123710025195735) (lf 3326217)) (node (lf 48929945346057) (lf 125908377247941) (lf 9076870068535266164902) (lf 3440961)) (node (lf 35736342700049) (lf 15101206733) (lf 974965) (lf 3252619))) (node (node (node (lf 2483101701) (lf 12482723880) (lf 2483101701) (lf 2483101701)) (lf 130304007577765) (lf 68725987057755) (lf 1153060609606910172)) (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 68723839311917) (lf 12986944728738600517664) (lf 3211543)) (node (lf 87421711769747) (lf 1044953874766020744) (lf 15906726059) (lf 3178833)) (node (lf 87650737709102135901454371) (lf 51132995624981) (lf 2056439) (lf 3506559))) (node (node (node (lf 319495) (lf 13087637548) (lf 319495) (lf 319495)) (lf 16040452267) (lf 123709890978005) (lf 141304358756543)) (node (node (lf 14161240211) (lf 15436775508) (lf 14161240211) (lf 14161240211)) (lf 140200551866543) (lf 6778806307) (lf 3391779)) (node (lf 121506572181645) (lf 1053962173398220994) (lf 68726792429613) (lf 3162463)) (node (lf 125905692565667) (lf 990909030104334484) (lf 974935) (lf 1105999))) (node (node (node (lf 9887797112474236461060) (lf 117660227125306) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1466533) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 14295408773) (lf 17047535742) (lf 14295408773) (lf 14295408773)) (lf 811075) (lf 107598678076771388835266596) (lf 3522861)) (node (lf 14966595743) (lf 15906611405) (lf 7449960495) (lf 3457381)) (node (lf 57727112241189) (lf 1777753) (lf 8389615723) (lf 10469212184)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 14967087323) (lf 14020088513050675347516)) (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 9224227824150620029082) (lf 140202833862815) (lf 3162383)) (node (lf 10330573015638421454868) (lf 1468216364241534982) (lf 15638257893) (lf 3547567)) (node (lf 87046200935750735069642768) (lf 5839167571) (lf 958515) (lf 3375485))) (node (node (node (lf 4630683653) (lf 647208) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488486540) (lf 68725718605853) (lf 1153060608667254972)) (node (node (lf 14027071633) (lf 15033172047) (lf 14027071633) (lf 14027071633)) (lf 11658900736126696652828) (lf 123710025212065) (lf 3473689)) (node (lf 120409073885339) (lf 745551) (lf 9224444023324234498218) (lf 3391829)) (node (lf 11476983971) (lf 102762089264516544363790356) (lf 2056419) (lf 10469212167))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 11879694480) (lf 121510733455517) (lf 9445881521099733975230)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 139650796044446) (lf 15369789603) (lf 3375401)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 139104127639725) (lf 3342687)) (node (lf 15369281669) (lf 103367511432038939215151126) (lf 17114783975) (lf 14362001415))) (node (node (node (lf 95118293082253) (lf 138550948364346) (lf 95118293082253) (lf 95118293082253)) (lf 1548437) (lf 1826911) (lf 3293443)) (node (lf 2080579607) (lf 1859779) (lf 1062977070778040484) (lf 3473719)) (node (lf 12819095703) (lf 647239) (lf 140203773485287) (lf 3309935)) (node (lf 1333122667058085924) (lf 53332287332377) (lf 8523833435) (lf 524312)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 14967070931) (lf 14020088509751603462204)) (node (node (lf 927837191354318982) (lf 15301640259) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548349) (lf 9371954918371161129118) (lf 3293455)) (node (lf 1269787) (lf 14564253893) (lf 1925227) (lf 3227975)) (node (lf 88521290514576) (lf 14430150867) (lf 974899) (lf 3473789))) (node (node (node (lf 13221568645) (lf 15033172008) (lf 13221568645) (lf 13221568645)) (lf 3154468903) (lf 68725987057741) (lf 1720444884832141422)) (node (node (lf 1812111379) (lf 1884367) (lf 1812111379) (lf 1812111379)) (lf 103916399599773) (lf 9445746397716005191888) (lf 3244315)) (node (lf 1286173) (lf 1695949) (lf 68726792478821) (lf 3359063)) (node (lf 8338730055520019054755) (lf 102762974726248130400518164) (lf 1859763) (lf 11543085063))) (node (node (node (lf 22541666164741) (lf 138550008840236) (lf 22541666164741) (lf 22541666164741)) (lf 417811) (lf 123709890928797) (lf 17249067261)) (node (node (lf 46731190509573) (lf 125359358771296) (lf 46731190509573) (lf 46731190509573)) (lf 175926223011872) (lf 8634112179769926238370) (lf 3522857)) (node (lf 6375612447) (lf 5167947789) (lf 139104127393965) (lf 3473761)) (node (lf 3154452519) (lf 122609976631495) (lf 2023657) (lf 15301640199))) (node (node (node (lf 918828891648401540) (lf 647232) (lf 918828891648401540) (lf 918828891648401540)) (lf 170427658059798) (lf 53332690001951) (lf 3449251)) (node (lf 84023517438318590189256710) (lf 11953868503918561476612) (lf 131407277777123) (lf 3391803)) (node (lf 1318945) (lf 1695943) (lf 7449976937) (lf 3457393)) (node (lf 1400875) (lf 15101272279) (lf 17114833147) (lf 1695768)))) (node (node (node (node (lf 1597587) (lf 15436316700) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 16846119067) (lf 139105067180253)) (node (node (lf 5435957257) (lf 16912449603) (lf 5435957257) (lf 5435957257)) (lf 33539064438813) (lf 53332690051105) (lf 3358995)) (node (lf 50029859659795) (lf 1044953874766020804) (lf 7181459499) (lf 3244363)) (node (lf 1335331) (lf 14430134419) (lf 811091) (lf 3383707))) (node (node (node (lf 13221798021) (lf 17046683688) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 51132995575837) (lf 141304358985967)) (node (node (lf 10403094675) (lf 17047347326) (lf 10403094675) (lf 10403094675)) (lf 16980091053) (lf 9445746397715736690848) (lf 3522845)) (node (lf 88521223397525) (lf 1794255) (lf 7315693613) (lf 3490135)) (node (lf 24741763391493) (lf 121510599237781) (lf 8389566549) (lf 524295))) (node (node (node (lf 79174032212100) (lf 13087752250) (lf 79174032212100) (lf 79174032212100)) (lf 1466531) (lf 139103053717709) (lf 141304291885280)) (node (node (lf 14295408787) (lf 15436906596) (lf 14295408787) (lf 14295408787)) (lf 1597507) (lf 107598678076773038304280644) (lf 3326251)) (node (lf 10551960966121102983190) (lf 15906513101) (lf 1135037413930401964) (lf 3342691)) (node (lf 95668720124038) (lf 9076798002144061571222) (lf 1908953) (lf 16912449543))) (node (node (node (lf 647185) (lf 15033172032) (lf 647185) (lf 647185)) (lf 170432221462550) (lf 69825364418591) (lf 3383707)) (node (lf 18143619768341) (lf 13758931077) (lf 9076870068535266394310) (lf 3326269)) (node (lf 53330676293663) (lf 6510223437) (lf 202317522370664) (lf 3391859)) (node (lf 58827831877675) (lf 15101272277) (lf 17114816747) (lf 15301640216))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 6376087579) (lf 9372081034554964132026)) (node (node (lf 1302673) (lf 1597519) (lf 1302673) (lf 1302673)) (lf 11585104749883086422042) (lf 140202833862875) (lf 3178765)) (node (lf 18143619751945) (lf 125908377182341) (lf 9076870067985174806694) (lf 3473729)) (node (lf 53328528744465) (lf 15101206673) (lf 1007733) (lf 3449251))) (node (node (node (lf 4630585349) (lf 524328) (lf 4630585349) (lf 4630585349)) (lf 130303739076749) (lf 53332555816989) (lf 1153060609606910140)) (node (node (lf 11879456905) (lf 14228774996) (lf 11879456905) (lf 11879456905)) (lf 68723839311901) (lf 12986944728738332016672) (lf 3375385)) (node (lf 102815008792731) (lf 1044953874766004360) (lf 16040943843) (lf 3244369)) (node (lf 11208532131) (lf 51132995510293) (lf 2023651) (lf 3539327))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 12819226791) (lf 139103322218715) (lf 140204310257855)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866527) (lf 13060772240729089523746) (lf 3424547)) (node (lf 6936696433977169445004) (lf 1679437) (lf 59930162339885) (lf 3211615)) (node (lf 15369281699) (lf 990910679573102740) (lf 2089207) (lf 1695879))) (node (node (node (lf 9887797121270329483268) (lf 123157785346106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466517) (lf 8265136760400524181660) (lf 3252619)) (node (node (lf 954848892909928580) (lf 139654889193596) (lf 954848892909928580) (lf 954848892909928580)) (lf 1614019) (lf 107598678076773038304034852) (lf 3359031)) (node (lf 10671579287) (lf 14832738445) (lf 8523735087) (lf 3506533)) (node (lf 57727112241161) (lf 53332287348821) (lf 8389615707) (lf 327704)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 14832853203) (lf 14020088513050675216444)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 9224227824150619963546) (lf 140202699612375) (lf 3211535)) (node (lf 10330573011789929414664) (lf 15503909063) (lf 15638257893) (lf 3178821)) (node (lf 87046201075363972919820304) (lf 6107603027) (lf 1007735) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1695784) (lf 9463472261) (lf 9463472261)) (lf 8707709974640019669132) (lf 53332555767885) (lf 2089087)) (node (node (lf 14027202705) (lf 15034081376) (lf 14027202705) (lf 14027202705)) (lf 12685107373) (lf 141302345490641) (lf 3490073)) (node (lf 120409073868947) (lf 876623) (lf 1941613) (lf 3424597)) (node (lf 12013854883) (lf 102762974726248130400632852) (lf 2056403) (lf 10470088732))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 1466419) (lf 139103053766813) (lf 9445881521099197104318)) (node (node (lf 15944596496389) (lf 15436791894) (lf 15944596496389) (lf 15944596496389)) (lf 139650795946142) (lf 15772475619) (lf 3408169)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 139104127590605) (lf 3375457)) (node (lf 1026915284114751620) (lf 103367511405016791359471638) (lf 17114783959) (lf 14362402902))) (node (node (node (lf 95118293049477) (lf 139650460008506) (lf 95118293049477) (lf 95118293049477)) (lf 1351829) (lf 53332690034775) (lf 3326211)) (node (lf 5838675991) (lf 1613893) (lf 1044961022799544484) (lf 3506487)) (node (lf 14966579351) (lf 778319) (lf 140203773452463) (lf 3375473)) (node (lf 10920940888539839889416) (lf 123709622509781) (lf 8523833403) (lf 548888)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 11068532865973856059428) (lf 16846151899) (lf 141304224768237)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 35738222026797) (lf 9371950412022486253726) (lf 3326223)) (node (lf 32437673631771) (lf 13356277897) (lf 7315742763) (lf 3342663)) (node (lf 123156108132508) (lf 14698586323) (lf 1007715) (lf 3506557))) (node (node (node (lf 11074117765) (lf 15301640232) (lf 11074117765) (lf 11074117765)) (lf 7449468971) (lf 53332555702301) (lf 1720444884832141406)) (node (node (lf 1812127763) (lf 16912449615) (lf 1812127763) (lf 1812127763)) (lf 139100906021037) (lf 8302034753247350751392) (lf 3277083)) (node (lf 51129505521677) (lf 1679555) (lf 59930565189677) (lf 3408215)) (node (lf 1351717) (lf 121510330785989) (lf 1728691) (lf 11543830572))) (node (node (node (lf 22541666230281) (lf 139649520484396) (lf 22541666230281) (lf 22541666230281)) (lf 3959840803) (lf 139103322218701) (lf 141304359002337)) (node (node (lf 10182728842672787832836) (lf 15436873824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 175926223011872) (lf 1876069) (lf 3162411)) (node (lf 2080595991) (lf 7315628109) (lf 1135037413930598604) (lf 3490145)) (node (lf 3154436131) (lf 122609976631447) (lf 17248887001) (lf 15301927012))) (node (node (node (lf 139271) (lf 1695808) (lf 139271) (lf 139271)) (lf 170432221560870) (lf 69825498701855) (lf 3482023)) (node (lf 86871553228934) (lf 11953940561512599404548) (lf 131407277777095) (lf 3522875)) (node (lf 18144022470681) (lf 1827023) (lf 7449976913) (lf 3482023)) (node (lf 32438747504683) (lf 15101272279) (lf 16980599019) (lf 14227767320)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 95119232770189) (lf 9224371956933029675162) (lf 141304224653533)) (node (node (lf 10035389081661512712200) (lf 16913031292) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 68723570860077) (lf 53332690018337) (lf 3490067)) (node (lf 50031738707987) (lf 972891882010476680) (lf 16040960235) (lf 3260747)) (node (lf 2885984291) (lf 14698569875) (lf 811059) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 102266124582956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 68725718556701) (lf 141304358985951)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 16980091037) (lf 9445746396616225063072) (lf 3522847)) (node (lf 121506572230805) (lf 1794243) (lf 8389501005) (lf 3539287)) (node (lf 55528357437477) (lf 990910679573217476) (lf 7852564565) (lf 1105984))) (node (node (node (lf 1155085) (lf 12482895930) (lf 1155085) (lf 1155085)) (lf 1466515) (lf 121510330736797) (lf 3162371)) (node (node (lf 10537312389) (lf 138553766936676) (lf 10537312389) (lf 10537312389)) (lf 565315) (lf 107598678076773038304280612) (lf 3375405)) (node (lf 10805829787) (lf 14832738501) (lf 1135037413527748780) (lf 3375461)) (node (lf 126455045701766) (lf 9076770979996205891734) (lf 140753999036632) (lf 16912539772))) (node (node (node (lf 647199) (lf 15301640256) (lf 647199) (lf 647199)) (lf 1531963) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 13745439023113) (lf 15369674949) (lf 9076870068535266394278) (lf 3350935)) (node (lf 35736342732825) (lf 5436448785) (lf 202317522370640) (lf 3424627)) (node (lf 10994736874783114616866) (lf 1777877) (lf 17114816731) (lf 1884184))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1292474c2ff077d 0x12a2475c42708de 0x9e221bc37d086e 0x11d4476c3cd0b42) (w 0x118c1a248ef81e6 0x162c1da48f1889e 0xfac1e743ad875a 0x2521dac5c501de)) (q (w 0x9e2479c1930322 0x17a430648f58dce 0x11ae1a1846a91ef 0x1c7247cc4530c49) (w 0x3419986650f0a 0x21c04482c891f7 0x23fe3c8872c91fb 0x3a413c49018e06))) (q (q (w 0x112c22e83449207 0x1c2e33d870a920b 0x1992483c7770ec9 0x199e00686658cce) (w 0x20c331878b0d1d 0x46408b8909801a 0x242e09d813900c6 0x73a486c7870e09)) (q (w 0x1b9a487c0110036 0x244e38089118f3a 0x1c0c3c7c7910f1d 0x245e16a860f122b) (w 0xb5248cc7910e05 0x62448b491b922a 0x8b40d48212922f 0x19e439842138462)))) (q (q (q (w 0x19e60c482d4845b 0x13b2398c901075d 0x10e425249018396 0x20c3388696923b) (w 0x247e07182708d2f 0x16c34687890cfd 0x1dec2d1405b8106 0x248e21f860e9243)) (q (w 0x183c3bd879d0f19 0x1e44354477b8b46 0x249e1ca83d8924b 0xb62494c79d0e01) (w 0xe5c2dc492b8312 0x24be18284ea925b 0x1e84498c7870e71 0x185c49783449267))) (q (q (w 0x1bae3c386ea925f 0x118431549358f42 0x24e61ca83dc926f 0x16b42fb85f9125d) (w 0x24ee0bf82da925f 0x3da49ec4730949 0x16e249fc1670186 0x1e743cd49418bf6)) (q (w 0x1bc633d86f09287 0x18d43cdc9290f35 0x25164a1876e9253 0xb4a4a3c78f0ee1) (w 0xe541ef49498e02 0x1d5e3ac87569297 0x253e252894d8e12 0x18a24a8c4530781))))) (q (q (q (q (w 0xff44a8495388c2 0x255622a83c092a3 0x1c6a4abc34308d1 0x20c199868f0f16) (w 0x1b9c3ce86a692b3 0x257613c810d12b7 0x13ba4afc16b0261 0x24443664961899a)) (q (w 0x25964a1874e92c7 0x259e2e4850d0bbd 0x1614494c92905a5 0x1dac36549698b0e) (w 0x230432c88c88d97 0x21743dd802092d7 0x1d8e3c3876290bb 0xefa4b6c399018d))) (q (q (w 0x25be17f84eb0b66 0x18aa445c88b0041 0x1e2c36c49718b62 0x189a4b9c6a50db3) (w 0x24643b049758aa2 0x25b606e896c9233 0x1aca4bbc7910dc1 0x25e635286b38f16)) (q (w 0xec24bdc5cf07b9 0x17dc482497d871a 0x1d4a4bfc6270c5a 0xd6418449818cea) (w 0xf021acc3250646 0x1c0c1684983872e 0x261e3c88760930b 0x1ddc37149898ee2)))) (q (q (q (w 0x19ec35e46e38f2a 0xdcc1ba83248d7b 0x8fc0b180949317 0xb9c1748322931b) (w 0xe224c8c021131f 0x264e192832305f2 0x1e524cac2ff09dd 0x1b8c30649978eee)) (q (w 0x264c1ac46e38436 0x17242e583109327 0x178c2a2860c9333 0xc3c2e883de9337) (w 0xc9417d8388933b 0x18924cfc98b0646 0x1aea4d0c36106be 0x154427646bb8f22))) (q (q (w 0x70c13849a38396 0x13aa4d3c2bd134b 0x90c04a49a98992 0x171c32a85de9357) (w 0x26be21884a8935b 0x18dc4d8c9430f19 0x17dc2fc83449367 0xe161c284be936b)) (q (w 0x18a24dbc5b30781 0x58c4d542b98572 0x18da4d5c28d0522 0x19c439149b988e6) (w 0x26ee167828c8ce3 0x26f62fd860111cd 0x26fe23083950781 0x19324e0c2090521)))))) (q (q (q (q (q (w 0x195c4e1c4890b9e 0xb141638094938b 0x2364152884e938f 0x272e14b886c9393) (w 0xa324e6c6550c51 0x1c6c19949cf855e 0x274626684ec8e37 0x274e1c784290765)) (q (w 0x183a4eac2ff09d5 0x170c13c49d78b36 0x1cbe3c3872e93b3 0x166c31b49db8f26) (w 0x17bc14149dd8b2a 0x18ec2c7863893bf 0x5ac20c84948c73 0x65c043819a8c77))) (q (q (w 0x26742d98502832f 0x914145419b861e 0x278628f85730496 0x160a4f1c5e30c19) (w 0x1e2c33149e58702 0x198438c833293cf 0x241417c83be93d3 0x27b6243864893d7)) (q (w 0x27be242839b07b1 0x17dc2fc83050689 0x143c27749f1877e 0xf124f9c4c905fe) (w 0x16bc4f849f5872e 0x27de055809493e3 0x1a3433087250705 0x1e7439a47258106)))) (q (q (q (w 0x27e61fe83c68e6b 0x18324fac44b13e9 0x24a24fdc1891236 0x266a494c59b0b2a) (w 0x165c306499b8b76 0x11413d49fd89be 0x245416949ff8086 0x17a4501c60d1403)) (q (w 0x170c4d9860c940b 0x14440cd49b38bd2 0x143c2814a078b92 0x282626485d1061e) (w 0x184e309859709bd 0xb44505c90d0d55 0x283e18184ee941b 0x4ca357c7590d5d))) (q (q (w 0x75413b416782ce 0x284e03982309423 0x285647280e91339 0x1c1433a86ab021a) (w 0x221446d83ed05b2 0x18b42d7865b0bb6 0x228c2fb88bd11e2 0xccc335871e942f)) (q (w 0x1c7e14b82d28cd7 0x62450cc65b11b5 0x17dc45e88f10c5a 0x6f40f94a1b9146) (w 0x200c50d8884943b 0x16bc4f54a1b84da 0x228c45e89b50bee 0x144c2ef49eb8bea))))) (q (q (q (q (w 0x1694510c401143f 0x138c2ce83b09447 0x30e0618166944b 0x59e1f681890219) (w 0x1b3a513c51111c9 0x24943964a29930e 0x1b4c3bb86ac8e5b 0x1c7638e83328d5b)) (q (w 0x1b42492c2991275 0x7cc16c890d921a 0x28b64a684a89457 0x1b42517c1cb04e1) (w 0x24340f94a318f0e 0x16b42ec84ec921b 0xd741ad862c9467 0x10cc39882da946b))) (q (q (w 0x2572398c65b11b6 0x3bc0bf80d107d2 0x257640182510b8a 0x17ec437882111a6) (w 0x177a51bc5f5110a 0x169432d8a39944e 0x19dc3694a3b8bea 0x1aac50a81668da7)) (q (w 0x34449287050cea 0xfe451d88db1006 0x21bc41085af146e 0x28562fa88850bf6) (w 0xccc075811f0171 0x198432f8719001a 0x16742cf80650d0e 0x7cc0fe80990056)))) (q (q (q (w 0x85c10d84df09ce 0x1a7437087610da2 0x1c1433e86730cea 0x14f428587010e06) (w 0x289c27f88e4823f 0x142c29e857d0ac2 0x17d441e85ad0b4a 0x198638386770eea)) (q (w 0xbec31685d909d5 0x16b433088e10a9e 0x17dc45e88f1136a 0x285415f85f51146) (w 0x45412882848cc3 0x198442b8073029e 0x26d42fd886f0bc2 0x228c2fb88bd11e2))) (q (q (w 0x1bcc1378a15057e 0x19862fa87010cfa 0x171427e830f11a5 0x77412882770492) (w 0x69c0f6850903be 0x16b42d2866103a2 0x20f42fd886f0fc6 0x19f437381b70bea)) (q (w 0x1c1433a86d10e02 0x17d4169888483bf 0x2ac10941df83be 0x49432d81990112) (w 0x18b4010814f02a2 0x15540e181c900e6 0x1f8c0ef829710ae 0x22144da85fb10de))))))) (q (q (q (q (q (q (w 0x228c2fb88bd11e2 0x9bc50a82bf0bea 0x221450d82d8824b 0x16c409282710bea) (w 0x84e039822e83bf 0x28e2330c5110bbd 0x16944ae88d307f2 0x21bc15f861b1042)) (q (w 0x186e2fa88850bf6 0x7440748a0711c9 0x1b9c2c9827704f2 0x1c042df867d0e62) (w 0x185c51982d511c2 0x236c1f68a270bbe 0x5fc46983f91476 0x3242d2829912ba))) (q (q (w 0x186c128880304e2 0x21bc44285b1024a 0x23d2339c5fb0bea 0x19d633e85c501de) (w 0x77c50b870111a6 0x200c06486171436 0x20842fd886f04a2 0x49430d82710ce6)) (q (w 0x4ca0efc5f50b62 0x47c169461782d6 0x215c2df8297037e 0x18b42a7855511c2) (w 0x37c010819d03be 0x19cc41088f101b2 0x186c13880c91006 0x16c4442883d024a)))) (q (q (q (w 0x22843f088bb0bee 0xd1c2fd886f0fc6 0x17d445188bd136a 0x4961ff85de823f) (w 0x24142d7826d0789 0x47c464897f0bee 0xbe42fa88a3117a 0x232445188bd136a)) (q (w 0xefa0efc5f5023e 0x16bc0ef836107fe 0x47c4648905136a 0x17d445e85f71146) (w 0x186e347808283bf 0x27c2339c67b0d61 0x2324482892f0bae 0x22f42fb88a3023e))) (q (q (w 0x1aaa2ebc1df0bea 0x176c4f546778f0e 0x19ee0ef811f1192 0x16ec33ec5390c19) (w 0x1a764cb87648d1f 0x171413c46ab8c16 0x251c2c146b181de 0x7440f846d18c1a)) (q (w 0x1b9e39a86cc8dc3 0x281238cc5a1075d 0x3ac48447618536 0x16641d7476581da) (w 0x141402886e091e3 0x244c35846e1864a 0x241612882d111eb 0x244e2de8431075d))))) (q (q (q (q (w 0x9c2497c7530951 0x25761e189478b6e 0x25fe48989db0c1d 0x18aa4cbc45513f1) (w 0x172447249b58a5e 0x27c6506811093d7 0x27e612d82af04e1 0xcca4ebc58d13ad)) (q (w 0x10e430747238e46 0x234a50ac5e9140b 0x260439c4a178b8a 0xf344c0c4a50e73) (w 0x16e250dc0ef0302 0x1a0a513c5cd09a2 0x1e1438846838f0a 0x1e2432f800c8e23))) (q (q (w 0x28de2f186368cbf 0x84251cc7930c15 0x11b41ee45298a52 0x3a41ee4a3b81d2) (w 0x28fe1a18464947b 0xeba520c38d079d 0x16641d54a438b26 0xcec2354a458c1e)) (q (w 0x19442d2864e88d7 0xd7c1ad831c8c9f 0x103c20683d88ca3 0x29261c683ae948f) (w 0x292e17780c90765 0x51a184c2e70611 0x11cc4324a4d80da 0xa32527c86710de)))) (q (q (q (w 0xa22528c4110826 0xe22144c28f0b62 0x1dac349428f86b6 0x174418783e08d27) (w 0x29560e8827694a7 0xf8252bc5e30c1d 0x12f21edc3db0b52 0x141a1f0c37706e6)) (q (w 0x11e44ac4a598ac2 0x16bc2964a5b88fa 0x10343264a5d8b66 0x1c0ff4a5f8822) (w 0x19c436e40078242 0xb2a338c1ff0666 0x1ad2165c2cd011e 0xb36090800d0cca))) (q (q (w 0xa2a332c20b0369 0x82414546dd8c06 0x19bc37f875c94c3 0x2482263c00d098e) (w 0x2ac4c6475d8f3a 0x1bce3ce86f29243 0x22ba37bc70d0ded 0x198c006498d896e)) (q (w 0x298e18788648cc7 0x29960e880ef04f5 0x3d400689e70d49 0x1a4e34980828d4b) (w 0xe344f3c0ef0799 0x174418784fc94cf 0x29ae24484b894d3 0x22aa536c8f10c1d)))))) (q (q (q (q (q (w 0xdcc4c64a6f87c6 0x12c49f498d86ee 0x18ee1bb863a927f 0x14a233dc5f50cf5) (w 0x12c07c4529848a 0xc46174831081f3 0x125a249c3770925 0xbb426a449786ee)) (q (w 0x15ce1bc857289ab 0x12521d0c2eb0741 0x1340ee449586ee 0x15c61bc857083bb) (w 0x3ea0f0c04d03c1 0x12c07b40fb8096 0xe261b9838881ef 0x266202ec04900b9))) (q (q (w 0xdcc147499985d2 0x3d602180f4851f 0xc321c1c36b0705 0x10402c430d808e) (w 0xbd616f82f480b3 0x11fa240c36f0901 0xdbc241447f86de 0x15ae1b8856a8907)) (q (w 0x76217bc2df05ed 0x9444ec41d9808a 0x269e12e89a693b3 0x281a4e9c5bd13a5) (w 0x17440cd4a0787f2 0x29c61f48a668337 0xd6202dc04100b5 0xde44f04359931e)))) (q (q (q (w 0x23be2e288ee93c3 0x1d92512c5bf1449 0x263c4c947658086 0x242e14e890a931f) (w 0x32398c6550e61 0x19a4006466f8cde 0x36336800c8cd3 0x20a336c6910105)) (q (w 0x1a54041468d8d1a 0x1a4634d809e8107 0x2e204fc699013d 0x1afc0ae40b98d3e) (w 0x1a5636281a482bb 0x69234cc6c90349 0x1c8419941a58d8e 0x102e3a0840a8667))) (q (q (w 0x168a34dc77d0b45 0x1e0c2d1469f8efe 0x168e3c085a28d7f 0x1dd2205c79d0815) (w 0x1ddc04f46c58eee 0x1a663bb8698813f 0x1a42363c7590e79 0x1d6405c46918eb2)) (q (w 0x1b263c886f48173 0x1a6a34ac7910d29 0x1e1c0d2469b8f22 0x1a7e3c3869e834b) (w 0x1b52372c70d0dc9 0x1c340ae46d58e1a 0x1bd63c4874482bb 0x1a3236bc7890dad))))) (q (q (q (q (w 0x1e2c37c468d8f12 0x198e3c586628df3 0x1c52386c78b0e35 0x1e1435047158f0a) (w 0x19a63b586688d43 0x20a006c74b0019 0x1d2c19940838e96 0x1a1637f86848667)) (q (w 0x1ae2345c6ff0d15 0x1bfc37e46b98dfe 0x19be37f866e8dfb 0x82176c2ed0041) (w 0xcdc01042e785ce 0xbae1758020866f 0x821a0c3410041 0xba401042dd85ba))) (q (q (w 0xcfe19f802085d3 0x8237fc8870041 0x20ac010471b908a 0x1cf645180208e43) (w 0x823a0c8970041 0x226c0104745901e 0x1d6644780208e97 0x823b5c8730041)) (q (w 0x227c01047758fe2 0x8644980208eef 0xd1200ec01d0689 0x7c1a24015802a) (w 0xd163e18344803f 0xb861b682e10619 0x2662186c3750621 0x1f0416e431186ea)))) (q (q (q (w 0xba602782e885bb 0xd1237fc7c50dfd 0x1edc38d43458f8e 0x1c863d987208e37) (w 0x1d0239ec7e30e79 0x1ebc3a247418fae 0x1d2e3ed874a8e8b 0x222a3acc7cf0eb1)) (q (w 0x1efc3b5477d8f96 0x1dd63d587748ed7 0x823bbc7df0eed 0x171453840218fa6) (w 0x1e064cf898e8eff 0xf123c1c01d0ed5 0x743be478585ce 0x1e26097833e8f0f))) (q (q (w 0x140628085a70a09 0xcfc3c482630521 0x984148478b8c0a 0x104c302878b0f23) (w 0x11042f2871c8f17 0x1e7630a860d085a 0xa323e0c539106d 0xcfa3c4c6050f12)) (q (w 0x16e23e1c26304c2 0x181420f47c58996 0x82436e801e8f8f 0x12fc32284b68f97) (w 0x203e34b874c8fe3 0x224445687d11211 0x21162d783c09057 0x21ce2e6856d09f9)))))))) (q (q (q (q (q (q (q (w 0x221e13b858f0505 0x222e12881d503ee 0x2324447c5c304ed 0x177c281865503a2) (w 0x17242688511061e 0x241448888c5117e 0x21e4492817f0e02 0xa743fb82510efa)) (q (w 0x27644644893902a 0x26742ef80e90caa 0x22fc2e4839d0a22 0x1c044828911118a) (w 0x21e414e892502fe 0x212c40a87f71126 0x225e0e88a069127 0x276413b889b81d2))) (q (q (w 0x1954464889f8b86 0x263e1fc88be9147 0x264e14e817f120a 0x2054425889310f2) (w 0x224e43187f7118e 0x1ff44ccc53d0b05 0x177c4b3837b0a12 0x267e2e4865b097e)) (q (w 0x9dc34ac5910d29 0x29c60e981b903f6 0x17c41d7843d0e45 0xa0c20485870b32) (w 0x19bc3b281f70502 0xa0607580d104a2 0x102614c82a3107d 0xeb41b582df0ec9)))) (q (q (q (w 0x17c606884330952 0x29ce2e485cb119d 0x144445988990ec9 0x17c4415865b0bbe) (w 0x3bc53980ed01d6 0x9dc2c881a48be3 0x17c40e981b903f6 0x1bcc48882511116)) (q (w 0x1d5c38188ff0e02 0x15c02a810d0e12 0xb6c38286770226 0x177a0d2c17f01a2) (w 0x164c2e185110e62 0x34413b886b0b0a 0x14dc10b45f182fe 0xbdc38e81bf03f2))) (q (q (w 0xebc1d8843d0856 0x1c3c2f8858d0b42 0x1d94333865f03aa 0x217c42d80eb01a2) (w 0x7e607788650b96 0x7e412981d30be1 0x24440d288650b96 0x1c0c47f89770e02)) (q (w 0x44c02b80550082 0x1c1433b810d01de 0x7e6068817f05b6 0x21b4140825114e1) (w 0x24440fc889d116e 0x1c0c47f87010de6 0x15c02a8041021a 0xb6c38286770226))))) (q (q (q (q (w 0x15ca0fcc17f01a2 0x195427e84ed0a3e 0xbac1ac81a703b6 0x281c2ef85b3073a) (w 0x3a4288899d061e 0x21344298a7300a2 0x19dc3588113021a 0x249438087051222)) (q (w 0x7e442a883f04a2 0x256229bc0d102fe 0x11c431a83810a36 0x170c2f789df08ee) (w 0x10dc40184a9094a 0x1fec32a84330306 0x1724288899f0bbe 0x1b143ab888b0ffe))) (q (q (w 0x1c2448886f31286 0x94416987010e0e 0x1fac3f787a90fe6 0x14de29b87e91002) (w 0x287c2848999106d 0x10cc41a865b0bbe 0x17c6030809d0276 0x287c2848a25106d)) (q (w 0x10cc41a865b0bbe 0x18c01280270276 0x7ec0eb8886804f 0x17c4013828100b6) (w 0x44c41980ed0b96 0x19dc36286b1021a 0x1bcc35d88ff130e 0x1c0c38287071222)))) (q (q (q (w 0x2494068817f0e02 0x20a43f3883b04a2 0x208c412882d0f62 0x227c41040278a6e) (w 0x29cc28885df0caa 0x24443588817103a 0x207c12882d30e02 0x9e01388090fca)) (q (w 0x102440382971011 0x7cc0df88dc80b7 0x75e28485110a26 0x236c0cd85c314a9) (w 0x196c32a88cb11ae 0x3a408281d70bbe 0x14bc26f419b94e6 0x287c312851111ba))) (q (q (w 0x45c415865b0bbe 0x79c0f182850232 0x16440e9805500ae 0x42c08f85850b1e) (w 0x66c4ec827904ea 0x222c12883ed01a2 0x239a085c3e914e6 0x177c0cdc659113e)) (q (w 0x234446c88e30a22 0xfb41f48a730216 0x1c04379891104a2 0x28c433b8703130e) (w 0x42e0bf82db0e0a 0x177c204c51110d5 0x219443385cb0cb6 0xfa41f6810b10da)))))) (q (q (q (q (q (w 0x195444f88028a6f 0xf9c3fc85110bbe 0x1ffc2e4899f0ff6 0x1c0438389110d8a) (w 0x20043f5825105a6 0x144442945378a6e 0x172c32d85f18bbe 0xfa41f6884d109e)) (q (w 0x14de29b88550fd2 0x142441b837b1331 0x196c2ef8a1f097e 0x20cc41a86c50b96) (w 0x24941f483ed0e0e 0x208c41287e71076 0x144440e47318a6e 0x20642e5865b0bbe))) (q (q (w 0x207c1f483ed102e 0x16c01387310fca 0x172c43d40279126 0xdac02182809057) (w 0x10cc1d682df0952 0x28c43b9428181a2 0x27ae2e389ea910f 0xf3a538c2510ce9)) (q (w 0x276253ac6ef0d8e 0x220253bc10f12b6 0x29ee2ef8a798a22 0x4dc2c181e90435) (w 0xc94177837b075a 0x14429785d50646 0x1cac3b7810f021a 0x3bc53886a70dbe)))) (q (q (q (w 0x1694188882b0c4a 0x202c44180d114f6 0x9dc44b8880826f 0x44c07486a71222) (w 0x7a62e1825114ee 0x222c36fc1d30ec9 0x94448886f304ee 0xc9a44bc05700aa)) (q (w 0xeb425482ef06f6 0x27623a7c72b0e9e 0x1443a78911112e 0x3bc43d4a7d8b86) (w 0x29f20f4ca7703d2 0x10cc0c081e914f2 0x202c442887d01a2 0x196c32a887110ea))) (q (q (w 0x4de42c81371106 0x242a53bc1f71211 0x222c09d81d300c2 0x244437986bb04ee) (w 0x29f612886a70d52 0x216453fc29d1015 0x20ac53d4137826e 0x2a0632d887c9057)) (q (w 0xfa41f6882b1106 0x1fb44208827026e 0x482013c893004e 0x101c16641378d6a) (w 0xa1431b81fb059b 0x9442e185ef13be 0x6e40fd86949507 0x944140889703a6))))) (q (q (q (q (w 0x219444688a91196 0x43402a805701de 0x23fc33b87570226 0x1c0c38287090de6) (w 0x3440bf82db0e02 0x205c0c489048503 0xfe414088091032 0xa0602d83e50802)) (q (w 0x43234ac5851485 0x21f4219818114fa 0x3443de887110ea 0x286a521c0ef0b8a) (w 0x290c43d4a1b88e6 0xf94405840107f2 0xe3450d4a4390b2 0x29fc5214a1b90f6))) (q (q (w 0x1d2423f4a4390b2 0x29fe23684a494fb 0x290a36fc1d50dbd 0x199a542c8930502) (w 0xe04336890b01aa 0x9e413b80f103a6 0x60c47785c50952 0xfe43fd87f90866)) (q (w 0x1ea43f783e50802 0x1c0c35d87350fe6 0x1bcc44587090eae 0xa7416987011222) (w 0x1f943f680d584a2 0x9c4498a850fd6 0x19dc07781669217 0xfe4382884f109a)))) (q (q (q (w 0x34441f89250802 0x1fa44208a85900e 0x242e01388931216 0x244435883f91065) (w 0x1f9c12889250e02 0x20944028827150f 0x1e1a013c0271216 0x17e42aa8787803e)) (q (w 0x242e314862d0bee 0x1ac445f88c51146 0xaf449287011222 0x1fdc463881504a2) (w 0xba41ef48a390c6 0x7c00e80e90eb2 0x17e40ef855513b2 0x18a431685af0bee))) (q (q (w 0x14444714a89857a 0x29cc2ef8a891517 0x236c36f888e951b 0x9da547c891115a) (w 0xdac16f86df0d2a 0x2a3c21984a9075a 0x44c086805500ae 0x227c46d469581a2)) (q (w 0x1a541f688cb11ae 0x1c0c47f865b0caa 0x244435887090eae 0x1c1433b82510e02) (w 0xec2547c17f124a 0xbbc13b838b0b0a 0x3a419186df133a 0x434028805500ae))))))) (q (q (q (q (q (q (w 0x2362548c30f0226 0x66e54883ed0336 0x22dc46888e30a22 0x1ac45468a8f113a) (w 0x1c1448888ff0cee 0x5fc49287010e06 0x1d12549c25101a2 0x155454ac01f003a)) (q (w 0x18a431685f70bf2 0x205c44d881c952f 0x244435889d904ee 0x6242e182d90e02) (w 0x195454cc8191042 0x207c15e8a970cb6 0x2172549c2511526 0x155454dc01f003a))) (q (q (w 0x18a431685f70bf2 0x2a7e187831e953b 0xbbc028837b149e 0x44c25484a510d6) (w 0x23fc33b8757075a 0xb6438187050e12 0x195443383ed0866 0x5fc15e8a9d0cb6)) (q (w 0x2a4c404886d01a2 0x7c00e87749527 0x17dc2fc85551543 0x3d2551c6290c5a) (w 0x146c0ff847312e6 0x7540e98119022e 0xa1414186350c6e 0x1bcc4a189d904ee)))) (q (q (q (w 0x17bc16987011222 0x19543fd88030b86 0xaf414c8aa30cb6 0x20043f587e504a2) (w 0x228e45182151526 0x146c0e9811b0ce1 0x9dc1428635046e 0x10dc2e185ef13be)) (q (w 0x250c3ab88c11192 0x196c32a89110de6 0x249448587010e12 0x94415e829902fe) (w 0x222445288c7102a 0x1a52485c21510c6 0xf9431485f50802 0x23fc33b8757057a))) (q (q (w 0x1c0c38287091222 0x9440bf89250e02 0x25cc15e8a9692e7 0x19dc3ab869492e7) (w 0x1c14384891111fe 0x5fc49287010e06 0x176c4b94a9384a2 0xaf42ed8a9c92e7)) (q (w 0xfe4468497392e6 0x1c044888a978d62 0xa640bf825105aa 0x242c4b9881f10da) (w 0x176c551490b87ca 0x228c4858801057a 0x276436f82769147 0x286a485c5c304a2))))) (q (q (q (q (w 0x2a0421983e507f2 0x25ce32a88850b86 0x1eac140810b0349 0x16c3db87bb0f5e) (w 0xc7a3d7c893004e 0xf74043830d00ba 0x36406181330c76 0xe141b48151029a)) (q (w 0x14442ad836106ba 0x17dc2fc85df143e 0x18b42d785a50bea 0x1c0a061c2bf0c52) (w 0xa5c16982850d92 0x25dc02f821a870b 0xb4c08a8703029a 0x7ca449c297070a))) (q (q (w 0x24ac4274a1b9452 0xe0423f4aa58e3e 0x1d1c02b8185013e 0x17c35b86b30d26) (w 0x454203814d0242 0xdc42f78135070a 0x21345038852813f 0x3b40e881d5013e)) (q (w 0x18d431b80e901d6 0x17bc4ec89ff04ee 0x1ace12886b10b86 0x52c49f863b07b5) (w 0xc3c2888a910192 0x2394450818907da 0x232446988db1176 0x23fc33b86b10d66)))) (q (q (q (w 0x1c1438389111286 0x94455287010e06 0x226c4324aa7857e 0x2aa6358827704f2) (w 0x13f4555c5b307b1 0x293c2b0830f155b 0x166c4ee863508da 0x21ac2e485111552)) (q (w 0xb6438089111286 0x219c43781890b86 0x196c32a8aa7155f 0x6fc44940c38186) (w 0x259c2f0852f0ffa 0x3d2553c6290c5a 0x11c405b812112f2 0x18dc1c2815b08e6))) (q (q (w 0x200c2e185ef13b2 0x1fec553865501eb 0x250c36287ff133e 0xb4c38087071222) (w 0x1fac14b8251057e 0x18a24bcc1350fd2 0x16cc2d785030bb2 0x1f3c53987db07be)) (q (w 0xb4c38089110d62 0x1eec14b8251057e 0x12c026804f0f6e 0x18da061c9790186) (w 0x1c1c4a18635013e 0x213204fc71f0e02 0x3b40ea809f07f2 0x27644ff827701d6)))))) (q (q (q (q (q (w 0x27e2e182510d62 0x1ede00e801f0e35 0x1edc1ae84bb1549 0x1e8438f863708da) (w 0x27c48886eb0e02 0x17dc2fc81df0b86 0x27e314862d0bc2 0x1ac435983f911a5)) (q (w 0x1c0438389111286 0x27c32d8655154a 0x27e06182bf04a2 0x2dc0ab81bd1505) (w 0x14bc1c289d91126 0x18a431685e103be 0x244414b8251026a 0x1c7c38089430de6))) (q (q (w 0x195407a87fa837b 0x24444a181bd0cb6 0x1ea438f82bf0e02 0x94404f87e90fde) (w 0x293c31b409f826a 0xb6438083f91286 0x5ac25d88670312 0x5440a680d90266)) (q (w 0x170c54d835d06d2 0x17d42fb85f903be 0xafc314862d0bc2 0x2aa452789dc81eb) (w 0x24444a1886b07f2 0x6242e182d90e02 0x196c32a886710de 0x30c04f87eb01ea)))) (q (q (q (w 0x53406c8132813f 0x1d415f80c382a2 0xcd40458091067a 0x2a0a045c7af013e) (w 0x226444b409f901a 0x16c2ef851103ae 0x1ac453987051462 0x94438f87011222)) (q (w 0x3d4140899281eb 0x3ac0768371013e 0x17bc4ec89ff0c6a 0x2444128805b0b86) (w 0x1c7c38089430de6 0x6f61bd858281eb 0x75e284852f097e 0x207446b83ed0349))) (q (q (w 0x177c0eb8511118a 0x29cc38386c500b6 0x1c7c38089110d62 0x3d40ef862504a2) (w 0xa044c9881481eb 0x29cc2f840f581ea 0x2a1438089110d62 0x3d4403884b124a)) (q (w 0x172433040f584a2 0x3540ebc7ff034b 0x3d43f487f70fca 0x231207ac08b0046) (w 0x27c54788bf140e 0x3a407580ed03a2 0x170c4ec89ff04ee 0x1ac44a186f300b6))))) (q (q (q (q (w 0x196c55287011222 0x2a3c464409f84a2 0x27e32a809f1042 0x212c5498a850a6d) (w 0x196c02d809f100e 0x7f447d409f8caa 0x9dc4ef843703a6 0x1bcc3ab81190236)) (q (w 0x1c0438483851222 0x14dc0c185c30bde 0x1fec40180d50e3e 0x1fbc3d487f30fca) (w 0x195404f87e90fee 0x8c12880f50cb6 0x7e204fc05b0116 0x218c3f582810a6e))) (q (q (w 0x16c04f8809107e 0x17641c48326813f 0x16c4314865b0bb6 0xdc017803904e2) (w 0x37c0a8806b00e2 0x176c557406b857e 0x27a06ac65b0caa 0x2a4a035c08b00d6)) (q (w 0xb241f6808b8c9e 0x229c40983e1115e 0xde41bb80910126 0x17e42aa8014813f) (w 0x3d6314862d0bee 0x27c19ac8a3057a 0xb24045409f80d6 0x24c45388130976)))) (q (q (q (w 0xde41bb83730122 0x1ac04f83e5066a 0x229c54788128117 0x3436d81fe8123) (w 0x1ec0e9851b001b 0x9dc4ef863501d6 0x1bcc4a189d91216 0x170c2f787011222)) (q (w 0x20544648299124a 0x9443e48889114a 0x27c5478a98813f 0x85404888a30046) (w 0x22c32a865b04a2 0x11cc352408b80d6 0x18dc0ad80b703a6 0x250c4ec8277050a))) (q (q (w 0xb4c38089110de6 0x1fec40185c30bde 0x8c07a865b0caa 0x1f9415e88a30532) (w 0x22c3f787a90fea 0x1c62045c06b04a2 0x19dc3ab86950b1a 0x1c14384891111fe)) (q (w 0xfb416c87010e06 0x196c32a88670866 0x34445182bd01ea 0x218443187eb02fe) (w 0x22e035808b1012 0x24612886b11511 0x62423684bb0041 0x160c16c863706f6))))))))) (q (q (q (q (q (q (q (q (w 0x1bac36287010f42 0x24404fc6ed1222 0x2462e1801d003e 0x62445588f505b1) (w 0xddc1ba898d07b2 0x9442ef85090122 0x125404785728123 0x7441fb83e30a0e)) (q (w 0x9dc07487590e96 0x170c12889d90d62 0x1d04285809f05d2 0x27e2e1801d003e) (w 0x276435880e914dd 0x62416c87011222 0xdcc1ba84bb115e 0x24219ac25106ee))) (q (q (w 0x154419a80f5013e 0x17e40ef852f0aaa 0x16942f085f50bee 0x18a431685ad0b5e) (w 0x27e2ec84fe8123 0x235c19ac3dd0b66 0xcf6539865b1196 0xe6c1ce801f05d5)) (q (w 0xdce1ed83dd009e 0x27941f0c37d12b1 0x2234466850b0b06 0x15542a8856306e6) (w 0xdc4539852f0a9a 0x14de28884fe87c7 0x16b42d783dd119e 0xcf423883e30c56)))) (q (q (q (w 0x18d431b856108da 0x1c0438389430d8a 0x281c46b433d94e6 0x1ac42f8c8cb07c7) (w 0x9dc0e889d901d2 0xcf449582510b86 0x3a407681d103aa 0x17bc4ec827713fe)) (q (w 0x944358865b0b86 0xc3c28886e0867b 0x15f42c1856106f6 0x238451886c50a16) (w 0x14bc2a887050e0e 0x47c0c4862b05b2 0x232446988db11ca 0x9443588a73067a))) (q (q (w 0x230219ec6550cb6 0xbdc1d6464f9256 0x7b408481070a16 0xc0e9819f03d6) (w 0x100c203828703fe 0xf3a001c2510656 0xfa41c680ef05c2 0x1d2438b800308fe)) (q (w 0x1a4c34b870f0db6 0x5e40c2868d0106 0xe2b3856305b2 0xdc42f785c30fa2) (w 0x2d4075810c833f 0x24ac0cf40b58242 0x170c2f786350c6e 0x67c49588da833f))))) (q (q (q (q (w 0x1b1c38087a10c9e 0x1bac36488ff0da6 0x1ba437686ef1222 0xcae07489d8833f) (w 0xddc1ba88bd07b6 0x67c358833d1156 0x196c12882c1042a 0x5420cfc5db0caa)) (q (w 0xdde037833d81be 0x2461608091033e 0x1fe20cfc0f51545 0x15842368473066a) (w 0x196c3fd86350c6e 0xcd62e486551006 0x3a4327ca070ff1 0x11cc17083ca8d2b))) (q (q (w 0x1c5c34a838d07ce 0xb640c5817d0d2e 0x1e9c3d2870b0d8e 0x3a40e881d5066a) (w 0x9444ec82770ffe 0x196c3fd87f30f52 0x195440185ef0b86 0x1dd4268809e8d2b)) (q (w 0xcd449f814b01b2 0x29cc3ff85610582 0x196c3fd863708e6 0x27e32a88030c6a) (w 0x1741c482ef064d 0x534064806d075a 0x14b219ac3470296 0x7d427d85af0a9a)))) (q (q (q (w 0xa1c1ed83dd06e6 0xcd21b9c115127e 0xd1c04f83730bb2 0x1ffc39187f914e6) (w 0x11c424f849d0d2e 0x159c2b1846d08e6 0x18dc0c5817d0ac2 0x1c043d082d90c6a)) (q (w 0x244437586c911fe 0x94416086950dd2 0x1fd43f987a90fde 0x17bc2e1865b0ff6) (w 0x67c2ed86551006 0x1fdc1bb82c10fea 0x13f2048c2c10122 0x3d454e409f8b66))) (q (q (w 0x21843f580d5033f 0x1ac04582c10122 0x1c04495880080d7 0x18dc001808b9222) (w 0x1f742e185ef0c6a 0x23fc3648801116e 0x1b1c37686d30dd2 0x1e8448887010dde)) (q (w 0x24ac46c40038dd6 0xc47386590123 0xe40089110e02 0x18bc06ac4990cb9) (w 0x1ac444f88d0866b 0x1e021b9c25111c6 0x3240a8806d00ba 0x19dc288830f1522)))))) (q (q (q (q (q (w 0xb64381870511fe 0x196446c818907da 0x2344471837311ce 0x22dc44e80030d62) (w 0x85412888011172 0xaec1bb85db0576 0x14441fc819a8007 0x19dc35888d111c6)) (q (w 0x1c0c382891111fe 0x5fc06889250e02 0x22dc44e8003103e 0x12e2001c2511002) (w 0x22c31b88d908da 0x1bac3d085c30bde 0x12243bf88d08337 0x24ac46c84b908da))) (q (q (w 0x1b1c380819b11ce 0x66e40086ef1222 0x22e40cd86b11519 0x66e00182511002) (w 0x2a5c045840111b1 0x231c12888010336 0x177a045c2bb06ee 0xdce288819b87f2)) (q (w 0x2344471837794e6 0x249438089110d62 0x231c001808b103e 0x242a001c2511002) (w 0x27a045ca8300f2 0x27e1ed83df0c82 0x7440288a0906b1 0x27c07482750222)))) (q (q (q (w 0x334069808b11ce 0x231c288830f1522 0x234445b889d0fba 0x9443588a7311c6) (w 0xa5c463818907da 0x1c0c47f89430de6 0x1c0448887050cee 0x1ae43a6449d8e3e)) (q (w 0x3b4203812108fe 0x27641c2863701d6 0x196447385c30bde 0x1ac44a1849d11b2) (w 0x94438f87011222 0x2764075808a870b 0x1c41c483248117 0x4440a4808700a2))) (q (q (w 0x27c074893f01ee 0x6241f68511061e 0x22c473865911b2 0xe14008802301be) (w 0x22743ee88c70cc2 0x250c3798297116e 0x238c46887050cee 0x1c0448886b114e6)) (q (w 0x4d440082510e3e 0x244435888d107f2 0x2004128871f0e02 0xa0408581f880e3) (w 0x215414b8071103e 0x231c400886d0006 0x21840cf400380d6 0x9dc49a863480d7))))) (q (q (q (q (w 0x1c62e181d50ace 0x61c15686f90c35 0x12a2045c18102f6 0x1a4c3358381085e) (w 0x18d423b84710ac6 0x1bac3ab87a10c6e 0x226c440410b8dde 0x1ac44ec827710f6)) (q (w 0x1ef437d810b0293 0x170c1f6887510e2 0x67e12885ef00e2 0x242c4888a790e9d) (w 0x7a4028805500ae 0x7a606889730866 0x1ef4045819f055a 0x2a041f6887510e2))) (q (q (w 0x195444285ef00e2 0x146c003408b84a2 0x277c31b8635080e 0x1bac36487a1050a) (w 0x1b6c0a485ef0dd2 0x61c34980830d6e 0x21d43de818102f6 0x9442f780710b86)) (q (w 0x56420380b4800f 0x1e8435b82850c6e 0x1bac08586c90d5e 0xfb412886e90dde) (w 0x1ef40a485ef0b86 0x1c42e1887510e2 0x1c0f482510bde 0x21d41f688850116)))) (q (q (q (w 0x1e540865510e2 0x21dc07a801f0f05 0x17e431685550a9a 0x2d615e808b8c52) (w 0x85405a800710f1 0xc3c2888aac800f 0x21ec539888107f2 0x18d423684730ac2)) (q (w 0x52437587a10c6e 0x22142e185ef016b 0x42e1288a810caa 0x7c00e80150ed5) (w 0x170c12880b4833f 0xfe441540b58bde 0x290c53d41e990f6 0x47c2e38629057e))) (q (q (w 0x42c05a81f9910a 0x12e205ac84110f2 0x1e8431b846d0802 0x7a2140c5c30dd6) (w 0x9442f782810d62 0x7e405a887d0216 0x1c08588791082 0x2d632a8884800f)) (q (w 0x1eda085c391075d 0x18410d41f9802a 0xc00387ec80c3 0x43402b8764800f) (w 0x61c08942818226 0x11dc4ac42ad80ae 0x484143438588e2 0x1b6c35b81ff093b))))))) (q (q (q (q (q (q (w 0x2a6a041c0830d26 0x1c42c41ff802a 0xfe450f40078006 0x19b438a82e0893f) (w 0x120437a86c089f7 0x100c02b8155031e 0xebc087810d0efe 0x1bbc47f86af0d8e)) (q (w 0x3bc1c683e90dd2 0xc0038882831f 0x1e2e089b88007 0x1c8a34ac5630e19) (w 0xf2a352c423085e 0x69c27646b39266 0x9242b981dd0a3e 0xc3c2648a0909fa))) (q (q (w 0x130417784e28d83 0x74402885030646 0x15ca370c1ed03e6 0x1bd627e85030492) (w 0x1be600d801301cd 0x1c56264850d09d9 0xeba38bc5ef000d 0x1c661f680d10866)) (q (w 0xf343a6c7350d4d 0x1d3e1c683ed02ce 0xdca3c1c7570949 0x5fc40c47af8b96) (w 0x147c2b847b78312 0x224e0df84de9057 0xc2c44bc56109f9 0x10c020810e913f)))) (q (q (q (w 0x22ae00a8a949147 0x18a20cfc877033d 0x543c34877857e 0x17dc2a4862a8f0f) (w 0x25ce4a2857c915f 0x23e04780870499 0x7b426081d109fd 0x143c275497989be)) (q (w 0x14c42be498d85f6 0x108c1d749938ac6 0x130c26f499f871e 0x7439049b98a62) (w 0x1ada4ffc015003e 0x101c09081d90d96 0x3ac07682390342 0x277c14286370c6a))) (q (q (w 0x1bcc4a189d904ee 0x94416a87011222 0x1d3a0ecc5ef0b86 0x1b2e2e180ef08e6) (w 0x8e428d809b0709 0x18d409d84370952 0x1d5c13b89df0c6e 0x244437989430d76)) (q (w 0x249438087030e12 0x94414c80d10866 0x17bc2e1818907da 0x174017833c870b) (w 0xbe191831d0152 0x18d426081d114b1 0x24444a1875d04ee 0xbc17783b10e56))))) (q (q (q (q (w 0x1e82017c5c3061e 0xbc41c433d8d3e 0x59a017c5ef04a2 0x18aa3a7c9d912b6) (w 0x28ce0e585511466 0xbc1c5899d1071 0x290e2b084fe805f 0x1d3c41980e9005d)) (q (w 0xe1440283ed0d96 0x20b43d888290fce 0x89c2fb862a805f 0x97c0958271003a) (w 0x269c039806f0e42 0xafc417814b02a2 0x16fc064802e8257 0x208c51988370256))) (q (q (w 0xa5c2e985db0bb2 0xe1440281d9057e 0x209c41a883d0312 0x1ec4416865b0caa) (w 0x27fa017c7e71052 0x5ac24b412b905e 0x12ec0a683f702d7 0x4ac51a8369097e)) (q (w 0x18b431485f70bf2 0x5fc41a8805057e 0xa5c0ec44978312 0x17e409585551046) (w 0xafc31686290bee 0xe1441a474f900a 0x250c31b846d0972 0x1d3c54389250e02)))) (q (q (q (w 0x18bc2e185ef092e 0x1f9c41487b1105a 0xbbc01f4385805e 0xfe09d83ad00be) (w 0xfc2198a6b1069 0x1ac4089883300a2 0x244435d88ff0cee 0x1c0c382826b04da)) (q (w 0x34449287310e02 0x9c4028a8702fe 0x18a414a82bd057e 0x209c1c2883d023e) (w 0x20c441d8251005e 0xc3d988250fce 0x139c178870c804f 0x159c31a402f9372))) (q (q (w 0x1a521c2c5ef007f 0x125e2c1857d06fa 0x17bc34ac4770c6d 0x15c1c086908e63) (w 0xb8c172875c8d23 0xdc41b786328e9f 0x5560aa8636905f 0xe3c21184710815)) (q (w 0x1a460c386908817 0x27fe1c78403075d 0x18aa519c18505b1 0x143c3604a358aa2) (w 0xb7c1d84a598ba2 0x27fc23f4a6f85c6 0x19ac3a1844294f7 0xebc1a883b08887)))))) (q (q (q (q (q (w 0x129a3a1c70d06a3 0x16e2540c36b06de 0xbda541c2eb05da 0xafc40342f78e22) (w 0xd241d64a85857a 0xdc42c04a878696 0xafc4054a8986d6 0x10c0208110951b)) (q (w 0x2a4621184a4951f 0x1c72549c2510e9d 0x198c333861b0aca 0x36406f87748acb) (w 0x7b401281f0952b 0xebc1a88442804b 0x284c00f444393fe 0x60c16a49ff8386))) (q (q (w 0xe0430d4a978532 0x7b224bc583092e 0x2a8254cc1d1036e 0x2a6e3fa85f70bf2) (w 0x2a7602b81850225 0x2a8606c80df10b9 0x2102551c1bb09bd 0x17e40cf408b8116)) (q (w 0x5454d4aa58bee 0x1fd62fc85f70fea 0x29a23c3c8a70f0d 0x743bb48a78ac2) (w 0x22e645c801f002a 0x15f42c182390e49 0xe4406683b09537 0x14c426d87230cde)))) (q (q (q (w 0x14ec38643b18a76 0x13fa017c9b9005e 0x7040f944db9532 0x1334278453180aa) (w 0x2a9e26682ec9533 0x2ab613b86df04f1 0x6e60dc81d303d9 0x2872557c1210509)) (q (w 0x6e43338a1d80aa 0x74450488d09563 0x2ace12882770d62 0x12e255ac39b0b71) (w 0x210c4ac44b987ea 0x256255bc8470f6a 0x2a8a451c8a314de 0xb7c1d54aa3898a))) (q (q (w 0x14fc3054ab985c6 0x68c1434abb8876 0x37c01042878eba 0xa1255ec81901b2) (w 0x61416d4abf82ae 0x1f4444889589583 0xbcc0e08a249587 0x12e2562c98711fe)) (q (w 0x20344ac44b98912 0x13143334ac78f5a 0x3b413c4ac98e3a 0x2842566c2511597) (w 0x146c24e4acf84a2 0x17a41508922893b 0x9641c8869a95a3 0x37c06c877c8d37))))) (q (q (q (q (w 0x2b5623f863695a7 0x2b5e40e80d90e95 0x232a050c0a100b9 0x22b45614ad9861e) (w 0x1e4c39783ac9587 0x102e08d840a95b7 0x2b761cf825f0b71 0x2b7e2f4829b13f5)) (q (w 0x245e2de8431122d 0x1ac2570c3ed1225 0x2b8e1288717126a 0x5de08b81770271) (w 0x26ba572c5190eb9 0x2b9e1f68381030e 0x182a524c3e91491 0x16f41f6843115b6))) (q (q (w 0xaec06c827095b7 0x171c32c8a2095d3 0x25f61f4897c95d7 0x2b5e40e80df15ad) (w 0x1b42576c6c70ddd 0x196425c46d18a82 0x30c01a80a095df 0xc744f783250916)) (q (w 0x2861fa830f096e 0x145c09086b90e45 0xa1405b8283050a 0x172c1fb85de8187) (w 0x122e12481dc87eb 0x145e2e4850309fa 0x18ca4f7c5451125 0x1cd44a183cb113e)))) (q (q (q (w 0x14e456f46338b82 0x1e543064adf8b76 0x2bc64f78545120e 0x2172579c6770ea5) (w 0x246c30a4af58076 0xfb44c0877e95ef 0x17942f387229303 0x16cc1e14af98c16)) (q (w 0x2bf6244892695f7 0x2bfe17f8afb09dd 0x2c0612982550cc5 0x44a581c59b0c69) (w 0x3da067c055019e 0x28ec2524b0582c2 0x2c1e3578757021a 0xb62584c70105b1))) (q (q (w 0x2bb43bf4b0b8e0a 0x4a41464aed8d62 0x9845304b0d84c6 0x172c1f9892694c3) (w 0x2c464888276961f 0x279a589c6c50e0d 0x162c2c28865149e 0x279e2db83c08b17)) (q (w 0xf0a486c90d05b5 0xe641ff8b1585fe 0x2c5e0e681c710ba 0x2bec277850d10d5) (w 0x2c5e17f8b1707fe 0x21842a4854f03fd 0x16342c28aa89633 0xb64380891110d6)))))))) (q (q (q (q (q (q (q (w 0x219c0c187eb1637 0xf04230880910b2 0x16ec436895107fe 0xf0a58ecb1710d2) (w 0x3bc0884b1f87fe 0x7cc35681109643 0x2c8e0bf8b1a8d5b 0x16ec43682bf1012)) (q (w 0x2c5c43488590fd6 0x2c6e0c48b1a964b 0x18a2593c7eb10b2 0x219c594c4530cb6) (w 0x2c742d78b25164e 0x2c5c43485bb10da 0x189c2238b18962f 0x115c3164b1d8c52))) (q (q (w 0x17e42fb8b1903fe 0x1a9a58ec861163a 0x3bc592c10d0cea 0x16341fa886507d2) (w 0x202442c817f01a2 0x21a432d8b1d057e 0x144c2de886d0b7e 0x2c5c43185bf10d2)) (q (w 0x19543254b178fd6 0x2cae1b98864964f 0xb6438089111551 0x219c0c4858d0b0a) (w 0x1fac4358859162e 0x97457a84ee962f 0x2bd658b85b5017e 0x16e2596c1810219)))) (q (q (q (w 0xfd2597c5c70bea 0x21b443388650cb6 0x2cc62de83ed07d2 0x38c4048b2310b1) (w 0x2c8e5988863162e 0x177a598c5c910d5 0x162c32d8b338802 0x1bbc13c458b8d8e)) (q (w 0x2c8c2c685850b16 0x162e43280ef1662 0x218c433816710b1 0x16342c282789647) (w 0x2c8a59ac86501de 0x1bbc35783ff0802 0x162c32a85df166a 0x2cc458b80c901de))) (q (q (w 0x1d34086458b90ca 0x2cc40cd4b23879a 0x196c58d8866966b 0x162e2c58859166a) (w 0x21a413784cd1329 0x21b42de85bb10c6 0x10243f58b170b16 0x2c6e589857c8b17)) (q (w 0x2c5c06e80e510b9 0x17dc0ff4b358b16 0x187c0cb8026966f 0x21a4264886a9673) (w 0x2cee59a88630b7e 0x16e4289826915e9 0x2cc40cb8003081e 0x21a458b858b1542))))) (q (q (q (q (w 0x21b42fc8b3b0b7e 0x209459a88630b7a 0x9a41368b1c84d3 0x21b42df8869162e) (w 0x2bd659a88630b7a 0x2c6457a865b1671 0x21b458b858b1542 0x218c2df88690b7a)) (q (w 0x144c2754af5966a 0xc233835f163b 0x162c5508825032e 0x16fc43485bd162e) (w 0x2bd459d8b3510c6 0x196c510400384d2 0x16fc43688690006 0x2cc459a88630b7a))) (q (q (w 0x9a612585708007 0x196c43585c91665 0x113c0ff458b8812 0x2c5e47f873695eb) (w 0x189a0cdc5cb0335 0x118c58c81ff0bee 0x2c62598c861089e 0x2cc4314862d0bf2)) (q (w 0x113c2318b369633 0x2cc6430862d0c4e 0x21aa599c8ff075d 0x1c044a180071656) (w 0x47c404818305b2 0x189c59885a50bc2 0x169642c858b10ce 0xed2595c06b107d)))) (q (q (q (w 0xe343f581ed0dce 0x13fc432830b03a2 0x1724288837309fa 0x148441f81bf10d6) (w 0x162c433851f0a9a 0x1c0449546e78a16 0x11cc1c687eb0c66 0x16b42f0811f10ca)) (q (w 0x18a42e4851106e6 0x219c2ad836510d6 0x21a437388590b16 0x155457a43738b4a) (w 0x2192035c86100d6 0xdcc1f3886b06ee 0x2c6443486e700d6 0x1ae2d2858b10ce))) (q (q (w 0x1c641b9c72d02cd 0xe343f580ef01a2 0x1024001819b10ca 0x219c03583779012) (w 0x1982035c8590b16 0x21ac2d2c5c907fe 0x17e422586288cc3 0x1ac33088628dcf)) (q (w 0x2bd60c487ea80d7 0x15f258cc3ff11d1 0xafc1bb4b318a7a 0x1ac42c858b10ce) (w 0xb62035c66110c6 0x147c1344377929a 0x1ae035882484d3 0x19862d085931559)))))) (q (q (q (q (q (w 0x2cd61e68599000d 0x19e438087351286 0x16742724b3787d6 0x286e50d84de9673) (w 0xfac35885a10799 0xf8259dc0ef079b 0x112c1e043e18702 0x2cfe26785b8967b)) (q (w 0xefa5a0c5ed12b1 0xe341e54b43872a 0x2d062f58b40968b 0x2d1e16c8b130afd) (w 0x1a345a4c68700c9 0xb644a684a69697 0x25363f5818907d6 0xdec19280511641))) (q (q (w 0x1c2433b8757094e 0xb643f583eb0e0a 0x2c8643387eb0312 0x1bac36387a11669) (w 0xd5c2514b358dde 0x17b44ac849707c2 0x5f40c585670ac6 0x1e8416c8639000e)) (q (w 0xd5e38287530ee6 0x176c2ec8b2110b1 0x1954432858b149e 0xfac3f54b2180d6) (w 0xb625a6c58b10ce 0x2bd63d3870b15ea 0x24c41e585990c6e 0x1ee442d885f06ae)))) (q (q (q (w 0x170442c858b10ce 0xc2c035865510de 0x19545278b21169a 0x2c86432858b00d6) (w 0xf025a6c30f10d5 0x125407b844b0176 0xe541ef8b0f02de 0x2d461af8308969f)) (q (w 0x11c41d88567092d 0x1b84298863508ee 0x166c4ee825307da 0x1b04554886310d2) (w 0x1b145a6886b169e 0x250c47f89871462 0x1c0c38287071222 0x6242e182d90e02))) (q (q (w 0x217c59088250fd6 0x219c00187b910b6 0x195443788590b16 0x1ac2e985db0bb2) (w 0x2194527894c8763 0x15842bc84fd061e 0x195442c858b10ce 0x21a426485d30bb2)) (q (w 0x1ac1d8886b0a16 0x21bc52786388af3 0x2bd42c5806b0caa 0x1b0442c858b10ce) (w 0x142c43588690af2 0x1ac2e985d90caa 0x3da035c8250762 0xf7c1ec816f0176))))) (q (q (q (q (w 0x15e615282d28763 0x25ea2c5c91b13c5 0x225c43546e18c8a 0x1ce41e548978c6a) (w 0x253659987508797 0x25fa57ac943146d 0x25624bfc38d0862 0x1832590c5670ac6)) (q (w 0x21a2599c5330bca 0x1084297853912de 0x178c001860f13c6 0x2d3e2cb860a92df) (w 0xf2c2514b5389ba 0x128e47f83aa8797 0x183a5aac70b05a5 0x1e3c3674b578bce))) (q (q (w 0x2d6e580827a96b3 0x251e071894712a9 0x34c3314b5d8576 0x19642ef4b5f819a) (w 0x7c44b1827c96c3 0x25ce4b9863496c7 0x25525b2c2ef15f5 0x103424a4b6781c6)) (q (w 0xec40b783c116d3 0xfcc2e58b0f1296 0x25942524b6b872a 0x16841e749658c6e) (w 0x1bc436383cc96db 0x293c00387a70f4a 0x3bc2e283c910ce 0x21b42f1862f0fd6)))) (q (q (q (w 0x2aec43143cd80d6 0x202452d8aa112aa 0x158c2b385b309a2 0x18d451b8897054e) (w 0x1c043d08a3305a6 0x1ba448886eb0f1e 0xc3dc885b10be 0x171443585c90802)) (q (w 0x21b42f18409079a 0x25ca550c7eb00d6 0x158443485390a16 0x74428185050992) (w 0x21ac2e48aa104fa 0x1024035886d0bc6 0x2a863f580ef0b8a 0x5e45b7cb010c35))) (q (q (w 0x1b5451982d90a62 0x142c2be87790e16 0x13242b088690a72 0x75443585030a0a) (w 0x217c358827d03a2 0x1ac43687b910b6 0x1fac07785c50812 0x1416550886f0b8e)) (q (w 0x2dc62e3840116c1 0x1c045b8892b10cd 0x2a8443785051222 0x1292282c4090fd6) (w 0x1372550c3ed0862 0x16e429c850b0982 0xbbc17f825f10d2 0x18fc24883c301ee))))))) (q (q (q (q (w 0xe54587894b0762 0x177c035886d0006 0xeaa248c5cb07f2 0xc741ec82ef0716) (w 0x26bc550837b08da 0x124443183ed0862 0x1c2447f89870eae 0x219c0c482d90e06)) (q (w 0x1ac436800316e2 0x172c20487eb07f2 0x9f2248c50510ca 0x21ac378850303a2) (w 0x3a42e188970f4e 0x172c20483f907b6 0x21b4248886f0bc6 0x141443285b300d6))) (q (q (w 0x225e0c48aa08c7f 0xa9c43580a11011 0x12bc25882d3052a 0x1d5c44b88670956) (w 0x18dc3d387a50e16 0xfe42ef863f08da 0x21942e584090fd6 0x1ac43685e30a0a)) (q (w 0x218c248886f0b86 0x14e428584dc8143 0x1b0418e886905de 0x167c433886b095e) (w 0x1bc43ab8279112e 0x3a431b87a70f4a 0x2841ec83df08da 0xfe42ef8003130e)))) (w 0x21942e584090fd6 0x1ac43685e30a0a 0x218c248886f0b86 0x143)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12483207226),(3,1720444884831969367),(6,2150098839976533167854894152990724),(10,1053962173398220933),(14,1053962173398220947),(15,1053962173398220963),(16,1008895386771816544),(18,1333122667058085893),(19,990908478737612924),(23,65305546117986417163236324783140913188),(31,1720444884832141359),(44,1188963496839159812),(45,837764099160416317),(46,9664798852),(48,90673421238057828436123665),(53,16980066362),(56,572024226241175593),(65,1924905700249282630647034802247058569367169066872187518982),(69,9445872497403911209004),(71,1450143),(72,11807051237433834741785),(79,5213210691916013078894813218652310),(80,126038339006127329476296745),(90,141304223744064),(92,129660319644891343849947155),(97,28683330126454147512456834814764752020243250118679),(103,84628054184646193965113349),(106,141304291885153),(122,77380587498742744551366789),(123,10604437650),(124,14362534034),(125,14362591383),(133,102762974726248130400124947),(143,139105066270805),(146,140753999036629),(149,128657491853352),(155,14610226646838981910546),(164,93696437024588427627479065),(170,14093884496544901898271),(174,15975303723791711158294),(179,84628386424216046014742548),(181,1144036915530088603),(187,703177749821822150881258446868),(199,423332202143578285781845620160614044475412),(203,15033704604),(205,17181769943),(207,128657491853376),(210,17181761752),(220,1333122667326545955),(222,202324166148200),(235,17181638680),(236,314456417236930350764007850009),(238,11678310562),(239,140754468954238),(240,15436464295),(244,17180573760),(252,8634058124478226202668),(255,8634058124478226317370),(265,71334187369105191335133341),(278,3514709),(308,131407546204351),(320,381130874041596084227757177187676652208132),(323,68627764261104865740497530268925845530),(324,855787295844155546),(327,123160135082128),(342,84628386437713650757304337),(348,9445872513898734117021),(357,17047216314),(358,1926992330709070757955680296026116),(366,89070240825411),(368,2670663),(371,887298196832829572),(372,109412279795844),(373,950348591616016516),(374,1022406185653944452),(378,1459212463857246212),(379,1787984032748314628),(388,1026937276964839556),(390,126458200121478),(392,16577519750),(405,170434436784187),(409,14942340130748496445506),(410,141304156643425),(411,923326993851793540),(414,115759148765143262890180658),(415,986377388634980484),(416,1058434982672908420),(418,128657491853447),(424,102762974708232082422341652),(427,571695480031220491718350556043108560674822),(428,70126110225840184721735812),(441,103064505173339140929011732),(443,23689961504),(449,1513262256791060496),(450,1720444884563222575),(452,123159329734800),(464,981902380739747986),(470,12544200349672429617172),(472,9076770979996205891733),(474,12618009843415447552025),(485,2393564522011669832017055712936006),(486,1008908579635912762),(493,999917878962077846),(496,2150175605558518093897894350536710),(497,1008924525172277344),(506,140753059455191),(516,15637889082),(517,1022576860345939324725442863133),(539,12986944725439058542621),(545,31058292597392628380069232249604641961585353654292),(565,1135036313546424476),(575,12913153249393756520478),(576,12913288357932669026334),(577,12913288357382577635358),(581,16040386722),(584,9408731292577034616873),(585,1008928926708973726),(586,1144037465621479582),(587,500916747792812261799893425865210026246150),(590,427441510614278955070829866640233979936786),(591,140753999012055),(593,126034796753829742013726788),(604,9445881507354093740192),(611,262473515126743566870785343492),(618,1053968771944571042),(621,6004202381119869449360043687084073),(637,2878011856363014193158),(640,1071984270166769830),(642,7305748370552791711785),(651,1044962122311188642),(660,131403183644834),(664,10920940921525389959173),(667,1108016365720846502),(690,151100326310065394000640701755082638671876),(693,1648386740300103726),(696,131407344877742),(697,139654017663150),(700,175930249584685),(709,38388006981259838450270240),(721,128150638416193211930918962),(722,17181761749),(747,139105067114622),(760,1008897586063212630),(777,63145550647122476612680803369643114532),(779,1004422576154566802),(781,14462598659850004201478),(793,562187348620351752458918858299258488676434),(796,210015244632158),(797,139653010940059),(807,1040422783454724120),(808,1044956624082018502),(815,14351864145614343290884),(816,767547912445682109608594898948),(817,14499438098204019703812),(818,71032730632416633300484259),(819,14647012050793696116740),(820,14794586003383372529668),(821,14794766178158820032578),(822,14610172612439680614406),(823,15089733908562725355524),(824,2150158270771006118235230364327970),(825,3547417),(826,227054990016537),(827,3449113),(828,1441205211435073561),(829,16980598910),(830,14020088513050675290172),(833,3252489),(834,3350793),(837,3350797),(838,14351918195407746891782),(839,1711436586065633340),(840,15827743286948316454924),(841,14794640053176776130566),(842,14093884496544902422559),(843,15089787958356128956422),(844,128451984121095870547787811),(845,1032478869355459468289701797907),(846,3121509),(847,127243944051482240049889330),(848,3252501),(850,123314344747336099095494722),(853,13171538285660035973212),(854,257518126052185780245493891080),(855,3514649),(856,170430141186073),(857,115759001083088888255889478),(860,3350811),(861,3416349),(862,3547421),(863,130568490055422470280331314),(866,3481969),(867,3514711),(868,3416379),(869,38386973832974677137629204),(872,37783433390985883588984877),(873,3481897),(874,3547433),(875,3186987),(876,3219755),(878,8670825501939333480618),(879,193138594917351632440735694852),(880,77682892722613247452635286),(881,309521886338974361763350609932),(882,3547437),(883,1153060607526346940),(885,3449143),(888,3547447),(889,3383611),(890,76775866397583089350754502),(891,3547451),(892,116559172567189),(894,3350845),(895,89070240825423),(901,3547457),(902,14499618272979467206722),(904,3252549),(906,129757876101284),(907,1720444883154165819),(908,102762974748764479068282905),(909,774708206148550700),(910,14610298737421724516418),(911,175926223003693),(912,89070240825384),(913,15053020595190753755202),(914,237708971168674583382570696710),(918,2793753),(919,3449173),(920,14093884494344469569567),(922,3383639),(924,2892119),(926,1144003375592931454),(928,1026909785281298532),(929,534980375342558108005023515616144156803092),(930,729668911339962396),(933,126454710026372),(934,2810137),(935,15237560108917600051250),(939,3514721),(940,963859390498111574),(942,124826092412252981700476978),(944,563013732344012859),(945,3449189),(946,193138595101796555179694358532),(949,89070240825408),(954,89070240825368),(955,1134996176338190460),(957,2535603293493636200440489587474482),(958,954852191243370580),(959,1540282755446382617),(960,574471886044236157014057746564),(961,15827743316089871466528),(962,544758000333823975430472908932),(963,1053962173800874068),(964,542275168120246298004132249732),(965,66801232054392092378579076),(967,3416445),(968,9224218816400468500634),(973,3137857),(974,8032775075259130370905942308388893),(983,17181761751),(987,1008892082800304153),(992,125352715067432),(993,986391134744920196),(994,9224480051571094864050),(995,8191345281055680061594),(997,4422075386554477138967402988806307),(1016,77077323026176458423263392),(1018,139105066909720),(1031,12949965645805820968966),(1045,131407546204334),(1047,1720444884832141391),(1058,1130524467246309524),(1070,837758600931737658),(1081,9408897951063156211910),(1083,1153060609606779037),(1091,3023145),(1093,94912114091322506526171177),(1095,170432825540646),(1097,881448370804924729788666847273),(1099,106390084249006641368277017),(1101,127008021733399),(1103,9076843046387409870919),(1105,254443782598804386995916655380211666936254822057410576),(1107,1044962122311327855),(1109,8634058124478226071580),(1111,1139539913710731452),(1116,1135035763589218428),(1140,1031445275444158674),(1141,106389051204313617468227613),(1142,103374595089852933341896726),(1143,12618969115634038399007),(1144,102763233088753752615854100),(1145,8301962670360853979270),(1146,176477455138841),(1147,14020088509751603200059),(1148,9445872513899808170197),(1149,2150158270771006118228631549427716),(1150,12819316881),(1151,3416405),(1152,1062977070778040493),(1153,170434436710450),(1154,3210026235790549581849),(1155,3481957),(1156,1582191371073917402547305542893572),(1157,6287861437478485036451390524882948),(1158,31434469656948460830851080),(1159,125355869642899),(1160,3383607),(1161,102763306790159455309414420),(1162,3121473),(1163,37783433305407044301848601),(1164,2924865),(1165,209461327659040),(1166,106390084249006641569333277),(1167,959370086669648029),(1168,927846538478362758),(1169,114852565098911130903347229),(1170,1441187618846122009),(1171,9076798002144061595846),(1172,572017630178148403),(1173,175928370536473),(1174,9224480046622621474994),(1175,15495701921663319408672),(1176,3449175),(1177,3137879),(1178,3137847),(1179,9335178530960543547549),(1180,9076798002144061595798),(1181,1441187618913230873),(1182,106390158035981836896362528),(1183,1269911),(1184,9335160511064274591922),(1185,3383679),(1186,3137905),(1187,8302007727799416422557),(1188,27649384508),(1190,106691983639995675218427924),(1191,11843246596168608317472),(1192,1139534415078768788),(1193,9445872513898264363165),(1194,8302007727800892760212),(1195,9298217482222181122204),(1196,2150158270771006118235229424582662),(1197,2547993),(1198,7969952814327913545876),(1199,1004422574141300882),(1200,1044961020786016419),(1201,2548009),(1202,314473646569853338256736452640),(1203,140752992379096),(1204,572021481488785468),(1205,1157541660923265108),(1206,959364587500781715),(1207,7707890118855716587452242453823546),(1208,1139540462862303411),(1209,4686022498755334209640),(1210,9445872513899338105005),(1211,3416365),(1212,3969935580539473968679928652049837540841431076),(1213,9408839395470833500310),(1214,102762974703728481855021076),(1215,2535603292888472269319629185712148),(1216,29319919527919615060738073),(1217,990912329042010260),(1218,228702781145120),(1219,3416421),(1220,3023205),(1221,127557846032520),(1222,1062976521022226637),(1223,119311239397460),(1224,70125667260751747770007684),(1225,1657394489042206821),(1226,1044961022799683748),(1227,1013427027301343380),(1228,1657381844255637549),(1229,14020097521898190503981),(1230,1040450275608510614),(1231,102762974748767778006278164),(1232,1153060609606656197),(1233,1139538264443338925),(1234,846774598091694228),(1235,139099832082580),(1236,1062977070912282820),(1237,5071112489035516588560464538108038),(1238,140204712984792),(1239,106390084249003342833516576),(1240,3137917),(1241,38388006981259840396427323),(1242,1139548159443697773),(1243,1022438076189417620),(1244,13134604256868827963428),(1245,628949104757517136685497041050),(1246,138001259675772),(1247,9335025397028340605076),(1248,75564800543957036674867354),(1249,9445881521098324631742),(1250,9408979025751650787518),(1251,9408767324131020636294),(1252,9298167914030587977789),(1253,9297996750854388424749),(1254,1148557009979408572),(1255,9224227823600260194458),(1256,1062977070777532579),(1257,12544348970109400285204),(1258,1062977070778040533),(1259,1711436584052031539),(1260,170432825614358),(1261,3121493),(1262,210015244501043),(1263,11585127268431583133738),(1264,76776013994056423057088690),(1265,14020097521899197530172),(1266,1657384043480358929),(1267,990910679572963476),(1268,14352044320389790793794),(1269,2023550),(1270,77380661420849021799112923),(1271,881451091183166767883662762025),(1272,26598766378484995591421960),(1273,127008962683044),(1274,1139531116543770772),(1275,7600855791170697281670),(1276,102815948374164),(1277,309521886338974382105658097689),(1278,7708197100478817945883887129821220),(1279,4787228088294237852349361030455453),(1280,25569009724),(1281,4612235521360849805372),(1282,114852565098911131708653597),(1283,127008022773910),(1284,127008962699430),(1285,2629913),(1286,154485746270240),(1287,1044961022799282309),(1288,1396180759026720809),(1289,71334187369106840803901597),(1290,114852565071879086100930589),(1291,139652339056759),(1292,1157564759190519904),(1293,287234733948715503537086562312),(1294,10920940890739064381445),(1295,140753999012056),(1296,140753999012065),(1297,140754334556385),(1298,7221379649562506678158901750562836),(1299,9408965504506401276067),(1300,2924841),(1301,3837215523849770369032),(1302,11843246595068828188704),(1303,1031427680707649684),(1304,3449129),(1305,175926222725137),(1306,9335178527112722612397),(1307,1720444885033467998),(1308,15495828038947439476828),(1309,9076770979996205047831),(1310,9076798002144061571095),(1311,9298217482222181187788),(1312,103367511405016791560798230),(1313,9076843046387410321519),(1314,7708157486397560741648699153219644),(1315,9076793500193768792262),(1316,102762974726247580644352020),(1317,102765963355508643740688466),(1318,56825896815999337094086801),(1319,9371954913421210411066),(1320,8154447273364238590130),(1321,1040453574210543766),(1322,170435510452274),(1323,14020097521899197399100),(1324,139653480751319),(1325,21103644603738431038246131263311314950),(1326,1071986469458567338),(1327,9445881518899032973502),(1328,9224227824150619988131),(1329,1040440927812501562),(1330,11437733491714717794329),(1331,103367511432038939215175705),(1332,1071984270166999255),(1333,77380661308244735987212448),(1334,7708157486397560741648699153154068),(1335,12544308436063486500884),(1336,227054990090265),(1337,2023510),(1338,93998336303003415255498774),(1339,106179065807071620372715647736749119029252),(1340,1908800),(1341,58160621122086417846642413886219993108),(1342,14757827656764711682078),(1343,12987512183940916641824),(1344,1585320401054588960),(1345,75566940325728392431321220),(1346,139100904849436),(1347,12544182333624384331796),(1348,24696913999),(1349,16913342588),(1350,139100905013276),(1351,1261056276323049479),(1352,106389051217826065685323808),(1353,15237560108917600051259),(1354,89070979162136),(1355,1441205211435065373),(1356,1062975419295498403),(1357,61146678563863869803045129868105875462),(1358,84628054292737532555853841),(1359,8523368657784785109128),(1361,107598678076773038303813667),(1362,139105066909760),(1363,1031449119036588164),(1364,93700274253630220622250009),(1365,9076820523440800456902),(1366,6287839154557777859074045694312452),(1367,52177918776150750412983125185648623634),(1368,8052849504587476586312412143173638),(1369,767598995206998646621584449561),(1370,9224480046622621491378),(1371,425883413369146834369548369936),(1372,12544308438262711230531),(1373,14020088513050675159117),(1374,1008895386972848156),(1375,94905178115550791935975447),(1376,1441187618913198097),(1377,554629177676250378731163729936),(1378,1032473428561955796012945801221),(1379,3164318368661698062457567396986896),(1380,17614319712659435622169271163013873668),(1381,1396180759026589721),(1382,1396180759630569497),(1383,1396180759630700585),(1384,14020088509750059687965),(1385,954852191981707348),(1386,7748747065010334177936279434084382),(1387,126454710050844),(1388,1040454672580345942),(1389,309521886043776930733535469588),(1390,1126035161941237907),(1391,4612140935320428830745),(1392,102763306790157805840179220),(1393,572010484828954649),(1394,1022575349041176433238810968114),(1395,12987070831176964055057),(1396,801735852434890899),(1397,17114636513),(1398,423386199433297945),(1399,1148541614803312800),(1400,2535603292888730582289501911359529),(1401,2892057),(1402,1860056473481953374),(1403,37783211994021603979001888),(1404,8276163990502950416001006710652994),(1405,1022435876964696212),(1406,77078097811945552831226054),(1407,8560320693277451124884),(1408,1769950940862922756),(1409,1720444884563640371),(1410,10805764242),(1411,583965419778733641544080756008708475133972),(1412,27649384480),(1413,28186255392),(1414,9224227824150619857043),(1415,122060220833990),(1416,227057070391334),(1417,3023169),(1418,1031443076219551892),(1419,2810197),(1420,125908847075538),(1421,176478999117928),(1422,129757741859012),(1423,117112082825364),(1424,2576140869556192473976841217114118),(1425,2393557092557860895820887300947988),(1426,26599577990188242537988116),(1427,9408979025753060262078),(1428,1139548159779446972),(1429,77380587498732848811556908),(1430,84628386437707053687554068),(1431,1148557008368713906),(1432,1657385142992019501),(1433,1711436585663029308),(1434,770037092184147797705814106134),(1435,2576158202832952998975697724842006),(1436,107598678076771387828633636),(1437,103374595089854583011991577),(1438,9335038908376978964628),(1439,9224480051571229081778),(1440,2576170576490284032236265043787782),(1441,990910679707459780),(1442,103367511432038939215175750),(1443,495455338007896096),(1444,14315015690164528848900),(1445,1582216129874555527191914881269764),(1446,118210856173626),(1447,14020088509751603519580),(1448,1026942225304035460),(1449,7708197100478817945883887130083396),(1450,29058670652),(1451,14020088509750529712188),(1452,3121449),(1453,973114566983057889694809374724),(1454,8302007727798409789597),(1455,118780098020886115820675078),(1456,1148553160480792792),(1457,4353899998299239399432),(1458,1022435876964302917),(1459,1013428677710069917),(1460,1144037465621504158),(1461,1144037465084567750),(1462,103367511405016790554009622),(1463,193138595286318041860627546116),(1464,17114661089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2376026,get4 s2376026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2376026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf642d984fd10d5 0x18d451b856108da 0x21b42f185cb0f3e 0xf02257c5c300d6) (w 0x2dac31fc3b10956 0x12bc0508395161e 0xfe42ef849110de 0x102428288650b96)) (q (w 0x24ac385873e8143 0x2dc443383eb07a2 0x1714050830b0812 0x2022248c7eb01de) (w 0x1c2c07182d3054e 0x18dc25587a70782 0x124443785e3079a 0x21ac18788650b8a))) (q (q (w 0x10242ef806b10da 0x1eec050831107fe 0x1e8431b43cd88da 0xf4c43789310bc6) (w 0x21942e280ef0922 0x11b41e6838b072a 0x1fac185806b10da 0x16841e943cd8142)) (q (w 0x21921e9c0ef0d62 0x1b1c1e98491969a 0x18dc3d387a50de2 0x178c050830b0fd6) (w 0xf4e2e1806b10da 0xf1a257cb4d0141 0x115407184b70626 0xb6415381751012)))) (q (q (q (w 0x24443c7870112de 0xe644aa45058dd2 0x8c07181c310ba 0x20fc580880916ba) (w 0xb4c2bc861b054e 0x1ee442d885f1466 0x9f40ea86b108fa 0x18bc1e98a4f0a0a)) (q (w 0x102405083ff079a 0x2194077806b10da 0x8e2e187eb095e 0x13fc40485b316cd) (w 0x18d44b78561054e 0x1c0438189430f1e 0x141413e81d10046 0x21941868a4f01de))) (q (q (w 0x178c2e183d3095e 0x1024035886d0c5e 0x1eec050831107fe 0x2d4a011c3cd0fd6) (w 0xbfc43485390a16 0xf041e1842105de 0xed443243cd8006 0xf4e3f5838b072a)) (q (w 0x275c2c78aa910d5 0x202421c82a70c1e 0x1e3c1e983cd01c6 0x1c0c4888735130e) (w 0x219c0c482d90e02 0xffc011886f16e2 0x1fac035886d0006 0x8e050830b0812))))) (q (q (q (q (w 0x23fc5838a4910c9 0x10c449587030e12 0x21b4001818907da 0x28418887eb00d6) (w 0xc4601188630f76 0x21b4188838b15c1 0x23fc011886300d6 0xc463f5892b0e06)) (q (w 0x34c33083b50921 0x1cd43ab8ae70622 0x24ac38087091222 0x1ac436885b10be) (w 0x218c050830b0fd6 0x296c53143118046 0x28dc2b1856710d6 0x1e8455d8a330c6a))) (q (q (w 0x2444375878f0e02 0x1ee442d885f0dd2 0x218c05087eb0006 0x1ac43685e30046) (w 0x158c52d43cd8b86 0x28cc55d8635146e 0x754385878f0f42 0x9f439f87371262)) (q (w 0x170c2f180ef1482 0x21ac187886507d2 0x1ee442d885f079a 0x1fac035886d0006) (w 0x8c43180a10616 0x21941c683b48007 0xc4438083f90e6a 0x21bc5b888671256)))) (q (q (q (w 0xc2c20487eb0006 0xe01188630142 0x2bda011c30f013d 0x97c42e406b854e) (w 0x5b432640a184ba 0xf6c2d7839d01ee 0x3da188c48907b2 0x74c48443cd82de)) (q (w 0xc42c43d383aa 0xf6e3cd86788007 0xf02204c5c716c1 0x2092248c39507e6) (w 0x166c35840038006 0x28242458a68895f 0xd9c03a45058992 0xbd2360c14b028e))) (q (q (w 0x18323dcc65f0e1e 0x10b45ab47bb8b36 0x130e2618ac8885b 0x20962f285350c19) (w 0x182a42dc2bb123d 0xc044ae485d91e2 0x219e35887fe90bf 0x21a62ff85cf1569)) (q (w 0x242612182470369 0x252e2fd86051171 0x22aa0afc15f13ed 0x96c4e748139026) (w 0x25be21f8a489157 0x1fdc3fd83e70ff1 0xfb41f488ca939f 0x23041f588be93ef)))))) (q (q (q (q (q (w 0x21ea4e7c9cf13ee 0x97c3b54a3387d2 0x16f45684a4f835e 0x25fe2de897e94b7) (w 0x186a4a6c94d0949 0x84234ac5c30d2a 0x3741734a638486 0x215a550c3c1077e)) (q (w 0xc22554c8550caa 0x10843144ab586c2 0x1c5c128833c9593 0xacc146433d8bde) (w 0x206a568c5fb04b6 0xa5a6c74101b2 0x10cc4a64b538bd2 0xd741c4494d8306))) (q (q (w 0x2d862a089e296af 0x184630a85870c21 0x184230ac2a11015 0xbbc21084dd0d3a) (w 0x18325b9c3c30782 0x1e3c5224b5396a6 0x5c42494a4591fe 0x16e25bac64b0c92)) (q (w 0xafc2334b778742 0xd0c28f86250c4e 0x192412585710676 0x2d4a5bcc5f50c9a) (w 0x2d325a9c2950562 0x138a5a6c81b01be 0x1ce41e84b7b8b7e 0xad4094814e87a3)))) (q (q (q (w 0xec05d82ec8e73 0x189a176c3bf0782 0x298c1484b7d8a92 0x6c00883430f12) (w 0x2bb2097c12f04c6 0x105424a478988e6 0x64c2354a6382e2 0x15c41c384bd096a)) (q (w 0x7c00e873c870f 0x5fc482446b917a 0x1114228801e96ff 0x2e0e29786109703) (w 0x4325c2c1cf04e1 0xfac5964a0b9416 0x2d43144b2d81de 0x8361068290970f))) (q (q (w 0x17562d385d51329 0x2c925c4c6d503d9 0x1bc435f4b2584a2 0x1545b746bf8d62) (w 0x2e2e0878a9d16df 0x11aa5b7c05716dd 0xc32235c8bd002a 0x96c050430d809e)) (q (w 0x22f6301894a8143 0x7e20ffc86103fd 0x133c43941f99092 0x127e2e5849e9093) (w 0x2632430c0e315a5 0x97c57448738992 0x20962dd88249297 0x102a097c605025d))))) (q (q (q (q (w 0x16f455d440b8be6 0x27be2dd89ee931b 0x2852282c50f0a09 0x174404f4a158542) (w 0x1f2e13087ca813f 0x8a55dc811158d 0xb7c3dc40238b9a 0x25fe1f3897e8f73)) (q (w 0xbb2522c5bd1489 0x262c3c042ed8b66 0x262e15d89fe8f03 0x2cea4ffc5bb15e1) (w 0xb8c3304ac78b8a 0xf4e02283d285c7 0xf82330c5c511d9 0xdc459043e186d6))) (q (q (w 0x21762de885c91db 0x2dba19ec5c10679 0x16fc0174ad38082 0x2ba62398b36805f) (w 0x1592559c5c31565 0xdbc221456586e2 0x2bc62dd8b728887 0xd5a54dca891535)) (q (w 0xcec2af435788e6 0x250c00345598ab2 0x16f42f1860f0f1a 0xde4280455f8862) (w 0x13c2804b2186ea 0x17fc0ff404d809a 0x4ba0ffc6010bfa 0x1704574412f802e)))) (q (q (q (w 0x110e537844295d3 0x2a6a1c3c089070d 0x27ac2ef4a9b808a 0x2cee2d984ea966f) (w 0x53a3e3c12d0f8d 0x7445214b6f825a 0x4444ad827c96e7 0x256e4ad8278971b)) (q (w 0x1c0221ac4350c21 0x2e3e33c8af595ea 0xa3236ec5250db9 0x1e425c8c605025a) (w 0x1e3c42e47918c06 0x132c4ca4b9391fe 0x61c02b8110972b 0x2e5e0e38270830f))) (q (q (w 0x16ec2a281bf0dc5 0x83e10787908dc7 0x2e6622d811f0c51 0x2b12085c0cd0215) (w 0x1f0c4e04ac581a6 0x270615a812d0c0a 0xb042a885f90c55 0x255e19d89569737)) (q (w 0x1d251fc33b147d 0x2e760a5814f0146 0x2e7e442865910f9 0x2e862c2858f0c19) (w 0x18a24b8c97104e1 0x17d45d1c62706ca 0x3841e14ba58caa 0x117c1df4ba78602))))))) (q (q (q (q (q (q (w 0x14e42734ba985f2 0xefc09f83c29757 0x98448482ce975b 0x20e428588dc975f) (w 0x2ece11f82ce9763 0x216a5dac553003d 0x153400f4bb78386 0x89c2964bb98aaa)) (q (w 0x5a416789090496 0x271c26987910c06 0x984039806d003e 0x6400989c1056a) (w 0x152c5da4bbb8412 0x7160e2822f176b 0xc9c18f85110619 0x1cc5dd87ca863f))) (q (q (w 0x6400989c1056a 0x2ef61308bb69777 0x2a7a5dfc1c3045d 0x2eec5df4a9f87f2) (w 0x9da5dfc2b50412 0xf3a5e0c59f0b22 0xf945e1c38d01de 0xc8419388d10616)) (q (w 0x8f412680af153e 0x2f162688511036a 0xfe4187851106b1 0x2f1e2e288d111c6) (w 0x19cc077816711b1 0xc9c39f88d10802 0x29c0578bc5153e 0x14440da823d049a)))) (q (q (q (w 0x984471888309a2 0x2f1c053805c978b 0x27e40648801178a 0x89446382090026) (w 0x2ef45df8ab51772 0x27041048bbb038a 0x2f1600982b50032 0x8a25e3c3e91785)) (q (w 0x2eec5e28bc98386 0x137a5e2c2b50412 0x10043f84bcb8ec6 0x14de2e48536979b) (w 0x2f3e2008511064d 0x289c5e8ca9f0741 0x8bc5e9cab50036 0x82430081c30026))) (q (q (w 0xad400c89c104c2 0x2a7c4664bd58026 0x23b25ebc7fd01de 0xb6431a842902aa) (w 0x1e3c38087a10c16 0x16f437489110dd6 0x2f5c13e4bd98bc6 0x1f2c2e1834717b2)) (q (w 0x2bc5ea8baf11c2 0x23c1268097014e 0x14bc55a81d1047a 0x70c114822f036a) (w 0x98444a87d51186 0x27041048bbb038a 0x2ef415a80190026 0xb625eac4d1178a))))) (q (q (q (q (w 0x2bd60a9815b15ea 0x2c0457c8b590049 0x23b430d86970852 0x25cc1b8856715ea) (w 0x2a7c4694af98086 0x2b525acc80301de 0x1fbc4a180ef15b6 0x1a4c26e87490ebe)) (q (w 0xdc42b382df0662 0x2d644b98af515f2 0x16ec13b827d0086 0x2f0406485390a16) (w 0x170c5ac82748663 0x22fa198c3310b2a 0x9f43fb80ef153e 0xcc619888c90b86))) (q (q (w 0x634361868300b1 0x2e20a9c10102a6 0x5e42b282550722 0x228446484291006) (w 0x29bc444418d8192 0x2b0c25b88ed07ca 0x18dc0aa846d0806 0x6344c985c30ace)) (q (w 0xb64250804102a6 0x7c401285830afa 0x1b1438087a10c16 0x1bac47f878f0da6) (w 0x1ba437686ef1222 0x142c2dd81350662 0x5440e880c90a72 0x89405580a7036a)))) (q (q (q (w 0x2f2404b84d1033a 0xd1c1b2835d022a 0x29843e582890bc2 0x9840448087059e) (w 0x2ef455a8bc517aa 0x27041048bbb038a 0x9600982b50032 0x8a40da823d0499)) (q (w 0x98401281c3022b 0x13445dd8209056a 0x9f42ca8274804b 0x7041798baa82a7) (w 0x2f4a0aac50b0b76 0x8a405780a7177a 0x4c4e081c50386 0x180414589c71776))) (q (q (w 0x941308209056a 0x24240f040258032 0x70c1048261036a 0x6c5e885b8831b) (w 0x24440a942258b9a 0x29c057822484eb 0x70c1148115175e 0x2ef41848261031a)) (q (w 0x1f2c30184d3038a 0x2eec1048791024e 0x4c4e0801f056a 0x8f40f040af8032) (w 0x11b42e28a66831b 0x2bbc32483e5119e 0x24ac46b86590fe2 0x2e4a0f0c7030e6e)))))) (q (q (q (q (q (w 0x2f3446b843107da 0x22043ff88c503c2 0x4f411f8bb30ae2 0x27e414582910192) (w 0x6340da85a70b5a 0x23c297836506ba 0x9840e18229045e 0x2ef415a82091776)) (q (w 0x636057833b178a 0x230a0f0c17505b1 0x2efa11fc5bd0b76 0xed2012c18d004a) (w 0xc2c1c68913162e 0xc844e7887b10fa 0x1fb42888a9f179e 0x29c064802510f2))) (q (q (w 0x70c114811513f2 0x2ad413084d1178a 0x8245dd81c5177a 0x4c15a80191382) (w 0x2bc0c68bbf06ba 0x9843008224804b 0x2a7c419422589a2 0x170c5ec815301de)) (q (w 0x25c0538225107a 0xd740e881150fce 0x8bc0da852f156a 0x1ec441881c30452) (w 0x134401288271052 0x2f140578347031a 0x8245dd81c5177a 0x6400982b51382)))) (q (q (q (w 0x1444534402584c2 0x15e448a899a814f 0x2cda0e2c2a5015f 0x116c314422587fa) (w 0x113c00f427d8cb6 0x24544f1433188c6 0x772250c2d30807 0x172427e8b2109a2)) (q (w 0x24e1ba809306f2 0x223a188c5cf0621 0x87c0a3437584a2 0x1596555850686f3) (w 0x16022cac1cb13f1 0x6b40ee45819626 0x1b0e4ed860a8d07 0x1c044888735158d))) (q (q (w 0x88413847919256 0xe34239894c8f63 0x22d428880928f97 0x7341cc82ea8127) (w 0x10844da47f1838e 0x22d6153893a911f 0x18424a6c5410c19 0x160a4dac53f0882)) (q (w 0x1bc0a7437f86fe 0x14fc30849c181be 0x299e1ff8afe93b7 0xb62534c2ef0641) (w 0x11cc59a45818b02 0x112c22e88129557 0x113445c4ab588c2 0x2b0e463881f08be))))) (q (q (q (q (w 0x2c3a56ac3f914a5 0x234447188c7061e 0x2be62fd862a95eb 0x2342589c4911199) (w 0x138a58bc8d907ee 0x158458d4a299452 0x2cd6052805c9643 0x2d6629e850b1125)) (q (w 0x2d625d7c50b09bd 0x23a22c8c5910b0a 0x105c2dc4b5987e2 0x2ece2868836882f) (w 0xf025ddc6c315c1 0xf1a5dec3bf0076 0x18ec1ee4bbf85de 0x154c1184bc1927e))) (q (q (w 0x54420981329793 0x15342354bcd828e 0x171443d4bd1889e 0x23ce04988f297a7) (w 0x26aa04ac0930129 0x24c4e349ab8126 0x24860498920938f 0x3d200fc093003d)) (q (w 0x24c00e40f58126 0x560498014803b 0x57a4c5c0931315 0x24c5e2415f8126) (w 0x2e060498b80978b 0x2ee25dac0931769 0x24c5ea4bb98126 0x636049818c97ab)))) (q (q (q (w 0xcc2012c0930049 0xe545ac40938126 0x163c2c28a048663 0xbfc59d8b18940b) (w 0xf361e683d89677 0x13a61e384e90c49 0x18962d983b709e1 0x2d662fa82c112a5)) (q (w 0x67a5ebc5c5119d 0x8d44ac4bdb88ba 0x2f7e0d381dc97bb 0x2f864648655118d) (w 0x2f8e32a865911b1 0x28665f18a1911cd 0x2f8e227854d0255 0x18a42a6844f0f0d))) (q (q (w 0x230422d881497cb 0x254e0ef895297cf 0x19f25f4c5c5117d 0x3da33ec58f0b0a) (w 0xe1c04a4beb8036 0x12c02783de870f 0x2eee2188bba97db 0x16e25f7c301078d)) (q (w 0x543a54bf1899a 0xb9a5f9c01d003e 0xd145fac01d003e 0xc16183830517ef) (w 0x7400a801f0041 0x7400f875897f3 0xba44934bfb802a 0xfbc5c08015003a)))))))) (q (q (q (q (q (q (q (w 0x112c2354b8188a2 0x2ea25ffc45d17fb 0x6625d4c39507e2 0x52c0a781610146) (w 0x17fc18284ee9803 0x15242a78bfa9807 0x132417f89d513ea 0xe8c55a8ac293ab)) (q (w 0x30162fe87c493eb 0x301e00b800f0e95 0x19225c0c4451701 0x215a604c5f50cae) (w 0x2e8c313882117a2 0x170c4014bd18c52 0x285e2e18a169817 0x22121c4c0890711))) (q (q (w 0x170c4724c0d8b86 0x2c9e2fa8b26981f 0x30462d9864107b1 0x304e427854d17f1) (w 0x2f8e4028be31045 0x1d0215bc2b70c4d 0x305600a801d003e 0x305e0c1891b1409)) (q (w 0x1dd260cc5c50ff1 0x17044684c1b803a 0x17044654c1d91ce 0x170c4734c1f91b6) (w 0x308e3008b0c9843 0x30962ff848f0ca5 0x7a613c54b09e1 0x306a614c5fd0bfe)))) (q (q (q (w 0x13ba60dc015003e 0x4a40634c2b8076 0x3740728a82985b 0x26fe07189be985f) (w 0x30c6019803d0641 0x24ba619c5f7167d 0xeac192872f06f6 0x164c2c282ef006a)) (q (w 0x30e55f80c2806b 0x24be0e88b890e65 0x1e6e54b879b0e2d 0x1f320bec17d0949) (w 0x2afe02180471482 0x2d1227dc36d09f5 0x7244264b4588e6 0x2e264688759054a))) (q (q (w 0x30d60e381cd0ed5 0x5c0948a4d0129 0xade2fd82b6986f 0x28da3c2c2eb0f09) (w 0x2cc1e74c3988e6 0x11c454843938726 0x2ad655a88149523 0x2152531ca630519)) (q (w 0x143c4ea4c3b855e 0x30f60fa81b493ab 0x14b25edc44b17b5 0x1a642d14c3f8996) (w 0x13a642284e88b47 0x9c234cc39d1859 0xaf45174c2d986a 0x7340e38720986b))))) (q (q (q (q (w 0x310e04382ce9883 0xf4a622c2f309c5 0x3c613b827901e2 0xb4a623c25b1281) (w 0x69c2454c49852a 0x35a245c50309fa 0xb3a625c6690d46 0x26344764c4d82c6)) (q (w 0x1140a94c4f8bc6 0x295427f4c518086 0xa9c48d8a5694ab 0xb4a629c5bd1237) (w 0x13244d14c558546 0x2742544c578a1e 0x18ec2db8a62813b 0x159231dca53133a))) (q (q (w 0x277431a846d0ac2 0x54c13c81d10b36 0x8e413b45658ba2 0x31660e4827094c7) (w 0x294c62dc0e90ac9 0x28f413c4a53861e 0x294a51ec24f0b6e 0x3112529c9431222)) (q (w 0xf41914c458382 0x16ac51e4c5d86b2 0x31860ee84fe98bf 0x3132631cb0304ed) (w 0x83400e4c658486 0x772633c2630252 0xc8c00982fd0712 0x3217ec359064a)))) (q (q (q (w 0x24d431b400d816e 0x4c2192c5ef06ea 0x17b4476413182d2 0x18d21c4c6390c6e) (w 0x13ea5a0c8ed1682 0x1acc31c4c6983aa 0x14dc28185610616 0x1c52359c5110b92)) (q (w 0x172424586f50a92 0xf4a635c50d0992 0xa6c41f4c6d84aa 0x1c7c436483f90aa) (w 0xc3c62d4c6f8af2 0x10e448d4c5b933a 0xcac1ee491b8306 0x60c15382d48657))) (q (q (w 0x15462a8871498e3 0x4c614581310521 0x139a192c3250005 0x261c270c4e10b12) (w 0x87c3c584648b13 0x87e0a3814b00e6 0x31ce2dd85390941 0x31d60c182a305a9)) (q (w 0x31de1b8836f0c71 0x312a0bec47702f9 0x94c1d783ab05e6 0x2ce41d545a18b42) (w 0x2cf259cc7630e5e 0x1c4c1704b3d872e 0x1fc41e14c4b9482 0x31e617f895d0fe3)))))) (q (q (q (q (q (w 0x1fc617f87f113e5 0x13cc2768303154d 0x11c431b43038a26 0x17ac2214aa78bda) (w 0x155431544438b32 0x132c2764c7b88c6 0x31fe38a87fe98fb 0x3206231844f1835)) (q (w 0x2d1a641c47711d9 0xe2647683890936 0xdf6217837d0951 0x235224dc2f10759) (w 0x1c4417a45518aa2 0x321e02a8112990b 0x314a2b4c5690e39 0x20643db8c53887e))) (q (q (w 0x18d464186369913 0xae62fd82b89907 0x322e231844f033d 0x1ca2646c0eb0cdd) (w 0x15540cf46858d0a 0x77423986b28e53 0xe7414882430ff2 0x311c0948b0d0716)) (q (w 0xa8c00187e50bf6 0x13242e4825f052e 0x2d1452c87f883bb 0xb4c38082438e6a) (w 0x1ffc635830b03ba 0x7340e387e90eea 0x143450741dd8396 0x97c12e87750ffe)))) (q (q (q (w 0x7760ee82710b6a 0x1e6c310849f0ff1 0x65c3f28003004e 0x18240ee82bf0566) (w 0x24c41ab4c8f8ff6 0xc2c18787f9168a 0x32463d487ef0fe6 0x1d8c61887730379)) (q (w 0x130426884df039e 0x17242888c910916 0x1ff428585bf0ffe 0x15343c5801c837b) (w 0x189c3148ba30442 0x286a0e7c5fb002e 0xd6424580510982 0x1dce2e485d90bb6))) (q (q (w 0x1fe4001838d0679 0x122c0cd81cf0982 0x1dd464887730a22 0x16fc0de89a70392) (w 0x1ffc2e487fd0a16 0x174054831c839f 0x19441ac833d8612 0x16b4313862b0bb6)) (q (w 0x72464885110916 0x73c297853d0fd2 0x1ffc2e487fd0a16 0x144464884fc839f) (w 0x172428589730ac2 0x176464885169437 0x17bc50d852f0c4e 0x16c412d825d0006))))) (q (q (q (q (w 0x1ffc0e782710b6a 0x320a0e7c7fd0a16 0x1d5c21b8a1b80c2 0x14f42f7894312ee) (w 0x1c0c38481830816 0x1f943f480030e02 0xafc15e82b31892 0x1ea43f781cf052a)) (q (w 0x1fec64787e70ffa 0xeb4121872a839f 0x132418584ef05de 0x3243ff850d18d6) (w 0x10de3118c7e8487 0x90e3fd826f0485 0xe341ab872f075d 0x140c49783ae86af))) (q (q (w 0x32441d885b30716 0xfe42e587ff0a22 0x1ea406483570ff2 0x16fc28587f30fde) (w 0x73c3fd82430ffa 0x29643ff41cf8fce 0x130451481f286af 0x188e62e848b00a2)) (q (w 0x9c42da825d0a2d 0x14441878623125f 0x1f9c3fe850b0ffe 0x14f42c446238b96) (w 0xaf462487e90e06 0x1f9c3fe850b0c46 0x17401989708b13 0xc740548b57051e)))) (q (q (q (w 0x1ffc288830f0646 0x102c4bb8a1a851f 0x1c0c29e85ef1286 0x1f943f480030e02) (w 0xafc15e82b31892 0xbbc178828f052a 0x1fec3d487ef0b12 0xcf2147c7fd0b7e)) (q (w 0x1bd400982fd0676 0xec42d985170a06 0x172c3ff8511061e 0x273c1ab828f0027) (w 0x73e0e7828f87ca 0x14bc0de81c90ee5 0x122c2d686290c56 0x324428885c90b7e))) (q (q (w 0x24bc3fe850b0ffe 0x142c3ff85111922 0xafc21081dd0ffa 0x1fec0e784330fca) (w 0x6b41488324837b 0xe34359841b03a2 0x306c3fc85b908e6 0x31ac2a7830f0fea)) (q (w 0x13343ff85c90e2a 0x6b612e88af038e 0x13f42fb851f0c55 0x13442888c910dea) (w 0x1ff428587ff0b92 0x10840de8a95035a 0x73c21987e5057e 0x6f63f3828f0ff6))))))) (q (q (q (q (q (q (w 0x2ce20e7c619004d 0x1c8a0eec349069a 0x17ac2f682ab0dfa 0x139444a428f8bde) (w 0x2c4439542fd85be 0xcee2c388f0864b 0xcf631485fb1655 0x22521a6cb011559)) (q (w 0x210c55c8c350b7e 0x7ac07f81528817 0xde440240ff83aa 0x5a414880ff1046) (w 0x17ec11982cf189a 0xdf45a041698192 0x344138840b02d2 0x2a4463b825b0192))) (q (q (w 0xb7c641416987da 0x2a3c1d6833b150e 0x31dc5a0437987da 0x72434c872089cb) (w 0x96c4118833100a 0xd3407f861a8b13 0xa2c49f81a90b12 0x5a4138840b15a2)) (q (w 0xde406480d101a6 0x2a3c63b825b0bf6 0x129423984a91522 0x5f4254838107da) (w 0x23fc33b8a310eae 0x1c1438489111286 0xfb416c87010e06 0x1145c641698312)))) (q (q (q (w 0xde2205c0430082 0x1c144a188ff0cee 0x12a454887010e06 0x23fc19d458987da) (w 0x2ae42c680828677 0xdf42b18c830016 0x11dc238836f0ace 0x3342f7863512ca)) (q (w 0x1d5c547858901a2 0x1bcc4a188ff0cee 0x1c0438187050e12 0x6242f5c2d907da) (w 0xb620b4c1690006 0x62430cc381145a 0x274089462387da 0x1c1438486770eae))) (q (q (w 0x5a63118168813b 0x3a4446863b1131 0x188e3588279155a 0xbf6421859505f9) (w 0x1ace2cd859f1906 0x3b41c482e505f9 0x18ac29786b304f2 0x10840c480030bf6)) (q (w 0x320a17ec423085e 0x2a3c17e85ef1526 0x24444a189870cee 0xb6438087030e0a) (w 0x6241f680c90752 0x6f40b48423085e 0x36406f872085fb 0x1ace4028823004a))))) (q (q (q (q (w 0x223437ec3f90c75 0x1b2c07683891132 0x3a4211842f0312 0x250c33b8a8f021a) (w 0xfb416c87010e0a 0x17ec315852f0312 0x20a3b9c4210006 0x158c004800b04a2)) (q (w 0x18d41c28a8f1682 0x250c33b8c770e62 0x24ac38087050de6 0x2e2f7818907da) (w 0x203406c80df05b9 0xbf40058772915f 0x5a4211842f0866 0x1d3c33342fd837a))) (q (q (w 0x1a413981d30d12 0x15c348818703d6 0x1ce4541406980ee 0x13401281c9044e) (w 0x1a441c88051046 0x34c06683a904e2 0x10bc21983ed0192 0x10842fd862b04b6)) (q (w 0x89e1fc8a5280d3 0xab4344c8391066 0x11cc3188a7300d2 0x160c253850908da) (w 0x19dc51886c50eae 0x1c0438287070e12 0xfb41c082d9168e 0x17ec315852f0312)))) (q (q (q (w 0x96c31589e10842 0x1a621080030bf6 0x1ae412b8121050d 0x2a4c352871d0cce) (w 0x34c06683a50752 0x1bcc211842f0866 0x20e456a883284af 0x95c08682ad01d2)) (q (w 0x18d431b856308da 0x1c144a186770e2e 0x6241f682d90e02 0x17bc03c807d00ee) (w 0x1e633b8b0a80ef 0x1a2143c189055a 0x6f40b482fd00ee 0x2234113889880d3))) (q (q (w 0x31dc48880ff1682 0x11cc34480ff9286 0x18640be84a508da 0x19dc54787011462) (w 0x1d5c1be8a910e0a 0xfb40c482d90e12 0x11b423b80fe82d3 0x188c2cd89dd000e)) (q (w 0x31dc518891101a6 0x19dc54787011286 0x1d5c1be8a910e0a 0xfb40c482d90e12) (w 0xe242cd8aca81ff 0x244407f88291906 0x19dc54787011286 0x1d5c1be8a910e0a)))))) (q (q (q (q (q (w 0xfb40c482d90e12 0x131c34f40ff82d2 0x7ac13981d30e9e 0x19dc02b81870a16) (w 0x294c41942279462 0x11cc31882271072 0x2d1c253856308da 0x176c07f838113ca)) (q (w 0xea431586290a5e 0x2a3c0b48421074a 0x1c2433b86c50eae 0xb6438087050e0e) (w 0x34c2fd818907da 0x166c34a40ff819a 0x89e63b8aad069a 0x29bc414858d0c45))) (q (q (w 0x14bc2ed8389000a 0x1624210862b0c52 0x23fc488840b0bf6 0x1c044a18c770e06) (w 0x1c243ab837d1522 0x1c1433b810d01da 0x125a002c18907da 0x18ec2978c411762)) (q (w 0x20cc315869907f2 0xa1c2108829100a 0x3b4002807b0c32 0x31dc0868a9101d2) (w 0x250c33b86c50eae 0x1c0438287070e12 0x96c13885fb05b2 0xfb40c4840b0d96)))) (q (q (q (w 0x6242c4407b81fe 0x1207fc7090eae 0x1bf441c42738192 0x9cc14382fd9066) (w 0x1c1433b810d01d2 0x17ec0c483ed05b2 0x1ee03d80c90d96 0x12a45a585770435)) (q (w 0x1c0406982570c32 0x19dc547870312ee 0x1c243ab837d0e0a 0xfb40c4829705aa) (w 0x1adc2c68aae84e7 0x23b434988a30012 0x762004c5630bde 0x158c1398009050e))) (q (q (w 0x23fc379838506fa 0x18d43988c770e06 0x2a3c2f787011286 0x1d5c54887050cee) (w 0xfb414b82d50e12 0x2603d80030312 0x31d403dc09d01fd 0x24068843304e7)) (q (w 0x6f4034818907da 0x6241f682728013 0x272034c43301a2 0x199c34986a501a6) (w 0x48435a86b70d72 0xa1411c81a103fa 0x27641ba80eb13be 0x1cc431a8a9104a2))))) (q (q (q (q (w 0x244437989430eae 0xfb416a87010e12 0xc2f782950312 0x20344088a850566) (w 0x249204ec2bf0f5a 0x3440c483ed00f6 0xc04e807b8866 0x260de80090566)) (q (w 0x1c72090c80f08fd 0x11ec5d784e306a6 0x186c2cf89dd0cce 0xa045af8aad019a) (w 0x26e40ea81d300ae 0x142c56281ed03e6 0x28c462b88d50b7e 0x24444a189870cee))) (q (q (w 0xb6438087030e0a 0x235c3e88891115a 0x54c4b181ea84e7 0x33408380fd07a6) (w 0x244450840fd81a6 0xd4437d872b0d26 0x16642f7828f0556 0x2b4a1bec5870b36)) (q (w 0x7b40f98aad03aa 0x23542858ac50713 0x1bc436a847f98ae 0x224445687a70f3e) (w 0x82c1038c60892f 0x133c313852d0bb2 0x118c5fc85f70a9a 0xaac13f8027089e)))) (q (q (q (w 0x15842b386930df6 0x22b4304837d0c6a 0x213c41a87d11122 0x11fa103c5c91032) (w 0x1c0c38289111462 0x125c10382d30e02 0x5d40c2817901fa 0x235c44888ad04e6)) (q (w 0x20d440c884f057e 0x159408281f2840f 0x1c1448889431462 0x15921bec3e50e02) (w 0x7cc36689111286 0xdf416c81030212 0x2b6462b88d50a16 0x81c1f289cf07d2))) (q (q (w 0x81e41a884f11ae 0x15921beca0b05b1 0x232c46b8ad907f2 0x94c30d876508fa) (w 0x22b4556834d13ba 0x250c48887d11122 0x7442f844638e02 0x4440f580e901de)) (q (w 0x118c2cd803e88ff 0x11fc02b8055155a 0x24444a186771462 0x22b416c87010e0a) (w 0x1d34087403f9122 0x118e077810f9482 0x15439f86f10699 0x232c07784631482))))))))) (q (q (q (q (q (q (q (q (w 0x22b4635830b14b2 0x118e41a87d11122 0x1b3c4888ac50699 0xd4454d447f8d9a) (w 0x1ba437688ff0d8a 0x7b4558834d0722 0x142c29e847f0a62 0x186c23188d50b7e)) (q (w 0x1f4444888ad0cda 0xc942214351906a 0x18d431c85870b36 0x54c08081ea864b) (w 0xc943d386f10daa 0x235c1a881d50ace 0x6140bc80fd0c12 0x22b44488835007e))) (q (q (w 0x235c56c8564807f 0xf8a192c9431222 0x3a408281eb03a2 0x1c043828a31064a) (w 0x296446a410587ca 0x1b340f988d70a16 0xb640818109064a 0xf944e783e9020a)) (q (w 0x6f41038835007e 0xfa4082403f8012 0xb641398105939e 0x27720f5c83502fe) (w 0x3bc3a3858d14f6 0xdf41a68aad01da 0x22b40828a9d019e 0x250c48887d11122)))) (q (q (q (w 0x19dc38188ff0e02 0xb440bf80d10e0a 0x5fc0f5884f0546 0x6f4004803f106a) (w 0xfe14d80028013 0x4162f182a5122d 0x16f42a181dd1471 0x320c4d8860a837b)) (q (w 0x259423886190a72 0x9454a41dd8bc6 0x81e06f877683d7 0x1ff2139c7af0ffd) (w 0x2cc2ca80f10b42 0x244c3308a95005a 0x23fc36380250756 0x62c3f480030de2))) (q (q (w 0xa6c3d3879f0f4a 0x157c61c84a5054a 0x9cc3fc8473071a 0x1ea43f787f302fa) (w 0x16f448d87e50862 0x2cc13989ce8167 0x1ff2059c8010cba 0x9454a85950a72)) (q (w 0x182c3f4829b0006 0x1c2c3c785790c1e 0x1f94059875b0ea2 0x16f421885e31236) (w 0x3c63f380091002 0x6241f6828706f1 0x1c0c47f87011286 0x15a20bec7050cee))))) (q (q (q (q (w 0x95412986350cce 0x244455682270b36 0x34c64342739286 0x1c14139867706a3) (w 0x1cc2139c3ed0e02 0x19721bccacd126a 0x1c2c49543e38012 0x2772231c75b0887)) (q (w 0x1e243bf84979266 0x1ebc47144a788e6 0x129c46883e3098f 0x5f21f1c00901e2) (w 0x2594238892b02d2 0x10c40c484a90bc6 0x7720b4c46307da 0x20a420584a9037a))) (q (q (w 0xa543598a2f106e 0x208c2de891b04b6 0x245c14d8003020a 0x10c42f1818902d2) (w 0x3c40c4837707da 0xe8c1f1862f0746 0x3fc49540f18c5e 0x5f61f68169850e)) (q (w 0xc0128a9513f1 0x15e452b87e90536 0x1d6c3a8870b0f1e 0x1f9c48d80b30fca) (w 0x3c40db862f0746 0x2ce21885bd0c12 0x9c406481690d65 0xa5414d800304b6)))) (q (q (q (w 0x6dc48d8917020a 0xfb421885e30b7a 0x207a059c0f10166 0x2ac409b4105840e) (w 0x215414280eb03ca 0xaec12889d906ea 0x24442f7889d103e 0x1cc43828a310de6)) (q (w 0xa5433c87011286 0x10bc005409d813a 0x4a005c0770846 0x1f2c3fc801387f2) (w 0xe8c12187fd0b7e 0x10cc31780b31002 0xd5c00940778192 0x96c1388077139e))) (q (q (w 0x18bc07881b70746 0x74450387fe8027 0x24444ec837501d2 0x2a5c3cd87010ff2) (w 0x6b2009c0130006 0x15241ab8093139e 0x1fa40df87fd0e2a 0x96c1388a95178a)) (q (w 0x1ffc07881b70746 0x2cc40080130fca 0x193a03bc62f0fce 0xdd438b80e903a2) (w 0x1c04488894313b2 0x82c11741378ffe 0x51422780931772 0x5d43f480270127)))))) (q (q (q (q (q (w 0x2a5409b82d90e3e 0xc40081b70746 0x6b62a6823082d3 0x113c5e68c1b011e) (w 0x1fa40138c7b00de 0x1dd416c871f02ea 0x16c412f825d026e 0x1dc001816904e2)) (q (w 0x6dc1d180130fca 0x4e059880101e2 0x6fc01384370ff9 0xaf415f87e9032e) (w 0x20043f380130566 0x2cc07881b70746 0x10bc139892a8027 0x32403bc28702fa))) (q (q (w 0x3c40db825b04e2 0x1f742318a91116e 0x4c0c483ed113a 0x2a4403b41378166) (w 0x1de0c483ed08c6 0x7442ee8a4311c5 0x250c1ba8a3d0c6a 0x11b449587011222)) (q (w 0x17bc2e58189094a 0x18d20b4c5b50006 0x250c12b875d0a32 0xe941d4892b0e02) (w 0x1dc064827102d2 0xc2f7825106f2 0x118c25388d1026e 0x6dc3ee889d116e)))) (q (q (q (w 0x4c1f680b301e2 0xa1c002892a80ef 0x18bc12d82710192 0x4c1f680f1036e) (w 0x78c089400580ee 0x1c14488867706ea 0x3c4064892b0e02 0x1400183ed0312)) (q (w 0x24ac00940778026 0xf8435b849c826f 0x29c44c41698cd2 0x2b9412b417d911a) (w 0x5a425483a50752 0x78c2b0811302fa 0xd4454880eb03a6 0x2b3c1ba882f0c6a))) (q (q (w 0x250c33b875713b2 0x1c1438489110de6 0x129c1bc81370e02 0x9c42da824f0816) (w 0xc2f7807b00ee 0x62407881b7000a 0x207a002c01307da 0xabc158885500d2)) (q (w 0x1ec04e40698566 0x2a3c54880690006 0x1c1438486770eae 0x3c400282950cf2) (w 0x4c1f681890166 0x186407f82d8800b 0xbf203bc18907da 0x9c4064837d01d2))))) (q (q (q (q (w 0x6dc317825b0bf6 0x20ec1f6818901e2 0x4c00284a70166 0x1dc14b800a813b) (w 0x1ec0c480c903b2 0x14009809d0006 0xfb430c85ea8017 0x62403d81d9052e)) (q (w 0x27042ed8bc080ef 0x208c03b842101ea 0x97439081d9052e 0x2c13885b704be) (w 0x274001807b100a 0x62407881b70c5e 0x20cc2e580b31076 0x2e0028013094e))) (q (q (w 0xafc001807b1009 0x1441d800b00d2 0x182a002c0b30026 0xb64381878f0a72) (w 0x165446a85e30b7a 0x32240128135157a 0x1fec1d1800911b2 0x14427862f000a)) (q (w 0x84094821f02ea 0x2af412d82710392 0x32244278135004a 0x18bc00487fb11b2) (w 0x2e1d180050fa6 0x1cc2d7839f18cd 0x4a46008739018e 0x4c210800a8027)))) (q (q (q (w 0x2af413881c90042 0x322409a884f004a 0x96c3fd800911b2 0x2e31783a3000a) (w 0x2532034c1c713a1 0x15e415287030f1e 0x23642f185bd0016 0x18bc00283a30012)) (q (w 0x146c20380828017 0x28dc31a8ac1016e 0x2b3c56689df050a 0x1bcc4a1870b13b2) (w 0x178c3c687991222 0xb4a03bc2510536 0x30c4ec407b8536 0x1c0448886f30107))) (q (q (w 0x183421d842900f6 0x74c1ba407b94ae 0x1de3c680771222 0x22b403dc25100f6) (w 0x178c2de88910fa2 0xa6c3fd8c89026a 0x2446c800b0006 0x276002862f0746)) (q (w 0x10a4041c2510105 0x1e3c52b860d0876 0x1c0438189110de6 0xc14d809d18de) (w 0x178c64481350016 0x22b400488d90b7a 0xe8c00287fb1122 0xa6c03d40098c5e))))))) (q (q (q (q (q (q (w 0x1f4445680250006 0x178c2de884f1122 0x143fd8c89026a 0x8c411d815e8017) (w 0x14bc4e08151045e 0x1dc52b860d0842 0x27e403780030536 0x252c0058abd0042)) (q (w 0x16f42f18c89026a 0x1fec3e887d3115a 0x144278009036e 0x18ec1eb83b08017) (w 0x232c56c83f914a6 0x1c0438188ff1492 0x18bc3fd87b705b2 0x1de2e480c9000a))) (q (q (w 0x1ee09a8bc51579 0x1ec03b85bf0aa1 0x240db85fb11ae 0x1400588d9109e) (w 0x276444d837480ef 0x1c0446588d71222 0xa64492809d96fe 0x281c46540b39032)) (q (w 0xdd435880e903a2 0xb64380891113b2 0x235c049802702ea 0x9440598135157a) (w 0x240db87fb0006 0x2c46c884f0746 0x3ac19240b7800a 0xa0433789cf07d2)))) (q (q (q (w 0x15f44c985670e46 0x1b140e081bb0a16 0x176c29788d50cee 0x28d438087050e0e) (w 0x10ac16c833d15f2 0x20643db8421087a 0x9fc2fd807b00ee 0x1f4445680c9016e)) (q (w 0xe8c00487fb1122 0x1400588d9109e 0x23c0d68bf880ef 0x23640138bcd089e) (w 0x13fc2ee8c5e80f7 0x744465846d0ac2 0xdd435886370c6a 0xb6438089111286))) (q (q (w 0x1bc46b807b02ea 0x17bc0598c7b0042 0x93c2d585b104be 0x27e413880030b6a) (w 0x6dc3fd8077134e 0x236442783a30012 0x1c8a005c0050016 0x1c5446b4077991a)) (q (w 0xa94250852f00f7 0x1a0a059c0050b7a 0x13fc5688291048e 0x96c62389e10836) (w 0x2dcc31a40b78bf2 0x30e488894306ea 0xc2f7871f0e02 0x15242a78bf9016e))))) (q (q (q (q (w 0x172438a850d0992 0x6dc05988d911ae 0x2c0df88d50c5e 0x2362004c0050012) (w 0x2e15e82bb1912 0x1ea059c1850c35 0x1e3c5a9852f04d6 0x15e40e2870311aa)) (q (w 0x2c42785bd1912 0x2e00287fb0012 0x20643db809d05a1 0x236415982bf0006) (w 0x1fec00482950016 0x160028835000a 0x208c0e481c30e41 0x2e1598c3a8013))) (q (q (w 0x248a03dc4290c1d 0x2d8204ec5bd054e 0x245404e40b7854a 0x3fe153893b01e3) (w 0x165209bc17f18a5 0x57e40e818d15ae 0x57c041c0830005 0x1e3c429860f0852)) (q (w 0x14fc2a089110de6 0x128446e87010e06 0x178c2de8c7305a6 0x720afc8991166) (w 0x11640b4cc670c06 0x18140b4417d8892 0x6b6039806d1356 0x4a40be87390296)))) (q (q (q (w 0x27e40e4874b037b 0x6360c68c0715ae 0xa6c429800304b6 0x20740af8295054a) (w 0x178c00287ff01fe 0x20bc4a28a8882bf 0x76602b87248383 0x8c411782050499)) (q (w 0x6f600b81bc83bb 0x1c520afc15f11c5 0x81e28684c909b6 0x14bc29c85750ffa) (w 0x28c431a89e30ac2 0x1c0c38289430f1e 0x178c2e482d30e02 0x7240de87748487))) (q (q (w 0x96c0128a9513f2 0xa9c3f487e50006 0x90c14a82a50536 0x81e2e482068487) (w 0x95e094817d0295 0x16f40af82430009 0x2a1c0ec42738fce 0x41e0208109020e)) (q (w 0x74c02a80b10ccd 0x7240f681f30e82 0x945a689f9036e 0x20c40d88950faa) (w 0x81c44a88510e3a 0x15d429785390852 0x2ccc4f1860f0ac2 0x28c431a80b7131a)))))) (q (q (q (q (q (w 0x244437989430f1e 0xb4c38087030e0a 0x20e2f180ff0b7a 0x5e40c2834d0c35) (w 0x1c2c36a82d90a62 0xa1e3c687991222 0x199c075825504f1 0x24444c381551546)) (q (w 0x142c2de87010e06 0x5e40c2869685fb 0x1c7439182fd05b2 0xa1c4c6860b0852) (w 0x142c2de88430f6a 0xb7c17284dc864b 0x1141bcc28706af 0x160c0bc810703e2))) (q (q (w 0x1cbc3b186c505b2 0x1e4c3ca870b0daa 0x142c00284990f32 0x158c17e871c874b) (w 0xe943058429131a 0x16f42f189730ace 0x261c1ab8c510a16 0x16f438087031222)) (q (w 0x4a416e42fd8a16 0x22bc4fc814b0392 0x1145b142dd804a 0xb7462780430082) (w 0x5d40bc81851576 0x108421482fd05b2 0xc941d2898d0c16 0x142c4b985630ace)))) (q (q (q (w 0x10e2f180ff0b7a 0x27e40e481bd0e81 0x206c4288025169a 0x14e402142dd84b6) (w 0x178c07f800505ba 0x7640ad81528087 0x26340f885830082 0x1e3c51886c5146e)) (q (w 0x1c1438389111286 0x25cc2b387010e06 0x41c2c142fd8bc6 0x1b5439786c503e2) (w 0x41e3cc87930f2a 0x16544a580df05d1 0x2adc55d8bd50396 0x41c4c6860b0852))) (q (q (w 0xbf416c8179030a 0x159c27e84ff03a2 0x12644b985610ac6 0x178c07f85bd000a) (w 0x2132083c4c909ae 0xbf60a98a5901de 0x2fec012894b067d 0x25f452c8325902e)) (q (w 0x154c2a582ef0076 0x165438a84ef0192 0x13fc0e882fd0396 0x23fc31a8561009a) (w 0x1c0438189111286 0x178c2de85c90c5e 0x29021abc4c90a1a 0x244439a82fd18d2))))) (q (q (q (q (w 0x213407783e90f6a 0x3f45c543a594b2 0xbf435881e503aa 0x1a9c3c6898d17b2) (w 0x21341f480ef074a 0x18bc42187b514b2 0x7960c281790bc6 0x25f42b387cd0241)) (q (w 0x1cbc31a8a3713a6 0x16f43c687931286 0x25f419241218bc6 0x11b451b879f11fe) (w 0x4843058421096e 0x100452c8313009e 0x152c177803b0dea 0x1c5427780c90aa6))) (q (q (w 0x6140f281cb0b2a 0xd5c16c817502f2 0x16f42e48499020e 0x132428685e301fe) (w 0xd5a083c62f000a 0x26ea090c5e301fe 0x1d43018089010e 0x51c0a5836703f2)) (q (w 0x4a409082d902ea 0x9bc38d8807025e 0x1c5403481cb007a 0x96c083852f09d6) (w 0xc021850d0992 0x20c14a82a50536 0x178c07f815f0c5e 0x14bc480404384e6)))) (q (q (q (w 0x2dc2bf84c9108e 0x142c3c786c51162 0x7043cf87a30a12 0x10c1b58371105e) (w 0x10e2f185bd02be 0x20e41186b313f1 0x178c2de87c11405 0x1c540e5882281ff)) (q (w 0x3fc250852f0a82 0x6f400440ff8b7a 0x41e12d86b30106 0xa9414d88230006) (w 0x4dc40280ff052a 0x57c1398043000a 0x25e207fc8010087 0x6fc598853d0ac2))) (q (q (w 0x1c145188703130e 0x48628587070d8a 0x234462d85b3014d 0x15842b3828107d2) (w 0x22dc44e8aa30afa 0x261c38089431222 0x1c1c36286770e06 0x28c428585310b7e)) (q (w 0x11f45c5412f8e0a 0x23441f480ef0d62 0x18dc2b3846d14a6 0x22dc44e87dd0c6a) (w 0x19dc38089431222 0x74c33341378e0a 0x9e413b871d01d6 0x14ec09b859b0bda)))))))) (q (q (q (q (q (q (w 0x5fc0688401025e 0x22dc44e87dd000a 0x28c429887011222 0x1b1428589930e0a) (w 0x1444090412f8e0e 0x2ab20dec5bf0b92 0x252c08241e58b3e 0x14444bc81b713f2)) (q (w 0x15840de8855178a 0x1c0c4c385c90afa 0x142c2df87070d8a 0x6f640f87051462) (w 0x41640f80d90209 0x199c4ee847b0e39 0x15c0588aad07a6 0x7b40f9877703a6))) (q (q (w 0x41413881b70392 0x14ec29e8855178a 0x1f7412d82b1037a 0x250c48888b7113a) (w 0x1c1451885310e02 0x1c1c362850b1326 0xb320dec12f103e 0xa1431b81d301d6)) (q (w 0x944566837513b2 0x4bc0de80030bde 0x22743ee850b0a62 0x1c044a186f31222) (w 0x4be16987051462 0x1ac4520889f1251 0x1cd448883e901de 0x2342139c2d30e02)))) (q (q (q (w 0x1434264827314b2 0x3fc2e4812f11be 0x10c317815f1076 0x21545e28104825f) (w 0x207c0db81bf04e2 0x14c41c4427384b6 0x167c1798aac859b 0x142c2df8baf09ce)) (q (w 0x1bec2b3869285fb 0x14f414782ab0c6a 0x250c4c382fd0a76 0x9cc16686cd0d9e) (w 0x22dc44e87dd04fe 0x14c2147c50b052a 0x242c30d810308fe 0xa3c0018acf13b2))) (q (q (w 0x142c45b889d0fba 0x2e4202802e8207 0x2e2c30d83910216 0x40408481d507a6) (w 0x16fc07e81f303da 0x14c4357818502f2 0x13641d9402f8a16 0x2d7c33183910d36)) (q (w 0x17bc1c284210c36 0x6ec1398003004e 0x1b4c3d08531005e 0x1bbc37588ff130e) (w 0x61408186e90dda 0xe8c0ba817f02f2 0x3fc45b889d0fba 0x142c2df812f052a))))) (q (q (q (q (w 0x2342017c0431076 0x1ac42368b1714a6 0xc2f782510c6e 0x1c040de89111286) (w 0x3fc24c802f05b2 0x10c002815f1076 0x15741a183a0805f 0x22f45ea85b914b2)) (q (w 0x9c41b080d9020a 0x14342e4871509de 0x96c40f88df0992 0x21c1678b0c8173) (w 0xd9c03a88bd0112 0x1ddc09481470296 0x72c13781cd038e 0x21e40f88df0172))) (q (q (w 0x72c45c854b0e29 0x9c42a844908b2 0x5fc40f808718de 0x18bc46f82d902ea) (w 0x4dc25788d0810f 0x237c068840114b2 0xbc04387011222 0x20ec317812f052a)) (q (w 0x140af804301fe 0x2f1c46840fd8746 0x1324245830b14b2 0x2e455980028203) (w 0x244439a80fd0202 0x237c28680870e02 0xe8c0978295005e 0x57c2e480050c5e)))) (q (q (q (w 0x214a017c0ff0086 0x10e12d881d031a 0x5f439c807302d1 0x2e60e489f8810f) (w 0x20c35980870011 0x21e40288230576 0x24224839f0f8d 0x3f64028083010e)) (q (w 0x7e207fc45b0571 0x152422388130546 0x40631386291746 0x40e2a684471025) (w 0x41622b85550c59 0x4262fb85f91025 0x40e31481030c4d 0xa5402d81050212))) (q (q (w 0x17ec07f81008213 0x2f45c24101852a 0xa4409880110036 0x4be2ad852504b6) (w 0xd3c02c86850705 0x86c0f9858300c6 0x25dc51886c500c2 0x1c7c38187050e0e)) (q (w 0x4de0df850b0a7a 0x1432d840103ad 0x39c3d8415f805e 0x153400e80150262) (w 0x2e8c223825b025e 0x3fc15986290c4e 0xa1207fc65b0bf6 0xd3c2cf81d902b2)))))) (q (q (q (w 0x86c44981f30b06 0x261c51886c50c6e 0x159c379894312ee 0x1c0438187050e0e) (w 0x1c7c0e087d912e6 0x16fc0df85ef0a7a 0x320c2c0050932 0x276429889930342)) (q (w 0x1c44ef828506ea 0x24443798a310d8a 0x1c04382870704a2 0x17bc16987d91132) (w 0x10040d288dd030a 0x1d2a006c0050cb6 0x41407a8bb9003a 0x18b42fb85f910a6))) (q (q (w 0xa5c084845b04fa 0xc00682950532 0x57c5d883a301fe 0x1432d8401034a) (w 0x15245f9400d805e 0x18a43138ba3088e 0x20745bf88ce80e3 0x1c415982bf0006)) (w 0x718cb6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1523770),(2,1008876143438897217),(3,1720444884831969367),(4,90719507546152),(5,103916399198252),(6,8412287319641122414633),(9,4543804501661673148192130451275923),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1008895386771816544),(17,77682892794679637986435222),(18,102815948365981),(19,990908478737612924),(23,1134976933005271105),(26,315817929674921976922263486432884707467296),(31,102262970523709),(33,8486515687189194833948),(38,130857454854279),(44,1188963496839159812),(45,837764099160416317),(46,9664798852),(48,90673421238057828436123665),(52,129757943210147),(53,37783211994021603978772509),(56,5132068669265199557450608922820633),(59,17614096554156082120528953502343413764),(60,18858123296),(61,114852565098911131306205244),(65,842263293224878108),(67,8302016720695355310108),(69,9445872497403911209004),(71,1450143),(72,11807051237433834741785),(73,626464459966691111982079385749),(74,95668115996806),(78,14020088513048594620445),(79,636378257774015594384877731990),(80,12013568058),(83,130857387704535),(87,4686036000205347192877),(89,970568567251504534098876243974),(90,141304223744064),(91,14020097521899197177901),(92,102815948243077),(97,8377244302933689243479354058391611),(103,84628054184646193965113349),(106,141304291885153),(120,11843372712350867529757),(123,10604437650),(124,14362534034),(125,14362591383),(126,8302034735093864792092),(128,633901773121827524534665224253),(129,5192923331760871710534777691144220),(130,9445872500153832145069),(131,557129844091804503893340389404),(133,102762974726248130400165907),(135,2393542236975084175330592359088136),(138,4584290089683631130798050187018380),(143,139105066270805),(144,794831862719450081673089490985),(146,140753999036629),(149,128657491853352),(151,5071189253408354293524805956501660),(152,619035913036677177452637946002),(155,2048761074103619949595142025093144),(164,93696437024588427627479065),(169,20804059158),(170,13134644785965663854597),(174,15975303723791711158294),(175,572022029566877720),(179,84628386424216046014742548),(180,65893984287358909412515987),(181,1144036915530088603),(187,703177749821822150881258446868),(190,68010231660983016593006739),(195,84628386437713650757320721),(199,423332202143578285781845620160614044475412),(203,15033704604),(205,17181769943),(207,128657491853376),(210,17181761752),(214,31240651152300351843461196176707133574),(220,1333122667326545955),(224,572024230805045327),(226,572025878931316781),(231,77682819093261288694087804),(236,15952379017738503676527144149654249478),(238,71333560175303085180190860),(239,140754468954238),(240,21476155457),(242,6287839160905081205966211928686596),(244,17180573760),(245,842268248611397656),(252,1053962173263740972),(255,140204578537530),(259,89469292364638165696053289),(262,75566534542408513138040986),(263,1058449279075770522),(265,71334187369105191335133341),(271,23021148760014644191595623666231735954231065100420),(274,1153049063056908414),(275,4259864304158218981327103748719546120609513476),(278,3514709),(287,125358553669749),(289,4685793729849221279326955404337176),(299,557129844091804505550192017555),(308,131407546204351),(314,27716272150),(318,1139548159779242141),(320,381130874041596084227757177187676652208132),(323,518609935410068732071506349248463511953414),(324,855787295844155546),(342,84628386437713650757304337),(347,1153060608666984621),(357,17047216314),(366,68917073599646573250576412),(368,2670663),(369,93694813530953309426417668),(371,887298196832829572),(372,109412279795844),(373,950348591616016516),(374,68614657803417266240544902),(378,1459212463857246212),(379,1787984032748314628),(385,1062975417147867270),(386,1053968221517553861),(388,1026937276964839556),(390,15436792007),(392,9445881507353825304774),(399,972895181216448648),(405,767597181486169334589848281147),(408,125908847091925),(409,14942340130748496445506),(410,141304156643425),(411,923326993851793540),(413,15385138550811373772820),(414,9445872497403911159852),(415,986377388634980484),(416,1058434982672908420),(418,128657491853447),(422,65304613132088550034218054688622821380),(424,84628054382809525573066757),(428,70126110225840184721735812),(441,103064505173339140929011732),(442,170432825614374),(443,23689961504),(444,34805977432220017374024033722585635711708425297926),(446,3246919708542524112916),(447,1657384043480195089),(449,1513262256791060496),(450,1720444884563222575),(451,348491019256973627137581254768073674834054),(457,103367511405016790553763859),(464,981902380739747986),(470,12544200349672429617172),(472,9076770979996205891733),(474,12618009843415447552025),(485,2393564522011669832017055712936006),(486,74356907868128918665093266),(488,106692057435979169445494806),(489,193138594917351635189179219972),(493,1724931987959414809),(506,140753059455191),(513,11843381721201470439484),(516,140203303641304),(523,9076816020391130185906),(534,14020088509750462349341),(538,14020088505352818630716),(545,238050777505817),(565,1144042962843959422),(576,12913288357932669026334),(577,12913288357382577635358),(581,9076843046387410583717),(584,120960709206164),(585,1008928926708973726),(586,1144037465621479582),(587,188574767759411),(589,102762421323925919114043412),(591,17181745367),(592,4686036008454570123324),(593,126034796753829742013726788),(604,9445881507354093740192),(609,2048768509300306193827614299308036),(611,140754401550460),(618,1053968771944571042),(624,13134568226422339960868),(626,63473212956930449599794064531963117574),(628,633901773269419509667746979988),(637,319780864324141062),(640,1071984270166769830),(642,127008962699426),(651,1044962122311188642),(660,131403183644834),(664,10920940921525389959173),(667,130857387704486),(684,138554371768492),(693,1648386740300103726),(696,131407344877742),(697,139654017663150),(704,495453138984640544),(709,38388006981259838450270240),(712,1603346895064113193),(714,125906632155284),(721,20273120547284908781173096798333730851),(722,17181761749),(746,135805055705252),(747,139105067114622),(776,1711436585126035516),(777,63145550647122476612680803369643114532),(778,702630265642000443),(779,1004422576154566802),(780,3579082729848245059601),(781,14462598659850004201478),(786,8707894648615906992292),(793,562187348620351752458918858299258488676434),(796,210015244632158),(797,5152351079170898174805637737177238),(799,5213188402648113280125190794789062),(808,1044956624082018502),(815,14351864145614343290884),(817,14499438098204019703812),(818,71032730632416633300484259),(819,14647012050793696116740),(820,14794586003383372529668),(821,14794766178158820032578),(822,14610172612439680614406),(824,2150158270771006118235230364327970),(825,3547417),(826,227054990016537),(827,3449113),(828,1441205211435073561),(829,16980598910),(830,1711436585864306748),(833,11678343335),(837,3350797),(838,14351918195407746891782),(839,1711436586065633340),(840,15827743286948316454924),(846,3121509),(847,127243944051482240049889330),(848,3252501),(853,13171538285660035973212),(854,257518126052185780245493891080),(856,170430141186073),(857,842255046887669788),(860,3350811),(861,3416349),(862,3547421),(863,302093037177397444334397571097),(864,465517444485211665817465389188),(865,12581242475301330321500),(866,3481969),(867,3514711),(868,3416379),(872,37783433390985883588984877),(873,3481897),(874,3547433),(875,3186987),(876,3219755),(878,8744815141316982169778),(879,193138594917351632440735694852),(880,77682892722613247452635286),(881,37783433323407697573650444),(882,3547437),(883,1153060607526346940),(885,3449143),(888,3547447),(889,3383611),(890,76775866397583089350754502),(891,3547451),(892,116559172567189),(895,89070240825423),(901,3547457),(902,14499618272979467206722),(904,3252549),(906,129757876101284),(907,1720444883154165819),(908,102762974748764479068282905),(910,14610298737421724516418),(913,15053020595190753755202),(916,9335119983066211524672),(918,2793753),(919,3449173),(922,3383639),(924,66497819940297229112336524),(926,1144003375592931454),(928,1026909785281298532),(929,534980375342558108005023515616144156803092),(930,729668911339962396),(933,126454710026372),(939,3514721),(940,963859390498111574),(944,563013732344012859),(945,3449189),(949,89070240825408),(954,89070240825368),(957,2535603293493636200440489587474482),(958,954852191243370580),(959,1540282755446382617),(960,70125962651879894840049796),(961,15827743316089871466528),(962,66498779121444518171295876),(963,1053962173800874068),(964,4685909891720541519897),(965,66801232054392092378579076),(967,3416445),(968,436900846740447257),(973,4685909891719199416349),(974,8032775075259130370905942308388893),(983,17181761751),(987,1008892082800304153),(988,25390246427773483714920452),(989,14020088509751603200051),(992,125352715067432),(993,986391134744920196),(994,9224480051571094864050),(1016,8523427205130031890566),(1018,139105066909720),(1033,1053962173263609884),(1042,1711436585059000380),(1045,131407546204334),(1055,9297996777242667491372),(1058,1130524467246309524),(1060,1148547113166889158),(1069,959364588775964829),(1070,940937193163728710173769506836),(1071,7969952809928256290949),(1072,89070979162196),(1075,170439738056754),(1076,1148542164492017842),(1081,129757876101325),(1083,1153060609606779037),(1091,3023145),(1093,94912114091322506526171177),(1095,1139548157295566941),(1097,881448370804924729788666847273),(1099,106390084249006641368277017),(1107,1044962122311327855),(1109,1126004372998037658),(1114,1441220604597608473),(1140,1031445275444158674),(1141,106389051204313617468227613),(1143,12618969115634038399007),(1145,1013405584475791494),(1146,176477455138841),(1147,14020088509751603200059),(1148,9445872513899808170197),(1149,2150158270771006118228631549427716),(1150,12819316881),(1151,3416405),(1153,170434436710450),(1154,3210026235790549581849),(1155,3481957),(1156,8338788606713825362083),(1157,6287861437478485036451390524882948),(1158,31434469656948460830851080),(1159,125355869642899),(1160,3383607),(1161,102763306790159455309414420),(1162,3121473),(1163,37783433305407044301848601),(1164,2924865),(1165,4686036008453831925789),(1166,106390084249006641569333277),(1167,959370086669648029),(1168,105015240040582),(1170,1441187618846122009),(1171,9076798002144061595846),(1173,175928370536473),(1174,9224480046622621474994),(1176,3449175),(1177,3137879),(1179,9335178530960543547549),(1180,9076798002144061595798),(1181,1441187618913230873),(1182,106390158035981836896362528),(1183,1269911),(1184,9335160511064274591922),(1185,3383679),(1187,8302007727799416422557),(1188,27649384508),(1189,95118762942611),(1191,11843246596168608317472),(1192,1139534415078768788),(1193,9445872493555621273726),(1194,8302007727800892760212),(1195,1135036313747824796),(1196,2150158270771006118235229424582662),(1197,154489302958102),(1198,7969952814327913545876),(1199,1004422574141300882),(1200,1044961020786016419),(1203,140752992379096),(1204,572021481488785468),(1205,1157541660923265108),(1206,959364587500781715),(1207,841837009925958029092501790740),(1209,4686022498755334209640),(1210,9445872513899338105005),(1211,3416365),(1212,3969935580539473968679928652049837540841431076),(1213,9408839395470833500310),(1214,102762974703728481855021076),(1215,37783433305408145155653652),(1216,29319919527919615060738073),(1217,990912329042010260),(1218,228702781145120),(1219,3416421),(1220,3023205),(1221,71335257415371104779002013),(1222,1711436586065502285),(1223,119311239397460),(1224,70125667260751747770007684),(1226,1044961022799683748),(1227,1013427027301343380),(1228,1657381844255637549),(1229,14020097521898190503981),(1230,1040450275608510614),(1231,102762974748767778006278164),(1232,1153060609606656197),(1233,1139538264443338925),(1234,846774598091694228),(1235,139099832082580),(1236,1062977070912282820),(1237,619026846056096037842839535750),(1238,140204712984792),(1239,106390084249003342833516576),(1241,38388006981259840396427323),(1242,1711436583045398557),(1243,1022438076189417620),(1244,13134604256868827963428),(1246,138001259675772),(1247,1139529467410686109),(1249,9445881521098324631742),(1250,9408979025751650787518),(1251,1148522920890466438),(1252,9298167914030587977789),(1253,9297996750854388424749),(1254,1148557009979408572),(1258,76473081517829325820428374),(1259,1711436584052031539),(1260,170432825614358),(1261,1711436584052170812),(1262,210015244501043),(1263,11585127268431583133738),(1265,14020097521899197530172),(1266,1657384043480358929),(1267,990910679572963476),(1268,14352044320389790793794),(1269,2023550),(1270,77380661420849021799112923),(1271,107599010100150317097525289),(1272,26598766378484995591421960),(1273,127008962683044),(1274,1053963823134769180),(1275,1008923970248548377),(1276,102815948374164),(1277,309521886338974382105658097689),(1278,7708197100478817945883887129821220),(1279,309521885896220999688657412137),(1280,25569009724),(1282,14020088511400132444189),(1283,127008022773910),(1284,127008962699430),(1286,154485746270240),(1287,1044961022799282309),(1289,71334187369106840803901597),(1290,14020088509750864994333),(1291,17047404663),(1292,141295700901984),(1294,10920940890739064381445),(1295,140753999012056),(1296,140753999012065),(1297,140754334556385),(1298,7221379649562506678158901750562836),(1299,9408965504506401276067),(1301,3837215523849770369032),(1303,1031427680707649684),(1304,3449129),(1305,963819254229499929),(1307,1720444885033467998),(1309,9076770979996205047831),(1311,1135036313747824852),(1312,103367511405016791560798230),(1314,126035128795223068785541180),(1315,9076793500193768792262),(1316,102762974726247580644352020),(1317,102765963355508643740688466),(1318,56825896815999337094086801),(1319,98417498947648),(1320,8154447273364238590130),(1321,124830114270890395062755446),(1322,767597182076537211339758551090),(1324,139653480751319),(1325,1711436583582261277),(1326,1071986469458567338),(1327,9445881518899032973502),(1328,9224227824150619988131),(1329,1396180763120386095),(1330,11437733491714717794329),(1331,1044961021926867092),(1332,1044949476047913029),(1333,77380661308244735987212448),(1334,7708157486397560741648699153154068),(1336,227054990090265),(1337,2023510),(1338,93998336303003415255498774),(1339,106179065807071620372715647736749119029252),(1340,1908800),(1342,14757827656764711682078),(1343,12987512183940916641824),(1344,1585320401054588960),(1345,75566940325728392431321220),(1346,139100904849436),(1348,24696913999),(1349,16913342588),(1350,139100905013276),(1355,1441205211435065373),(1356,1062975419295498403),(1359,1040449725382819976),(1360,66498890031626627358703748),(1361,107598678076773038303813667),(1362,139105066909760),(1363,1720444884563533915),(1364,1157519670690938924),(1365,93998668479510228809474070),(1366,6287839154557777859074045694312452),(1370,9335106465116342353948),(1372,12544308438262711230531),(1374,1008895386972848156),(1375,12618536781614682906631),(1377,9298212976966775767068),(1379,12618969115634441052185),(1380,1153060609606516829),(1382,1396180759630569497),(1383,1396180759630700585),(1386,127008492937366),(1388,1040454672580345942),(1389,309521886043776930733535469588),(1390,1126035161941237907),(1391,4612140935320428830745),(1392,102763306790157805840179220),(1393,572010484828954649),(1395,12987070831176964055057),(1396,38386973832963681685807126),(1397,17114636513),(1398,423386199433297945),(1399,1148541614803312800),(1400,35893476559417857741561012497716887612),(1401,2892057),(1402,1135029160210251860),(1403,37783211994021603979001888),(1405,1022435876964696212),(1406,77078097811945552831226054),(1407,8560320693277451124884),(1409,1720444884563640371),(1410,10805764242),(1411,583965419778733641544080756008708475133972),(1412,27649384480),(1414,9224227824150619857043),(1415,122060220833990),(1417,8412706206637498335318),(1418,1031443076219551892),(1420,125908847075538),(1421,176478999117928),(1422,129757741859012),(1423,117112082825364),(1424,176487656161384),(1425,2393557092557860895820887300947988),(1426,26599578030720639184322580),(1427,1148557009711120574),(1428,1139548159779446972),(1430,10330613578271906013204),(1431,1148557008368713906),(1432,1657385142992019501),(1433,1711436585663029308),(1434,10805649540),(1435,140753059381374),(1437,1062977070777991381),(1438,1139531116745236628),(1439,9224480051571229081778),(1441,990910679707459780),(1442,846789374619841371450957799494),(1443,495455338007896096),(1444,14315015690164528848900),(1445,1582216129874555527191914881269764),(1447,14020088509751603519580),(1448,1026942225304035460),(1450,29058670652),(1452,9445881522746786422941),(1453,973114566983057889694809374724),(1454,8302007727798409789597),(1455,118780098020886115820675078),(1457,4353899998299239399432),(1458,1022435876964302917),(1459,1013428677710069917),(1460,1144037465621504158),(1461,1144037465084567750),(1462,103367511405016790554009622),(1463,66499000599488434212601996),(1464,17114661089),(1466,633902378359595186578265948374),(1467,619044376919506660841263349906),(1468,633902378470275646622476779732),(1469,107598235323386772274577444),(1470,9445872513899741094076),(1471,3210026235790549557273),(1472,74357571995958167096451285),(1473,1711498158918041660),(1475,9335178522162772295744),(1476,623986463419336248943912165437),(1479,314474553264218049226805313561),(1480,8080529691580627828893),(1481,126035128867282862048190484),(1482,1058473471150563492),(1483,1031427680707567764),(1484,77380587521250845002809429),(1485,9335083946572678275229),(1486,544755279439118144216222564484),(1487,141295700672576),(1488,1711436585864364092),(1489,1153060609606656188),(1490,140204712763580),(1491,972894631594532997),(1492,118211795853469),(1493,107599010154195162094927908),(1494,7969952822025031753883),(1495,107598678076771388835045412),(1496,15436906601),(1497,128108607602728),(1498,1067479020399337635),(1499,959364588775956637),(1500,1139541012483776675),(1501,2535603292888878138220547728941076),(1502,990910679573217413),(1503,990910679572709445),(1505,103367511405016791560798233),(1508,69218567184781239748165772),(1509,127243722645510762393255972),(1511,1040455222940958856),(1512,633902076238838734267370274844),(1513,14362271808),(1515,15436791927),(1517,1139539363417989184),(1518,17614096554156082120569493596040986630),(1519,11678310565),(1520,1157541660923494484),(1521,76473302842723904415662108),(1522,42540427933788688125379713754247438420),(1523,9335047913369357680668),(1524,117661972226132),(1525,10940039319),(1526,1108004270019068039),(1527,990910679572709509),(1528,9224480048271284650147),(1529,128658297274572),(1530,8634058123378244501636),(1531,1053962173263945860),(1532,1053965472738410592),(1533,1053962173935091798),(1534,76776124651994072762384510),(1535,9372085528807870210174),(1536,67707963312574717930692756),(1537,631425288764845945698136006820),(1538,9408947492308190380210),(1540,9408979023553500029150),(1541,17046626328),(1542,17046626368),(1543,17047535735),(1544,636378258290560463293145342150),(1545,76473302856242410617045036),(1546,1053967671761666148),(1547,4612222000113721507869),(1548,14362271768),(1549,128657491853336),(1550,1144052858179518583),(1551,1144037465016688736),(1552,139654889177207),(1553,9408695264887715373203),(1554,9408947493956786774206),(1555,8671001163216125796516),(1556,140204578537635),(1557,8560320698771720806533),(1558,8449455560355388473408),(1559,75566940483363176556175494),(1561,9335160516013486391474),(1563,3813556047655863219273580453986451),(1566,8338730053320861573163),(1567,9224444023324234522794),(1568,125905155538984),(1569,139650795946129),(1570,881448370657337264749968433157),(1571,1139545960823275707),(1573,118487348426653216835018774),(1576,2539527),(1578,175926222888989),(1579,139103724937389),(1580,846774598091571333),(1581,945879890288419321568889397366),(1582,70126110225840184721973384),(1585,14094708658025490399270),(1586,139650795921569),(1589,1144053409077043398),(1590,193138595286295528811232624644),(1592,1441220606745387037),(1593,572025878931316796),(1594,1441205211434950685),(1596,8449581680389092704390),(1597,9335178513916435472541),(1598,1062978720246833316),(1600,1139539363417530392),(1602,1787975236655292420),(1605,1139539363417530432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2376026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa54080827d00b5 0x144c2d389a300e2 0x34510849f1446 0x196c20081a502be) (w 0x20e2006c005005e 0x1432d8401034a 0x2ca002c00d005e 0xafc13e400d82f2)) (q (w 0x5fc068837c805f 0x2ce20081a480e3 0x2da07ac04310d5 0x43207fc2a51402) (w 0x1a0a080c17f01a2 0x9745db41098482 0x6162e38b2682bf 0xbb20c6c5cf1849))) (q (q (w 0x113c5cd404b8096 0x6f62898b3a8377 0x5a20ebc2a71409 0x11c27d4169856a) (w 0x9061608c7a808f 0x2eaa0bec2b502f9 0xa645bf42738b76 0xaae1b28be2851f)) (q (w 0x311215cc5c11689 0xb0404942cd8b7e 0x95e15a82568127 0x30da167c2a7182d) (w 0xb9426142ed856a 0xc962dd89fc85fb 0x1afa0ecc04103b1 0x170c52943578b8a)))) (q (q (q (w 0xae61f382b886e3 0x7620c5c18b0c31 0x82409841d986d6 0x55c4ee827886d7) (w 0x55e4a1891102b2 0x24442b381d518c5 0x166c13c43899286 0xea62e18004874b)) (q (w 0xece00a801f1505 0x1ac21ebc2030369 0x170c48889431606 0xf8e4ad810087c3) (w 0x11b42d988a70c71 0x13521f3c37118b6 0x25ca202c52b0366 0x3743ba440b8ac2))) (q (q (w 0xa6409b442b81ca 0x302c12187fe826f 0x7243ba42438c5e 0x1ff42dd8242886f) (w 0x158452a443d8fce 0x25a42e4850d1222 0x90c3ff87010b1a 0x90e3178c0b05a6)) (q (w 0x10ac3f284cd054e 0x1fa222bc7e701c6 0xa6c15287eb0b2a 0x90c26487fe88b7) (w 0x1f9c21e845708b6 0x10f632e85a48487 0x115e304862f0ffe 0x118e22f844d02d1))))) (q (q (q (q (w 0x90c22b44718026 0x1fd41b083be8487 0x115e314862d0b5e 0x177c09b84e90ff9) (w 0x1fa43f587e50b52 0xaf415982bf12a2 0x196c229845704da 0x20043f3849907fa)) (q (w 0x74429b41378486 0x2cc40f6856108af 0x1c14518850b037e 0x1fe223dc7070d8a) (w 0x1e6c4ec86371476 0x25042dc87eb0bc2 0x12765dc862a88ff 0x11fc2d783970772))) (q (q (w 0x250c1ff847b0fd2 0x172426887011222 0x18bc60587ff05b2 0x9b413387e50306) (w 0x20043f380e30856 0x11fe09b87fb0486 0x14f423d8b6509c1 0x1c0c4c3850b037e)) (q (w 0xe6421b827088f7 0x7d411744378b6e 0xe414c85ef0506 0x96c13287750fd6) (w 0x30cc2a6824f04be 0xf041e1845d1836 0x1fa415e89a7086e 0xb6438086f308f6)))) (q (q (q (w 0x1f9c3ff85c90306 0x4dc3fd83ff167a 0xe6121880108fe 0x4de28f81a70a6d) (w 0xd8401e8c1b0eea 0x16dc1cc862b123e 0xf0442283c7136e 0xe43f28461057e)) (q (w 0x20043ff83ff167a 0xe63fe847f0486 0x13c3f8826f1329 0x1ffc2868c6b0992) (w 0x90c400862f07fe 0x138201cc7f70072 0x6fc29e8c551232 0xdec25a42438a16))) (q (q (w 0x93e30885830842 0x81a01cc3a90071 0x1634250852f0aea 0x158427f81d104ee) (w 0x24444a18a310c6a 0x172416987010e0a 0x81e2f184c90a1a 0x19c221bc305077d)) (q (w 0x2c6211ac1a1046a 0x114c32d8a210b52 0xf601e82e688f7 0x24ea23fc02510c1) (w 0x100e2dd85390806 0x22250c0ef15d1 0x2d9c5ae84a78732 0x208c2c5817f100a)))))) (q (q (q (q (q (w 0xff42dd81c50f82 0x2ef406d82e6838b 0xe645c444af877e 0x205c012885b16ce) (w 0x2e22261c25b109a 0x9442d80e308e2 0x96c14a884d102e 0x724238802089b3)) (q (w 0x247c07189c9004a 0x1e4226dc29504b6 0x2ef455044e788e6 0x2aac4998ac689d3) (w 0x14365b686b089f7 0x9e203cc0790221 0xbbc5a145198b1a 0x38607081508a57))) (q (q (w 0x2312257c4af0781 0x1652296c5c3040e 0x20542a1c02510c2 0x14b415282a71096) (w 0x14b441845518752 0x244439a850c8a5b 0x30e2e180c28a1b 0xfd2286c0ef0a19)) (q (w 0xe542e58b0f0c7e 0x374010455f87fa 0x9d4380456581ca 0x11cc27d80068ad3) (w 0x13ee158891e800f 0x1f122bac1bf1219 0x96c27d45778c06 0x307c00288c089f7)))) (q (q (q (w 0xbc2d78b668af3 0x176c1e0458787fa 0x9c42d885b70c52 0x162607182bf08c2) (w 0x1c5a2c5c2510d61 0xa3c40c43db87b6 0x17e421b45a19196 0xa4221bc5af0bee)) (q (w 0x6fc51545a78a4a 0x1ac424b8ac68b57 0x230a24bc0ef1556 0x201a2e0c8c70806) (w 0x17022f5c2b1055e 0x3fc42545c18752 0x231c40a823f0576 0xa5401c85c10752))) (q (q (w 0x14b629688c68b83 0x170614a83a90b82 0x196c1d481a51189 0x23322e0c4010b82) (w 0x1ac446e846d06e2 0x2dc5d0858d146e 0xe420085411336 0x238a05bc9431222)) (q (w 0x1441bd82ef179e 0x6fc2ba858309c2 0x237c41d853d0a16 0x1e3c4c38701016e) (w 0xb6c38386c50e06 0x17c64cd88dc8bdb 0x17b4005840310a1 0xabc14a803902fe))))) (q (q (q (q (w 0x206c057881e8017 0xa54158800b0bd6 0x142c0df84e08017 0x2dc46f883b0a7a) (w 0x1c0438189870f1e 0x38c4cb82ef05a6 0x2c14a82150586 0x74450388cc815f)) (q (w 0x27641ba828f01d2 0x24443c7868f11ba 0xe449287010e06 0xaec40d40b78bde) (w 0x1c0c3c7868f10a2 0x17bc14a80b705a6 0x1e3c34788dc816f 0x2bd2161c5ef0e06))) (q (q (w 0x308431b828f08da 0x207c49287011286 0x18bc05b88550576 0xc2f780390746) (w 0x2bfa005c0af0016 0x9ac289840104da 0x233a005c5c10016 0x207414782430a56)) (q (w 0xc42988dd1072 0xe42c382b3057a 0x1694229847b0802 0x2e2e0800b0cb6) (w 0x178c11f853913f5 0xea446388c31182 0x2de2f1868e815f 0x1e3c47185f110a2)))) (q (q (q (w 0x1edc15782d50e06 0x235a121c2b1052a 0xc47182c30cf2 0xa5405785a50486) (w 0x18bc005865d0072 0x90e1d4852c815f 0xffc2ef826b0ba9 0x2bc28982950486)) (q (w 0x2be317800b0cba 0x18bc4638c1d0009 0xb0e32e849e8487 0x22fa1bac62f0af1) (w 0xc50b83db000a 0x2bc14a862f0566 0x100e00583750072 0x30c310826d136d))) (q (q (w 0x233c53985110b4a 0x16841ed86790e02 0xacc15f80030bde 0x2bc00582950072) (w 0x235a1edc40307fe 0x124401344038a22 0x100c0cd862104da 0x65c15983db0c12)) (q (w 0x100e00580af057e 0x1ebc23dc3a91189 0xf6c30480270c42 0x2bc15f81970566) (w 0x11b4195452b8016 0xc3c607832b8c6e 0x250c295839516d6 0x100c33c87011222))))))) (q (q (q (q (q (q (w 0x18bc15980030bde 0x2bc00582950072 0x2e1ed83f90b96 0x1cc02e8309179d) (w 0x95c39c84b30326 0x10844fc81c90efa 0xa1c012860b10c2 0xa9c0018567102a)) (q (w 0x142c425876112e6 0x230c07f853918e6 0x22942f18039047e 0x23140d288890f92) (w 0x2be20080051062 0x2bc1038551007d 0x285c0028831118a 0x139c1ba403f8c5e))) (q (q (w 0x285c00288bf007e 0xfe01c862f0486 0x238c07fcc7311b9 0x57c1cb84ae840f) (w 0x208c402808708aa 0xa9c07a42438f66 0xa1e471829b054a 0x2a463c80e500b9)) (q (w 0xbfc191831d0092 0xc3414382070a26 0x81e005803f07fe 0x16b42688c2f136d) (w 0x275c0e884210a6e 0x1e3c35881530ac2 0x1c0c077891107c2 0xb4c3eb88cd0e02)))) (q (q (q (w 0xe41ff825b18e6 0x162c46642878b92 0x1c0c488878f016e 0xa1c00182d30e02) (w 0x14ec1bf42878072 0x11e423e866d0e3a 0x94c4ee82550cce 0x1b1435885630a62)) (q (w 0x250c1f083891462 0x1c0438287071222 0x237c28582d30613 0x22dc44e87dd11a2) (w 0x18bc50b8039050e 0x20ec0e28836850f 0x81c01c803f050e 0x16cc26884e8838b))) (q (q (w 0xd2c0bc81d8850f 0x1b14380858305b2 0x54c5b186ed1222 0x1084143853703a2) (w 0x136288804d07fe 0x24443b18c5106f1 0x134305878d0f26 0x3bc4b985610ace)) (q (w 0x16ec28585390382 0xa9c00182dd0986 0x2c2f1829b054a 0x285c01c849907fe) (w 0x142c184404d8c5e 0xc4c0b584b682f3 0xa1c4cb83970916 0x11540718b670296))))) (q (q (q (q (w 0x5d40bf881f128e 0x234446f817905b2 0x1f7c45b889d0fba 0x285c01f83ff009a) (w 0x172431780390016 0x1360e282070a22 0xa9415382430005 0x714026883b0536)) (q (w 0x1fc2026c03f07fe 0x1324137848b009e 0x1724288804d13e6 0x13601f83ff040e) (w 0xe446784a111ad 0x70626d881882d7 0x3bc0e083eb000d 0xa94153800309b2))) (q (q (w 0x285c01c85e30536 0x134471816b0c5e 0xfc026843d007e 0xc457f40078c5e) (w 0xc74054805d0066 0x2ba019c2ff0646 0x18bc4628a590b86 0x2e5201fc3a9000e)) (q (w 0x31e42558b8104de 0x2fb4289849f0662 0x3fc1fc85cb072a 0x1360058007007e) (w 0x176288830f0abd 0x136003803f009a 0xc01f805d0085 0x13414d82a5054e)))) (q (q (q (w 0x231201fc0070016 0x2e3c380846d06e2 0x23040c485c305aa 0x1c1fc803f0752) (w 0xea440a404d8072 0x5bc5b48c008153 0x26741ec83b1127e 0x5b414540af861e)) (q (w 0x140c31d80f70212 0x2bc2d985af073a 0x11ec288830f0152 0xa6c153800304b6) (w 0xfc2e5800b009a 0x136317800707f2 0x23742dd891b11ad 0x275c48140a9903a))) (q (q (w 0x11b4488878f07ba 0xb545c787010e06 0x124421088d70312 0x303c1ca85cb01c6) (w 0xe40268b6b061e 0x18bc00383f9007e 0x1345b5830f0152 0x2a6003862f007e)) (q (w 0x214c01281690e95 0x2ea45d38491089a 0xe541fc881d01c6 0xc3178b6b061e) (w 0x2a414d82a5054e 0x1c317804d0586 0x174471403f807e 0xfc00383a9118e)))))) (q (q (q (q (q (w 0x2dac18788e2809b 0x1346108005118e 0x1e01f80070c5e 0x2ef41df82f917ed) (w 0x16bc2fb85f9007f 0x13620084531652 0x100432d81a508f6 0x22fa02ec0070016)) (q (w 0xdd450b800509ce 0x1601c805d0c5e 0x1c04488894307cd 0x230428885c31256) (w 0xfe401c83a908f6 0xca002c05d000a 0x2372054c3ff0a26 0x233c44c87d902f2))) (q (q (w 0x17446b892b1166 0xc34054862f142e 0x125a07fc039000a 0x20cc0b5c3eb08e6) (w 0x7063178a17106a 0x54c2b084c908ad 0x5e448883e111aa 0x22b444887d10e02)) (q (w 0x4dc5fc417981de 0xdc17c862b0042 0x2cf41e388450732 0x162414383c102a2) (w 0x5d43db846101c6 0x232c3e9817905b2 0x3fc003862f142e 0x141ff805d0382)))) (q (q (q (w 0x93209bc0390016 0x6dc11782310476 0x28ac02f852f109a 0x15c34889e50b56) (w 0x142c2988227012e 0x23343e6888d0312 0xe244a189110e12 0x1b143828a310e02)) (q (w 0x5e6273892b0e0e 0x5e44f9826f13a9 0x70407f813709ce 0x2c01c862f142e) (w 0x3fe002805d000e 0x14bc42981b703b9 0x27942d58a2b00be 0x89c04b80570d22))) (q (q (w 0x1f6446e85310712 0x250c51886c51132 0x1c1438387091222 0x18bc607892b0e02) (w 0x250c195405f9762 0xc38085ef1222 0x172c005805f1256 0xc3c46b8c0f072a)) (q (w 0x26fc3db862f16d6 0x1c00283ff01fe 0xc0a005c03900ba 0x2c54137861f01ba) (w 0x1c005849f0662 0xffc2e5839517da 0x30ba003c0ff000a 0x1c41c400b899a))))) (q (q (q (q (w 0x1407f8b6b061e 0x24f2002c62f00ba 0xac440b400787d6 0x3c3ba403990ca) (w 0x7ac3f5405d802e 0xa9414d87e50fd2 0x17e400845b054e 0x3fe41f82a51395)) (q (w 0x4de39c807302d1 0x36439c81ad04ad 0x8320bcc25b002e 0xc2c28641ad8c06) (w 0x71630185a68383 0x1ea0ecc2fd09c5 0x10ec4ed407b8bce 0x1ee2de807a83bb))) (q (q (w 0x308c004c0090105 0x7ae2f58805107a 0x2ae42f283530cd5 0x16f43078611148a) (w 0x81e3c7807b11fe 0x192106c6591385 0xa610c82170052 0x14a4032c1b30b71)) (q (w 0x2c34325828b0742 0x2a0a10cc6011722 0x1f4c55e8b0d18b2 0x96c2e7820d1032) (w 0x1f344ac422794c2 0x734138423b911a 0x37c62c424381be 0xb7654f88e48587)))) (q (q (q (w 0x257a184c60101f6 0xfdc188430d8832 0xc4e3968a488623 0x23ea11dc8a90475) (w 0x1804436432b80f6 0x10cc09c43318bea 0x142c0df81ec8273 0xd2e00e83b283db)) (q (w 0xd4e33b87050cf1 0x6c60d8801b16ed 0xd2a1b8c2bf1731 0x189c28f834b868a) (w 0x18a452f83759746 0x13542dc43798c96 0x279444784a886ff 0x19541bc43a18702))) (q (q (w 0x26842a789a887b7 0xa5c14c8bd087c3 0x14453443e7852a 0x225c07684828807) (w 0x81c3ab82790e92 0x1c0438187091222 0xb542cd858f0bce 0x81e0c48431122e)) (q (w 0x81a21dc0ed17b9 0x166c47a4207800a 0x10f60c4891705aa 0x12043a38b5f0e85) (w 0x101c0ac851d0346 0x13c27b83868347 0xc4416382c50c92 0x19641fa83f70912)))))))) (q (q (q (q (q (q (q (w 0x81a106c601041a 0xb5438487571502 0x2ecc41c43878312 0xb4c381878f0d1e) (w 0x8341fa80030bd2 0x144f583a30cb2 0x115c1c3883488af 0x144441c44579066)) (q (w 0x20d432c83f508b7 0x115e22b83ed1066 0x24443c787bb0d61 0x150416987010e06) (w 0x21c24380fc88e7 0x2522043c5bd08e6 0xc12880fd8cea 0x10f441a4087810e))) (q (q (w 0x2afc0d14087810e 0x23fc3638283050a 0x1bbc1b782e50d92 0x9e457683570dd2) (w 0xe341e480ef04a2 0x21c22b41a387d2 0x68e2f481a2810f 0x95c61182c511e5)) (q (w 0x94161875901b2 0x160212bc25b0f9e 0xdec3b682330ad6 0x12d4199817511e6) (w 0x2a24210889515de 0x77403d860f0d1e 0x1c1c3c786c51666 0x16f400282d30e06)))) (q (q (q (w 0xfd4284848907ee 0xc4457585e9009e 0xe8c10680030cb2 0x9e2119c00513d6) (w 0xa42cd82770876 0x150404b860d1742 0x95c10c884d138e 0x1964001803904b6)) (q (w 0x27a434387cf0f9a 0xe644688a91666 0x17a43478aeb1199 0x1e3c0ee807b0072) (w 0x1c04381891112ee 0x27ac1d1823305a6 0x232a01cc5bd000a 0x86645489f7040e))) (q (q (w 0x1402119c3ed070d 0x54c0e885031822 0x1ebc288809f01d2 0x1c044888ad907f2) (w 0x27ac11988d705a6 0xe410c8257800a 0xc29c87608073 0x866575820d1036)) (q (w 0x86440c83ed040d 0xe8c01c8811102e 0xe62de800513d6 0x81e15884730085) (w 0x68e2e285bd0345 0x68c00180b3040d 0x196424c85bd000a 0x10844eb42078072))))) (q (q (q (q (w 0x2af454186b10026 0x9416189110f1e 0xac442787010e06 0x11cc169860104b6) (w 0x10f40d187d30006 0x81c2de800513d6 0x341a841a38072 0x75438e870d0cce)) (q (w 0x77403d825504a6 0x19dc35881531666 0x1c0c38289110f1e 0x204407782d30e02) (w 0xfa40d1880d0f5a 0x3604385bd0072 0xe6094817d02f1 0x131a043ca8b16e1))) (q (q (w 0x3441d41798cb2 0x744321850082fb 0x3a449f8153051a 0xfe40cd830f013e) (w 0x61c63641a38a22 0x3bc35888ef02a6 0x13041778b7a840f 0x2824281832311be)) (q (w 0x7440f381e300a2 0x27c074815313e2 0x23441fc819b061e 0xd444718511040e) (w 0x244439a89870cee 0xb5438087030e0a 0x23640c483ed02fa 0x22dc00289eb010e)))) (q (q (q (w 0x8ca006c00d113a 0x2e94081409f887a 0x40e32b8a85100e 0x195c1b880b31039) (w 0x2fea0bec00d000a 0x2840c48905093e 0x15241a58bf9002a 0x113c15f8ba30c4e)) (q (w 0x144f5811f10ee 0x1c2423687828143 0xfb428f82d50c92 0x235460a81e38312) (w 0xafc5d186270142 0x47c43b844f0842 0x4aa050c00513d6 0x1408f883503c6))) (q (q (w 0xfb425241e38842 0x62433c87090eae 0x11b424987af11ae 0x147c0c2864902e2) (w 0x27ac08f82150ab6 0x29fa0c2c4d7000a 0x15f42b0864907da 0x1c1c38486c50eae)) (q (w 0x61460981890cf2 0x27ac05081e30a16 0x2e8c210844f0a5e 0x47c15f88770c4e) (w 0xb22050c00d000a 0x1714286418582c6 0x16440f2889283c7 0x195405041e58a16)))))) (q (q (q (q (q (w 0x81a050c00d02fa 0x1ebc402881706a2 0x2e8c233840d16f2 0x203408f83a30c52) (w 0x20641f687b71022 0x207210cc00513d6 0x202448288170f5e 0x1cd433b82190566)) (q (w 0xb5438087051222 0x28432a87b7001a 0xb22006c00d02fa 0x12e40b18c090496) (w 0x2862e789c50912 0xb520bec42f0935 0x2b2452440f181e2 0x1c0a10cc8ff0566))) (q (q (w 0x10fc16a80f10676 0x340bf80d10467 0x3bc1f142e5810e 0xacc0c2433b84a2) (w 0x20ac18c8627097a 0xfd44e28c090496 0x196424483f70622 0x19341348626830b)) (q (w 0xc23682b31812 0x5fc077833b1646 0x47c32c89eb01a2 0x2f5c467838d000a) (w 0x47c4f5800d030a 0x3022134c00505ca 0x122418883f509ee 0x86400142e58cb2)))) (q (q (q (w 0x40419d858d0d52 0x34407785c507c6 0x9a2080c005023e 0x25ba10cc6590166) (w 0x23fc134c0d10b7a 0x17a407843198d52 0xe8c545820d0006 0x27ac1f28409119e)) (q (w 0x5fc10c83e9000a 0x47c0c240f1801a 0x8641f488cf01e2 0x1964059800513d6) (w 0x235c04f88e281e3 0x8661898b2c841b 0x11b4189c94f05a9 0xfb4219865516f2))) (q (q (w 0x5fc1d188d7041a 0x3c400289eb001a 0x236450c8100841b 0xcee4fb80051196) (w 0x5fc4688a0d1659 0x1ebc12b8a1886af 0xf2410680f1000a 0x8c074807084af)) (q (w 0xfb41fc87af0a22 0x836106800d04ae 0x1c643a385850699 0xd4420382e30906) (w 0x1aec47f86770272 0x1c0c382815b1222 0xb5418980710e02 0x22a444688330316))))) (q (q (q (q (w 0x5fc00281010f9a 0xd5c32a843301a2 0x3440bf82330676 0x3c410689f7001a) (w 0x9e42cd868e801b 0x1c0438189110f1e 0x8365aa876881e3 0x3ac1788b330655)) (q (w 0x2a8c26e82cd0f1e 0x14e4106870301e2 0x228445d87e105a6 0x11aa075c00d000a) (w 0x18a4082854d088e 0x3405988e4820b 0x165c075420d800a 0x238433e850b0d1e))) (q (q (w 0x1c0c3c788e514b2 0x28642de883d05a6 0x12640068005041a 0xfa417081e281d7) (w 0x774599870d0e26 0x1c04381878f00f6 0x228445d85bd05a6 0x3400280eb11a6)) (q (w 0xdc4080882083bb 0x12640ee88e71432 0x1407588d307d2 0x27c46d40eb801a) (w 0x27e006800501d6 0x153413880930c55 0x16dc37a848b0a2e 0x2084080c0af0b66)))) (q (q (q (w 0xaf41d082e30e32 0x16fc285812110ae 0x144418783f911c2 0x81c47288d314b2) (w 0x24444f588a11176 0x1c0c47f87010e6a 0x1c243ab87070d8a 0xb54382867706a2)) (q (w 0x236c41e818907da 0x27c473811f01d6 0x2922006c005001a 0x28fc1bf409f86e6) (w 0x1acc0128013073a 0x96c40288230012 0x3ae41180830396 0x41e40281071045))) (q (q (w 0x34c38083d304e9 0x196405980428243 0xc15282a7052a 0xf62021c00d0536) (w 0xe743d7830f0c8a 0x180400481eb01d6 0x214a075c3f913d6 0x24ac38089110346)) (q (w 0x3415282951392 0x2d4454f41dd8c02 0x16e405680a509aa 0xe7400982ed035a) (w 0xb1416385950252 0x89c55e8021138e 0xb0c01286010fa6 0x6b41bf420d84b6))))))) (q (q (q (q (q (q (w 0x89e0128129073a 0xa5424f87af0e96 0x9400289eb001a 0x89c174831c8467) (w 0xbbc06485950bb2 0xb8c1bd83ab15c2 0x68c1a889af1502 0x244447f86770eae)) (q (w 0x1c0438187050e12 0x10c4119818b1256 0xb0c106818907da 0x16f414a83a3004a) (w 0x27ac300800d054e 0x96c0ee83f9000a 0x24440d1881c83bb 0x77440c892b0e02))) (q (q (w 0x180400682a7052a 0xa541d180eb04b6 0xc00282a5054e 0x3ae021800d0536) (w 0xc8418581e31611 0x5a41af831f0bba 0x2b405280c7073e 0x271c0c4821f01f6)) (q (w 0xb0c0948013058e 0x1acc0f588351066 0x201441180090106 0xa5400283a30f66) (w 0xc12d82a5054e 0x3ac4fb800d0536 0x33409040838086 0x260404f892b08ea)))) (q (q (q (w 0x62421880ef0316 0x21344218847013f 0x3415285bd1392 0x70428b40cd93ee) (w 0x235c38085b30a22 0x5d407d82d9018e 0x4a4586821f058e 0x2af401085c513f2)) (q (w 0xa9c1d187d31196 0xb0c01289f70c02 0x96c0068295019a 0x5a62cb8bae8243) (w 0x233429c81c18c16 0x3244a58595036e 0xb8c1038ae10eb2 0x1d5c55c83511502))) (q (q (w 0x23fc4c3878f0cee 0x1c1438489110e6a 0x62c49587010e06 0xb0c09081890862) (w 0x16f40068295004a 0x33606689f704b6 0x2034408809f102d 0xa9c2de80cd1032)) (q (w 0x3ac04189f7001a 0x3414d80030086 0x238c0d188d08087 0x1cd433b8351040e) (w 0x24ac38087051222 0x23640c483ed1076 0xa54300825b010e 0x20e44e88b7001a))))) (q (q (q (q (w 0x2824210803506b1 0x1440e88c010646 0x1e40a982790192 0xc3c074893f02ce) (w 0x19dc3d785110046 0x1c1447183f91222 0x6241f682d90e02 0xa541d1817911b2)) (q (w 0x21c0484035801a 0x234435889110e02 0xa64128881f006a 0x10c00680830006) (w 0xe6c24783dc806b 0x195412d83788087 0xfb41bb84a480f3 0x2f7c28388d70312))) (q (q (w 0x311c09f83d504e2 0x192429081c508da 0x27ac12d83750696 0x9f42108627174a) (w 0x3414a8629089e 0xd432a8005023e 0x47c4f58079058a 0x3414a8035000a)) (q (w 0x192412d83748107 0x1e416380830926 0x18a4227827d13d6 0x47c00682950caa) (w 0x1d0203cc035000a 0x7e400a850b18ae 0x15f45bc825d04be 0x19242b083750a3e)))) (q (q (q (w 0x1b143ab84a508da 0xfb416c87070e12 0xa5c1558c130312 0x27ac1d180790006) (w 0x189c2978421174a 0x18a4227827d026a 0x47c00682950caa 0x61203cc035000a)) (q (w 0x10345bc408385ca 0x19543d7808308ce 0x4bc2a6834a8107 0x18a45d28aeb088e) (w 0x21e12d86550c4e 0x19dc1d684030225 0xdec381870511fe 0x13e40648b4705b2))) (q (q (w 0x88441589f90a22 0xa442b081b30422 0x103c2098649188e 0x119c4fb8343081a) (w 0xb1404180870f6e 0x27ac1d1825b07b6 0x14bc3148421174a 0x3414a86550c4e)) (q (w 0x1e40028035023e 0xb6459086488107 0x204c3db850b081a 0x153408188051036) (w 0x16c14b829912ea 0x18a45d289eb0006 0xa5432a86270a5e 0x1401a811f001a)))))) (q (q (q (q (q (w 0x194a01ac08300f2 0x1e6162828b048a 0x20e0a780a30295 0x762043cbb509e1) (w 0x2462178423074e 0x4a45868c650521 0x6640528308813f 0x11ac0b0835f06b6)) (q (w 0x27c2d78605018e 0xe400981ad043e 0x1cf406c894b0252 0xa9442b80250586) (w 0x3414a83a311ce 0xd4002825b0fc6 0x145c10786f48027 0x2bc31d85b3127e))) (q (q (w 0x234c288830f07f2 0x3414a820711ca 0x24444f588a11176 0x19dc1a887010e6a) (w 0xfb441e82d90e0a 0x1401a88db0312 0x14009811f005e 0x196c08282b68027)) (q (w 0xa8c42b89bd052a 0x4c41082a711ce 0xe60028035001a 0xd407782dd11a5) (w 0xbbc028837b000a 0x1d5c1d681130952 0x1c1438488ff0cee 0x5fc16c80710e06)))) (q (q (q (w 0x236c21983ed01a2 0x1400988210072 0xc3c0804013806a 0x234c47283f90a22) (w 0x215c45088bb040e 0x244401789eb052e 0x19dc1a887010e6a 0x62414a82d90e0a)) (q (w 0x47c1f38a1907da 0x239c14c8821107a 0x34009886f0536 0x20da006c005006a) (w 0x31044c3878f064a 0x13ec1cc8703036e 0xa942848b6705b6 0x150432c822507fa))) (q (q (w 0x20c441d88351046 0x20ca009c62f001a 0xb5424887010cea 0x20d4071825108aa) (w 0xc07f800d1062 0xfbc57e40138026 0x38c18d83c6805f 0xff432c84bf0bbe)) (q (w 0x27ac418883508aa 0x18bc006801302ea 0xb1410882908027 0xe6461181290aee) (w 0xac43008c41038e 0x20ca01ac4fb04b6 0x10842cd84910d62 0x15142dd86110c1a))))) (q (q (q (q (w 0x18bc4f58035106e 0x97c173403581c6 0xc142fe87c504ba 0x12441e1844d060e) (w 0x1ecc41983f3072a 0xe6071862f13d6 0x183421085bb1625 0x151441b40718c22)) (q (w 0x17a4358803900e2 0x38c01a800304a2 0x1c0c488878f1062 0x62415282d50e02) (w 0x4c411883b001a 0x21dc23088308027 0x3400985f50caa 0x2e841d2860c8027))) (q (q (w 0x1c0438189110f1e 0x16b4601403585aa 0x2be28c8034813f 0x150433c89150c21) (w 0xc02d8904818f 0x20cc07780ae80b7 0xff4284824f0912 0x10e441a8659044a)) (q (w 0x1e3c3628ba10c22 0x1c0438187071222 0x3441885411276 0x208c151817f0c5e) (w 0x26b2057c013100a 0x3441883f308b6 0x124c1ba8648819b 0x18a41ed844b058e)))) (q (q (q (w 0x27ac159825b1652 0x3ae32a85f50c5e 0x20ec066883300b6 0x20c4402817f015e) (w 0x652009c013001a 0x10e4063405b815a 0x245463840af8546 0xfbc53540cd942a)) (q (w 0x40e29c88c28203 0x24fc07b8161028d 0x44e0068830820b 0xa4c27c82050ae1) (w 0x486300818d0b72 0xc3c1638beb09a9 0x1f0c4968b0f0242 0x11a424780430826))) (q (q (w 0xf0c4ab835f0602 0x27ac1f98bed0922 0x48630083950c5e 0x2dba097c54b18f9) (w 0x98c238413f889a 0x2c2ca4147856a 0x51c004400b84b6 0x85409a80e316ce)) (q (w 0x13dc293857082cf 0x12241fa864900f2 0x18bc4f586590622 0x10a03cc25b0c02) (w 0x298409882c701ee 0x180406e8c2f0412 0x1e4090825b055e 0xe542dc800b02ce))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc31789eb07e6 0x1e612d82af0c02 0x374617892d06d5 0x72c2ca800b09f6) (w 0x51a005c25b055e 0x4d40718009020e 0xd2004c2af042a 0x20140bf82a70f82)) (q (w 0x2c41b85bb0012 0x4c03c883301de 0x1ecc089862f13d6 0x8d2004c6011076) (w 0x184413b853f0a66 0x1e608d843903ae 0x1e3c4028283050a 0x1c0c01c89110de6))) (q (q (w 0x20d40c482d50e02 0x20b4009821515d6 0x20ec2f4829b1052 0xc12881130792) (w 0x2d9c41a40398012 0x249416a88050312 0x20dc34787990e16 0xc2f4829b0072)) (q (w 0xe541f9883b0012 0x129c4aa40398226 0x38c10a83fd16ba 0xe4147883281ef) (w 0x2012083c0090006 0x19e441a810701ee 0x94435889110e02 0xc14d81130026)))) (q (q (q (w 0xe4419883b0012 0x9045f286268013 0x112c09540398582 0x2e9431386290a9a) (w 0x20c415e86550bea 0x4e00680130012 0xb1429384f90ae1 0x96c4e186490b72)) (q (w 0x3de24485cf0c02 0x40425a816100b5 0xfbc244839512f6 0x5b4125809480b7) (w 0x17f44e1864911fa 0x2d9c07b805b1702 0x25ec2e78bed005e 0xbe1f78489072a))) (q (q (w 0x16e32986590925 0x2cfa07bc5ff083d 0x73417441018bfa 0x2162083c9f3038e) (w 0x3fc4418841053e 0x44e2e6848a81ff 0x21fc42081bf104d 0x4862a283248237)) (q (w 0x210442c854511ed 0x2102095c87f1106 0x3744fc4167800a 0x36e06d814682f3) (w 0x18a20c2c3f31685 0x1724440418b8bf6 0x65633d8b86831b 0x18b431485f91771))))) (q (q (q (q (w 0x17d415e86268347 0x23240068802838b 0x34459641d7800a 0x7762ff89ec83b3) (w 0x7ae14281590c6d 0x9dc14181d11879 0x7e612886f70de2 0x18bc4f5865903b9)) (q (w 0x23fc3c78a6c83bb 0xfe41ee42078b7a 0x83643d85cb0716 0x34410680e90219) (w 0x1d4448e846d0d52 0x1c9a106c18107da 0x9a4106420f8e22 0x10fc2de82070e32))) (q (q (w 0x19a106c0d107da 0x1ae409180010a82 0xd3c2f287230d16 0x184430781590136) (w 0x4e409d8a5b00f6 0x1ccc39786bd0f26 0x1d44254891d041a 0x16f443a8871040e)) (q (w 0x6041f6843f01a2 0x179429a860a8003 0x1504154861080cf 0x6dc4fc811a80f7) (w 0x4e649683048247 0x5aa09dc2b11015 0x2f414641598b86 0x83612e89a482d7)))) (q (q (q (w 0x84640582a10001 0x21ea10fc31903b1 0x1d4c00342198432 0x9ec2c68718844f) (w 0x1a9c354891111fe 0x8ce1c680ef03b2 0x67a11ac54d0e51 0x1382120c5530a96)) (q (w 0x9162a3821b06aa 0x2cf41e085a90695 0xb9c17583be8497 0xd1400f8015003a) (w 0x95e4f585b8849f 0xfa026c26d0099 0x210213ac5b309a6 0x196c059427d846a))) (q (q (w 0x9ac0da40b391ca 0xb2404682470f0a 0xf041cc85b7136e 0xfec22983c70602) (w 0x192c29286290566 0x23e428f8649091a 0xf1c17c85b70496 0x114c1fd83c10b52)) (q (w 0x19ec02680b30cae 0xc0417c8bf4809b 0x2ce05d8b04811b 0x29da123c5f51399) (w 0xa144ef81170232 0x10e403d41198bde 0x92e20c861680f7 0x184a149c5cd0201)))))) (q (q (q (q (q (w 0x482155c9870f1e 0x4863c78987037e 0x16cc1cc808705d5 0xb065da8a98810f) (w 0xb4a16ec51314cd 0xa94171c1210e06 0x231402688e305cb 0x23743ff8881001a)) (q (w 0x2bac5d888e515d6 0x27aa026c83911ca 0x1bc07042f9800a 0x7240e1874a81c3) (w 0x231400687fe8613 0x9c218cc0e30623 0x21a18dc2bb0612 0xc12043c3970776))) (q (q (w 0x30141e083c3088a 0x89e3978226863b 0x16420e7c609039d 0x45c1424321930e) (w 0xcae2a68bf2822f 0x2d6a0f2ca1d03c9 0xb84023871303aa 0xcee2a0858285c3)) (q (w 0xd162f384250c15 0x1d2a1a6c25f12d9 0xaf44294307860e 0xd461888880869f) (w 0xd4417c85130249 0x1447286551102 0xd3c31341259102 0x2ab21a7c52f0a7a)))) (q (q (q (w 0x20e429889e50b22 0xffc4d685090ffe 0x24444c38a310d8a 0x1c0438187050e0e) (w 0x22cc44c885305ae 0xa640c1835104a2 0x49446e834f10d6 0x1447286550bea)) (q (w 0x112c19541259102 0xaf43148627174a 0x23942fa865506a2 0x207216bc881000a) (w 0x233c1f989bf024a 0x21ac14b8189120a 0x214c44083510ffe 0xa3c467412585ae))) (q (q (w 0x114c2c380a1103a 0x17d43ff812511ae 0x14472886b0caa 0x132050c3511102) (w 0x1242092c881000a 0x31c40e84210632 0x62448288cf015e 0xa6c1a8812511ae)) (q (w 0x1ffc43580a111c6 0xc1c1e140af9102 0x220418c815f1296 0x2072092c1cb06a2) (w 0x1a3c46e812500f2 0xa14467839507e6 0x1bcc3c788670506 0x19e438087031222))))) (q (q (q (q (w 0xd4412888b31132 0x28447185e90536 0x214c44087ff10d6 0x19640174079815e) (w 0xbc07e88ce805f 0x9443ff807911ae 0xa6c1a8800511ca 0x21ac05088e31102)) (q (w 0x214c094830880f3 0xa941388291103a 0xfcc5788295054e 0x16e42028bb10982) (w 0x14e412d8601072a 0x239403c82f911ba 0x1aa050c881000a 0x28418c881d0872))) (q (q (w 0x235c0c485bb0a72 0x1447287ff005e 0x2fca050c8dd1102 0x2e94313844b0a42) (w 0x180415986550c52 0x1e4440800511ca 0xa9421080c6815f 0x2c266885309d2)) (q (w 0x235c05788e30142 0xfcc2dc87ff005e 0xbe412d87db072a 0x220400288e50c02) (w 0x31c3ff402f80f2 0xc72050c881054a 0x28446b40af87fa 0x13344298c2f015e)))) (q (q (q (w 0x18042dc87db0016 0x220417c800511ca 0x2eb2050c07904b6 0xa442ed8129007a) (w 0x149c15884fb16ea 0x101426a834312ae 0x2be12d86010b72 0x27e4429854515ed)) (q (w 0x3f62dd888100f2 0x3243ff83531659 0x20740c182a701fa 0x126405781ab09f6) (w 0x16e401788cf0fb6 0xbe400288e50c02 0x237403c825b1102 0x2be47184210142))) (q (q (w 0x6fc2a282ab1309 0x1c2c49d40fd8b76 0x27e40db84e30ed2 0xf0c17780fd10a6) (w 0x5fc15384d3185e 0x20e4284881d17e6 0x2d9c22884450ffe 0x235c32c83fd044a)) (q (w 0x28446e85bb015e 0x130447187db0842 0x1447286010b72 0x1e412d888105f2) (w 0x2be16988808143 0x24443c789d710cd 0xbc46787010e06 0x51c18d40af815e))))))) (q (q (q (q (q (q (w 0xa9c40e80f50632 0x220442982af015e 0x2be03c825b04fe 0x1c2c44086790ffd) (w 0x220415286110f32 0x3d646e80af0a8a 0x3d4026c04d11ad 0x2be4408005015e)) (q (w 0xa440d581290079 0xc6415884fb078a 0x239430085b90fb6 0x96c44082f9000a) (w 0xb142b840f580f2 0x134c098828b03ba 0xf0427480dd04da 0x207421c88d707fa))) (q (q (w 0x1f6c20280af01ea 0x1447286010b72 0x1e412d888105f2 0x28647180a11632) (w 0x207442983190635 0x96c44082a7054a 0xb841e740af80f2 0x154488873511de)) (q (w 0x19e44f8870100ae 0x3d6077818907d6 0x27e40988209185d 0x1f6c157830909f6) (w 0x239430082f904b6 0xe5c03c8881000a 0x3d402640fd8732 0x2f5c46788990fb2)))) (q (q (q (w 0xe64057838b005e 0x28407e885311c6 0x220400288e50012 0x1e401780eb0ffe) (w 0xc44440800511ca 0xdc5ce40099102 0xbe19c813f025a 0xde218853910b9)) (q (w 0x1363cb87670381 0x6c130830d0519 0xa24131830c80f3 0x193403c85290516) (w 0x309a03cc6010c96 0x2eba050c1cb0996 0x343df40af8982 0xff402ec77d00ba))) (q (q (w 0x1df400687aa81d7 0x3c00b878107fe 0x21402780490032 0x3d62648008810b) (w 0x2207ec4cf0011 0x13f4004412589ea 0x51e2818008827f 0x220e0c4ff0011)) (q (w 0x143c00441dd8a02 0x9862888008844b 0x22131c5c90011 0x173400442ab8ba2) (w 0xb86268800885af 0x2217cc56d0011 0xc3c00443078ade 0x76e0ed80088613))))) (q (q (q (q (w 0x22187c9670011 0x28240044311933a 0xc6e4f980088633 0x2218eca270011) (w 0x2124004432b8f5e 0xd464bc8008869f 0x221a9c7150011 0x145c004435590e6)) (q (w 0xd6e319800886af 0x221b5c5a50011 0x8c00443718a0a 0xdce37a80088047) (w 0x221bbca9f0011 0x29c004437f8a6e 0xe1e4d48008814f 0x221d0cc330011))) (q (q (w 0x1fc400443a78916 0x6960d28008875b 0x22143c2870011 0xf8400440c38186) (w 0x406080800887ab 0x22083c1070011 0x2b5400442938526 0x26089800887b7)) (q (w 0x287c130836b06b1 0x1439e89eb0cb2 0x5c02780490ed6 0x5c075800f0032) (w 0x172024c019001e 0x13e00c800f002e 0x1243b585d90109 0xdac0078019002e)))) (q (q (q (w 0xf341ef400f809e 0x3c4f583b2802f 0x126159818a8033 0xcfc1a081ff0031) (w 0x3c133873d066e 0x13e1f980168033 0x1d140bf8b250031 0xb9c1e180c910c2)) (q (w 0x27ac027875901de 0xbac006877d000a 0x1df41ff800f05d2 0x19640d24019801a) (w 0x641f583e50042 0xbac174804f0eb2 0x1cf44f5800d0efa 0x1dd400cc00f000a))) (q (q (w 0x1761f883d8809f 0x3d4042c22509dd 0x44e14e811881d7 0x26aa04ac00f0129) (w 0x3c4e34119801e 0x7fe00789208317 0x1e2a14ec00f066d 0x3c17542e9801e)) (q (w 0xcde007834085d7 0xcfa1a0c00f1321 0x3c173433f801e 0xece0078c2e85cf) (w 0xeb2181c00f0605 0x3c27443ad801e 0xa1e0078286879b 0x2a1ecc00f095d)))))) (q (q (q (q (q (w 0x3c01e400b801e 0x236007808c807b 0x1562007c00f010d 0x940984087842a) (w 0x2c721efc01b0412 0xfc418843e185f6 0x230400687fa87c7 0xafc4a943e790fa)) (q (w 0x28641b583e687eb 0xa1f3c87d000a 0x6bc09c43fd920a 0x51c1ab863d09de) (w 0x171c09f8009069e 0xeb2004c0f5044a 0x24083c10701ba 0x1443e4139861e))) (q (q (w 0x4e61ff813911b6 0x98c170892d07bd 0x3c42988076835f 0x10b4412867d136a) (w 0x1c0c382878f1462 0x20643db82a705aa 0x2244456819d02be 0x142c1f385bb0fa2)) (q (w 0x1edc210806a80ef 0xe6406d83cd1032 0x15944fc81c90042 0x16ec3b0800300ee) (w 0x861f3853910fa 0x8442789c905c5 0xffc41a887d0a16 0x4e446a83e70c12)))) (q (q (q (w 0x1e742988c848043 0x261c3c78a3109ba 0x2bdc38187050882 0xa9c29c85bb1276) (w 0x10fc361826880d7 0x3443e40778b7a 0x863fd80211182 0xe0a06dc1d1028d)) (q (w 0x4e61a482f5041e 0x20e04181190295 0x83e15583090761 0xc241ab801b002d) (w 0x1d8c1a842698b96 0x1e643c986d505c7 0xec629783528707 0x5a205cc0e50171))) (q (q (w 0x15345fe4169930e 0x12a1f3cba30c52 0x98418883090ca2 0x12e1f982e10b66) (w 0x21d2201c00d1149 0x82202c8bb000a 0xc240a344018802 0x5437f44078556)) (q (w 0x82204c01f003a 0x196401043fb87f6 0x10b632d80208847 0x821fbc3f70041) (w 0x114c010442f8cae 0x64e0c980208877 0x8221ec4550041 0x1144010444188b2))))) (q (q (q (q (w 0x114e255802088a3 0x8222ac4890041 0x12c40104457890e 0x116e256802088b3) (w 0x821f7c3ef0041 0x111c0104445888a 0x11262248020888f 0x82238c4850041)) (q (w 0x12ec01041918322 0x8625b802088e7 0x125223dc4990925 0x12640cb447d8932) (w 0x119624c8464832f 0x11a2233c49908cd 0x12640cc44698932 0x120621d8be68333))) (q (q (w 0x19e2033c5bb00cd 0x170c0ab4483854a 0x31e15280c682af 0xe22119c5c50465) (w 0x113401743898b86 0x3fe07f812a805f 0x132095c5ef03d5 0x984134404d8a72)) (q (w 0x9a621d862883d7 0x26b43f983ff0805 0x21d400282611176 0xd3c04683c28807) (w 0x1fca1a7c309072a 0x10ee4528875001a 0xca02ec30900b9 0xce11283fb020e)))) (q (q (q (w 0x10161b584230809 0x12442268261069d 0x22ec167881101c6 0x171411d8875000a) (w 0xca4040807f00fa 0x100c45b832f065a 0x102203ec3ff080a 0x124402580fd148e)) (q (w 0xc4400b80bb03d6 0xffc2e583950612 0x3bc1e88a808097 0xdbc1b688750312) (w 0x12c454840507d6 0x12e21d87f300fa 0x1f63f4800d1081 0x1fe14186f31291))) (q (q (w 0x200414d85e904a2 0x7d40a28c290c56 0xaec11582311426 0x1fac0e180051006) (w 0x37c06c8775004a 0x76c1264081801a 0x8ec17081b48477 0x1fa10ec21d00da)) (q (w 0x17a414d825103ea 0x1fc10e822e80ff 0x1fe00680250fd6 0x17d432a809310ed) (w 0x200c15d807f1002 0x1dd412e81c3000a 0x20406f80d9001a 0x206101809480ff)))))))) (q (q (q (q (q (q (w 0x1fac2de852f0ec1 0x37c06c8775004a 0x91a03fc07f001a 0x70c03f88010126) (w 0x3400287751006 0x1f415d80d901be 0x23c055808080ff 0x2a944c582130103)) (q (w 0x18ac2fb85f9039e 0x70c15d80930346 0x36406f876b004a 0x8bc036824c839f) (w 0x84e332820b047a 0x14e443f81c30605 0x37c3b581cf1106 0x16e20e7c52f01b2))) (q (q (w 0x103c11781b3031a 0x73a0d9c1450822 0x2b8c0ca41cf8746 0xaec04981a3085a) (w 0x9442c81c30fda 0x65606c80df0ed6 0x5041188081045d 0x106c20e85b88103)) (q (w 0x63c47f8ae08347 0xb2c358862f0dd2 0x63e42c8251071a 0xf5a10ec415082d) (w 0x8740b9809503b6 0x68c0a6806d031e 0x6cc13182e10102 0x4d406480f90aae)))) (q (q (q (w 0x9740e187ed0576 0xf241a18339104e 0x21fc0ca88830b7e 0x36406f876b004a) (w 0x2541018114832b 0x2eea08ac1910326 0x50408a41918b7a 0x5cc0ed8094822b)) (q (w 0x88c0da80f9031e 0x68c10e814d00da 0x644224811504c6 0xc0c44185bd0bd2) (w 0xe340ca84cd0376 0xaec09a80c90792 0x216412e81c30fda 0x36406f876b004a))) (q (q (w 0x83a036c1cf104e 0x25643d839b07ee 0x940498609004d 0x21fc26680848127) (w 0xab430d866302aa 0x1aa43b18acd159e 0x2e4c17787930dd2 0x164c1c88adb0c16)) (q (w 0x16f42f484310322 0x2541f680931106 0x1fb43de80c90746 0x21640e1819d10e2) (w 0x36406f876b004a 0x12c03681cf104e 0x13bc2ee8b06810b 0x155c1778797099a))))) (q (q (q (q (w 0x172c0408adb0c16 0x220c2de85e90862 0x5d401288590192 0x194114409587da) (w 0x5940cc80ab0b96 0x1fb404a85f9083e 0x50c1cd83430672 0x452032c13d0282)) (q (w 0x194238841f0b5a 0xe6c0428143027a 0x70c15d806d10f6 0x36406f876b04ba) (w 0xb8408a4065839e 0x1dac12e81c30576 0x2c1a036c0d901be 0x1e5c43d83f9031a))) (q (q (w 0x644305838b071a 0x220c2de85e90862 0x21640648081046a 0x1b41f68175004a) (w 0x1dac0e187ed0576 0x1940e780d901be 0x20605381b080db 0x6d4291851f04c6)) (q (w 0x67c10584d3045e 0x2161d181450882 0x23e04781330299 0x148c28f80810369) (w 0x82040c20b09a6 0x53412584730bb6 0x20400f836906ba 0x1cc0474021804a)))) (q (q (q (w 0x9415d801f1316 0x82c109822a80e7 0x98c01082e100e6 0xe8c032825d010a) (w 0x37c3b581c300da 0x198a010c2bb01b2 0x1d8c30d887f02aa 0x2b3456782ad0582)) (q (w 0x1ba435482ef0f26 0x2b6c30585930722 0xfb421881911726 0x220c2de85e90042) (w 0x73c032806d0126 0x1fb43de80c90746 0x21640e1819d10e2 0x36406f876b004a))) (q (q (w 0x1f403f804b104e 0x7c00a804e8043 0xffc21b4065803a 0x16b428984eb0c3a) (w 0x1b62fb85f9060a 0x17dc0cf854f06a5 0x1ce2eb80050bf2 0x7c00a83a90ed5)) (q (w 0x17dc2a78787003a 0x5603685d70bf2 0xa0200fc04b1215 0x12c38e406d8096) (w 0x20602586de80ff 0x186a042c04b0d19 0x12c386408f8096 0x256025866a8127)))))) (q (q (w 0xcca055c04b13d1 0x12c55640f98096 0x4ce0258b4a822b 0xbf209ec04b07a5) (w 0x12c47d41418096 0x24602580908287 0x792089c04b0225 0x12c03541458096)) (q (w 0x542d683e08097 0x13ac00e803c80d7 0x17dc2d6851300d6 0x71c00a80730bf2) (w 0x100450f401580e6 0xbd4388807e803b 0xd7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,37782510914148618087931929),(1,1523770),(2,1040449),(3,106390158035981836828803097),(4,1157565307336433862),(5,9224480048271486050477),(6,5704785945),(7,69218862436267560658968708),(9,140192094945305),(10,16980599013),(11,9076770979996205891730),(12,729663412841750553),(14,140753999011936),(15,767561210186944487563095834628),(16,86321662697516),(17,9482774999349535105174),(18,102815948365981),(19,990908478737612924),(20,6085386449600359395946432357957648),(23,542282119443709078823553441940),(25,15369674848),(26,37783211994006760236253206),(27,940937193163697187725156982804),(28,77380587633854030900600916),(30,108312969625746),(31,8634067138275356352722),(33,9408947483511224983702),(35,39035750039568),(36,140754468700347),(37,170158465473180467244431175441680603258905),(38,129359674907256837367996452),(39,89070240825409),(44,1188963496839159812),(45,5213210693125455438869803096850590),(46,1108007568553976018),(47,1135033004541321240),(48,90673421238057828436123665),(50,128657491853377),(51,1711436585059000412),(52,129757943210147),(53,32039855012065095621033988),(54,46524764867939166244012473015496507396),(56,7707880214426309588247161948782652),(59,37783433354947741056475161),(60,633902378211769004919182688412),(61,1711436584387452957),(62,11543420972),(63,1783483732595408962),(64,19948788832309556472315908),(65,619036517499586984766352867476),(66,1751925545827958790),(67,138554371768365),(69,9445872497403911209004),(70,128657491927237),(71,1765436344710070278),(72,3969690553638714943402758307590014266570227716),(73,1769972933713297474),(74,1806001730732261442),(78,14020088513048594620445),(79,77078282319927483605622948),(80,129207985799341),(83,15973761239),(84,15369674950),(85,1751958535203815490),(87,107602773289988397866491940),(89,10805764245),(90,141304223744064),(91,1711437685778587708),(92,117110539133061),(97,124830667718254094275526715),(99,4612122918173140164633),(102,4612208489314839388189),(103,84628054184646193965113349),(106,141304291885153),(109,1108013066850189351),(112,66498779238551853317988485),(117,15369535652),(120,11843372710152917975062),(122,1876195),(123,9408839397670125191322),(124,1824016129241743426),(125,14362591383),(126,1925347),(127,114857251049325902376632384),(128,1148553160681996466),(129,1026937271662518356),(130,6936682919879349780620),(131,125908578640071),(132,1400999),(133,102762974726248130400165907),(135,2393542236975084175330592359088136),(137,427415755685916921528359883012169372057604),(138,767558490103809822250806411268),(139,94905178115550791935975453),(140,75564800543957035869487248),(141,125355868815397),(143,139105066270805),(144,126035128849273409461657641),(145,1026923529310306341),(146,16040927459),(149,945881095376874730880709836831),(151,1058473471150235812),(152,619035913036677177452637946002),(153,188180789725234124029280960516),(155,66498963701488990584733843),(156,3542153209055784599556),(157,103916398706716),(158,19948788832312304915841028),(159,1108016365787955398),(160,30529029805961730265759748),(161,262470491963644302907209203716),(162,3969954644657221753870447611746347795421011984),(163,1108013066850189478),(164,93696437024588427627479065),(169,20804059158),(170,13134644785965663854597),(171,227057674215451),(172,69825498636313),(174,15975303723791711158294),(175,117109599527069),(179,11543765036),(180,126035055116344161194024996),(181,75564874335441879278198931),(187,703177749821822150881258446868),(188,959369536578289811),(190,102762421346443917250895892),(194,120960709206212),(195,84628386437713650757320721),(197,140200551866512),(201,88521223315552),(203,10805805153),(205,17181769943),(207,128657491853376),(210,2097368),(214,8670816494189718904986),(215,75565722885669269917769891),(220,1333122667326545955),(222,129757741809877),(224,1108016365787955366),(226,1153061709319864493),(235,17047388225),(236,10330613578275664142361),(238,130857454583974),(239,140754468954238),(240,21476155457),(241,1860035030454681625),(244,17180573760),(245,124259311214802),(246,1333121018059104294),(252,8782842961082180524514406608371771),(255,12819243169),(259,126035128795223068785475604),(262,103365704179860),(263,118761685926037),(264,47152719087884862596014105),(268,4340722886590417388353963061092372),(270,1108009768114151602),(271,4612122915425703141401),(274,1908965),(275,103065612032041606598361113),(278,3514709),(281,3579060210199028801561),(287,125358553669749),(288,1067479020399337536),(289,1031427680707518597),(290,881503981245039526145455136804),(291,140204712886460),(293,122608030015634),(295,8634067138275356352716),(299,1126024165750882430),(304,233),(305,247),(308,9445872513898264363104),(313,13134644787616005259300),(314,8375812721243422630051),(318,1139541012482883628),(323,124809335472341),(324,855787295844155546),(327,391848905668796441),(329,140203504844978),(334,112710814679172),(341,2023639),(347,1153060608666984621),(348,12618144956902162473030),(352,8449590678241492107427),(353,846774598091645061),(358,107598235323386772274356229),(363,2089207),(366,125908376912020),(368,1859747),(369,573084692320766506438608713797737728253988),(370,4612154448318334083113),(371,108312768168068),(372,8154447272264659714180),(373,116009349562500),(374,463042169349179571497212215443),(378,1459212463857246212),(379,1787984032748314628),(380,17114718443),(385,129757741351058),(386,1053968221517553861),(387,17114718383),(388,1761479),(390,122606016749714),(391,17181745368),(392,118761685926038),(393,29319919527920163474604064),(396,15369691302),(397,15369674916),(398,1148555358027268259),(399,972895181216448648),(400,1878066472333713449),(402,940942028867007175288410308644),(405,2097367),(408,140204577882170),(410,141304156643425),(411,129203489095812),(413,1657393389329055789),(414,9445872497403911159852),(415,120407396073604),(416,8560262116790984835204),(418,14020088509751603503195),(421,9224480051020600803506),(422,117108324352147),(423,77077581271586291572187284),(424,484611276921322505938131315865477993275428),(425,15839568036),(426,15839568077),(427,127558517047458),(428,70126110225840184721735812),(429,68626385329631267472830490172071796818),(437,2097365),(440,15369691298),(441,9372054003611216920774),(442,633901773896685379813031510194),(443,118211460235400),(444,633902378470293669814797303986),(446,3246919708542524112916),(447,15973761190),(449,63309473361348697435477832655538823204),(450,1720444884563222575),(451,129757943210180),(452,227057674346537),(457,103367511405016790553763859),(464,1139545961427255474),(466,170432557662230),(467,1108013066850189477),(470,125908578640020),(472,15369273453),(473,9224480039473044013205),(474,12618009843415447552025),(485,2393564522011669832017055712936006),(486,990910679573217442),(490,9445872513899539767501),(492,8117540287063797285021),(493,14899929238),(495,75565907353110007013286051),(497,118211795894422),(499,5192925808548567131842517453348990),(503,119311441764448),(506,1153060607123234942),(509,14564368480),(510,6862580644325689131033),(512,1777760),(515,127558517186726),(517,8818115691463970750568),(529,17249067104),(533,117108861214744),(534,17249050720),(535,141304359002208),(538,14020088505352818630716),(542,121510330343520),(545,238050777505817),(546,121510733455456),(547,139103053766752),(552,121510330736736),(553,141302211256416),(554,140202699579488),(555,140202699612256),(556,141302210764896),(557,122610378874976),(561,8154420250116200046739),(562,9298154428528259072097),(563,8154442781860312612961),(564,9298154428527721807969),(565,1144042962843959422),(569,9445732885816805687392),(573,1004422578033639521),(574,1144036915529629793),(575,842268248611397716),(576,1139532208202743836),(577,11806479210458210738201),(584,120960709206164),(590,76473782453573927482794147),(593,126034796753829742013726788),(624,13134568226422339960868),(626,63473212956930449599794064531963117574),(637,117110539059357),(660,131403183644834),(664,10920940921525389959173),(673,1031427130616160340),(692,21542256662),(697,139654017663150),(698,257522055946651336867326459912),(712,1603346895064113193),(714,125906632155284),(721,20273120547284908781173096798333730851),(757,103916398542876),(776,1711436585126035516),(778,702630265642000443),(786,8707894648615906992292),(815,14351864145614343290884),(817,14499438098204019703812),(818,71032730632416633300484259),(819,14647012050793696116740),(820,14794586003383372529668),(825,3547417),(827,3449113),(828,1441205211435073561),(829,16980598910),(839,1711436586065633340),(846,3121509),(847,127243944051482240049889330),(848,3252501),(853,13171538285660035973212),(854,257518126052185780245493891080),(856,170430141186073),(861,3416349),(864,465517444485211665817465389188),(866,3481969),(867,3514711),(872,37783433390985883588984877),(873,3481897),(874,3547433),(875,3186987),(876,3219755),(878,8744815141316982169778),(880,77682892722613247452635286),(881,37783433323407697573650444),(882,3547437),(883,1153060607526346940),(885,3449143),(888,3547447),(889,3383611),(892,116559172567189),(901,3547457),(919,3449173),(922,3383639),(926,1144003375592931454),(939,3514721),(944,563013732344012859),(945,3449189),(949,89070240825408),(954,89070240825368),(957,2535603293493636200440489587474482),(958,954852191243370580),(959,1540282755446382617),(963,1053962173800874068),(964,4685909891720541519897),(967,3416445),(988,25390246427773483714920452),(1069,959364588775964829),(1071,7969952809928256290949),(1072,89070979162196),(1076,1148542164492017842),(1083,1153060609606779037),(1091,3023145),(1093,94912114091322506526171177),(1097,881448370804924729788666847273),(1109,1126004372998037658),(1114,1441220604597608473),(1140,1031445275444158674),(1141,106389051204313617468227613),(1147,14020088509751603200059),(1151,3416405),(1154,3210026235790549581849),(1155,3481957),(1156,8338788606713825362083),(1158,31434469656948460830851080),(1159,125355869642899),(1160,3383607),(1161,102763306790159455309414420),(1164,2924865),(1167,959370086669648029),(1171,9076798002144061595846),(1173,175928370536473),(1174,9224480046622621474994),(1176,3449175),(1179,9335178530960543547549),(1180,9076798002144061595798),(1181,1441187618913230873),(1183,1269911),(1185,3383679),(1189,95118762942611),(1198,7969952814327913545876),(1200,1044961020786016419),(1205,1157541660923265108),(1210,9445872513899338105005),(1211,3416365),(1214,102762974703728481855021076),(1215,37783433305408145155653652),(1217,990912329042010260),(1219,3416421),(1220,3023205),(1222,1711436586065502285),(1223,119311239397460),(1226,1044961022799683748),(1228,1657381844255637549),(1231,102762974748767778006278164),(1235,139099832082580),(1238,140204712984792),(1241,38388006981259840396427323),(1242,1711436583045398557),(1243,1022438076189417620),(1244,13134604256868827963428),(1260,170432825614358),(1265,14020097521899197530172),(1266,1657384043480358929),(1267,990910679572963476),(1269,2023550),(1271,107599010100150317097525289),(1272,26598766378484995591421960),(1274,1053963823134769180),(1276,102815948374164),(1277,309521886338974382105658097689),(1279,309521885896220999688657412137),(1280,25569009724),(1287,1044961022799282309),(1290,14020088509750864994333),(1291,17047404663),(1294,10920940890739064381445),(1295,140753999012056),(1298,7221379649562506678158901750562836),(1303,1031427680707649684),(1304,3449129),(1305,963819254229499929),(1307,1720444885033467998),(1312,103367511405016791560798230),(1314,126035128795223068785541180),(1315,9076793500193768792262),(1316,102762974726247580644352020),(1317,102765963355508643740688466),(1318,56825896815999337094086801),(1319,98417498947648),(1320,8154447273364238590130),(1325,1711436583582261277),(1326,1071986469458567338),(1329,1396180763120386095),(1330,11437733491714717794329),(1336,227054990090265),(1338,93998336303003415255498774),(1340,1908800),(1342,14757827656764711682078),(1350,139100905013276),(1355,1441205211435065373),(1361,107598678076773038303813667),(1362,139105066909760),(1363,1720444884563533915),(1364,1157519670690938924),(1370,9335106465116342353948),(1377,9298212976966775767068),(1382,1396180759630569497),(1390,1126035161941237907),(1391,4612140935320428830745),(1393,572010484828954649),(1395,12987070831176964055057),(1400,35893476559417857741561012497716887612),(1401,2892057),(1403,37783211994021603979001888),(1405,1022435876964696212),(1414,9224227824150619857043),(1421,176478999117928),(1423,117112082825364),(1430,10330613578271906013204),(1431,1148557008368713906),(1432,1657385142992019501),(1433,1711436585663029308),(1434,10805649540),(1435,140753059381374),(1438,1139531116745236628),(1444,14315015690164528848900),(1447,14020088509751603519580),(1452,9445881522746786422941),(1455,118780098020886115820675078),(1470,9445872513899741094076),(1473,1711498158918041660),(1481,126035128867282862048190484),(1483,1031427680707567764),(1487,141295700672576),(1488,1711436585864364092),(1489,1153060609606656188),(1490,140204712763580),(1495,107598678076771388835045412),(1498,1067479020399337635),(1503,990910679572709445),(1505,103367511405016791560798233),(1508,69218567184781239748165772),(1509,127243722645510762393255972),(1513,14362271808),(1517,1139539363417989184),(1520,1157541660923494484),(1524,117661972226132),(1527,990910679572709509),(1528,9224480048271284650147),(1535,9372085528807870210174),(1542,17046626368),(1546,1053967671761666148),(1548,14362271768),(1549,128657491853336),(1553,9408695264887715373203),(1557,8560320698771720806533),(1558,8449455560355388473408),(1567,9224444023324234522794),(1569,139650795946129),(1573,118487348426653216835018774),(1582,70126110225840184721973384),(1592,1441220606745387037),(1594,1441205211434950685),(1600,1139539363417530392),(1605,1139539363417530432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2376026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176155839500b9 0x152412b839f0695 0x20a039c9eb002a 0x18a2041c605025a) (w 0xb0c3be412d8902 0x21840418137029b 0x59601282b504b6 0x5ce4638be1056d)) (q (w 0x4b20c6ca3105c5 0x2f4186412d885e 0x22d20c7c5430b2a 0x1fdc0818baf1232) (w 0x9c42dc81b70982 0x205418680bd018a 0xabc094814c817b 0x15343c340c584b6))) (q (q (w 0x53646386271746 0x20c443c80c50179 0x230c12d83df0b8e 0x180420c814d047e) (w 0x21e205ec18f055e 0x63e46480c5800a 0xabc46385fb0299 0x2f605e818e829b)) (q (w 0x18040c8c0051191 0x96c1578171051a 0x2184526419590f2 0x184450f81028333) (w 0x1c0c189878f07ca 0x31c415381830872 0x62c3238199102a 0x180414888ab0412)))) (q (q (q (w 0x11b412d82af031e 0xcf20cec0bd10f2 0x854463814d081a 0xdda0d1c2af04fe) (w 0x1034232847b06be 0x46405280ad0c12 0x674157825b0c02 0x2f40ca81a3031e)) (q (w 0x2940b28196814b 0x2f22052c1a3033a 0xb5407888c30396 0x7fc05187f701de) (w 0x4643c388bf17d2 0x180422b84551156 0x96c15780bd035a 0x59440a82a702ea))) (q (q (w 0x68c43c80a508b6 0x230a051c8790322 0x43407883e5061e 0x3243fb80ef02fe) (w 0xb4c382867704e2 0x142c19240ad854e 0x6dc0e588c30206 0x1c0c4c3878f015a)) (q (w 0x2054153883105a6 0x22fc5f4818b0332 0x115c22a88ab07be 0x294051818f0c02) (w 0xabc05e88790346 0x142c58d40a384b6 0x662052c2d30a72 0x2054385812903c2))))) (q (q (q (q (w 0x2942be82a70ef2 0x230c28582af0206 0x91c11082e8815b 0x2b4463814d02e6) (w 0x7240e581c30efa 0x62c32485610c5e 0x20c405186010c9a 0x2b62e382af10f2)) (q (w 0x14bc2238b1b1255 0x231c0a68173048e 0x180432485610c5e 0xabc43c87f70146) (w 0xa9c05240bd8b8e 0x19242b0850b017a 0x21e441880a30c02 0x9c423f88150b8e))) (q (q (w 0x28e157825b015a 0xdf4052c0ef131d 0x5fc0648b3707ca 0x1fdc138847f102a) (w 0x230c112825b055e 0x18bc43c80ad0146 0x291a051c8790322 0x218a056c2ab0612)) (q (w 0x21e411f80a30ec2 0x74420388be817b 0x9dc35880f5044a 0x1d8438085851222) (w 0x94443c829b05a6 0x3c63fb80a310c6 0x2a5c43c40bd817a 0x66c45f8a710e02)))) (q (q (q (w 0x111c05188630fee 0xe440a82bd0c52 0x15542a687870bf2 0xe613080bd118e) (w 0x218c078823f0ec1 0xe40e288c70146 0xd4a01cc18f10f2 0x231c08180a38396)) (q (w 0x14bc06288c9038a 0x163408a40398072 0x28c42c88a1d028a 0x1c0c3828911130e) (w 0x62c16880970e02 0x4d4151817f00f2 0x142c425853d1112 0x26412a811480f3))) (q (q (w 0x6e450e81f30f72 0x86c122859109c2 0x24444bb89871462 0x14f438087030e0a) (w 0x2224169850b037e 0x25e01c884b0f92 0xdd4324832b08f5 0x4b41bc844f058e)) (q (w 0x25c15288c7048e 0x20c43fb8079102a 0x96c4f580391096 0x1e600288c90c02) (w 0x142c49d81210e05 0x231c40a87f71062 0x1e414a82b30562 0xa1203cc0391096)))))) (q (q (q (q (q (w 0x2ac04285f3023a 0x1ee417a82590e1e 0x13840fd81fd03ee 0x25dc4c38217048a) (w 0x1c0c02b80550de6 0x62433c85750e02 0x142c0df82970a7a 0x26620081a4812f)) (q (w 0x218c3e48889012e 0x230c01c884b00f2 0xe643c87f71062 0xac09581130265) (w 0x13842cf809b070a 0x1b8c2c88aa3048a 0x6fc28586d113fe 0x1bcc14f85e30a7a))) (q (q (w 0xa7c47b402b9286 0x24ac0f1870080f3 0x10041f287f70616 0xcac45f8879061e) (w 0x15a449540978072 0x3bc04b814703a2 0xc3c200832b117e 0x27ac3fb80f5044a)) (q (w 0xe601c8879000a 0x7ca04bc44f10ed 0x4e42c1405380a6 0x26e362890709c2) (w 0x2054425854310c5 0x2f615382a50536 0x3a407783db117d 0x3c62d98356818b)))) (q (q (q (w 0x702086c05703e1 0x1cf2089c22501ea 0x57c07083d90732 0x200a070c2bb07f6) (w 0x10f407041198312 0x200c0eb817f1042 0x189a070c1750232 0x50a08cc1df07ce)) (q (w 0x165c26e82cd05e2 0x19e0338aa30c16 0x158c0ad809514f9 0x178c51b863504f2) (w 0x47607a84ec812b 0x216205fc0bf02d5 0x74c13b412b8276 0x92c0a5412d9222))) (q (q (w 0xe6418082ea8267 0x47e002811e8273 0x81a09dc39905d5 0x103423d4145887e) (w 0xa74234824e829b 0xaa0adc337067e 0x1e643c986e50ec6 0xa7c2dd80b70f1a)) (q (w 0x5960b388568057 0x212a0b3c1671551 0x108c0b5c07d06d6 0x5ce420800510ae) (w 0x1f4425816706d5 0x8941c341678c12 0x6460b7847c8317 0xdcc1d3851f06a5))))) (q (q (q (q (w 0x41a0cac0f5027e 0x676054819987fe 0x1e3c308853910a2 0xa9c21c88b50e06) (w 0x212c0b9816710aa 0x68e3f4884100fa 0x38c0d6c3ff0759 0x212c0d188070363)) (q (w 0x14a402d41b380fa 0xa3414581270352 0x1c1202dc6010b8e 0x190c16c8127831a) (w 0x6dc1a7805b036b 0x13ec2f5802f0bb2 0x142c00183ff04b6 0x21442dd853915be))) (q (q (w 0x68c40380e30366 0x1f40c4884b1046 0x5ac0b285c71082 0x1fa40b9816710aa) (w 0xc440c88926805f 0x4e41e3405b8612 0xe541f8805a80fb 0x59600a862880b7)) (q (w 0x59e2f285e700fd 0x3b40ab847702b9 0xe541f783c081db 0x16e155805a82af) (w 0x57618080e50785 0x3b2036c0cf00d9 0x2e8c2ad40ed82f6 0x5ae2d680fd0c4e)))) (q (q (q (w 0xfa0b9c5f716f9 0x2341e2403f87fe 0x5ee2d785f70bf2 0x51a0c8c5ef03f1) (w 0x50a0d1c5b9149e 0x6ce1d58391071e 0x19a0ddc2b304d1 0x261c3c7810b068a)) (q (w 0x1842033c43111fe 0x60c57b41cf9402 0x81414582950bd6 0xe0c30841db805e) (w 0x76c0df82a5060e 0x76e2858539058a 0x182a014c2010051 0x6520f0c4310b7a))) (q (q (w 0x1e320cac263044a 0xcfc23441e38186 0x16ec06641e5853a 0x205c46888cd03e3) (w 0x2bc20fbc189120a 0x21fc150850b0a72 0x7e64058883104e 0x7ee14d82991585)) (q (w 0x1f920fec1f71001 0x7dc0ffc7fd03e2 0xc0fc81fb03fa 0x2b407d816d14a2) (w 0x104c2dc834d0982 0xd7c23483430822 0xe8c0f283990786 0x796080880282db))))))) (q (q (q (q (q (q (w 0x3f414981eb11a5 0x2340f28189120a 0x239a0f2c0050786 0x140f2829b0202) (w 0x1aaa0f2c3c3011a 0x9cc29c85e90b76 0x220c413887f0a16 0xb9c231800303ca)) (q (w 0x113409d83c305de 0x9942e985db02da 0x70c0e5826b04de 0x79621081b70392) (w 0x2cb443d8309002d 0xffc58f80c901ba 0x19cc405846906be 0x10842dd860b0f32))) (q (q (w 0x1fb444185390bd2 0x1dac2ed815c802f 0xc720fcc15f1296 0x7ee06e833f04ba) (w 0x97412f83170681 0x130449682610346 0x10440fd8af1163e 0xa8400b83ff02ba)) (q (w 0x171c0f281f91016 0x220c29c850b01aa 0x23ac0658140802f 0x33c1288b2d0ef6) (w 0xfac5e98181068e 0x21ec4058469052a 0xe5c1dc885b04e2 0x5c2db838b072a)))) (q (q (q (w 0x1e643cb86730eae 0x10842dd85390c16 0x17a43f687bd03ca 0x90431240179106) (w 0x37418140cf872e 0x7e612081a385ba 0x3744ca84cd067d 0xffc0ae82dd0a26)) (q (w 0x5c43f80cf03f2 0xba41ef401783ca 0x2e430083b30412 0x33e12d82af13f2) (w 0x33c0018017104d 0x5e0f280d50b8e 0xb9a009c0130fcd 0x16dc2ed895d02ba))) (q (q (w 0x38c48f815f1296 0x20020fcc1e50576 0x73a0fdc00303fe 0x7ec02f88010762) (w 0x144f580cf0842 0x7ee0fc81e5002e 0x98410780ad069d 0x68c0fb80ad872a)) (q (w 0x1e3c308852f07fe 0x108414d86790e06 0xa6405681fc8347 0x68c18d83ff103e) (w 0x68e3c78b82815b 0xa6c54b870306a6 0x7e405681fa83fb 0x27ac0f280cf0006))))) (q (q (q (q (w 0x8ba00bc017000a 0xba4234836506ce 0x5e41de815b0412 0x2b615789f90172) (w 0x262067c01512e9 0x343fe41e58846 0xdac0fdc8c303f3 0x2e409d83cc83ff)) (q (w 0xc40d8025002e 0xa9414d82a7005e 0x101c46640258c12 0x5c254828707d6) (w 0x1ec308802f0af6 0xffc30485090872 0x70417c808c8407 0xb5c14383c71306))) (q (q (w 0x5c063802e840b 0x206c07182050842 0x1e3c3ab80250406 0x62449587030e12) (w 0x7fc0fd83ff0ffa 0x182428481d103ca 0x3443f402590fe 0x7fe46181fb8ffa)) (q (w 0x9446f865506d6 0x80e00b802e804b 0x182a012c50b0049 0x15ec378878f074a) (w 0x29041e5873f0e6e 0xe342e280f308ea 0x59a079c4310b7a 0x182c1c9802d0cce)))) (q (q (q (w 0x23fc3c78b930756 0x15fc3b787710e6a 0x43a102c5bd071a 0x21ec40580ef01a2) (w 0xe43f6809717a6 0xdac1f2819f0632 0x17d432a89ad07aa 0x51c18581e71106)) (q (w 0x74407a81c105f2 0x157204bc50905ae 0x81e075818b0396 0x290421884a30e6d) (w 0xfa42de838d0846 0xbfc18a8879034a 0x1fb4077820705de 0x81e19c86090616))) (q (q (w 0x2cd40a8821f1015 0x108c137826b10f2 0x1fb40d28107064e 0x23a0a8c0eb039a) (w 0x43c1028b5f0702 0x100443c843101e6 0x3bc0a883e507fe 0xd941ae83690fda)) (q (w 0xd1c17d83550a5e 0x2f4c43d8207033e 0x75402288710632 0x51c18581e703a6) (w 0x3d40e082f90ac2 0x25c28482d703a2 0x10041874045804a 0x73a04bc423011f)))))) (q (q (q (q (q (w 0x200402f80f38862 0xf540394151801a 0x14bc3ba81510bea 0x62c0e681c704ca) (w 0xe4006831501d6 0x114317830f06d6 0x142407a8147012e 0x1ce01282d703a2)) (q (w 0x3141f580bd13e1 0xc6408388bf17c2 0x79c08387f70312 0x19040a380970c5e) (w 0x14240e880f50382 0x28c01740bd85ae 0x17c079852f0a82 0x176c05e800d1002))) (q (q (w 0x9404b80730caa 0xfa453a4025808a 0x1161c680ef0d62 0x1fb202fc0251005) (w 0x17e02f8073800a 0x25e470800510fd 0x75a039c0731005 0x310a051c8850332)) (q (w 0x14a436082890112 0x30b4121801b0252 0x2164095825b0b2a 0x1bc408889d902ea) (w 0x34439f880b0ce6 0xfa408783cf0192 0x3bc0cc8879071a 0x170c002831910f6)))) (q (q (q (w 0x44c0ca830b0146 0x79c0e8850b012e 0x9602f8263004a 0x17e0778b5f1895) (w 0xbda044c2a90241 0x184401681670a72 0x29140a289b5013a 0x100463887030f1e)) (q (w 0xf9415387ef087e 0x28c1ff87f68147 0x14e42dd8af68147 0x144c59b40c5854e) (w 0x5c0de40f3800a 0x14401860901e6 0xbc21c86110a5e 0xb6c381878f00f6))) (q (q (w 0x5e3f682a70306 0x16542898a4b09e5 0x27400185990396 0x14bc47f85bd14b6) (w 0x1ec01784390c22 0x60c16d87030f1e 0xffc00b409d854e 0x5e3f6809d0fee)) (q (w 0xf1a04ec0a1005d 0xbb2050c46101c6 0x283a079cc23058e 0x43e0e68107844a) (w 0x262088c1cb005d 0xaf40174113885a 0x1ce32a80728243 0x30520a2c25d172d))))) (q (q (q (q (w 0x2e8c3138a510dba 0x546159825b0092 0xba0cac2c1005d 0x134c33240cf819e) (w 0x61c09e8152837b 0x54e02b81f2827b 0x261c1d7859d1125 0xaec017418791fe)) (q (w 0x7260e4802e8397 0xba0e1c1c3005d 0x154c01741cd855e 0x79e117802e83ab) (w 0xba03ac21500e9 0x1bc01742058412 0x81e10a855a80df 0x1572104c54d005d))) (q (q (w 0x269c017420b842a 0x8864fc802e8427 0xba111c94b005d 0x2ed4017415f82be) (w 0x8ae517802e8453 0xba117c595005d 0x2c017423196b2 0x4be097802e8017)) (q (w 0x46a11ac463005d 0x85407f411b842a 0x836106802e81ff 0xba0bcc179005d) (w 0x127401741bd837a 0x8f6120802e8477 0xba120c215121d 0xf7c017400f801e)))) (q (q (q (w 0x6be0d7802e8487 0xba05cc0b9005d 0x4640174137826e 0x92e23f802e8233) (w 0xba070c0e1005d 0x8540b541c5838a 0x2b6056802e82d7 0x79a017c0f3005d)) (q (w 0xd841b181cd040a 0xefc1e6824f0c0e 0x78c05b40f38b5e 0x2de00182610542) (w 0x78e2f085ad0c0a 0x78c0798603016d 0x16bc2d683c104de 0x30a05bc0970bc2))) (q (q (w 0xc2f085ad0bb2 0x182c0cf878d0c06 0x2dc210844508a2 0xcc04b85390b76) (w 0x14405887907f6 0xcc47040b78bc2 0x22d4381878f0d1e 0x2e7c40188c9054e)) (q (w 0x78e2f080b71042 0x10f407183fb0781 0xf1c01e827083cf 0x38c0af85b70732) (w 0xfec0e581e7087a 0xf60e1803c83cf 0x221210ac22909d9 0x6462db85b30322)))))))) (q (q (q (q (q (q (q (w 0x384401890511a5 0x1e640c88229800a 0x85404b868f0323 0x176450b85e90272) (w 0x9c411082950006 0x16cc1fd83c7007a 0xe541cc83970b6e 0x17a40c8860c807b)) (q (w 0x4c209cca170386 0x4e2098c1cd040a 0x18520c8c5bb0a72 0xc0c882058536) (w 0x70c0ca80970262 0x16dc0f383b30776 0x6461ca8399072e 0x4c414a81390005))) (q (q (w 0x2212098c5b7041a 0x18443c682290186 0xc14a85d90bd2 0x4ec0e480b904e2) (w 0x25c29c85bb0262 0x11441db834b013a 0xe540c8803d0842 0x16cc2db83970732)) (q (w 0x384168403d83ce 0x2764442409d800a 0x1e64488870b013a 0x10844c1409d8f1a) (w 0x754308846b03ae 0xd4c200812f0a5e 0x1a3c04b8111044a 0xa6c16887030f1e)))) (q (q (q (w 0x1407088e70bd2 0x260c0c74131885a 0x183430885bd0842 0x30c297823d0f1a) (w 0x22142f180f506a6 0xf7443d413984c6 0x30c07480ef0b66 0x26cc3c6809d08da)) (q (w 0x25c29c85bb0d1e 0x22142f187ed0272 0x98c21681311106 0x4ca04ec5db0bb2) (w 0x4141ee845308b2 0xc2c022806f10f6 0x16dc1ab88790ed6 0x8340f382230b6a))) (q (q (w 0x27414a820504e2 0x220c3f685d90bb6 0x98c1288c0d085a 0x2ba022c13104fe) (w 0x1e343c980c30ec6 0x250c358809480df 0x5540a140959222 0x2543af89b91546)) (q (w 0x79c43c898d0852 0x1bc347860b040a 0x16ec28580b10bb2 0x70c04b876b0a72) (w 0x1140db81110392 0x21c43f6882704c6 0x220c2f18c0d0f7a 0x4c41288885085a))))) (q (q (q (q (w 0x1e344888148808b 0x94444285c30fda 0x296c010880a80df 0x1a3c0198096812b) (w 0x2540c781e7040a 0x22142f1804500de 0x75a037c42d1106 0x27603780958746)) (q (w 0x1e3c266868f012d 0xf412e87030b72 0x78c410873d116a 0x79c06e80e51006) (w 0x17a414d809d1192 0x1bc00288e713d6 0x12a022c42d008a 0x16e404b84c10a16))) (q (q (w 0x200c0f1803d0016 0x96c46481e71042 0x10b447388a101c2 0xc002883d13d6) (w 0x83a025c095008a 0x1be43d830901e2 0x1de2f1853900ee 0x16cc0608c2b05d5)) (q (w 0x13b4302823c812b 0x25c04a80f50b72 0x9bc40586f900ee 0x22143f6825b0042) (w 0x20c09b40958746 0x20e210843f1016 0x2761f4847906b5 0x274057c30910f5)))) (q (q (q (w 0x1674178807f074e 0x9cc55186670982 0x1d8c0aa84df1372 0x20c305878d0f26) (w 0x14e4285876b0162 0x48c10680970392 0x174c04a822f0442 0x96c2de85d90bb6)) (q (w 0x1ef443887ed039a 0x178c0228003104e 0x10b40258883110a 0x6bc1d9812280ff) (w 0x96c3c9876309be 0x209c285800b039a 0x182c21082868107 0x130429c85bb0106))) (q (q (w 0xf400585b9012e 0xfec0f385d3016e 0x220c2f1807f10f2 0xc12d804b110a) (w 0x79404c842d008a 0xf60e4813a8017 0xe2022c601035d 0x1a3c3fe404b86d6)) (q (w 0x1c0c488878f0d62 0x1fe12882d30e02 0x2414468839503d5 0x80c40082870312) (w 0xffc005836b0caa 0x176c10183c08107 0xecc09d800b06d6 0x114198800513d6)))))) (q (q (q (q (q (w 0xc0e680b904b6 0x2e94225834a812b 0x4ec0808095048e 0x96c0e680b9008a) (w 0x144f580030662 0x91c1048ab4812b 0xe8c32a81c50462 0x2de101836a813b)) (q (w 0xa6414a809d0016 0xf02061c0950106 0x57c06183ff00fa 0xa6404e881f01c6) (w 0x1f604a8083052a 0x16bc09d83b317dd 0x20e1ff83cd0b6e 0x205a04ac00513d6))) (q (q (w 0x1244110829507fa 0x70c3f28189041a 0x241204ec00b02be 0x73402240c38536) (w 0xfcc107404584ba 0x30c40b839501e3 0x62404e80450006 0x1f404a815f0fca)) (q (w 0x3c424840958016 0x7f40fb409d872a 0x10e415381350c12 0xc1404f892c81e3) (w 0x27e0758225025e 0x1ff2078c09d01e1 0xb8404f80f103e2 0x27ac005825d0386)))) (q (q (q (w 0x20c04a807d000a 0x20a04ac00513d6 0x27ac04a8003008a 0x182400580b7000a) (w 0x24fc07b404580fa 0x16cc13a848f0086 0x10e40fe404387e6 0x2562ff892c80fb)) (q (w 0xf6106803d04e1 0x73405c82430275 0x4440fe409f8b5e 0x16e42fe808c81e3) (w 0x25604a8395030a 0x16dc02783ff02b9 0x217a07bc25d04be 0x2ffa080c0e50392))) (q (q (w 0x64041825f0742 0x1cc4f582130276 0x11408c83ff0202 0x16e2082c121000a) (w 0x97433d89eb05c2 0x40408280dd0e7a 0x114002812107fe 0xe5c1dc823a8233)) (q (w 0x41406e873d0232 0x4841ff867b0202 0xa082c045000a 0xe5404f88d30186) (w 0x239c07085b7072e 0x1140028803020a 0x30c02d88d2813f 0x239c401800b01c2))))) (q (q (q (q (w 0x16e0028045020a 0xf3406e823502d9 0x27ac08881c30032 0x14401800b020a) (w 0x38605c809f008a 0x1cf4121860301e5 0x38427d8179015a 0x2c02d80030172)) (q (w 0x16e0228005020a 0x97412f815d0e79 0xc040b640ad800a 0x16e41d98afb0456) (w 0x16c1e6844d0822 0x114082809f015a 0x2e6005800513d6 0x25a070c605035d))) (q (q (w 0xc06681fd0b76 0x57c410843901c2 0x2b402d80b90386 0x27c005810511ce) (w 0x16e1ff8045000a 0x3342dd80f111c1 0x20840058439000a 0x16c0e681cb0006)) (q (w 0x14022810511ce 0x2c06a836a808b 0x1c5798b2c80b7 0x176c08040078302) (w 0x48422e8aa50c4e 0x11402d844b04fa 0x1dac12f83a0813f 0x189c2e98bdb0276)))) (q (q (q (w 0x9f4090845d154a 0x27c02d80450896 0x134c1dc85b8813f 0x174c04f821304ba) (w 0x2f6c13e8aa50c4e 0x484022844b08ba 0x17dc11d409f80b6 0x16bc01f40ad8686)) (q (w 0x24b201fc0ad0476 0x174c01f85f905c2 0x16c090809f0116 0xecc01e403f808a) (w 0x176c01f83cd0b5e 0x48404f808b0ba6 0x279a01ec05b008a 0x22c2ed803d04ce))) (q (q (w 0x11402d8121013e 0x3e00788e8807b 0x182c00185e1035d 0x10e4354878f142a) (w 0x21ec0218094807f 0x16ec29c803f165a 0x9bc405800f10fe 0xffc0ad87ed1106)) (q (w 0x39406e80e304ce 0x171c022800b0192 0x20a007c03d048e 0x3c01e85c7041a) (w 0x7141048bda801f 0x2dc01e80450caa 0x3e01e800b001e 0x29940de403f84da))))))) (q (q (q (q (q (q (w 0x279c046887b17a6 0xf1c4c184910106 0x1e3448883ff0fda 0x171c0d6887f0d1e) (w 0x220c14a85e9007a 0x11401f82510242 0x2dc00781cd0006 0x3c090800b007a)) (q (w 0x202a007c00f04d6 0x4840e588830002 0x16d4083403d852a 0x10e12f876b007f) (w 0x21e401e820d04e2 0x11600587ed001e 0x202c068819b0431 0x189c21082091916))) (q (q (w 0xd5a02dc5bf0116 0x16c05a8ae3015e 0xc241ab409584c2 0x1ba4358887b04c2) (w 0x254441853900ce 0x1140fd85bf0a16 0x94413885b50b62 0x1ef443882210006)) (q (w 0xf4413820d07da 0x2c3f6800f10f2 0x166c2c78114808b 0x10c401b860b01a6) (w 0x21c429c80670dd2 0x1ef42df850b07da 0x2ebc26081ea806f 0xe7401b87930ec6)))) (q (q (q (w 0x2b9c116853907f2 0x10c4413804d0eae 0x5045e540958b7e 0x11bc01b82f10f26) (w 0x29243bf83ab01a6 0x142c1f687bd071a 0x1b1c11685390162 0x10c4026875715ce)) (q (w 0x25443d40378b7e 0x7ec0db8827006e 0x1140e4876b0222 0x3c43c803d041a) (w 0x21ea01bc00b0fda 0x317418583090572 0xc2fd805b0bb6 0x14402b801f04c2))) (q (q (w 0x6dc43c887103e6 0x24c43758a310a16 0xbcc0698a24803f 0x24426281b2812b) (w 0x138451284e30a76 0x50a048c5bf1372 0x4b4366409f954e 0x94c0e9850b021a)) (q (w 0x7bc0288358815b 0xfe436982610612 0x1e2408a887b0dda 0x2b4285887910e2) (w 0xbc404f81d304a6 0x25400f87a10122 0xfb43de88711372 0x142c43c85bf036e))))) (q (q (q (q (w 0xfe41ce8310803f 0x4f407480ef10f6 0x24605883ed10e2 0x14c4cf817d09c9) (w 0x19cc36a809101a6 0x24444a1838901da 0x303400f875f0ed2 0xfb43de8871110a)) (q (w 0x142c43c85bf036e 0x98402d401f8162 0x7c029c6550bea 0x72400587ed007a) (w 0x3c43c811103f6 0x1fb401e8052803f 0x14e00788790016 0x221407685310121))) (q (q (w 0x244433986d500a6 0x220c00f872b0e66 0x7ec3b5850b006e 0x209c02281110392) (w 0x1fb443c803d041a 0x75a00fc00f0016 0x3343f24037801e 0xc0e5800d0016)) (q (w 0x340908801039a 0x2c6c16c40458b7e 0x19240c1856100a7 0x306c640840d0fca) (w 0x189c29782090a16 0x47c0398247174a 0x144f5800b1002 0x1ce0228037001a)))) (q (q (q (w 0xa4409480a30fc9 0x2560c180c48123 0x74c26282530b45 0x1a8c350866902ce) (w 0xbc404881f501ae 0xe3448983ab005a 0xcac1f287f91832 0x343f787a9034a)) (q (w 0x8b429c87610006 0x2c42df8431009a 0xb43218126805b 0x2c34017817505b2) (w 0x9840ed80950fca 0x8840db81c9009e 0x1d84001825b0c02 0x144f5850b0a72))) (q (q (w 0x8342df8037001a 0x2c0398431008a 0xb400687e6805b 0x5a4381402d803e) (w 0x308a017c67913f6 0xbc1538815036a 0x6dc0e485d90032 0xc0e68221041a)) (q (w 0x142c3fb818915be 0x40c11f89eb0016 0x232401c84d717c2 0xb44188005001e) (w 0x1f92016c01f001e 0x205200bc801002e 0x5c00688c700fa 0x8ac01f804e806f)))))) (q (q (q (q (q (w 0xdc0e58223041a 0xc00f800f0016 0x195406740378442 0x3c0eb80370242) (w 0x3c0ff8111003e 0x10e4062401f805a 0x60443c800517c2 0xde0068210805b)) (q (w 0xc8a01fc2271491 0xc601d80310612 0x202c219800700dd 0x63c3f680210df2) (w 0x32400581d7110a 0x3c2ed85d9003e 0x30437080be800f 0x39a022c6010176))) (q (q (w 0xc43d80450062 0x220c4058037043e 0x9b4005800d0042 0x3c2ed85d9003e) (w 0x13ca018c0070caa 0x22d446187030346 0x20540168439054e 0xde43c803b01be)) (q (w 0x230c0fe80450005 0x4d4016843901ce 0xb643c8655118e 0x230c07a88690429) (w 0x2184125800315be 0x99c136802d102a 0x231c01b88790bb6 0x176400386550062)))) (q (q (q (w 0x2c007801f04de 0xfac077837c805b 0x21e40c4802d117e 0x7c064800b0062) (w 0x2543fe402d801e 0x8421887e5002e 0xb43fb87ed1002 0x3c00580070caa)) (q (w 0x10c404a4007803e 0xb400b81f8805b 0xe4006801f0042 0x1824005800f000e) (w 0xe400687e4802f 0x8400b800f000e 0x3c0038039003e 0x1f9c2858052802f))) (q (q (w 0x306c20686490ac2 0x91c29782090ffa 0x4840678ba50bea 0x1f9440081c50306) (w 0x3400f802103ae 0x27ac00780070072 0x5e00b800b000a 0x99c597812500b5)) (q (w 0x192420780cf10fe 0x2e8c23389eb081a 0x22c442801f0042 0x1fb40078039007a) (w 0xb600b80070016 0xb4018c03f03d1 0x202c0c084330192 0x21fc2df801f0042))))) (q (q (q (q (w 0x2c3f6803d019e 0x3c0038039002e 0xb401881de805b 0x324067887f0b7e) (w 0x202c0c08433007a 0x1c01c801f0042 0x2c00b87ed001e 0x220c10f81e8805b)) (q (w 0x5c3f6880b005a 0xe400f800b0042 0x231a003c00f000e 0x2eba005c801001a) (w 0x16ec29c868f0d3a 0x2084002880a801f 0x20540cc8008802f 0x5c3f2880b001a))) (q (q (w 0x7e006880a8013 0x1f94004836b102a 0x7e00f87e48013 0x7e00f836b1029) (w 0x16ec29c81bf005d 0xb60038021854a 0x108c32a880b103e 0x2014004881b003e)) (q (w 0x2d3a004c0170fca 0x1e3c4c389ef0a8a 0x7e1ca83e2802f 0x37407280190855) (w 0xd24237806a8033 0x2fc2018c4a9094a 0x5dc100403784ba 0x1b5c04280cb084e)))) (q (q (q (w 0x146c38787b900d6 0x18417a82390342 0x13840f68b31042e 0x142c29e8531048a) (w 0x1aec151800d037e 0x28c4381898712ee 0x31d438386c50e0a 0x641378960807b)) (q (w 0x6628981ad05fe 0x22843f0803d012e 0x221441e81d7000e 0x147c0d381c0807f) (w 0x24dc04685d904e2 0x28459e89b713ce 0x11841ff817b0106 0x8447383f5057e))) (q (q (w 0x2407181b111c2 0x20f444281d7007e 0x2cda010c00713d6 0xfe1fd842d04c2) (w 0x75c01f82e511cd 0x20f428580070042 0x640eb4021910a 0x200c01088e1110a)) (q (w 0x8621e80088033 0x184201fc53f0869 0x4c00c40458862 0x22009c827000a) (w 0x55c07d404d81c6 0x22fa029c1610166 0x2c441405b81de 0x1ae22680088017))))))))) (q (q (q (q (q (q (q (w 0x22037c2a70011 0x94434f4073889e 0x2424164407d8b8a 0x24612380968117) (w 0x1fda04ac4550031 0x230c29e81bf005e 0x108c00382a5047e 0x20c400280190072)) (q (w 0x195401c402f918e 0xbe0028019005e 0x25e38184830fed 0x9ec074802300b5) (w 0x144c0028019017a 0x298c0144023805e 0x24442be89e50372 0x1b143828a310e02))) (q (q (w 0x9ea014c6790e0e 0x8e0128023014a 0x3e434386db0052 0x1834599859b0156) (w 0x1ec5d089770ec2 0x1e3c3088425007e 0x244444480390a82 0x25c3fb86790e02)) (q (w 0x452012c2a51062 0x163401189e5143a 0x15043c78ba1004a 0x1c0448888890072) (w 0x1c1c36287051462 0x20c404b87f70cf2 0x2f8401c4023854a 0x8e00380050046)))) (q (q (q (w 0x14011896b0071 0x9615880088047 0x1842014c549187d 0xbe210843d00de) (w 0xa2011c02310f1 0x17ec0dd40298bee 0xfe07a810e8073 0x266202dc50b1661)) (q (w 0xa6408b406f8a16 0x60068000812f 0x61a04fc3f903d5 0x171402f40a18b7e) (w 0xc616f803080bf 0x24e2033c5bd00cd 0x180400c40a387e2 0x2ae2e78018814b))) (q (q (w 0x62056c6550031 0xb1c00c40af8c86 0x2ce17c80188163 0x6205bc4230031) (w 0x193400c40b98c96 0x6632480188177 0x11f205ec62f0ae5 0x4a400440bf8c5e)) (q (w 0x31622f80088183 0x22065c0d90011 0x118400440cd857e 0x34e06f8008819f) (w 0x2206ac1930011 0x53c00440d78296 0x36609a81968013 0xd4206ec13501cd))))) (q (q (q (q (w 0x98c369890714f2 0x38639d80df8a16 0x16f44f18b9f0039 0xc245e1887a803b) (w 0x147c03440e38616 0x4fc1ab8249017a 0x3d41128263028e 0xc2451980e280d3)) (q (w 0x2e7c2e18069017b 0x1fb43c68735011e 0x5cc039819e81c7 0x5454681651746) (w 0x396154800080e7 0x10e13881450085 0x32e06980cb0ed5 0x34e2a083a503c1))) (q (q (w 0x1cc073c1590169 0x2f4c00380d31106 0x7643f6887b01de 0x1cdc33986f10f1e) (w 0x21ec1c683b50e7e 0x34e00d87ed06e2 0x1d41b483630315 0x30406b800901aa)) (q (w 0x182c42c82a90842 0x38c2f1807913c6 0x10b444185bd0a82 0xc2c069808f173e) (w 0x90411280f5074e 0x2613180070022 0x463b787350179 0x2f444984c1074d)))) (q (q (q (w 0x1b343678735130e 0x37a03ac5bf104e 0x1e602d873b0ac2 0x3174060c011017a) (w 0x170c03a81f300a2 0xe8c2ed8b9f0bb2 0x14f40db87ed04c6 0x21fc28585bf000e)) (q (w 0x1d2069c099104e 0x142c29e86cf0642 0x4403c4075904e 0xc2443d8bd31482) (w 0xe8c2ed8c5d0616 0x21fc29e82610b7e 0x463f681b7000e 0x1c29e85bf0181))) (q (q (w 0x262402d40798fda 0x77426085611126 0x142c2df8079074e 0x98403a81ed03a2) (w 0x1c13181b70a7a 0xcac5e988270fda 0x7cc04080510022 0x1d40a981ed0a62)) (q (w 0x142c13080d307da 0x98c4388c2d10fe 0x1c41381b70fda 0x1e2004c2650012) (w 0x27c1ab801197a6 0x209c43f811b04c2 0x16dc12e8043000e 0x2600482710b6a)))))) (q (q (q (q (q (w 0x147c06e80730415 0xc541ab813f0036 0x8941318007034a 0x6e01d836101ea) (w 0x4fc05a851f0415 0x894131800700d2 0x39c216403b81ea 0x23fc4be85bd1106)) (q (w 0xfa40778a410e6e 0xc2c184887b17a6 0xbbc1b0801b0076 0xe8c112811d01d6) (w 0x6e00480c90fda 0x36a008c3090021 0x1b3c06581ed05c2 0x1ef41f6806701ca))) (q (q (w 0x10e285853d10e2 0x15840f6888700b5 0x16e0a3813f03a2 0x10c2008077173d) (w 0x98402d82e10196 0x1c13187ed104e 0x6041c4806c80d3 0x10b405a81b907da)) (q (w 0x1da444186730daa 0x224c06580690ebe 0x4402d84c105c2 0x16fc064826310e2) (w 0x1c29e82610a16 0x220a034c7ed104e 0x1c02d804302d6 0x21fc00482630fda)))) (q (q (q (w 0x98403480990022 0x209c00d887f0236 0x241378009000e 0x6e31080268013) (w 0x406c88830566 0x1fb400482950746 0x3c260805a8003 0x209c08d85e30022)) (q (w 0x40898b9f1106 0xa54131800704c2 0x209a000c87f0012 0x21c43de8b9f0056) (w 0x131402f400f800e 0x461c685bf00fa 0x1b8c122865f1691 0x142c0df81551546))) (q (q (w 0x10c4573810b104e 0x21c43de800f07da 0x17a429e82950fda 0x1e6437288830256) (w 0x1d5c3c987630e5e 0x1c01280ff0f2e 0x4546887f0b7e 0x1cdc00840018012)) (q (w 0x114033897f0f26 0xcac04c83e510f6 0x4ac44185e9034a 0x1fb443887bd151a) (w 0x1c29e8009052a 0x21fc00088270a16 0x2843548b2c801f 0x2641f2887b0866))))) (q (q (q (q (w 0x1c29e81a50656 0x21fc00088270a16 0x63f6800f01a2 0x220c2a080e30039) (w 0x98c003808f085a 0x3e0008009052a 0x3ac119831501b5 0xc3c195826b10f6)) (q (w 0x39444182b30036 0x1fb400383a301b2 0x3d4112800904c6 0xf3a008c00f0002) (w 0x2b34077838d008e 0xcac5e9887b1116 0x1bcc488812b07da 0x1d5c573878d0e6a))) (q (q (w 0x150402287ed0f2e 0x2a34441800f052a 0x6e00380090022 0xeac01d85930179) (w 0x47407582ef06c2 0xfb4000822504d6 0x1cd421885bd0fda 0x1143c9872f0f1a)) (q (w 0x4454688830a82 0x3c0048295000e 0x12c000c8270036 0x2fa007c0b50013) (w 0x174107816f167a 0x56443d8395003e 0x3c000802307fe 0x26004842d0fda)))) (q (q (q (w 0x3e00083ff0045 0x1384210804d177d 0x1b3c4c380170112 0x21fc08d85bb03e6) (w 0x3c00080230066 0x1c00488830a82 0x6a42058a5c8023 0x260c1e08271011a)) (q (w 0x108402683c70106 0x1a3c30582950552 0x26c42c879504b6 0x178c2e1802b0b76) (w 0x2e7c43f80870236 0x15c02a836b0066 0x8c43887bd0022 0x15043f6800f0002))) (q (q (w 0x4600380091106 0xe2c05980e10769 0x260c1e083c7011a 0x16ec2a087ed001e) (w 0xcd400381bf1106 0x27443d800906d6 0x1aa200dc0010046 0x3240268b2d0112)) (q (w 0x21ec02d830b0036 0x24441809d050e 0x443f68007001e 0x3e000802304c2) (w 0x1ec062806b033d 0xdfc0c680fd0f26 0x7b42be81d10ac2 0x108400b86cf0ee2))))))) (q (q (q (q (q (w 0x40118261001e 0x220c2dd80110a82 0x2600381bf0012 0x24007c19d10fd) (w 0x3a004c0010046 0x401180090a16 0x28a000c82704c6 0x81a004c0ab012a)) (q (w 0x3dc011400f8a3e 0x2b41b54011801a 0x5e002800d0046 0x7fa00dc0c711bd) (w 0x443fe401d809a 0x1e3c0618070803f 0x740c484830e06 0x150415287fd03fe))) (q (q (w 0x2332015c5e9000e 0xac010815700fe 0xa940ff801d0bd2 0x9842ef4021800e) (w 0x27ac0ff83fb016e 0x6ac0e0402b800a 0x69413080af034e 0x7d4145808307fe)) (q (w 0x1c0c2108977042e 0x6dc01584830036 0xc01280a504e2 0x182415285410042) (w 0x1ff40ff801f003a 0x6e00289eb000e 0x237c06680cf0121 0xd200dc1ff0036)))) (q (q (q (w 0x237c2a086b10b1a 0x5fc16d87011222 0x6200ec0ef0546 0x1b9c058814d06ea) (w 0xacc01c81510092 0x440ff89eb003a 0xa3c00180a50792 0x1400d80070ffa)) (q (w 0x2dc03d88de8007 0x14c2394011815a 0x24017809506f6 0x262a0807b0676) (w 0x1424004801711bd 0xc46683f3166e 0x1c1c3c786c50022 0x7fc0bf82db0e06))) (q (q (w 0x1400d82a30ffa 0x18a2001c87f000e 0xb940034009819a 0x4600080030a16) (w 0x3a00bc0b70131 0x2002007c6271746 0xa008c7e70022 0x440008017005a)) (q (w 0x7622187688037 0xdec3aa86c500dd 0x14402a831f0062 0x23441f580ef0d5a) (w 0x10844fa83950a2a 0xffc17783c70786 0x138200fc1bf0a16 0x340c4801f003a))))) (q (q (q (q (w 0x6fc285853d009a 0x5c0058003000e 0x7600d80111106 0x227400e803d000d) (w 0xc00d88830fba 0x460098011002e 0x640b880a70299 0x81c29089eb0172)) (q (w 0x245d18627001e 0x2b4066867b002e 0x22007c011000e 0x25a004c0cf015a) (w 0x21410082590be6 0x19fc36c86630126 0xb7c0d080590d02 0x15f411b851b00c6))) (q (q (w 0x86c270824503da 0x28c43628061042e 0x1043798977130e 0x1c0438187050e0e) (w 0x60c0df82db121a 0xc29e850b0546 0x4003800f002e 0x8c33d8008801f)) (q (w 0x1382004c001001a 0x1044c3803d05be 0xa8c63a85750e06 0x1c0df853d0012) (w 0x62400880030a16 0x4c0078001002e 0x3f405981c08007 0x14000400993d6)))) (q (q (q (w 0x71c001c003000b 0x3e0548002801b 0xa008c3d50005 0x54001401381ea) (w 0x5e01f8002802b 0xa00cc1990005 0xa4001401b806e 0x3e00c800e8007)) (q (w 0x2cc00481090005 0x10c42a081ce8007 0x4011800b054a 0x2da003c00f000e) (w 0x1e0038099000a 0x12401381630115 0x6c10e840f0176 0x1824009825d001a))) (q (q (w 0x4131800300ca 0x140568011001e 0x260038261002a 0x2b740048017009d) (w 0x2b4008800300ca 0x1c00a8001000a 0x9826104c6 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h24 h27 h31 h51 h56 h64 h90 h92 h100 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3958 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u5 5),(R u124 (R u100 Z2266 100) 124),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4074 u51 51) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1468 u31 31),Z2406,Z3352⟩,⟨Z551,(R u100 Z1753 100),Z2643,Z3614⟩,⟨Z771,(R u56 Z2031 56),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3839⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,Z2329,Z3200⟩,⟨⟨(R u71 Z361 71),Z4101,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1510,Z2450,Z3415⟩,⟨(R Z621 u5 5),(R u100 Z1867 100),(R u101 Z2732 101),Z3668⟩,⟨(R u1 Z823 1),Z2112,(R u57 Z2928 57),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),Z2349,Z3245⟩,⟨⟨(R u65 Z422 65),Z4133,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1546,Z2488,Z3469⟩,⟨Z689,(R u101 Z1899 101),(R u56 Z2768 56),Z3733⟩,⟨Z880,(R Z2166 u122 122),(R u57 Z3011 57),Z3913⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,(R u121 Z1279 121),Z2374,Z3318⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,(R u37 (R u1 Z1672 1) 37),Z2564,Z3528⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z2806,Z3776⟩,⟨(R (R Z968 u84 84) u91 91),Z2221,Z3105,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3964,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1054,(R u37 Z2296 37),Z3158⟩,⟨⟨(R u71 Z321 71),Z4085,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1494,Z2414,Z3375⟩,⟨Z564,Z1763,Z2647,Z3618⟩,⟨Z777,(R Z2061 u120 120),(R u57 Z2916 57),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3985 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1123,Z2335,(R Z3207 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1520,(R Z2461 u64 64),Z3433⟩,⟨Z631,(R u37 Z1873 37),(R u101 Z2742 101),Z3696⟩,⟨(R u65 Z843 65),Z2136,(R u121 Z2937 121),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),Z2359,Z3258⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,(R (R Z1600 u91 91) u96 96),(R u121 Z2516 121),Z3483⟩,⟨Z700,(R u37 Z1906 37),Z2784,Z3754⟩,⟨(R u90 Z907 90),Z2170,(R u124 (R u121 Z3027 121) 124),Z3921⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4059,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u90 Z1322 90),Z2379,Z3323⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),Z2579,Z3574⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),Z2821,Z3783⟩,⟨Z986,Z2227,(R u57 Z3112 57),(R Z3941 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),(R u101 Z2310 101),(R Z3182 u64 64)⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1498,Z2427,Z3385⟩,⟨(R Z571 u28 28),Z1817,(R u124 (R u100 Z2681 100) 124),Z3635⟩,⟨Z788,(R u57 Z2074 57),(R u57 Z2920 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,Z2341,Z3225⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,(R u90 Z1532 90),Z2471,Z3439⟩,⟨(R Z647 u69 69),(R u37 Z1882 37),(R u56 Z2754 56),Z3713⟩,⟨(R u65 Z853 65),Z2141,(R u121 Z2941 121),(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R u57 (R u27 Z1248 27) 57),Z2366,Z3262⟩,⟨⟨Z453,Z4145,Z453,Z453⟩,(R (R (R Z1627 u24 24) u28 28) u31 31),(R u121 Z2529 121),Z3510⟩,⟨Z704,(R u37 Z1910 37),Z2797,Z3759⟩,⟨Z917,Z2195,(R u121 Z3039 121),Z3925⟩⟩,⟨⟨⟨Z291,(R Z4065 u96 96),Z291,Z291⟩,(R (R u90 Z1339 90) u122 122),Z2385,Z3328⟩,⟨(R u27 Z509 27),Z1729,(R Z2592 u122 122),Z3579⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),(R Z2855 u120 120),Z3827⟩,⟨(R (R Z995 u24 24) u28 28),(R u100 Z2251 100),(R u57 Z3123 57),(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1100 u24 24),(R u101 Z2317 101),Z3187⟩,⟨⟨(R u7 Z335 7),(R Z4093 u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1503,Z2435,Z3395⟩,⟨Z605,(R u100 Z1850 100),(R u37 Z2712 37),Z3661⟩,⟨(R (R Z809 u76 76) u96 96),(R u121 Z2100 121),(R u57 Z2924 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u51 51) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1148 7),Z2345,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z410,Z4129,Z410,Z410⟩,Z1536,Z2484,Z3449⟩,⟨Z675,(R u101 Z1891 101),(R u56 Z2764 56),Z3719⟩,⟨Z865,Z2150,(R (R u121 Z2945 121) u122 122),Z3907⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4050 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u57 Z1254 57),Z2370,(R u124 Z3296 124)⟩,⟨⟨(R u90 Z472 90),Z4151,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R Z1631 u24 24) u28 28) u31 31) u64 64),Z2551,Z3519⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),(R Z2801 u120 120),Z3763⟩,⟨(R Z940 u51 51),Z2217,(R u124 (R u92 Z3096 92) 124),(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4070 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u27 Z1364 27) u28 28) u31 31),Z2394,Z3337⟩,⟨(R (R Z543 u76 76) u91 91),(R u100 Z1749 100),Z2632,Z3599⟩,⟨Z764,(R u101 (R u71 Z2000 71) 101),(R u56 Z2865 56),Z3832⟩,⟨Z1027,(R u124 (R u100 Z2257 100) 124),(R u121 Z3137 121),(R Z3952 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3959 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1050,(R u37 Z2278 37),(R u121 Z3149 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4077 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1469 u31 31),Z2408,Z3353⟩,⟨Z553,(R u100 Z1754 100),Z2644,Z3615⟩,⟨Z774,(R Z2033 u36 36),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3841⟩⟩,⟨⟨⟨Z35,(R Z3980 u84 84),Z35,Z35⟩,Z1112,Z2330,Z3204⟩,⟨⟨(R u71 Z362 71),Z4102,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1514,(R Z2456 u64 64),Z3417⟩,⟨(R Z625 u5 5),(R u100 Z1868 100),(R u101 Z2734 101),Z3670⟩,⟨(R u1 Z830 1),Z2117,(R u57 Z2929 57),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2353,Z3246⟩,⟨⟨(R u65 Z424 65),Z4134,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1550 u96 96),(R u57 Z2493 57),Z3471⟩,⟨Z691,(R u101 Z1901 101),Z2770,Z3746⟩,⟨(R u90 Z895 90),(R Z2167 u122 122),(R u57 (R u27 Z3012 27) 57),Z3914⟩⟩,⟨⟨⟨Z264,Z4056,Z264,Z264⟩,(R u121 Z1280 121),Z2375,Z3319⟩,⟨⟨(R u90 Z485 90),(R Z4160 u51 51),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2565,Z3531⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),(R u56 Z2808 56),Z3778⟩,⟨Z973,Z2222,(R u57 Z3106 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3965 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1056,Z2299,(R Z3179 u64 64)⟩,⟨⟨(R u71 Z322 71),Z4086,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1495,Z2415,Z3380⟩,⟨(R Z567 u28 28),Z1765,(R u56 Z2660 56),Z3619⟩,⟨Z778,Z2064,(R u57 Z2917 57),Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1124,Z2336,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4117,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1525 u26 26),Z2464,Z3434⟩,⟨Z632,(R u37 Z1875 37),(R u101 Z2745 101),Z3707⟩,⟨(R u65 Z847 65),Z2138,(R u121 Z2938 121),(R Z3896 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),Z2361,Z3259⟩,⟨⟨Z441,Z4140,Z441,Z441⟩,(R (R Z1601 u91 91) u96 96),(R u121 Z2519 121),Z3503⟩,⟨Z701,(R u37 Z1907 37),Z2786,Z3756⟩,⟨(R u90 Z908 90),Z2191,(R u124 (R u121 Z3028 121) 124),Z3922⟩⟩,⟨⟨⟨Z284,(R Z4060 u51 51),Z284,Z284⟩,(R u92 (R u90 Z1325 90) 92),Z2380,Z3324⟩,⟨(R u27 Z496 27),(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3575⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),(R Z2832 u51 51),Z3823⟩,⟨(R (R Z991 u24 24) u28 28),Z2230,(R u57 Z3116 57),(R Z3944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),(R u101 Z2311 101),Z3183⟩,⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1499,Z2430,Z3386⟩,⟨(R Z572 u28 28),(R u100 Z1845 100),(R u124 (R u100 Z2687 100) 124),Z3644⟩,⟨Z799,(R u57 Z2080 57),(R u57 Z2921 57),Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3991 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z2342,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4122 u51 51),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 Z1533 90),Z2481,Z3443⟩,⟨(R Z651 u69 69),(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56),Z3715⟩,⟨(R u65 Z856 65),Z2142,(R u121 Z2942 121),(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z153,(R Z4012 u51 51),Z153,Z153⟩,(R u57 (R u27 Z1250 27) 57),Z2367,Z3263⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R u121 Z2532 121),Z3512⟩,⟨(R u7 Z710 7),(R u37 Z1911 37),Z2798,Z3760⟩,⟨(R u27 Z919 27),Z2196,(R u124 (R u92 Z3085 92) 124),Z3926⟩⟩,⟨⟨⟨Z293,(R Z4066 u96 96),Z293,Z293⟩,(R u27 Z1355 27),Z2388,Z3331⟩,⟨(R u27 Z512 27),Z1732,(R Z2593 u122 122),Z3589⟩,⟨Z754,(R u101 (R u71 Z1988 71) 101),(R Z2856 u120 120),Z3828⟩,⟨(R (R Z996 u24 24) u28 28),(R u124 Z2252 124),(R u57 Z3124 57),(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1102 u24 24),(R u101 Z2320 101),Z3188⟩,⟨⟨(R u7 Z338 7),(R Z4094 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1504,Z2437,Z3397⟩,⟨Z609,(R u100 Z1856 100),(R u37 Z2716 37),Z3663⟩,⟨(R (R Z810 u76 76) u96 96),(R u121 Z2102 121),(R u57 Z2925 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3997 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),Z2346,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4130,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u90 Z1543 90),Z2485,Z3452⟩,⟨Z678,(R u101 Z1892 101),(R u56 Z2765 56),Z3721⟩,⟨Z868,Z2152,(R u57 Z2951 57),Z3908⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4051,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 (R u90 Z1268 90) 121),Z2371,(R u124 Z3302 124)⟩,⟨⟨Z473,Z4152,Z473,Z473⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),Z2560,Z3524⟩,⟨(R u7 Z723 7),(R u101 Z1933 101),(R Z2802 u120 120),Z3764⟩,⟨Z956,Z2218,(R u124 (R u92 Z3097 92) 124),(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4071 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u27 Z1365 27) u28 28),Z2398,Z3339⟩,⟨(R (R Z544 u76 76) u91 91),(R u100 Z1750 100),Z2636,Z3602⟩,⟨Z765,Z2011,(R u56 Z2871 56),Z3833⟩,⟨Z1028,(R u100 Z2260 100),(R u121 Z3138 121),(R Z3953 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3960 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1051,(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z319 71),(R Z4078 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1470 u31 31),Z2409,Z3359⟩,⟨Z555,Z1755,Z2645,Z3616⟩,⟨Z775,(R u100 Z2048 100),(R u57 Z2914 57),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3983 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1115,Z2332,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1515,(R Z2458 u64 64),Z3424⟩,⟨Z626,(R u100 Z1869 100),(R u101 Z2736 101),Z3689⟩,⟨Z833,Z2124,(R u121 Z2935 121),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),Z2356,Z3247⟩,⟨⟨(R u65 Z431 65),(R Z4135 u51 51),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1594,(R u57 Z2497 57),Z3479⟩,⟨Z696,(R u101 (R Z1904 u69 69) 101),Z2771,Z3750⟩,⟨Z897,(R Z2168 u122 122),(R u57 (R u27 Z3015 27) 57),Z3919⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4057,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u90 Z1316 90) 92),Z2376,Z3321⟩,⟨⟨(R u90 Z486 90),(R Z4161 u51 51),(R u90 Z486 90),(R u90 Z486 90)⟩,(R u37 (R u1 Z1678 1) 37),Z2566,Z3534⟩,⟨(R u71 Z740 71),(R u101 Z1939 101),(R u56 Z2810 56),Z3780⟩,⟨Z974,Z2223,(R u57 Z3110 57),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u101 Z2304 101),(R Z3180 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1496,Z2418,Z3382⟩,⟨(R Z569 u28 28),(R (R Z1788 u36 36) u51 51),(R u124 Z2675 124),Z3620⟩,⟨Z780,(R u57 Z2067 57),(R u57 Z2918 57),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3988 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1126,Z2339,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z369 71),Z4118,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1526 u26 26),Z2465,Z3436⟩,⟨Z635,(R u37 Z1879 37),Z2748,Z3708⟩,⟨(R u65 Z849 65),Z2139,(R u121 Z2939 121),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2362,Z3260⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,(R (R Z1602 u91 91) u96 96),(R u121 Z2523 121),Z3508⟩,⟨Z702,(R u37 Z1908 37),Z2788,Z3757⟩,⟨(R u90 Z910 90),Z2193,(R u121 Z3036 121),Z3923⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,(R u92 (R u90 Z1326 90) 92),Z2382,Z3325⟩,⟨(R u27 Z499 27),(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3577⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),Z2843,Z3824⟩,⟨(R (R Z992 u24 24) u28 28),Z2236,(R u57 Z3117 57),(R (R Z3945 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u101 Z2313 101),(R Z3184 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4091,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1500,Z2432,Z3388⟩,⟨Z599,(R u100 Z1846 100),Z2700,Z3645⟩,⟨(R (R Z805 u76 76) u96 96),(R u121 Z2093 121),(R u57 Z2922 57),Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1141 7),Z2343,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4123 u51 51),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1534,Z2482,Z3445⟩,⟨Z652,(R u101 Z1889 101),Z2758,Z3716⟩,⟨Z859,Z2143,(R u121 Z2943 121),Z3901⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,(R u57 (R u27 Z1251 27) 57),Z2368,(R u124 Z3291 124)⟩,⟨⟨Z458,Z4147,Z458,Z458⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2537,Z3515⟩,⟨(R u7 Z714 7),(R u37 Z1912 37),Z2799,Z3761⟩,⟨(R u27 Z922 27),Z2207,(R u124 (R u92 Z3087 92) 124),Z3927⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4068 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2389,Z3333⟩,⟨Z515,(R Z1734 u36 36),Z2621,Z3591⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R u56 Z2860 56),Z3829⟩,⟨Z1023,(R u100 Z2254 100),(R u121 Z3132 121),(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3975 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u101 Z2322 101),Z3192⟩,⟨⟨(R u7 Z341 7),Z4099,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1508,Z2439,Z3401⟩,⟨Z612,(R u100 Z1865 100),(R u37 Z2719 37),Z3665⟩,⟨Z811,(R u121 Z2106 121),(R u57 Z2926 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),Z2347,Z3239⟩,⟨⟨(R u65 Z418 65),Z4131,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1544 90),Z2486,Z3458⟩,⟨Z679,(R u101 Z1895 101),(R u56 Z2766 56),Z3722⟩,⟨Z876,Z2156,(R u57 Z2952 57),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4052,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u121 (R u90 Z1270 90) 121),Z2372,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u90 Z476 90),(R Z4153 u51 51),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1659,Z2562,Z3525⟩,⟨(R Z728 u31 31),(R u101 Z1934 101),(R Z2803 u120 120),Z3774⟩,⟨(R (R Z964 u84 84) u91 91),Z2219,(R u124 (R u92 Z3098 92) 124),Z3935⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4072 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2401,Z3341⟩,⟨Z547,(R u100 Z1751 100),Z2641,Z3604⟩,⟨Z768,(R u56 Z2025 56),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3835⟩,⟨Z1032,(R u124 Z2261 124),(R u121 Z3142 121),(R Z3954 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1053,(R u37 Z2291 37),Z3155⟩,⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1473 u31 31),Z2411,Z3372⟩,⟨Z557,Z1758,Z2646,Z3617⟩,⟨Z776,(R u100 Z2055 100),(R u57 Z2915 57),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3984 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1121,Z2333,(R Z3206 u122 122)⟩,⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1516,(R Z2460 u64 64),Z3432⟩,⟨Z628,(R u100 Z1870 100),(R u101 Z2738 101),Z3691⟩,⟨(R u65 Z840 65),Z2135,(R u121 Z2936 121),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),Z2358,Z3256⟩,⟨⟨Z436,Z4138,Z436,Z436⟩,Z1595,(R Z2511 u51 51),Z3481⟩,⟨Z699,Z1905,Z2772,Z3752⟩,⟨(R u90 Z899 90),(R Z2169 u122 122),(R u124 (R u121 Z3026 121) 124),Z3920⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u90 Z1317 90) 92),Z2377,Z3322⟩,⟨⟨(R Z488 u76 76),Z4167,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2567,Z3572⟩,⟨(R u71 Z742 71),(R u101 Z1940 101),(R u56 Z2815 56),Z3782⟩,⟨Z980,Z2224,(R u57 Z3111 57),(R (R Z3940 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,(R u101 Z2307 101),(R Z3181 u64 64)⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1497,Z2420,Z3384⟩,⟨(R Z570 u28 28),(R u100 Z1799 100),(R u100 Z2676 100),Z3632⟩,⟨Z782,(R u57 Z2070 57),(R u57 Z2919 57),Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3989 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1127,Z2340,Z3211⟩,⟨⟨(R u71 Z370 71),Z4119,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1531 90),Z2469,Z3437⟩,⟨Z644,(R u37 Z1880 37),Z2753,Z3710⟩,⟨(R u65 Z851 65),Z2140,(R u121 Z2940 121),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1235,Z2365,Z3261⟩,⟨⟨Z451,(R Z4142 u51 51),Z451,Z451⟩,(R (R Z1604 u91 91) u96 96),(R u121 Z2525 121),Z3509⟩,⟨Z703,(R u37 Z1909 37),Z2796,Z3758⟩,⟨(R Z913 u84 84),Z2194,(R u121 Z3037 121),Z3924⟩⟩,⟨⟨⟨Z290,Z4064,Z290,Z290⟩,(R u92 (R u90 Z1328 90) 92),Z2383,Z3327⟩,⟨(R u27 Z503 27),Z1712,(R Z2591 u122 122),Z3578⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),Z2850,Z3826⟩,⟨(R Z994 u28 28),Z2250,(R u57 Z3118 57),(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1098 u24 24),(R u101 Z2316 101),Z3186⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,Z1502,Z2434,Z3390⟩,⟨Z602,(R u100 Z1848 100),(R u37 Z2710 37),Z3651⟩,⟨(R (R Z807 u76 76) u96 96),(R u121 Z2096 121),(R u57 Z2923 57),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3993 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1145 7),Z2344,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4128,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1535,Z2483,Z3446⟩,⟨Z667,(R u101 Z1890 101),Z2760,Z3718⟩,⟨Z864,Z2148,(R u121 Z2944 121),Z3902⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,(R u57 Z1253 57),Z2369,Z3293⟩,⟨⟨(R Z461 u26 26),(R Z4148 u51 51),(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2541,Z3517⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),(R Z2800 u120 120),Z3762⟩,⟨(R u27 Z928 27),Z2209,(R u124 Z3095 124),Z3928⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4069 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),Z2392,Z3335⟩,⟨(R (R Z540 u76 76) u91 91),(R Z1735 u36 36),Z2626,Z3596⟩,⟨Z759,(R u101 (R u71 Z1999 71) 101),(R u56 Z2862 56),Z3830⟩,⟨Z1025,(R u124 Z2255 124),(R u121 Z3136 121),(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1108,Z2325,Z3198⟩,⟨⟨(R Z360 u24 24),Z4100,(R Z360 u24 24),(R Z360 u24 24)⟩,Z1509,Z2442,Z3408⟩,⟨Z618,(R u100 Z1866 100),(R u101 Z2729 101),Z3666⟩,⟨(R u1 Z817 1),(R u121 Z2109 121),(R u57 Z2927 57),Z3882⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,(R u71 Z1163 71),Z2348,Z3240⟩,⟨⟨(R u65 Z421 65),Z4132,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u90 Z1545 90),Z2487,Z3467⟩,⟨Z685,(R u101 Z1898 101),(R u56 Z2767 56),Z3724⟩,⟨Z877,(R Z2164 u122 122),(R u57 Z2954 57),(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,(R u121 (R u90 Z1271 90) 121),Z2373,Z3317⟩,⟨⟨(R u90 Z483 90),Z4156,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2563,Z3527⟩,⟨(R u71 Z733 71),(R u101 Z1936 101),(R Z2805 u120 120),Z3775⟩,⟨(R (R Z967 u84 84) u91 91),Z2220,(R u124 (R Z3099 u122 122) 124),Z3936⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4073 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1447,Z2404,Z3351⟩,⟨Z548,(R u100 Z1752 100),Z2642,Z3613⟩,⟨Z770,(R u56 Z2027 56),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3837⟩,⟨(R Z1046 u5 5),(R u124 (R u100 Z2263 100) 124),(R u121 Z3143 121),(R (R Z3955 u51 51) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
