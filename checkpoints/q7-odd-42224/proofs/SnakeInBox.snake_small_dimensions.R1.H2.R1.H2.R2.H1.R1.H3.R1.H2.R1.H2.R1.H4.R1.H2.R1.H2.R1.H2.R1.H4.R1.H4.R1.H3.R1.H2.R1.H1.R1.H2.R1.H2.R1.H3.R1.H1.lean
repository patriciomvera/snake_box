import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2456849 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3342673) (lf 141839281831940) (lf 141839281831940)) (lf 59927477723173) (lf 132506252353737) (lf 132507057823949)) (node (node (lf 14027202705) (lf 3391869) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 8255152219) (lf 2056437)) (node (node (lf 14563877013) (lf 131955623329876) (lf 14563877013) (lf 14563877013)) (lf 1564735) (lf 140202699612319) (lf 141304224653533)) (node (lf 2617548835) (lf 1026932878649892996) (lf 9076870068535266394310) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 14698602707) (lf 69826572574767)) (node (node (lf 46731190509587) (lf 131951596797976) (lf 46731190509587) (lf 46731190509587)) (lf 135801968320663) (lf 68725718605909) (lf 16980549845)) (node (lf 981886983952621714) (lf 140200686117051) (lf 15101321425) (lf 14093884496544365527102)) (node (lf 55528357404677) (lf 12101532530700077023300) (lf 7584161865) (lf 3326235))) (node (node (node (lf 110511187435657) (lf 3408231) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 9003002018649834291348) (lf 1144045712696983726)) (node (node (lf 954848893111279748) (lf 1736788) (lf 954848893111279748) (lf 954848893111279748)) (lf 94905178115550791936065562) (lf 121510733455517) (lf 16577781975)) (node (lf 6375596059) (lf 1581121) (lf 15504007331) (lf 141304358904033)) (node (lf 15503646887) (lf 1925325) (lf 7449960491) (lf 3440955))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 16174686381) (lf 119311441764553) (lf 8892402629997261095088)) (node (node (lf 118208171532435) (lf 126456320278586) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311917) (lf 69825498701915) (lf 16980599003)) (node (lf 12953313433) (lf 55531042086981) (lf 9003074085041039229124) (lf 3285391)) (node (lf 96218878664867) (lf 14832738445) (lf 68727060930661) (lf 3293511)))) (node (node (node (node (lf 10872832132) (lf 3391829) (lf 10872832132) (lf 10872832132)) (lf 90673421238057828838834188) (lf 1008921229187940496) (lf 139104127590605)) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (lf 3691405335) (lf 14832853203) (lf 2056439)) (node (node (lf 17044376608787) (lf 126458199326806) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956079) (lf 1144037465621446814) (lf 9445872513900345131196)) (node (lf 87650737709102135901454371) (lf 179226167279687) (lf 9076870068535266164902) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 46734814781461) (lf 13503584177088541573166)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 1107986125593821334) (lf 53332555767837) (lf 974951)) (node (lf 10478164998020038606868) (lf 140200686117039) (lf 17248821457) (lf 140204578693311)) (node (lf 11611185285) (lf 119310502125765) (lf 132506789404873) (lf 3309861))) (node (node (node (lf 24740957921293) (lf 3359083) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 12618104419007622332438) (lf 62129856716849)) (node (node (lf 47832447000599) (lf 1884262) (lf 47832447000599) (lf 47832447000599)) (lf 9224227824150620029082) (lf 123709890928797) (lf 2056315)) (node (lf 1302683) (lf 106115691421873) (lf 59930162520101) (lf 141304224686273)) (node (lf 11208532105) (lf 5436448837) (lf 15906726059) (lf 3350935))) (node (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 16174817457) (lf 119311441666201) (lf 1007735)) (node (node (lf 963857191877664914) (lf 109964048269376) (lf 963857191877664914) (lf 963857191877664914)) (lf 106115557187757) (lf 69825498701855) (lf 17114816699)) (node (lf 12953297049) (lf 11953940565911115702276) (lf 9003074083391570215076) (lf 3416479)) (node (lf 102816082649251) (lf 62127843418185) (lf 68727060930605) (lf 3424585)))) (node (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (lf 8707655931444491223180) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 14967070875) (lf 2056419)) (node (node (lf 10404368998033204142098) (lf 131956428636256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 1585320401457348688) (lf 9445872510601273245884)) (node (lf 15235063971) (lf 14362935495) (lf 7047274597) (lf 3195157))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 1531274456545656852) (lf 132507192058031)) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (lf 450585) (lf 68725718556749) (lf 8523800663)) (node (lf 12684861595) (lf 140200551866551) (lf 7181475939) (lf 9445881521099734106302)) (node (lf 1368103) (lf 7969930299079227113608) (lf 16175145189) (lf 3227943))) (node (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 11879702701) (lf 122609976533143) (lf 13577312605488242360368)) (node (node (lf 10256777031044749778962) (lf 105565330604086) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1548349) (lf 121510330736797) (lf 8389615675)) (node (lf 10671579287) (lf 12953559217) (lf 13134568226422340206628) (lf 1157564758318907584)) (node (lf 96768164659336) (lf 100344827939109294114897932) (lf 9224444023324234498218) (lf 3522881))) (node (node (node (lf 10035389090457605734408) (lf 3424633) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3959873587) (lf 123709622395033) (lf 1007715)) (node (node (lf 1677893641) (lf 131954281152576) (lf 1677893641) (lf 1677893641)) (lf 139100906021021) (lf 12913288357382577635358) (lf 1711436586065690716)) (node (lf 12953264273) (lf 125908377215173) (lf 61029942616135) (lf 3383707)) (node (lf 1053944579064430763) (lf 53331750363153) (lf 59930162339885) (lf 3195211)))) (node (node (node (node (lf 10000343173) (lf 3473751) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 12470404365078758055954) (lf 62129856929895)) (node (node (lf 7748434236364146507923) (lf 1245208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 1810525) (lf 1859763)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (lf 96111964126363120197550110) (lf 193520556802128) (lf 69826438225983)) (node (lf 15235113123) (lf 44535120453701) (lf 7047274569) (lf 3326231))) (node (node (node (lf 10268778629) (lf 3457381) (lf 10268778629) (lf 10268778629)) (lf 8781505959783715651750) (lf 8117540287063797563540) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 1490998) (lf 117108525670533) (lf 117108525670533)) (lf 94902964506261946789871642) (lf 105181121517887267174711324) (lf 7986667575)) (node (lf 14832607389) (lf 140200551833759) (lf 15504023779) (lf 9408965512754617893054)) (node (lf 12282290339) (lf 8560262142083443753096) (lf 1925227) (lf 3178801))) (node (node (node (lf 918820095555379332) (lf 3342703) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686383) (lf 9076770979996205891734) (lf 141303419347177)) (node (node (lf 100615985504407) (lf 116560715481146) (lf 100615985504407) (lf 100615985504407)) (lf 33539064438813) (lf 9298167940976811344028) (lf 8255266875)) (node (lf 14966579351) (lf 55530505183301) (lf 125909316706469) (lf 3195139)) (node (lf 127555161325704) (lf 14832738501) (lf 62129722712109) (lf 3227973))) (node (node (node (lf 11879456905) (lf 3539321) (lf 11879456905) (lf 11879456905)) (lf 12550856883) (lf 1008925627771322520) (lf 811059)) (node (node (lf 10268893321) (lf 138551887888456) (lf 10268893321) (lf 10268893321)) (lf 139100905906333) (lf 123710025162911) (lf 1711436585126035516)) (node (lf 864778000343957648) (lf 117111747289221) (lf 108203214782563847118569510) (lf 3260681)) (node (lf 33538393350181) (lf 12396716473473078755344) (lf 139104127639781) (lf 3440973))))) (node (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (lf 59926403915789) (lf 123709085524113) (lf 132507057823917)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 837769598262853778) (lf 6376087579) (lf 2007267)) (node (node (lf 14563877001) (lf 138552693194836) (lf 14563877001) (lf 14563877001)) (lf 69823350956091) (lf 140202699579551) (lf 139104664527037)) (node (lf 3422855203) (lf 1026937276964839556) (lf 9076870068535266394278) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 14430134419) (lf 69826438324327)) (node (node (lf 15944596496389) (lf 1277980) (lf 15944596496389) (lf 15944596496389)) (lf 855784546461073558) (lf 51133398294557) (lf 16443547861)) (node (lf 1286173) (lf 106115691372719) (lf 123709890961617) (lf 14093884494345342271550)) (node (lf 1315075282931302404) (lf 12101532526851584983048) (lf 132506789404901) (lf 3522845))) (node (node (node (lf 13490069641) (lf 3424615) (lf 13490069641) (lf 13490069641)) (lf 35737416605713) (lf 1761367) (lf 1974385)) (node (node (lf 1237015) (lf 1753174) (lf 1237015) (lf 1237015)) (lf 94905178124557991190806554) (lf 139103053766813) (lf 16577781943)) (node (lf 4228112407) (lf 4362592317) (lf 1053968771944571042) (lf 141304358904001)) (node (lf 127005875298467) (lf 1925339) (lf 109412288176133265261609002) (lf 3506491))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 106114751766673) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 131953878499386) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311901) (lf 53332690034719) (lf 16980598971)) (node (lf 15100797081) (lf 55531042021381) (lf 9003074085041039229092) (lf 3293443)) (node (lf 102816082665643) (lf 8707854109071898083468) (lf 62129722662989) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (lf 130304812884133) (lf 1080987069898653840) (lf 139104127590573)) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (lf 4228309031) (lf 16846135515) (lf 2023651)) (node (node (lf 32437673631771) (lf 131955757547606) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956063) (lf 1144036915530088606) (lf 9445872513900345000124)) (node (lf 11208532131) (lf 179227241021511) (lf 9076870067985174806694) (lf 3326223))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 1531274456545771588) (lf 132507192090855)) (node (node (lf 10182728842672787832836) (lf 1409068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1107989974220062870) (lf 68725987057741) (lf 974935)) (node (lf 10478164998020038606860) (lf 140200686117023) (lf 9445746397716005191888) (lf 140204310388927)) (node (lf 15369347237) (lf 114912455614601) (lf 16175145191) (lf 3326245))) (node (node (node (lf 24740957888517) (lf 3391851) (lf 24740957888517) (lf 24740957888517)) (lf 11215908654132681342992) (lf 12618104422856248573974) (lf 13577312605488510992464)) (node (node (lf 47832446984211) (lf 1966192) (lf 47832446984211) (lf 47832446984211)) (lf 9224227824150619963546) (lf 139103322218701) (lf 8523849851)) (node (lf 1302679) (lf 12953575613) (lf 55531981545509) (lf 141304224555201)) (node (lf 15637733541) (lf 6241787981) (lf 16846282987) (lf 3375425))) (node (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (lf 16174686353) (lf 123709622493385) (lf 974947)) (node (node (lf 963870386419851410) (lf 116561118134336) (lf 963870386419851410) (lf 963870386419851410)) (lf 106115557187741) (lf 69825364451415) (lf 16846250171)) (node (lf 15100780697) (lf 117111747322053) (lf 9003074085041038983332) (lf 3514795)) (node (lf 129205167055019) (lf 62128917192781) (lf 62129722466349) (lf 3457353)))) (node (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488486540) (lf 5704933395) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (lf 93696104730988573316399126) (lf 14698569883) (lf 2056403)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 1585320401457348688) (lf 2089087)) (node (lf 11476983971) (lf 15436677319) (lf 57731273498697) (lf 3211543))) (node (node (node (lf 1188963496839159812) (lf 3375461) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12819226791) (lf 119311307530437) (lf 140203907735727)) (node (node (lf 86321931657349) (lf 117659287601196) (lf 86321931657349) (lf 86321931657349)) (lf 532505) (lf 51132995575837) (lf 8523800631)) (node (lf 14832345243) (lf 140200551866543) (lf 6778806307) (lf 9445881521099733975230)) (node (lf 56628540137507) (lf 8560226109437932765320) (lf 15638241481) (lf 3309863))) (node (node (node (lf 112709673787525) (lf 3244399) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783085) (lf 9076798002144061571270) (lf 13577312604388730732592)) (node (node (lf 10256777044239291965458) (lf 117659958689846) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 35738222026797) (lf 139103053717661) (lf 8523833451)) (node (lf 12819095707) (lf 1153027620231151792) (lf 13134550210374361710628) (lf 1157563658807279808)) (node (lf 127555161342116) (lf 14027432133) (lf 1941613) (lf 3547567))) (node (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (lf 3691405331) (lf 1008925627905638600) (lf 1007699)) (node (node (lf 1261021641035644936) (lf 116561655005256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557073053) (lf 123710025195735) (lf 1711436586065690684)) (node (lf 15100747921) (lf 117111478853765) (lf 108203214782563847118798918) (lf 3178761)) (node (lf 1053944578930204834) (lf 62127843385361) (lf 68726792233005) (lf 3244363)))) (node (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 14430150867) (lf 69826572574827)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 53332555817045) (lf 1728691)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405495) (lf 123710025212121) (lf 14093884496544902529118)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 7584161893) (lf 3490073))) (node (node (node (lf 110511187370117) (lf 3506533) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 9003002018649834406036) (lf 1144046262788374758)) (node (node (lf 702645114753925252) (lf 1523770) (lf 702645114753925252) (lf 702645114753925252)) (lf 94905178124558541550665770) (lf 123709890978005) (lf 17114783975)) (node (lf 8117414155484147122316) (lf 7084410014100092207262) (lf 15772459235) (lf 141304359002353)) (node (lf 15503515811) (lf 876635) (lf 7449976939) (lf 3326257))) (node (node (node (lf 918828892453732493) (lf 3375473) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607919) (lf 9076798002144061472918) (lf 132507057660081)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860077) (lf 9298167940976408625308) (lf 8255135803)) (node (lf 14966841503) (lf 55531042054213) (lf 130307766132933) (lf 3227907)) (node (lf 1400875) (lf 15906480325) (lf 68726792478821) (lf 3162439))) (node (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (lf 12282388643) (lf 1794139) (lf 679987)) (node (node (lf 14563877015) (lf 117661971955796) (lf 14563877015) (lf 14563877015)) (lf 864795044787617948) (lf 140202833862815) (lf 141304224768189)) (node (lf 1008893188419813520) (lf 125907840311429) (lf 131407143526599) (lf 3293449)) (node (lf 26941055082509) (lf 132505178579145) (lf 130307900350637) (lf 3457357))))) (node (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (lf 90671650296583557193433100) (lf 132505178546321) (lf 139104396091597)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 104576584825608357357961242) (lf 2007251)) (node (node (lf 972861642219094152) (lf 139652204838996) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356211743) (lf 1008928926708973726) (lf 139104127525053)) (node (lf 2886000675) (lf 1630279) (lf 8781695141208057757862) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 14698569875) (lf 69826438291503)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (lf 1107989974220161190) (lf 53332555767885) (lf 2023543)) (node (lf 15944730714125) (lf 106115691372703) (lf 15101305049) (lf 141304358887615)) (node (lf 11611185315) (lf 12101532530700077023240) (lf 128108608659657) (lf 3522851))) (node (node (node (lf 13490135177) (lf 3457383) (lf 13490135177) (lf 13490135177)) (lf 62126769446957) (lf 12618104422856248672326) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 1835104) (lf 47830433718291) (lf 47830433718291)) (lf 7010609527555859234970) (lf 123709890928845) (lf 16577650871)) (node (lf 6375596055) (lf 4362592305) (lf 1876069) (lf 141304358772929)) (node (lf 127005875364007) (lf 15705260236) (lf 16040960235) (lf 3326269))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 138550948364346) (lf 118209782210711) (lf 118209782210711)) (lf 68723570745373) (lf 69825498701911) (lf 17114816747)) (node (lf 15101075615) (lf 11953868503918762827780) (lf 8707908163813707907236) (lf 3326211)) (node (lf 102815948431523) (lf 1712209) (lf 62129722662957) (lf 3375433)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 6936768500368374268044) (lf 1728595) (lf 130307497500845)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (lf 4228309015) (lf 14832853147) (lf 2023635)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 34638576148511) (lf 1843297) (lf 9445872513899808129212)) (node (lf 11476967587) (lf 179227241136199) (lf 1908841) (lf 3440913))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 13745036271621) (lf 13745036271621)) (lf 11745452199) (lf 1531274456545771540) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 102266124582956) (lf 86321931657363) (lf 86321931657363)) (lf 4362526745) (lf 53332555702301) (lf 974903)) (node (lf 85837127663780156267462668) (lf 105015911309487) (lf 1859683) (lf 140203773386943)) (node (lf 15369281669) (lf 119310502109321) (lf 15638257865) (lf 3162407))) (node (node (node (lf 42334217805837) (lf 3441003) (lf 42334217805837) (lf 42334217805837)) (lf 11216124835161333678124) (lf 122610110881943) (lf 13577312605488510992432)) (node (node (lf 47832447049751) (lf 2064508) (lf 47832447049751) (lf 47832447049751)) (lf 9224218816401005428890) (lf 139103322218653) (lf 8389615723)) (node (lf 1564831) (lf 141300197744829) (lf 59930162274341) (lf 141303419248833)) (node (lf 15637815461) (lf 6241755205) (lf 16040943787) (lf 3440961))) (node (node (node (lf 5435957257) (lf 3375481) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 123709622493337) (lf 974931)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 69825364418591) (lf 16846119099)) (node (lf 12953297041) (lf 125907840344261) (lf 1892455) (lf 3522821)) (node (lf 837765199746654370) (lf 53331750395921) (lf 68726792429645) (lf 3490121)))) (node (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 6107619411) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (lf 105015642841255) (lf 16846119067) (lf 2056371)) (node (node (lf 102815008792731) (lf 131956697071716) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 193520556818524) (lf 69827243663455)) (node (lf 12013854883) (lf 15436792007) (lf 7584161895) (lf 3227927))) (node (node (node (lf 1188989885118226436) (lf 3391845) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 16040452263) (lf 121510330785989) (lf 140203773485287)) (node (node (lf 117108525703317) (lf 125355869110316) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 68725718556701) (lf 7986798679)) (node (lf 12684861589) (lf 140200551866527) (lf 7181492323) (lf 9445881521099197104318)) (node (lf 56628540203047) (lf 8560262138234951729288) (lf 16175145161) (lf 3326247))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 8191327264458147414166) (lf 132507192107217)) (node (node (lf 100615582834835) (lf 125356540198966) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026781) (lf 139103053652125) (lf 8523833435)) (node (lf 14966579355) (lf 1613893) (lf 13134568226422339960868) (lf 3162371)) (node (lf 127554490237064) (lf 14832771277) (lf 62129722712165) (lf 3178821))) (node (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (lf 3959840803) (lf 1008925627905638552) (lf 1007667)) (node (node (lf 10268893333) (lf 125357748158536) (lf 10268893333) (lf 10268893333)) (lf 139101174472877) (lf 140202833862875) (lf 1711436586065559612)) (node (lf 15101075609) (lf 125907571875973) (lf 108203214782563847118798886) (lf 3211529)) (node (lf 1053944579064422562) (lf 62128917192721) (lf 132507057873125) (lf 3260747)))) (node (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 14698586323) (lf 69826572574823)) (node (node (lf 15944596496403) (lf 105563317338136) (lf 15944596496403) (lf 15944596496403)) (lf 135802505322663) (lf 68725987057755) (lf 9224480056518695862450)) (node (lf 981871590655615122) (lf 106115691405487) (lf 123710025212113) (lf 14093884496544902529086)) (node (lf 1351717) (lf 57729796874311) (lf 62129454227529) (lf 3522841))) (node (node (node (lf 13490004101) (lf 3539301) (lf 13490004101) (lf 13490004101)) (lf 35737416622125) (lf 9002984002601856041108) (lf 1080995317913796782)) (node (node (lf 954848893111279762) (lf 1572928) (lf 954848893111279762) (lf 954848893111279762)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 17114783959)) (node (lf 1302559) (lf 9371810785588751483038) (lf 15369789603) (lf 141304359002337)) (node (lf 12282355879) (lf 181426532859980) (lf 7449960547) (lf 3359031))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 12953460909) (lf 9076798001593970114710) (lf 9445818464107210014928)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860061) (lf 1826911) (lf 17114833147)) (node (lf 10671595673) (lf 46734143692805) (lf 130307497435301) (lf 3252619)) (node (lf 32438613270563) (lf 13758931085) (lf 59930565189677) (lf 3211591))) (node (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (lf 12282388627) (lf 6376104027) (lf 13651140118577370775602)) (node (node (lf 119307280507017) (lf 125358553464916) (lf 119307280507017) (lf 119307280507017)) (lf 1135011022429847708) (lf 140202699612375) (lf 139105067180221)) (node (lf 1008911880251736208) (lf 125908377182341) (lf 135805726941383) (lf 3326217)) (node (lf 59926672416805) (lf 132506252353741) (lf 139104127639725) (lf 3211601))))) (node (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651596) (lf 132506252353681) (lf 139104396091565)) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (lf 4228309043) (lf 14967087323) (lf 2007219)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 69823350956087) (lf 1144037465621479582) (lf 9445872513900345131228)) (node (lf 3422871587) (lf 56630687899719) (lf 9076843046387410583718) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (lf 11879702699) (lf 1744981) (lf 13503521126143666995246)) (node (node (lf 46730922074117) (lf 138548935098396) (lf 46730922074117) (lf 46730922074117)) (lf 1107989974220161174) (lf 68725987057749) (lf 1040503)) (node (lf 10478020865789331144716) (lf 140200686117047) (lf 15101305041) (lf 141304358756543)) (node (lf 15369281699) (lf 12101532530700077006856) (lf 15638257893) (lf 3178789))) (node (node (node (lf 900803498022609028) (lf 3506535) (lf 900803498022609028) (lf 900803498022609028)) (lf 62125695672337) (lf 12618104422856248672278) (lf 62129856913489)) (node (node (lf 47830836387863) (lf 1867876) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150620029098) (lf 139103322218709) (lf 25233899624)) (node (lf 6375858207) (lf 1441187619047702576) (lf 57731139264581) (lf 141304224686305)) (node (lf 1035927981531652258) (lf 1679437) (lf 16846266603) (lf 3211583))) (node (node (node (lf 11678236816) (lf 3391859) (lf 11678236816) (lf 11678236816)) (lf 12953460881) (lf 123709622509721) (lf 9445818463007429755056)) (node (node (lf 819742003801809042) (lf 139650460008506) (lf 819742003801809042) (lf 819742003801809042)) (lf 11658630518499585654812) (lf 53332690001951) (lf 17114816731)) (node (lf 10537345169) (lf 11953940561512800755716) (lf 9003056068993060733092) (lf 3350935)) (node (lf 129205167038635) (lf 53331750395977) (lf 68727060930637) (lf 3408201)))) (node (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488486564) (lf 5839167571) (lf 139104127393965)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 3691307031) (lf 14967070931) (lf 2023603)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705591) (lf 53332690051153) (lf 9335178535360133824700)) (node (lf 12013838499) (lf 127008023060679) (lf 62129454243941) (lf 3490065))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (lf 12819226795) (lf 1531270608053633044) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (lf 532535) (lf 68725987057693) (lf 8523800679)) (node (lf 10478164998020038557708) (lf 105015911309471) (lf 6913040483) (lf 9445881521099734106334)) (node (lf 1026915284114751620) (lf 8560262142083443769540) (lf 132506789388489) (lf 3211559))) (node (node (node (lf 9887797121271134789636) (lf 3457387) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11216124826914795126800) (lf 118211661586583) (lf 13577312605488510795824)) (node (node (lf 10256632915856673923090) (lf 2080894) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 9224227823600260169882) (lf 139103053717709) (lf 8389615707)) (node (lf 1826975) (lf 17248559295) (lf 13134568226422340206660) (lf 1157564759124345056)) (node (lf 15637717129) (lf 7315628109) (lf 15772442795) (lf 3506497))) (node (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 119311307448473) (lf 974899)) (node (node (lf 1677910037) (lf 125357211287616) (lf 1677910037) (lf 1677910037)) (lf 139100906021037) (lf 12913153249393756520478) (lf 2072701)) (node (lf 15101075613) (lf 112713432342661) (lf 57731273482311) (lf 3547567)) (node (lf 1053937981860438178) (lf 62128917192777) (lf 68726792429613) (lf 3162443)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424599) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719403) (lf 5839151123) (lf 1957999)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 105015642841239) (lf 9224371956933029675162) (lf 1859795)) (node (node (lf 102815008776339) (lf 139653278580836) (lf 102815008776339) (lf 102815008776339)) (lf 69823216672799) (lf 193520556818512) (lf 69827243663423)) (node (lf 15235080355) (lf 1646665) (lf 62129454243913) (lf 3277079))) (node (node (node (lf 9731907717) (lf 3424613) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 9003002018649834406084) (lf 131407411994799)) (node (node (lf 117108257235077) (lf 131952938975276) (lf 117108257235077) (lf 117108257235077)) (lf 34638710399019) (lf 68725718491165) (lf 7986798647)) (node (lf 14832345229) (lf 140200551833775) (lf 6913024035) (lf 9445881518900173848766)) (node (lf 1324087980348203042) (lf 8560262142083443769480) (lf 1080992019110461640) (lf 3522861))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (lf 12953460911) (lf 9076798002144061571222) (lf 132507192107185)) (node (node (lf 118207768879251) (lf 109963645616186) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311931) (lf 8265136760400524181660) (lf 8523833403)) (node (lf 12819095703) (lf 46734412161093) (lf 130307497681093) (lf 3187075)) (node (lf 127555161342088) (lf 15906513101) (lf 68727060930667) (lf 3195205))) (node (node (node (lf 1187977) (lf 3506553) (lf 1187977) (lf 1187977)) (lf 3959840787) (lf 1008925627905540248) (lf 811091)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472861) (lf 140202833862871) (lf 14020088513050138345532)) (node (lf 15101075601) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3227913)) (node (lf 1417261) (lf 12396644407632368042000) (lf 139104396091627) (lf 3342667)))) (node (node (node (node (lf 11074117765) (lf 3195229) (lf 11074117765) (lf 11074117765)) (lf 7449468971) (lf 14295916691) (lf 62129856897071)) (node (node (lf 46730922074131) (lf 117657945423896) (lf 46730922074131) (lf 46730922074131)) (lf 135802505322647) (lf 53332555816989) (lf 16980549861)) (node (lf 981886983952629915) (lf 106115691405471) (lf 15101321437) (lf 14093884496544902398014)) (node (lf 55528357404707) (lf 57729796874309) (lf 7047258185) (lf 3195163))) (node (node (node (lf 10268844169) (lf 3359079) (lf 10268844169) (lf 10268844169)) (lf 62125695688749) (lf 9003002017000365523092) (lf 1144046262788374702)) (node (node (lf 954848892909928580) (lf 1638472) (lf 954848892909928580) (lf 954848892909928580)) (lf 94905178124558541550600218) (lf 139103053766869) (lf 17114783927)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 15772475619) (lf 141304359002305)) (node (lf 15503581351) (lf 1794253) (lf 8255299691) (lf 3359035))) (node (node (node (lf 148437157003280) (lf 3441009) (lf 148437157003280) (lf 148437157003280)) (lf 11879686289) (lf 123709622509781) (lf 9445818464107210014896)) (node (node (lf 100615985488019) (lf 125356808634426) (lf 100615985488019) (lf 100615985488019)) (lf 35738221912093) (lf 53332690034775) (lf 16980599019)) (node (lf 12953313437) (lf 55530236715013) (lf 134705543946405) (lf 3260675)) (node (lf 58827831877675) (lf 15906611405) (lf 68726792478765) (lf 3227975))) (node (node (node (lf 1712273) (lf 3375485) (lf 1712273) (lf 1712273)) (lf 12550824099) (lf 6241869907) (lf 2023669)) (node (node (lf 10268876937) (lf 126458065109076) (lf 10268876937) (lf 10268876937)) (lf 1135012671898615964) (lf 122610245099679) (lf 141304224719085)) (node (lf 1335331) (lf 954875284611965060) (lf 131407143297191) (lf 3178765)) (node (lf 59927477755949) (lf 132505178579089) (lf 139104396091621) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p2456849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be2558c87110de21cc441888510121bd4339842a8ad715ac3418564955f103c2244aad92521be226dc01d03a1136626d83bf09b12aae01e8a2c955317340f74aa78d3e06b42b14aa583ca066a551c67f0d0606fc3188582954309ac54fc04303ad284e33f868314252a7620a84df08892a6e365871e8eab21ec3aa80008fb321ac3ec4a998d562a5e2cd86c6952b01140eb4a9390e221cc42f4a91818611223bbc86b0eed2a3e344867f151b18143834a8b88b2116c2108506951309741a94a8780ee006407f8046950b1a84269843f0872106c23b4a838da22a0625786f48fef1fdc1de4a7f8d1a10da53ec4d3087529d625f849693330aa415382331331110653a89e70de910e621c8685088129ee34482a494f301141da435d8b2e0d7453b85770ae606cc30c892c94ef14d429b892c94eb129c2164a738ce610b2538c1b1055129661ad8a5894df0fbc1d34a6d8dee29ae4f3842c94d306e44b64887870e15da131c26304a6019a41cc54f0f3b221c41c479b933a1e6a3b7c76f0f391e0e3c1805e87a70f4c3334835937220d2533c38714cb14bc2b94a638fa20d1a530c6c7124e281a52fc5a30ac529761f7851894b7038c15447f38fe60ef252cc52f0a9d295e1ad859d0aa9048604b812094ab12a4529497d86b625f2529c35b0861294618082a4949f1b744674a4d8d52246a525c0dd054d29262d38562948f09a43334a4581f20742521c5b50ccd1fd60dc82a48ec30ef43b087f4948306c42bb4a3f8d261a041b58461086d07d6116819303e904860a88120925f1a7c348853b125e1c1a51ec3750acd286629c85a7143128ee51081ad03aa158c2b383db003a0dfa432c16310c928e606e82a8946f14e4360838f0b4a161a51ac5a703a528ce4eb870907b22762512c4bf1449204e4478812946309e418d82c8945f166c2f086c712521bca516c1ad03a928ae0a78a2980fa019a513c377086d289620e843e944714e41b885a50acd288635181ad06fa159a50fc5f70cb9287606c80669437107421b4a19834e158a12cc25900cd285e2fa8a158a761582509c1c10b0d284605b843c941f00ec1b983b4941b0c9c3984a0b84da096c03347ef80fa08ac03347578eae1fbc1de4a098c3a13943904a078a5e1542502c3f50ca5280e1ca85ad0721280636586f293af1c3438585f70c0a275a4ffc5bb0b7a153a391c40f088d01b61d1806d07411c8639186690e4127f636b82ba8cdf19bc33a871e93f708d411581d693cf2214405c87310151c4612e89e68e1b1c34340871093f3103422b49f7822a0cbc16449eb83c627aa4fac23303ad27ce1b8856093e3187432549ef871e11724f6c7f1077927ae19682c68ed31da4404842e866b0ccc19a806693d31b8c374874e93cf06940e849e5816a134c350841b087526c613c8115065e26c24f1c5e5118d0c7e18e831e93c3139438f49c7829a271a4efc25100cd223619882a68ee31dc4446871e93bb06f419682a293b71a5c21d49d98dbe275e37083c493ab134c17b870a93a70ca419580668317075c0c581d893a3129c28c49cf86360a9a4e6c1bd00cd272e12c81d6939309840d581d8938f08bc03349c5834e07524e1c60b0ac5270609785d309321c1a4dfc3db07b21c1a4dec1c103a926ee36e870693731da443786c6936f0e3c3608458936b1b2c2f786f2927324e42bb49b38da21bd24d8c2a7135f1a24164488790c6221a4d6c14d06a526ae35189a986e2159a4d3c1b904f60aa23b5c80f0d8e1dac43b431f863e019a4d2c83910c620324d1c1bd132f265c19189a18d1e0aaa4cfc1b904f60a8a4cec8311111266e1148999829a019a4cbc3230545265612b81bd03ad1e8e3b787a2924f249c41a499384ae019a42ec85d1323220c41a498f83b2075c0c581ae931b0edc1da83d30705259635186970a7a25fc21e48f1871e161a3cfc87d0f3d22de28c8965101122be457825d04c223c2457c8af04d222da4c5c69f0c161c224c4c46f015e04124c3c4a90861261613088ca930710041db49818a5e16442a9497f815e00224bec40f085d25ee20f8098906f21cc41b497984d2197a4bbc2690cc925d64ad882892e70c3c38f49718c3e18644b7c05f077a1e0c43e87f092db0a94154815701d110ce34b84330acd25ae3e7882f906220ba4b4c51512cf22044b2c8831055258e20d845892c324ec42e495f92b6216a421c87310852576254851492b7223c446495990e621c24abc5390b4e160a4aac83f10d9254e0a8809701cd25462728514929f111c4a6c893102f21cc40b494b8836114a4a4c0af083e10ea4a3c4b50de921960b980668f03219433e477380be00d43c0887b0ee5251624c86f08f171f8c3b3c05f0ece1e2a4a1c4af0a2925060c981c6927f1dac407493d842a084c0c681f49277220c4404939906620fe447883e8f7b223c3de493790e221cc3e6475d825e04a4025810d0216000402f875910fa1e0a3adc0010eba1d6a49ac86310711f463b787d0926712fc26783c49263220c404492f897a132c1e2492d80020ef43ad886b0fe524ae36886f28ecb00043b3876492532204493c88310dd093e02f824f0f0221ec3dc49258b5607040eb41b5836a187c2ba492387d612b428c4921893e137c28a491f86e210da48ec2af1171244e48c89130b2a245248cc59b0b222462156c2ad1131) (q (ReplayFast.packedGroup 6 0x2e761c2844a9737158c4df8b99804e0dfa5cbc5e50c992e5637084bf0e152e4e498842c9723185c3974b8f8ae6211c421880511261114060c67316cd02f605e800301812e3649888149717153c4d2842a8a17053c2854b8986fa008c2b54b8792b6277a519c5ff0e1228cc3488560970b20144234b6996d21cba5c1c5390b0d2e065278b4696ff11bc21e4b55859e0b1c175811c85af0b5c45d4a6b814a12d45358b5496fb08b40c981ee84b309ac12c49cf84f2273a528c1b114a12dee1c48b798fbe1fca5bbc43708762dd60128380903b20741ec8862943b2ad415282a7038a28725b9c415082e24b25b8c27b16df09f4004477586ca1f5c3ba4b6d8d460dc42b38b6b8d061a5c21e495f8e36257c3254961940225843264b698c2e15ca5b3c6b109ca1c6a58bc6b11026256c2228b170e352d7e05284b516be2d525b2c54f0cee10aa179c8a305e622aa5b1c5bd0f0125c6329864d07ea0fac4b84b61894e25425afc885101610c25aec885101610aa5adc6170e352d6626e8a9a96af051428a4b558da20b744a34b538a62153a5a8c6770aed2d3e3f985330eb50b0e13882c2969b0c3c38e42c3861e0b0a5a5c61b0e3927be36089ee969318642b94b478d3e17fc3834b458c120f125a1c60507892d0646585ff118d2cfe355872290f721ec4554b3d8d5a22e259dc317062a1e0a4fcc65313f20fd43c14b3989c61452488c73d0e76244259bc3cb079210c259ac3eb094a1442599c3c90a311216208810f09462cb42424b31965a13ba597c60b0d3e1c3a596c41108fa10b258fc6d709d22c7a4fcc6530c9a0fac4fc4b2b8dae0c44310871c9653174c3834b278bc61fca592c3030e3d2c8e1818b0296431874357871a963f0c4c38f405580aa24f258ec10709ba125a58dc6df0bf21c3a58cc10d05812c5e1c286170b012c56184830b0ec52c4e4c887e6962320f42a94b0f8c1217e41e24b0d8dae0c0c4ef4b0b8b8a18f2584c85d0c992c1e05284a908592c1636b89de96071b5c4ed4b018b02161c11a863e95ff1c6c4a6844495fb126c25287f694eb0fc41f3888293f3186c40d49ed8a721fac40186530ca2174c30b85610b020d544f0c3850741277e35889e093b71abc30e871c935f1d8c3ef838a923f14bc2bb488f85ea181c386488389c213a44b7487d882610b243dc60f0bfa0f12439c3eb12dd21ae4ad871c90d313744fc478b8f160e32433c2450ca51db602483f10ed9218e34086930875218634189da90ab097c4ef484f84f207940d281b903361a2c15482a501b20cb4033803f04be0742426c45508ae1b041c9484b8d4614ec34e4849850209fc00448458d46247a418c3df07b610fa412c6ed0d6e0b2240fc68f135d2076340869308791626343869b087d16162c2868b0b111ade08c800886bb1adc1ae47c98dc229d23e2c7c90f891eee3e487ba8f6b1f243da47ab8f921eaa3d0c7c90f411e663e487988efb1f243be405f904a017a000c82500011dee412877a8fc320943f0475f90aa1d7a3bcc8550ef1106643584188f6321ac3d8479590d61e523efc86b0fbd206e43e89ec8eb321f43ac47db90fa207a3ebc87d0fad1e4643e87908f5b21ec3d647d390f61f6a0c4c7d30311005e3e980168f6f1f4c3db47e990e61fa23fcc8830ff11e36441878c8edb20c43b648059062206a3f6c8310fd91e3e431878e8f0b218c3c2480390c621823fdc86310891fae43187ea8f4b223c3d24485911e121233ec8690cf91fe6433867c8b8721342e147a59092170a3c7c84f0b851e3642585c2890b20742424419900610623c4c80508310f463fc83d08f0b1fec1e841898f4a0622038c78d00e11db63c7807080bf1e2402f47638f0a017a00bc76d002d00063b180008ebf1d7c000435d86ae0d723aec2d90eb906d635b81b4954316d455045658b4e159253ac41d14e9283e2378a0e940f164450349eb84f227aa4eec27913b927262d889c8954716ac5514a238d46288a512c6a1144925061168940955308c45544afb8c3a21c62978574901321c44378873110622144048a7394e61bd257cc6c1071e160253cc38f14f10b2e165805e8eb31d640004af7806e074257ac875126a15523dfc88f0f7d266e03e899a95e714f40cd4af181c60a9a3f8c5990d8d1e064478780877b0ef431387f110fa2142577c95b10d92bb61338ab495d71b1407282a695d31a543994ae787be0f841094ae58b961ccc0de869505492b8e319866295c329ac37a4adf81ba115256ec2790dd6079c1634adb92521bc256cc16d15692b5e1ea83df0cc52ae63548ab895ab180c2b54195832e065434e4ad3823a0b22568c5a10d8d2b3e27684eb12dd2b36214842a959714441cc844491cf180c0d5856a88b724a437a445588aa1a3422d47878d961bd2165c8550f0d0b161658695058923761aa83e5070a0eca245c48b091a0b2246dc8dd11ce139446d4ac983520762214c6770852154a563c0d708ad15960d585390ac926e6207842c910326e44404ac5854e0a9406c89cc95872ad41524ac1837a0a9255fc023017d2af6244848708a529363538a4c9577030c2234ab98b2a1b1a55bc3d907aa0eba55ac3250646019a4c9c2671325172e35f87350e661a542e582a5038218f2559c3370672019a4cec387081e1b1c2248737902621b239ac7370d121cd2407c80f133a) (ReplayFast.packedGroup 6 0x18842e983e280ab16841f786a70a1a190c3898055119a1d3c3638877105e146425788a3150b2b64634405581da014c46486c3038216841f783970d4e143432186a107c6174c31088c70bca1b1c455887704ba20bc28c84990e1e1c3434a89e90dbe27641528ab506460152310c6c30382169c29c8b83143228ec1c88a5b00110f8e2d086a706f20e1436383cd87de21dc43a87ed105e200c1d283a10a32145c3258031079a13842748bcc86f3232436181c10b420fbc3538b83118e1b1c43b88750fda20bc40185170c9613a430b861b0c42162c5d4869900d22b0a029c5a107de0e5c63388c31572106c362856d07261874353886d10ee21d44ad882f1006146428b89f10ca20f3c26e84e109d2174c11d8c6308ba03940298379119a17a425782f286f30bb417a88bb11562cac12385d912dd014e24c850d150a228c25788cd0d421c3c36489d913b60c043fa800902f60de4029807f07c52a162b686430e2630fc45d8b0306021fd41a9800915d21d3c05c8c7f150a0df42db40f18b420fbc1cb82b3117a1a9c636850d01da109c23c86c710de21dc43a893113221fb44178803190e230c36280f10ada27c41c985d313a2146428b88cd093212a426e88a308a60bdc34986850e1d321e2d086a70d8e310643b882f176f13945da40f191921b0c0e083ef072e110c5db8c41070a0e343ee8b83118e0d6c28c83a7094a126c078881b0baa2ffa5c1c5a7170531061d283a100560d6c46385a7188132162fc870899070c0458242998d360a6422e4c818d3231f263fc995037a095c63f801b03a531de18d86e318ed31fe0318047132931f655a8aeb00cd31ee03c804703a931e613c81bd065a0a924a2c93b128931de17682791462303c1534c7585ea22aa639c2a518e31a6c2294a8985ea2a22637c267006e0762636c2b1117131ae24c84af087e02c44514c6986a6095c5744c678b2e187457f4a57814a29524d2c9a514ad31962a081bb0b05247e2c9891e94d3001c53447a583be1e92631c42301c61172630c3f10a31317e1f88516910f164c297888698bb0fc41d34c5b86b20d7c4964c5989ca277c339844482af0aa40ab82a48b8718640ef85c298af201441d4c5584fa03a2629c3ef12cd314621e843b06aa12642a7879d0df1313e21e843b07b20e024b3c4af0a32259c37c4c4d837a0cdc1524c4b83a6006c0eb4a6984f629a23fac27b0fe9312620f808f087d06462b0856b0d2e1a640c881ad001210fc04782a696a32d442244c47807a0dd41d94c45919a0b6c4554c0f812e303a621c2a503ae010c55a4c41971e075261fc27906360a940de8ae886131abc18486250e39193e2e9864e987b00f461dc1ad03b130e61eb840a972712a45c940ef8d6213940774c37861e2c124b0c5e112c1203e05284b5101e10b261ac0a5096a2b82619c2e1136903be2538515105220ac40989310e4603bc4dc4c3187b60e0a5ecc5e117b2308a617c301141130b624c897498570c3c5814c29845e07ba613c31b06a5309619486330e61308e2f08c218a5e163c2a84b939726145260fc4990a29307635884e51026256c391828d13bd1926324857498371abc57d4c1584fa2ad460a42ad855a22f260acc1500cd1e6e3cd80f2983317143204c178a5e163c2ba4c1581be0a9a156c2ad1171304e02281d89823010c0ec4c0f82a203a2606c27b03860aa2605c1e9033521ae36586af0c3a28044b0887f068a21aa00ec01d0705302625a89b8980f09ec004407983a601e40ea4c05895e2f2a540c6cb1501296e13e8a5a971f06b44d0c1a700110a8e4d082a295ff0e1c35884e5171e19c433b8afe945305245144c038dda0f12212c2d9057902462128091092d300636685db0de52ffe21786770a9d2ff624f8bfb89c214525fcc3ef0a212d3e2988b4e8557099c12b8ab500ce03641554bf781aa26225fac0dd0d8a118c4b14bf392b21b1a5f8c49f09c2144250ec6c314391d563aa8bef8faa0d92493c9270aa12fb60a581048433087410c857497d7070436182a497d301141db4be78b462f9629c8be38d3e1582574c16d15d12f86315853f0b052ba60af806694671a7c5194a0d8d7e283419386bf06a62ba43f749f38d4627ca5efc6cd0bbe1bca5eec61b10e52f6e45685ef11bd2f663ce8a0092eb1c7c4ba8514814f027c053875897af02d421c4b138a9e2c4c1d048e38c3a238a5eac68d08792f4e27384df12dd2f463fd880c96d313745b44ae98296053c5744bb982da057c55a8bb8979f0c24185c30b12dd2f36310861b12dd110620784a708812f2e4b486f49793007401381d4978f0fbc2cb89f0978b06c42bc4b93972620aa5e1c35707412f0604280ce977f165c1c383a4959720bc565842a977b163c357861d14c92bee2c78afa94cf1ac430e8a66977719ac3388adb95b61b1a574cae9054d196638586590e1d2e165c2844a9773098c1a94bb788461b14071827d08b20aa40e08392976b0fbc28b4bb388b2114c0ac808f01cd2ec64ed86710ae52a2e22a845915161a6c0ad8aea929f0a9415483010186253c3904b9997321582538c26f14e12eae3698baa975f103c2224b278baa2c9a5d6c61d13b61c84369888297571b544b74ba989ca220c3c5835907412e9e33b8572974b12fc21d4ba38daa1c6a5d0c373142121ce1fa8872973f199c32e822b0c81))) (q (ReplayFast.packedGroup 6 0x10dc21d89bf16e9326e49a854e98f714e45c7889518f52c0629c8a691601326603d808103ad325e2308844992b0dd40044c9386e210e21e5c5150796145a648c4d109820f12647c279055132363d88b1499170e1c2cb4a4b8d8a09e4525478f8c361e3a3d4c5e10b362fba000c0010f52068a644c3870889321e2f486f283df07bc16440f1854a03c41514c818ce62c8263bc41f0011279e1ad85e10856279c3784c6b8186112a634c0d50551319e3628a4a927314bc1c3893914b1318e362894a98b3055c63c806696132c246104c4d8d62230a625c22b0c7d311e0dd8aa498871b2c4ef4c3f9196276c4644c3d8bc2155261cc373017210f2617c70907be1c2a43ec09f10f92c2630e8b0898531a5457643d78cca0f5c32f4c25925226d25f7c4a715b52f9e2cf8bdd86b62ffa5e8c5f70e19215e02f885683d70c740f582c6975317d42b14ac788462b1a069c2cb0f2e034a5d3c157054a066c117833c96f71df43f14aa584fe15040d28aa496ab1a8425f870692d3129c36586f509ca25a25a4c82f0a29253e358894e93d31ad44f44a3b8d623162242c6db09091f8635a87e08bc706b42f14895912a28ea541c2dd1505299e2c78a66904b1bb4412419184be064250ac6a314290a66347829894b3164c52c4b1b8b66311a57bc5b318792bb63a18c2495b31afc6264a5f8a72297a52dc6c514b52b0e3628c62955717fc5f34a698d3e2c6a447c749111d28fe20884130eca1f8c3fb8389169127e60f182c6885f14bc207838706b615dc5e8842e93d30e1c207852f0b260d6c2a988331076204c3f6893f08920e8c21780c30056026c08249a98db61e02075cbed01d5257e1b8843c8b2f0fbc2cb83a0928b22fc63388c2859b14bc2c9855082a30b3c0a88b5483df0c74166818d03dd209608c8281000e000c1e1882518520b32478c597070e1f86409883f174e1122310c68b0cfe158a2f1c5b306ea311c61c856a8bab07043618b828b8b099c608450f8c1608521f1c26715ed0de618d8279054906460d48af681e31b1460740538b5a1b0c0e0838f0a1e161c13382571901005663682b30d4e22f402988bf07c600542e980f111820644463859b0c4217942f185d50d8e22ac436886f04ba20fc4ad893106f2139410d88c3177a1b14464850f838216b428788f086f31c6c36486730dae2c1c45d88a313d62ba210dc4e509c22dea0c8c5d301e223041f186a70a1a190c38980ed0b66171446485950fc22ae40d881b910da21bc41f895b126215d42bc852d0ce219dc1c28b670e362c1c46184dd11461b146318379154e002200ac8bf07c61a9c321871301da005446385c5119216540c888c1157221b443a883f12b6200c3f0864b0c9a06c41f583f50aea19c429a871b0e3a086c44147e1957221b44ad86a70fc21b1446184e5128a030c61782a2832303b40c880f0928b1c8c39b8ab88fc322542d989450fc200241338257182925163fa81a700f22ad244ac5b3155517162d981c10d8614e451b858314d21f841338257156a18fc60a82a50b8a2e3c34385628fc316cc61e8b6f1885005645f83e30d4e166c00a86c7118221d4401864d04761f8446481c10d8616b462187fb98962dc23f0c59b0d4e1b1c43a88030c960fd41f5864d10de2644436895b107e204c142852f182e15cc5038219036206045d681b706021ecc15187e100be030c1c484e90e45143e34c868b038216b462143e38c3a0f8c464868b0d3207042d687fa802b1a9c2cd86c710ea200c437899110da256c21388bf0c960fac287871b0ce21b4c36a85510a9e1d5c00a8bee8a1f143c5d443e38c2e187446481c10d8616b42c141918ba61a8c2d9837107c623343658191135228840d3800904fa107c63586f1110a256455c88c903821b0c3fdc2a515da310a0c8c6cb06e21a5c29c81911192118455c8845128a21ba1f1c3710ba614343898b0f097e1b8420e8a25108a11841f1868b032231dc284c6d711750f8e20e884508c216cc35189a91442069c0048091029e14220c8c8c309ca16cc353852d0d161a6429c88c9072a165430e8b6712be22541f287fb076615d402181b1158503c628680ed01e2228c1f186a113d20bb417a88bb115627e446385b306e228544f9868b0d2224cc3508191069a1c1a4fcc6d70d4e166c3108ba90d8e127c256886d10ea256c4018b1f165627e41238bcd12de14c43d249e98d4228fc4638ba9093227a4364870e947f1a842d98a1513e61a44499870e93d32b6435086a70a1a190c24c849f0e1e1a444f489d9117628fc1b588c309ca2ee44638a9910da21dc4ad882f16ce2c7c5958bdd0a2d2ee62d9856097531a9c2cd86c710da21dc41f882f0a2a137427288c30d8a11844a58385071e2ef44644a1586e216cc50a4ad98d421c343848a85899e27621f1c6a70a1a190c38988cd0e9e1b2c25783e305a20b9416e88ab1176097461343e3945e0f8c37a40f18d4e190c38980f1119a1d3c3658379150a0b445178a0107c7231c44286a30b660dc44ac856115720f3629c88c886f3190c3a788cd024617a445582f3177103c635082f709a61c3c349868913b228fc1b58a69087e02c605c80b10011014e15988bd18da03c402988c080ab256455c40538b421a9c076805300aa0f8c46386c70c420de41c283cc8c4317842f28c7511990f8e46483970d46) (q (ReplayFast.packedGroup 6 0x3f42728571118503f607e88c90a1215c4185c8bf11860e1c2cc8cef0d8e2bfc43688770c461894409882f14762a7462f83cb0615238e45f88bb118616646778b0c8ae3118c460450981fa23242b8850908d2011466e88c309ca238c06180d501b233fe59f87371361337646188a3119a0b8c4b448e391c601142348cdd11f205740b38cfd06020a744cd88db03ad33c63638591118d23e64ee87f182ba331a284c571084e03f41c984730d8a037467d886f1276142426e845d0d3633c445188cd05c612a43c34509884e11cc06e857119f621b44ad80fd19fe1fc425384a911f214244534cff94960c0454d88cc99f71b1c592c599117d15c62b880d901aa030c592804508d203f446489b110da204c456c8ad118526c63638ab90b1a164446388cb138a096457b80088ae315c4592846901fa26c467bc8c3081e1394464867f0d16228c2548515105620b4498895908561b1c55c83550b1a16444638b410ac126c667b8301060622ec17889b102ce33f267bc0fd19ee232267cc4e5118533de2b88b25008a11a40b3815d19fa0a7459188db19f12c8e4ee80668ae32c9423480fd19ee09e447188c31192139420788a30952145445d83030ae1238e13c804508d203f40b3815d19fa33ec464830111b71634363886d12b616d447184e511b62c8c4854cfd939a0a8a67dc279052a33e619e822903ad238e2c685b50d8e21b44ad871f0e421b5c4714cf788d2337446188c9054e0c04272840f0ae233d667a85148ae320a4416881312b6256422287210ae21b1a679c0b300112c9607e8b25084e11cc06e86c5072633cc34d827908ba137467a87f099e7109c23980dd0d8a0aa40d880fd07262c944cc8069119222fc2cc86c710da21bc43b883f126220bc6798cf58952228a679c5150a32137427084e907ce1174206842b073215dc2bc85350c4a25ba592c42708e60374362839319e21a6c13c845d09ba232445f85098b321b1c436895b0a11238636b8b248a13059c0ae8067037a0a8c18085090e3d1fc647087f119e6235a470ccf311c11fc65a487f099e71b5c181897496932d2443b4cf18d8a3372677cbf3112533b63cb80ce99cf339c3854c33865a0a8c11682c6970708dc65b48b385c63012456c4e5167d1f2e436886f12b624ec45988ad1866241c58688de81fb03f445e476b8b3e1daa07ec8c503821b0c3e588cf114603f445d86d706062e0c46184e512ea12a4460846f07222a9466f88ca9707070436180dd08c611a415488c1117e225425488c70b3e32e436385ab10ee232c4178a5c81fb07043618279191e055c06e80fd124a230c46584e5154a11bc2d688c1137a075c6758ced157721b43634aa5918622fc1c88bb5170620b446389591531297e0e086c305be0b5445588bb154a09e46478c5901aa26160c880088f97070436188cf130a297c46184e51576261452f88c303821b0c23988c1008a16b467589bd03ae1f2c436823b0d8e33b445d8303068d33b60e086c304f2323c0ab80d504b22e3c5bdccef1195297e0e086c30ada03b422180dd08c611a452d8ccf0552303446088bf00120c0444a800b1972231c2c685ab06b61b1c465887910ee0fbc3e887ed074e0d1c0358b7a930b07043618a5f118613944c28abb88de22fc1c88b83118e167c363886d1026256c5868ce9117619cc55d8c8e930b297c46181c10d8611cc46080450b5a26f40eb8ceb10da1b1c67682d303562614677c59b118d33b613c8cdc99d71394409895b167e2c340618c8f1175297e0e086c301ba296c6678c8f181a0b4c52f800899d313940e086c313be1c6c1808617054a1a6465b4a5f835200e44cd81d0921b13945d748e587b2297a459c90d161a2392456c8b3161a22b2673c6070ea130363618c0c99cb233417088aa85a722ec16988aa959b0d6c4c88931159a294a671c2d71199297e55585ff06fe009c52f4ce18dc61c2266fc1c10d8616ac2c386990552055c07e89249897161c2c2853f18952b2e2078891112e24c44028aca99bb03ec66dc1671331070e2a081c299b3006c01383b2995b001c6564c4d989a233a66bc9a3199533561d1806d0065334e2d5858499a300e40e848958d0e1a640e0889516e12dee1d083a7071a2dec019498b85ea262a508c6a31421333e0e082a294230df450842ab83820aaa136c26d0ccd33360e082ab03ad332e0b8816100cd332606b810493871a7c0d589c293cb118c4f24cc782ce019a394c6950d260a9c3948456924b09644924cc58c7232da5ebc4d317ad330e32e8cc18102197a305c60b0ad1070e0e18586997f2acc56249c583722712028c1ad00a200a20bec06302f932f64258376808301040334cbb87161f4c3ea4cb983820a8c154899b0ff522562d38894921f00e4082899b00460742484c90f0d5e1ac44844cb78b16280c2c14cb58b5618bc2c24a0d8e7e1b7450649158d521aac48447fb83821fea1d4c43b075210fa47bc5a70a7228845b8869c91eb23d448a859f11ed23d62d0859b11e932ce17882c886ef0ddc1e249d58e7e2752658c3770c1a15aa446c279111932be04780ba995b070c4b64cab86e610e248dc60507f61972487c90f123532a60d88ca786020a8a487c6b5121d3296317858299471a5c21a85689943209c2784c978836325a64fcb8f146931ee2d38c7a993b10dc012843a96eb) (ReplayFast.packedGroup 6 0xee04a80fd0076235c05980510d8602d443480c303821b0c46184e5145621b4363858d119a1b2c6748897100a111c225840d070a284c2c3843b0a7e3242028c8c309ca014406188c1119a1c8c4a68cdc80a307043618ccf181a0aa44878b6e8077025401d80510167230c27288a319f22332028c095007603f402880b30266011468b41338d1a19fc05a843b072a34640828bed053e0a8409c8133103e14240cb89f71872244c00486c71a161f2a059c095007602cc01f80450a121cdc06185708167025401d88c309ca03f468c80b30186036439b88c919fe2302059c0950076014407e8105016606e44cf81350602266c0be81d711b61422028c095007603f416b886901b203541ca816700ce31e42848051032e244c363886d12b63452434c0b5020a059c01c8b7113310b5e46184e51192230446680bf12d222fc16b804518f221a406c8cc690d3269c059cd1919e6041201dc0fd0d8a037401d8a8b0166269c04d8393008a21a4528c989126d21a646088a3119a129c17186cb10d2301204ac095117924de05b8008817f16641c380be91ff14540aecd030d8d025604a815d126e1a8447f493782ba24dc04a4a2b89ca204c4ad84470ce633a24a7c5a7171e26f249bc0fd11ae23fc46184e51146297c49b869b04fa09ec13c80091176327436b8303185924de0e086c30552055c15280d5126e00e401f800900ce15045c149378d8607041528301055203540ab892511962a942d689bd03ae2e3c11d88c7068e24dc54c48ff81fa1b0c46b81c11186139446088a319d620a44ae415d81fa025446b815d0d86235c0e086830d0e23fa0aec1c10d86057405a84d314fa218434d88ff996e055c1528237198d05760e086c31186230467584e5081e21b436388ff118e2a642cf88cb117e01140ae892491ff0704361889512ae185c4a748d783821d4636180dd14b6333c4d3890f0011025604a869f0d421a1433f868701fa1d444638d1b1192164429780dd1516115c154838509ba06c42bb88c1114634044234751812a19fc07e80b311860c2c3a886c70b2223223a8c4e5072a1a8433f886d1026256c5868751008a235c06180d9167e111c46c867318f2019c47f8b2119ce240246bc67f0d0e336a3a8c86d12b62c3418584e51192204c33f86870d4216445288c6b01860e1c15388d7065a1fc2185c69f118d02ce01d80ad0165065e0228c32812b065c04a86c5072a1a2407e8a2b09ca2324185852f0b220114363886f10ee264441785170a2a0f9424c83b7076216d41aa87511652153a619c5b504b2283c68e4a2b812a1b1446142f1808a27da0cbc0950d8a0e5407e82f1032e011446389f786e216cc1da42f185e202543628cf711810bc604a868d01fa29f464a8a2b0d8a232446185910d8e21b44ad8d1509ca256c40980450d121a3c1788c3313ee030c1508b3f088e19cc59089010b6a09640eb4a2b8d8a28aa64ac0950d8a0e5407e8ca9008a346446385b3076a271464a4ca9812a065e36288c9117e230c2cc819694fb02d453e4c3382ce1a2434782f113ee2c8a528cb3f08960e1c479417d8d121a3c4fb8c33198d025607e8095195201140be83951192230c2c884e50d8e21b443b895b105e345428b827907ca29441db8d1f8b6a232a673c5b519cd34760c580089a37230c27288c90b220be636388c11146340443b417d85f2025407e80dd15160e140be81b1119214bc2c885771a2325543634bd792aa15da0becc8f02fa0a8a17ccca9008a02542a280fd1a3202cc68880b509a62f5c17c816717da10ec1b980670d3631e456283011336263c46dc8db1191344646488c311821644363886d19d606f43f84ca9812a03f41c98a8b1457232445f88c30b22065e1c384e5017f3444363409581fa32a468d8095072a231c02285b3138a0edc1da837500122dc406a807f1331025607e803b118e011406e80bf02fa266c04a8af71312065a05fc0dd054e0a8c34d8b71037a115c5158af6812b16cc02280dd04f21b8c5258999133601fc57b81d9077202fc2ac80950d39346e07e83931516345e461830b89ca0c2c4644ca981fa32a402888c68167037401d89a719e501460228d190b6627140048d1701660e545f680509a33035405681049a2f00ec05980ad00113446635886c995303f41c98a8b0a120bc413c8c790dc627dc6634c6b902631ac6544b85910e0e1c5c24a518c3a20fc4ad8c1714a22822673c405076d2a2e06e8a8a85f31a8405a82f909a634444318ce69a2b22ec58688c280771b1406e8a8b1a26041401d8392832f09e436280dd0836323c00481971a1d21a64348ae0807700ec5b84d138d8a037408280771331344635084d305f2218c3874d0f8dc61a8434e495f8d46257a470c6c50d3609e422b88bb09ba23822cbc3550b2d03f607e88ce9a1b220437a4d0b834a21540e84945928a232a0bec14d02fa0cf216ac2d51145342601c87f104a206a42f1c1bd03a103f607e88c480a30dd402885e304b22bda683c7590f5e06da654c95b195134162c888809a0720bc43b4d01905e257267cc6cb1165337654d834312d103f607e88bc9953204c41f84450ce619dc38f8ca90aed15c64ee8571065e019a39bccf9119222fc4618599070e1b1c39b844a91c71664677457182ce057467e450991c6232207ec50901fa11bc46040fd8a12)))) (q (q (ReplayFast.packedGroup 6 0x26c613d8ba69307163c58449478d422dd2059c6af016524e635789e891c71ad4471492f8d6a2e1247bc6c311ed24762d38cb8921b164c49c48f18d6a23c22e1c6d90b8523d6358890c85571b0c15548e184f632b2394c6bf0e5117f62348a7886871ad41a140df84fa037a177c2ef0bf914a635a8528911b11bc5d048878d6a221a432c6e3196510ce3518432909f1a1465147938d4227523b4c6c515ad1d4635f888c83871b0c0e1417d87ba05f238ac5391385193e01f81d089df1c3c2f2830a89db0394033430981862aba17fc6c514710926207897d100e0e1c4098a910f25090630e85e10d9628045ec82ff10fe0924120883f12b62bec38e8181060e0c22217c82709dd0c2664681b685c70acc00d404b937e0e0a017c6650cce17dc32040178096068401780171621044e2da8259059a06f40e940df81be044c04c42cd8b6a096460880668037006c48e418387d22b3a00dc2cd154a226400d81c1030622fc2d6804503ae0b8c18480dd13610c2602289e285c7266c667418383820b8c3a8839703821b0c55288c30722103c2ea88c706b6167c363886d10de24c44c8897d125e256c38e81830c2e334c46542e3872e07043618aa508ce230c1c8840f0baa337c46388f511960d6c363886d10de24c44c8897d030619c436b854f1176179413c8c8f18b222ac06a8191109e00220c1c95b0e3a185c65b852d0f02153c2a980890bca060c0088000803722641668aa5119223843628395003622fc23880450c9e232c30e85950f3a2ae433886d710da21d441f88030aea06c417188ab048a021432888c707ca16cc1db42e3917610bc1968864810b09145cb401b91c21b14461840f11920a141668aa5084e0e5c2cc8387017e1b1c436886f1026256c4f487151262264455788cb06121c74311801b119a260c463835b14b210ac1e787688037232416685990d8e21b44ad88e10d8a230c1c387150e3a188c18489e91196204c557886f127602fc27684eb0cfe1a2c44c8285154a1bbc171808509621da41aa835b118e16c42b0801b0c063392470c899059a2a9447088bf08e2251c06e816302e6219467e8999037a25864878b70928f0114552847111920e5432788cb0f3a24be36b88bb18f22192470c8c911320b3455285990d8e21b4437895b1276251c49788c301ba238459482a8925f256c4098397154a109c207838713d21c5455788cb0e3a030c30b8793118e16c40b588a305c624ba4a3c5990d8e21b44ad8813072e22641668aa5084e119c461840f070e27a438a8aaf11961c7406186170f26231c2d88a4b125f23343a38b4112c224bc55389470cb9292e552889908ce230c2cc86c710da0e1c38a886f12760b8c0b588a293c727ec43249b1808a07042d681d70d8632dc34c82a5045221924c1c6890cfe1a2c3a385b10bfe2e6c4b047158ce220fc38a8c6a92c31a7c3a385b10bfe24bc2b0494787fa0dfa3c9c83f0a5e247c53887808ed313b4275840f10362b3c3c9806d17821da43f3401b884e0e5c1c9835506ae159c40d801b034e1e4c0048083019d21ae53188788f3b276c5778ab88e2b1c542b9464f8b6a260a171c2e3128d14a62078c888607128437a42cd860e22e41668303113110be15180d51176213c5b781a900110c0e18188bb060209e45258ba5054a1b0c1ca82a301b2035406186890cfe230c1a28aa51192233421788bf08e201144d8886d10de21d4409899110062cfc38c879d033a21ac1f285290a4e1004383864f119521ae1db83b10b660d544c088c68f3b011415180d916de07440ea88ab04b216342d988cb13c61932217c0bf0b320e1c38c86c70fc221b21a1c593085d0b3618382cd11710bfe30e858f12c10b36377830311760d0c1808aa5084e0d0444c827914962e0c5d882a505461a2436180d5072a006c004884f031a0b1c0b582fe8037067400d81a9035a0b34238829f0b1a16d443542cd919222ac45f88c7136a17bc3ce82cc976322645d2cb2915492e0e44c830306020d0c5528b29117609e415282a30d161b0c06a80d916de2e0c01c803f0012302c0334b8383a2075412c858d10d72324455886b11952dbe15180d901aa22ec427885519a20022594c1bd10c92b4e5be83c30dd62b4a573c6c712aa221a435c5e910d50086010837e954b1c4c1a08aa495af108c0718456927b2b9c1f08ad7046224f2552c2b300762262545c2210ae920063be880094fb104c3c048e5968e23945554a658092049a2fec5fd03ce083a515c60f0e1d284e36a84e10e3d27de05b896493d3187441f895b17612636419854e92d71a8420e8ba4929b12fc5874937923a22f2433c59d0bca0fbc43348db8b22299201dc8bd055e00ea46bc93f0cf921a61228a5d12d60d1a310c1ab0c4100ee01d88b890b302bc49b47cb89ca2fe2313c54104fe343a1f6c8730c4e0ef442c83ed0ecd1e4625f83768e6f0dd42b540b38c3a02ca2b8c78b178514265e68bab0e390346207841301a10b5e403842a854317dc1e2429f931a009c1da41978d1e31c20bec021070104e64068671193504ce1ad898081fb313c013843c807700ec46740ab93d2245a042c40f0b320e1c363886d10de204c4988449088a10b42158145010a004c5e080ab0f221e4a059c83f12b615d43388b20807700ec46240959902111a01dc03b117901463638aef1641) (q (ReplayFast.packedGroup 6 0x2ad456249a188de2682488c74915192326528839317e9056e32189110dba1aec0ad433b88de23220adc62f0b561cc4397865f1986056c19a822915660cea073c14b01cd0b2618f82c8998f0c8c6654cc585da29fa65fc9951995321634f8c84997303641514bc5837a332a49cc83f0c3a16541c38bc5127132ae1c386b5155e315c52c4b51902620fc5a84ca794fe05841314c1982d203c2245c48b078913a62748514965311842294a6d8b6a10145944939870e166430e88f10186329c49c48398c660ca439a459d8cea19ec5364139894e16741ad85e1027219cc33b88388adb15b46554a238ada30620ccc56d033117362b685cc9193288c4644bb19762232229cc5391191316662c88c897b32f644644b0b8ada2c2a5bacb7511912e6e5cd88c896132c24464402f8ada00ba632cc6511912fae5f588c88bab175446447158e2a2322313c6271191239647288c89897312c464494f929e232252fca5f1191303660688c885570aac46448e191c2232248ac56d1229255e4ab88c8912b225446447fb8ff62322492c925119129362b68a4c921315b44844cb7999e232247bc8f71191070e0e188c88bfb17f446449e393c623224f4c9e91191247648e88c8993f32dc4644c7b993e2322580cb011191311e63d88c880a7014c46449ef93de232261fc56d187d2f8662388c8973f15b45cf4af995f2232258bcbe111912aae55588c8937b26f44644aa3962e232250eca1d119127b64f688c8946f2a8c46445658aca232250cca19119128d651a88c893cf28dc46449b7936e23220e2c1c5119106fe0df88c88aff15fc46441bb837623221c7c38f119118c631888c88c7318e446446358c6a2322315c62b119115ee2bd88c88c6f18dc46445418a8223220e0c1c111911aee35d88c88d831b0446445ab8b5623222d3c5a7119116b62d688c88d871b0c46445a58b4a23222d4c5a9119125062b689408c7b15b431e41c78ada071a2c5c58b119116162c288c88b07160c46445878b0e23222c0c581119118ee2b6863a923315b448c49138ada244a317c62f119115f62be88c88a8715b42a1453f8a7e23221cac56d072919062b686408b6f15b42db43938ada0e4a2d1c5a3119104e61ad84a713ce04e4215497d84d216c433344a1894225f265ac58d06aa0e042a785ad0a5e2322659c7050cc532b63688c86995708dc32049eb85ea1b8c4f58cca99530c6c13c82c6994b129c4d94ca391062ed2305c1ab0c15326e66580fb13450bc623782f0965f0bd45974c7181ba335a13fc27f063631c45184865863e019c08a88649833101403185b50cca30645c14c298d7e05c46658c2913a9309e1768c26987700e461d4b9983722e6264ac0d519ad324620d84630875323639d89ba92e71b5c4b94c8785b6321a1f6c7190c36145428b849d07d926964d28a56990301a41fb4c73895214625fcc80b17f119be189866e8c9f09ec0dc864f13a931c60dc80f094931d24384436780260d9a29cc5391491294602284630d8a03744d38a5102091cde2d987368f1f1b5c0ef878e98d706b46374c598b561fec5f54c398846035c22c4a7f86a605c418f49f78cfe29fa4d0c9f70b6628844d04c338d56230a616cc6d1131304645e8c0b8566226204ac6b11026256c04a4b4d8dae2d32604c5af14652fe64168950907320e437846cd8d9a176c37847ff8fb21ffa539c931127629ca5f2c4050cc9288e29c8a23108a28840d38c769623139422549f98d7e2c4218ec6810d0e0c744fc414186260af40a0871e97bf0bb46704a918df212ac3f946198c322a423b8c3010ee12f6e35f82a515422aca10fc3110576087c38e4bd98b561aec65249838dc61c2a222c5e5130503362238445019a26ba4edc83f12b6306c5de89db164206c41c2830109ba31ca5e1c4af1a192f060dc8d0a81d703ac0824bb1837e331245acc0117be22d25d4c6c712521bd437c86d117b52e9e0a580e88ab3156434e445b88b62ae201dc173199600ea1f9c6ab070e16642bb43e987d20fcc284485790ae18a25d2c6950e712e865d088be95e309f45784ba18bc2314a2b0c3770ac12e6e0e08cb49733069c0e94b9791560b7c451403786aa00dc0d4802886170c2c4664b8d814a30225c2c3b914060ec25c1c405148501de4cd807703ad2dd635f8067156618e43984b6f829a0cea594c04307652c4619882a4961326fc3048be495f716542ba45cd8b9a08c431e497d882210b22f9c97d171a14a2258c4b10be51b3e35f87f48be717cc37c43038d9e0c0a56bc27503ba27f21eec19d130100861ee8020954f2e642b1401b80362302552c59f0d8d254e2da866480371a9c00d436b886e0dac1e2466f8dae042c274866f08491bae22e8953092d177e2f985df0fed1806375884a8ac318042b04a918a6a15ca53cc7190ae929c629d8ba894c705f41c083db042127de1b885b3135627dc5b64a4b8b6a09640c54a3f816e32aa51cc37d016e10e23afc0270011173e3af8cec8483011401c8c4e81a71abc120408d827e023406941998b9e06642a142e38d4e0b8a277c5d309dd270e0c080008e2b169c38a40a3881e270a00bc0a3002d27a63618ccc91ef1a8c47b49e38d8632e248ec6c31239243635a890c8b8717642e149d58d7e32fa470c6c311c117f62d685fc8f271b743c949c38cda28fa00bc35f002d) (ReplayFast.packedGroup 6 0x35261588899055e22f435684e51536225c41781691286228a6a3c1691145350e46388c111320cec0a088bf1a8616844654d458e9230fa6a1c5ff0e1d35063a58b4502ca264c1a94d3f84d22d143a6835290471d8441149798e9a25e2493c1c1124d34f62cf8d0c98330c6c60c8a30958316cc4d549ff8d8a2ad45608c7c8c8b0e1c297835b10da21bc43b8813107e26443f68529155e221c2b98a5900da0e840a2822313fe191442b4bdd81ba00ec4cc4b658076019a4e5c1bf13951d962f885dd16c912ce2cf835b0a9e2f742aa8b530cee14cc00880a108561d9425184b30fed34ee25a84309a7316ac0e08b169a6f088c42b44299262264421584310822104c054842916cb067c49640df926226445b240ad815a059c06f80669a6b1a84263870696eb1aec5ba80670d2a0714152494f923a03544a74d318b3234c2511c26b144534ce16d892a9a63137447f84f69a5f132c3834d2d89ca02fa695c1a106be154a694c10d021e24b2521c2611485348610a820f00e6271a4edc6c513b534761df83c30c2133fe232852a99a705940bb80668e372bbc38d4c3f82822d1a594c6050541219617685f717a21c2426b868703d62192590c4070cc52a362da8d1c8e4b199c39286608fb30ba41a9831f82ee0c7a3bac6c315191bee2f5881a8d9312f426583c48d2310042d4874d02ee059467f4495883a12ec42243e9821a027409443d98d76334a1e9c6c108362ca21bdc7d90fe500d63ba803486ef185c2c04141828222f45278377150905064ec83d9092a1a4434f814106da2ee20a0ca4f0d4e1bec1e9837b035a069c00482f505a20f1c37186c90d121a7c45d88ab119622fc2d086c710da21d43df895b07d222e41878141187e169a1f4c95b119622fc5808c3f12720c0457888c28283232c5958271061e239c4b98141187e0af42418bcd07d2091c4f643d3892a1a442d8826907a62f8a580c5d50382296c1c84a8d8382255a1ecca4f0d4e0dec0d681a700121b8c36486890d2a22ec1ec858d0b4e16cc2d886c7151a21b21ecc6e3117612546908a4f0d4e1b7436486890d222f8c1aa83d906da1c3445f8749119616841f786c710da21dc4ad87ed07420e145808c3f128a2c8418784dd158622e2690c74b1a412d160bb8ab486f71b8434f8691161e158c2d386e10dbe0f1434f8691161e15a41b68a4f0d4e158c2c686c710da0dec37188bb0d921a2434a85b1151b256c45f88cb187e0c0418788b90fea0a9c49c800901c6230a2e7c6890d2a2a3209fc13f0b9d2a1617188c092ff005444c43778dbe1b841bb869112fe2c3c5f140bb824602ea4bfc6df0dc20ddc348869f12fe2c3c2b4497f835a069c0e58b45150a25fa5a2c6df12661b7c37083770d121a4c34a869f087e002444c808f055231b24bfc6df0dc20ddc349869f12fe10fa24ac6df0dc22d12249c493092a1a72693c26906a5187e30f823f0ca1202625388090d8d123e243848f086d34961fe84c50a552ca61c78b289a4701fc2954d2189961c324a3c4c70a5610042ff8655128e1a343974d1d8802199a68dca25087a14142364d1989ee1cba1b5c36b1a2f131c3854cff80ce282c318866484931ad412440bf8d5e02fa49cc6af1271033635c80cc99b7163c41a421f8dae087a0a0c6d7028115861df856096231ad464446b18d622c425a6c5b519fd28fe2348cda92e71acc5a648e78d6625ca1b5c46b06d520e63a188388077018c01d48c58b62239a3a7c46f147d1436286874e88e7143423944798a1a11e223ac50d08e905ee286817a89af143426b44778a1a11da3a9c50d0ea5102628684088817143420545078a1a141a282c50d0a09136628684d88a5714ac462417382e623120bbc1771189058e0b188c482cb059446244f389e6231225ec4bd118912ee25d88c48a4b1494462445f88be2312233c4671189119623288c488e311c446245278a4e2312291c5231189101e20388c48a431484462440388062312200c4011189147e28f88c48a3b147446244f989f2231227dc4fb118913d627a88c489ef13dc46243fd87fa2312262c4c51189132e26588c48e831d0446244c9899223120b5c16b1189133626688c48a37146c462474d8e9a2312236c46d1189131e26388c48e8f1d1c462473d8e7a23123a2c745118905be0b788c48e971d2c462446b88d6231250fc62b143d0cee2d6833a9a2b0bb43a4826914fd0dae34986df0dc20daa687c6c1071e161a681c7ed10ee1b1a680c86d157105d60ba88c499ff09a454a4a9198022a4267cc3e70956146267bc7190a29329e1748ca692cb0dc4237896497ab19fc5ea4a45999606f452289a297671b041c78bb299e708d40e34c878b6a304a634c27d18d1249e36183788fff15040dd8bd887ef0f241b287ff07ed19a63348671124e1b1a494c6d1190e24a45684a3d8b6628f2569cad3195133b62d6804513d130966128aa497372e6c4928045072133ae0e0826915422ad462c4ce9844a18a2670c3d907aa0ee25b6c53d00112bb6576806688671a8c1b88b6d086610fa66fc3cd0d3933760b08a0a99b70e3c61c4cd38c5e1cba435c24510d61b1a663c461136d309e6638c5894531b8c1768c271462095c514436b8d4224cc1b5453f8dbe14fc31585d099a309a43314ccf906a2602666c5f91429330e2d5874904d217dc315865e951b))) (q (ReplayFast.packedGroup 6 0x18ec1e181511122245c48388df0dae33bc5b348918d52333a40ec1cf0cd21fec63885b50b6620140e588fb120223f40ba8669033a073c54c886d10de256c4c88a071846179448188b113d6069417a88d90012283406a890519060a8a402c395004e2304237874f02ea05c41d883d508151fee33481cf117e1fec64a881d035a16dc66b8c2901ba241440288fa903b19a40e581cf0012063c0d382ff0b6e23ec6148905100b34b40ba47fb992a1fec402881d001120c635f832718522b942828174903b073c33481a70b6e30a44674805839e0e4c5fa88bf118605d469681ce8ff7073c1c98bf5117e19a40d685b7185205d44618d2d119d1fe61ac85f116251f5e5a88d370fc11b5636a846c8f970e1c5578c5702651dd633481c9007e2ad41514721919616c446346d58d8e2bbc58240b389ca02ca358c3870b321aa45a88aba8d5b20fc356890b1836241a356c4e50166232a33ec4870a0919a612b8a448c8f12d453942ab804a2dc20e7c2ab148a0aac323803f039e1fec50e464782e21b0c50e8ab50d321a1c34d827d04f632dc3af80d901ba019c5d88cb701ba030c4f4858d0556309c676817501ea326c21e88cb189a1b1c4368877102620bc46788ad11e62edc47d45bd8baa253c3ba891d112a2fac1c8803f046e13b2219c5b3086516960b9851182c6019a178c04514a20bc41ca894e87db07dc17d439d8d42345a19dc67f066b1cbc3998ab3066a08dc5b74315848608f43b1428d8a8206ec687428b88da131c4a4415d8876218433f858a81d721b440986b0818303040758315062e110c35688cd0d96057445f828b128a232c2d086c710da21dc4ad882f07da2d9a145c15d117e110c1c880c1119a1b2c0758307117a0c3c45d84e50d5a0a2c14682b1113209a419d88c7073a05a466588a3095e2f2c17288ab0c0606ac0f1820e873b1b2c27282d105d6228c2578a81178621fc4448813105e112c1ce851086771b2c2728aa5125e21b42d5895b0c8e2d9a0aec0c1119a1b2c0758307117a0c3c45d84e50e261ab42d288c10676231c1588899008a16f446585b502d2332c45189cb128616440ae45bd8c8628bc28682d114fe095e12b8cca8b4b1b2c2728c1d094e20a428a433b8a8a0e5c06088cd0d9603ac27286ad084e16f41e685a5067627cc24c85d30de20a34158887f0ade204c5ce45bd88860e54158856e86770cec144c2b1113103ee4658b41149103060758307117a03ac1808307061e0ac40608669113a226c45082ed03d5030635680fb0d8e21dc417828901d60c5418b84e50e420302143c1bb001107ae3a48d2681f713940758307061e0a2415886ad051a1f2c41486d5100e0a1c18a8317117a22ec0f58b3b0ece0bb42d0859b0fae26bc45f86b1102e201444987f9081e2cd45d5867d16ce16f457e80fa8ff3231c1e686ef061616344608d43129a27ca3e5c4e510262cfc22588bb070a07ac2d0859b0add1c861fa85168dab22ec28b83f503d503360d68a3c81831394436881310ee20bc4ad8c41135e033454e80c107962f32144c2b105110d9e3a48a32851303ac187830705120a460f588ba851303ac2728ab90b2a21b404a8291016507ae44c8367117903ae07586cb03d62332075c289088603ac1ca82b10d5a277c44988e312b21b1c2c8856f9182226445f82f1118d0a2635681eb119a1b2c60e8abb081e03ac27286ad13be224444b8805167e23d4144856f0ff107ae07582b1055e226445e81eb10da256c61b8a090cd322ec1b3cd15119507ae35682850d8e2ae42c685990b22232c5a088bf020709a45a687490cbe01140c58cf281d70ac415786ad01d6109c44c88bd06ce23340f588bf020621b43638aa50b42231c18588cb02821d24472410383d622fc35682af056203ac44c8367119a22f44ad8c371176345446585a102061b1a0f5c2af056203ac44c88bd09ca16b40f5881312b623d439083850c8f185c2c28547837e332a0f5c6ad055e0ac4075889906ce233445e81eb0dae22ec68a88cb0da61b541cb84e5105221b459a86c710361f741c58baf102e224c39086470a2d07ae15888990d5a0abc07588bd081e13944ef8c1d1122225c403882910da20143638b3f11ea0a243fc81eb0952351a1b3c40f09ca1b2c54d84a7183a225c56588071052201445f842b0a2223d402285ad11b907ae2078acb197603ee216842b0a22151c1e4836681d703ac15882af09ca1ab44608899117a1a8435188cd118e2a6c44989591532232c51b8cca81d71ab415782b1050a230444c88bd01f603ac45f81030d8e2a942c685a1118e232c1e68a2104d200240dd81a71469040e15788bd05622264272886d10ee256c4178c37188622ec4668d15176a232a075c4430b5a011423780eb016e00240dd85410e2207545a689a11156067446588c7153217942cd886d0cd22e1a07dc2af117a0ac444c86ad09ca107c0578d49119a03ec17688bb186e225c449882f12b2040c45f846f183e10ea081c6c702062a942d088c71a8a232a07dcd49119a0ac444c82af117a1ab4272816901f5040e24c84cf097e040c1e28cc31195040e2d0815d0f9503ee057841f0006332c0b08257037e03ec0f5843b087e1c3c237810310620e042d381d683d7126426784bf12ea0f1436b88bb050207aa07dc0af083e1a5437086e313b2047c40e80fb0131) (q (ReplayFast.packedGroup 6 0x4fe254840f194a04fc22088b31112004c05084df105e2ccc496408380ee054c55981f1006e230425481c1037a06c4041413f96ba3292041c0ad1182103c559803f06721ad422183950602020c45f80cf027e21e443788770fa224c44178347085614641aa83e514da0ecc465858d0c9104fe3638ab90b1a164446588c714da0b342028259031d033e420883f126221b42158ab906aa29b446540838d6a0fcc2cc8d10806f01dc0dc8153156607c401f80690ea222ec0e081b1060202b407682850106002400580b7020a01cc23788bf070e2c9435881cf0f9a0d1c113810b021a04fc06785370f2e1e541f98779062a211c01988ab0fda00dc1d14227839e1f0435a81f31a220fca0f9c6790ce20af20e7c6b517e5020e03b8153156607c4091803f00d21d4445d8339015a070435a8295053a06f40d88301015603b41428083015e25ec5fb8107023e22fc2468491164a1ac40e784e7019e1e5c1658bf30f9a1f041a38217057219d415f41cf97ee22fc1c383bf015e1c4c0f98227105a250c4668a250e762e040e742278d6a205c4218c890cee0fca0f9c6e70786232c31e8bb50e5e20b43a987e90b2e28920a9c0ad00ee070435a81bd03e501de056844301da01dc0a98065065a0cdc45d82f9119e2c34213889312b2089c0048c0d072a238c45f856f008a292c54c88ca844f02b463486c311c622fc0228bf682a701dc113800904fa31a435286bf05f202bc4bd815316c9089e4d386a50d7e07ce11380ab029a0cf206ec0ad08860b5445188bb14be1d44197890916c901de01c807701ba07cc0d481690fe2019c16a832f117507ce16988f9172d037603181910fe22e5a03bc0ad01ba1afc3a88ab306720aa434c86870d2a1a6c0c888ab121e0c0422186ab00ee11cc55080cd1196231c0b3c59b10d501de3558005032222ac487803900060c04221846f016e22fc4cd807703a216340d6875f118e10fc43586c7093219f4465886d17522f6441f88cd070e14bc2b9873b172103764878039060202b42218c4d05f2233c4cd814d0076075c033858d065a1b5445d40ad81da230c11c816708c6006c46788c301ba1b140b3846903e60e4c0e089a714b600244f185ab015a08e414c830108ce118c46588bf11822acc19b81910fe2228c45584a910d10be6460825185c6233a0f9c1f30fe209420f9c8c302ce118c14c823901da0cdc0f942519186059c23188c11146230c0b38469117e119c254823911860b8c06e86c504a2117414c88cf0e5a0be40e0858b0d320bfa17cc6a91a610946461816708c61a6c21186c501ba269c00482ff037a1fc40e0840d08d2119c14c8301047202b435488bf164a1b1c43c886f10ee1f44498882f068e08ec46088a309522974215835b118e1c8461d416791861b1406e89a70abe059c61c800882cf157c461855905fe070446486c501ba266403f81671a2603fc14c899b08ce269c1c9800908462b1c35482f917ba163439487270e5a094433289128abf230c2ac82ff0382344c07f81b10532266c01181d90b1a157c56f838507262bdc35486c710da20fc2bb852f118d157e14c899b1186156468980ff004607642c682ff0382232436280dd1332059c23382f989ba1aa417c45598532230c06e829512c1119e46186c501ba119c5b881731331119e461846705321b1406e890f02e60a544cc429991861b1406e8c670d360a64233845709f205cc67e42999186037465b82a3037a06c4633855f0a5e1aa42c886c710da21dc41f882f0aee0e1414c84dd0ab2173a2f1c7f11145173e46180dd196e2324460455f8abe230c63386870d322dc406688c68abf230c06e8cb70d52232415181bd18ce0e4c59286c7053221dc26e882f118215663f88cf4856b0e145eb42518b6607641dc855f0ab102b60568239815622f2113c32f16c902b636280dd134e089c15a82d505a602b46848008844f22ec36280dd01da1d4464781c1119207ce00d88ce83e3059c45141cf80060e045fb8382839b2ae45498866831f1574392408195ee020458d418d837209ec63c81e90d1619fc346819b034e0902056c27d05fe108c0de80ac822f09f44ee811700ce0264197868d054d045e08b8b2282d309442f1415784f6193c13589d482a300e456440f984f606e40d38af31732089c12c826101b2055c151867f065e29c40f840ab815603e43ba40ab98e2063466b80d50cd202ac0d680088157326c0a88175178a073c334819d02d22d3461480aa82d3326c0b885cf02d2332c3348cd701aa06343af815102ea073c1ca8bc5039a264c0eb858d0d5216dc1d883e508160efc1e08009023a06a40c788310e7e1b1c43b882f0a3212a425388a6831f0c8c354863b0d8e08e443b81f3105e09e4164851905a20bb425486ce831b05d464d81cf072a2f140e6899303ae05442138669000a06340c781a70ff616d4665817106462b6411c863b07820e0c20583b08ff72f140e6899303ae19a40d381cf0b6e30a40a8817519360674055c8c3117e34b405546cf914a22a44b488a682a3054465f41cd864a32e20a8c1cf0cd21fec63885b5072a201440e846f17ee05441d8817502e22ad4205800907aa27dc3fa415197ee16cc2da8669039607342c683550ebe2dc40c6817502a20c9c367415197ee31c40e786a90cd206740b88ccb0b9e2ad44d182390c2e) (ReplayFast.packedGroup 6 0x1fe3a785b702b901de34d868d158901d601b8075007206b403b88c108da02dc5088a3901ba107442784c5099205cc1e285fb00b501de0408075007200dc03f816300ed01fe23680b7020901de01b88c105c6233c0b98ab319f901d62a2807701aa036403a88cb0e42033a03ac075015a110c17188c105e20e4445f807f0ba901de03a8545015a110c076891d072a01dc171856f00ff24e4680407780ea01dc2a2803711961c8407c800904fa2a1423686a3015e107c4bd843b022e05ac0b184bb023d01de01b817280eb00dc46780770372002413e807480ef00dc46786bf18d2002413d807582e6275201bc0ad088600dc06180d501b201dc03f82f1072222fc2ea86b1036203ac2d88945119e01d4004827b034e275403e864e80eb02b42218039016e0df40d680dd03a201d403389d5045604fc2c440eb815a110c1c885d5019e251446780eb001200e451640eb84f6069c03c89d4819f096407c8c3b001101fe056803701b2030c463807f119e054c033803f02ae033c36181c1124a075c4658c4b15320e140754157815a01fc46784e50d5600dc061858d0d8e21b4409895b088e2c3433988bb16ce1c7c13c830102ad054e056807f119e139446386ab006e036406a80c302a61634363886d1026256c2238b0d0ce622ec5b38279065a055e5f58d2d0c3a347c45f4153815a110c041804500720e4445f80091a5a070a041c1bd015a110c4fd81d503ae067411d825910aa08a446588ab088a1b0c64f869917d501fe03b803701b2035405684430d7e01fc0418067156627540de87f50d0e1a6c0048039016e2f244fd843f027f19f407f408380fe1afc46380ad006e0364221803f019e07045cd89bd0106232c0ce88ab1532166c2f2886f10ea26444018551010a14b430b8582819f00fc46380ad0d5601dc01b80d508860e542c886c710da21d441f8803019e22fc44381b10106075c455826b10ce232a067c03f08de283c1db80090372326203fc8c7015a1aac03b803701aa110c2c68a030d8e21bc4c880cf0b5a01fc35f8ab313aa1fd4343869b111a002203fc46f008a01f403f83b106aa0dcc4c08009033a193a067c0ad0d561634363886f132221b441f88130e26231c01b80d90186110c45f80cf11962e6c12c8887070e06c43f0844b0c2e137427380ff00d200fc3eb81d10b76067450340ff8d7e2acc5d289d4819f22fc05686ab0b1a1b1c43a88030d7e231c01b80d90886190c43385b711560704041806713aa1a645d8408381b2035401f81911782002203bc8c1006e0354076801b00ee020c14d80cf01fe2612041c07700c603b401b88c1015a020400d88cf118e1aac061808301aa02ac3fa8009027e232c54c859b10da21d4409883f10061c8c26e85cb0ea61b7439c8617010a22ac0c881b1182e070209fc07700c603b401b88c1015a020400d88cf118e1aac06c844317360e542c886c70c8a22fc087ca6d004e0b32067c8ab119e00dc0568081118e1aac06c844306020a5c19882d3019e232c5ed8b9b117e164c3228aa481ff01dc01f80ed006e230405680810036233c46386ab0186020c06c827b0fea2f044fc830111560b4c06788cb17b61ffc0ab88bf033a1f2a067c6ab02cd01de07680371182020400d88cf0106036406a8067156606f43fa80770011020606c80d5018602b422180cf008a16cc4a789c5072a00240d68081139a0752067c6ab08860e4445f85d50b322672041c8c10d7e094203bc0ad0d5600e4460840f006e030c22180ed0036231c46786bf15b231e434c826f0d2a22ec5d885910a5e1b1c436887510261e0440187230da2137446687330e721cec30b822b119602140e8803b835222aa01bc037054606f42f180ad006e32dc35a8443054606c44cf80771182103c041803f01fe00ec082807d0d7e0a9c34a827d00122304254839508e6033c57b88c70b2214bc363857510ee185c417873909ba257207fc09b010600fc03b88c1095202b42078037196e1ad4221839513722e4c405893109ca20b443788cf0a321b1c35f83e50b1a2c9415382ab0765020e041809b006e33f403b88c10952048c0568443196e0e5415181bd036204040a780ff05f21afc4ea86990d0e1a5413e82ab0e722afc08788bf0686231c2b385690b622c2a087c8c107620f9445b89b8810700dc67e8077015a32dc35a82a30362267c221814f05f21afc4ea86990d0e1a5413e87390012185c01c810508e6033446385910a5e34442ba4077815a00dc65b86b5133e01dc004827d015e25ec15386bf0076052467e4077815a00dc65b86b5054606c401c80b7020a11bc45f8599039e20b403b86bf054e1a540418cfd00e6037457388c681bb0df40d6802881071afc2cc80ad070e1ad40a787390c2e34442bc4077815a248465b86b5119e00ec2728aff19fa0f2c62f86250c4604f44b7403780ee06f401b85e30246037201bc07703820c0405681530ea22acc45d806903e200dc460840f0952020c33c86710a6e14d4087842b100e204440587bf0fa21e8c41681f305760d1c49085190216043410b876310e6093c3ad80a90eb9043e33885370a6a04fc466852f118e14b418583550c1622ac254810f06ae0f2445f8519177220b402a8b40821f14d40c787cf0f860d1c0f9823d021e042c4b7418f8952103c49f882f085a248405480a114ed))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c436883f00be0b7c43c87d1068e089415781fd06b221dc417886f13221edc0e68a070bba021c40d87af10a20bc40c28205009225bc5e7814719d2145c1cc857286070c0c28c42e189c22e8a02fc05f03ff0abc0ff41878d52167c3638877105e0c141dd852f10da20fc18a87b105c2215c38c8717060e145428b847f07321e0448f8187023d0b86354859f0d8e21dc417886d107e14bc27182e10a2a145c240847f07321e040c3891e862b214c58a8628860b31841f8830388fa145a170c147060a145c1cc811e84e71d9c65041ff85660be202fc52f0b3e1aa4363886d107e21bc49d899110260e1c54e805f0bde0abc1708a071522067c3d8811e80bf1aa42cf86c710de26440e6886d1026256c43b882f0a5e20fc0fe835b06b20e1c2b98a9d110e088c0ff85dd140e067c1af83030fb61d6425c841718c2070c139805e8607088c3d782af036d07fe40d876110a2208431484b919ee28ea0fcc1ff03f2281a17fc6a90d8e21b441f8813028b0abc02fc6a9070e15cc111811f1a0e1ecc20b805f0892051464442fb893610aa17cc8b9015a2262112c22515150bc611081b683fb1aa42cf86c710de264429785530a9e08040fe82af10f21f441a3830110da20fc43b87ed0342067c159812b070e0bc2043c49f010d0bc6159829991720a6444c412b823e33543bd87b2810f1aa42cf86c710ee20bc630886d107e21bc4c888790f46073416f85190a2a17c42ee852f0b3e1aa417183990aa60684101812b025e120c043876485c714bc48f85730446220c314885710a2138c40d42d58be217742cf835b08510b4e35f86bd11a50b2e16c86d7084a2b5c69442b98822128c215412d86b610c4408880d0f4624d40998a590342067c2f882031a5204b2155ccc108110aa61238a04853b069c07f429b818222e2037c61d07121f8c3ef829b13e2193403783eb0ece0c5c5d6429b8bb217ac10d8ba30fe50a5e2f5864a85170a2c46042958dbe3212145c8bd05ee05bc3c9828b119e232c00a889901562794146c8b90182230a128c43f04a210e2145c6a109a61d244eb425f837e0742128c41b08ed07c635081f0849f264c54a4245837e2a5211cc17713a5089e138830f0dae0af458e88e6842f12bc28c41f18e960daa0aac49102aa14120f0c643115e16d432f41d58836117c21d41cf88d612520e1c5bf16c506be36686f10bda1fda0cdc5d30ab6155c1bb864a8323167c3638acd10dd063e1398a7c81f3050407c41678e9a059c1a9418d8296019a0b3c1651415058e654827915d208b460c4039838216b401c415d8e9a2a320abc6c30382225415241539072334a09fc1b110e2070208fc5730aee088c0db41178b5a0a3207fc53d158103e634f8cde81971ae4409883f16a22a742bb80cb14ed03de25f8a1a81d7103c2728aa2805f1d2401740dd877211841ca40d9956a0d3451140d58d361a3420f841b174e0a9a069c2f50a1d033e64e8caf0875021613c82e906f2020e078881e81030a8c5d381770296000c00381af03a2044c023407f86a605bc17e40778f362a0203ac02709b5016e1548c4912d900e61928ab513262a7a01bc261190d00a61c8858a803700dc0b9805b00ea03b4014801b119e1afc463803713aa2acc34a827d04f61cc439980090c2e13ec01c806716ea06f4319822b12320744465819d035201dc455405b80ea03b4014801b119e23044638037015a1d0439e88cb119a1aac2cd85e10d8e21bc4c8893b00b601fc4ea82791176338c495407f8bc202b4221803f04be01fc61e854f033a14bc0e081d080ff00fc1aa835b117e11c42018b8480b701d401480ad01da006c46780370d56231c3a088cb0b3623043638875100621bc49d89910e7a23342f088ab19ca22d41228cad0de60c0c2588653117619c440d82790a9e1ff44ea835b190100a601480f500b501de2f28c2110ba021202dc077005202dc0578009037209ec05a803700ea231c055817313320a8c60689d502c6271c4cd868b0d121a9446780671782066c0eb89dd11562e5c0ce805b05f623341ce8747119609142224077805202dc057800904f605fc03a88c7015a110c142802b008a00fc07b88bf13aa303462688cf0a5e164c1c38aa5017e21b443b84eb107e1fb448f8573074618943118359036e1ed43fb4029806e00a401f8511005200e4022803708da01d40de816b00ee01fc004841f18d219fc120407f80ca21540de827b034a07840cd8a6316d501de4558029007201fc46780ad0886313402288bf00ea231c01b8b9700ee3094466407f837a1afc56c8c69180d01de01c804508da02ac35084c70516218c0048439031a0e0417d83db0e1d00a601b846d00ea231c0568443015604145f680d502d605cc03381bd0052002413d8bc113aa22ac5cb8c4d119e020c02d88cd0d42131c4318439087621841aa868d00ee31e44d8823705f6067464f86591302336c465405b984a22fc2da85ad01a6232a014c03708da2fb40b98067037a05ac08280d500ea231c0568443000a00a40ce875f03522f545b5843911562e5c63c8499098e131425d88bb119a0f1436885ef0dee221441b8a070c6e327a014c03708da2fb40b98067037a05ac03a88c7015a110c0b481d503a222ac5cb8a0304b2266c3f7807700fe131c262851f119a016c07f8029189a233c1b98c25117d) (q (ReplayFast.packedGroup 6 0x106c66341ab84ba06aa08bc117147e00221a3c5b106cd05f605b8a11111a10f407e817d04290b5e31881bf12ad075e2d88c7f19a50736088879f0f05049e21b8c9d07020efc2858d2480db164c1ad852f070e0b5c0e68347079e1f9403681270741071e0e381d6897701845c18a6d021e30c225cc08b0f1112c634f8609099626ea216c4bd07890dce1b9846b098e10da1dec413014210b21b1cbf91371028e1b180a285af103c297835b039a0b5a182c3bd1155010e02188aa84cb0c1445541ab835622aa0fbc265115505460a888aa80ff07dc03f4085810a22aa0b4c169115500de01b88aa81a7034c455408183ee0202251c93d115512860fb8c44893f28ac4554495948622aa249cca71155122e42a88aa89071594455448197c222aa0c2c185115511fe46288aa88e71c544554467996222aa0f7c1f703dd112e0fb882488932a24455444783ee2df2131c2631155111644788aa888307dc554443995ba22aa214c711115510964e488aa882f07dc4c7425584aa22aa129c2531155079e0f388aa882b07dc30944038bf622aa1fcc1f70c29015e02b88aa83cb0794455425d84ba22aa0f6c1f703d9084610888aa8427084c45543f58c1a22aa1f9c60f1155083e10788aa842b085445542fd83ee0bf21edc6071155082e10588aa834b0694455426184c222aa1e5c6bd1a310f262cf835b15621b1a11bc2370c790ef60a0898a8777118c1dd41e383c622aa1ddc41b12923274004425784ae33121d1c1d103a601142db420d841a22aa1cdc6c1147e0e3c2d68117141e002213dc27d13fd010e362827b0fea06e44ff83250086342a1ccc4e10d4e23fa1b7c6a70c3a1654183424b8da62d2a068c41101a21e643fb41b58d461a5c446896480970dbc025406f8a5e1874359886d10ea20fc4ad8803177a06d4170838900de1f8c3ef87bb164e192c32683f50495058e0b1838c86f7167c363835b10de10a44c882d516a50de61f387f886ef2cbc455436b89ba2ed2028c59509ca1b5c02840f185da03c21b4cab506a50d7e01c8156868f14bc1a340f78d4203da06cc0d90071065e0cb89fe86af16c4553434794b20734419434580ce0964590434387fa0cf612c8662867311ac422432f8e8e2d1a07fc41b083e31dc1c88b8f01fd0cb630188aa843b194c10e864a863b19fc3408733063a22641598c6d064e22f218ec6810cfe1ccc00d88bd02e2274a18bc01b11790c5635488da80370acc44c82af003622e2183c71b0d8d0c162d88620835716cc0d58c1286070c3c13882db0d4e1b443c38d0d10fe22242cc85a10f7e256c41782bb14261c7410f81df19f20ef217acaab0d3e30fc3c881fc84cb099417a86071a420d4a17fc6cb09ca301217cc7090cfe2c5a177c1ab11550ba633283d700f7102464c806300f6071e0c581c685c70b9440742df8bd2193214cc8730c950a4629a85c284ff1a9c68289b484e70abc45e424388021d04295423d918e167c45f42298942208c598421984e20c3c4fe42058fb222aa0f8c2ed03e107fe56a88aa83fb050447241fb9602070462341cd8d6a0e1c409883f16d214a2063c6b5070e186410c8bd3018d070e13288aa836f2acc39941a9899e24420ccc2e9115502c605888a2830f08a4398418585d20c72051c52f06b60d8405141638fbe2c9a0a2ca0d119d03c66a08a0d015609e4514831b124e1b8c6548a3102c603c40c3814516fa0f041e185f914d214ec26b8185142a233c3a48944830f28a43a480ab063609e43718a3101e206c45068927149a244c6a08ca903321b1c43681850d5a233a0c2c0ab063609e43718a3101e206f4514816304fe31f43628aeb04ce2bc408e8ad300e61adc24981a90dfe08520a2cb2f04ba06ac06983e104f20c6c177848a82570a44466410986f60da202ec52f0d52167c02e883500bd017629786a90b3e017441a855280bb0e1c29786a90b3e067c02e810910321fac15782b3025501761c3805d0a5e167c4208847107e26443f6886d0a9e0e840368ab90be20acc093c3f910023352084c3870d52167c0848d0300d90426443859f0a5e067c0a240c7870e2c442258415018e25ba044c9d91a69021e22f894a80bf167c695405d8d52167c0e686c710da21bc43b883f132220bc0fe835900be017411e8243055e021c044810907760c0c1cc82e2821314bc2cf86a90ec61ec43b3882712de1774503819f036e221c2ba862309e10226297859f0d521b1c436883f0ec61ec41ac8877105e21bc4c885150a2e127c1cc896f023e17740cf8a06810f017c354859f0d8e21dc4178087093e2ce2043c6a90b3e1b1c15982af10da20fc29780870ae60e1c17c4087810e0e1c0ff4087839a1aa42cf86c710de07f41ac805d047a21e402f808905660abc16f835f13221e8c436895b107e204c48f81270bba281c0cf80870212341a093c81b10a218a451d82f881130d1402e4087833e07ec0db8d07024e1ebc044808b0386206a02ec05f05be1aa42cf86c710f21f440fe852f10da20fc43b882f039a0d1c112805d123e221c2ba83990736061c28b876d028e1c64139405d8b3e1aa429786c710da20fc02f82df10f21f441a38225055e07f41af835910ee20bc3db80870a9a067c0db87b10f6a01743b180490eda0c14103839b0fee17042b9405d86020acc02e82ff0531021e2cf86a90a5e) (ReplayFast.packedGroup 6 0x43e05581d680c30184087412f895204ba159c6a915f505ae36c816a855f168453741f78e9207da156c41105f5036619380d8810b0c6c0424035801a00d2155c6cb0e390a9e34f8b08851f17643c7428b8d4e2a5a0fec69f03f909de350837283531a840d4415d84d2057213ac5ab139509b61358b8284cb02ac63f425b865a099212ac14106ed09263618d3884871b0451f42398bee14fa119c1ad0e6d08be3628af0836b1a9c5338955154902be0da80ae83e71b1407284f908ad077e35084cf093d04be052812e83bb1a8c1e0856080d701ac62e41cd84c216ac0a841c58d46073c23583710b5e285c1e285610d2e01b20dbc4f7119d04a634a8a7a811b126c1cc4077843e073415e400f8d96129c37a8889105e1a9c43f895b09d22214405888b0f461efc5af8c35014a19ec1cf8129025e087c046800f00ed061e3b1896f0eb6077c13b8b1882f30aac32e416f84b60d4c31882330b0905ae2ee87a482632ad41a484070ccd041e202826c81bb03741d940918986228a044c4c111450206279809080db1a8c2628a26805f01b4017812711320c5c69f8c6c80db05dc18b402f80da049c44c8317005e2ad4636406d86a20c5a017c02f024e01b43a384bd062e111461f8cd3010201760938c2c805f0174017806d097a049c21086e109e6125c09888990b560e4c63681070111017618b802f024e334c44c8c7f18d900be03684bd0e8e100401784f319fd00be093889918da1004093806d0e8e12f418b8445187e017413485b51a7e33ac06c802f010306f40404167814a2302098c16f062d049e0ba8316820f0c5c1768166802f19e413b8275002e1d6a067c6d708f62b5c38f84dd0f92041c15e81f3057e09dc2a781df18b50226362845d1586039408d407d83ba077c496406d826201b4156817902622ca43a381271a6a1b8c263870d02d616941f6825480db05e403e899b1652049c263874701122a3c03680cf054a0a9c0e2818c82f31d1c594812701120ff406785ab0ccd049e098812681eb24c44c882d4819f01740988747019e30fc26380f4826b06843b240cf80ba04c43a380cf078217dc04480f4824f017407a40cf819e100402e8747078a18142da8b9e81eb054c46740cf80ba04c43a38393030e0f143648605151e1c340db88c10d4234d434980cf024e11b444c80f505660a2a07ac747072604c402e8187078a1b2454786050e1a06dc46086a11a6a1a4c06786e307fa0fb413086630c82018c0328178819f117c0ea8963026a03d406741798d4204c402e8747024e11b40bc41b782620174467842702a5061e02e88cf0e8e0f042fb808902a72a1445e41318e8e054c2dc85f70dbe0c7c0db88a3045e0b441768c7502ea2264661818702620c7c3a3818700ba233c46088bb117e231c05286d7025a1264036870718da19fc12488c302ee27fa117cd4102ea30b20dbc747099a0bdc5e841318bee0f0429d8130830f09a454641738a6217742a8415b814a12120a9cb4300ba1d1c1e284cb07fa2a3c13486670cc616ac2b68641046a05d444c806d054a31b2036c6870d2a1c1a02ec06d00ba13d4594405d82a60172036c05d0e8e056c0368cd282b708bc1fe842d00ba101c4e986dd0e8e32340db867f09f62bb2036c25b15c5017636e874700da017426583fd151e056c2d28c1080bb08bc02e83c482b718cc0c3866280bb01b402e86dd0e8e13d425e8d2306763232036c05d045e1b743a3860500361b241e284f5128e090c2958d2311d623a41f281b702e608e419a405d845e017427a8b431822056c02e84f71186017428d8c8d0dde0c2c3a386dd079e230402e847101da146c64684dd0c8622fc33f85f30a5220544c8806d002204ca02ec6dd0e8e01741f284070802148c0b982ad08da22fc0db88c104721cbc32a831d191908e63a386dd168e0f6433f872b13760abc2e9838709d614bc2c9835b162506de36e87330e6a19fc32a89ba82e71afc0db405d8dba01743a387330e6a05cc31985a5181505ce31986bf11a21694144405d917a01741598173113104c634f835680bb08bc36e874700ba23041ce83cf08da18140a6817902621f241e2405d845e1b2436e874707b208e4159889908e222fc5598b47066a266c3958663055e0f6c02e84e684732acc36e874707b2234411c88ef066a266c35e872b0cc623b42e982b1113211c44748cab051e243211cc22f0dba1d1c19784b1085908be3168747045e1cd411c87470c5a1b74117872f0d7e24da02ec35b00b908be3a3862d045d0abe3a386dd07960b4c39a82af047223b2169c4f509f61d1c16983c50c0a0d0a169c747045f1b7427d85f705a63234341867f0ba21cc4117834485a717dc3a384fb0a3a0cf2157c7470dba1cbc15782d2841b122c01d820c89d723bc273c2af11a9138e16d8ca489c3106c230895e80970ebc1db804b003901de3b9807685ab0b54259439f8952191c570882b10de19b428c86c7073e10c21baca6d00cd02d605a88a283f70dd42fe40af8d460dc44d080af083e2dfa08bc6c1022d02b62ea8391088602b40fd40ff8baa169c1e688f7144203fa26fc16f1145136e16e89b289930b7449541cb842a072c330419b86aa21d440188770fda27840cd431f8e9634d20b3c31f02cd10f635485ef0b22220469944378aa2153c0d0819f0ea90f3e39e8d3486cf))) (q (ReplayFast.packedGroup 6 0x147c1a883ca80ff0c5c69f820b04d20f7c017818d07f2157403f835f03822c0463d407f8b6234fc134874d005e0384292810f00fe05dc29383af04f227fc1ca418d833a0c5c69f82d10bea09242e9849902de1e1c4428837140e231a0b7c02f11990536055831681cf1a9c3658d0c81c32ad41918349080e11b433240cf860e0c9c1ec404b865e0c741e2401d803a1d240028345066a293c1e7832b14160ca4033822707da012c24383770e160e4434180ce80971d240028345066a293c1e7832b14160ca4033804b0299033e2d5858081271a8407582a0809718141ff8662803b001419a8749149e0d141a583ce800b001406785a90e92007450582270cca019c2d481bf0b0a0eac13a401d819e33ac0b08c2c800b001431880cf080a019c0a780e70c62033c002840500ce0fec31583c50dc219543a487070d0a052424b4005803a012c0b787030dfa181407382f705da033c2d48005012611bc5f44093819e33ac01780e108c20d9a002cceb0c560f142be857f0af610745a683a90d3a024c05d8005050500760678ceb003a15fc5a68c2c803b033c0b7865700961bf430286310c56039c6a28c750b5200bc3a4801d04d60634609804519b2105a0c6c3c500ce11d4360842109fe0634375416f8e92126a073c0e7097e133c0a6ccc30789039e06780e1005e16a402582f70d820e3c0a6846901ce22620a6cabd156e1302073c0cf19d631b2070c8c3005e033c06080bd99d622e204cc4470882160a025c0cf03261b842d487490096041c3868709091a1a1c16482690cbe0d4c318814d156a0cfa025c04b019e1d241348353029a16a404c8665075609d405e40998c6215fc55080668097064c37081fd019e1d2460485a9005e026433f86c10e1205bc05e804b199611d205ec4050cb608b204cc0cf0b52038434185810c62332c06785a901c21a0c2c0863103da1d241348099039226b4166409983fa033c2d487491812038434185810132195413483b31862009c0ec4099819e16a407081ed03fa064c34286830b0206ec13486310d0e1d24604802f09ce1c3405e848d090e039c04c845d001211d401e829f03b100761d7801d076d063627689ee81c303843a481fd019e30240df818d04d6019a0c6c14d03d5039e135818c81c3064c3a486e10e16121c2448709077e07f40678c090b5200bc2c286310caa012c6758b4d08ea27bc073800301c20e0c1ba422d935a019a0f6c6830cfe161a0c9c1ed019e1d242d482d5045a16a40c9857f0472246c1e242d585aa150406785a90e920be42c28581032619fc11c8c2f07890be606787490c5612b216ac0cf0e921b7c25641ed83fa033c3a485a903da08b625686df0bee0be20f6c5a90e920dec20283fb078a1b7c31585f704720b5432f822d03da070a1bdc5a90e92287c1bd83c4895b0f141fd837b8c0a126a150c2a10e1107f63a4817881d71a845ca40cf8e9203ac06781798d42275c26784bf13b22ca438440cf81d61a9c3a4817905da22ec11e86c710da033c4ad8b2903f90bd62f884ad009a0d643c241fd8dae16ac134865f0c2e25cc38e84d9117105e6017814105ea17fc2d182a70c5605e2075c0eb005e22fc3a488c106f607f4353823d118e1b1c0fb886f09ce24c44c885d317cd07de3b58a5481d71d2446088bf06f607f411e802f08f61d2432181f705ee024427389d70ba62d04341867f0d4e0d6c2d586c710da21bc43b893113221fb42aa8b530a9e0044338867701d610ac2528afd169e1fcc3be809f0fbe0e3466a41f7805e12a435386c710de231c0c880f5033a07da273c2f709cd0f861f08acc89cf0244386437b99860dea24dc5ab148d0dee3a481fd06f50f8624c84a905ee1c321bdc02f11820f1445f88c716521a9c1e383e118ea0bdc254837a87c30f1c3a4870d09320f8424d819106f606740e18214844f16a45f240cf90da256c25f86e10d421d2438582ed1176107416887bf044e22e422286a70e0e174c6a288c710de264445f823d019e136618084d784d2316226ac4690729134e350898289a302d464843d38ba617a4177856286630cc41e985cd058d0f4e17d833107f90d9e20d836707a62ecc0ac84cd92d611c2265c61709ba0fb222cc45902b211c2262c40f085508de1f6823707b1096612c895289870d441e7417b86a2019a091c12302f5130609184d685fb048c17e44bb8246136202cc12300b10476091811c8237048c08d40bd824602f209dc13b114512c626688a282bf057c4514137826e228a02bc057114502e605c88a282db05b445144a389a6228a175c2eb11450bde17b88a2893f1344451449b89aa228a08ac1151145122e389850c867f1c4c19f44718e26141a236c7130c8110b6389863e87fb1ce446743ed8e5e233a1ecc733119d0f3e39888ce87971cd4467439f8e8a233a1cec635119d0e6628088ce86670ccc467432b8656233a194c329119d0cde19b88ce86ef13f446743738a06233a1abc639119d0c8619088ce864f0c9c46743518c66233a1a6c62d119d0d1631788ce86630cc446743438e86233a19dc73f119d0cd635d88ce865f1b9c467431d8dca233a185c6bd119d0c1e35f88ce85f71ba4467412d85b204b216ac865005d09ae13584ba839709840e542d38d4e0c1a028c6af00a10afe1e084a2857b1a8468d41d78a8a32d2098c34d0261) (q (ReplayFast.packedGroup 6 0x6602e80cb119a231c2f7800b066a0c5c02588cb16f6351c6168327038201d45f587f502520a8c45d86870d3609f400484a10da234cc51788850cd630cc41b855100a603940ce88bf132607441f181390032019c4608c5106ae11341fe406182be0c8a025c05d0196233446385ef00160c5c1a183450b5609a4030822707ae22ec11e804b1a6609d44428b3d17e5032e18b82f71a8e024a063c33506860d1405b82fd00d630b419384d6816f0bec19f40a397da264c0f6407d949e0cec0b8819703d6332a01ac35302da065a005c00b062e017446385910d5200d446683b9087a22ec616807585d60bec1838c7904f205b408a406186860c8417d82eb00fa1a3c40f816d058e055408a81e9088100d6527831706761aa44638591001614bc02e80a11132018446585e5006a33c41f7886d10ee21d4409883f105e200c12283690552194c18580c71185018602e831700162264527833b18da0c1c1938275019e01d43fa834d029e019c05188c10d4206a406a82f9078a09f4243837700120e54030811e81470c5c00588c700ba028444c8c6d060e01d419d8a4f019e053c0338591084e027445f826d04d62ca41bb839481430bdc049c145185901f61a182fb064208e41ec814f064501d6527833b0652130a035c19319ba0d4a005c31700ba231c00586a90b222334026c3b91a8d002e35488c70b22028c18b805d0676293c00586430bca16dc45f8aa507de21b443a83b3107e200c0ce86530476074c0ec81b1007e221c0cb80df1185002e527831706761bbc4638591014603b4297834100ba232c6a388bf025602ac13488b9009a23040bc81a900d6230c1c3837900fa024c34680a102c205c4204806706a20f2c33182bd06aa0e0400580750362032c2e9898c81430d2c18b407d862e293c0d482690676028c02e80b707020d2c0b08171024a1024033810113ee0d44659406b8616024a026c27105b21aa42c8852f09520d6c07a806b10821f9c02685f10bba04b405080a9026a24b403e81330366062441e4093862e293c0d4833b01260d2c092ca4f067605840b8817b079d042e12080fd03b1028e463805d0216232c354858f062e351c05183b91199037e18588cb062e231c29783cf07b2185c1b982b3132606c41d140a3862e02ac463805d0216232c45c858f0bca351c022852f0676293c12b88bb04e2028c460846f01be06740928395157221bc43a89911006153c1aa83b107ca192c30b8171032e102c1e784cf13ed04963508a4f062e0114185841b111a04941d181950012035c4c441258616293c19d82671326065c1d440df918e042c46585e50765028e354858f0bca14bc2548ab9076621b44378959033e068441f893101be0a4405183bd06c226a4496410b918e017418b8d47008a02ac2978269068616d45a68c870712071c0d88161033a0d4412c865f07960f942e984dd0b221aa45038833107620fc4178577070a011420b8a0f0a26031625488c0813b14bc52b835b102220343d189350266153c1018201025d01ae20882b90db6235a026c35b095214bc52c8b8b106620f441d88370ce6104420987bf0f6e24fc52a80a9009a01f416082bb013a04940858225033e081c0358186809b01341f383d0813b082409282c0806b1aa4297859b0bca2ae41d9886d10f221bc43b8875033e068441f876f1262264441788030a9e248c15483ed086e0d9401a809d0faa03cc3e987ad056203121f6c0a3160d0ee62f782e5095e03821dbc3e506aa0e7a1d9c5910d5229821d5c35509890ea61b983d8873f0ee426a83b2871327d40e3438383620a4a199c93106b60ab44c880df094a0cca08fc47716ed031608f80c507110dee439851886eb0d8406f436987de2ed4265864a80531a5c20d8028854b0a9462a82a283d70d5c0f5405d862e06dc02e420584ba081218ec335063a0e741e7433785f60cda1a4c40106922a3217ac59b0bc20382171c2e505c612d433680e084230c1c0de82f483eb07d4108433386b6167c5f385550a9e2d4c00885330eae1e9c0d1423985f60ccc2614227868616a411383d704710d9e055831b0332020c66941b7864e0e7c055830702ca334c0de89a3054a04a413e80cf036e03a21a4c07f0a5500e61808b0300710cfe19083ce866f0c841ec4137838604dc10a432b8dc22d52129cb4504a5055617d83cb079e0c2c0aa42df8b2a187455c8a9305bd0456164811500cd098e0af816d04c60da2191c16d00cd094e1a9825319a50be634e83cf069a150a17ac337054908b617d83330459084e45f802f119a1a9c2cc83870d8e21b441f895b0fc215e415580c3019206c418082a31171007e109820f003e016216ac5990e9a226401883a507ca3342166c17511790a8643b882f0836115c26e851485072bfc4614275864e0c1c1e74249886a0df45b88cbc84730cd40cb804b047109161f382f484730d141a183ce845b078c16341fb83f6045a0f6c2451995020e13c81bd010631e20bec17d189d07ae19a83ce83931aa467d419382e2065a03fc07f032630b20cbc32b0652019a0c9c17500fe24da0c6c5b508021d344bb407f80fe0c5a0a6c6cb15b5038655686c680ff01fc0a68d3f069603820bbc5ab0382074a070c26909ae1494669817702ca147c0de8997022607441c980470006065c074407f862e1d3403f832719a6) (ReplayFast.packedGroup 6 0xb7a00bc00b0036008c45e88cd002e1d2c001864316f61a9c46385e5004a230426386a1006622ec36b8029117202ac6a082f70d8e21b4437887512b626444018027165600e446181b503821b0c029819f0342016c2a7852d193e185c326864b05a6091c0c1405b86aa0d642a58b730f0209bc02d40538016000c46381b50d4e190c5bd86c710ea200c43789910bca15542a883590a5a327c30b864d05a6091c56740398006002c463845f13b6106c0ea81c1193a296c05d40298046233400d88bd050a00a4616403385da134a014c01702e90096001800b0c862dec35388c70bca1b1c4378931132212cc26f4017872e000c005864316f61a9c46385e5154a0fbc436887710ea256c3f6882f10062f1c154821d0c96185c30d801711821a8401288b9015607043618927005222ec58f8033078e09141ac84a30742047c221878a8067220c28b402580160a1406088c3185a005c460841b118e000c2f2800b0d4e2a9443a8803178e1b0435083ef0c862dec32582a910ee20bc436895b0f7e0e5c02580b510b22fc41228627179a19bc45d40178006002c3218b7b07de231c2f286a7154a21d4401864b0c360aa443b87ed10de26444988017011a028c1ad8be7033e06843f9892d074e1ddc04f80328047002c00d88bd117e233401280030c862dec3538097118207c445d805f117202ac363886d12b600e4011805317d6238434d827d04ee0022011c00b0d4e231c001864316f61b1c43a880310de26442f2861d0a5e0ecc32680230c9502760ba8288812f002c00d88bd117e233401280030c862dec35388c70bca025c45c80f10156350445d889905ee0a2c052886d10de21d4409883f12b624c44c88027007212145ff83610fe61f7c3d8809d00a607041c588c306120a8a04ec0030016231c2f283b31606306c0cf82f0812f006c012805f850a0b346164025804a0c5c001800b117202ac4bf40278006002c4638531051d009645f83170036002c06082850006190c5bd86a7118e1b1c461806f185a00662fe8469022e009400c40238a9e068412383f6802f0d6c57a86c68007002c46386a701aa000c465802f119a0b944da888512b2049c00d86c7185a01c445e400381aa002c35388c71196000c36582e5095e0c5c69e88bf002e2264636827f19d5005e463800b05ca26d444288370d4e1b2c2578d3d117e0c5c2f7800b118e02ac13485b5008a22e464384170182067401388c3140e17f2001c8cb0016035435388c70036233445e801d0a5e16440018899185a1b1c078886d10f221dc43a88bb12b61e8c4178b1f17fa008c04e8d2d048a039416c800b0dae256c3df88c70fe61d8400b8781043e106425c896f021a2992011c00b0d4e231c00e85910d8e21b441f82690e9222fc2da8023033a074c08985c503b206e40de813f064a00f4004861706a6305432f814f02921a343448b290e0a125a011c00b0d4e231c2c886c710ee20bc437899110da20fc1d981730ba617c4333865f07ca185c04b8516800703b4463800b003622f446588cd003a14bc06a86a7015604ac45c82d9061e09c406088c3000622fc552886d10de21d43df895b1322091410c897300be1704165400384d202ac68a801d0e9216d40228b4d190e11a41c48417038e08d40b083530006008c013865f023604141da8b290e0a1bf42278451092d0396311816a81ab002c06a88c70bde232c353831701ca226463680710d8e21bc49d8a011a660b4404988ba80e3231c2c88ceb047900c601883f100e103d6311878c81cb351c18b40c7918e164411e8117018e009c2fe40d5803622f446588cd0e920bdc1348d47113231b41a9816d1569028e25285f106e9025e10d831481270c6c03ac08300c101ae40d8b3a80bb0c2c197837707b100d61a1806a8017024c02e8035095e028c0058317118e01d44658c6d012e22ec16e80d51741025e18382fb0332273c13c89271462052c1988491012e047206ac2dd0da20bd422d8053186501d618b800b04ba00d4051809300ba231c1a18c6d064e31641a985910d520b440cc8bc30da222ea01ac3170016024c05180350c860bcc07686ef04ba31b4183832700ea03540af816d00ce33f40de82a514b6002402b803b041a08540b485c91a3a00f4543861102420f7c09d403591960bcc1a180348147039444c80930dde002c18b805d118e097405180f511760c840cc8ccb02c208b40f1884905020b1401d811d1a3a083a07ac093118e017418b800b0146232c0558b3d095e0b7417a40a381562cf412e84af06820d0c035849305a222ec3688d3d117e01142da8b4d190e028c0e3823504160782074c3510cbd039618b80df9a8e226206ac3270fe9031e2d68c1281272334063800b062e31d404940cb890e08da063c00b062e0cec0c9844881470d140e1822680fb0bcc1314035838600d2025c46301fa09040b0899304be332a00cc0450b5a028a005c019118e002c18b805d009623342f782e5095e1be444588850f4620dc03e8899185a259c193892709ae22ec4658b7b07d2314c1f58bbb05c610da03ec05d00962334463801900160c5c05580c7167a2dec1dc404b8032002c19a831700ba231c19d8a4f003a232c2f2807d113230b419381c117d61fd406781eb05461a1c34d827d0012056403380e907c61134029819d004603f445f89a51181)))) (q (q (ReplayFast.packedGroup 6 0x230c20d86c11a8e0b942578bc30606168445d88cb03ba0012005c00105de09742a38a34800b00043518a2110921804601869c80071514000c01b007222f400180ab0001000e45e800100161a9c4638027000622e400880c104ba230c20d8463002623343508c7503fa232c002801f15a222fc022888d005606940c584290362306c42089911282083c2e983f310f6075c07b402b88c600ca00fc00b1196187400080270182230c231841b0006231c436887500de256c401839712e62f1c2db810b1176174c0188858800b000c000800b004e030400988cd18ea07f446586a11186106c3538005118e00641cd86c100962a941f7885910da21dc313801f12b61fb441788bb00562fc4187824b006d004e00088c3004e002c35388c7000a12bc009802d009a232a019c85919920022016c005004e12bc00584630836000c12e86a7118e053407386c70ba6176c2f682d105ba00b445d8397006221640b0817100ce06140be403183ca06941074013800a009c257800b0d96000446186a7118e00645528d3d029a0b742f088bb0026232a016c8c70a5e21b441f802700161a9c45f8b49169a086c520401388c6009c00181cd09021b0400480d705410046463859f0b22009c005829b0031000600088c1117a009c001800b1132004463a801503fa232a008c027000630b444c800500161a9c46684af002a232c038814d01ce1b1c2e982d105ba21dc45d882f04f20c6c4938085042e254421c808307ca230c2368c7d00e6072a002c31701be002c0138011002a1bbc0138003000a232c25184448023233401980030016037c01386a7118e03b41798263091601c4363886d10de21dc4ad882f00ae016c45d8b1f0052017c008814d12a217b446186c5002625bc0348515156a146411787f514ea057c00488bf0076044a009c02717f6002a008c00b0d4e231c06f802700e21b1c437886d12b6000c076805b1176017c0148b1f132221e43b789590c860d04000849d095625bc3ab80690efe1ee43ea8ab5049a057c67e80c30022013c01888bf06ca0f740894011805a03cc00980111301017e463852f1276002c36586a70bb6300431180f5056e0aaa02dc2f30125015e00182f304c609741a78c58807300044604037804e0fbc46383a5055e0e341ac8b788067351c6164001804e109c00080050066002c00a8026806722640058427150a22f405588990016109c54288bd0016009c45c80c10066009c00586a7118e166c363886f126200e4254808d077a21b441f800307de07dc01b8191015214bc30e89c30565014e44d8051113d00e60058427150a037c45e403780161a9c46380270b361b1c43b87ed10de000c1ad833302c60e82019c00b004e030435388c70b361b1c2138a8500de00664618019117d000600586cb084e009c46380010d4e1ea2013c00b004e2a1445e84df0066009c4604033807212d4005803700661a9c463800300a6232c3a68c2d04a60b441e488bf0e9a094c0ae81650416044a029c4b500161a9c463859b009b17840a64039806e00cc001889918da233463a8d40806f05d4019c00b004e054a014c6a7062218941554027862e05d400d8027117a000c4668c750e96131c075887b0e19009e0138c2d118e002c35386cb000622f41b38a2f11760b7426f4027862e05d4465874d0006098400580270d96231c014846b031a0d2430b84dd0d2216441694029804e232c44c8003047a22fc00586a70e9a1b2c46386c710da21bc43b883f12761fb463682051a7e00a445d82d105e6136c2648c01096e174c01988c3070e221c10980bf0c2e088c16a8ace80670e4c005874d08be106c362845303e6137416986170a420cf2014cd3f04c216ac26b8177041604c2013c16f119500961178ac306022d62000c8cb0006009c0e18005094e002c36586a7118e2a140008025072e167c1ad8aa503220f2423c8bef10da21bc43b819d05a2174c3df8931127620bc10a820f09d2294c21582ad098a076c0458011081a06bc3d087ab0f8a226446181a30a2a295c0bf84dd02220b9c02b884d0586002407188b8804b0014013800111960a2445f8003038616d405e84a700161b2c35388c70b222fbc36385d30bb617b44368877107e20bc5a4821b062a185c01286608003009c00284a700161b2c46586a7118e000c07680ab005222fc2cf835b154a06445f7886d10de21dc2a485db0bda1ef441f893112761fb441788b909d21314529842b055a063c008867b01a206bc40d80010efa1f7428a818119aa0a4c53c838c805302ac00181c300161a9c46385b5008a2d3401b88b902a2062c0d880c10012230c1218469018e14bc67882b5053d009e0a9800a800b0014460401788b2114a002c00b150a232c00188af000a005c45e88cd00161a9c4638aa510de24c41ad859f000631d41ed84450e920f8424c819d086222640528136802f000c00b4005919622f4466800b0d4e000c1ed84450e92001424c8cf1117e21dc24a882f004b0f9428c4017917a233463a83db002d008e26e82d2803f06ec2144017888a1d2468a82bf1a8e11240b889c7003d000e00580170d961a9c00188c7145e000c00586a70c862dec00b8025062e0b6c45d86c710de264401189271859009618b81750016005c001864316f61a9c02688c68047002c00b86cb0d4e231c0018a2f03f2) (q (ReplayFast.packedGroup 6 0x3c48a8c2d00ae0b9400588cb000a015c172839511860bfc01e400b800a1654005403d860e0424013826914da02d4004812300ca3052007c8cd007a30b401488c1000a1aa400f86c5050a110c44c80a500860b94404859511960224037805f001209f4071822f13fe273c1938069001e22ea021c01f04ba054402180b50b8a09ec004403d985a00a4002846102a60344013801f00fa02ec056803d016a03ac1ef80dd04d2102a03ec011045e1da41928327091e11c203bcc2b0009005e02d80168053137c6a3802880eb02bc4604067803e093a025ca0b01d2019a014c8cd000a012c253807d185a01d444c88bb0942138c368888508b6202c4658d1f10fa09a407a80b5001209f4014821100c100a6002827d0d521b442718889105e21fc4ad87bf094e00a458f8b61118627fc117806906021d9c3c18a1315ae01dc2ef80a70b39022613480b501ea002413e85c5022627fc03288c3182a03bc183407d985a01e600f825d02a2074c0de806080eb30b4039c31b05d601d2025c04b118101c601b83c4809730b4084801f004e004444c80b10096127c04483c5006e030c08f85c70116232c63b8009002a09f4183809280af042400f825d02a202d40e980bd0b8a00240de868b1829012e0848027002204ac21f805f18ed0016002804b02d60114092404f8bd201f2025cc1100960014099811d0382046c55a80b700f1012e608814f00090106097802d009e34ba01cc74b005a0bb45ef8983097a02a2015c74b025e00b425882f70e1500863a58140803b00cc04b4005917209cc45c8005013900660a48c2c802f1d3420081c30066199a002c005126d001e097802d05ee30bc097802d05ee04c43858091078900166168005000d002e2f480e0800f332c19a835701fd001649b8007185a22e400e88cb0236051401686a7000a0304461801911821b042d08ad107de0234436887710ea01c44ad87ed013e01bc02f823f048e002421180f9109222ec1878b1f0ae21422003c317051a23343658c2d02ee001c35388bf1a8e0b945e185a10072232a003c007002e002c146401780ae020c1e2400b985a001c0058017000a046c0a8825d027e02e40e98021078207d200bc6c108d20e3c0258685002d002e0038199001600140a8825d00e604fa005c19902a2097409f820f0056079c1e24007877e0f0c61680070016105414680398d820262005c00b1859001e61680db051a0f0c00284210082001c01c88cc813305646654039918222e445d88bf094e0c0a003c3c3084201041df86a7000a044437688cd0236037c343800709761234175803903de0b24637837e800f1b2c08d86ed08421b041e1811102c2264c0638007023205f404c849705ca2a0416784dd0ee221fa01cc6ed07860efc002811101be00e434381ee818f046c0908287018d036e61683bf0173052400280b88083044423485ad15f20e3c07e89b7046a036c216804119ce019a05cc11b04ba04fc090837e812f025c039c0210429012e0a88114800b012c002893680bb004425184d0800b01cc02e800506760cd409780b9022202bc08d83910216161c2c0823502e20e740cb8067078a0e641ec405d80e602e4002833b025e046c0858171032e017418e83c480e702e40ba8005023602e400e8011051a118c360810d00e602a425f80f70776013463281bb085a08ac0e9410d8d8202e4231811b0022044408a810d01e61d7c42c8ac702c2133207fc1bf022d02e6616804b800a04bc07f4013809602e4009417f86760502038c11b022201c20afc073078901c608a815f00e105f6175844a80030924000417b87a600020bccb6d000105de0fd800082e73514000406d80da00020b7c1c5000105ae2de800082c725f4000415f8336000207fc0ff0001056616b8000815f02bc0004157868e00020a9c4e10001043e087800082a30bbc000414f86be00020a5cccd000105260d58000828b11cc0004141860a000209fc483000104ee12d80008273119c00041378672000209ac255000104ce0ab800082130a7400040d381a6000207cc0f90001000e001810882630a54000412f82820002096c1cf000103ee00180fa825710cc000412780061c82092c94f000103360668000824330ec000411f942e000208ecb010001046e2d38000822f255c00041158a720002088c3cd0001043650c800082170a9c00041019926000207ec9e7000103d65cc800081e72f8c00040ed84660002075cc6b0001039623f800081bf2a9c00040d594220002068cc970001031e63d80008187285400040bf9772000205ec9ab000102de5c78000816b2bdc00040ad97120002054cb0f0001028e0018b40813f27b4000409783fe0002049c84b0001022e5108000810b1094000408388060002039c5f9000101c62b3800080df069c000405f835a000202dc5af0001015e1fa8000809f1824000404d8aba0002025c37d000100ee2b18000807315ac00040378a760002019c32d000100c62ff8000805b1a7c000402b86da0002013c3710001007e2d9800080231a8c0004005862e000400286a30021004e00086a304a10046000835f015900164668c6d113222e4139800b000a05d459e8001015e22fc6a382e5095e004446585e90b420382008c335068a0d0c01a80b705f900160058b3d117205d400080af117e169c36583cd0182) (ReplayFast.packedGroup 6 0x3c05580290011003e0048001067604bc4658173185a09d4067834d090e05cc01883c507aa058a004c0090156232c0008009000a0d0c005812704d20ba41a88cca801300046168307001230b4005812704ca0182004c0050d52002c46688bf119616641a186c710de21dc49d882f1506250c45d84dd066d00060048001000a2ae4436895b0b2a21d4401800b117e005444c800f005602ac45c400f800a2ae400588bf07de21dc417813509321462000c001001204bc01688cb01f6028c3a482f7000a002c0e48877105e31cc1f28162801300140048001157221dc417800b119a22fc1f789d08013003c00080050016233445f84a70b32039c00482e51a8d00260048004801f00146168025000a30b400086af0016233445f84a70b321b1c073886f1276003c17284e300e622ea007c0050002002600588bf119a129c2cc80e705a2109c00588cb04d20072000c8c1003e02ac004801f000a002c45f88990b320054002800b117e04bc465812701461d240b98269001e197c19580010c2e1b141414009804e00244604027800a007c012c6431572122c43b8875105e200c002800b119a22fc1f78bc7042e013a004c01f000a049c465826901ea1abc0058393119a22fc2cc8d2d0d8e230c436895b004a0024075808b0d3227fa00fc01f004e30b2014c0050016232c0938749006205cc134866707aa01ea013c0050016230445c88bf051a1664013861d07de00a401a882910b62f1c328861f0bd617641238ca2806b00142cc895b0056015442f402b800a1abc30e82e107de2f1c328861f0bd61764123806b175900a620d846301aa01740978c7503be09740a880d302e20162013c005025e002c05188cb024e1d2413481a900f6058a00fc01f118100760a888cb024e007200fc0050d5e002c46688b9117e1664363886d10ea256c401801f0c8618741f78077178e122c32888bb0bd208ec0cc8a7f1859007e002800b117e166435786c710de24ec465812704d230b40908d47095e2a040a682d105ca174c0a88139042a021401f80588017002c0ba80268017009c05580270052001400580350676095c022801f0056351c2ca864302fe1aa4097802d118222e445d84a9157221b4437887710ea25643de8931105e200c148804100761c1c021803d098226fc1ea839e80871a2c18580bf0756230a020c271027a0c345ab838300cd00f600283c3019500ee00285d3015211ec4b8823f06f500d60028d47029200ac55c886d10ea256c4018005008a007c30e8595001604bc016828d117211a44b988bb05da095c01a8ce10e02130407683c3091a112c424817903de00ea01ac00500160bb4022801f025e00b438784ef02c227c44c983e5182601341cf402b9196001402d800b0062040a014c0af004f009c61681b7000a002c0138899005200d42ca8c2d0d5200ac0b3874b004204bc016861d11822ae4436887910de21d44ac895b0f4624c4401803701e2350445d82d102b60a445818b2b062625bc12380491382193201bcb37052d00d601788ca8053002c3a58041025e04b40af831e804f0014013800b0052028419d812f185a033c26e8037119605cc02d8035090e13041ca8475156d00de0028ab910ee20bc0628514806b0c2c005833b025e00c402d804a804f001400580290142009c19d812f185a09d40a5863d00c601940914029805200dc01a88c31132059c46084a906c500d601b8c2d000a0a1400586af068200d430e8595157221b443a895b10060b8403c88c309ca01440598a0916ce0254110814306321b4c14c86fb0f8d00d617b8034806f226400a8c2d0016007c4658269006a036407a80b5045e002201ac1571195009e013800b00b6003a014c005004e002c00f800f119600a461680f1002a014a014c14b12660342007c12f0e9200c40d480f3065601c2005c8cd001e002c0ba4019800a12d42ca86cb0d5e1e741b78ab9029a051c43785d70bce24c40528b8d0451003e005800f002f06dc616400f800a005c0078029006e00a401a82e50086006201ac0050d9600d422d8016806f2ae443789311132230c5c688c0802f00d4365800b005200dc46580170802016c172878710fe256c01e807f02b900f6002874d0d5e14ac26e816514162d6c33240378016232c02d8037075a30b44ca8cd2806f00140058465072a00a400b8c2d1a7e29b40c682fd069605946698cfd046208d413c8c0f02520b3a01ac00f005212d4460400f800a002c0078395005200d42358027003e149c1d7403588d6004409b81010d2e107c01a400f801611ac0b7812d0052106c03680d10932003c4654035819a02ea007c00500220f143548595006e030c00f817b01060b94070400b919a003c05580050052003c0a482e5008a007c257803d122a0a3400588cb169a09a41a18057006a25041c481c70d1e1a2417e89fb02aa0b3a01ec8cd007a003a025c107032e0ea4025403d800a1aa401484af003e01140a482e5007a0c2c02b800b1195015e00280ab006a09a41a182fd0472071a01ec00502920b94022801f095e11a43658787110a2224405882f00ea116c46582690242062c00480d7020a026c28c83b7130d003e4668029001e00f44608c2d113200142578167118626e41b1840f101624c4535882d10de22ec4a18ab905f613744658343019d00f60028029095e))) (q (ReplayFast.packedGroup 4 0x230c0008899000e00e445d86d7001a23040b381c90f3a0b4c437887512b2051c498880305222cc4596803710450036097802d08be131c18f841b193a10ec05480810175001e00388cc8013000426f88c3000605d4002800100422334365800b072622641b7801909ba230422f8c631859001e00285e90d961aa416f879d06de053411f8247028e11f43b3842e8007001400588bf0b321aa41c988cb024e00bc46686cb0006137c0ba82e51a1a1b1c24c84b510de230449d801108be106c0ea8a01193a02ec2e9808f12f2115430b802280070014465802f024e002c45f8599072600cc072813b12f20d5430b84df02ea001446686cb0d52226436382d310de137449880871182059c69d4001800600040038009025e0cec183832707b213740058005117e2ed402a882c800f0014004800b000602ac55c8877105e1aa446688bf07de085c03988bb125205440b6806114ba27440b484991182004c0234003800a0004007833b0012002c45f8c2d04ae22ec45c817f0d522b444ac82910326001443b882f0fda21bc498886d107e204c00588bf07de0cec00386a9002a230c6458bbf070e003454e801d000612a41de835c803b21dc4178922802b0cec097830b06d60f62007c009119a30b400286a9001622fc5688877105e0fbc10b8d468013) (q (ReplayFast.packedGroup 1 0x1c35485950d8e21b4002861d001622fc44c88f1019224e445c400791960004616800b021d000e00088c30006137c0048175000a187400588bf0b32) (ReplayFast.packedGroup 0 0x1b117a00040ba8001002e00040ba80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456849 : (runProg 6 (evenMask 217) (s2456849,get4 s2456849 0) p2456849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h80 h84 h90
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2456849 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3696,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1094,Z2054,Z2791⟩,⟨⟨(R u71 Z370 71),Z3874,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),(R u37 Z2284 37),(R u121 Z2931 121)⟩,⟨⟨(R u80 Z585 80),Z4136,(R u80 Z585 80),(R u80 Z585 80)⟩,Z1553,Z2424,Z3198⟩,⟨(R u1 Z814 1),(R Z1761 u97 97),Z2641,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1146 7),(R u121 Z2102 121),Z2815⟩,⟨⟨Z447,Z3956,Z447,Z447⟩,Z1387,Z2335,(R u121 Z2978 121)⟩,⟨(R Z651 u69 69),Z1583,(R u80 Z2470 80),(R Z3235 u64 64)⟩,⟨Z883,(R Z1839 u44 44),(R u60 Z2664 60),Z3449⟩⟩,⟨⟨⟨Z185,Z3786,Z185,Z185⟩,Z1191,Z2169,(R Z2858 u103 103)⟩,⟨⟨(R Z492 u90 90),(R (R Z4025 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1472,Z2362,(R u121 Z3039 121)⟩,⟨(R u7 Z720 7),Z1606,(R u121 Z2529 121),Z3298⟩,⟨(R u84 Z952 84),(R u101 Z1892 101),(R u37 Z2716 37),Z3593⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1221 84),Z2251,Z2908⟩,⟨⟨Z532,Z4060,Z532,Z532⟩,Z1515,Z2385,(R u121 Z3137 121)⟩,⟨(R u80 Z790 80),Z1729,Z2588,Z3324⟩,⟨Z1050,(R u101 Z1940 101),Z2764,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3708,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1101,(R Z2059 u103 103),Z2796⟩,⟨⟨(R u1 Z395 1),Z3878,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u28 Z1344 28),(R u101 Z2307 101),(R u121 Z2935 121)⟩,⟨⟨Z600,Z4142,Z600,Z600⟩,Z1562,(R Z2433 u103 103),Z3206⟩,⟨Z833,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2645,Z3388⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,(R u71 Z1163 71),Z2126,(R Z2830 u39 39)⟩,⟨⟨Z458,Z3979,Z458,Z458⟩,(R Z1391 u92 92),Z2342,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z675 u16 16),Z1588,(R u80 Z2481 80),Z3253⟩,⟨(R u84 Z902 84),Z1846,Z2679,Z3495⟩⟩,⟨⟨⟨Z261,Z3801,Z261,Z261⟩,Z1202,(R Z2194 u44 44),Z2869⟩,⟨⟨Z503,(R (R Z4029 u26 26) u90 90),Z503,Z503⟩,Z1496,Z2368,Z3105⟩,⟨(R u80 (R u71 Z733 71) 80),Z1634,Z2548,Z3305⟩,⟨(R u84 Z999 84),(R u37 Z1906 37),(R u101 Z2736 101),Z3613⟩⟩,⟨⟨⟨Z334,Z3840,Z334,Z334⟩,(R u84 Z1226 84),Z2258,(R u57 Z2919 57)⟩,⟨⟨(R Z541 u67 67),Z4067,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1528,Z2392,(R u121 Z3144 121)⟩,⟨(R u80 Z796 80),(R Z1737 u33 33),Z2592,Z3331⟩,⟨Z1060,Z2023,Z2768,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1125,(R u57 Z2070 57),Z2800⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1358,(R u101 Z2317 101),(R u121 Z2939 121)⟩,⟨⟨(R Z621 u5 5),Z4149,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,(R (R Z2456 u44 44) u64 64),Z3210⟩,⟨(R u65 Z847 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2649 60),Z3413⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,(R u71 Z1171 71),(R (R Z2143 u44 44) u58 58),Z2839⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,(R u60 (R u28 Z1404 28) 60),Z2346,(R u57 Z3011 57)⟩,⟨(R u80 Z681 80),Z1592,(R u57 Z2493 57),Z3259⟩,⟨Z917,Z1866,(R u84 Z2686 84),Z3501⟩⟩,⟨⟨⟨Z284,Z3820,Z284,Z284⟩,(R u84 Z1209 84),Z2214,(R Z2884 u64 64)⟩,⟨⟨(R Z515 u3 3),Z4035,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1500,Z2373,(R u57 Z3112 57)⟩,⟨(R u71 Z742 71),(R u80 Z1646 80),(R Z2563 u58 58),(R Z3315 u124 124)⟩,⟨(R (R u84 Z1017 84) u92 92),Z1931,Z2748,Z3619⟩⟩,⟨⟨⟨(R Z360 u16 16),Z3860,(R Z360 u16 16),(R Z360 u16 16)⟩,(R u57 Z1248 57),Z2267,(R u57 Z2923 57)⟩,⟨⟨(R u28 Z560 28),Z4075,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1536,(R Z2408 u39 39),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u80 Z801 80),Z1752,Z2600,Z3341⟩,⟨(R Z1073 u69 69),Z2029,Z2772,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3721,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1135 7),(R Z2086 u33 33),Z2807⟩,⟨⟨Z436,(R (R Z3942 u26 26) u90 90),Z436,Z436⟩,Z1381,Z2329,(R u121 Z2943 121)⟩,⟨⟨Z644,Z4158,Z644,Z644⟩,Z1574,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3231⟩,⟨(R u65 Z856 65),Z1819,(R u60 Z2655 60),Z3430⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3780,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1177,Z2165,Z2850⟩,⟨⟨Z484,(R (R Z4017 u26 26) u90 90),Z484,Z484⟩,Z1468,Z2354,(R u57 Z3015 57)⟩,⟨(R u80 Z694 80),Z1598,(R u121 Z2516 121),Z3263⟩,⟨(R u84 Z945 84),Z1870,Z2700,Z3545⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3825,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1215 84),Z2220,Z2896⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,Z1508,Z2378,(R u57 Z3123 57)⟩,⟨(R u71 Z749 71),Z1724,Z2577,Z3319⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1936 101),Z2757,Z3635⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3864,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1274 121),(R Z2275 u124 124),(R u57 Z2927 57)⟩,⟨⟨(R u80 Z577 80),Z4112,(R u80 Z577 80),(R u80 Z577 80)⟩,Z1546,Z2415,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u80 Z805 80),Z1756,Z2619,Z3355⟩,⟨Z1087,(R Z2035 u39 39),Z2784,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1095,Z2055,Z2792⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,(R Z1282 u90 90),(R u37 Z2291 37),(R u121 Z2932 121)⟩,⟨⟨(R u80 Z590 80),Z4138,(R u80 Z590 80),(R u80 Z590 80)⟩,Z1557,Z2427,Z3202⟩,⟨(R u1 Z819 1),(R Z1763 u97 97),Z2642,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),Z2817⟩,⟨⟨Z451,(R (R Z3962 u26 26) u90 90),Z451,Z451⟩,(R Z1388 u92 92),Z2336,(R u121 Z2980 121)⟩,⟨Z652,Z1584,Z2472,(R Z3236 u64 64)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z1842 u44 44),Z2674,Z3458⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3787,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1196,Z2170,Z2859⟩,⟨⟨Z493,(R (R Z4026 u26 26) u90 90),Z493,Z493⟩,Z1473,Z2365,(R u121 Z3040 121)⟩,⟨(R u7 Z722 7),(R u28 Z1607 28),(R Z2537 u97 97),Z3299⟩,⟨Z958,(R u101 Z1901 101),Z2722,Z3595⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1222,Z2253,Z2909⟩,⟨⟨Z535,Z4061,Z535,Z535⟩,Z1516,Z2386,(R u121 Z3138 121)⟩,⟨(R u80 Z791 80),Z1732,Z2589,Z3325⟩,⟨Z1051,Z1957,Z2765,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,Z1120,(R Z2061 u103 103),Z2797⟩,⟨⟨(R u1 Z396 1),Z3879,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u28 Z1346 28),(R u101 Z2310 101),(R u121 Z2936 121)⟩,⟨⟨Z602,Z4143,Z602,Z602⟩,Z1563,(R Z2434 u103 103),Z3207⟩,⟨(R u65 Z840 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2646,Z3390⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,(R u71 Z1165 71),(R (R Z2138 u44 44) u58 58),Z2833⟩,⟨⟨(R Z461 u26 26),(R (R Z3999 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1392 u92 92),Z2343,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z676 u16 16),Z1589,Z2482,Z3255⟩,⟨(R u84 Z903 84),Z1851,(R u84 Z2680 84),Z3496⟩⟩,⟨⟨⟨Z264,Z3803,Z264,Z264⟩,(R Z1203 u20 20),(R Z2195 u44 44),(R Z2880 u64 64)⟩,⟨⟨Z509,(R (R Z4030 u26 26) u90 90),Z509,Z509⟩,Z1497,Z2369,(R u57 Z3106 57)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u80 Z1635 80),Z2551,Z3306⟩,⟨(R u84 Z1000 84),(R u37 Z1907 37),(R u101 Z2740 101),Z3614⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1227 84),Z2260,(R u57 Z2920 57)⟩,⟨⟨(R Z545 u67 67),Z4070,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1529,Z2394,(R u121 Z3149 121)⟩,⟨(R u80 Z797 80),Z1749,Z2593,Z3337⟩,⟨Z1064,Z2025,Z2769,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1126,(R u57 Z2074 57),Z2803⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1367,(R u101 Z2320 101),(R u121 Z2940 121)⟩,⟨⟨Z626,Z4153,Z626,Z626⟩,Z1569,(R (R Z2457 u16 16) u44 44),Z3211⟩,⟨(R u65 Z849 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2650,Z3424⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3775,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u71 Z1172 71),Z2145,Z2841⟩,⟨⟨Z477,Z4009,Z477,Z477⟩,(R u60 (R u28 Z1413 28) 60),Z2347,(R u57 Z3012 57)⟩,⟨(R u80 Z682 80),Z1594,(R u57 Z2497 57),Z3260⟩,⟨Z932,Z1867,(R u84 Z2689 84),Z3505⟩⟩,⟨⟨⟨Z286,Z3821,Z286,Z286⟩,Z1210,Z2217,(R Z2885 u64 64)⟩,⟨⟨(R Z519 u3 3),Z4042,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1502,Z2374,(R u57 Z3116 57)⟩,⟨(R u71 Z745 71),(R Z1654 u92 92),(R Z2565 u58 58),(R Z3316 u124 124)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1932 101),Z2753,Z3620⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),Z3861,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u57 Z1251 57),(R Z2270 u124 124),(R u57 Z2924 57)⟩,⟨⟨(R (R Z568 u16 16) u44 44),Z4105,(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,Z1540,Z2409,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u80 Z802 80),Z1753,Z2615,Z3351⟩,⟨(R Z1074 u69 69),Z2030,Z2773,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1137 7),(R u121 Z2093 121),Z2808⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,Z1384,Z2330,(R u121 Z2944 121)⟩,⟨⟨(R Z646 u69 69),Z4161,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1580,Z2462,(R Z3232 u64 64)⟩,⟨Z859,Z1822,(R u60 Z2658 60),Z3437⟩⟩,⟨⟨⟨Z182,Z3782,Z182,Z182⟩,Z1182,Z2166,(R Z2853 u103 103)⟩,⟨⟨(R Z487 u90 90),(R (R Z4018 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1469,Z2356,(R u121 Z3036 121)⟩,⟨Z703,Z1600,(R u121 Z2519 121),Z3292⟩,⟨(R u84 Z947 84),(R u37 Z1885 37),(R u37 Z2703 37),Z3551⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3826,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1217,Z2221,Z2901⟩,⟨⟨Z526,Z4057,Z526,Z526⟩,Z1509,Z2381,(R u57 Z3124 57)⟩,⟨(R u71 Z751 71),Z1726,Z2579,Z3321⟩,⟨Z1023,(R u101 Z1937 101),Z2758,Z3642⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3866,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1276 121),Z2276,(R u57 Z2928 57)⟩,⟨⟨(R u80 Z579 80),Z4132,(R u80 Z579 80),(R u80 Z579 80)⟩,(R Z1547 u90 90),Z2418,Z3188⟩,⟨(R u80 Z806 80),Z1757,Z2632,Z3357⟩,⟨Z1088,Z2049,Z2786,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1097,Z2056,Z2793⟩,⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1341,Z2299,(R u121 Z2933 121)⟩,⟨⟨(R Z596 u92 92),Z4139,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1559,(R Z2430 u103 103),Z3204⟩,⟨(R u1 Z823 1),Z1765,Z2643,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z2824⟩,⟨⟨Z453,Z3972,Z453,Z453⟩,(R Z1389 u92 92),Z2340,Z2999⟩,⟨Z657,Z1585,(R u80 Z2474 80),Z3246⟩,⟨(R u84 Z891 84),(R Z1843 u44 44),Z2676,Z3486⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3789,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1197,(R Z2191 u44 44),Z2862⟩,⟨⟨Z497,(R (R Z4027 u26 26) u90 90),Z497,Z497⟩,Z1494,Z2366,(R u121 Z3041 121)⟩,⟨(R u7 Z723 7),(R u28 Z1611 28),Z2541,Z3300⟩,⟨Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2729 101),Z3604⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1223,Z2254,Z2910⟩,⟨⟨Z538,Z4063,Z538,Z538⟩,Z1520,Z2388,(R u121 Z3142 121)⟩,⟨(R u80 Z794 80),(R Z1734 u33 33),Z2590,Z3327⟩,⟨Z1054,Z2011,Z2766,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1123,Z2064,Z2798⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1347 28),(R u101 Z2311 101),(R u121 Z2937 121)⟩,⟨⟨Z605,Z4145,Z605,Z605⟩,Z1565,Z2435,Z3208⟩,⟨(R u65 Z843 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2647,Z3394⟩⟩,⟨⟨⟨Z152,Z3760,Z152,Z152⟩,(R u71 Z1167 71),(R (R Z2140 u44 44) u58 58),Z2834⟩,⟨⟨Z467,Z4001,Z467,Z467⟩,(R u28 Z1400 28),Z2344,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z677,Z1590,Z2488,Z3257⟩,⟨(R u84 Z906 84),Z1859,(R u84 Z2683 84),Z3498⟩⟩,⟨⟨⟨Z267,Z3805,Z267,Z267⟩,(R Z1204 u20 20),Z2203,(R Z2881 u64 64)⟩,⟨⟨Z512,(R (R Z4032 u26 26) u90 90),Z512,Z512⟩,Z1498,Z2371,(R u57 Z3110 57)⟩,⟨(R u80 (R u71 Z739 71) 80),Z1636,Z2560,Z3310⟩,⟨(R u84 Z1009 84),(R u37 Z1910 37),(R u101 Z2742 101),Z3616⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3858,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,Z2262,(R u57 Z2921 57)⟩,⟨⟨Z546,Z4071,Z546,Z546⟩,Z1530,Z2401,(R u121 Z3150 121)⟩,⟨(R u80 Z798 80),Z1750,Z2594,Z3338⟩,⟨(R Z1070 u69 69),Z2026,Z2770,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R u57 Z2076 57),Z2804⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1378,(R u101 Z2322 101),(R u121 Z2941 121)⟩,⟨⟨Z628,Z4154,Z628,Z628⟩,Z1571,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3225⟩,⟨(R u65 Z851 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2652 60),Z3425⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3776,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u71 Z1174 71),Z2148,Z2843⟩,⟨⟨Z479,Z4011,Z479,Z479⟩,Z1447,Z2348,(R u57 Z3013 57)⟩,⟨(R u80 Z690 80),Z1595,(R u57 Z2499 57),Z3261⟩,⟨Z935,Z1868,(R u84 Z2692 84),Z3506⟩⟩,⟨⟨⟨Z289,Z3823,Z289,Z289⟩,Z1212,Z2218,Z2888⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,Z1503,Z2375,(R u57 Z3117 57)⟩,⟨(R u71 Z746 71),Z1712,(R Z2567 u58 58),Z3317⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z1933 101),Z2754,Z3632⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1253 57),(R Z2272 u124 124),(R u57 Z2925 57)⟩,⟨⟨(R u80 Z573 80),Z4108,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1541,Z2411,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u80 Z803 80),Z1754,Z2616,Z3352⟩,⟨(R Z1075 u69 69),Z2031,Z2780,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),(R u121 Z2096 121),Z2811⟩,⟨⟨Z441,Z3945,Z441,Z441⟩,Z1385,Z2332,(R u121 Z2945 121)⟩,⟨(R Z647 u69 69),Z1581,Z2463,(R Z3233 u64 64)⟩,⟨Z864,Z1824,Z2659,Z3439⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3783,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1184,Z2167,(R Z2855 u103 103)⟩,⟨⟨(R Z489 u90 90),(R (R Z4019 u26 26) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,Z1470,Z2358,(R u121 Z3037 121)⟩,⟨Z705,Z1603,(R u121 Z2523 121),Z3293⟩,⟨(R u84 Z948 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2712 37),Z3572⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1219 84),Z2222,Z2906⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,Z1510,Z2382,(R u121 Z3132 121)⟩,⟨(R u80 Z785 80),Z1727,Z2586,Z3322⟩,⟨Z1028,(R u101 Z1938 101),Z2760,Z3644⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),Z3868,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z581,Z4134,Z581,Z581⟩,(R Z1551 u90 90),Z2420,Z3193⟩,⟨(R u80 Z808 80),Z1758,Z2637,Z3359⟩,⟨Z1089,Z2051,Z2788,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1100,Z2057,Z2794⟩,⟨⟨(R u1 Z392 1),Z3877,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 Z1342 28),(R u101 Z2304 101),(R u121 Z2934 121)⟩,⟨⟨Z599,Z4141,Z599,Z599⟩,Z1560,(R Z2432 u103 103),Z3205⟩,⟨(R u1 Z825 1),Z1773,Z2644,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1158 71),Z2117,(R Z2829 u39 39)⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,(R Z1390 u92 92),Z2341,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z673 u16 16),Z1586,(R u80 Z2476 80),Z3247⟩,⟨(R u84 Z894 84),(R Z1844 u44 44),(R u84 Z2677 84),Z3488⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3791,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1198,(R Z2193 u44 44),Z2865⟩,⟨⟨Z500,(R (R Z4028 u26 26) u90 90),Z500,Z500⟩,Z1495,Z2367,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64)⟩,⟨(R u7 Z725 7),(R (R Z1630 u16 16) u64 64),Z2544,Z3304⟩,⟨(R Z969 u67 67),Z1905,(R u101 Z2734 101),Z3608⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3835,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z1225 84),Z2256,Z2911⟩,⟨⟨(R Z540 u67 67),Z4064,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1521 u26 26),Z2389,(R u121 Z3143 121)⟩,⟨(R u80 Z795 80),(R Z1735 u33 33),Z2591,Z3328⟩,⟨Z1058,Z2022,Z2767,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1124,(R u57 Z2067 57),Z2799⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1349 28),(R u101 Z2313 101),(R u121 Z2938 121)⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,Z1566,Z2437,Z3209⟩,⟨(R u65 Z845 65),Z1799,Z2648,Z3397⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,(R u71 Z1169 71),(R (R Z2141 u44 44) u58 58),Z2837⟩,⟨⟨Z470,Z4002,Z470,Z470⟩,(R u60 (R u28 Z1401 28) 60),Z2345,(R u57 Z3010 57)⟩,⟨(R Z678 u16 16),Z1591,(R u57 Z2490 57),Z3258⟩,⟨(R Z915 u90 90),Z1865,Z2685,Z3500⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3806,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1205 u20 20),Z2211,(R Z2883 u64 64)⟩,⟨⟨(R Z514 u3 3),(R (R Z4033 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1499,Z2372,(R u57 Z3111 57)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u80 Z1642 80),(R Z2562 u58 58),(R Z3311 u124 124)⟩,⟨(R u84 Z1012 84),(R u37 Z1913 37),(R u101 Z2745 101),Z3618⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3859,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,Z2264,(R u57 Z2922 57)⟩,⟨⟨(R u28 Z549 28),Z4073,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1535,(R Z2404 u39 39),Z3158⟩,⟨(R u80 Z800 80),Z1751,Z2597,Z3339⟩,⟨(R Z1072 u69 69),Z2028,Z2771,Z3661⟩⟩⟩,⟨⟨⟨⟨Z61,Z3719,Z61,Z61⟩,(R u7 Z1132 7),(R u57 Z2080 57),Z2806⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1379,Z2325,(R u121 Z2942 121)⟩,⟨⟨Z637,Z4157,Z637,Z637⟩,Z1572,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3226⟩,⟨(R u65 Z853 65),Z1818,Z2653,Z3427⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3778,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1175 71),Z2164,Z2845⟩,⟨⟨Z481,Z4013,Z481,Z481⟩,Z1449,Z2349,(R u57 Z3014 57)⟩,⟨(R u80 Z693 80),Z1597,(R u57 Z2503 57),Z3262⟩,⟨(R (R Z938 u3 3) u20 20),Z1869,(R Z2694 u124 124),Z3534⟩⟩,⟨⟨⟨Z290,Z3824,Z290,Z290⟩,(R u84 Z1213 84),Z2219,Z2889⟩,⟨⟨Z523,Z4053,Z523,Z523⟩,Z1504,Z2377,(R u57 Z3118 57)⟩,⟨(R u71 Z748 71),Z1723,Z2573,Z3318⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1934 101),Z2755,Z3633⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),Z3863,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u57 Z1254 57),(R Z2274 u124 124),(R u57 Z2926 57)⟩,⟨⟨Z574,Z4110,Z574,Z574⟩,Z1542,Z2414,(R Z3183 u58 58)⟩,⟨(R u80 Z804 80),Z1755,Z2618,Z3353⟩,⟨Z1076,(R Z2033 u39 39),Z2781,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3743,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1145 7),(R u121 Z2100 121),Z2813⟩,⟨⟨Z444,Z3952,Z444,Z444⟩,Z1386,Z2333,(R u121 Z2977 121)⟩,⟨(R Z649 u69 69),Z1582,(R u80 Z2465 80),(R Z3234 u64 64)⟩,⟨Z871,Z1830,(R u60 Z2661 60),Z3443⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3784,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1186,Z2168,(R Z2856 u103 103)⟩,⟨⟨(R Z491 u90 90),(R (R Z4022 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1471,Z2361,(R u121 Z3038 121)⟩,⟨(R u7 Z716 7),Z1605,(R u121 Z2525 121),Z3294⟩,⟨(R u84 Z950 84),(R u101 Z1891 101),(R u37 Z2714 37),Z3589⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3828,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1220 84),Z2250,Z2907⟩,⟨⟨Z531,Z4059,Z531,Z531⟩,Z1514,Z2383,(R u121 Z3136 121)⟩,⟨(R u80 Z787 80),Z1728,Z2587,Z3323⟩,⟨Z1032,(R u101 Z1939 101),Z2762,Z3645⟩⟩,⟨⟨⟨(R u80 (R u71 Z369 71) 80),Z3873,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u121 Z1279 121),(R u37 Z2281 37),(R u121 Z2930 121)⟩,⟨⟨(R u80 Z583 80),Z4135,(R u80 Z583 80),(R u80 Z583 80)⟩,(R Z1552 u90 90),Z2421,Z3195⟩,⟨Z811,(R Z1760 u97 97),Z2639,Z3372⟩,⟨Z1091,Z2053,Z2790,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456849 ok2456849)
