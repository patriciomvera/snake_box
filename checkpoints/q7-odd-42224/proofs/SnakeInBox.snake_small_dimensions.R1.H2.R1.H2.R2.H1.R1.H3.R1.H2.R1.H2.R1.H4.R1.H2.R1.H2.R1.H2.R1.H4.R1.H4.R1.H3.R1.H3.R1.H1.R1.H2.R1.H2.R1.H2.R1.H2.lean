import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (lf 11208532131) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335525) (lf 15906480269) (lf 16846282987)) (node (node (lf 117108525703317) (lf 109963645616186) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 139103053766869) (lf 1024097))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 4630683653) (lf 4630683653)) (lf 99517145063587) (lf 3837319128084159971396) (lf 1892455)) (node (node (lf 3288473609) (lf 117659019165736) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 14027432137) (lf 15906676909)) (node (node (lf 30238650343447) (lf 14362894422) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 6510288981) (lf 16577781975)) (node (lf 121506840682645) (lf 137451504287898) (lf 9298167940976811278492) (lf 3244301))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 8412490009117514285188) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 3025491222364862709779) (lf 15033794656) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1062946280693907596) (lf 14430150867) (lf 17114718383)) (node (node (lf 6715326495144419672198) (lf 126457259802696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 123709622493337) (lf 17114816747)) (node (lf 10805829783) (lf 12416589985) (lf 140202699579551) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 1053962173398220994) (lf 128108608430249)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 1071953480082866342) (lf 121510599237829) (lf 974947)) (node (node (lf 119309428007061) (lf 123159530176596) (lf 119309428007061) (lf 119309428007061)) (lf 1107986125593821334) (lf 16846119067) (lf 139105000063196)) (node (lf 123705863954585) (lf 1613893) (lf 1013431976446263456) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 8412670172895966150788) (lf 486445941139456036)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (lf 128105521160357) (lf 778319) (lf 1941613)) (node (node (lf 99516339626117) (lf 117660227125306) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 9076798001593970114710) (lf 2023543)) (node (lf 981871590655615122) (lf 12416524441) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 13221568645) (lf 647175) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 114912455614661) (lf 4353927054535982366758)) (node (node (lf 5436219409) (lf 138549740404776) (lf 5436219409) (lf 5436219409)) (lf 129205167055019) (lf 14027432081) (lf 139104127590605)) (node (node (lf 47832447049751) (lf 15302418532) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524986916) (lf 5973385241) (lf 2056315)) (node (lf 990879889489084556) (lf 33539064504349) (lf 53332690034775) (lf 3260687))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 745551) (lf 7047274569)) (node (node (lf 10403111059) (lf 17047060606) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 18143619768341) (lf 14228774996) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 1008925627905540248) (lf 16846119099)) (node (lf 14966579351) (lf 1441952) (lf 1843297) (lf 3244351))) (node (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 7315529805) (lf 15638012073)) (node (node (lf 46732801155093) (lf 109963377180726) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 972894631594852500) (lf 1007699)) (node (node (lf 7969822186296669536392) (lf 139652204838996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655861) (lf 68725718605909) (lf 69826438225983)) (node (lf 10805813393) (lf 55530236715013) (lf 7181475939) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (lf 29139809902627) (lf 98531217785703672605851654) (lf 130307766132901)) (node (node (lf 1433745) (lf 98967321215016) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 1827023) (lf 15906726117)) (node (node (lf 6641530511650192507012) (lf 138550948364346) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 48934106603545) (lf 974903)) (node (lf 33537319477269) (lf 34638576050203) (lf 139103322218653) (lf 3285391))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 114912455598217) (lf 131407143526599)) (node (node (lf 14026940553) (lf 12483657786) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 15101206673) (lf 9298226494919463764140)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (lf 270246767524872212) (lf 5973286937) (lf 8389615675)) (node (lf 2214846487) (lf 1423171021246464028) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 1679555) (lf 7047258153)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 51132995624981) (lf 16040927409)) (node (node (lf 3246879172297385738248) (lf 15301640271) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353710855362368126998) (lf 14967087323) (lf 8389501021)) (node (lf 53328528793625) (lf 565315) (lf 123710025212065) (lf 3195205))) (node (node (node (lf 7379454313395251101828) (lf 98966515908636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 14832771277) (lf 7315742819)) (node (node (lf 46732801122309) (lf 117659958689846) (lf 46732801122309) (lf 46732801122309)) (lf 11879686313) (lf 47834326425623) (lf 549504032302579762)) (node (node (lf 50031738707987) (lf 138552827412566) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 53332555767837) (lf 140204511772910)) (node (lf 123705863905425) (lf 97926090784102505085681668) (lf 15504023779) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 12080701492) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 8486430125394151096454) (lf 1062977070778040484)) (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 1342130966160039970) (lf 44535388905489) (lf 130307900350637)) (node (node (lf 7822230220957885309060) (lf 647235) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550856883) (lf 5973401673) (lf 7986667575)) (node (lf 88521223397525) (lf 102816351084699) (lf 139103053652125) (lf 3178761))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 7969930299079227113608) (lf 8781695141208057757862)) (node (node (lf 7674638256168252833928) (lf 1409103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125925) (lf 6107603027) (lf 17114718443)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 101167217918100) (lf 123709622509769) (lf 17114833147)) (node (lf 4228112407) (lf 69823216705591) (lf 123710025162911) (lf 3178789))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127004935774371) (lf 1925327) (lf 128108608659657)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 414379549934632980) (lf 130857723297968)) (node (node (lf 101715094462613) (lf 16913129596) (lf 101715094462613) (lf 101715094462613)) (lf 1107986675685277862) (lf 14967070931) (lf 139105067180253)) (node (lf 10625756950164884652048) (lf 1614019) (lf 123709890896033) (lf 3260743))) (node (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 3837174995301750325284) (lf 15906480325) (lf 15906726115)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 11879653521) (lf 4353854988144777674774) (lf 2023603)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 105181121531399715726917660) (lf 1148555360443678942)) (node (lf 1335331) (lf 125907840344261) (lf 15504007331) (lf 3342687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 125908377182341) (lf 55531981545509)) (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (lf 97318121824393) (lf 8707854109071898083468) (lf 16040943787)) (node (node (lf 99516071190661) (lf 12482895930) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 3837319124235667931144) (lf 4353927054535982596166)) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 114912724066449) (lf 16980484301)) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 53332287332377) (lf 16577781943)) (node (lf 121506572181645) (lf 137451504222362) (lf 9298154428528259072156) (lf 3162383))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 647245) (lf 7047274597)) (node (node (lf 10134659219) (lf 15302230116) (lf 10134659219) (lf 10134659219)) (lf 1062946280693858444) (lf 14698586323) (lf 140203773485287)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307680295) (lf 119311307448473) (lf 17114816731)) (node (lf 14966595743) (lf 12349472928) (lf 8265145767599913156766) (lf 3244337))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 1679437) (lf 15638241481)) (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 119311307415701) (lf 974931)) (node (node (lf 6789122479188201341064) (lf 125358553464916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 9224371956933029675162) (lf 16980476124)) (node (lf 15100813471) (lf 46734412161093) (lf 1013430876934635680) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 15235113123) (lf 1630279) (lf 468429893160960036)) (node (node (lf 9961593105864873607174) (lf 138548935098396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6789194545579406164104) (lf 909391) (lf 68726792478821)) (node (node (lf 117108525670533) (lf 123157785346106) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 1777753) (lf 1040503)) (node (lf 981886983952621714) (lf 833265998702641304) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 10000375941) (lf 1105999) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 110514274869385) (lf 135805726957799)) (node (node (lf 10805715085) (lf 139649252048936) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 15101206729) (lf 139104127590573)) (node (node (lf 84022336846697872777953286) (lf 15435874371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524986900) (lf 6510288969) (lf 8523849851)) (node (lf 990878240020267148) (lf 68723570860085) (lf 53332690001951) (lf 3326223))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 876623) (lf 7047274537)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 14698569875) (lf 16040960233)) (node (node (lf 13745439023113) (lf 14362001487) (lf 13745439023113) (lf 13745439023113)) (lf 65424633159703) (lf 1008925627771322520) (lf 2072701)) (node (lf 999887088878043286) (lf 12349472928) (lf 3579091739248066953248) (lf 3277119))) (node (node (node (lf 110512261243017) (lf 139648178307096) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707362447494) (lf 6241755205) (lf 1049465172316979368)) (node (node (lf 29139004465157) (lf 12214460470) (lf 29139004465157) (lf 29139004465157)) (lf 11879702697) (lf 990909030104334484) (lf 811091)) (node (node (lf 7969822190145161576584) (lf 123159664394326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 51133398294557) (lf 4686022498755334094910)) (node (lf 123705863938193) (lf 55531042086981) (lf 6778806307) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 55528088969251) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 1302663) (lf 100066832859176) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 1958095) (lf 16980484331)) (node (node (lf 7822122132367603810436) (lf 139650460008506) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 53332287348809) (lf 8523800631)) (node (lf 51131384602653) (lf 4501284810151336230954) (lf 139103053717709) (lf 3293443))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 128107668906181) (lf 135805726941383)) (node (node (lf 11879587985) (lf 1409091) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 118207768879251) (lf 17046683715) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740181) (lf 123709622509781) (lf 8523833451)) (node (lf 4228128799) (lf 1423205656064114716) (lf 140202833862875) (lf 3162395))) (node (node (node (lf 40134926016521) (lf 102264782405656) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 1794253) (lf 57731139051561)) (node (node (lf 15944596496403) (lf 12080242740) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 46734814781461) (lf 16040730801)) (node (node (lf 3246879176145877778440) (lf 15302516836) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4353683833214512447510) (lf 14832853203) (lf 8389500989)) (node (lf 18143888220177) (lf 581699) (lf 123710025179345) (lf 3342661))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 26940786663433) (lf 15906513101) (lf 7449960547)) (node (node (lf 83418980732527781374738436) (lf 123157516910646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686289) (lf 4353854988144777773126) (lf 2056439)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 68725718556749) (lf 140204511772894)) (node (lf 15100813465) (lf 97926681079912863791333380) (lf 15772459235) (lf 3244383)))) (node (node (node (node (lf 1409359877) (lf 12214255623) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 1187857) (lf 11274936360) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 1237015) (lf 1597519) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 48934106505241) (lf 17114783975)) (node (lf 88521223397517) (lf 138001260044443) (lf 9298167940976811344076) (lf 3211529))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 8560226109437932765320) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 1695916) (lf 1204243) (lf 1204243)) (lf 792728653582860428) (lf 5704933395) (lf 16040943791)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (lf 828761849185206420) (lf 123709622509721) (lf 16980599019)) (node (lf 6375596055) (lf 69823216672815) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 79791760605864921497911300) (lf 10201194520) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059377319) (lf 1794243) (lf 128108608659625)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 396363501956268052) (lf 130857723101360)) (node (node (lf 119307817394327) (lf 17046683727) (lf 119307817394327) (lf 119307817394327)) (lf 1107986675685277846) (lf 16846151899) (lf 139105000063196)) (node (lf 10805829789) (lf 1630403) (lf 1013431976714764496) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 109961632350236) (lf 95118293049477) (lf 95118293049477)) (lf 3837174991453258285064) (lf 13758931085) (lf 16846266603)) (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 1450153) (lf 122610110881991) (lf 2056419)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 123709890978005) (lf 1040509)) (node (lf 2617548835) (lf 112713432342661) (lf 15772442787) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 7822338331541218279556) (lf 59930162274341)) (node (node (lf 647185) (lf 123155772080156) (lf 647185) (lf 647185)) (lf 128105521160359) (lf 663631) (lf 15772442795)) (node (node (lf 117108257235077) (lf 13893058618) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 12416622745) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 10000343173) (lf 1597575) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 3837319128084159971336) (lf 4353927054535982596134)) (node (node (lf 3288604689) (lf 125355600674856) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 15101206733) (lf 16980484269)) (node (node (lf 47832447000599) (lf 15033983072) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834773) (lf 5973385289) (lf 16577650871)) (node (lf 720662262378037388) (lf 1126002723126591642) (lf 9298167940976408625308) (lf 3211535))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 745549) (lf 57731273498697)) (node (node (lf 10403094675) (lf 15436447846) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 14295916691) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307680279) (lf 123709622395033) (lf 17114816699)) (node (lf 10671579287) (lf 1507504) (lf 9371954918371161129118) (lf 3178813))) (node (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 5436448837) (lf 15638241449)) (node (node (lf 29138736029701) (lf 102266795671606) (lf 29138736029701) (lf 29138736029701)) (lf 167129056133136) (lf 990910679573217476) (lf 974899)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 1810525) (lf 2089087)) (node (lf 10805813401) (lf 55530505183301) (lf 1859683) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 8338730055520019054755) (lf 56630687899719) (lf 486445941139210276)) (node (node (lf 1187975) (lf 139648446742556) (lf 1187975) (lf 1187975)) (lf 8560118009301034123428) (lf 1712335) (lf 68726792429645)) (node (node (lf 117110136348821) (lf 125356808634426) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 48934106603593) (lf 974951)) (node (lf 1286173) (lf 1531963) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1695879) (lf 11074117765) (lf 11074117765)) (lf 95119098552453) (lf 119311039013063) (lf 131407277777095)) (node (node (lf 14026940557) (lf 12081004596) (lf 14026940557) (lf 14026940557)) (lf 1053937981860438178) (lf 123709085524113) (lf 130307497500845)) (node (node (lf 84023517438318590189256710) (lf 15436636262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 252230719546621972) (lf 53332287234073) (lf 8389615723)) (node (lf 990879889489035404) (lf 68723570860061) (lf 105785658228184424664121374) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 11543969816) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 12175328519692063703106) (lf 57731273269289)) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 1744981) (lf 16040960209)) (node (node (lf 48929945346057) (lf 15033172047) (lf 48929945346057) (lf 48929945346057)) (lf 2287648496959042666518) (lf 1794139) (lf 8389615677)) (node (lf 1318945) (lf 12349472928) (lf 123710025212121) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 92369446043676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 7315497029) (lf 1925227)) (node (node (lf 46731190509573) (lf 13893025846) (lf 46731190509573) (lf 46731190509573)) (lf 1450159) (lf 990910679573102740) (lf 811059)) (node (node (lf 7969822190145161560200) (lf 125358687682646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 53332555767885) (lf 140204578824415)) (node (lf 15100813469) (lf 46734412128261) (lf 7181492323) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 1409031) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 127008023060679) (lf 130307497435301)) (node (node (lf 1433735) (lf 102265856147496) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 1712209) (lf 15906726061)) (node (node (lf 7822230220957885309074) (lf 13422362691) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148170915) (lf 6510288983) (lf 7986798679)) (node (lf 3394471143134332141588) (lf 4501275802401721630746) (lf 121510330736797) (lf 3326211))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 128107668971721) (lf 9076870068535266394310)) (node (node (lf 14027071633) (lf 1597612) (lf 14027071633) (lf 14027071633)) (lf 97318390292621) (lf 1728595) (lf 13503584176538449985582)) (node (node (lf 100615985504407) (lf 17047249022) (lf 100615985504407) (lf 100615985504407)) (lf 101716973625493) (lf 119311441764553) (lf 8523833435)) (node (lf 6375612447) (lf 34638576148527) (lf 123710025195679) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196643) (lf 1925325) (lf 7047028777)) (node (node (lf 29138736029715) (lf 13893009460) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 51132995510293) (lf 15906709681)) (node (node (lf 3246879176145877762056) (lf 15435874383) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353710855362368028694) (lf 16846135515) (lf 8389369917)) (node (lf 53328528777241) (lf 680003) (lf 123710025179297) (lf 3211591))) (node (node (node (lf 1207006482650996740) (lf 102265050841116) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 31339370061861) (lf 14027432077) (lf 7449960491)) (node (node (lf 99516071190675) (lf 125356540198966) (lf 99516071190675) (lf 99516071190675)) (lf 1450157) (lf 4353854988144777773078) (lf 2023651)) (node (node (lf 10404369013426501156891) (lf 125359358771296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825639449) (lf 51132995575837) (lf 140204511707358)) (node (lf 15100813457) (lf 97926681115943859833552900) (lf 15369789603) (lf 3277151)))) (node (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 1646665) (lf 1062975421309026468)) (node (node (lf 1140957193) (lf 13892911144) (lf 1140957193) (lf 1140957193)) (lf 102816082665643) (lf 12396644407632502292496) (lf 16980484325)) (node (node (lf 30238247673875) (lf 14228676692) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 5973401625) (lf 17114783959)) (node (lf 121506840682651) (lf 102816283967642) (lf 8265136760400524181660) (lf 3227913))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 8560262138234951729288) (lf 9076870068535266164902)) (node (node (lf 1543675923) (lf 14228488276) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907620) (lf 6107619411) (lf 17114718439)) (node (node (lf 118209782145171) (lf 123158724870216) (lf 118209782145171) (lf 118209782145171)) (lf 99517749035156) (lf 119311441666201) (lf 16980599003)) (node (lf 6375858207) (lf 69823216672799) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 13892780056) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 1925315) (lf 15638257865)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 414379549934518292) (lf 130857454665904)) (node (node (lf 119309428007063) (lf 17047347326) (lf 119309428007063) (lf 119309428007063)) (lf 9076626847213796245654) (lf 14967070875) (lf 16980590828)) (node (lf 123705863954589) (lf 1728707) (lf 1013431976714764448) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 10469629980) (lf 112711552966797) (lf 112711552966797)) (lf 3837174995301750325256) (lf 15906611405) (lf 15906726059)) (node (node (lf 117110136283283) (lf 12482797626) (lf 117110136283283) (lf 117110136283283)) (lf 11879653521) (lf 135804250415255) (lf 2056403)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 12416639145) (lf 139103322218715) (lf 8523849825)) (node (lf 6644080675) (lf 125908377215173) (lf 8634112179769926238370) (lf 3162479))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 8412634141899923931268) (lf 486445941139456068)) (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (lf 101716168319113) (lf 647239) (lf 9224444023324234498218)) (node (node (lf 117110136316053) (lf 116560715481146) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 9076798002144061472918) (lf 1126035161941164210)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 3837319128084159954952) (lf 4353900032388126785574)) (node (node (lf 5436088337) (lf 126455112319016) (lf 5436088337) (lf 5436088337)) (lf 102816082649251) (lf 123709085556881) (lf 15906480301)) (node (node (lf 47832446984211) (lf 15301640259) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 48933972287513) (lf 1144050110474928310)) (node (lf 990879889489084564) (lf 1126002723126591642) (lf 1826911) (lf 3244303))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 876621) (lf 57731273498665)) (node (node (lf 12013707411) (lf 16912842876) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 14698602707) (lf 140203773452463)) (node (node (lf 1253401) (lf 14227767375) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 977398781112287384) (lf 16846250171)) (node (lf 14966579355) (lf 1507488) (lf 9371950412022486253726) (lf 3244349))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 6241787981) (lf 128108474212521)) (node (node (lf 46730922074117) (lf 13087719478) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 990910679573217428) (lf 1007715)) (node (node (lf 7969822190145161576596) (lf 138552693194836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 53332555817045) (lf 8523735103)) (node (lf 123705863938201) (lf 55531042054213) (lf 6913040483) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 10469212167) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 98530627489893313900199942) (lf 128108474425541)) (node (node (lf 1302673) (lf 11544100904) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 1695943) (lf 1639370194860933196)) (node (node (lf 117110136283269) (lf 126456320278586) (lf 117110136283269) (lf 117110136283269)) (lf 3691405331) (lf 5973401685) (lf 974935)) (node (lf 51131384569883) (lf 34638710399019) (lf 123709890863261) (lf 3260675))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (lf 125905692598437) (lf 128107668906183) (lf 131407277777063)) (node (node (lf 11879456905) (lf 12215222326) (lf 11879456905) (lf 11879456905)) (lf 1053944579064430763) (lf 14027399313) (lf 139104127393965)) (node (node (lf 84023517546408279781031942) (lf 16912449603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 270245118056103956) (lf 6510288921) (lf 8389615707)) (node (lf 1302559) (lf 68723570810909) (lf 105785658223678075989245982) (lf 3211543))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 1695949) (lf 7047258185)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 51132995625029) (lf 16040960177)) (node (node (lf 3246879176145877778452) (lf 15034081376) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4353710855362368127014) (lf 6376087635) (lf 68727732019293)) (node (lf 18144022470681) (lf 1597507) (lf 123710025212113) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 11544002588) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 14027432133) (lf 7449976939)) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (lf 11879686313) (lf 1761367) (lf 679987)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 68725987057749) (lf 1148555360443678942)) (node (lf 10805780625) (lf 55531042021381) (lf 6913024035) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 1409159) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 7896134315035445444742) (lf 1062977070778040516)) (node (node (lf 1433759) (lf 13087604776) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 7822230220957683957892) (lf 13423370312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170899) (lf 53332287348761) (lf 7986798647)) (node (lf 3394471143134332092428) (lf 4501284809600976371738) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 8560262142083443769540) (lf 9076870068535266394278)) (node (node (lf 14027202705) (lf 13423181896) (lf 14027202705) (lf 14027202705)) (lf 95119232770189) (lf 5839167571) (lf 16040943847)) (node (node (lf 118208171548823) (lf 13422420040) (lf 118208171548823) (lf 118208171548823)) (lf 101167217918116) (lf 119311441764505) (lf 8523833403)) (node (lf 2080595991) (lf 34638576148511) (lf 140202833862871) (lf 3178785))) (node (node (node (lf 79790579942186610048679940) (lf 13087473688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100616656707747) (lf 1794255) (lf 15638257893)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 414379549934633028) (lf 130857723298000)) (node (node (lf 88520954929301) (lf 16912449615) (lf 88520954929301) (lf 88520954929301)) (lf 828762948696850582) (lf 14832853147) (lf 563017030879117372)) (node (lf 53328528744465) (lf 811075) (lf 123710025113761) (lf 3227975))) (node (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 26940786647049) (lf 14832738501) (lf 16040960235)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 4353827965996922093590) (lf 2023635)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 68725718556701) (lf 140204243271902)) (node (lf 8264866511433774596240) (lf 117111747322053) (lf 15772475619) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 12482723847) (lf 2483200005) (lf 2483200005)) (lf 10773348927598900822020) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 2214731785) (lf 116559507521576) (lf 2214731785) (lf 2214731785)) (lf 129204361732267) (lf 123709085556937) (lf 15906676941)) (node (node (lf 47830433718291) (lf 14362001475) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 53332287332425) (lf 17114783927)) (node (lf 88521223348365) (lf 137451504287914) (lf 9298167940976811344028) (lf 3178765))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 14362706006) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 5839151123) (lf 16040911023)) (node (node (lf 118209782210711) (lf 125357748158536) (lf 118209782210711) (lf 118209782210711)) (lf 101167217803412) (lf 123709622493385) (lf 16980598971)) (node (lf 10805829787) (lf 11732696719070832476190) (lf 140202699612319) (lf 3178801))) (node (node (node (lf 110510650499205) (lf 116558433779736) (lf 110510650499205) (lf 110510650499205)) (lf 127005875314855) (lf 1925339) (lf 15638257833)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 117112149942421) (lf 129757943038128)) (node (node (lf 119307817394325) (lf 117661971955796) (lf 119307817394325) (lf 119307817394325)) (lf 1107986675685179542) (lf 14698569883) (lf 16980590812)) (node (lf 10805829785) (lf 1859779) (lf 1013431976714698912) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 13892812828) (lf 918820095555379332) (lf 918820095555379332)) (lf 3837174995301750308872) (lf 14832738445) (lf 16040943843)) (node (node (lf 99516339658901) (lf 13087752250) (lf 99516339658901) (lf 99516339658901)) (lf 1450129) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 12416639129) (lf 123709890977949) (lf 1040481)) (node (lf 3615787041520735256611) (lf 117111478853765) (lf 1876069) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf43b180d10aca137259cc52507ce1ce449a895d14f6118c499884512b61cec107878b0c1a223434487e2966f08ac4644b35827a0d723c6c71111f51e2e593860b01da036c37585e90bd6000c26b878b0ad61e343f0c7e108992cce3448b318aca1d8a597c56516492cb62f38606965704e42824b2981de15c45924b278c161bac26d4b258a3e2c82591c5a70b952c861f384dc963f075458d4b1d8a4e2c6e02a815495ff1c344c2432f8e7224d44ae8a7b16121ce457f832e9633083c1964b178cb6186258ac0e909b50cbe39c88e3065e25cc58a873f12260c1444683a913392c5639c86ff0de60d8c1b4837511f621ac589c13906b52c4626c857112f52c3e1ba899381d20cb2197c739126a257439d832f01de22344c987630e7224d44ae8b0914f52c360f28763090206b2197c739126a257453d832f16131abc464432f896e143c26d87390e7e244c182873b126a257453d8b09096e1c3c1974b0b8cd21b7a4d3c9a703e6151453e4b0992ba24d41d4888d160f2324582c99316071abc3b1432f87c21ca437d86f1065e083c301861d130126b639c893512ba29ec39d86fd1359095e12b83589603100430e4aff926a1cec4ae87e393261d8a3c8c44d0f221f8a57ec07d05852bee185811d02421c4400187870f121e940458af984920ed41a74af78dfa0fdc29a84e495eb0b6c10382b095e70154298815095e31bec2f989a70eb52bbe08d814e95db1d5c373860895932b2411a82910c32186c23c802908092bae1b1836d06e60ddc47d88e310d60c44574c13906b92b9e3b1875d0e76269a572c5f10e42105432c863a938f1c5c4e34ae386060da41954ae1807600f41a94adf89be101256ec647049a09e256dc24d0c9a09ea53cca790eba11dc53d4ad981d20cc256bc31907412b5623e867d08c12b4e2ab818895a307bc17c899e8f971ea440187ca959f08d414847ad81660262079c00301e61e0c40387ac959b10042724acb8be20ff432c861a959308d4201861a958f1af438d86dd0fba16ec3bb4ac5826a0262561c5b30edd2b0634885f30c2d2afe08284e8957b018c1ff843c95771bec3b849ad935a2ae2528c73914a12ae61fb84e48fbb0bfc176809885b302cc16c80988f0b1e143ee844c956f179c3044ab590121e1a559c41b0cc2105a558c30507560cba53cc7630ebe1a4c3518a78955f105452787010c752ab633786730c0d2aae0e3855d0b892aa625b84f4954f108c0518420954b03a4293832b0dde136a551c6c105d61b72550c71307720d4254fc1f307992a7654d809902f20e8254dc29d073d2a2e14e8a8a953307b41e54a9787fa185a54ac6fb0ec12a4e392835a95231f7c2264a8f86220ce2546c5b70e3a1dca545c17901312a2637e8502950f15bc26e4a8585420e92541c1bf07412a0639c875e94ff1c042734a7d893e178a53dc73b14f31cf42304a77895615142f14a758526080414a4a7384b60262538c2a1057929be178822f052929b6190831f002d29ae2f8861694d3089419e4a67844a0cda532c69d0c31298e34485650eb5298617886a50dbd297e115833694bb08ac178829494b71c7c1ad4a5988f211dc3ad4a578d82026252ac7390eb5294e355875a94a31af43b847d990061f62527c4150e421412526c6f30741292e1fe861a9493095c18d835c948f1c7c3b84a458bce190c3054a43802e29061ec83db087928fe15d82bd090201fa51ec25b06af0d5c37c835e94770ba404c4a3984420cda51bc315066d28d6352875c9467130c2734a31887e10f42378408945f1d743b1873b135928b60f98164941f1c042fa8a0f09d128ae25b84da94531a8417a8a2789561b7a512c71d0a05288e20a863a94430c5c50fc0f506710a2e177822b07060a2a50ec6ab0eb9286e2a180f702d128662b8852109b9285e11588c2923b247400b4a158e021392509c82f12920262508c4ab0bc5283e07b8016941b13140674a0b91fe208400b4a0983e625d2503c2fb0db1281617d86dc940717ec3834a01838e06224ffc08b089a1e9440487de93fb117c2d049fb87c213a24fcc58b09cd27de2cb875e93eb1ce43ae49f38b12139a4f8c4c10a0927be18b80fd067127b639f870693d70714064814093d3165c3b049e7849a189217bc6a105ee0b0c05686de93cb163c2bf846093c7147449d49e1898213fa4efc0f7098a139a4eec313066d276e3258940939f0e144e783ca93b30b8c36886cf04f2083c30c49d785f6077c1e549d5821a0cf24e9c7170c4a1bb41a949d181620a3a3d5c7db0f2f022c3cb87aa939f077c0f78098939b081c13649cb85ea0f224e4c1e303ea02624e3c24d069d271635082390c31270e10c832893830c1419549bf85860b0410182b0937b0e0c1e242fd8cca0bf414a80b10dbd26ee0038011048126e6001808b0f0e20243d249b7800626d63c6878a93670c1419449b1898e14224d7c303065526b62c0859308c126ae08d835093530c0c1b4832c934f15f42c68460934b034419e49a3800611343c588050fc126862c4875a933f0e241e6499d81de0caa4cdc781128526663a0874308c107760f581dd0131265e0f683c8932b2404486890707ce135a22ec45d002d264e2c2859908c1264627a86ef06a1263e4c785150a5624ea4c7c96b0a3224f24c6c5150a5e21824c5c95f0a2a25824c4c3fd09c9) (ReplayFast.packedGroup 6 0x2ec62278457176206342d14bc789562f8c5e385e10b6e24823bbc529099a023404a880d17821dda5e3c2f509562fb44f2830317c62eec5e488828e9b0bd42558bed17420c0c1b4874d1252254c4f28bc9110d1d3617a84ab17da0c8c5f58bb10e9a20944f28810976312ac17a8491174a21fc33481ed079a17842a2838a8e9b2fac17a84ab17da1d344cb88788e9b2f8c2b28beb09562eec5e384b7169603a43a685510afe17842a288488e9b12ac181871117861184334865d0b1e2ec44448bdd0bce1d343784bed8d722f9e34a86da978f12ac5f38bc711052fae1d78be981de2b8a5f3c6410cd21974450896f17cb08645ee8753156d2eee29c8bba97c717445f0c9c917bf1b043ba4bdd86060da44e14ba18ef61e04266874b17412f6e07484d897b303a45a54a898e3a16dc29c8a890ee52e8617a86a10cc61b7c5d28a29095e167c41b897b1742076c1e44bd7882a13fa5eac4b70a1e135a5e9c2a30d0d2f461d7832a979f08641964bcd8dd6134c3054bcb8266140a5e4c3af13392f1e2bf8bc294e70d6c1ac813514e52f16332861e97871b7436f847d0cee11825e0c1e503e6167a5dfc5530aa213fa57fc70b15fd2ef623b8471086d2eee38e85b70bc211c44cc877297730da41b98892976f124c248877497671c6c35e865d176e2ee45d985f1091e2e125dcc6bd0e362edc5d9844f091a116435886d6976f0114023863c97671af45d98ac6976b173c2dd87dd0db52ece2e787749763225c4f2886c93b7276c32a8649114d2ebe1ec83db086d276e4ed8898975b1f745d5c5bb0ee92ea60f985450bc216ec3ee8041008e10fa51dc2f914752e9e09c816a8eef142c28785e1092216dc2dd883301311dd63bb86f30ee92e96249848d0db92e8e25b84f688a3114422d859a9743026436086d90db6198c23884b28b4b198c30b459f8b4a114c2cf4acf80ca2b3a5cfc11b0a052e762f88b8497370bec1e54b99904202625cbc74511fe26625cac68305592e4e2928b26972305f40d34b8f897a16a42794783900e1e0c0014b8d824a05425c5c3e109ad2e2608e81508f3b20143ce4b879332291a5c2c71b0d7a18d25c1c71b0bf21c1a5c0c6ff0ee12b5637e83dd0ebe1d742a98ad496ff1a8c3ad4a3d86fa28f25bec2ef07892dee23f807e96f303bc59bcb3706552dde27584ed098215225bac383067d1f9e3f3844c96e703841954b7186260cf25b7c30306a52db637b84e496d7165c2734b6981c22d9e1d4832a96cb130429a84e696c7126c2124b6189d21c1419e4b5f86762d7638284e896b703840aa4b5986ea03a40aa4b578de60d625aac3e709b52d4e2f685ef13452d462b784d8969f1ba426c4b4d824204744dc4b4786060cb24e0c3ab13812cf61f38b2c96730cb459bc6ef09b12c7e121827c9623049438c8350961310343134b0785e60b9c04c4b058d661b6a57dc52d163d26b639c8171135a25a253dc125029d26b62858531135a25123d2c7a5011528be39c895d126a05c44b48a7b161228ba575c5e70c452ba6083833895cf043419c49a789d6034419547df84321e2e070832c8f131bf42f1846f09c9118e0e3818a865f097c1ac41718e720cbc37f817111560e0c59b833687231bfc37980c306b505c619786ff02e20d8c19b83390062034439c8b39128a24d44ae8a7b108e1cec379837710d603fc07a888d002e080457589730a1e12dc4d38b1084e715c426c4171865e1ce459e89810ca224d44ae8a7b08c61cfc4898933108a256c39d87290dfe0e4419e833701a20de41c288fb10d614a41398171043623243578b05042622341c781d515ce25ea1c7c155029e014457d417184fe05c413c4273865e1ce459e89810dfe0e4419b838510d60de447d833d01a224d44ae8a7b0e7e244c499884512b61cec1c7897b04e61f7c44642738a52075450c815507de09dc139438f92ba24d41c74391865e1ce459e89810ca224d44ae8a7b08c61cfc4898933108a256c39d820f0f122ba41bc838511f621ac29487df111a1e2c1f7827312f60e3e5848ae684e7038c2948711061607542b88155029e136413980a115f61bac1a781ff071e0e440ca4ae98e722cf44c086510f121f8e17183c48fbf257449a8b068f131ce459e8981041e0cbc394873f122624d44ae8a7b08c609fc13c87e302e324cc422895b06f20e1447d886b06161c44124824500a2012c57d8351076e022c3d287890f0e1f7c00180d7097603040b886f10bd211323f1c739126a257453d832f041e09e413f80490dfe0ce40188ae90d46034439c893512ba29ec1978b4916722514266873b0fc61d8c573856508ee25ec21d84410a422d2c4b9853d082a2d1a5a4c47308e21d8a574c32f0dfe0ce40688739041e2cf413c82431672251449a895d14f61cec5a489a701fe25ec44685210ae22ba44b98b4b896e1362574c73913021bfc379865d130a2b7457488fa96930cbc37f833900621ce459c8945099a24d44ae8a7b0e761a8c32e87e3168f26145a38112967b0cbc39c8b39128a24d44ae8a7b0df61aa41fc8b3c968f1bfc3798243049a23ec5a2c37906ba030c19c4b4384660e0c19b4b4184720cf259fc6570c312ce639c893512ba29ec59c89810d520cbc37d876308ee2cf630e823911912cee0718b1e9673193c39c852507ce0cbc49a895d14f62ce446486ff0d5e)) (q (ReplayFast.packedGroup 6 0x2bc2557c721155d2c362cc8b0c93af0e244eb4a7783e629da5d0c90517412e0637c8b8095bf0f6456f4abd8a862af255bc643156d2ace1ed8ab295370c6454d4a69862a29a2550c30b154129be3328a6e9453198c514412b807604aa129c03d04a51ad624586b487e70f441f945af891216ba2d6c4890b590fd61e883f487e30f441f8405b8072016a02cc03900b1015e01c8056882700fc2094411807e1042207c03f081d1276242849c825f00ec097412d807604b216cc49305b1299e18a8a66880b0f642024071808201c2036c04100d901be020806e8967123425941438086050a0a2c043028905060218140939b0b6c4e6426b808a09aa134c04504d1099e022826684db0114136498b97ea262a2e2c4910b89101e1ec84068bfb0f7c2fe45c78922171a2e1c4910b85106e1ed841a882f0f6c20b46c989261b2220cc3db08312e5616e8b949557124455549eb808627aa625c5e70c49312648786491201311e2db85dc988b1c8420a8634988712dc620c12509e91ea63d4808a956b000c55a87ae933b0c0c4ce4b798aee2de261fc4bb0de130f6092835298771bd430e425d84ba0b823c3c787000530e6126827a986f0a8c15e4c358d661892619c3e7084130c61f3860c985f15bc616c521167130ae2fa820c984f0ebc2bb8b36984b1bb43044bc18c122e1e376832c93cb16dc25585390bb526d62dd85df0da61dd23dac2a1073d11463a3839e889f0a8c106417382e6000c4da87b48343113c0d08451109906860d0844f13ca21bc07783af0aca2e1a228c45103412e1e2948c2693cb22ec45a87810ef62304464858f13ca1ae45c34451899a1d2c5e0859e889f068422882f5089d3076287852910c1306e392813f06b5306652d85a38dfe1dca2cfc37f078d113e3a584cd089e167c2b28c190ef630946068c1b0ba230ac60e871f0eea1dcc5ac86ff0b46308423e847f13920b741604c2b86fa30ac38f87730dfe30841ac825b139130ae435852901d2309e1ba8b3698371d2c2668c190ef630942cf83cb06c60df460e871f16b2168c2388c27183530a618289989837159460d4c278a16143c29485e10b6e218260dcc0d183603a459b4c1b9092306c4294c1d8ef63072612c44f0b3e0c641e48bf3184227242d1829d184711f423f82c0932b14a44ca4c2180860114423871f06c1307e37f8358983b22ac489888d06e6306e07789c0822f003402180050082045c0b14c198e9613345e08c1786fe0f3260ac6c10db511463bb845098270dd41b9884a982304e42804b99920a2e625f8c31917d71d1c152839e933303a4195445193320bd422849998f0220da228c1a10ef61d2c2668bf108a20f240f481db17d6026438f86c10ee22664605c47108fa1b6a5f5c78112f526560748b38929f1a8430f41a197d622bc1b483030342253a21dc7470cee19f46058770834306845f588bb116a279421d88b70a4a205c2b284cd182222c41d5877b11921ae44ca8bb50ee926563448691132930465f581a1117607b440b8bb1181f1dec4644bb197620f225f5c1a1099a1d2c3bd8777089e2fac40e8c0f11f530261b183cc97d73024606830306d22fac608899d102130463a584cd089e303e5f189ca932b1d5c3748731132930361d783ab10e9302617a8c0898171be41cf4c098e9613342278beb0e8a0f242e881e317c61dcc00686f917e6301e0c483a0980b03a45714c03979a135a0d0c1a10f0223025d8c74505da1f740bc839d07421be418f8b950ee10686266874b0f0220dc479836905ea2ec443180e90342166e4e0890a8343167c1e481e90342166a5d8c2f50e962ec2600c6bd0db11ede3db808a97ff1494290893c8f6f1e8c40387b697771a84117861e91ff1b0c3b8450791fe2eec48445018a021bdc283444f889e115c2d14bfd8486093457288c48f970efc3e5808a8f53200c3d44bfb8d7a2aec5c2459b8b3e2fc42cd819d03b602641d1c29d073b0e8c37f839c8f1b1c2c3c64bf98a4214a44314a8b8432230a2cdc4510b3e29b4545847d0b352fde18189c697eb1484287896a95172fc4228859f14da166c23f81a515160b02536c55717e6069403d8a6c97e715542ab83a097e3113c22b859a97df1c3c38888f097cb0c0c1a74bc385ea0f325d7cbaf17852ece1b4837510a110261ec840896f30ebc5bc4ba191fe279443a4a578cba1af436e443b8aca1e043bd843b115e23ec473881d11da23cc17a8be309562fb45dd89e511e221cc3a6c4b70a1e03bc26c443b8ef61e043a58369060610ec46488c1176623143a6894f979221ba3a6c4ab1176205c45a857f13ca1ae45d688bb116a2f0c36d86410cd2198c344888f1186086455b443b8ef61e04266874b05ea1d342cf8837129e25ec21d8471095e166c2a883c90eea076c52b443b8e9613343c08ba112ea0bd421d852910c62ec65e083c896b315542a8877288771e0417a877b12f62ec4388843b0cd219744518be512ed10ee17a8bb10dbe1b7434486b30d7a25dc1e285e7156e188c303821908160f84451843b071201244318b59178f07341e44bb18c82190c36e86bd12ed1d365d083690ef613343a5832317621d344c08bc70ef615fc5f5cbeb11192f1e49a84ab05ea0c0c5e18669115608643bb888d075e0ca23bbc2f5132d1d36191874b099a2ec425583690e9a142c2878777178d) (ReplayFast.packedGroup 6 0x189435987709a5f2e7435e8d2e9a670b7c1334d318472253a697c4fb0ee934b61f386531a57181c37584d69a530ce419f8317062a08e4693c23d0fed347e44481091a3d28ae09e84c9149d14462888a2a969714445a54b518a462d42692c30b0772271a691c3b7076a1e4a690c69f0d2231ca68fc88901f2202268ec5f11389325e24a8c969a37241441089b49a331aec36d4d17821203e44164d1585a20b2c13c4d138bd2181a57cc30b15f131de185812118ed344637586269a1f1ae43a0876e9a1b108449b4d0b8fc217ac4db4d09869209f21d8c9b70f8e0ec23fdc3ef04362c9a347c2110f0d0e5e1dc8396889b1a3c22687fa9a0f02940aa4d058972135a681c05508453406298893899ff01542124cfd9542232267dc31710f133e61ea83d109ad206e570881a999317ac6644cf7993e2ad44ff483992a2249c41c89fe99eb131c3834cf38ec61d7c35186930e7a2272678c1710ebd1efe3df82e4936b0f244da87dc99df0f2417a88c699db16dc2ef4ceb8bea1872674c6630809325e02a8c9699cf012c10d827e99cb07540a74ce380fa120a63bc3b706a125264ac80150016004c44b491b9292246a42ec73d0e7621740058c7699c331d44584cdf8d3a1d6a66ec73b0e7a254e34e895299b712942ef4cd980a2074c0aa4c7d8d4a31fa4a9c9530d4600540058c7c99a71a946694cd78d3a2372554c70f1551335625585de99a71a744614cd185c60f22667c8ad0d5e1a6c41743bb877a0eec3d24ccd8d121aac4868ccb84322f02664c2130c11331e1888379066d33160dc814e998708644d44c7790ba1cec39e8c768af31e442bc4cc184f2007413e4cbf80aa09ea65ec5ef0c4d32ee01d803902a532e61888379067132de0258154996b0f741ef87068fdf11b426e479189b211ac26d45798f221fbc2bc4caf92ea08e44604ab587aa0f4426d47b7956a04ba0ecc7b703b12a5654a861c913b22746574cb38e761d82658c237067d32be005801500261ff2656c4b90ace13622d2c3f90b4932ae1fc86590c2d32a630482790bca090c31b491b8016246a3cfc7850f3d329e121811b06c132962938c88994712dc1394c71801631c2650c4a50dbd327e01d803902a1325664a8504993b179c32386088fdb12743ca87ec91ab1aa434b882f91aa20ba64dc0d11933046c0a84c9787ce109a476c8ed002a002c0098878992b04fc2e284fe84e7148c0718272992708e419b4c9187c2182a647c5670ada1f9a646c7930fae1042645c717049a191c2f386269913194c1f38b2698e7002c6394c878d4a1d8a642c05103ae0552641c36b02aa053c0288b4c9903012c13d40c1897604740604c7f91761a8c63cc00b18f131f6009880498f712ec26c482f802a004c005882e98eb241463d8c748f7b0c5c07c8338853319d4001c0030f7a0a6263dc75f0ec61cec39e86af001531e600980150fed31de00a801310ad31d63af87630e761cf43578c73802a004c5054c71802a004c403491b802a246a637c249048a2d323d5c4870f56104a636c6890c1131ae30d861908f21012634c713069d319e38d86c30c6931964ba86511145318e37e84e698c312c42f14c5f8d8617dc3434c5d8542114400a4beb86422fac0094c5b86422fcc2ca817d00261d1c1d04c5990ae14744084c5790d614bc4bd4c55802e14bc42b4c53931a25ac28e886298a31d242b14c4f90d614c44a249e3989e278c42c4c4f8a3214c44304c4d9886218c298893c988714bc295885897eb1404281872108312ed62f9870697630c8418f845a95bf0c1c18489b6956711ec2754a9188fa11e42754a4d8e8a0e7a4e6c745074124d617382f3125124c637c8a4c925b0c845064929813205e41ce49258dfa13a2490c70509d524764368219110d18f618183508c7318e437a863c830b061422d491b802620b248bc705063e239e1ec84ea919f00bc03f4507920a141a45ac71917e9005e41b8016912f210c4674857901a215a43cc81d116920be40c8896905b20bc48e4811906621e2404c83f1011201e4088806900b20ec4024803908e200a3fec8130ff91fde40b87f68fcb209c3f2482380662b7a247c48f1565118641684608f9b20ac3e643db808e0f6a1e7c823079d209602289cc8837123c20d4417891e105a20cc48f0831104e24384128823121c208440f890e103a209c3d3082510461e98410881f0f4c2074461904a118200ac01508c1002e00584608027004c2304017924a005a467c931002d215e42b8016916b239c00b4897919e005a43cc921002d20264968016900f21e400b48059252005a401c935002d1ff644b80168fef22d400b47e5922e005a3e6c91b002d116e22d801687b70f6c00b43cf879e005a1eec3dd002d0f661ec801687bf0f7c00b47958f9a1e52226c7f70899000e3fb80028f1f200c3c747d7900a1f5a3e8c80915211e1e40487868f6720243e8408b900e022a3d3c8070ff91e8e40387b2889b1f94226408b8f46022a3c9c7a70115000e3c980028f1f1e3c00147958f2a000a1c7c36d071d29b622d8a6c892312445da4baf93962ec2539c38114e52ea62558ba8974b2e945d74b4d80762d32564c00b15912a7618c8a9c96a70f5c5a94b3b8a3e2cea579c50f169529e61ec8a7894830ddc5794a0f87be283a518ca4114612fd62888c428f13161c3c44af187be))) (q (q (ReplayFast.packedGroup 6 0x225417d8d34958f1dec3ba891291cb141c4838a8f0b46225441089050f02242c3bd89130c42273c4848901081a1464624870d0d661b043118ac71392179437585e70aca13cc48685a70cca177c24a86cd1b4610822d1c821120a1e04485877b122618844e789091202103428c8c490e1a2e8435986230c521bac121824d09e613dc47285a702361c7c2d1836097432084482878112161dec4898621139e2424480840d0a3231245d0890d175212542528421172e0f843ba87710b9e174c5b64ba9920a20845d48bab0dae1b4436d4bab920a34825d4c5b30ee92e8613786211892240438685ff0bce2adc335862704e222c421282f5092a1b72547c821120a1e04485877b1226141c483853f09562a3c2ed85e30b7616cc4e487dd0d8234d2547c781121612ac28389070a7e2084482877b1226161c2bd8be318e6178435c85bb09221f7469649cf8e3a16dc29989e1083212ac2f08be30bb5141e3bd89130f02242c4828821139e1f740f185bb0eea1b4c2ef85650a0e242454687290ead141e3c0890b0ef6244c54789cf120a20843ee81e30b761dd436985df05f6225435e890f0c961ae45d085071202159438686b3081a2b1e31186e70ead141e2b2890510421f740f18ba91756141a4e7ca8f0ef6244c3c0890b139e16cc56384ab1a5a1b7a563c5b7121212dc287870f0b6616ec2d38905104224045f08ac7121e335620684f297c3240448288210962129404c8b9718e61b0436c87710d221c6c486890f18922cf24e7ca8f0ef6244c3c0890b120a208466a89010a4a273c2528b9717c21dd43b98a8d0d661af4384871f1212243c62488e5081a37343148853049a0e2444a49cf899a1dec48987811216241441086dd0dbe1b044e485df0bc2068423e88cd172e273c546854699ab2a3c3bd89130f02242c48288210956335436e4a9981c62d2a547c821120a1e04485877b12261b4454789010cc624342558a57121e19a444a8d1b0b4e16ec2d985b712122a6469ac6db1a5b22c44828bed1b8d2a6628785e70e1a208448286d10c82207c47e89030d661b044e480990796026c54c8853155218946648ab70496086c6a14d1b89562414410877519ab1ae436089c919aa17842b28507174215145d5caf301c6214a368c7dd0da22eaa547c78112162a3c4298a9f15330d8c1bf838511ca233418188b106560bd40778a98951f1dec4898781121624144108a8f1a3623346db81a1078226d268dca8f0a4a19043bd891306f20e0c47288951a5a243432b890f1b9a242438e8d1b0eae1ca43738d349a371dec4898781121615942bb887503da346a696c5250f02242c696857710ea1ddc4584aa587ce2a926dbc8cd01d20d8c292878112162cdc2bb8a99932e21d2547c78112161dec489890510422a3c35e8bad0ef6244c3c0890b15321dd443a85b70aee038c5798908951f1e04485877b122637bc44a837700aa149432089051042243c54788e51b9a0934484827d0b6e0b8c5f0cbe107952a3e48288210e3e2a3c6db83cb039a05526f7c6410cca197c4868b3d121d37b618183289bd70bc436c4de9881a13e26f3c7f10b593796092815303662c426f1c1d702a526e61248245137137860e481409bbf0bd435086170c321b7c11d846f08093776107861a9bb70d4c313811b081614126ecc0e916a1374e38b81250a3610346e94dd78b6e13fc37e877294170c5418b8a0a9bab35043d24dd386a6374637784f69b9f1a2c10989a29b9b1c5c092840d1745372e06881549b93054406b80e70f0d34261b58d0902a5371e3538c729b8b35041a94dc38be217d41364dc18dee13a26dfc5ab0b5227fa6decd150d6936ee3d287930f0e2b7c06a832a9b7330941944db78fba1b443b887750dfe072452d4c198382070c60c4da783b6369a6dac3e7170d36ce2b284d8951f03440748a8f119936c633689a29b5f009401882909b5b090c3144da99b5222c26d5c3e10c0d36a6113823b14152aee38d86bd157618fa6d3cb070789369628284ff0392030c0a04d919b22185a6d1c3e10c2d368625b84f29b3f13042724d9d823614026cdc6eb0c4536662fb87069b2f16042734d9587fe2afa6c9c0e115f5327610c8c9c9b2300d42024d8f881a188a6bfc7950fa535de39e85810ebd04664828d7f0d261a8c6bb8d8118e5045608a80070231363617c83cc9b171cec3ae4d89849a30f25c3c0e9170d361e018861a9b0b100c018861e9b0735fc63a869b1aed360639e875e9aff1d743b1873b1aef24142c08d769afb1a743ae8a790df6185a22ec227047611726bdc9050d2e1aa46394d7586762d7c18b83151ae935e638284e69aef164c6394a658cca29926bac40307b135ce1a9834f0f1e06e43d8812c9ae30b7c3b84d6f8dc612dc25d86271adb1e1c3ea840e9ad708741964d69863e1ed26b3c3211acb05f41d04d638062044a6b0c31906b52e1e1b88219170e08643054d5f838205026aec4ab0881356e2728d5989ce355e01984069aab161c25285e29aa71be438186350c7e19846a8c20904cd353e2bd85b30bb93536492847718c5352e02580df02a92b161bf835906b609945624d49897a12fc4d14d47855608326a2c31b063a0f626a1c123023e26e26a0c30d061e1e1a69fc12506a934f61fe8d390c3534ee2db89e09a731c042744d378d8a1dc269ac717049a) (ReplayFast.packedGroup 6 0x1a5435b868698a306046284e5b9a72185a72cca2f0b021d6a6f1c0ff070a0ce26b7c0511bc50f561ea8d6e9a7f0dbc69f4b6986ea2da2060c0d7018127ce26089f29a8f17ec6a34e578e8a1d043a189049c8f011402386389adf1bac6b74dd580723752716c3d11c5936fe2448dbe93231c644c849b9807a26e22d1c7170b4534fe38c8d3e9b371c546cd432f86fa0cba71cc7011c7138460068e109c0b0df47194bad8cae2eb26a4c3d11c0934be32b8d2e992b0f546a44c5d8e4a3252567c31f18b92b265678ac8932b0dc44ca4cf58cb633d2696c6a71a592fee38d8bfa989319646244b69860a2da2060c30f0181245e19089169c7f0dac7234b3d8c8a2cf211ac6670469386e38f8e1a97531c745d44b2b8e4a2caa59fc5f1167d351e18f8d46995717c465545a58d3e1692554c50f15511eae01f87aa966b1c9459a4db786ee38fa622c65d1889345e34e8db698f3043468b4c5f8e82317a633c5f718cd31ce45d8c78920b24146394c758e8e31d2505c3131415233e23d88ce891f011c247441b808e106a20cc047083139560d681a700f605f4401448392ba002c2414e53840e09a26eac05100963752728c56509ad393e0818231067537d66fa8144874b0a941d24e4d816201b2725c3fd09d1392634d875c8a2f049428b8ce48d1f0cac19480eb0d1d391e1268dd29c8b15ec2c380149c870fa410e860a8907257400a801310050ae603b8007006a009c15982b9074202e4241819d0311366e6cd84f69c1b1bd430c42f985f23832720c31906b1288e39280c8865f1c8c197442f8a1210bc281432f84be19841978a22959f199c567432f8e061bd41974e3f86ea224271ec3e10841105e02384168523306c04c40af815e01bc1484e3b8632386a71cc4e509ce00cc06183de9c6f16643b14e3586ea0dbc4654e33878a0f1c1748d209c6305f40d54b098c8a179c5844e2f8936109a716c3e507d2268a715caab0a1138a636c86dd08e602d42594e278aee1d5a70cc4551c31389618e81429c4710344304e21898a387c382833a9c3f088411883dc9c3b13a42738477080d0d76021804506b9386e12d835884af0c6c12b41c5918e0eac45640c98192071211ac065046a0a5251cc3151471386622f859c8ef32e543bc4c718e7e31c270bc4150879385627384e501fa0f62709c6c10ee1384618e809902760d6a707c06b05293836034829494f31a7453c875d0df618720e2c1c50285382631b842f0c7d381e072804d02a927ce29989f29c0316cc3a187729bff17dc35b863e9bfb01c40b54ded82ce00940b54db5805210226d8c5771695360e18d83da9a17194c6da40af851a02bc1484b35863a2cd267ac5f1046a088c1ed863a98e30c4c1d0487f90fe31c2666c4c10a6616246ad47ad837e1eb2296c0550a5a055263ac73f0e92252261bc7430e3a33d251bc229146d287e18b8385143d116e22d881107b6010c38e89b082831184009801507ba0f6c40885b70e3a142427f853b028130b626580c50ac52e86009800b0221284629f8a1096531a5461b4a6187fe2d824cac21906120354196482189b61bac3034507932a298448882fb0a0e19a441088b10d4a2e82283c5071216298448889011652381a2f4c5e91a150d7e1c482f905d2026409a835e97c304c450d4a9f82721c9429b89f094c3141c5f048fd86d237b2283c50706ea214c0f98363078d207e38d8dfe8a0f207c2838910903f265440f86410c9e24042558a60903f23f4429881f0a5237f247ec99511620e241778a9e903f03846168215043a22c46c1890718ea241440f88fd120615942c6857d09b2137463984bb09720fac6d84c2d865a046437686ef120e182459984d8932b30b442980e1112a08641b9865106620ebc48880e106e604644588907132a1594666876298db31b44d04c2d985a2252283c3af0a0d2b163918ac497270f9c5c94c2d84320dcc700890b0f0224447048c2d1c0d382e35c8a469c1338044858781122215c4703c119120d30b60778c2c9c0b1e0c701c7cf07e1380645881f3139537fe36387709bfb241c2c48ce09bf703bc1984a6194c222c26fcc219066137de1c0813502d537d60b681c102d137ce28389109be30b2c163862494a31c6c5284def81b20caa6e6c3290dda182a6e3c215136d36de32b8a6a9a3b195c68e4b7f8b322dfa6a1c2c305761a541584d2183d23482622c6b70bee311269ac2fb07060a32696c2f115f934860ed8098989317c45728d3318892eb62f886a1045e18625d0cc490dbd208648288211a422e8448887810ef6242c48986b9175a1b725d0c69317421b7a690c4ab12161dfc3c089131222346e39c8d118d261d72624c905094231cc60cc73d0eb9267e0f2899e97c31e044854bab8e3e0f1c1e28c1905b12e7632b8b9c975316dc3b749cf8d7a1c6c3b845078f02242c3bd89130a0e273c5d0c2f51161273e34489ce972f344427949cf904224144e783c8958f09343144a8f8db61dd425885bb0131273e4e486c10db6175c3ba48e586062dca2d1c9c7049a1bb431245078ef6244c3c0890b0a0e243c38d86bd120a20843ba87710b7616cc5cb87dd094a34d2283c821120a1e04485877b1226141c4838621139e24245478901081a1464624870d0b46239456385a70b6613cc25a86e90eae15945d084950ba610841f084e49743)) (q (ReplayFast.packedGroup 6 0x27dc386852f18ae29447994c5793ee1c346a8897d18ae222278bc013002a002c4044d5193ee39bc387888312da315e0708eee8a5b28ac388870f0e1a1b943848c570a5a23e44c18971111617c426080e11e2e2d9e5b389108a5b1c44387870d0e123cd46a8852c9e6b3cc44bb896b11e617c42608a470e0e1dcc361831d063616f400580169e672504444805516b53cc62c98ddd8d522952296c7110e1e1c343848ddd09821d7c2c985811e6222240ea852c9e6317c479880e115f62da44748f1712013cc643f88731e5f1b0c5234e5981c221ba6eec8831b2624ea6a8c7110e1e1c34385814706460ff46a888f712de291c34e8cdf0cc614d435c8e590b262e8472d4d5187fa345a62bc70f0e1a1c244fb898312e213046a84a2b8e1625ec4b48a2b145e1c2c62b4a2b8e1625ec5158c578f02261a515c70b0e1e25cc0a38c5712f62bfc3c687091456251402a8b5b13ee2232515c4c11bba14d420a87071456317418d85811aae200a796c5f50e0d354670985f10d7a195c3838637148e3542795c4010d5a187a64dc9f1193613a2737c4150d7a19747374ba98d7a2ea258ac65916292f5e29c8bd69e4339b47904f298e723c9e34e875c9e4b198c6be4f2381860442790c6bd0cae2e7436b840b092a109278fc6bd0cba1b5a78ec70d12ca3c6e77d897c9e33046c0a94f178e8a3c5a3f2c0150fc93c5e18c87069e2b010c02385049e271dcc3b885c11e231b0404c4f0f91523c344a14bab9756291a786c97f1a16259a785c043008a0d5a784c70b1191149e37189610a4e25d24d8c5bd13613c1e10082669dcb1af431b45278a4e3b92782c739143914b64a0888901c214b2781c73913ed3c06545888e9dff0c8400b4de19bc213fa778c58b150b1304778445788ae2a12567c457159d3a8e22b8ea29d3f115c74f4e4588ae39123d6c4570f590d7e22b835e9c67115c7194a7988ae29e25d0c4571741050622b81409c23115c708429188ae0a42702c4571c09369e22b8da68da3115c3684a8f88ae2a3a690c4571a4135f622b8d7c958b115c5624a3b88ae28ea4dac4571369002e22b800a8027115c0094c5b88ae316a5f5c45717d524d622b89349253115c494401588ae00525f1c45717c52ebe22b8bae94e7115c5394b0788ae2c1a56ac45715a91f7622b87dc95e3115c57849c988ae272254ec4571539026622b809883bb115c0ee406580ca0fec70b4efd8e8a0c7c5c14efb81d23bba77cc07d0576308c01881ac845b08b41478029004a13b2564c65b1591355e272803309cd33d627284e714b2355a564c5f119ea2b240574ef7816202dc1494ef58dca3bcc2734e5d8bee1d1c72e4ef381a20cb2778c53513113bbe3728bce9ddb3bb44bf4d6182363582776c21906e21b944c94eeb88be16047734ee999a61a8446347b799761edc0a94ee792ce222c2ca8583129138e62cb85810b2621fa6eec5f90e02105429a8a4f13c2317402185511c712c5637186e501d22c5419683e11bb93b961f38b149dc70dbc5884ee18f2a1f6a467c8cf05853b7e06889c09dbb0ebc75f4edb93720d4a76cc38515d13b5e0778cc29dab0dcc769c30516cd288e1ac8a2306ad03ae07583309da303741954ecf845208f4766c4c507b93b2e1898ae683ff17ac0ff4ec9840e099a5adc1d516b53b1e08d84f89d8b1bf42844b138e4a2c4a761c5910ec53b06517875c9d7f0384198405980b21e743c94ebd89d6139c30980350866101a6b1c24d069922ee1158b748927043465c448d998e358c65c445788ae123424988bb0db5375e38e8dd69a6b0db469248bb85ea22ea5fbc36515b92ede10c836504f525761b28bf692b302f41a944598cca08cc69a445788ae116463e8959176e257275dc30f023a0d4a4aec77b12b931a61858c689d730e0c51c4ea98b221d7a567cb071d512a16542800f05422b3c49a8ea98d4e0b02542c00f05422b3c754800f00122a1434a80149d6f03fc19f435592fa086446f434d86aa1b941a64eb58b6e105a759c12509ed3ac637686e1069d3abe67c80dd0f0d1e663c18798959f003c0048a8500fa2b3a756c2c105761a24755c20f0c113aa649a82c09d4f1cfc4fb4ea5844e2c063568b009d3f1a6474f4ea38d5e1a6c00a4ea1844a275274fc6ad00293a761fb859509c93a6e3ae847d0ebd2d8e0298b629d33069c0d580ab010131a61dc8c689d2f0c4c19c49fd88aa27f273fc5810b2623b2075c0eb15bd2a160c0874917622a123fdc0e70ff539e606b8c7a9ce739cc47c4b7f915e39fc0f688f316fe321c73c4e958dfe384a749c7451c253a4636e84730db13a3e20c85089d1b08e44ea4e8b8d221ae436d4e898c9e3a1e1f3852510413a160c081a89d071a4c3b14e7d8d721dd25bfce7d132e2dfa67dc31519f53a06028815285530aa41cf4e7f939622ba73ec2f5115d2dfe479878116fe23e2674c61d0c3211dc6744b7f8b0a16645bf873b11d939ee34886189cf31e0447c4e7785121b6273ac29d057519f63a481810741114633e84509ce71e044794b7f8ebe1d745bf85850d2623b25e5c4c9179504be3d487b1025d39c610b8211136d39be38d86390c6a1bec2fc8a47103e099a736c69f0d222522735c37f06b539a62db853b0bb9399e1128237112d39961b28e6386061c5c12683529cc31a9c34a89489cbf06040d54e5d854a) (ReplayFast.packedGroup 6 0x14b4253862f0e1a241c51585b70eea3bbc5234a9d8a5a18bc253890714562a3e2db86bd0ee9291e35e897c94571c3c4b68efb12bd241e3848e01028e0c8c4fc85b7151a130429987750e82311c78a8c6303da241c5d049f98e1e1c343848e010e162fbc4b7896d0f162ac477780d101c2220c0f68a2b082e3ce437f86fd0d7a2fec55d8c2115221b441328a8e920f1bf42db853316ce291c36389c88f171d04797462f894e14b438586e513020864483862f0b161e2c44649078e16129c4c08efb12d118be385870f12e614cc32882190dca0cb437080d1192213b2253c9f9153a1d0c3a087450dfa268429681470646129c31781a1163e241c48d858f19de220258fc5870b1614cc79a89a7974213a2317c52d13f2129c2db8775153a1d0c3a087450dfe1c4438689a10e161c2431780e90d7a2704487462f934e16dc3ba896511de246c3638c210c5e27242ef49a78a663cd46cf44a793f22a743a187410dfe1c3c4d0852d0e162fbc5588c21094e068458f44a793421c3c4fc8a9d0e8a24241d587430e822ac4386896f17de1bf437d852d028e1b9438489a712be03a4676888303da129c2d28546934f3cd44d34b1f8b0e257a54ec52d13f21c3c3868a8d1e7225ba53ecc990a11291e27f85db093e1062253c6fb0bba178c53e85bb0eda129c20b8a9d0c7d28ae2c3853f14f927e64d0852d0e161e3451586ff13f225a407481a119da22340f68a47128a015432a87091482046c1e4836105c62c7a523c70b0e1e25cc29c8a7d17ad27e63858a47111a1c2c38789730a661bf40f6858b13f22d9c0688c6c948f1b940708bd094571c2c4d0852d148e25a40748ced145622325ebc70b0e1e25cc2ee85b117ae120a676c6e517a128ae385852d1342291c4b4878d0dca07b44cc8847075623241e48a2b12252f5e385878d0dca2f5c4cc4c6d8e161c3c4b9878d0dca17742d8848306562f5e1d588c917e2244a54ec2650131291e385870f12e62bfc2f8878d0e1213042998707063a0c6c32b88030806361c2744a2b85e62a724d0c52d0e122684515870d0e1e291c4c18971108616dc5468e010eea1bf43a086c7129227245b38bd71e1d2d9e2998788948f1ce45468a4696a314e42f04a478e1e1b944b682190ca2291c4c9895e948f1ce43708c6c945714b44d0870b0dca261c4c0870f043225cc515899312d128ae2c484c10a663bd24d0c6e50e121c343878711145626840748a470dfe1ce43a287410e8623e44c18971108624444a485b70eea1b1c4e4862f19da163c1958b3b8752222a317c4a708e611bc04c8a6b027e18bc1b04a478e1e2cec5a88a8d0e1e1c343848bef12de291c70086c315612d462c68ddc93431c3c4d086fd0e721d043a1896712e2252479a85330b0e13924d0c70f13422cee546897093432a34387870912be3cc44d086971c022ac60058013002a2042515c70b0b37261c5178a1d119114b637186e50a5a03a42cd8a2b1bb22f444424a2b9456166c29680e90dca2cec386852d15623c6c558852d01d23c245588e5714552ac651587110e1e1c343848ab112ee25ac47989790e72291c3b986c30b7a3a6c58ac0130016005400b4ab19456166c29680e90dca2ac458a8b3b8e721d145b3888a962b2c544458b3b12852c5629486e30ebe15945ed4ab18a5a166c558870d0dc609cc4444ab18a5a14a42f88b149457166c296870b0dc625ec139888c8b3714b45158ab101d22d443a28ea30b352d4655880e90e221c345a88f369d4703a45a8c6e316a12ac6074870b0dc62d444bd4a2b8a5a28ac5588ea30e723bb2751c52d15623a8c2668f1c9d472ac429680e91d463c26777897e9d472ac45158e578a5a14a407487110e1e1b8c37287091dde25b447a8a470ee61b0c2de832d17b63c042b287630d5e3a8c009800b10092ac6515852d0a521c3c3868ab10e721d0c4c189711cde250c32a80551e412ac651587111cae2ac450e89f50ebe3a6c76ac6970b0a31ca72bc70d1c2f260c50e88c49563315c47c4a2b8a5a03a4385898714563bbc4c04a2b8a5a1c2c0b88a1d1e1114b6515852d0e722ac44b08b5b8f02259a558ca2b0a5a1d1439c870d0dca2ac479e8b5b1c2e303472b878101c2166a72bc91d0651385e515852d0e722ac43a28911111633be0708ed496b728ac29687410e863cd455887450e722d6c3c0888516d2242a5adc70f12f225c4445852f16b6012402a89430cb214d470b4ab1945614b439c870d156233bc4c1897d0ca2395a677cab1145614b43a286e519de1e044ba8f431215395e37e86e10dca0864777860b065203441f083ab09d6165472b4f47892a1b6a7a2c6550ca224fa7a1c2191e830eac1944cef95620634515852d0e821ce437e86fb0e221c3c38488f912e2210c773897f04323bd435e877509f618fc1328d2119dd2ac6515852d0e721c345588f3d9e76260a558ca2b0a5a1d043a18f350e8a1ce437e86fb0e1e3cf43c0896b1216195c697861b124a083c0688ab09e7f002c11f4f3d9e6a06344a48ee709d6042c07d88971d4a231a296ca2b0a5a1c344b2871118ae23ba79dc78112ed3ce662b8bee8a5b28ac388870d0a5a3cde4bb8c5711e53cd620184011e6711846a8c013002a0f623efc9cb118914b63c08a2b0e221c3429687df11f2260c62bc6bd148d1f7e37289f718ae22143ef897498af)))) (q (q (q (ReplayFast.packedGroup 6 0xcf25ebc58117ad3d2e1268b08991b0c4c39f8c8d06713d2601d803d06993d0e79a84ea9e7b1cfc3af4f39805e101a770cee1082134ce31d8635040234ca79bc20f0c153cbe1f7860a9e43230c1f388b69c57132471580ce9d9b387401a84e89c9f01ac0308041020e0cec11082331d9a387255ec10702d20cec72780430442387c1ec84e89437286c08283da948701ac3348a3b157a290a78ec0d115e52dae0808b6a9e2b19a478a4a4394ea290a76ac75f1d363b543ae4f1b896a13ca78ac4af087d083614b820c80a7014c21340eb983e03aa787c3fd0cc610da595c46d1a91081e18c82068a5b1c142968b2a9e1312fc05e84f691cf0f744734eef8ef6260a773c77b108539ce3bd88a89ca71a8458382c29ca30b6c7294def8ef6259a095c7b10255361e2b8874c993316642414207840e3262677c40d10f5081e1b08207073d32661b0839f05b609a2646c0f5020632d262fc803046e232262bc507121903ae73880ea983f0c246f74c03890e32325f7c77b11c103ae075832895ff0f9c6018b24951f39443b0478d8e7e1d72247c72304ca0d82131c33b0462387212bc5f904c504fe12b8cef0e1a1c4447b813f10ce04e457f870906fe39ac78586ff091e28f462b448f8e1a095c38888f7027e219c67781390e122bfc735837f06361bfc1ab8d7104d1095e3c68c5f04ae2a3c5f742578e121e3462f8257091e16dc60f448f84ae1e34387813f0e1221841c08ee715a23c2c09a848e84af317c12b878d0e1e04fc42588a1027216dc29d8a250dfa2ea262fc71118be361c7394c5f9b0e095c09f8c9918be04e477388a90f02228a751c423154e015a64ccd870e1e32626c3ca510f19315e5688c479d461dca523c5931bb9095e3c6870f027e361c12b8a4706fe07cc7858c570795291e547886084af095c3c68d870e2204fc3848bef10a223e42db853b03e6311c0d088ef1a9e291a6c3c71104ae39cc3878257193204fc62f837f1e1604e474e83c6993325ac3c0897098bf218c50ec78110d10a46019861a84af3c243c68739103e0dcc13787110dc21c2412b8f0f143a23d43288219193223bc77780ef10e60a4430488e90d1210543b18d8718be3b245644a1d943a22ba787c37f0f173c2c29342579e121e3439c8711027e1c24428878b04ae3a6c6eec00b002a3772784c78d0e721c3c09f8bef10c20dfc5d5cf0b17553bee25285da9deb1d043a180149ddb1254210478d8f1a1c2c09f886b108e1c3c4b981391dda3a761bf8e9d1c493bb6385813f10d6167c3c64ee78702097c1ab4abf88062afa62bcc570fba1bfc09a8a5a84af1d0c12b48ff8e8223fa751c5c101310d7e12f835f0525056e0f781df02b6026474ec26506ad395e3a28d669c8b101403e847703593906201823b0c3938960f781df0131386e0148e1c9bd7197c6f54e098e8616f43b74ddd8026215a628c00b002600544024a6d94da31426ecc5831e69050600581409b1b230434d8b14891f097c1c08a7301321c0c363848e9a031d0479a40b78dae02dc36c4ced8d5618725b9c7431e69098e131863a94e70d7453949f9976a3cd2372c6b3094f169c3ba405d80ba05b2148c6e105210cbe39e8f3485230f9c329860a827f0dd409f42578b7a1dca09fc709094e04fc386871113f21b9467788f70b6e0df43b982570dfe0cbc14846e5827e27e438884a7028e1b943848d8d0b6e307c6ec8ced0e221c2425389f9027e051c6c685b7183e37643728d0116e621ca6ecc5b7183e376447c83af115e21cc17789969bb31ce45464d8d8e1237645f742919c360a444e48d8c9bb3097c1be8c1f06ae0d642dd8e249a0314cc0f6858b188d307e12f837d183e1dca676c99911dd18de2948d00891f18fc2478636945715ec5154b358cbe1af431c45f78d8617dc7044ac98d8617dc31f413f894e1c244fc870d0e2204fc47b837d04ae0cbc79e85278e722eaa197c00d000a202209fc7110e1e04fc25381470e1233b44b588f304be0df459a832f127a2b242934ced8e2204fc4fc84a70dc61c2467688ef1bba376447c4ddd827e1c4438484a713f233b44778739103e1c4440e8bef0dc61c243b985c1147602641e481e904e621ca6c3c5850b3223b209fc13f0e1a1c4447b84a706fa360e5be88c499df1c34387896e827f27e425387090e2204fc4798ced84be0df41ac86ff18ad04fe3c0871113f204fc47c873919331d7c3ae88af0d3639fa09fc4a71932097c1be8357008604fc51d83c4993327e425381470e122fbc12f837d06b20d5c37f831d028607243b94c918e822ed2636c6a511892f5e2c98b1496cf060458a4b1f86320d8255dc4cd1c723b9a54ecf350c3527e6385884715fe1e34253870904be0df4720891316d2381444649a18b0a1d7a483c4c10a6a3a72317c581090514b618e8d82894f1c2c3728709094e22ac386870f0e22229c45088930a5a16dc7008a8d0f161dd444e86ff0e721d143638c21115222544e483ab16ce0cac074889e8a5b129c4518781094e1c2c455871111261c3445388a90f161c3c45087090e721dcc2de8e9b1139129e29689a1094e18bc4fc8906948f28ac3a086c30edd27e60d0870d0e1238044fc85b7151a1dd43a08a2b0d7a2592515c5870a663914005801307b627824fcc70f13f2257a483c52d0c5e129c3868907145603a454e89649457) (ReplayFast.packedGroup 6 0x8f41ed50198382050a0bbc09302ee0f626ccc7411b31405e3a18562a02b1314261818aa0271c3c20686490c4d4046188837906b1403e10c827ea01b1a7c36f500b93de3e3a72fc5831cbd37662748dd909cd402608d85a709f13f1e79a8fc6966b097c59a50058b2a160c58a4dc78b7a3cd269dc5331a75153e27b84f90a9e16b2084c21d1b8d03e608480f9100515b663e875c8acf15b42b384d51f453a7e74f861c9c3f08ac8028e1ea00f28ec1789005801a001400787f698fb1a4c63e4f379e6e0cf2801c55b0b8d40062ac85c69b63038c6d84f118e3e3c4259ec97f167a250a217c509085e10627b4c56d1ed13f4e26385bd1fa5254e34989529ba31c646e84a638c9e0f9c7438a6309b916fe2df877296a312ac2db8b509fff1a7c33186d69d1f12943538e8e99b7163c66d46a38d4621fa7fccff90ebd3ff62b28af2996b118465a4ffb897213627fcca8d0e3a3a6c5ac859c996b004c65a4ff79116163c4bc4ff59cce0cfa7f9c1c70aba170a662c4891b4106ce0d98cc49063252c4184e8f8b761db458386da83bb16dc3ba81dd0d7a010c54441dd894a163c3ba85df0d820772544c5b70de61bf45448e8e9b43121c6d0894a9e231dcc3b885bb1e213fc63878da0940315745004fef84062e527a6c1091e993fb6068814e9fd71cbc3784831923e20c44ff43ed81ce0fb27f4c5a711693f9e3a28a8c9f4717a43054dcf946a351c7d14d919a0a17a43058dcf0c0d11ee3448cd30ca2332a202c47b080932866508d910c313f4639e857d19bd0fe61fc8fd094bb0e1c3348a5c9fcb237c20a88d89a0b15a46824fe38a4a193c618832710413f863bd897e9fbf0034002885694bb01ac52e4fdd869e0d44128824f16993cce6ab84e507ee3cca7edc8c508ae0e944044d3d87fa10f421b80b100da009c0128d3c9fb31cec5eb4fd786162c427eac88310e638fc4444fd38a1227ac2b14fd18d3e187a7e7c31313a93f362ca84ea9d1b0c447464bb58e8e2ed27e5c08b0fd212727e4c24704f53f1e34f86169f8b043c07e80169f871d2479a4dd1824a37427dccfb909cd3f0607d810b002d399e73388c69f7f3b242764fbd93de043c44b4dd19ba22c427ddcd571c293ee62728d5701f60f627dbc6f71ab53ed61f484229cf717cc73d4fb38cd228ec53a4ec38806041427642578be2195c59f861704ae1e3e01a83d882571e3c0954d478d4a3b0a02ec10500b909ae1558d470d0e0b7c1354fb18b2a160c1d24faf821e03f442b4fad8c92190c49f4f878d1a181a342c971027221a22fec1b7017e04ba105c685041617f27aacab1054a22fa65ac00b002a32d2148c29118d50fb61f684dc8573114c15c4d9d8e2e3672757c0f11d5d2bfe28f8afe86bf1c8c1af4c318c9e30c2539c7171ea91cae38f8a728573023c15c45798e5615e26cec36d1b39290e2a18a428a271c54289435f86fa0d7a131c38704c517a61eb85e89e271c7c789415b86fe056a72ac4571ca9394e0028e529eab191c7aa4f4b8e323d2a727c3871c9d29ce1c08a7280cb19840324bf784322fda0bbc31d02ed143638a850c980700fc6014d958a86365278ac0691e292c2638a8b088bef1c6c2fb4ea58bea3a9231ec13f0c792f9609f8be49ec71c947c34f398b923d8a5ebc58917ad123e18c848e9c131c747044b1f8e3e2c7a47fc71b11fd2b2638d8ac884af1c8c12b4ee98bfe3ba2775c4cd1dd53ade1c28eb69cc31a947304e6d8d3a39b2750c3151d413b2623d8f3885b70b6c7644cfb862233ea7d5c30906551cd66a083508af31ccc39a86e90af1329e65381529f531a943c64fa78d121b5a7d2c6a918e51f96009800b0fc93e8e5818f9e9f43044c19e4f9f8e761cf443f4b038b1a2c0a7cec5911e793e6e11b8b709c6338c403e83a49f33049445f4d678e92359a6d7c05504f9296626c86eb0c490e961d287470025102652c840882ef04ec0bb80ce815f36bc0574f978cca1a7457886169f2b297c4624f938dea1a1a7c8c3d307ae188a286c4b70a1a3352603c45f0e8e301a118c86d0462201a7c7cf8f0456088411887f69f1f223c11b82250ff93e3634a8b149f17008c26e4405805e1012097c03b025d27165a08703138932de0738cb69ca708ec7294f898d421b7a7c3c4c9027a140a7c2c0550caa09fa7c1cc2308fe302c7c0c2dd137d15e62bc8b4e9eff0c5c3fb4f7d86220dec19c4f7b86260e7a670c75f0e7e33827bcc31106f6297a7bbc65315fd3dd616e86c89ee71a8c3b14f7190ba1abc4264f6f8e9206045d883a09edb1f1c1d94f6b80920a3a742c5851d093da61f584dc9ecf16642c28ddc9ecb1dec4344ed186123b427b1c52f17f2217a7a1c6fd0e921d1c7a14f61820608f419f4d9787fa365c5654ecf87fa2d846cbcecf09d12af62618d96955b193c5564263820e393c55e84c504c53d7e0e185c484c70cec11982629ab335646cf4aeb8c862baa7aec5210c9e2bfa129c1fb04a538360788d6a972f08bc70645138a2619342068b969eb711ec0404f598bf20c7c4f64c7b81ba31ea7a7ca671e9e0cda646c73f0626323419b8203073d3d5e0818cb08a0304dc28043a5864205f41d280129b3b0934325862913a6102c6ce4f55849a312a538c22514e13d4e0478080946328c401a843c9e5f086c7974f51867a349e1148d269e9f08dc4044f4d846e)) (q (ReplayFast.packedGroup 6 0x114c72f8181005a3a621c9c663152d044e0898977071f060c65842ad949a1a0c3ba42a98122025c0fb41dd862629320c1c18318da1d720c1c7bd03061d8c2c98965071e23120c1c6af1189044e08989830fc62312089c52711ee044c1c188a7070a219c1b18955125620fc41e8a8903ba25bc09281830eca1c9c550890f06260ab44448b031b6203444b287df039a27240a98055128225f45f98587124a357c15442ad82260d8c0c1852711ee0e1443381dd12de0494550890f062620fc0f689cb07920bb417f87dd125205e41d087471abe0ab466d82030b4e27545548964830720fc4c283b5121e060c44481ed175d060e1da890f06262614526818d03060a744624183876a243c1898985139a29340898385107e27241e489cb136a1f745f9839303063c5c15685870012080c7d043b5930a149c47b8113070a219c0ee896f024a2a242e487110706229c1b18955125620f47eb83b5076e1fd42a7805502a605440ec80d301be194a3fac52711ee044c1c1838510ce2a240ee896f024a229c1b18b51151a22222a7c7a918061fd42a74a8d907e07b41e489b50fba15fc2c783931e2d2846255853f1e1d07760ee8fe71bc5077654481130a4e23dc1c188a7070a219c1b1883f121e2f8c1dc898513ca06d454684191282046c3688a1100aa07744b2888901c605425f1c52711ee243c18581130e220d8c3bd898506a2046c0da4a8982260e14433851d12de14c44a0883f13ca378a0dac71d0b6e2a243b941b38242053c0d981b513212d460e98e80960704943888cd9039e29040a8804b160613dc37784bf1db52c0e2088c030faa09246e241cf8242073c0a74a118a66375a4f2cb5117c627924bec4ab0a7e284463184e70bb627240f186f71c264002148c33f066e1c0c14847ab858e1eaa1c7c38f101325dc3f1cb030f7a1d7c3ae857d0d363c5a3dec73d0e763c5a1c7c77f02e228d2089c38f12fa0f1c08987bd12ee1e0470b47bd907e27241e282e711890e3e6c183c7107e23141c788671c4a0b9c1e2438f918a1ef44048965114e149c47b836b0ca214a43fd83c7039a255449580e319b2053c637838f0fc609e21c7c0e30a52194429388f70ff607344aa892b107a083c109838f13ba243a658c78113051ef63de888894771c743b849a785da0f12404c9a713de20240878cb082bf043c19f4113878e20fc1e281131112076c3ee41138dfe3e540c683c51d1e243c758898302be1cec39e8f170a4e28bc47b86ff066e0ce451d811316062312089c8a710ce149c47b80b3039a03444aa892b12ee07dc0d78113017627bc4b2852318d232dc64289b8822700c408985931ee5057e39e87390a4e1bcc37f8339196a034437e8ae901fe07cc0af8965111225dc7af85710a062bcc4b74eb1907e3ac458388c49d63078c79d4a3b907e0db44538a3b03be0dbc4334e8f8dfe0ce419b87471d1e0044062839d078a0acc16a82ac9d1f1bfc747452786f220fc7a089830a4e26143bf8eb09e9f15dc5794f4186f220fc3c08eb192ee3a7e1e283c705da27224d3ca671189137e26184df134d3a3e7a788c499630cfc65888c49a3f1bfc3af4cb1846e089440447bd8f7a299c68f8cb1101138b61d789ae9bfb0e8c0d44de38ef62612368c7430e823c5a1aac74b0da20d526afc7490e8e3c5a368c3730df620fc3bd8781130a25dc3a287430e82243c78b830507561a7c2528329041e186430e88c50da211dc74786db0bbe1b044e4435586e6260c19183550ef626143a2890f171f0c147a04b178dfe378a4e2c6910d3e002a4d3c701098a3a7c1ee46e58af6269a2d5c70d0c92103437245138cc6271224bc6550e1e0934206851320262e3c31485ab0dda17bc2f68eb106a60b4c093849694931c6c6cc4a1b81aa3eaa2aec50f1fe10e062f88b1682d301ac29b83810e4a04e454f8a49143605a2231c55d08c527fe26481330a09125e5b189ff0f4a125c3c3804f084935466f68dfc992b11c425944bd897e12f464a8e2d1f0d04b61a9834f037204b265ac1570186357a492c53f1a6e13b449284e90b0e1c1465a4d3787fe0fdc6a84c0d8e8234da59dd043181a2cea821c8e1075a21c2820c13f0e1e236281fc86f16d222c2129c27104a540f639886f0a077169c6f44f7781c2145a27dc4fb082d37262db8d0e99132cac30541bd824a12dc27b88b506a62c44122824d049206f4601841100a237243ea4653861631dc76d45678ca61fec7bb8c8901ae159a6d7c64d1b5d40e61268d6314e60d4c1698dd48dcb04946cd86e509f13f0e3a38fc2a06f142c27384ed098213141ff8c58a06b291c3af4a23944624c248bc71f06b1239e08681ac872716ec73e420d86160d3c1c98243041919f622b807d00f6239c48b867d17d5291e2c08a4695871d0c5615033854a24d416043a387463482818c0e30a2d40be155839e9dcb1c6c772502d8d521d8a815c5331b3d40a6229845f0d613b8628784b7155213cc0938ee0a04f16242724f8981fa2dc2763c6651f112bfe38f87710dfe3b1c1b0451f87ce147c3278b2701ba03c42b38afea04b402c6634b858cbe2e12811c71b204537d66fa8168a0471af431f502191862914462501f8e3634ca7a9c23d203d32460d381ad202a00b47a94b7389d632445b98706a03f08a41ee418b837e062a80ec8090c86201280dcacb0452) (ReplayFast.packedGroup 6 0x10c06880e3101a07cc0b1404786262732022c03710861e0441b800f000a00343bd8803008e011414987f705ea023456486bd118a1b6c2528460811b0104022800d001e00143fb80371086045c38887df011a2064145881305ea0a4c3c08837022609340da883310561bb431290130d66209c25586da9057045c388800d001e00143fb808d103206d4419811305ea22241e247df806e210c006800f000a1fdc17a82930ef6200c32087df180220fa0dac03710861e0441b800f000a00343bd8803008606d23efc03710861e0441b86410c961924409882705f6289a149c817006e210c3c08837001e0014006877b10061ddc4038117008a010434a86a70d42118441d85b3118a116c089808d10320a2c409824d1612209c53b84ab1fbe176c29f8db11059023601b88430f0220dc002800d001e1ddc403811706d20ebc04689ae81db00dc4218781106e003c002800d0ef6200c023850b1bae316201bc0370e76392440b4037801e003400287df052620b42b2890f08c215342be8551002e1dfc290880308b620744b286890d3a20ec4b78037001e0014006864111ed00de002800d001e1ddc403882b006e2bcc06880db01c603b440684d7070a0fac19f85e91d5525be002800d001e1ddc403874d103125963ef85550eb9243e007800d000a1f7c2c680170efe28bc74d42938b020a4a3bbc00f000a00343bb80170efe200c3c088430fbe346c2c2859908c123de80e86bd1c8d237e34886d68eef1ddc40b48c58e361af4561409587920f1c177838a812715a47fd408d81a20254049808d0082010c07780e1142620342a08a2c914f118c0d34889822e003c1b1838507063f7c6c4881282d70104021853b03e60e140b54867870a34a240ec047008612d425b881d1065058e1c28162908f09e4050827a903b1c74284480980aa30e23d5c05506de3e1456d87ab04f50b3e092836f0e223b8c1a982cf049a300a2a7c0e51ad5124617a8816822f207408b871f108e3b9c248881d022e1c7c42386f30efe1d7c2c8883689230014006800f100e2074021804506ae2074248800f06f20dfc433881886bb0c144e142938b26118208bc117001e0014006854f146a1fda08bc00f000a003408b80170a9e08fe3bf8a2e822f153c08b873d0e7611842c68f72822f20242a7881d06ba08fc406837f03e63aa408b423f903a153c404835d1032003c0068005105a1244022804101d214a411f881306fa0bec14986650cd220ec5318826847f003c0068005105a20641ba80e9060a09bc4448827047e2f3c41d423f801e001466f869d15e228a411f8ce89113003c002800d1a1620ec66f859116d2201a404c54f092220740078005001a202400b877f10060d7478188191e16201c1bf886796d23f7a404c54f0b121f7e64388168a9f124440e8095012602340078005001a210c1ae8819060a0eac2a78fdf0fbe284c3c0877b06ea20dc4018f0b184238041be8b810e06204c35c84610652083c10c883b16021fda2a7c0450086153a3efc00f188e3f7a1aec81d000a33ec1bc835c8a9f0dfc1ab4491903a0254049808d008a010c5cc831906c220743798043008a024c046809517322c7c423800d09221dec421875f15a624c2248c81d0126023404a8b990922010c0228b1f108e3e747734491903a010c0228093011a02545cc8b1f108e003c002800d0efe005a1c7c3af17b9045606284628227231408988091305044e462838f12ee044c46f883f0ef6261408a81a112ca15ec2c38f170d721a542488774822b153c4b2838f12ee1dec4c2811503e639a44b788c505ea044c46f899711121b460778f4e8a9f1dec4c288c5071e25dc08a81f3107e15043688d4f1aaa153c6308f1701321ae434a829f1f26384a2a7c5bb0bb90d561c483c683071d143b8877303062e541cf839d064228020c1c011063e28041d04115871e25dc0c187df03da222408a88f706aa153c4c143558226237c181886701c233b45e84115871e25dc3ef81ed1112357c41f89c9022a259408988df06fa229c650898306aa044c46f886716d2243c54d88c48307060c4c2811512ca0e3c4bb85891ddd149e17d83c883070e3c4bb811311be33b4433883f0a4e060c0e689c903ea07b436088890eea03842db896f0a3a2da40a7890f024a1d1478888f68a4f0e3c4bb811512ca20fc2c3857b1e2e1ae473e84910d2a23120c1c38f12ee20fc4da4115918a219c1c789770226237c67680e90a52060c4c18c27111207b44e0890f0342133441f8527022915e626786f10e6615e44d1818f01812cce3288b3916662f026afc38f12ee20fc74f4809871e2022650c38f12ee16242a747898d3a2bc45138ca0822b06b408a8dfc8da30e3c4bb87890da133b6433811306ea237a5d3c06b02722e9c51e8e2499b71c7c39c8772996b0e2c658c319073d31b61178cec852b01ac1c48294988f0dd44cc4ba78a7a2e9a08ac115033205e458383c8833306641d14be383ca272a4d3c3c7134e3482546c73f15131d7c4bec75d0b0231f24aac71d188d250617d892b87120f12494c37d124b0bec1e2472b86fa0bec1e5871f15a2389474a872a907b0bec0988a3d1c4a0f2a3facd2107460a740cd82c08fc7130429b84e68f7b0c141ca47278b2e1a0e34e87628a9f321c4624527907e01ec03e8f6f1fb50ede1218c2a876b))) (q (q (ReplayFast.packedGroup 6 0x267c431818d124620d463b825d052e0a7c3de828112d6170c09289af0a9a1d0c1a980e501aa207c12781728503230438e85bd162a32ac1448d2c84bb230417783c9166a353c4ba8ce512f61b045ef8b4f11e62e04388897906161cc412e82e10c86179c12182810de2189c1a98d2d057a13c434a896b0b7a2c526a7c22f0d42199415e82dd0db135163bd897a933f2304177899e9a6f230422b80b31aca005a699c6691c1d34be8028b769a4301141c94d1d8aee231266ece9319ba060a19dc31106f20cea68bc663149533ee37e877084430c54110838306752b9e1c18ae698ab0c2c81e406198aa01844ed4ced9c12105a674cca9008a1b1c30c82d71e0d33963bd897886bf17c4035835e99bf1bfc73549178632245a66ecb3515e132f616986b4986f30dc79a4cb38bea0f7a655cc0d0d823a4458a4ca9801e01144e44ca1989a1f8c4c74c8d926a2b9415a817917e9318609a8d5097af299c7e249db862a0c5c00b49bf93b603f44cb497992f231844df85990b0a2c546c68d8a937f31844bc8bd7137e2302633c3c503be1f724dfce190d4a0bd44fa875d0f1a1cf42ce847f1846302c4df86210cb131864bc8c611b0225e458a8d8d196531864bc8c610d5e2302630c76312f12f5e63089790e761cf458a8bd71ee531864bc875f0eba3a6c2c08d8c98b3045c3b74c558a16393c0358bff12c1312631981b4988f14d432d45bf8b7e02623d6c37d0e7e0f1456b83c705d21eb254acbd71e65294e31982fb0d2618ec36c432f8d562a541978a52988b05540a881d3169905a60b48037153d30e63528c871fb21d72613c30507520ca20c2c0b3030a0e82610c4571f81300e2a88b1496632cc459c4bb7976e0df41e242d585aa1eb24c5cbb7125500161c4898b000a2ffa600c3c911fe0b8c56e4b3f967e0f1a5dbc2ef1181070609a835681670c7c77f40a1878e0b5c0e080b3013101661268365060604fc1a9895d03722b745db82c9014201625fdc3c7078a077c5724ba7898218d43834005800a2e9a0ccc0050331269e00289a692ab00144aa472b800a1caa41ec00510791fd600287f493cb00144f244df800a137a5fac0051bf92f460029032979f00147a943a3800a0e8a33ec0050cf92ec60028d368f1f00143c74baf800a3ee25d6c0051f65095e0028256975300147dd4b9d800a32324cbc005132d2e660028ece972b00147104a43800a290a536c00514d92e160028e2492df00144b74b83800a3c4a0adc00502b50d7e002835e959f001456747ad800a1eb25c0c0051c652dfe0028e14969f00147024b3f800a369a59ac0051a412c460028d4488bb001422e471b800a1c6a583c0051ae906160028184960300145d843d9800a0f621efc00507bd0f7600283dc926b001449a4aff800a2fd2578c005175d2b960028b0685b3001416c47dd800a1f72507c005141d0266002809895a70b5c133452d8a5a04e41bf8dec95970d944d74ac98b1240aa562c40f19790e6e2cb89f719ba1d8a1ccc7fb012639e44d142b9800a11c423e807b02f206745838ef905860a741cd839905720262561cb7f10e52abe29a84fe94ef038467244a7894e2bfa535cde10a09295e002873707720c2c1ee83df07b631a455089c71622090c08d829310221424359876b8b4e1daa416c00510ae0f641ee850b0a523154813882c918b2d3c3ab4113918a044a310c6211ee9082e310820a94a32e140894a4fa03e044a1c0c3810225292652481129427408c08949dba036044a4e7cd9902252736310902093933b94089442f8c4210ba4e1cb35022526d63108fd484d71884135425784ae044a4cbcd97022526167ac8112840f188410349839a66044a247c48f022525de6f5811292df3a7408948ff91fe044a4b2ca6b0225243e78f81128bef17dc08948f79592044a444ce6f0225210e5d4811282b7056c089435f86be044a032c065022520fe3108e5090773bf408948379cba044a419cdff0225207e40f8112905734740894827975a044a412cbfb022520766248112903331140894817967e044a409cd17022520364e781128fbf294408947779a5e044a391cb9d02251c866a981128e372b1408946c99956044a363cc0102251b0e65481128d7f319c089425d84ba044a35ec62113b51ade52b81128cd72e0c08946619596044a32fcaaf0225197657281128cb7293c089426584ca044a12cc2590225105620a81128cb31afc08946578d8e044a31fc6c3022518ee35b81128c6318c408945f98bf2044a12fc25f022518b631681128c731c6c08946358e42044a319c65f022518ae32d81128be3198408944918c4219aa230c7230225116e32c81128837197408944198c422092134c62104d109b6310826c852718fc08941b58c72044a0b5c63b0225058e31a8112822f1af408940ed8c56044a046c633022501162f881128087188420d40418c421b2201bc6210831003e32b8112801b1d1451d4005801e0014006803710861dec3c08803106e01142b28043011a11842c3882d0342010440c8af3106605ac2db80ed103a1362046c491008a00dc4218781106e003c002800d0ef6200c35c808d0db6173c73e408d8d2a205a021c00d008a159401b88430f0220dc00780050ef6200c2bd8551105a116c5798041806e210c02281a110321e0441b8005001a003c3bb88070082) (ReplayFast.packedGroup 6 0x125423286b308ba1b6a232c715081a188c6cd86eb19aa06ec7e58797088a1fe43bd85ac88bb0bd446041d38e2a09fc27780051146192c0c2893d081a263c46086a1202618a42f286b30c3a0f84210849505ea1b6a091c06104fe13bc00288a30c96061449e840d131e01cc46086a10bfe13344a6883510c6152402a8425084611941f08123041e008c30e8ceb07ea34e43d980d11f821fac0aa888503a61272091c49500aa10343258f8504f60b8c16380a90db63f2c35981231b3506164bc807311821a84030866307fa0e4c698894f15821bec2fa88db041e08ec5c7890b05ea1b7c250818516290e661fe8543141d09fe1cc8037127a25d42f380051146191c4bc807300c2253449188350e1a12443cf88db04322e3c64e8e430c16242c344868d0d1622ec479845d04fe09ec17182470db21b7c3598623081a25ac54f8863132a268c2a68d450e8a1ae45c184a91629117600288a300c225d41cc893d0f3e236c10c86470bce182c45d88f300aa117443148bb95b6107c645479f918205a41cc800509221e7c4318cb9073224f400288a312ea0184479824d14e636bc35982e31c520f223cfc399127a25d42f380051146191c0398061129a248c068879f11b604340838fc5110a218c62681f90e1a015446288f31012093410d8daf1be231123cfc0d112ea001421ac8a300c21e7a1ccc39912ea01cc45d88f3119e236c08384350a6a01cc26088f3119e236c0838005114625e4645840b1b4a24d638e8d44919f001445180d1198522ee1cc88bb118b01cc460837917ad22ee1cc80d112ea0014451806111b61e7e10c867d866201cc4608979075e0eac4428c2112150e664ba88c112f20e6417a8cb911b619f41d783ab110a242c12e89ca8cfb1174431867d12160014451897900c208645c7467d91820bd400288a300c20f141e4837904ba236c44282191d7d117646082f506fe0f121ccc97511e60e6422e88db070a10ca22ec147000a228c20e894d106a11722dfcb8f1215117610c8647148a26a40108058873325d422e839911b51176039897511e610d429a84c10bce0014451864709d20f841ff89db1e6d10d6431800511460934386864700c225ac62981251ac60d4c4e986ef0d6613d42d387690eea25ea219c8c1067e0ce411b89da873323cc00288a312f20c8c1c5838f134e22121afc10f1f35097e03988c104be40147d882a50d32117449a82bc84bf01cc46084571f8219f47a181ad1a6e08ec12f42f7870a3d5a159c9350575097e0ed8b3515ca39d206ac2b3126901ce06a8073110a2f8c46040d581aa01cc4b08863110a25e45fc8255166a351432c88c105ea00144518639103e30343a18b1519561a9c320841b001e1b6c49e8c9712e909564e588c081ab25e46a2896100c2218c00288a30e1a2fe4460807305ea22144bc894d106a0f1412f88f3049a09544e586ed01aa07341a985730ad232dc08e8b5284bf230417a806112f20de446d89cb01d2270412e890a84ab25844318061000a228c325870d11820bd4039888512f209344e586270c4a2cd412e840b0d662f7c48585a70e620c2c45a86f106a625ac25a811b0e3a38242828c0d19562c542a5843508661a9c6058ce281ab23042f286eb0bce2f6c26b897511b60f8411c86a10c3901ce4bc8961000a228c460857701aa236c03983ad12160bd4672897b02d21d144318bf9101a0f14071870d0c960de457988f312d6093400686b314b101ce4b080d511b601cc43188c102d30bd41c283c480e705a410789790aee038c46082f50a52095403982c30d1223120b4c25f12ea25e42bb806101c606340b486410a520014451894d12462c9c1f583ef04aa2bb466c80930d161e7c03a428b815a16fa12ac8c105ea095212fc9790aee038c46082f504721a84161807304ab2f1c0cb41698a52230417a816904721a8469882f7119d05a64bc877b12f6230417a800511462534491883512ea3194579896b02d2045c3638e091d223e320b4c70d0bce1374462846d0d121a2c1cc86d9048e30d206ac97912c215dc1d780ef01aa218c03080f58a522cda06ac979075e018406a899d11e503564bc83af01de15dc03080d501ea198c5ff8b3681eb230406a86a105ea339436c897b0d822e1460b40d592f20ebc0778061000a228c6fc897480c30d8c00288a311820ddc5fd8862800b035400288851316218c1b78b4f11e500164bc8d4500c21cac030800501aa0d8c460897911e60da446d88bb01a2041c081896113b615dc64989751642297449e406181aa218c030836f11e5018646080d510c60dd47bc88da800b03541b1826f000a236c030886317f20dbc4b0902511e5018606a88c106c6018417788bb0516040c07a801704aa2e141e640058a160354002896106ea0da443188f304be05a44c7804300d60d7c0ef8df686bf03541b1806b17c2290a12fc25f06be263a12fc25f01aa0d8c09c8356800b133406a836917f20014479499f9c262552472c2ef137916fe23a84b289e31d0c2df428199ca25ea06ac8c105de03544de88da81ab2edc46082ef125623cc4bc80d505022212144c635082a3692140c3af11ca218a06ac0d512162304177897904ba2bc46a2425d91821fd41d186a70d2a2d9a06acce512f6230417783c9166a2f7c4bc8b810706236c1d58b4f11e61c440ed830b0e62)) (q (ReplayFast.packedGroup 6 0x2fac0918e1d181611c4076c6df0a92045c31680ed1e3238aa0c2c2191db904ce4428979075a0014059897500c20d7445141319182272c46082f5016604bc041807312f2079459a81e904ba076c32c8e2902622ddc76481ab202a139c2a48133024638246a2413385861b6c2378ebc826301cc4609005192a2f9a097c12f12160344041807300c2001445188c1129a248c41a82f50262236c083810f1f8a043450588c510c617e4538888511e6048c3a48ba712d6314c5814131800a02cc068843512e904be097813112f504be4bc8073025e236c0868885075a23047e28225010617e408789db0e62018438588c511e60ee4106413180e604bc46d88c11f8a089404185f9021e276c08b863919f61c1c77a86a70262117414541318942243a097c0d112f201844e0412391821a543538b148167048c46080830d42205c4bc882b11b608ec1078061016616fa091c0731182020c3508817001e25944bc882b11b6083c0308123110a0ebc0978fc30b7d04be03988c101061a8440b8227001e25943c784c5041e20ac46d80450e0e118447e88f28247230403980830d42205c11d800f12ca048c7e18d368247230404186a1102e25e441588db041e01842df40f7814a1f0c17240c391762912041c073000a228c460827f0d42048c4b580f70486093447987250106142c097866307fa0e4c72d8d850e0617d400b80c306c104be01b8a9f1899020e00288a301ee0934479827f024625ac039808304e204bc098893d006e015454f886282632304350807300c2198c1fe8e5b1a62034433e88da825f01cc00288a30a6a14dc49e805510c5020e00288a304fe03dc12688f31182020c46d8239198d020e00288a304fe048c32580f7049a23cc123824b048625ac041812f04fe048c00288a30c9603dc1258247049a020c030897912d623cc392824300e61304460894d124620d420183fd162200dc54f89f110c6046c09e813102a2005c44280d1044e17d42278dd8825f25e403984c100c213a406889c10ef6242c4bd8b1f023604e40a88862810701844bc896b11e61c9403984c1000a228c460894d124620d429a853710c604c4442812f010604cc485845706323f045da8d2e826725e403988c10d4201845c789c1041e034430e8b770be64012097c9790756097c485408392d601cc29a893d00c20f8421384e109c614dc4318923143604bc04180a71c0e1eda097c06112f2286c24a88f300e6100c588896b0e4a130446086a1129a248c41a812f01ca36ec0d78ae50dbe183c232412f82aa05440d8812e82630ebc07080eb19b205540a881b10f2503de00288a304fe048c325897912d601cc46086a100c22534491883501ee142c29a8537127a218c02a8daf04f6083c09886f90de61c743928c3b12f623cc1f0840309c631a4213833d121602a446d8d3717ca0c0c44283bb075e307c3474131800a228c091896b00e603dc29a893d0a6e218c02a827f0c960184386827b041e36bc17188c10d4204c40c280051146048c4b5807301ee14d449e853710c6015413f864b00c225e4285827b041e36bc46086a10bfe248c41a85e50dda1b9c2f7861d07c2100c2718427015204cc0e988db065627041d7890b04be22120e9c9db067904ce05e801f0f061ee43f4821f093a0c9c23484670ead04c6039812312d6130400288a304fe192c098840b0266142407b8535127a14dc431805500c21c344bc850b04f6083c6d782e311821a840a880d103a61acc31289d30bca23cc30e840309c22c44232cb731a89074e49e80051146218c02a807311821a8436d8495084e0f8430e8b770be6302c6014133800a228c091896b00e603dc29a893d0a6e218c02a827f0c960184386827b041e36bc17188c10d4204cc0c2c54d0c4904ce091896b00e603dc29a893d000a228c29b886300aa09fc325870d00c2142c08d815101a209ec1078daf05c6130446086a10bca1bb430e835307c2100c27088f3084e2c4409e849516e61c1c00b86db0d02188402082df185503de00288a304fe048c325813108161c34039896b098223043508061026624f407b8863189a01546d7827b05c6083c0c283e10806109c24a86db0dbe1acc30786250dda074c08d835302a223cc06887251622139c5df87071a0231720e9c07312f224d44f84185898230ec64d41338cc60ff41c9843d1a7a396c0128398826309fc38688c10d4201cc098893d072617943134131800a228c20e80f710c60154460827f0d42018462686291b5e109435982e31e8d03de01b8073024625ac260827f11822a7c29b88f3157e03dc00b81310bea089c3508ceb0e3a04cc4f086b91b8d04ce752822719d6382477a8bd31e6904c646082270d4201cc675806112f631a448580b305423f0c1cf40f78a6e13044ff813301ee1be438e8a0d15562bfa091c27f0bfe01cc2668061000a228c4608979124620d43258185127a048c0a381d3041e32bc11d822711b6005c5c780bb121604c4809827b0dda17bc0278329065a0ebc0794131800a228c4bc8243049a23cc0988b1f1a89074e13f84ef000a228c3258185127a10344c781d30c8e0f842108aa708c9191e00288a30e2a09fc3258185127a103446086a10c3a11742f286230a9b1acc145c6db05160b0a232c0051146092c13f84ef0c96061449e898f11821a844bc894d106a) (q (ReplayFast.packedGroup 6 0x163405a858a8cfb1c7422e8d0e8ca716e409b86930eb5178e33e86530e76178a347c42d0ec51a060818b748cfb1dfc5178653946a22e2323c3850c8b07cc1e3462f896e143c279462d8c9208322aec55d128d1886310875f2006070c1e34621894a0f1a106c7150912121c106461589561b7a0d8c94b0c92146438a8489036216da307c45d106117e624384850225157624484870ab9178e39e816b0bc310b47b945df88ba1dba2eec2810ebd176e2c58589038607d42ecc0990fba196436e45d78a8a07cc2c445d58e2e40e22e9c36b037917461b586528b9f1c6477045cd8e26295a2e4c7171fb917160078ce88b57146c2d5451f809e147a059c7150165170e3268808876b160c1da45bf88a63f1a2ddc37f18cd16e613f8a948b6f1c5466a45b586e2364a1b3c3671eed16ce1be83c6894312847ff413784fe04da1c6c38d167516c63328bba8a9717242a541f78b9207da2cec5c90b3915262e485488967172425945a18b9217122c8c5c90b8500162f080048b1f177c002458d8bba00122c5c5db000916262f1800483e307c400241f583ea00120f0c1e10009078e0f180048b0f16c4002457f8afe00122bec57d000915ee2bd800483e707cc002454d8baa0012299c533000914ee29d80048a7314e400245458a8a00122a0c5d3000914fe2ec8004896312c400244e18bae0012256c4ad000912ae2558004894b1744002449f8b9e001224ec5b9000911c62dd800488cf16d400244658b66001222ec5b70009113e2528004886b161c00244338b1e0012216c58d000910a624f800486bb162c00241e783ce00120f5c1eb00090ac62c8800485531734002428b8a820012140c589000907b60f6800484ff14fc002400d95e207b459a8bdf0e8a384c37c83a10d8200347f9425f800a162429f81370ebd05ae00a801300161f320a0c375135d04de37e873b0e7a2a52097c635082a05aa027c137000a013c44d841d00ae18cc097895b022e209475a8774825f015c027889b0c6604dc002841d025e142c29885190a4a216c4a5894703e635540988a5302823332097c057009e226c09b8005026218cc243848514a605044a8864f08420f9c097894682830bec3c48f971fa23cd209bc77f12b6013c44d80570c661e044ab82fb0d8e1a9445c41138c9e30ca027c41d00ae121c242813f0caa03b442d8137084a1084024804f07c2044c4a383e7198a25440a08005102601aa0a0c05710260dcc4ab813112b605045c78fe7120505062db853b06e6015c09f827102822bfc08d813916de23aa0a0c6fd1085044e09f837307c2246422188290912121c266814112b609fc0028541022613cc27c86ef097e046c14082190422097a140c32d01a228b213fc14112b6015c3c087df12ad050609f813102821dfc00241418912121c2a08ac90b12252c78d84e4826f1214243837301da216c20e80570a1614ac28c8525000a252c4a386350982044c4ad813116d616244f9887d13be355c06887cd130a3b4c481411380ae252c26085b715fe04e44a584c10c6a16dc57f8137022637240a08a2b1df503b632a80ec84bf35fc1fa425d824a13e212ac487090a1914619420d89e606c6375808280af015c002878112ae097445c406b8f02255a02bc06b0bce254402b8a291171015e03585e712a206c44ad8255041a17bc37586ed1232021441484890916121c242813f006e24dc32480b312961c7469d89470a4a0ca4314832b13323b44212801f0f0e09c43cd805684bb06c44ad806b0bce3c144a842559172097443e83af04a909766a389570756240c0f68af084ab3c144ab420d8362256c1b9837506d2226c42d872b11d506c603585e712a206c4098869d0f1a240c3bf88b9000a29e46e7820f184d074e3328d7c836304c41b488eb06ea216c1b9889b06c601ac2f389510bca2994332883d0d3a088c3c7861680d704fc03589510c86020a097cc39117101ae097889b0cca04fc0418649126e01ac6be81318ef6255a035c665027e0c8c4ad81b100d6216c09889470a52279466241b192b600143c08f2912ad04ce17888b880d719942a2806b1aba0bec5138615052904c609883fd142214fc2c38d9f008504c61fe8a110a7e2b0402184c1150a3bc4372412f827e192c04141238cc60e6454b40ed8a6233fa059c51919a9020e243848b0c4501ce74d875f0d3618ba00bc77b10d50016097808300e62304002841b05ea0a0408b863919f6209435b842d085213a2002c131110a005c00288c100c30bd41e24005816625d400288a312f20e141bf88db071e23ca00bc073025e048c6508131110a230417a893d12f202cc4ba808300c20014451886316ee01541f08ec902660f240e6818511b60d7c1898a69002e101c26286a708de139c07686da82670014451886300aa221446082f501663194097890b16d2236c65c8a6911e6108c21383c90e2201844858863016631dc00288a300aa319446081cd0552054c6a18125041e1eac0548f84824704c446082f5025e020c4bc874b13fa0954091890b0266236c2198a69070a0aa43bd82b112f6308c31c8b590b41048e12a813111820bd404189790e96048c5c28659053a302c1ce85570b41048e098888504aa23040e682f5127a04bc4bc80b312ea020c0398061000a228c4318c4d00aa061446d835f062629a400b8bf3098a) (ReplayFast.packedGroup 6 0x13aa197c1b1105e08e463942eb8e761cf479a86fb0506185a0dac73b0e7a3cd437d86650d3a185a0d8c1b505d606c20dac73b0e7a3cd437d8e39036a18741978fa4836b0ccc39d873d1e6a1bf471c84eb01f604040da80d10e7e083c609832d060a36a2199c73b0e7a3cd40da86fd1c7213ac068873f0df63e7c43a886d0d520c141b98b190c3906d639d873d1e6a1bec636886f0e761cf479a86fd1c7213ac37d8c6d036a3e9430e41b581f6042c11187f683631cec39e8f35064606c40da800e85d706345178323028e1dfc39d873d1e6a1bf414084eb205a2e82141c73d0e761aa412cc6ab18e506d639d873d145e1cfc0da86830232021c2c98e7f113a0ee44ae425597720ca20dac73b148e1a0a0d8c73d0e761bec30b861b0d521aac00a8f3e82d7038c1bb8afa822732e419a8391091902263bf842c810f16ec2cf4085875a3472035c04f024a06cc2ea815080d3157c2b0870680af08cc50b404f80d6013c3868069128e122424380570c5e252a032c1e30131015e2f1805708ba1e7a02bc04f00ca24dc01b8057113618b40b5885b11d614ec60840578896021404484430892021c0348947009e1c3429282551072192402b88d30916121c6d6845880cb0194475816b0226226a0b5c04f0e1a122c243864b158d044e027805711a6239445c40af895a07d400240658a723d8c027805711a6331c027805711a622e411282370f99013e0278069128e112c22484430112021c04280af0a16143c2908525106224dc20a841b0956019421f8db508ee11e42c585890dae1b7c24e82d8815f013c4a88069128e121c24280af022624da057c0af0bc606c44ab40af836a05ac12c80af126d0966027895100d217e44a3416b84b2013c4a88069128e1b84385816b12b624dc08b864f07ce3e9c3034259809e25440348947090e1214320841b186624da0dac487090a0f840da8641083634320dac1b50dba0bd445c41b58bc6255c08b86e483631e04255416b8836112c22484430112021c042870b0e1e256c41884151049019620d8069128e112c22484430112021c042850f0a42019441840af80d612ac20d8069128e12246d0808d882a14e421b4065882a14e42558436809f01140328937009e234c0d888eb08c20c4400781b5015e023456086170d3e05ac26587070e861ecc4ad408d80ca24dc046889b0caa01a44a38525090e121471e41b5926e013c46980690c3631ac019833a8363019449b808d1136195402788d300d2251c2928045090e121438887b30c5a01ac4ad885b0c723314210853b08ba0f845e580af0267003c30d40af847a1092046c065126e013c4698069008a18ac1198c6b0c321ecc4ad81170e4633b44e24065815e226c22d844b0892110c0448087010a02344188635082a197412c806b0a721ecc4ad86bf08ba13fc26384c907ba01940b540af8bc61e7c22580850112021c2218449011a20c41378888811b1574034c06900d7178c0354083898229240228c3680d306c403488d3009e24dc25580570f66256c23887dd0d6d01a6057895101061904328864f0c86226c49b84ab00d218ec09986dc80d306d4255827f0362023436e900705d6119c0348bb1088102360da84ab04fe06c404686590c6201a42208bb10ab615442ac846714661c1c5d48333175901a613f81b100d210ac04c820d038605ac21a8588836b12ac13f81b11e2a10dc21f83f7036a196431d809908ce05aa0dac6dd050606d2098c4ab04fe161c20a8819176210da041c1b10b4a06c430780af12a2178c24484871296020c285828b04fe13ec42d89370e2618b444d84f9026204944ad89c311d5020e4a581b10c1e02bc4a88083126e1c24279466183e6059a041c1b10c1e02bc4a884ab0f66256c23880830d6e2b9445c40838bce020a2d2c7b308ba256a057c1b10b4a02bc49b45a584fe0ff43318ac1041a05ac21a8a150b4908362a8855909c902be0d880af1136195420e87b312b611744a584170a320834391462d890e1214076460f889611242218089010e0214385870f0c1e256a057c1b10c5a199433080ae8c5b1074285853309f618b44a54661809e0e0c46940af809e234c119841d0916121c583810f020e03f405787cd0486096438686490c5106c63308937009e06c446947b786ee2c6a212c2290f9906c63308937084a1cac3d9895b016a05ac68786390e3a06c205ac743098615ec2c68ba909ce02d42b18011062a04340df818701320a9c52646618cc2109439584ab07fa198c2c58ac10af605aa3d9c5e3026119864a886610e13190c2f3870d010519862f18957084a1cac33084ab0b1615ec0b5863b0eea1b92330c4250e56112c22484430112021c04286610e121c2c387895b1062343c08b8e0902d5198649b8951084a178c395844b0892110c0448087010a198441886350f1215ec0b58d0f0f3f04c44ad478989823562395c44f086a162a330c4250c9e13ce28c804f11a6178c2448487090a13cc0988421096a19844ad44258bc6122424384850a1614cc145827f1296216c49b84170e1e18b44a8864f0e2613e40988425024a256c02a88eb1386226a389c64f041918b631685e312ae1c8c372c77b12b519861f086e4887b116c13f89bf07fa19844cb843d086e08cc11e81071c991b9627484e5021e03f421a857b0f9a05ac18a8a48816b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c0e287631d061d7c39e8c7e8faf04643bf81ed06821a043eb860f08c60d7464387f5106b0c2c1dc8ee28feb213c1d5886888c707b44e5835d03da239c0178f5b06ba07b408681a709d6248426289d508c63244227858e805f04342668009005a00bc490883482330d043bf868102321dec48847d786ba0a2c08089df114e1632340c681134e0d740f687a90fba05e40d3810d02020e2a340c1ed0a4d08c61c28a2110da3ae440382310d011efe0f9835489eb12fc09384f48f1b3cf43c68bf312a51cd666b875c874b083c53c8fa91e010d1604587be85731bbc1a284f4856f07cc1e5415f94ce057a15ac37d0b66078c80383c482bf27bc403823702bd03561d583af1192244c06a888c854b085c0728b46837f04940908259036a1f5c56241a39a821cd41a7811d048a1e1a03bc2f300ee0b0a0cec2191671035622b80d508aa117c1d2880300f61a545e840f9833a0e8a06ac0d5191a03e40cc81a309061d240c08bf500f62c041d041a388ae01f40d4817d02f2200c0188ef9004a0b0c14e84730172026207cc0d51caa0e8c0df8b350336060414e8acf0905035615c83a301aa11f424185530aa229b415c83a3034603e206ac2b907460354152839d056a03e206ac2b9073a0adc06a42b983020ae424140d581aa1fd407c42b988ae05f415c8802854b115c57e82c3057a01ec15288031ace120a039ca2f00e61d7243ec21b190121e65108f5714ce200a42bc705062e29aa2c1c5830d263b022c1c8570b0a326207ac0e1075e15dc07a41a584fe1aa42c440f988ae06945fa80f911c6160c24185950b3221e22c1ce850b0621e64c381a112d1218e3338a4a880f1acc41e4011881a3c240794007800e004407e8ba909d609fc2034233846639ea42dc38316fa232223bc5250c9e0f9c3038e870c1a344c37585eb003e036c26b87950ad615d423b4023804600841984857990e2322421c2810eb520f63248d8e907326940a840658a72019241acc79067920c60d8875c8bfb11942fe46b18d8e045c74888ff0d6120a62be842d123502be0f1849d00090196255845d015e2f7c0328004903319a455148138cd20bec5d248098b3a07ca25ec5e7097a36fc2db4089811222f23fcc383078a0f1c0f190068fd70e143f4c1e5078d1f9e360809885e30bc4585416f88ba13fa044c08902de259a3f0cf81058102263f0875d145e1d8c39d873d0112246a3f0c16f0d4a259a0e5c379167d05be3bd89690f02072c0b747d18c6a10545df47cd8a72162a3e5c12513a51f0e0f181f501311ef625880048f671e040f9476b82360d243b585028f5307b41e447a586d6170a3cfc6f30df20f1c1e28a830fb9072e0fa89ca82df0bd41e482f503c602643608bdf08ca13845f686db0d4e246a001caf9060a11c43ba86b3022e09341a98625023617b40e5800302de1ef23cbc6cd0ee9185633486148f271c7422e87728f0b0ebc0a047598a3a257a389c2030f1d023e0478c608a5b0dfc0f9852d1625059e083838502cd1c2608383851d9a05b470d8b5e8dcb12ac20d8539082a17640468589087e2ef46da45d983ea078c2ec46e19cf62a7235fc4c30af62622355c3fd150a2b04354c4350af6120a32ec9fb148918c662789730263130431a8415155e106c098462f83623c9a315c987145e18aa316c1710c5728d446446118c76237a307c1f505fe0f222fec63918b106ae74c8ab3035517e602285c5149e045c348869f082e382400945e9948a18e22f1c4350af623b22eac7e313be37d22e8c9b704b1013e0278c4480b3013c02c4579809e15e224bc04f092d12f602784bc8b93013c2e84567809e159a2ddc04f1b21169602789a28ac3013c7d1455f809e17222aec04f0bf9156e02785e88ab3013c6ea44f3809e323a265c04f1371131e02787ca8917013c69141d9809e07621ddc04f07751136027844c8913013c67b4487809e1e12242c04f0fa111de02787e688b7013c3cb444b809e1ea2224c04f0f49022e027808a8887013c63743d9809e1f8212cc04f0f2508fe0278c82836f013c5a941b5809e2d320d8c1b7041e06c4517873d0e761cfc0da825907b208fc48d8905105e0c141b9899310ba309c7cf81e51a4a167c476442b8ae22ce2212cadf1ed90f660db873d0e7608fc00980150f1e204a1c8c20104d10bae227858884b308fc12c428383e6163212cc283036e1cf439d86fb0026005444e878f0cca185a11fc283047e1a3a0dac1b5036e08cc39e873b113a28bc0448cf2836b06dc11c873f1162096451781b50c8206dc11c8229047a083c3fb8a1f109a0ddc02a827b04860bac4578d35001d044e39d80871ece044a175c6f30dfe2d1212cc1b5036e08cc12c8663113109660db8a2f0e7e08e4114823d04b2287c3fb4259847208a411e82eb10a6215c42c845b1a6a096442842eb86ee0bac45b845b1162349445742eb99720de41c887f684b30de41c88cb8836b06dc11482830e7a1cec37d86170f1e06d400941b78e7a1cec37d82eb0026005400583d904b21872095c03b036e04aa197c88113322122175c6fb0d5218740dac4770ec506c6517873d0e761cfc37986fd0dfe1bec79a81b505d618743548d7b0eb2004c00a800b113a13ac0d888d5066e3b647d78cc706c6173443c42eb85d61844197833b8b261d8a197c73b0e7a06d419743338b26) (ReplayFast.packedGroup 6 0x19c4337888f0c8a1a2c461866d0d12303c05bc1171952003c31c86d9016e1b5c16b820a8c8b1c4432589e68a2312ac2a28004889b0c3c61f435787120ada0f5ceb710dd02860f58093812602820f5c66d03d60f843bd88c9150e144426e88bf0aca0d5a050c77b014222cc464844d0bfe1e043a88af309ba22fc0328f208703015c1c041eb8d16230c3378671011622bc344871103d622b43228755111e279c00789648eab015c5e246459186190430f896500ae192c44743578e3a117446a8bdf0962082e22784f118e507ae34588c30cde19c4344808b115e1c444d4820f0c3e1904332800f13ce223a050c5730fdd022e0f588c90ef6231c0458ee91061022e0f588c90ef6231c04580a106f222b41bf884d01d20df444783630416230c5458b3283d7022c0508379115a0dfc42680e906fa223c1b1820b03d6230c545865117820cc459c86890eaa2cc446341eb8e3e022c0508379115a0dfc42680e906c63374458830518520cb40e2820f14f102861ab877f11921c7c0f588ad062240440508a5a83d7021c0f5884c872319541c842d5860a264a0f5c2d5041e022c0f580e9185e231c3bf878b119116863c088c686af082c322884d06ae022a249c3c706b7124c1e24357856a0f1c1e2888f039a1f0c0f6837705ae21bc1ab80e315dd082e045850b0a52148410542d5998e0b5437f86f306b20b6e1ad80a181420f1216ac8ad03d6022c16d886f01de0f141e382d51da622c2249c1e30fb90b5656b82d519610b6e16d88c70f1623243bf847b83da0f1a16dc77b11c9023e57988be8117023c45682db20221c941bc8357011622f418889ef15d240641e1439186ee32fa16dc8bd011e22b41bc8cb9198e0804475408b811e22b4663808f115a0c441bc87dd183622fc0d782ed05c60b6c44788bd092621bc40a820f0722046c09a813b109a349c1bb851d1186194413c8243202211845a88f8519ce291455b824b08da022c70142db917a023c16d88ac811f24a445e88fd118e1684464808f08f61c9e341866307fa164c2c08ac118e511ee45e88fd118e3c043bc8a88811f07ac45b87ad111e023c1bf884d0e4e3c043bc89f710de03842da847b10851c9e0d887270bba16d4437408f916e1eb444781eb078a0b8c3ee808f109a3e141078a791e01023e0ef889b011d1eb604387ad169e40fc42648fd8b42303a0aec4c10a6a0572479c1ed06ba1a02234c46d08d2109a46dc2ab04063cd4639869f0c391de639d873d18e61bcc37d86fd0dfe27b4458830503d6309c196886f01a22a4471b45a18e3e07ac45e848f118e16842f48c730f021de43bec435089e235437e87450eda22c423c877c91ab2f7c3e1858e8edb1db423888638fba1b6a3becedf09d51de63b98e1308e21f0c335c7dd079117a63a08e0a8b4322f424788c70e3e1d0c3b9878108c9165628788be861314cc6cf4023865237346dc83070612008c59543338dfa1cec39e8bb1066631ca27ec73f1161123e39c843d92fa2a02097c41b025d0ed6255858a86f717d443142db86f628e44758f7c847b12ac13f843d00863c3a105c50f109a14b445f41eb86ea236a0d5c597175d057620a865b0b42278201ac10d1d960c4c1da85e905b600d4114823d0fee13140be892d035605741ae85950a9231cc27e8bb4806b0b6c01a853311461304189810d0e8a1c740f587070416077201ac5e9116e230c16d850b1d960d8c189810d117e1de401a88c9092622bc0f58f4b081a223c6e88387109907ae3a283b50c72273c3358e5718e61e3c7e64035916e230c32788bf041e1df427583e1006a3b243bf8a450c1606ac0d6828b0dda05e406481eb109a0264771848f115d1de637b8ea7118e1dec66e88c885b70b6c0868229047a1fdc2628c5b09cd0b6e2f488b71d960d8c189810d041e230c76687010dfa13142608e1f1f1e105c3bc88c9092622bc0618a1305b60e7a3bcc77d09da3b243bf860d83da06b22f4c10d041e1de43068b991b82230c1f089cd0bd22352306c535117e150c42687790c1a232438f88af024a18e476583631ac6395c7c7460d8ef21bdc086820f0c1a1df427583e107fa27323bcc77904fe1dfc29a88f311911de647e810d076a0c4c1078b9912162324487835d139a0f8427484c10ef1243e08683130e25242e461877d09da0f8452248fd91fa2356464860d8efa18343bf827e8c1b043410789971186139c63184ed098a0f847c788d50c1a1a244f489038ef6231a3bec59706ba1df4463471389ce318c27684c50e260e7a47ec3130e8a1dc47f7839e91e704341da831304fe1de63a283a1073e05e410185910ef116860e485a091d727bc08787f691cf06c476a46978d2e3e92472cbab1191237e2c0873d098633d246dc08710992356328864b132e230a330c28b0cc1234e0f3828b06ba163221bc27f086d11ae2358756919f1f0c1e548c58a6627c2460cd571e46139a21bc6690956185436e8437205219dc5d848bb9392045c20d841705250e461ab835b0722118243cc879119122e61f08eec914f12146f348a38efe232244dc77f051522162a88590806700cc588463d86d218f20b7c53309821c740b741e183e2078404c43dd898a0f723faccd30eb912b625680988a8f163c2c684ab0a8d1f5e1c283c68d0309fc231c4ab0b1104661a0877f0d02183c08c835d08c6)) (q (ReplayFast.packedGroup 6 0xda44d783a909fa1d82099c41d0a16146445f81e70266231c6cf868303d71e2423c876283cf14ac14088c7026704cc60741bd811622bc0688107020222b443783af15c504ce09488bd0a3222fc298884d0a56142c20e845d0e3a278401b845d0266195c31f81e10b1a06de21a81578af631ca099c4c10e3a11742818e090ede1d0463984351a9a055c2c641298a4a000a05dc74b06460ebc05d886e81b7045c3198775104a117420b4011831a000c45e835d01b623cc00888b6814f16ac45f4011803e034445e80f10022318c0fd81fd0f26029a008c0d1117a022c4578711116620540788c630f2622fc2d5801081e3022c4578533051622fc2d5884c81b7034445e8639022e20343ba86fb0dfe1bf46318b731e02294413f84fa801b000c45e878101160c8c00640a7a02622fa02bc71d118900863c0808b115e0da440688ff0e861df4639400d83da0f1c1e485270fba0e2c23888d280071d2c04588af0e2222cc40a8057004222b4181836901d203bc07880dd109a21bc3c0877b03ce232400683c7017622c41c48731111e029c12a8211000619aa05dc1c50ce102de3448686811f196417040539ae2099a010c77b11920084029805701a20cf437f880c8043303c04788c31a4e015c0688053143e2134071886f00421d043a18c730f0207b421981ad090202da010c057011e230c50f884d01c621bc0298639062e034401080450e0e12d406684d70aca15bc0f681a680430f8404788c300a6028469380bb011622bc0428053011e230c1f080570142036c1148021116620544db879502661fcc3ed844507c610443bd8781116e207445f87111746173c09485ac81b7022c4578085111e0db4388808f1186349c18681f900a622cc40a80db143e107440e884d037a22fa099c05700420f8404788c300a6021445988150f2a1f4c1f9841d0142349c06dc08b0ef6232400785f881430114099408f811622bc042888f0646015c068871111662054050820f003e084c0db84d509a60fac301860501b626dc19f8385109a038c0f586f1011e1d5a0f5c72d0e5e0f6206dc0d701b607ac42641b780ae028400f820f010a223c32888b3102a06dc26b85730aee16ec43780d71d6e21320dbc6eb0976082a050c085111e194402b8815179a06dc68284d70ae615bc2bb886f0142213407380d70ac106de04588af010a223c1b686510bfe014c3a58f21036e1dec46486390836045c35882e30d8506de2ff8f2107ce0fac02b8021010a223c3288bcd0d1618040db829101ae036c42687eb10dd0a46042888f011622bc12280530e2222cc40a87950b4a1f6c39784110de20d1c3bd8ba31192222445f41b780a617fc790841b0d1202144478651011622bc1b6827905c61b1c6074053811622bc042888f06da015c38888b3102a093432580930036014c2f38a730416134c1f581b715ba2adc4238d150d160b943e084851a823faa105cf870b7506de04588af0e22015c042888f06da093432580931166006c40a8053042626dc3e4820f14e6179c06884d30ef606dc4e383530de206e41698731077d06de180833c8037006c00f827a81270c3c4ac40539186024c04588af0e220214447836d0c96093402b8815036e111c4e383530372082c26b84b50dd612dc3228627117e0b4c2058291025a1ec43ec844b081e1264029420b87c20344694820b070a2132223c1b7088e022c4578085111e0db4325832311662054376830d1a8219143c187ff0f721dec10f8dbc836f230c04588af0e220214447836d049a015c06881b707c234a41c2884d01c621bc1058353061622c43bd842f801a2322105c64b011622bc126836d01a2046c092814b117e09ec107833d0e061be438283130c3622c4105842e8763117446441b78126022c4578711010a223c1b6864b049a015c06888151a0a135c0db84b50dde12dc3138353117e102c148886710990a4608d864b011622bc126836d01a2052c13d820f067a1be418985091162082e69a88c90f021172049c08b115e1c44042888f0c960c8c02b80d1116620542b284d509a215cc2b785770ad221bc0f68093118634a4105838511622134185873101ce035c0db86f0812715cc2f386071e5e1d3c22685ba811f022c45788b3102a0c2c18683b0810b0e0c49240578f02303c04588af0e22015c45f84b7010a1f0c0f98bdf109a169c620408580ae22fc266808b115e02144268af30aca3fa42a3408586aa021202bc45d0e3a02143a582fb00ca2f7c3e1808f181222dc0428093099a022c4578e89118619944d788ad0706015c148408f99ba0f1c458838303890216049877b1192023c437857715e622fc38e808519ba22c2053c6410ca2195432588c3116e18e408b84ab0942184436e8c7305fe0bb4278408f8ef623243c0888f031a07b400688b10ea222b41e38385109a029c2b284330afe31cc33e808e814f022c457836d0e2220543bc88b70caa015457c8c7702a21edc09281d9014a029c45f827d084e1174126858d0eee3c823bcc4ab11aa1d56238866a8ea31dec464800d1162022c457888f06da2702338c00d1161082e456886f06262e447a840a183ce1f5a049c0930d16230c050884d0d12082c3328c0f05f62b444eb87e70db1082e049868b118619bc3388689011622bc4478645008a003c1058da3150d082e04588af0126) (ReplayFast.packedGroup 6 0x123c463442f8f0209fa210ceb9070627bc3fb43f38e0a0f6406343e3886a13921ecc3ff021e13a205ac46501690efe0f182d907890ede04b8a3b110a1dd21a1cdab16d90c263e1858d0b1211c4256402185f619a436c400d8686232424783431192231c010800d118e1e041a188c906120edc461808b115e010c5ee888f05f610da1dbc3fd0e4e231c3c0827f04ce198c5608309095631cc787869f00863482008c6430fbd00361a188c9070e231c010808b115e0da445b8133135e0e1c46383431192004400e800d1cb22132008c3431192022c457830306d222dc099864906521c444d780d1070e231c1d880f1002210d42bd886f18e6038433e86b9109a22fc0f9840d076e1d041f08dc10ee10ede2108423092a0124002900902c90ec62d083878686123c464415d8c6a05721a1c3430ef6231c1c0c77f04bd0d0e3bd88c706860d1e3bf8280868722dc3bd88c706673a0c04143098a6a12ac0abc45d0cfa1cac0ab858a85c31e4c053c0a710190abe260853309cd0a46290800284cf09fc35f42638b2a000a114c6970afa1a0a105cc7b0f0e3abc7c589a8841312ac00241fd83fa0cf20dec8bd09da29fc04588af115a139c26284c1179e3e3c3c788bf118608040c588b7082e3d2c5098c0e831722f40de88ad021a08244638597157a0ccc3b084ed09ce11e41ff84c51d32062c64842098f0207c20dec8ad021a0c4c7e781bd0e2507f65b08315062e0ffc3fb41f183da22b447988bd000614a43eb884c83cf079c08081bd003a318c45b81eb93ee231c3c088f283cf150c45b801d037b165c2d0835c828303fc4568101117a034444781191186050400188e7118d0506068810101fe22b408c88c3011622bc1b488bd0a1e149445f88b717fa2f9208cc08b198622ba088c1e506a900d6437808b115e0dbc1808303061622b44588ae713aa223c107803500aa0d0c13d408399c20074426804d083a014c45f80a10105014e04588af06de0494550805281431dfc0294083861214cc0f5404d811622bc00e884d009a0444458830b014223241dc8083117e1dfc18440a1822222c4026808b115e0074426841d014222b408c88c70f020c2445f84170b561c8a08cc01d109a2da4781886e81432a0402680a1021a248408c84ea8143231c026801d109a04cc3c08309117e02840a0869f01a213ac38084c5179e1872050c04d011622bc00e884d06de231c0888781061222fc63984c30e8611942758c2d202e043c69381870fee028404b83151ba60abc1db41418bfe022c457836f024a1a7c0a88055111e16ac1c04111809a00744268141119207c443781bd0e0213142618c7303ce2f3c30e86970222231a0f3c86f1192022c457836f115a03847988e2d118d06f643784eb03ce22fc0de88ad03fa3cf446341fd811622bc27580d1003a1e1442641bd811622bc00e884d01fa043c0de41e786121e040f341f1828210ba0dec7f70b5620ea0a0cf3d1205044608880d101c2248427588ad0233131408c4111811622bc00e884d06de38b445683131686223c57d8a4106123e62026cf35009a23243418902818f0c547bf408381163b8c457404d8986100c1f0808b115e007442681330e86020c06884e3009a06f438380c716021fdc4588315115a044478181c5028106f6261808b115e00744268133083a1c4402285f5006e1fdc6d28c2d117e169c0928de8809b022c457836f0e2222cc40a86390e3a192445f8125081a374c1278251036613dc0a88aa7097e01342e840839466020c06580f10c71032e3a184650ee5020e3a184c30806022c00e841d0a9216f438e85631fa600dc04180cb0fee08246544119979e0cf2029ca811191007620e801d0d06123c464877f0516237c00fcc7d0ec500764638781102a022c45781bd117e231c0fe88c3003a0c0c099864f06d2014c194877b119208544d7801f01a22f74447841d082e051c459828b14fe13b41f0800d14a221bc20680d90f323a8a029c8c7011622bc1d780bb10de0464464401d83fa230c3278133011622b400e88c90efe0e14145841d020e139c382826309da0f842ea80490052109c038849503e2162200ec8ad020e07f4461864f118e06f445f8133083a022c45787111166205410580530bce2c242068f4b045209441278623111e2e5427583e10c16181c2118aa7155a1a3400e84bc80a7105c0298a510df62032029c639115a041c045829104ce1c0c37f831500a622ea148c6391376203437d86fd117613ac100878e84cf0cf4456420b820e06f445f841d011622bc1458c6309ce1c14131888f1e9620320fec41d037a105c45f813303fa22b4083820b11921c8c133828b09ce13b451984b50dee10046398d0f04d7169c05942679a5208a604588af116620541b18387092e223a105c107011622bc3bf828b1d86277c63184e714fe13b451987f71a4e1c142008c730dc2098c348800f111e34d413588b083fb231c0de841d082e07f41058723181d082e0de88bf02661e0414581f309ce163425a85a70b6d07f604588af06d203440808e2d10dd06f60de87e301a2041c08088ad10de022c4578369135e0ebc0f3c683118d06f629b841d0f1210740f388c70a6e07f40de84ec83fb10740f388c70a6e11bc0fdc7810ef60ec42c541e78a6e130404588af16d61f8c6cf878910de03440838479115a))) (q (q (ReplayFast.packedGroup 6 0x1c44459877f1192264c10e834f048602042af809b12aa0ba41e440818be2197a031c04702ba22b40ac818b0222079404588af06d2239c461888f1e020504586816518e6019c0318081035a0ac43bf8c011191062e0f2804702ba22b40a288e711860f1c1e48389111e1d740cb8e9b18e505660f2804702ba22b40a288e71186046c3f4838902b2223c5868c7303160f243ae819785c6022c45786790cee2fdc51d8635082a232414983b905ae22c439084508317022c31e88ae82bb02843f5884c828b1cec39e8c73013b31f471b4047808e02744fb873b0e7a051204ec00d008e062c19181c5116202743a48747028b241c639409d83d6011e006886f008e0fcc45683af0752231c54688b0808f21bc26084ef083a003404588af1166205402388b1075a0ea446388ad1db2097c1ec884d0842223c792815d088e230a023c0470e7e1d1448188c8808f21bc0cb88ad013a011c46481451205065e00683af118e05164be8f3c813b13041ec809d028a1fdc4f780fd07062e6412081fc828b0e7c15582a7036e1f0c340409d8982022c76c89eb0cb621341ec886f09de107445788b3102a10dc1c1888f088e230c4c48b990aae03f41cf87f70bea236a03aca1f1f1e020a00ec11b0cb50036006801d1205003600688bd00ea22fc2878003013901d64648075013b231c00ec01d013a223a00ec00d117a022c457801d115a0da45ee88c311ce2674437409d801a22f404588af003a22b41b48303065603bc074886f0222213203ac01d115a003445e81a100060a44285852908ba0a0c426401d801a22f400e88c70252000c14888b70a1e22fc03a8065119101d6481801d803a01d4669401d801a051400e820080eb003445e808b115e05141b78201014221bc0718253083a22cc40a868900ea1944042888e80eb15c40ea80e30a5228641f583ef02aa065c73c8273013a01d437587a10c121e744db821300b5094e2ff8f211431028605085850b3231cc39d856c81430284100c8bd116620540e488c303f61a2410088b71862083c744847701a221bc19e82b11a3d08060e488c3011622bc45e841d0402094c09286e5117d094e0e488c303f61a243fc888f0ca2022c457836f199214a43fd841d040222cc40a82530552159423e82b10afa39e4639886f0f0e23fc0718cd907762322154c08b115e2a0467e8ce084a719441b7871103460d441a687bb06023094124820f04a620e2114c529011622bc1b781cd03da053c071886e8403071c3fc888e83f71a3c3b1875d0afa1cec63941c9845220c20e3c08b115e0dbc3258529116620543fd8a73088a1acc09288b51ac6169c3b487751191051600688bd109a287c041820f1f1e349c46180a7028a034407f810310de1fdc097c1f9040a08043238651011622bc45988150a4228642b883eb07de2bcc45f8cad09b21bac25d86090b4a19bc539812e828b213400688bd014e0e1419c80c700c605140abc54503e605b20a2c84d01e21a2450f80831a4e230c1078ab70fbe228a078c38506721bfc3ae40a7943e020c69388c31f1e083c1c288b70a4a19547908c31164e1a240688339179a1bfc5474083870a0cfc19b8103018d00764fa88a2801b0ec421788b7011622bc04188c7001a113c05381b718e60074426877b11921d0c17040a7885e22dc04188c701e200744268c0f116e022c457867d014d03c6006842f116e020c463849f0ef639f4464400d885e22dc04188c7001a051407880050f862f7c60741458106231c0db88d5181d03c621788b70106231c3bd88c90e8203c4406408385020cca026c73b0105003604588af001a22b42178145109a0dbc45b804d0a660aa427d88bf024a22fc2d38133011622bc388899109f20ae420683530486055c04188c70ef6232431c880d0df622ea0abc08b115e117c47b88331192171c37c86f30772071c1d088b0809b022c457800d115a10bc0a2884d116e01340e48589050210d42bd88c718e61dec4648157014f1d0405341c9811622bc0a2884d06de22dc09981cd03c61f0c25281c90106231c3bd81fb119222fc2d5812501b6054c02a888e83931f7404588af116e115422f86bb0f121b6c45f85c70cf616ac40f404d885e22dc0e48589009a078c3e186910fba34620e4c62f118e10d42bd877b18e6232423887dd1d15051645b808b070a041c00e828b03e6198421a857b000a31cc0e487dd028a13a43848b070d22184c36f4145898a13040a2442f801a22b421783f308660ec4255842f011622bc388836f089622fc28e812508de0a0421a857b1026231c639888f0ef623243a086b9101a1dd4226c24d1ac6169c226446f811622bc45f81250a3a0dbc25586810b1607340f187c30b4e1f7423785c71fda28ca237c08b115e049428e836f09561c4440c86b7111e093469f844d85720d4a225c3b1095610bc26081571192112c2c585870ca6240a225c42f076212ac0ab88c90502240a223c1d50a5e0dbc6a5844482bb13044448289082a057431a8bbf16c91116328836f0e2209345398c8b1d76103c3ea81a30f0e3504169821306a6211c0df443787e63b6442681d50a5e022c457836f09820f6445989ef06720cdc3fb8d271f1e0344144820f03f2230c325824d0bce09e432282cb047f352c11f44339db221320c5c8ad07e613340c589d4885f09fc3bf88c9085e) (ReplayFast.packedGroup 6 0x72013c011117a21bc00188b70252231c00683a911621cfc077802704a61fd2013c003116e04a446385250392298c461401190de00441c388c6802300341d788ad0022223c1c18a3911d6007a008c00d075e22b41d688b106263b644268003116e04cc04588af0f02004466c8b5101a2046c092833d117e083c260853315fe170c2748ecd0b0e18d47e189f8802322cc04588af001a000c45b8133075e22b41d688b106263b64426878100aa00440a8811b024a22fc260853315fe1174607401180aa034406f8191067a054c10784430721000e00888c70f02000a00fc26f0706402c5ba40038022231c0018c0f003e22f413f8011118e00340458309012e009c45683af10de079c0f687a9078e401c1c54027803e22f413f83090022231c02388b1064607740f882a703061bdc5d440038022231c02388b1003e22f400188bf001a022c4578711036e0d7443783af115a0c4c76c884d06de1474092802711921fe415688ff089a223a013c0111205007e00888c70006098a008c003117e007c4568027117a00443bf806b000622fc008877f0392009c45e801f115a12ac02985d71099014e04588af06d20c0c09289930452149c78040118022000c45f8027117a007c456805300d71594158874d10dd014e0138cf1117900464648027117a05c400188bf011622bc00f88ad06d20c0c20e800d116620544fa875f1d361a242b2805311ce230c706801115e62f5419380dd07d6182455b855b0bd616a42e74053801a21bc2ce83a90aae154445889310ee5009e00f88ad001a097c3bf88c90e7227d4781875f1d3621bc2c083a918e610ec458401f800622fc04588af003e018c447836d004e0e14426805300d60e04464406b800622fc04588af003e018c447836d004e0e14426848f00a7022c45788bd04020284818886e804f007c19f8d290672083c46180c7004e014c42681570efe03c44648689156e1f7a029c01f1a52018c19f89bb06720c543c7888f0e0a0c0474b88b1011622bc1b68003117e107438888b3102a147409285d3117a014c1a98aa10b0213a42c98243049a23242fb8c7280c709bc1c18b7506720c5c7c7401f800622fc068801f04de3ae41c1807511d6213445e82010efe23247fe8a80803f007c0688003117e107404588af116620544478063109a01ac00ec01d118501ae092851d06da01ac0d98411029e05443ea809f00963504167406381a2041c0418a1f01fe040c45e820f1a4e21bc3fb812f1185007e0688003117e022c45788b3003e223c031884d020e0e1407f88bd10de2bcc2b28571150218842a2828280c70db4388851d024a06cc27b814f02a21bbc25f809f0096013e2658352803f000c45f808b115e1c441378eb9070623ac45e850f096e01d4759884c803b07243bf88c919a627d2001c01d0a1614d429e88bd109a000c463801f115a028400e85391146007429a88bd0a16000c46387391ff1007e00e8539001a007c43783a911621dfc464871d0305007e00e850b0a6a22f429e884d0a72007c00188c70efe232438e8a2f0ee5007e2858003118e007c229809c803f000c46388e71186022c457830306de22cc40a801f0aca1614639866d1c1a03a44c982151ff639e47b485a4803f000c4638763003e16f4451401f800631f4463401d803a231c00f8c0e808f00341d683ab03e221ba00fc047117a00744638291000614a442681f308ba1e4c3a08743000a10a4639401d808e22f400f886f00c6213429480e3003a12d437e8db30ebd007600e875d145e1dfc0fd401d8d12007439e8c7c803b011c45e801f10de018c42680810212179c321808b115e1c44304820f0c0e0fbc1f5801d111e038c294800d1166205408888ad06060854027827309b21e4c2b585791191013e04588af06de038c294841d116620541ea824304a20bec02786691ed5044645e886f01c614a404588af06de0e0c100875f1d360cdc0ea859d0df2053c2a88b9e82130074447801f10de018c006808b0c6a105408488ad075222c439f81110cb629ac4f583210741044639f870515aa0e7a084c4150c6a0e0c42b833706723e3c2648288803b011c45e801f10de018c426808101c614a404588af06de107466181c7115a08040ea8273029e12d400e40819e4a230a031c01f10de003404588af00c60204458830b075222b40418a1f1f1e349c137836d138e011c0458635082a106c4c18a31040a009c3fb4081803e21bc0238f251282230c4478081115a0e143cf8b9c810322f4077811880c7018c2b6808b115e1cfc51783b91161018e39e801f008e022c4578f25118636042ab87d10eba3fe434488c9077222c46388941115a3274447401f828a268404588af008e0574456836906061c44031884d010226ac00f4081811622bc47388c3008e057445688bd01d2330c4478081056207b42c683c9093a401a040c047117a14a40ae88ad01d2022c45783690606239c461818d0e9600344598815010223241dc83bd07661f1c3e287a3065a32b40ba80c10211020604588af11ce230c023815d115a22f407485291986223c1b481450e221c7400887731476170435990070792073459a814f103e0d24625401f828a007c0f68b350efe232438e8e12803f018c42680810562007a040c08b115e239c461804702ba22b445e80e91986223c1b48303028a)) (q (ReplayFast.packedGroup 6 0x11b423540f9806a04dc0a68035026e05244b8841d006e05bc4c3853309820db400085c3041e00d4126864b1a6a24444e98d9d023612742c3850500063ba437c8c3b139603e42008f3517d6301a09bc64b049a000401a813706da1c440fd892f1082259c32286eb0bde17b475d85a313a618a409081c705c60b2410287a9111508160718cd909b21e442b5848883f718bc01a413786da14c409b81498292053614086828293250c4b8866307fa099c5428ac1086a252209bc5290c6e259c34e866309561a0c36f86d7105219fc4ec40358002053401a8a73049a0db4322826f068207ec634890d026e039e2498323071500d6297824d0c960db413787111d76168c4e98f910c8a29cc314803b024a04842f785ed12fe071c17182c9011a103c20e80350922334c04d86df169212ca046c7d50fb61e1c22d801b190900d612689d3024200ec53985a30292023422d8afb01ce00d2100c9ad0a5217744af879312d10536000877b0f0207ec322403f90fa3aec01f840f0faa35043c383530426053413d41fb849a192c1b687110dda179c4c083530c52046c092840b12da1e4c38e845d1d89071e6d78cc11ad905260a581490036342416481b48003080410288690ef621ac0e3822f000207ec4278303049a192c1b6826f0e220d041a986450c52046c2f2840b04aa2f24107885f1a2e015c7118858845f00041a0826f071611ec42441fb90d2213c1a0826f07160ebc0018b3f1091071e1028a1c81e7006c00bc09301e50006126864b04de1c440fd886914e621940e386450c52102c117800110be08c442c840d10c205bc00b423184fe049e3318d3c8003192c376824d0bda17bc375832310162154000812710b10006388864b06da0934206800109b2006c05ec0931ae50006206871106da09341a985690ae6121424387af0f7204b400080bd09b6107c10f8ada824f1c441b686ed06a6202c42a841d046215a42bb8573090a21243ea81ed081e049c2d28cd1198108c6375886509b203442898002845f07ec50e4229862e03f4113cb410005071e0fd88690f0229cc43281fb10d2089c0e38016844f30744f1823d10bd071e0328859006e14940e342238f86384c5ef84e10ed90806539886483f7007437c82010c5e2194111886b13ea2a0438e86890aca218455b8003041e07ec19e8f1d10bd088e69a819710a50816539820510c9007600e82011d3634446ee401d84021d7c0db8b5900390816793820180061cfc42e873b03fb1abc17a8f83190d07ee724903482272adc344876303f6213c66381130eb907ee2b281b71e72217c6098b3901de21247b381f18e7634420f5c46519b506de0db8763036e3dc43af41e78d36000a0ecc4ab083617620e4cbb3056a304a0dbc1b7085a217468841b78afa06da0e3c16f10bd0716206841d0bfe179c2038e91094e1244142825b119d06f63538002836f10b46ee41b385b640420d5c45d0ee9066e52f8002833308dc00141979f52000a0c8c50b0b121a04227878913c5062e5338002819b10345b140c5819a031427540e781ce13cc65683ed0911060e350800282eb15ec417415d8e1a2baa053c4ab014d0566643800282af1a9400141458cca2e5a0a0c667045e0a5207cc45701f22cd41d18199053a05f40cd82b30f1e248427586fd073d04de4bf88dd06261e32099c27f18a22ec41f1412f8472000a094c57f018d046625585d68223176436f858f08ce1f72084c2270005040e1e082c081ff0054005801307b503c638b8dda81bb08bc00140918dba3a442598ef7012202c453a826c818f031c2168ff6818f2524158887e817711c400240a783c20012019c50b0a5e147446c852911ae14c446880bb05022a1446e80a71b3e0f8409b81470eb61a240638033165a18d2063c13705021d6c34488d9150a23740538d9f07c22cb47f240338502367c5b28137098213fc4f88da50b0e230401985b9140606aa05dc53111a214a446b851d11b214bc5f788e30f261d043a1882f086a2bda053c643026102865f88002813f253c001408189960d340408352813b1d143b8408d849a1c5c4f389d30bde06d2045c4a90dbd020e17a8002810335041dd40758956106c046406b86ea0da4424808710e5014e1b78369109208c4438404d85de000a023cb6918ad00d64b1897f0736221a017c53313c1007e111837a803b1dfc4354011976638d4427400d8e7e06c44864003800622dc00e8011003e00d4158800d117a01342ee400d803e0074008803505621d8c34481c91186003400188b7099a00bc05088ac806b003400f801d002200d445683b1014100d600f801d002200d445e8f03114500d600680e9003e00740088003116e239c461802f0d122cbc3b1400d909a000c00f801d0022079c45e80a7115a22dc00688e711863c847f186890ec615941588b25064e3d72017c0e91d11007e463800d003e02ec60740278e8e0c7c817401f803a004400188b7025222f40f3884d0266063404588af102a22b4086801f111e195402a8035004e1e040f6835d035a00bc06389d5041e06f47c28533117e04946f28153014a0762013c01d0022043400f888f03ce213400188b7011622bc3888af9049222c41c8820f1f9d007604588af06d20dbc1b688ad00ea2132008c86f000622dc00888bd0252231c01388ad014e2134071820104a6) (ReplayFast.packedGroup 6 0x275413982e9053a2604177820f05a62ea40bb865107c2001c13f87dd148a182c229845508f201f4142841708c217941608af505920a4a0cac32b11c6216c455807506ba043415789730a3a0ddc092815300aa251413f84e71af20ba203ac969069a0cac471885b115618b44c3852906ee038c2bb8f4f163a33640aa814f09b213744b9894500921b8c37583e10a7212ac03a84410872192c331840b1302189c645824b04e2157455b875303290cae19580d50c550cae19883750f02261c2c1888d01c20cac0cb830512250cd6227900c86630cd44c0818306ea18bc0418987067e223407089c10662244c107834f81361f0c07c81de866b17fc0418335069b223419fc1ed01350cd60708334867314cc2bd8788866f09fc255866307fa3c3c13386ab1582120c021869f0d910cd64c08375135e0cc447d8219078a0df445543338d12389a018c183013e185c72d8031141d0c9e0de889c85ff19346c740c986320e84064820685ef03843c242f5810e21aa10fc5fb043e1a1a179c6651cf50bc63448cc885df248416d84ea85670acc4c44199821e066453042e9821a0b6a15dc6fd057a0aec1ee42db84720b6c19e42e790f626d442442e1866a06640b383dd1d990b6e0cc83dc85af062c19c833f062e317a169c1670f1d01c623c847d09c9000e038800283fb07f40014145828a000a0a0c1410005018603080028207040c00142d19f06000a0afc15f00050b3e178800285931f8400142c39c82000a03bc07700050b067188002857f0bdc00142bd86be000a15dc7b5000505a60b48002857330e400142b389be000a156c83700050aae4158002855325dc0014095812a000a151cec700050a862d88002853f3a34001429d9e9a000a14dce5300050a567958002852339140014289904e000a142cacf000508b611680028507398400142739d42000a131cead0005097e6b4800284a72ca400142519bbe000a124cd3100050906649800284772a6c001423994d2000a11bca6f000508c651f8002845f0a7c001422b8536000a112c2e70005087e1518002841b1a64001407b80f6000a102c2a10005080e15f800280fb01f400141fb8d5a000a0efc2bd0005072e1618002838f1a540014167844a000a0b2c23b00050536179800282931acc00641378e3a177a096c1cb0005035e06b8b88824f0e0c08389dc824729c400141078456000a03cc079000503e614e8002817b0b441698be480370c0c09f8ae1049a006c66140b18576000a019c033109d02a650f8896814b0e1443c407387a60f5c3134071930e01cc4b44017828e0c2c1a9811b04de005c04481f3051601c40b3887080e30a2c1ae81010b1213b40b28431016200a4038401786160d0440d89c1171e085c10880168137272c001409380061dd422e847115ca1ea4046c849024a220a045c30301160844194408b86060ca44d78217017901b625586630dbd0036001800d000207cc4e540599786000a01aca2f02ae1d72006c00d0a4214543c0877f006a257c4b88973145e10f201ac781001a14ac290850b000201642ff80350112130455f806d11c2234466b812280db041c3178e4b128500d602c877f001a1e0429585210a160004126836d0e220c0c1a9811b00da18bc2608abf1286261c1fe8399144a00d41c9406d92d23ca44b34059801a148402c8a7312c5016602c811b049a192c1b689d280b31dfc006850b049a192c388806d0c51006e10c801b00b101b6260840b0a0a1c745398980807725c44a18a8512cd0036006836d0c96168c12689d3037200ec045820f14f201b2045c279108e0b241a2406d80061e0400686a10116000403682f506460af41e481e5170a0e3414e89108117003432285ed0bde1bac37685e5049a0db432589d300761c447c88001028e022c56583290126006c10787870f2a1ebc09684970f023ba453c89430726198c4b3861f09e62e2a045c78100db0034000806d070a287c51b862f1ec2225a036ca73001a23840d88734801b29cc00680678f0225fa006c06d14e6003446e836d0c961c4412686290816274c08d803b1f220004126864b06da022c033808d07920b8c17a8a8b04f102365c281df17be221454040678e721c7451d853d1362267c35c89f1095e019c628843907f61022045c73906da09bc49f8491092e25b438e8a3b1362267c35c895305fe022c628406d94e61dfc4c0400d94e6000403689811a6a243400683850626287c4ee8e97073e080c018880480db000402bc73915020e141e383c5170a077c16c83b6806b08347364001800201b402b852f006a0934325836d0e223aec4e98f910c8a18a42d1803b024217942f781c70592023420780550b86083c04d8ee9014a38bc1f0861c814b0b24090803b0689026e1b6824d0c96274c00087111f2201b402b852f0c523aec32285ef0b461b9c01a85ff014901b6126864b06da1f2a02bc00101f200d42ff824d0c960db413787111d76274c7c886450c52168c01d811b02421b9c2f7840b038e0b24052850b0a62103c3ea87db0f0e116c00c809b00da02a409389e300ae1dec62740a98a1618dc2558663087d02961b6864b049a00ec0e382c90242029420787d50fb61e1c22d804b0036341a052c2c9024200ec126864b06da170c1a28055014a02a43db842700361e543c187d30f72087c074832707ea)))) (q (q (q (ReplayFast.packedGroup 6 0x23447d415d86fe0ada081c261045630aa06dc52101de32b2062c27f03b2118a052c0a50001024e0f6801680030004435401d832e0072046c00105e901ae2838219184d014e1c48385112100b63e1809a802f005c4458053110200b43ae875f0d262aea016c88b00a6220439d8f9f15763dca00bc19b002e1e0402988811116346c55d8158802f005c43682fb018a21cc388805311020d5c424802d0b4e119422e8883011a147427c806b19de036a035c27f095620644098308805b00b4443805311022f7c3ba87c30d66045c0ae8173110633bc13f8208802f020c029888100d621d400b86fd0e861d0443f844f086a23543b680710a9a0f22035c26f018a124c1e481f30f860e2c07c81dc802f040c44580c510e61c44035805310ee0c2c406800d049a1acc00b809306a5040e02982b91101031602988810bd203144458abb03d607f2062c5e9018a119443f844f0e3e040c70981bd0ed9040e062845d11061c3c02988810bd2119443f8435010600b444387c305d61a04285887b038a06e2062c0830e3e00b40358bdf0ee6233c3a2837d06f221d4438891d171d00b6062862f11161dec446878100a62204016886d05f618544a08929032a21ec424887302e616ac44140c5818a18bc445877b111a1e0402988810d3e21fc2bd84650f2e2352016c62f11161dec4468781005a21cc38f8223013500b6137862f11161dec446878100a622041a085c5005a040c4388173047a0b9a0b9c16f00ca00da081c00d0d6618bc445877b111a1e040d58226805b0934388826f0c5e222c3c0805300d621dc00b802d10e90316317888b0ef622343c08053110217cc34885e90cfa0e4c4398883082e21ec39185ab02e500b60c1808300a6220401682bd0452048c403402d8926060c04180531102183c04d81f30f86078c1c580f904760e7408181df0e923f0c0c4802d16f60312118c4350b1d089e035808d1cc5057e18a8f2c80d701ac438836302bd07f652a86930d4503ce565824d01e5032606484f68393060c40b415f80a6057c44041bb8982311a0a0c04d028105c63a287c30eaa1dca029c1711116014c3c0877b111a06e608b880d11fe1dd43a1887f08e206f4227886283371dec4464173833621220b8c19702b207c4041815705a23e7c3ae411384220c1c19440c98376229a029c05311161dec44680c900a61e0444540c9819221c40b4808309260f241bc87c310e62f7c36085a708ba024c55488828193044c43a806b00a6222c064804d0f021dec495888d125221243a28793079221cc29480e9039a02340a740c980a6222c3bd811310ea21b403580531116203c44680c910e60034731895d0d6602f40dc84c7033601ac42480930a5203a464240c98e8a2b5c38f8171040e032409e8a010ee505c63a28cb106fe20fc48b411380d6014c44581a10646133443b880f071a2e3c182832f13323b443c081f30ef6020c2cf887306ae0464436887b00af1c34738800d049a2574400808b197a19cc80940538c5e065c02b886d125205640ab89f5110e015c08988490a5221cc02985651cf221d43868c77061621b417d85e710ee203c446873718d21bc412784b902e226f443841718e6e0c2c2a7899302e6083c1cb829703bd044e4a0886c80af21d444386430e1a044c4468171039221cc126836d001a0c2c35983531476220c0468f4b024a006c43880570c8d07262f48cdb02b207f42a8887e822709bc43a8887099a34d443982270efe007404388710226072416a4227841e08646638870840b08440da41bf89360e447c282c70689066e04187b3079104b622a8abb0f0210d200ec12d037e055c3ae873b0e7a1bcc0ac81fd003a0e1458b880900b104b60cd81570eba06fc39d873d145e1bcc0a381fd120a0054005801306ee1734476812d0919066e0ab875d0e761cf437f81fd033506fe0ab875d145e06961a3815883372274039c383033500e6325824d0e2201cc1b58d1504f6211c13c803900960b940df8dc50f81065600786c6800300040c8c1cd013505de31d8a06823f043c1618703044d00063158781000101d63288377088a093443e403f823e034c0a740018656238c03a800111f632e4663810f01fa059c401400181060cac471885b115601d41bb81470e220644489830b007e05dc19b818305562514000824d1c7e1edc359835312e6034436d811b0a661304157849f15fd05de19588e310b622ac03a803f02ee020c1bb8981032a251402a87b702a6034409282d712e614cc26082af05c213a43548ec9038e072a0cac4ab04fe06641ee880317520c5c07e857b067a13a45d2820f07c2291420d403f8e220ddc49981470a3a14c46278631066e00fa0bbc7110656238c42d88ab06ee06444898af9010605dc44680751266051c00481f90472059c06882530d5208fc285851d0a62313c31882b3007f192c1268981007e322a0c8c0830656238c42d88ab02ee01d40a382bd032a08e4102812302ce03441188183038e07d425886a9034a06443db8944832b0cac4718075057a0c4c42d88ab02ee22341bb83dd100603f47c48227041e26040ca8d4b049604940a98055128a09fc5d484e90d520f8452282ac84972604499884512e614cc70e841d088a04c20cac1470a16147432e863082ef0cac471807510b622ac1ae810d055e065447d8311053e) (ReplayFast.packedGroup 6 0xcde083828d05be01663e18058863f0cdc1a580110f7e0c7a1a5c085063d0d1e33484ab14090d0e47c836911c1058e176805704ee058a19fc291054d0cde494831e866309d41398c508657099400041e183c21ef404c431f863e021c32382e4863f0cc418f832a8663304c427831f016e2142197c265055d0cae6db8377016e224a18fc36d06de212a18ac089070a159406383150ef60c240718868862b11f406382bb038e0bd2184c77b05ff2bcc4b842f58ef62522176c2770df609d4139816381fe058a169c11705a6020c60542d3822e0b4c174827504e600544a48ad3054e1e0425283c885d3045c173c27705590b4e1698277145e045c15642e5977222441b688ca85c30f141e48b8507150b6e04186d885af021c47a42d5871207941e642d38efe031a056c0ad09650ace1598762802f01e400b42d19d92033a166c40d0a36108a164c51b171901c626080710f110b0e35982a68583127c0fbc1c710c506a614882ac831b06340fb407f831a01fa0c4c18d0311005e0d4801685630ac400b42bb8afe005a0edc1db002d01e603c801680f701ec00b410b8216005a0cfc19f002d07a60f4801683cb079400b40fb81f6005a159c599002d06060c0801682f705ec00b417982f2005a0bfc17f002d05f60be801680831d9402040018ede0002157c77300010ab63b88000854f1dd400042a588e20002151c63f00010a7e3628000853b16f400042998cae0002148c6c100010a1635c8000822f045c00042778c72000213ac743000109ce3a0800084cf1c7400042658e3e0002130c7450001022e1b2808a82db09d40b6425786961daa129c6550f55093e38c85d283473d240d140c386da030a00dc3650035092e22a82d0847b0dcc66542398a46159a119c9410749089e38a883c826304c437242238e2a0bfa089c3730225029e2a280a6841b0dc415240f586ea03d2095c5310f6d02fe05f812a84130dd4552410986ee3e12081c1090205080638c84f483fb151429641ef8cca08ca0f3c04d054507761ee8b7e813b17cc04e41c18cc60fe20d9c313057505160c18144835b0dfc0e040078a62001a0d3c6f7093e15046ad41298ebe17743ae8e9b03ce04a2045c13f0115065e1668298830f1194000417186f20c440d9416f88aa16fa0b6c20f04ee372c19e402584ce09fc1fe84ab0cc63c3c56080ff0b7e1c04012413b88ba000209bc6ff16ad04463c08323068209bc04183c906b628241c5410d8e0a0b6a082c4e71af20b6a079c6ff0679033e0d680168197069c00b40bb8a72161c00240b786f2124a04ec20d058501a64b28403008a196431d87c31e6a130c2bd811109621b4c04c84670b1a0a2c29984e3082e02742308b1104ae04ec03480ce813b0e2c467407d8b0a005a032c07d002d017607980168053031c4a1402788c2009c5c281ef04ca1c6c38186590525009e082837f00ba05b438d802916b9001e0138943000e1dec00040278a5e031a012c4351599001e298852f0a16001c22e80250c6e05bc01b802700ca15ec21a87e480cb16343e186570ee9009e3a0863f026d00962978065000f14bc3b2851d000e08044b84007813a051c4f1852f0a16001c23283b4800f142c28e852f0372051c4f1800700660dd404e8309004a24240138bb11dbe13b2013c741181a1b1447f86f50dee26244b686430bce08bc05b8342800f02740dc814713c60094297850b0612025c05d83fd07ee009c3a18465098628cc2b18007021a061a013c0bb028e278c0dc8027176102ee285852f028e278c18481b916da139437e8e12804f142c297814713c60c242558026813b1474297814713c606e4285857b086a2ac430784ab0176009e0e38196804b14bc28e850b028e1d143c981b913c6009c04e87450f261be4382831f06421dcc065881107fe355c2748435093e00945588439008623fa04eca4d013a1c7c05ac0f90f86025204ec09d05ba05c2013c9e30a16077401381fd206e02d421a8f5483fb03f40878810804f077401382a7061202d421a801483db23bc4788db110a107ae117868683a71b7c36d84910cb107262c387cc837314a43ac419b81c6038446b40c7818e06562be8158818f07c4063415785f61852063c0c702b210b40ca40c789260d8c0cd81570e960564317842d018e06e462880ef043207140db837f198623b20e2c52901d22cc20dcc281105106ae175858909561f920cdc5e10335014e02982b68337227417d81570026002c00a8357036e20b417d86150fca1d2c3b181d30aca031c140882918a2038c59041298e9615942be80c7025220a2080ca990201065e1768c14817702643e180ba825304a40804195803a20ba094c74d105d04062be842d156103ce0c6812881ab043400b40a58f0222a2046c4c10a6a392a036c57b1139015e2fe80008007040400b40018002015c001898080af015c2cd4003800625a405288e300da005c07789411156330c046406d80ae160c4c3400380ae13340014057928222ac0a3808d014a238c1b48303027e24cc42280d517ba0ca44d78981041e08443c08183010601b44a28655032a13340e480f301b2015a0cac0a511c6250445580d5011a2f744c087810306020c036894503e60da44d780d106060ca41078147126621144b4899d1da2068400b80570c1a003c03d8291013d05ce1ae8016811b)) (q (ReplayFast.packedGroup 6 0x14840a4886506ea07140ac8083041e11fc0e54149807e2374077814916622cdc1d482331219052601f88dd06d20b5a099c187065d00fe01f801d12fd013e0a5804e807f00fc0b48864807f1e0401f40af8dbe1b6c0a4841a807f020c0fd837911ea1c441c188a506c6249c1e481cd012604cc6a580af12da049401f8b5102a6053c2e4805501a2243449f8b7103b2083c01c800c815f04cc04981cd03f60e0c4528363015e24fc02a812b02a60344071811b12c614cc2608105094a2bfa057c383114a0de447a84ab0a7202bc00581c7037a162c2c38c50826707ec1c188a506f223d428580070a521474255896312da02bc260800b038e162c2c3813284f704ec153425f8792138436d425d8d66003408b4131862603e2059c0d5016605cc177827f05a104b618980f902f21f7404c81e9079101460968065019d013e0288559009d02be2558539026202bc00687dd1609094e1b787111879092627c8d9b0b4e0b0a10dc3c703b61f741e241fb8f02124a0ddc1e90131068e157872b066105e6130817881f3098407c417982f20e820bec2a7054a1f740c3817d11a212ac36d8181838e06f4417417d854e0a943ee818702fa09cc417844f037a1b6a0bec2a70276236428c90410b4e0ab41ad8277081a05f40f9828b0b1222e45b6417d91960974427416d8126026a0b2c53b054a14020adc66307fa092200cc8a9125e0dbc388815b00aa048410782190436084c00c88e1088606d413e8af914160cf40b681d501a9048602a811d024204941b7827b04a63ed4265415b824a25c4260811b125e21044a18075188d006600c892f0432084c47082bd036a2be448840b9915219446b780510236049408e80b902b609ea05cc125023624bc1a4824d03461f5405c415b9152194449788410682083c1098b71067a1e5448886f90dfe1f6c05c834b1a6a1acc15640b992e206ec2098b6312850286152900680ef04ec157405f80f205341e1837f10d20284130825f15ae05f40c088971292017c4a180771e1a042c55d80ce80ef05940fd807680bf017c25180b8827307942cf40278b3e1c6c18d831d112e0c444708705028e07944b781f302b61a1409c8d8712ce365420b80268577361c4b3417184ca05c207cc0f9073d09c6043837d10d20dd45b48a771ac224420d0c31904b6288c71d417594723ef2064c1730a66024c7df80ce817714cc03840b381aa05cc08240a784fe1bf463a84351571016602c800b0505016602c8551014e07cc288400b8ef6002a053c00b0ef615ec3448565018e029a02cc57b00161a242b280c700b21dec053c183016501662bd800b018e37bc00580c71eca12ac15d800b063e1a242b280e300b20d1c1a685290ef6031c454884109561074320841b0cc625fc1848ab701761fec10981cd02aa136413883d480b30c7c00585650a521dec15d80e30956154c2ab85550aa2031c02c88e1014e0b7417a8539017607345b4814f1222046c1d386f90a05029e00585650ef6031c15d80e309561f0c05d82fe80170324148800b02ea154405382bb0af6031c02c84ab067e02ec002850b011215940d0897111c22f6443441a18aca068446c8a99109d05d606480590d9e19dc365800b095611f40638949174a20bc13f81a11235032600580c90daa0cfc1e440c989560d32005c1830015015e0ba808880170c7c23e86890aca031c00580b3019224fc4b1852500ae19dc02c8c5111ba2de415d405788fa0324198800b12c624fc009896d00ae14342d382a680af11f402b81c718a1032623e80c90c823eb40b1c11705da0b9a064c1c7018e002c064847d01fe058c009893b0e1e24e42b28af301a212dc34480b30fca154415d805706561b442f38ab711d223441078c5516e224020b1c00b019224e406385650d1202cc02c81a111a103fe13a82730fc9032600580c90a16001c28c852510be257c0f9813b000a1b3415340c981920f9c04440c98d12159469580888167250c4bf89670c9e14941f38d2a801715ec0058282802704ec1338000801703247a281730af611f40e38c5101fe002c00a80130fca0d7440880b3075e20bc05b81631e9623b2059c47d0af6002c00a80ff06ba004c40883cf0d121594576875704321b9c374872d0e5e20bc30380b302c503260b9857b08fa1a242b281c70506314407f800b002a004c3f2889d06ba0f3c408864f01921d5c39486e70dd21cb4397860701660ba2064c3af0ff220ba059c70f0a3210341f280c901650d7609d8267005d0d6e13282ac867f129419f87c286a734d448842f5953225c2149c77b052602242bd82828527060c1498689018e1dec59e4293838e0a4c23e80c705ea058c044835b06a6003c063864705261a2415d877b05a721a44bf894301c63a22149c3530c66016423e827706ba02dc16982930aaa015a149c00b01fe005400983df05250d7613b80590cf60ab21adc0590956106c1a6435380b2020c36e853f07910d4631b852510b10d3604186dc82c7071c05b847d0af60054005801307be03fc02c80c705ea09dc0b182930c660b4a02cc0590d9e1dec19bc291062b1f0c1e4405980b20e141c183790d9a19dc36586b308fa1a24063886912920d2c2bd82bb022e1764044831501c602ec4a18e89030625fa02cc0b70d9e1b2c19b80590d66031c32c82910ef60d2e454800d11f1) (ReplayFast.packedGroup 6 0x994138405b925e210429183750ae20c0c70681fb03aa03bc50c899307ce08541058155039e036c02d417b91c205ec1b98185843202820bdc8e1115201340438389068622a4290857101de28641f38b391286083c6994101932a08f41968d4b0b6a1bb41838c8881eb154415740e9800a002c080896711c224bc420817b10d20dd4074865104322e1c56c899307de0c1421240e992ce1484454804d078a0df447088f90606259c43480e906ea264c107817d04ea02540e681db03d2053c04c8125052203d44b8417d8506072c0ef807900ca252404a822f03b602620bdc841028e071445482190272194428f88f91286006c09bc117010604da0a6c171158504d60ed81ba8263045c454894305f604da033c11703b61f74033411d936e0472094c2fb0cd21b7424a8b23054d0476185848b0abd045613082ad055e0f1c1e281c305b103c6130814307920abc0e181ba8147099c29b84c101e1016e3cd87f100b616bc05185ca820b05ec0654101945e1d743af807d18f903d613382ac81431484077842a812f0154653839080db17942f382770e0d009e19780a10795005614c82e6800b00540028a2f078e009c15384a50ebd00560028a2f00ee00540db85dd0ebe1594158857d085a07c4080891a802b0e140f98005145e0f243ee82a5055e099c0944005800a03d400a892500090056002806d07060e24434805d11c20054023407784ce01da036c00501ea001417d806d119e0adc1e580970522024c15384e105f61b6c1538187010a07dc082406d800a0e241c182fb02ba01b43e18291054e097c0c381c7020b06f44178ddd05ee23b2036c3830712025200ac261016a02541cf81e30df20acc00a405d809a057202bc5071199005e03c8017022a033a013c3bf078d005613080b5073e0e741908188800b009c00288a906ee002c00a817111c2086402b832f04c209d4139891112920c144c9896706520ea40498ef300a1015e002801502e2238401382a50fba057402e8046802b009c00288a911f2005412e82a6802b23e438888a906ee24bc0a385a7054a04ec3ee89710a3a0494100815d079204c45a881cd1222352c2e44005800a020c00a8337054d005604183c9030e0a943e184e10522218c0fb8326800b009c02b8083002a0cbc1398275054e05c4005815d00da20bc1488117037a113c3e1858f0dbe00142b28435092202240cd853915e62362036c26106ee08641d781aa80af009c00a817104ca002c32882a50fba057413e87c309c201b40a18291119a015c4318731075a0cca036c00b004e0a943ee815d06ee061202bc08906b605f41398c0b00ad00560058015054e0a440164015854a061c3ee83c90f86138400a829110c607dc0de88ec802b0a943ee83c90f860b14270854d094a07340ae813b06ee19440368135002a32ec6a5814d020a03440878cd9029e073c0ee8125023a09640fc891f136d05361bb8651011215dc071825d04be33e4178823e802b0a943ee81870276001c0dc819904ba097c0ee81f7037a005209ac2a50fba057409d88d905de36c4044413187921f0c1308131078a02d465a406d85ee057202ec26104760c52013c05d058601b40d088f903e609941bf83cb029a1f741128027026a06b4134831b1cd50b0e449884b054709941bf81f3058501b602e806d10a205c4041815d0136078c3e182d5067e0a441ad82a70dfa09d4139854d09c213946ee847910c5057604983c880db002c323806d02ba0dcc151415d82ba232a151c1f304320a8c14582d7054e16342cf82f5850a178a16bc1f304f90a8e15188ef02bb020c0ae42a3875e37ea036c49306fe2b0a02ec00b00da22a40d081f30c8e238402e8ed712ce0a2c1e487dd054a0a9c2c686b3086a15ec006894902c309dc13982a30559017645481f30792124c3ee82a5054e1acc006827705460abc02e82750b1a163c4a4816108ea033a036c06d0c8e212c12e8083054e097c0c381c7037a3772036c2d705ea212c0f9828b06120c64153858d050a01b218cc309030e227413981a9050a0ab43408fb6861310d417542f5801605b416b8651071e0bbe266825d02fa0a9c21a81a900ad0b5e0b6809b05ab07cc3e1885f109e0a4436882a702762182168c2611ef50b0e1e587dd054a04d466f832e8583045c31986dc82f305e407c80988567061c15742a9827e0c0c129812504860a9c81d8c48853f045c15442338cea1ad20d5c9b30a0d06a614282a50581004e37e801283470a7c1ad41a1836e21a20a4cc251325050e13081a8826f106c033ce9102c5002e033800a82230df404385b303421f0a005c00b02923f8207ac37d173600fe1be808704ca078c3e1825b147a0d6409b831d065e04ec0a1400b807e24a4005403f91ea00fc46e8369029225fc15983af001601344d7800b056600fc46e80e110ca0e2450483ca801700fc46e814912fe0acc452811104ca020c0ae886501ea258c119841d04fe12ac0d1800b030e0a4414287c318a210d40d54233856600fc46e80e1127e06460c8812a801705244bf80830db6002c0e381bd0466162a088c8f5114a05244bf803f02222372159c16d00cf0524033427d87920a943ee4233830e31420fdc0e9169505266698148838b013416a4159850a1b620a4c1f1183231440a4833b12c5052660c8c51056600fc46e868f0ae2))) (q (q (ReplayFast.packedGroup 6 0xc0c2ba856b01c614a4000870b001600d410e8215180a20840c784cf0c06030437887330b49010601e81a101c6002c0218029018e020c104864f11520b4c5c983a912521a2410781df016a141a01ec64700021dec005803d0ca2010c077821900822e4c2b280290e9a013c06388f903fa25c2027c0ef1986002a021c0c711c10106005865101de08645c98119005100f600080238ef6031c04183571151008601081f301350086000877b0042010402780b7057223e40118083008612ac02c80ae80470684010804f007a00040208377016e09bc47c891101061cdc41a8d35154231a44b88635023614cc260802304ae140c14986b304bd00f6003804106ee00a402a803d016e06cc18982bd00a2210449788f900b6034406980df067a3874107853302120e444b882c7048a04944db80f702a5016e04180b700a223e449782bd0002001c005804106ee015401e865104de33640a882c9024225c410780231f120a4c0918896807b024c059402180021dec01e8021007a002c020826f1826016c035802d014e08ea02dc04104de039a02bc38b092500f60d0800b008208641378c1300520424171803d01c2057201ec00b04320e4401e832d0016194410c86ed0c160f4408483910256390c1638adf01ed01461408f3c809f23841408d77199e1d8a021c27f03320084041868103ba1f0c0fa8167045602c40ef81bd00fd0106000877b018e22a43df80c7009e2384041800110d224a447c83030082010c028897104a620d41218911005a02d404740518c6614cc02b833900a20a0c0bb4057886a113c2ed4051818e0ce44a440438016031c470886911f200043858943000e0c0c2f3804312e2049420682271dc61da427c4043898214cc01b804302e6024c06483090b1a16240d38da48087020c07080471352083c05a81df00b202ea020c083000212ac010827f0cd2055c1a38059050606f40e380c50b12162c02081f50b0e0b7c16e8043045a0f1421f807f050e02c2027c063070605d2025c77b000100e63bf8000806b0dd40a440238a6601c43c482eb089e078c3e187dd03a5008604981730d0100661338275053a0aba00bc38301490056130826f0106097417082ad0df203e2002c2910db10006000878100090006002800b0002007400a8017003205c447c4019803200840ea803912ce27bc02580d11fe900861a0802080330ddc297865104de21041bc88f90e2200d40ea8d4b0072259c02580d101a6043405c8023003224440a9826105a20c4c5b8805500da0a5c107860b0c1211b46a48245061a07fa025c3770a5e19441378c850032053a01cc92f108205ac6518943088e04da01ac3790041008e38883770a5e1944137892f017200642e44021825a244447c871106ee14bc328826f125e2104011808901aa00d412680211d7621f410980b9023900d647c812d1222008c04480d504ba0ddc3888c7715f214bc328826f108209dc09b894300aa00d418b833d041e04240df8345084e0fa405c40359cce03cc156402386161c441bb852f0ca224bc42080231286093c03a813680471fec57c83e70472015410980d71c5e06d42e440178002007400b401b857e0e140c580a8802f05a4434401580020074001c08511510006002800b006a133402d88e110820004001865106e6086400a852f03aa0384080401590d2005404388f8802b238410c826f06820c0c00a82550752015c13082e8802b0c0c43483730ca2179c12680151e96028c4b840158ca2006a001c03500b6238400183750686021c4344003806a016c454800111c20014001852f01c20054023820f04c203840a388a9009a0f141e4837d11f2145c4b88267055e070c14e818d050602ac0e54015968e036a001c03500b622a44a088688003002c01a805b11c20014001886906ea000410c8995007223e4025854f065a008c06888f904ca14bc0b0804f0722042417182c70792005c0ed81e9012e026437f8014809f04dc4a1402390d200e447c852f0045012e1808305122205e40f4805e804723844348375043229141f08265099a086c011810905c60f240e681db03d2025c09580990dfe1c1406884eb03462aea011c8e1043221a41ba8ab7027e291423685e7132a19444208023009e012c072832507e235243e782470f4e09e431281ff059608ca025c32d02a20c1c0258d48809f23844348995043209bc420811b009e153c1968d4902963f22027c26511c20c041828361122220fc1308cb48073238443489950432194413783750682330c106838b004209dc09f892f078a045417187dd1222403c0d78af9009d00861a0826f06961e9401c4017957624bc42081cd03ae074402880cf019611244a4807b02fe1e1c0fc8896800300d402d88a900060014005802104ee22a40268131022e0b0414f863301e21074239828300ce0bb42598eeb002e0002010c8e1009a179c3218869078a0df447c809503d2076c04c80c3039a14bc14882a70042250c01b82a912e20a740be82831ced008601081290d120a0c2b2860709860f8427540c3821603ec0cf88970456098a001c00b006a016c47081c51152030c00181e500a205841e48abb129204143ee40c3827223e410c8651028e030c00d405b9aee28bc2b64035800a002c074803511c2259c0bd886906ea06140028523001622a402d80db91f2) (ReplayFast.packedGroup 6 0x144258009004a00fa002c05b00b202a405b80c30962001415282af0df6019a004c00b001e005400c88d1112200cc324805905f6032c01a8027001e002401f4015801e005401d877b0086021c00580b904de0d2c47c876712b900ee00a877b0047003c00c80290106057405c88e1034203840c840218042215200ac00f00460052017c85916d22402003c00706a2217a00ac00b0106003c00c8037002a001c4f188591096149402c80b70186217c065802f01a6161c6ee4015802a003c3bd800b018e00644a188a90c920026005808300b6016405380a901861b6406583e1092a12c4213804900e20a3c1be841905be09b4101800900fd005600780c700ba39ca007c0b9001e021c005877f001e039401d81470032012c35e82e50f022104497894311f222a42958303049a005448883a9138e03ac04580cd0915012e00580190712016417d835501220a445c2403b83ca026a007c01918861dfc01d84cd0a96012c0078045009e03940528b79133616d4434404f8016099400c803700b6020c1e481cd03d2076c09a829106b61b6c15386ff0dfa09d424a84b30b4e1644062850500ca172c09e80a30ade225a025c03b099a006401f8781128621a40b5800f014900ee00c803b009e03944cd8b5b00d2016c00c837d00b2030c054804b016a12ca01dc77f009e006462180e500a20dcc132801900b6020c07883c9039a07a40ed813505220d6c36d82a70dfe09d4259859100ca092c27781cb0f0200ec107809710d10146030837d0149013e00c877f009e00fc5ad80e501060144034c0a50b6a2872028c05b00b2030c05480b50db2019c25982910002274201fc0610716016401f800e809f00644cd400f8032003a026c00b0b6e1bac111400f85f6030c02c800e807f002c17d801900b6029c06181cb00d2077c03c841900de0a3a00cc0b9003100c64308b691211009e01f837d004d007e488826100ee25c44348111012a23e40e68a7a8033020400c878100361e040188971009e238415d80190a86007a018c0190f02006c043800b11c21074420804f11f20d0c01889670a4215c407780c11152192c12680a1042e08441ea84d8806314f400fc05100d600c200cc019003e1e044348971009e328c06b8966803f0064027878110d225c4470898d06ea038400f808916d229dc488811b0efe002c1328261040d007e470804f057623840278367003e23e200cc04f0f0221a429781d5009a00644548377011a259c071814f023601ec1bc8311152501ee005807b06950236046810f01fa225c06d816701590066083877f003202bc06a8948809b002c434852f009e23841ba804d0e4a02f43bf8b6912220984103811b14ed02f6392852f04e2013a026c04f10d2238407080890efe030c0264089801623e41ba852f125e22a41a58e65017a2d1c1068c850409013e027808180d6039a03dc6b300b6020c03586d8800b1f74002809880eb09d4064404f80b6020c035877f0db20f241488134809b0bec02780d500320a0c0ac8948803f0df400f804f009a030c040828d01120be41ef825b0dea3842022cdb71826213a007c05b00e9002e06f800b008a003c03d40df8836037c073c4ab0106016c36f40df8efe037a072c78111c1037e08b800f00b60b6a03ac075080a072a055c1870af61632010c3d107a6245400380aa8017002c0d2802081571954681402585ee224a010c021064602ac01240dd86220de405940019b86000206dccb30001035e0ad800081ab0704000409d813a0002069c2f30001034608f8000819f08a4000403180620002065c3350001023604680008193057c00040c582060002061c0dd000103060a08000817704bc00040b98c5e000205bc145000102d614a8000807700ec00040b38482000200fc01f000102c60d88000815f07bc00040ad9a2e0002022c0450001003e007800081570a2400040a983ce0002053c2a10001028e14d8000813f3cd400040939dd20002047c459000102265258000810308d4000407b84a2000203ac09f000101c611b800080db186c000406b8cc60002034c4030001019e30c800080c71874000405f8be6000202dc18300010166332800080a30ff4000404f8cce0002025c2fd000100f613a8132807334a4000403584ea09cc41740218042000415588e0804b1dfc0008025001e060c04180690db100863bd800b80020114007816f02c5000e23a80ac800300e40b68001000600840638dee8007012c00580030ca209bc01a803d00021c2c0d0852901c60ddc3fd8c9f19b22ad4027841d018e020c05b84ab11f2073c028828300b601640e4897080b7093c092830f0101014636f86db08361acc1a5404f807a068407185290016000c3288377156a336464f87fb00520f9c02a8ca51d122d542138469042612ec3f640038096000a023c085113101061218c691221000e01a80c7000500d6025803d0016068429480e3006a0ddc020819d0085010601e81a1006a0ddc005865101c614a42b280410086086411e8cc3008e2c3c56c86890602064c3b1814f11f2046c04184ab0db600b411d82df0de60d82020c035007a068400580431a1600a201ac03d0342038c0208035018e12ac45482cf00b20a0c0e482fe806b010402180c7115212ac1678689018e24bc420803d0342002c49488f9006a190c0ec8094806b)) (q (ReplayFast.packedGroup 5 0x224a000c003001e001c00081a1001600140098e3f0052008a001c0070002005400f4001800e0004005800d0d66001400c80bb0126020c0e580030db500060058007001e001400c8013003a21a4454801706de041c02c808f05f6090c0488dd3052225c4000826d04ce019c0368221050606f44118074800f002c0048019000e23a442880550c92003c002814d0f02002c428801911d2003c00280bb00b6009447881ed059a033c06883e101b6018a004c007000a02144494007801e006400387810041001e0078005003200240038011002a212c01388a1005302ec012c05b010600940e5402780161924386840d024a0922012c00b003200dc1ae840500c61bec03b401585f626f400240118032011c002400f8ef6003c002801d0035003e3bd800f000a007447c400f80161dec008877f0172003c1a94013803202e44a14011800a00744548869024e023c1b78040801f001402d80bb01060d3a004c0050e96005c00580050176016c041818b016600e40ef81cb062e1064015808f0ff900160078015000a0a8c0078005002a00240058019006e00a43df801f0022031c47c40118016093400686b30022008c09d82670a76004c27f4023818e25c200fc0c7115100260078005002a0024005816d075e00640f98037003e0084474808300461acc01285a7027623c428c804c804b0a4401288f10da223bc14582f50b19009629d816503c1008e02d82a70db6061c15284b1089e23b401180988043002c126800d0d660a9c0c3813b054a016c43184b1089e026401080111562008e02f827303d5008607f87e500be07aa00fc7bf03e6051c161805b17d2227c14580ab061222741428273013a087c15387fd0352277a004c00b1196006446880091122093412e801104f62362008c00b20261bac13582a6801309bc17d8052800b0024002800f0046031c15a88a8801300fc008800f000a068400c8015000e02e447080e116d2007c02b4005801e0054002826f008a0024012802d0016006400383af02261c345bc803d0682008401b805b004e00bc019880b10be214c1ae83050e62309c4e08031041e085c06c840d006a169c02684f9032e02fc1ca4035854e0cbc14286fb013e018a019c3af0e962da46f9402784ca009a016c00f02d9009600a800f001200f41328019000e00141378045109e002c00c88d100aa00dc0c0808302ba009446c8db1081a235c07684950db61acc1428291009a20bc3e185a7046100961ae813b00ee066c37e8a7c80130014137838b00c1001e005803713c60d7400340058012003c00a8083000a212c012826502ba2da444a8027828600b2012c00f002a) (q (ReplayFast.packedGroup 1 0x37400180b90f02000400d8004800700143238001801e001400c8007000223a442888f901621d7c0f88e9b1cfe23b4477819500fa03d40b586f900e6) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h22 h58 h60 h64 h94 h95 h96 h120 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1755,Z2547⟩,⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,Z998,(R u101 Z1941 101),(R u101 Z2740 101)⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,Z1235,Z2218,(R u121 Z2942 121)⟩,⟨⟨Z635,Z4157,Z635,Z635⟩,Z1428,Z2361,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,Z892,(R Z1839 u164 164),Z2594⟩,⟨⟨(R u7 Z340 7),Z3991,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R u120 Z2049 120),(R u120 Z2792 120)⟩,⟨⟨Z499,Z4088,Z499,Z499⟩,(R u121 Z1280 121),(R u60 Z2235 60),(R u121 Z3039 121)⟩,⟨Z691,(R (R Z1496 u94 94) u95 95),Z2379,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,Z1870,Z2647⟩,⟨⟨(R Z410 u137 137),(R Z4010 u22 22),(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1126 u94 94),(R u121 Z2093 121),(R u120 Z2841 120)⟩,⟨⟨Z540,Z4109,Z540,Z540⟩,Z1341,Z2262,(R u121 Z3142 121)⟩,⟨(R u71 Z736 71),(R u96 Z1649 96),Z2427,Z3546⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z2683⟩,⟨⟨Z452,Z4032,Z452,Z452⟩,(R Z1177 u95 95),Z2154,(R u57 Z2920 57)⟩,⟨⟨Z588,Z4133,Z588,Z588⟩,(R Z1393 u95 95),(R u101 Z2322 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z791,Z1712,(R Z2486 u128 128),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),Z1763,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),Z3975,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1011,(R u37 (R u7 Z1973 7) 37),Z2753⟩,⟨⟨Z483,Z4057,Z483,Z483⟩,(R u57 Z1245 57),Z2222,Z2999⟩,⟨(R Z647 u69 69),(R u96 Z1437 96),Z2367,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3917,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1845,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z344 7),Z3997,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1064,(R u120 Z2053 120),Z2796⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,(R (R Z1310 u58 58) u154 154),(R u60 Z2239 60),Z3105⟩,⟨(R Z702 u94 94),Z1506,Z2383,Z3386⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z922,(R u37 Z1879 37),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z424 65),(R Z4016 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R u121 Z2106 121),Z2858⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,Z1358,(R Z2274 u124 124),(R u121 Z3150 121)⟩,⟨(R u71 Z749 71),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2435,Z3609⟩⟩,⟨⟨⟨Z186,Z3958,Z186,Z186⟩,Z966,(R u37 Z1908 37),(R u120 Z2692 120)⟩,⟨⟨Z456,Z4038,Z456,Z456⟩,(R u96 Z1213 96),(R Z2167 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z596,Z4139,Z596,Z596⟩,(R u60 Z1398 60),Z2335,Z3231⟩,⟨(R u96 Z798 96),Z1728,(R u57 Z2493 57),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z866,Z1788,Z2580⟩,⟨⟨(R u71 Z321 71),Z3981,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,(R u101 (R u71 Z1999 71) 101),(R u120 Z2780 120)⟩,⟨⟨Z487,Z4063,Z487,Z487⟩,(R u121 Z1265 121),Z2227,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z664,Z1461,Z2371,Z3324⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,Z1857,Z2632⟩,⟨⟨(R u71 Z367 71),(R Z4001 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),(R u120 Z2057 120),Z2804⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,(R (R Z1314 u58 58) u154 154),(R u60 Z2243 60),(R u57 Z3112 57)⟩,⟨(R u7 Z710 7),(R (R Z1521 u22 22) u32 32),Z2409,Z3427⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z935,(R u101 Z1890 101),(R u60 Z2662 60)⟩,⟨⟨Z440,Z4022,Z440,Z440⟩,(R u7 Z1148 7),Z2124,(R u120 Z2892 120)⟩,⟨⟨(R Z570 u140 140),Z4120,(R Z570 u140 140),(R Z570 u140 140)⟩,(R Z1364 u155 155),(R u101 Z2304 101),(R u64 Z3172 64)⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),Z2465,Z3633⟩⟩,⟨⟨⟨Z190,Z3962,Z190,Z190⟩,Z973,(R u101 Z1933 101),(R u37 Z2706 37)⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,(R u120 Z1221 120),Z2185,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,Z1408,Z2342,(R (R Z3259 u95 95) u128 128)⟩,⟨Z802,Z1734,(R u121 Z2516 121),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z879,Z1814,(R Z2589 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3987,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1046 u5 5) u22 22),Z2024,Z2786⟩,⟨⟨Z492,Z4081,Z492,Z492⟩,(R u121 Z1274 121),(R u60 Z2231 60),(R u57 Z3015 57)⟩,⟨Z679,Z1490,Z2375,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,Z1866,Z2643⟩,⟨⟨Z386,(R Z4006 u22 22),Z386,Z386⟩,Z1109,(R u57 Z2070 57),(R u120 Z2834 120)⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,(R (R Z1337 u94 94) u122 122),Z2254,(R u121 Z3132 121)⟩,⟨(R u7 Z722 7),Z1566,Z2415,Z3488⟩⟩,⟨⟨⟨Z163,Z3948,Z163,Z163⟩,Z947,(R u101 Z1896 101),Z2676⟩,⟨⟨Z446,Z4026,Z446,Z446⟩,(R u71 Z1165 71),(R (R Z2140 u58 58) u170 170),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z575,Z4129,Z575,Z575⟩,(R Z1389 u95 95),(R u101 Z2313 101),Z3192⟩,⟨(R Z782 u32 32),(R u101 (R u65 Z1692 65) 101),Z2476,Z3647⟩⟩,⟨⟨⟨Z287,Z3967,Z287,Z287⟩,(R Z992 u148 148),(R u101 Z1937 101),(R u101 Z2732 101)⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,(R u96 Z1225 96),(R Z2195 u171 171),(R u121 Z2938 121)⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R u96 Z1421 96),Z2353,(R Z3263 u95 95)⟩,⟨Z811,Z1750,(R u121 Z2529 121),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),Z1758,Z2551⟩,⟨⟨(R u7 Z304 7),Z3972,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1002,Z1957,(R u101 Z2742 101)⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,(R u57 Z1239 57),Z2219,(R u121 Z2943 121)⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,(R u96 Z1431 96),Z2362,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R Z1842 u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u7 Z341 7),Z3992,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,Z2050,(R u120 Z2793 120)⟩,⟨⟨Z500,Z4089,Z500,Z500⟩,Z1288,Z2236,(R u121 Z3040 121)⟩,⟨Z696,(R (R Z1497 u94 94) u95 95),Z2380,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u37 Z1873 37),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z415 65),(R Z4011 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1128 u94 94),(R u121 Z2096 121),Z2843⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1352,Z2264,(R u121 Z3143 121)⟩,⟨(R u71 Z740 71),(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2430,Z3547⟩⟩,⟨⟨⟨Z182,Z3953,Z182,Z182⟩,Z958,Z1905,(R u120 Z2685 120)⟩,⟨⟨Z453,Z4033,Z453,Z453⟩,Z1182,Z2158,(R u57 Z2921 57)⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,Z1394,Z2325,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u96 Z794 96),Z1723,(R Z2487 u128 128),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z856 65),Z1765,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3978,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1017,(R u37 (R u7 Z1974 7) 37),Z2758⟩,⟨⟨Z484,Z4058,Z484,Z484⟩,(R u57 Z1248 57),Z2223,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z651 u69 69),(R Z1444 u124 124),Z2368,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1848,Z2625⟩,⟨⟨(R u71 Z362 71),Z3998,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,(R u120 Z2054 120),Z2797⟩,⟨⟨Z514,Z4093,Z514,Z514⟩,(R (R Z1311 u58 58) u154 154),(R u60 Z2240 60),(R u57 Z3106 57)⟩,⟨(R Z703 u94 94),Z1507,Z2389,Z3390⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z924,(R u37 Z1880 37),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z430 65),Z4017,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R u121 Z2109 121),(R u120 Z2886 120)⟩,⟨⟨Z548,Z4116,Z548,Z548⟩,Z1361,(R Z2275 u124 124),Z3158⟩,⟨(R Z754 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z2457 u176 176),Z3610⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,Z968,(R u37 Z1910 37),(R Z2697 u124 124)⟩,⟨⟨Z457,Z4039,Z457,Z457⟩,(R u120 Z1215 120),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z597,Z4140,Z597,Z597⟩,Z1402,Z2336,(R Z3237 u191 191)⟩,⟨Z799,Z1729,(R u57 Z2497 57),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z868,Z1791,Z2583⟩,⟨⟨(R u71 Z327 71),Z3982,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1021,(R u101 (R u71 Z2000 71) 101),(R u120 Z2781 120)⟩,⟨⟨Z488,Z4064,Z488,Z488⟩,(R u121 Z1268 121),Z2228,(R u57 Z3012 57)⟩,⟨Z668,(R Z1469 u157 157),Z2372,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z905,Z1858,Z2637⟩,⟨⟨(R u71 Z368 71),(R Z4003 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,Z2059,Z2806⟩,⟨⟨Z523,Z4101,Z523,Z523⟩,Z1317,Z2250,(R u57 Z3116 57)⟩,⟨(R u7 Z713 7),(R (R Z1524 u22 22) u32 32),Z2411,Z3441⟩⟩,⟨⟨⟨Z160,Z3944,Z160,Z160⟩,Z940,(R u101 Z1891 101),Z2663⟩,⟨⟨Z441,Z4023,Z441,Z441⟩,(R u7 Z1149 7),Z2126,(R u120 Z2895 120)⟩,⟨⟨(R Z571 u140 140),Z4121,(R Z571 u140 140),(R Z571 u140 140)⟩,(R Z1365 u155 155),(R u101 Z2307 101),(R u64 Z3173 64)⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),Z2466,Z3641⟩⟩,⟨⟨⟨Z247,Z3963,Z247,Z247⟩,Z976,(R u101 Z1934 101),(R u37 Z2712 37)⟩,⟨⟨Z462,Z4043,Z462,Z462⟩,(R u96 Z1222 96),(R Z2191 u171 171),(R u121 Z2935 121)⟩,⟨⟨(R Z621 u5 5),Z4146,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u60 Z1409 60),Z2346,(R (R Z3260 u95 95) u128 128)⟩,⟨(R u96 Z803 96),Z1735,(R u121 Z2519 121),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3905,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1817,(R Z2591 u122 122)⟩,⟨⟨Z334,Z3988,Z334,Z334⟩,Z1050,Z2029,Z2788⟩,⟨⟨Z493,Z4083,Z493,Z493⟩,(R u121 Z1276 121),Z2232,(R u121 Z3036 121)⟩,⟨Z680,Z1493,Z2376,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,Z1867,Z2644⟩,⟨⟨Z387,(R Z4007 u22 22),Z387,Z387⟩,(R Z1123 u94 94),(R u57 Z2074 57),(R u120 Z2836 120)⟩,⟨⟨Z531,Z4106,Z531,Z531⟩,(R Z1338 u122 122),Z2256,(R u121 Z3136 121)⟩,⟨(R u7 Z723 7),Z1571,Z2418,Z3500⟩⟩,⟨⟨⟨Z164,Z3949,Z164,Z164⟩,Z948,(R u101 Z1898 101),Z2677⟩,⟨⟨Z447,Z4027,Z447,Z447⟩,(R u71 Z1167 71),(R (R Z2141 u58 58) u170 170),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,(R Z1390 u95 95),(R u101 Z2316 101),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u96 Z787 96),(R u101 (R u65 Z1698 65) 101),(R Z2482 u128 128),Z3651⟩⟩,⟨⟨⟨Z290,Z3968,Z290,Z290⟩,(R Z994 u148 148),(R u101 Z1938 101),(R u101 Z2734 101)⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,(R u120 (R u96 Z1226 96) 120),Z2201,(R u121 Z2939 121)⟩,⟨⟨Z629,Z4152,Z629,Z629⟩,Z1422,Z2356,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u1 Z814 1),Z1751,(R u121 Z2532 121),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),Z1760,Z2560⟩,⟨⟨(R u7 Z306 7),Z3973,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1005,(R u37 (R u7 Z1962 7) 37),(R u101 Z2745 101)⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,(R u57 Z1242 57),Z2220,(R u121 Z2944 121)⟩,⟨⟨Z644,Z4161,Z644,Z644⟩,(R u96 Z1432 96),Z2365,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,(R Z1843 u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z342 7),Z3993,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,(R u120 Z2051 120),(R u120 Z2794 120)⟩,⟨⟨Z503,Z4090,Z503,Z503⟩,Z1294,(R u60 Z2237 60),(R u121 Z3041 121)⟩,⟨(R Z699 u94 94),(R Z1498 u94 94),Z2381,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u37 Z1875 37),Z2650⟩,⟨⟨(R u65 Z418 65),(R Z4012 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,(R u121 Z2100 121),Z2847⟩,⟨⟨Z545,Z4113,Z545,Z545⟩,Z1353,Z2267,(R u121 Z3144 121)⟩,⟨(R u71 Z742 71),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2432,Z3598⟩⟩,⟨⟨⟨Z183,Z3954,Z183,Z183⟩,Z961,(R u37 Z1906 37),(R u120 Z2686 120)⟩,⟨⟨Z454,Z4034,Z454,Z454⟩,(R (R (R Z1206 u22 22) u32 32) u56 56),(R Z2164 u122 122),(R u57 Z2922 57)⟩,⟨⟨Z594,Z4135,Z594,Z594⟩,Z1396,Z2329,Z3211⟩,⟨(R u96 Z796 96),Z1724,Z2488,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z859,Z1773,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z319 71),Z3979,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1018,(R u101 (R u71 Z1988 71) 101),Z2770⟩,⟨⟨Z485,Z4059,Z485,Z485⟩,(R u57 Z1250 57),Z2225,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z652,Z1447,Z2369,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1849,Z2626⟩,⟨⟨(R u71 Z364 71),(R Z3999 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1072 u69 69),Z2055,Z2798⟩,⟨⟨Z515,Z4094,Z515,Z515⟩,(R (R Z1312 u58 58) u154 154),Z2241,(R u57 Z3110 57)⟩,⟨(R Z704 u94 94),Z1510,Z2406,Z3412⟩⟩,⟨⟨⟨Z156,(R Z3941 u22 22),Z156,Z156⟩,Z926,(R u37 (R Z1888 u5 5) 37),Z2657⟩,⟨⟨(R u65 Z431 65),Z4018,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1145 7),Z2117,(R u120 Z2888 120)⟩,⟨⟨Z555,Z4118,Z555,Z555⟩,(R Z1362 u155 155),Z2276,(R u64 Z3162 64)⟩,⟨Z758,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2462,Z3613⟩⟩,⟨⟨⟨Z188,Z3960,Z188,Z188⟩,Z969,(R u37 Z1911 37),Z2700⟩,⟨⟨Z458,Z4040,Z458,Z458⟩,(R u120 (R u96 Z1217 96) 120),(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z598,Z4141,Z598,Z598⟩,(R u60 Z1403 60),Z2340,Z3251⟩,⟨(R u96 Z800 96),Z1730,(R u57 Z2499 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3901 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,Z1799,Z2586⟩,⟨⟨(R u71 Z328 71),Z3983,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1022,Z2011,(R u120 Z2783 120)⟩,⟨⟨Z489,Z4079,Z489,Z489⟩,(R u121 Z1270 121),(R u60 Z2229 60),(R u57 Z3013 57)⟩,⟨(R Z675 u142 142),(R Z1472 u157 157),Z2373,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,Z1861,Z2641⟩,⟨⟨(R u71 Z369 71),(R Z4004 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1105,Z2064,(R Z2830 u56 56)⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,Z1328,Z2251,(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),Z1564,Z2412,Z3445⟩⟩,⟨⟨⟨Z161,Z3946,Z161,Z161⟩,Z944,(R u101 Z1892 101),(R u60 Z2667 60)⟩,⟨⟨Z443,Z4024,Z443,Z443⟩,(R u71 Z1158 71),Z2135,(R u120 Z2898 120)⟩,⟨⟨(R Z572 u140 140),Z4122,(R Z572 u140 140),(R Z572 u140 140)⟩,(R Z1366 u155 155),(R u101 Z2310 101),(R u64 Z3174 64)⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2468,Z3644⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3964,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z981,(R u101 Z1935 101),(R u37 Z2716 37)⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,(R u120 (R u96 Z1223 96) 120),(R Z2193 u171 171),(R u121 Z2936 121)⟩,⟨⟨(R Z623 u5 5),Z4147,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u60 Z1410 60),Z2347,(R (R Z3261 u95 95) u128 128)⟩,⟨(R u96 Z804 96),Z1737,(R u121 Z2523 121),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,Z1818,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z335 7),Z3989,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1051,(R Z2035 u56 56),(R u120 Z2790 120)⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R u121 Z1277 121),(R u60 Z2233 60),(R u121 Z3037 121)⟩,⟨Z682,(R (R Z1494 u94 94) u95 95),Z2377,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,Z1868,Z2645⟩,⟨⟨(R u1 Z389 1),(R Z4008 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1124 u94 94),(R u57 Z2076 57),(R u120 Z2837 120)⟩,⟨⟨Z535,Z4107,Z535,Z535⟩,(R (R Z1339 u94 94) u122 122),Z2258,(R u121 Z3137 121)⟩,⟨(R u7 Z725 7),Z1572,Z2420,Z3524⟩⟩,⟨⟨⟨Z178,Z3950,Z178,Z178⟩,Z950,(R u101 Z1899 101),(R u120 Z2679 120)⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,(R u71 Z1171 71),(R (R Z2143 u58 58) u170 170),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z582,Z4131,Z582,Z582⟩,Z1391,(R u101 Z2317 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R Z2484 u128 128),Z3661⟩⟩,⟨⟨⟨Z293,Z3969,Z293,Z293⟩,(R Z995 u148 148),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,(R u120 Z1227 120),Z2206,(R u121 Z2940 121)⟩,⟨⟨Z631,Z4153,Z631,Z631⟩,(R u96 Z1425 96),Z2358,(R u64 Z3267 64)⟩,⟨(R u1 Z821 1),Z1752,Z2537,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1761,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),Z3974,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1010,(R u37 (R u7 Z1971 7) 37),Z2748⟩,⟨⟨Z482,Z4056,Z482,Z482⟩,(R u57 Z1244 57),Z2221,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z646 u69 69),Z4167,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1434,Z2366,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R Z1844 u164 164),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z343 7),Z3994,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1060,Z2052,(R u120 Z2795 120)⟩,⟨⟨Z509,Z4091,Z509,Z509⟩,Z1305,Z2238,(R Z3050 u124 124)⟩,⟨(R Z701 u94 94),(R Z1499 u95 95),Z2382,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R u37 Z1876 37),Z2651⟩,⟨⟨(R u65 Z421 65),(R Z4015 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1135 7),(R u121 Z2102 121),Z2850⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,Z1355,(R Z2273 u124 124),(R u121 Z3149 121)⟩,⟨(R u71 Z746 71),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2434,Z3601⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,Z964,(R u37 Z1907 37),Z2689⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,(R u96 Z1210 96),(R Z2166 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z595,Z4138,Z595,Z595⟩,Z1397,Z2330,(R u64 Z3220 64)⟩,⟨Z797,Z1726,(R u57 Z2490 57),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,Z1787,Z2570⟩,⟨⟨(R u71 Z320 71),(R Z3980 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,(R u57 Z1251 57),(R u60 Z2226 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z662,Z1449,Z2370,Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1852,Z2627⟩,⟨⟨(R u71 Z366 71),(R Z4000 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1073 u69 69),(R u120 Z2056 120),Z2799⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,(R (R Z1313 u58 58) u154 154),(R u60 Z2242 60),(R u57 Z3111 57)⟩,⟨Z705,Z1519,Z2408,Z3424⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,Z932,(R u101 Z1889 101),(R u60 Z2661 60)⟩,⟨⟨Z436,Z4021,Z436,Z436⟩,(R u7 Z1146 7),Z2122,(R u120 Z2889 120)⟩,⟨⟨(R Z569 u140 140),Z4119,(R Z569 u140 140),(R Z569 u140 140)⟩,(R Z1363 u155 155),(R u37 Z2287 37),Z3166⟩,⟨Z759,Z1659,Z2463,Z3632⟩⟩,⟨⟨⟨Z189,(R Z3961 u22 22),Z189,Z189⟩,Z970,(R u101 Z1932 101),(R u37 Z2703 37)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R u96 Z1219 96),Z2170,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,(R u60 Z1404 60),Z2341,(R Z3258 u128 128)⟩,⟨(R u96 Z801 96),Z1732,(R u57 Z2503 57),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3902 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,Z1813,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z330 71),Z3986,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,Z2022,Z2784⟩,⟨⟨Z491,Z4080,Z491,Z491⟩,(R u121 Z1271 121),Z2230,(R u57 Z3014 57)⟩,⟨(R Z678 u142 142),(R Z1473 u157 157),Z2374,Z3328⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z907,Z1865,Z2642⟩,⟨⟨(R u71 Z370 71),(R Z4005 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1108,(R u57 Z2067 57),(R u120 Z2833 120)⟩,⟨⟨Z526,Z4103,Z526,Z526⟩,(R (R Z1336 u94 94) u122 122),Z2253,(R u57 Z3118 57)⟩,⟨(R u7 Z716 7),Z1565,Z2414,Z3469⟩⟩,⟨⟨⟨Z162,Z3947,Z162,Z162⟩,Z945,(R u101 Z1895 101),(R u120 Z2674 120)⟩,⟨⟨Z444,Z4025,Z444,Z444⟩,(R u71 Z1161 71),(R (R Z2138 u58 58) u170 170),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z573,Z4128,Z573,Z573⟩,(R Z1388 u95 95),(R u101 Z2311 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2470,Z3645⟩⟩,⟨⟨⟨Z285,Z3966,Z285,Z285⟩,Z982,(R u101 Z1936 101),(R u101 Z2729 101)⟩,⟨⟨Z470,Z4045,Z470,Z470⟩,(R u120 Z1224 120),(R Z2194 u171 171),(R u121 Z2937 121)⟩,⟨⟨Z626,Z4148,Z626,Z626⟩,(R u60 Z1414 60),Z2348,(R (R Z3262 u95 95) u128 128)⟩,⟨Z806,Z1749,(R u121 Z2525 121),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z889 u22 22),Z1822,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3990,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1053,Z2048,(R u120 Z2791 120)⟩,⟨⟨Z497,Z4087,Z497,Z497⟩,(R u121 Z1279 121),Z2234,(R u121 Z3038 121)⟩,⟨Z689,(R (R Z1495 u94 94) u95 95),Z2378,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,Z1869,Z2646⟩,⟨⟨(R u1 Z398 1),(R Z4009 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,(R u57 Z2080 57),(R u120 Z2839 120)⟩,⟨⟨Z538,Z4108,Z538,Z538⟩,(R (R Z1340 u94 94) u122 122),Z2260,(R u121 Z3138 121)⟩,⟨(R u71 Z733 71),(R Z1577 u32 32),Z2424,Z3545⟩⟩,⟨⟨⟨Z180,Z3951,Z180,Z180⟩,Z952,(R u101 Z1901 101),(R u120 Z2680 120)⟩,⟨⟨Z451,Z4029,Z451,Z451⟩,(R u71 Z1174 71),Z2152,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z585,Z4132,Z585,Z585⟩,(R Z1392 u95 95),(R u101 Z2320 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u96 Z790 96),(R u101 (R u65 Z1704 65) 101),(R Z2485 u128 128),Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3970,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z996 u148 148),(R u101 Z1940 101),(R u101 Z2738 101)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,(R u120 (R u96 Z1228 96) 120),Z2217,(R u121 Z2941 121)⟩,⟨⟨Z632,Z4156,Z632,Z632⟩,(R u96 Z1426 96),Z2359,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R Z833 u145 145),Z1753,Z2541,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
