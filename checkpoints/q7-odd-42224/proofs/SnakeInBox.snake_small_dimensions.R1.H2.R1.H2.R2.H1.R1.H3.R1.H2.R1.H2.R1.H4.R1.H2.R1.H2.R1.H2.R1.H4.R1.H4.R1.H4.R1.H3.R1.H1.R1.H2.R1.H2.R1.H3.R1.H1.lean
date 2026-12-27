import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 1450149) (lf 114912455614661) (lf 139104396091597)) (node (lf 11879587985) (lf 16174686383) (lf 1531272257522515988) (lf 17114783975)) (node (lf 10330573015638421438472) (lf 9224227824150619963546) (lf 16980385949) (lf 3490053)) (node (lf 88521357631641) (lf 140200686117051) (lf 61029808136231) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 1925325) (lf 132507192090855)) (node (lf 46730922074131) (lf 3557187603) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 1286173) (lf 35738221912093) (lf 123710025195735) (lf 3211543)) (node (lf 2617548835) (lf 1581121) (lf 62129454243913) (lf 3244363))) (node (node (node (lf 13490135177) (lf 1474612) (lf 13490135177) (lf 13490135177)) (lf 6936768500368374268044) (lf 1712209) (lf 1085498367919390896)) (node (lf 117108525703317) (lf 11363464594523139899412) (lf 119311441764553) (lf 140204310257855)) (node (lf 4228128799) (lf 106115557138589) (lf 1013431976446263456) (lf 3440925)) (node (lf 29140078338053) (lf 55531042086981) (lf 16040960235) (lf 3473751))) (node (node (node (lf 1302673) (lf 2080894) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 5839167571) (lf 2023635)) (node (lf 10256777031044749778962) (lf 9076653868811560468630) (lf 1794259) (lf 8389402689)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 13134568226422340206660) (lf 3391797)) (node (lf 99517413499013) (lf 56630687899719) (lf 68727060930605) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 1044931881714614408) (lf 119310502125705) (lf 139104127590573)) (node (lf 1812127763) (lf 16174686381) (lf 14564368581) (lf 16577781943)) (node (lf 32437539397651) (lf 35738222026805) (lf 16980222109) (lf 3178761)) (node (lf 123708011454623) (lf 140200686117039) (lf 108203214782563847118569510) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3211649) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 7315497029) (lf 132507192058031)) (node (lf 46731190542357) (lf 3959840803) (lf 53332287348821) (lf 17114816699)) (node (lf 10478020867438799962124) (lf 68723570810925) (lf 140202833862815) (lf 3408153)) (node (lf 11476967587) (lf 12953575613) (lf 128108608659657) (lf 3457357))) (node (node (node (lf 24740957921293) (lf 138550948364346) (lf 24740957921293) (lf 24740957921293)) (lf 8707709974640019669132) (lf 53331750363153) (lf 974947)) (node (lf 117110136348821) (lf 11363464594523139899412) (lf 119311441666201) (lf 1148555360443547838)) (node (lf 6375596055) (lf 139101174472861) (lf 7181492323) (lf 3178785)) (node (lf 11611185315) (lf 117111747322053) (lf 16040943843) (lf 3211615))) (node (node (lf 1187857) (lf 1450033) (lf 5839151123) (lf 2056371)) (node (lf 118209782161559) (lf 1581237) (lf 14698569883) (lf 3187075)) (node (lf 35736342749209) (lf 69823350956087) (lf 13134568226422339960868) (lf 3522869)) (node (lf 30239724199971) (lf 15436677319) (lf 59930162339885) (lf 3359079)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 7969930299079227113608) (lf 8855504637150434525356)) (node (lf 10403094675) (lf 12953460881) (lf 103367511432038939215151174) (lf 8389615723)) (node (lf 10404369013426501148690) (lf 33539064504349) (lf 1135026967093543068) (lf 3244301)) (node (lf 123708011454621) (lf 140200551866551) (lf 9076870068535266394278) (lf 3260743))) (node (node (node (lf 40133315338245) (lf 1245208) (lf 40133315338245) (lf 40133315338245)) (lf 26941055082509) (lf 14027432133) (lf 1080995317913796782)) (node (lf 46731190509573) (lf 12148170899) (lf 53332287348761) (lf 1711436586065690684)) (node (lf 10805813403) (lf 106115557187741) (lf 1144037465621479582) (lf 3522841)) (node (lf 12013854883) (lf 869299194305052832) (lf 15638257865) (lf 3375445))) (node (node (node (lf 95117487743109) (lf 1638472) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 132506252353741) (lf 1007699)) (node (lf 30238247673875) (lf 1499191) (lf 123709622395033) (lf 8523849841)) (node (lf 12819112095) (lf 139100905906333) (lf 15369789603) (lf 3309863)) (node (lf 125905692565667) (lf 117111478853765) (lf 62129722712165) (lf 3342687))) (node (node (lf 3288473609) (lf 62126769446957) (lf 14295916691) (lf 1126035161941164210)) (node (lf 819742003801809042) (lf 105565331554456) (lf 16980336853) (lf 3285391)) (node (lf 53328528777241) (lf 34638576148511) (lf 1062977070778040484) (lf 3506487)) (node (lf 15503515811) (lf 48933166964745) (lf 139104396091627) (lf 3539303)))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 129204361732267) (lf 8560262142083443753096) (lf 62129856929895)) (node (lf 14161240211) (lf 1466419) (lf 122610110881991) (lf 8255266875)) (node (lf 102815008776339) (lf 68723570860061) (lf 69825364418591) (lf 3260687)) (node (lf 7084274890716363292816) (lf 140200551833759) (lf 9076870067985174806694) (lf 3457353))) (node (node (node (lf 10268778629) (lf 105564659515436) (lf 10268778629) (lf 10268778629)) (lf 97318390292645) (lf 15906480325) (lf 132507192107217)) (node (lf 117108257235091) (lf 12550824099) (lf 48933972287513) (lf 8523604031)) (node (lf 12684861589) (lf 139100906021045) (lf 15101321425) (lf 3277083)) (node (lf 1351717) (lf 42336097181701) (lf 16175145161) (lf 3490133))) (node (node (node (lf 112711552966797) (lf 1867876) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 132505178546321) (lf 679987)) (node (lf 47832447000599) (lf 11437512784544503578646) (lf 1794139) (lf 8523751489)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 1053968771944571042) (lf 3178801)) (node (lf 15369347237) (lf 954875284611965060) (lf 68726792478765) (lf 3490145))) (node (node (lf 10805715085) (lf 11879702701) (lf 981902380739747986) (lf 8523800631)) (node (lf 10330320810210796666888) (lf 105016045559979) (lf 16980386005) (lf 3416479)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 1062977070777794724) (lf 3440955)) (node (lf 127005875298467) (lf 99135754491495030974873608) (lf 139104127639725) (lf 3506539))))) (node (node (node (node (node (lf 141839281831940) (lf 3482023) (lf 141839281831940) (lf 141839281831940)) (lf 11879620745) (lf 119311039013063) (lf 139104396091565)) (node (lf 14027071633) (lf 132504104607919) (lf 12544182333624451366932) (lf 17114783959)) (node (lf 7969714099905612644488) (lf 9224218816401005428890) (lf 16980287693) (lf 3514795)) (node (lf 106113677910173) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 837765199746654370) (lf 1925339) (lf 140203907735787)) (node (lf 46732801122323) (lf 3959873587) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 18143888236557) (lf 68723839311917) (lf 140202833862875) (lf 3227927)) (node (lf 2886000675) (lf 4362592317) (lf 62129454227529) (lf 3260747))) (node (node (node (lf 900803498022609028) (lf 102266795671606) (lf 900803498022609028) (lf 900803498022609028)) (lf 8707709976289488486564) (lf 53331750395977) (lf 1085498367650955440)) (node (lf 117108257235077) (lf 1387141674136125476) (lf 119311441764505) (lf 140203773386943)) (node (lf 2080595991) (lf 139101174472885) (lf 1859683) (lf 3490077)) (node (lf 55528894341157) (lf 55531042021381) (lf 15906726115) (lf 3490135))) (node (node (node (lf 1433745) (lf 139654889193596) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 6107603027) (lf 2023603)) (node (lf 10256777044239291965458) (lf 1499317) (lf 2056411) (lf 7584096321)) (node (lf 1318945) (lf 69823350956091) (lf 13134568226422340206628) (lf 3424565)) (node (lf 125906229502117) (lf 179226167279687) (lf 62129722466349) (lf 3424613)))) (node (node (node (node (lf 10872832132) (lf 3506547) (lf 10872832132) (lf 10872832132)) (lf 1400875) (lf 128106595147913) (lf 130307497500845)) (node (lf 5570224147) (lf 106114751766673) (lf 14295802005) (lf 16577650871)) (node (lf 50031738724379) (lf 35738222026781) (lf 1135030266031145164) (lf 3211529)) (node (lf 123705863938201) (lf 140200686117023) (lf 108203214782563297027211302) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3244417) (lf 13221798021) (lf 13221798021)) (lf 26941055131685) (lf 5167947789) (lf 140203907735727)) (node (lf 29138736029701) (lf 12282405043) (lf 48934106603593) (lf 16846250171)) (node (lf 10478020865789331144716) (lf 68723570810909) (lf 140202699612375) (lf 3424537)) (node (lf 12013838499) (lf 106115691421873) (lf 15638257893) (lf 3227987))) (node (node (node (lf 24740957888517) (lf 131954281152576) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 123709085556937) (lf 974931)) (node (lf 6641530511650192507012) (lf 1387141674136010772) (lf 123709622493385) (lf 1148555359906676926)) (node (lf 6375858207) (lf 103915996946589) (lf 6913024035) (lf 3359011)) (node (lf 12148056227) (lf 125907840344261) (lf 16040943787) (lf 3244383))) (node (node (lf 1140957193) (lf 35737416622125) (lf 12470404365078758055954) (lf 1859795)) (node (lf 118208171532435) (lf 12953493657) (lf 15101288661) (lf 3195139)) (node (lf 53330676293663) (lf 69823350956079) (lf 130307497681093) (lf 3359031)) (node (lf 56628540137507) (lf 15436792007) (lf 68726792233005) (lf 3408231)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 58827831894059) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (lf 12013707411) (lf 16174817457) (lf 103367511432038939215151126) (lf 8389615707)) (node (lf 102815008792731) (lf 68723570860085) (lf 1826911) (lf 3162383)) (node (lf 123705863905425) (lf 140200551866543) (lf 8781695141208057757862) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416781) (lf 1712333) (lf 1144045712696983726)) (node (lf 46732801187861) (lf 12550856883) (lf 48934106505241) (lf 16980484285)) (node (lf 103914386186389) (lf 139101174472891) (lf 1843297) (lf 3162395)) (node (lf 12013887651) (lf 1613893) (lf 132506789388489) (lf 3391829))) (node (node (node (lf 112709673787525) (lf 1736788) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 132505178579089) (lf 1007667)) (node (lf 47830433718291) (lf 34638307680295) (lf 1008925627905638552) (lf 8523849825)) (node (lf 14966595743) (lf 7084401006900703232156) (lf 15772475619) (lf 3309867)) (node (lf 125906229436579) (lf 125907571875973) (lf 62129722712109) (lf 3375457))) (node (node (lf 5435957257) (lf 62125695672337) (lf 14698602707) (lf 2023543)) (node (lf 963857191877664914) (lf 1531963) (lf 14698586269) (lf 3293443)) (node (lf 35736342732817) (lf 69823216705591) (lf 8707908163813707907236) (lf 3522871)) (node (lf 12282355879) (lf 57729259986953) (lf 132507057873069) (lf 3178857)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3416479) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 745549) (lf 69826572574823)) (node (lf 1220629) (lf 3691421747) (lf 9076798002144061571270) (lf 8255135803)) (node (lf 120409073901723) (lf 35738221977645) (lf 12913153249393756520478) (lf 3293455)) (node (lf 8264866511433774596240) (lf 7084410014100092207262) (lf 1908841) (lf 3490121))) (node (node (node (lf 13490004101) (lf 131952938975276) (lf 13490004101) (lf 13490004101)) (lf 103915728511147) (lf 13758931085) (lf 132507192107185)) (node (lf 99516339626131) (lf 12550824083) (lf 53332287234073) (lf 115457101795695841518534718)) (node (lf 12684861581) (lf 103916399599773) (lf 123710025113761) (lf 3326235)) (node (lf 29140078338083) (lf 55531042054213) (lf 1925227) (lf 3539285))) (node (node (node (lf 918828892453707908) (lf 1884262) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 132506252353681) (lf 13651140118577370775602)) (node (lf 47832446984211) (lf 11437512780695877238806) (lf 6376087579) (lf 8523620417)) (node (lf 12819095703) (lf 1564735) (lf 1876069) (lf 3211569)) (node (lf 12148056197) (lf 1026932878649892996) (lf 68727060930661) (lf 3514795))) (node (node (lf 14026940557) (lf 106114751783085) (lf 1744981) (lf 7986798679)) (node (lf 10330573015638421454868) (lf 7010609527555859234970) (lf 15101239453) (lf 3424517)) (node (lf 53330676293657) (lf 106115691405495) (lf 1892455) (lf 3277119)) (node (lf 1035927981531652258) (lf 99135754527523827993837576) (lf 139104396091621) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 1908901) (lf 128107132035271) (lf 132507057627309)) (node (lf 14027202705) (lf 12953460909) (lf 1531270608053633044) (lf 17114783927)) (node (lf 1269787) (lf 9224227823600260169882) (lf 14295867549) (lf 3522821)) (node (lf 123705863954589) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 15705260236) (lf 132507192090799)) (node (lf 15944596496389) (lf 3691405347) (lf 9076798001593970114710) (lf 17114816747)) (node (lf 85835946946058649289785356) (lf 68723839311901) (lf 140202833862871) (lf 3277079)) (node (lf 6644129827) (lf 4362592289) (lf 1621357445551784008) (lf 3293515))) (node (node (node (lf 1155085) (lf 1490998) (lf 1155085) (lf 1155085)) (lf 8707655931444491223180) (lf 62127843418185) (lf 1085497268139327664)) (node (lf 99516339626117) (lf 1387141674136125460) (lf 123709622509769) (lf 1148555360443678942)) (node (lf 6375596059) (lf 106115557073053) (lf 6913040483) (lf 3522845)) (node (lf 55528357404677) (lf 11953868503918762827780) (lf 16846266603) (lf 3539287))) (node (node (lf 1433759) (lf 16040452263) (lf 5704933395) (lf 2056419)) (node (lf 118207768879251) (lf 1581239) (lf 1794203) (lf 1729451533659799616)) (node (lf 18144022470681) (lf 35738356211759) (lf 13134550210374361710628) (lf 3473717)) (node (lf 125905692565637) (lf 127008023060679) (lf 68726792429645) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (lf 32438747504683) (lf 128107668971721) (lf 139104127393965)) (node (lf 82814444134824463330082835) (lf 132504104607917) (lf 972894631594852500) (lf 2056315)) (node (lf 10404224882845128286226) (lf 68723839311931) (lf 1008926177527169180) (lf 3178765)) (node (lf 106113677893777) (lf 105015911309487) (lf 135805726941383) (lf 3227973))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 26941055131661) (lf 7315496973) (lf 140203773485287)) (node (lf 46730922074117) (lf 12550840499) (lf 48934106603545) (lf 16846119099)) (node (lf 10478020867438799912972) (lf 68723570745373) (lf 140202699579551) (lf 3473689)) (node (lf 15235063971) (lf 12953575601) (lf 132506789404873) (lf 3277139))) (node (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (lf 1433647) (lf 132505178579145) (lf 974899)) (node (lf 7822230218758660702340) (lf 99517816152213) (lf 123709622493337) (lf 1148553160883421374)) (node (lf 86441664369572614550798358) (lf 139100905971885) (lf 15504023779) (lf 3211559)) (node (lf 15369281699) (lf 112713432342661) (lf 9224444023324234498218) (lf 3277151))) (node (node (lf 3288473613) (lf 62126769446959) (lf 14430150867) (lf 1859763)) (node (lf 118209782145171) (lf 1482905) (lf 16980386011) (lf 3227907)) (node (lf 18143888220177) (lf 69823350956063) (lf 130307497435301) (lf 3408183)) (node (lf 56628540203047) (lf 1646665) (lf 110016382146554406048989228) (lf 3457383)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 9298226494919463764140)) (node (lf 10403111059) (lf 16174686353) (lf 103367511405016791359471638) (lf 8389615675)) (node (lf 102814874558611) (lf 33539064438813) (lf 53332690034775) (lf 3211535)) (node (lf 123708011454617) (lf 140200551866527) (lf 9076843046387410583718) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 1277980) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307651620) (lf 15906513101) (lf 1974385)) (node (lf 46732801122309) (lf 12282388643) (lf 53332287332425) (lf 139105000063164)) (node (lf 10537361557) (lf 103916399665325) (lf 12986944728738332016672) (lf 3195163)) (node (lf 15235113123) (lf 46734412161093) (lf 16175145189) (lf 3424597))) (node (node (node (lf 95118293082253) (lf 1753174) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 132506252353737) (lf 811091)) (node (lf 30238650343447) (lf 34638307581975) (lf 977398781112287384) (lf 8523849793)) (node (lf 10671579287) (lf 9298023808194401697948) (lf 15504007331) (lf 3440941)) (node (lf 12148121765) (lf 125908377247941) (lf 68726792478821) (lf 3408225))) (node (node (lf 3288604689) (lf 62126769446929) (lf 14430134419) (lf 8523800679)) (node (lf 963870386419859607) (lf 94905178124558541550665770) (lf 16980336797) (lf 3326211)) (node (lf 53330676293661) (lf 69823216672815) (lf 1044961022799544484) (lf 3359035)) (node (lf 15503581351) (lf 57729259970569) (lf 139104127639781) (lf 3359083)))) (node (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 181426532859980) (lf 69826438324327)) (node (lf 15944596496403) (lf 3959857203) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 120409073868947) (lf 35738221977629) (lf 12913288357932669026334) (lf 3326223)) (node (lf 8265006124671624773784) (lf 9371810785588483047582) (lf 62129454243941) (lf 3162443))) (node (node (node (lf 10268844169) (lf 1409068) (lf 10268844169) (lf 10268844169)) (lf 103915728511141) (lf 1941709) (lf 1085498367919587536)) (node (lf 117108525670547) (lf 6863008549520194945170) (lf 12691792317210438467608) (lf 140204578824383)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 15101272273) (lf 3375389)) (node (lf 55528357404707) (lf 46734143692805) (lf 7315742763) (lf 3359063))) (node (node (node (lf 253969) (lf 1966192) (lf 253969) (lf 253969)) (lf 11745452199) (lf 1008921229187940496) (lf 2056439)) (node (lf 47832447049751) (lf 12819292311) (lf 6107586587) (lf 8389533793)) (node (lf 14966579351) (lf 35738356244535) (lf 57731139264581) (lf 3244337)) (node (lf 15369412773) (lf 1026937276964839556) (lf 62129722662989) (lf 3539297))) (node (node (lf 10805715081) (lf 132503030849709) (lf 46734814781461) (lf 7986798647)) (node (lf 10330573011789929414664) (lf 9224227824150620029098) (lf 16980385997) (lf 3449251)) (node (lf 53330676293649) (lf 106115691405487) (lf 57731273482279) (lf 3350935)) (node (lf 1450151) (lf 99135754527527676485877768) (lf 132507057823949) (lf 3211631))))) (node (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 1450121) (lf 128107668906183) (lf 139104127590605)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 1531272257522401300) (lf 16577781975)) (node (lf 32437673631771) (lf 1548349) (lf 16980287645) (lf 3547567)) (node (lf 123705863954585) (lf 140200686117047) (lf 108203214755541699262988326) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 1053944579064422562) (lf 1679437) (lf 140203907735783)) (node (lf 29139004497941) (lf 3691405331) (lf 1777753) (lf 17114816731)) (node (lf 10478020867438799962132) (lf 33538661785629) (lf 123710025162911) (lf 3375385)) (node (lf 87650737709102135901454371) (lf 11806208975238779502624) (lf 132506789404901) (lf 3342667))) (node (node (node (lf 24740152582149) (lf 1523770) (lf 24740152582149) (lf 24740152582149)) (lf 8707709976289488486540) (lf 62128917192777) (lf 1007735)) (node (lf 117108525670533) (lf 1387137825643986964) (lf 123709622509721) (lf 1148555360443678910)) (node (lf 4228112407) (lf 139101174472877) (lf 7181475939) (lf 3490079)) (node (lf 55528894275589) (lf 11953940561512800755716) (lf 15906726059) (lf 3342681))) (node (node (lf 11678236816) (lf 16040583343) (lf 6107619411) (lf 2056403)) (node (lf 118208171548823) (lf 1499289) (lf 14967070875) (lf 3162371)) (node (lf 35736342749213) (lf 35738356211743) (lf 13134568224772871192612) (lf 3506485)) (node (lf 1368103) (lf 14362935495) (lf 68726792429613) (lf 3539301)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (lf 32438613270563) (lf 8560262142083443769540) (lf 9298240007368016167116)) (node (lf 10134659219) (lf 132503030833297) (lf 1761367) (lf 8523849851)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 1135030266031079580) (lf 3195149)) (node (lf 123705863938193) (lf 105015911309471) (lf 9076870068535266394310) (lf 3211591))) (node (node (node (lf 13745036271621) (lf 116558433779736) (lf 13745036271621) (lf 13745036271621)) (lf 59926403964965) (lf 12249124497688531337228) (lf 140203773452463)) (node (lf 46732801155093) (lf 12148170915) (lf 53332287348809) (lf 2072701)) (node (lf 88521223397517) (lf 106115557187757) (lf 1008928926708973726) (lf 3490073)) (node (lf 11476983971) (lf 12953575585) (lf 16175145191) (lf 3342675))) (node (node (node (lf 9887797121270329483268) (lf 138551351017536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719403) (lf 114912724066449) (lf 1007715)) (node (lf 1237015) (lf 846776247694688404) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 10805829783) (lf 139100905971869) (lf 15772459235) (lf 3227943)) (node (lf 99517413499043) (lf 125908377215173) (lf 1941613) (lf 3318163))) (node (node (lf 2214731785) (lf 35737416605713) (lf 14698586323) (lf 1728691)) (node (lf 118209782210711) (lf 1581209) (lf 15101288605) (lf 3252619)) (node (lf 35736342732825) (lf 34638576148527) (lf 1062977070778040516) (lf 3473719)) (node (lf 1324114368627269666) (lf 40136939708425) (lf 132507057873125) (lf 3506535)))) (node (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (lf 102816082665643) (lf 8560262142083443769480) (lf 1957999)) (node (lf 12013723795) (lf 132504104607889) (lf 103367511432038939215052822) (lf 8523833403)) (node (lf 120409073885339) (lf 68723570860077) (lf 53332690001951) (lf 3244303)) (node (lf 123708011454609) (lf 140200551833775) (lf 9076870068535266164902) (lf 3408201))) (node (node (node (lf 1188989885118226436) (lf 138548935098396) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 90673421238059478307602444) (lf 1679557) (lf 132507192107241)) (node (lf 86321931657363) (lf 12282388627) (lf 53332287332377) (lf 2089087)) (node (lf 12684894365) (lf 103916399665309) (lf 15101321433) (lf 3244315)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 15638241481) (lf 3473749))) (node (node (node (lf 95118293049477) (lf 1835104) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 123709085524113) (lf 811059)) (node (lf 47830836387863) (lf 11437512784544503578662) (lf 1008925627771322520) (lf 8523751521)) (node (lf 12819095707) (lf 9298023808194401632412) (lf 15772442787) (lf 3457325)) (node (lf 11611185285) (lf 125908377182341) (lf 59930565189677) (lf 3440993))) (node (node (lf 5436088337) (lf 11216124826914795126800) (lf 14698569875) (lf 8523800663)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 15101239501) (lf 3350935)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 1062975421309026468) (lf 3391803)) (node (lf 15503646887) (lf 99135754527527676485877828) (lf 130307900350637) (lf 3441003)))) (node (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 102816082649251) (lf 1794253) (lf 13503584177088541573166)) (node (lf 29138736029715) (lf 3557187619) (lf 9076798002144061571222) (lf 16980599019)) (node (lf 981871590655615122) (lf 68723839311925) (lf 12913288357382577635358) (lf 3358995)) (node (lf 8265006124671490523280) (lf 9371806279240076607646) (lf 57731273498697) (lf 3195211))) (node (node (node (lf 13490069641) (lf 116560312827956) (lf 13490069641) (lf 13490069641)) (lf 130303739076749) (lf 1679501) (lf 1085498367919587504)) (node (lf 86321931657349) (lf 1482805) (lf 123709622509781) (lf 140204310388927)) (node (lf 1302559) (lf 139100906021021) (lf 15101206689) (lf 3391773)) (node (lf 55528894275619) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3408215))) (node (node (node (lf 148437157003280) (lf 2064508) (lf 148437157003280) (lf 148437157003280)) (lf 12819226795) (lf 1728595) (lf 2023651)) (node (lf 10256632915856673923090) (lf 105015642841239) (lf 1827035) (lf 8389533761)) (node (lf 14966841503) (lf 35738356244527) (lf 59930162520101) (lf 3375413)) (node (lf 15369281669) (lf 1630279) (lf 62129722662957) (lf 3375461))) (node (node (lf 14026940553) (lf 12953460911) (lf 1531272257522516036) (lf 7986667575)) (node (lf 10330573015638421454856) (lf 9224227824150620029082) (lf 15101173917) (lf 3482023)) (node (lf 87046201075363972919820304) (lf 106115691405471) (lf 57731273252903) (lf 3375425)) (node (lf 1908903) (lf 99135754527527676485861384) (lf 132507057823917) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c39746ff87a615d237ec7630eca1bf437f881d0fca1ac4327856292770cf410e8248924315342d58920914f061c45349398d6a10dc0864937815e0b2a3dec8270f7924d6159837b05fd24ce19482c281230244272811e86f3017c1bc877b8e321ffc3bd493182a60204033492f8a9a0f3c2d48574925b077c1eb85749257149436249298d3a153431685f50b221b1c2e6857103e207d41c081d90445249e31185f10c79249631085530b1d248e2908473093524860e68570923f0a04033491d8bde246e2a7856e9233030c24649178cca1b1a425c69d10950a5e2dc864485070a5c1418066922b1164033479d8102096c03346e98dd21e7420e491385b20b5c06d81ed122307ac442490d902a1baa0cfc3e511f619ac2ca419d833a01840cf4909815e12e41628659090523fe34b82f491e7220c16148e98c560a0432148db903a1ed640887b4918b19e41b982d8871f0e340338113071e0bfa1c6c217071923061e7856e90c7129c243402f87ca1292000c02f000220c23dcc5510ae11e7e3cf841c8e870a8c1ae82f6871b0e3417e47038e061d0a3b0c30911fd1be61c9839500cd0b0629286830d9109e632884848303199c24f416184360c0a09cc35b06d20bfc35186a910c504ce2dc890081830df4474403184f2019a000c2ed000100463418854800300c4428800d005a003c00a8011002601a403780710002232c067884105ce211414d813905821d8437c8781074e04cc060818b10ae1b84283885e82730c1c18f83090636217c423883d0d4604e443088c100ce044c1ca890c82731b6c36c885710ba16e446d413390a62104173884505360b1c3b387030f7223141ad835d06d2211c430813300ce044c0c0810302c202dc294800b10ae24543aa413385ce21141ae884706d22184354835b10a6210414d82c70ece1c0c3dc88c5024204cc081818b10ae1b8c42e85b9026204e2099c0b700160ae410f82fd02660c12460c21707260c0417e811512110006000806f0026004400788351082230418e88ca9183210441a81250e821bf43b182ca8183133c0608102800300bc41882ed00011d56370885e821b1a7c3508424800300bc00088f281bf0e241c58066800300c4000885080bb22a42414001805e20c400980150eaa166c2d885b710b6216442085450aca1f9437f8765118200bc02e80130022000416582c706120a6c06f810c8eab230408280cf00e201bc03480130022003c016800d1226245c26788351082030408182e70316211442b829b0dc20b1c42f87610ec61be437e87810eaa244248bc91311820414067807100de01a40098011002a003c016800d02730b9c466883510a6211414d82c70ec21d8c3b386f90dfa1c0c3c087550f722314488885f0dc20c7c36a8857074e21840c5835b06ba040c4238139016e1aa448482fe9223245c00580b70206062c0c0885700ce1b6c14088610c5618fc2e78603122220f248bc915074e0c1c18d8309107a211c14486030392086c121491586b60d7442386a3067e0ae417f4913918220d442e86e30dbe215c280885e92230c6c11b490f91520b22486c2ff12170aec484c2b90015241e2a6856e920b18242b8473f90361cfa460c02f118220c2481c5fb0ae1240614486030c8923d62a7887291b7180c14488da9097189c36340df9096037a460c00f0022004c03788cd11ea0c7446047918ffe1e4247fc35d074d23f6354830491f70f9434384a0918b129c46e88c491f31b8c42b48f78f6a20443a048f5805e23ce465883091e3197417f481f9006207a477c3cf0ae923b614d82c691d7220c2b248e986fe019a473c7e510061eda472c6dd10bd238e12c815100cd1d1638387448eaf200c3ab427f84fe019a3f0c81b0fc1230646082ca91c3180c35a48df865604b2464c66b0aa2232424648dd88c2120a46dc4550c89236629288d78d06127a46ac32b0d61212e3908735902a1cd241cc839050a0a24425483990720a4c41d48d38c121ad2468c8650f01233e22a8416919b0bb442048cb85de2132464c0b900151f8e40887e2918f0a4c31f48c589922152461c2930c8523063b186fd0e8204b245fc0fb0ed71dac4138726917b017c20e8715117720543cf48b98d3a1ad23ecc7db0fb122de23684a08ee71c1c3b94825904e209245ac155012a03c2459c46d093d1da63838768916311b424d48af81fa22b63b088ab90361ca2454c8930ecd229e0c98066900b201432d48a580be00dc38988130e11032606482ce8e3b015412546f780be1bdc38e48a383860b0a450c1af03f5227e0f38208913b06240cb80669137173c35848998bfe078c2b8487790ee120244bc29d0d620b1444ac8691039224e38187b891230a74162488f8496091c0d482269033206c40c488d88ee19c23f4c8270fd1222e3bf8889904e1daa0d6c1ad0ab1221e09681270096042408388858006017c37588150e291c460968127009e042438886ef80061bb637786ec91071d94440c8030fc921fe14d82c48f0b1c1c3c2487d89e221ee281842490f30e1c1c8835290ef1e0443ac81b0f6521ce276887189fa1092437c06100c60e6a436c003083a1bb440787a090d70d0c35a48698dfa1d8a433c45b052a190a37ac0030dee1bd203fc07f0411219640d87608eb30a2431f418f80be09dc38988130eb106160c7818500cd) (ReplayFast.packedGroup 6 0x6bc112491f852a247a515c29b06d20b62484c86510ea2422514c05d058d289e22a8418944b1ea43b74a2388ce11a44364a21856a0adc00542a5854a0a9c3754a1f879e286c2ba4a1d8d560e4434289c0943719ac2464a198c2e160a50bc2f70112285617a82f70b7a043c39d87a694271eac3b84a1181da11d447d48dd895a2372158c2b1055e002a507c10702ca049a506c4b70901282e1b8836f0e0111de23b82b10ce122662a688988e3b0a2c38e4a0988ca120a503c027001527de15180d513ed1fee31186a50d8917b62f6841d0ff528160a182f6940715342d48570940311cc33849ff806a0402017c687005d05de0bb870093fb15442bb49fb8b660f624fcc2a9100927de1b882d893eb183421249f38c0e10924f8c29d0f3127be1ad86c6885310a424349ed8dd61d324f5c0af12d924362308465121a038a4dac9b502fd27a6231848093230f2c4c849e7808a021a4f2c3cb0b5215ba4f1c7a90ec927863f0879693bf1f9c2b249dd819e03f24edc7bd0e4d276625b80a90901275e1dd856493ab118425b89788a9715142c341a7841e152c0d349d1895a267a046c46501a202324c9c83b0c0210924b3c4650901031610782f48177031405d800a8f3302bc162472d8f321cb2494c49f08e6109247ec0030ea60852478c20d1109209e1de8486903715d42b8843907b1205633c82d690271a04316858e9023116c322480f86761c72406c62d0aa6173239bc21b0e6e1092405c29b0f9e0b14404c8650ed9201e24e849f0d0e0fa2401c54f0ce11fe6159839111f90a7e14f82a10ddd1ebe35687af05fd1fde15983910d520bf23fac54710091fb633188f08b2f139435685970fb70ae418147cf85360b623e1c29b05ad165e356800b0f5e0aec18145938b26197c2cb47af823a002a3d6c67d12cd1e7e2d58928871f0cec1c7477d8cfe264a39dc77d0e7510763e7841c80bf1f3c02f40038f9e000a235c80f08d51d3e407874e8e47203c391478b902a1e7a375c8150dd51e1e40a878a8e1f2054387470590261c12399c8130e65006e3c3801a8e9720443a546fb90221bea3a3c81b0e8d1dde40d8776829b1f6c0a646f38fb61bca3d5c7db0f851e6e3ed879a885f200c21747a990061fb23ccc8030f311c6e413871a834f209c0d3408d904e023232dc80b0cb51e96406865a8e97202432d4747900e196a2dfc7f70b7d1c7e3fc85be8e371fd42df446b8f5611aa38bc7af08d51c4e3d6846a885f1ea4217441d8f4a10720d3c74b034d05363a3814c811b1c7c046405f8e36017a382c71300bd1c0638b805e80371c1400d46fb8df6006a379c7010035000e379800292cf0ed44b349138cf6244a443c315110d24a63408928871f0acc1c74993895a27420cfc687033d262e34089928ae716ac2b9493b8bf224ea1c6c2b30719231615188c491430974450413584c2262a048c1350121274e34383e50b1d274623080d9092525a61f289688e331c6402f490d8006243439048bb8a36107445d87c88dd71bac00146cf8a261b3a3bac8270ee9238e04088e280630a1c01849cf8cca16424e6c6570ac52016413880484fb0a3c13e80669397086c17e47378d560bf2376c10f00061bb439b49c989c6137c36449c792b60b124e2c43d087e091a4e1c2b30d56087417e49c18c461b1a4dfc433087a19024dec5ff0af106c60d88670937716d432249b9904e082c3ba82f4936f189c31f49b580be1c4c4098748922f17fc0ec85788fff18b436344a381ce149c24ec49d0cc2128a3bdc68707ca128a1bbc3770ef6017a38cc7ff0e310c06313891712fd0bee180866905f526ce0dc82089363138c27282fe935f0cbc1c083b0935b16b431386429357058c1d84511824214424d4c32b134f02cc4bd49a5807e021a4d1c6230be619020c0c6830a4a13140c086c888fb195423e85649343039424f457383b215342b9499f88c212024cec6430c8a10f4398c5c108491bf627084df09350e1621b8433081d0e0e1c2838300cd0a4639886fd058509fe148827e8d9b0e5c1cc80668d971b3432e86ca931b26342b3499b8b6a26662f789978a9e15c24cac4610929264e0fa862f0b2126462d9856e931f1934325897a931b0ecc20c498b8b9608924c4c1df0ae1261e0e4821b0481261610d81b693070a7418982c88dcf204c37380028f1b203c3c6498181b203f24bfc6810c4e163a4bec29b014e25da4bdc2c512f322a424047a78f4e10724bbc2c5115a03e24bac4b7015e25c24b9c2ad066a0b3a4b8c10112df22b4162496d853a0c24162496b85360b6a398c6530cae1ac4398856292d3010420a49678b420ef44b285870b0607ac30c886c92cb15242a5886c91170d7415183a71116207a4b1c6510901258614d893292bf0354068888491230c4c44849538776254a4aec2c712b7196424048db8d62236c240481f81b219fc16c47e587c2161a13dc28b04f6019a398c81f0fc91cae408872a8e0f1c1c39847158e2a017a4acc8ad0201255e2a2858292ab169c2b848ab8c0e199421b856e8f431e8420e47b391561eca4a9c5450ac1254605784808ad30eec2d18568929f02cc4a4494d8d3a21824a5c5df0ac5252625a8942928f144c29a4945877623724a1c3bb090d25060ec8570927f0ecc243493d8b5615c23d1c0af09051d8e14986448de3107437887a28e5f)) (q (ReplayFast.packedGroup 6 0x1d9c44987a3157e0ecc42c85ab0a9a241c338847313e52c7618e8b1b8a0220d2585c1f70b62131450883e5124616542a98555084a2c2c0054b1990a613e458bc8570cf221141728b158db62132589c0a715f92c4632584b912a12c3e54385ad07ca22c41c284df08492c3627e84ed084a1a7c5644b0b879a112c2074b098972214257fcaff10a52c1e39180e2960b14142798424960703b41c7800b03ae203a580c31f063a2bfe42f8afd8a0e20d257dc3330d692be604f80ab0de92bde06c8a4889230f842484af583ba240a579c66709492bc60ea8972902b0a8c40a4a6b8d0629aa445c16f111523ce4798562952f0c6c14d88ad956a070c4794737828e03ea0dbc8ad01f5058619d821b02c206dc15c8af102260c0c21e8a968caf195c32482d6849302bc41841b78676086c0b081c9049105860038161067601640db8736930b07c44c24af18062261a3edc2470482173c0dc85628aaf216442e85db10bd0e762fb8af0847f0a6c40f41b78436001c0b0833b0572016402a842501821be42ab87db0d56055c1c7839d036e099c11f85cc95e3182c2124aef887a1ad240ac3731029259e45682ca82c30cec08b86ad12160582050c0a112cd10d632184350c7d2bb61f484a495d7097c1204ae98bde188c3204ae785260ec2572c26105f5270635289c092bb21d44ae49fb8aee15c421b89fa93070ca42f381c313051f6e35587da93071a544c18ae3912a1ac2570c2050c7d2b7e356811705fd268623a89a08e4b1c6439280e28ed71dac16c4add86b60d743648adb8d52211a4c2c2b90aaa07244c24a2b8cf228aa56cc0b308c212a44bd4ad78cd615ba56aca1b0add05e601a8178811b02840464aad8d022ab2569c0a913a105e625d81788fdf12cc3f74a29816a28a248cc67b123125062d3894094b3001c52c4a5b800e296a530c31d14c11cde15c873694cb12ac53243018d020c020d3c2a9034d0236153808c823b1ab408e49538b3e254a495c683125525562a6895493cb15344f249918bfa264238ec3450e39264e5688992950f16b45434a898bf62a22568c5f913e92036352880c9027154c4094a978d562a5a40dc65d0cbe097c13385cc8f4b197c2fd893f0add1dce40f87730f49112632f881a82f311240bc83fd0e5b1cb407f4acf843a0c0a565c30915952b361e7848c95970d744054ac98bf21ad251ec0d9096228f2563c3bf038e15924b7c4b312dd2b1622d854101022672553c85308da21523d7c5450b3e158a08ec11d0576002400284230f5e2a9c1814ac38b420f8448cc7bd0fd2246424a4ac18cbe15c2063c0c700152afe0578abd8776120a203c4a5080e127a55dc5b70add2ae61e7891b8b6e246a51dc5ab14752ade34f85f50d691f763b487dc8cdf19bc24d4ab58386177c5524ab381522522558c55503e216422a5c59f0a951c6e108871a93af167c2a289d68fcb167c2a287e48cb70edc1df886c8c3312543d5865a8b7f186410885be955f118405488da8fdf19f41f080d90fde160a556c97f0c4e0f9c24c86c487b7123421b83da9557172c18240f383761bba04ac09501e52aa635182ad06720bfa21cc43907b92a9e12f8224954b15142ce8562954721d44e847398e321ce445e810f0d320bda0aac3390686211c1b1884c81e705540794aa1815600cc08042138f42084c3804a9f8a461a9c364402180420f72417c0b3014e20ba427c32b063a213a54ec1df1537073400549f38bea27ca54cc6010be2109254bc6ad084906de12f8263036d2806353868314012a5618a82f681930d2c0644a9389062a4632a8560951f130c45b462f8d0218bc1c486c6951b1494341849a90971a04425475b8dd61d6a545c1bf0ddd2a262d389069133169c44c4a81831a2a02543c6210aa6274a542c6210aa61642541c35b13552a060c1806694ff115432149418a9a17fc4a04915935a29dc48a4a7d8be2293253dc5f10d6929e635086b494ef189c34086c502be1b1a53ac4410c8529ce2dc864294e316e44ce4a6f807e104a536c29b058522be25680d9053602bc4578798944b057407847c591121fa416d8587019e0f7c25047c18cfa036425983e10f82125432c865505b628942c347c18cfa1f143e087730f520b6c32b858694d7149424d849d0cce11d4078815b0d9129a616d8a678cb21252532c67d01b20f844ca4a63814202b437549e18ac227841fb45158a2e145445e4a198a262862530c0a702de25664ac82ca939b27341614a5f879e15e252ec7690585296e0eb8057049609042e3822692af167433a861b12ad1fbe3f7849694b315442ba85710c0e0f6245fc8bf0f9d023e04780f094af118424849198caa160a1e8c3d11231295632a856694a7191431e825b0c65294621b802b07b125be4b780fa949f22a44a44a4d8d3e1ad2525c7ab0ecd2926057880a948f118425583bb0ac2239e473847e948b070c1654a4381b22906054816f09021ecc07d4a3f900a1d7a4edc49313b603ea51ec17101f524e62fd86b5127219942b747ef8f561fba50cca190d8928ee2a68594920716d44814a39899e123251bc74b103928d625b829b015e25ea519c8a9058928c613182650d8d06be12e81ae803302ac51481010e52219443a82c700321e8a517c1c7058d28a600980151451272e15c89ca945b0aec08a82fe9427207c509877c835f) (q (ReplayFast.packedGroup 6 0x13dc2758b3110b9204e3d1885f018e216c33e8845109a025433a8861136e149436f885d0b6a203e36588670d991e8e04a82870c96193427c84fd10a602bc3cc876711262ca42fa854f1622121442883b31575031e0638b028c5f13145a2444f8dbe217a063cb51089e0a1c426885f1026214c32687990ece224c0fb80950c9619cc0638b0b10a212e442787a310b20ecc2d5854d0c5e15d42c886690d7a279c54e40c78c9a1e643b38893012a19cc06385b10dbe21744078627139d204e42f8813012a28340fb86730dbe217431389cf1255204e0fb885f10260f9c4d78a0d8b5e263a4d7c85f0b26189c4c7c6df10b9204e04a8813130b1a943538b4890271b7c407c5b110ba189c22a8a7710ce23a4033471d8c5a1092317c5ab0a9a15d40ef8a9d14422d3a227c095050e19cc22784f91616214c42880af0972263a227c28710aa113c42980af095a263a063c64b0ce621441f3884f1476216205ec0bd018d113e27c8094850f0a1c426838f863e217a143c095163a213204ac09510b619f44228287056b0b944264287812a216c33e884516a20ad442980af10ae12dc59d86e1131e217c183831d06360c2441a883d108e0e4415989c302c20e3c51682ff050e002c08b81d7084a18344074095856a214c0578857096e263c04a8b51056a214c0578857096e2cec325864d060e113c42f8b43141a0c4c19488350f76211c41e8769070226145168285058e002c0dc80570482085c54089ae889f19cc5a882b510a602bc42b84b71676025417288450cfe21541838b3910b2192c324864d089e214442783bb0f761edc3da876911021f5c16381b9038620f4142862f0702037c4238311106a1c742e786030ac2168c42e462f90961b241d8885d0a26058c2238534889f18bc2d883e51026113c3648381108e0c445adc9f51069113e296852b00ce109401f844f086e104a04acb5110ae0ad4429884d012a2c0e15f80f705e127d627a850908490256370885f1672216405784b7167603dc325864d0ce602543cc87671126213c42886e310ba212c53b891f072e245204ac1f7060e0c7418d8309012a20d441e884707220acc4e18985071e2d6417f82871606045c4fa4b39815e12dc59d864b0c9a16ac2a6898b16b6213459c885f168620d44bd8a8116bf0c4c1948847107a0a144d74b5b896e192c32686e110be16a43cc876711261e8c1d98a8916af1b8c42e487b8bea15da15ac87b056a2c3e42d867d16b526de42a867b10b521ee5af82b516a2215c4db887b05ca0afc3398b61052616bc3138435161e2d5c2d78627052610d423686c70d8a0e0429584250aa62a143388aad03e20af4002809307b52d8645c885e936f21ec42f85ab136e1a943538b3f084a241c2fe88b8936f19cc2d5887b10be1b7442e82930c4e26dc21a86c50bde14ac212494b860e0cac1898329106a211c41e86a90702261451682850016075c02b8241043a2c1245cc6dd10b921ee32686730d3a141c41a80a702e221ec42884bb16c2216445c82c50ece1d943ec88811296217414985af0c4e26dc362852b1531252e34e8649088e168c5b2862d165e0d1c41e81c312952d9634e8673128e1b1245cc69d0a0e20d41838327165e22e45b1c5f910792d863cf887c96bf0ad45aec8550cfe2d6e172884496b30e4415982e0856b213442b86e105692d5e35286a708492c4e59f8574961f130458749e781da0b8215ac47b056a029c57f42b590ae217c5a8869d16b2216c33d885508f621345538b5711f22174339867d108a2c9415a885109760fa414a817b01ee193416289710ece00b439787030fb203ec06784a50a262bfc2838535025a067422089e6856b0a54324864d056a13042dc803f08b2216458986450832240416285cf076620f43b281c31102159a5accb5110be1a743398b5510ba16bc313884b14ee1b1448f863f153214ac42a867f108a07dc1cb8593122a0f9a5abc31d15fd21ee23684c107ca16c424d88130a5621ea5aac85716a71b8c4264095860e0c24423839105660bfc04a82e096a319d44304b4f88ea19c25a6c9dd09492d2e25f852511ae0b041c3838b01e2025c2758803169313dc2124b438c9619345a14b47898a15025a2c3e514d52d0e195897a968311043204b3f87aa109259ec49d10a92cee325864d0d3a1aa442f8847062625ea59cc98f060e22e446989f3107a13d41938834966f15443384b3587aa182c2bc4b338a0613c4598c62308492cbe57784f108492cb6313892a9657214c339885b07d219ec42a8aa70a4a12fc24d4b2989da1092593c6270b5a18f2503c33f108d16a6183831d06360c2441a883d108e142427a8609084a08743fb880d108a19f442d42b78d520acc33842b58ce611b426083cf0b52123428184f110b610944f9867d0a9e200c4228577056a0adc50345a98b52153446084f113e52c9636686c90d8e14b4591c62b00cd2afe34e86c4944b189c2c8484f89722afa41bca25093520ce4278837063e20ca590c9b108492c7e368885c96331b4c42f4b178db6215a33ac67510be19e442282e50daa2132586c6d510bd19de586883c8ceb2c64339867510b619dc42a8679108a2c5c5858851097202bc172884d163e211c184898e963f19e442282e5109a2c64339867510b619dc42a8b171616214425c864b0c9a0acc3518b1d0f32) (ReplayFast.packedGroup 6 0xa841624b7f81de019a5bec16f015203ea5bdc4ff08492de6301889c928b12ac43f88a912892dde21b80208ab3170c2ac4749821e1ccc3a44b7585361e620bbc4ab128905a60b4817696e70bd45b8c1a303dd2dbe27784ff14bb2974355842496db190c32285f10c65277e36c885c8037012c0e280330036277a516ca2d03952dae0ee8028845f0eec2a287770fc208bc17a4a4d89fa13b42128a9914992a465488484845f254c117856496d3216c1f6859b0b3e168442c885d0bf6078447a898907b210842288a5283c316d42fd88f50add073e0f081cf00152d9e3468697108e0ce435a8b6589da2a62467c5b9119d240e23084ab092100a647a8902803b00740148a268f73074c3dc4b618546211a5afc02507b102ee05d883496a320f45a8883496bb17fc3224b5588ea03b424f4b5182c202ea5a7c5b90c792d2e2da8858968b1cfc3944b43938a10fc4df8261111d2cee01682089673119440241db83b62a22598c3c1090d2cae0fd820892bb21944ae4a178542285a58ac1b9120528ce06188c89413028c5198a08962323ac5364b0f9616218243dc54f10f52c2e58a8856960716ac2ba47178dea1c5a580c7e30f6a295423f41a1834207ba556c3e90939017605a83c300ba2ab2571c0b507862ab4562c8a9090d285e0518a16955b02d45174a09814628224d9c26913652a060ec8ac082af0bf40ab8302810b021431f4a7f89e22cfa070c46108ca03820abc157023d039e073849c911b0aec4464a5d857604545678424942f11944bd493b80ae24ea337c6630cdd2836059887e8c13182444e4a058952214a4e7c26d1179271e1e785b7082926be4c483d90add13a62dc84e891e7030c005464f8ca6193c479498b8a9e1732274c459082d11e6274847891cf15141dd88e70ac92276351889c9297219443a89c691a317ec2d985708fff02cc4cf416782ce05cc38041db886e2a242fd83d9005625520e5c1cb03b6002a339ca05142d07e62aa81f88c9b0d1c4694647886a1092143c6a50ffd06ce0598834812b06cc04a821990620e84465420383ca15da0d9c0951062080c422867f10aa06cc26388570992214426188530cfa216c42686470c9a19cc468885d0c4e111c4a588590dc2217c34e8a990d6a08641838287107a1eec0e18a5c9297234442e80951062080c422867f10aa06cc2638857099219f442d86470a9a169c2fc8aad0d3a217a468c0951062080c422867f10aa06cc2638b548367080c422867f10aa19f442d884d012a20c432386730366215c468885f131e1494313892b088e1b2c33386a90d4a127c437842501ce019c12c89be91a3149455f880d8c5a21ca0d9c84d03661d523acc5af0eb1192641e86050be610922fcc6e1109916a62fe85ef0849111e353852b0d8906ce323869d088e14cc10188450cfe215433e885b0c9a19cc5a9885d0c4e212c362852b153216a442c81b310a6086441e81c305861d9c449828710a20f9454385ad070a109210cc69d14ee189c10c827d137e10920d9c69d0d6a11b443e8553101a0864338825f03660be411145a98a9a169c54489d30c7a18fc21b8085810a117210cc69d0c5a17e440688d10d8e1b1410c815f0735111e10188450cfe215433e885b109a191c18f831d06360c24580885f106a20f442388530b5221644a5860310ba192433985cf0c1a17e4212852b08e6126c1ef83e510a2168c22383bb096a27824a5c8d113e924160ec890491a30874406489d867a1ad2001c0031001204e37088568f47021431f41f983f216523cfc8d1074d19d630b85130d95191e10188610cf22112143c64b077612d423f4203812a031e1738830812b031c58780c7012a19d443080f70c9619341018853015e2d74172862f10a212e41438859109e1eec3b487990c8e217c5af8b43032220d2323c8610d3a0b041c088470a020c4441a42878406214c07b80950cea21840638b5d05ca18bc428864d0b5615344c5889d050e217c5af87990ece224c5884287812a031c33a886109fa1e7c5944203818e025433a886101ee19343398b5d09f21494236885f1296080c27d8835014e0b1414385af0c4e219c06f86ca850f217c2ab864715c5080e4c28b4a818f0254143864b0c8e1934426820310b21e8c42f80c710a61e643b388691126207442786df10a221742dc84550d62173c2f38645101f0a2441e40c7901e1e8c063885b0cfa211442680950cea21844db85250ce611ec25f846d1656127c40980ef0c5616e403384eb1589203e3d1885f04062164063885b0cfa211442680950cea21844db8525050e192c32689af10a61e643b38893109e1b7c428885d0b72203a4d7c7a3018e216c33e8845109a025433a8861136e1494339847b097e11b4595849f01de204c48f85b914fd204e4c7885e8f47080c42c80c710b619f4422884d012a19d443089b70a4a0a1c32586470c9a1a7427c82c110a60d6c1c883970d9a02bc3cc884700d21d7c3b388690eea1c0c449878305ee0bd44278851098a115c2a08163030a13f427683a7106a1214212824f141e042c1e085bb1179080e063884d012a19d443089b7050e19343d1885f102626bc42980af0f321d9c4348893103a273c42e8203162221424f3ca9f0849080e2da864b0c8e131422a84850d620ecc2e78579144e080c32249cf909a1e8c22749af8dbe)))) (q (q (ReplayFast.packedGroup 6 0x1acc31283a70efe209435d8617169d04ce25384c50ed6036442a40f9961a2c5c58d801d10a60b8c4208b0d162e1b6442e8b1d00021154099893710d21e0c3b288810ece1cbc0578363045e21640b783a7079a2154345815510b61ae407c80cf08aa189454c86010be2148449446b98a8a00b431285cf0b7226321e6c01d095a0f32208c30708aa05bc20887810d660e9c312c269052d104643a873f0a6602a427e84ed13a2283c093812d084a042c02685bb11750d8e42986d910ba2c34000801d05c6210458b845502660d8c58e893686c700740008b0d10a61b6442e822f06b60d8c42382e310821adc58b80af08aa04cc1598501106a1ae40b788590ece1d943978881082212b442a81550c4a216c06780ef0a8a03e401685b9123e106432283b30b9e159a208c76711261cbc3af87bd0266214c42080af012a29845be802d019e189442a88dd14ae0ecc1ef84108c4b1a2c0aa82e103fe07cc0fe8b6c845f214c36c885d161a000400e84a70db6215c22a84c510aa1184171884102662c7411743cd88c20074117c9370ece224c4a84133908221640e1813283f30acc19e89c309fa2c820aac3e5142216b40fc840f082e002c1e68020818f029c43f4001962e2c3400086248053293442e4001962e031c00e800110822c341d0885316161b6442e8029108e27ac3b3889302a90786127818e82ab210442980af10a212e40aa8859127e07820aac0af0972250a014cb0d000221041d08b0b10a61b6442e830710a2007419e883d02aa21640f08a510051055605784b903860eec56282ca8003000458b40c58e4a038c106872105ea0aa43754001800218945864001961a1b6442e8b6b161a13e400e8851161a055419c8847069a20f41a7883502de216434b830710a612e41dd80a9000209ac13784870f621eec3ba8745110e0aa4062400181520eec25c816f0d2e0e9c3bf87810f061dd443a872b09062df4080865900660bdc11782f5020e0004107890c8df71b645b5885c8dab13e44294625949a277a2c0c0a712b112f615d800a894717ac2ec87a687e317f42b7427981b222243de827886db029c405436b8c0a191213cca67103d04ce099883c84b713ac5a44211817223ca0d9c3cf0b6e23bc5198a1e803b1adc1d08b0f003a031e27c8b0c803b1adc1d08b0f0db2217400e86d510be031c0dc8028818f1b5442f801d10a61b6442e81231082025435b83a110622c3c2fd88f5149a2c7429986fb0ebe1d9c41287031126031c1f684d10b661154468856f0c8a18f41d9825b047a185c453883d0a821404289883501661214243865108c21aec25e83a506da0dac3e3812d00921bda063c6d510be007436c885d0d6e0e8458785fb11ea16d40f0898907b21084228863d018e294a00ec6d910ba1adc1d08b0f003a216c2d78b0d036611540638b650c7906ce09188410d6e0e8458786d910ba2c3400e885b0b5e21640d981c3107a180c480875908a2188459441b384f2048c4208831012a1adc1d08b0f10a61b6442e8b0d163a1bec3af8889003a0b9c4228a2b019e0da43e181e70ece224c412885910a20eec42d85af036621543438a8507e2084441a83f9816612121f8c45f0ca2201c28985210a4e1aec212891f0c2e10d20d9c8310246210435b83a1161e214c173884510b221445868b1d128a08440d942798246210442988310d6e0e845878b0d163a1bec3b3889310b221441dd84a7098e2154230847e84231adc1d08b0f0a022c32063c62110e5007642c86d910ba048c42086b7074220c4587857b0a8a1b5442f80c7108a2c745928211008216e422a8a2712020ecc41e81c314da1d7c3b28889110228ac2b380cf0b9e18f452984210c4a0f74453801d0205084635b8123108220c442986d910ba15ec2a28b2507422c3c58e885107d22da41dd874d162221540e184a3107a247c13c875f042221fa13cc8530db2217430181231082025435b83a1161e2c741b488890fd220943e18a2b019e127428983f90b061aec328821110fe09e43b3889307e2120a1fcc49d0c2e14e432042798c06025443f87670f36224c1fc858104f21aea1fcc58307f2185c5a04b2587422c3c58e885309a2131c42888550e9b08444a246fb859608460598b1a82e713d454c416785c62112091c2ed1061000615188ff05ee083410782110212041c0858001074e05cc0b38123117a1d3c37785e9164a071411b87570edd000615188ff041e08343bf878311122314592874d0ea21bac02f80b1009607141e180010df52dbe5b781ce8d1317942b041f78d1207dc1704b73828602243924af1907a2d44578476b8ed62df223cc4c507d1026604c8478964b0a8c34b8b7310292bde059831d10fd2a461e085dd1521239e2d58b808037029400d45d38b3e239a2dfc5d30b7d1ffe25487fe92d316c44b4422f8b3e08ba3b9c67f0ee5006e1df801a95871a145924a098cf62b0a2dfc6990b7d22fe04a88be9017025440542a1854228224b4c4c912d1222e33f8af686170c2c4454acb812a2b2a524c09514912dbe19d8b6e9607153458149038cf6240a1e8c4cf07a113a601f84e88fcb19ec3f24a5d8676297215bc685056d1f3e04a87ce8f8702543e144a3898e128a5aac68b16a9111e341844696b31a145ac42878d020a1a0fcc68903f12bee3518afa9703153448240a38146) (q (ReplayFast.packedGroup 6 0x2dd442243798efa20d437b8627165a111c1bc477d80a61dce42a872d9082222c42246f787d2014c34185251082211452480cf15e60e921fdc841108a214442d8095015e2dd414d875f12e2222419bc035006600aa0a4c1490a39061633f8184834b1cb41fd41858d2a12b423080d905460b640d28a12817702ec1718184841f159c1e186ec83ef17f42d9863c830b217c0298001106a211419b834b108e20f434a82a30dc207dc23084ad1426207c3b6877710ea0bd417b820f09b605140c243798d4a2dea05dc2e301750b3e36f885d0dc2215c41a868510aa149427f84ef084a1a941bc40bb90be1bdc256846100a6000437088450176211c34a82a31426207c0d2c7730eda1ddc43a82f705ea136c0a281a5030b14743e48a63090102ee36f885d0dc2215c4228835091e014c23d80f70d521df405d839507261be40c2845b059e1e4c3298a130a261fe23c9c48f08f603dc3c9845b0a8213bc26a86b106f2173c2f386bf0c7a16cc42c479388b6211406c867f095a118428986c309261efc3f0891f10ce1fdc32085b50b5e21442e7885912a6216a05dc6a90dc202ec41a477d855a1aa4422848f08f603dc40b87bd0efa144c3c983930df2061422d87f989de15041bc84d50d7e1fde2dc88668f271aa417e8adf0d96172c5bd46f790be07de370885703ee1b7c41a885510ba0e96495862309fe13bc21243a3896e215a1bcc6c50c462dea167c835055a20f45a88b6f059d0ade42a82c10533204c42f41fd88be21da0fcc16f0152049a0f9c0a90e0e0404054816f0e0e1d145be8127025a01ac5b9405380a6052e0008860828f10dc303890680a70e941d18052813312b423080af053225ea029c37900a61f1c05784ad012a11840008147129a0d6c42286850d921b1c28989db019e026446e88468133123c23d814b16b207fc0f981fd03f20cf434587f90132139c0ac80670a5e1bdc31885c9056d1bde54c881083f30acc17f87f70d0a1b2436384e702b21a2c0fc852e80a700040a3894d06b6114c1d2805288a712dc47b885480a721541d1890d0002051c4a68379015e0afc1ad83a10dee1b8c422885d11e62b0c34186c90a561b1c311842508a62a6429682c101ee03ec08080cf005a0b841598a210e6214240298353033a23d237bc90d06b600040a3894d0d060de4057809506ca0d9c14d8b7512e21d7c3b387e90e5e224c07d89e905aa1b8c56e86c710ba14ac29686170c46189c315842510b6019c2138069117a1bdc2a48792921b0d6c0008147129a23de160885691eb09f404348f392961ca2170c2e103fe07f432247938f26161233bc307106a215c1908676805300a442b4379828e0de442048ef80e22292469c5cb04c218c21bcc2e306f11cc657787310d6921260bd80a916fa2d140934379800225341ad83790cc621141ae884706720bf457786b51362171c2124379800225341ad86c90d8e0d6c422835d108e0ab455484e706f11e9e1a688d286f30ce417e8aef0b9610921b5c34f02e705cc35a4147828e217a1b0c84106bf1a0c36386230d9214ac42f842506722bba147c69d0d5221220a3c00110c2051c409416788a60a3c1b5414782ce02bc0a386a9108e27ac3b3889313a2059c0a386a9108e27ac3b387030e5e0a741b0835f074a1b7c18f80af0f4e0d6c42e885503ee149409686cb0c56189c0c080cf16fe03ec4bb80690972003c452414782ce1e9c342835b0d92144c04a80af074a0c7c36f8411095a11844ed80cf028e1b1c54f82d100022174110862300d2116c212837906be211c5ac81ff03fa10f4322437986f2237614e897a83ef1a943538b7b1069052e15981f6828f052c0a348d18b9617243fc8099056d1cde0a0873682cf059c42047a78f4e0d7442247a78f4e204a2c2c58b0b0a0fcc1f141478282051c4ed48a7884a109c45e47a7908e1e9c354816706b60e94420884508221f1e0578b75095a1ece06c81b68f4f059c3a6c31f10811c96057877d149621fa37dc7b313a11b6e1ce883c8303149432e866703022bb2110c6c90d8e14a459141678442211c1ae81668db3247c4d2433584d22692110c00106d2000443083a507461b7c37082ad06b6088436c83350d7320d442b885d0d7210440828461095a0c1452080cf01b221145ac8a1d035d1b6615682ff020a1ae641a88570152104409388f713a108861ad80bb80020ab419b82fd15be048442b80bb04422dea345c5cb035d1046160885481770ab41e68369017628b441a43cd866e20d21b4c6a910c102ee05d82ce86c72954242429f8552083c47f423d8d562b3a117c43b16bd055614e8a3f112103e605a81c105950076377829f037624ca000cb0d003a0002015c2d705b207b40f5895e803b13e458b4001961a000400e88530db2217407c85fb0b6600ac4228369162e115452688f50a02191418388d1106a09a40dc816f074e1e04432893716d62102015cb0d005620d42808b1680572c5c429801d015205bc09080010db2217407c85b3161a17ec1d08455149a23d4322863d060e23444c8856f04d206e411e802b144205544208353126e1a8c3b388690e061e0c27683a7024e10941ad81051555055658686fb01f3214c58680f9162e2c6c422801d01ee0e84178801d02de1b6442e80010cf22c5c22a8b0d06d22d9c526830706720d34423883d0822) (ReplayFast.packedGroup 6 0x215423084ad13a229043d887bb01ae1dd43c287070e8a0e9c080812d00e2003c040868d0d52236c4238233085a1c4402782a90e1a0bd412787048103014c05d816f10be02a442e807d10aa27443dd8785074e09a4256846100521a1404086270d8e0e44366884708b61a5432085cf11b5020605d816f10be02a442e807d10aa27443dd8745025a12b43838101001e014c3c283a700e207e42308a4101a61ec401489b710b6020405088470d2a042c46d8233085a1c444b289f881431a1450e839113cd020642d885d00fa26dc05d816f10be02a442a89d10f761d1409684ad0e0e040400780530f0a0e9c03881f908c2290406987b1084e020442386950216236c4b28233100a0aa4388408190ba01f405d885508c212b452080cf00521a14299816f02420e441598b590d7208840ff816680fb00a434285250ff602ec09083a101ee01f433386a7084a114405084a70972150446b885101de066404080ec814300a434285250ff61a9c212815100521aa4423848f0176217c16880a902de014c0b986cd00d206041d38781014221d44ad4181817600a40b986bd0d0a14943fd86a7084a09a44df41738d52211c353868d0d0a14943fd848f05a202a40b7805303021b2c06780ef0c5629045be80670cb2118c393872900d202843ba873f10320e9c17a8a0f0d62093c2de88a680fb00a434285250ff60b04561845b00fa129c25c854110a2238c076842508e60b7446b40ed883e29c203ec0291586116c1608391165a1a1429287fb017603b4212847302e6196452080cf00fa12920b9c85f108e1a54034848f05a205bc02980a1074e05cc2e786b1102e208c3ba81f3049e0bd20b9c2690c8a0b740bd40a18d2a02a40b7878101421cfc40c813f825a10b435840ed80520b041c88847158601a424780bb05a202a40b78053084e03b432c82a909021eec3c287070e8a07cc1d38101025a09ac007871081db109c42f802905820e4442386951586116c0348397165a1a1429287fb091e02ec16880a902de048402983a1087a10fc05083a704d219140b9835706aa03b422f8475027e1202076c2ab0ce205ec07681cf048a06d4113417b894a101c1f4417384d2191442382e3111e210441e89831695028634a80a900a61dfc3c087830eea1cfc39582f5141e2df443a84810142118c5838212827f073c3d889b9048900a605d8029027702a44228855095a036437d8b7c8053000405d8029089e253416086830a4a2afc133816f0742211409d88470f260e6c27e84ed027e056c21287310b761704316885b0cfa216c42282a30d0614942278abf0c2e02a40b7805301ee05cc25384b914d6150446b885107be1014200845f15ae21642ce85450b061fc43f5878510ea1f843a383a715221a6c13a89ce82e7216c15180a902de014c0b9897b10820d3441e8271074e1dfc3c0878311121cfc43a872b05ae04b4243810103da01ac00b8337114904ee000894d00a613b4398833d067220f437b82710f3d01f623c849e805314cc05d8053108a217403e802902761dcc42a8339095a036433f884705461daa09dc683026714943fd88728033211433e83390df2210437b8069053600643af8889005501f642f885d108a14cc05d805300020e8407b807d108e061442a86830a4a04cc25384b914d621441f284550efa16e44748793056e2a7c0c086cb133a053c3ce413390aa1a0c42e85250ff6211442382a300a604ec33386a7084a054442d81730cfa290406784a511ae04cc1f4415188a2189c2d7843d0c7904ee42a8845108e0a8c42e80a902de014c1d0841112562cb4315885b02e60e6c33e848102a21ec43dd877d11121c1c4288337020101f642e8845017611ec07b86a90276129c25c84ad10a2215420884550efa18bc2dc8525072a1be4471807d133a191420c84e111ae05ec0788097140105ee2b58439000e156209dc13b10aa1184521413b8d522174054816f00a6123c160892b165a0e5437c861710b6247c034867d02e6290424080d50f621eec44487e90f0a1c1c3a283a7020204b409d818f001e07b401586570b0a0a943c7413b815212043d888890cfa01a409d88db0ca6012c015417390b619f4292868300a6117c32c81370ed60fa4067813311ad04ee2e785e71696204209bc05308be196425280cf0ed502ee41a82cf11f2014c05d8001129a0de40578259059e0e8c4a587810e521f5409b885d02e621dc50341378d0a217442b817313ea2b0c0bd813702761fec08083a70a2600b413485350882021a43bc9eb07461d9c44980af133e215212cc0bb04b220d428088f8881b070c2b4425986f202bc15f80010176253402988350a020e8c42e850909ea21dc19f86b3108625ec22f877307421a0c21286230ff61b1c296886f07360964320863f08ba10142068847094221140678aca90ef00044a6817290870a6c14e884286f30de442047f988ba19021bcc835059e0de23fbc67f04f11e4e0a8839a86f302ec000894d06d70dac5ab8856859f2c6c05dc85f0176204a0aac69502a902ee05d82cf06f11df622a8525168d0b3e4c78841015e0b3c256846112f220d434289eb108e0e4450e8a9f16f51cb634284250d9a1a94110437981760de21d2ca7707350de6409898f06f220d40298841108a1cb45248855019e1a0c29284c5093e199c1d246f79082))) (q (ReplayFast.packedGroup 6 0x274234861913b61a4c28e4137874203dc178885f0dbe1b8442e88570267003c42981dd0b6a266412d411d89f6204a077c2010c7d031606286af0242003c57f40ed838629b2062c7550189038e2f381c30f5d035e34a82a306ba0c8c2cd85af0b6a216c42c867d0a8a179c16c876d11121ddc3f0877f05ea158c11583a6818b003c038885281771ecc43f409990a6033c06c8855154e12fc46c407189f6215a02dc1c71515015e02b805b0d8d015e02b8aeb14b5016e02b8a5b04c20902014cad1132617c441d400f8052016c0078309108e0c6c41e831d106a142427a80708103036445f407182c2109452e800b03ae24ea02dc02900022534007830700b620d433b8321107a23845ab405b908200a4000894d0a020daa029c1b911d900a642f80290e9a003a014c00f10be008e1928323061a2bc4423400f8002003c430401991522dd200bc459052d003e01488570dc6003c3428001017600a414c894d10ae0e8c0b7885d002e212c3138a77072e1b14289891f0c4e11ec48a885103b6216455987b50fae16bc53a8534802f005c1f58855005211ec07b84d310b62174007868501760a6405480190b9e17ec54c88591392274436687b709d222044a988508033005c42a8461001e1a1400080bb00520a644a68121074602a400c80d70d91006642a885d0d0a11ec26f852f0a1a0e640ae843305c6210404c82e0802f217400782d1000202ec0148299129a0e8c054816f00a6123c561806900320e9c3bf87810f061dd439f887512961cac093812d12c6121c4208b7d020a050c044842b002e038c390870f009e031442383911551006600080bb024200a414c894d001e2174561848f10b61a141688857074203dc0ce83a3015205bc13480190d8a185c03886030c0217ec31c8637107a2164135854503e61eec3f8848713b22acc1d9864b10a200fc19a841300b60f7c011889f0b1501c60078685000202ec0148299129a1b241c888470d8a185c3fd826902422b0c034885b10ae0e8407b819d074602a40b7847b0d6a020421284d908e603b406782df16fa212450087290e5e041c2a1873f10ea252c0968963090e2104215834d00e103b646b84a502f6135c2018644810309a403480a902de109c219843f010e00b408087290e5e1cfc43a894b024e04b45078963090e21040858109002e0d344b28071907a09ac119822d0e3e22f200cc269000202ec0148299129a21740078ac30742048407b819d074602a40b7847b0a561434219843f010e00b40808729129603b2007c02910ae2d5c05d8029053204ec000894d024211ec007862714ee111c286891f137d003e42280bb0052215c1d180a902de014c42d867d00320e9c3bf87810f06222439f88750e5604b4080800f00d600ac32c89d8803302ec014829902761a0c42d80810ff60064212847300022534362862b0c2e1b24422867d074602a40b78053074209a403888470736056c252817b093e0f7c1f484030c8a173c30185fb107a2164135826f0a8a03bc3b6876f0e7e1ea444381eb0b1503be151867d01520b5c01581eb038a0f0c4438b010e8101c613480bb00520a6409d868310b602043fd8019084a11cc000894d0d8a18ac36483a1024203dc0ce86f9072a01c430186b30c7218dc08e80f1094a127c1f48409066a016c0038023165501c605d8029053204ec3418001129a216c04086c90df20e8c0b780530d6a0ce41fd84590c49006642d8081108a19f405d8029053200044a6813b074602a40b7805315de1804219843f00320e9c3bf87810f06222439f88650e5604b437b8101001e01ac19c807080331a0c0008299129a1b1431586c90742048407b819d074611ec134864500320e6c0ad862509ae2ab200cc84510b619f4341816f00a6006437c8339026e021c20583fa810302ec0908029053204ec23d852b0a5a2a642868433087e020436180a1923e1902040c8450cfa1a0c0008299129a1abc1d180a902de014c363862b00ce01a4040877f0f021e0c444873f10ca1cac09686f70202003c1af8070810301a433e80010532253435783a1024203dc0ce83a3015205bc02983a704d2021c01681010e4e1ca4444873f10ea252c096848706c2005c038c847054600aa014c001005201c4227894d0d0a020405084a7097212b4428885507ca149449186c509fa1c72050c081000202ec0148071089e253405480a110aa118427e84ed084a035c14340a18d0a149440686c48103000405d802900e2113c4a686350d0a048404084a7097212b4229885110aa0e5c1c886cd08ae14945aa86c50a8218c42e085cb11c601e435a83a105c60d4c12281d70392002a040c0bb005202a4040885508c2028406bc39101ad03b617188408143020442a8461000202ec0148071089e253434280a908f61b1c05088d101af211c17188dd108102863428a9f10e1020600080bb005201c4227894d0c6a1a1416880a902de0484029848f0a4a0b04362839707221b34318884700d2108c2e48731014221041a68080814302a40b7805313d6252c3b387810e521c0c1d38b7d03f209b45b940818d0a20f443c827105560e9c0fe867080fb1a14366822080e3217403884ed017600a403e885509fa02a40b78053153221c4396862308b6190413483a715461e0203ec685026501c642e80bb015205bc029885f00fa) (q (ReplayFast.packedGroup 6 0x216a152c62710b50a662c6885a835b15ec0d642878aa6216a13cc54d10b509de2bd83ea84eb15ec319426d8af60fa212fc5a710b5096e19388ac84b30a6c18e89a6849f17bc31e4239852626ea119c285076108c61888a0c845b02ac517422b8cba238201ec03d0205035e24e835b01ad089e195894a844301bc1fe4213868e2b22103c05b0f4107fe14e8313058507f62d988c0803f007c043408d821202320fcc0d502ca03ea0f9c23904ae08920f0c39d13f907560b8858083a7153449e41a188e6126c491852b161d017e012843b07b9004e06c80af053602543d887bb11121ef43b48707047e0b6c4ca82c701fa03ec39b8253002601bc452805f07c21d440d040e588ea0394250417b82f61a7c43e41cf8d2e0bdc47f8107021223c20e4c46908ce288c32d8688836f001c0e989fa836b0f2421241b3836616dc4968a9a834b03641b6419d83ce1f0a008c01110c1066634a88048303029c51e417989320f9a0b3c5b3127102b6056882682a32dd45258a64827723ac16441338f761da45064129946e1ac208ec4590c8503fe14e81c3061e0b0a064c2f904be088a062c6811449029620f84230c29026e2da8b5c813300cc1dc83fe810b17f4322407f8bee265a03ec1d910f5008e0db887e80230214008868500460b8c420807f001e214c34e8057067a211c2838835014e05bc301828909f221f442b89a30c461fec220863f0a2616e442884bb0a6a1f744b6402390be263c42f800f10a61b8442b898510be026c3708857010a00441718841004605bc0538635063e08a403e809900d20e444238695053a22443af88690eea1e0c17a82f7074e041c0f0409b801e004442f885306b61b8442b898501331a143638623001e096c4294023801e214c08e883480230214011801100ff059c42e405795922cba008c00f10a6141c41a816f0d3a21141d08603051205ec44e84f9069a140c43e884710ae21044d1862306ba029c31f85b910a2117425d886f01020044363402390be263c1d080f705e2021431a88450252215442f800f10a60754011807f10b2015c331865d0d02032442d88350136214440982890131026e0b7854501b2021411484b307c2167c3e081ed03d6026c05286e102750296259816f01b219fc13c87270efe03ec07f83a7013a00d43ad827681370efc01981a480af217c042807f10b204a44098085001e214c1448057013311544d1825a80af021400788530512015c0b781d510aa21141d0885107ce026c04c885b0c4e219c0a840998966036433f83e10b3e02643e0872703ce2cec07f409b8966021400788530512015c0b781d50c6a036433f82290b3616bc42d87c107c207b40f580990e4e03ec07f809b014a027401a89730dde211c3ae8277061501fe007885302660a240ea88990bfe16d42bc863f166a1ee432283cf0c5607ec03f845c80af0754114883515e20d2c064866900ae0ac2042c085018a05e442f80c5107a021417188410dc2215c4c7800f0302214a0c2cb3f07e1060641a80a7130a01f414a845b04b628745748847130621620bcc00f10a605e442e84f911f105e634e868502f60b8c43c8b330d8d04a642f86df10be003c42e8129102505ce219899c825304a4429409981b21ef43fb84970a262b72042c099018a20f4042816791f2003c36a4085906a05bc1908845001e214c42e8167010a210414d80a702e605e442a80d9147a1ca443280ed059625bc42c81b910a217ec52f4173814e0a6c04a816f0642166c2da85af0b72216442d885101da070c2a284bb0ebe1d9c00d8971162222243f4872f006a0fbc01580fb029b0b542a540858d3a003c429885d02f620d40b38533108a05cc19c8179108e215404283ed029905ee53d8b2e829b12c406c867f02de0c2c1ae82a304d60b643b8872f147a03fc05288ef0a2e041c0a640858a0613c443e8a99124e188c04241798d0613c443e8a990c461fec31f852d123d05ce299883502de003c42988450d3a0e842cd85b50b5e16e442c885b10a212ec0b9885501b21f041f081ed02f213c443e8a990b76188c35a8339108e0c2c1ae82690fee19043ca87d3088214d41fb83b70a2905ce34e86830a0613c443e8a990c461fec35a86c70a5a0ce4437891f0ff1059e0078853028b13e442b4137887a184a06bc0cf1015026642f86df10be04dc42c883d018a1b8442e8835108a003c42983a110ae035c04c885b0c4e219c0a2815107ce1154474806704b61a9453b41518c4e1a04180897f0b261be43328a310749051631386810a4a111c3fd81510849026641a80d710ae217400788530af602644288455099604a41f588cf09d6081c4ce41298d0614943fd825a813315142bd800f10ae02642f3832102de0fb42cf83e90036059c094835d15b604ea094c59f0f82079c1f084b30cfa09e4393877f0fbe03fc1d387af005a26ca06bc00f10ae026442e816f01ae16bc2dc884710b621441f481670966166c3e081eb03da0f843548545003604ec33e800f10ae026435b85e7064205bc13c87270e7a1dfc3ef881701f603fc1d387af013a00d411886eb0ffa1c540b98145025105ce3f7861f0d221ac20b3c85310aa2a9c25f8a8c827719f4007885701321adc0b7835b06ca0d9c20884b307c21f0416981eb027600d407f87270f7a246433a849682771c6438087cd0dde) (ReplayFast.packedGroup 6 0x46e1bf811a851b0a3419783b08e1b137c29b470786d629fc0ed47058d1e179c358470189da1bfe27e84248df70e5c18582e107ce0b020e8c1d110791be61938ad88def142421e84248de7060405389668db319f43e245bf838616522a4c29d06222b620ecc1d9107908862a485be80ef01dc11046d5830e14da32bc2a306e623fa2c4c9bd1079080e101883c8b0f19f444487e90b12161c30b89ef0cad19ee33d83e10f7a1fa450c89028d9b0a3441e46bd865e20f213ec5f304f91ae6254847e84bb04d4111825d056d1aa62e785df0d6a0d1e1a3883c8823029c208417d897e22c20b5c16b02fa1c52346c46508c621b2310c4550c411a263d1845c8a0f141c4294687897620c2340c2b5108919de4528375005514be33282870d6a2bbc30844e78536269a0acc4e702b214ba2ccc6351072166232dc6930cb519d632a81c88a87132c2a146698b6a24721b3c36705b119763a787008ca71a4434987a0854f0a9c59c44478ab2111a02fc05f0831137616f864283e30b4c0f8446b8026213a045c08b01b211aa0e7c04b00920a8c0e741298ca60bdc26e81288ca71dd4325c8170d6114e622c85388c6f12fc45b463380960ef401986f2840f17542f2820687b700141ed4631895a179c557462f8a6e051426a462d906218a6008884c8c4f1d9c3b2889311022a4a15ac2e710620ad4008c001002116563ff80b3121d0b1e2dc8594818b031415282d107ce0b1a2cac04109a21652312c3b70bd22782065c29d0195073e14f81ce8423137c29741938422214a0c3c193030e019a2b5c47100150d4e1148352877309bc135870085570aac1dc81e7019e181a037c06f1149046e08d82fa88f311a406d849283bf077c23c437784f215c207ec0fb0ad603f2129c2d504a6029c43f87670e5e07e407e802300de0dda310c45107b1046615d84270232019a145c28b00a2092a303c09512d511f62da89ae816321d43f0847f090e118c23280b108fa06f4436410382ba040a2f7c4170862105213ec6230ff6145413e419f83ce033c0cf45ed8ade10c431e454b8bf6156419c86b48a2f142421d43ab85060eac2a541898312145c29b45c98b7223a22dec5b9052626722d8c069005516be2198536852f0f9c154428985120a5a2d6c2a507d109f613e86408b5706240cb80668b4f25343d345998b7218fa2cac455082d164e22d85368b23220c071458f8d2a225a29fc5b90a7d163601f82088b17247c3214585865602ea2c0c999162515ee084809d024d15ce3c887cc849f0c2c127443b85c610ea1e2c3c50f1a1e82162c095053a0b143af888913ee275440f87c7115e0dbc2b5c06f1369120623084ab0901092612488528ab304344a684fd115616d42aac6d710b9154e3418501098e126a2a8c457032e14da2a6cb77082d152e28a86ca8a87115420741b5836a10622a0c6830a021fea29fc4550c8907c618081f1055514f620b84150862109229dc5010d8900ae33e802a830b107c0c24155812a0552248c67b092110362ef840c8a73018436c40e5899203920fbc44d03ed03b618d80ec8a6716d448b44d78a66135a269c53309a5066e299819a8a1f14cc287450d8a661432285c5330a151176299845c8a6314cc298452f8a6614ba29bc54110ad064e0c98856832f065c42b4187830e215a0c4c18910ad1486290885689df13bc42b44ed89da215a275c4eb10ad06560ca8856897f12fc42b44c7898e215a262c4c510ad134626888568a5314fc42b45278a7a215a22dc45b10ad149629d885688af115c42b445588aa215a291c53910ad145e29388568a2b14a442b45098a46215a280c52510ad1146228885689ef13dc42b44ff89fe215a27ec4fd10ad112e22588568317062c42b44fb8a02215a27cc53710ad133626688568323064442b44cb8996215a1b2c60706c90aae17083350555136619388a2840f081c2f64499879e133c46441258006187a022c045024911e62db86fe83330a8c0cc425584aa187a229c5510015113e35482e3054a1b1a223c2790ce1039619a80e486f317ec1bc443b854a1b1221cc2df05810cde2608336885b0f7c2c1442b8d3e0a1c18585cc83df0b7c14985f1061618fa0d9c4cf0365056e40a88c503de03444f640f181e2053e0ad814f0761109e06082fe88230c9c522419d86b6033c3e7416186b606720abc06900cd032e18882c8804f009c06540098012086c0b08156881711b41708670839f0c540e744098b7211645374407814e0cac43f4405906e1282201c9630d611006329865911b50ffe2bd88d283a7074c42d40c5818a216a0a3c14710b50ff6492885a87f72ac442d43f191ce216a1f5cb0310b5076e0ed885a87d31d6442d43e5964e216a1e4c96910b50ee63bd885a805f00bc42d43a59476216a1d1c94110b50e764e9885a8737241c42d4399950e216a1cbca8510b50de64aa885a86d72a2442d436593ca216a1b0ca0310b50d7e2b9885a86af26b442d43559242216a1a5c92f10b5067e0cf885a866f23ec42d41f583ea216a0f8c1f110b50cd61f2885a864b18a442d430d8c5a216a185c62110b50c062aa885a85c71a0442d42e18d0e216a16fc5af10b50b762d5885a85a716c442d42d18b5a216a167c57b11410b2e2bd863083f715ec0fd42c78b32216a160c59310b50ade2c8885a8557165442d42a98b1e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c42840e3818a05dc071842508a2215442680950142217c092855f04fa1fc43b481c884fb167c1f085450b06185c4078640839313dc27f885315ee20d2092c1c30b222582062c17701c61094228884d0ea2218417182a5024a07243af88890f86079c0628665087609f437b83e484fb1f0c0f383e708710726076855f0b5904963a88861109a0d6c1ae844f108d038e3a888610c46038c3fd8515123e049416f828706ae0a5a092c75110c2038c4e0835b0ff621343168855056a211435285bb0c6a09dc16388510b3e0494291827c81c7028442f8751109a0c7c3168855056a211443086a50c46197c1718277058e214407181bf03d629b44f187e481c7167c2a2829b0b76025427d875f0eca22040718ac70392169c40285cd0d2a087442344fb853616ec18f8095058603b40e385a70b9a082c10e88470d2a0d7417a87790fc607243a54177909a13bc27d8831001e05da27dc4550ea2218428484d10b921b52277c0e902ef13ac42940e989f603a4059848281d31ec43af8851077605dc42a80e9106212e424340e988e6148405084c7100e03a4422887f09de1cda27dc85109f620c428b875c8a8f0bbc3a8451790a213bc41a80b3014213ec418873709c2138c28b826d0b3e15142a988550cf6251434288448a4f179435845178d4e145a27dc3bb0142217c25c82b5108a0064241c4ef106911f631387670eca224c44084830acd0fde05480a7107d028627680a084270b841f340a1814221843a882130b362a64149823b0c8a2144228842503de05142cf839910b1084e27d88350dfe17c40a28853042608ec42884b904310e662f884210a9e11f2109c6ff0426211c2f88afa84770a4c29f42138dfe17c434f886b10820c4414e814510a602cc109823b10b2070c1cc885108aa16f211dc311053a02cc2a78b1505921d9c4498487076619a20dbc5470bae158a0cbc30706921d0443f40df850614fa058c4ed084902863808623014202c42938927047616e442840b18c46028436580b1032e037a058c6230d3a02843628685108a1a74050843b0c4617c40a286cb0d6a1b1432f85cd05f2214c3b9881b0d0a1e4c29b845510a20f842558461088213ec41a85bb0d6e213412c884103c206dc42c83bb0a8a167c31283f701621e5a29dc853075720c4007884c8143188c050423b8d3a17c432083ed0a761b1436586b50cbe238c1d585cd0c5e0be411d84fb05da0d4a3b9c69d0a762152050c5f10a2a148c050476b815e12b4230840112f51d760a588ca8eb700c40eb82408eb30c94331866d03ea1d4e16f82b68ea30004426474f90321ac22aec46d09822b322a6c54d081d0d5e22a83568a7b145c43044838caa1574241439987760b2409d87670caa224c55e41a1899201042dc839905c20cd40d0853c8e9b10240334471883a1d4a0c5c18b10690d161a2883487930f4c1e441b3879e06cc05c84711471099613282088e8f0c9c50640e585c203923a2c3270a0f141c41a407180e220d23a0c0a71069164e27d88348323064441a41e18e6207820cbc1970b251cfe2dc811c855f0abc59b433788da0cda072c1f101ca002a39bc2ef106518c634c87f4869b16d449c41e18a960d3435a869f0d421094407873683a307440f040d381a6027407d408588a2021200cc0af06560064243458786e6211a162c0af05890d9e196863081bb03741b343bf877612d41e8405f80be021a092c3e10536151404a86b70636070c0768b110ebe0efc44487e90b0e0b642c181eb03da036c092446b8966118423543d181660f4239ec4b10b0b029c2c2432f8d3e084a12bc25710790a36197883c84bb0a3441e422984520972297c2290a5d1cde5a1883c84fb09f441e4289851220f2145c28b10791cc65bc883c8b5b16b441e4009801220f2018c03110790d7e1af883c8427084c41e422b845620f21f4c3e9107908ce119883c826f08a409b40c984520322052c2290149026e04d883c80af015c41e472d95a220f203ec07d107901fe03f883c8a6714cc41e423d847a20f2345c2290d151826304883c87e30fc441e472b91c220f2390cb3510791c7e482883c87470e8c41e468d8fb620f2335c9cb107906be11481ae84f709ec41e464d938a20f230ac987107904d611481348c27270c41e438d871a20f2308c9011079015602a883c80a3014441e423b847620f210ec21d1079183611486128bef17dc41e460b84521852302c2290c21086e10d883c86a30d4441e4285850a20f2112c22904490916122883c848f091c41e405980b220f2301c60b107917ce306883c8487090c41e424b849620f21acc22906b1169e2f9883c8abf181441e454b8c0620f219ec33d1079075e0eb883c83cb079441e4345868a20f219dc33b107914ee341853a89330d6c2d880c084cf099c165416588c202a4151831101760694457816d02ca0dbc51488a487a31a5424387bb0f6a1da440e80cb07a2157c46a43d18f6a20743d881bf038e025434a829d11aa20142ea85e50d19095e2ac864c842f085c41e4241848220f2111c66b07a212620dbc54f129a188c2e6854b0b4e06dc11180c904ae1b2c2918ae883c3078441e471d800220b21a6c34d107909ce13982368bfb0a8c40245ed8bfa17b2388c5010d95078e0f1883c8bff17fc41e41e986de07a43e146d588aa1b52197c5b51501) (ReplayFast.packedGroup 6 0x924195883109ea1dac42388550d7a131405e81890b560ebc57285ac853310f421285c102cd0a3e584883083eb059c0edc2e905da170421e842509d614ea0d8c3bb07a106be2c785a7071206a428085ab08b6135429b41a987160e2403341678b721154461414f85be0b8c2d385910a46057c2c5411b80c614f421240f58982169a078c4c1070e166a065c855095a20c2031c50900bf141c2124053858e217a017c847061e2102002c1db0142014c002830706660d241a1802f06ca14341bc81b906d60ecc429884710820a7405980cb0b2a1d9c42a889305c20cd443186fc805f00141a18349068e0ccc183805305a2028402f82e1066a018c26484a7106221644298847108205c41fb89f1053a070c46e897112ba1d9c22f802d0e521f5444980fb090e033c1d9802f0826144c14740638dfa0e14286405f90aa00141a18349068e0ccc18380a110b2214c4238841053a16fa002c05f00a6001419a840902f602841748419052d017e078854b00a6001419a8409084605ec0b382d10142053c14982ef09a6018c336875912160ae401d80f50236139403382fb08b20ebc02f40638d42108c16884e50526109c181806303520a520a7c6a10cc60a6427289b1084e0eb408e411b835e04d415b40f588460194112811a81e329e4204400588121a8400284e5052e0b84331817b00a6059c16880a105de134c2a68459084e03c2010c40f0042105a075c30103610016075840909be13840bd805302ce028417281f5000a129407a806709d20bbc26940f58d421ad42a58423035e0a5c08d80a101e30ba420c400585260014078814f00cd03c603082ef01e90016149841f0dfa132400240eb88121a8426f84e10d6a107c0bd805302ce0b4405082c1064a18ec31c854d05ca0bbc269802f000b03c400280eb07ba1d3220cc85310aa211c2a488408813014c53e8425089a180420441ef8bd201341db842e80a7014c0edc1ef10f901ee05087070bf6097c0a3830b0875014e20c88510b2e107c0ed80a110b2214c3408293053611f4204829708ba02cc4a4861100f61eec1a3824b0ed2014a23ec0a110a612d41dd847d05de092223ec54b0386173c23e88ec8c23070c0598949064e243a2cbc2e9108110660f784250c0210cc204c2df0ec50476168811c86730a9421c41cb88da12fc2808471062a201a0d6c395123e0e4c033839106d2116414a80170c2215042e082a50b9e2a642fd81a910b206b42c681fb000e072c42081c30811072e19c8596835b156c0dc81ad081211dc0e544098a8a00fc22c884510820bc407687651102159c1d984090832132413b41a98d1608940d4858c8c4f097c0fe843a8c4b07b44da462387221642004c33b0436002408b83028beb12cc4c045f391121ef4534415d8942057429845f18c2e163a11ec1150479175e23086b8885b10b424e4087807e115c02a8086802702bc00989d08b93016412542678b4e099c2cd45ad923e29ca1a9c5530b2104860908352833704840cd450d82421432287c1210a1d0d660908358823f048408f413d827a20d21a8c351106913fe27f88348307060c41a405580aa20d205fc0bf106906360c68834867f0cfc41a4331866220d21a7c34f10690d261a4883486830d0441a40b7816e20d202cc059106914162828834822f045c41a4131826220d2089c113106904be0978834822b045441a439f8d6e0e7a298c6b70a6109d635b82748b4f1b14430459b8d9221822c8c6c710c1163e36588608a2b1454430430d861a21821c9c39310c10e561ca886087170e2c430438987122182295c52b10c114b6296886087030e044304387870e21822afc6c110c1154e31588608a87188c43042a5854a21822a0c6bf10c1145e361886087230e4443042e385c62182284c6a710c1141e35288608a031a0c43044c18d0a218218ac4c111650596256816482531a4c09441cf862a073a162c00f058913d6189858e802712b400941d78546075a1abc69906ad037633f80dc89a3134436a436d86560db2113c0b3044d11e6356888c852b0a5439f400985720022215c67f08f1093e12f824e815b12e4056409b901e026a00bc295002d10860a58a6c84471a7c111422b868e08aa146c5ff05190e3e2f8842a863f09445b841f3835207ca111c5f5131502c635a8aef16c602c20d9c22303650c760a584eb0b1e02cc429431b8d9e2182184c50910c10a3e22085348297052c1c7831b060e0c7441a8309063e0a3c35a8b630be613d421241ab862609242c741958a8a1ebc2b1856710a2166c1d985428327070c1948961112a1c120c2c0a902e204b207cc4d108aa06543864027835611ec0c9802681e710840c240a381f2028c07982c283af0d7416b403180c200c402881d704950916167824486770cec41a44fb89d60f3c2d9891d09e713dc21244718a022182228c0a7015e141a227c84110fe211221dc6890c790f9656f883487a719fc151874a84c70c9413182c086af175c38d42cd902a202411840bd898a148429b4093960a20d2013c1ab017a024c1668026858f0c5c423429789ea20d213ec4f31069085618583e88407085c2d5823283930f4c1014177909a03144c740e385ea0bdc10a810b08e103163a8886102ee18b40628541098e140421284510a6e061c21e862b0c82238c38840c58d0218b4062827701c6)) (q (ReplayFast.packedGroup 6 0x8d406c867f0eda1dc43d5842b0926119c2cb8865064a07fc2ed82068633003c1c088470d2a06a428b832d08e2215425684b30d0221444298235052a1db42ab881900e20c64358432d8432003a192c3130d2a1d3a18ec6930d220f12168c191068a0ec2145c2e30a0e0c342c8427185c616442cd830d061213ca11ac35b07022d8440f41cb819e03640e58854838b13dc27584250a0e0c34045417786d20a2a02fc4710a02064426285510a6e06a4225848300be166a007c177028a003a0bbc1770c5902c60088830801f02c40e2884d10a6003c41880a110ba253442c82b5108a08d40458701061a2a5c4664235838a2134429800f10620ad442280b10142217442a88cd0cfe09c442c85df0296070c54b80ed05361d7c3b288890eae037411a82370b26012c024828706b60b5c16c82510346036c442428785c62534168859081630714426885310b2003c41880a110ba253417682b5108202540a585930166211457b875f0fd202c42808471098e022c2cd861706b61c04405830d019e15142ce842c8163003c41882b50b260bb4420884515ee1d7c44480b302962154230894510a20a1c18e83c107860c940588846864b025414d8545100a2224565863103ae1a6c06d832383d621b218ecaf708c21d9c44983f8850f253417182d3050e0b442d3428785c60bb44208845053602544a6830905a216441ad82d703ce0adc14386fe82ef05dc42c430f854a13720e2c859038a2132181c0030a7d07160bb8853001e20c2069c33b038a034c033417785da21040bb885e86030a941f442eb828a217a168c30d0e0102c64a6833d0161086e283854301150196032821a858f0c342e642c191fa0bd20c3c36907260d4a08ec2d1023a10d40c342b9800608ea10dc51509a107be14982df03dd04f60c8838106622b9a00fc055027a045c08a850b0c9a007c10d800a855b166c1d8851504f5002615c80088533131423882aa852306a42cd428b8702166a134c43f049509860e7818484270da42c782fd0b360ffc171415986d2163c2c8850102b1044e213811300cd07be1528643086a116c0c341e58a2617c20edc18d00cd07161b483950379034e1b4839301a506f619d811305fd06be283859a830f0b8c0d4806301c9039e263851501cd05f622181ee82df145413f416988e2166a0a7c85d10b2168c428412984f20b8c1bb860d061a141c028c2a901160f9a00fc051087a10cc00f824a81eb0794301828a81cb0a942c840d3842e0bf2065c47503be002a062c3c901c90296001863e813b0b7c21c8213072d024643487e31399022e23885010b4d0226238850102f9000e21e86350196192421285a90b7617142e085c310b203d40528841018a213404482ad0116211409488510122169c289847110aa19fc14c80710ce2117c0a782ed0b3e1514418816f003612cc06c87c10fde276c0f581ed0c3e027400140918252214421e80cb084a17142e080f50112022c42280a51082028442f8649018a213419185a910b2171c2dd85cf05c614042cf854510aa02441ad83950726157c033845b01a6291c42940d387c215142cf807102d2129c266883102de034a0b4c3e10a8a167c29b82ed02c620c425980d38f821fdc0f587270fbe205c06985610cb61ac2048c661055a163c18282fd09f2145404883cd0a220f6c08f4129887a032c21285c101ea022422a81690252163a0b4c3950b5904a628a85ac811713043114089908e022422a85cf0142217c06585a910b21924062884d06461a5435888230f0a205c44480f5087a10942e085c5056a16e40a785ad108a190c2a280650a2a19f4151835d03ae09a40cc84d102520b640f683a710620eac04581688113173c050885f019616a442c8649018a213419186950d6220743f188170eea222407a843d084a17042e285bb10a20ad40a788450b3e15143d7867d05460d743a18561037a071409482d901120edc43640c58b2e029607a80a110be032c2d48859087a10942e085c50c92173c06283290386029414888510b3e053a07ac0a110be032c2d488590c921d4417480f19082064c34040cb81961d44052826105d2216427788408197120c27184df0142217c2e780cb108a03c407a84c1109a076c2cd884107220c7442340cb8142217c27588530906138427184df0b9e032c42a85010b4e166c0ed835b10820cac0598a0d10161d9c43480cf1126207424f84a70805032e27184df0196163c0d785a6819713ac4298461091e120c26f80a110be18e40ed855310820a6c4d484a70a6e061c06541af89d6214c27184df0a820b042ff8859058e02940d780e905d62102163c0c5119a0eaa160c4eb10a6118424184df0846028442f843d0b9e182c1608261108221341d5831d04b2211c255839309a22142160c423014210f4305826109d60a6642982ed0755098605288510142217c2e785ff0b52137c27184eb0906214c2cb832d016613d442381f50ece21a4449881d09021ac442a868f070214042cd41f590fe1a0207cc853016620c414784010f3226a44348651103a2352052c0a110be173c22a81f5108202942ff85a90b6613ec19484df09c6139407c8853049220c427a876b108e215426280bd0aa206242d580c10506190c13083050cda077c48540a58142217c0fa884108aa173c14c84e509d6120c05280f910a6) (q (ReplayFast.packedGroup 6 0x1bcc3af88551112140405b816b062a06742cd40db853620c44a681c3012a1514124885311da12dc3af876713aa22244498855166227a428080b702d6169c2cd861706b60e040d482d705b2211c03481ed01aa0d5c45e40b7929a0e241a940b18d6a0a5c54c40738386184432c827e809f0bbc014c0291099010638587c9006e147c0398534805302c41768028807b03744894029802220c40148859001e00f43aa86e3108202dc429894d10ba05ec090804105be0a9402782f9072a0e3c48f84f10c8d010642e817b03861a04210876511021d7c3f487bd111225342a2804110a209b42cf87af158e05f40db85cf10fa150c06d865f0a02173442a82f9095e1f942c781eb0a26288c24840db8b22169c1ad83950f9e08440678a8e8083151402084cf0b72020c0d68277082a17bc1d985670b9e13c4212848b0a8618fc2c78281123e24c408140b7908202dc340829b0c221be4428885503422d5a05bc681108202cc0e18095064205d454b8421053621743af876710d2184437c88890e061e0c4288855024e04b402580490106211c3b081d7020e04241358910810714042dc894d035a061c0b5859a807b0a84007884d007a1b8c0b7403d909a0044418885900522104150800f031e2bf4426868101da1d7c44480b70f861d9444087bd038602544a68853007a16e404181ed03d6036c42a8501027205e20b5c52b0a5a2a6400b806681b703b43af88890f9e21a43c1829b0296281423080dd01b6017437786eb077205ac1d341798a8a25342c885a70a26057c48f863f0b9e2a642b1852b0afe21545028a56816f0d74423833f016e04e62a18b5a816f0d6c4a686af0b22198c0ac8138810716e4429809505c60a9402781a10b4e0a5442a851302be019c5028a5707be098a01ec68110a2275c17182df054a013c1fd85a706b602dc0af87cf0f86247c06781e7061e10d419c845d010605e401e418f909a2d5c0074029801e0a8442682f5005221742a58301101e07844a68681056a2104184833d108e01b4429850310fa150c31f86410b721174030886f0b22163c280821080db052c33e817515ee02cc3af876710d22224381878303ae049c096876103da041c036818e86131cac42e42f5909a1b8c00742d18a02215211ec2bb047902fe17184730a560cd425240b7817e02dc0054029929a00a2150c85f109a1b84007427f896a174a0b7c34f129a022e35a829715322172027c2e301c900a61a886b5052e00a2007c04f028a003c027894d01160ea4095833310b20d2442382ef10620b94174885510822114429846b02c904f609e816f040d05a6423885510822114429802f0589022e00782e9009e25340a2816905de20c417280a1042608340454169809e003c276816884e320c4109c85510822114009885282d313f40b4420d8d6a2bbc2e0860483632bec577860482d30cbc212416795de1092027c04f10bd04ae280816881ff0a14168405b8d2a1ac2027c32d001e03fc0b388590d020ba4420820d0656029c1098847036221540d2804f04fe2142027c36f080e1d7c444809513ee1d9444087670e061cbc3de80a7065617d402d803500661c5438c870f0f9a147420d810b1306013c09541b190b2003c07f8167065a0ba4420820d0426211c05385010b361424283842504fe214413885ab0b5e129c25f81b110a509fe15c831884e3216400780ff02ce0cb41748841041a084c42386950d02101c434881d0b1e154c2ab88d484271a04203876511021d7c444832b053602541d082f306d2166c331850105c6215406c81a505b6094c2598851057221741098ab50d79083600780ff0d020ba4420832d02ce083442a813d108e0c4c192413d86d20cc409e859b0cc6084a106c16701fe14042cd81ff8a12141c27f842482cf2164007835b070206a41968167032a21520dac2f505ee083418f81070cb906563408381108e0d6c174884106260694445827082cf211c34082a30d2a0ba442080950626059c05384070ebe21a44448775103a0b5c17a88d50a4e260c0d182510baa038a0b3c06900be2144038811f8626025407b82a30d2a214c12484b9077627c4524890905421d7c3b3886901aa1db43ba8893103a0b5c17a89e90a4e094439c40ff83fe0cb4238800f0a262164340885501b2047c2f381950d2a0c5c19d836710a60d0417484cb05e6145413f830910820d640e180ff07621d940b185ab0a4a22044be8167005a217455281b486832164007832d03fe144c238851504fe047c0ca885506760bcc340885109660ba442083591356161219dc859001e144c238851504fe0cb40ca83170d0221540c883b106822104192c2c504e301c442941958bce2154340884705d20da442083290e4a0a6c0e1885311461d94440827104ee2ad40ca885c840f064419883b0823f11c442c800f065a07fc42a86810a2a09fc184851305d20b44420832b014e0694203875f0ece1d9443487bd0e5e220440e811f108e1a5402d8851040e019c0b383198aae13d20b3c55302cd06d614582d30369081e22b85bd0aae1ac202dc67f01b212cc2fa842b0926125c01a83f307de1954505805b0ac9047e1b486bd04060bf417d82bb023d07fe0078381108e07fc42c832d040e1a0411a876d10ca03fc2cb420788e221520ffc00f0702211c19684710a26216418c88550d02) (ReplayFast.packedGroup 6 0x12642e80a110bd00c618380c7068900be37e815d0935008600786d310be003c01085548053085c17d4021802e003c000884d068e00b414288590a96078401481030372092c21f80208053003c000884d002e152c1a38289089a008608686b4802f005c00786d10052003c000884d05d2003c000884d10a60084428801710b221040e1840d0fce1da417780dc804300c4010802990be00a40a24021801e000442682e90041006e42c8545001e186c15186970cf21dd43f4882500360bdc4ab86bb08c6041c1f185730a35008642f801710b2210401783270d020a6c0e1885301660b243b28881156a0b4c3af888907da003c000884d0c6a0864014804910aa131419a805d108e0ccc29782ab09fa148c010405d859a067c46240498536003c42c84610e4a222c45787c7095a017428c837500dd00de368800e8063003c3688016805f005c00786d110be164c014c0170dae003a00bc0170ea2003a00bc2e9002d006e34b85fc802f003c00b80f110b1005e420885f001e0004426802900360ccc423885d0142005c193868106e600b441880a7032e05c43af87670eea1c0c0e7812c805b151c007402990be216442e80a11082005c0078001109a001403980b3064e070c340829b11da1d7c3b388890e5e1c0c1778831096e07e40c28ae303aa012433b401b90ba05ec42940179082005c42f8681001e064c42c401790821a040078001109a217442c81c301420d2400282ef02f6151441888530492037425b875f0ece1d944498881166227a400b83490d4602c200bc7751112210414d8859038602540078847005e1a5c1b988c505ee19cc153829f13ee083a009c5010a1214ac2cd400f80520ba442080170026006c014800f10b200b436e82b5014e0cac0b8885d108a113c3af876710d21cbc381881d0302049c42a81050a0200dc423836907021af4335825d030e0bfc2cd8153057614ac033800b0c9200c201bc0a702e2237c19581270536025434a857b09ea042c09f85cf0baa0c043c586f10a8a1c2c0cc8713077e12dc4ba8ae300d600da02bc12f05f500b6009800f0dba006c0148345002e03dc42c8013001e217434086cd005a211c34a831300ae08cc0b18183031a019c2a9858f013a00a400d86cd068a004c00780d30b9e192413e81aa81a7190431f845d040a172204ec3a10b32173c32486b10a56208442a87d9096204c202bc6cd005a211c1a2835b03520ebc03480550a72214408f827d0a0a1094324854315c2092a027c5530c7d00b61c0834501da08cc331818d01a5005e10c8028802704e4009885f003600a44a6834700ad004e42f804f003600a404e800f10b2005c15a8853108a0a141718841105e0d1c4a688310426004c0dc81bf005a0a2c2cd852b0e5a09a4212402d853612dc571817106b60e040d488bf108e01a4068831104621b9c4ba87670e12224c4a7803680270a6c25b8ae3002605c4476895d0ece1ca43ea8893020203ec0fc894f090e2cc44f4802d0082033c42883b30f160b4c19a80bf0b76104c03cc4330849005e42982e50d0201e400b40b789be099a03cc635050a21044178347129a02dc0dc81c7023a0ec441882130a0216442cd83ff02a6090403c819a823b0a6c1c0884704621d7c4448109106102de4a688ed0eca22043548aa4802f0a141a3885d1062152c1158213002e040c26b826d03721bf4125843f0a19005e05b894d002e05ac148410986b616c40d4409d8052006c42f832f16b5006e09c801a81230a94149811c8037024442c884103860424340875f1112217c00d82e30052003c36e885d05be0a941498435023a18fc031860b013a05840724091803600a4002894d0122211c1c08333051606c2048c8410d020a6c09d832710b2070c0278831014e0b243af8889001e053442986f310aa006c014800501220a2c43e40918536216442e85df012a006c014835b03520b6403480cf01220cdc0a7414d88221d9c3ec88930e061cbc3af8889064e070c379829b014e05c425b8611030a049c4ba8a1715c607e44f480490082229439a86eb03d2044209dc6af15fe00a402788310692006c002852f10b221742ef894d1082070c007847b015e03743b289d5110221542b4885105a608341ce4091853a0c9c0e182c30c9e02443af8779111206d43e1413985d200a2098c2930b720a5432181a90882251c2c741258546282c015401b80520ba400d405b85260e041b4833101da0ec433187ed031a0bf40ac8113043e04d200dc859009e00a4007801b00b6210419381c30a8a1a0442f88310212179c0928171014e1d9c3b288690e06224c440881d025a036c2b386b10096013423d831c80b721040e1805b10ba2ad43f3876902132104340896110bd016e42081c305261a0442f85e706522584434881d00b6211c1c0833101da0ec409887ec81db0da41c08331030e0ec42cd815303b5036e1248853096e100a00dc04f0052003c42c80db01da210419381c3012a151442888310d021a1c2cf801b08a205c414d84d903aa04ec011875f006a0fbc44487e9029a00aa076c859001e00a402780db1082070c1a4810301da2172081c84102f6214406e8249149e214a06dc84101b62174340829b04b603b64208ab50fce1da40e18afd01bb2104340824911d9036e4a68841038620c434080db08f605ec3a28349032e)))) (q (q (ReplayFast.packedGroup 6 0xb7c0224021804201ec42f8037057e03b401888b881d71b7c426403181d600c2076c02100f60432075c1b305c600c40cc82a505be03cc15482b700c60f9c261846d081603ac11482bd01722684246852b0362109407685cc821b051c1b482e303320674086812d042e04042b584bd0ce1051e1b482e3054a0b7c096c199055200c40d9810d07f604b41f340f185de00c2010c0f110be008445c413786d20e0435e82ac825b12f4205410385ce00c2072c1b300630ad4018404584160112018c0e50062217c316812d033a051c0ee82e30332063c57d8229020504b62788138820706fc0cc84f1058e1092078c1d901e1039603d814500f600163a880050aa900c6357803101ca040c01b807b03720254422862d1062258414d81cb0ebe0714444885505b608d40f3828b05c606640ce81ef03060f9c09b812c813b027442e4045833203cc022811b04360f9a081c1d9006300dc15f82f10206039403d8181033a07bc018410381ca03c60cc819d09d60852072c8450c5a00dc03d80e5037220c4171819903b20ca408186f30dba215442e82df01e60a940788063041f14ac2d34103833a09f445c80f1833203cc15281e1041d0396418803700f606640ce819b0206173c0788063043a0b8c05386dd09ea2174423838101c908760cd88b904fa078203dc07b0ea1085e0ce81990336040c2e080f10c190856081807f02b901ee42f86d110ba1b4c00182df0332038c463830b09d60572000c07b00010846229800081eb03d400040cb81960002062c0c50001083e3138000841b0e6400040f381e60002105c4fb0001081658a8000839307240004203844600020fec239000107de4cd8000836706cc00041e9869a0002042c0850001078e2ae800080fb01f400041d983b200020f0c5a90001077e1f8800083bb095c00041db8db600020eac35f0001074e146800083a3182400041cd953a00020e3c4470001070e55b8000837f156400041b78bda00020d8c581000106b612780008347077c00041a1923a00020cfc1fd0001067616e80008337074c000419984f200020c9c39b0001063e1aa8000828f051c000418d86c200020c1c3a5000106061a5800082fb0744000417b87d6000204dc09b000105e60fb800080ff01fc000416f8a6600020b5c9af0001059e4e3800082c721ec00041618e3e00020aecb3f0001056e3d2800082b32ae40004155889200020a9cad50001053e56b8000829b2b04000413d9236000209dcabb000104e64f9800082632bd4000412f94b20002096c8c1000104a649c8000823f1624000411d90060002086c92d0001041e2fb8000820715d40004101839a000207dc5b30001006e00d83c681ef180c00040f187aa0002076c56d000103a61eb800081c715bc00040dd8ae20002069c5770001031e2bc8000817b006c2d240b18a9e0002054c5ff000102762da800080e717ec000405d8796000202cc3cf0001015e2db8000806f0164420859705da1c7402b800104f20b7449682b1006d015e38e8056806f000413c82dd03ba00dc2ba834b07ce0f54031840a8063000413c803080b3165c31440578002078c171827905ba24b4390807f084a14242378477055e002a022c00105c609e412f80f307fa046a01bc00105c609e416e81dd03a615d415483d5054a0c3430640318aea0f54094402d870204f2010c3a30001006e2ad8000802f0d140c1818d04f60304033821700ae091a007c29702cd000601080010062214a000c02d0d0200dc357800f0002213400d8017068a0a1407f8045108e03041bf800900aa016427f80030c1e08743ad823d0015016602a8247043a13fc024c48308490116418800f0002213400d8191002e0ba442080af006e21641898891058a1d7c3b2885511121dd444088150cae1b440f3820b10ba011432480e908aa02f2022c00f0002213400b8345050a0ba442088590476090c123885101d206e4102805913ae011201bc01b0b26217a00dc6810036003c000884d0b2e20c4007868f10b200044268037080e2174434881d11aa173c11d828f10a20eec00c401b8036012400b885f09da1cb2024c00f0002213457d885e8037211c42c801b00ba2104059889109ea1d7c2ea85e50eea0124340405d801e0004174884c8037003c42c8001109a20c40548597062227c43af87670eca22243ba88931102217c050885d13a21a04166865704a2068c02e801b02b6071c1e1836280bb21642ee85d100930a74188800f0d2e005c1b982cd0cae0944024401b801e0dcc42c8953003501260d180e280630bac01b80308013002430a86ad0d5601642124031801e1d44177885d002e203c024868105d20c0c4288031002e13dc2758649042a1092022c6fb084900c6420829b1062003c33c8017101e1a3c42c847b0a8a167c02e803100e2101c19580a70ebe1d9c3b288890eea20143818881158e01cc423849915ce080c0b182fb0d1a0414022407386e6231440a807305ed00c642c859f0a8a0a6c007868f002e0c1c1a286bd0062029c423875f0eca05541b988890eea22041b687c305ee2b1c039c0d103d6042c38b405d90b2167c2a2829b001e19e43478017096603641f087c10c3207ac02e806f01fe0d6c11f87f70ede1d7c3ef87a9045a160c30e867480df0cac2c28a830349017600b800f060e0d1435e85870349) (q (ReplayFast.packedGroup 6 0x1f34377878b0e3207042f18272804f00240df84c508e204ac2a881a8803f0514004401785d2009c41880290012007c007802703ba0fb424782b510a620c425b8841064e05c41fb8845089e252c14d80230ece1f544bd897501aa1c0c4498016804f002400f800f03ba20c4420802710aa1a0425880a7064e05c405d402780b206fc23681e30a0221f40b18027023900a615a8212803f0ad400f402183d2217200fc6d710ba007c004807301f604a40ee8afb060e0d244188841108a214c423819706e61d7c3b387750e06098200fc0590012015c2aa801580e6140c07184f1012d002642f82ef05d2007c00a8009004220c442083f7065600a442e8853108200ec42a8213095a11843b584c111ba1784423805106d21af41c6403b898a11c428081770aa2211c0d484f502561784062806280530024420832b003e20c41fb8853002a008422a80fb03ea1d9c4498ad310aa131423881890aa2000c00540218da21a3c00f8015001220c442e884110a60fdc22a832b03ea1d9c4348893103a2b4c46a88550b9e13140c480de803f000400f82770042005427b84cb09d6016402b8167081e00fc29181a90b1e10942e08158804300541058b1e803f00541058b1f099613dc27584710a02154421281a9035d006e15a844e802b0bbc174885f0012005441888410d0221540b8873c802b005442f401788c60614243804b009a01043c3801a802b0ba415a800100120fb400b8841065620bc418884510a605c451a844f053612dc00c894b12ea194423284630ece21a4011876d002a1c0c40e80d5030a04fc093801b00d61e243c68733024a044200bc8b900ae078c00482930da6140400b80130a560e2c0478314802f05cc287400985de0ba4004885f1062005c15a82b910ba01c4368802d00be05a200bc01710ba0644368807a802f02a411d400985de0ba4004400b8506013c033400985ca0004004809308f60fb4005885f106221044238053108a02bc25b809510861a540d589f1058a1b4c51a894b142e1b742ec85eb0ebe1954231876d0fd61ba420e878b0eea27dc3f988010f1e28541f18255017a160a005c0090126217c4188841108e02bc25b88910dba1d9c42e8893127e05ba004c00910be1b4c36e805b10b90026198809308f600241bd80210c26076c212801700ba007c33281c902fa034c00583b1022a021a004c33100ae0a140ec80c5001201fc21286ad022e00ec1be80288077000402b81fb0b1a082408c803b0015024e0498852818b076402b80f701c9025e05884248127217c02b805901261b740d0885c80030ad40004049837e031435a40378e9205fa00fc6bd06f60acc1c68935037a044c08a827b003e03d4066403182922652010c2b306f60cc41f24001800200dc27e8021033200c404b800109da00da018c001006e00c427e81bf050e13b409c84250d6a06341868101040603240ef4037800200dc426803110be01244c7403785d2217c177884510820a6c0108853000200c4024885d1062032c42884b9006e0cac2038019135221a41d98651103a1ac42e785e103a900de0658841004209240188001009221740168847006e178427a40cb9062210401888450002066416980cb0532017c3b68865080d032e0108270812f04e40ce816a806300043a8809701960bbc01840cb837e13b409c886a8063000404b84fd00420664018819d02d603162768138806320c40008097037e00840cc821305c207c419a84c5019600c433840bf819e03f204bc85f0da200043a8885d012e0674149808500420664001816a812f2174149800106050246080812e810f07cc17d4049854a0b7c024845502f206b408d404581520112028c5ab026d01260248199054a06dc031404985c606641528050806f00041a2803701ee041c024407b850a03fc04381a880030004048819902620ba45a9885c800b0cfc0e18b5a8003024403d800110ba2d4c05f807b012221040108853108a0a6c04b8851096a077c19380b301e204e4002884710820c9c010885301660a6c118841912f6252c3af80130ca21db43ba835b03521f0c03481b4817f024401088531082211414d809700f6214425a81df064e02cc0788139000a0b8c0cc8479039a05ec1d98133090d025e048807b000221740078b5280f7210403d884701d60c4401088530166211414d8005012203140788139083206640d180bf01da07c404b800a818b008442984a9096e2154062883081d70b4c4208005012206fc4228199001e213431680c510aa03ac210820516ad03ae010885309521d7c44487bd01d62d5a03dc02110a603cc4208091108a01ec42a821308c212a44188259119503ce048802110822114429807b001e215442680f3052e04e2079c199033604ec0dc83b3084222a42eb40f1833a066c0c981b907662b1416440ed85c211cc0e34005800a024203dc19903460b840f880cb00f6002a048c85f012217e2075c09505c6066415280eb0552079c1ef87c314ae0d6c18d409190be2c6445c82e3033a06641528293012218fc0f082a90a12083c1f340eb85c606641528752801f06fc1a481c3001d039602e80c680f70aec0e3403780420764142803703a9011608f8037845e092a018c4a1012e1012010c021028a0084072800110ba03c45a940218206217c03d80210062217407880ea8063) (ReplayFast.packedGroup 6 0xa005c46109cd000e1778002801300c452b4003856a0004418800f000600244288841108a0a6c00980a7002a214c005885f037e07743a383270ebe1d9c0a8888910aa04ac08481c10c65002e00088310012214400a88530972004c42088450536002c007800304da0cac00c822713520ef41098a170eda1fac3948463021214043d683ef004d00564208831002621140058003001e0004004885104da022442a84b307c2072c04a82eb080e0db43af835b0f7a28240f284968027000442088450536002c31a8831001e000c04a800910a209b41d085930052217c42383130026214c12484b916ea05443af876710aa222439784710a0227dc016812b0b1e199c28382cb094a093405f40138002003c2c9885f1082000c01488470626211414d800910a2002c2d0883104da0e8404481cb10aa12cc3e081ed002a1784009801b101625bc3b381410039004e00084b307c21a5418980130c9500562c9885f032a03fa005c2b51082003c42e80a110be20c4001800910a20e84422800b0652005405384070ece224c00f8853051e00644f486e5076a03e441485d90f15007e0008841001e028442f84070ebe2224001800910a209b4044885509660a4c01040159082003c42e80a110be002c1948845053620c40018095001221440148847002a214c147816916ea1d7c3b388890e5e27dc01681ff0255005600080030052211c420800f10ba028442f800b06522114418800910a209b41d08089039621541f084b3002a006c405876706e20dbc00ec72f01f9005641881cb10ba028442f88410156027c009875f003a20ac37240138002025444487bd0be627dc24a849703d6119c28e8af90fa1002e007885d0016000e17782b5000220c4420800910a2003c13688450006217c05081dd0b261144024885d0666211c00083730d2e168430d8327053602540fa81a510161d7c3b3886910aa033c06a80d10eea20943cd8221152a0a7c35d810b0a26146c45d849d0f96111425380990ddd000e00780130da22174001852903f9004e36880010d1e1abc4208845053620c4004885110ba004c20380a706561d7c3b3886911121cbc449881d005e215400f8853051e006446a89e903f200541d983bd076a05bc01585d906ea22f200fc00110ba0a4c007809d010a2114004826d003e12fc011884706b2231457380cf0c6e12740af8521073e078440d8424805f00043de80a7012a0f8406c84b3034a17d42f9849503f200541ba803303d611a44424023801e008c060845b000607f2011c001001e12fc1498085001209b400184eb014a07f421285230d56172c337849d116a0c1200fc85d0526027400481d9015205bc04d88c708b6007a009c85d05261a3c4208845053620c404a800910a2003c1d08013065201c44298249051e2dd43af87670eca22243ba88930eae27a4017884706e6231401189f705ee0a7c068810f006e1bb439d804700ea07042518236805f00045ba87670e5e1d7c444829b0742081c1ad80c1093229243e1806915420354312402d80020e841ad81a902120b5c0348625154100a6007802c804f0224238812b07ee199c5a6402186521abc1d080d900de0694303835905e6094a005c0a9013a026c0e981d908b606a400585150b36199406e401f800203a40fb804304ca09d200ac16d13fd004e04d845b013a0bbc07f834507060082007c2ef0026002442888410c6a00544188687004e07740078451064e05c400f8847004700044208681053620c400d802312e21d7c068803500662224092802b0dde0b540dd81a6803f06fc199838115f6007c09c402791ca004e15a8219004e21740df801500e61ad404e829303fa18fc1d484330a8621f421280130425009e17782b500022174420883100122144343801510be09b4422829b004e0cac0538171080e02ec01189710ebe1d9c42a80cf006622243ec850102120274149801303c218fc0fe85430882109429a84310a26053c25240278002217c420801510ba009c1948845053620c400488510d0e027402d88470d2a00a43af876710d21cbc449881d113600bc42984d7049205a406d803b142e28d405689e9085214042ec845f0caa0c8c36c403b80022104194884510a21a1c418826d10a6135c1248169146a121c280845f07ea2774250402f852618fc0fe854304fa01e2014c09d10be210442e8027065221144188b7512c2214c0dc81f704fa07840ae80c6804f0d1404e8021804e008200bc16b086e038a00ac6d7002a002458c885d00e6077400b8afb05de00044208847053a0c9c059885d10a212d423d826d09ae20c43cc841911ba1d9c22f809d1126056c0174021801221741498028802b0ad41778b19007621044188853108a029c0b886d70002002442884bb04da2174010809d00e60a4c2788503066600543228847091211741b98061117e020429880cf167900ee58c83490dae0082014c1d910ba0274022402780020a4c0048345015205bc0ec824b01d2090c02a82cf00860822004c2ef0011007e27287ed0002108c05b4017837e0d24045400985d20ad400088410012005c0248333108e0a742c981dd064e025400f88530142217441883f707da211422781650ebe1d94434885511121dd4412808d0eae0884013881513ee186c34b837303da07ac35d81cf05ee042c28d87cb0f92))) (q (ReplayFast.packedGroup 5 0x2a004c013001e210442280010006001402987671126009c02481bf00ae1c0435980b1027a03741d981cd005e0aec22f804105a219c2003c0130002000c27e8841108a0a6c0a580950b2607440138053108e1d7c3b3870106ba22243ba8893016216ec0eb803b007e01f40b083b300ae00bc01a865100860034160400380261b8c0078013000e00040df885d00e61ad40508841108a0a6c0a5809d0012009c029805b02ea017c3b3886910aa1c0c3c185010006049c0c3885100c600f400b8105006e08943368051060a0d6c40583a70286004439183b88013003c04e885d00e62d6c2a180ef03ed001e0098001037e217403986b50142211442083510e62019442340018026217c36f8013001e217400d885f108a210404e80250056214400e8001004e014c3b3889300b2215402a85010436005437e8425123e0212000c013001e21740128851013a210414d814b012a007c42a8041006600a4023804f006200843c0876d0f7e1e5c0268513000e211c34a835d03ae000401d826f0dea1d843e88077001200e426d83d30ef20bda003c00f06d2008c00340218026210414d814b10ca21d440c842100ba00b40dc83b3008a031c329889a800f00842cd80070202012a010c00f06d2008c2cd858f0042198c09a81cd022a0c12011c00f00260d6c1ca839302ae0002010c00f06d2166c2c78663029a04d40f081170609007e007806110ba0154238821b090616bc212401d803a008a00dc01b10bd0076054816f101e0082005c00b003d0026004801e802f007400b403d803a0242001c0030105000601e800080cb007c0368000802b039c00a4063803a0832030c18b0029017e001812080bb028c00f405b8df2007a02cc481003d0156263801480a72bdc00f405184b2007a008c01101c2007a027ca17003d01360008903003d012e00e8154808f25ec00f4045876a007a021c465003d0106230801e807f07b4000403b83d6000201cc57d000100de25a801e806b00741ec40338956007a018c0b5003d00be242801e805b11fc00f402b84da0002014c3e10001009e059801e80470074011816e804b0054032891f0605008e310809a8043005400081d9007200941228208803f214c00ec0210006213442f86df003e005442e801d018602e4108809d039a13ac0d8401f8006213442f86df0006005400e84eb10ba07843a884cd013a007c0a9815d0a8608040524021803a051200fc015003a13ac26681f70362057450d401d80062d4c001801b10be1d4442e807310fa140c0588543033e027421d401b8dc2004a00cc123002300440094015800618b2009c0031099003e3a8800385d2) (q (ReplayFast.packedGroup 1 0x1402f8592800b004c0078001000606fc42288410296001401380090056002c42a805508e2035c095400b802600244288841108a0004002814b0066) (ReplayFast.packedGroup 0 0x19056a00040018049000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h110 h122 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 (R u84 Z1007 84) 92),Z1845,Z2793⟩,⟨(R u71 Z368 71),(R u84 Z1215 84),(R (R Z2140 u46 46) u58 58),(R u121 Z3036 121)⟩,⟨(R Z572 u28 28),Z1497,(R u110 Z2371 110),Z3336⟩,⟨Z785,Z1583,Z2613,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,(R u101 Z1892 101),Z2833⟩,⟨Z444,(R u57 Z1245 57),Z2220,(R u121 Z3137 121)⟩,⟨Z652,Z1514,Z2409,Z3424⟩,⟨(R u1 Z814 1),Z1606,Z2653,Z3665⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4031 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1123,Z2011,(R Z2909 u128 128)⟩,⟨Z479,(R Z1309 u28 28),Z2251,Z3256⟩,⟨(R u7 Z713 7),Z1538,(R Z2486 u128 128),Z3454⟩,⟨Z881,Z1729,(R u101 Z2729 101),Z3721⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4166 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨(R Z515 u3 3),Z1393,(R u110 (R u101 Z2307 101) 110),(R u64 Z3280 64)⟩,⟨Z754,Z1556,(R Z2562 u58 58),Z3564⟩,⟨Z907,Z1773,Z2768,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1019 84),Z1853,Z2797⟩,⟨(R u1 Z398 1),(R u84 Z1221 84),(R u110 Z2154 110),(R u121 Z3040 121)⟩,⟨Z605,Z1501,(R u110 Z2375 110),Z3351⟩,⟨Z794,Z1588,Z2619,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3888,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u37 Z1911 37),Z2839⟩,⟨Z453,(R u57 Z1253 57),Z2224,(R u121 Z3144 121)⟩,⟨(R Z676 u46 46),Z1518,Z2418,Z3433⟩,⟨(R u65 Z843 65),(R u92 Z1633 92),Z2676,Z3675⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,Z1127,Z2029,(R u57 Z2920 57)⟩,⟨Z485,(R Z1313 u58 58),Z2258,(R Z3260 u128 128)⟩,⟨(R u7 Z723 7),Z1542,(R u57 Z2499 57),Z3469⟩,⟨(R u84 Z891 84),Z1749,(R u101 Z2738 101),Z3752⟩⟩,⟨⟨Z334,Z1182,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨Z529,(R u92 (R u84 Z1431 84) 92),(R u101 Z2320 101),Z3318⟩,⟨Z764,Z1560,(R Z2567 u58 58),Z3570⟩,⟨Z928,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2772,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,Z1866,Z2802⟩,⟨(R u65 Z418 65),(R u84 Z1225 84),Z2191,(R u57 Z3110 57)⟩,⟨(R Z625 u5 5),Z1506,(R u110 Z2380 110),Z3375⟩,⟨Z800,Z1592,Z2642,Z3647⟩⟩,⟨⟨⟨Z154,(R (R Z3957 u60 60) u124 124),Z154,Z154⟩,Z1088,(R u101 Z1932 101),(R Z2855 u103 103)⟩,⟨Z458,(R u121 Z1271 121),Z2230,(R (R Z3183 u46 46) u58 58)⟩,⟨(R u110 Z682 110),Z1529,(R Z2432 u103 103),Z3439⟩,⟨(R u65 Z851 65),(R Z1656 u128 128),(R u84 Z2683 84),Z3707⟩⟩,⟨⟨⟨Z285,(R (R Z4111 u60 60) u124 124),Z285,Z285⟩,(R u7 Z1141 7),Z2051,(R u57 Z2924 57)⟩,⟨Z496,Z1341,Z2267,(R u64 Z3266 64)⟩,⟨(R u71 Z739 71),Z1546,(R u121 Z2523 121),Z3505⟩,⟨Z897,Z1753,Z2754,Z3757⟩⟩,⟨⟨(R u7 Z340 7),Z1197,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z540 u67 67),(R (R u92 Z1443 92) u124 124),(R u110 Z2361 110),Z3324⟩,⟨Z771,Z1565,(R Z2589 u122 122),Z3578⟩,⟨(R u84 Z947 84),Z1827,Z2781,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1053,Z1870,Z2807⟩,⟨(R u65 Z431 65),Z1235,Z2201,(R u57 Z3123 57)⟩,⟨Z637,Z1510,Z2401,Z3386⟩,⟨Z805,Z1598,Z2646,Z3656⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4002,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1103,(R u101 Z1937 101),Z2888⟩,⟨Z470,(R u121 Z1279 121),Z2238,(R u64 Z3221 64)⟩,⟨(R u110 Z697 110),Z1533,(R u110 Z2463 110),Z3446⟩,⟨Z864,Z1725,(R u84 Z2692 84),Z3713⟩⟩,⟨⟨⟨Z293,(R (R Z4155 u60 60) u124 124),Z293,Z293⟩,(R u71 Z1163 71),Z2056,(R u57 Z2928 57)⟩,⟨Z503,(R Z1364 u28 28),Z2276,(R u64 Z3273 64)⟩,⟨(R u71 Z746 71),Z1551,(R Z2537 u97 97),Z3545⟩,⟨(R u84 Z903 84),(R Z1760 u97 97),Z2762,Z3762⟩⟩,⟨⟨(R u71 Z362 71),(R u84 Z1209 84),(R Z2112 u97 97),(R u57 Z3012 57)⟩,⟨(R Z567 u28 28),Z1475,(R u110 Z2367 110),Z3331⟩,⟨Z776,Z1579,(R Z2593 u122 122),Z3593⟩,⟨Z958,Z1841,Z2788,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3830,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z1008 84),Z1849,Z2794⟩,⟨(R u71 Z369 71),Z1217,(R Z2141 u58 58),(R u121 Z3037 121)⟩,⟨Z594,Z1498,(R u110 Z2372 110),Z3337⟩,⟨Z787,Z1584,Z2615,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1070 u69 69),(R u101 Z1901 101),Z2834⟩,⟨Z450,(R u57 Z1248 57),Z2221,(R u121 Z3138 121)⟩,⟨Z654,Z1515,Z2411,Z3425⟩,⟨(R u1 Z823 1),(R u64 Z1610 64),Z2659,Z3666⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4034,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1124,Z2022,(R Z2910 u128 128)⟩,⟨Z481,(R (R Z1310 u28 28) u58 58),Z2253,Z3257⟩,⟨(R u7 Z716 7),Z1539,Z2488,Z3456⟩,⟨Z882,Z1732,(R u101 Z2732 101),Z3722⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4167,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨(R Z519 u3 3),(R u92 (R u84 Z1422 84) 92),(R u110 (R u101 Z2310 101) 110),(R u64 Z3284 64)⟩,⟨Z758,Z1557,(R Z2563 u58 58),Z3566⟩,⟨Z908,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2769,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3840,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1023,Z1854,Z2798⟩,⟨(R u1 Z402 1),Z1222,(R u110 Z2161 110),(R u121 Z3041 121)⟩,⟨Z609,Z1503,(R u110 Z2376 110),Z3352⟩,⟨Z797,Z1589,Z2620,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3889,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1077,(R u37 Z1912 37),Z2841⟩,⟨Z454,(R u121 Z1265 121),Z2225,(R u121 Z3149 121)⟩,⟨(R Z677 u46 46),Z1519,Z2420,Z3434⟩,⟨(R u65 Z845 65),Z1634,(R u84 Z2677 84),Z3701⟩⟩,⟨⟨⟨Z264,Z4075,Z264,Z264⟩,Z1128,Z2048,(R u57 Z2921 57)⟩,⟨Z487,(R (R Z1314 u28 28) u58 58),Z2260,(R Z3261 u128 128)⟩,⟨(R u7 Z725 7),Z1543,(R u57 Z2503 57),Z3477⟩,⟨(R u84 Z892 84),Z1750,(R u101 Z2742 101),Z3753⟩⟩,⟨⟨(R u7 Z335 7),Z1184,(R Z2086 u33 33),(R u121 Z2942 121)⟩,⟨Z532,(R u92 Z1432 92),(R u110 Z2356 110),Z3319⟩,⟨Z768,Z1562,Z2573,Z3572⟩,⟨Z932,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2773,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,Z1867,Z2803⟩,⟨(R u65 Z421 65),(R u84 Z1226 84),Z2193,(R u57 Z3111 57)⟩,⟨Z628,Z1507,Z2382,Z3382⟩,⟨Z802,Z1594,Z2643,Z3651⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,Z1092,(R u110 (R u101 Z1933 101) 110),(R Z2858 u103 103)⟩,⟨Z459,(R u121 Z1274 121),Z2232,(R u110 Z3204 110)⟩,⟨Z684,Z1530,Z2435,Z3441⟩,⟨(R u65 Z854 65),Z1712,Z2685,Z3708⟩⟩,⟨⟨⟨Z286,(R (R Z4137 u60 60) u124 124),Z286,Z286⟩,(R u7 Z1146 7),Z2053,(R u57 Z2925 57)⟩,⟨Z497,Z1352,(R Z2272 u124 124),(R u64 Z3267 64)⟩,⟨(R u71 Z740 71),Z1547,(R u121 Z2525 121),Z3524⟩,⟨Z899,Z1754,Z2757,Z3758⟩⟩,⟨⟨(R u7 Z341 7),Z1198,(R u121 Z2102 121),Z2999⟩,⟨(R Z541 u67 67),Z1447,(R u110 Z2362 110),Z3325⟩,⟨Z772,Z1566,Z2590,Z3579⟩,⟨(R u84 Z948 84),Z1828,Z2783,Z3793⟩⟩⟩,⟨⟨⟨⟨Z61,Z3875,Z61,Z61⟩,Z1054,(R u37 Z1875 37),Z2811⟩,⟨Z440,(R u57 Z1239 57),Z2217,(R u57 Z3124 57)⟩,⟨Z641,Z1511,(R Z2404 u39 39),Z3388⟩,⟨Z806,Z1600,Z2647,Z3658⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4013,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1104,(R u101 Z1938 101),Z2889⟩,⟨Z472,(R u121 Z1280 121),Z2241,Z3237⟩,⟨(R u110 Z698 110),Z1534,Z2470,Z3449⟩,⟨Z869,Z1726,Z2700,Z3715⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4159 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1165 71),Z2057,(R (R u57 Z2929 57) u58 58)⟩,⟨Z509,(R Z1365 u28 28),(R u37 Z2291 37),(R u64 Z3274 64)⟩,⟨(R u71 Z748 71),Z1553,Z2541,Z3546⟩,⟨(R u84 Z904 84),(R Z1761 u97 97),Z2764,Z3763⟩⟩,⟨⟨(R u71 Z364 71),Z1210,Z2117,(R u57 Z3013 57)⟩,⟨(R Z569 u28 28),Z1494,(R u110 Z2368 110),Z3332⟩,⟨Z777,Z1580,Z2594,Z3610⟩,⟨(R Z969 u67 67),Z1842,Z2790,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z1011 84) 92),Z1850,Z2795⟩,⟨(R u71 Z370 71),(R u84 Z1219 84),(R (R Z2142 u46 46) u58 58),(R u121 Z3038 121)⟩,⟨Z599,Z1499,(R u110 Z2373 110),Z3338⟩,⟨Z788,Z1585,Z2616,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2836⟩,⟨Z451,(R u57 Z1250 57),Z2222,(R u121 Z3142 121)⟩,⟨Z673,Z1516,Z2414,Z3427⟩,⟨(R u1 Z830 1),(R u64 Z1616 64),(R (R Z2673 u20 20) u60 60),Z3668⟩⟩,⟨⟨⟨Z247,(R (R Z4047 u60 60) u124 124),Z247,Z247⟩,Z1125,Z2023,(R Z2911 u128 128)⟩,⟨Z483,(R (R Z1311 u28 28) u58 58),Z2254,(R Z3258 u128 128)⟩,⟨(R u7 Z720 7),Z1540,(R u57 Z2490 57),Z3458⟩,⟨Z883,(R Z1734 u33 33),(R u101 Z2734 101),Z3724⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1174 71),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z523,(R u92 (R u84 Z1425 84) 92),(R u110 (R u101 Z2311 101) 110),(R u64 (R Z3289 u60 60) 64)⟩,⟨Z759,Z1558,(R Z2565 u58 58),Z3568⟩,⟨Z909,Z1799,Z2770,Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3841,Z35,Z35⟩,Z1025,Z1861,Z2799⟩,⟨Z410,Z1223,(R Z2167 u122 122),Z3105⟩,⟨(R Z620 u5 5),Z1504,(R u110 Z2377 110),Z3372⟩,⟨Z798,Z1590,Z2637,Z3635⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1079,(R u37 Z1915 37),Z2843⟩,⟨Z455,(R u121 Z1268 121),Z2227,(R u121 Z3150 121)⟩,⟨(R Z678 u46 46),Z1520,Z2427,Z3436⟩,⟨(R u65 Z847 65),(R u92 Z1637 92),Z2679,Z3703⟩⟩,⟨⟨⟨Z267,(R (R Z4076 u60 60) u124 124),Z267,Z267⟩,Z1129,Z2049,(R u57 Z2922 57)⟩,⟨Z490,Z1322,Z2262,(R Z3262 u128 128)⟩,⟨Z728,Z1544,(R u121 Z2516 121),Z3500⟩,⟨(R u84 Z894 84),Z1751,Z2748,Z3754⟩⟩,⟨⟨(R u7 Z337 7),Z1191,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨Z535,(R u92 (R u84 Z1434 84) 92),(R u110 Z2358 110),Z3321⟩,⟨Z769,Z1563,Z2586,Z3574⟩,⟨Z935,Z1818,Z2776,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1046 u5 5),Z1868,Z2804⟩,⟨(R u65 Z424 65),(R u84 Z1227 84),Z2194,(R u57 Z3112 57)⟩,⟨Z631,Z1508,Z2383,Z3384⟩,⟨Z803,Z1595,Z2644,Z3652⟩⟩,⟨⟨⟨Z159,(R (R Z3977 u60 60) u124 124),Z159,Z159⟩,Z1098,(R u101 Z1934 101),Z2859⟩,⟨Z460,(R u121 Z1276 121),Z2234,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u110 Z685 110),Z1531,(R Z2457 u46 46),Z3443⟩,⟨(R u65 Z856 65),Z1723,(R u84 Z2686 84),Z3710⟩⟩,⟨⟨⟨Z287,(R (R Z4144 u60 60) u124 124),Z287,Z287⟩,(R u7 Z1149 7),Z2054,(R u57 Z2926 57)⟩,⟨Z499,Z1358,(R Z2273 u124 124),(R u64 Z3268 64)⟩,⟨(R u71 Z742 71),Z1549,(R u121 Z2529 121),Z3530⟩,⟨(R u84 Z901 84),Z1755,Z2758,Z3759⟩⟩,⟨⟨(R u7 Z342 7),Z1202,(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨(R Z544 u67 67),Z1469,(R u110 Z2365 110),Z3327⟩,⟨Z774,Z1571,(R Z2591 u122 122),Z3589⟩,⟨(R u84 Z950 84),Z1834,Z2784,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2817⟩,⟨Z441,(R u57 Z1242 57),Z2218,(R u121 Z3132 121)⟩,⟨Z644,Z1512,(R Z2406 u39 39),Z3390⟩,⟨Z807,Z1604,Z2648,Z3661⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4014 u60 60) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1113,(R u110 (R u101 Z1939 101) 110),(R Z2906 u128 128)⟩,⟨Z473,Z1282,(R Z2248 u60 60),Z3252⟩,⟨Z699,Z1535,(R u110 Z2472 110),Z3451⟩,⟨Z871,Z1727,(R u37 Z2710 37),Z3716⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4162 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),(R Z2059 u103 103),(R u121 Z2935 121)⟩,⟨Z512,(R u92 Z1373 92),(R u37 Z2294 37),(R u64 Z3278 64)⟩,⟨(R u71 Z749 71),Z1554,Z2544,Z3547⟩,⟨(R u84 Z905 84),(R Z1763 u97 97),Z2765,Z3764⟩⟩,⟨⟨(R u71 Z365 71),Z1212,Z2126,(R u57 Z3014 57)⟩,⟨(R Z570 u28 28),Z1495,(R u110 Z2369 110),Z3333⟩,⟨Z778,Z1581,Z2598,Z3613⟩,⟨(R u92 (R u84 Z1001 84) 92),Z1843,Z2791,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z1013 84) 92),Z1852,Z2796⟩,⟨Z386,(R u84 Z1220 84),(R (R Z2143 u46 46) u58 58),(R u121 Z3039 121)⟩,⟨Z602,Z1500,(R u110 Z2374 110),Z3339⟩,⟨Z791,Z1586,Z2618,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1075 u69 69),Z1905,Z2837⟩,⟨Z452,(R u57 Z1251 57),Z2223,(R u121 Z3143 121)⟩,⟨(R Z675 u46 46),Z1517,Z2415,Z3432⟩,⟨Z833,(R Z1627 u28 28),Z2674,Z3670⟩⟩,⟨⟨⟨Z259,(R (R Z4062 u60 60) u124 124),Z259,Z259⟩,Z1126,Z2028,(R u57 Z2919 57)⟩,⟨Z484,(R (R Z1312 u28 28) u58 58),Z2256,(R Z3259 u128 128)⟩,⟨(R u7 Z722 7),Z1541,(R u57 Z2493 57),Z3465⟩,⟨Z884,(R Z1735 u33 33),(R u101 Z2736 101),Z3732⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1175 71),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨Z526,(R u92 (R u84 Z1428 84) 92),(R u101 Z2317 101),Z3317⟩,⟨Z761,Z1559,(R Z2566 u58 58),Z3569⟩,⟨Z917,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2771,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,Z1865,Z2800⟩,⟨(R u65 Z415 65),Z1224,Z2170,(R u57 Z3106 57)⟩,⟨(R Z621 u5 5),Z1505,(R u110 Z2379 110),Z3373⟩,⟨Z799,Z1591,Z2641,Z3644⟩⟩,⟨⟨⟨Z152,Z3951,Z152,Z152⟩,Z1083,(R Z1931 u46 46),Z2850⟩,⟨Z456,(R u121 Z1270 121),Z2228,Z3158⟩,⟨Z680,Z1528,(R Z2430 u103 103),Z3437⟩,⟨(R u65 Z849 65),(R u92 Z1638 92),(R u84 Z2680 84),Z3706⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4077,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1132 7),Z2050,(R u57 Z2923 57)⟩,⟨Z493,(R Z1339 u122 122),Z2264,Z3263⟩,⟨(R u71 Z736 71),Z1545,(R u121 Z2519 121),Z3501⟩,⟨Z895,Z1752,Z2753,Z3756⟩⟩,⟨⟨(R u7 Z339 7),Z1196,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨Z538,(R u92 (R u84 Z1437 84) 92),(R u110 Z2359 110),Z3322⟩,⟨Z770,Z1564,(R Z2588 u122 122),Z3577⟩,⟨(R (R Z940 u3 3) u20 20),Z1822,Z2780,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1051,Z1869,Z2806⟩,⟨(R u65 Z427 65),Z1228,Z2195,(R u57 Z3118 57)⟩,⟨Z635,Z1509,Z2389,Z3385⟩,⟨Z804,Z1597,Z2645,Z3653⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3978,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1102,(R u110 (R u101 Z1936 101) 110),Z2886⟩,⟨Z467,(R u121 Z1277 121),Z2236,Z3211⟩,⟨(R u110 Z694 110),Z1532,(R u110 Z2462 110),Z3445⟩,⟨Z859,Z1724,(R u84 Z2689 84),Z3712⟩⟩,⟨⟨⟨Z290,(R (R Z4150 u60 60) u124 124),Z290,Z290⟩,(R u71 Z1158 71),Z2055,(R u57 Z2927 57)⟩,⟨Z500,(R Z1363 u28 28),(R Z2275 u124 124),(R u64 Z3272 64)⟩,⟨(R u71 Z745 71),Z1550,(R u121 Z2532 121),Z3531⟩,⟨(R u84 Z902 84),Z1758,Z2760,Z3760⟩⟩,⟨⟨(R u7 Z343 7),(R Z1205 u20 20),(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨Z546,Z1470,(R u110 Z2366 110),Z3328⟩,⟨Z775,Z1577,(R Z2592 u122 122),Z3591⟩,⟨(R u84 Z952 84),Z1839,Z2786,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1060,(R u101 Z1891 101),(R Z2830 u39 39)⟩,⟨Z443,(R u57 Z1244 57),Z2219,(R u121 Z3136 121)⟩,⟨(R Z647 u69 69),Z1513,(R Z2408 u39 39),Z3401⟩,⟨Z810,Z1605,Z2650,Z3663⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4025,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1121,(R u110 (R u101 Z1940 101) 110),(R Z2907 u128 128)⟩,⟨Z477,Z1288,Z2250,Z3255⟩,⟨Z705,Z1536,(R u110 Z2476 110),Z3452⟩,⟨Z873,Z1728,Z2722,Z3718⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4165 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1169 71),Z2064,(R u121 Z2936 121)⟩,⟨(R Z514 u3 3),Z1379,(R u110 (R u101 Z2304 101) 110),(R u64 Z3279 64)⟩,⟨(R u71 Z751 71),Z1555,Z2548,Z3563⟩,⟨(R u84 Z906 84),Z1765,Z2766,Z3775⟩⟩,⟨⟨(R u71 Z367 71),(R u84 Z1213 84),(R (R Z2138 u46 46) u58 58),(R u57 Z3015 57)⟩,⟨(R Z571 u28 28),Z1496,(R u110 Z2370 110),Z3335⟩,⟨Z782,Z1582,Z2604,Z3614⟩,⟨(R u92 (R u84 Z1005 84) 92),Z1844,Z2792,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
