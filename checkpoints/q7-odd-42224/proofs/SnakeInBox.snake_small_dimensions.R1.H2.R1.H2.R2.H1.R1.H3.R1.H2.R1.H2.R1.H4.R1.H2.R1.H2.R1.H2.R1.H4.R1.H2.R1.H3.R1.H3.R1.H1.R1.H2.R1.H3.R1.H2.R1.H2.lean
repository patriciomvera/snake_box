import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2425683 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (lf 12013854883) (lf 125908377215173) (lf 8302034753247350751392)) (node (node (lf 86321394720901) (lf 1597447) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824393) (lf 14027432133) (lf 57731273269289)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 3288670225) (lf 9003002018649834406036) (lf 1144045712696983758)) (node (node (lf 102815008776339) (lf 13422420040) (lf 102815008776339) (lf 102815008776339)) (lf 1532061) (lf 16846119067) (lf 8523833403))) (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (lf 6778298373) (lf 7896134315035445444742) (lf 15504007331)) (node (node (lf 2214731789) (lf 15435874311) (lf 2214731789) (lf 2214731789)) (lf 1400875) (lf 1712209) (lf 128108541542568)) (node (node (lf 87421443301523) (lf 125355869110316) (lf 87421443301523) (lf 87421443301523)) (lf 3959840787) (lf 8191327264458147414166) (lf 974931)) (node (node (lf 2214846487) (lf 15302516836) (lf 2214846487) (lf 2214846487)) (lf 69823216672799) (lf 121510733455517) (lf 17249050869))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (lf 30239724216359) (lf 128107132035269) (lf 9003074085041039229092)) (node (node (lf 7674638256168252833928) (lf 116558433779736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926403964965) (lf 1728595) (lf 1941613)) (node (node (lf 18143619768329) (lf 139650191573046) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 6510288981) (lf 2023635)) (node (node (lf 14966841503) (lf 16913186902) (lf 14966841503) (lf 14966841503)) (lf 1564833) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 127005875298467) (lf 1679555) (lf 9076870068535266394310)) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 414379549934632980) (lf 1135037413930401964)) (node (node (lf 119307817394313) (lf 1597519) (lf 119307817394313) (lf 119307817394313)) (lf 9076653869361651826838) (lf 119311307448473) (lf 974903)) (node (lf 10805813401) (lf 1859779) (lf 140202699579551) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 117111747289221) (lf 9445746396616225063072)) (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (lf 128104447402121) (lf 13758931085) (lf 7047258185)) (node (node (lf 702645114753925252) (lf 16912810024) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879686313) (lf 1761367) (lf 7449976937)) (node (node (lf 981886983952629915) (lf 123158724870216) (lf 981886983952629915) (lf 981886983952629915)) (lf 1417373) (lf 53332555816989) (lf 16980599019))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 5435957257) (lf 17046683655) (lf 5435957257) (lf 5435957257)) (lf 10994736874783114616866) (lf 6510223433) (lf 7449976939)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 9076798001593970114710) (lf 1007667)) (node (node (lf 6375596059) (lf 2064591) (lf 6375596059) (lf 6375596059)) (lf 17114325179) (lf 139103322218701) (lf 16980549853))) (node (node (node (lf 1630343) (lf 3244381) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 8560262142083443769540) (lf 9003074085041038983332)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 486415151055273996) (lf 6107619411) (lf 7315693645)) (node (node (lf 396334361072549896) (lf 12482895930) (lf 396334361072549896) (lf 396334361072549896)) (lf 531454995955236886) (lf 6510288969) (lf 2056371)) (node (node (lf 53328528793625) (lf 16913268832) (lf 53328528793625) (lf 53328528793625)) (lf 1450145) (lf 53332690001951) (lf 9445881521099733975230))) (node (node (node (lf 110511187370117) (lf 10200743943) (lf 110511187370117) (lf 110511187370117)) (lf 8486322024707295297670) (lf 1925327) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 119311307530437) (lf 7449960495)) (node (node (lf 7969822186296669536392) (lf 14362001475) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 1008925627771322520) (lf 7986798679)) (node (lf 123705863905425) (lf 55531042054213) (lf 1843297) (lf 3293443)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 128104447385737) (lf 663631) (lf 860201)) (node (node (lf 47830433718291) (lf 11543273516) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 52232641372183) (lf 7449747505)) (node (node (lf 18143888236565) (lf 139651399532616) (lf 18143888236565) (lf 18143888236565)) (lf 138550948757660) (lf 53332555702301) (lf 17114816731))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 44535120437257) (lf 486445941139210276)) (node (node (lf 2951695242168969035784) (lf 94568200896536) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129204361715875) (lf 101553310987325458780586000) (lf 4501501009324950700074)) (node (node (lf 118209782210711) (lf 12214460470) (lf 118209782210711) (lf 118209782210711)) (lf 409620) (lf 48934106603545) (lf 549504032302579762)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 17114325167) (lf 121510330736797) (lf 69827243663423))) (node (node (node (lf 40134925950981) (lf 3244383) (lf 40134925950981) (lf 40134925950981)) (lf 96218610196643) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (lf 8707655931444491223180) (lf 14698586323) (lf 139104127639781)) (node (node (lf 101715094462613) (lf 123157785346106) (lf 101715094462613) (lf 101715094462613)) (lf 100617327796375) (lf 123709622509781) (lf 9224480056518695862450)) (node (node (lf 10625473221738958618640) (lf 139653278580836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1597507) (lf 105784551419033653416149022) (lf 141304359002337))) (node (node (node (lf 110512261177481) (lf 11274616839) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 1053962173398220994) (lf 7047274597)) (node (node (lf 1946329093) (lf 100066832859176) (lf 1946329093) (lf 1946329093)) (lf 16040452263) (lf 117112149942421) (lf 69826438324327)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 549473243359494186) (lf 6376087579) (lf 17114783959)) (node (lf 2617548835) (lf 55531042021381) (lf 436900847076180000) (lf 3211529)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (lf 6778331173) (lf 98530627489893313900199942) (lf 15504023779)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 8560081976655523119240) (lf 1712335) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 13892943916) (lf 47832446984211) (lf 47832446984211)) (lf 417811) (lf 4353854988144777674774) (lf 60480119504944)) (node (node (lf 414348759850450956) (lf 14362992726) (lf 414348759850450956) (lf 414348759850450956)) (lf 69823216705591) (lf 123709890978005) (lf 17249050875))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 1026915284316102788) (lf 3837319128084159971336) (lf 130307766132933)) (node (node (lf 11879456905) (lf 13087473688) (lf 11879456905) (lf 11879456905)) (lf 1053944578930204834) (lf 123709085524113) (lf 16040943843)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 5973401673) (lf 2007251)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 140200551833759) (lf 9298167940976811344028) (lf 572024230805094462))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (lf 127005338443943) (lf 876621) (lf 4353927054535982366758)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 14698569875) (lf 139104127590573)) (node (node (lf 119307280507017) (lf 139650460008506) (lf 119307280507017) (lf 119307280507017)) (lf 7010591510958326464662) (lf 123709622509721) (lf 2023543)) (node (lf 10805829785) (lf 811075) (lf 140202833862871) (lf 141304291885280))) (node (node (node (lf 7379454313395251101828) (lf 12214255623) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277356552) (lf 6241755205) (lf 7047274569)) (node (node (lf 83418980732527781374738436) (lf 109962437656616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719405) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 2064451) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4501284809600976371738) (lf 14967070931) (lf 16577650871)) (node (lf 11208532131) (lf 97926681115943859833552900) (lf 123709890961617) (lf 3244303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013887651) (lf 117111478853765) (lf 9445746397716005191840)) (node (node (lf 918820095555379332) (lf 1105987) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289447) (lf 14832771277) (lf 860261)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 11215841098488869093392) (lf 9002984002601856041108) (lf 1076488969238724782)) (node (node (lf 120407194820755) (lf 13893173320) (lf 120407194820755) (lf 120407194820755)) (lf 2072763) (lf 9224371956933029675162) (lf 8255266875))) (node (node (node (lf 4630683653) (lf 3277119) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 15772442787)) (node (node (lf 5435957261) (lf 15436144742) (lf 5435957261) (lf 5435957261)) (lf 32438747504683) (lf 53331750395977) (lf 128108541313192)) (node (node (lf 100615582834835) (lf 126455380754476) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 9076798002144061571222) (lf 974899)) (node (node (lf 4228128799) (lf 15435874383) (lf 4228128799) (lf 4228128799)) (lf 11732412989545260630046) (lf 123709890928845) (lf 17249050861))) (node (node (node (lf 1122439) (lf 3277139) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 114912455598217) (lf 8707908163813707907236)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 59926672416805) (lf 5839167571) (lf 7315742821)) (node (node (lf 18143619751945) (lf 12482797626) (lf 18143619751945) (lf 18143619751945)) (lf 279253416822489110) (lf 53332287332377) (lf 2023603)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2105535) (lf 53332690034775) (lf 140204578824415))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 1794253) (lf 9076870068535266394278)) (node (node (lf 5704425491) (lf 117658213859356) (lf 5704425491) (lf 5704425491)) (lf 11879702695) (lf 396363501956268052) (lf 1957999)) (node (node (lf 6789122479188201341064) (lf 1695939) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653868811560468630) (lf 123709622395033) (lf 8523800679)) (node (lf 123705863938193) (lf 1613893) (lf 8265145767599913156766) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 125907840311429) (lf 1859683)) (node (node (lf 9961593105864873607174) (lf 647175) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121808009) (lf 15906611405) (lf 7047258153)) (node (node (lf 954848892909928580) (lf 139649252048936) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879686289) (lf 52232775721043) (lf 7449976913)) (node (node (lf 981886983818403986) (lf 125357748158536) (lf 981886983818403986) (lf 981886983818403986)) (lf 2072749) (lf 51133398294557) (lf 16980599003))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 40136939708425) (lf 486445941139456068)) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (lf 102815948431523) (lf 53331750363153) (lf 7449960547)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 1777753) (lf 811091)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 12819292335) (lf 123709890863261) (lf 16980484317))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 10403094675) (lf 16912678936) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 5839151123) (lf 7315693613)) (node (node (lf 396334361072533512) (lf 13893058618) (lf 396334361072533512) (lf 396334361072533512)) (lf 531458844581478422) (lf 53332287234073) (lf 1859795)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 2105521) (lf 69825498701855) (lf 9445881521099197104318))) (node (node (node (lf 110512261111941) (lf 10201653272) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 1794243) (lf 9076870067985174806694)) (node (node (lf 1677893637) (lf 16912711708) (lf 1677893637) (lf 1677893637)) (lf 12819226795) (lf 119311307530389) (lf 8523735143)) (node (node (lf 7969822190145161576584) (lf 14362894422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 1794139) (lf 7986798647)) (node (lf 15100813465) (lf 46734143692805) (lf 53332690051105) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 8412670172895966150788) (lf 7181492323)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 128104984289417) (lf 647239) (lf 7047028777)) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (lf 450611) (lf 4353854988144777773126) (lf 60480388137040)) (node (node (lf 51129237069845) (lf 14227767375) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 51132995575837) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (lf 774711505958748292) (lf 3837319128084159971396) (lf 130307766132963)) (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (lf 837765199746654370) (lf 123709085556937) (lf 16040960235)) (node (node (lf 6715326495144419672198) (lf 13893025846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3355738132) (lf 53332287348809) (lf 2023669)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 17114325151) (lf 139103053717661) (lf 69827243532351))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 8560262142083443753096) (lf 4353927054535982596166)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 14295916691) (lf 130307900350637)) (node (node (lf 119307280507029) (lf 125356808634426) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 119311441764553) (lf 16980549861)) (node (node (lf 10625756950164884652048) (lf 16913317990) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 565315) (lf 105785658223678075989245982) (lf 17249067261))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372964) (lf 5436448837) (lf 57731273498697)) (node (node (lf 46731190509573) (lf 102265856147496) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 121510599237829) (lf 69826438324271)) (node (node (lf 32437539397651) (lf 15302418532) (lf 32437539397651) (lf 32437539397651)) (lf 549473243359494170) (lf 4501428942933745877018) (lf 17114783927)) (node (lf 2885984291) (lf 97926090784102505085681668) (lf 436900846807679008) (lf 3326217)))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 98531217785703672605851654) (lf 15772459235)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 8560118005452542083208) (lf 1695943) (lf 128108608430249)) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 119311441748167) (lf 59380607877168)) (node (node (lf 10805813397) (lf 15033172047) (lf 10805813397) (lf 10805813397)) (lf 69823216705583) (lf 139103322218715) (lf 139105067180253))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 1368103) (lf 3837319128084159954952) (lf 130307766132901)) (node (node (lf 14026940553) (lf 109961363914776) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 1008921229322191048) (lf 16846282987)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 48934106505241) (lf 2007219)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 9298167940976811278492) (lf 572024230804963390))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875314855) (lf 745551) (lf 131407277777063)) (node (node (lf 1677893651) (lf 109961632350236) (lf 1677893651) (lf 1677893651)) (lf 7449468971) (lf 1744981) (lf 130307497500845)) (node (node (lf 119307817394325) (lf 13422362691) (lf 119307817394325) (lf 119307817394325)) (lf 9076653869361651925158) (lf 119311441666201) (lf 1040503)) (node (lf 123705863954585) (lf 1614019) (lf 140202833862815) (lf 3162371))) (node (node (node (lf 24740957921293) (lf 12214919222) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824421) (lf 7315497029) (lf 7047274537)) (node (node (lf 86321931657363) (lf 11274936360) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 134705007206549) (lf 131407411994799)) (node (node (lf 10404369013426501148690) (lf 2064579) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325099) (lf 16846151899) (lf 2056315)) (node (lf 11476967587) (lf 117111747322053) (lf 141302345474257) (lf 3260687))))) (node (node (node (node (node (lf 1106053) (lf 3211543) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 125907571875973) (lf 9445746397716005126304)) (node (node (lf 918828892453707908) (lf 1597575) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168335497) (lf 14832738501) (lf 7047258185)) (node (node (lf 117108257235077) (lf 125355600674856) (lf 117108257235077) (lf 117108257235077)) (lf 11879702701) (lf 9003002017000365523092) (lf 1144045712696787118)) (node (node (lf 837756402579759250) (lf 116561655005256) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980074669) (lf 1810525) (lf 8255135803))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 8486466157489704943750) (lf 1876069)) (node (node (lf 2214731785) (lf 2064391) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 5436448841) (lf 128108407095464)) (node (node (lf 118207768879251) (lf 16912842796) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 9076770979996205891734) (lf 1007715)) (node (node (lf 6375612447) (lf 15436734566) (lf 6375612447) (lf 6375612447)) (lf 11732696719070832476190) (lf 139103322218709) (lf 17249050845))) (node (node (node (lf 1237127) (lf 3178845) (lf 1237127) (lf 1237127)) (lf 56628540153895) (lf 128106595131529) (lf 9003056068993060733092)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 216197523944275980) (lf 6107603027) (lf 7315742765)) (node (node (lf 396334361072549908) (lf 13087752250) (lf 396334361072549908) (lf 396334361072549908)) (lf 531458844581576742) (lf 5973385289) (lf 2056419)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 17248542897) (lf 69825498701915) (lf 9445881521099734106334))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 6715398561535624495238) (lf 1925325) (lf 8781695141208057757862)) (node (node (lf 15944596496389) (lf 123155772080156) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 414379549934518292) (lf 7449960551)) (node (node (lf 7969714099905612644488) (lf 14227767363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639145) (lf 1008925627905638600) (lf 8523800663)) (node (lf 15100813469) (lf 46734412161093) (lf 9371954918371161129118) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (lf 3020202019) (lf 125908377182341) (lf 6913040483)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 128104984289445) (lf 14832738445) (lf 57731139051561)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 52232775720983) (lf 7449944145)) (node (node (lf 981886983952621714) (lf 126457259802696) (lf 981886983952621714) (lf 981886983952621714)) (lf 2072733) (lf 53332555767885) (lf 16980598971))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 57729796874311) (lf 486445941139456036)) (node (node (lf 5436088337) (lf 85772107743256) (lf 5436088337) (lf 5436088337)) (lf 129204227498147) (lf 5436416017) (lf 8255299691)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 837769598262853778) (lf 53332287348821) (lf 811059)) (node (node (lf 6375596055) (lf 17047347326) (lf 6375596055) (lf 6375596055)) (lf 12819292319) (lf 139103322218653) (lf 9445872513900345131228))) (node (node (node (lf 22541666164741) (lf 3162463) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 61029942616135)) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (lf 11611185293) (lf 102157552558725185994768402) (lf 7315497005)) (node (node (lf 88520954929301) (lf 116560715481146) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 6510288921) (lf 1859763)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 17248428193) (lf 69825364451415) (lf 9445881518900173848766))) (node (node (node (lf 92919001391241) (lf 10469212167) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663461) (lf 1925315) (lf 1908841)) (node (node (lf 46730922074117) (lf 139648446742556) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 121510330785989) (lf 7449927727)) (node (node (lf 7969822190145161560200) (lf 15033172035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 6376104027) (lf 7986667575)) (node (lf 15100813457) (lf 55530236715013) (lf 53332689952801) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (lf 55528357437477) (lf 1630279) (lf 6913024035)) (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 6789194545579406164104) (lf 778319) (lf 7047028777)) (node (node (lf 47830836387863) (lf 109962706092076) (lf 47830836387863) (lf 47830836387863)) (lf 483379) (lf 4353854988144777773078) (lf 60480388137008)) (node (node (lf 51129505521685) (lf 14228774996) (lf 51129505521685) (lf 51129505521685)) (lf 34638576148527) (lf 12839366271999406604316) (lf 16846250171))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102818) (lf 3246987285079943315464) (lf 130307497681093)) (node (node (lf 14026940557) (lf 102264782405656) (lf 14026940557) (lf 14026940557)) (lf 1053937981860438178) (lf 114912724066449) (lf 15906726115)) (node (node (lf 7895918115861830975622) (lf 116560447045686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3355738132) (lf 6510288983) (lf 2056437)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 9298167940976811344076) (lf 69826438225983))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774371) (lf 647245) (lf 4353927054535982596134)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 14698602707) (lf 139104127639725)) (node (node (lf 88520954929289) (lf 126456320278586) (lf 88520954929289) (lf 88520954929289)) (lf 135802505322647) (lf 119311441764505) (lf 16980549845)) (node (node (lf 10625756950164884619280) (lf 139653412798566) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 581699) (lf 123710025195735) (lf 17249067233))) (node (node (node (lf 6198790635083801870468) (lf 11543085063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468396903785332744) (lf 6241787981) (lf 57731273498665)) (node (node (lf 5704491029) (lf 11274838056) (lf 5704491029) (lf 5704491029)) (lf 8781505959783715651750) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 50031738724379) (lf 15435874371) (lf 50031738724379) (lf 50031738724379)) (lf 549473243359428634) (lf 14967087323) (lf 16577781975)) (node (lf 2886000675) (lf 97926681079912863791333380) (lf 436899747296051232) (lf 3162383)))) (node (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (lf 3020201989) (lf 98531217821735768159698950) (lf 15369789603)) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123400) (lf 1827023) (lf 128108474212521)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 122610110881943) (lf 1007735)) (node (node (lf 14832345237) (lf 15034081376) (lf 14832345237) (lf 14832345237)) (lf 69823216705567) (lf 123709890977949) (lf 16980599021))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 11879587985) (lf 10201194520) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 941365585509941392) (lf 16040943787)) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 5973401625) (lf 2056439)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 1564857) (lf 9298154428528259072156) (lf 572024230268092478))) (node (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059360931) (lf 876635) (lf 128108608413863)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 51132995510293) (lf 139104127393965)) (node (node (lf 101715094446217) (lf 13423370312) (lf 101715094446217) (lf 101715094446217)) (lf 9076653869361651925142) (lf 123709622493385) (lf 974951)) (node (lf 15100813471) (lf 1630403) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 12482723847) (lf 24740957888517) (lf 24740957888517)) (lf 92919941079177) (lf 7315628109) (lf 7047274569)) (node (node (lf 117108257235091) (lf 13892911144) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 9003002018649834406084) (lf 140203773485231)) (node (node (lf 87421711769747) (lf 17046683715) (lf 87421711769747) (lf 87421711769747)) (lf 9224227823600260169882) (lf 14967070875) (lf 8523833451)) (node (lf 12013838499) (lf 125907840344261) (lf 141302345441489) (lf 3293455))))) (node (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 253969) (lf 13422362631) (lf 253969) (lf 253969)) (lf 128105521160359) (lf 15906480325) (lf 7047258153)) (node (node (lf 117108525670533) (lf 126455112319016) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 9003002018649834291348) (lf 1144045712428351662)) (node (node (lf 981871590655615122) (lf 117661166649416) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980074653) (lf 53332555817045) (lf 17114833147))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 1646665) (lf 59930162520101)) (node (node (lf 3288473609) (lf 2064519) (lf 3288473609) (lf 3288473609)) (lf 58827831877675) (lf 6510223437) (lf 1925227)) (node (node (lf 100615985504407) (lf 139649520484396) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 9076798002144061472918) (lf 1007699)) (node (node (lf 4228112411) (lf 2064463) (lf 4228112411) (lf 4228112411)) (lf 12819325111) (lf 123709890928797) (lf 16980549869))) (node (node (node (lf 1368199) (lf 3195229) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 128107668971721) (lf 9003074083391570215076)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 486413501586505740) (lf 5704933395) (lf 59930565189677)) (node (node (lf 396330512580509704) (lf 109963645616186) (lf 396330512580509704) (lf 396330512580509704)) (lf 531458844581576726) (lf 5973385241) (lf 2056403)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 1515681) (lf 69825498701911) (lf 9445881521099734106302))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 1794255) (lf 9076843046387410583718)) (node (node (lf 1946361877) (lf 125354795368476) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 121510599237843) (lf 8523735147)) (node (node (lf 7969822190145161576596) (lf 14228676692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639129) (lf 1008925627905540248) (lf 8523800631)) (node (lf 10805780625) (lf 55530505183301) (lf 9371950412022486253726) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (lf 6778298403) (lf 7822338331541218279556) (lf 7181475939)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 128105521160357) (lf 15906480269) (lf 860233)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 797232803100295312) (lf 47834326425623) (lf 7449944113)) (node (node (lf 1286173) (lf 16913072200) (lf 1286173) (lf 1286173)) (lf 16979959965) (lf 53332555767837) (lf 17114816747))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 44535120453641) (lf 468429893160960036)) (node (node (lf 5436219409) (lf 92369177608216) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 6510223377) (lf 7449960491)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 409636) (lf 5973401685) (lf 679987)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 17114325175) (lf 139103053717709) (lf 2089087))) (node (node (node (lf 40133852209157) (lf 3211615) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 8560262138234951729288) (lf 61029808365639)) (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 14430150867) (lf 13429720636300764741676)) (node (node (lf 84122774184073) (lf 117660227125306) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 5973286937) (lf 1728691)) (node (node (lf 53328528744465) (lf 16913301604) (lf 53328528744465) (lf 53328528744465)) (lf 1153025970560958624) (lf 69825364418591) (lf 9408965512754617893054))) (node (node (node (lf 110511187435657) (lf 10470088732) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 1925339) (lf 7047274597)) (node (node (lf 5704458261) (lf 94569274638376) (lf 5704458261) (lf 5704458261)) (lf 12819226791) (lf 121510330785941) (lf 8523735087)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 279255615845777434) (lf 8255168603) (lf 17114783975)) (node (lf 8264866511433774596240) (lf 55531042086981) (lf 436900847076180048) (lf 3178761)))) (node (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766533) (lf 56630687899719) (lf 106993846205060452603936802)) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 909391) (lf 128108608659657)) (node (node (lf 47832447000599) (lf 11543371820) (lf 47832447000599) (lf 47832447000599)) (lf 417827) (lf 4353827965996922093590) (lf 60480387940400)) (node (node (lf 414348759850500116) (lf 14362001487) (lf 414348759850500116) (lf 414348759850500116)) (lf 34638576148511) (lf 12839352759550854397980) (lf 16846119099))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284114751620) (lf 3837319124235667931144) (lf 134706081112293)) (node (node (lf 10805715081) (lf 10201096216) (lf 10805715081) (lf 10805715081)) (lf 1053944579064430763) (lf 123709085556881) (lf 16846266603)) (node (node (lf 7896026205551489900678) (lf 117659958689846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 294932) (lf 53332287348761) (lf 2007267)) (node (node (lf 14966595743) (lf 16913170516) (lf 14966595743) (lf 14966595743)) (lf 140200551833775) (lf 8265136760400524181660) (lf 572024230805094494))) (node (node (node (lf 40134926016521) (lf 3342687) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 745549) (lf 4353900032388126785574)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 14430134419) (lf 139104127590605)) (node (node (lf 119307817394327) (lf 16912957498) (lf 119307817394327) (lf 119307817394327)) (lf 135801968320663) (lf 123709622509769) (lf 16443547861)) (node (node (lf 123705863954589) (lf 17047715966) (lf 123705863954589) (lf 123705863954589)) (lf 680003) (lf 140202833862875) (lf 17249050849))) (node (node (node (lf 7379382255801213173892) (lf 11543830572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468400752277372936) (lf 7315529805) (lf 860263)) (node (node (lf 5704425477) (lf 13087604776) (lf 5704425477) (lf 5704425477)) (lf 1450033) (lf 119311307415701) (lf 110621361574202983892762670)) (node (node (lf 10404224882845128286226) (lf 15436636262) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 549471593488007194) (lf 14832853203) (lf 16577781943)) (node (lf 6644097059) (lf 97926681115941660810297348) (lf 123710025212113) (lf 3211535)))) (node (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (lf 6778363941) (lf 127008023060679) (lf 15772475619)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 1958095) (lf 128108541542600)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840803) (lf 9076798002144061571270) (lf 974947)) (node (node (lf 8117288054694580748428) (lf 15301640271) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216672815) (lf 139103053766869) (lf 16980599005))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 128106595147913) (lf 9003074085041039229124)) (node (node (lf 14027071633) (lf 13892780056) (lf 14027071633) (lf 14027071633)) (lf 26941055131685) (lf 1008921229322190992) (lf 9224444023324234498218)) (node (node (lf 13745439023113) (lf 16912924726) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 53332287332425) (lf 2023651)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 1564849) (lf 9298167940976408625308) (lf 572022031244836926))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338427555) (lf 12175328519692063703106) (lf 131407143297191)) (node (node (lf 1946329107) (lf 13892812828) (lf 1946329107) (lf 1946329107)) (lf 7449468967) (lf 414379549934633028) (lf 1067481769849749676)) (node (node (lf 119307280490633) (lf 647235) (lf 119307280490633) (lf 119307280490633)) (lf 9076626847213796245654) (lf 123709622493337) (lf 974935)) (node (lf 88521223381137) (lf 1728707) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 42334217805837) (lf 12483354682) (lf 42334217805837) (lf 42334217805837)) (lf 128104447402149) (lf 6241755149) (lf 7047274537)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 3288702993) (lf 8117540287063797563540) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 17047249022) (lf 120407060603027) (lf 120407060603027)) (lf 1532077) (lf 14698569883) (lf 8523833435)) (node (lf 11476983971) (lf 112713432342661) (lf 9445746397716005191888) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2425683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac04e4b81843e08444824b7f8e8e1f125bec211167528f61868a3c96f71dcc3e587c9093e1d2435d835b04b61c0a5bcc3b7077202725bbc12b02d52dd620b8b7096e703644f847cd80da03023e5c7cd0e7a1f2a324c6490e6e190a5b8c4c30a2d16fe254871a8b7316fc23185b8900301ac4004b6f8e460cc25b6c87f01392dae08685c10a452da62a28af885570aac1024b6780e20a72553c7330e6e2a9a5b2c4c90b86144a5b1c8650fb6000a415c86310552d863e4839306892d7e08b814696bb096c5adc07305392d661f184de948f19e420b8432891b0d945234083891a020a5abc0f516672ccc198483f8eaa16cc28284ff099e159a22fc83f08bd2d56189834896a71d0427e4b51899e154c2804b4f8b3e160a5a6c5a70aba13fa5a5c4ab087106d61af835d05de06d25a4c74b0cd52d1e3a785028a0f03bc0a544ff89fe1ce42834b458e7a0d6a5a1c073089d2d0633c83eb167e195c32982470dca27b259fc6130c2a27b259ec72709c12cee189832e9673044c08789f4960b0fa45824b37895210ea59ac33316671cbc2704b318b8214a2597c1170eda0d1a596c4170cad2cae185830501392ca62888438903f0c0c40f808a964f072c2fa4b258a962c2a578c54b15e11fde3fb808a9647105c58fc60d0ca527be3c3878d12b227bc539c0d913ed27be3c38ae713722c7c46687350f1225fc4d68a7313de1d1c28085050ac20f8c203899113a21a3c1c5892714ab087c52a4b2187260f3a58fc7870f1a25641c688ed163b039c4fb4afd86620cbc073821f15f92c6e2828b1981b20cc258bc21901ce0cca58ac7470e6a182424084fc962706f40c64b1184b60d6a587c4c309c12c362448646961712a42fa4b09825e0d7a583c761128120ee41d845e960b18343154b0382561492580c3e90d0a18c257fc04b04f12bf6493838f11d92bee07a858f15ed2be6317872b09c52bde29f83e909c92bd6095835c95e3072c5784af387c61392578c05902952bbe3ae89d495cf0e345734aed840e0cca575c6990c812ba607784e295cf1e1c3c68959062a23b4572c0f506612b8e077833295c30e344764adf843e0cd256ec15505292b6e129835a907b101c3234213842609e23f3c45f0fce20f256cc241072a0d1256bc2e903fe0aea56ac0590a9e051a569c4050c892b46392862c959f0c545004aab8c321a645554acd956e08bc14d86410c8a121c015840e9413076c5044acb8d2612a421c4ac982560d7a563c6190eea107c34b8666958b1dac122834495871a6414b4ac1807a00fc1a44abb8b3e2aea11cc0ef066d08d611a800904712afe0f3830d06d60f3a411c7fb10c2208a400c22f053503e600180f90fb621944004abd880e13f255dc4d10a092ae630c84010d2e191255bc757045e10343224ab58ea61e1c30c86f90da2198c3e386bf0c82095412c83a9045a0aca559c4d50a3d2ac6093809c955f081c1974aad89a213f2555c2270c812aa630d863e954f096c3334aa5820a140a41bc0690806113a3eec7dd106e117a551c6eb0b8e1c72550c60d0c592a7e43387de953b12bc38d4a9b884a1a6c2104a99837a15f42f247bf898614523dec437015210ca38ec7bf0e3a1ef254bc78106e12a5639187290f752a161848a8495271d9c1cc83469523100431f4a8f8dd61c4a546c311066920e641c845e95171dcc1ae4a898fa22a1e2ec87710f912a1611282949507040c540c5b30eaa133c2804a7f8f1a1e4c4eb4a7d862a0cd253dc5c70f7529e63a5850094ef07840b14a7589661822539c7890f1611c2538c3b107660272537c29d03f20a7a536c3a706b929ae12b809c94d3089c14d4a678c3218fa532c6d90c81298e36085850f5929863b983b906b9297e24384850f59297612d829a94b71e1c3d64a598f260df252bc41f0eea149232fc65f0f9d2956365863094a71d5c200864494a3094c192835e949f094c14a4a4d875e1dcc3e34a4b802e0f6c1ee844e94930c4c1994a4784ae290652083ab148b1d0c1b04a4384a60c941ac42e585ca06d60da809c94830eac1ac4a3f860e095c14e4a3d860e027251dc29f053a07e411b4a398c1a19c43174a3789a2140251ac1eb02c928963ab874b0c3a28942814a338ee2148a518c41f0ccd2036433880c945f1b2c516c6830c6128ae2b080fd02d128a62c7854109c9259e4b38016944f224c4ca809c944b03f400b4a23898614bc2714945928a21fc00b4a218ac607ac0b5480390ca200a50fc1bd030d28761cc87ba9437022c22f87f710ce20e250cc74b09d2191250bc5a50a01285626785249427186434c86629423133c2914a0f8a7a261a506c4cf0a3d282e07e84d30a0128260f4809c940f076404e4a058116017c3fa88650fdd280e3b586550e5a0d223ffc8350fdb022c3f687fe9403084419749ff843e0cba4fec1dd03da02724fdc3e309c527e610c832e93ef0c54198419989b21d4203ec199032e01f40b9817113eb000c04587df10ce1fda3f1c0030fc31f8c3f049f3862a0cba4f8c313066127be2cf85af08e127b6001845f0fc2218c41d49eb8b4a1eb240fc7f510ca207a236c46d002d27a612486ed0ca9279e28a872f068d279625385910be9278e2c485c30be127864f085350a92261a4f0c9bb0a7226224efc5350a9a230a4eec9af0a6a26c24edc40109f9276634186771399) (q (ReplayFast.packedGroup 6 0x1fa4418841a9827002c6094c278b8a172c50d4c2580b21a4c13c4b49969214a2611c58f0be130560058c1498430bf413c4c1f898e138260ec6cb1601306e2538a1a98331484291804909aa135c00a83de982f170420a8520903b1abc154c003103a0aa260ac013002a2162609c01500262512608c01500262192607c0590a962b2a4b0c01512c130261208c08981b15c40bc4c0b854627d2604c23d1671301e24987ff08393016360862c980719143208487081d3006047830e97ff085413c4bfd8ece0d125fdc76f0df2198214cc7350e8e14020aec29902ba0a5a5fcc96d133622644fa428584760d240868165050a059a1e8c3d1108e27d253cc73714f12fde4ce854d117d2fce5f9899c97eb005c2a688b897e714d44cc4a0f97e6283c45d4bf38a72153c4614be38a9a152445d4bc18a42148c3ba8422969f1d5c5a0c61b0ea1296619183b514b12c2e195832908d5276e3ab89da956b0c5c18c87e29537122c243850492ff1d6c577826110c125ee03280c092ef184439849738eae191a0c0c32b09a604840c080d692df1cd43a3850292d71cec3a7850492cf233c10c88e692c70c4c1a346658cca1cfc3344961802622024aec3db0a0924b63b58b4092271a6455a48f78a922c2a298c76d0a61005e44d801691b3229c47b48b990d622e2449c87b11b12206449896690df225c44048679146219a432c86f10c9218e44f886290c322ac430485d90e6217242cc87710b121564448854911f1e2c5a7488589362a6a238c88f08e1211e4468846904b00e441243dd80920f721e8c88307a1109624d84248843126c21044238936108a426c88f10991076249841c8837124c20d44198926106220ec3d50839106e1ea841a88330f5420c4471910a11c200ac01508e1002e00584708027004c238401792de005a47bc97b002d22e645c801691b324b400b488192d6005a433c977002d219646c801690c725cc00b486192fe005a42ec8f7002d2166489801690ab257400b484d92c6005a423c961002d2096440801688d711ac00b43dd87ba005a1e8c3d1002d0f7e1ef801688c3118400b43db87b6005a1f0c3e1002d1fae41287ea90432094410481b904a206a405c82510151fce41287f281172154045400390aa000a419c85510651f9643087e48c2f218c30b480790c6201a418c863106120e643388388fbf219c3ef484390ce2172414c867108d1ff643388288feb21943fa47f990ca213230bc8590c2d133642184cc81171ff404547f58fea022a3f4c7f90115000e3f480028fcb1f9400147eb8fd6000a5a0c3e5168110a6299842894d70da45354b39807a2ce2566c00b15992ad63b78ab4967f0f6459f4b998a5e2c3a512c3e11449281601d8a048a6314c45f143b987722f02283c5470a0d2c562d18b1493d31dac4f446438d32190a5a7c4d1169d20de2b08836954319c45504a9b87ba2a6a549c31b152528fe1b28a3e849f00fc127424b807e092a126c03f049913361eb84cc8c2f0f6430b43f587a60fd237bc4970ded174e24a85d28ba312542e843f987a60fe21f9c3d307e50fde1e983f680bf00ec02f405d80760172030c03b00c1016e01d805a883b010420e441b8082106a20cc041083112c624884b0823f00f408f411d807a0472411c3b510452ae63ab8ab895771d5455d440f87b6103a03cc04300f101d6021807480ef010c03b44bd893212f225fc499097d12ee24c84ba826b011409a4139808a04e2099c045026504de022813684cf011c1334703893e1c0a132c04704c909a6023826893bb2e644ee45e5893a1792208c3db08211c0624f87008e0b127c3824707893e1c1a2f3c49d0bcd178e24e85e2884b0f74212442187ba1082211c3dd08452a6624e8a9897e3128438c4bef897202725f6c6eb17d7183432a4be9875e1f541e74be78faa17643014be58eea107c3304be38986045c28a4b43883e2d0a3fdc7fb01152a7e0018a9f1009208e3b987930f9d0e8e41183a297c303bc5b74bdf822e0d225eec73f0e66191a3efc7df00052f6e032829497b31bac3dc4bd7848a09d25eac3d90e612f4e18983448fb317a43ec42e58a822cd205ec0bd05c92f461408162902b1cb431647db825e0d72111c00304461f6c43288148cbf197c1b14bcf8c5a2f3639683329797043411d834897930ab4102480f81ee05e60bc87e180061f844074bc78b82147a5e2c4850c8d2f0e3bc813106b92f063b985db14c21d243e44bb38a8e2eca5bdcb7b0f92095c5dfc74906b52ef6095852096db252c5b64bbb80e605b25dcc3af06c12ede18a8bb581de0cc25d9c0ef16692ec607a89f0975f08043a845cf8b9e173450d4bad8b8217ba408c811011510a62f784290a252eae2a285411311074604581d110231fd4432881097531be43e34ba7893a12643034527808a010c51045218a421d042934ba584760d125d1c0ef09c10e961d288239046022a3fdc8610ff52e8625783010e312c1e3ad8b06973f15042a388c4973b08644904b9b86262b125ccc5410a5e26ea5cbc75f0ec224da5cac95112b2171c4a7441387b6104a2dec18f0b792e4e18989f89723107c28f4b8f898614bc26f4b8d824a148a321c22d0c32190a535c35d06b6049c5354b8b8246058a5c4c25706b52e1e018810a970b19dc347898c8aef15dc2ba851e95df1d6c5774b83875a) (ReplayFast.packedGroup 6 0xb96345821915fe2544213887d12860b946c58337065e18b431780df01e20c5c23d83f285cb03d417243f396c6209c1f94aff95fe1f5c4ab4aff84321a2c4a5887f1b4616144ab85a5129a03d45cc8a49129e24a45f7812b06ce0bdc57f8a209b47158c10c868b1b16368406c80f5129a30e427f4da184320cda6cfc6cb121d367637f83b10f8d366e2c78b5694bb0da452e4d9980e615841b4812b02d228ac52181051289365e1b4812702d536560b681b302d1364e3aa85a51aae14024f5c75513d5364612d836906c20d6c14a8123064a019c4a24d8f86220c4c494825b0eee0da41ad4d8d8a8a138a6c5c72d13f136261078221156a1f7c6c3c0df06613616197872d0c5d360e10787e29b0303d41f48a229aff18646bec7530c7d35ee0908162814f029c054871a9af3007c1fc4cdd883e3372548c757152135de05480a50be535d666185129ae70c4c64c4d71958a09146b7c72d0ca90ee609383b89adb03a45cc4d6b83e20cba6b4c1c5079d359e1898b2e9acb073c0a449f5848208f44fa4d6384de051a6b0c76b022e14ec20b83490e5e145a6afc10309fd35763a085029ab71fdc3f487df156a036c1984d59902a0cba676c3e919d9355e06c83368b9b17343b286eb0f6d352633d8d489aab1bbc3738a1a9aa7009c018829a9aa312a46a34d4f895219e45474d4d847619626a5c58501b22daa6a4c6ed0e31351e33c841708711f060958b030a421d3c3e0835c963f19bc3b186eb163d2fb63378bec96471d943758b229a8b03642804d43864a1ddc13083629a83187432286410dae103a69fc4a90be504ce292851f037e03240994d3d97b21c943294d3b842209e268dcd1b0c7d34ce3be8d329a73130c2894c5f8d86317a69bc4cf09f934d63758bd90e3a1df46134d338efe286a698c3e7086534be02584389a5b1cac3294d2b8c3e1d42694c1050a0600ac0b44d278b3e1402692c77f0f6d348e2018aa4983712bc60d4d21822e14dc597872f0a29347e0738af09a3b1cfc39e863f0c82297c68dc035081d34661898bb49a2f105c3294d158fd620b2689c4a90d261c62688c6cb0e29343e3938cd29a1b0bf46124ced81de33b2681c94b0b3e340a685c229046211b2684c6190ccd341e08685c1178134163a785009a0716bc6094d018ac2140a67fc37d0702061a67ec349068a1f940d58809023933ee17782f10f8d33e63ef8cf7905e1062679c2e919e533d6110833299e707fc15a4cf18f02255a385c70b086533be4ab8a6d864629b2676c219179a33a2675c419106220ea674c2190c5d1ffe32a865304861ffa5b5c14516d617c23ffc7ff0831339e0d9813299cb1404671c03308213366068813897df0d9c0958cd91441039630186090bb62fba026c04d01ca052a670c7290f712ac61b38b8306b60d741318ab098931b1c6244cdf8992132c4f64cdd8ef204ac50a4cdb864a0c9c1ed4cd986ce07ac0378b83079d335e3ab84010c8a1cdc3a5850299ab171c2f74cd38eca171c3db4c4b8eca144c62587b699a30bc41324ccf825e135c52b46ab8d561cc2666c397072a1fa2624c60f1891332e20e8438999306840d685f0998f183c3154ad986362b62662c31b0226326a661c72b0cad184641d86110fc5330630d8646997f08243ef4cbd87321ee2379c6f30f7132ee454897d143532e60e48113029132de2a78984996b1b9c3dc4a8b875e2a2a659c059087132c624884950bdd2b065608878995f124424b8712841718441054cad8c321a5c3204cab81b227ea653cc87194e23ca654c3af150d329e47f8bb7115d32960e780550295084e026821298130d146048346994718743234c87990e232c4db8ca1976e255a64fc1cb0289327623d871a99370e5c1a340dd8d921b0c314845f0fd6131c06e84e2992f26a400a800b00262362643cc87192e253264cc0e70661325e5678c958716246a4b0c99512c1324e11d865499231d7c3df4c8f821a0d72645c2190665321e6438c8a991b0e841cf87f6991722d41c582390422243a105c20b0c5932260d58144990f2edc642cacf071622c2641c1cd0be930be38d8c2f095e1fda270cc6709c231be6388c6e990309cc00e827697ab2f5418d892a98ff185432b4c7d8fa61f5c4e54c7b8922125c38c4c7988ea11cc2724c7787be0f843a84977863e25dc1fa4c75892212542f94c738fa626aa638c4e108f2138a637c7e710961652636c7df102d15ce26281750b16319c2b94c6b98ce1742634c3d707a6138a633c4c50ada138254fc4c50b0e17142b9411f953e047a408c1a3034a1eea0e9c81103a5319624b84950f6d2f561eb8bd498ab1e042e58c54985f1c6c38a84a7185d318e3c0839b0dde1ee262ec8fd18b93186371866298bf1b2441d4c5d80160054009885c98b71bac3b187b698b31b0c307862c98af13142c384e098ab0e743dd4c5387fa1a5c31f4c5182de17042c1496180162582627c17306ed31360e481449823002c6084b9d84222e72620cc410a49312e20a86e30cc1312610a862c988f1acc3814c45819204d2621c933002a002c0098892988304c42f2851e81a7034c3a84c3f8f0229ea61ec78117b130ee330866705e21c1261cc3e30c5d30de1738702986b0fa43174c338b0e163422f4c318dc61c52617c6e7107130b61f18c2b882a10ca53dc76514f52f663b18bd89853))) (q (q (ReplayFast.packedGroup 6 0x138624a84e0925b0f4c4964daf9b6236ba6b8c54b1695355624b8d549837124460d49e78eda279a4fac03f13e934863b68d20904b1dac6b845cf892a173a072cba701c915ce3c2857287a320941e84c27892a309a696c7691a5928c61b28a3099d712546754dab8e9637826a0c00d1b550fce1e983f29a3b00246a045cd8efe173266fc7331a3932ee1eb8cde988326ac65d4acd8ef231020dacdcb036920064008acc9b231a646c8407786ca01da6a4c2fb1a912c8e3378b2292271f4c4894aa98eae2aa2582c7431bcd19ce3398b049b871a746e14a178eaa285a1dbc773076d2c0e3bc8b02953f1dfc54f4c538c32314a648c52f1921301e0208c0692ff25fc5834b098ef22c226ebc7791bad2fee30f8bfa982b246460a4c139296304a0c0c0fd03011976023865c910b0124442442580921092211c049084537c64d6800b1be1381630686731869380e399873f1805380607a83349bff1e143984dfd9b2a04e26fdc0b700f101d605d80749bf310042814537822e14dc64f4df7895219e42194df5895210ca65fc331065e03c465f4df3811e01b409c816a87db0fb4110862e9be326b400a801310c133fe24084bc83730df40dc8cfe9bdf19e420b8d2c8e2f02b405587169a5b34b428b4ded8e7e1ccc3204de584b61ddc6844bdb861a2f6a6dbc3a706460d6a518c69b0eee096c20f8a310cce0c341838de49463096c34d8db7146133ae2e385c519d5200634e88009b6f1d3439f825b0d3636da6f5c3c30f5937a634e863e9553100434e8aa8907f041c41f4d098d3234224fdc60b0e5627ec32240dd841e03726f3c74f06a214a26f2c74d178501de51f8257060e01dc0148296884301242104077812201dc51f4bc397062f0c04e4de39b3201dc14d4de189fa140401980c907c1324e649835a9bbf1d3c28f4065861a019414f4ddd8cf21bac6b14ddb8012009c6a98033053e1914171861904d1376631082550cc5375e26b812f0a5112ae25585f2965b19cc3068b2c9bab00cc2074dd3821a2dc2358c6e5054e1ac26dec4651b793746365821f1541373e19381349b9b140c28084850821372e022804706bd0ede12b83b706b537263b487250cad371e14b802905392b6e1928ada9b8b1d2c2824cc39986145a6e1c06b080a11326e0c20d0fc536de6db835b053a01c45c14dbf845e0a7a6dec46f0b6d36ee37587651b5936e620f844e9b6f010c023829c9b6b172c3dd4db38ec62fb26d5c327170636ac04e4db1893e12743e24daf813a29c41e781b70f9136b6306866f0ca936ae096835c942f154450b4da98bae1e443e44da7864a09841af4da580f205aa6d0c167004e05aa32ec65d0845367619283dc99db1a346764d99852e02e414d4d9381ea039c4604b09864e2c226c8c619045e089c1ee86669b1f1a1438c4c1193a2264457d89b8948b237c6084359948a0d626b1c4170eca171c32987250f6d19a63ba869b083e19a25bfc0590a96052a586c49b093a127c3b88b7f0a51123e2478b0c972b00545ca40cb89b2032c2c14c058026002c0844bef921a2ee610888f0972b004c0058471065a31da57bc0f51731281e6b1834890ff087c3418d588c53138c395862a81bb18a406e84c509c5184618989fe899b20ec266877d0e61183e11d8294885312a42f743e78c1e1842172c7470a0905ee4ab8d9d0d0630144a8817b0b22162443e894312920b9419b80f1156a316441d42e597de255a0cbc6eb0ca905ee172817b0e461d8449483651772326445a417b980a254443e894307ce22d407381cb0a9a326419b8145032e17c418b8319044233242b8817a87cf0b944a5887f1b4224a41f3895504b61ddc1b0842900da2e0c6c78aaf1b2110a643f894b05ca368449483e712aa096c3bb8361180a25441b58d9916ae25342148947052a081c25488f7065e17bc0e28d8f15ee0ebc5ca436186d60c341838b83013a049c1b0442984b60dac4a5887f0d3601cc2b08a3f053a0c345038d9287cf255c21483e68d8f048c51544298c960b94602895106d636844948d9916ae253443f887d1286252410f8aa114720cbc19b847b0d8e1cbc18b831901e20fcc3f184271076108c214894f1b4704ac3bc8555142936864ab83131b3b2fbc1974bb98eb21d743af875b12aa253c4ac825b02562ee23f0c0d9066905ee3f0817a95ef04ac0b1816b01b2156c2aa894715ee25326ccc94b10fe14ac2a485410a6a251c4a6894f00e604ac6cc816b03ce2e0a6c9c94b10fe0c341838b83013a049c6cb8a4302ce019c1408945019a0d62624c76f1b3930164ab86831892301445a4c498fae0e2c487821f065e0cdc39680d901ea18b44a686c10abe1d542d282990f593016073833717df087c1f3c38b121d0b9617288b501ce368447942e591e6255c172894704321a2c43e89431292362c1f387d70fa625444ac854909520cbc19b862d18b203c43648ab510762bfe2c485c50bdd0f9e6c582e5128e2bfc4a6875504321a2c43e894312922fbc4a8832f066e18bc391872f062e0c6406c80f107c60f9c3f1838b121e312441d85890852253c26785550a0510a62e1842897df362c10c868b0abe364c3a38b69980a27aa558c77715612bfe10c868b01ea0fa45b442e595fe254410c868b05ca16142c7894d0ac2362c31783e31aae13fa5e6c4fd0a020f8c06c8bcd0c5d) (ReplayFast.packedGroup 6 0x28c6267884c813302645184a3d813228f2586c0991c390d8604c8360956302646024aa781322e52538c0991a8129ae04c8bc294130264558400b8132002a009c099002527f604c8b2a935b026460c4015813200524d4c099170502f604c80bc934b02645bc49a1813229c24cec09914d506d604c81b4933302645044995813227f204ec09901390ffe03583ff1b71102620484fe93073644561494b8d36107c55348fd8d3223f2499c4fd0066140248cc4fd0a02297c67148fd8c3236444008de291bf15ec3a848bf8e461f84280484d8aa6276a41fc21118411a1e3918c8a8b430434536449f8d0e18b224ec4051afd1266237859f08cd11d620084fe88d317c423a85f288cf26dc47585b10b42325a1ddc5b30b3e16bc52241898c421d2c20f855314ae283456680450aea36aa04cc09913522c343ad87d31359058620b8df6813702a438c40999352127424f816107260eec4d68e2b075e252c499831b12c62f4c086823b013226544d4838d15ca237a04cc3af12660e4c4d4849f093a38ac4a5831b0f0e389c3b88999165e22fc3a087430e7e119c04d809908d212641c5838d13e22cec15b818901b2081c10280d71099126e2578c82893323f41b58067020a0f040b143bb82c20e4c47e809b01321ebc24c89991c8a252c1dd8c3d134a096c5a4812b093512660b0839311fa20fc48c8933074e252c61e89a50eee3934728869b1342260c4d4849d093238bc46f87d7163a360445f8e53132924664d4809902c21ebc04d833907060eea41fc161072626a44ce8c3f1c6905860b0849b917e26a41c1838d1cb6252a0b0c83f135a05844d488fd06d6126c3bc8777133226945ac838b0fae24647164b598dd619dc4ce8bf70b8e334c39287270caa1454594c23b021a0d6248cc8fd06d61ccc39f89a9174e07ac72785630a56157c1e785850f56337c4ca828d0c8e130c5ac483f9352127424f8e28893724cc4d488fd09321274722894b1c92370c3c08a93187a08ec3dd810d134a2d246f0869b13321a644c185c71342267471787d7174e237c2af8d81132905864d481611c690f363f5883482c338ec41f89331352126c24e849f063639240b088bf165e0d1c4cc810d0a522d243a389a50f9e30f44d64161935220fc4998e49063638ec47e836b12c604341c5838d13e20cbc48c88df01b2087c07a83cd13422654025807302c239444c18167134a14ac2af8555133a35444cc416191fa01cc4c1868f0096043424d849d038a07ac0b0899d17e614842548d3f165226621e6c8fd06d626a4724831b093a127c0b1816903d607844ce88df13e20cbc07a8207132a0a542aa83cd13321f2c61f89ac9c7720fc499823b1c8a370c4a54e358706252a6e1c9a9063639241a2483f935223f424d8499093a39041b289ad15b6395c4d286770dd638d43a487470ef61e341ad8c5b129608ec6d686591342396445f8e5d1bae147c58e884d11be370c7178569081a20fa71ac9a91c8226b447e83651cae2694375867715b6126c24c849d1c7608ec6d686550cb2268430587250e561d4c62d8e59117e38d472e8dd7160a21341ae87511b8604342678983132a03bc574842b028d397645f89a9093212744cc83830b8e252c4ce8e2f1cb72c7446f4e5991fa0d9472b89a5135239044d68e591332171c20b899d13061f5c2b18ba69cb3126c24e812b160a382a71dc9a91c8226b447e83651cae26943758adb093612646db835906b6252c086874f064e213472c89a11b86260c1c688df163a22fc71d89990a7237ba72cc9a91ba20e2c48c4e5791fa126c24f825b06b61d343354e5581b603ac3f54e538abe2e9a728c8fd0936127c30c86990cc1393e24c849d03d61812723c207167523f672388fc9c9b391c47e825b1bc1392e20b85129693126c24e849f1691392624e849f07260e6471489ac9c8f26a4722894b07162b3c48c4e3b8936127471d4e45870626a2721c1cb0be12ad655a83369c83127424f87870ee61f3a132c72718b507fe0ff82649c7f043428c4bf3933a126c24e852b17e6150450689949c7b048c1af4db184220cda57ac77915e92fde6d88bf69c7704ac2944e398a1e195a71bc555141938d624d849d0a5614f42a38e349b63126c24e852b1c6d2c3624d849d093e1d643ad875d0ec21d7c4d689a5126626643e58db1161a1d141a9866a9c6f2ef45f94ba783d62e9a71ac999132a1de45064e3381860d226d8c7731b6138c618e810f06912d263ba8b4897fb0c6c5fe4e2f8fae07942d686049c5b24646e889a09c570ea4714c7d30f95389e3e98db09c4b08ec6db434b89521c4a1a1c34b0e460d0a0a8c77704c2350c0a8835a9c47130c08b85169c431cb438f8344978f2c7c62d8415178d387e173870485570954155483d84521b6c41e4e1d8da61b6c00a4e1b8806041c2814b4b80ae2d2a5fec39917f938662cf85af18852ad60788ab481bb03bc67a80dd0665385e24084fe9c2b10344b546298d120fa42a286289c270a943f14e118f760b843db4e0f8ee2178a5c6c4d71719383610b82090fc5382e1b3835c9c1317642ac860285570ca4310822505552ffe3468bfe98c308ec6304e0793de1d542cf87ac9bcf0dac036816298d3014c6b244e198d213826b8c0551ae133ae1ea8cea9b571cdc6d54d1d8ea6347250bc4cf142d378624d849f0cc9)) (q (ReplayFast.packedGroup 6 0x2efc1ac835b0bb6373a5f0c55103ca169c5f34bbf84b60ebc1b28bbf0f912f363c387d10f892c5e2a38cb6910b19ac442866282631a3c21940b782621d7405b8be1136902de3b08131016e2f8449a40b7826202dc5f089b6816f1d6403a825b093a0ebc1b2835b0e920d6402287230fa631243e481bf147a02741e780b7155e0a524cac10d182d04c6098875d13a61c8c1c68c9911d11f0e368864687ff1d743af89be8263127403a813b0eb21f0c3b081311272096c1ff836516122c5c28e89c882631d843918131127e0e3464c88d282631d6403a849d0f861d844a5854d0a12192c09d872304b60ebc1ff836506b22b6c5848045026228f45b7851d12f2229446c898f139e0064254833101b60cbc103820f052a1fac0258835199514761b2825b075e0d640228131147a0d6c3a4873b15b60ffc26787d3071a0e2c4ca87c9079e07bc2ee851d016e246414a85af001608da4bfc74d04b6199c6e38ae29297133c34c86190eae2adc4bf893f10f61f4c3c3838d12262eb43a88c430bba223c585894a92ff096c1d7836516d20d6a4a5c7c9037625fa3e1c49d00ea04ec3ac875f172e096c1d7836506b60d643a48327026a06fc3e486698fa627021ffc25b099e154c4a58ccf083e1a6c3348c210a3e199c5fd85dd0f861d343108c7707fe002a5c8c6990c322adc5b48750970316bc3c94b6f8d1e1a0c4c54b6984b62b8c6844afd89b60eec233449d8eb612743ad8afd13ad2c5e3ab88fc95fb1d6c3af89c311562bbc583807501321d6409d825b06ca2c243aa88fd13a21d6c3918afc962b135c3a84ae3864e367203ac07512122b8c482838d119e0e0c58e817a95c701d43ad890b0ec223c43ae890712121f4c4ca875f12021d641d787870f92177462e8bad17c223fa4fcce170c1126563c78c24917f168c2ae8a74909b03645b7449d97c226e203ac0750eb2127442687d50eba1d7c3b088bf127e274c4e088a7075e17645438da90f961d1c3c786ff192e26544fc8b91183127e62a88b14917f1d843ea813b0f0e22fc2ec819b150e0ebc1d983b1127624d443d8ced132a027449784b90aae181a45fc75f0e4626f410c868b117e2b8c4d748bf8f0e1f5438f8b68909b01d424e875b0e46275c4e8875f0432270c4268ae3137121362d28755099e154445f449d82761c8c24e8bb5109925fe06a8184909b1d7c42687350e8e1e1c3c78791136e270464b89670aa2168c27e484d8faa1d843af884d127e32a44e0484d8faa1d84426819b150e0ebc49a484d8faa1d7c3ac89af172e2eb44f583af0da236a441fc00b00260054437449d8eb6275c24e89910d2a01641c5883f124d127657786190ebe270c58387590aae1a5c563841f199e30ec4bf86d109391e4e009800b002a005a03acbe100e906261088d0c80eb062403a8787136e062403a8787109a1e4c4ab8b1d11d521364fc818900ea1e1c42649f9831201d43c787910f261e1c3a387350e8a27e2578c00b046527e64b3818f12ae325c2338505020e03fc46c883d159e249203ac72300ea27e464c88e093f304ec1c08ca692cf103420384710d0f004c00a83da80eb062403a8687109b27e44e746878e460e3434388e5162e2712343c38d109a259c073868715e2262a4b3c9f911cd21361c6875d12ce273442688e8959b004c00a800b10cd259e1c68759159a133c2a9841f14ae2834348810d0bba1d541c68acd099e15343e9876112ce072c6418b8111ce16bc5e64acd8ebe238c4de884d81ce1a1a03ac1890e4601d44268c9911d521363b0875f0eba1d646c0854d109a2b326c0c7d3175a1d5c4e389bb1272186426783af149a1d443e486f9064e0c942ee800b002d2eb63ab85af16ff1b5c52d4acd8fa61d5c3b0875f0eba1d6456684cf175a16bc2cf8d8111d2072c5bf4d818c32320c0738af1163a24bc61c8946990729144698c258df229325d6c72314b61b641988a0101ce2342566c8e31a3e261a426c75f0eba04ec56689c71376133c426859f19052b363af875d0eb22b344df88e9099e154c42680e7039616145b54acd88021c8c30c8ab90d2e081c54883330da21b5c06c80e71576291203ac7570ec21d7c3ae813b0eb2063c1c689c9127e274c4e083af0c3201d42678751131e0c9c19288d90952103408385050b0a119c37c87cf0a9a2eb20c4c75b137206244f789d683131d6c4eb875b1b02274410c8759160e2bbc3af89c30312264461282fd159936063ad8759160e2bbc3af89c30eaa133c30c8751064625645678acd8716249a0c4c755099e06242a9841f0ea2333c56683250b3e24cc4304d418c3a1d42671c4070db619220cdc7d103352e462ab8b9083371d542ec84cf0aa2169450b8a331266180c064819b0211337e06481089917100c27f4c398f2630e203ac4cf0eae100434b8553083e113c2248e1b00e930e619187509503101c2824967899e1d5438f814501b2039c540850311ce259c61c4c83883e154c26787550802213434b85030b5e16cc5fd8ab0984301140248524983324244c789cf19da26da602c045008e0d624fcc72313f12fde4d885ad11c12fce4e585ad11d92f0e30c822d0c892e9e0868b9d84762e561c98358970703542c14b8184322de44b3838f139d2dfe4c688e901ce2dfa5bccb81173a23ba5acc74b09da191a5a4c32b002d2cae2fa856d0ba5) (ReplayFast.packedGroup 6 0x1bac71f46858d0a0fa421944c78986131c08e4c1f81c6307a72dc1290a41066619581989cb309145f5405d990201726efc7431bbd2e062cf8b809caf00f401f83429ca70cc401183f89ca3071469f4e4f92ce1412318c02f08210f361e6841a87df0fbc5c7847d0c613936333866103f23342700c0ab1c013926371823b0cc91ec639887b10ca939166e680350a05390618b831901f110fe21f842298431d4c6104e3f8caa1c9462d4a2b945604141ee426584ca14525cec67d082e2e7252ec25b0eee1a646c88a5c9c7701cc71ac4010d3a113a534c04302d1114603983690d3a29a4228844f080a292c66d812302d602fc0da4e2f9bba21525cece3f173938b62c785ee9c5713042894e2991d2377446d4e278356145270ecd7704ed2ad64d68ab49c37171c28a4e1788f60fca704c78d0eaa1d42700c0af0be537e63ab8df89bc71d3c5718b029bc31d4c3224dcf8996030c28b4dcb9ba2249a6dcc7810f7136ae3ef881704952e7628987270e561eec5ce865692bb0f7c4ae41df80da077c0b14da78dd61c726c7cd7704f1361e1ea83d712d2171c2894cfb8b1e2bda653c5c90a31320e20b88da985300f402085189833010c60c4c218db2328a5dfc5c719212c3e2c780f5161d2e5e0bd8952895707342554ab59c1a1d624d6c3191b0d20ce41988189297124c61447a9807a01045b888948eb32ad4197465f8eaa167c2d784e7016e1d44238800b002a004c1f0451d8bca14a21ffc7771b4d02e607d810111b102de3c48d2a80eb02dc1ff875d0ec224f403a88c902562bbc3ac83af06ce382c60287490a3a123405c8bee8a3b1d7405b8761127a01d446483ff02561d6457783af1c160d9c192874906b2099c67d80b98fa6274a05bc76100ea1d6405b89ad0172197c5cb88b311e217642ac851d0faa07ac5f38607090612f455f83a9127e1ea4653465f8eb202dc05c865f129617643ea8bbe9297197c05c80b70ebe01d43ac88c306d20ebc3ea8dc7157e30140938c828cbf02e44d680b70ebe01d43ac88af120204ac2ec85590a4228cc3a78747075e197a05cc761129602e449f494b929602e405b80751842096c1d7836506b2350e09588ca984302e44d6890897f710dc3de805a929702e43af89c081731d8405c8759016e2e5c03a88b3135a23c428e892f0d1e21ec3c3871f0fa631245f783b3134228f4036838b071a2434469894b12761b2c10f862c92971d844d688f100ea22cc1b58759016e2e5c391869912960a7c49a82071c012fbe55f8ab39b561f2228ec55b083e01cc34d8b4317f611442408c430bba2aca05cc0b70f0e26b43af87590a3a1f4c1d78a4d06ce31243718c050716357c1e782f71b860c3c05c8901120604ac7058d4306b205ac0b1874d0e760c9c42e865b0ab600cc01888f90c8a12a46c7890496d304ac2aa8da31a520f7258ac73b0e9a096c60b8b688a3b02dc4d6875f00ea1d6446188af075e0d94602838b1842026445888c70a3a22ec365821f16022302583c5af148126b64d68761127e2c1c4d680b70eb20ebc1b38c0517de04ac705868d162a26dc391833101ea2804665c925071223aa5f7c75f135a270258ac12b0aaa368c6d08ae2960f26b403a88ca954b00cc32249ad935a2a94583826b0ec21c8c197838b17dd2c1e05b87d30f0e31243918759075e04ac1b38c051abe36e458c8162954b01d4391838b140222c2520c00b002a332a4d6c75f0e460e2c500891c909b17645e686f9109926663c78791002921362ec87d11466148426a8049133238242d4800b13591c863ab8aa4816f1d7c3ad8075160e233445589c3025602dc346c3671abe098c52040b78eb601d4466875f13862c1c09588ab0eb20d9c05b890b04b6370c6e38b0906be26a4192806d1bce1a3443040b78eb601d4466875f138621342ad89910aaa26e439080b713a11c863ad8075119a1d7c4e18b0702561d641b38a6d12b221342aa89b90ab626442ac852b0c321a543ad89cb00ea23343af89c3160e04ac3ac84a90e422b3c1f1892713ae2b9c3a986d90c8e08a41188861064e2c52426cb070eb601d4466875f138604ac1b3884d02cd02f61b4825b017a3424571835e9b8f0da412d8358954b10345524dc384b60d825d4c78f175136e61e787c9017236ae2f0809c80ff1b3403f82c89b53096c1b0829c9b3b079c0ec8157013a098c1ac4d81881a08c44b947218e4210ec271804b01b2058a6afc1e703b2027205bc219016d33b60958a6c999f1e442ee87c494cb1d4c1168a64950715545414ccb802622e265bc16702da04a4036809c9953002c009801510c5329e3c385d9179a166c2d486f9154d320e12d8369134a02743a68c3b8dfe221261ac5b31abd26966e589a5133929a61298a68984b2d3c4b3453f984a14b429f8986984b26bc299898480c7018c0b64c1980de027205ec06706d2096c1ac835f12fe354c05e8162982f1a64400468d80620a5205bc71f016d12763c4878b12cd02de3468c3480eb1d6403a80b70eba1d8424e87d5182e0ffc49e85d9075e0d943e487cb0e921e3c60c4c178ec21d6403a849d016e1f5409d8c170bb22efc49f8759027601d405b8761093a305c3ea85d9177e1c8c0cd8bb51269305e3ea8759182e2e5a610c36504b62c2404c869911fa364403b8d990e7629aa60cc3b70e05305e12d83af06ca)))) (q (q (ReplayFast.packedGroup 6 0x1f1c2ae85a51a4e13fc20080e50dba1b043e883c10aba182425c89a110fe21da072c7d1113e0ec41e080e4888727bc2f4844318fa27aa221c55d0b4a066c27f87550a0227bc1fd874f1dd2100436086d507c6249c4e8821f1459066e2d2855d13de1d5406c8eeb03361f5c4f5844307060e2c2388959124e1b4418a8adf13a108d611a81f91109149e2008e970c8d110e2d287550aba297c53a84b309fa34dc758419b81b2066c2d2855d0eaa1f444f586dd03d622fc23886d10d66110c1b58b79066d110e2ae81eb0b4a2f9c3e886030bb61d545058a4d0272182425c852702d626842218ec70f8d066e2d2875501b21574768819b1de611c20cdc38d033616943aa87d10aba297c53a84b31d8e13f41e481ed09a6042400280271b5e112c62484249de71f441c189eb0d662934778cead06613b463aa85a50fa227ac1c68ed10706157436e80d9078e22fc23886b3149a3bc445888d1163a243a778cef1118e3ab456f4ef19d5a27fc4738eef963a254a776c6b308e11b763e885a50eaa1b7436a84709dd717a463e85a50aba13444ed846f08c627bc4f5838b0dbd11c623880150016004c1ed83df09f93ba63aa8d270a023b9e3a08ea29cc709bc73142658eca0992772c6ed04861962771c0571dc30c0413b4edf8732121a65ec78119793b7610882728a37146c2104d6580aa359229bc0e70a6d383e17582b30f8e1f2c04b8e0e82fb1a040be4edb86020bec50d4eb18bfe06dc7584e7f864639fa754c7731d5106a61ce837303521eea76ccbf108993b5e64288ae9dab0b0c38c4b078b3e2c1a749c6e51d253b4e18a89fe9b8b37144b94ed1880216942ae89eb13b613fc36886d709a22ac21bdc0e90a6d0bae1bd82eb05650e6e1cd837105b61ee2767c6db0da6004a766c0d91d2d3b2e2a88d369d9314bc2618c910a2604641e64ec78e821ccc762c5a509f93b0e28a85130236252a760c7b70e3a0b546994dfd9bfa05a2534c04514d130ee12c8c3a9d7f28e44a94d2b8f1e34aa75ec3971d7706b44b14eb98ebe105c33e865687af0f541eb85169d6f0ad452c4eb5822e2702733c6d31ccd3ace3a487ce8fb70c9c3ed4b31966234fa6fbc3d507a6256c6fb89749b0708846c1457b8af6179a758c5790bcd3abe48f8989138a2c0610f8b009d5b0c4c18a89289d57177c3e44ea9876a0d6a36ec5a90dba296a753ca5f0dae35fa752c6770ca90bb635e82ed0e053a8e23880131d0d16ae47585ab139134e624a8d389913068c644431f863e1cc269cc4931a72265a50fc57d143d33ce3b98ada8e3f1af4679431f8e3e07dc1a442a5863e0a9454b448984a20812017c489005d346e68d86409d4303dc10e83369d3f003400288b89d3b0d141a38249048e2ce2690c5c71a413a2e3a387890f163a2a74dc31b165d3a6619583dc9d2f081c19b47958f2a2d3a74ac7970ea13a4e30986529c9319e433d88f898c31d9c6304d07847636ca670c041007610e2243c7811a0e2a4a1a1c11719c239241a142e985d2104424382d09d23100434e8e6594a6399466b425d84ba0d62645c10519153a3e37586790ca53a3601a83da907b13444b384ff020a0f7c41e80149d17259c27e4e2980a238a2031c10500c5373603980671b993a2633e86711315350e6a189c097ab250c3c08bd48c5f0f4c1ec862f12e133863b38ce1165d3a1e005801518ed2996532890e9cdf06844088729068d299633686770d06255453289529593096c3bb83690e8a1d2456488849cb30e1c1c288d0909b1dd44264da98eee36a25c8c757172102f63bb80bc8d631b1435846758ed619d24d2c77313492d0e34d8b42984308a46104ced8ef233b241ec75710792fbe3b88bee9aeb1da46ba484d8ab221326d4c3651b5124663aa89189c7f1d8c71f4d3d8ec634f21f3c3d907cd2e463bb8b9096d3133c5b44d9d86ce367205ec699017937be3b48dee8d631e0c3584ddb845e376a3e0c7790f8119d633a8e58934b0da44d24dc38eee370a4bfc74312fd27e62d189f89687156c5a14c178c32305a5aac07516a904b6193812c9bc318646f0494b8082252a691c5611a452cb63b48b2c99bb154c66e4a198eae286258ac743162933b61b38cec96b31ce45ac4c398ee630e25e1c6991785054619281509bcf079c6f3483d8c3a20f24b1c07512c52f4e03a8bd2999f1de47374b9f8bd22e7a5c0c5a517011f0e3a987c297531dc466746318ede2ea224cc4db09310ba6244863083ff0ba40ff4b5d86d219b44ec8b5d16dd299630c8a649d0b038c741c31906613a06348827689631c5438c8477096139fe3bb835a98df1df43bf872718dd39f63bc8ac89cf71b5c60a4e798f121e2c5224e7783ea09320bec05904ed04b6096817d01ad39d6036816c9ce70f541ec86529ce32e7433e84170f6a1962588c777162131865fe8c610f7100be017840e9cdf135c097852298df31bc59e4e6d85ba1952599c543108303bc59947f38fe62102735cd77029139a62c684a70be9399e30d8640973f15345cf88c09c9f1d1c3cb87951c9d39960828a249c53015c4fa4d3d8dd634f23e1c61b0f85349e3aa84d11a4d378634c8de09b1338a44714ce599ca34da3acc7f70fd236243ac462f8d0618ba731c1f1049935d62998681082e35d2730c5c70a6610a2683cd070f75397e31083291c11397620286489c7f) (q (ReplayFast.packedGroup 6 0x2340248045070e225c29085c10be2072c43285eb0ee222ac37989228bd701240078005008a003450a8525110213045d14387801e0f1c74f887b000a003400b853707a10ad60758cf4834b21ec3b080e5001e0f1c74f8005001a005c2c282b5112e069406c85eb131a26d41c387410a02241a4dac8971ace21ea4c6c58510f6003c002800d0532220429888a70b8e2b9a1c3c00f000a003400b83c71d3e21ec3b080e5056a225c2f581a501b216141c38a37120f03bc4404387801e00140068017078e3a7c43d876101ca0ad444b81a5022e024c2f18907114e0e1c0078005001a039c4324907872621ec0078005001a251454988610f921f4c45345eb81ca069404a8093011a03bc5138755114d0ad60078005001a005c15a88810b1e0f464da8864856b012402285210b8221ec04a8093011a28543b888ab0bca2a64379846f16da241c39e8743012a003c1c9837d06fe0ad20d2c87b0ec2003c002800d022e06940a38145014a17ac28a89e70e5e132c1a482dd149200740f883d09137044c62643c790f60c4c1988043008a03640b283c714d114365b98a1c81cb229c295887b0ec20254049808d0092010c0078005008a003407288810a5e15042a38897113621ac29085c10bb222ac3798b6d03d605941c3810a81cb21ec4c680e5111214e44e9889681cb2634072887b0ec2003c002800d13aa225c1c189450de61434549450b8a161cc24eac87b13a72dcc50b498d8a5621ec3b0809501260234024800f000a011400680170a6a225c50a85210ee2170445586f307062db24aac4170f7921ee4aa887b001e00140068315131a21841d78c0506ce3a7c4e6c9b5193221924dac38d114d26364aa8781062a229c43d800f000a00344da898d06ce3a7c64c89c7871a21924c6c045008e0d641c98049001e0014006838d10ca32644358da3131a225a4dac87b008a255418a800f001a001444089b50086271c435833101b203d40b181e110c9271e4aa8315001e00340028bb5110126d60078367176a3a7a4c6c043008a0cc406c816314f607ac44d49558126023404a8b6d127b0e0c453492387022db2483c7750ee210c46d388aa8863274c218893d1369232618a8ae48c5b362c31644318862271c4e987d7131a23240f587550b4a0e2c4918daf1a4e0a644fc8acd0f5a1b441c1890712a926fe1408358931b232421889c70abe26d44e9893d8706255418a833101ea393a204c1050811241e76989cc9193232448380e71cc9241e1988315167a2552474c07302562ddc2468d5e90cf1dcc3c383af0fa61f22218c43113a5030e3c080c2886310c44838867127a0c4c5008a8090cf01d421889070d2223a446483670716248c17e8a01159e084413983110e5e255411d83a719da0d6475489bf021a2754239c5351c3507ce3c081f28863274c23989cd13b22a044ff821f086111ce4e98473149e167c2d78acd0da22aa44c684a90c361d4c47488c90b0a2e1447b8549038a0dac433804b08760f8c74187c290cf167c2d78acd16661f0c1038227045e0cdc59d886701b22e2c49e4b3389e613e40b64a4f88e6274c4da85850a822d5c72749a3814a10e2474c9d3134623a40738331062a3ac24d1c9d308e616142d98b33136925d62548aff1cc2171c2c885f30956071c6aa8ec10e3111ce23989cd13a625d443f8a8092eb1b2c540447393a611cc72748a3844e293a0abcd5f02ae1232450c5611c7511ce1c189551b5e3a5c4da84730716248c76389070eae18944d189751146228418a8b1d065e0cc446482070042083406f8dbf0fd61f8c5b1898d170a20b43f784a90a923b4438d82f905fe1fa402d81c7087627941fc4ed1934625d436086c50d9a1eb441d87d315fe2752763cec715030e2c49144738eae1d1c54084729d8f2b3c758c38312a93a5e6cd8e659cca23a2741c2910c7d39961c689d29b3715046cd4e5d80e60dac14f4e4f871a23a25bbc55b16ed388617d8d129b7f15847484daf967a29cc4aa4b3d8706274a559c77113422aca593c2cd005a08da514c0671b7d287626785550a01205618a83768ff310042b08e6484270bf410946f38f0228720d2c113028a32240d289e688e71e2c3c48acc88631b2c40a40e98b1e151c3b080e9029605145148c57167a17c459384310152044c00f847307ea209c3fc87f50fba174c1cf86f29b4b1dc43e34b278b1e2c9a56ac10d15a935d64d086fd05e934ae1cc837299cf1cb419843cd961a328a088c5150a2604441e647d18d2a1d7c12284171aea3ae45b286590b921cb430a86131c420d2417081190fa1302e3b78d2a97cf0e4c4b14b5384120c5c1974b4d88022d325a5c7571c9d2c4e06d8e8295d701cc34d829a95bf18645754a2b80e615541b487790256368c5288a2b02d129d634e8e5c945b15f458948bf80ea0c543c0873080cb08bc032481d89ae049429247d19696286c3fb84a30fbe014421c46af8f020dcc54b817102e6302a158cda11b4904761a48345035604720f9c39b00422a5c1b987b90d5e07cc06282a881870e6c010839915262ff454b87b9018607c440e4251802a094437e82b105e91b763998b528dab05340648ce68d0f3ab419744438e9e3a8a201c40307f61a1a0cdce910d3a38ec55b822707b903964f7819b088615742d287550a021d0427f83fb0e9e3ba43e889eb0d66) (ReplayFast.packedGroup 6 0x296a1bcc379139120064e4880106f32fd45678b0485530c5407b80f501c60aa4606837897eb302c4e44bb785fa3b72400c9c91362240c40088c5176e302a400c9c918fa01d410086eb100224e465e8c0a969304344b14801939231f4100836b136201d440089bb13ba22344c4807314ee0f1414e869d138a3744582c38b123d0f161b583c5147a2a16093835894ef01d41b58801137622344c486eb0cee272411d8db30caa27143a9869d13f603d45f249fb8e5a0cd410389fa911b1bac33b84171a9a2aaa400c36b19da00140958951001e1e0461e8c5b0726170457a8b0506b1173e37583ef80ea32f2100c36b136201d41f7874d0e761d0c44689390b9e19ac100880113061b8c65e8a84840319ac39d874d06d608ec100825916da29dc039827d00ce300a53bc9390e760c445fe834912a2043419581631bb6005a2e7c5cf0476305a2e7c9c50d061d0c3a6836b0b9e01cc3338a77053a17ac48f82f70dc634422e7c9c50d061d0c3a6836b13122eac5fa83e914ee012c0338437082a109414885cf150b25441948b4894ef0c241b58295150a081c1158a49002e036407a80d114ee2392446c36b12fe0c94193825b131a005c49e80670cce0a541158bf487df30dc6028075111a27141b589b107de24e47238a5d13122eac1f485cf18152fd64e2891f0d963aba2e7c07518c63b4c3798a93123e3af41848295009610dc21d8511095a301a1f7c36b136222644b687750cca263404f806d06be36dc14a810d0256254410389bb13ba318c62c83ef0b9e1efa446c36b13621d4c046866b17ea30dc4468c03040e089c00b8b3b1272048c05e4c378476096c49c8c1797fa302e1c1895097eb19ac5fa4c05936219b4347898917eb01cc44b893917df2ec45f2c38d11c92f5e1b489f88913049c04e42af86520abc2444bc3861a1f32474c4cf0d2e1d42002c00511d1055e0028156978300146df4ab3800a2aca3fcc0050ff12e8e0028d74880700142014b95800a3b7a5c8c0051d19066e002819a971700147434487800a121a5c2c0051d2120f6002883c88a30014228495d800a25724c6c00513192db60028d5e9687001465b468d800a1a3259ec00517dd22ae00288aa912f001444b40bd800a02f204cc005013128f60028a3c86c300141b04a6b800a29aa58ac00519b52c460028d0a8eeb00143ba4b0b800a31da581c005161527f600289fc87b700141ed43e1800a0f82235c00508d5292e0028a4a88db001423643df800a0f7a230c00508c12bbe0028bc0935300144d449a1800a26824cec005133928960028a24813b001404e4aeb9bc604ac1b38da095bf1d542d28eca959b106463f4ac984aa186208fc03d023d20462e588110be12b1e2a9851e9587039c64f4ab985fa1c5228ec779160604ac2ac851c9557105c33e86eb1bde04345ca8d3c9533001445c83db07be14ac2a38bf511021d54762464b8c9630da176c64b05d910c673f8430950330ec2184235846a10c2534cadf0861299e605843094bb2bac2184a578c96311a527c64b1bed28d67538430944f31842184343868610c2509cdd908612826564843093f32c4421849e39bca10c24eccde10861275672f843093a7192c6c4443f8c9610fa32fc65f0861273652e8430938f393421849b599ba10c21ffc3ff086102de05b8430931b370c2184983942610c24bfcb15086124f64bf8430909b213421849238c962bba489cdc708611a3634684308c6318c4218490794ce10c247ecb91086122ae6ce8430914f2f0c218489f968610c244bcda9086102f605e8430911b305c2184885910a10c20a8c151086122264c18430910723f42184099813210c2155c2ab086121ee684843090ef36442184873989210c2435cbe5086120ce6bf84308eef312c2184775941210c23b7cc5308611c1e65684308c87190c2184703955610c2380cab908611bfe56184308df72b1c21846f9922610c2351ca570861097e12f843084c7098c218425984b210c212ac255086109861308430883f107c218465b8cb610c2350c6ff08611a7e37c84308d371bec21846218c4210c212dc25b08611a663b784308d2f1dd4218466b8d3210c2333c69b086119963bb84308cc71a5c21842678c96099a330c64b0e0509a632582688c3f19ac21846198cca10c22f5c6630861109633384308847198421843d18c961c021e3c64b13b10e1e325870681cb187c218408d8c3210c2022c64b0849010e32586a08073192c34f400f8c96108a006c64b0d45001649e887b001e001400680e5110200e45d888648073023401c81e5001e003400280e51102251443d8043008a3464435816306d621cc56788590716229a072c00f000a00344a28005001a003c1e8887b062600e40218045163a21ac198855f008f036451a4039801e003400280391102011c5d8887a809309147524047914e0014006800f138d00e60078005001a229c4e3887b01ca0c4c1988761065e008410380d9114e01241c38555112e1584444800f000a003400b80470086220c4468039008a26b41c58877140227fc1068873113e1fac1b5816305360714336869913c610c44f284171d26117a1c3c87b0626003c74f8005001a27320d2c05917ad025620d88330499024e0e78e6a811b03644f8887a8093069443d876101ca003c1e38e9f000a003400b80950126))) (q (q (ReplayFast.packedGroup 6 0x268456288fb1632379a512c3cf147a27f447d8b7d122d0ee60f58a1913561f544e2872d06ce2fa451288fb077227f4513ca01122d28961d787730faa2dec2ed8a3c943327143928495092e278603a87b6938b01d433b89c493970e0c4a449c98a72392a4e2c493092e194a4dfc399144d047e589854d00ea2b0c58e80e703960cc40a5833713e21ca418b801d1376047c2e38a7b1aee38441d149bb991236d24cdc4010ac228924c4c011001204224b6c7331ab9255629d8d4692a32db412b8add09191bf63c886fc82671a5c20f813292732b5c168491f864e38f2481c6651b6d099e133835a91cb1b8c30f48c58d3a2b4a450c1e71ce922663338073112d200633c84171b911ef61b581e1079d1abe200875700e62e144508227045e011452584cf0a1703f428144f586d62d6a1bcc7570802335c50c8504856302343a84251824e0ac2100c41f1039056e2a986a2802f27241008bef002e167c3c5891f0eaa01d4128890302b61eb41c1838d18fa254447283150f020de419880d901ce03c406f8d271576231463181a913fe27cc295855507c615844e28207041a26ec4c48a6912aa2fe21bcc68309ea27120adc25112060de40ad89390a1614ac28dcb191a4d142e128846f1206247c23186df09ea142c1bc851b097626242cf856b0eaa01d444c896d13360cbc103821d041a27c406c8abb143a0f8c20686391376108435784171d2610cc6e784a513d91abe3c5846f08c61abc4e58c7d071a1a64439808516da2f0c37ec9a11d560272357c36b0f5e30dc14b8e1f0c31146e46289f101ce2f920adc46308de1b7c28584d10b3e1e2c3aa807502b60cc406c8d271576159c20686350ef20f0658a875082b70d9447e898902b628ac2068635078226ea285c4011576036440044f589a21e2c33b868f11fa262449c840106262c6455d43c981b236c200bc9c9002e0f22279c6d10cd6241a1e4c8c517ca2c74605401797de272400b820086ab0bdc1e74017802e240c128c91f159e302a01bc67f048a2eda00bc91f002e0f8c01b896704a2271201bc01707c60dac48f8789006e0d5449c898d079227145ae8a548793199412d88fd09a622221aac3e30eaa0c4c12889c50da22abc5344251843e28ba01bc017123e094401b893884a309443c4875500ea0d5427684f3145601144dd836b0c36228439089890783278458a87510ee622344e5435587c6271410f8a3884a328ac1b582510da237444e2425193761e243aa80750f5a0e0c63e89510f020c54285888d1312374428d40378f12247c3aa8355006e1eb41c18c7d0b9e254201bc91f06aa13d403a80170626247c1aa86af006e16cc47284f309f20f8c3aa889912da0cc407880df13fe0cbc4e28207041a186c32087e30f4a01d44c483130f12247c44c899b070625442e789cb04a204341a38349199a0bfc25687190dc619446d289e10f79094655f846506d6059c0b48b6d07920a2437e82511c1e2e8a01bc4f309f20dac1c98347021a0f040b34017923e005c01b46af8cfa19c44c4851b955227120afc6d11551005e5c08bf5002e057c49c43558da20d5227acb8115520d5630889c4802f0dac28d84f502ae005c2738a3d024e26fc0b1401789ea066c2d988e517021d5444c896d13360e4c1d783a71352272c4a8809f1bce0c541aa8123069e1d44311801700320a94357451b83362e041b587550a0603f408280170c460c943a8851b075626a41aa8b6d0f2701b40b5451b86d6290c093814d147a139e3d283ce83370dac3a7874109ce13bc0cd816d00da13ae4d4899c83371d043a78b6d03ce0eac4ce4037923e1d5403a80370f26057c49c815b0e961d0426984eb0ac2066c64589c5002e30346e8866689d71d540ad84d30e820dac25d84eb09fe30d408280170a36053452844eb899e278425d898909a61d043a784eb02ae30141c6851a980b26ec1b5806702c6049c51e85e310ce272c446877504b625ec0168bda8a370dac0428017178626a456d415b86d613f4282856102b603f4082810302a612ec042801714862f0c4d444098ac2066a0afc313167627fc10387c3138900de48f875500ea11940af874b0e9e1d0426984cf180a1184204810500ce15844c4851b182e24e459d8207043e00dc24789c4982f14ac4dd836b02ae058c09385e310ce272c446877504b60244382861e980b11941b58c05138a184449c825315b60ebc1d587051ba22212606c36b04a62b6c1b083ab135229bc5b680b301761f3243fc6cb10fd26c65b6816a82bf0dac48f875509fa14142b0815301fa057c0828461180a27144d8821f14762cec51e8939075a290a602c6d7044e328a4d8c9c50072087c1ff89b097eb1d543a387890f1a2e044a88a7394e614125f7c38b139129de3108665064a1d42530c0d9157528ae515800f1b45142e4dd89e11552271462d860d0a152776006877493632cec49c4201840226c407789c910030cc41bcc3151815080640089b1139223141bc890306d6080451e830717de24e41c689dd131a0eb4093835914c229dc4e54a618f0e2934530866114ae1cec6de8a5a97df2fbc4d8420193620e344728201176224e2100c38312a20c541b5838d11ca26c407a8bf5079e0e4c1d789cb187a08025fac36b16da123412b815515da0a525d5c9a9079d27761b589dd000a2eaa582c7530da2) (ReplayFast.packedGroup 6 0x195a2bcc4b9089515be2bc88de81e715fc2c0875081c3007c0e681c70bda24c43f687e910ae174c2b78c570ae20ddc07980e11c2524c637682f90e31245e2e98907803e214442788311072106474948fb8ab22ef246ec4b903da005a00fc01f134d22f60f5816689fb15d42bc84fc9143133c67244978cc602345484491883e2b1a05fc5fd017e17ea0cac1eb0bf1007e00f88fb092e124434881950e3122363b380c281d3072c074488b8eda3b22426c7631ce11dae3b58e9c890f1d9c24348498ec62e72423c763111920ce3b68ec287371e041cd41a98f0206a2415c1a31cdd1a063b489c8834b1a040d247d7807e36aa3eac36b12a11abe2b086ae8edf1da472546f38cf63b92349c6931dc5152e2a58d648d2b1b2c58046858ec63a3a316c36b114108062ad82008c13079c5e146078ece1bca002c367000918160488b6c8c07158464545e9892a2fda2b2c5e90ac915a62f4856883df17a40f745bb8bd216ea2dbc5e90b6d16d62f485b48acf17a42b344bf8bd212fa25dc5e9097517962f485e48bc717a42f145b98bd216e200bc607002d180630080168bff181400b45fd8c06005a2fdc5ff002d17e6304801683d307a400b41ed83da005a0ebc1d7002d076e0ed801683bb077400b45d58baa005a2cec59d002d166e2cd80168b33166400b41eb83d6005a2a8c551002d15662ac80168aaf155c00b45638ac6005a2fbc5fb002d176e2fc8016896f12dc00b45d98bfa005a25cc4b9002d175e2fb80168b5b176c00b45a98bae005a2d3c5d9002d168e2d180168b4b16a400b44b38966005a2afc5a7002d078e0f180168abb16b400b449d8abe005a24ac5a5002d124e3ea801683cb079400b445b8fae005a22ac55d002d011e3458219008d065617e819482631b4454840478f5a1b04316401f808e260400f845509e604c4249845b0f1612544c98701080213441038abb11fa03645248930892b0e0c4a4838d062a2b9446e44938ea60234333849509221b443c48a910f5a0e344c987d711ba005c2a08e2c8263007c023898108aa13cc3a98585093a264c342845b0df21b444d58707040e2ecc45e813109251a1600f80471302115424e89930b0a166c249c493002d13ce3a986d70edd12763a9808d0cce1c042008ab70b5e167c11384f30026211a249c5411961116e00a80130016211a22ac9cb133e3b4c0cac38b122d04c600f80471302199c039889706d624c45108383021a2a4c4a440518d2e107c2124047808e23ec4d3838b122e01444c985450d1e007c249849108aa1b04365899f0cd610cc1f1883280a3116c3478051002e011c47d801f195e04c44cf866b0eae241c4d387d7093a27aa098c6cb122e0e2c4d340898eae08b4534405180ea01440ca89a680a31524249849100a20f8c0984051808e23ec00f8051132602244cf866b0eae241c22dc6c108ab1a3c6574089935601444c98549092a125c24886890bde1c4c2c286c1134e1d5451240518a92124c24880510d0a267a028c04711f6007c33589a7011a125c2488d7d0d821a3c3894047884e124c24880750d2a0ee445e882b087210cc0258051008e264c1f48d39133e022400b8455134e1a5424a849709221d4c57387130bde31cc5314455884e1a5403a849109260ee445e882b087210cc0258051008e264c69c8089002e125424b8c650bde1ca426e8d1304e20cca044c075134e02240cacc650f02272a044c01f0d2e26ac57385d915122f341c982f3109a043409589631261011e03a83e312be115444584950926136c42489ab0112005c2af845b0a26146439784cb021a011c10c82090329011e0238332811301d424a8493138a265c28984c10e5e269c3aa8495092217bc63a85850112275428249c5938a269a4eac10311b927162aa87551a6e16146584849892a124c2488075134e212400b8c650bde31d439487270112144c46e8a83132d21263aa84950926157c56f85a5132e38ac27e482b8922124c1dc88bd003e14ac2a485390a8a005c4cb89930d2e133c4d387550b4a285c505893301b2211c4ea89f71291116e03a8997099e1764577810d025624c4189834918f609b419743b98d2a153c65941959a2a0fe2044c1950661007e4af84551116124c24889c50c1a185404480170772260433e8549086610e400f8a1907f2209c4158b631092116c22a8495092217bc4d6859687730ee44c98a198112005c2a08a1913562714306899f092e124433b8cb10e26161436089a70ea628966398a5a877328644d589c50c1a267c30584970926124403a8757080219dc32c87190e261b046f4864711f6081c17e8245122e24c41188229108e27cc2698c391291022633b89c50c2a1cb424b849300ea0ee445e8659144a022448b838919322372044c95f0112222c500832f162608746d54a258cee124c1dc88bd143226ac4e2860d133e1854396895f08aa222c24889f1176a03640738e55132623744168be1169a394c4c08a0f08650ee633b8497092601d41dc8931144a0dac5134a25877224c40f58a1913561f544e2860d133e1cb451280970bb60ecc3e583cf0c96295c3c787c9150e265c5178aaf09222f746f683e30d3a260429c8a46945f19dc24b849300ea289e47d82450cb128964e2872d144a0f3c51e89fd144e23ea512ca25021a2f9a512ca19135627143968a250726)) (q (ReplayFast.packedGroup 6 0x252c26485091b0e093473b81f11cc2355423e847f12920b1c40f433d8e5e0cf428a47b18f620d221f5c5c70e560fac28947b19c721ec21f5c7250c9e334a162c0870b8e14d41328677068238fa0fac5851cc10286039856102d9021e69085c70a6a14243b08e571b0e279c53d871d152a046c08c87270efe1df437183450a2608ec16f84150ca2186460d866d0bde021c3f4808b1066267c3f7881908f210ec4d5805b00020932043c5c70ec214d453d877f1cae14246c3871d0efa279c08d8a95068a0b7c39385130ca2306c2f785f304761b8c20a86190cda04640438adf1aee0734050843b08f21f9c3ee879f0e36212c42d859707d20fac36787e303e207d416240a38142028c2f94af3815a17ba043c0870b8e14d42848d8714f62b7c393877f0efa144c60d841b0bde20bc3fd847d0e352bc625484291aaa11e421d4aed83a234fa573c5c71c3a2b7e2e38e0083a705140e9814695bb183c1a44ad386ca096c4814acd842e03ac52440b5822e044c3c6857b10622b32059c0b501661132029c0531dc12b1e4eb80e706620c54543c38312b1294e03989908e171a7452946738ef226a45c48a6a85c70b8c1344605882e18341f486530e1619ca0efcb77025618140da412d824603ec0ef812d013913ae54384ea9563009401183369523040407d886089cb03d42724a898eaa12543d64a87864a0c9c4304a738dd634b469e8ba70cb12736139823b0bd502f605e81231399298e33e8d1694ab1bac62d87130b8212842fd41e383c60272523c59b0b4a2582517c5fd0906005a513c5a50f59212629c85c7109105d611d84150c3d05ce0b981751389289634b841f0aed28860ee81ed013921162cb87dd1089286e697829494331dc42d387c884a3023c1284a1782560d9c0f5816b15d601bc4d48af4940b13442cc89da93eb039c6d849ed8ee21e3c5a049eb880204c455d801289231a5c267849093bb28745058dfc8997105c2548d470a2e146402784cb0b921f8c3c649d58dc6108a0e9c0a503a5047e5798d7c803f007c08f4975803e25d2074c01f01d11f4600f87d09397007c62f49c9803e3b6a4e2c01f13d91dae00f876a9357007c71449a7803e31ba3acc01f0eb1267e00f8d3287cf007c1f343a3803e0e8a0e8c01f03a1037600f80dc903f007c40f44cd803e13324cbc01f1865264e00f8d349303007c4fa495f803e356a4a8c01f19750e9600f83a48fff007c3ff4949803e30ba4a1c01f1999074e00f81d2925b007c604483b803e323241cc01f14351f7600f87dc8fcf007c3f347fb803e20e222fc01f08bd1fb600f87ec8fef007c3fd47f5803e1fda045c01f01151fa600f87f48f3f007c41d478d803e1fa23bdc01f167d160600f892c8af7007c59c448f803e281203ec01f00f90a3e2c78b3480f30e3403c8207051e1e341978337062a250a119c007002208ca205c66b137d0ff64f1825b1612108215bc68f11f10a864d48e0a80f31e2c3c487450ea616043a287530dae191c1fe83e3051e1e3403c83310e5e0c544a68d8d128d01e6147878d00f20c541c6894280f31d143a986d70c8e102c240848f051e27bc3c68079071a03643bd87470e921d144a188df0c120adc102c73d0e9213aa03cc38b0ea61d1436b864708160ff4320828f13de1e1c3c587890f1a1e641c688df128603643bd87470e921d1403c86050542277410240799286036424284810ef61d1c3a4874500f20ade150820591a603d449a40798e921d141b38949024e04ac091857b07b617fc2b2816d0f3e01e41028091056d25261b3873d0e8e1d241ae835f02ce0eb432e851d0af615942ff42a195260e645fe810d06e60dc411d816f0542081406b84609287253407a88d491bf364c43ec8e1176a22b242bc09718011e7e00682608b03004c00a800b07b61e7a147c58110ae1e243c589670e8a0a3c3ce8d7c8213063c084428f8f121e2c4b387450ea60a3c3cfc79d0c8d0a3e117822704fe0a3c43e813b0f3d21f63c4878d10fa340c1dd8b1d160d21f63c4878b12ce1d1c3a98ecd0a091e7e2c0866b10fa063c3c4878b12ce27bc3c6873d0e8e1d243a9879f0a0a237c08488b50192173c1af88b291bf1e243c5896713de1d1c3a98e8b0a0a12742aa80fd1bba21ba2c0c87d10ae25242c0487d871a1e243c589670ea61d1c1dd850501b21e343a28e7911aa1b5c18a8aed12e51e6e4fb89448b03215c0c7887d0f121e2c4b385810cda1e6a43ec753092a237c24e8e8a8f37254400f89ef0f121e343a980750f36340c4a1887d0a923a2c2aa8975129d1e6e18a87890f16259c3a387450ea627dc19780d9040e14143cd864692a31e243c589670f1a1d1c3a98b0714e622d24a4c18f13de04ec46f8d1f003e21c447a811e91bf1e243c589670e8e1d143a984950a0a2ac44c486d712e600c41c5823290af1d143c4878b12ce237c0c7894912e6081c3c687470ea6215c28289f31a05215e06c87450f121e2c4b388df031e25244b982070f1a215c4f9894690af237c0c7885712931e243c589670e8e1d4c36b879b002600540058e8b0a0a21542b0810891bf1e743a987890f16259c3a383bb0a0a03643c688df13ee251a46fc7890f16259c3a987470776141406c88578e8a1d4c29345ed9dae22d22c0c78b0f121d143a98d7d0c8a1b5c36c857f802a2bc219fc72d067e) (ReplayFast.packedGroup 6 0x1f541e78327064a019c1a7886106bf1f4c46c434f864e01cc192806710aa02dc33c806d1352003c3a7874306d208d4437812b06b214a411d85c11c7d08d633c8075082e14e453940b786d22264332825b131a02dc14a86ff0faa019c036877513521d3439d874f064e0c94489886308da21542358461021a049c095814f02b220fc25e809d1b9a14e4540888109d6179c1f484c309be2efc1fb40b7931a0da405b806d052224f43ba40b789c2024444b866d017a081c12d866506d20d3c5eb8e7d07260ebc1af82250c4208d437187050d661aec28a80b70b21165e53e89528b2301d444b866d017a2b4c4e7851313ad066e53e8958816f2f5c3328755016e066c6f5451595a6226403a85db0b22144e3dc8ad10f02367a1afc25b06d20d3c73e8bd7075e01d4332835f02460e4c27081e70122225c33680bd040e263456988991722144c018802d045625ec0b684a10a2a1b8c38284650976127438985970bb727446dc89528b2f01d42c886cb0f721e044874591932226e460e89268a2b079c1b4816d017a096c332889914122214305873701ca145436f84bb093a17642ed87ad00ea2b4c09d851d93ae350c4db89570f02130c18a87308a2b1d2c39b8483096e14142b2451388da0f843828884869f13840f3808f06d21d3c1938325069e04ac4898163075e00c4571846b0a390d3e19283270e9a13840f3809104b619941b488850a260ebc1a7870502c600c423645138cca1d3412d8885064e0c945c884e103ce024405e898d11320da44898abf164e1f34289816d006211b423087050976124a289c1530bb2159425d848312d5138605e8207131a096c332889906d21dd44d4874d0e761d3c193832512262e44093812b013a2214540869b0a2613845c883110a2a05b429f822b0b221f6424e89cf131e249434a89b68b23116c273896b0ac914fe2358461046e0e2c64b4515840e1f82270c12b021a225c33680bd113207ac0f084e08a27244c095810d112e19b405e898d11320da41e787bd03d613860a681570a0601d431784e1182223b2270c53f09c22244470898512ea26ba270cbbf11c6261c57d89bc88fb0da414a87d500da2eaa05dc4ff090233fc208808f01761d5c0b68165141628741b3813888f7298419b43798d3a0de221ac757045e10346e2442d88f611dc21941db83d2076c04e442b89a60f7a1fbc5850c010b260f484b9002d07de25c85f883a7127416284bd0bf5050e310825500a103de11d80eb821a2d52012cb3b085a03dc456811716aa07c443689630742235c1cf80870a7a074c075895f040e036401288e106262a4c46a88cf0286052402a81f711b5050e3b0808701ee22b408b853d12c62d541d0839f004a21b40e980d901d6235c0f88e55105a036c3ef8817049a0b24467895f040e23841898a9311aa050c05683f7190607de22a842b11ce27fc0fb442b8d3a335a1fbc519086a1ed446d8d2d08aa19b43388cd711cd0b2616485190a2e1ed43958d2d14c619c41fb42c987c623846418455059213fa012c3130a7a045c3b084c315d203bc5b88a49028e05140128a07085602942474469893a125450543ef8ac62eea07bc0f711d507de1bf88d081ef021c07b88e10bd212740f5845b0bfa0e0c2e0860711a903de216886d11ae021c3b0852f09860e0c46a85cf0c0e2a4c1f78bfd117e318c08c86e703ee138412680f718d910b6475838b0706234456788d4867b116c3d642c98bd223aa0fac01b04f1021e049808b06720c4c3b085351582028c4bc8087073e0e841cc85c712ae0dfc1c08331065e249447580df01e2081c4ff8211041a1f8c4e789090f1a2f04255898e8127028c043839912ae26dc67d838111d5022e19c83130ec214d456080a3010e0e7c1d085c70a12232c08b853101262d5428a8519136e022c11d84c10e4e105440c8cd30dc60b2432884270ace07d419e80d91492398c0a3433d8a0229e4399861e8593171c08b80930a32171c19e839f0742252c1f5864d0ca21ec2163c30716d90b162b089da814714d43b080a3058e0b14043839f07420e642e38619095e17cc0e68383071a2352051c597058e0b1404383990b8e14d428487610cda028c1038d8718520cf41c188f3116a0cc4010868f0d0629944a38953041a1fe4445894c81470b1c1628087073e0e842e385350a121d846c38c290146334c393877f0efa144c16487e70d1e106c41787fb08d211f438b42c99296267c216859081471d8429a85c7010e30a42848d87058e0b141cf83a10d1e028c4a58b650fb9028e29a85c7010e0e642cb87090e1e028c38688f305922992386c5350b8e1c342f981cd01461c2438782c91cb120ce11788c48fcf2bcc2f845978d22165a354c08d0c81165e3b085350a12361c16382c5010e0e7c1d085c70c322b9c18084af06821c642f7871b19221454354847d09921f9c42585968c33171c61485091b0e18644a5883316ca343c3eec6e71aaa306c2c8c4690bde16440e846198b8e30a42848d8712ea2bb22cbc5ef0be607342cb447f8b8e14d456f8d8e858f0b14043839f0742171c29a85090ec2045c6c38c29067a145428c809306921c9c2648415129608ec66986e30c3219b4163805915e10b1e2e381170ec214d428c8415010e0cf41a4823b058a14543938cd30dc61864336839f074230a4049808b1032))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2228ce2f10c10d3e16383e9010202dc1b4845108fa0f3c11d825313520d4c0368de7069e05aa228c2c707d202dc1b48a3d077e049c521835904760a046cb8163069f10d42b0834e886b19dc1a68a9108690b1e16387d485130da414483ce87d3020419a89a5075e2afa144cd971479020605b83350102139412b8b6d08a20114273828907d2270a228c36902561e4c33943e986d21f4c3e089c08513139c14483e913221f4c4c743e98102139412b8489066a2db427382890c0a053c1b48127147a0a7c336809d06ae048c05b8509008a094c11d84510cde124c3e985fb07d119be284804510c20414337460586d22a2c529816a8513139c05b875d0102139412b848916da094c11d833506d2109c33e85390cf20434545816b1b4201b414488611352267407e89b91c0618144e846798a72105c33e84eb8eba330a273c0b70eba02042728257091208ec1b484e70cf20434093814f147a0a7c33684eb082e14e466144eb89ca095c33c808109120d5c09184e704a608ec05b8695020a13aa34ac509008a21542288dbb10c513ae04084e504ae122433c814f06d2049c51e829f0cda2db404e8357024602dc2738509008a1ebc129823b09d6261444084510cdf00cc33744eb821a1d7406c813b0a5e1efc5df8b990b82116c2c28601097213aa33cc7af016e0204272825709122db4129823b066a0da40b58da100e601b414489a9133a19e442a80fd1c0604b233cc36909ce08d405b44e78f5e139c04084e504ae12245b6825304760cd405b83690c9a05ac6cb812302560d5c51e809d008a261c4378e5d08a20414019866d0cdf112c1fb84b88c9b0da4039806d0ce6261a273c7af016e0204272825709122db4129823b066a0da421384e702d636840368289135219cc4ce886f0e7e1ccc07e8c030105139e05b867d084e1d7404084e504ae1224129823b06d204ec09181270256053c51e886f053e041401989af0a8a00e437584eb0caa1e843d1860b0c8d12265b683690c5a12240b344e581020cd405b836902760f1414b8e7d0faa0a54025807300da26944d4899d06b2053c27289c31322275c29c8d5108b51396399810d0e8216446a18987071a116c27387a313a600e42a4850117ba26bc1f1858f09c916462c8898f08b618de29a86338b8e09922c8c5390b22212422d43cb938630f44a74361954a380a1a7c1050303003c6d1818081070d3c4e14081816e055c19a836907960f0c57a808300e615842b18e5d088e1a7414a866d0476094c1fb89a515161f4c3e6812301020d844e04081810223621b0c361136d0fde3ec838d07ee270c21ac9b919f623b21fbc34d069f36cc4de434d8b8e38fa041c33506d20f0c57a852b0106136c2b2849305d3116c15dc36915ea164405b408386d20f2c05b834d0106056401c829e81070d3419a836907862bd41fb80830aca060e22d834e81070cd41b48a8b0786290c57a80b7093a020c082818181fa10d2041c49d07860da41ac823b066a0d743a087331516290c2468af5079602dc0ab852b02c6379c0258067086a020c2738505078e0f8c59b812d931636cc4c84083813a06041b4812d0722020c282841105d2119415d408386d204b404e81830106119449c43f7866a0da41fb443590de2154424886083070da409680d7030616ea1a6c3c307960cd41b4834d053e01b40ac899d1bda0fde3d1834e869b0cd41b483c315ea055c1fb834d06ba0d641a78bdd0512116c0b184f70ac90d361fb833506d20f0c57a83cb02ae14ac05b8123024e05640a98295114608ec12b8357086a26142b289af092620041a689b8886b12743ab84351666191c31784e70e8a186c3ec86610f9d18be2ba85e2886b1d5c21a895c89d704343ae8d43131e105c75c872b0a2d0fde19a836907862bd41e580b70f4618dc319834f024e05640a9829504ae0d5c52b89b7093a1f641fb87470f1e1e4454d8c9687ef1d443e784d10bc50d3e54587d9093a26da1a6c84d17b10cd605b83690e9a1cec3a18749064e0c941a78335052a0a7c3ea823b04ae0d441a683cf02d6058c28a83f70d3a191c52b87a30c321e8c29584eb0ab2124c2c8c9d7131e211c4e044eb8f4614ac3ec87cf0b82263c05c84a91c5a23aa1fbc0b70bb60c942c883f7016e00e43ec838b071a13ac05b8db309c3138447343f7816e0c942c88923064e18641c5803909d615841fb89b28c3326dc2fdc10511b1176e2b180388b2302dc24987d3007200142b083e9936e02e44e0836199f623aa19ac34f064a0c9c3a487430e761d3405b8369147a0d840ec83ad024e0a0c6cb8163066a145432283e88a2b00cc58a43e9861216441f481050a291646080851590b2374443143e9821600cc1838a3d06120bdc1f485150fa6273a28ac6770a290fa66e8866f07d2145659e87c90f8e01142d686e31db215921f4c7d312490cd651e81d9069e0da4093816301b2365c3a1836105060c2439d874d016e0fa400c8105020200cc32284eb0ec60cd2275cdcb13a10cd63a1836104760c2417b83f71366239c191895312421e0444e8971016e1bac1888335041a13844c586790e2a1b3436282c102e62052270c0050ac633ec4de43f797da02da1f4c74306c20a0c11d830d064a0c9c39d874d016e2c54275864500ea1bac6d68862869f1d0c1a7828106c10d3e1b4806d1352) (q (ReplayFast.packedGroup 6 0x66a016c22f005a111c01c40a190de14ac0418369040a28f414e8035016e1d7404080a1021a2dc420b88550d3a08dc1c588d8814302dc1b4835907260ebc1d38861187a2512041c0a10102095c04180b70256011412981231722043413f823b089e1224018886f0cf22152050c08104f60da412b8b6d01060d4c1e7812b024e048c1ab8351006a02cc08f849308b6028208fc36909b6020413d825304ae02dc5b683cf0476047c05087a10f322c2c11783c707ed047e040827b06d2095c5b683cf04a602dc3e9811f0bc6061c0a98391045623620a9c37f14b21c7c411411f88de1e4423586610f9e08ac50f8eb7072102ce1b4803509b6020413d808302560d4c12981231722095c093809d016e01140a98b6d079e0d5c1a8827f07020e3405084930aca113405984b5023e11bc3c886610f9e28b4317819e823f06342da819e814314ac1b483cf0fb2158c15d402d805a25ea041c12d01b202841c9823b016e020c1d383af0102081c0cd40b98f5a16942cd801281071d7404140a1825a0da405c8a8b014102e6040803101b2094c1038327064629f44a240a1825a095c5b6836902d614ac01a80a106d22bd4129823b09b602dc08f80b9086a238a08fc08104f60da412b8b6d023e0f3a050ce0b0e7e0da4040812d04ae2db413d83cf02d614ac01880d904fe00d4050811f8bf60ba2050c58f0fb20e2c3d1811f147500d61b480a1147e2db40fc8181006a22041938123025a05ac545828303060d62141c9b9016e0e4c1d383348307020413d823b06d22a2c05b8af5079e26bc21a8182806b02840c08a3f16da020405b8369045e00c4016812d0912049c0958a3d013a0a744bd8353157e176401a8564830307e451f8b6d010202dc1b48a2b05060b1c5c88181045e00c4016822b025a0d3c0868127147a027414e897b04760d4c1ab8abf077e12ec23184650906178c33087cf0e6a0b921dfc3bf078b13944de43bf8cf20d862c8899083f302041b481f909ce29ba102c3ad150906061b0849d058e0a0c05b8a2b010211b44378181061a09ec3258205078a29342284181816e0b1c1b0849d147e02041038369053a08ec1df808f024e04b406c8181151a26921dfc283016e28ac437846b08da21541b485e30cf204340968181075e1dcc54586611d650d861638283016e28ac51f8b6d06d206b46cb810d147a29bc14e885510de08ec33c42c7816e28ac0228283147e2db41b48561106e365c5258a3d14dd028605b808106d219b4146827f058e001434e8045006a0d842b086c70142112c25081ad021a0fec1df84410bce21bc31b88608bcf020410380b7044a179c1c983a70bee181436589270a271d7437585128c0b274461e89528bef2a8454789d08bcf0da455f8adb0fb21e9436e4441935212fc23084830dba2b6a1fdc0b7000a01142b0844b06d21b1c0f584b9096626a414485f70dba2b6c1ad846d08d61cec23841ad86d206b21dfc369075e1dcc1ac8adb06b6049c236846b08c20f7c39d847d08e2140c3e981030b7502861b486c70ac21a74002808104fe0a341f18b91162a11041fd81fb044a0efc05083af19e502861b486c7000a02dc04082070142079c5b682051352123417a86e307a211bc0dc8a3913a226f44a983e98f02334a050c561016e020410383690142036408180850c1226a414487d907060fa2272cdd112390fa653e8ebe877f02dc1b481eb069e365c59981030bf2180404284930bce182423789a9013a0f4417a4361858e1a744d98081040e02dc55086cb192a26da01ac045006a00c411583610ac2180c1a7862d0896120c25f43619366374448d42c7810209fc05b82c7077e0d8404080b707d222021dfc0b706d20c9c091835915160e4c1d389b9066b30f44a642c7816e003c040827f051a0da46d18283077e0cd4163846b10c20ebc1ac812706bf0d7c23ec773075e0da45bd83cf0bc607aa19ac3bf050602dc0078da3066a020423e83e910dd11f605b808104fe0da429c8aaa87d3089c01c43bf816e02041b0c22f00710d3e0f5849d02d90cd6040898505060b1c42a822f05010b1e040822705010a0e09180fd02590a0601c80b6835b12344d8412d86d212345b6816281c302041b4827d00da26a41ac408186d211f411d8335016e1d74070808115ea0e4c041c67706c1020607080b70eba04b416384e506d20a040b180d902d614ac23e8253047602041f48335035a19dc37589af06c20e4c1e7835d05061ccc04189fb0ca906b607e810510dd038605b812d058e13941b4828102c605ac295847d04a60fa44e188a912fa2a444768005145633b42ac8677132226e44ac84a90b1e0c544eb838b0bde17d40708926825b0a041b48081058e02dc19a83e908fa13940b1816b0a560d3c2fd849d025a0efc14f866d07261da411d81ad06c226e20d6c369058e13941a785fb0502020405b833507d211f40b1816b0a56127409683bf053e19b44d4809f074e0e4c3b480d904a608ec1b0899115222564476841709861da433c876f1d2619642b98c71035a1bb462043618dd62f643928654825b08ec1e7835d05060d84096898b108e2742096cb2d02590d86399873f06c10a0623e82c701020da40368281175517ee039856302d5139623e82570102139223ec08106d211f4273ca3d077e2a12272c12706a62afc04e40b9871a) (ReplayFast.packedGroup 6 0x2432140c88d13e509fe4b1810d1bcd09ee00d802104e909b618e8e32823f1c5408f8712846f1a7403985fb17960a6a115c11716a907ce402830104da1fd408e811b069101263b08048833f01e40cf419d96da020660c8b76808f130c2b1809100de0204655816c80330064198831504f5006600c80f5045500660238019124e0e9c4878393062a01d4488887513e607cc4fb40b984b6199c05c4157899e154c0ce40198032249208fc0af103d006648d8755008e249c11b8075122221d408f827f040e0a0c00c874b09a2133c0c6891d0c8225cc29a866d080224541c6897511a10066493823705060a0413f82070eaa01d4127828910b2103400c874d064625cc487818d02ae2aec08388d08033093c03a828910b2006448888750ea2067c30586770dd6195411d81f106b60d8c1b28367021a23bc458826f048615340a48c690392257a144c3270ea2067c30586770dd6195411d835b06c60d9c086812f123a277c319424f864a35020abc9270f020c5410380750672244443a8b1d11620cc41b3800501be23bc65f8209102e0e6c0d481570fea1c04127869312290a0e3aa849508b60e343d6838311a206344878b1d09a20c544588331093a3512140c7550cca1de433b86eb123a09f43c08cd3092a116c1c687ad11a21b0458e8a55093a22c208fc91b008e249c08f8b7904ff27cc13ec383121d047e49086830eaa01d40028365116209f43a086650ef21bac306891d044a298c29e8359122a043413285c7092a11541c6811e84fb001445883651242094c191890f163a06b211bc7490e7a249403c8921046e2de41b2825393f2341c1ad42378e7a1d143a387491c1227cc4874047808e00144588253046e243a023c047123609ec13e89250f1e0c541d787550fa6293431886b90d660cbc1038b790f861904200800c84fb0c543b987af182a13443c889250eaa1f4c2cf8e070dbe2c6c31a840d0781011e02387871249011e023827b921e094e1c18924808f246c12988ef124a1d543e985af175a011c4904253800a22c411bcb1d045723441c68924844b08ec5f5825a840b1f7c41788170832194c32b82df049507ee58987d7062e35aa0fcc32f1b0a356418b83191562385a0a1c667028507de30e870a835b0e34468419f8ea60ac20cec41f0d46067450640db81b626020cec1bf0bc9066e1228b54831b1b4473d41838eda330c5b2865702321dea0c0c59f0f16134448c41598b3e2ab20abc9270dd60534669891c82ab0bdc5904153898614b42e38776829b04ac2aa8da30ef2133c0078d290a462b8c57a8e7d03be0bbc0e08c18825b127445e411f9266337c28040e1879e07941c840b986ca0eb44d48a3d16cd02de0d4878c816703cc2c140a18dae1b4400940838b52166c2ff4081813a30640f4857902d610546e9403986de1ca41ba403580da07a40b5402d8b8210a2014ceb9165a18541114005816e020400280730052089c7448369016e001403980e1021a04ac0a780810516055403689a9079e00a40fe822704fa081404e83b7052230343a081590e66391401681fb05ea1b8c10380350c9a38144de40358a5e34b420b8360805b26bc2c889b880530204002828b06d2038403689a9029e05640958123021a09f4102809d005201cc05b875d172221bc23688550cfa105c29c8d2d0dc62dc417a888105960ae44b68db6800b020405b836901060814016800502561de473e8b09001e04b40d6835914a21d3c29480310ab20ebc23585e4805b020c1b48205147a00d4040802d035a043409180b3014200e4018846b10de2efc1af88608073028401a80b3005a06b40918369010205b40f08039045e21bc67d8864807300b4316836902da07840e28489010206b409180a1172200d40598541016e01140418205147a0a7401c844b094212fc231846508c208ac08f847d0fa602e42fa411f875615041e882f5057217d41c180b98b1e23aa050c0b3005a02dc022808306d2081451e803509b6020400481fb03fa089c05c80a1091218b41d583b705ea0f442328413097e112a050c08306d2081451e829d0102089c1128035016600b40d681230cda136c05b8207029a2e1c050838107260ebc30285131b9502e6040822701060da41028a3d05020a72059c08306d2081451e829d010202dc059822700720da4040802d03d605b40d68123006a136c0598b8701720da40f5816d051226a40ce81f6817300d41b4808103d605b40d6812309b62e1c1c0822701b202dc3ae82070276116c24985970c1a1472059c081005a0da40f5816d006206b4091846d10de14fc01a852f010200c4091810d01060da41028a3d053a02dc3ae869d16ea2152016c08306d2081451e829d016e0204059802d064e048c48f848d025a0d64545873f0e661cf407d83a7070e047c2b18039045a18ec15986bf0722116c05c411f81060da4059802d02460814246809d000e055c51e829d006a136c04085650d3a111c11b82cd0f9902ce0408227044a055c0418369040a28f414e8035016e081c01c856301420e4c1d783a70c0a0f2c5518dca81430d6456d83cf021a1dcc3ec83c5177e02ca016c15701060da41028a3d053a00d426d80b70102081c050822f006208ac096810d005a26a42ed83cf0aca047c1c680b309c22efc272411f939e374449240b38fa60e0c1c688ed01ea))) (q (q (ReplayFast.packedGroup 6 0x1edc1c985c704a6230c3a78553178d0d2e03a8225119a00a41c188b5118e1a242a48c5518c60f0401484a910d222dc365838d1a9e1c4c38d88ad0dce0bfc4ba8aff180e1fb4698845e844b231c01487870fa62934371838b0032089445d86890d960d2a112c365118e0e2c00c821f0fa61e1c52686e3075e01d434186cb044a2a8438a835b0cce0bdc49e402988b600a2208c31b0e6100a60148753118e1a0c3aa838d071622b400c8d930d9611f205cc0b9082110e646188bb0842211c4f1416f896e17e2014c43900521eb41c1807913de22d41c6838b118e22b400c86cb090100a621c807510d222dc1c6838307161e7445688b500320c5424488cd06a2231c36b86d1148216a4014886713e60cc456788b3040e087410680d91b26037c45782e506f22aec44787df118622ec50783e302de1fc440b8bfb05b2105c34c824d16c10d461c58350805316a433b868f10e61a6445d8a2100521bf2244c6c109030c5403a8869116e0e6c0d48ed313e60cc456788c7040e087410680d91b26037c45783790fbe22ec3fa868f04fb0bfc13e447d843e2f3a21cc55d115a12546c9838313ee22d20acc75502b10e5622a89da83ef133c269842b084221dc0fb42d9872a2f4c16c803885af1c6c16b8712845b1a741168e5c83ab1fdc40981d4880719ec37584a9095e129c1ba84391c7e1c743db82430e4a1c9c3be899f0ca61fec2018cf6887319ec37584a9095e129c2e385cb0ffe184c6138ceb0de510ce21c8d79086510de2ce843688bb13444ed445184520062226cdf908ea1d3c26984d109162e2a223c0150016004c1ee43e18c420f82220c22d003110de21b85a50b5510de64b855d148910d660d87128827184c358441192fe27e20d1c5c9034617ca201c5c91c4d02b605689a283bf04ac399873b06ce382c0ef806f13510fee18d8399152d08fe70887e70fe9065e30a823f032d0fde1fe825b11050fa6232846f160a0e342db4249882e35c43b48d61022e091c12484ca86ff0dfc00c43e790621e321e8c8df06610f2e1c589ff00310f1e47583c511cd078e26781e2878b3b4c1e0c38b00310efe58e8b96876f2c744ac414986fe0e2c4ab405580aa10e40568148822b105c3b785190992045441c43a18aa228321c3c0051b4624021b8c3710be90dd62e28d2486e315b42f9436f8b0e137a1b4c2e11cd9092e16e824a83c715445ca41d783ae078a1b0c94317a50d7e0b38dfb02d10d5e0e381cd0f190d4e5ec865505ba07ea1a8c87f00310cf618a87811a550cd617f8a9c86531d543a387890f16100c282431d844e07da045c08b11850bd637583e8815f1bac20c883510620bd45478715015e129c3f683a113250bd636286cd19d634943cf41798d9a1c4a049c9af012624d2063c781062601d45498373054a1eec62a832f018e15c410e8178834f0c5422e82a70f0620541b881a702f10bbe2198437094a04fc4a88516835b14140d684fe85d31de412742b38f0226fa13ec4ad0e3507c62a780dd01de18a20d6c4cf0acd028e42881cb06261d844f280a31a7e162415985d2832b19dc375876117b21ca469e8347132a1c7200cc019124900a625c85fe803300a448d8019121a0c4c19880f50359063618d83990f020dcc628860682af158c0f5816c8147072c47b402d944a055a014c02904fa249c00c890d062624943e98755005a10045d689f101b22aec197818d182a081c660402d924a0e34468802900322434189876113e2036407388b1065e15841038b7906d601cc6ca8169147a043456e4029924a24540ca827d124e0064486838d0fa61e1c468868f13e2039c45880a30b0a12540168019121a27c406f80f106260cbc4888875095223dc2f781cd038e17041748771123a1f4401481f104921d6411142e98f921f141c986e317a62e6c38c8249103d00b62cf85af182a12542c287870fa6065434c869f005a1f120abc69702ad09f600c890d06260cbc00c890d13e22494189891110ea223413e42e5899e154428042cd88aa2812165c6ad0d55017602e8e80858f0f8c4b542bb9692058a15cc4cf0aaa2bba159c3e709990ac630e83290ea10a1e04686e10c8d0a0e3478df483a71cec682418189521c4c16b8439014e09c402d87ef0fd2046c65340bb817617e2051c019121a1d540c0892101460a0c55d8505031a1d2c72389728147060449080790eaa074c48e8019121a0a0c143892701461274693818d06790a1e14182b1030224843aa84d1031a0a1a158c18112420f8c3aa868f084e074c210891d032a140424e84a90866105c34c81c1050f1f4c52d41c18d8218e431a89d50e2506063aa868f084e074c2108019121a189414389270f0e1f4c1c18a5b0d8227c406c81c107c6297c31584110dbe1834003800903020cb42748a6683831d5434784ff1576141424e874109521e1c36087a30e261b8c3e287c70382178a148c62b198e183437b42878c4a109c0e98421123a006448680a31646116c24e8283053213fc544818192321d043a581810eaa00642788a5f182a1044359802b0c3e108c4ee82870d490a262e0868083a7249400c890d0eaa14320cac4270a5614e42a78549123a22c41448291124a1d5469b81d3114212040ca41d38eaa34dc2678079080e2a240c685d5017e074a148c549092a2492144c54908b62492141c01916e6) (ReplayFast.packedGroup 6 0x14d449b854d116614ac2a08935142a04a4506802d04d6133c08181190aee120c27d85e5002a16ec4cc86230ea207f43e180428233150449a8535126e14ac08c8d36829f00b42a4892f0a8224d429a89370a9a22cc295843f088a060c44981650dba13fc0a78a14830703f44b6881c82cb15244978445005a10fc2a089350a6a24dc2a688b30a560594399896d01b2053c29085751b6200640bb893b04520f320bbc26b0c4a010a0b2c549125e00b421f826b0a8224d429a8937099e1534459852b142a053c089cdf9008500b62a089350a6a24dc2678549125e1534459852b083e1a5c35182010252053444983e10226053c60c825f00a2187c22286a1005a13fa0a6cd2302331d5449f41138a5615344598535126e150449a8549125e044c4788879023219b4331893b043207e208cc52b0a9a22cc29a89370a8224d42a4892f022623c420f844f07c6100449d868b04323612089c6970402107c0398667028620dc52540c5800a23fc48088f9136a077c0a640b5800a240467688f280bb13142e2877f08ae1d6c3db86ef153e204411f8c5706de01743f385f10f1a1ff44068023032203143f1897702ed01762a4842880a71bac020404d8efa32d2024c31b0082091433f876106722b645628ac1072e05941e8804d0276017408c8183009206942c3858d048a0f4418d8ac5072e0ce4560834917fa2b6437280b5022620e42f980530d26245a0d2c3970232307c2fa8711095e09cc7068942830704ec0d241418f0e1f4c6d2838d11c502d63728c1a80bb2324024c7610cfe0594026813b048a0f4418d8339158227cc10882190032012429a87d102fa26dc4e7898f0ac20172029c6e5048a0f4418d8ac5072e0ce4560834915b2014c5b283030305014e372864f0a221cc42f98785183501360b2824517fa0134466854d0ec20c6c1a481171c6219fc1e88ac5072e0ce45608ad90082014c4a187f710a602d40f981411c1a09d205ac24500a60f4438884a901690136026847c834b1d8433f824507a215040d2411983a202940558276809b01343b0867f048a059418d8ac507260ce4560834915b20104371854d07b21f2c2e0834b028209dc17e837700321e1c6d2838f02310d2e12283d106950f663b0824506360d2408b810d158a0e4c1b680410dc60f642e086690ee21f3c3a38a330a52003c2a98c8687b305942a68761048a013433f83d106360ce4560834915b201043e9837706950f461ea83d90cad0dde122867f028209dc17e8cca8697091402985f31a7e1c4405acc81016901363b0867f02ca0c6c562839706722b04122834915b201041a588cb12f201321a5cb1d07a101362a681cb009a072c12286e500a6279405a883909520dc20b2c31b158a0e4c3b0824506922ff402086e302ca0ddc1a58b1d11990d2e3b0831b0692124c3e585a706962c74014437784da124c3e585a702320e341a5ceb5119509b657089d682cb0c6c0b28acf00320e240be88ea82cb1d84122831b0692043419c8ac1158a19fc4f880d917620c6c12281eb02fa25e44db8ab5093a250c0b2804b1dc1085e16086cd02e60dda0d2c31b06722b044fb89f3042e082421c4119915a045c4714113898a131c405845e80930c4c1a58209065d010618981130082142409d82450cfe1d8419c8ac11ce6012430a834a813705ac064816c80bb0f9c2008757065e27c410380d912e625b44b786d30899010633f824500ba09dc17e838b05f60c0413a826d0ec239cc32c8a03008206ac08c841880bb0694089813b048a19fc3b084810cb2026c38c842f00ba1fcc258448184e20bf400c89f302910e2e00c838b1381026e180809a88ef0464706434b86260cbc4f8821706950f9e3ab874b1a46266a13dc3cd003109b633f882483e72cac2f941a58092184c30a872d048a19fc501803d104a19d43b08e73022604ec4f8826d04f61f7c3b089f104da0cbc5008761034a0b540f9429d8d821b6414e8714834b344c13b87150e3202a423b805d0d9e210c3f8417d8716280400c411388fa05f4122867f0ec2280c739803d022505f6122867f022e280a089c67f08fa0914029876107ce38c4501817d034a044c17d84199c1a1e321f3c67f048a014c3b08e311ce6012432c8a030c2a0104240841902260bec1f344898706253a240c17d190233e223ec3d1119510e613680f887a332141c188b4869709b467e43039392320214ec2fd003102be30686eb0ece2c7c4f48375083202bc41a88311042272c3898715095e0c0a112cbfd0f7208ec472409981320892127cc1b1daa10d2112c383116a0c541c683d083df2b3c45a409981320e0c2f640998eaa0d9404c81ef07ee00a404c81ef117601d4347854900f20e0c45a83650eaa089446687810dd610e45ec8d4f099e0e4c360824f0fb622e4206822f12e6182c3a68c92844b00a4254807910d222dc3e98a4d10ce0e341c586e30b8222b400c87131a7e12ac2f7893108261b340e38589107107be03c8383116a0d9401480b902be2c1c518838d11860bd446687d3149a0ebc330864b079e024404b81ee81330e0c45a8029118e0894466834b11760a743c089a908fa0d9403a825b013227e4461874d0b8e221437187b6853b0d2c45d8365061a01c4240825b0cce0a72240c225069622ec1c188b5119a1e0401488c708fb0d94375807517b2)) (q (ReplayFast.packedGroup 6 0x1b4436b8df1078e127428d43c793720f1c17943b7876e01e43a982a318fa1eb20b2c55b0d2e05921dbc2a305e62fcc24a8bb113710a8e1db89d113ae0bcc189897d11520f944dc82a3071a00944d689f1065e03c4103820d17821f8c3ef899109521a3c1f4895902e21c6c36686c50f3e1e1410b417185f20bfc15f89430fea05c401c43e98706275a1f2c26d17620bca1e3c38d176200921dbc2f3062627fc15142f393ae0bcc1db88cc87770e3418a8c99004907de4f1866b04b6023433288fd156e07da1dbc38d07060edc01242f385aa242c002894085df157c01242eb871a00920b0c53302c10b564eb83c1159e2a1a15ec4a50e310a8e1e089d680ff0bf4108807e83cb0bcc01241a783ca00920a0c8cb13823a6c4ab40ab82f608644f94025804a0f1c17588d48107044c38a82d305aa2f4a012c0ab11c21d5c4758079057a05041dd82eb11aa2b3c18a88cf065e0cc410380d906f2236c01280830f5a0f943e986eb11d9020e05588e111d60bac46a8315065e081c15e8acf119e05041dd833101b20de446d808309521524012868f0d821b5c3d18d4f0e26291447686e315762ea41f1816111c5020e47580ab11c205041dd82eb11aa0af40128413062a0cbc1038acf119e0cc406c837911b61a3c106821d00ea01e43ab88d710da0f1415186d711c6291464185391576373c1f182ef01f1009647580ab11c205041dd82eb11aa0c541978207057a2b3c467833101b20de446d868f00f21d5c0128a6913b21e8c4b384d11a4e23f429588d3034e23b443981c1094212a4510808283830f8c61581c082830af447580ab11c205041f488da82830bac0a088d485d70e0c4754141815623843ab88eb00f20af436883e5078a15241f886bd159e0c54467832f040e1f0c53483e30dd6058447688e30282133c4f6820384060baa1f8c8eb00f21b4430d82bd0d7e1b8c1f883e511b50fc647582bd015623841f4c15f119e2b3c1f843e5815623841e2868f09521c4c38c82c3070627cc46a43c588b62a2215ec3c111d50a96254854908750096332802511a50a8e2f482e484031d6c631415b899e056a00cc2d10031059633380730286080452540ab815623aa071c3c106ce38945db40258d321a5c476802511c502ae1c182a511ce1d4c03c88d5062a01d405584db11ae21b41e080e311a60a8c5be832f10fa0cc47428ea111da233c10680d90d321f4c43986f90cd61f8c0b28a35021a2a9c6f386fc854b0f1446a4165815621cc43683470726250c3e4809f0b822acc0b242a386360e6405588d710da2ff41fd82a514023a8474282a318da39da0d3c02511c61a5c3c088cf078e02342054047808e02720b2cc9111c502ae475838311aa0f0407188d301561f4c2e788ec81c70c5426d887d159e001446740ab870623542e788ed0cee21b446b841907820c54197820d1d0a3a845b187ef09b621f456788cf06d6069c1038bb50eba02ac0f582bd046e236c2a280e3148a15ac04189c5094212f41f2843b013e016a071c41907820e0c46a8acf119e0c54197820709b621f43ae836b03d608dc15e833900f22c143e1858507c6103c5c7800902ca286447140ab8782136c18a886d1d420cbc10688d71d0a069c3f5820706621d4c2a0899707d208b4055856b098a1e14398860b01c62dfc52240e38ea61eac5e285b68157069c3ef80e3138a0b642538e690d9a1fd4055871a88330f1c1f8c38311a905461d3815084f7114413d4267800a24da008c011064e099a156c623055a1afa15ec7530dae169452d422d8636332464d40ed87e203b457c4019845a0062070c2bd01c105260a48018850f0af414343e19b0200621ecc2bd10ad0f4615e857e84670af41194089811200621e6c8a700310e46321801885570aac00c42eb857a0baa1c7cecf003105360a680188713399c00c4385857a1c7a1bbc83d00310dbe671801886972c3400c430f96220062185c9fd00310c161828018810b0af404242ad855a0062184c2bd0dc10c0e369801885e70e3c00c42d186120062167c2bd061d09a6168801884bf1b6c00c423f857a0e42118c6d9003108a61678018840b08c400c41fd861600620d2c3890031060e2ac85fc82ef0c6c572416593420ec41348bda829f0bcc330414d8c462f22063c399018d038e071880e8253005c2fe8483097904661b5809703b22d0a089c2df05c22f4a021c1af1d75005629a854d0a9215044598937126a24bc267814d002a24fa016c69d0d5d005600a88f1005a150449a8535126e21e42a4892f0a9a22cc2958a83008638640af893b0ce207e403a86710c1a234c4958879043e083c1108019070a3ab419880df0409010e3aa8a311a6e2d4449d83e301b228e410f8019070a3bc200ac54d116614d449b8541126a15244978015127e044c49d82190eaa00b4267852b0086355c281411387ce28c40988e18802b09ac0168541126a14d449b84cf0a9224bc2a688b30a56005444980fd022500560168549125e150449a852b002a010c4b680d9127e36c400c8177184224ea021c3e3080224ec10c8a38802b053c2a089350a6a24dc2678549125e14ac00a843d008637e406c8db10032308449f404384d6010c0164015805a19fc2a4892f0a8224d400a83e3080224ec3068ce8802b14d449b852b0a8224d4135802d099e1524497844b0226) (ReplayFast.packedGroup 6 0x14dc04381170a0e21ec4c184150a3a2dc428b8467136e13043ab87010802141407f887681f7023402889c105e601cc05e89b7127e087c043850706d62db427a8cfb14ba28f443b80fb1af5094e347898f0d22242433b823b04b2096c49f825300e60dac5b68b55021a2dcc0b14025804a03ec46c4253919619dc34889090d1e263c34189cf0cda094c151c8cb054626dc1f68bb48547096c49f82550476023455b88d901fe0f2c11589c084a719dc348890907da3262074c37b01d1087e046825900a2270404385070a1a260a0fcc9f101be03c459d820d09621f8c2c480c389361e32057c9cf114a030c057832f03f208e418982a3119502be10f80af062a0522057c21f05a2081c19880d904a626dc057839b119502be4c7826b12f2229472e800506d601cc333893f069e021c057425381ea0372061c25307da030c19743ed862a0c4c4ab8ad3127d030e4e780c31196087c1cd8330818701d44e78979114a0014061425380ea273c4bc88a504a6030e49f831313e227fc19780c302910e6e07380dc84a701d44e7860d07da09ac4bc8339000a232c2d489c104a6255c18a839b03f636ca129c77906ca0e9c19182528b53183459684cd0dea07ea0adca2502b513e627c8dd48097012c0ab453387f613c429943a187f613c41d0457b89d215ea2d3cd6d1381169658b85451175167628385268b2f010462e45919212010449f458d87660ec404e456f89d20ebc29641ef83de22ba2b3c5530add12462a08535135d0ab63108bae82b7056c2b38490842f133c2a884f107f6085c5774023893a040c17785008037008c00d82a4829b0ab432d814c8b0f040c50e457f8b3228da2bdc3b50a4d12fe08182ef09fd113e227844900e212fa29dc53b16bd15d653f83b504d90b4e16987188ae31b94389456f899e056c2488133037e15ae693854e8a4b14942b3c1bf0a9d01a6034802502d908fe072851d0a66187c1fd8420818312e4060414f8a66053c29641818eda06020c7c18f047d042e0c7810a8317063c2dc4085831e02120c3c18f030d06160c781848203063c0c5402582020092083c107004907860f080248abf16cc01240fb81f6009207fc0ff004915762d8802482ff05fc012454f8f5e179229fc7af0e0909b63e7826c8a671f14136452d8f9209b2293c7c704d9148e3e5826c8a4316b41364493892609b228ec69f04d9146e2ef826c87670ecc13643b1876209b228cc5dd04d9144e2f0826c8a1b1a8413643a9875209b21d7c3af04d90ed61da826c8a171f4c13645078d3209b227dc79104d913de3c7826c89e31dc413644e98ee609b210bc5531421076e3628216822b30a408a404783b6011a088cc290221139e3b28a7289cb1d5c29344038ec6100a079c32701e513862a38b56818b0d9c06243e5800e0f921f4c76907d1137e3488ab887ef00141fb43eb8ec60faa266c76914c50dde269837689971d74752443f80f210fa152c68f0549065e3b18196833b0d9c0ce44738ebe11ca19fc723067d13263a98a3483331e5c0cc43c78eae0f1a05cc3650171131e2b18a168593158c16441318c3604c203bc00500ed11a63aa8468898b08bc53a41398ef21f6a064c54f0191034e09c8cd901a50bce1f382f287cb03f41f244b78856142a0ebc1d7004912d62d4826c896303c406f89c4895b3a847428dc1065d00f601e803f16aa21e2255c3371c820cba01dc03b007e09d21fdc5a704d90e3611d8b5482d303ac0b442c18e922d1215fc89d12e20e0c1c68953004a007c463800512760fec59d82bf05821c6a1fcc2a5095205c41fc84a58d9a1c6a1c0c38100490c86189832f0422043a02ec58700b90a9e3c688390fc60a9c1908c4e8943134424e85990a0107a62b1806f03d205b2079c12f099e03cc2b780d709ee333a0ffc1ff0d7d123e4e08087127d10de21b802489170c8c74a443f95121b5c368843e844b1d043a5878104490d46332800500562db40f382630eea1d343a784250e421a92015c10506ce018c0b6877500561cec5a3428186260a044fb40c98192263a0f1c76103c503262a68b170276283c2958351092a1d54450838d00f2133c49982e509162a640648aef0baa02841e2448b892a1d54172813b13110d464c7852b162e04ec50784cf0a9a121c1a8898a890f1d5c2d18abc89070e642434481870627020c1c5d5030506ce4f88934826f06cc36a82e5026d11f65098ac90d2e108222fc1db0ab22d0a22bcead17720cba226c495148d111617b8d68887f125424e875508e110f658e88f28817102c38c4437831e10da20cc32f042223fa205c4a9131d10265be88fe87e334ec48443e9882e330a1f2c12306bd0f2e26785531bf10f1e20082cd04f50ad604389008547001449f41f180ea010c4158d3e834b33ec4e041a180da026c6f9414b91f237744804147931e37744e0410382060092087cbb101bb069401240a78342258a051c9f100bf039c175401d86260ccc2a681cb02960074561810f0a6e226c10780a71b061f7c3f2885101461fc40f984af00bd029e2a6889b06260ccc15a81f101ba083c04180a70af6123c0a340a7839e029c283426d85462334563826c85ab217c3c686f717410a8e15182d512150a8e15189d6876f101444f42f38eae100420480fd09a63402151c2a313a20bcc18983ca85470a8c1798313076e)))) (q (q (q (ReplayFast.packedGroup 6 0x70a09bc55107f6085c09b85fc84d32b5c13441dd89d229fc0ee83b505260df2105c029119504463af868b1542082c088425790fe02ea11fc50709ee08fa0eeca7f0af504d61d7849306ca001427481dd1442095c246835b05820c9c2b783fb02690d3e1da843085c713a419183b505c60d6c086823b07d10d0e2748493034e0ebc1b283cf147a14842968523057f1d2427b864b13f102ee4e7807512e2227405d850b08b60bac1e0801f118e0afc49d8313010e26f4500890506d6366c4d98755099e15541ae832e857f00141b389050d222b3c5db895304760e9c676890306b226f4086863685331ad4359886a817702ec46383830776254a05dc0bb06ae0a64360800507063ab44a983c105d61eac3d3834f1366001449d836b12e2227419889ad01b203c4197820d0fbe1f8c0b882bf00e615844ee42bf93162dbc2df40bb86ae0a6417583830f56254c1a182bf000a0dac0f5893b073227c406c80f505760fbc4d98067093a02ea1a1c2eb06860a643d58357000a0dac0f5834f1366127423485fd07f614846f98a3d0b1a0f3a194c59b03d6060a16cc58d0a590a661c183c112a60a64567890485330e0c4a9831505d60a6464c88c685330ca43aa838312a60a643c487ad0b0a0bac1e083c50d4e001449d831500ea25c444e8373137a14d44fb89ad01e208b44f9849b041a1f7c3f187f512860b640b9819113c90dce002893b06d604ec18a807512e222742848555099e27cc1aec9f1040e008410680d901be1f7c6e68119100a28f4307811c86af24141e08383159e254a1a1c8c707063bba194c34f13650afe58e88c685330d3c4d987550706254c18a8343195216bc3d689ef07820bac5008331120a036407383290532231c4c58b6f093a12a415f434f85d60e0c464895286871e2c175838312a60c541a787ad0b3e0d0a1a7c38312a60c543aa834395ca26ca19dc4b50add0c7e3b08bde85c713a41da835c85270e141ad428b892607ac036858d079e28f41838293051614842918a570cc237b4170c4f70a590b7e29a8cd485b70ebc2748526858f13b42068b1518490ae62ac85211cb505ce4e281730f0a0dca151c5211479094e283851d09ee07fc30f4247811a141c35483090a3a13dc2118533084105b602c8bfe807304ec1b3802b06fe079c0fe895702a20c5406e83310072036407a806f02da15844db422b800a242443f837f01560372111c005043f2b3c484402b805603743ba8005121205961888a0080571dd4192832711b21d3c39d813b02ca087c691802b0072127210fc775136e03d4188833082d7149c1e7850d059d05963ba8325064e23643a7873b135204ec0f0868d03d622ac6a1812b19f626dc691842106a1055e67d89b682a30ebc24983ce81d30014484836700020bf4108827304762b3c4ab8db7120633b42748235138100e6465898f095200044bc88a501d2071c0e6800512122ad43c682fb0e320b7c17082db176e0dfc4ab89f7032200e2074c8cb131e12a42a488f70be6163c2e089b702ae172407480d9020a03f44fb88d902a2255a074c98f11ee163c4db85850a9227942548371000225e4452800512122ad43cf80e90f1a027c02b8775058e10ea0abc8cb1382350c15c40e98dd2388202dc98f0a9203a449f8313131e09ac0008979114a35cc465815712ae2ec44f98331135a036400d816b1da608343f58b630fc61f7c41687ef02ca0fe40e6805a82d70c4c198801b01b226b45d8807512f2229410f81c7039a064416c87590f1a088c4038615048e05aa10fc31309521524000807512f222941b889e5043e083c6c189c5139615c210fc54909520dc445289e50ef6232c4bc81650446209c123880302d73ae408e4157931e055c6e8837e82af055c49f8313095200044bc88a506fe27c4498801b01ea037c197820d0fd61f8c416835702cb273c4db87570952152400088f713ca16142198a1d082e27020abcb73127d03a607480fb800a0d944658b1d158616844ab40e989d21de40a3409586f21c2c30d8afc801300246a982e314510096484898f139e1a7401280e9012a1a7407d40e9811a24244c7869d00a227043af88cb0a7a03a44db84c3017224fc08b8b550a622dc420a841b084a20d4283881b06860e7c3d9824d06760c7a074c701040e0fb41974025939e24244c7823b04b624fc07489c102ae009412d893f04761a74179807316aa043404a89b719f607841b5816a804b096c49f825504b208ec0b282f300e6158c4db8cfb06d62db45aa810d004a058a0b2c25b127e08ec0abc22b119503a612d893f139e1a744bc88a5017a232c0ab85530aae26dc07482a282af096c49f808d04aa059411d825280031a0c33b86910d1e273c0468909131e087c0ab88cb000208ec12a825b127e08ac4e0855702ca094e07586a282cb1ce426b883307bd055e347898f0d06273c34889090cee087c3368094817b0edc0b2409580e602f449f856306d607ac0ab85fb013604341c68a5d1aa6089c46c40018cee1a0c4e7808d0cda1a3c4c780511382087c3488909119602e41f6893f000226dc18e8ab708aa10ac58c8df88003045c29e875f011a130c0778c711446388c20a841b084a20bc28387fd06860fd41cf8b550002025210fc68f131e1a444848683139e19dc046866d04a601444e080fb11961d7c29a80b9127e) (ReplayFast.packedGroup 6 0x92243c487003910fe21f801c85d30ba400e459d9c2a00720e0c1c1003907de0fb801c85e70bcc00e43cb879600721e3c3c700390816102801c8883110400e445d88ba007205cc0b90039057e0af801c8033006400e43e787ce0072187c30f00390a7614e801c846308c400e443385aa10ca1c8c39100390226044801c87c30f8400e436f86de00721a5c34b00391146228801c872b0e5400e45899bf200721e6c3cd00390286050801c85630ac400e4287850e007218ec31d003908de11b801c833f067c00e4497892e007203cc07900390b36166801c86f30de400e42c5858a00722bdc9eb003915de354801c826304c400e4575906600722b8ca290039155e4fd801c805b00b400e43fd87fa0072279c4f30039150e335801c8a7b260c00e453193c60072292ca6900390236046801c8a2f1c0c00e44c98992007228ac7070039144e16a8e528a1f21ec00e44f58cc60072276c701003911d623a801c89cb1bec00e427b84f6007226bc9d9003913166be801c893f2d2c00e449b898a00721c7c38f0039122e272801c80cb019400e438987120072234c7950039119e68d801c86ef0ddc00e443b9c6a007221bc7c300391076390801c88372d6400e441192ce0072206ca310039101e554801c880b380c00e440190ee00721ffcd1d00390fe616a861687ef2f7400e43f5969e00721f9c97300390fa655b801c86070c0c00e43df8da200721ecc64500390efe31c801c844f089c00e422f845e00721ddc4050039097e12f801c876f1b5c00e43b5880e00721cfc63d00390e6e206801c871b18fc00e43858c8200721bec64900390dee30d801c86e71d4c00e435d880200721abc69d00390d1e3ab801c837b06f42a7425184a20c2a19dc49309f60cea0d6c01d0eae06b218dc01d0eae13442454319803a199405c836507ed0c36159895684ef0074179808d0cd62adc3ab802304ee1d04215842104aa21ea13bc01d0d2e15541b5810303c204640b38b43147a049412c8888847f007404687570c8e1aa44b382530cba08fa059c01d0eae13ec25a859909a202ca123c01d011a1d5c1234175803a0bf4046898f0816016460786e302ea09da17dc01d011a1c04331820713990b7620e8c071062073c42881f28483090417d8e80848f1914203824685ab189400e42d3800a0d9c2aa89b502560f941ff8b6885970e0c4a34299820e03fc45c42578ac215544c340bb800a02ea0eec729062e0c645ec82dd0fad007612b80dd003a095c0ee429181fa048c096401d803a095c05dc3c11211007605d8683003902be07f810711b1007600e8257078202ba0e9c73b03a6145469b424d9ae60372110c57703c7149428f414192ae0e640f18140842b0f641e7405190d60a6402882f10a7d083e3c0841081db22944bc801f119502ae26188be81071fec41d403589e213ec28c852c803b095c05d8291015603b44848291017625e445280350106153400e82ca8107095c10a80ed052202ec01a88cb01060b520b4c24d02260b4a041c20f0442081c48488cb000a24fc189836b05a201d44bc88a509b60dfc4ab8169061a263c344854913e2037c3ef882f100a020c254811d083a08ec50d430d8cce39720b4c90911960dac1038005127e0b4402d80730ac20a5411d89f101b205a216ac0ed1212001415fcb3b127d0866086813d1661039628380e50a3a17aa10ac03501760a4407689b70432232c10a80350a8602ec48482bf059724fc07dc4e901f50afe4bc88a50039086615f82158432085215fc0f512120014151c9f1127d0a4612b80dc851f23fc0028934845b178c1c2857484570c6c4a1876a830322ec6b9892e823f13c44f7850b061a28f42c685130a59046e3aa8abb12d63b9c282401d8d06039c00e4083862a14d43418b3b135a08841078d830006217c40c822b010606041268b55068a046c4a1811f039a0a444f283f284571b0c3648627139625446ff41818952020c38d8713049a060437b8b550a1e0b2a10fc4e9013108562a080f5051d084e11682d483db124c2b782a302a105ee286859c81db02ec1c182eb02f607b41e04035806a02ec07682eb070605ec0f6ced3017506861c1845681db0f0401ac49301da00d41d78365026a054451e85210a460afc2b74035817621fc01a81a101da124c16880dd06fe0f3c0f58214806b02ec07681a103da16341d48393127e084c01a8215877e232a01ac559169200d2109c93f1382359c1058111176226da0f6c93f0c2203720d0c0bb10fe02ec076836b119606841bf83be834321fc06e411183da127408840cb89f61664268857f019606142c1411186d60682076c4930456044405d834701da15bc53f816d843e255a076c909092624fc07685230dc6164428382c10a1a0bf42968a2102da13ec4c78c97096628bc2ff84550aae161421b85a7136d04461a3822b121202ec4bc85c107f62704345853d042a0bf4365821302da127c3958110868f08ac10dc0dd042f2c740a440ed8ec21a2c4bc849307260ea42c68957013e0d5c18d8b2f138224b41a3821b01da043410b89b686af14ac46e80c8845702ec1ab820b045624fa1adcacf12ad0d5e05d8b9312110b0628384f70a3a149a0eec0bb01570dfc0554187892607ac1b383af079e13a40c783d914fe0c8c53681dd0676048c0c3416b8a0e16340b542938a42)) (q (ReplayFast.packedGroup 6 0x6440c988f681cb150c0278079068e02342aa869711d20394553832d1a4e089c08c40fd868e05bc29240e5809e03f42aa869701c9046650982550a7e0b9c0ae40e5971a04642b540cb87060072031c2b511e1008e1e0801d80460484031804f06ce0ebc065849d0676124c0f582c1079e104425f8187009e0d9c090801d04a1032e03180230242032c0b683af068e013c16983670a0e0234191831b14fe0d3c5368123024e08b40dc40cb8046018c01c804e8113096429e402381ca022401180cb02d905be10386868197013c0c78276811303940118063033202340278507093a032c53f8347092607ac1d482c10a5a05ec2088521011202742d1816e833329fc2838347011a150c1f4819907121474113842b0ea22c0c195841108c20c241c64199811a108c027834705e60fa450981ff084103960118063127e0c4c28380e514022422072c001068e09ac012854900af12a4120402380c6013c1a3808d00ae127401181c3092607ac102806d07c208fc0728451073e12dc46c406d84be0c0c64b405780c60dfc4ab8001127e22944bc806d0386263c48484db01ba01d44f8801b0a922d4c189832f15b22ad44d68cbf0fd6205c4168057054a144c22c84790425015e03a8ad900ae398c1b040cb868e13440cc82b1083a11aa011c04f093a141c1a3808d05e6150c1f4844104460dbc16a802309a213ec25a85990196160c04781b1097a1802111c347011a150c1f48441079a0aac16a819907b5081625a85990bf907fe74c88e883ef02342128cd10845070e283804f011a158427a84ed01ca271c228820509a20f74068c0fd0b1101b6283804f068e02341b5854307d2110416882d5053e0a5c26884fb00da096412a87510b1a02745b6846b01aa034428d81c2824300140274063809e04841b380050cca00ac48481e703ee07fc24e829100c623641308db706b507fe027800512120d1c16989c106ce1994111895714da0434239872f140107de090804f000a2424015809f12f222943ad837f12ae080406e80b7862a2ad405b412192f204820dec5851c8506ee1db83df1d4502261e88286809f013c044807903ee199404c8189878205361c182eb13ea10f209bc9f711e50226465804f0cca0d1c10d8319121204dc4c784970d82022209bc347063204ce0c4890881e7242406dc189131d028e19384cf014604bc6eb81bd01ad02ce1cd81070359028e1a3846b093203fc07981ac8113000417d404f868e013c4bc88b712561d8404480a3092a31f416b8137019225a408b83d68113013c4bc8165009e24ac4bc83d307aa04cc04389690ace0a0c4ad404f809e141c1a3808d011201e40518c7d15120edc1ef838305d62a9c25a80b30a5a223c0dd81fe814704cc05188b30626036c0be88ae81b722cc2838347029a22ec254868f1676081c06d414d811a150c1f488b3062613cc18e8331117203642bd40a382660f040a680a302630d7427a84ed09e604c410382be829b141c1a3814d00be27c419b892f040e12a434780da829b02342a183e909da0c74103842b065e0c440cf4089809e232c49f8313011205344c7824d031224245578246829b24fc189842709da0a0450080248113232c49f8313009e141c1a38133029a263c0448001095205d44848241955e036e2a1808d056d022649f83130a0e0004254808912122b3460780591972090416e8117063e14ec2a580da829b232c2838427092e1b040a68001004a0bee17e8c3105f505362768207127e292406c80e70299013e090804f02c90b5e24a8347092e0b3422a84f303830f7c23841658052017c19883831d59013e090804f02ca0b5c10383c11c8e070445942d7892e0f7c279835d040e0f0415fc47b07a105960278121078201e41a3808d057e22cc45780871186059447442bf809e13b409083c10147028c5dc81c191e23434497404f8242013c10381c1167622ca0e0c20700be0cda045c08b1165013e2a1813302420d1c04684ed09ae0e1402788b31176021c34784a90382230a027c12109ae0d1c2a1808d070a1b041f184ed02661d6c01e80a3125e017c34784a9054a0cc465282d7009e1ca418b89bb12bd070634b81c0850313d416680e4848f124c2768543048d07fe06a818481130d1c04481c10799039610284510882141c0468347138e0f741c7838d082213dc28e81ff01c90536102845108561104046834706ba125c27a850504be0c0c4e38499088d04ce29589df17c6133c09983ca82830d1c1f9850312de0c0c2214023893a02341a3810300460bbc250874f0e8e10ac1bb82d506960532090c141127e16841408121040e0afa090c93f16e624fc090854302cf2df44844121868e128403a84ed03d61274189808d0aee0f641cd84110d662804484836b050a11f40b3829711b2048451e4281927e229414081488b43021c4e085550d2e056c4c78549000212a45b985a082b7056c20645a18aaa133c1a38a1d0a0630b411043898a8602341a3852507b21acc1da830885ab0d1c1ec838908210506126893f119635cc1898aaf11960d1c27682d50702050216ac0c9131e000404680870952270434b81751212150c15bc52503820f62126c93f049a232a158c797056108a634882b6803b125c11484ec8013002400e428b85160072163c2c70039025604a801c817b02f400e402585aa) (ReplayFast.packedGroup 6 0x19603c8373076e289a017c2eb078231f4283807906e6002c0468543005e13245108383014e0ecc2c68a3d010a024c23383df154e166c25a83bd00ca11ac26c8b83033d02162ba808500e20302053cc7d0a0e01e41b9852d058212d45534093844e0ffa033c0250782002c03381a105d62ec4204406780060094175845b001601d403c8373011a150c264806703d60e0c1b5809308ce0f7c0538935125e310c49480f50a8a0ca42ab80ab126d029e1ef81eb05d6116c5d88079001611344b0894d03060e6421082250319024e005808d0aea158c03983ef0113026c085406780060594012405d93ee015e1c18928804b002c01289b7127e0c844844025804a002c4db80f507da0cc2012c02501ba059c49f404d881224d2012c003009a00bc0eb8507004a01d4249838100ae0dac06e8ead127e0cc406c845f0842143c11d834506920e4c0868bd101c1015e0018381001626dc650820a809b00942a1800b000602340d38381009a0dac49f8957073227dc59d80d9040e0acc15d8067080901361c085430006082c49f8957073202346b389c10d2e0aca012c4270049006607581628007002c0018019004624d200cc01900060f040058313009a0bac028c3131b361062026c3730a0e002c02682eb1b3626142a4868f00ad013600582eb009a364c198404d85d60dac0178b6d06e6141c005808d0aea02f4039804d02c6042c06680cf033d0136285807906e6034c1d981bf0a59000e49f80030099013e0218397014e34fa026c90900160c844db4003927e002c03a80190a0e00740018313034a0cc468c802501b2232c21381e108421594142850e804b09ac012402f8a0e1434044400384d601d4284810f007a0c4c68c8e851d420cbc1068979004a00043f280030952202440c81690239007600589b68033006400e80239b360baa00ec373001624d404983130d2e00741188051130a28042a4868f0952090447f401d801624d4189801d02fa23fa00ec37302090066063804f00da123c01a804f06fe007400c875b00162f5401e89b7127e255c4c789090a8201741cc860703e21e045fe8c6301ca013411e84c1055231c410783f90f3d0066005854308820b441b5839100320a5c017846504d1007634b855b083e007439c81e2803b0074011404f88c611bc027830906fe002c4db893f12ae05dc06e404f809e031e065800b136e22944bc893f12ae366c06340cb801626dc6cd8380809f013c247401980320352027c0cb08de118c26a804f01aa0dfc072c6970eb6002c7568bd5007a26dc49f8909131e255c2a08bfd152607c41cc860715b21e0411e810d009a17041548529066610541378aca81ab002c2a182d106d60e442b8840e8197002c04680e5091e1a5c06580d50a860c3449f40cb8016032c0c5838081cb002c065818b01b9032e237846301960c2401a4051811a13d402840cb801600d406580d5936e232c49f890901de0c4c10883328197002c24780d50e6a13543ad80e501da032c2b4893f0906255a065c54309aa0234435849b02861b8c235817f0195035601a800b08c6023434b80d50f2e3ab4082802303de119c33680fc820b2abc29240d58d2e00d43ad800b08c6023406a802308ce19b407281ef01fb05d448440e581da0e0206ac697011a13543a884630016150c2928517071a119c11783db10d62c0c06a86e30197160c2e08cf10f6d013e04684f510d61394178808d09ea14fc435403581da0372011c697011a13d420f89c70a290076220852480170074027803501fa002c22d843e801700d4005801d01fa04840118079009e0d1c1b382d30a1615bc2f181b7011e05aa005c0350242007403c80fd0cca039416385af0046032c1888325064e04140058aaf086d0416500885c8197032c1a3804f006a0b4c21083670242007403c80fd0cca03942d7865f033e048c75183e506a2130420d84ef08da081c1af8261021a36dc23989f3129d039601a804f068e0414188874f064a0c9c07283db1635041600e80350cca03f41a38023019601e4082819f0706048c3d683c30231048e03c81ba8233130402784210cca382c0868473070e2b3c4a74105809e0d1c046855503a623a207ec66500f2013c1a384d10b3e29dc0cf832708d60396082859c8197013c17980ca806b007402780e50a1600d424e81eb013b081421f4035803a03942838035013a0e0c2858079068e023475680cb084203f41db83df154e13442cf8b1b077e109415681f681fb141c00e8079068e02343d68e0701fa094c2d78ea28197008c098801c813b00742858507004601e40278347011a0bcc2a183e907060bac21084c9084a021421184bb05e2182428e858d013a2a9c28d852c806b0074072850b0a0e01e40278347011a155447480cb01fa0edc1ef8aa70b3e146401a8a0b0b0e223c1d9818481fb141c011801d00f20d1c04687ad1c0e16bc553851d0582080c35f40e5803a013c1a380cb01ca127422d843f0afe036477840e58196008c07280fd00c63ab450040fd809e15540ad80e5003a032c0118079009e0d1c0468555099e23a41888a0111e2120c47940e581961d6c00e8023009e04ec1798ead01fa1b041db83df01ca046443c892b126e0054494892f0b8e1e04254868f13c230fc377839d0be60cd44ba81d08233021c4b48987112a253c063833d0662))) (q (q (ReplayFast.packedGroup 6 0x6f420640678a9a072c0338d73126d019e267840d079613c42a98d4a80c727dc244402f8e522ed2012c013004a00bc0158d9b009700043b186eb0cee39cc448803907062532023c40305fa1c6201cc0010ec61bac1ba8677062a31541008413049e0cba017c2eb002500ae1e08012804b004c012802b05d60e0c017402b86ba01e41b984cf081a0f2c3bc85530b3e16bc1108033088e1d4421b803115c50096012802b00021bac03189df0116014c49b892b10f20bd42e384030e3a17cc6a481a3039e0e8a015c025002610341e580010dd60364015837b07be122a015c0010b5e167c2cb8e18804b004c0128383005600be00089df0ec6361c01685c718520bd400f88b4805b230c58e894e80570c742af801d01b2041c07f879a804b057c1ab835d081a154c2cf85af088e113a009c0010056004c4bc88a5007200bc001893f005a26dc012804b01ea270448485910a5e130c37284e315ee11e42c5879f033611dc524402d80020c4c016890914020f9c1668563078e01b41f0842b01a22362015c013005e011c4db80f5009600ac484404b800a01aa023c001002600e401689090cfe1bac2c883670522026c2d180471b620bf41f880d90095011e1668c9706ba136c2b183c70c32019a009c8cb007200bc0388013136e2c74044895714fe2ec449f8027826a0d940f64013800201c44658039005e011c0228027002601da038c02f119601c44db8b1d011a0222055c0010cee151c3ae8bd918b63224633890718d50236000802f0cee2c74375875d12f209ac0a48ea117622ed40ee8d6e80e3232c01c802f06ba0b3458e8071011324244fa814880e3000433b86eb01ce1d744bc826b06ae01c44f88331066e1ca4396821d06a501c6036844106f9000e0f5800506ce0ebc0c384e9067605441bf830503fa0c2c538800280d7000401c81eb0ac600bc004c35706d60022012c039092607ac2b1802f07f613c42fe8a2f004a16f2004c07307de0024044406792da0dec03340278072124c22a82cd06ba0d1c01783950dba11d43a5874709a6042401380310af2112c1f9858d09663bb429340138072168c2498455059a0d740178357063a10ec224807100d6175c2c6842b0a46162408480130d66101a023c455099e121c166849307420fec27888dd088e16341704039811a27040178157000202344e08047005e00b4484867f0136161401c80ab06ce13a40578acf176e38944ab40af87ce0d741a3837f12ae27dc4f980d9040e34041f984d100d902ae29a8001005a242449f8b9b033606ac2c88113013616144bc88a5156a030a01cc0010a6a25e44528038813715841ae8347058a180c23a845d085603646d8827a811b011c017808d06ce01bc3bc812b03be2db40f381b5075609741938b691b3626da046c02f011a26dc07a82a2811b24fc5b983ca80d3366c49a4047808e00bc46589c113be01dc4bc88a5005e14dc49f801f01f5011e465802f00d2011c4db4069881a16142a984cf005e232c07381cb01da13c42a68b6a806f0d1c09c8ccf075a0ebc27e854e805f037404680010eba00bc01b8563034e00141ab836b00e624fc034809b0626292c1138236806f00bc06e808d119600dc4db80ef014f27dc03e403785de007418e80ae805f00bc06e8037000a02360468908806f000406e893f014e00dc48440a7805e24fc0f0835706d601cc03e89f716760364103816301ee0a6a050c93f0b9e01f2037c3670ef204ac5bb855b00de2bac1504067861e0502017c38100ce00ba04ac1ab074900be01789b681271cfc019402f805e024648480dd011b2b3c03ec38112ad00e620182de80671d143a6837b1d4500be000831d00661d7401788a512f202bc1e58095003a27041178afd085611b435384070d6e0c9c360867707ea13a41f585c70dd62a8c1b4826506ea06ac21a402f8a9a00ba00ec31d06ba0d1c00e4033863a02bc49f8e47012900be4ef8299079500761bc8505045e10aa005c6b308cd000e0808127052500060018039000a002c0008079067200bc1c1801d078200cc22d806500fa0b6c28e833b18ba2b3c609407d827602140468315140201d63c0831501ea01d411488f510e223e42a281a918c629f42b9820d043a076c13e81d5054e164c03e408d81ea36c447940338672023a00ec367000a002c27a83c1003a02440f5856308b6023403784b903d2114c019810a811b199404689a9079e0b3c13182e70bd502461e083830672002c047cd9b010b0a3c567894c810304ec4b28891051e084417e8691066e07d425540478b1e138201cc003000200bc1e086650132039c1b98319070627d409b402f85d6000200ec3730cca0c9c119819f0a2a13640504001800200740018005001626dc48480f5005736c41bf89f712ad0006001801d00020374074898e800300740018367000a00ac1d789090072000417e821104e608ec567843112ad00ae27a801d03c2000c1b3800b0eb626dc0158091011e02044e0852f008e002c4db8665011a171c6488153021a1e04677401d8006232c00e8085005e01da042c0b900ef242458e895713ea0dfa017c66504b6150c298831900ee0d94210873b14d60ff4017401d87020074033cca1119500be2008d98804b124c27d84b505920b62001c003004a019c1e0802f0706115c1758bb107823ab4017800b0831) (ReplayFast.packedGroup 6 0x293c09d875d001e27042788e37136e12b474288510f1a1f7c0f982ff015a201420586510239008e000801b095219dc49885490012293c3ae8d3f0bde074417f80a5015a102c152865109ba10e200bc01300122f8c01e8025005212a4017801700460372017c001116622bc6a4802b848a01240cd8b9b0d260252014c009131d0096004801501ba263c46580238002002433b8a4f007a003c49f8249138213c401289570752008a012c0010cee1d7412489c1062612a449889f7198a0cbc68c801b041a26dc4af84cf0432152a011c001001219dc5278249138213c4254893106da29fc0118d3f06e2170402185d304da214c37187f705fe102a011c001062607240e783a512c61dac09e821d1491007e5be88f8803b0dcc23384850989004e00e80230025007600087630012007437586771ce6007c452898f01d200a449f401f80021d8c37586771ce6007400488a5131e051c2548719003e164448480dd19da352418080b712ad007e004801501b90076000801300121bac33b8035131e102c6a788cb058608e2009c013003a012c1e04013803a004c00f80010012003c6d1800502960bac01f83c0803f000400e801300122f8c00f8e49149e0bac01584a919c20092015c0010012392452788870049007e000876306ca0e0c37586771ce600ac42484a919c20bac0168779003e0262015c0010ec61bac33b8e7300120b2c45d8887163a00e40f2401d936e004c00e80010012003c6d18146803b00d40768001003a1d8c0048e4917c6263c0158d87119624244e08211082e171c6b1847f07721bd437884a3022900ae00e8013099e1de4015855d0932325c4848acf12ae0c8c234402b8002004c3bc84cf003a0024724898f068e00ac19282e91196242456780590422255c13a83a7093e08ec1b180d915a900ae01783c9005500be059802b01fe2172015c0010ef2133c1a3800f016606b44ae83b5162a028c0978dd7006615f406b401d80020024009800517c61d8c37586771ce60dd400a8035131e102c2548d4f05f20bfc67086cd0d8a309c4228428802b016c00040138026007401580010dd600247248763007a39cc1e0802f002a011c478402f80021bac7248041005223e2015c001001200ac4c2889112ca24d433e8029078100ae000826b0ec60024375867707820bac017892f002a24ac43c84a906ea00aa017c0010cee1bac09d87630626021c4f880f101be00f4739832f0052083412b89870fbe06543f8883b00c212bc17f807b039a02c2015cd4f0e3224c436686c505fe309c41c81c71a7d00a600087630dd60dd42548d4f0e3224c436686c505fe020c4c940258782011c00f88ae803b004c00e800917c6000401e8009149e009400f88b2804b000433b86eb00120f040c08b3b09523b546a7401d85d6004e00980010dd6164200cc98f1196005e68f89088027004c1c08001127e173c4ab40138002002402d40118062042a004c019004a00740f585630026116c17583c100120ce400283670706004404280f51b6200044798781002e05545ec40118002007400c84c7008a0d9c00281eb0ac60094009845b05d60f0403c83af09d20b6c0a8802f05ce00441678c1903d215e41dd810a802f000433b87810dd6316c2e08bf1002d002600c802500260bac1e08009070601345d884568013000400e801903d6158c012801300120baa00cc001003a004c03c8373003200141b380290a160f041d782db0ade1b8c2e0802f005600dc24885e30c5e11bc3d6864b05d61b041e784df038a308c47f403786ce04ac0ce82f106b100ae009837306ba158427e802b0bc500be0ec821480570d9c03c8373099e00dc1748b688053007400c80050672004c014802f005600fc04788ff06da33b42a08b0f091100be00080290cee0d9c00283390eba004c0f0806f0922361c1e080810f52011c480802f0b8e0d3413283a7165100be000802f120100a6009842709b60d742b0802900560e0c028803f80021bac33b875d1ce60dd45db81971b6201fc26f803f0d8a12c2028c001000a0314017c2f511e5006600e8013005e0f04175801900a201a200cc01305d60e0c6cd807306d60d5c49a894d13e203644f982071cba0a6c51e823b03b20062023c0010dd6011a017c01d00260d742b083e702b200bc06c848b13e20edc1ef8c42805f004c1ae856102b201e41b9896d09fe0e0c2d78aa702de10da014c1030abe13fa00ec013003a00a4031802f00f2009c0c4402f8026007401480630002004c1e082eb004a039c33b86eb00ce151c035875d1ce6116c03c8373084e0e0c4fa813706ca00bc5ec8c5b01560e4c5cc84e70b0a14443d681450d8207141aa871480d731e40bc406781ce019a031c013003a0592012c01308b6019403c8373059a115424a81c10789007600e8013004a0bac031821f11662ec44604063803a004c01282eb0a1601e407381cb00c615bc2e08b9f0be2163c033c38313ee2532031c01305d600740738d9b0365007600980250782018c10f88b306260e0c19880d903de057c583801c80c7004c01282eb06ba142c03c80630a12019c16d856f0b820e0c00086e30a9a19dc03c83731c8616143d683b707be0a7452b811b012e3114246843c80cf018c00982eb163a14dc02b406380260094175850b00f2019c2b785c100d6039c031406b8a9a)) (q (ReplayFast.packedGroup 6 0x1ce43a384d51d46119c35985328033001c49f81a1078100460f58493001200441e082eb003a2ec402640118002263c2c8890913821b8c1228018800f004c00a80170002124c1b580070b1a0ecc51e83a91d5a0ec41c9828b04d607ac004801b003e24fc008811115ca0a3a00fc00106d61d741978207174a0a5200dc00106d60a2c0f582eb003624fa003c00106d60a2c0f584930012003c55f83cf147a0c1c29082b90a4604a437182ed0c96295c295849d06f6119423784f70a5a1d0c3998467051a0fdc2078dd5000e058c08681b91d5a0024198801f05d603d400089af1bde261200fc001131e37bc4e0401d893a0272008c00100ca01e400783a107f613c42ac8b43017e053c40e801109f210da00dc9f101b20aea00cc0010cfa1d7420b853909d60cfc1a28eb907261cac1448522802f005400980090416005c00c821b029a03ca00cc0270686006403c8a7f031d005e009820b002e039c58e89f112520e0c49f40178002004c1058009002a005c00782eb070222944bc898f127e255c33e80dd1a321a1c58989b7043a08341d087e3138208ac20b811700a900661d7849305a204d41b283ce802f00040078a0f0742005a00ac0010026005433f80190dd6014c00d82fd04222b3c5db803b04f21c6412180a9003a10bc69e868507461c940d78c5a803b0024165898e80370004375826b0eba002400783c1131e16441b3837f12ae1e0411a87b70716170447d40198002005433f826b0026002410586eb001a006417e87150d82036c1b9807908b60f143d6801d00ca166c04940198436082a00ac0010eba004c004801500321bac33b801f11f214e420b8def003634f200fc009000a007c29c898f0706008200fc00106d6001433b86eb03d61d740048e73003e116c1c18021082e17346f786851a7a3a4c32c861507260d0412583cf102e0bdc15e87fa8043000449785cf128d007e00086eb131e24fc20b8def1a7a0d0432c401b8cb20d044788367108d006600a80130416006448482eb070610f200cc0010012142450786eb0416006c01082eb07062c744a3801f003100860008009131e24fc00fc365108d006e000800913e2045c0738def05d6263a00cc001116624bc0738ce7099900560008013002a006448082670b9e12044a740198276002400c801b003e008447f8075176202d44784021800a007c00d8021051e24fc07a805c804300042e78bb1129a0e0c4db401f8002006c004800f1b46008449f801f1211008622d8329087d007e1b58559099e10741a381eb062627c419780d9040e2d0c25082e50a0604b42088495024a063c1bd82af11b1006e00082eb12120014050401980020f0405d893f0b9e052200ac01513820bac1c1802c802b000433b86eb0eba004c00a80190416039c19889f10e521cb45ec84cb06d239cc19b821d03f5006600482eb0032000433b86eb0eba005c73988cb136e03bc4d3806b108227845ec856d035e17442ca8829109d006617583470aa2133c177850101b2029a00bc0c90b4a230200ac0dd0782085c46540138002004c33b8015075e13a400b80790a160f0429682db0b821b8c00c8367003615242548d3f088a1c6200dc001000a19dc00488f9159e038c4a3401980020054009801700f2142c16d86e309d20ebc29685c106e619dc0048be305d6087c0e580191c8616143d68d3f053a23e200cc21f039613a41d7836501ce0cc40a28311191d005e00080150cee004c004800f002e00641b3809100521524527801b19da0b8c4e0401b800219dc2a484a919c224244ab89f313ee366c4d68021041226dc5b18da3104e270420b81611a8e10cc1388c9c8033005c0048019002e00a406e81331195005e000800900b6002400a8005002613a41d7836515b609ac1c0802901ba0004254867717c624c46708a4f0672255c18a89f711960cbc589801b041a07ec3f1801f176a270400b89b6803f00044aa813f0cf1005e00088cb001e133c09c821911b2152c059878d0b0a072459240158026002400a83c1002e0bac01e801f034200041e08677095224c40048549149e26b401189f1167603c410687e30fbe0e0c01588f2803f007c4974017802600540178001078219dc1758383006212a449885490012293c01e8ead06d6366c19889ad065e0364078820d0fc61f7c5b18827006a24a42098017072616340b9809f13ca071c3c64017800212a42a4850b0cee005c0128936806b00041e082eb1b3615240048a4f09520e0c1b58037006a00ae027841302e200aa01bc39304fe163201ac001095215242858677002e253c012c417004a10ca018c0011d5a19dc004895b110e24bc4a3833101e2037c2098687041a1f8c3ef817100621c6c36681db0f0a12c2018c7e3094e12bc4a181728057000433b8931005500be00a800917c60bac01788b3163a015a017c001078219dc0048181095224c4527803d135a27c459d805f01e208343f187df070622d4027841302e200ae25281f8804b000425485490cee10b44f284450e35005e285807909e2047c29683cf0b82394200ac013002e005401e8029000224fc2c889090dda008e0158000802b002400a80dd005200f449f807d000215240048a4f02761d744fb804f1676006c10680230b8200942e18161082e373c2c080f8804b000433b85491676083418984a91262) (ReplayFast.packedGroup 2 0x10026002400a8017000e00140068003000207ac1b38151067613a4249800906e601e4032801d05b600cc005864a800700140018090800f0004009801703d600542498009001e001c006801900220e841fd84f10ab2147c6ef8a2f0e96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425683 : (runProg 6 (evenMask 217) (s2425683,get4 s2425683 0) p2425683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h26 h28 h32 h56 h58 h60 h62 h64 h94 h96 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425683 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z851 65),Z1752,Z2483⟩,⟨⟨Z284,Z3912,Z284,Z284⟩,Z1002,(R u101 Z1932 101),Z2657⟩,⟨⟨Z477,Z3991,Z477,Z477⟩,(R u56 Z1201 56),Z2166,(R Z2853 u120 120)⟩,⟨⟨Z637,Z4103,Z637,Z637⟩,(R u96 (R u94 Z1529 94) 96),(R u101 Z2322 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z884 26),Z1813,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z336 7),Z3929,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1023,Z2011,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z520,Z4011,Z520,Z520⟩,(R u57 Z1254 57),Z2218,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z710 7),Z4121,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1572,Z2362,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z922,Z1856,Z2589⟩,⟨⟨Z386,Z3951,Z386,Z386⟩,Z1083,Z2064,Z2753⟩,⟨⟨Z551,Z4049,Z551,Z551⟩,Z1358,(R u60 Z2235 60),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z751 71),(R Z4145 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 (R u94 Z1635 94) 96),Z2382,Z3247⟩⟩,⟨⟨⟨Z165,Z3823,Z165,Z165⟩,Z958,(R u101 Z1890 101),Z2641⟩,⟨⟨Z447,Z3971,Z447,Z447⟩,(R u7 Z1149 7),(R (R Z2140 u58 58) u170 170),(R Z2803 u120 120)⟩,⟨⟨Z590,Z4083,Z590,Z590⟩,Z1392,Z2264,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u96 Z796 96),(R u101 (R u65 Z1704 65) 101),Z2427,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z866 26),Z1756,Z2487⟩,⟨⟨(R u7 Z316 7),Z3916,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1006,(R u101 Z1938 101),(R u60 Z2661 60)⟩,⟨⟨(R Z487 u90 90),(R Z3997 u62 62),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u96 Z1219 96),Z2170,(R u56 Z2860 56)⟩,⟨⟨(R Z649 u69 69),Z4107,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 (R u94 Z1540 94) 96),Z2333,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1819,Z2560⟩,⟨⟨(R u7 Z341 7),Z3937,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1046 u5 5),(R u56 Z2028 56),(R u37 Z2703 37)⟩,⟨⟨Z526,Z4034,Z526,Z526⟩,(R u121 Z1279 121),Z2222,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z720 7),(R Z4129 u62 62),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u96 Z1583 96),Z2369,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3745,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,Z1865,Z2593⟩,⟨⟨(R u65 Z415 65),Z3955,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1102 u30 30) u150 150),(R u57 Z2076 57),(R u56 Z2765 56)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4054,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),(R u60 Z2240 60),(R u121 Z2941 121)⟩,⟨⟨Z765,(R Z4151 u62 62),Z765,Z765⟩,(R u96 (R u94 Z1646 94) 96),Z2389,Z3260⟩⟩,⟨⟨⟨Z182,Z3895,Z182,Z182⟩,Z969,(R u101 Z1896 101),Z2645⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R u71 Z1167 71),Z2145,(R u56 Z2810 56)⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,Z1428,(R Z2275 u124 124),(R u57 Z3013 57)⟩,⟨Z802,Z1726,Z2435,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z875 26),Z1761,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1012,(R u37 (R u7 Z1962 7) 37),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z497,Z4003,Z497,Z497⟩,Z1235,Z2188,(R u56 Z2869 56)⟩,⟨⟨Z653,Z4113,Z653,Z653⟩,(R u94 (R Z1551 u90 90) 94),Z2344,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1831,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z360 u136 136),Z3941,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1062,Z2033,(R Z2722 u181 181)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2227,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z733 71),Z4133,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u96 Z1588 96),Z2373,Z3226⟩⟩,⟨⟨⟨Z157,Z3753,Z157,Z157⟩,Z944,Z1869,Z2613⟩,⟨⟨(R u65 Z427 65),Z3961,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1125,(R u121 Z2096 121),Z2784⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,Z1381,Z2250,(R u121 Z2945 121)⟩,⟨⟨(R Z779 u32 32),Z4157,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1659,Z2404,Z3293⟩⟩,⟨⟨⟨Z186,Z3899,Z186,Z186⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R u60 Z2649 60)⟩,⟨⟨(R u26 Z457 26),Z3982,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1174 71),Z2152,Z2817⟩,⟨⟨Z602,Z4091,Z602,Z602⟩,(R (R Z1469 u30 30) u157 157),(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨(R u1 Z814 1),Z1732,(R (R Z2458 u64 64) u176 176),Z3352⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,(R u26 Z879 26),Z1787,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z331 71),Z3925,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),Z2677⟩,⟨⟨Z509,Z4007,Z509,Z509⟩,(R u57 (R u26 Z1245 26) 57),(R Z2195 u171 171),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4117,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,Z1566,Z2356,(R u94 Z3188 94)⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,(R Z916 u90 90),(R Z1843 u164 164),Z2579⟩,⟨⟨(R u71 Z366 71),Z3947,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1074 u69 69),Z2055,(R u101 Z2738 101)⟩,⟨⟨Z545,Z4043,Z545,Z545⟩,Z1341,(R u60 Z2231 60),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1598,Z2378,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,Z950,(R u37 Z1876 37),(R Z2619 u179 179)⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u7 Z1141 7),(R u121 Z2109 121),Z2797⟩,⟨⟨Z581,Z4064,Z581,Z581⟩,Z1388,Z2256,Z2999⟩,⟨(R u96 Z790 96),(R u37 (R u1 Z1678 1) 37),Z2414,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z190,Z3905,Z190,Z190⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1910 37),(R u56 Z2653 56)⟩,⟨⟨Z462,Z3987,Z462,Z462⟩,(R u56 Z1186 56),Z2161,Z2843⟩,⟨⟨(R Z621 u5 5),(R Z4099 u62 62),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1473 u157 157),(R u101 Z2313 101),(R u121 Z3041 121)⟩,⟨(R u65 Z840 65),Z1737,Z2472,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3422,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z854 65),Z1753,Z2484⟩,⟨⟨(R Z295 u69 69),Z3913,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1003,(R u101 Z1933 101),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,(R Z1203 u32 32),Z2167,(R Z2855 u120 120)⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,(R u96 (R u94 Z1530 94) 96),Z2325,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,(R u1 Z44 1),(R u1 Z44 1)⟩,Z887,Z1814,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z338 7),Z3930,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1025,Z2022,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z522,Z4012,Z522,Z522⟩,(R u121 Z1274 121),Z2219,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z713 7),Z4122,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1574 u32 32),Z2366,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3703,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,Z1857,Z2590⟩,⟨⟨(R u1 Z389 1),Z3952,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1089,(R u57 Z2067 57),(R u56 Z2754 56)⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,(R (R Z1362 u28 28) u155 155),Z2236,(R u121 Z2938 121)⟩,⟨⟨Z754,Z4146,Z754,Z754⟩,(R u96 (R u94 Z1636 94) 96),Z2383,Z3251⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,Z961,(R u101 Z1891 101),Z2642⟩,⟨⟨(R u26 Z450 26),Z3972,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1161 71),(R (R Z2141 u58 58) u170 170),Z2806⟩,⟨⟨Z593,Z4084,Z593,Z593⟩,Z1393,Z2267,(R u57 Z3010 57)⟩,⟨Z799,Z1712,Z2430,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,Z1757,Z2488⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3917,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1008,(R u101 Z1939 101),(R u60 Z2662 60)⟩,⟨⟨(R Z491 u90 90),Z3998,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u96 Z1222 96),Z2171,(R u56 Z2862 56)⟩,⟨⟨(R Z650 u69 69),Z4108,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u96 (R u94 Z1541 94) 96),Z2336,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1822,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),Z3938,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1054,Z2029,(R u37 Z2712 37)⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,(R u121 Z1280 121),Z2223,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u96 Z1584 96),Z2370,(R u94 Z3204 94)⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,Z938,Z1866,Z2594⟩,⟨⟨(R u65 Z418 65),(R Z3958 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u94 Z1107 94),(R u57 Z2080 57),(R u56 Z2766 56)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4055,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R (R Z1366 u28 28) u155 155),Z2241,(R u121 Z2942 121)⟩,⟨⟨Z771,Z4152,Z771,Z771⟩,(R u96 (R u94 Z1647 94) 96),Z2392,Z3261⟩⟩,⟨⟨⟨Z183,Z3896,Z183,Z183⟩,Z970,(R u101 Z1898 101),Z2646⟩,⟨⟨(R u26 Z454 26),(R Z3978 u62 62),(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1169 71),Z2147,(R u56 Z2811 56)⟩,⟨⟨Z597,Z4088,Z597,Z597⟩,(R u96 Z1437 96),Z2276,(R u57 Z3014 57)⟩,⟨(R u96 Z803 96),Z1727,Z2439,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1763,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1015,(R u37 (R u7 Z1971 7) 37),(R u56 Z2666 56)⟩,⟨⟨Z499,Z4004,Z499,Z499⟩,(R u57 (R u26 Z1239 26) 57),(R Z2191 u171 171),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z659,Z4114,Z659,Z659⟩,Z1553,Z2347,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z911 u90 90),(R Z1839 u164 164),Z2568⟩,⟨⟨(R u71 Z361 71),Z3943,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1070 u69 69),Z2048,(R u101 Z2729 101)⟩,⟨⟨Z540,Z4040,Z540,Z540⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2228,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z736 71),Z4134,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u96 Z1589 96),Z2374,Z3227⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,Z945,Z1870,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z428 65),Z3963,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1135 7),(R u121 Z2100 121),Z2786⟩,⟨⟨Z576,Z4059,Z576,Z576⟩,Z1384,Z2251,(R u121 Z2977 121)⟩,⟨⟨(R Z782 u32 32),(R Z4160 u62 62),(R Z782 u32 32),(R Z782 u32 32)⟩,(R u37 (R u1 Z1666 1) 37),Z2408,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1906 37),Z2650⟩,⟨⟨Z458,Z3983,Z458,Z458⟩,(R u71 Z1175 71),Z2154,Z2821⟩,⟨⟨Z605,Z4092,Z605,Z605⟩,(R (R Z1470 u30 30) u157 157),(R Z2299 u173 173),(R u121 Z3038 121)⟩,⟨(R u1 Z817 1),Z1734,(R (R Z2460 u64 64) u176 176),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1788,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z332 71),Z3926,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1020,(R u101 (R u71 Z1997 71) 101),Z2683⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,(R u57 Z1248 57),Z2198,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u94 Z690 94),Z4118,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1568,Z2358,Z3192⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R Z1844 u164 164),Z2580⟩,⟨⟨(R u71 Z367 71),Z3948,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),(R Z2058 u120 120),(R u101 Z2740 101)⟩,⟨⟨Z546,Z4044,Z546,Z546⟩,Z1352,Z2232,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,Z2379,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z162,Z3810,Z162,Z162⟩,Z952,(R u37 Z1879 37),Z2627⟩,⟨⟨(R u26 Z443 26),Z3968,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1145 7),Z2117,Z2798⟩,⟨⟨Z585,Z4079,Z585,Z585⟩,Z1389,Z2258,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2418,Z3317⟩⟩,⟨⟨⟨Z261,Z3906,Z261,Z261⟩,Z997,(R u37 Z1911 37),(R u56 Z2654 56)⟩,⟨⟨Z467,Z3988,Z467,Z467⟩,(R u56 Z1189 56),Z2162,Z2845⟩,⟨⟨(R Z625 u5 5),(R Z4100 u62 62),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1475 94),(R u101 Z2316 101),Z3105⟩,⟨(R u65 Z843 65),Z1749,Z2475,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,Z1754,Z2485⟩,⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1004,(R u101 Z1936 101),(R u56 Z2659 56)⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,(R u96 Z1210 96),Z2168,(R Z2856 u120 120)⟩,⟨⟨(R Z646 u69 69),Z4105,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1535 94),Z2329,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,Z1817,Z2541⟩,⟨⟨(R u7 Z339 7),(R Z3935 u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u56 Z2023 56),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z523,(R Z4015 u62 62),Z523,Z523⟩,(R u121 Z1276 121),Z2220,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z714 7),Z4123,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1577 u32 32),Z2367,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3742,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z926,Z1860,Z2591⟩,⟨⟨(R u1 Z392 1),Z3953,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1097 u30 30) u150 150),(R u57 Z2070 57),(R u56 Z2757 56)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4052,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),(R u60 Z2237 60),(R u121 Z2939 121)⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,(R u96 Z1641 96),Z2385,Z3258⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,Z964,(R u101 Z1892 101),Z2643⟩,⟨⟨Z451,Z3973,Z451,Z451⟩,(R u71 Z1163 71),(R (R Z2143 u58 58) u170 170),(R u56 Z2807 56)⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,(R u96 Z1425 96),(R Z2270 u124 124),(R u57 Z3011 57)⟩,⟨(R u96 Z800 96),Z1723,Z2432,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z869 26),Z1758,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1009,(R u101 Z1940 101),Z2663⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,(R u96 Z1225 96),Z2177,(R u56 Z2865 56)⟩,⟨⟨(R Z651 u69 69),Z4109,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u96 (R u94 Z1542 94) 96),Z2340,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1824,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),Z3939,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1056,(R u56 Z2030 56),(R u37 Z2714 37)⟩,⟨⟨Z531,Z4037,Z531,Z531⟩,(R Z1282 u90 90),Z2224,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z723 7),Z4131,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u96 Z1585 96),Z2371,Z3205⟩⟩,⟨⟨⟨Z155,Z3750,Z155,Z155⟩,Z940,Z1867,Z2600⟩,⟨⟨(R u65 Z421 65),Z3959,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u94 Z1119 94),Z2086,(R u56 Z2769 56)⟩,⟨⟨Z573,Z4056,Z573,Z573⟩,Z1378,(R u60 Z2242 60),(R u121 Z2943 121)⟩,⟨⟨Z773,Z4153,Z773,Z773⟩,(R u96 Z1652 96),Z2394,Z3262⟩⟩,⟨⟨⟨Z184,Z3897,Z184,Z184⟩,Z971,(R u101 Z1899 101),Z2647⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,(R u71 Z1171 71),Z2148,(R u56 Z2813 56)⟩,⟨⟨Z598,Z4089,Z598,Z598⟩,Z1447,(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨(R u96 Z804 96),Z1728,Z2444,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,Z877,Z1765,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z328 71),Z3923,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R u60 Z2667 60)⟩,⟨⟨Z500,Z4005,Z500,Z500⟩,(R u57 (R u26 Z1242 26) 57),(R Z2193 u171 171),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z665,Z4115,Z665,Z665⟩,Z1564,(R Z2353 u62 62),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z912 u90 90),(R Z1840 u164 164),Z2573⟩,⟨⟨(R u71 Z364 71),Z3944,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1072 u69 69),Z2050,(R u101 Z2732 101)⟩,⟨⟨Z541,Z4041,Z541,Z541⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u60 Z2229 60),(R u121 Z2931 121)⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1592,Z2376,Z3231⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,Z947,(R u37 Z1873 37),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z430 65),Z3964,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1137 7),(R u121 Z2102 121),Z2788⟩,⟨⟨Z577,Z4060,Z577,Z577⟩,Z1386,Z2253,(R u121 Z2978 121)⟩,⟨⟨(R Z783 u32 32),Z4161,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2409,(R u96 Z3300 96)⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1907 37),Z2651⟩,⟨⟨(R u26 Z459 26),Z3985,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1177,Z2156,Z2824⟩,⟨⟨Z609,Z4093,Z609,Z609⟩,(R (R Z1471 u30 30) u157 157),(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨(R u1 Z823 1),Z1735,(R (R Z2461 u64 64) u176 176),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z881 26),Z1791,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3927,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1021,(R u101 (R u71 Z1999 71) 101),Z2689⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,(R u57 Z1251 57),Z2203,(R u57 Z2919 57)⟩,⟨⟨(R u94 Z697 94),Z4119,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1569,Z2359,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1847,Z2583⟩,⟨⟨(R u71 Z368 71),Z3949,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R Z2060 u120 120),(R u101 Z2742 101)⟩,⟨⟨Z547,Z4045,Z547,Z547⟩,Z1353,(R u60 Z2233 60),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 (R u94 Z1633 94) 96),Z2380,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z163,Z3811,Z163,Z163⟩,Z954,(R u37 Z1885 37),Z2630⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R u7 Z1146 7),Z2135,Z2799⟩,⟨⟨Z586,Z4080,Z586,Z586⟩,Z1390,Z2260,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u96 Z794 96),(R u101 (R u65 Z1698 65) 101),Z2420,Z3318⟩⟩,⟨⟨⟨Z264,Z3907,Z264,Z264⟩,Z999,(R u37 Z1913 37),(R u60 Z2655 60)⟩,⟨⟨Z470,Z3989,Z470,Z470⟩,(R u56 Z1195 56),Z2164,Z2847⟩,⟨⟨Z626,Z4101,Z626,Z626⟩,Z1499,(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨(R u65 Z845 65),Z1750,Z2478,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1755,Z2486⟩,⟨⟨(R u7 Z304 7),Z3915,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1005,(R u101 Z1937 101),(R u56 Z2660 56)⟩,⟨⟨Z484,Z3994,Z484,Z484⟩,(R u96 Z1213 96),Z2169,(R Z2857 u120 120)⟩,⟨⟨(R Z647 u69 69),Z4106,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1536 94),Z2330,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1818,Z2548⟩,⟨⟨(R u7 Z340 7),(R Z3936 u62 62),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1032,(R u56 Z2025 56),Z2700⟩,⟨⟨Z525,Z4016,Z525,Z525⟩,(R u121 Z1277 121),Z2221,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z719 7),(R Z4128 u62 62),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u96 Z1580 96),Z2368,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3743,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,Z1861,Z2592⟩,⟨⟨(R u1 Z398 1),Z3954,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2074 57),Z2760⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4053,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2239 60),(R u121 Z2940 121)⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,(R u96 (R u94 Z1644 94) 96),Z2388,Z3259⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,Z966,(R u101 Z1895 101),Z2644⟩,⟨⟨(R u26 Z452 26),Z3974,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1165 71),Z2144,(R u56 Z2808 56)⟩,⟨⟨Z595,Z4086,Z595,Z595⟩,(R u96 Z1426 96),(R Z2274 u124 124),(R u57 Z3012 57)⟩,⟨(R u96 Z801 96),Z1724,Z2434,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z873 26),Z1760,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1011,(R u101 Z1941 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,(R Z1231 u120 120),Z2185,(R u56 Z2866 56)⟩,⟨⟨Z652,(R Z4112 u62 62),Z652,Z652⟩,(R u94 Z1546 94),Z2342,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1825,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z344 7),Z3940,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,(R u56 Z2031 56),(R u37 Z2716 37)⟩,⟨⟨Z535,Z4038,Z535,Z535⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u60 Z2226 60),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z725 7),Z4132,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u96 Z1586 96),Z2372,Z3211⟩⟩,⟨⟨⟨Z156,Z3752,Z156,Z156⟩,Z943,Z1868,Z2606⟩,⟨⟨(R u65 Z422 65),Z3960,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u94 Z1120 94),(R u121 Z2093 121),(R Z2778 u62 62)⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,Z1379,(R u60 Z2243 60),(R u121 Z2944 121)⟩,⟨⟨Z776,(R Z4156 u62 62),Z776,Z776⟩,(R u96 Z1657 96),Z2401,Z3263⟩⟩,⟨⟨⟨Z185,Z3898,Z185,Z185⟩,Z973,(R u101 Z1901 101),(R u56 Z2648 56)⟩,⟨⟨(R u26 Z456 26),Z3980,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1172 71),Z2150,(R u56 Z2815 56)⟩,⟨⟨Z599,Z4090,Z599,Z599⟩,(R (R Z1468 u30 30) u157 157),(R u37 Z2290 37),(R u121 Z3036 121)⟩,⟨Z806,Z1729,(R (R Z2456 u64 64) u176 176),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z878 26),Z1773,Z2511⟩,⟨⟨(R u71 Z330 71),Z3924,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,(R u37 (R u7 Z1974 7) 37),Z2676⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,(R u57 (R u26 Z1244 26) 57),(R Z2194 u171 171),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4116,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1565,(R Z2354 u62 62),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,(R Z915 u90 90),(R Z1842 u164 164),Z2578⟩,⟨⟨(R u71 Z365 71),Z3946,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1073 u69 69),Z2052,(R u101 Z2734 101)⟩,⟨⟨Z544,Z4042,Z544,Z544⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2230,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z740 71),(R Z4138 u62 62),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1597,Z2377,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z160,Z3757,Z160,Z160⟩,Z948,(R u37 Z1875 37),(R Z2618 u179 179)⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,(R u7 Z1139 7),(R u121 Z2106 121),Z2796⟩,⟨⟨Z579,(R Z4063 u62 62),Z579,Z579⟩,Z1387,Z2254,(R u121 Z2980 121)⟩,⟨⟨Z788,(R Z4167 u62 62),Z788,Z788⟩,(R u37 (R u1 Z1677 1) 37),Z2411,(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1908 37),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u26 Z460 26),Z3986,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1182,Z2158,Z2832⟩,⟨⟨(R Z620 u5 5),Z4094,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1472 u30 30) u157 157),(R u101 Z2307 101),(R u121 Z3040 121)⟩,⟨(R u1 Z827 1),Z1736,Z2463,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z882 26),Z1799,(R u121 Z2525 121)⟩,⟨⟨Z334,Z3928,Z334,Z334⟩,Z1022,(R u101 (R u71 Z2000 71) 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,(R u57 Z1253 57),Z2217,(R u57 Z2920 57)⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,Z1571,Z2361,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,Z1854,Z2588⟩,⟨⟨(R u71 Z369 71),Z3950,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1077,(R Z2061 u120 120),Z2748⟩,⟨⟨Z548,(R Z4048 u62 62),Z548,Z548⟩,Z1355,Z2234,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z749 71),Z4142,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 (R u94 Z1634 94) 96),Z2381,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z2639⟩,⟨⟨(R u26 Z446 26),Z3970,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1148 7),(R (R Z2138 u58 58) u170 170),(R Z2802 u120 120)⟩,⟨⟨Z587,Z4081,Z587,Z587⟩,Z1391,Z2262,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2424,Z3319⟩⟩,⟨⟨⟨Z267,Z3908,Z267,Z267⟩,Z1000,(R u37 Z1914 37),(R u60 Z2656 60)⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,(R u56 Z1198 56),Z2165,Z2850⟩,⟨⟨Z632,Z4102,Z632,Z632⟩,(R u96 (R u94 Z1528 94) 96),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨(R u65 Z849 65),Z1751,Z2482,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425683 ok2425683)
