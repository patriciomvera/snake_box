import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 34638307581975) (lf 68725718556749) (lf 16980549861)) (node (node (lf 1728659) (lf 139649520484396) (lf 1728659) (lf 1728659)) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 115457101795695841518534718)) (node (node (lf 53328528777233) (lf 16912449603) (lf 53328528777233) (lf 53328528777233)) (lf 6241787981) (lf 7315742763) (lf 3178785)) (node (node (lf 1351106279510458380) (lf 138554572243056) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14832804037) (lf 62129856946257) (lf 3490135))) (node (node (node (lf 1122439) (lf 1105992) (lf 1122439) (lf 1122439)) (lf 11585104751532957909018) (lf 139103053717661) (lf 8121147481)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 1630403) (lf 15772442787) (lf 70927023743041)) (node (node (lf 15100813457) (lf 14228774996) (lf 15100813457) (lf 15100813457)) (lf 778319) (lf 62129722662989) (lf 3391797)) (node (lf 12819243183) (lf 53332287348821) (lf 132506789224625) (lf 3424613))) (node (node (node (lf 9961593105864873607174) (lf 16644104312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 138550948757660) (lf 105784551419033653416149022) (lf 8523833435)) (node (node (lf 50031738724379) (lf 12885450816) (lf 50031738724379) (lf 50031738724379)) (lf 125908377247941) (lf 108203214782563297027211302) (lf 3285391)) (node (node (lf 15302230178) (lf 17047347326) (lf 15302230178) (lf 15302230178)) (lf 101553901283135817486237712) (lf 132507057823917) (lf 3227973)) (node (lf 132503030849709) (lf 136904298930389) (lf 1007715) (lf 3342703))) (node (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 106115691405495) (lf 53332690051105) (lf 14020088513050675347548)) (node (node (lf 6375596059) (lf 1597519) (lf 6375596059) (lf 6375596059)) (lf 99135754527527676485877768) (lf 62129454227529) (lf 3211535)) (node (node (lf 11879637129) (lf 125359358771296) (lf 11879637129) (lf 11879637129)) (lf 14698586323) (lf 110620845065368920025317422) (lf 3178833)) (node (lf 417827) (lf 16846151899) (lf 1728691) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 855784546461073558) (lf 123709890978005) (lf 8523817079)) (node (node (lf 1745043) (lf 13087719478) (lf 1745043) (lf 1745043)) (lf 4362592305) (lf 1013430876934635680) (lf 140204511707326)) (node (node (lf 10625756950164884652048) (lf 647240) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7315628109) (lf 16040960235) (lf 3211559)) (node (node (lf 1417357) (lf 139654889193596) (lf 1417357) (lf 1417357)) (lf 103367511432038939215151174) (lf 111225898279995991999184976) (lf 3318163))) (node (node (node (lf 1122313) (lf 14228185172) (lf 1122313) (lf 1122313)) (lf 12953542813) (lf 9298167940976811344028) (lf 136905574121688)) (node (node (lf 1237129) (lf 12482838586) (lf 1237129) (lf 1237129)) (lf 46734412161093) (lf 13134604255219359170628) (lf 70926889590849)) (node (node (lf 1335331) (lf 15034081376) (lf 1335331) (lf 1335331)) (lf 1827023) (lf 62129722466349) (lf 3522869)) (node (lf 16040452267) (lf 66526963769431) (lf 1085498367919390896) (lf 3359079))) (node (node (node (lf 1302663) (lf 102265050841116) (lf 1302663) (lf 1302663)) (lf 69823350956087) (lf 140202833862875) (lf 16980599019)) (node (node (lf 837756402579759250) (lf 13893107776) (lf 837756402579759250) (lf 837756402579759250)) (lf 56630687899719) (lf 1071984270166999206) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 126458065109076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 132506252353681) (lf 139104127590605) (lf 3375433)) (node (lf 12953460909) (lf 1117015867454570708) (lf 811059) (lf 3457393))) (node (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 106115691372719) (lf 106389051217826615441096736) (lf 16980549869)) (node (node (lf 86441664369572614550798358) (lf 14362001475) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1695949) (lf 136904835916005) (lf 3326223)) (node (node (lf 1908913) (lf 138553498501216) (lf 1908913) (lf 1908913)) (lf 14698569875) (lf 140203907735787) (lf 3227987)) (node (lf 3959840787) (lf 1810525) (lf 8121131109) (lf 3506553)))) (node (node (node (node (lf 106663500726406) (lf 12214255623) (lf 106663500726406) (lf 106663500726406)) (lf 104465886920854) (lf 139103053766813) (lf 8523800679)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 12953575601) (lf 6778806307) (lf 70927023841401)) (node (node (lf 15100813471) (lf 15033172040) (lf 15100813471) (lf 15100813471)) (lf 15906513101) (lf 1941613) (lf 3457325)) (node (lf 3288719399) (lf 122610110881991) (lf 111225898279995991730552880) (lf 3440993))) (node (node (node (lf 24740152582149) (lf 15033491552) (lf 24740152582149) (lf 24740152582149)) (lf 16980074653) (lf 53332690034775) (lf 16712007896)) (node (node (lf 14563860617) (lf 117660227125306) (lf 14563860617) (lf 14563860617)) (lf 46734143692805) (lf 15906709733) (lf 70926621089889)) (node (node (lf 1466531) (lf 15436734566) (lf 1466531) (lf 1466531)) (lf 62127843418185) (lf 68726792233005) (lf 3522875)) (node (lf 1450033) (lf 66526426865737) (lf 1007733) (lf 3506535))) (node (node (node (lf 1695919) (lf 13892812828) (lf 1695919) (lf 1695919)) (lf 34638576148511) (lf 140202833862815) (lf 17114816731)) (node (node (lf 1279072873855819788) (lf 125357211287616) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 963883583311200390) (lf 1908841) (lf 3514795)) (node (node (lf 15503581351) (lf 139652204838996) (lf 15503581351) (lf 15503581351)) (lf 1728595) (lf 1957999) (lf 3490121)) (node (lf 12953460881) (lf 6241869851) (lf 2007267) (lf 3359091))) (node (node (node (lf 1204243) (lf 116559775957036) (lf 1204243) (lf 1204243)) (lf 140200686117023) (lf 106390194929469984315408416) (lf 2089087)) (node (node (lf 12819095707) (lf 15301640259) (lf 12819095707) (lf 12819095707)) (lf 1794255) (lf 16712016103) (lf 3227927)) (node (node (lf 32438747504683) (lf 136354743648356) (lf 32438747504683) (lf 32438747504683)) (lf 12544200349672429731908) (lf 140203907735727) (lf 3424597)) (node (lf 12550824099) (lf 68725718605909) (lf 8389566549) (lf 3375485)))) (node (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 8120705079) (lf 139103322218701) (lf 7986798647)) (node (node (lf 14429642899) (lf 126456051843126) (lf 14429642899) (lf 14429642899)) (lf 581699) (lf 15504023779) (lf 70927023808625)) (node (node (lf 15100813469) (lf 16643981384) (lf 15100813469) (lf 15100813469)) (lf 15906611405) (lf 68726792478821) (lf 3522863)) (node (lf 4228243495) (lf 972895731106496662) (lf 132507192107185) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 15436144742) (lf 112711552868493) (lf 112711552868493)) (lf 16979959965) (lf 53332690001951) (lf 8389615723)) (node (node (lf 118757994446984) (lf 131953878499386) (lf 118757994446984) (lf 118757994446984)) (lf 55530505150469) (lf 108203214782563847118798918) (lf 3187075)) (node (node (lf 1417379) (lf 16644694136) (lf 1417379) (lf 1417379)) (lf 53331750363153) (lf 139104127639781) (lf 3375425)) (node (lf 62125695672337) (lf 14564384981) (lf 1007735) (lf 3211631))) (node (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (lf 69823216672815) (lf 9371954918371161129118) (lf 114852675792889672658419804)) (node (node (lf 14832345229) (lf 138551351017536) (lf 14832345229) (lf 14832345229)) (lf 48933703852103) (lf 66528037642343) (lf 3227913)) (node (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6107619411) (lf 62129856897071) (lf 3260747)) (node (lf 8855301943827497320592) (lf 14967087323) (lf 2056403) (lf 3506547))) (node (node (node (lf 10109185075051814371347) (lf 126455380754476) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200551866543) (lf 123710025179345) (lf 115457138711704186634747966)) (node (node (lf 14966841503) (lf 16107044931) (lf 14966841503) (lf 14966841503)) (lf 1925339) (lf 16712081641) (lf 3244315)) (node (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308438262711230532) (lf 9372026984762365821102) (lf 3359063)) (node (lf 1499191) (lf 53332555767837) (lf 958549) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (lf 105015642841255) (lf 51132995575837) (lf 16980549845)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 9371810785588751483038) (lf 1013431976714764448) (lf 140204578824383)) (node (node (lf 53330676293661) (lf 16913031292) (lf 53330676293661) (lf 53330676293661)) (lf 7315529805) (lf 7449960547) (lf 3211553)) (node (node (lf 1351139265060642858) (lf 139654083887216) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 9003002018649834406084) (lf 62129856913489) (lf 3539287))) (node (node (node (lf 1237127) (lf 1105999) (lf 1237127) (lf 1237127)) (lf 11585104749883086422042) (lf 139103053652125) (lf 8658034793)) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 1728707) (lf 1876069) (lf 70927023611969)) (node (node (lf 15101075617) (lf 14362001487) (lf 15101075617) (lf 15101075617)) (lf 909391) (lf 62129722662957) (lf 3424565)) (node (lf 16040468655) (lf 48934106603593) (lf 1085498367919587536) (lf 3457381))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (lf 138551351410844) (lf 105785658228184424664121374) (lf 8523833403)) (node (node (lf 10404368998033204142098) (lf 13087801408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 116561924366530) (lf 128108608413863) (lf 3326211)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 101553901350691461298487312) (lf 139104396091597) (lf 3211591)) (node (lf 12953460911) (lf 15101272277) (lf 1007699) (lf 3375473))) (node (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106115691405487) (lf 70925010329681) (lf 14020102025498824900700)) (node (node (lf 4228112407) (lf 1695939) (lf 4228112407) (lf 4228112407)) (lf 99135754527527676485861384) (lf 66527500738633) (lf 3244303)) (node (node (lf 15637815463) (lf 126458870415456) (lf 15637815463) (lf 15637815463)) (lf 14295916691) (lf 110621361578709332567638062) (lf 3211601)) (node (lf 417811) (lf 14967070875) (lf 1126034062429536434) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 104465887019174) (lf 139103322218715) (lf 8121147495)) (node (node (lf 14295474323) (lf 12214403126) (lf 14295474323) (lf 14295474323)) (lf 4362477601) (lf 1859683) (lf 140204511576254)) (node (node (lf 10625756967207516225552) (lf 1695816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 100344827939109294114897932) (lf 16846282987) (lf 3227943)) (node (lf 1941677) (lf 103367511432038939215151126) (lf 111225898279995991999184944) (lf 3342687))) (node (node (node (lf 40133315338245) (lf 14362001415) (lf 40133315338245) (lf 40133315338245)) (lf 16980123835) (lf 9298154428528259072156) (lf 16712106216)) (node (node (lf 1777815) (lf 12482895930) (lf 1777815) (lf 1777815)) (lf 55530505183301) (lf 13134604257418382426180) (lf 70926889525345)) (node (node (lf 2886000675) (lf 15301640271) (lf 2886000675) (lf 2886000675)) (lf 1958095) (lf 68726792429645) (lf 3359035)) (node (lf 12819226791) (lf 66526426882121) (lf 1085498367650955440) (lf 3408231))) (node (node (node (lf 1433735) (lf 105563585773596) (lf 1433735) (lf 1433735)) (lf 69823350956079) (lf 123710025195679) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 3457285)) (node (node (lf 12282290339) (lf 131955623329876) (lf 12282290339) (lf 12282290339)) (lf 1080987069898670284) (lf 139104127393965) (lf 3408201)) (node (lf 11879686289) (lf 1794139) (lf 679987) (lf 3482023))) (node (node (node (lf 14027071633) (lf 11543314476) (lf 14027071633) (lf 14027071633)) (lf 106115691372703) (lf 106390194929471084095537184) (lf 16980549853)) (node (node (lf 12819112095) (lf 14362894422) (lf 12819112095) (lf 12819112095)) (lf 1679555) (lf 15638257893) (lf 3490065)) (node (node (lf 1908873) (lf 139653010145376) (lf 1908873) (lf 1908873)) (lf 8043744303020015894674) (lf 132507192090799) (lf 3277139)) (node (lf 12550856883) (lf 53332555817045) (lf 8121131093) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (lf 855784546461073558) (lf 123709890928845) (lf 8523800663)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 12953575585) (lf 7181492323) (lf 70927023841393)) (node (node (lf 123708011454623) (lf 15301640264) (lf 123708011454623) (lf 123708011454623)) (lf 14832738501) (lf 62129722712165) (lf 3506477)) (node (lf 4228259887) (lf 119311441649815) (lf 111225898279994892218925104) (lf 3473761))) (node (node (node (lf 24740957921293) (lf 15301640199) (lf 24740957921293) (lf 24740957921293)) (lf 12953428125) (lf 69825498701915) (lf 136905574121688)) (node (node (lf 1777825) (lf 123157785346106) (lf 1777825) (lf 1777825)) (lf 55530236715013) (lf 9003074085041039229124) (lf 70926621089857)) (node (node (lf 1859747) (lf 16107044943) (lf 1859747) (lf 1859747)) (lf 62128917192781) (lf 132507057873125) (lf 3244351)) (node (lf 62125695688749) (lf 66526963769417) (lf 958563) (lf 3539303))) (node (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823216705591) (lf 140202699612375) (lf 17114816699)) (node (node (lf 1286285) (lf 126456722931776) (lf 1286285) (lf 1286285)) (lf 1035941177349128326) (lf 62129454243941) (lf 3547567)) (node (node (lf 15503646887) (lf 123159664394326) (lf 15503646887) (lf 15503646887)) (lf 5839167571) (lf 62129856929895) (lf 3162443)) (node (lf 16174817457) (lf 8255168603) (lf 2007251) (lf 3391859))) (node (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (lf 105015911309487) (lf 123710025212121) (lf 70927023726687)) (node (node (lf 14966579355) (lf 15302418532) (lf 14966579355) (lf 14966579355)) (lf 1925327) (lf 136905372803301) (lf 3277079)) (node (node (lf 32438613270563) (lf 138553766936676) (lf 32438613270563) (lf 32438613270563)) (lf 12544308438262711230546) (lf 140203773485287) (lf 3473749)) (node (lf 12550824083) (lf 68725718605853) (lf 1024117) (lf 3391869)))) (node (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 991297) (lf 123709890863261) (lf 7986667575)) (node (node (lf 12282224791) (lf 131953610063926) (lf 12282224791) (lf 12282224791)) (lf 680003) (lf 15772459235) (lf 70927023808609)) (node (node (lf 123705863938193) (lf 16912449608) (lf 123705863938193) (lf 123705863938193)) (lf 14832738445) (lf 59930565189677) (lf 3178801)) (node (lf 7449468967) (lf 999917878962077846) (lf 132507192074417) (lf 3228003))) (node (node (node (lf 112161730035853) (lf 16107044871) (lf 112161730035853) (lf 112161730035853)) (lf 105565599924380) (lf 69825498701855) (lf 8389615707)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3195139)) (node (node (lf 1876131) (lf 16912449615) (lf 1876131) (lf 1876131)) (lf 62127843385361) (lf 139104127639725) (lf 3522881)) (node (lf 62126769446929) (lf 136904298930391) (lf 974947) (lf 3244399))) (node (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (lf 69823216672799) (lf 9371950412022486253726) (lf 14020102025499227619436)) (node (node (lf 4228128799) (lf 139650862661696) (lf 4228128799) (lf 4228128799)) (lf 57729796874309) (lf 62129454243913) (lf 3293449)) (node (node (lf 1450151) (lf 136353804124246) (lf 1450151) (lf 1450151)) (lf 5839151123) (lf 69826572574767) (lf 3342667)) (node (lf 1466419) (lf 14832853203) (lf 2056371) (lf 3539315))) (node (node (node (lf 1237139) (lf 131952938975276) (lf 1237139) (lf 1237139)) (lf 140200551866527) (lf 123709890961617) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843104918) (lf 16107724912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1053962173398220994) (lf 1117024664621465828) (lf 3490077)) (node (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14564368595) (lf 9372022478413690945710) (lf 3408215)) (node (lf 4228309031) (lf 68725987057741) (lf 16980582645) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617327796375) (lf 68725718556701) (lf 16443547861)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (lf 9371806279240076607646) (lf 1013431976714698912) (lf 140203773386943)) (node (node (lf 53330676293649) (lf 17046683715) (lf 53330676293649) (lf 53330676293649)) (lf 6241755205) (lf 7449960491) (lf 3277089)) (node (node (lf 1351139265060642828) (lf 138555109113976) (lf 1351139265060642828) (lf 1351139265060642828)) (lf 1761367) (lf 70926084202577) (lf 3211615))) (node (node (node (lf 1368199) (lf 1695879) (lf 1368199) (lf 1368199)) (lf 9224227823600260169882) (lf 9298167940976811344076) (lf 113643749955258445950943320)) (node (node (lf 7896026205551422750854) (lf 12482797626) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1859779) (lf 107598678076773038304280644) (lf 70926889590897)) (node (node (lf 123708011454609) (lf 14362992726) (lf 123708011454609) (lf 123708011454609)) (lf 1712335) (lf 68727060930637) (lf 3473717)) (node (lf 11745452199) (lf 66526426882133) (lf 1085498367919587504) (lf 3506533))) (node (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 105785658223678075989245982) (lf 8255266875)) (node (node (lf 10404369013426501148690) (lf 12885491776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125358017388738) (lf 131407143297191) (lf 3350935)) (node (node (lf 56628003266595) (lf 123159530176596) (lf 56628003266595) (lf 56628003266595)) (lf 132506252353741) (lf 139104396091565) (lf 3227975)) (node (lf 16174686383) (lf 16711885013) (lf 1007667) (lf 3408241))) (node (node (node (lf 11879456905) (lf 100067101294636) (lf 11879456905) (lf 11879456905)) (lf 106115691405471) (lf 70925010313305) (lf 16980599021)) (node (node (lf 6375596055) (lf 14227767363) (lf 6375596055) (lf 6375596055)) (lf 745549) (lf 66528037642313) (lf 3260687)) (node (node (lf 15637733513) (lf 131956428636256) (lf 15637733513) (lf 15637733513)) (lf 14698602707) (lf 110621361574202983892762670) (lf 3342673)) (node (lf 3959873587) (lf 14698569883) (lf 2007157) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 104465887019158) (lf 123709890977949) (lf 8121147479)) (node (node (lf 1745053) (lf 12214460470) (lf 1745053) (lf 1745053)) (lf 8657575985) (lf 6913040483) (lf 140203706269886)) (node (node (lf 123705863954589) (lf 14227767368) (lf 123705863954589) (lf 123705863954589)) (lf 14027432133) (lf 16040943787) (lf 3260711)) (node (lf 15906218125) (lf 103367511405016791359471638) (lf 111225344864161882050265136) (lf 3375457))) (node (node (node (lf 1188959098322862084) (lf 14362402902) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550774941) (lf 9298167940976408625308) (lf 16712106200)) (node (node (lf 10805764233) (lf 13893058618) (lf 10805764233) (lf 10805764233)) (lf 42336097181701) (lf 13134604257418583777348) (lf 70926889525313)) (node (node (lf 1368227) (lf 15302516836) (lf 1368227) (lf 1368227)) (lf 1712209) (lf 68726792429613) (lf 3440955)) (node (lf 16040452263) (lf 53332287332425) (lf 1085497268139327664) (lf 3424615))) (node (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 69823350956063) (lf 140202833862871) (lf 16980598971)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3482023)) (node (node (lf 15503515811) (lf 136353669906516) (lf 15503515811) (lf 15503515811)) (lf 1008921229322190992) (lf 8855504637150434525356) (lf 3424585)) (node (lf 16174686381) (lf 6376104027) (lf 111830139851395718072385586) (lf 3506545))) (node (node (node (lf 14027202705) (lf 11543371820) (lf 14027202705) (lf 14027202705)) (lf 140200686117047) (lf 106390194929471084095471648) (lf 16980484317)) (node (node (lf 14966595743) (lf 15033172035) (lf 14966595743) (lf 14966595743)) (lf 1794253) (lf 136905372803303) (lf 3391763)) (node (node (lf 15637815433) (lf 126459138850916) (lf 15637815433) (lf 15637815433)) (lf 1744981) (lf 140203907735783) (lf 3375445)) (node (lf 12282388643) (lf 68725987057755) (lf 991349) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 12482723847) (lf 4630585349) (lf 4630585349)) (lf 532535) (lf 139103322218709) (lf 8523800631)) (node (node (lf 10256632915856606773254) (lf 123157516910646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106115624206496) (lf 6913024035) (lf 70927023841377)) (node (node (lf 10805813393) (lf 15435874376) (lf 10805813393) (lf 10805813393)) (lf 15906480325) (lf 68727060930667) (lf 3522861)) (node (lf 7449485359) (lf 999917878962176198) (lf 132507192107241) (lf 3490145))) (node (node (node (lf 24740957888517) (lf 15301927012) (lf 24740957888517) (lf 24740957888517)) (lf 16980123821) (lf 53332690034719) (lf 2056315)) (node (node (lf 1777801) (lf 125356808634426) (lf 1777801) (lf 1777801)) (lf 55531042086981) (lf 1892455) (lf 70926620958785)) (node (node (lf 11476983971) (lf 16107823216) (lf 11476983971) (lf 11476983971)) (lf 53331750395921) (lf 139104396091627) (lf 3277119)) (node (lf 62126769446959) (lf 123709622509781) (lf 958547) (lf 3441003))) (node (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 69823216705583) (lf 140202699579551) (lf 2072701)) (node (node (lf 14832345229) (lf 131954281152576) (lf 14832345229) (lf 14832345229)) (lf 8486466157489704943750) (lf 66527500755045) (lf 3383707)) (node (node (lf 127005875298467) (lf 125358687682646) (lf 127005875298467) (lf 127005875298467)) (lf 6107603027) (lf 69826572574827) (lf 3195211)) (node (lf 16174686353) (lf 6376087579) (lf 2007219) (lf 3424627))) (node (node (node (lf 3422740499) (lf 123156845821996) (lf 3422740499) (lf 3422740499)) (lf 105015911309471) (lf 123710025212113) (lf 69827243663455)) (node (node (lf 12819095703) (lf 15435874371) (lf 12819095703) (lf 12819095703)) (lf 1794243) (lf 16175145189) (lf 3326231)) (node (node (lf 58827831877675) (lf 139653278580836) (lf 58827831877675) (lf 58827831877675)) (lf 12544308436063486623812) (lf 140203773452463) (lf 3490133)) (node (lf 837769598262853778) (lf 53332555767885) (lf 7852564565) (lf 3416479)))) (node (node (node (node (lf 319495) (lf 1597575) (lf 319495) (lf 319495)) (lf 1531963) (lf 139103322218653) (lf 2039929)) (node (node (lf 14429708439) (lf 136351656640566) (lf 14429708439) (lf 14429708439)) (lf 811075) (lf 15772475619) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 17046683720) (lf 123708011454621) (lf 123708011454621)) (lf 663631) (lf 68726792478765) (lf 3309873)) (node (lf 7449600047) (lf 999917328870719638) (lf 132507057856721) (lf 3375461))) (node (node (node (lf 647185) (lf 16107233392) (lf 647185) (lf 647185)) (lf 138551351525548) (lf 69825364451415) (lf 8389615675)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 97926681079912863791333380) (lf 108203214755541699262988326) (lf 3227907)) (node (node (lf 15369347235) (lf 16913129596) (lf 15369347235) (lf 15369347235)) (lf 62128917192721) (lf 139104396091621) (lf 3547567)) (node (lf 11215908654132681342992) (lf 15101272279) (lf 974931) (lf 3285391))) (node (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (lf 96111964126363120197550110) (lf 1843297) (lf 14020102025499227619420)) (node (node (lf 6375612447) (lf 589891) (lf 6375612447) (lf 6375612447)) (lf 99135754527527676485877828) (lf 66527500755017) (lf 3326217)) (node (node (lf 1368201) (lf 138552827412566) (lf 1368201) (lf 1368201)) (lf 102157552558725185994768402) (lf 69826438324327) (lf 3440973)) (node (lf 450611) (lf 16846135515) (lf 1859795) (lf 3252619))) (node (node (node (lf 1269907) (lf 136350985551916) (lf 1269907) (lf 1269907)) (lf 140200551833775) (lf 123709622460577) (lf 115457138711704186097745982)) (node (node (lf 1318945) (lf 16643981379) (lf 1318945) (lf 1318945)) (lf 1679437) (lf 1925227) (lf 3522845)) (node (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 14832804051) (lf 1974385) (lf 3424599)) (node (lf 4228309015) (lf 53332555702301) (lf 16712114405) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 105015642742935) (lf 68725718491165) (lf 1135043461982748884)) (node (node (lf 1286291) (lf 12214362166) (lf 1286291) (lf 1286291)) (lf 1581121) (lf 1013431976446263456) (lf 140204511707358)) (node (node (lf 10625612834976808796176) (lf 17047249022) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7315497029) (lf 109412288176133265261609002) (lf 3162407)) (node (node (lf 1450157) (lf 139654620758136) (lf 1450157) (lf 1450157)) (lf 52232775721031) (lf 70926084202545) (lf 3277151))) (node (node (node (lf 1630343) (lf 14227767303) (lf 1630343) (lf 1630343)) (lf 12953542829) (lf 8265136760400524181660) (lf 136905641238745)) (node (node (lf 1319063) (lf 13087752250) (lf 1319063) (lf 1319063)) (lf 1613893) (lf 13134604257418583777378) (lf 70926889590881)) (node (node (lf 8265006124671624773776) (lf 15033172047) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1695943) (lf 68727060930605) (lf 3506485)) (node (lf 12819226795) (lf 53332287348809) (lf 8892402629997261095088) (lf 3539301))) (node (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 69823350956091) (lf 123710025195735) (lf 17114833147)) (node (node (lf 87421711769747) (lf 12885549120) (lf 87421711769747) (lf 87421711769747)) (lf 1630279) (lf 1071984270166999238) (lf 3416479)) (node (node (lf 56628540203047) (lf 125358553464916) (lf 56628540203047) (lf 56628540203047)) (lf 123709085556881) (lf 132507057627309) (lf 3342663)) (node (lf 132504104607919) (lf 16711950553) (lf 811091) (lf 3441009))) (node (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 140200686117051) (lf 106390194929471084095537232) (lf 16980599005)) (node (node (lf 6375858207) (lf 14228676692) (lf 6375858207) (lf 6375858207)) (lf 12175328519692063703106) (lf 132506789404901) (lf 3293455)) (node (node (lf 1450121) (lf 136354475212896) (lf 1450121) (lf 1450121)) (lf 14430134419) (lf 132507192090855) (lf 3195219)) (node (lf 3959840803) (lf 9224371956933029675162) (lf 8389599349) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (lf 100617260679318) (lf 139103053766869) (lf 8121147447)) (node (node (lf 14228357266) (lf 13893025846) (lf 14228357266) (lf 14228357266)) (lf 11806492703664705503264) (lf 7181475939) (lf 1148555359906676926)) (node (node (lf 12953329823) (lf 14362001480) (lf 12953329823) (lf 12953329823)) (lf 14832771277) (lf 9224444023324234498218) (lf 3309863)) (node (lf 15906218125) (lf 103367511432038939215052822) (lf 111225898279995991998988336) (lf 3408225))) (node (node (node (lf 1187977) (lf 15033171975) (lf 1187977) (lf 1187977)) (lf 16980074669) (lf 1826911) (lf 136905574121688)) (node (node (lf 14563942551) (lf 116560715481146) (lf 14563942551) (lf 14563942551)) (lf 55531042054213) (lf 15906676963) (lf 70926889394241)) (node (node (lf 1400995) (lf 15435874383) (lf 1400995) (lf 1400995)) (lf 53331750395977) (lf 59930162339885) (lf 3506491)) (node (lf 16040583343) (lf 66526963769429) (lf 974965) (lf 3457383))) (node (node (node (lf 1695903) (lf 10469572636) (lf 1695903) (lf 1695903)) (lf 34638576148527) (lf 123710025162911) (lf 17114816747)) (node (node (lf 1279072873855819802) (lf 123158187999296) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 3490053)) (node (node (lf 12282355879) (lf 138552693194836) (lf 12282355879) (lf 12282355879)) (lf 1080978823360118928) (lf 9298226494919463764140) (lf 3457353)) (node (lf 132504104607917) (lf 6241869907) (lf 2056437) (lf 3539313))) (node (node (node (lf 7674638256168252833928) (lf 13892943916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200686117039) (lf 106390194929471083827036192) (lf 1139548161054703836)) (node (node (lf 10671579287) (lf 15033983072) (lf 10671579287) (lf 10671579287)) (lf 1925325) (lf 16175145191) (lf 3211543)) (node (node (lf 127555161342088) (lf 131956697071716) (lf 127555161342088) (lf 127555161342088)) (lf 102762974726248130400632900) (lf 132507192058031) (lf 3391829)) (node (lf 12282388627) (lf 53332555816989) (lf 8389566565) (lf 3219847)))) (node (node (node (node (lf 1170973287317045253) (lf 12483354682) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 991287) (lf 123709890928797) (lf 7986798679)) (node (node (lf 12282159251) (lf 125356540198966) (lf 12282159251) (lf 12282159251)) (lf 565315) (lf 106993846205060452603936802) (lf 70927023841345)) (node (node (lf 12953329821) (lf 16107044936) (lf 12953329821) (lf 12953329821)) (lf 13758931085) (lf 62129722712109) (lf 3359023)) (node (lf 7449468971) (lf 999917878962176150) (lf 132507192107217) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 15435874311) (lf 42334217805837) (lf 42334217805837)) (lf 16980123805) (lf 69825498701911) (lf 8523849851)) (node (node (lf 14563942537) (lf 126456320278586) (lf 14563942537) (lf 14563942537)) (lf 46734412128261) (lf 61029942616163) (lf 70926084087873)) (node (node (lf 12013887651) (lf 16643981391) (lf 12013887651) (lf 12013887651)) (lf 62128917192777) (lf 132507057873069) (lf 3350935)) (node (lf 62126769446957) (lf 136903762043093) (lf 958515) (lf 3162479))) (node (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 69823216705567) (lf 8265145767599913156766) (lf 70926889607261)) (node (node (lf 1810589) (lf 136352327729216) (lf 1810589) (lf 1810589)) (lf 44535120453701) (lf 57731273498697) (lf 3178761)) (node (node (lf 127005875364007) (lf 126458199326806) (lf 127005875364007) (lf 127005875364007)) (lf 5704933395) (lf 69826572574823) (lf 3244363)) (node (lf 132504104607889) (lf 6107586587) (lf 2056419) (lf 3473779))) (node (node (node (lf 5570256915) (lf 125355869110316) (lf 5570256915) (lf 5570256915)) (lf 140200551866551) (lf 123710025212065) (lf 115457138711704186634747998)) (node (node (lf 14966579351) (lf 15436636262) (lf 14966579351) (lf 14966579351)) (lf 1925315) (lf 16712016101) (lf 3195163)) (node (node (lf 58827831894059) (lf 131956831289446) (lf 58827831894059) (lf 58827831894059)) (lf 12544308438262509879364) (lf 8855513644349823500462) (lf 3539285)) (node (lf 20670480434) (lf 68725987057749) (lf 958565) (lf 3441021)))) (node (node (node (node (lf 581639) (lf 589831) (lf 581639) (lf 581639)) (lf 11585104751532957909034) (lf 139103053717709) (lf 8121147497)) (node (node (lf 14429905047) (lf 138550679928886) (lf 14429905047) (lf 14429905047)) (lf 1614019) (lf 15504007331) (lf 70927023743073)) (node (node (lf 12953329809) (lf 14227767375) (lf 12953329809) (lf 12953329809)) (lf 647239) (lf 68727060930661) (lf 3375413)) (node (lf 91277957943850287122169894) (lf 1777753) (lf 132507057856689) (lf 3391845))) (node (node (node (lf 647215) (lf 16643981319) (lf 647215) (lf 647215)) (lf 138551351525532) (lf 69825364418591) (lf 8523833451)) (node (node (lf 32437539397651) (lf 139650460008506) (lf 32437539397651) (lf 32437539397651)) (lf 97926681115943859833552900) (lf 108203214782563847118569510) (lf 3252619)) (node (node (lf 1876141) (lf 17046683727) (lf 1876141) (lf 1876141)) (lf 101553310987325458780586000) (lf 132507057823949) (lf 3178821)) (node (lf 11216124835161333678096) (lf 16711885015) (lf 974899) (lf 3309935))) (node (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (lf 96114251527134608588390430) (lf 70925010329693) (lf 14020102025499227553884)) (node (node (lf 4228112411) (lf 1597512) (lf 4228112411) (lf 4228112411)) (lf 99135754527523827993837576) (lf 66528037642341) (lf 3162383)) (node (node (lf 1908903) (lf 139652339056726) (lf 1908903) (lf 1908903)) (lf 14430150867) (lf 69826438291503) (lf 3457357)) (node (lf 483379) (lf 14967070931) (lf 1859763) (lf 3375481))) (node (node (node (lf 1466515) (lf 138550008840236) (lf 1466515) (lf 1466515)) (lf 140200551833759) (lf 1013431976714764496) (lf 115457138711701987074490430)) (node (node (lf 53328528793629) (lf 16644595832) (lf 53328528793629) (lf 53328528793629)) (lf 5436448837) (lf 7449976939) (lf 3440927)) (node (node (lf 59926672416811) (lf 136355548954736) (lf 59926672416811) (lf 59926672416811)) (lf 14832836821) (lf 70926084202605) (lf 3473751)) (node (lf 3691307031) (lf 68725987057693) (lf 16712114389) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9a518c48d09491b36323864d117e173c0ef85f90d9a261c48e862b09ee25d415786fd09e225f427b8975091a134425447d1891a0d4c30b837514621f443b64b15855e2bfa589c3f9150e0dca3e8c8010fa12c4604f8398961f0abc27084ac961b0fe4584c3ad16112c2e2178468947b0abc51e4b09855e0dc2583c24504152c161df862c9607173c580c3c70c592bf6305897c95f7027c10646cd8c8e1b344af89b78c8e250442289070c96176c2ec82170436228446d809f14a2083c106815304d6014c08f802f01720ef422c82d307391b36323864d117e241c4a08aa10bf2077c4db85110a8615244c1897509be07dc39286cd0f462bec25649b78c8e26dc57e897495f3074c2d649b78c8e241c10b88a106a60e942fc884515f20a9c4db837495fb191c32688bf03be0d4c1d285f915fa2bfe543837495fb191c57dc2af12392be62ed85d70b9e12cc09d815f041e025c00847218e421f824dbc5ed0c9a191c55688be8eb3052c10546c185ce1b043ac47238c02175c24d89b70cdd1b2639187250d921b343fb87a30cc2170425349e58222279257bc9f9041d2bd604f820e95e713442564af18bde1e7c3f98a69894e170432d40ef8bde29a2065c5e3044a0d8407780ca95df17f4279862a95db20043bc4aeb823e074414a47358dca1ef439a4ae989be147c31289a10cb52b9e04e839695cb191c24c85730a721324344850f029a0544133813f02f12b8e2b3849d098d2b8604d805295bf048c2444add86c20e0a56dc1c500a52b66299849b09652b5e0a984ca95ab15b40a984c895a7075c0e3805295a30d2424347538b860dca35cc6b90ea60b9a567c5e913692b3619e8592959718dc32d4ac983be2b1e0fb89d30cb5140e27f850309492b161a9838a95870b7c02d82dc8cff172c1ba467d8cfe16e433e4ac18c86087a55fc5bf0b8a19ea368c3f70da12af60d681a302dd1b462f986d103ee17142e5865d06ee29963fb87758fca1dc2368c7230e4e1b2436887f70eea299251cc09714712aee2e2865c9573047414a4ab7835605ba55ac5570b112ace523859295631d5417346fb8da21bea557c6c70ede0dd213dc1df03ed09e613c827b00a52ab60ef8a86955727c40fb4aa9889a1a2a362c0871471099637a82e70d8a1d6a131c26304c92a9e21b867a954b09dc1064aa3848a0a3a550c6490c960bea54fc67b153b28143f84a9b84de09c40294a99891a12a254bc12d02dd2a5635583f708e1287e50f87a8952709841064a918296083a547c14f00a52a360e2816e951717e42f9894e9513023442f4a8793d607da542c5f912992a0e24c84b2950314442d34a7f8a220fa43374a7d84fe083253dc315062619ba53cc57100a529de1e3863294eb191c3374a738bfe18ba538c5fd0c5d29be2fb85f9128d29b636387e10c4929ae329822494d318dc296865a94cf18f432e4a6586ee170c32e4a638f961fe2530c14b03da083a52fc48d09aa12a252ec123078e02e252dc4a90dfb1bf43d14a5984da1a2252bc7750c4a1b443f4426584ca014a319c5fb0c6529561b98a538f461f2c3b94a51829e09a41084a4f829607b41044a4d8f1e077c390c6c70e4207da525c1c3029e05ba37ec1f70d9a1c92369c6d30df91c463e58710933f267c3cf4a498386014a523c7c5148b1fd43cf4a4382de04b40a04a418d921e4251fc3a5147b0d4c1ba4a3b880a198251cc139002128de301864713610de61fc83af06f11bde3f786f6942328443b74a35946a07240e688d4946b21a40e9887a946726e43f048e791ce0042518c3530bea1732517c8291242014a3d0c7e50f41229e4538817002128b6468812312c128ae0e985a49453074c0b74a2783a616aa386c7bd0e1918a62748628944b19dc511ca050f1928861db862c943f20043e14a1d84a619ea50dc04105ce1b843f78754943313a431547958f2e1e5250bc3c50c5d28562358a138fe628463fa878e941f0d7c1cc4a0d939e1f12505ca050f851eb63f287ac9413025c1064a0787f2040c2354a0590021ffa501c7ad14031f9440249ff8fca1f8a4fec49909d613224fdc4bb138e1f7a4fcc13103de00424fbc38b13eb20144f9c7e50ef927c6369872893df0d7c1ca49ed8b9a19743e888010fe127ae4e8872693d3086c46249e7880a19724f2c12100a5278e2fe862a935b09b44d649e18fa217324efc1d3021e0a523a3c74713bb010436286e893b70ffc23549d98226049402949ad84e2074c029802f1359275e0ea802f02dd27561df890e93a726ac3fb49d18da21dd24e7c7f50fe527361e285ff0c59272e1a4848493931e744e3c8010f51271600280410d761fbc37049c389f218aa35fc0050d7b1afc35e49c18f961e8a39dc6d30e7526fe207841f05f526f610b888a937709b413b823a93731fd43b749b78816106417d49b5891a129a4d9c00505ce1af43ee87569363105433749af85f210aa4d6c16f025a05624d5c6c90e4526a631e865a934f0d240ea85aa934b1f844d1c6c70f3e129a4d0c7f3133f1fd43f0499d8fea1c824cdc6df0fda1c6a4ccc64f0ca20bea4cbc4ef02a605ba4cac8a9116a22bc157836e85ef0bdc008437186e216d41bc4993828e156425d499186660ff4238498f87de10c4235498d931a0ea41d9890e931b254c1d589109317262c4b684d912dd262e26f84d512ed) (ReplayFast.packedGroup 6 0x2f6e5ec891d042e22841d883e90be6074c5ed8bdd132e25f426e876f8c4a1f8c3f087e50fea1fdc3b78bdf8ea619725eec845120e250401789f9179e2a3a536ca6d0fe52a3e106820b01362a3a5edc845120e183419f8af712bd2f660be86a70d2225ac32a8941108a048c0e9829501ae0904131834917af2ec418d803a97ab074c091826104d209ac120805301b20d245d84ba3829e082a5d0c26104812d0e08b812308511de62f986370dd32d0c32e42e5885a0fa42f982e5130618dc348865d0fe21fcc40087f50ef21ffc3f086e9122d1d961a983728dd318241d88625042e134426e84e3113625dc4b78153174212643b242e5885a0fa42f986a50a4e198c3f887f310021fd43ff87c50fc21ba419f8afd0c4a0e941724afd89b2139448a42e58a4e1a941d883af123a207c48482e512291ba63748afd0762208446f890f15ee26f257ec5f30d4a149c33187f70fca1dc43f987f50fc22e8c31284d10be61a9429386630fe61fd43f087f110021ffc312821709be1394489891d1042222c46f84990c6e054c3c5cb910ecb132412285510cf11ba62f986a50a4e198c3f987f50fc20e1430683a50c4a2dec10b84d109ca244c48588211116237c24c815305a2132a1edc3db07b20e52172c63705c90cfe3048afc85cb18242ab84d90cee19e42c4858b01ce01840d980410dd21cdc3c5876508820b9419f4bd386a60e941b94bd181ae023a5e7c26b04d2014a5e6c47508a22b4c2d44bcb8bb21a1a5e4c8830452211a5e3c32b06521a325dbc0d7172b01ec047442d885a17cc5db8b94977711dc2288295149307445244bb79776048c1368aeb052a074c0e18bc508ea11cc5db4bc58d1a1a2c19585db0a16082c0a9857697772eec306860b119a234c1de844d013e054c1cb85e1041d2eee5d9881b119205f41f48bbb178a11dc0908bc6978b230c464881b178a0fa45e0847b08e62f1c0ea8bb106362664343856905f6103401d4bc797861a3434585710bb6014c04d820c978b00bc4fc8bc3173708345cd820a978709f413f80529783206c46488c30172024404f809b119a0d4c1b9876d10021de41c5842f090e0d241a28053133209f43454bbb91aa1a9429386630fe61fd43f0862509ca23125d9c3b111892ebe40d88c30c1a182c4668af711a52e565d98baf16fa05f432a8bb9172a2baa5dcc30f069f0c941a74baf976610b40be8b7d02462ebc0e881c3176e11cc5dc8bbb177b085c4474bbb82fa195454d868d1776106c2068bbd0aee142c3454bbf95da1f7a5dec68d0ae60bec10b888897770904329868a9773085c4094bb7890e0ca422880530046008405c4baf8caa2eba5dac9a114cd2ece216817d0caa2df40e98baf82462eba5d8c02f00dd2ebe14a8b9584ce2e524d7c2ef135d2eb619583250b552eae0e9826705292b262f98ac88c3f16ec30f84a69753137c25385bb0c492e9e3f187e10fca1fd43fb876f174b19742e1836e974716f41b94ba182a6082c10885df0122027c2658959058e2e7e1a9838c973b14b4293896e96ab2de432e46c98d922d525cdc097025a0042212c2f908492e6619b8592972f05442ba84c8885b19541b680d7085310b41768428972b035c1204b5596aa07da5c9c09f16b92e460a989f904152bde04f815315ed2e3e24c8b72971b074c14a4b8b902e014a5c4c499093615ea5c3c5d102a215bc2644ad78ba22b5a5c2c35908620e225c1c6370d2a19ea5c0c60d0d4e18923cfc7e30fc21f943fa87f70f3e29a23a0c7dd0e812dfe3f2877116952df610b888496f7183426f8624959318f45644b7993a607da5bbc7e30fca1f1a5bac09107191b663ee86d896e715b42634b7189b60b24520c2dd07122bb43a4477d94821df25b7c5430cdd2db61cc839b06ca11625b5c97d0c3222825b4c95f0c3622825b3c9c70fe12d9627c863096c718f45b0c3ff0cb91d6e3ad82e696bf0d4c5a54abb8b6e2aea578c7f515e12d764fc820c96b7103c1f34b5996962d5e532865c96ab17bc2e285c916a719845a8c7a3094d2d3e1a983a3055e0dd452984a4969b124c24a89b2969717c41fb83729693050c1074a31855e28c25a3c5cb06e52d162f88661168729941b94b41877618b259dc5cf13852ce632d8b35941a164a598c2c90979266e0de899b00812cb632d8a63894a1e8e53187a296570f043164aa18bde26fe28f865a936f2cd431246e18dc201023d4c6fd094d1b5618685ac8d8f191c4a08649120e1b344a889bf154227344c386c712ea0b04598821711411b1e323890712822a8436689511672236c11a8881123a27344c38649137e2cec4b583b3165617dc10b89b71142257c3068b31054e0c541868b2d0f3a1e7c36a86c70f521f8431286b11306074c2d485ad0aa213bc4be8b3f85922cf624684b8966317642e78b3107052cee0918b289673191c3668951139a2cde10d8986966b17b4599c1df0e412cc64228907011200442ed80ab15212cbe1228294965b12b452f852312fa260c2778af89657191c3668951120e250455084e316560b044ba4b2b8c8e241c4a08aa10bae173c26884e509c6260c4ba854309652c9e2ec85cf164d2ca62ec85cf07862c9e244830d07052c9639d828e9647054c1054b218c4a267c5674b1f94660dca58ec33708e12c6e2548a5306e92c66050820e962f183c45047578eae)) (q (ReplayFast.packedGroup 6 0xb122bcc32b0af1116e194845a88af0ca422b42d585420b52168c2a105a115ee195857a85a70a84169442b8bfa28620c7c32d0b2100e601c823f0e6a1f8c0c78621076217cc4de884f080a0e941d8839f0e022c7c48e86370cba1fc440087ff0856237c5c9890e8ee32e5405c442b848a2fa42178481064a10aa35ec557091a12ea0c7c18f080a1af458f85f30ee217cc60288be8d7b085c2f98c06831f085c4248847031e17cc602418f8c7a21442f983f710ae2c7c4318609031e2174574813f10b1063e58f829504d62f3c0c7834905f21af258fc26d052928060178bce9333113424147e3844e00e2372c6e500811cd611980388e63194c347425d8e6a097235dc6bb00091cae3f18a010cf11b1639e8730830f20043954039830e00e22c1c5d7099110b6050820c80732df440d88c9047e10b436286a70d4a1a4446788d511b600e409089e5178615c44cc834517d900e634888db0d4a235435388cf10362324461858313320d142a38485091216a4228857100a62c7c01c806e963f02c45ae49998d22236c35288d50d4e233c46488c3181a266417d84490d15160e2c18bc28d8b10b445185f30d8a212c2028c048d8b206c46186c495ef17cc59949e18ffa1ca639e8729101f17cc13d4583808e01141a482831812272c224868517da0bea216cb7d10362324461823f03d610b435386a50d22233c46a88db04ee194c345868908a211242b4857105f627940298039068e122403780b1041910b65be81eb103623242f9842d0b0604844f28273151d160e116884b080a07ac46783af0b06029c10647f3974e18922c1c8cf01fa09140758277024e236c03586370c1219743f887f310021fd43ff878f0fc219e423886250aa2160c26885ab11a910b65be81eb103623242f9880f11aa08b44258405175e10b41068a8f0416027c0178153119a30544698353163e2e42216c8d504ee2ecc46d86370859203e5be81eb1036230c2f9822d17362ebc42584051036232413b827304ea236c0298637005e197460a89970fe6234c3fa88c50fc21d5626e86248df320044f046bd891212141de845a88ef030c00286bd0df10b9e17385610eaa1fbc3dc42e5940a1f7a11fc477047e035c32a824103d60b9423b823f10d22bdc5e0886910de203c0e88a8e978321bc40781d1179d2e861d28b9095ef035c1b6865516862e8414a4429885e0e5211fc47701ae10a411f40a381460832214c187085127e62ed868a87bb0f741ec868a935f2f14345814f0bb6082a214c65506da2d0c21482948857237c4878af7013e0b4c1cd442986da19545f9842b179e0984136865506da2d0c21589af085217cc0c787bd17d61fcc3fe87f50e7a1f8439489f90c1209ec45c88a90762300a4fcc7fd0e7a1ca413d88be8f7b1a943488982831f00bc134826d0692265c5d8857b031e16a211fc7bd08ee035c11f881b118619541b6842b039627e25dac5710b511ef623b80d7047e206c461865506da10ac21487bd024227e23dec47701ae08fc40d88c30caa0db421587bd13f327e454747bd88ee19541b680d7085208fc21589af07d217cc01787bd181e30544518bc11769303e0f5881b11862e6a3dec02f182a0fa446d86370d2219743f987f50fc2303c3de88d4982b0e7c1d280b9013e2332607c02f008e2ebc4cb857b181d08fe11f81a101ae206c32a836d085611dc17285f3146a072c3528bc300a609d44518beb18271ff451cc73d0e5209ea11fc0d70caa28e411f4bc18caa0db406b842908ee2ecc0178baf07d217cc5e083bd119a0d4c55683729473091406b881b0caa0db4215842908ee0fa42f981eb04ee09cc13a88db00a618dc34886090cba1fc43f988010fea1ffc3f0867913ca1544304881b118600bc60788d50aae234c0a98a39041d303e1a48c0f00de06342d24c11813e0e6a5c5c8ad17152ed646a86a5176a1ef6352881b11862e443de4c0f89a22ecc3124c0d9192230c34888db133215a43444c0b93421962604cc0b17852f6e1368210885b2ba42164b918c16136431247bd9722234a23bc2e508ee2f6a0ebc1d7069216a223bc7bd06da195460486a50d222df4119842b042e204c44d88a108ee073c14a8a9b069206245d84c0b86922f92604c3e90be62df410b8227180f220c602c1df16f2299a601c4e50c4930061aa89b297ff10fc21e8a1a97fb0abc2524bfb8ada16925fcc46705ae0e22380c3b1075e2442083c041020e1b7c3f6870097ef15cc3444bf586520c942434bf3800e023a5f5c3e90be6299c5f5442b85d20bc421547bd85ca1ef45edc21710c91ef632a836d17b62df239ac73500811b963de86e4962f182458b4bf18c1a183c4494bef916622fc21b88b097db151c2d44beb8cba18dc45f4be98c6e19ea5f3c0cd08552f962b485370b5111de23b812513b22a6c2b8868c97b708cc2144bd58c6e19723c5c099072d10b609f88d085cb10b41728bd516fa10b41728bd507d2236c3c588c497b3027c1cb478b8d2217cc31b865d0fe61fd43f087f110021ffc304881b11860ec431284d109ba138c46988d102a612643c54bd597b22f545ed4be382ea087a5eac17d06da19540e98be307620ebc485882112222d0c14a8bd513792d1e5a381f697c717cc1f487718c6e19743fb87e50ee22d1c5bc4b558c6e2d525f0c5f303ed2f7619583270999) (ReplayFast.packedGroup 6 0x1024224848295c32f3c105820d02ae2b82611c51b184532461ac835b1365323e04f8a0e991b07b40f7829e991718dc6354c898cee321e5058588990b2b2c641ca0d0b1532062a884b898ff27043fc865a98fb184c21b867698f7196c63cca0d0b1131de31585d5041931d625285c706dd31ce2f8835507e231c662d865c944b28942334c6f92c62d044ab4c6d8e9e1dca635c5f10a3e0abc32d87f70f4212b2127c251049e1b2a634c23310e1316e3fb877506dd0d5e4938c5a83d307a41ab86ec98cf18f44f34c65832a0b9a631c48f094931862ae84b898bf171c25e46bf8ad2193c34344918eae124435f4c2f8ed209646178a1a98bb094c33c4c5b905e23b450d4c5984da083262bc31d0642119a62ac31d06461622629c3650bc531461228bcf0cf610bc4e545658f721592627c93d001e00343e94c4d885e19ea3f7c9210fdd312e300853d0cdd297e6238a5e989326b42a188d48a9715142a58c44988f14f42a48c45926a003c006801094bf25bc4968543001e297a621c60d1589096612d82590dc130d608084708feb30d40f288868e7f0fac23546b9863a0c8c2c842bd85460a942f140058eb61ae4002873f03ce1fd415e4c41860a1da21fac33307ea119a182c373060a0dd261fcc3b088130f614d829706e930ee1aa83cd06e5307e32180e5183d30e606d80dd0cf530de19183210ced30d614d829d0df130ce321843b183d30c63218255185f156c33c4c2d848e2f32615caab101530a62178c278aae184433b4c258a26308e24784a698430d541f58372983f095c33d4c1d9346200a60dca0b0b1526b646489ac98332abc3a54c1785be12a460aca450e95303e1578c0d8ee627042544c0993722c22603c643048e2a9a602c5090aed300e447800f001a1f225fcca470b152fb61fc837297d7190c5534bcd8c862e4a5e2c4c7099606b42bc4bc1891a1ea25ddc6fd161d2ece33b8baf93ea0e225d4c1a30aed2e9e19c832f14d52e6e5238b0e954f184c5534b938c22155c33c4b89891a12f25adc74d10092ba6300897095cb08dc42f4ab1846a21f2535c4330876286a52fc00d0f2d27161ab8372935b003c00687b6920f148c58745058a0a01043df856092070ccc50d48ff87360e5c013836506ce003c15148fb89da18aa47bca050cf123ce007800d114d23be007800d0f351fbe00787ee91d71e1c22048e7801e00343e548e382e227123a3c31f0e8e0b3a470c1b70b25237e1b387ca80c700cc19c8062918715cc2634889836a145450d484d8ae612742874825904a24a2414c90b076624a2412c3a91249208e0f5827714d520760f981f105e920360f081e30d7d200624786f88feb124437c47ef801a1f623f6c26f13591f963528ae88fbb13ac57247db8bce2d6a008c83d00211f5641887d48fa7210c3e947cb90821f2a3e4c8130f911ede40d87b68fb320a447347b5905a1ed23d7c8390f5d1e6e406879a8f2f20d43cb4789908a1e223c0c8210f011f5e3258a5e85f7209417d473790461cda150c02705410b5619382d485a30c9c16842d3864e0b4a3b5c8250ed50b3e18f82ce859b0c7c16642cb863e0b2a167c299059d0b3614c82cc85970a6416542fb903a0bea007c00f05f5003600682fa802323ec00847d591de00423e9c90300211f2e47f80108f93222400847b7918600423dac8eb00211ebe47b80108f372134008479791e600423c4c90700211e0646f80108ed7238c008473791c2004217ac2f500210a86150801085470a8c00842eb85d6004214fc29f00210a961528010800b1cdc00246f58e6e1bd236ec7370db901063c480408db71e2436d44978fba125a1aec7dd06b91c2e3ee870a8de31f7437847458fba1d12373c7ef0dcd1da63f78ab08d771fbc35d46cf8fda1b3a39ec7ed0f6d1c1e3f68706833f1cf40cf47158e7a1c5237fc7e50dfd1d363f2874c8ddb1fd437640798fea01e2031c79700c51b0e3cb86c28ecf1e5c3c047518f2e1d42371c7cb0dc5005e3e580168ebf1f2c3e4475d8f961eba3a7c7cb0e9d1b7e40086de8b9b1f5c2e647198fb2173238bc7db0b991bfe3ea85cc8ddb1f4c2e645078f6a141a24bc79b092d0d763b4835c8dd71dac1ae46e78ece0d72185c75d06151b8e3af830a833f1c640cf46df8e2e067a074c6ff01d101e6376807880c71bac03140418dce0102367c6df00811b2e3718040802f1b2c00b46c38d9e005a002c6c300092e1e1d38bf897030ca45dd4b7b8bd22ea25b8c32917992d7630b8b708fa317d43e84ae98bde2ba25a7c5f1174d0b9e19182e6969b0a745a64af38bea2d3a33fc5f715e5187e2f4861e8b6f16dc33f4b5b87522e02587c5f5161d2ca62098b28964f104c5934acf8bd22dea391c2a50e450de62f58378932718644c94a5f86c22d6a51fc5f314cd288626a8ace943317ac51f47ff8bd2297a0a4c01d0291025600d809486bb0a6c1ae4497853a125a2b1c3230ac50d0618e8340857b0a5c15e4561864615822b2c3230ac91116190844488830c8422044438642110a15fc297057d00b600c802c859f007c16742cd803e0b32165c01f05950d0e18e83428fc713bc5c3473586562e22398c2770e6118a62fe86288c4317fc51042c3853e0b0a1a6c32506990d2e192834a814b008c0524577865615da0acc02502b11166194845886d70a8c1b542c5853e))) (q (q (ReplayFast.packedGroup 6 0x13dc45a8d0d153234ac65a88ae932b11744ca88b709e232c445889e3116a34cc69b8a729963265445b8a5589e233524caccad14aa220c30c8b5d117a22d426b899519aa22c41d382c9197622bc1fb8cb11a0e1db40ff8aed173d33561df8630997717fc50b499589f222e45ae88bd132a335260ac4a51573305416e4a99995627344578d290bfa22d455c88b909f218c41df8cbb11621dcc69989c1153222da55cc9cd115e2d7445e88170a3e265445983c70c6213c469582d315712656270851f055e32ac1fb83ad0d5626546a0c6630b8e298a694c9cd115e32ac3158d4119c613dc3b988b7116a344e4e08a989a1b2d7445e84f909ee343445c4cb589f222e445f8d13196a188469488b0996b2d7445e8693196a18c2538c4f714e1344e45f8b5d117a0e7c1df83c7078a22cc68988ae9a8318ac27b8cbb0c59344e34a8d1299772d7445e83bf078e0f1445888b3197622ba69fc3ed1a7b18ec32e4d3b8f5634e64dc836e941b19645068ab49a6f22cc1d38b5d117a0d4c4ca88b91a6b13b43184d33916a205c1c282d116ba22f41cf83c7078a22cc457835307ee32c44ca876d11722814276862b0ba2131c5b98551117e18dc34a8c7c9a630ac41548b4c8efb1df42334d2f887210c450d4d078946123465884bd19cf1d743b94ccf938e32062178c8099770fdc6584a5594aa33522cdc26d15a6166c52c868d0bb603dc53e4a5594aa22d4656c5fd19592cd659a866294ab22a452a83bf199e22e45ae88bd0a3e205c45882d1197632e62788cb8932b0abc270851f09460db465583f70d5626543b9877513821fdc25285c10cb1333e52a839f06da2d7445e8cab102e0efc1e388a911620b44459835307ee2bbc45a89950ee6270454c88b709da32e656b862a95330abc26b8a9894ab18c42788b6514aa22e45ae88bd0d5a18b42fe88b50a3e22dc31884d11956205c45482d314621e843fb8d07159622cc45f8d2b1573327c4584a558c5a17544518a5511622ae445f826d15f52ae631685fd116a18c45ae88bd19562ae427688b90a3e1a4c65c8b5f8f421fdc5654ab994aa22c431685fd116a174c31884d116ba22f445b848d16ca22e428f84290f3a333a214ca05116e18445ae88bd0c6e1a4c2ab867719ce10a252aca55074622a252ac8a30c5a17f43188b5d117a22b440b8b5f116629541f48405109204742448d2f117216841a48bcf157134be5ae88bd06a618b42fe88b51956147c65c87a513a222a4696c2af06e9303e3498aca94ab0d4c31685fd116a18c45ae88bd1956303c45c851f14aa32e2695c4f1115232ee65d88b6981f22d42688cab181d2d7e45a84d116ba22f465583f716be22e4607c4ed116e22a4658848d181d2d7e5ae88bd116a147c5af8773138232e25afcb5d16be22f24dac4d3136934a62688b5d117a32ac27884f7116e2d9c45a4d2786b210f4309855705922eca692c24d1435222628a8d24836b06d44448a1b1a4b18e432d4d238ab6155450d4b5986a60fdc5ac4a15942a1972509ca130cb9348619b84db1569347e0a184be98db31b41714d1d99b61e3a68dc51f09c22ce268cc51f066e28c454a87950f492d9e28f8b3f16ce2b2a68bc4db059215646704b7f86a62dfa68ac4db05920b82689c8b106a622cc1fb8cab117e2fbc31b86130cba1fc43fb87fb15da1dd4688c795170e0dba687c6591426119a3bec77d07111bc63788094967b134c308855716791af626986bc967f184c2ab8b3e9347268c3e24d0d8a3e22d2685c42f13dd34261f4865c94e729cc4574c0b98161892683ccab0bfe22bc1fb866293f327e41064d0599520e3a38bcaab0e2d340e19b846e9a032e4c2e084b896db0e6c1cc8b6d0bc203e40514cff859212fa4fbc20b041e091404889f70cf933f616184b299e728441b74b4983b62d2231fc63f19e533ee1a9838899f30b7425c89c70e9133de1af838299eb155c5c9867d0c7e29aa679c641143533c62e384b899df12742f14ced841e33ae0f781ed054133a6320867699cf205c1694903867a240a5aec5fb16ba270c45c44ab8b8e12aa672c9c70971068e2d685a3034615ea66bc38b0b862a9a66ac9cd115d330626b848d19ad2d7665988b30bf632ac454833719c618ac31688b709a213dc1cf88b5139a0efc45788b1055e0b241a982dd16ba1d2c66a85fb19c615f465988b3085e10dc45f86c70d0e1a2c33785091981338e278862a99c3287c2c84cdf885e1a1a66ec5230b15336e4dc8372943f287c25c4cd984de15da66bc77b148a12a266ac3e913722652669c5510d0d334625c87b10f5a1d9c40283890b8631f2667ccab094d333611a8866956b1a7c55a4ccb87f233261a983730712331e4dc877a998b17ec3164cc389ee32ba65dc4d7197533060d78576997f129465eca5306dd32ee2468af299732c3c4544cb781da116a65ac4f9117132ce2fd8b0099630d4c1b68cab11520e8c4ca4caf8bf618aa656c4f70c5532ae65585ed117532ae65584f70bee22d2655c5e50c5532a63b387b0990332043434ca78932132a1eac3d5019d163e32f8a0d0b1d329637f87f6876f0edc4f74ca3835606b434441a58ba60e5209ac1a5026a05ea56dc1d515b532761dd8c9c99430eec64fc44d193b0e542e98b4099372fe42524a9383d62a4a64cc4f712e5325e1628382992b104c1a284889927) (ReplayFast.packedGroup 6 0x15b416883910d0d287e50f8588946317d45184d9b8dfa26d26ccc7f70f4235ca5d2c9b9139e2e926cbc3f70dd136560118025041d364e0a7827d041532a630b85c10b8612f463fcca90719317e28f8c7f1ae51d660f687588cc7317c1c6465f8cc616c432f4d79995e25a26b6cd790dd1265630885570a3e134c4ca858b048a1f0c10589c7028635b26c8c5fb1385363e308824b0abe19e26c6c71f03ed362e11884289a3b040c1fc8d1c932b18dc28f89949b130e841fb85f1086e18dc3fb8791100a1964233858118f9361e17c84268dd317c43744d85919a06dc4394d8391a606dc43c4d8191a206dc43b4b5f8be6147c5af8d729aff04fc4b04d7d8e52202a6bdc1ef0f6d35e62e58d618bf235840fb4d778b9607da6bac021004a05ba694c26f1a5135ce2f7851f136935c60ee81f69a3b34742354b598be22d6235ec6110d79319e2f88c6681db014c54d829501da1a2a6b7c9c71adb123426984ba9ad71a8c55341778eae05dc3654d6983da05541074d678be62de26b2c5e103da07bc1508b109ac72a745f448f78c6e18442ab8acb190a1fc414488f69ac31c9c4d589d10fee2f7a6afc96b12d21a4c4b2439399c61754278815315ae18c4013820f07260b426aec52715911d961fc87649aaf0ffc50a4b618c6e2d8258cc1ef163133ce24c813b0542132a477c85111dd33466798466999b18dc309851f09c22d742aa855b0bde196c68d87f106620cec5028bff0cf532ae2788ad70c5d325e1648613074e10dc66885c10b8e2eca629c6b10d3225aa5f7c35f076a180c20a8c96979724e429c854911cd2d4649c85430a6a239a53cc65118a52806193832906562f2c1ce41f5801e003417d81f50579205e19583290d0d187e31c85190cb512461ba85c7094908266a888a30922187c45e842911760824459869b0d8e1ac445c88bf03a610a445d88ad102e085c441826d163e296408f8a7893b70fbc219846a902b0cdc23344919aa2228c21488bb0922183c5f7888289233544451861f117a08244598a0107fa0fbc21488bb1956276c5a886250fd61f844f88a4503ee172425384a9199a205445288ab0a361d5c40682b31151123e24784909a9307440e18bcf00a634f604d821098a3027c1dc8a0e9403354445184291176085c4418bef1a9228025f7c4291176182c3068609116e22c445f815317b7027c5ed4a01841222cc21488bb042e220c4ed8cab0c4a1f7c3f587e1140a27c44dc8a0117de027c5278d5704192fbe21488bb041222cc4ed8cab0c4a1f7c50287eb13e21f844dc87e90f2a280430f88bd18a203f4235842f17de3426323868a98a310a445d8d511146082445989db195618943ef8a050fd627c43f089b91402291462881d3039222e443385231a0f129c2e481f698a3354414a88a2940335444518209116610a445d8217110632ac4568817048a2f3c136811f005e22fc5008bef15bb2afc0fb4a01813e02e41dc88a9161222ba4edc42915ba22ea30fc209116635444518429117632ac35383ff16a2276c0e9861e93b710a445d820911662d441ff86a71956276c30fc8b90a3e198c3fb87a113fe187c62849db9aa2228c21488bb041222cc5a883ff0d4e32ac50088b70c1622a41d986250fc21fa44e787950cba18d431b88bf042e220c58f826d01fa1a2c21789da94f3277c53c4c51885222ec3538cab0c4a2b761d988a894030ffc21488bb0d4e22b440b84ef15ba1fdc4ff87db042e22c4441809f02a6265c500821096a310a46a488ba95bb32ac331865d0a2218dc5fd88be8413354445184291176085c4418add117a341c6a482088fe72d440774209824634f41048c51085222ec58f88bf0c1232ac45487f3115e0eac458809f06be0e5c52880b9089e00bc5c54c51963e22fc31b84291176182465588ad102e1f9431288b90fbe1f8450289cf052a342462847f387621fca69ec429117632ac1cf83bd078622c445488af0c1a138c3f9c2af080a1fca56ecd51114610a445d8217110603342518add1a7a352627188a895bb048c456881704122c7c14a8bcf04d62b7269ec429117632ac1de83c3116222a445782af1a8a1ddc3b989f1138235240fb4add805e02e403d809f011e180c20a848909060d1c22d82c515b90826456881703a2070c5e780530136353c5278161114e01fc10443f387e634f26adc5c50cb535661f7843308cd355e0f788a69aab148c4334d538aea09bc3444d518852086c45d4d4f813602e24d8c6031361353622683949a9706540c884ba9a9317242544d4789ce350a6a2c2af1431350e24c8d378c0212ca66cc567093a13221eec3d907ba33643434d33802a0afa5c7c4e7171d34ae226868680b715b434380f90d11015e02d805708dd341e21488bb0d2222fc35488a30d4a22e435388b3115a205c6838d2b0ae227645c64d2b9a0e1a3468388ad102e114456981230529341e21488bb04da341a694c5710d1134361648c149a0f085c4414cb5939e26e41b785c30cc132c60e685a4993f18e428e865a965717fc595499589a6265264dc7850885306e1588374944719ec511846a96bb306c33c4a99900629142524a738a3e326a4cacb930aae306a214c8a916ba22f44ca88b3078e18c427c88b914e622c440b84f105a6327c45f86930c6e34346558d290cb6174c21487f094e7265445983c70c62)) (q (ReplayFast.packedGroup 6 0x396e11588ba9cb30f1c3344c9d864e0ca464e4e5386a610dc1648cc1071124d6048838e8a77394c49a84f90a7624d4192832b0b45395604b820e9ca7393c7294b4f87ee0abc5a74e538a7624d4192832b119239360e985a89c93027c1ce4d19873e19a25fac3270656175c2674bad877227ba500c22b1279205e193832906561824305860f0c1a2504498888f124a1a3440b8a010bae081c26749a5934a18923cfc79f0c4920961cf88250cd3048c5fa453b926a19a40e6853b127213e45d6453b926a19a4178853b1a3239245de8541125a144472689310bde394c72a865b1caf1fdc3d08a209c9324d433481cd064a0cac7244e558c6a18dc7214e5386520cac354869111922504136868c944f182c3078a269ca3086c46447558bce1d5410b8a279262054c44746698cd224d4192832b144e23240e98e4982be16aa513ce4f0cd224d427c815b175919a649a82f305d219a42a78e4911921ea610d8cad127119a649a82f105e6297c7288669115a3934498848d0a220c941958a2709a213e449c85e903be1ea2728c22b0cd319a446489c31c9f086c49c4e4d89de2f72725c215111d392627a81d31759391e08e84848eab242c41487549c7708c471d454d827604e42a64ab389c20cdc5594d858d42155c6c288751c8b06dc5fc4d858aae1a846c28bf91c8a21ca6c2c287036e3614722cc9710d537ae4b68deb12c1390e19583290d0e25025fcc52317f138ee7218e3b12f608b443f81f1050e085444f814b041609dc46c81b71c8e262435085571c8a2fe66e484d317f1391e2918e45827625ca721c22911b1390610a889e9c7f36dc6e780529c7b13c43184e3b829a127c27884cb1c73387c3184e37961e13843d087c7066e162271ac5f10bde251a715ce2b13061a5c46a4e338d2e2b2a718c725135627043fb8a689c5f08fc4654e2d82aa082a715c6ad0d26236a714c97112fe147c4c24e27940a389631b8aa69c47233c46a88c511b6325c4694e218a3e12b270fc3bf05a1109617784248b03190421986770b02119a5d7cbaf154d38761a883729c37176c6944e198b560c442d24e17934203ba70ac3f71c1d384e33d819d0ced1efe02087be9c230f1c3184c758a5a0abc63a4e0f8a5a274e31e85f3101e274c3304e0d8a6a300a705c021089a121c0338a9a9c1311343c5c3670f15381e202835307461ba26ddc44d077a120a6cfc5d30c5934662a38537189d32d61e38b6498db180c207866e836b1ab40da4c2f8c2a30ba5c3c5f119691d862f88d1887bb0eb463643418ca20f7217fc6530c9e194447942cd87ee17c434a86370cba1fc45028c7d07422bb41a98613086e0e243fb877506de1fec3ca8b87154e067456280e30646006c235846700be1b2c3a282cd05fe1b3c3b085570681001614b8004836b06ec0da4c2f986e30ba67ac69f19e91c5e2f8871693ef184c4fb4cb5875a32d2076c81701d923de34988f6978b17f45e24c758be231d268cc4db1a3135ae14b8dba98db13846364ba786422e9a6a3c6131ad512462fa84909a5f17dc6cf43dd85f20f72691c3231a45240e18e89029a3717bc68d4d27864234ba68bc6171a2d2ffe1908bfe990b1a4c6424bb38c262eca535c32114d533c630b8cf098bf17bc62f4ba58be22e925acc3a116b132463208d2685370a6c64840638202018a5afc69316bd2cfe2698b3e98e718ec639461f8bde187a518c4d71461301e3518c06985b1a846164c43874a310a3a3c01f0e8d152e29e8d468a7714ec2a54c478a72311a426c64f1099230e24e88c291e722b447948e79272239a16ac02705a90b4e01382d2917710a445d4e0587d20dba03dc07b0171344e15783a30bf20d4c1fb836f1a261dca701cb1b12e9380624685f506a60b241d182af097a339e673837496370e8c1a985f5091a135c1578b1a9bff1be43ce4d399a721d2a6fecb65130537ee28d85629bf31aac32f4df7866e136c16e4df5808a00bc05280b89be71024209800e9be317dc6f7c2b3095137b610a88da9bd7244c64b89549bd325341af895a9bcf123426b84a6991f0e7c1d383ad12b6323c4a64de589b60b24678caed138e33c41c640a1841a02843e54de382a6329a6f0cdd710f9377e0a587ca9bbb09840f5820a9bb7083c6ecc1ed1bb1321e643867c9bb307bc3e54ab1956226126ebc1390f95329e2758ca699e713ac6794dd58a4e25ca102c5e1040a0e726e9c5231b92291c55a4bc58932131c5e282ef0a1233f2168c02705a137465e780a300a5373e0f5814f04e6082a6e6c49f0549372e3d58a451ae537262fb85231369371e29187a89b8b08dc4234c9789b6155c34f8c969b872a745e644c9893e05342644b8989ae2e226e0caed071136fe1b380a107390ce619c846e83b7076c0fb4b3189ae12345984dbd83fe12f26ddc2ab056626ca6dcc2af0bea12a26b5c4371ad6170c1c44db7841e03d41054db58c6e1a5433b4db38b4a16ac188806b069936c60c5854e9b5f07ec25e4dad8ca609dc3444dab8d561ab44674719871a1d9c38c45078aa605d42834c6d855e0cdc6368b089b5308e44344d8785de361a6d3c5f704f536963b387a499bf154466f4d9b8bee077c2918d9a9b47008c012821098eb19843fb87750f4231d26d0c855046621ca6cfc4e1055e1dd43d08490996b0cdc1fb86ab0b1232d43e24d9d96e6) (q (ReplayFast.packedGroup 6 0x25b430c8896979f2ef45e74d49919a185c4694d3b90aa185c42d4d19922a185c4874d139116186c4874c9d912e186c4aa4c3592ee2ff630b895897eb258c30b895297bb255430b896c977b18645de4bcf9132186c4ab4bc79136186c4ac4bc3913618644bb4ae195c225725dec61711252db64a9861b11292b8630b897a809f013c71f4adb809e382a524c04f14912b4e0278df29537013c6a441f5809e07d2547c04f1ba1289e0278b6c8b37013c2cd4a17809e2b82500c04f15b50036027800c91ff013c47f400f809e003a4f2c04f179d27660278bc284f3013c13c4941809e2a6a49ec04f151d24e60278ad28e47013c3914931809e2792496c04f13b1098e02782628fdb013c3f64053809e014a494c5bd0b7224961fb8a649243221430c88d29217221430d88cc9193227c30d895c915b1ddc447c9f117c121be207841f11cd21461c18a7b058920a64e084a4902f1a546cb476b80ce01b40b7453b94e225b21f0c4f10c5d0cae1f085e28653192432588e6864f23646d4884a864b088445d430196ca260217fc46b060211ba179c09105d307ac10741a592f213e44bb404f809e069449c82ff0c2218544988e6d111d069640b804f834a24e429d804f09ca242a027c1a512720c9449085eb009e0ba449e853b12160ec4312869905e50c9619281a512720ca4492832718a22ef2194c1a5127214ec49486b1009e0ea448584e506550c96174893d034a24e429d832506521054242847f073e242c3b586990d6625044648293178d1dae0d289390a761394027832b8bda18920d2c1a5065624a4174893d05fe17ec29d832506520f1c53b8ce308fe242c27b893107d21054164892d12422cf415783a306a617d469d473189e2285a195c7310ed624c4736832a8ed7069473082fe8eab28c452385888e630bfc174893d0bf614ec67189310e62249464e8cad195e242c494892d09a20cdc11a8dd310dd1cc6174893d0bf6338c49882ff0a76396473189288cd313c4657432b911e0854464404f809e24e417f82e9127a17ec3ef89c70a76338c4988cad125a2cf448582c9034b069449242ff85d224f4179c9410c8e390a178c2c91bed013e0278e50840b07ac57d404f840a013c4a0826d1779014619e8c34809f081412287df140a14ec1938051009e0ca419586710d320bc449282f3115a0a145e68dbf1262054c72e84ce85e314ec34c8205048a1f7c50282f105fe223c13088ad179a24c45ee892d12161f844dc8d450cd2248217fc2e9127a19c41028051009e07e4115828485e314ec34c8205048a1f7c50282e9127a24a45f582f0840b08145de42f385d22802178c22b1159081629d82e9127a399c4a082f11262155c26c87df138e0bcc0a184bf05e224c410289250592242a102c3270652027c102820c85e71d6410581ef0ed50bc6193832b02a6082c2ef84ce85d30bc41748bfc85e31d544a08d1312720bcc46483290656289c305860f1262223c5fa82f085d30bfc17482f31c92232217fc7e1139e20a429d8d1312721a942f3863d0fca0bfc32d42e98fc2273c17489290eaa250429d8d1312721a942f38329065621445b188ad0e622ef25fec8290a76344c49c86a50bce2e44312893109be2f7449642e985d2248417988c90cd30f0c33448299a2624e4179882911910ba6689893905e6232417488299a3220a2174c75512820bcc46482e91c8e1fdc4ff853b1a2624e435285e717fa2e444984bfd8eaa250429d8d1312721a942f382f311920ba472387f70f4227fc5ee892d09be2ff4513862497bb0c9c1958bdc9c8f18f429d8d1312721a942f38c6710a2197417988c9064a0ca41f483f71c8e24a25fec53b1a2624e426f851f0bce0c9c19584cf09162ff44854e49845222b25eec49909d6131a412c1c900711d564128755124a344c49c82f3047e23245ee82cd12512f761928329024612123aac8251a2624e4304853b0d4a0bcc4648217111e39a404f8e49077a2a4c2f08929115a083c1fb8755134228fa412c9211a2624e45de8825124a0d7c72448259a2624e430486370a762094725893117ba1f944964bdd89d62f744478d13042e24e2412c3851a2624e417988251191392e485853b0aae344c49c84d90c1218dc35285e707560b245c887df138e28146f284bf172602440a18201048a08444474a0d866e136c1fb85f10c6e1aac5064d139c9624c417988c9139a32b472c81a5124224b448589291a262492730ce630a75392e193832b09e2131c2e88ce297bb054c5ee42f385e6392a727c2c907111ea631e8c5e85e70bcc45681df0c7a17cc29d86ad0436085449c888f1cc2249430b87a9125a147c246865b0fe21be41a989cd12410bce29d86ad05e625047378249111e07ac727893104360a2473889389cdf0bcc4a086370a761ab47378b931c9724c47258e4f9cda393a737c9410c6e17cc29d86ad1006273c32d821b0a3e39bc49c4e71932a39be656892c9cdb054c2788bdc85ff149c496813f10dd0bce194832b0e62392a178c26d0d1d0ba617982f105d223cc194832b05fe099c3474e6b8a4e196a724c32706523922734c32706523042733c3290656191c34742b7856e29aa732c2291175398e64b890a9cc30c9c19483bf1821397e1a984371a3929962f882af0a3e0dbc53286589cbb127c3b541a5864e0ca41df81a50c59) (ReplayFast.packedGroup 6 0x186c5e1889c978f16e42df85af158d2f0e136859b012e2e1a2c7c5510362163a5c3cdd91c5a1f2a5b5c9e116c52b8604482a094ab278463349e382c6261c30a889d0c26256c334c09f0b37376410641ad823e043c029416380d219a452a81ad02c62f3c1698ca082c70f1c31685d5024638441368b1f02c6082a0d6c0690cd229544e685bb0b5e06b41cf83bf179e2fd47058d1904da166c2688b6b15c20fdc4f18669139a382c1fb85bd0b722bbc61a8b6d8d561ba25b5c1ad0cd20efc5fa8a55139a382c5e7826d0b36134468c85bb0b5e34ec65689e397ba0abc76c459b877e34645e789e3195e31dc5ee8ae1004602bc04d8929052a24e461a41ad8cd229544e68cc50c5a18c42ea85cf0bfa06b46cb8dd11c8637cc724892909f22f0a0d6c26d1b2a083452c820b0d16027c04d81ad08ae014c17c811f0aee166c14a4a559c962dac1df8eb90c5919a652a866892531aac494466989e219a476e89cd085618ac3188e110ba2387c73384c70aa23b7c5e388c9193a344c73184e10a3e0abc5c38b6c9dbf18c413680ab18ed3b7652a839316d13b6e70f8cb89db312a45298ebe9daf027c54943918d0e0e442634cb189de32c276ac87d0a8e14dc4734ecf8a7e3aee29988e69d5b1944229868686cb191c1af886f10a101a61b280691d1b22745abc21511ad248609d87ca92172a244a6436580d23ab41b28921179e0efc5388d970c4233146e88df305a639246508b571c850d9603484f106ca3354485436589e201a47568cd506c926fe1df8a7086cb13c465788c91976344c7318ce3195a18c42e88c9d078e399c5ab8365137d04de09b850e9c9339244454e7f801a003c3cb484d826e2132596c647089a3a7c20584190ae607d21b2c61b12a50456323868880d33ab459688d71cfe027c6ed8e7f1d76027c42085bd0b72053c0a581151d1a01a4017898501723aac090885f12ce0ffc357891905a6314464786e9129904560a58e7f073e0ee41de894d12ce16f42df85af1d562c4c42f4069829e39fc04f88411d1a00bc05c80690242259a034c8411cfe053c746809f005e02e408a885f00d201ac75d85bd0b5e24641698c51191e2c441cd894d0bc20d94217820d1a3a1a1435b897f1d632d442d44e8d813e3b2402985e11d1939fe42085b90b7e16bc40e8e7f130a3ac404d80971d9e00bc6eb8ed110fa25fc3568527158d3b4e2918af29cff39fc0558eb09da328044cb4eb1903a3a660a98dda9cff20740a985bb0b7e16bc6ed80971bae24641688ca71cfe25c474c8eb1129a0abc52d4eb18c8e180c43788510bc23ac41054ecf82a63b2402985df0aea3a72766c5a31d9701b42d24eb1811a26ea6cfc08d129935260aa84ca965b3ab459683bf1d62367a596c5bb0b7216bc1c98d491d960f1c65a8a71198a18c44e68c3517ba2b842688e0b1a321ab428f82af16593b2e1c98d4917ea32b44e68bdd1c163b0468c8b5715c232bc26882af16ae2b842fd8ecb0b7e16bc0fb4ecb8b7a16ec2d787270e4a27444e0836f1c7e12925abc5b90b5e1abc1fb8b571d7d3b266ca89d912793b1e28f8af29b3f0efc6cf8b109d8b011c0934ec3877e3312494c3ad12513b0676083a1075a243a760c943074e2432641cc830cb53ab67568ec1130e185444e4ec196d629545b449bf8b7616bc44b8891113e222c4df889a9d7f16f42d782af075a0dba5b5cb6b0c22185444c4ebd811a211a5b4cb690c2a184c4494ead9d5a261c308861312f2256c75dc1531d67027c6ed4ead9d5a0f1c7598eb516023ae62e98eb785a62c4275ac15307c2175457a4eb3878e392c655c2d1195526fe28f89be9d5b3ab41df809f144e3ac63188eaf89e20b4a02cc05914d53ab61c98e4a9d57021c3e54ea98c92192c1604ea787ee25341ff8a889d4b021c3db4a639a5e1fda4dfc2af09c2298c4df4e4b9c96184430989569d47114c34540a19bb20282750c9410d193a7e32386868b0715b427785829d3b0b4426740c98812032274dc4ef0ada1332695c6ad12fd160e2c18d2a9d33134427084cd0ada25fa73fc573093a133a6e2cdc5113d207640e860b0c1a255a40ec95b0c2e25e23eec5df02a633ac265408386be12643028e99113e204c32382370fba39fc2f18c0308a61f5c40e80829d33054c1368e8f04153a5e3558ac881071a2c07880829d2b126474785e29d27107c7434e919d2225bc2718916842709dc0f582129d23139426f89129d1f054c6758ca69d1b11541cb4ad3829e014a064c413076a2b4c00682a113dd020e04180c89cfb180420c8e7c9d17003400787b49d1310541af83b50bc6323467b4e87801a003c3ea4e8587d2274a741c36705450b0616082fb001a003c14f4e81801a003c3d74e7f8c0a107c73ec54914e939ee0f6878895cb2b944c24e798ada34aa73bc15505792a960f58aa49ce7194c7394e75801e1e02739c1eb0bc5312646a8535189139c60f68e6f83de1f526a6c3bb1a9939b62b88052937f16e42d786ad137d39a65ac89549ccf13b41688b729cc7250c30d88909cc31aac62f4d3b87f208dc69d4b1d8d6e2c7271fc3e91c7d397609f88789c97392c4be4e598286394612282109c97185c4af4e498c322452723c08307cd390e4b18619112938fe2888a749c17252430b89429be725ec30c889e9ba3224430c89489b53227c11a88649b2f))))) (q (q (q (ReplayFast.packedGroup 6 0x340c3c68aed140a301c45d81eb05d2082c048824519ad2bfe0a984ef0996177c1078db701623b42573cedb02a63acc1e44ae18eea1e4458e48158d3e205256dc6371c0d16f608185bc95171a8c545895d129e397c4304ac78d46243c72f884e95231a8c4aa8e5f10b1295621b85838bf2160a50ace1305ce19da4f1c353100620244dc87671a21269e2748bc4925317ec47d484d810e1f4a3e4c0870f6916fe04387d88b7b18dc1ff85f3142916ee4a68a850b070d4c68e44c38c9233ba19fc49f1a9101964a886131285016e032861d00b62074305860f1132027c19f84c304da08340f781ed0f5d130e032805b0c1604f610d88d28107027c628808919d62a443d7405b80ca183c09e805b01062fc4409844d077a38242c184c3050e048c4cc8487061e0d3c57582670b76224411f889f0cd62cb22ddc0d7082a09042d7c1390f91160e1de844d0ada13bc73c8583134e1a342ec81ab15ce014a02dc13d00ca183c0418bf1098616ec02d889b0ada074c2778bfb1c3216ac7568c03069a019c29b8a4280b701943078083111616ec44b88950766016c44f86a70b7216bc28f865b0fee1e844ff8b7a8b770194307808300b6227c44a888b07661a9c2dd8bdd112116ee032860f010602242cdc13b0f91130e032860f0106127610d88848107020c09e815317b6213216fc2df158600b2041c13d00ca18342cd826d0985016e032860f125204f45f8888b112a016c44d84e50caa16ec2df85af093a221411a823710ca211c0418dc7112d020e032860f027a2fc444583b30b7a16fc2d780831626224202dc8130c8e15b4277805b140238647568e0d0b4924a609e8647109a09b46a98da3035a205c14a484d8b36027c0a98b19041e07b424e87b68b37019430684c584362332261c0690eb2025c3da449d843601921a1c2dd15860d0a1b2c44d1d3e15cc226839b004e24c46dd841911fd04f603286090c1a257c58b809f0279058e5708c50827b054c58c8e7b041d02760a98ced194d01a60a9821080cb01a40b1884100ca20744bc86110c32261c44e826d013e083410885db0d16328c22a8aeb00a501960b1884100d20d944c28065130e027408f81170246043c0d6894110be259c2ba8d53093a1a34329865111ce22ec09e897f127213bc70c413d885e0ffc07e85af0d562d8c3fd879508da0cdc48c409d82c601944c38365130a210403485b90b5e166c04e8971027a0ee41de8919129a259c1fb89291d7e25fc3ba856d0fee130c33082910a2213bc5fd413d8b36058c0328987108201a409e897f0ada130c4a08291005e13bc05c8a9701321f2a261c9e3052904f60b1809d12e2166c032898706ca2614034851f027a099c45d84c312ce3a144cc44c382c60d944c2809d12e2147c2dc85bf0b5e1aac563413d8b36058c0328987093a130c473813d12ce11344cc830f090d04f60b1813d129a02744b88365130a24a448c413d82c601944c3849d0b36130c4738365130a02744b8851f178e1aac4b38b29155102762cd816300ca261c1b2898500d216f42dc809d04e213144bf813d073e0ee41de894d12ce0fdc5b644c5908224e4262413d82c601944c3859b027a253452a8099109a259c5e88998909b058c48c8365109a261252ac16300ca261c2cd8069013a24641b2898501722b6c4b3884d875a213209ec06902c601944c3859b013a099c1b28a550172026404687cb027a090252ac163108201a40328987193a02762cd816300ca261c4208069052a02744bf856d13c724e422a868c813b166c0b18365130a02741cf83b9077a25344b3884d8d562f7204ec16300ca261c2cd8069052a2104426809d1491213614a8499017213ac5248b9708aa2f0c2ec8396902f054c54d459b80d2058c0328bcf130d13162b684e71d5a169470c8eba89871944751449d8c9e2fda1c8c527166901960b18365130a16f42dc861312b601941cf83b9077a253440b896680cb058c1b2898500d2185444e861312b63b5c45d809f186a21042cd80b913ca01940338dd9041e05543e5808906ce021c4a68b1110be131426185ab12fe1a4c52a436582c6210403489e30c8e354c0d6839112e22c5444e861b06ca12741cf8919055e16f42df85af15fd1276034816313c621043238d53035a0e4458a889d0c360d941b6895b093a25044268099046e023a426c02f017112760b18b15113a186c4ad80691082278c3238d53035a344a1b2c95b0c8e21044a68de90c060ee41b2849d0bc60ee430186470112214417b866d1099237e523858c8723237c0b1884113c601a43238d53162a227430d895b07220274017805291bf058c58a889d0c36256c1c88099013a210403484eb14922a5c3e54391962a058c4f1889d0c36256c24c80690c8e21046508d1904e22504275802f14920e440b78a970d0a131446f839c9a33058c44e861b12b6191c42080691a270a5434584551491328658a816313c6227430d895b00d2191c6a9884101722f0c64ec02f12812f0e14a868b00ca11540294b1580d2278c0b18bc293c7058c2de85bf0b5e261c309895b13c625c464e839f0772253458a8918993b01a40b18615113a184c4ad809f186a21042cd80b9005e279261ac841023e27942cd49e380d2058c4c38615113a21044f189e509d600bc5fac153153605ba5eec3f70b7a16e43744bcf92b6) (ReplayFast.packedGroup 6 0x253466b88ba9b2f086c4ad4d7b992e1e024edc49b0a1d24d6576893513b535e61698e23155e23326abc3510711341659883a7059234126a4c85b10ba325c4274d259636246a68ccc97128534462fc8948955f027c5134a5790e621ac64b887a87cb0f941b5473f8c9a180c2f145bb8b76217a082c4330e7d031652b810512d6236c4be8aaf12be344446d80cf123a0b241e28951073e07e406288630156021c5308788819f1adc35789831b222622062c5f906a6040c1fc8bdb06e610c421c876d0eee1dd457686d30fee1e445cf80cf163a01cc4c1809509f232bc37789890dee28fc0624d1394da1972688c105174f2cdc46d4aaf877e2cda082c105174e295c4b188cf1a2629841df8953078a2514488839f0bf20ce4557885715b635e2673c353055e339c59f4adb8d2e2b6a557c35309ee34444b08aaf0f55344e1df895312220b241e28945106220bc476839f0122025c04d80b1173e1dfc4f9875d0ebe20146888d13036228044b284db0d42155c25c85910b82124c19d83311b1e2ffc6134d13952e1f52688c4f709f2258459f89648b9b2cfc3ae85cc974f04141e283bf14ae0e7c0558a61174e234c46688c5119610dc2df82c91996212a5d3c3c5077e0e7c3518ba71292255c1a9843717b6216c630c0870f5d2e9e1e283bf073e2e9c21b85bf158e344c42985bd1a2116fe21b85bf010e1e042fc8c970592004466484f9195e0fdc4264ba7878a0efc30e839f17a220ac474890f0f92215468c8d1105b70fe408185f90d4618dc2de8bd50dd21fc43fb87fb0b8e271c50287750f2a363c1b88471174e0b6c16b8c60958f13dc27c8a6f1a4a10dc3518353158e2f6c64b885c9a330efc42a8103078a0e7c27b84f91a322a426a3c023040e05bc0d08a0100a6072c5c1813b0f69332e2fc8cca9a77053c0fc802f02ca014c6898275121a247c41388e510a606442144d25921a347664b894a9a330efc30e839f17a2243c42a895915c30fe45708b0c9a270b34688ccaf1515295635187b50fb229543cd4cef81d63b141414a9194de2a444a34cd7980e0b2440487671651310e64b801097db37ac4b74b8392aa36144ac4105820a2afe4678a238436259a35dc6bb0e1205224edca0513b50ce604387d4849b1e543f4410594ae041440d824d085e10dc466809f14c20b4c688424d820a235c34d85ed14ae234c1cf824d0122027c46683391189093608288d70d3617b452b88d3073e093446688c509ba0b2462186250fbe276e57689c70712170c2e3867b1cb212f2126c3b911961a6c2f68a5711a60e7c53088c509ba18943ef87e1140a26e412682451af60832126ca5705a60e7c677824d17da212a126ca611d49041652b839f0d46335c10d893711fa20fc4bc894d077224645e882c9086e288c048838f0ef62bb44f989cf0f1a201460388bb0496217c11889850c6e17cc5658bd5170636d46c7830907da0934082424b859210dc1c789f3100a2bb43c686a30206092c4ed8b6d05fe16c463e867b1b1e15746924a23929a0ee45e8843714ae25e448c82c9107e23f449b86a3073e02345ee8103098216c42da838917662bb44f9855d0abe1e3440289db16da0bfc692867a8323040c21b82c90d46190c1238c0703be288c4058809100e0ff41f7873b0d8a1d9c3ca875d051e08841c7838916da02f403985c70321130621b82c9157e202c40489f10ece35dc1c44191812a1bbc37987690dca15740c884c0957f2afc1228a4f177f02243e54abf886e0b243518abf1a8e2aae55587828497040c21b82c90d460e3c3c18aed0f1a276c5b682ff177e09341254bbf93e22b72125c24b143618fc2ae8c7c867313741648625177e0e3a082c55d1436041419c4c4389ba0b246214ad39b462b4c1084ced86da17ac5424cd786da0f2404f8a5705a60e7c66b8d130bc207ac1ce842f0436217c45d824719d9344e1b68a5719ae2fcc1e4809f05a60e7c106820f048a052c10d885f19da10bc688c39d1b7e0a8a677c3510b8631341ce4ced87f2040c3518a230b862f6a66bc36d0792027c0438cc19982086c6ec4cc1841e32f60a58ca784361f2a651c21b12f12fee2fa8bfa994338741ce4c9d891a0abc65e84a898872024402876713fe0e242da8624986b17d44b84bfb855e33025fbc63d16b116f635185bc955f0abc5574bdd90be0f144294bdb8bf234725e8c95b078a250a5e2c1031aad2cd621b8c4295cf19e433e8637086e257252bcae7073e054c59a88db119e17b434d8bc51096295c5e7c2f30fbe2f42179c8cd086e054c5768a05172e170c321838b05e6228a52bc5ed02a60e7c04f83b9041e232c4628e8f07f2234458484e314ad2f165738b35119e236c34d85ed02a60e7c5e788cd178a228c3218b97100a27fc5e8cbc70c492f1659a88db15ce17b45e7815303d6082c12288cd119e1a6c1cf8bc70c4a08c45e24bcf82a6027c58c8d690f6d2f1e46282d109c6329c4684bc591b2389c3ef4bc38fbe18925cbc43702a62a9c33b82450aa22dee10585df1d392db60808338966b086c5734b29886e33ea00dc01b003e2e7c4154aff83c60252189c31315fd2c5e04685be962b11641ce4b1383d60ba43268d951ced2bfe161854a93eb10dc5f589f515892b9e1cf81531db621044b388d7130e1a8c57383b912b60b4448c843715fe25fc046885f0206)) (q (ReplayFast.packedGroup 6 0x160c1cf83bf1c3e233421b88c50bf607a44258ccb0592338c46941e9918a08c411c88a310d2094c6c888d51c4613c44fa88d10a46300202ccba717b62d9471e80591c46233202ccba717b62d9446a8e3d11a6155c34f8819118217ec2c1862f14e2231426888d1066e1d5424685130a4207a442583f9161a0f743b687730eea271c3af87911326164402c8b2883d32d9471e88d314e2234424685fb0c5e13444628bed11aa17e40ee88191182231c11888a30f6e190c12981291726200c52281e9175d300621b83370d3e13846438551098e122c57948e189c2148c19b88e097b72e9c46b82170b052e9e10a858292070c8c190867c91d3085c46b4583974e031444286a31122240c432858316ca23a444d4ab38aae2fe2474ca711116284444b4583912217e41cf83bf1c3e224c4458583108e23a4559889691d3222c44889f511d22262559c6a3055e284444d89291ca62262508c523036e2acc4834903974e0314448888512062d9444d813f112e2f6c423810307f2222c5868a11155d160e35184370742160a5f6c367013218bc757839897b7031404385ae979f05342654baf8dda37c4600490391222214351839f077e224c21b835317b6240a5d3c0c50939240e11c8846893b127444e4815886e0e9c40a478b885e1e2a256c5f709591cfe044879a866b127c0f8873e85cf240c2b082e70f820cd44ee4b97881e0b025c1c5f30bda26125adc8a30462212a594c3ad10292c9627082af1a720b72570cd230c7e19e2563c5f913892afe3b6836e955f0eb458e4a918b863342545c5350fdd295632188ba947b103c74949f59252269a474c2c9165227cc4028c071b1520a63b985c110511e6643b82af10d516fe61a894c818b03144e685be818b059448e816512a203142df8e3d1c4e257c4be8a711c0516fe0b28ba68b7b021c3c442db8e9e1f9a125c5eb0bd2251a093c127017106462fa8a3c82cb03140c88165049638f465d84f91af1092e71e8e27119a232c53888d111a62c6c4624165818a064471e81651c4e29c44b08963049632ec27c89651b0a04e42de424b928a244471e8e2712a629c44b08b1b12c505960c8824b02ca05ac65d4165818a064412582d3155e00bc2df86a31bd629c47608a9102ca024404b809b14aa014c3ac8dcf16ca0914214863115c22b1c4fa894882cb3b0401786a314c229540f7820f041a053c0b280530c5e09d42fd84291516190c16d8b591a762522125c191018a29c412587991976058c27c8bed157e025c47483a7122a2d6c48b48e994e232ec27c8b828f33389c760424b8b7e1a8c0c880c514e218744748cbb02c613e45f68abf0122025c5c18437049624540d2885b0f5e0cdc081875908de04e412287991b062c92125c24b192e2d6e6c28add82721e02125c85d122e20ec47c893304952afe53080890f6a1e0462187ae91d306440628a710b7e389c54886a31bd623a404b809b157e18c456e8ae190aa250c487895902062b8255fccef02962952474c191018a16fc7138b9702862d9455f42db90aa20ac474895712860b6c4874abf94e22a443518631157e2b7621b8ac71292160c42d4abf90aa255c4a1890f12b22c342ab8d6f0ed916fe0628e090b7e00a4017808d1d82031470486a3032237ac5388abf0122026c0298dcf0852091c5b2863117da13446a389571286243c4ac82af066e30b45ad82e28b7f031470485bf011a3b022dfc08d018a06446f58e09157e026c048808714e237cc5d785bf0f5e25240a58759059a33bc1418e3b12ed16fe21b8a6f0d4616fc5e787590f0627cc12289f1100a2b726f9c6a3029e373c214824719de2e0c6a3c437180e27d440489490ece2f3a5c1c957170604e43da4cef89f2382a5e7cac519dd2ebe04d89570f921d6409c8d4709f22e0a55fc08714c21f242df87ae8323064455f4b97975e02e24fbce6f041d16f604487d485e704ec3ea4163813e29840b14191818a06442de88d711b21a6c4fb81531be623341d482f30fbe2f1c3ed4a8996c2212a2dec191018a1a8c10d89850be618dc2de8df312b60b345cb894d1006273c5b08a888b7b2614713895b086e2f3c42f8e450b792f3e4c282cd1b3d0646062819111ae1a6c2f689f702a637cc46683a9179d27de2f6869b11a627dc4668437075223142ddc4dd059216ea4fbc0c51c4d09361268624832327dc06281911bd637cc10d895b10be040c7218e45874e2462721c95b086e054c6ed80910d46390c3c681531bb6026c0548ed112fe340c48c4e43886e2bb4502838b0b862e5a6e6c15319e527de06281911bd637cc0a9821b1bb6256c04880971b3e10dc0a986a306a60e841c589f3100a301c45d81eb13ee15446e68e9c9be7054c04f8aaf163237ca713c2d3155d38260438e089c3b155c7224e0b940205ba6e3c13b0f5d33be1c782c91219335e5308bbe975f0ba467782108b77371c312419199ae0642260c09f1aca08320c8c0c505a62abc6cb85bb05a607e4260821b126e23f441f8979123222ec42f8c8f0321130621b82d30d4607ac10d893711fa20fc4bc891910be323c164824b0122130410685b10b6a09145d745bb8d463b046cb8437043616ea704c09f155e37ce53082a09bd7008c01280490096368c17482829ba3086c4b84dc7926a1f7a66bc0c505a62abc118808d1946365c760821b1232) (q (ReplayFast.packedGroup 6 0xe7c1de8d97059206443b68aed138e300433984b8840b01cc350869715020f1c662830080e701cc1028ba6864b1384635420580e6081433a8a811a760f1c1618d35064a13846628c8b1c8108160398ba700e62a0465a8325040a085444c4325842a226a102c20500e62a041e38a71064a19d610a888a864b0db453782c317b639042fd8a8116822ebc26d82c903fa1db40f042c3842a225a0f0c3a3032101ce10d8072836b06dc66e4073840a2a04039810912320db454081090dda054c6ed809f012e365c16883530746378c4b882af058625fc27081e1036a17046eb8ed310f90b0e277833f194d07861688de30cea25c20daca050cf2154474e848b0df230342db4109878e3ad4655407395020db40398919078e32d469c8cc514de244c48b891b17b62452039ca810ce20db4169810912f21bb40da898503460c941a18d9707460b2416183a306da1bb410281e112e20e8c1a98a810dde1db403941e183c219d63b6819083c31234164835303f2271c50286f90e062e246c781e10de61c340a4432595020ef46cb82c9073e26141b686ed0d8a0b0e2e28d8d0b82271c33a8934834725e426884d709b625c44bf853d064a0b0c177834503451b1654083bd1b2e0d4c1cf836d0dda0814377876d032225c4039c375059224dc41f82a705620aa4192897f192201ca192c60109ea14f439184b280e7155c5c9880b1012201c36287670eba2e7c25c84bf012217245a6814300e60ba419246ef85920d4c1b68aed140a07f45cf867912fe02442a8826512e2180427a853d0b461c8c2598345058509964e3848d17122d2437c41b5821225e449b88fd05a618dc13283431b2e0e8c58d8971036a042447e883f126e25e416982650686365c1d1863716361bbc4b843439082027c5888a611d050996084863712f224dc47e8a81073e0ef46cb83430ec606d639c82c906a618dc1b681090dda07e41028aed140a30045cf8679087a10fc2ae84b704ca06d23b1c10912f20d0c47e883f126e0e7c54083bd1b2e18dc377c6ef0e731fc44f3885f0276021c65346ef85920d4c31b836d02121bb40fc820515da281449a8b9f1b1e19e421e843f0aba0994377840118e11bbe1a98bff18322b0a132c2a90ed204ec37741b58df206d40f18abb012a100413246ef8dde329c038809486872a041de8d9705920e7c31b836d0dda24dc47e845d12e212345ed84d7055e321c63985190a561da437787630e061d241a1470386a607e457689350df22e7c21f8afe836b1fc43fb86f90eea16da084c2d315020f1c69c8cc5036a04244b9897b051f2c6c4ae41b5878e2c042e98b1082130db45408d3914de32d41e381090a7625dc4ab851f0746298c71941098c6e0db45408d3914de32d4102845d1a8e20cc478892b12aa25bc1a983a30592155c26d88f7192229dc0fe8bb30a4a1c0c39c87c30fe210fc4f381b5051e164402f81089a8f2f6c58d89589a770f1c3144d39878e29c2680cb9305ca2e4233ac675097132f61de8c10990f17c432d87f70f4227fc5188c3512e12f6e2698bda93cf17c44f34c3587621892616c299053a12e2600c3530746393a5edc51f11ed29de31b85f109b62e4c47b88030a4a14544e78769132b0fc432e4205950209241028995113e086c44e85fb14ee13dc2788b411116225c44c8bcf9636224a4cac20513292f1610880970272329a4cac2471aa209140f5820b048a091c6a881eb132a368c540814b029e24c45e2815d0172025c6534bc583d602ac1064adb89ae38024caca81078e083466280970eb21f4a102c24915020a1c102821b113a32d444d85f10caa265444b851f15961fdc3d08b0f111526562cd813f010e090a03ec07d044908161238d51048a07ac102820a8513086c4bc891910fa25c4077852d0f46379a102c289048e3544122820515b6365a144c2471aa207ac1228289150208341058097025a0f1c65a8a7102a600444ca879695b732f4043821b10be2b6c48c4a898aae32124cac9950f5d2a16077852d1cad2a06338828700b127d62a88a8093470abc4fa86588ea716c43a945a78a7a13d42d348e9833212ea38cc35d0df11bee4d185888627312c189854a8ddb17b454240d18df60342062c4f1093e2f3a02cc0c500b237b445041fd8aae271c5028d0083d30b2426b848d0dda1c643d58dbc80b3016446780c5042a225202ccbc500b207a40628885042e235c31088cd086e17fc39888d311b217cc34a88c5074e0b245448e2503fa0e3c474877a951323642f98695100623a64e7808d151107a65e280590c0607a446688e9078a1cc45b28e2283d301641dc81e911d303144748bc5842a01646008bdb0c42031444f85f3112610dc44f86370d46222c1d38bc51d79301e6a488549803016430180c517b60f143988b6503d2085444c83b79136224c64b888a83d307a430183b7141e29c407b845905da103c5f6c2c519ed2f6e10a80c50436227202cc05911960314319c2151121016602c863311b21a542f883f717aa1ff44f880c51ae222125d7c215112518ce02c8baf042a031444f82cd11260efc3194baf818a2e9c474c8e911092e9e10d8b29842a22724fac4ab0fed18ce06286a30be20fdc5ea87f70eea29c444b8b09111512ae3d0877509560dba2c1c2cd112501662c18059042a232a0f4ceaf0c65016602c8ba717b6) (ReplayFast.packedGroup 6 0x32cc69ac64700b134ae1da8cf68cfb1ffc51082a70a2214b446c86030cf9341652981e08cfb10544d885d9070518fe33b867d032618fa680c3ff0d4e344a56ac4ef15a92bce08183f915e62aba5b9c4ef16e529a62968a688fe7074c58f8125125a1fcc2ed8d9299cf183416484dd09791efe19187bf0ac5337629f85ac999b054c59185df0995332e2f985f712e507ce2ed868e80fb07cc03e442d83de10b2655c51f128d32761da8998991f054c74d4c8b85320a5c46e8df711e931c634289ca98d714b46f34c47836e06d46ea858a95e730243c741a38a3e138457985c103452ba662385fb15d1311e4c285fd12e5310644e85fb113d1fce4ec87f297b32444587896097a707740ef8882978b3a1c29a8964970f311c52f853512dd03ae075828094330abc50c46a98d5234aa221c0e508852dee13b820a94f7110c620878490470214411450d94f615246a141a98a1a06a42bb4b2985f62ca25aec35506e52ca60068bd29627218420d89689533050c51e480b8642202a4fac1e1132b331c47b493189da2dca481c8fd107e24dc47382fd1435202e18f8cfb12451fce345868908a239b2381c4010e0504d628681348eb710bc56247038a62197a37dc5f10c762652377cc370c6e24ea0f3c1e702e62b0214ec29d09511b9e31b87fd10162b2c4fa86788d4317a427183ab0c491a5e10d81ba8a3b18dc55044cf89a61c0a220c5d90c92192c63543359386252a144c5310a3a1d6a141c3f106aa1ba213ac493097109ce22086e70f09006600f801905c1022e1c1808b053d09262f7852d0fe506ee0dd81091651091e0888d4e837704246388089124206ec63881090ce20a1c124897f0d42091a124c05b00b20f0c0448249011a19343e581390475091e0dd8247021225c46388671050e2f64168895b1232022413988bb0c861bbc4bc81531bb6026c3e58b87093e0a0c0d784ce84e707ac084891912e213840dd82470bee31c402d8671050e01641e18bd905a2105430180890f96052c09c887d0a4606dc54c8979093e0cd458984cf1b6e0d84053855108b62d7424085c1065a1bea123c10912e231c402d8671050e01641e18089048a091c45d864d03d60924591897f12f22a646f04249882a21444d8836116a106ee63881bb0212322a0ddc109165204246388971130a1a5c5bd8bc5021231c402d8bd905a2256c0fc8971049224644c286370d2e2e0c49b883f11fa1fc43fb8a050f4219e42a882731176240c4bc834302a613344bf84d1037509ce0848c7100b619c4143805907862f644c286971706210413a82731262014c044802f0172081c6eb87cb0512127c74e4bd998a2027c74c82d296f704244b889850d2e31c45bd8bc581de21f409c8089194d2dee08481f912e2092448c89850c6e1a5c5c1805b0ce20a1c02c8c7107860db441f88fd0fe228145f48679085e15445ec8385178a22ec481897902a62dea481c4d712052f160848c7106da016c338828700b20f0c4c28697049228145f4842f17b2271c4b88919170607ac5918979051220240a18bc497b3365c6f48bd8849304246388249191704ec5df4c878aae136c25c4249848a091c45d8109049222740f58b23130a1a5c5c18c71051204e45df4c7386a60e8c1b94343868625e2638c10900b601cc4a64c6b85820e0a61ac87f027202243e94c19940a384a5bac5431c19282e3ac80890f5d240e0ef848d00b61fc43fb8187138e281437c87a1043e20246c7835b1be204ac35d41bb8c6e1a5c02d8be90cf22dd421f843d0ab606ec48182ab141504264e6805b00e618cc02d80730ce20a1c02c81091a72251a084c05b0ce20a1c02c810900b601cc143867100b232cc4a78949196a2d7c4a54c01878e2f6e02d8058914b007c00e84bc8feb027c4ae43e5914a190c3fa4085810a0f925e9c00f05792e9e02d807296cf359457a4a339db60f8250cca3314312d862f78b66969f17d45b04b4989ae2d3a351c05b1691033e35180ce95c3181474a404f83d6013a283c5170a0d1d961d087649207240c5704b758d2633320f4c61703d11c5e02d871685cf0c8c17349e3874e278a2c0c69f0b012d9e26d8b66964b17d45924b618746339a5a7c5f519390d961de8364969b180c744475589b61d52428c60310a129a62f78a6894231a6468044ab8bea12aa0fec61103f9123e35b8a10853b0a742474b498742332a5a0c6171a092cc61d68b4e809f36540274aff8bde38c256dc6171bc9141e32285069577134c6e94761875a1d8254cc6a11c3929de2f58c348ecb17e43b24a638d2a2d8251ec61715b5282e2f78e2094071a4c6c449e78bd62f4a47bc6171801202630b8b308ec707b471647398766323a398c6951c491c8e20a8a3c8e1b17fc39847039726123454c46f38be21004295865883230d4c2fa81910eda09961648aed16ea0992377cb9314062cfa362c00d1ce91ae62888aca8ce70a5c14e84a4840b30dc50586b8834717c428f82af0cb61fdc3ba87a1092101ce039869d040a2ca403986a10d3a08144bf81a30687054c4208dd9041e36dc0548ed0834708141438a8100e61a743508697130a25fc0d1853d0c021c8c09f813b1bb2329c0408087047619342f141a3840a01cc34e8971123201cc34e820512f22a0434b89850ce20db40d182d30ce60d0c58d8d968ce7123403982051502)))) (q (q (ReplayFast.packedGroup 6 0x158604487af011a158422e86d10e3a2262398c9cd12f11c760f8805b02962dec6ee80588da3216c43c804112ee08540ee88d3045625ec6b38c688ac3022409c87ae8a0b2a1c5864503961a27ac407404180821b4446981d30afa117441c850312f206943188505052a33543f6895712fa36446e945058c6202dc6ea450380820bfe10b889885af089c45b41bf845622da020c9150da2234c020826d12fa098445b864303be20e44f28055048a38842fb857d00b624bc41b81bf09a2069434d83b30c4a1f7c0c38a05043e065c07085050cf106fe398885b0da2234c0208261116e077c41c89e5005e074c71085f7152e07dc3d7872701122744586894880831b44469857d1072038c4be804112f2069457340e383a62c7c57581ad1c363b22020ce21122a138c30e82d30e721cc442d86d111a607e42fb857d00b624bc47a88370d3618943ef87eb0fc21fa40c38aed140a1c544dc8a45139e1e5458689490106255c21b8b6d008222dc07186371c19038e21b8b6d154e31f4709825d01fe038c237898f05fe095c50a82d70a05010671085f70da2234c2be805b125e20dc0ef8b630c8630cc0cb897b18fa277402082350f821c7443c8561037e13fc0ba81828e631b4446981d31c4217dc2be805b022e2c7c4be873109a2069427c869b05a6245439c86250fc2273c11b823312f603bc43c47318da2234c0e987311c42128c1198a428e631b4446981d3022e20e401787309c4325b47108c6182763182710c6d111a625b427a8e211132074c09d8dc712f620e471288b71dae255c7168a4b035a1ebc58f8e269c5b07ac01787af1d92389e4be82cd01122522712c6d111a625b46e3821d1c4704fc1204e21842e38826e3cdc71c432bbc4bc4dc79072085c44c8dc70e6b074c29e84f50b4a180404b8a51035a2c7c2bd873505de022467e422383be088a70ec229116d3836115897a8da3086c4bc8aef139a25b448a89491b220abc4bd86af0da10fb631d83ed0cb128763218a1c9c1718f473588789553099c3298aa8802f00ac00b4e09960a255a682cd05120d380632586491d0137de31e8637116e099c4be4df3880a279a1cdc09f077a1134169839a9bdb29843d74de58a4e397260cc6510c9e3a0235fc63717aa30643f840c9889a1afc0644a69948a273c5344de1827e262a6edc1d30fda277c575829500a6048c6d9c0b7157a36ca6eac1d3152e05bc0ac8abd035636cc14a4dd392f60f1416689489b9f0e7c1e3891112a60d4c6e78b4912c5373e2f8839f06a60dbc3bb89f1078e3b6c6b888949b8317bc28f84e1094936de4d0865e9b47138c27087038c4e235a37dcc9f0e061bec3ab4d8f80b6077c32186f89aeb13bc3ee8b2281330d9c04c839898d30ffc3558762967709b450448e38c86088456080bd017e238a573cda30c6231dc057809b15c724e414a473193ca0a522a7c9cd12950cd63988803139e298a032c335139a253c4a581d309f232d4486863119aa387c4a180651c3216ac2d2834d0a221dac0a1818b0be632b44a3854f13922b8c4a449c9901227246f3406589f232d44a28cd50aa22cec0328ae6967713e40e98d75167634a42b681ad0fda0a52573c94f12a21a545738803139e270c2f285fd14c62b2c4a388530a5a31a219ac5fb139a0cd26c5c5f714b607dc15582b30e3e0a6c6e04c71928231c40eb4d89844e22ea447c88f0f4d36160968e9c85f70bec007800d053e0a8c1c14d83877e2bd42f08b1098bb190c62e4d518d1234d60d3850e9777147c2f98bba994b18f437c49f38ada36b2074c439017a0e3c4f980e88d7f113435f4bdf87ee2d22313c8c511aa2f7c57788d1194a032c46586270c56134427688d3091a0abc2fa83bf119a303660681e08c4f232c46a8aef11a2233c40d85d10b9e17ec31388d907ee016c5ed8b09077e36743b688cd11a6271c4fa82c9091a135c6404ca596ca235260ec2af14b52f7e65a88d496ef032c4654a5b8bee296a5a6c3bf0c5a18c42e984ed1d6d268e65286608ec7149c32f467d8c72146432c45538be226e44e78bde84af10dc1c740e184ae0884070867a89572ddc312433f8be214b44d1427589561fda12ac55304e9084e02d8d34825f0df433740cb84aa354409d812d027204bc0998131067e084c26888d10bee21a4005805b103602341e182430476331420a864d11ae032c46d867d042e07dc44285c50b922d34466876311a630746bcc3871b91307620a866f10a20d846244387948a1f843ce8a05138e1a6459e8c27070e18923b1c4d109de1d8c74e88d5048a15442918699183a19e233ec4d100b61c944ce89c10fc219f446a85230d3212b41538cf7118a1a84466467d8cfa13bc46940cb8c9a032c5be42139aa204c4099812f027204b40058255011a090c6b7821311ad35be1e28cc4867f35440988133025e04e4096800b04aa32ec46b833f08ba084e02d8217110a023402c823b0ca6032e109827701950cfe65d88d71aa204ec46885f7026604e412a805b1036233c6b7879d0f4e27c410b81f7110a17142e581df11460234121864d169a233419f88d3118a0eac1324d6f919e234440d808d048608ec20a864d042e22145a6866f0a222884469833f85a20cfa12ac2551aa302243db42558c0604e40468242832f095410f81970cf1352634888d89a8f37244e48b3e9a77) (ReplayFast.packedGroup 6 0x2b7c1a482630aa60a52279c07d12f208fc0d2804112c6234c279853b15be0d24020896300fa234c09188390dcf0a5433fc9e505fd14ee03e88d30082258c0918839007221e46ae897689e701f44bc823f034a01044b188d3024613cc43c855312ee14ec19684888b430584108455380fa074c469453b836218f42f9852715fa2ce2279c04112c601f44698123107220921c8c97b0a760e4445b85530c7a01044b1807d11a638442f9865b18ce216c33f823312ee21e4279852d12d9154e1c889e1116d0e46020896300fa234c708836d024620e4114822710b621e42028391052a098c0338b9514b90e4619684d10be606c42d0839112ed14ee4bd804112c601f44698e1106da06940918489090e0fa4217853b0aa61b9c0b682948dcf17cc03e88d300b609146fb82670cba2a7c4be45538082258c03e88d30246069424483e912f622dc51f87fd13e222dc407897a8a7701044b1807d11a6048c0d28489176e29720d2c04112c60f0c4a483bd12ae245403e88d3034a25ec29d85c503be381c2a9453b8a7601044b183c31a2207da29dc1a512f601044b183c712f2085c44c83c31a220e7c03e88d30246016c41c899d13e21f8431284d115fa25dc0e987f3052a25f412289e506921b9a0d2c04112c60f1c4bc83c31a2225241de8957122a0e7c03e88d300b608ac45b81df03ee1c9c4ce89d10fc23514312896d15fa371c4bb407d91ea25ec03e88b703be01044b1821b12f20f1c4e686310a7625240d28bbb122901f6020896300fa32d4651407d92ee01f443c821b12f206ec4be8653142a1a242a8804112c60f1c47a897b0a4e1ab44e689150c6232b44a484d112da2e6c623407d845a01f450ac215113209dc34b897c80fb086c03e81a98082258c65a897880fb01044b1821b12f206ec4e68b0312fa1a240d4807d011d27ae0208d3912c527760908ad0925f0d8474048f58082258c10d8731996625e233fc2290466382c45b45658c7a39aa2b0c1af0af5154e70e885a884b01044b1883903a629240e1829112ee1a644be8a7508a2301434643ed9c1a1a943488977175625f209ec527181d015e0208963164e3062020c13d1132085c4bc89150ac225241f6897b13ba01044bb83ad00ae0fa428f8d2f0fee37e21f6c9150ac225241d68d11027a226410a88d3042e25e402089770bf638246578cad0aa625b43b982af138208d443c85230cfd0a2e10b8730827b015c1f4804112ee016c49788f5051625e42f686b10436234c1f6897b047e252404189570752245457e83370c4a1f843f389cf0ebe28fc09e863f116d0fb648a828b12f2086c469804112ee1ac42f6805707d2016c19b83b309ca0b4c31287e10fd226e43ca8467085e0d044be843712ae314404f8ca112910d06323826d0d150a2e02b83e9008225dc22e83ed073e0f141df89491a2224544ab8337084a25ec2fd862b09a2154c3b987750ebe1e4440a897d0d8e0d0446986b7155e119c145842f19a616421a0c6c714b209b41a082370d16361c22b804d0aed154e1a9805707d20dbc15784f712d910961f68915078a25241cf805707d201044bb86ab084a1e3c4e78ba51bf20abc2b24425884a016c22e805907da0f1402089770d5625244f58277116e18f42a949eb87da015c1f4839f008225dc3558915066e119c217842500b611744d78058884b117402b83ed078a1954212804112ee1aac48a8337077e255c1cf83e9168627ac3c78467102a10bc4be826d052a2ea434649eb80ae0fb41e28949077e255c1a98d11073e0fa466d43ed87da331429d8915139a01044bb897b0a3e015c1f48949075a34bc3fb865e8c7f089c43c41bf83be06fa2b2cde512d911be1fb8a6687db01044bb86ab198a25ea16bc3371ab2205421b83fd08de2db407f8d230c7e164209ec6b10bda149c2c9858903660fb44448acb0cbe0fec3b48564815f06b40578a5080af010402b8979027a378402d85611a22015c4bc804112ee1ac44a483af0c4a1f844e7813d13d6216c10d88d305ae01044bb86b116c6279a4f5c05b0ac2344402b8979008225dc3588949075e18943f089b9027a27ac4ab8353169608e44bd49eb80ae25e410b8899013e021c6f649e7846a25ea09ec8790ac2252402b8979008225dc35889eb116e04f4115897b07ee149c32f82170fee22643ba8ed713ce255a4c5c1df00b6262c41b49eb80ae25e4020897703be15844a483af0d62344402d8afd106f1c8431242e383be068e543876480af15844a48915075a01044bb833705a6344402b89571c120efc4df85d30bf625b41ca897b055e10bc35583f71522154a02bc9150ac225240208977034625ec2fd8caf09ee25b415781e10ee6270402b869f12fa29d4288867e80af24542b08949195e13dc4b682af075a13440208977066e07843b9874f05c61dd43c889c10eda281457685fb00ae25f453a8511161d015e4a483ad008225dc22e805b125e20dc3388a8117b610dc40a822b158a340c02b83f9116e307c618810683470eb402089770d56068c4eeccad12d9263e0ee8be08f833b5c4ab455387ee24541d6804112ee0cdc2a9878f08ce10bc1698b590dd2255c1a883bf07290a0e31d82828ac31584398471d8be60cd22b0c561116e077c02089770d6202243d782171132020c4ab83a9027617b44bb896d0e422b3a368c22910b5)) (q (ReplayFast.packedGroup 6 0x139c020439189da010219ac42b00810bfe15785f5075a1aac1fb8a6510520dba093c1a510820124021802100460f140468126804b009401081a5108205bc0e48009195a0502174c1a510822cac0d28841078e001c0108023017204640474291834a21044e680210046001c05c8117011d0a2e1a983a10c6a1b3442186ab1249091e00480070f6e085401341d9804e002400381d9042a1eda0ecc1a5108213e40128021145106fe0e984f50b5906a61f88b5c834b085c013c027034a204c0d48023004a084410785db0c060084004829301720dfc3378235052205bc25881408353009c0d481a4804f204c01386711bd5009e00480070f6e086c00480070f12069442085fb004e2c044184027834a2104662839f195e13443238009000e204c02d8027004a06fc41e8cb9195a010441a8821091a0cdc4e68d830fb220b415783530592075e5208cdf19f106fe0d28d91108106a611b8bf2834b204c42181bf1036069401280210046084413688450d221a541238840834b069442181bf103606a44168813004a008c0eb85df04220914136884503b2210440d881300460094108826d108a09140d2863d009601240218009000e0a2c5178b2b0faa35f4553428b8042008c5ac824794ba20c20ecc05b105a009c01280210012008c00381d90172091c41883c310421f6457b8a7709a213742658838848f17cc0048007059a0cd458b879a83b317cc00480070246045c3ea83350f35075e6ca8812837f210c0d282870c7a204c0258043004a00840048023000e086c420820f0baa2c043ea86af1466270c020883d18be20d427b816f027e07620d4c8431026009c0128009000e06a43db8d83194d06a6004800703521f640d285f300b6204c01380250046360c1078211108217846b2824504da0e741de8845085e1f543488be9153a11ba0d4c813004e31420d2c81300960124021802500460ba45c54083974e1f6203ec25517fd015e2728a76808301f4469805710f2279c0d2897900ae21e4041807d11a601044b188390d221a944be8977035208fc4a4840908263a042b4853716e2075c75041a980fa234c02b8879034a25e404186a512ee073c348897d0082258c09188390352250414a41a980fa234c02b8879034a25e404186a512ee073c348897d0082258c09188390692272c5f284491d02151c6388294834b015c43c807d11a608d4119897b10b606a420281a4835327ac4b6807d11a6015c43c804112c6089c45b81df046a25ec2f98e1109a2048c0d4857d039e245414a824500ca0abc4078a5b0e4e171c4e88376835327ac4b6807d11a6015c43c823512f6089c45b89770193147c4e9405780ae25e406481a5939a2522064c0c912ee015c4bc81a512da091c4bb804112c6020c4ab8c6f0ba617ec4bd869312fa0b4c6a640c98352015e041804112c601f4469883900ae25ec34886a512fa25dc10b87f31131015e0d280c912ae015c4a4896d0bee01f4469891503c21ddc4f881bf03ed091e682891480af020c020896300fa234c09183c300ae180c20a8489048e25dc34c897d14ea0c441a7821700da2c7c44c42478082258c20a83c300fa234c0918c951c0226c44288535125d015e02089630786020c03e88d30246015a064c1a5010601044b1807d11a6048c1de8247129203240208963077a01f446981230c0610542448d2b061a2fba123c04112c60a2c123839105a632f417f43918082258c03e88d3024620e42278ae2848f091c4bd828b0082258c1de817d00fa234c09188390722113c49c839b0692122420e8bd6873701f446988390cfd0e46020896300fa234c41c89dd0cfd0a2e0208963010625dc34c897d07360bfa123c0830082258c03e88d302461a4411f8dbb12f903264bd86910d4a25f44bb80c91331015e4bd86910d4a25f44bb805719263254740856914b20bfa0d2c17d010601f4469804112c6091c7088979042e226414586011b8e08dc4bb81a50d3225f2145c28b18c20902145c07d11a6020c020896302460fb2123c24709ea25da123c17d010601f446989eb12f21a9434c897b12fa180411b82ff034b01f446980830082258c0918839068226ec58f8b810849020e020896301061cc4145804112c601f44698083034a048c41c8217113208dc1c88a490522026c2d0824687230a544f2802f0ee10a2e03e88d30106180c0d2804112c6048c20a848905a624541458899165631444bc89570bda0eac1c883830bb20d84337831104563a0445b85350a72262a1c8c04112c601f446981a50106105404487af02461224186813b0589020e0208963072225240418b2b12f1020e27989770082258c03e88d30246020c0d28adf069220e40e986e6810701044b18391129210242798977034a0bfc03e88d30082258c09181d3052a20e43f9826b0106279422d89dc89e70e444a4897b042e226404487af09e601f44698261116e04e46ae887889e70e445058948872325ec03e88d3072225e427988b70a7625dc31f804112c601f44698123034a08fc2a987c111ea25f42f985270da22b2a47ac45109051f0603e88d3107229222a9c04112c601f44698123107200e443c85270aa61b463fb87750da201f446982171be61f0444c45538be601044b1807d11a6048c32d8df7052914ee27988b700fa25e411f81a50082258c46981231072) (q (ReplayFast.packedGroup 6 0x254c488898d132f265c5e143878c920bbc46786030bda016c4f589a70a2214e4284896114b208ac4b588b30c860e1a4d3c6490c0619ba391c967134e2774391897c93fb13bc0e9853509f616924bbc1e711c51c8e1be87230c0602243ea84a112ed27ce279829093bb259c46789a70c0627744f58217112a180c2be80b306c60d2c04687d513e6029c53049f380761f5449684f30eb102ce1c180b301120234055834b00761f54527892d09e527ae5e2866e93bb259c4678875134e180c5b789dd0bba0d8c1af82eb12a6259417785ed00b604ec4b084df042e22540a587591bba09b413488b312d615e43218d790e19279e0d680b893bb180c4b383830156022405a82eb027627745218217108222541358a4e93bb259c212881712f9269e30185d90c921c8c7438383015602241758a6112f9262e4b188cf046a25a21c3c4df02c612344a98387094925ee24f897783da178a140c647050102b60398967015a0e2e10d88ce8503139c27786890d0e169476680f904f2068417f82808387077c4bb40ad80e6259c4b489dd12ca02b442081c30682225411b881304d6026c108838b12d6314c4d3898a8717191c52c8a7d09da22642ea8d8714e90d0610b8966815b259c4be822b1166077c4a2896713ba259414385ed0e0202b414a824504da25ac629897b0c862842056c5ed00b606b4528814f0122027c056816f12a613441a981f70e3e267457687e107161894217834118a527764a281d3042e22544ee89e715d6277c14a88c315a6014c04f80ad12a6292c27a8961163624424f3c1d3046a08ac45981df09e600bc1f6891113c213d44b089e5891a30724f0c1d309e600bc1f68a9714861cd43ea49dd89a2244426e873113b3230c01784f2939713cc14a40e384da038a4d3c05b00e6259c3ef89c70aae13642f68143097626662e48720932f271c2ab84d90592347c025498b928a17b43808b9092f7259c4bd8e7112fb085c44a497b919e25144b3805b042e22542ba8153005e083c398809f09d6254c4b0891114321a824bcc96110ea148c5ec4977845622ca4b1c0731445084e02a805280e727344a2896900b6258c1438073042625ac2fd8cad195e2c142bd891112c213444a9848d059207844fa8ccf0ed9258e4b489cd128a330c4b1891092db363c3ce8dc892c7258446785fb0af6135c24682af045610a44abc1df14b525261d183530c86077c2fc805b0e3e1c9c57686f913a223dc1b78ac7087a34c24a0c1ff097d24f604b87d492730b2430b8b9f1b4a28c2498c5f71bcd24be2f98a628cc72bb44e38662925b07445d840af86be178a003c007015d038e00380e28e6b001c39a4915800e2452412c0071049022e003808a9253001c6774813800e204a0d6c00703591cc600387309083001c524483d800e2a6a31fc0070c7d1d860038a8e81db001c0764619800e32322bac0070ae915860038a00857b001c15e429f800e0a7a152c00705490bd600382f485ef001c17b42a3800e0a8a175c00705d500e6003803889e7001c4f242ff800e276213cc00704f10ba600389408523001c49e428b800e24e2131c0071259091e003826283b3001c2794053800e014a0ebc603082a34aa0d2ccab1295049e21d8c3908d5020e003828705d60bd417b86710ac20164041860308ba0f0c39182fa80af2c4404f83bd1629012e16484dd0aae2b6c04886991ca207f2024c4ef02a6132a021c42f0d01009e2b8826f0d19008e20285f1004607dc39389ab13a21fdc012c7530cc1008e2e285cb168900861fb86ab0be21384157851f1a820bfa004c6a500ad001e004800705d21f540ec81a5004a1e0419b824709ee1e5c24684d1004e18640258049008600841cf83bf078a1ed45178c9705920abc145835303ae1e22010c1a50012001c012878109ee1e5c12381d905d21f5402580490086008401180b901fa0a4466281270fa61d845174247834a13c4012c025048d06960d2884083b3076441e45618c1206ea25ac4b50ac11cd625a8734924b12d45d44915896a376a020c9f3008123ee47d804091eb2dcc02048d39b0a0102461cd75008122de56a8040913312d46024879896a322a42dcccd0081211664780408a1b1434020484392620102264c4c9008120e65198040906b2c8c02048319bc60102189c313008103160628040905b12d46034829978e0102410cdcd008120764d38040903724a402048179ad20102261c4c30081204e40b80408fe712d440e47ed93fa01023f1cb2d00811f763ee804086cb0d9402047c1996201023d7c4b51c9501a603480408f372a0c020477195c20102398cbf50081027604e80408e1b3a7402046e78e1a01021f0c3e100811b4667980408cff354c020463f9b3a01021c9c393008118a66a180408b433364020454b8a9601022bdcce3008115de5c780408aeb285c0204573918601022b7c7e3008115b656b80408acf18a4020415782ae01020a8c151008105360a6804082ab055402045538ade01022a3c575008114ee2b9804089f7159c020449f893e01020a9c153008113a6274804089e712d43f644ef89de0102275c4eb008113c6278804089db12d42bb4159896a0562266c4cd0081132e2658040898f131c02044e78ada010224cc49900810b5625a82d4885712d42bd4425896a13ea169c4b505a50fb64cb80408737) (ReplayFast.packedGroup 6 0xd0403981c30dce13c44a28405018e25843188cd512220abc6e7435780e60bcc28f80228387000444a8d7f042a233c1798073091a070c4e689451222101415783710ee627046e0896509f2245431841c383ba01cc179865512d618dc48883571abe13e465d8cd5128a070c4a94357922201cc31b82f306ae259427c8cbb19aa2514703895286af01cc5b0851f0a3a254c3fb86211a5e2512179c2f3128a022400081390fa90bce1cf870112ce01cc20285f314e2258417986310b82170c27c891112ca0abc1bb8a531b810ce615783770b8e3702179c0730c6213c427b84f9122225844b282af091a147c6e087a306290a2627189108427025c55241e98baa3b220aac1ef1ca903ee00081390671031e09f8000804b273c4dc84050049028e2dc85c11349025631e85e70d4a39ac4d0800880fb0794652407589c629da000c87500e6016c0f4889500fa259c0aa896b00b21a44179800112c203bc3b887fc800321d40f4807d12ce0554251889512d6016c02c82f3012a000403a809c800322540f7891105e601cc34886370be6016c49388ed008a043c13580a30aea254c4c684dd0b76344c217800101f610140638856812b128c44a896b00b60164179809500ea09ac1798a4f0fa9025640b87d480eb244444a896b00b6016417980730d2218dc2f982d309ba01d45138ed718a20e7c45989450c4a344c0ef840107e21f7c3f08187140a273c0708197193e0d5c528821280eb244426e889500e61a442f9805b124e23b44a9898d059218942dd87df0fd61f8421e843f15da27c44e78acb05121bd40008b9f012a01d40fb4001887a17cc348805b09ba18943f089cf193e2b2c29887570e820a2437a86dd0fd21d443f589f1087e1f7c16484e9012a000415f82de89d32bb4164805b0b6d0bce039809709d215cc17989608b6f35dc1c645738d222a12274c09f12a601cc02d891105a206a4418896083531a4470b86a082ab01f44b381e9112a05542748097035220844b041a980e606a42b9896502a6016c10d88cf1bba22cc31e898d0fc915ce168884489d305540f4889502a629844fb41a9813e01a410d826d119d055603e8967122213740f4889500e621d42f9865502aa259429386a50436233c1368aeb0522176c0f58a5911661544120863d190606c44b4417b8be631aa0aac21b01c6233a03ec1e9112a01cc2f9805b10ea01f44b28aef139a2d344b0894512a60b44488852d07460d4c0aa896b02ca379c49c879d01220994552872282cb23ec2e8884282ab27344a2807315de25842968b4d12a624441d1802310ae0d4c2f9805b0ce218dc0b282291166077c1c980e5891a37fc6f3407d83d2225403988750be6016c476882f0afa16dc4b0891101ca19c43498a71073e387c1df83c5103a01f44a940e592d616dc4b085fd00e621d429381e9112a016c4df895301ca36ac4e683350c5a25141cf802310ae08a4459815502af1ca43c14155859209b447b8b9f085e02444fc40e58b6e25844df80e5139a2512072c36d12d616dc4b0807310ea149c0f488950be6016c49388ed12a60e8c1a981550cb61fc43fb8aed138e1dd419a84db059223dc12a838d01ca06a453d415585a2254c2fe80730c7a22cc0f58aa516f602440a185c5093213a42b9815702aa39cc0bd88228b8b136c1648ca88b6f01cc43a852703d222542f9891109c216dc57f893512d625e44a285c5064925e603986e702c6317c4a9863d139222cc0a181eb16f524d62db891100e618dc5af83250dce25122dbc1e9112a2444251857d00e6016c32a8d5f1b5627344a28979055e1e743d28aed13a224d4316839f0b6e2eea49ac9cd128a09b42ea85cf041a2bec345809112a610bc1d18ac4911f317c57f85c58b8a2f823b8c9f11526203c459407d8592136c2938637181e155c54487f118f606cc0dc89c7126a0cc403e41e983d21dc4447834092d3045c14a49638d222f52461c48b091a210a447c24509f218c410a88cf03a6277c57582951b66014a3b8c771068107a643a821712ce07a43b8ccad12c201cc4b281dd0ee2223c6b9477192ca0774373877112891f466b380ee8ee301cc5dd89108e4718f445941e9842e259c10a88cf0afa01940f48aef12c107a610a88cf042e259c27c8cd512a60d4c318839f12220b440ee80730be614b40118857045222cc31e81e9018a0ce230ccd2900a516162e88e1f09950e1e24c85e2870317cc4d443158be628ea0e1c2af0fa102ce2738686815b13bc266407392d2016c03989670bda02b43018963119e262c43a831505da192c2078361042e22541c08961038615f426f852301660a9c256822b1166077c1c341c3881e192c30185ed12ca19bc0e185110b0a1bf4510458589de278446143878bda1bf21c0c381189625921c0c77102c6244426e88cf0c0615f4059861907021a644d34381919e25ac52c8d93113219ba18ac98b12c625a40568073119e259c2f6805b0e460e0474382c1062a0c5c186896112fa244427182a70c320e1c24687ff02c61e743d28a4512a626344e387510fc20b2431284b905ba15442c28e4d12c90e1e4098575023e2ec21c0c723054e233c43a89670bda19241c089fd12ca085c44a81531bba22cc0ef838712c23a4429186fd09590e1e0a9877106c61b421c0c72312ce0e041a0889487030a9c1c08386934f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11240004321889a000218fc34500010c76209800085e7106c00042db88320002131c4170001046608c80008237046c0004205883a00020ebc4730001070e1e18000837b1054000411d878e000207dc3bb000103b61e08000818f04740004073807a242201fc3e9199100f60398937007a0c7c18e80c7000203ec27281d7118e00fc48f83b101da24ec11a886d037a1a6449f81c3040a24ac58782af157108160eb88c7007a031c00080ed127603ec0398937037a1a6449f803f123e1b3433f81230456180410282d110620bca102cdbb06ca027c3f141c38a22148c49584eb0932180473e8cfc837b075c46380ed127608d44368073126e00fc48f83b101f6139401e831f063a016c0de8a770a22148c3f4892b0ea213ac16e82a70c5103b60eb88c7018e0004091803f123e03ec03989370d4a06f4412852710d900fe0eb88c700e624dc07d84e5018e000401e8323063a00fc28881bd0d321a9449f893b0c8e105433f81c30b1a06c41318c9d078602240768b1f1be9070e0398937007e14440de80fb0d3224fc06380010d4a24ec20a81d7118e00f4323867f04c6327449183ab09ca0c7c18e805b0f861f1c576874d05ba0a9c0e141bd80e624dc07d84e50bda00f402d8c550f8e27fc3128217073e0eac446892302a62d9a01fc1d7118e01cc49b80fb09ca031c00085ed007a016c01f820512761a940de8c55127e1f143e389cf13fe0e0431288ab07562aa4491420586420c8c18e8a37136224fc31a8699191100fe01f892b09d6181409f879b10da149c49d8ea9136100fe291851f007d075e039821b126d03ee4998073126e00f410b821b111a231c4098340818f01cc49b85ed007a016c22e81d70ce22f6c063893303a6085c1a0888c818f1a6c1d984e50c4a1f7c50280c701f5075e0398937076617b418f831d00b6075c15382db12661ac427282050c490b6e49f8073126e00f416d84e31256126445b82f285b7075c153893f00e624dc1d9831f063a0d5c102c2db05b9075e49f8073126e17b401e805b03ae247c102892b09d61264302879b0276144439b8377126615dc56c853f05a2003403f8a7886ef0ecc35884e509563152102c93f03ae247c0398937076617b41908323063a016c271820512661ac431287e90fce1e543af84670b120fa4288851f1276180c53a420580e624dc49f8217043608121abc073126e0ecc2f6805b0c4a085c35a8205840a22320ebc073126e0ecc2f6831f063a016c0eb892b09c60abc16e87510fd2189410b86b10d6a2234499820581c6231a0ebc073126e00f402d84eb0932075c49d854b040a24cc3e386b109ca27fc53b41d780e624dc1d9803d00b6075c3c889ff0012085c49988b71119081624c8323063a152c69b89330a221ac4272858883af0fdc3538c568387180c190831f0786075c20a89231aae0e0a0b2c3911c7205920dec32106460c7431b8693191101ce01e84f100e632bc49d4073807a13c402d8cad125618c42bd839f0ba2173c2ff891f00e600041dd89091246202c66381e080e718c401e83210646016c1fb890900422c24499876d0c7e28146da893e807b0814495803d126e016c4e6891f091a070c499890900e60abc0de87ab073e29146628dc112750a266598000840b00f46568936838732d400084f919aa32ec4848ec1123e06f6191831f063a123426b82af19f101ce24684d700e5031e0638c36807f0d5c436403d807a24fc10b821b111a231c136875915d63b240f78736807b070c246892b092a170402d8217043622344638289127603ec403875d007a24cc0e9813b0e6e025c52881ad052a09840438e22807b1a4401f803d06420c8c18f831d09b2322410284bf0a4e05240de87070e350a2610d88c7042e22340e1848d125617042e4848b0bda016c14489330d3230ac61b428989ea1cd429e813b053e34da0e1c3210646016c0e1892b09aa01cc3d6880506ee24cc14482170436223446380e3127e03ec063867685130a241bb893300b6070c49584d500e61eb440283210646085c44681d301c624fc07d869b0456000445581230c860a54122868086ef016c0e1892b09aa01cc3d58a451b9221b41c586a50d660dda1c5c05b038624ac26a80730f5629146e4886d06460c7c18e8a1f0436147c1bbc8c706af08d449d41c383860a2610d88c68387016c0e1893305120bce10b888c8513136403987ad100a0c8409d8737012e07bc62c893f0d3203ec61380c78c86031a0e1c05b042e086c44688c701c604ec49f87370e6a03ec403875d00e6137448440fb92761a4437740c7845622aa039c31f064612e202cc81d1c3e159a000c00101f6215a000c1c312ce016c144805900e6031c1c98001027204fc3ea896103de025c109848d041e22cc0af863d03be32ec4a283570e2e25941a98b4d12a50a260638001051206b4528813912790a2603981c312ce031c1c98001124e20bc11388b3027204fc3ea896103de025c59d820f041a25ac0ae824516be02e403283bf080a203c488894912a5070e000838b1afe016c03985e705e600041448377038625921bbc911018e0a2400081c900b601cc2f382f3124e23b441780e312d618dc34886250fd61f844f88a45139e19741f9861f080e1d5c1a0848d1be220340fb434193b20fb20e1c6a50a3e18943f089cf0702089c45940c7912a) (ReplayFast.packedGroup 6 0x2bd4107824504da025c40b8139093e234c2a8857905f21424285845b06d604bc310472b92e622d443b8b9d159118863b48620898722ec4c28e29159104be301812f09850dae40983410ed21bb41b5897b0c0e208c3958917117225bc4bf89591296077c5438d44904719ac411472b904a016c39586ed105e261c48e8951110218944cf8906905f1bb441786250fbe281433c80a30c863552411c39f1d821032395c971128e25d445a8913104629dc321872a902f054c0348af5106a09b410780971042011c4098341102d20be48c882f12e1209641188250d322464417c95b129a341443e4825923a257c4a88d051101208e4b8869912e9205e17b82a50af21c32034c821008a17840f781ed102e027c034826d19d60bd402b481783da07bc2ef8821008e204c1a081530e1a205c13682f70af12086279881780d2204c40ac0a70529203e40786b10d3e261a407c97f0d36260a183c30706060b721b1c1210222014a13cc3630545090e0be824281d71a1c34582ff04f206bc075480d85b60f1c622480b8692091a235c2ed063e104c07c845a80bf017c23548078582312a126c3a90d361394126881480bf017c23347e382460a523eac56711d51e6e1d986248f0712342e385c90b661b9c2788951195e262431f83f70f060e7c48e82af150e0dba3c1c48d09e232bc4c486e712a218fc1fb85c90b6637f428f8b791bf11dc62fb81f68edf0d4c1648b248ed3054c6ee4113824a044c02987618aa605443f647578d4e0ecc2718d128e6f13cc5d187608e47008448e4491948a26e426f851f09211c6e0a88a8c8e2f1fdc3ba8c728e0f047453847018c0606f433746fb8bde29ca37ac3210ddf03ec1ca409d813a025c41046e582fa08ea205c42f065a102a059c32301650ae615c857686cb044c1b280008dc3103418780008dbb0b6c33746d587561a6c21b84568d9f210414a46cd817e03042e246cb8d2219e2360c32107291aee089812500a51ad617286768143028462546b38a862a2a33ec60d0d41199e1a4800080cb15f4032824503a613e457589df052a18c431f8053016e2af470c834d0b550e2e1a4838b13951996190868a8c7f04743184629878e0b6c041431385820c4a310c08d0481169e2fe85e289771d042434375863a0f0c60143738d6e2e62160ccc301410a9e2fc81df00b607dc38f8727138e28144e8876506e625642e385570d3e12ec2238b9302862c1c1db40a18276192432586c70142020c17582a70582028446b821706ea2212160c0a1054e235c16088cb0bd6192432586c701060bac33286470c6a176c2eb88c50762085c4428097041e08340ad815f048a12d469b8a11061a169c46a407380e625da16bc07305ad187e03986fa8c2701cc47145c580e626ca14ec07305390976039825c820f01cc08345bb80e6266a0bbc07302ed16e60398d6a8b6f01cc67a429b80e60a6a127c073049d096603982588aef01cc50d400580e600122b3c0730d8114c603987688a3b01cc37244e980e61b82244c0730d9d121e0398756890b01cc36542a78d2e1b1a14fc31f0811028614f8235046e0bf416086ed0d8e192c324864d0c6a176c09d82eb00e2121415388bb129a21f442f897f1232077c02d81f70e3e1c940c389c7090e0914129889d041602841ba814312b6136c2ab8cfe890f01cc41f88fd0442087c0f380bd018205c40ba8903136600cc1588016854f0a9c242c6650bae13d40e986d51a6d0a9e16086c70c9a0a9c4de848509ca0c5a242cbd30c120c5c34c83df0e4229da18bc21711350a9e363860902760bac33282c10c9a176c2eb82a7122e252c45c83b103be07dc4ce87e106ea1374312869b090a048c69b8441005e0c5c18681d100dd0dd6418815316320b42153c6c70c12199416086470c92193431a85db0bae1a6424385cb03be22bc45483b109ca29dc3f089b906ea12141538d36890f282412282690af2121c0a987ec890f1a646158b92853f0b0437686650d8e192c32486350bb6175c30087ef001a003c194829f096613ac27a815f0f0231141d88a11042e0914105859a890b057c72a44418bb627ca1efc2171121020e4d6800d001e020a160c3df0c92192c16085d70882199469b4441827613d427586670d8e180422081c30772022462187b487bf022409d878086570f7c19544838ab206cc2c84481875e17ac35383f70edd11fe089805288fb0f641ef838288f70c7c18e840a88f30d241744475881a01ac205447381f618b222ec6b3172111661908686807b00f46c542658c2e09920c8c6170321115e30885ba81d303fc07441978c86065a070c64301c111461438824814716c4051401d803a1aea227c6171c9d095e3098256889b1adc470444b8c22321a224c11f1259111e30a8c5c887b185450e44278bde19f220ec6930a390f2622e83c888371174213434d88ba0d321a5c45d0695106622e8458882f117422b4001890e000220ac4810001104e2428000881b120c000440b88fe0002204c489000104860908000824b0494000410d821a0002088c1110001044e0898000880f111c00043f3881a00021e3c40b00010f0e20480008247048c00043b5876a00021dec3bd00010f0623c8000877711ec000438b88fa00021a3c34700010d261a4800086ef11d40004365889e00021abc45100010d1622580008647)) (q (ReplayFast.packedGroup 6 0x110452c85b48253015c0e18a4b035a05bc0a1812904d60a52094c08900d2058c3da82f505ee1e0400e8417016215d404885ed06d6038c1368c5909da07ca058c2f5003a1a6c04dc0df0f11015e52581ad04ae353c420805302de081c575404b82be015c025809b003a17b40af81690c3a01a43ec8131027204ec57a8871128e10944a180e312a21b542b981230fc6253c279823706921da4224409b803a01a40f78097163217b4528821118b2250c0d6824504c225441d580b9115e1b5432188231422252a025c05700d20b4c0af816918a2022402580b105ea1e2413682110136037e13680e3135e0a5420b81228163007403482d318a2022405884d10c3a04a409c813b0bda10942be80e3110225d40b580df117d05ae0b48261102a293a06fc069003a182c14381f903be36340ef848d0592061c4e388090972066c0a4870b0e661eec2b1864502ea087c11180df04bd02c600e861d00d21ed44af813b01c61092025c08900d20b4c628805709a20074305861d00961ed409c813b0bda21cc4aa857312ba08ac11b88b103be02c439c869b106d02c60e1816a809719c4044806905a631440af8169003a0eac05881230386353c046816b05ea116c2f682910022012c34c87df17210a4609187e30cce13ca0b5c12302d2007430e8069027204ec21287e309e60d245eb84088163007403485ed0da901e6155852f1829015e48680890f0204ec034801d0c3a1094071891d122612342f682d318a2243c46e881f02be13446ee88a903be190c0aa8781025204e43ac886b048a13cc2b98055123608dc4278a5b03ee1c7c0c38d8f15820884309835902ea05c405e82b8803b007402b80b100f2273448640b1805e05ac0ae84f301620a4203cc05700f2027c1df825794a2279a03cc057003a01e40f1ccad122501e602b801d121e0d4c034848d0bea078c3c0812d027229843ac8ddd10d601e4136891d115225b448b41e38bea01a4246835300ae00740f7809716762944549891d035a22a404380b91b1e213c08e876d0ec901e604d892909f2081c5734057803a246201ec77713e209ec72d401d80d20b4c00e8163013e3b5c528815d14c222ec0d680b9073e0efc1de88fd107e25347558dd90f9619a4676885f18b21cdc0408dbf048a09ac02d81df07f2261c02a8057085e07dc32183cb0e3e1c9c0c38a0513a208843408371017a15742af82a90aed007603481f9054e024404b809b108200f41cf800708de23f441f895b0fe60b244908971091a135c3e485f7129a070c3e58129027221f458f8987086e095c5a0877b0efe29143a7875d094e05ec6f883070972146c4c2855f053608dc115801d17ba22ec0f180bf00f111be153803d0162001c04d8841012e01a408e8b1f0e5611bc09d80110b6a1ed2237c2a7013600f400380b10e5601a44208b1f0f5e04741e2839f012211bc2bc88210f930b245fd8b9e8e572104494862f840e0a5227fc48d09ae36e2237c03d000e0a9c04d8841163e04740348bd112be255415785f5091a135c25487a50f4227443fb8b0d10aa08a411b88bb12ba1a54237403d854e13fc053803c8af325d464b896e89ff02a415342918c5e1754148403d807a13cc2bc403d854e026c420809700d220bc01e84ff0f9620b454b44ff905e00f4153809b1082025c0348a71163e13fc0af8ddd10ae023411b87c902721cac4af8e0312a11cae39588430fea10dc4ac4857854e025c422c9cd011d210e64b8b5f12b913fe54b8cbb0f92023a01ec2a70136210458f8b6500d21ebc153809b1082025c04882d303f223f441f895b0e721f2c4c382c9025204ec54b843704ae25c4268877b0efe12345a085f7148a1d742538df1097213fc2af803d03c60072417c2a70136210404b857904da0984103816f105e13e41a48dd71063102406b8bd6905f0a9c04b8069105a2734538862d011e17ec11980d7081a10bc3fa895f12a227d44ba47f58e561fd45af895913ea252a3fac7f513ea253a395c96f12e61a4c395482d8f9604ec21242a794a206b40ae80b914a206b415388258422204e0ad8294854f0a9c4ad8813038625341a98dd918b2261c41f88fd073e01a412284f304c2015445d882312fe2d3c4b8813f02761bb443e8eab03be217c0fb871f0e4e061c4e88c1b00e5208e27981d114a206b41c58bb10312034c3b44813854e335c1e442a7873e05741e282a7023905760ae802f09e60842153ca51035a204c54988bb14c201a415381d315de13e40328d91028205bc11981431046257c51e89749047208c42a895d07f2077c34a8d60904728f440bc2cd12e50a9e52881ad1026298403487c9102e050c1538943104334744a84817841e07bc047481384da2c7c0b48c76854f2a4c45d8a6100d20a9c4af8a3d195a25d2153c0690f92204c32182a7059210dc35147c98b7a1f240438c42902720b443142a787f201a43da895912be01fc26d82a68fbb275448c4769807611ae18d846a8e63155c34c8a110c4a17044fd42e58c4a0b945f54621846e21322dacd7b0f1115e614a8d4f108115d61d582c909ba182c33187df0c4a16cc2da8c7f19cd142e2de80870c6e2844008436b85a6314404487b50f021b543c4434187b2105a097cbbf129901a6034802f02d61f742ba40699042047c02280470e6213c4268809d10260d040a98069106a) (ReplayFast.packedGroup 6 0x14fc01d41ed82aa2482035c4f5027622ec00e88d70376261c04d83851bb23b240f6802f03aa081c0358bbf079101ae755885f017201ac09785ad07f2144429e89d3130907b61068097124104ce0f48dd902220074099800b1d5608ea099c1110f9621f449089711176366c099801d11ae06ec4c3814b01360e1476489210e1a15443ac86830a761a1443e89710a4617dc46b88bb036e246427081f3130a08ec0f6848f1b3d07b611d89711232138443e852311ae06dc09081ed040a180c209894d065a237c58741f38afa1aa431e8c8283db15f411d8205082619bc1a3854c83d3376400e88d70376261c1098ddf16f5072e3c789b90ec904460e5801d11ae06ec4c3809b0f9607bc1098ec9117600bc755885f011204bc08886ed05c5072e0058dd682d70c8c1e38412822305ac09081110436014c0a781390376072c56982ff02aa1e220b5c16b043606ec0e580b9023a261c6ec8ec88397025c09c87cb0f1207a4055416b82d6086c08e81cb02a605546eb41cb823a24640e1894d0272026c09f89710f962a640aa416b827e056c04b8139039605ac0a9816f05ee0bac17a84f1036b086c473416b82b6025c09c8ca702b6025c09c87970136056c0b5809702722c6c58b884482d7025c56e4169824220c20afc523136a291c0da415d860a30ec0a0c531193504a606080bd0aed037e3578bf68137026c04f8a6101be0b4c0a98b190541037e0b5809b02be0ee41df839f02ba050406f809f073a10bc07c81ed010e1bb409481bb123225344c3885f154a1a1422988bb149a05a20f6c09b013e057c1df8cc101bd05a61fc8103163a281c234897f0d5e0cb42b0816882d7026c04f8a610bc2174c2ec83670579057e04d809f14c2057c58880990545057e04d815f15ea0b4c0a941699d6226120afcd65013505760a0809b013e0ef46b28af5029e054c0ad805301f20b4c608415b805e048405c41418136027c2168a61025213041df87ca8253086c06f40e381fa340a06fc09b013e298400387b7000e026c04488cb0bf2021c4258b1902a610b41b388c505a62c441cf83bf077a235c1fc806901be038c3f587e113e226e45a340e3800e234402d879b0d3604fc4dd88da81bf0abc586877313821ffa058c17d0281026e071809a815311345238dc88137026c4ad84f912b2243c27880a912aa001c46680b110e6148c49887a70f4227c43fb87c7089a04740558cc50bca25743568d5b17c102c609c87b502be0552055c11d0c59026e05489550136001c466890f015602c424684d701be04e43da82131162086c0ef895b197630744a140df81363b240178045121e02a44aa80e312b6037c4ac85611485038e00384c481bf32bc65d895d12860366010863e81630b4400388cd0ada20e46cb40ab83de07b43da40a9800e233410d8cad12b5026e00388cd0d2e257a034c4dd009727a4003c00701520572003c06902b604a4003809f15ea2c641698257042229842f0839d077a09b417a8418800f056c094884102de134400e804b0bd601a4305800704ae024404b80ab075e036405882f50f6a18943ef8aed166a026a06cc15b025221040b78069003a012c055800704ae025c268813b06da182c0478481046e25cc147891a8157001c0ad8129108205bc00e861d00d2048c055813b084a038c14887e308b60f642798349081102ae0038257012e1ed400e804b074a025c04885eb06da01a4305808f0f0208a416488a7173e077c555400782b6001c0aa80aa800f001c0ad81291082012c1b6801d0c3a04c409c813b0266037c07183c90fc60e2c2798bb108d600ec11b80d90c0e104c195845a81bf04ec0ad8129108205bc00e80690c3a1092055c15b025221040b7801d05ea02ac0b480df0fa61e2411a8699028213d400840ab873e056c094884102de134400e804b0bd601a430586250fbe281405587b500d20844122826d04c21e244538beb179a208c0084169803a1a44352878901c600420adc15b029e06b4317816902d6080c130826d09e6053c0d680b902b6057c0a5804b06da00740f98a43044616f434886208447007430e8069011e020412082c10c021cd42f1880f095e126c33782db078e00320f9c14f035a056c00e823503122ec40f986a707161ef20f9c9890d361a641c5898082d305ac130814f035a02e41cf801d009617ac034860b02d207cc09f823512e622f426a89b683e7012c1b6814b029e06b405c816b02d21884047808109e60154101826104da09141cf815b02be050c00e85eb00d2182c52182410582180439a85e3095e126c337825f03e6088c406425f930622fc5998b9083e717ac30581f31172088e26c873083e717ac30581df0c8607dc508871f0e4e20ec47c885d10f6061c50289d100e62b040cb867b06f205d415b416984c209b4122839f029e06b40a5801d0bd601a432a8451048216f4285805707ee05a20b5c14f035a204a096c85510c60b3443040578c6e35b2025c01d0096292c0d6812d00ae1f6403881ef012e17b405c8c59010e214c4128951073e209c034801d0c160914279826100aa22bc0ef827b0c861c7c4ce8a11030e28143f0894b0442030405e81690d362fac33c81970c4a12dc38c848482d30ef4411405780ae04b6096883d152d04a61358d3c80af015c0e1808900d2058c17b87b50252074c0e889250022))) (q (q (ReplayFast.packedGroup 6 0x1ad4312410b8a3a1c1408542e185c234cc16e44bd8142152c5cb8312897701944a544b7930606ec31344af92ea06ec46844938c62161431544818bde18dc2968660847308e40ea447f8ca6099c345446f801e0034150440f9d56217a116c22d03a9068e48d81a313020cdc34f838505a2031421b8671074e0db41a9881d12e617d41578cd107f2213443041a3923611ac21b838505a2116c464889f0c3a074c47d856f0bca174457485ff098e07744a78551035a0a54122840f10061a0432188bb0452068c430446b89e213e464b898088bb01ec6fa445b8c3a00720a2c14503a9078e22d81e2827f04fc0ea445b8c620f1448685f107ee1aac30e87dd06a600744458cd5177a123428f81dd1bf227b43fb863d0eea22ec3b28229109d11362d58e1908830d343b5804700ce056654b8158840b081416d8b12840b313c10288ee88731a94293858a886b124c28343d3841e0f4c345443389ca1e6a216c1e504a62b02212c3f70be21962210c61705922bb44e38c8111ed106653487c4881f26e40f0423b8d1a08ec344440b9b1207520e7c1cf03a90fae20f8b6e87c718dc3fb87c7100a19642c4867707d2102a1e9c35710810f3e27c8cd48717089c0ea43598a4608be11781d485bf36646fc41a183421a2215fc74509090ae61d0836e852f1a7c63e428d8bf2068a0cdc23303a903660c1885f10b2036443085fb109e066c4318b0510b2217c2fd857b198a047419b839f0bee215410c8bdc84c3148c0c042198592134c24682af04c21dba0cdc0d910c2213c2fd857b0336086442a823581f6331210ccb3f0f5629146e48180833717ec2bd83371576060206cc21d0caa09040be819b10c60864278857b0bfe214c06c884e843318f40ef8e61091a147c2fb805b109e0b4c076885314621e7408e828f0df236841a886c081db17fc076419b83be10743fe89f10ee1060e0038217108d060611a81d4828b089c11a88bc82570a5c25d82be80272bb41ac86f907a6113a001c2c90756123430585e909c604ac00183cf051a305c3ce87a7148a004c10c89c70e2a1f8415c88090972189422e870b03361a743dd8181030a14042b1412b85920eac246860b0bd2138c14684a90f3a1e9c3d28a450432271c38a87510fc20e2c16f88090972189422e812b0dae051434e81830e7a37ea146c48d0c1617a427184a9148a0a343f086a087b31c04324864b01061b1a1ebc3b513dd0f4628d852f0a610f3e2f484e31bdd0e762198ce8833b0fac1b74199833a23a20a4c19902910e2e15c82df0db61c3a1c3c48d114a2e2425c819b14d6158c3df87b9086a14c21bcccaf13010dae765834c86c31fac3f089f1148a341a1a1c217066b001c445432b83722b32183c4df09590bae5828d18854f01ac44e40f387c603cc20b41d5854e219410b81d485c7040407f85ba85ab138c3cd8c090fc10af62c582bd0b110a6e160829a854f001c15342bd80c216ea013c0270d76104a15cc4b9097a066c0a442a790d2086c0ea4105886619040828e1300be049c083429b8c020e1a076c0ed0c590a460818aae84d7103c325836110a1075643e82a703aa21f413584f710ee123443584f910f63abc26881bb0aae21a41488123139a21c43cc85f5053621fc28f86370d261bec26782b783622cba14dc5f5000e2194308848d0bf608ac582886710e6079432183530b990a4643d85570c2221ac19b8a570d3e0efc662887f0a3e008431b88711a163222135c87d195e21f414881d510fe0a6c1358cbb10e109ae13588810bde128c1fb886b0f3233541d6887306a610dc4ca836e854f09ac440429b90ee32b443e41d590fa075419a887683ab21ac43e86e710e217d4278829103aa21fc1fb802110f6059444081bb0d2a21a42bd80070c6233542e88b691c3e21cc26384370aa2278c6da42918c7e21f20eac87d0bf60752135c9cd195a21ac438887704d613c40b28caf0c6221ec43f8021023909ae6568877139a21c443582d304d6174c2fd887f052221cc37a8cd5004213e443d429184d617ec43f8cad10ee21ac4e6887107460d4c147887b09f218c45ef811c851f135c2468ec684d732b443b886b09ae12344e688710bea1e644e18b050c5a21ec439839f023a00841648353066e21fc59282619c7e30520eac57b10f901ce34981d4806b00d401981e500e5097e12f822107a20f5c4d1425f8e5a061c37f87f1079e198212bc7a9117508ee32884168447202439487b284230fdc34a8056841f07a423f82948407135c12441f3947222ea0f6c9e512e107a6092829483ab370c2b241338b5616b428484b482231bf4483406b826625fc1a18919022204cc4bf81e9013601ac4b888bb03aa050c40487b313e2369a0eacdd9003a235c0dd898701360e1416a81110266075439c897f03d201ac4b887f310fa22ec41f8ec9041e082c02a8091048a1f244a681ed0a2214b44c2860314ea10844dd41ed8bee077c26b82c9139224c43ce818715da33c41c6838f0336170c21c8be30f7d07564bf81e901360e1403589710fe6007446b81bb130e24640f68dd91d92083c0ea8349012205a41cf81c30f9225320f6c14312e2026c00e88d70376261c40487ab1372376476481d5069205a40e181e1129901ae0f6806b1bb207b40a7836309ea04ec00e88d70376261c764802f03aa0d242d6806f1d56) (ReplayFast.packedGroup 6 0xe9c178420f866216420ecc23901b1031e06380d882df1a9c0b7418389c61e6a0b7c60b0bce14b426a8a6d1351059630486370aa2154c3658245041d04ce322880081b3036442f81330436212a099c0d90306217a096c1af06c5036606c884b02660e4c09641338266007442e80d9109605944278cad10b202a409c873e82cb32b442c80d9109604cc30e81bb10c6214c42785f5003a217419b8021075a21842fd8b0504322152099c0d9109618740dd8863195a216400e885d01da04744278853198a18b431888610ba63abc278828f0dea215206cc1330c2632b442c801d10ba0364424813307160594427848d003a217429180ed10a628c43ce89c7167e215411a88610d26080a0b2ccad10b2007442e8133109e138406c884910c6194c13383d30cca03b442a88530716148c28d4133995a007442e80d9109204cc4278cad10b2007442e8021139a214a099c22b10c104b610a8846819f13ec51540c3863e337205bc3b50786101c5f6840d0d7627bc169856e80cb030c37b84e880830e0c16282ed063e11ec65b8408803b2bbc27c801d03f2010430e857d00ca06ec3138b6503a632ec25d8cd5073e047453780cf016e162c096881b0346088a096c1ad03a60564099802f069a0bbc25a8e18816f2d9408e81d309f200740fc812d052a02dc38d8abd089904b65b2811d03a613e400e81f9035606bc2268492819f0fdc31b86950caa0b3432e8955121e1fdc3ba8b0d025a0cfc0cd4065803a077427c80410afa25d46c88cbb0bee26244a88dfd0c7e33541cf83f7123a257c1578353115a0dba00ec1d9019e00740208391180218c200ec0cf07221874032863111f60efc00e80410c3a22842c18c40819f15f4067845b112e222c5b283c5077e2f3c25d40cf8c3a033c45d80410afa189c25781bb091a228427c809b1b2232ec4c4895106a60f3a067c0410c3a15f40b28627095e06ec48288a1019e13e404d8d91197626244a8827512390596020838b0456116c45088971116227c24686950405052e4e6895081bf205c4ba40419b2215f40b78627008213e404d8cd5175d0106161842915de037c02081d90afa05bc31381651386175469283a10ca617e41fb814b09ae10820a5c67504262dec0a58780858715f40b7862703b20104161835315de037c1c282d111860f3c48d8b1b02c90f3e0ef85f900b61abc31e83f713d90b0e16183cf0603026c44942c38afa05bc10a8626844725741df830081bf15f40b7862701be270c2ea82c304262dec0a5879681bf270c0208223077e25542be816f0c4e187445d81d901be2ba2111c57d02de189c30e88bb008207643168ae90d5e18f410a8897169a39a2020c9cd0afa05bc313863309f233546c8894f195a250c0b2890d128e270c2ea861d1d9201044eb88bb0286088a020c653121a07645a6804104ee07ac5528b7b12861a2c0488143085e2d020ecc11d16c900fe0008409085e00fa0b7c1d303b105660ac816e847713fc31a850a83b308ec0b284f903b108ee2c587e3009a34a42b885cf160a08ea334c6ab044d15164088007103104ce09982948a6f001c46d4447852e111c44942758c2e09d2210c353091a0abc2108abe82fb17d41578c0c82d305f40b441d58f82075209ac17d026913b60be8d80807300e40ea44b782fa290a0e0c1c103a900ee0be803a831b06340ea41c9839207520bcc17d02f109060be824088a314dc0ea44278a8a07520c5c18b03a906260c481d4839b07340ea423d82fa08f21e9c67f07a50e1e1de840c86f306bc276430384362352113c22712fe086c46a8007062d08ce22881d4844f08cc2fe85ff129625bc113889b0136245c58d8392844f089c10a88d4846708cc2a7427585920e841a983f70be20abc26b836f0eda1dcc3ba8aed138e1d3c4e087f711ee2b0c16e8a31084e0c0c1c34233846617c411388d50c3a12dc47c857b160a32b4315862d122e25645fe896f09a20e7c08e835305920abc24686af07ee0dbc3b687730eea2bb44e384210e9e1fdc47b86351586109c37983868467089c30e84b713020de42fd8cc50c8e35bc2bd8b05195a13441cf894b122e25644b783530a3617d4157848d0a22108453a876d1c09089e30e828704ea08cc113885c8c8317e42028aad06e1121612780e9090908ce1198275939a12ea119c61d045222ec11b89810c7a17cc11981d5122e19041cf811d07ee32b44b78b9d055e09d4330464194e218c44b784d109e20abc24689568c430474303c0010bcb2ee4206422791aa089c44d86410c0e25bc2f286208c8307742fc8a86844f089c303896e844f235425186210bf217943bb89f104f622ec76b822712b2075411583a113022e740114621800e25fc08e86210c5f29c44b74621823a18c4278848d122e0abc08e8631113607742688a5a8c2713c431f4607995a25fa2f2cb0d122d17861d483b30b9b085c2dec09b111504e609c81d48b5f16bc0ea45b5813622122c9c6090aae1364260458b835a0a522c2c3c3135901e61978078889f0b2408a868b0aa210bc67085c7089d15d626f8907133e29da2b1c1e50df1157e203840c8abb13942f6805b0d32265a2a6c3610c49146e246851a8a971c7c13d454189ea33f228dca310a1710843ce45078ac216a2280c5350a86020a279c54103a906562c981950b11133e1f48c728983)) (q (ReplayFast.packedGroup 6 0x9c1ab828b00a616a43428aea81e3000c1a482e90c8e34241ab861881d7071c5da40038c8e000c07580f105b60c7c14f81a106c503c615180f1135a0034007801d194d06862b881a10b5103c6001864701e103ae00182a30c8e150c0da821b07a626b419180ea836b000c323801d16a203c619183c701d7103423a80ea80070a8c323801d0afa03c4190832303ae312c0da8543084e3124007800d1d160a9415081c30d8a1acc00188f4836b0a0407881d714ea191c6258655036a2ba41bbc21b11a106d600e86470e0206d41bb43e1843625320dac01d01e20c840da842f13ea27a448c41b5898a256a078c2a30c8e00741f0831f06920eec68486870b2e15c453a80530ba603c41f381b51359116e24684d70bea0abc60a400391ce000c73f43e18c8e1a2c15183e108b60f4c090841288b70f84151801d0242104c0b582db0369111e1ef894c87c30bfc151801d07c20f1c16d842991ce108610b8c0287c3191c075841287a70f1c16d89ac8547191c2b482a30d0d0f1600e83c50939000e1578002878b007410b8b5686ef253410d88ca854714d42b483570a0e0d5c29a864706ee0d2453a80530ba23542008cba702960a8c15082a5003a169c08e86f500221e5c3da851f0c621e04268851b09e10ede71788d8875322144488215112e123c4454397910a2e9c44843838376235a1acc2c90cc50d462f386a50aca139453642e585161f8a11dc3f71bf1064624684d5074a052c11d819085970ea417240b38166052a14bc36d052d0afe15785f703ee296c39385c713a234b214bc0cd0946023c00580b082fb052c34b88d5118a138c10b88850b6a0e14168817d0093122c246804883c7368c4624199842e0466003889e81bf18740dd80df100626e45228dc902321d940ec41198bf62c140c088cc81bf155c2fd829701be2c1441540df8d3e155c3088679052e18740dd80df06b2148c45d8253030216d206fc69f0aae184433b843b0cf20a5c06f84d3091a18443ce87a1138e1f1c59e81991a422ad4165833d057d037e2fa89b480bb13c44f2891a80b3046406c4043808601741df811d003a016448989550af213c465780de80b304740a5801d044e1a7c02185f918020efc1b6861d00b2155c00384f7076e077409f81e3045622ec3218c2b088d078e08e83bf0c3a0d4464b81e312350d463ee895d0a4e2832062cd71112d017600e862f067e052c062869300ba18dc021861d03760b4c2ab8a7111a20d4458285d303250d4630e81bb11a200740038a2d122625541a983a305922ecc217862104f300bc22e41938d2617c431b8395085e309c40189cf0cb62f5429384050335027e73280d880bb187402e8a71095d017602180c507ee007433485f1029618dc02e85d30bfa25bc4898337075a064c32c8d0f0ffa10bc21b89f112aa0e5c04f889703ba09d62f881f6832717f448983ad003a25bc02d88f110660fdc33485f10c6e149c2928515000e225c0c987f10ff628143ca81270b0230bc028819a8327298c0cd405d87c2010c062814b05a601740a28193137e244a0c9c5570c220fdc00e86690c6e0eb419b8a25085e0e541a88778828b0074113405d803a051400e866904ea0db4760861107ee17c431b861d0376155c5068337192e136c2938a25105610ec13c8a9507061fc43fc8a050ebe2e4c2c8819300ba16ea1c1c01d0cd22f5213cc637142509d61b68ec1122e243c5bf8a02828b0b344ac40c58c3a2ba43164043818a080c0a5861d037600741138043129e232c582857b1286243464b811d0c7e29c44a38b3f0f56291413a81808087052c30e81bb01960f14662814b018a016c1e2801d044e080c00386e7113e155c13c81450c86094c5828cbb12ba326448d846b167e022409187ad1bea2014021862084f31b9c00e8227160a32ec4ae8c991a8e246a101c5fb0bfe253a062c14b0c3a007431b8203073e0f141df8e1f023a24344a58bd10cd20cdc21b8c9700b238d40d28d0f07fe03640628b168407052c30e81bb04f2080c465814b0c3a06ec349863714e2234428f841d0fe21fdc3fc89c7140a1e843af861d0376016c40c86e70aae12342698c27172637240cc82f181ce0af2101c9cd0c62052c13c86930c3a29c4278890d128e1ea424688bb04060e2a13cc01d0a9d09d600e894b14e213c46e4894684c317bc364414b85e2261c0a58275042a236c1788987003a260c2fc8279131217ec6578289198a24746568b050af613441cf833712ea257c2468261055e343213cc5f904f20e0c48e427984ea0bc44c381dd195a18fc4ba84d1123a0abc3c18a5a8117036413c808a872314941fd8df88337066c06c438385e2261c00e8983004225d41fb89bf12be1c5c6fc8527027d0bc610b8274851f0f1c2af427584ea236c1478b36845b08b406c428f84ea0bc44a8838313120a3c00e8c01044e29c4391897485e3228417889cd00d508a611480d887072284178806b0bf618b40038c008587023406c4087810e0362147c2c3051d08c611880d8851f0a3c178898684c7098c06c428f93121c1c4ba8613003a089c147836f89a6147c447433f89e218c2147c8a105860a3a178c8a1043614da161c8a10a6e228410d828900d50a3e4c4827511b638ac10d801d00d509d600388a0846b08dc06c42239a1e11c406e8106843317cc20286c88427) (q (ReplayFast.packedGroup 6 0x10aa0a5c68f029511e6343814a88d71a2c0a544618d12052a22ec68d02950d5e1ab814a88b314ec0a5427184e2052a137c26f029509f613e814a84ff09fc0a5445388a6052a22ac4550295115e2a3814a84cf099c0a5426d84da052a227c571029510ce2b4814a884f139c0a544218d0a052a13bc27702951046328814a880f193c0a543eb8ca6052a002c5f500090f8e34983e287cf186c242415d987a057212fc63b04bd0f862d9899887b30eac22b43d38bea32fa1c3c6090981057e269815e8027185c00942d58bea0b521b5c5e90ead0ce62f8833886c3179c68943598bce34021aac61706b10236306808c8683007431043298bee0d82191c3a30edd0936306824c804b17c401241a98c1a06a2190c5f10c3d009e1608026830717a40c143078d6210ca17fc01d097906761aa819c85f7148c18342e98c6e1b2a172c6010a190b6e0c082968523086c14842cb8c060faa147c649051d0aee00e8ed4856b007476742a5803a2d42151c01d0cd10a8625d829781ba232a148c2170b690a3e29c89da82130cdc35b81090296191c02d83e914ea14441b987c30f9e2bb439d88f7089e118455141cb87f2072c14842819232007448b426b907e007441d42698646052a12bc3a71639090647e801d11f108e60668240822b178c0988bbe81bb0f8465689470436253400e894b022a037411c80a9121908e610d894d003a252c08a89470512253c103c6ad06dd045610d894d042a0e4c44840dd8436251c4a6801d12960374270890c81bb24344a689470d2e052c08a855101ba253c10186470472036410385110cde0fa4055805b129a00744a586b7066e040c2bd8cc5160a12341cf8bd108e20b24672878c840f154402d894d003a252c4a380ab0d6e0cdc2bd8cc5160a123450f82c917a1037608a8551129a016c00e894b0d2e052c4a386550d5a0374055863f0ba63abc27886f5091a250c1648dcb097104564a686970296045408e862d0b9e1a2422c8269024200bc0ad807b1bea081c12b42698d2e052c17f863284af04e43ec821502aa224208ac94d0d2e052c12b894f0406191c08a868701f22c141a0818b0cdd095e4a6801d12961adc34b814b128e18cc6d68257072503764a3894d003a252c270894f034a0cdc2c48af10f890316190814a80870314292851507fe010c33886ab0be623c41c588b5122618f45b183ad066e381c3fd82830f2a159c54a84670f0e037422240c587fe17cc6fc87fd0fee27c43ba8765013603120cbc96f0d561954003889703ba20cc1438b9d046e25c402189cd128e244c1fb83ad066e37e43f887fb030e1e5454a846701ba10bc23f88b5048218f40668197048a0ba410f805502e2041a125c21712e1065e2338471085e03f4346858f052901960cb8065044108de10b8007112d07ce10b889703db001c0da41c1849616fa0d5c765161a1f720d0c36b0b4505f62a981ab0999015e1fb805682e7085c44f40f187f208d2050c41101b1009e38085490a72009a046c69b059501362f389628083101c1c3403d8aa61692001c003046e00f41de8041078e007402686ed014202344b8895b123225340f0877701e207ca046c0d9009a01041e38003030200740508217000e0232078c22b000500f600e8041078e02840018181009a048c147840d068a0a2c2048349046e00f402987e304d2036410b808d8342224201ec6ed12e2256c48c894d007a0782026c01d00820f1c05081c304d5000e001814b0d2e000c0a5801d00820f1c050804d036a0e0c14088ca809b070c001814b003a0e0c02083c7014215f4135804c810705cc0ba85c4809b06d434b817d1195010607880410006052c026850101061c04326808d06c61b940e040f18006052c0268501010606f41ec831f03861022020c00302960134280808307b20c7c02084ef0b59020e001814b003a01341c180f103da15f404140f18082007405086010a7a12641cd82db037a33f2020c04d0082000c0a5801d014218a40de80f08107052c0be81b48083000c0a5804d05a60a8404186290a860a5c0f686030e02176415181c300810a8e1da8a0f014e0a7a14bc04d0006052c14b81b48543000c0a582ef0a6a0f640da81ed052f000c0a5801d07060a062be817c83db1a5c46541b58d2e2342026c01d009a13440da8b5103a616b448c831f11ce0ca44fe870109ae03c44b841b5809a00740da81bd014207b426e84d5122507b60da81d3009a13444fe81ed0b5a0c7c01341ed8afa07b20dac04d0afa06d44fe828103db150c0f68a5e850306d44fe81d3009a13442d68313063e39fc0f6c4e30d8906d60e9804d09a215f426e84d5170e16b4489831f01e21b12094c02b0d8501360268129000e060411b80d90a6a19243808217112203c40d0c297112d05ae2b58d348253013429a86490e0200744a6806b113a27f40ee891903da03c629a82ef093618042a04005855e0ad415d8004809b007402688e705b6028411589711176077c091829f12320e7c0e182bf129903ae10f822102e204a2026c1a101d60c7c00181d30b5a16a427784b50856013417240eb842e001c5ba4027837a070c30182fa8007007400180eb004e0d5c191828b16a2048c58f821716e9009e0788003004e11e468440f18cda03ae078800302460a8c0b580eb05b6007447381a1800e1082075c00301d6) (ReplayFast.packedGroup 6 0x2ac08e863f0ba63abc23f808701ae37d420684b709e503760e984ef08dd00461618109042a225c04d80110396018c4b980dd045a2fdc45a41cb80c625cc35382a312e10046084821b002104260cd88d0802325c40cd88d10586037408e806312e618b42ea85cf010e04e400840638212018c1bb4109880613dc32a806311a21a5c363805b12e22ba400e896f036e1adc6578b051ade13c426889551d820374489835303960cdc16481090efa10bc23c83790a12035c337440380c6234410d840289ef018c468821b03b219544b88ae90806072c4e68946839700744b7806311a22c1448981cb12a9100e4b8865515d202aa031c23700c50c16201803705520c141988775061513ce1ab86ce89d3099c23040638caa25c45748b05139a02ac4aa894700c608d2273c3c702460102266c64b18d9018e1158063116913261a983a50dd1131621084128983104c05985a888df109c2d58e19069211ba25ec277041909f613e820a826b04d410544bb8d7228aa0b3c123005e12dc0b382948903101c235446f884e12dc0e3839a8857031423543d78866143a1e8ce91044e25c42708918878b27344a7439b884e118218cc173000e086c46c42ff800600740cc8984848f08e409c41698fc608e4123834902d10a963f182390076091c1a48448853b1764208840708de03141de839483e7031423c4141818a0f5a06ac093028102ce05985970b3214242ca855105fe0c641f48003003a03543f182450342109c21483f303e62464152829d08910a9600e8003130a06bc0918597048e014c07c8001073e070c11c84f3117625344b88205855e19020f9c05b02e60ba454e804c834306bc2158159005e12da059c01d05fe000c18c80b301aa0a1c0d08173054a08120d0c01d05fe000c18c80b301aa074c3f18511130a227447385f303ba0f0c1f9894d031a18dc5bc8314831b000c13384b704720d240c6844881ab068474640b38a66114417c80b303e613442cf859d05fe0c6428883e9000600741e287e302460e6c1cf81c3077a2f9c5de80d5176212dc24083d102e512de138826f00a50e6e1228123000205a421780f900a609bc308848102e61a441cd41f388a2000c25b81d30fc616ac1a4824703e512064c2891912e212043d1817a896f0bfc1e244ad84362df2059c4ad08a202cc27784c9016112b60598003063236c2152c21706e9081610b823f11210686152821b0b0902ce2778319000600742798533093202cc09d81a1050e074c08982950b560d24123823907e6098c10288e7001a08fc3ec41a187060b9c15240b3838e02cc0d043d18bce18dc3488c0a876f36dc312439b9ac6013217fc01d00d6000c00382a5000e007403582e78436032a152c21b076d0a7601d818c851b2e9c6a4428b8c121a4431b836083e708e406b41c78bae104420381a188de131a0bfc4ef002e1b1c2138461030209c4145826f00a606842d58067096d02ee04c808e807b071c01e406383be0a3200bc1a103e6180c001801d0afa016c17f88fd107e25c448c85f70456060411a88bb03be018c26882a713fa21bc00b864b0cde14440fb83cb04a6190c38f8725030e2814388842d044200d40f3817502e202ec05f80bd030a16e43eb842f0d02319417383fd0dc5005e00e89fd045622ec12981d303be190c0c082350bee20fc47e805b00060a9447385a505fa15440fb871f0e4a061c502842d044200d40f3868102ea05c405f80c10d9a29ac2dc801680c70bfc0d0801d12e22464153822b1176077c0c082350bee007441f88fd000600ae0fb82530c861c7c3938725030e2704216822103ce308c0b880bf017a03042dc84ad0a5e05fc14e83d10056018a17fc4bd09760d0a0d0c00305820bfc29e839b05ca13ec0d044bd93fa0bfc11b44bb846a000c2f6869b00b6060c3f589f1096b08ac257c27b041112a62778af883e715f40f98343050107ce0f9801d129a0c4e10b82d5800e22420f9c01d0626070416a81f312e10b560018235161a1dcc4e0877713e203c4157805b04f607dc2e484a91cb6188c16a43d189d215dc1e88c62893b235400188d88923234407d88d70d4a138c2f483b109221f8402d862489230abc07d88d707621242056c4270159116e1348378884715442ab83e387d609dc23042f18aae1fc43fc89c7140a1d7c4c98c2705e22e4a16fc3ff05bd03ce079846a82970fac13b814a867f0b0c14b40fb81f62dda050c42301410c8e2a8845c85730d4c15c40fb86462c144628cad11a2189c2fd80fb0042236207dccad11a223141578323067e03ec169848d1b4617e402d86270ba617ec23f88d90aae147c6e087a107c50cfe1918cad11a2231431384f1195e236401080fb0c610c8e4628cad11a2189c466832311b2008408e8b1b067d0c8e4628cad11a20e8c02d86270bf634ec055857b066e0b241918a7f08b511ce07d80c508e6174c3188eaf0729121609c87b6821b0434337407384a601ca1bcc47906f211aa23fc0c50ddd028605089ac88f7021c3db40d9881a11d406c80528237046c1f9841285af10cc2d442438d3e0b5a066c0cd0485106e06686e4821b033420d408f819a023a01dc0cd0075036608680d88237046c06c42f385e603621f9c3f301b1035606a80d881a7034c06c40d781ae036208bc11701b1108e21180d8850b19c4142442b8ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x34e006801111b200fc06983ff095a0a442f081e3026a00fc35387db06c21f7c31e88a304ee081c46240d391b200fc11688a303be0a440f1803f0bd21c843ed4073875a2d22031c4f1195d003600680030d8e018c003812300e6070c38081bd08120c4420680c504f20d3a039c063002201cc006400f800e048c13c83bb03ae003a039c11b045608d410481230302001c00182270d8e047427380c5077a07cc03986e10cd6034c0fa411d800e048410b88911a0a222a08dc22b046a082409181810512001c08d894d038606f42068357018a1b3c13c84b6823717dc1448003044e09ec39289c1120e2462072c45708c1034e6cd8458801b018c003800c801f04942248413063600ea006c01100c600340b9800f130a11cc4ae891b01da253c0a28d050235003e4c2847304da047425b400d801a018c007822703a61f8a007c00d01ca018c008800f01a608e408dc1c90fc5034e3f183eb10820d5c235400f89be1a9400781b1039221041ab845d0aa2106421c400f818e0a52006c00d001e018c1338238801f018c25b8271001e0d24420812503122ec2007c0d300c612dc092826d01ca004411386a509be147c00783bd08ea1b8400083e9065a197c3fc875f0b12154414e8478801f04940c681ca801b034c03184b7024a09c4420826f04da099c0728011041604bc1138257069213040008413023610cc1cf83e905e6098c3f788f3001e003431e8c750f0104be09780d9877a035c06c418d824a091a069c0d3084203140728063096e04941368267002206341028226848f070c13c420597e2082431e827d0fc906361388841096e0d240c685a88397089c352823307bd034e03184b704e20314092826d04ce03940978227069221040698bb0825f066c5f8812504f2070c04ac2170686224404a88828243085c18040e581ca018c0e5826502460a5436781c903a604844ad812f036b08e41f5846a825f089c0918011123234144a681c304c61032090c123052a074c57583bd0bca0d92072c06304ce22ec25b81250022072c132806b0242256c1a0827903862534102801112320d4c153861b00c6099c45d81e50c7a17bc0cd852d01ca03740da41218022018c0e58265096e246413388bb0c7a17bc1de812108ea089c71483e901ae19843fb87750f420ce4123812e84cb001c132846b0b9e02aa132c4b708e60476092811d04f1072e1ab806304ca00440318357000e0d5429680c504ce12dc45d863d0682049442080110bde09e40e1811d078225344ad891917620d4c15781cb080a034a1aac01100c60d5c132838b1176031425b812503360d04102c279038604744a6820512310d06092827d873e09e2132c1230d9d095e26884d508dd092e203845908c108de18e829e844b366c45d420b8336018a0c9c40711cd018e0c98062840f07ac0a1883480c7018c076819780d63a32031c193052e018c1c2809b08e63a320c9c21b0325018e0c9821b032600440cb809b00d605141c98b1b040e018a0f6c42709de16aa0e5cc5b0cc1065e0c980111d1a18fc278821511262c6c44541218242199a0c9c0cb0022065c46c81690326026c14b88c5000606d66828226832f00440b4852d052e04d40c9809b009300fc1d28353070a00442f488c505a2138c24882af11aa01241e984a50f3a29143f086250cae0994056419396fa00fa0b4cb77007e12b41488011118a00fc0c8815582a60554242414f829e09f209ac03f0c1a183c2da40ad82a602b2096c42703a9042624888c48207180c2ff898481f70fac1f18277026a0892039c6c7018a07cc206812d08d5018e48c80438512246a01fc0fb11ad00460318973002200fc039823712e20074021814480e706d4039823712e2051400e803f00c625cc0088043939a065c021894680e723446e888d1028a004401f810300c625cc1ff81cb1996244c10a889701360e9c12b878d0f1e0e4c4e784db0286299c45a403f821200fc34b807282b7070c0b44109912e085c4898073036a25c4031897300e6051434986370022273408e80ab128e18c42e98e0709e23abc0c9895480e701cc4b88109046e2342084cdd100e701cc0a280ed12260e4c00384db0022251c0318973080a332c46886ad013631cc1d18e0702121db2039c073112d02961ab80a480e7092c0088063199625cc02d821501da251c202891308e6255463983a30eda28b408e863f15da13c447b82c9085e2e7c1a0809102b5004603981ed002100fe00388d0802301cc003801111a2086c4b8814509da018c4b9801d173a01cc04d803f0396332c4898337074e0e4c26d837316721f0c084c63d028622d201fc07300c625cc0088ccb007e18dc34b88d1046e031c4b8801d028a244c1c98b9d02121a4c26d87f1151228140d88b2f172500fe039806312e60044665805b06ee234410d89710136016408e89cd003a05144a38b9d0d5a13b43188913072613441d182c9041622d431e8b39065a00fa105c42302861f0c623414383d609dc25e820b0122050c1aa4377818e09b414a81d310820d5c235845d0bb6101c492883480e7018c4b98011112e01cc10a821711a225c400e81968213018c4b98ccb12de2e7460740738212225c03189730022332c10a821711a225c40a2811d045218c445a807309e1042644b806312e6004410a821711a225c408b801d032e) (ReplayFast.packedGroup 6 0x82431e80a786d60d0a03ec04b016200140398013001a004403e8013000a102c006807307fe0324008409f82722efa03ec145044e0a9c035894d039e0e2c45d807d023e06b40878293089e117404f84d109de0b4c05e85110b520d34176841706be0ee40538398817b123431e83ff01c9027e0c585a480fb0e2c45d81dd039e09ac120805b07fe17bc14a8245096e0154017809f09a213bc246828101e614642958d8d091a18f42f78187138e01f4110821f017e030405e81770aee0d740a3880881e718f4072c5ef16a502c60098005081601cc00680110162089c28f8e96816300742818918813f02b40c5812c80e7027c03981990009027e04f8073015327344c2409f80260014006801100e6253c0cc8021071622ec0ef891b09c20472039c01303020012025c01303360012010c985003a2602009c0730096016c0108013000a003400885e1013e3a440798198813f109c11c83eb09d101ce025801100b60084002800d0bc201cc74882270a461ac405187e5033101ce2f0811700b6074c14a834304da138c039817280970084009800502fe3a44008805b0bd2003411385230d6217842a640218042012c0098005001a0044003809f028a15ec27889cd0c62148c2e880cd073e387c0ee84c70aa202a4101890d054631a4270833718f102a62fb85050046246a04fc0110bee004c002800d130a0a9c0ee809f11760fac133839b044e2de4634409f87fe383a010c04b013e0514009857b0bfe13c400680110926053404387810fa600843ec409f8096242c002809f130a003470a80108097001472d811b03be004c363806301522534301804b002602c4098837b0249012e002894d0d8e012c06982d1096e0394125846b035a014c437829501ee214405c85dd02c205b4265404b929a180c3638385009502a600885f7001a141448c404b9bd2214408a886e809310d43d682548027001400680110026012402540738a5a1a9c054404b800e182c26a804b076601cc10b80f3113d01ce1d980070452085c441816f113d012e10b804a8093004c008800d0296004400680050026089c11a83430092085c36380071122180c16580730a2213343378c03086602241be82f7094204dc2f14073800a001c1158bd30022004c26a85e9178101262fb83f90a0a172c0394013801a00440098dc90f4a1e844e887f7009231a4097891b130a2c341e2412f800a004c02480110456366c10440498022012400240cd854e222c44f89cd00422242009c011000a0034140824104d6051411384d7054e074c00980cd130a14b41ff8260819b00442fb800d03ba00140e980130a0a25343638603059601dc6f38511019a133433788e7022a0e141bf80d2822b25346f48bbf0942045203bc0110bee01e2009c1dd09ae17dc02d848d022e08d414a898504520914296817b1176097c3ce87a10c7a061c03e87f7043e08841c0866102ea01dc1fb846507f6159c00986ea823708d400240d3800e047c13c40918d8e074442084b701a501e60ee86fc8093366c04f4005801a00440028091118a012403c8337007e1ac429184e30bd204d418387e10fce29143af85890aa200fc2f48217094e22142da848b02a604ba03cc8c5007e1ac400885230766046a024c227001a024401f88c5076600442718049000a04d407988d90d8e01e41cd84ef084e11e407c856103da38641a6802f07da2df2079c5e9026501e6006809100920014363815901e60a5a009c9c710122bb40c3848d059201e40f2801303fe07ec1c6838f0b860d6c231821f182a0acc04140f3807e106c10b888502c607ac13b80f301f5056604888c502b200420afc037065e0c2a0acc03f05220644256414b8d62148c2f0811a826714b435383ff076d046e2f484d50c162c82069c45508d50336363866f083e21bc1a682d6815b2adc0ac409184360014008800d0092033404882971ade006a048c09100c6006a048c5f7042a0a9c0a286b715e6366c0af888b084622a2024c2c30022001404881350092003414b80ad11aa1ac42ba88c4815b0a5c00880910092085c44285b5070a23141688b1b0159024610d8049809200fc00e801a80930b0c01f8005044e06dc00686b70022012414b848f01a60a9c031888b17f2108c11240498122086c024404b8096222a024c09111b2012419f40a98bd21e7a024c135002200142968291009212b2048c03f023600fc002800d0022034c15380910d6e1b9c054836f12350246006800501a6004401f85f700b61adc14b823d0266026c0f582770742083441a80911b92057c3ce855115da1d6c0a54133800a0ea400640d3842a00fa002c169000a0034008813301a6086c15385f70bf635bc316829703561ddc11789f1095d04ce10a8168825f0e143864125893e178a069c1d9000b001410d80d2800b001461a8297000a26140698215113e026c0088d25072504761d682be800b034c002821b0237051400dc215054d0016069821b0022006c26984e101a6147c0068215054e1b9c14b823b0fee1dd400287650b79001611680051175006e0698011001a006c10a82a70a3e1b9c16f82c28037147c14b8219052e08b445d8215000b0a9c31e81df0a3e08ec3fb87750fe22bb41fb805b0bde046c04d838507420d4c15c8ac700360f3c0998005091a2e142788839058e15b208dc0870b5d)) (q (ReplayFast.packedGroup 6 0xa54003804d058a085c0098077000a08dc1ba8429081a0d1400b847c809b085c00884d5091a004c1c5800717a6001434881cd02460a54122819b0412016c0e186371116013418083ab0cfa0d843ef83e9140a3134206404d800a1a4412282370c6e00442f7836d00260e1405b807918061fc4228804c80ef114403b404d809a0fa42068bed01f217442e7816b050901e60c38a050df20384110867b017e0304139407789f6075203ac2270006004c61a401f80520a5c189801e805301d4014801f07ee001431b8609014e004203ac029003e001434b80050d36182400888c51662060a014c01300520b6c4a74029803e001434b802900ea004400286090d36060c3f089b9161a004c19380071b8901d601480050d2e010e00988c5000e36a2014c217003d00860cd803e803f001400f86950c6e19540098a6f0d2e00fc00880070042051428f80cd0052209c48684e1066e04e40cd87d9125e0ffc63d8d1b0ff6156c171879508e211b41cf878b1d8100a60ee80110a3e001434a863716f21092010c01f14de253415381dd07ee001434a8b54803f007c010894d040615ea010c01f000a1a5c01f80130042010c0088075028a1a7c19b8063034625741df802b07f22c341ee877500521e4409c84710fa603f403d401f8042001400f894d04060bac0a2401f8042004426b848d000a1a5c01f80070086016c1578075028a1a7c19b85570eaa33e42908513003e0a6403b80cd00560fe4586876d0eea271c3c8899300a229ac23340778026060203ac005006b1a5c01f8013156100864868021006a2462010c013000a1a5c01f80210022246448d80df07162952021c043075a3b044a682031609010e48c891b1d863b02015c013033500860c0802080270014021801300561a642be8e910022148c1248aff0b922f82021c0750022004c002802b0d3218242ba8077000e01e402180110026001401586990c1215d403b82d50386048c2be8e910a46227c0de8603081201f418083290cf901f667b830d17d901e60088013000a00ac34c86090d2e15f474885e90a460ecc0c1833701461f7c3f087e90fce281452287950ebe19cc17d8c25065606541558043066e15145358d031872041c6ac857680ef001434b8b7680eb010c0028697066a2312021c217005700ac4e68043002600143498637037600fc008807d066a0c9416a4043808627340154043800a06ec01f8043023200ac00281bb007e004c00885fb018e15ea021c0110bee00ac00981dd00ea010c03b8111129d01de144802a80eb00ac05e8077103e01d203bc0630022004c002833715761a7c0dd803f005601dc2fb85231202253c0d182af120e38dc1d687a50f42156c2aa875113a21e543e382dd033a0cac06440758056246c46e85fb00ea15ea03bc01109a6138401ac063123500ae0468079130a004c41f88fd000a06ec01f80110a460a9c01585f7046a06f40dd803f03ba048c0e1822b081a22ec21781f704a6190c30a871f0e4a061c5028711006a10f4340805f8b0e0612015c91900260014153861500f2040c4c2857d07a2004429185f703ba017c01588bb0c9a01dc253848b107e23f45df81f703e21c7c3938725015e28143ca875f01ae256a03bc077054d035e1d382428057004448c8013000a0a9c0ee85f70afa0f4441f88fd005501e615381c1129a2464009801100f2241a064c2cf0e8e1d0c21d83f50a61031e1158224817b001430880110026134c24685571b921e744e388a5185a01d2046c2a700fb001431b801300221a4c55087fd13e2263a03ac00500261a7c0088abb1566372419e833303661e744e38a050d7a07ec2db405f800a06ec572803e809f190c2b140178ade0a12009c0170022013c009800500be1954348857301de1fc41138a0500fa074c277823902ca1f8c40585aa80bf013c00980050d2e127411380030331013e00980050d36005c30480110bd2013c296863707fe0dac10b86970bc215142e68637125e1fec3ca83ff0fe22814093871d086e1afc02f8ac904b9013e00b8013044e013c0038011000a18242f485e10d36013c03a86250fd627c425a817280eb00442718342809f001434b80110bd20a44256804f00e71b5446240178026005c00880050d2203bc10b87f713fe182403e807300ea0d0a03ec00500221a5c14881a9118901ce16182d4802f089c00286970026005c001807d11b1005e0098073044e00140278007002e05ca027c0050d2e00442f484ef042e22142da8153070a275c02788a305a220a442d8245011902c6304835314ee363c3ef4073844e01cc03ec007042e3712039c0050d2e236419f800500061a6c00884d5091a18242f483af0c4a1f7c10b85b506a6363c5ad4013828a004a025c53104b1004e009804b000a0a9c4bf81bb0e060044002863703ba01cc4a681d30caa056c00281dd1ace24ba039c52d1ace0c52025c145004200140dd8703045622ec00282a703761c0c4bf81df002205fc00180130bee09ac120828109ae00aa009c145121600140dd87030096089c00980210022051415381dd00d6031c06b840f17c21c9c392828113a227040bd81e109de05344ad85a1077a010414f84288097004c0108005028a0a9c0ee80110d2a1f42009c005037608d4381400d8822064a002c04b00fa01cc008800d000a004c02d83ff0716) (q (ReplayFast.packedGroup 6 0x131a026c01f0022002423c846b009a104a027c0110246007c13483f30826104423584b700ce01b400480c7152e103a011c5cf001a0c44011404d88b212dc1a388e6804703d405f80ab061a013200fc009002203d405f801f006a016401180a7018e02aa011c009123200441c1801f030208d407a894d113a0774376800312fe032c01a88fd07960f1c273822b0cde256c45d851106a60e8c1828d8d04a618540c38023009d007e0048985113a03d44a6801f00ba22ec34981dd0be2005c5bc856480bb0024349863701ea25342f883830716149c32d87fd13e2002444e81dd01ea09d44a6401f818e00241c1801112fe074c064801700ca017414a8057003e0fcc168817d050a0d14206840f016a2a5a032c0c7001200444bf81d30186239c07280ce80bb0024008897f002e031c018c057045100262568011001200c401c4059819600d402c86dc8073032c01a80f5017e031c05e822b00c602ac03b81f5078e09a417a83691c8e035a018c03101ea00e2018c011001203d4376805b0006032c01a80bf018e089c05e8699045602ac03b82171122222c601888309ca29dc27383e10162224a004c05d006205cc07a805b002212b410b80dd1122005c11384050d4a1d8c3fb89ff0012222a02ec1730d2e2df43488031018e03d4008821702460d0c44883b1080a08cc145805709ca089a02bc1d301860a92018c087042e02a200fc0ed050a03e406c4011803e004444e821500ae235a011c42d03ce05d403e4011803e3a3407a801f129a2614008803112fe005c2938919075a008c00f80870146103a018c0c7017e109c0e985a501ca131c208810305a1004600f889d03ba03d44a689850be200444c286370d2a077402d828701ea25342f883f711fa20fc0cd8bd50fe21fdc3fd8187140a1dd43ca8919075a2b1c0828127045222ec129806503ce088423b82b1006204a200fc4ad003e015e11a80f5011e01fc04080d6803f03d4376805b00ae02fc0638079042e224444f85e107ee1a9c0d68233003e222c16880c0803f03d44488079035a08cc376805b1116007c063842703a638642d281c700b903062638427003f007c113405d8206017203cc4570181015e256805702fe03d43768227042e224403c8893068603c4126407982fe089c3048343060e1fac4f880a906ce076c06b405d80ba01e421440a3829a028a02bc1730d3603d410b85e100ae224203ec07d090d03d64e680f48183054406040f5813a03d2020c041044d040e229847881ef018c3db40f581ea022604480de81eb085c04480a8804f087412e4005804e0012079c28f000903be0df800481db1d8400240c381860012072c2b50009004e00982e081c3201c00240df9242001206bc29b00090336009812a81970b0400240c98226001204ec09d0009031e275800481831fb400240bf8932001205ec2e5000902ae67e80048153166c00240a797960012051c6d100090236656800480fb004c24b40798a66001203bc539000901d6258800480c704ec002405d8a7e001202cc5490009013625980048087126c002404189ea001201ec53d000900d63008004805717f400240218c0a001200fc52709ca0eda00ec8c511460d4446a4017827e0012009c4a3000900465bc892e800b0044002801f000e01d2008c01f003a01040108035000a007c03a8013030200440a284d3000a005c34f848d003e06ec015801d002600f402c8637125e147c1784021803e008400e803500c600f201ac005003e00d4010c0110bee00140158017125e1ff44f884af000a008400fc04d0086007c00b4043802e001400885e900ee07e4046807909aa017432a85b50daa010a02ec017000a00ac02e83ff0bc20a2a03cc08d00ee004c0aa4077842e004c03e402b8056007419f405d800a1a5c46c4059907e273441340419122273444e403d8152253a01cc217072d00a610b854480431a5c03c803e803b0db40148017802600e400b8021129a016c0028697007e0a8400e8827002218fc1c584d1115e02ac0ef8203034a1a4c20e87f10ff2061c4e38a050ebe038416a80a309e10086009803d000a1a5c01c803f002218fc055838b09a217ec45d81df00ba00f431f84d10022051428f8219004100f60028697007200fc0098ab1007200442fa82a700d6077401080591176029c1138919055e19041cf83a312b600f424684d714b500f60098039000a1a5c01f81230082072414a8077007901060598041057500f627784a9007a0c7c14280f501f223fa053c0050022304c20e40598072004c0028697071600fa010c0390026001434b80208073005c00980a70072066c14b4039814e001434b8013017a02fc3488109146a016401c40bf800a1a5c05e80a700260c9a05ec02b014f02f40538017062502f60538005002602fc34880bc817f029c09180bf002608ca05fc013014e02f600380b7842e36a2053c017052e001434b80a7093a18dc34880af880a132414840a7800a1a6400b829700221a5c14883a5159e1f844dc81e11189028e0098005002212342ab8993057901d60dd803e802f005c03a8004802f005c2be80ed002600140c0808d130a1a4c03c84c2811b004c10b800700fb02242d7407980260e2a00bc005002e01d634b80ca809b1a5c0024017844e01d40a280170026027a00bc0130716070c0918237039a) (ReplayFast.packedGroup 6 0x98a014c2d9097d008600485570c6e149c0138c0f065a1fc420a8a051851004e00680170242089c00980198006010402b4013844e000c02081d3000e00c400982ff0d2200641a183b107bd006600485ed0c160d0c26e862500320f943ef40198012182c2f686250fc2273c3ef8a050c6e0d845658c9f061214442d28551070e19e41e680e70fa900562a884ba80270ed41318063004100360048029009e003411a801900b62464153802b005e0e141d382c900260db43b286a307921db421780d3138e12dc191805c8027002411588bb0302246426d805b059201241d382a7046a0cdc47e883f0026005402a8101096e00b4234804b0f1900b600484db00b60b24217845d0aa200b43d88727097216cc13d402d820200cc06840158012016c26d83370592012400983a700be005402687b10f9a1c4c01b852900a20194156802c80cb002429482130e9a057a02fc25100d900b6004805b09121b5c0168d150e92017c02ec0090592136c4a08ada80a300240d985590b190136004805b002a1c9c39787b109b60b2402481df04f616c42d98daf01d5005600484db059201241d383370ea21d9c68a8213170a005401680cd0dae1b64294824f00da12240d981710ab2051c36f87c30b19004e00482c9074e0fbc1fe845f090e1d04009874900972bb44e38389071e171c6de402f8052013c00682350302006411588bb0196246419b88fd107e256c032809119da0fe41d6804b149a00ba025c245155a0eb41fc81df138a1d4c610837105620aa4041821f0e5a26ac13d402f852a11ac07e8b0a8057002401482a7009e003411a8019045622ec0ef81811232136c02d88fd107e00ac1c283a7059200bc1b6876507921dcc3ba89d101a61d7c3c884b700a2012a017c009045622ec0c0891909b60b2402483a7054e08d419b88fd107e00bc3c687910f262bb43a6875f170a34541098483002a0334294832b009900be004818109b60b2402483a7066e15f402e87cd09060144025824504e212dc420802f023e01b403384671a4e0bf41a5803b00dd01b604980e880a3032c01a80508097002426d83370f9a120c024804b0aa2117421784671a060fbc1fe80ff0aed012e00487cd0e5e1ec402484b9097e16242e081fb0a5203aa015c029009e003411a8019045622ec48c895b00ca33b41d683f906da293400480cb006a0cdc2be802b08ce09bc025406580ca2532033c3ef07fa15da032c00905a6256c1dc806680a30cac53f805080bb002426d82c900920cdc3a887671a2a084c5c28015019a0ff44c8805101fe00b436b86d90912093c0d981710ab2120c0a3819f0f9d013e00480190052246400682d3130a013c0328c690fe21fdc3fc87fb138e1d343ba875f0f2a01741cf83a712b6019e04c80de80cb261402786ab17060e2c5b588ba80bb002415383ff0d560cdc26d805b107e11c4233805101fe01743b282c91a2a084c2188255002a033401685250dae0654244405d801210bc355883f12b62eb44a68283169611142e3878713261472027c009130a066c29386ab1706246419b84db050e08a445d85650c7a1fec0138b390f2a15640dc804f075a242a027c83f1d4e088a014c0070052006411582170686220c004860b0bda2ccc183404d805a1b5c36c848901260f9a025c42f08f20de444c82ef05f20432015c0cb012211ac14a842f01c500a600c800d0012182c1438343076600a4015801702e6085c1a88bc8805700241d9860b0bda0c1c3f4875110f21e543f089cf0fbe271c19b84d90d620c641ff8391111234fc1ac805108e2119c29885c101fe1e142bb84451a96345a00cc00d005625fc00380188057001c18b800d0033002402081d30032113422781ac8033002402081d3052a113421981a0801b00ac676800d009e013403588fd12320eb40c08019133a012a00cc00909b61a7c3a5878f0f8a200c00c404f801200340158ced0c221a6c1d7804d0aae13645c887df0fd21f9c4e38a050ea21e543af8c2d03020d0c00cc0090c22155c1ce83371a4200642c884830a52145c0dc85b70aee29ac06d8d02809b0034003804c809735c444e400d801a00ac48c83ad04222612006c02b000e05cc004800d007313741a1400d875e0032015c00700550086010808a805700ac01c8089129900e6004804d0c221a6c2f68039121a209c472889109ba1e6c3ef87e7140a1d7c0258180809b00241138041007a03840e985ad061e110201cc0090bda1a6c30880390aae13640c08235042e222c2f0888710221e6c19b87df0fd21f9c50287950ebe0e7402640398012032c1138041007a00e2026cd210b22120c2948517037229ac2bb80ff1a05012e00486110aae0e7419b8d210b22120c29485170372012c2db403983a60b2c22080ee8057111c1618b83011205cc004869b0c2224bc3fb834313fe13743cd40018c86000415b8a108003002426c86430d32155c2c98b91085e1f9c000875f031d009e2938c7a804708e40738026803f175c2ef80431651002600484f1005618aa004c09d001100462218b9e801b0fdc1454009801222745ab8011003e00e40048e8d003e0044006801700ba06d41338239002d003600f80110012013c01182f3001a239c22c805d08f1008e02780110246007c00480c700ba104c011804c80bb031c09180bf018a0d5c16886cf0842)))) (q (q (ReplayFast.packedGroup 5 0x16c48c88fd001a22740ee80070026003c008894d0dda00544ad8019130a08ac45d8d8d00120b241d184db00b601241a98aed173e23dc0498aad02b9006600483a306a60b242938405004a0c145a28cc90ef618e431d80d5173d0056000800d000a008c00340118012004c2be812305a605040e18167031a02e403d80a50c0d003e0048013000e2274091805b12320b4c0c089851706027c4a68405001e256c1a983a318e61db43ba89c700ba1fdc1c588bb0c7a319c2bf8b44801f03141de840d0dc20f6c5f340078012016c48c88fd046a261400984db0336149c161894d000e256c1648353074608a445d863d00922d141f884010ace1e1c0ab801119f5001e00482d3018a003c13780d8800b00040358009001a00041438919024622740038015002e00644c280590aae15f402d822b1176190c1298005129a1bb40138021069e181c2178681100600a420489b9099e256a014c22b00b2048c27388e706ca1b3c14281af034e03ca010c1d1004207a2013c0090aae016c1cf83bd12b6152c4e3805c8043011c0228284800b016409181c3000a06f40c6834f0811006600484db0aae016c41f86370be61a4c09e8527004e1fc43fb8c8506760cc44e38a050eea06cc5c9867704b6042c28e8787003225347038c3f03f600a200cc009107e1a4c31b813d0fe228145c9825b00b6155c33b87fd0da623f40e1802107d20c741e188e709fa0f546174015801a0004003897f0032005a003c063081d00060038000801f03141de83950bb210aa000c009001a000400a8167005609c425b8841015a05cc05b8235006a032c011800e80570024009857d02460a54420835708ba1204492400f801e01d4337402380120b4c0a083bd0175005600680010be6004c004860b05a6005c0118267096e005404a402380121a9426c857d0246182c5758295036221041ab845d0c0e15441cf84ab0871004e0918041044e004c5c6401582820632009c1d3096e0d2407785ab01661312000c00d0002004c0038015075626f200ac0090bda001c34c84d90aae048c3058b910fbe1f9c4e3875f185a26f41648c9115b6112c0fe8255097e1254122820102920a5438481b1041e14c2009c2270006066411385ed0082005400980090d22182c01c8624802b00240e987e3048a1a4430587df0fc228144e7801505d1004e1d58342800300340098121002e002401583bd0046048c2f6800702e60d0c10b82d504560ec40008882805700241de802305a631440b9800589ce0012011c00902461a6426c85570bda182c14386550c6e149c013813d0042320c03087f1047e06cc10b8a0505aa15141748c270046) (ReplayFast.packedGroup 3 0x12f420d40038012000400680110136004c1818003043617ac0394019800211ea00ac001019600f411880a1008610cc1eb85a5038a05e2009c21b001200040078071060601040098015012e07bc04d8069118a005c00c814f041a0d8c13f856100a6030c1a48bb10076021a00cc0010012003416483a503f2236446085eb0c160a341ec8625087e1f7c3f08aed139e2e7c3788320802b00045be4013801a000446c800f00161a9c008809703de026c16684bd114618f4057847a801f086c0074011800212b2007c00101ed00360038001052d001e0468001032e0004173400580120be422d4001811a000403580050002)) (q (ReplayFast.packedGroup 2 0x46004800d0002000c2f583af0d622e443f089b905221d94007c0630031002e00680010012000c26c857d0bd6182c46c86a5002e002c14884ad074a2e443ef88c502860072005c001001a002400186a50bd604f43fb829113fe2e82001c001002e004c181821b01c2003c00580410022025c0f78003002a) (q (ReplayFast.packedGroup 1 0x401f40038002001c001857d001600d4065801700220a442568385001e002402c80050836007c0f585e3010a03ea004c009000200341d2855d1189) (ReplayFast.packedGroup 0 0x30002023400d40018002000e10d80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486094 : (runProg 6 (evenMask 217) (s2486094,get4 s2486094 0) p2486094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h74 h76 h82 h84 h94 h100 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1358,Z2346,(R u121 Z2977 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4016,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1600,Z2483,Z3237⟩,⟨⟨Z773,Z4099,Z773,Z773⟩,(R u37 Z1907 37),(R u37 Z2710 37),Z3469⟩,⟨⟨(R (R Z1097 u18 18) u30 30),Z4163,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,(R u74 Z2161 74),Z2862,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3916 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1470 u30 30),Z2374,(R u28 Z3062 28)⟩,⟨⟨Z535,Z4049,Z535,Z535⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2532 121),Z3273⟩,⟨⟨(R u76 Z802 76),Z4115,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u37 (R u7 Z1973 7) 37),Z2765,Z3564⟩,⟨(R u71 Z1163 71),Z2224,Z2904,Z3778⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3934,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 (R Z1551 u90 90) 94),Z2404,(R u57 Z3117 57)⟩,⟨⟨Z609,Z4065,Z609,Z609⟩,Z1755,Z2620,Z3324⟩,⟨⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z4131,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,Z2034,Z2792,Z3635⟩,⟨Z1212,Z2261,(R u57 Z2923 57),Z3825⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1580,Z2439,(R Z3183 u30 30)⟩,⟨⟨(R u7 Z720 7),Z4083,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1843,Z2659,Z3384⟩,⟨⟨(R u84 Z1002 84),Z4147,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2096 121),Z2829,Z3689⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u101 Z2316 101),(R u121 Z2944 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1388 u92 92),Z2356,(R u57 Z3000 57)⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z4037,(R u76 (R u74 Z470 74) 76),(R u76 (R u74 Z470 74) 76)⟩,(R u28 Z1611 28),(R Z2487 u128 128),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z780 u12 12),(R Z4103 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u37 Z1913 37),(R u101 Z2729 101),Z3500⟩,⟨⟨(R u94 (R u82 Z1119 82) 94),Z4167,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,Z2191,Z2880,Z3756⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R u94 Z1529 94),Z2378,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z4053 u100 100),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,Z1723,(R Z2565 u18 18),Z3277⟩,⟨⟨Z811,Z4119,Z811,Z811⟩,(R u101 (R u71 Z1999 71) 101),Z2769,Z3570⟩,⟨(R u71 Z1171 71),Z2229,(R Z2909 u128 128),Z3784⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3964,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1560,Z2411,(R u121 Z3136 121)⟩,⟨⟨(R Z646 u69 69),Z4069,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1773,(R Z2642 u123 123),Z3333⟩,⟨⟨(R Z938 u20 20),Z4135,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2057,Z2796,Z3652⟩,⟨(R u84 Z1219 84),(R Z2270 u100 100),(R u57 Z2927 57),Z3829⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1584,Z2457,(R u94 Z3202 94)⟩,⟨⟨Z728,Z4087,Z728,Z728⟩,(R u101 Z1889 101),Z2675,Z3390⟩,⟨⟨(R u84 (R u82 Z1009 82) 84),Z4151,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R u121 Z2109 121),Z2834,Z3701⟩,⟨(R u57 Z1254 57),Z2329,(R u57 Z2948 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3905,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1392 u92 92) u123 123),Z2365,(R u57 Z3010 57)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,(R u94 Z1634 94),(R u57 Z2497 57),Z3265⟩,⟨⟨(R u76 Z791 76),(R Z4107 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u101 Z1934 101),Z2753,Z3531⟩,⟨(R u7 Z1135 7),Z2201,Z2884,Z3760⟩⟩,⟨⟨⟨Z259,Z3926,Z259,Z259⟩,(R u94 Z1536 94),Z2383,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u76 Z581 76),Z4057,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1727,(R u82 Z2580 82),Z3281⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4123,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z2023,Z2773,Z3596⟩,⟨Z1182,Z2237,(R u57 Z2915 57),Z3791⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3970,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1565,Z2418,(R u121 Z3143 121)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4073,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,(R Z1813 u100 100),Z2647,Z3337⟩,⟨⟨(R u84 Z950 84),Z4139,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2064,Z2806,Z3658⟩,⟨(R u84 Z1225 84),(R u37 Z2285 37),(R u121 Z2932 121),Z3833⟩⟩,⟨⟨⟨Z387,Z4008,Z387,Z387⟩,Z1589,Z2461,Z3211⟩,⟨⟨(R u71 Z745 71),Z4091,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 Z1895 101),(R u84 Z2682 84),Z3425⟩,⟨⟨Z1025,Z4155,Z1025,Z1025⟩,(R Z2139 u10 10),Z2841,Z3710⟩,⟨(R u121 Z1279 121),Z2335,(R u57 Z2952 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1401 28),Z2369,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z523 76),Z4045,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3269⟩,⟨⟨(R u76 Z797 76),(R Z4111 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u101 Z1939 101),Z2758,Z3543⟩,⟨(R u7 Z1146 7),(R Z2220 u123 123),Z2889,Z3764⟩⟩,⟨⟨⟨Z289,Z3930,Z289,Z289⟩,(R u94 Z1546 94),Z2389,(R u57 Z3110 57)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4061,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1731,Z2615,Z3318⟩,⟨⟨(R u84 (R u82 Z891 82) 84),Z4127,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,Z2029,Z2784,Z3614⟩,⟨Z1198,(R u76 Z2253 76),(R u57 Z2919 57),Z3820⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3974,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1571,Z2432,Z3179⟩,⟨⟨(R u94 Z698 94),Z4077,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1823,Z2652,Z3353⟩,⟨⟨Z969,Z4143,Z969,Z969⟩,(R u57 Z2076 57),Z2813,Z3666⟩,⟨Z1232,(R u101 Z2304 101),(R u121 Z2940 121),Z3840⟩⟩,⟨⟨⟨(R Z410 u10 10),Z4012,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1594,Z2466,Z3233⟩,⟨⟨(R u71 Z751 71),Z4095,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1901 101),(R u84 Z2691 84),Z3445⟩,⟨⟨(R Z1070 u69 69),Z4159,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2143 u10 10),Z2856,Z3716⟩,⟨Z1341,Z2342,(R u57 (R u26 Z2956 26) 57),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1378,Z2347,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z430 65),Z4034,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1603,(R Z2484 u128 128),Z3252⟩,⟨⟨Z774,Z4100,Z774,Z774⟩,(R u37 Z1908 37),(R u37 Z2712 37),Z3470⟩,⟨⟨(R (R Z1098 u18 18) u30 30),Z4164,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,Z2164,Z2865,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1472 u30 30),Z2375,(R u28 Z3070 28)⟩,⟨⟨Z538,Z4050,Z538,Z538⟩,(R u101 (R u65 Z1703 65) 101),Z2541,Z3274⟩,⟨⟨(R u76 Z803 76),Z4116,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u37 (R u7 Z1974 7) 37),Z2766,Z3566⟩,⟨(R u71 Z1165 71),Z2225,(R Z2906 u128 128),Z3780⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3936,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 (R Z1552 u90 90) 94),Z2406,(R u57 Z3118 57)⟩,⟨⟨(R Z621 u5 5),Z4066,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1760 u66 66) u100 100),Z2630,Z3327⟩,⟨⟨Z917,Z4132,Z917,Z917⟩,Z2035,Z2793,Z3644⟩,⟨(R u84 Z1213 84),(R u76 Z2262 76),(R u57 Z2924 57),Z3826⟩⟩,⟨⟨⟨Z360,Z3979,Z360,Z360⟩,Z1581,Z2443,(R Z3184 u30 30)⟩,⟨⟨(R u7 Z722 7),Z4084,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1844,Z2661,Z3385⟩,⟨⟨(R u84 Z1003 84),Z4148,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u121 Z2100 121),Z2830,Z3690⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u101 Z2317 101),(R (R u121 Z2945 121) u123 123),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1389 u92 92) u123 123),Z2358,(R u57 Z3001 57)⟩,⟨⟨(R u74 Z473 74),(R Z4038 u100 100),(R u74 Z473 74),(R u74 Z473 74)⟩,(R u28 Z1623 28),Z2488,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z783 u12 12),(R Z4104 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1931,(R u101 Z2740 101),Z3501⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2193,Z2881,Z3757⟩⟩,⟨⟨⟨Z154,Z3923,Z154,Z154⟩,(R u94 Z1530 94),Z2380,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4054,(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,Z1724,(R Z2566 u18 18),Z3278⟩,⟨⟨(R u1 Z823 1),Z4120,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u71 Z2000 71) 101),Z2770,Z3589⟩,⟨(R u71 Z1172 71),Z2231,(R Z2910 u128 128),Z3786⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3965,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1562,Z2412,(R u121 Z3137 121)⟩,⟨⟨(R Z647 u69 69),Z4070,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1787,(R Z2644 u123 123),Z3334⟩,⟨⟨(R u84 Z945 84),Z4136,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2058 u100 100),Z2799,Z3653⟩,⟨(R u84 Z1220 84),Z2276,(R u57 Z2928 57),Z3830⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4005 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1585,Z2458,(R u94 Z3203 94)⟩,⟨⟨(R u71 Z739 71),Z4088,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 Z1890 101),(R u84 Z2677 84),Z3397⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),Z4152,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,Z2112,Z2836,Z3703⟩,⟨(R u121 Z1274 121),Z2330,(R u57 Z2949 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3906,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1393 u123 123),Z2366,(R u57 Z3011 57)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u94 Z1635 94),(R u57 Z2499 57),Z3266⟩,⟨⟨Z794,(R Z4108 u100 100),Z794,Z794⟩,(R u101 Z1936 101),Z2754,Z3533⟩,⟨(R u7 Z1137 7),Z2205,Z2885,Z3761⟩⟩,⟨⟨⟨Z261,Z3927,Z261,Z261⟩,(R u94 Z1540 94),Z2385,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z4058,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,Z1728,Z2588,Z3282⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4124,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2025,Z2780,Z3609⟩,⟨Z1186,Z2240,(R u57 Z2916 57),Z3792⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1566,Z2420,(R u121 Z3144 121)⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4074,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,(R Z1814 u100 100),Z2648,Z3339⟩,⟨⟨(R u84 Z952 84),Z4140,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u57 Z2067 57),Z2807,Z3661⟩,⟨(R u84 Z1226 84),(R u37 Z2290 37),(R u121 Z2933 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4009,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1590,Z2462,Z3219⟩,⟨⟨(R u71 Z746 71),Z4092,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 Z1896 101),Z2684,Z3427⟩,⟨⟨Z1028,Z4156,Z1028,Z1028⟩,(R Z2140 u10 10),Z2843,Z3712⟩,⟨(R u121 Z1280 121),Z2339,(R u57 (R u26 Z2953 26) 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 (R u26 Z1407 26) 28),Z2370,(R u57 Z3015 57)⟩,⟨⟨(R u76 Z525 76),Z4046,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3270⟩,⟨⟨Z799,(R Z4112 u100 100),Z799,Z799⟩,(R u101 Z1940 101),Z2760,Z3545⟩,⟨(R u7 Z1148 7),(R Z2221 u123 123),Z2892,Z3769⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3931,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u94 (R Z1547 u90 90) 94),Z2392,(R u57 Z3111 57)⟩,⟨⟨Z599,Z4062,Z599,Z599⟩,Z1732,Z2616,Z3319⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z4128,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,Z2030,Z2788,Z3619⟩,⟨Z1202,Z2255,(R u57 Z2920 57),Z3821⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3975,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1572,Z2434,(R Z3180 u30 30)⟩,⟨⟨(R u7 Z713 7),Z4078,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1830,Z2653,Z3357⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z4144,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R u57 Z2080 57),Z2815,Z3670⟩,⟨Z1235,(R u101 Z2307 101),(R u121 Z2941 121),Z3841⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4013,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1595,Z2472,Z3234⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,(R u101 (R Z1904 u69 69) 101),(R Z2694 u100 100),Z3456⟩,⟨⟨(R Z1072 u69 69),Z4160,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u74 Z2147 74),Z2858,Z3718⟩,⟨(R u28 Z1346 28),Z2343,(R u121 Z2973 121),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1381,Z2348,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z431 65),Z4035,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1605,(R Z2485 u128 128),Z3257⟩,⟨⟨Z778,Z4101,Z778,Z778⟩,(R u37 Z1910 37),(R u37 Z2716 37),Z3472⟩,⟨⟨(R (R Z1102 u18 18) u30 30),Z4165,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,Z2170,Z2867,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1499,Z2376,Z3073⟩,⟨⟨Z545,Z4051,Z545,Z545⟩,(R u101 (R u65 Z1704 65) 101),Z2562,Z3275⟩,⟨⟨Z804,Z4117,Z804,Z804⟩,(R u101 (R u71 Z1988 71) 101),Z2767,Z3568⟩,⟨(R u71 Z1167 71),Z2226,(R Z2907 u128 128),Z3782⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3938,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,Z2408,(R u57 Z3123 57)⟩,⟨⟨(R Z625 u5 5),(R Z4067 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1761 u66 66) u100 100),Z2639,Z3328⟩,⟨⟨Z930,Z4133,Z930,Z930⟩,Z2051,Z2794,Z3645⟩,⟨(R u84 Z1215 84),(R u76 Z2265 76),(R u57 Z2925 57),Z3827⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4000,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1582,Z2447,(R u94 Z3193 94)⟩,⟨⟨(R u7 Z723 7),Z4085,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 Z1875 37),Z2664,Z3386⟩,⟨⟨(R u84 Z1006 84),Z4149,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u121 Z2102 121),Z2832,Z3696⟩,⟨(R u57 Z1248 57),(R u101 Z2320 101),Z2946,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1390 u92 92) u123 123),Z2359,(R u57 Z3002 57)⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z4039,(R u76 (R u74 Z479 74) 76),(R u76 (R u74 Z479 74) 76)⟩,(R u28 Z1624 28),(R u57 Z2490 57),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z788,(R Z4105 u100 100),Z788,Z788⟩,(R u101 Z1932 101),(R u101 Z2742 101),Z3503⟩,⟨(R u82 Z1121 82),Z2194,Z2882,Z3758⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3924,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u94 Z1534 94),Z2381,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨(R u76 Z577 76),Z4055,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1725,(R Z2567 u18 18),Z3279⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4121,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2011,Z2771,Z3593⟩,⟨(R u71 Z1174 71),Z2234,(R Z2911 u128 128),Z3787⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1563,Z2414,(R u121 Z3138 121)⟩,⟨⟨Z652,Z4071,Z652,Z652⟩,Z1788,(R Z2645 u123 123),Z3335⟩,⟨⟨(R u84 Z947 84),Z4137,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2059 u100 100),Z2802,Z3654⟩,⟨(R u84 Z1221 84),(R u37 Z2278 37),(R u57 Z2929 57),Z3831⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4006,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1586,Z2459,(R u94 Z3204 94)⟩,⟨⟨(R u71 Z740 71),Z4089,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 Z1891 101),Z2678,Z3403⟩,⟨⟨(R u84 Z1015 84),Z4153,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2117,Z2837,Z3707⟩,⟨(R u121 Z1276 121),Z2332,(R u57 (R u26 Z2950 26) 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 (R u26 Z1395 26) 28),Z2367,(R u57 Z3012 57)⟩,⟨⟨(R Z514 u12 12),Z4043,(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1657 u92 92) u128 128),(R u57 Z2503 57),Z3267⟩,⟨⟨(R u76 Z795 76),(R Z4109 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u101 Z1937 101),Z2755,Z3534⟩,⟨(R u7 Z1139 7),(R Z2217 u123 123),Z2886,Z3762⟩⟩,⟨⟨⟨Z264,Z3928,Z264,Z264⟩,(R u94 Z1541 94),Z2386,Z3105⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4059,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,Z1729,Z2594,Z3283⟩,⟨⟨(R u65 Z849 65),Z4125,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2026,Z2781,Z3610⟩,⟨Z1191,Z2250,(R u57 Z2917 57),Z3805⟩⟩,⟨⟨⟨Z334,Z3972,Z334,Z334⟩,Z1568,Z2427,Z3158⟩,⟨⟨(R u74 Z696 74),Z4075,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1817,Z2649,Z3341⟩,⟨⟨Z958,Z4141,Z958,Z958⟩,(R u57 Z2070 57),Z2808,Z3663⟩,⟨(R u84 Z1227 84),(R u37 Z2291 37),(R u121 Z2934 121),Z3837⟩⟩,⟨⟨⟨(R u1 Z401 1),Z4010,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1591,Z2463,Z3225⟩,⟨⟨(R u71 Z748 71),Z4093,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 Z1898 101),(R u84 Z2686 84),Z3430⟩,⟨⟨Z1032,Z4157,Z1032,Z1032⟩,(R Z2141 u10 10),Z2850,Z3713⟩,⟨(R Z1282 u90 90),Z2340,(R u57 Z2954 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1447,Z2371,Z3052⟩,⟨⟨(R u76 Z526 76),Z4047,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3271⟩,⟨⟨Z800,(R Z4113 u100 100),Z800,Z800⟩,(R u37 (R u7 Z1962 7) 37),Z2762,Z3550⟩,⟨(R u7 Z1149 7),(R Z2222 u123 123),Z2897,Z3775⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3932,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 (R Z1548 u90 90) 94),Z2394,(R u57 Z3112 57)⟩,⟨⟨Z602,Z4063,Z602,Z602⟩,Z1735,Z2618,Z3321⟩,⟨⟨(R u82 Z897 82),Z4129,(R u82 Z897 82),(R u82 Z897 82)⟩,Z2031,Z2790,Z3620⟩,⟨(R Z1203 u20 20),(R u76 Z2256 76),(R u57 Z2921 57),Z3823⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3976,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1574,Z2435,(R Z3181 u30 30)⟩,⟨⟨(R u7 Z714 7),(R Z4079 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1839,Z2655,Z3359⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z4145,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,Z2086,Z2817,Z3674⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u101 Z2310 101),(R u121 Z2942 121),Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4014,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1597,Z2479,Z3235⟩,⟨⟨Z758,Z4097,Z758,Z758⟩,Z1905,Z2700,Z3458⟩,⟨⟨Z1076,Z4161,Z1076,Z1076⟩,(R u74 Z2150 74),Z2859,Z3719⟩,⟨(R u28 Z1347 28),Z2344,(R u121 Z2974 121),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1384,Z2349,(R Z2998 u90 90)⟩,⟨⟨(R u76 (R u74 Z467 74) 76),Z4036,(R u76 (R u74 Z467 74) 76),(R u76 (R u74 Z467 74) 76)⟩,Z1606,(R Z2486 u128 128),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z779 u12 12),Z4102,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u37 Z1911 37),Z2722,Z3498⟩,⟨⟨(R u94 (R u82 Z1113 82) 94),Z4166,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,Z2175,Z2868,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1528 94),Z2377,Z3092⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4052,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,Z1712,(R Z2563 u18 18),Z3276⟩,⟨⟨Z808,Z4118,Z808,Z808⟩,(R u101 (R u71 Z1997 71) 101),Z2768,Z3569⟩,⟨(R u71 Z1169 71),Z2228,Z2908,Z3783⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1557,Z2409,(R u121 Z3132 121)⟩,⟨⟨Z626,Z4068,Z626,Z626⟩,Z1765,(R Z2641 u123 123),Z3331⟩,⟨⟨Z935,Z4134,Z935,Z935⟩,Z2052,Z2795,Z3651⟩,⟨Z1217,(R u76 Z2268 76),(R u57 Z2926 57),Z3828⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1583,Z2456,(R u94 Z3194 94)⟩,⟨⟨(R u7 Z725 7),Z4086,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R Z1888 u5 5) 37),Z2674,Z3388⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),Z4150,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,(R u121 Z2106 121),Z2833,Z3699⟩,⟨(R u57 Z1253 57),Z2325,(R u57 Z2947 57),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1391 u92 92) u123 123),Z2361,(R u57 Z3003 57)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4040,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R Z1630 u30 30),(R u57 Z2493 57),(R Z3263 u123 123)⟩,⟨⟨(R u76 Z790 76),(R Z4106 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u101 Z1933 101),Z2748,Z3505⟩,⟨(R u94 Z1122 94),Z2195,Z2883,Z3759⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3925,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u94 Z1535 94),Z2382,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u76 Z579 76),Z4056,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1726,(R u82 Z2574 82),Z3280⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4122,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2022,Z2772,Z3595⟩,⟨(R u71 Z1175 71),Z2235,(R u57 Z2914 57),Z3789⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3968 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1564,Z2415,(R u121 Z3142 121)⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4072,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1791,(R Z2646 u123 123),Z3336⟩,⟨⟨(R u84 Z948 84),Z4138,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2060 u100 100),Z2804,Z3656⟩,⟨Z1223,(R u37 Z2281 37),(R u121 Z2931 121),Z3832⟩⟩,⟨⟨⟨Z386,Z4007,Z386,Z386⟩,Z1588,Z2460,(R Z3205 u128 128)⟩,⟨⟨(R u71 Z742 71),Z4090,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 Z1892 101),(R u84 Z2680 84),Z3424⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z4154,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2138,Z2839,Z3708⟩,⟨(R u121 Z1277 121),Z2333,(R u57 Z2951 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3908,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u28 (R u26 Z1398 26) 28),Z2368,(R u57 Z3013 57)⟩,⟨⟨(R u76 Z522 76),Z4044,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2511,Z3268⟩,⟨⟨(R u76 Z796 76),(R Z4110 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u101 Z1938 101),Z2757,Z3536⟩,⟨(R u7 Z1145 7),(R Z2219 u123 123),Z2888,Z3763⟩⟩,⟨⟨⟨Z267,Z3929,Z267,Z267⟩,(R u94 Z1542 94),Z2388,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z590 76),Z4060,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1730,Z2595,Z3284⟩,⟨⟨(R u65 Z854 65),Z4126,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2028,Z2783,Z3613⟩,⟨Z1197,Z2252,(R u57 Z2918 57),Z3818⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1569,Z2430,Z3161⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4076,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1819,Z2650,Z3351⟩,⟨⟨Z961,Z4142,Z961,Z961⟩,(R u57 Z2074 57),Z2811,Z3665⟩,⟨Z1228,(R u37 Z2294 37),(R u121 Z2939 121),Z3839⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4011,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1592,Z2465,Z3232⟩,⟨⟨(R u71 Z749 71),Z4094,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1899 101),(R u84 Z2688 84),Z3443⟩,⟨⟨Z1038,Z4158,Z1038,Z1038⟩,(R Z2142 u10 10),Z2855,Z3715⟩,⟨(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),Z2341,(R u57 (R u26 Z2955 26) 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1469 u30 30),Z2372,(R u28 Z3061 28)⟩,⟨⟨(R u76 Z529 76),Z4048,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3272⟩,⟨⟨(R u76 Z801 76),Z4114,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u37 (R u7 Z1971 7) 37),Z2764,Z3563⟩,⟨Z1151,Z2223,Z2898,Z3776⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3933,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 (R Z1549 u90 90) 94),Z2401,(R u57 Z3116 57)⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,Z1737,Z2619,Z3322⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z4130,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,Z2033,Z2791,Z3632⟩,⟨(R Z1207 u20 20),(R u76 Z2259 76),(R u57 Z2922 57),Z3824⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3977,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1578,Z2438,(R Z3182 u30 30)⟩,⟨⟨(R u7 Z719 7),(R Z4080 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1842,Z2658,Z3382⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z4146,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,(R u121 Z2093 121),Z2824,Z3675⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u101 Z2313 101),(R u121 Z2943 121),Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4015,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1598,(R Z2482 u128 128),Z3236⟩,⟨⟨Z762,Z4098,Z762,Z762⟩,(R u37 Z1906 37),(R u37 Z2703 37),Z3463⟩,⟨⟨Z1080,Z4162,Z1080,Z1080⟩,(R u74 Z2156 74),Z2861,Z3721⟩,⟨(R u28 Z1349 28),Z2345,(R u121 Z2975 121),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
