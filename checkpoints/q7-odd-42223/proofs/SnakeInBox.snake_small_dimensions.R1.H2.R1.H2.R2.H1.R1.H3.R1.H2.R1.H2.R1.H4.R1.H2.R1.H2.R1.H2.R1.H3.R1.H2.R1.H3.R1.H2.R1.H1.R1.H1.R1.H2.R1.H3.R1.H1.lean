import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2459456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (lf 69823216672799) (lf 15504023779)) (node (node (lf 647185) (lf 3228009) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 13356277897) (lf 15906726059)) (node (node (lf 30238247673875) (lf 12080021528) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 15101206673) (lf 2023603)) (node (node (lf 10805829787) (lf 13893009460) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651826838) (lf 14832853203) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 140200551833775) (lf 13134568226422339960868)) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (lf 95119232770189) (lf 745551) (lf 15906676941)) (node (node (lf 48930482233353) (lf 12080873524) (lf 48930482233353) (lf 48930482233353)) (lf 3959873587) (lf 12544200349672429731908) (lf 974903)) (node (node (lf 53330676293649) (lf 126456051843126) (lf 53330676293649) (lf 53330676293649)) (lf 105016045559979) (lf 123709890977949) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727649128457) (lf 869299194305118368) (lf 135805726941383)) (node (node (lf 1204243) (lf 1277959) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 6241755205) (lf 140203773485231)) (node (node (lf 981886983952621714) (lf 100066832859176) (lf 981886983952621714) (lf 981886983952621714)) (lf 29140480991253) (lf 103367511432038939215151126) (lf 852056)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (lf 4094124077) (lf 140202833862875) (lf 3293463))) (node (node (node (lf 11342520453) (lf 3211615) (lf 11342520453) (lf 11342520453)) (lf 8560118009301034123400) (lf 11953940561512599404548) (lf 128108608659625)) (node (node (lf 29138736029701) (lf 1105999) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715651750) (lf 647239) (lf 974931)) (node (node (lf 6936696433977169445004) (lf 105564659515436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9002857884217955877012) (lf 53332287332377) (lf 1711434935858593852)) (node (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (lf 851282596235411612) (lf 12986944728738600517712) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 139652339056726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 15504007331)) (node (node (lf 647215) (lf 3244397) (lf 647215) (lf 647215)) (lf 59926672416811) (lf 14027366537) (lf 16846250155)) (node (node (lf 84023517546408279781031942) (lf 548888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460909) (lf 102157552558725185994768402) (lf 1859795)) (node (node (lf 10671579287) (lf 125356405981236) (lf 10671579287) (lf 10671579287)) (lf 106115288719529) (lf 16846151899) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 9371810785588483047582) (lf 9003074085041039229124)) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (lf 97318390243469) (lf 1695949) (lf 1067481769849749676)) (node (node (lf 10330573015638421454856) (lf 1278019) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3959840787) (lf 121510330785989) (lf 7986798647)) (node (node (lf 123705863954589) (lf 13893058618) (lf 123705863954589) (lf 123705863954589)) (lf 7010609527555859234970) (lf 123709890863261) (lf 3178765))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (lf 10920940892388331913224) (lf 1597507) (lf 8781695141208057757862)) (node (node (lf 10134659219) (lf 11543085063) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 14027432133) (lf 16040960209)) (node (node (lf 121506840682651) (lf 13087604776) (lf 121506840682651) (lf 121506840682651)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 1007707)) (node (node (lf 12013854883) (lf 1597519) (lf 12013854883) (lf 12013854883)) (lf 4094074925) (lf 140202833862815) (lf 3490073))) (node (node (node (lf 1207006482650996740) (lf 3408225) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 32438613270563) (lf 15369674949) (lf 1908965)) (node (node (lf 10182981044251920580612) (lf 14362001415) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35737416622121) (lf 1695943) (lf 1007667)) (node (node (lf 8117414155484147122316) (lf 13892943916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11437512784544503578662) (lf 123709622509781) (lf 14093884496544902529086)) (node (node (lf 95119098552483) (lf 14362992726) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 123710025212121) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 59930430972003)) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651620) (lf 1044953874766020804) (lf 7315742765)) (node (node (lf 819742003734659206) (lf 14227767320) (lf 819742003734659206) (lf 819742003734659206)) (lf 11879653521) (lf 14698602707) (lf 16443547861)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (lf 105565532897448) (lf 1810525) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 1441187619047702560) (lf 9003074083391570215076)) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488486564) (lf 1794255) (lf 13503584176538181550126)) (node (node (lf 87421711769747) (lf 14228357204) (lf 87421711769747) (lf 87421711769747)) (lf 12148170899) (lf 8117540287063797563540) (lf 17114783927)) (node (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (lf 9224218816401005428890) (lf 995415378645057692) (lf 3211535))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 811075) (lf 1908841)) (node (node (lf 14161207443) (lf 12214255623) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 14832738501) (lf 130857723298000)) (node (node (lf 121506572230797) (lf 117659019165736) (lf 121506572230797) (lf 121506572230797)) (lf 101716973625493) (lf 9076798002144061472918) (lf 17114816731)) (node (node (lf 24741763391523) (lf 14362894422) (lf 24741763391523) (lf 24741763391523)) (lf 103916399665325) (lf 8265145767599913156766) (lf 3244315))) (node (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 125907840311429) (lf 1925227)) (node (node (lf 99516339626117) (lf 15301640199) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 15101206733) (lf 2023669)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (lf 105015777091751) (lf 1794139) (lf 140204578693311)) (node (node (lf 125905692565667) (lf 15435874383) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 123709890961569) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 105015911309471) (lf 57731139018789)) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 97318390292645) (lf 1044953874766004360) (lf 13429720636300764741676)) (node (node (lf 48929945346069) (lf 15435874328) (lf 48929945346069) (lf 48929945346069)) (lf 3691421747) (lf 1744981) (lf 2023543)) (node (node (lf 35736342749209) (lf 116560447045686) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124558541550665754) (lf 6510321741) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 106115691389105) (lf 108203214782563847118798918)) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 1925339) (lf 17114718439)) (node (node (lf 120407060603027) (lf 15436316774) (lf 120407060603027) (lf 120407060603027)) (lf 12550824099) (lf 9003002018649834291348) (lf 7919698008)) (node (node (lf 2617548835) (lf 12885549120) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 69825498701911) (lf 3178773))) (node (node (node (lf 22541666230281) (lf 3178841) (lf 22541666230281) (lf 22541666230281)) (lf 6789194545579406164104) (lf 1859779) (lf 7047258153)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14832738445) (lf 130857454665904)) (node (node (lf 121506840682637) (lf 139649252048936) (lf 121506840682637) (lf 121506840682637)) (lf 6936804533563976614036) (lf 48934106603545) (lf 1144052309766652090)) (node (node (lf 55528894275619) (lf 15302418532) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138589) (lf 53332690051161) (lf 3227943))) (node (node (node (lf 918820095555379332) (lf 3359079) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082649251) (lf 15503909063) (lf 109412288176133265261609002)) (node (node (lf 810733704834072708) (lf 17046757502) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879702701) (lf 14027432081) (lf 2007219)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 7010591510958326464662) (lf 6376087635) (lf 1148555360443547838)) (node (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148527) (lf 1013431976714698912) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 96114251522628260181950494) (lf 15772459235)) (node (node (lf 385031) (lf 3309929) (lf 385031) (lf 385031)) (lf 1053944578930204834) (lf 14564253833) (lf 16040943843)) (node (node (lf 30238650343447) (lf 12214255640) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 5839167571) (lf 2056419)) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (lf 9076653868811560468630) (lf 16846135515) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 140200551833759) (lf 130307497681061)) (node (node (lf 2214731785) (lf 3375485) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 876623) (lf 15906676909)) (node (node (lf 10330320810210796666888) (lf 12215091254) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405347) (lf 12544200349672429731860) (lf 8523800679)) (node (node (lf 10625756950164884619280) (lf 139650191573046) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 105015911276699) (lf 121510733455517) (lf 3383707))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 869299194305052832) (lf 135805726941351)) (node (node (lf 1543675923) (lf 1278087) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 7315497029) (lf 140203773452463)) (node (node (lf 88521223397525) (lf 102265856147496) (lf 88521223397525) (lf 88521223397525)) (lf 1387141674136125476) (lf 103367511405016791359471638) (lf 2056315)) (node (node (lf 12013838499) (lf 125357211287616) (lf 12013838499) (lf 12013838499)) (lf 35738221977645) (lf 123710025195679) (lf 3375385))) (node (node (node (lf 11342585993) (lf 3244383) (lf 11342585993) (lf 11342585993)) (lf 8560118009301034107016) (lf 14295867589) (lf 1908967)) (node (node (lf 46730922074117) (lf 1695879) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 778319) (lf 974899)) (node (node (lf 8117288054694580748428) (lf 11543273516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9002857885867424645268) (lf 5973385241) (lf 208914457788476)) (node (node (lf 29140078338053) (lf 14227767375) (lf 29140078338053) (lf 29140078338053)) (lf 864795044384964764) (lf 12986944728738600517664) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 125359358771296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 15772442787)) (node (node (lf 9961593105864873607174) (lf 3211631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403964965) (lf 15638143173) (lf 9224444023324234498218)) (node (node (lf 100615985488019) (lf 1597464) (lf 100615985488019) (lf 100615985488019)) (lf 11879686289) (lf 14430150867) (lf 1859763)) (node (node (lf 12819095707) (lf 126455917625396) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 14967070875) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (lf 100617059360931) (lf 9371806279240076607646) (lf 9003074085041039229092)) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (lf 130303739076749) (lf 1679555) (lf 1957999)) (node (node (lf 10330573015638421438472) (lf 1597596) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282405043) (lf 121510599237829) (lf 7986667575)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 9224227824150620029098) (lf 121510330736797) (lf 3195149))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 565315) (lf 9076843046387410583718)) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14832771277) (lf 16040960177)) (node (node (lf 86322065875085) (lf 11274936360) (lf 86322065875085) (lf 86322065875085)) (lf 1387141674136010772) (lf 8191327264458147414166) (lf 1007675)) (node (node (lf 15235113123) (lf 14227767363) (lf 15235113123) (lf 15235113123)) (lf 106115557187765) (lf 140202699612375) (lf 3522841))) (node (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (lf 58827831877675) (lf 14295801989) (lf 15638241449)) (node (node (lf 99516339626131) (lf 14362402902) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 1827023) (lf 811059)) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11437512784544503578646) (lf 14564384981) (lf 14093884496544902398014)) (node (node (lf 99517145063587) (lf 15033172047) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 123710025212113) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 139653278580836) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 57731139264549)) (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (lf 90673421238059478307651596) (lf 1044949476048404616) (lf 7315693645)) (node (node (lf 963857191810515078) (lf 14362001432) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953460881) (lf 14430134419) (lf 16443547829)) (node (node (lf 14966841503) (lf 13087719478) (lf 14966841503) (lf 14966841503)) (lf 105565532881064) (lf 6510321755) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 1441187618913386528) (lf 9003074085041038983332)) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 1925327) (lf 16040943847)) (node (node (lf 102815008792731) (lf 14362574934) (lf 102815008792731) (lf 102815008792731)) (lf 12550856883) (lf 9003002018649834406036) (lf 16577781975)) (node (node (lf 123708011454609) (lf 126456320278586) (lf 123708011454609) (lf 123708011454609)) (lf 9224227823600260169882) (lf 1008927826794610844) (lf 3244303))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (lf 101716168335497) (lf 1614019) (lf 7047274597)) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 15906480325) (lf 130857723297968)) (node (node (lf 121508719730843) (lf 123156577386536) (lf 121508719730843) (lf 121508719730843)) (lf 134702591025301) (lf 9076798001593970114710) (lf 17114816699)) (node (node (lf 29139809902627) (lf 15033172035) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 9371954918371161129118) (lf 3326235))) (node (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 125908377182341) (lf 7449976939)) (node (node (lf 117108525670533) (lf 15301927012) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 1712333) (lf 2056437)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (lf 105015777091735) (lf 6376104027) (lf 140203773386943)) (node (node (lf 125906229436579) (lf 15436734566) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956087) (lf 1013431976714764496) (lf 3260721)))) (node (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 140200551866551) (lf 13134568226422340206628)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915728511147) (lf 647245) (lf 15906726117)) (node (node (lf 48930482233367) (lf 17046683672) (lf 48930482233367) (lf 48930482233367)) (lf 3959857203) (lf 51133264076869) (lf 1040503)) (node (node (lf 53330676293663) (lf 117659958689846) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124558541550600218) (lf 6241820749) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (lf 57727112241161) (lf 106115691389089) (lf 108203214755541699262988326)) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (lf 3288719403) (lf 1053962173398220994) (lf 16040911023)) (node (node (lf 120409073885339) (lf 17046929534) (lf 120409073885339) (lf 120409073885339)) (lf 12550824083) (lf 1761367) (lf 966760)) (node (node (lf 2886000675) (lf 13893107776) (lf 2886000675) (lf 2886000675)) (lf 4362575931) (lf 105784551419033653416149022) (lf 3211543))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8560118009301034123428) (lf 1613893) (lf 1621353597059760168)) (node (node (lf 29138736029715) (lf 1597447) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 15906480269) (lf 129757943038128)) (node (node (lf 121508719763613) (lf 98967589650476) (lf 121508719763613) (lf 121508719763613)) (lf 9002857885867424759972) (lf 6510288983) (lf 208915397443676)) (node (node (lf 29140078370853) (lf 15435874371) (lf 29140078370853) (lf 29140078370853)) (lf 106115557073053) (lf 53332690051105) (lf 3326247))) (node (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167055019) (lf 8486466157489704943750) (lf 16040960235)) (node (node (lf 954848892909928580) (lf 1277976) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751783081) (lf 1843409) (lf 2056439)) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (lf 9076653869361651925158) (lf 6376087579) (lf 1148555359906676926)) (node (node (lf 99517145063557) (lf 123159530176596) (lf 99517145063557) (lf 99517145063557)) (lf 34638576148511) (lf 1013431976446263456) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 106115691405495) (lf 15369789603)) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (lf 1053944579064422562) (lf 14564335813) (lf 16040943787)) (node (node (lf 47832447000599) (lf 12482723864) (lf 47832447000599) (lf 47832447000599)) (lf 11879686313) (lf 6107603027) (lf 2056403)) (node (node (lf 12819112095) (lf 117659824472116) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 14832853147) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 7084410014100092207262) (lf 125909316706469)) (node (node (lf 3288473609) (lf 3391869) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 876635) (lf 15906480301)) (node (node (lf 10330573015638421454868) (lf 12483526714) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691405331) (lf 12544182333624451366932) (lf 8523800631)) (node (node (lf 10625756967207516225552) (lf 105565599039546) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 105015911211163) (lf 123709890928845) (lf 3178761))) (node (node (node (lf 73735) (lf 3227987) (lf 73735) (lf 73735)) (lf 10920940892388331929636) (lf 869299194036617376) (lf 9076870068535266394310)) (node (node (lf 1812111379) (lf 11274616839) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 5167947789) (lf 9372022478413690945710)) (node (node (lf 88521223397517) (lf 105564391079976) (lf 88521223397517) (lf 88521223397517)) (lf 1387141674136125460) (lf 122610110881991) (lf 1040507)) (node (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (lf 4362575925) (lf 140202833862871) (lf 3408153))) (node (node (node (lf 756683911430455428) (lf 3277151) (lf 756683911430455428) (lf 756683911430455428)) (lf 1400875) (lf 15369609413) (lf 15638257833)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 26941189365801) (lf 909391) (lf 1007715)) (node (node (lf 8117414157133615939732) (lf 13087637548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1499191) (lf 6510288921) (lf 2089087)) (node (node (lf 55528894341157) (lf 14228774996) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 12986944728738332016672) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 126458870415456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372719) (lf 8634112179769926238370)) (node (node (lf 1187975) (lf 3244399) (lf 1187975) (lf 1187975)) (lf 59926672416805) (lf 14564237449) (lf 1941613)) (node (node (lf 118209782145171) (lf 647192) (lf 118209782145171) (lf 118209782145171)) (lf 106114751733905) (lf 14698586323) (lf 1728691)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 105565532897460) (lf 14698569883) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875298467) (lf 1581121) (lf 8707908163813707907236)) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (lf 130304812884109) (lf 1794253) (lf 69826438291503)) (node (node (lf 1269787) (lf 1278031) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 121510330671253) (lf 17114783975)) (node (node (lf 106113677893777) (lf 117660227125306) (lf 106113677893777) (lf 106113677893777)) (lf 9224227824150620029082) (lf 1008927827197329612) (lf 3326221))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (lf 101716168335525) (lf 581699) (lf 9076870068535266164902)) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 15906513101) (lf 16040927409)) (node (node (lf 121506572230805) (lf 13892911144) (lf 121506572230805) (lf 121506572230805)) (lf 101716973740181) (lf 9076798002144061571222) (lf 8523833403)) (node (node (lf 8338730055520019054755) (lf 14228676692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 140202699612319) (lf 3162395))) (node (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 15369543813) (lf 15638241449)) (node (node (lf 117108525670547) (lf 15033171975) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 1958095) (lf 679987)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (lf 11437512780695877238806) (lf 15101272279) (lf 140204578824415)) (node (node (lf 125905424130211) (lf 15301640271) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 123710025212065) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 59930430971973)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (lf 90673421238057828838834188) (lf 1044953874094915720) (lf 7315693613)) (node (node (lf 963870385950048390) (lf 15033171992) (lf 963870385950048390) (lf 963870385950048390)) (lf 7084346957107568115856) (lf 14698569875) (lf 16443416757)) (node (node (lf 8191210140627843104918) (lf 12214460470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 6241869909) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 106115691421881) (lf 1892455)) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488486540) (lf 1794243) (lf 17114718443)) (node (node (lf 120407194837147) (lf 15033663584) (lf 120407194837147) (lf 120407194837147)) (lf 12282388643) (lf 9002984002601856041108) (lf 16577781943)) (node (node (lf 1008911880453079184) (lf 139650460008506) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1548349) (lf 1826911) (lf 3260687))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 1630403) (lf 57731273498665)) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 13758931085) (lf 1071986469257216176)) (node (node (lf 88521223348365) (lf 125355600674856) (lf 88521223348365) (lf 88521223348365)) (lf 134702859460773) (lf 1777753) (lf 16846250171)) (node (node (lf 29140078338083) (lf 15033983072) (lf 29140078338083) (lf 29140078338083)) (lf 103916399599773) (lf 9371950412022486253726) (lf 3178785))) (node (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 8412670172895966150788) (lf 7315742763)) (node (node (lf 117110136348821) (lf 15435874311) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 15101206733) (lf 2007267)) (node (node (lf 6375612447) (lf 139649520484396) (lf 6375612447) (lf 6375612447)) (lf 101717107859607) (lf 6241869907) (lf 1148555360443678942)) (node (node (lf 99517413531813) (lf 17046683727) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 8302034753247350751392) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3309887) (lf 1597603) (lf 1597603)) (lf 88859811120685952419553286) (lf 140200551866543) (lf 13134550210374361710628)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 97318390292621) (lf 745549) (lf 15906726061)) (node (node (lf 48929945346057) (lf 11275567144) (lf 48929945346057) (lf 48929945346057)) (lf 3557187619) (lf 51133264076821) (lf 974951)) (node (node (lf 35736342700049) (lf 123157516910646) (lf 35736342700049) (lf 35736342700049)) (lf 94905178115550791936065562) (lf 12839366271999406669900) (lf 3490053))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (lf 57727649128485) (lf 7121298999747529801888) (lf 131407143526599)) (node (node (lf 14027202705) (lf 196615) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 1679437) (lf 17114718383)) (node (node (lf 120409073868947) (lf 94569274638376) (lf 120409073868947) (lf 120409073868947)) (lf 6863008549520194945170) (lf 52232775720983) (lf 966744)) (node (node (lf 87650737709102135901454371) (lf 116561118134336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 105785658223678075989245982) (lf 3227927))) (node (node (node (lf 9740061023700435124228) (lf 3178845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560081976655523119240) (lf 55531042021381) (lf 15638257893)) (node (node (lf 46730922074131) (lf 1105987) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 8707854109071898083468) (lf 1007735)) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (lf 9002857885867424759956) (lf 5973401625) (lf 208915397443644)) (node (node (lf 55528357437477) (lf 15436636262) (lf 55528357437477) (lf 55528357437477)) (lf 103915996946589) (lf 53332690018337) (lf 3375401))) (node (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 14027382981) (lf 15906726115)) (node (node (lf 954862087049461892) (lf 11274616856) (lf 954862087049461892) (lf 954862087049461892)) (lf 11879702697) (lf 15101206673) (lf 2023651)) (node (node (lf 4228112407) (lf 13087703092) (lf 4228112407) (lf 4228112407)) (lf 9076653869361651925142) (lf 104576584825608357357961242) (lf 1148553160883421374)) (node (node (lf 125906229469349) (lf 125358553464916) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 1013430876934635680) (lf 3424565))))) (node (node (node (node (node (lf 286727) (lf 3408183) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (lf 106115691405487) (lf 15772475619)) (node (node (lf 647199) (lf 3178861) (lf 647199) (lf 647199)) (lf 1417261) (lf 15638077637) (lf 15772442795)) (node (node (lf 84023517438318590189256710) (lf 12885426200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 5704933395) (lf 2056371)) (node (node (lf 14966595743) (lf 123157382692916) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 14967070931) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 9371810785588751483038) (lf 130307497435301)) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (lf 103915728511141) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 10330573011789929414664) (lf 12886179904) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840803) (lf 119311307530437) (lf 7986798679)) (node (node (lf 106113677910173) (lf 13087752250) (lf 106113677910173) (lf 106113677910173)) (lf 138001528610971) (lf 123709890928797) (lf 3211529))) (node (node (node (lf 188423) (lf 3342675) (lf 188423) (lf 188423)) (lf 10920940888539839889416) (lf 869298094524989600) (lf 9076870068535266394278)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 7315628109) (lf 16040960233)) (node (node (lf 103914654638235) (lf 11274838056) (lf 103914654638235) (lf 103914654638235)) (lf 1387137825643986964) (lf 118211661586583) (lf 1007723)) (node (node (lf 11476983971) (lf 139650862661696) (lf 11476983971) (lf 11476983971)) (lf 4362575917) (lf 123710025162911) (lf 3424537))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (lf 32438747504683) (lf 13758931077) (lf 15638257833)) (node (node (lf 46732801122309) (lf 14228185172) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622125) (lf 1712335) (lf 1007699)) (node (node (lf 8117414157133615939724) (lf 11543371820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11437260579116744491030) (lf 12691792317210438565912) (lf 14093884496544902529118)) (node (node (lf 55528894275589) (lf 14362001487) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244535) (lf 12986944727638820388896) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372703) (lf 1876069)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 90671650296583557193433100) (lf 15638143113) (lf 7315742821)) (node (node (lf 118209782210711) (lf 1695768) (lf 118209782210711) (lf 118209782210711)) (lf 12953460905) (lf 14295916691) (lf 9224480056518695862450)) (node (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (lf 101717040857256) (lf 9224371956933029675162) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1441187619047702576) (lf 9003056068993060733092)) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (lf 6936768500368374268044) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 1270064574955216914) (lf 1695900) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12148170915) (lf 9003002018649834406084) (lf 17114783959)) (node (node (lf 123705863938193) (lf 123157785346106) (lf 123705863938193) (lf 123705863938193)) (lf 9224227824150619963546) (lf 1008927827197329564) (lf 3162383))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 680003) (lf 9076870067985174806694)) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 14027432077) (lf 16040730801)) (node (node (lf 103914386186381) (lf 116559507521576) (lf 103914386186381) (lf 103914386186381)) (lf 103916265447589) (lf 9076770979996205891734) (lf 17114816747)) (node (node (lf 1351717) (lf 14362001475) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 125908377247941) (lf 1908905)) (node (node (lf 117110136283283) (lf 15033491552) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 1513254010252525584) (lf 13651140118577370775602)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (lf 11437512784544503480342) (lf 15101272277) (lf 140204578824383)) (node (node (lf 99517413499043) (lf 15302516836) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211759) (lf 123710025113761) (lf 3522861)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 105015911309487) (lf 59930430971941)) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 90673421238059478307602444) (lf 1044953874766020744) (lf 7315497005)) (node (node (lf 963870386419851398) (lf 15301640216) (lf 963870386419851398) (lf 963870386419851398)) (lf 1466419) (lf 8043744303020015894674) (lf 134705476960436)) (node (node (lf 1318945) (lf 13893025846) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665770) (lf 6510321749) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 106115691421873) (lf 61029942616103)) (node (node (lf 14026940553) (lf 3441023) (lf 14026940553) (lf 14026940553)) (lf 8707709974640019669132) (lf 1925315) (lf 16040943791)) (node (node (lf 102814874558611) (lf 15302099044) (lf 102814874558611) (lf 102814874558611)) (lf 12282388627) (lf 9003002017000365523092) (lf 16577650871)) (node (node (lf 1335331) (lf 13087801408) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 69825498701915) (lf 3326223))) (node (node (node (lf 22541666164741) (lf 3539287) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160357) (lf 1728707) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 12885426183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 15906611405) (lf 130857723101360)) (node (node (lf 121506840682645) (lf 126455112319016) (lf 121506840682645) (lf 121506840682645)) (lf 134702322458773) (lf 5973401685) (lf 16846119099)) (node (node (lf 55528357404707) (lf 15301640259) (lf 55528357404707) (lf 55528357404707)) (lf 106115557138605) (lf 1843297) (lf 3424547))) (node (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 12027664488512300269574) (lf 7449960491)) (node (node (lf 117110136283269) (lf 15436144742) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783085) (lf 123709085556881) (lf 2007251)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 6241869851) (lf 1148555360443678910)) (node (node (lf 95119098552453) (lf 17047347326) (lf 95119098552453) (lf 95119098552453)) (lf 69823350956063) (lf 1013431976714764448) (lf 3326257)))) (node (node (node (node (lf 873787397950718084) (lf 3326271) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 140200551866527) (lf 13134568224772871192612)) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (lf 103915460059301) (lf 876621) (lf 130307900350637)) (node (node (lf 48930482233365) (lf 11544002604) (lf 48930482233365) (lf 48930482233365)) (lf 3557187603) (lf 48933972254741) (lf 974935)) (node (node (lf 53330676293657) (lf 125356540198966) (lf 53330676293657) (lf 53330676293657)) (lf 94905178124557991190806554) (lf 123709890978005) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (lf 57727112224777) (lf 869299194305118384) (lf 131407143526567)) (node (node (lf 7674638256168252833928) (lf 1105944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 5436448837) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (lf 1482805) (lf 47834326425623) (lf 7919698008)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (lf 4094124085) (lf 123710025195735) (lf 3277079))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 11953868503918561476612) (lf 15638257893)) (node (node (lf 46732801122323) (lf 1597575) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 663631) (lf 974947)) (node (node (lf 121508719730829) (lf 102266124582956) (lf 121508719730829) (lf 121508719730829)) (lf 9002839869819446395028) (lf 6510288981) (lf 208915397312572)) (node (node (lf 29139809902597) (lf 17046683715) (lf 29139809902597) (lf 29139809902597)) (lf 864795044787617948) (lf 53332555800609) (lf 3408169))) (node (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 14564253893) (lf 16846266603)) (node (node (lf 1237015) (lf 11543085080) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 1712273) (lf 2023635)) (node (node (lf 6375858207) (lf 12080242740) (lf 6375858207) (lf 6375858207)) (lf 9076626847213796245654) (lf 14967087323) (lf 9408965512754617893054)) (node (node (lf 125905424130181) (lf 126458065109076) (lf 125905424130181) (lf 125905424130181)) (lf 69823216705583) (lf 6913040483) (lf 3473717))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e450bc4690a5d 0x244a50cc5550ab6 0x7a50dc55b0aca 0x8a413044b7896e) (w 0x6c42214a1d8cca 0x6a404d4a1f87b6 0x1d4425d4a21835e 0xe9415a4a238e9e)) (q (w 0x194439f4a2587aa 0x1ebc44f87f0944f 0x1fea3f8c08b05e6 0x140404d4a29914e) (w 0x28b6329873a9457 0x1e4e00587950f25 0x28be28083110db1 0x1ff2518c74b0eb9))) (q (q (w 0x226c41d4a338f32 0x28d600584a70f0e 0x20aa51bc8a71091 0xc641a2482b8f42) (w 0x28ee44a88749473 0x1e243c34a3d8ffe 0x1ec23c4c00b0f0f 0x2c04587851142)) (q (w 0x290644e8826947f 0x82a521c1c50c19 0x1b6a522c00f0032 0x19ac1888263016e) (w 0x29264598804948f 0x22cc43c4a4b9046 0x293628a870e90f3 0x1cea527c5550e7d)))) (q (q (q (w 0x14042fc4a518e3a 0x291e0fe8a4694a7 0x209452ac8a71149 0x2966218875f14af) (w 0x296252dca570861 0x169425d4a59833e 0x7041424a5d8b3e 0xd1252fc2b9056a)) (q (w 0x1e7c4274a618636 0x298e51988a88f3f 0x18aa532c1e10685 0x10ba533c6a30406) (w 0x29a61cb875d0512 0x29ae0d581b30135 0xd0a536c1c70469 0x29c61e48a6f83ca))) (q (q (w 0xd0a539c06f017d 0x1e543db4a7583b6 0x1bc15c47958116 0x29de07a83608f6f) (w 0x1743d7889f0f49 0x225c3774a798116 0x29ee3cf8800912f 0x185c30a83430a42)) (q (w 0x29f63af87630dd2 0x212c1a186190a41 0x29f445487990ffa 0x29f645988a28c33) (w 0x29fe3fd88a70f89 0x142c2a44a81824e 0x2a163d088029507 0x2a1e2d485a10975))))) (q (q (q (q (w 0x22dc404c89d1011 0x2a2e2da87669513 0x2a360c480cd0221 0x2a3e30086610c8d) (w 0x203a548c8b31161 0x227443e480f8f42 0xcc4077835c90fb 0x2a56285854e9527)) (q (w 0x178c45288a710d1 0x21ae436886a914b 0x295c21948299052 0x2a662d38532952f) (w 0x2a6e38485270c5d 0xdec1bf818f0225 0x1ec44508838953b 0x4fa54fc08b094e))) (q (q (w 0x182c3874aa1831a 0x2a9618786d89547 0x2a9e4d388d5003d 0x35a439c89d10e5) (w 0x155439e4aa98a1e 0x2ab627d85fc9557 0x2abe47389e50135 0x1cf2558c7090a5d)) (q (w 0x13ec24b4ab38aae 0x27364e6801e956b 0x209255bc1f512e1 0x19b412e4ab99452) (w 0xc1418789609577 0x1fae45387ea957b 0x192a55fc8a10f9d 0x1cbc2a64ac188f2)))) (q (q (q (w 0xc2427d86da9587 0x140c2924ac58d46 0x1e443e04ac78aae 0x1f0628685328f23) (w 0xeb2564c32f06b5 0x7ac1ad4acb8816 0x9840df820e959b 0x229c438420f84c6)) (q (w 0x2b3e17d809a90e3 0x125a3f6c8950fd9 0x1ffa568c4e709d2 0x61404d4ad38f36) (w 0xe0256bc2d115ab 0x225442643818e02 0x102404d484d90ea 0x2b6639887768813))) (q (q (w 0x11a43174adb8822 0x22544554add8e22 0x2b8637d83ac95bf 0x1b9c3af4ae386fa) (w 0x2b9e3a5875e95cb 0x2ba63a286950eb9 0x2bae23c87330a9d 0x1dda576c7530765)) (q (w 0x11e44894aef8d72 0x2bc638e871f1232 0x2542579c68d0da9 0x1c7438f895708f2) (w 0x2bde0f7836095eb 0x1cea57cc6010c51 0xb5c04d4afb8e42 0xcec19c801e95fb)))))) (q (q (q (q (q (w 0x2c0653d852495ff 0x2c0e13081bf04c5 0x2c1620984150135 0x1cf2583ca911145) (w 0x156c39e4b098e3e 0x2c3627885fc9617 0x1daa587c7090a65 0xdf23d1c7a31162)) (q (w 0xbd404d4b118836 0xec40c28afc9627 0x194439d4afd875a 0x10262038408962b) (w 0x153258bc2730761 0x157c39e4b198e0a 0x2c76099809a9637 0x2c7e2e2872f0ef1))) (q (q (w 0x26a590c30f0879 0x1cf2591c41d083e 0x21242924b258e42 0x1cf441286e10f2e) (w 0x7f41af47978866 0x2c9e1e3896e9093 0xeb2594c4170755 0x20e42534b2b87a2)) (q (w 0x2cbe302862a965b 0x18ca598c4790aa5 0x1c4423481f90d46 0x2cd623486289667) (w 0x2ca258ec26f1639 0x10641d64b2984de 0x2ca404d8b378266 0x2cee2e3809a9673)))) (q (q (q (w 0xdaa59ec6e90ebd 0x212a59fc72507fa 0x2d0e4548b41913a 0x2d1635e82fd0db1) (w 0x2ce251eca3d0685 0x2d1e37c86f300de 0x2d2637186e90ed5 0x15025a5c74d072d)) (q (w 0x1c243254b4d8a06 0x22a25a7c47915d6 0x298c3ae4b51913a 0x2d563a2875c96a7) (w 0x186a5abc8a10f09 0xedc1a14b598bfe 0x159447d4b5b8636 0x129a5afc74116bb))) (q (q (w 0x2a0a3c1c783106e 0x15542b1893108f2 0x2d8e23c855096c3 0x26a5b0cb6111f5) (w 0xbfc04d4b6589fe 0x118c2974b678626 0x17145b0874096d3 0x24e438d893b0e32)) (q (w 0x1cec38f89330e3a 0x2d845af893496c3 0x2d8627f86d896bf 0x2dae32287030eed) (w 0x2db635c82290c8d 0x8a449b86591239 0x11e4322864d0c02 0x24e449989230d72))))) (q (q (q (q (w 0x1c7438f87211276 0x2dbe32887190e36 0x2d7c5b78b5d0e79 0x2dc6114864a96bb) (w 0x1a6c5b9c6030c51 0x11a42978a5d16eb 0x1da252ec50b0e22 0xbf404d46378c6e)) (q (w 0x2de652488a296ef 0x2dee498856311f5 0x1944497892b14ba 0x24d432989370aaa) (w 0x1244234893094bb 0x2974499847b0aae 0x24e4329893709f6 0x1944497892b1186))) (q (q (w 0x204252ec555126a 0xfcc2174a7d94fa 0x2dfe2ae88fa96fb 0x2e062df85110a91) (w 0x19125bdc46316f5 0x2dec25d86b30c0e 0x1ccc27d84911702 0x29745bf893308f2)) (q (w 0x1944497892b0aaa 0x1c6c39e4a5d926a 0x2dfe38c873c96f7 0x1cf25c1c71d0e79) (w 0x2d7c5ae8a5d16de 0x10542e4877c96bb 0x1ae439686d916ce 0x45400c827e96bf)))) (q (q (q (w 0xe2c1f081950766 0x110c2c287010e62 0x10542fc8779088a 0x1dd25b7c5c10356) (w 0x11cc3174b858b8a 0x18ba5c3c71103fe 0x2e2630084690cbe 0x7a5c5c46f0a5d)) (q (w 0x1ee25c6c20503e2 0x2c0748781113e 0x1ee605c809a81d3 0x100c3da888f1035) (w 0xcb41ad4b8f8116 0x161409f4b918796 0x1a0425d4b938196 0xf241a14b9589ae))) (q (q (w 0xccc20283ac972f 0x214645988509733 0x1d725cdc0e50695 0x2d9a5cec19f152e) (w 0x8541224b9f8b92 0x1d725d1c6551743 0x2e9e30d8ba58dca 0xd661ac86f906c5)) (q (w 0x244183842b0889 0x1ca410a836886c7 0x11e432f864a9753 0x29d25d5c6010e66) (w 0x186a5d6c3bd0636 0x22a443a87610dca 0x1ff43ff87990f36 0x290652087c68f33))))))) (q (q (q (q (q (q (w 0x1f225d7c46d0c5d 0x155429747c990da 0x2ece03b82b89763 0x1e36253878d1079) (w 0xee4217483d90be 0x217e110837a8773 0x2c225dac66f0db5 0x3942924bb78aae)) (q (w 0x2eee03b816a9773 0x5925dec6610c55 0x19b43154bbf8282 0x4b40cb81669783) (w 0x1c0c3798bc09787 0x2f1638e8a149783 0x2f1e2b0819f0249 0xae22edc5db0249))) (q (q (w 0x21c43ef4bc989b2 0x2f36390873e9797 0x268a41dc83b094d 0x4341bf4bcf8e42) (w 0x1874426852497a3 0x213639f86df0dc2 0x18c25e9c65d0c55 0x80c1b04bd589aa)) (q (w 0x7f41c5835a97af 0x1194334862897b3 0x2f7638f873e97b7 0xa025efc22906f5) (w 0x194c39f4be1859a 0x2f9627986da97c7 0x22c421889f0f5d 0x1f825f4c4ef17cf)))) (q (q (q (w 0x158c3a0479b8f36 0x2fb60c6814097d7 0x1bcc2fe84c90a5d 0x3d449d44c98e0a) (w 0x2fc6065814097df 0x11125f9c0f506b9 0x15543a04bf587ca 0x2fe63d8808a97ef)) (q (w 0x1f1a3d0c7a10f95 0x2b7c43a47c7913a 0xc1c17b809a8f97 0x414395836a90eb) (w 0x2a761108a9c95bf 0x1d845a1cb430a45 0x1f8656987e097f7 0x2982569c597141d))) (q (q (w 0x40451f4a61877e 0xc645cb4bfd8206 0x2f663898bd897ff 0xd6a600c5970a45) (w 0x1f2c30d4c0387a6 0x1ba43758761180b 0x14c437b8538980f 0x14e61ec83588a63)) (q (w 0x14d4604c70d06c1 0xefc5734c0b8e2a 0x30363aa8b9895cf 0x120e2a684830aa5) (w 0xdfc1be82db15a9 0x169c2b7853095ab 0x30462b58532981f 0xedc1a24c138a16))))) (q (q (q (q (w 0x29fc1a24c158636 0x2f2c30d4c178256 0x2f2e2ff86551746 0x30660948a410865) (w 0xd8260dc68d0ec5 0x1b6260ec32d07a2 0x39460b4c1f8cf6 0x21042534c218ac2)) (q (w 0x308e1e289c69083 0x148a612c38b06b1 0x309e1a28a7b94f6 0x30a639686090e1d) (w 0x30ae39686b90c89 0x2a418c89b1061 0x1daa3c0c89f0f02 0x1bd45b84c2d8e8a))) (q (q (w 0xefc1a44b718de2 0x18c13043498636 0x732618c311185f 0x9cc1574c3384e6) (w 0x1a1413f4c3583d2 0x180430186c4986f 0x3fc2da854c9873 0x30f6371873c9877)) (q (w 0x30fe3fe8b510ebd 0x30f439e83450dba 0x310e370873c9883 0x2004436884f0a46) (w 0x31162b1859101ca 0x3114623cc3d0689 0x31161e4856301ca 0x1112624c8d50135)))) (q (q (q (w 0x31361c48c4b861e 0x17ea627c6011855 0x30fc1a24c518ada 0x1b8c3708c2698a7) (w 0x16cc25685ae98ab 0x1af433486d28b5f 0x311448a45b38136 0x1cf436e875e98af)) (q (w 0x1ff444e88a918b3 0xf2461e8a7518b7 0x30f462d834298bb 0x317e25c85ac98b7) (w 0x318625584b50b59 0x18b22a1c5030a85 0x1482319c6330dea 0x1d02373c75f0dce))) (q (q (w 0xf3c1d64c638abe 0x79462d4c658666 0x31a6592899e98cf 0x31141e48c67122d) (w 0x319e2c88c570abe 0x16b4511857f0ef5 0x16cc20986bd0d42 0x22fc487830f0136)) (q (w 0x16bc0d681a711fa 0x2c9448145b398c2 0x31b6222838918d7 0xc3c636841118d5) (w 0x139c36c4c6d91fa 0x16cc6364c6f89da 0x14642c8855f18ba 0x31b659289908b67)))))) (q (q (q (q (q (w 0x315c63385b3120d 0x311448345b3988a 0x12ec2d088fa98af 0x2c143bd8c678d6a) (w 0x17ac48588bf1446 0x31c6273850109ea 0x135c25d85a116dd 0x1de4397866f0db6)) (q (w 0x16a41f04b6f861e 0x2dbc639c7531446 0x1ad4535809b0886 0x1dea5b7c30f0d7a) (w 0x2dbc3bdc77d0df6 0x9545ca82e08efb 0x26c35e8b450dae 0x17b42bf85c9088a))) (q (q (w 0x12ea3bec30f0efa 0x1b6c36c84d70d6a 0x15fc4898557144e 0x2dbe487890b0b8a) (w 0x9fc53681ed04b9 0x1c041f083b300c6 0x1aa43bc85a10b0a 0x1b6c26b8a230976)) (q (w 0x1ae435a8555144e 0x6cc221877b0bf6 0xa1c19f877d0122 0x243c45f890b061e) (w 0x319a3bec9030e42 0x289c36d86d909ae 0x104c53585fb0aaa 0x240c3908b6f0efa)))) (q (q (q (w 0xc3c48588bf121e 0x16cc6228c5718e2 0x29b658287788efb 0x2dbe21084230135) (w 0x1114567c30d159d 0x1102633c5ed0b92 0x16a411283e114d6 0x1c1c3a98a2306f6)) (q (w 0x10441c48c670ef2 0x242c48388bf121e 0xa1c19f877d0e62 0x23ea1f0c5b3188a) (w 0x1ddc35a84bb0b52 0x17245b3844318e6 0xa1c19f85ed0afe 0x1df648788bf1216))) (q (q (w 0x18a453586cd0885 0x1d8434a89170d7a 0x2eb43fe889d1152 0x31cc48284d109ae) (w 0x1bcc3a187531446 0x1df43bd87790e06 0x23f445f890f0822 0x164419f890b120e)) (q (w 0x16cc62283c9050e 0x1b423bec73107c2 0x17243bd4c678cd2 0x2d9c639cb0518e3) (w 0x31de582877a98eb 0x31e622984550921 0x195c48c84fb16bd 0x194447e88bf121e))))) (q (q (q (q (w 0x2524543891c98f7 0x31fe382877498fb 0x31da640c31914e9 0x2d9a63bc5010bd6) (w 0x2d9c36b4c838266 0x2d7a642c5eb0b92 0x193263bc6b918ee 0x1b42643c05100a6)) (q (w 0x12a427384b30d52 0x1ae43968c8718ee 0x322e34a87989913 0x323660387990685) (w 0x31dc30084e91855 0x1ae43318c871912 0xf945d44c778e5a 0x25344f9877b190f))) (q (q (w 0x322627684eb132e 0x23f44818ba11231 0x321c2224ba185c6 0xe3c481891914d6) (w 0x1b6435e88fd117e 0x2e8664484fb1742 0x2e843348c8b122d 0x22cc45388050fbe)) (q (w 0xcfc1a187f90ff6 0x31dc1e48c7b0b22 0x315c62283e10efa 0x23f22d9c2870b66) (w 0xf3c49147fb83b6 0x16cc18c8902900b 0x1df41f08c450ff6 0x13f45118a6c87c3)))) (q (q (q (w 0x1cbc2e285fb0996 0x103c206809a8b67 0x1fee3558a8a8efb 0x1344536c4cb0921) (w 0x2e8638d8bc49517 0x2f162c0857f0a91 0xc4c4638b3b12a1 0x2cee275830f05fe)) (q (w 0x1b6c26b867b0975 0x171c5b34c578db2 0x13ac50388f718ef 0x30fe3a28c3e98f7) (w 0x29762af85a914b9 0x1a6c4798c771409 0x297425d86b30da2 0x155c3288c5718f6))) (q (q (w 0x195c2bf84eb09f6 0x31e462b8b3b0cb2 0x13ec2fd84eb0afe 0x29762ab85550ca2) (w 0x23ea59dcb1b1229 0x1cec39e8a5d0362 0x1c6c48d4a5d9676 0x140c5fd4a5d94ba)) (q (w 0xf8452e89069677 0x158c48343e1988a 0x7e4300862c94bb 0x297652e873c8c5b) (w 0xec25fdc9910e42 0x311603a815115fe 0xd1a63bc7550975 0x91263dcba30fc2)))))))) (q (q (q (q (q (q (q (w 0x157c59247e18fc2 0x322655989be990f 0x17142b68b190ef1 0xbdc2214c8b8e5e) (w 0x1cfa647cb050136 0x324e3908c918cb2 0x29ac58286bd0ef5 0x16ca64ac5ed0366)) (q (w 0x1a7436b45b38ada 0x289c62b4c978d6a 0x326e1c784469933 0x24bc33783db0362) (w 0x24ca497c30918de 0x325c5438c950b66 0x22fa64ec30909f6 0x17144e84c9f8ac6))) (q (q (w 0x13ec64a8c9d0bf6 0x32762aa8557193e 0x32664b489651931 0x1ad464c831318e9) (w 0x232c4b285a1150e 0x155c48f84fb12d2 0x248a2d9c5b312da 0xcfc4978993150e)) (q (w 0x31d627d8309192e 0x198c64cc6b90db1 0x269c5438924993f 0x32862058442934f) (w 0x327439e4ca3879a 0xcfc4978c750e42 0x325439085b298eb 0x2594465896912ba)))) (q (q (q (w 0x158c47f45b398ea 0x16cc4ba8b7b18eb 0x18fc57f870e992b 0x16042c1842b0c86) (w 0x16c4221825d096a 0x1bc15682ab00da 0x6cc03186c5017e 0x135c0468091011e)) (q (w 0x31e423a8498855b 0x31041df89a6993b 0x18f4320870f15fe 0x315c23d85810b06) (w 0x1b642c8845500a6 0x11d62298474994b 0x2a1c653c0e511f5 0x11d42498455194a))) (q (q (w 0x1c5c64e85550ada 0x1b6c26b8519067e 0x65264ec4fb0cde 0x15b419e81150812) (w 0x190c31f85fb0e1e 0xb743628a6b0136 0x16042c185850afe 0x4c0fb8c5704ba)) (q (w 0x3274007800d0022 0x2b1438b869d055a 0x24bc33786db0db2 0x146427d8309067e) (w 0x110c20489a6822b 0x17c462083b5077e 0x269a31fc5910aaa 0x190e1da83bf075e))))) (q (q (q (q (w 0x20b418c88030689 0x1d8c2b188af1206 0xb7c16c86431882 0x16142bf85fb14d6) (w 0x18fc63c8c570b06 0x1b6c34686d90b22 0x2a1c47d463f89f6 0x13431f80e51216)) (q (w 0x1c5c34e82ad022a 0x19bc56286db0db2 0x1464497830909f6 0x1bc2d84115867e) (w 0x315a156c0bf09b2 0xf34223463f98f2 0xd8e04781b306c6 0x111c1ed8b7b1275))) (q (q (w 0x1b5a2f8c5550be2 0x16c416f86438d4a 0xf6c1e6857f0856 0x111422385fb0326) (w 0x102449245b18612 0xed41df843f1186 0x1d1418c8c52958b 0x31042b1891b1206)) (q (w 0x16c40d88ac5194e 0xcfc1c783630be2 0x45418485910a32 0x13ec2d98c95125e) (w 0x1bc0b04115867e 0x16c65448c2c86c7 0x266a2d9c4ff14e5 0x16b22f8c71f0e42)))) (q (q (q (w 0xeb2258c4a90962 0x2bfa497c5830b0a 0x1614497816100ea 0x58458e82b494e7) (w 0x16bc53985ad09b2 0x1cf226cc4b118c2 0x2d445734ac58be2 0x314e26b85ac96a3)) (q (w 0x31842d78a7309b2 0xc241ed844289b3 0x157c2b1891494e7 0x2f3e38d8bce98af) (w 0x32565828c798e7a 0x6b42d94c9d98ae 0x2c9446945b38612 0x327662b8c9d194b))) (q (q (w 0xebe1d787070751 0x5240d3809b04de 0x16bc1ed84b109b2 0x2dae35c8b6a89b3) (w 0x17c44d189a108f2 0x1c6438d87210e3a 0x19bc654c73d194f 0x1a3415c4cab98ae)) (q (w 0x32ac1c7843e995b 0xc241ed85b3193a 0x146425885af067e 0x2c944ae45b3822a) (w 0x326a655cc57193b 0xc2419f81ad00c6 0x16cc28c85af07b6 0x12c464a81151956)))))) (q (q (q (q (q (w 0x16cc0268c570a32 0x1cf22d7c1151956 0x198c4d045b398ae 0x16cc390871d194e) (w 0x26a08ac1150b5e 0x1ed22d7c77f0d86 0x1ccc5b147b5911e 0x32563a2875e96c7)) (q (w 0x152e2a586ff0aa1 0x154627584e70bf5 0x10aa653c6bf0eed 0x2fea215c091011e) (w 0x18ca08ac3e1022a 0x1f52655c6a303f2 0x1fca3eac7af113e 0x1f5404547f3911e))) (q (q (w 0x32be35c86d28fab 0x1362658c6a30c65 0x136622181ad02ae 0x1c0419c8c370eed) (w 0x2d9c09983af075a 0x1d4c20583cf05fe 0x31161ea8c449967 0x1b5a65ac69d056d)) (q (w 0x311415a4cb78d1a 0x311654382770eaa 0x310265cc5630e79 0x158c65dc0e5077e) (w 0x32fe2808c96997b 0x32861e78cb31941 0x1b5a659cb7b12e9 0x2c14660c3130a02)))) (q (q (q (w 0xab2642cc850ef6 0xae400f84cb0062 0x2e540a481370b5a 0x24bc185806f04e6) (w 0x106c59c83ab075a 0x318419983d50ea6 0x116c65842ad8962 0x186429089c31987)) (q (w 0x1d0437081cf0ca2 0xc6c2af873d18b6 0x22a444e884b077e 0xab44d2861995ce) (w 0x236428c81150b22 0x2c6c4e042ad9382 0xab615689c70e36 0xd1a425c6f30c61))) (q (q (w 0x1cf437186e114f6 0xf6c20284d894f7 0x29ea26cc3090a32 0x22fc0e78cc581ca) (w 0x23bc2af83091766 0x24bc2d684d709b2 0x164428c8333080a 0x16145ca44d987b6)) (q (w 0x73c0b082b9055e 0xefc6208c5b01b2 0x1cf4037871b136a 0x1644208877d035a) (w 0xf6c28c84b118c2 0x331e0728c4098b7 0x32ee4da8cbb1235 0x332626584d70dad))))) (q (q (q (q (w 0x1cc435e87771446 0x6b40d38cbb0136 0x12c463085910886 0xf6c62d8b7b0a32) (w 0x4541568c5709b2 0x194435c864c8963 0x1c7447c874111ee 0x157c39e8b7b0e32)) (q (w 0x1366028805311de 0xab426c83090961 0x23f40f08916855b 0x136665f8b6e8963) (w 0xd0c13281cf0561 0x20b44088803072e 0x2b9c45188af1166 0x269418d874b077e))) (q (q (w 0x26ec4db8591188a 0x73c1594a2391b2 0x200c1cb834304ca 0xc6c459882d1022) (w 0x1d7c4d288a3115e 0x1d141da83d502be 0x1a7426c89c71446 0x26dc54388d90b22)) (q (w 0xab408a83e51376 0x298407289069447 0x236462289a518b7 0x26ec4db8a870d3a) (w 0x32fe35a877698c3 0x26945a8cb510ff9 0x23642c88c4518c2 0x26ec4db8a870d3a)))) (q (q (q (w 0x194427d86d4988b 0x271a630c71b0e76 0x1a143448c6115b2 0x200c1a181cf0566) (w 0xc6c57388af105a 0xed41ea815f134a 0x4542c8869d188a 0xab44dd89b7150e)) (q (w 0x9dc1d542b39446 0x288e19986898eaa 0x1a2619983d50d11 0x2dbc4e3871b14b9) (w 0xc2c46c89bb022a 0x200c62d42b38566 0x164457388af105a 0x2a1c1598689134a))) (q (q (w 0x45415689bb136e 0x29761c484468567 0x140436b86850569 0x269c3be869d00de) (w 0x10141ed89a911aa 0x12c435182b091ab 0xd0c13280e5039e 0x2044401839714c2)) (q (w 0x228c45788b3105a 0x2b9c1df874b0636 0xf6c52e83e50b22 0x200e50f88d50362) (w 0xde246ac9a91891 0x26c199804f00a2 0xc2440149a791aa 0xab608a82ad0566))))))) (q (q (q (q (q (q (w 0xdea159cb430ebd 0x1cc41c148038e0e 0x287e027805111f2 0xd2a52ec5631989) (w 0x1de256cc75f14c6 0xdf25a1c5830afe 0x244a622c737021e 0x2d72624c5570ac6)) (q (w 0x2413642ad855a 0x22843e787e5025e 0x5ec2bd808b0f62 0x1da46168677058a) (w 0x20444588b4b0732 0xefc57388a31166 0x2743a2871b0636 0x10143be897512be))) (q (q (w 0x259c46483e50822 0x31023d8c9691196 0x18c23e7c591076a 0x1bcc5ca85ad09a2) (w 0x2e641d7892f0e06 0x7844af89710666 0x310452e83bf039e 0xe240d88149127a)) (q (w 0x259428c843f0886 0x158c07287cf12d2 0x1f962c887b111fe 0x18cc458c6510e81) (w 0x14642d684d109ae 0x7844b881cf0ac6 0x2e562c888ff14ba 0x2e545438c831819)))) (q (q (q (w 0xefc4af8333125e 0x25a446589651882 0x23fc2b180e50f9e 0x24be3f285910f62) (w 0xbec22081a7134d 0xefc49e8389061a 0x1f3c3f28c41125e 0x25a447f856301ca)) (q (w 0x258448f85910f62 0x4561f08115055a 0x1cf4156c5551559 0x59c1d282ae87c3) (w 0x228444547b187aa 0x1f3e25386af1072 0x4bc00587870fa1 0x1f462aa85f68f0f))) (q (q (w 0xaba3f2c7550755 0x20e61ea8167163a 0xebc1d5813b18ed 0x1d4152892f95fe) (w 0x2a1e13983aa854b 0x26a58ec6850509 0x24ba5cac30b05f2 0xf5403b829d00ea)) (q (w 0x225e4598896853b 0xeb2497c5631649 0x12ec57f81370eae 0x9cc13b8075003e) (w 0xf541588bb30572 0xbc26680be95ff 0x4dc34080fd0976 0x5ac0b382af0276))))) (q (q (q (q (w 0xa9241cc3d51072 0x2e52152c3d500ee 0x316e0b38b998266 0xbe64e082f91441) (w 0x171427d856d0be5 0x31de27d85f898c3 0x1862641cb7b138d 0x190c25d46198b2e)) (q (w 0x136452985c10ee6 0x2440478501084e 0x1e8e2da87a289b3 0x20dc44f88870d31) (w 0x13645b74837894e 0xec09b80fc89b3 0x1ec4443c16b02ce 0xf5404d87b180de))) (q (q (w 0x271a662c4170832 0x1cf44e0871b09b2 0xcfc66289a50c32 0x26ec4db81150a32) (w 0x241c2b18bfb11b2 0x2bfc152883889b3 0x12ec09d83a89073 0x20e444380770542)) (q (w 0x221e19983d50d12 0x1be4662c10d06f9 0x18043148b8d0726 0x18544e186330c5a) (w 0x1d745dc868d08b6 0x26fc4e288a9109e 0x1c7c38e889d10da 0x200432887190dc2)))) (q (q (q (w 0x29843a0873d0ffa 0x221c4d2874b077e 0x146419f892709b2 0x23644dd89b7022a) (w 0x241c072856317f6 0x2fec20d8c8289b3 0x271a316c9070ac6 0x270438d81af16de)) (q (w 0x18b44d286190e7a 0x158c5fd88d91376 0x18b6483892709b2 0x134c02080b31671) (w 0x4dc0a184bb003e 0x271c3a983ad0276 0xa94157827316f6 0x26dc52e81cf15fe))) (q (q (w 0x13642b188d91376 0x18b434483d50666 0xa965fd8907124e 0x514443c6a50569) (w 0x9bc3ab83a90976 0x27040d78a211672 0xf5434482a50b2e 0x23644dd89b70666)) (q (w 0x18b449384d917f6 0x1dfc3818646854b 0x27142e2822f0d86 0x194451089c7137e) (w 0x1c6438d871f0e3a 0x186439e87411382 0x249c31682a5134a 0x158c5fd88d91376)))))) (q (q (q (q (q (w 0x2e52152c4d9120e 0x2fec46c89bb0832 0x18644d243a9854a 0x108c5ca44d98752) (w 0x2dec0c987d08c5b 0xb4408a89c7084e 0x2fec46c89bb0c5a 0x13644e083a9054a)) (q (w 0x1bec1c9837a8753 0x26c59c82f5059e 0x316a26cc3d50666 0xf5446c82a5053a) (w 0x26dc1d489bb022a 0x59c065816a853b 0x18cc15482a7171a 0x1a3422d86151386))) (q (q (w 0x22a4427875d0a4a 0x2004370889d10da 0xd1439e86510ffa 0x241c2b180e50e82) (w 0xa9446c89b7022a 0x26941df874b0636 0x2b5a14ec927053a 0x93c1c942a78172)) (q (w 0x1bec0c18ad50706 0xccc1ea8b3909b2 0xbe2127c2a70172 0xcfc12789a50c32) (w 0xa945fd88d91376 0x29ea127c927053a 0x204214ec5970abe 0xe643fc82a59166)))) (q (q (q (w 0xbe65bd89b48553 0x205a1d4c6590e75 0x22bc1cc84d9905a 0xa7230ccae7025a) (w 0x196457d462d839e 0x9d613a82b08fa3 0x10223fec68d0561 0x2c923d8c3db0f62)) (q (w 0x394316481798ae 0x264c481899d1072 0x1ec440b8519067e 0x1cf2316c519067e) (w 0x3942cb83bf18aa 0x315c481899d131e 0x45462b862d164a 0x1ec4221462d849e))) (q (q (w 0xf6c08a8519067e 0xf6c22347b1849e 0xab61568b24902f 0xb823c2c7850015) (w 0x4541564839844e 0x4b40b342ad8c5a 0xf94582839900de 0x1fe445984431022)) (q (w 0xefc5bd8a611346 0x158c072831b0e96 0x1ec41568903131e 0xab612783db022a) (w 0xab44cb892f121d 0xf6c2028442855b 0x32ea316c2ad049e 0x104422147b195a6))))) (q (q (q (q (w 0x315c39e871b0f62 0x18b4156824f07b6 0x5ac2c58bf08f63 0x1df40378a5302ce) (w 0x20461ed8443081e 0xc7c18e81df0f11 0x18b440887b0909f 0x18b6156824f022a)) (q (w 0x1dfc4f987030c89 0x1c6438e86510822 0x2dec39e874113ee 0x13ac274890f0ac6) (w 0x93c156862d09da 0x2c5ab87ba849f 0x18b63da808a855b 0x1ec628181050a81))) (q (q (w 0x1ed639984790c89 0x17da127c24f16b9 0x104422248118b8a 0x29ee0278a8c94bb) (w 0x30da546c14d1725 0x13b43624ad385b2 0x11ee22a847a8d8b 0x17522e8c4eb0ba1)) (q (w 0x116430645d589d6 0x290e22c8a428c1b 0x174a28bc4570a2d 0x14411a45d389d6) (w 0x8c60288230846b 0x45a119c0510465 0x13c0884117809e 0x44e02781128223)))) (q (q (q (w 0x2a4a032c04d00c9 0x1c445c44a938e2a 0x2b5e2768c3895ab 0x41a533c71314cd) (w 0x11c0844107808e 0x11de02584768213 0x17202dc04500b5 0x112c22f405d808a)) (q (w 0x16ee27185ba88bf 0x1aba2dec4e30b79 0x112c23046af89ca 0x13be26f84ee88c3) (w 0x872284c44f0a11 0x12410d421d8092 0x86e27286b08093 0x2ca2358c321167d))) (q (q (w 0x194c5ac4aff8666 0x2cfe4a68c7c9653 0x31925abc66f1861 0xc246514b89880a) (w 0x2e4e38e8a2c971b 0x2d3a571c33315c5 0x16942644b4f8e66 0x1ec62ac87b08993)) (q (w 0x29e250cc55f1431 0xf545a34a79808a 0x2fc62ab8bdc968f 0x2ce23e7c4e50f9d) (w 0x11c5fe4b398666 0x18fe637863e97f7 0x2a5c6cb8d1941 0x1e3c005478b8f16))))))))) (q (q (q (q (q (q (q (q (w 0xb63ce802c8017 0x22a3c7c7b30115 0x1f5c0de408b8f5e 0x129e41f84a6837b) (w 0x14223cec8470a11 0x216c2be4509908a 0x19e644286788afb 0x19e2377c8990ddd)) (q (w 0x225443f46799166 0x1ece43688548f5f 0x15f2016c86d0059 0x229c409457d90da) (w 0x6f644e81bc8faf 0x1fba377c89d0ddd 0x20b43f147ef905a 0x1f3644f87cc8fc7))) (q (q (w 0x1eaa045c89f0115 0x22843c247ab9142 0x204e4508b2c8f0b 0x1ef2416c89b1069) (w 0x226c3ec47bd9136 0x20d644d88808fb3 0x1e2a284c89b0a11 0x219c005478b911e)) (q (w 0x129e43384a68017 0x1f4a3d6c8210f59 0x20843ed47d39042 0x1fa641087e88fb7) (w 0x207a3fbc8210fed 0x116400f481f9042 0x114e229801e88b3 0x7a255c4ab003d)))) (q (q (q (w 0x112400f445788ae 0x115622a801e8893 0x7a25ac4b5003d 0x272400f482191b6) (w 0x21164b2801e907f 0x7a423c949003d 0x276400f485593c2 0x219e495801e90b7)) (q (w 0x7a436c9dd003d 0x25f400f487f93a2 0x22164db801e9103 0x7a447c993003d) (w 0x275400f48959216 0x6e00d84ba803f 0x12ea009c0130975 0x237c25d401d803a))) (q (q (w 0x138422684768977 0x11ee274847a88ef 0x1152224c8dd0891 0x10c410445580a6) (w 0x20fe470883e9043 0x211225dc8e30975 0x231c42348459196 0x215647c8854908f)) (q (w 0x219a42dc8f310b5 0x23dc43648679186 0x21fe475887e90db 0x220244cc8e71399) (w 0x23644424881919e 0x223e469888e910b 0x7a44ac8bf1129 0x1cac3d8401f91de))))) (q (q (q (q (w 0x226e1ea8b388f63 0x1a8c00e80130419 0x227615a82af0d3a 0x14da44fc03900f1) (w 0x6c44c48a188a6 0x9cc13b8013114f 0x4f425a48b393ca 0x192437e864c9187)) (q (w 0x230c19d83b08c93 0xda246cc757096a 0xc641b548db8632 0x1be4386853691bb) (w 0x1bcc382853491bf 0x238e19c83b091c3 0x23662c2875711b2 0x102404d8133075d))) (q (q (w 0x24ae38886309217 0x242a4a4c70115c1 0xbde1e682f7060e 0x2fa4b2c7531595) (w 0x1d4c1d5497d80be 0xeba4c9c3330836 0xeb220cc1330832 0x1e22461c7571186)) (q (w 0x2e224dbc31d063e 0x285a4e4c13b0eae 0xce425a49cd8e22 0x106c57649d18676) (w 0x180c38749d58666 0x1d5c2c749d98e22 0xd14514880693bb 0x24524f0c31911ba)))) (q (q (q (w 0x285e50d8a030aba 0x2b2e00f85651129 0x2b8648d8565141d 0x2bb64ce85651205) (w 0x2cb644a855d10fd 0x110a59cc6f30759 0x1f9400e4b898612 0x1bd45874bfd84e6)) (q (w 0x112441f8a3e961f 0x1afc303868a8893 0x1ede1ea87b6947f 0x14ca618c5010bf9) (w 0xaba61bc6f30e0a 0x254a61cc3d500de 0x191262dca0b0cb2 0xda2632c72d0d7e))) (q (q (w 0x744534c7d8e4a 0x7400d8aa6914f 0xee617583b8954f 0x1914641c7090a91) (w 0x744224ca188f2 0x3ac0a04ca38036 0x9b265dc16b02ce 0x1f9e33b800b0fce)) (q (w 0x332e19880eb06b9 0xd6a666c0f102d5 0x17da667c32f03de 0x3941a24cd18b6a) (w 0x20945148a7499a7 0x2a26544876899ab 0x7400d80131109 0x6c009888099af)))))) (q (q (q (q (q (w 0x141c2914cd9803a 0x328e0098ca28a0f 0x1c3a553c013154d 0x176c2914cdb838a) (w 0x21443e4879f0f62 0x140c2b087f91002 0x81c5d745db820a 0x43c2e9854899bb)) (q (w 0x338642887c299bf 0x74009801b111d 0x67c49a4ce3932e 0x63c064811299cb) (w 0x186a673c37b06fe 0x260466c4ce983ba 0x17fc32a861a9303 0xfd41fb878e99b3))) (q (q (w 0x337e66f854e99d7 0x33b60238045024d 0x335a677cab9085d 0x4c45349bb9376) (w 0x119432f8628914f 0x3f606580fc99af 0x2d9a678c825085d 0x6c4234cf3881e)) (q (w 0x33d64a68013003a 0x1176292845d0f09 0x33de2278451112d 0x33e627284e30ecd) (w 0x1daa0d2c7d50349 0x42267dc17302ea 0x21842dd42ad855a 0x33fe2b18b7a99fb)))) (q (q (q (w 0x340617483e9085d 0x340e0cc83eb0861 0x3416227844b0a49 0x4243dd8abf025d) (w 0x130429247bb818e 0x138c2f24abf8a46 0x11643874d0789be 0x16f42f24d0988ae)) (q (w 0x179641884608b7b 0xd841ac832b0721 0x343632c87409a17 0x343e195838506b9) (w 0x344602380450251 0x2252689c3ed0771 0x7268ac0eb01e2 0x4aa68bc1ef1766))) (q (q (w 0xd6a68cc059033a 0x20ea68dc32b070a 0x1c7c5a64d1d936e 0x347e2b68810969b) (w 0x3122690c4f50bf1 0x348e2aa8c571022 0x229a692c71b0e75 0x1aac3da48a793ca)) (q (w 0x159455689fa9a4f 0xdaa694c7410aaa 0x1dc26e4d2b87f6 0x34be0cc84309a5b) (w 0x17145298b6f0ef5 0x18c630286309a63 0x1102699c19d0f1d 0x110269ac411070a))))) (q (q (q (q (w 0x33ce1c2844719e6 0x2a7a598c7331661 0x34de4f689d711e2 0x259c4648963153d) (w 0x2f4e3008bd29a73 0x17c45e78d1f1339 0x112c2904d3b8e42 0xcc4447444f889e)) (q (w 0x137c27185e09a7b 0x2114075891e89bf 0xd6c103820303e6 0x17861c2832b1a1e) (w 0x24d407580f1003d 0x35060bb83989a7f 0x350e1ec83d7123d 0x25ba41ec83d0b39))) (q (q (w 0x10ca6a2c93507ba 0x342a6a3c2f1033a 0x17826a4c7130406 0xff43b445e18e26) (w 0x35361908ba89a97 0x353e1dd83bf12f5 0x13f40878b6f0b5d 0x15242fa854b0e0a)) (q (w 0x240c48c8af10b8a 0x1c6c390871d1236 0x155462b8c490e32 0x243c45f87410e76) (w 0x8b432345af9222 0x198c6a8c7350c12 0xba41fa842e9aa7 0x355e184824e9aab)))) (q (q (q (w 0x2a7a6acc6b91a61 0x1dd2494c8c11252 0x34aa6adc6b50e9e 0x327a081c3210206) (w 0x5bc1cc4d2b89f6 0x26646ac89fe9abb 0x1c8438e8a0113f2 0x239c4f2871b0e3e)) (q (w 0x35861ee89309abf 0x358e07880eb1131 0x24c25f5cbeb1a51 0x35742184d2987b2) (w 0x2bec4814d5d87d6 0x16be5f585ae9acb 0x2f4a5f5c39106b1 0x359e38986a30406))) (q (q (w 0xf044e189c512c2 0x330c2924d698776 0x330e1018d4901b2 0x179c29084bf09dd) (w 0x316a277c19f0b2e 0x22c42184ef1a62 0x351c6808d030d72 0x28445098a05133e)) (q (w 0x27b44f788f311e2 0x1c7c3908cc31386 0x21ac39e86e10e36 0x22a4456882b1682) (w 0x195c6b48651115e 0x1b42421c5630cb2 0x316c661c4fb0d72 0x21b2698c6511422))))))) (q (q (q (q (q (q (w 0xf46b5c93901d6 0x299c65886010c0a 0x284a6a4c2031a92 0x35246988d6d96f6) (w 0x1d7c3ae85970d1a 0x35a43a586511086 0x210e2b186590cae 0x2834698c479189d)) (q (w 0xbac5ce4d499406 0x270c4b88c5b1adf 0x34445f34d718cb2 0x351c681819f09de) (w 0x2f9e23c8c2a89df 0x27146b9cd31137d 0x235c3c94d7589de 0xb0c34c84ef04d2))) (q (q (w 0xe741cc88890cea 0x118409688331062 0x37407184c302ca 0x30042908b5d01b2) (w 0x113c39e84df0dc2 0x20ac3d08b4110d6 0x22bc45488ad054a 0x165c3af8c3d1146)) (q (w 0x267a34cc5630e96 0x316c5098a051ab2 0x1c6c4f788f31422 0x2572419c7210e3e) (w 0x25bc4b9896d1ab2 0x280a444c8cb12d2 0x9ac14948cb88f2 0x23a465d8a9f00ce)))) (q (q (q (w 0x17142e489cf13ce 0x1ddc3bd87511196 0xa4e30086b91856 0x2834479cd1f140d) (w 0xbac1dc83e50526 0x340432b86511112 0x13ec2b685fc8527 0x35de5078a091ab3)) (q (w 0xa4e6a38d030525 0xa4c4e08d1f137d 0x1c7c39088331aee 0x1cf45ae87190e36) (w 0x1d74457882b0fde 0x196432b8d690e96 0x140416783148527 0x1ae432386d10da6))) (q (q (w 0x1d9a18ac72d0c02 0xc544794d798d56 0x1c7c4198d771a92 0xa4c346873d0e36) (w 0x158c2cb85950b36 0xa4e32886590cae 0x1a6426f8d751ae1 0x195c32c86510bae)) (q (w 0x21ac45787a11056 0xe74161871f115a 0x2d740b2812d0732 0x2d04370852301b2) (w 0x158c454873d0dc6 0x1d2c3af88a3054a 0xbac69589c48d33 0x2c7c5034d2b85c6))))) (q (q (q (q (w 0x1a3431483150e06 0x342c0e78d2b052e 0x20cc44487131a92 0x22bc3f786510d32) (w 0x148422d87210e3e 0xe641f2816b00ce 0x3645ae8165025a 0x1b8c5a086e10a46)) (q (w 0xa942b188a90e7a 0x195c6b4875f1146 0x35da033c74b0cb2 0x19c4e389f509de) (w 0x4b41ce83990586 0x148c06c8b5d02ca 0x1cf437186e10e3e 0x20ac3d08b4110d6))) (q (q (w 0x22bc45488ad054a 0xa4c3af8b7b1146 0x35a43a585631086 0x19e2d786590cae) (w 0x17d2149caf10e79 0x13ec41185550f46 0x1c6c6898b7b07da 0x1a661f2877a8a47)) (q (w 0xa4e69182931855 0x2dec2aa8aad18ad 0xa4e30082931236 0x19c3d1c9171232) (w 0x16bc32b86590ca2 0x210e06c8d0e80cf 0x3002444c3c11965 0x1cf43708bcf1086)))) (q (q (q (w 0x22243af88a91682 0x1d2c2cb8d6d0e26 0xb5c14248438ac6 0x1a8c15886050c06) (w 0xe14634820314ce 0x19441848443088e 0x17c469889a09113 0x11f43684af18e42)) (q (w 0x31a4578873c88fb 0x210e2b188431a6a 0x1cf2419c8330e79 0x35da634cd351a76) (w 0x348e39e871b0e3e 0x158c444884318d2 0x210e32b86590ca2 0x17f2444cc5716f5))) (q (q (w 0xf8448a4c699556 0x33cc48187211636 0x19c42188bf121e 0x11e44fc40678b5e) (w 0x280439e8c2b0e3e 0x18041f0c56516f6 0x1704453484393fe 0xc5463b86a10d36)) (q (w 0x34ac2918a009a57 0x31a2291c96b137a 0x210c4fd84fb1abe 0x1944033891113fa) (w 0x19e2d786570cb2 0x1e844158d0109dd 0x137c4548b41115e 0x1d2c3af88ad10d6)))))) (q (q (q (q (q (w 0x35cc4e344df8b2e 0xf6426f89c3138a 0x2dec370871f16ba 0x137e2b183b51636) (w 0x137c277c5631065 0x20ce32886590cae 0x31dc22985c10035 0x23dc4f9846d08ca)) (q (w 0x18043028603141a 0x19441018a671962 0x6c00984549087 0x1a6c2748c770b82) (w 0xc546158d510d42 0x352447986010d72 0xc56328871f15e2 0x158c32b88430e7a))) (q (q (w 0x114c232801a9087 0x2e0424886b30066 0x11e41168645092e 0x180427d856d1756) (w 0x2f3c47c89f71412 0x1c6438d871f1742 0x20cc4218d2295e3 0x195c03384df0ac6)) (q (w 0x137e2d786510cb2 0x137c419c3d916b9 0x196432887a300ce 0x27ea26fc5af0cae) (w 0x34a4300852307c2 0x27f44ff860114ce 0x194403384df1222 0x1d2c2d786570cb2)))) (q (q (q (w 0x137e37b862880cf 0xc543518cc311e5 0xc5638f86511a92 0xc54291caf1141d) (w 0xc5639e86510e36 0x26123d1c5971979 0x1c6c38f898d17ce 0x26244c586011636)) (q (w 0x158c18a48438f46 0x195c328884309de 0x23ac5af43158cb2 0x31dc68f84eb140e) (w 0x148c3288d4909f6 0x1cf4328871b0e3e 0x158c42184ef062a 0xc5632b86590ca2))) (q (q (w 0x246432c8293122d 0x2dea149c6510cae 0xc5414944ef8aaa 0x34ac35186d08527) (w 0x239c4f286b916be 0x2bc4634431589f6 0xf844fd84fb062a 0x24444fe89ff0c02)) (q (w 0x196432880670526 0x26b2033c5af0cae 0x18046158479176e 0x26c44d9856305f2) (w 0x195c03389ab120a 0x19e2d786510cb2 0xa4e1fd83f90f1d 0x300217cc59714b1))))) (q (q (q (q (w 0x3ac1b043158ac2 0x144c57543e187ba 0x3c444743fb821a 0x3c46b545239246) (w 0x350c2f045af9272 0x24841ed895a8bc3 0x25bc1ed89349087 0x1ece3d9880c91cf)) (q (w 0x19d409787d31081 0x31c3e9c3970732 0x1814533480d8732 0x15162a2877a91e7) (w 0x8c252cc2031961 0x1a546744c0185ba 0xc241eb844698d3 0x330e5318342997b))) (q (q (w 0x22ac3ae4ce98eba 0x22ae63486951476 0x1d8a360c6c10eed 0x1c2429a4a97952e) (w 0x1cc465f4d018dea 0x34ae2e28a829a47 0x1c442348d010c5d 0xc2c27c86429a03)) (q (w 0x34c62ae873e8c87 0x34d619a833708a5 0x17da69dc27d0399 0x28aa6a8c59f0b82) (w 0x28ae2fb85fd0b92 0x11de23b882d1075 0xd6a416cb01068d 0x2c060fa832d07a2)))) (q (q (q (w 0x357e18c83f306d5 0x9fa5bbc31116ed 0x1ecc3d84d69838e 0x4dc1d647b195be) (w 0xce454347b38676 0x8c012882c950f 0x20b60f383468047 0x28dc1a3802b1771)) (q (w 0x8c09587c51452 0xb546b4402381c2 0x35ae27984dc9ad3 0x25e2610c19f1841) (w 0x10c26b6c3c50776 0x22a20cdc3f10336 0x1d2c4c746ef8dde 0x35ce0fe8c249ae3))) (q (q (w 0x192a6bac70d0a65 0xe1c54e4d778c02 0x33840924d7b865e 0xec3194d7d8a82) (w 0xc342234d7f88e6 0xc645324d81835a 0x33660f08cd894cb 0x1b6c36882d30d89)) (q (w 0x360e303870e85a7 0x4426c2c50b0a5d 0x153c2a481910192 0x362643a843e9b0f) (w 0xcd439a822d0705 0x36361e3842e9b17 0x363e5aa83f314b5 0xa126c8c5910ebd)))))))) (q (q (q (q (q (q (q (w 0xa1615c82af0d02 0x97a6c9c1f700ea 0x1d7a6cac02f0076 0x213c1a248a5914a) (w 0x3641a5484f8696 0x69c3be8d889b2f 0x3844db4d89835a 0x366e1a583431b33)) (q (w 0x367606c85910a65 0x367e17881a10865 0x66c1f781a1153d 0x20ea0d0c42f0866) (w 0x1d7c3ae84c70b26 0x1aac54488da9b43 0x1c9432586450422 0x3d46048a989513))) (q (q (w 0x38c3c24c0987ba 0x3d454c4da381ba 0x15842cb85e29b4b 0x1de26d4c19f1b4f) (w 0x1c142898111031e 0x36ae2e285490a96 0x36761a28d9d0ebd 0x334a6d6c1910221)) (q (w 0x41418c80e51502 0x2b9418a4a818ab2 0x2b9652a8a370b2e 0x1d726d7c19f0865) (w 0x1b4a6d8c7470d22 0xc641a14db3860a 0x2d9c3668c729b6b 0x4d42c74c738626)))) (q (q (q (w 0x36e632b873a9b6f 0x64c3bb4dbb8e3a 0x36f635c872d0eea 0x313a59ac7111669) (w 0x36f45b24c4f8cba 0x30043da4b65993e 0x26a6dfc6011756 0xc145d94dc1834e)) (q (w 0x371632887b49b87 0x250c23c82290c91 0x371430089b10cb2 0x26b44c789b50d72) (w 0x1c7c390871b1366 0x3716328873d0e3a 0x371e35986070c8d 0x3726187838b04b5))) (q (q (w 0x372e35986070f69 0x18826e0c1ad1b81 0x7941794dcd83c2 0x37460ec87889b9f) (w 0x15226e7c1e11b9d 0x1e3a6e9c5c50e5e 0x5fc3c747d98fb2 0xafc2f385e30152)) (q (w 0x34ae23c8d2a8bc7 0x311e4128a29188d 0x375636184130eed 0x117e3c0882f08bd) (w 0x37523c0c6b515b5 0x3014574482f8e5a 0x375e2b2873c9bab 0x37663a3868f0eb9))))) (q (q (q (q (w 0x29da6edc66f0da5 0x9d26eec71507ba 0x15bc55642758d3a 0x110c5cf877a955b) (w 0x1a6c35a8cc1160a 0x12ec19e8d08973f 0x250219ec01b0026 0x3e2660c95d03b6)) (q (w 0xcf26efc01b0026 0x4442a9433d803a 0x115443f85c50e5e 0x12ec00d801d08ae) (w 0x1c4c0f98ac89bc3 0x2f5626d8bd49593 0x13b43978c7f0aa5 0x73263fc4e909d6))) (q (q (w 0x193216dc2d705b6 0x1936399866708f2 0x2e5a3dcc1810f71 0xaa618d874b0552) (w 0x1d821bcc38106f1 0x28a452a83430dd2 0x2cae1968b2a8703 0x97a5e8c33717a1)) (q (w 0x83212fc25b016a 0x1152106c00f0032 0xcc23a4de3866a 0x11d62cb875e8067) (w 0x37962e087510ef1 0x98a6f3c1890225 0x19ec3624de980c6 0x13b427587749bd7)))) (q (q (q (w 0x37be19888849bdb 0x104c6f8c6bd0eed 0x37d6202843e9be7 0x37de026805104c1) (w 0x114a6fcc2d704fd 0x37ee299852f01de 0x10f26fec4790929 0x343a6ffc3cf1b82)) (q (w 0xf1c5744e0187b2 0x216c07589369c07 0x381e569877e9c0b 0x2152566c32f1599) (w 0x1b6a704c1eb03f6 0x7fc1314e0b89a6 0x1ab43b44e0d80c2 0x1522356c72307ea))) (q (q (w 0x1fee23c87b50ff6 0x242c0c48c0d04fd 0x37fc180830d0136 0xdf41bd82250442) (w 0x6261998405079e 0xdec13080630ef9 0x3346f34c0d9bee 0xefc1e0895a819b)) (q (w 0x37de114837e9bcf 0x14da707c0c906f9 0x38465c380f30e12 0x2a7242fc33510bd) (w 0xc41304a9d866a 0x10841bd4e1384b6 0x3ac1af4e15844a 0x1441bf4e178662)))))) (q (q (q (q (q (w 0x168c0094e19809e 0x11cc70886030b56 0x29543734e11970e 0x7ec22b46e7946e) (w 0x1c341af4e1b83d6 0x174270ec50f1c36 0x387e3bb87750326 0x44a710c5a10b1d)) (q (w 0x145c3874e23866e 0x10fc2098dc09c4b 0x106c3bb4e27888e 0x3c47024e298ea6) (w 0xf144834e2b926e 0xdea717c9011c5b 0x3682718c37f031e 0x4dc0b44da19bb2))) (q (q (w 0x4342a94e3387aa 0x6454e4e358a26 0x18241118646953b 0xb3c30082349c6f) (w 0x365401e82630c5e 0x370211ac011005e 0x365621f844105f6 0x14cc01e80c908b1)) (q (w 0x105c1bd4e398a5e 0x26a71dc333044a 0x1c2c71ec77d188a 0x35de3308d769c7f) (w 0x36066ca8d810ef9 0x2dce234866d16e5 0x1bf411486671819 0x16dc23b4c0d8e16)))) (q (q (q (w 0x303456044778b72 0x38fa2dbc2290cce 0x16dc325830d05f6 0x199c39a822908f2) (w 0x16de39b80cc85f7 0x16e6202833306f5 0x303611487351aed 0x35de37e86f10c55)) (q (w 0x12e44618df90761 0x4f419d8019001e 0xec40e0827e827b 0x52409f48c3880e) (w 0xa8c1d680bf09ba 0xfc018829f0532 0x331a036c06d001e 0xa7e2b08597078a))) (q (q (w 0x27dc00e801b10a9 0x167c2d2801c89bb 0x37e65318762998f 0x14d23e5c7cb0ec1) (w 0x2dc0324e3f88d2 0x390e13b83b09c83 0x1372722c1c70465 0x215226ec9f70026)) (q (w 0x5ac0b28075026e 0x9a41cf4e4787aa 0x14c23d439f8e96 0x227e26a889e88f7) (w 0x328a4d4c9a9154d 0x181c632496992d2 0x28fe3a78a3e954f 0x210a632c0f51ac5))))) (q (q (q (q (w 0x198c6e548439a86 0x358e39b8e349947 0x2d325e8c73717a1 0x1a845ed4b4d8aae) (w 0x335e3008cd697b7 0x34ea1f0c33107c1 0x1cbc5c24d3b8672 0x372e3988e14970b)) (q (w 0x2dca706c66d1c19 0x1d5c09e4b738e22 0x302638a8c08827b 0x36fa70ac71f1615) (w 0x1cb45b54dbf8cbe 0x370e3528dc296d7 0x2a72708c7111c21 0xc9c1cf4a9d802e))) (q (q (w 0xe7e19c8bfc864f 0x337a485c3cf1215 0x24b44944bfd8e6e 0x337e00c8d7a9253) (w 0x117a6bdc0111b25 0xe246c0445f8896 0x6261c481889b03 0x38e26c9c7151bf5)) (q (w 0x138c23b4dfb8e12 0xbee1c482fa88ef 0x345a224c8210891 0x1544515482187ba) (w 0x28ae3958d308aa3 0x178a68bc3db1b11 0x1ccc3fd45e39a0e 0x13a427686488ff7)))) (q (q (q (w 0x14402986489b13 0x1d3c3a889a89c6b 0x182c69d49a98ea6 0x4f600a813c9a77) (w 0x37ea66fc01719bd 0x113423b4dfb8dea 0x11de38484de889b 0x1a2a26fc13b13b9)) (q (w 0x277613b869d0d66 0x357a71cc13b02d1 0x7a46194d5f8e4a 0x68a619c3390c12) (w 0x20bc11841a38faa 0x1914381860915b6 0x1e223eac72d0c92 0x1d620e9c1df03a6))) (q (q (w 0x77e68484b7096a 0xdec0e682d7084d 0x1bc15a4e499c62 0xd0c6cc8da09c97) (w 0xf145148a550696 0x1a4c2c98a9e9b33 0x1d146ec8b550ebe 0x393e27c806c9c9b)) (q (w 0x22cc44c86a51766 0x1ecc1d5813b04e6 0x287c1ea83ad1136 0xc5c498875302da) (w 0xd0c4cc89ab171e 0x278c4728a6516b6 0x28040f083e513ca 0x22cc72788989ca3))))))) (q (q (q (q (q (q (w 0xeac09d87b704e6 0x287c1d6889b0f66 0x2664199875307aa 0x5b41f583f11356) (w 0x1a4c2c98931153e 0x37643ae875f0d1a 0x25ac7288a331152 0x351c17182e905d6)) (q (w 0x23946cc88251b5e 0xf944e589e513c6 0x394650081e1078a 0x2abc13b8e4f114d) (w 0x9cc106889904de 0x393e3528bb2841b 0xeb409d88a7041a 0x24c41ea86890756))) (q (q (w 0x5b41f889990666 0x1d8a106c33f07ca 0x83454f86930b32 0xb8c17482eb12d6) (w 0x209c4548daf1a8e 0x1d241a189ab1466 0x1ba43a1874b0e8e 0x8dc4e589e311ca)) (q (w 0x8360f0860f078a 0x39344578a851b35 0xfd41fb8d470f1e 0x8346cc8e51104a) (w 0x272c4f188e503c2 0xf146cd420d878a 0x257432a88aa85d3 0x267a6cdc5ff1282)))) (q (q (q (w 0x422726ca1307e6 0x2dea728c62d0f7e 0x2bb45bd4e538aca 0x5aa72bc9a31cab) (w 0x1f9272cc1ad00d6 0x1cbc2e847e58d02 0xeb272dcdf30ef6 0xaba72ec7570276)) (q (w 0x4544cc4e5f84de 0x3cc731c9771cc3 0x25da732c42d01e2 0x266444780eb022a) (w 0x338c46c85a304e6 0x399e46984d70d3a 0x223c07580ed1cc5 0x10b473382b504e6))) (q (q (w 0x398e732830902ba 0x25dc733c42d0229 0x223c07580ed1332 0x57415a82b90382) (w 0x2c6a0aece650612 0x22a45a083150dc2 0x3642c889030eb6 0x26742d189990d1a)) (q (w 0x135c34e8ce30b42 0xd2453187609ccb 0x5746b88e649cd3 0x1d2c734415d9cc6) (w 0x70c19d888e9cc7 0x3982732c7550762 0x25dc216888f01da 0x7b41c74e698076))))) (q (q (q (q (w 0x1a544cf84471cd2 0x1644732898f1cc6 0x53401d81cf02ae 0x5744ae83c901b2) (w 0x168c6714e6592ee 0x39867308e698b56 0x39964bb842d1cca 0x238a735c69b0c55)) (q (w 0x79473148e38eaa 0x24aa731c3c90d2a 0x398c4cf8e6d8d36 0x223c30588e3131e) (w 0x3cc076852d1cd2 0x16447328e671332 0x5744ae814d01b2 0x714104452d92ee))) (q (q (w 0x16445a883489cc7 0xd264bb8cc101b2 0x2d4632c8ba10e7d 0xc4c4858349131d) (w 0x265c296830f05fe 0x268a1a4c15d11a6 0x39963a7852d99fe 0x2e143468b3b1335)) (q (w 0x158c29686b50d16 0x263c6b883c11cca 0x12e430588e30b5a 0x2cee4cc80d90b22) (w 0x310e2b08c430565 0x263c6b8899d0782 0x164446988d90b42 0x26640ae895d01b2)))) (q (q (q (w 0xd24078890301ea 0x2cee59d8ce291b3 0x310e1e0874b1885 0x2e34732cb7b1345) (w 0x16a44ce8c43131e 0x223c46c85631676 0x3d407589991206 0x234c4cb834901e2)) (q (w 0x55c0a680d90b22 0x110a1a4c15d12ba 0x23661408be105ae 0x1a043428c850b59) (w 0x2e3446c84af0972 0x3d44cc89030a5a 0x5740ab88d3132e 0x399c4cc41578692))) (q (q (w 0x16842d48ce28693 0x23662168e608a5b 0x266462085a715d9 0x3642c8842d022a) (w 0x25dc0ae895d0792 0x9ec1d7415782ae 0x180c56e415d8812 0x33040f28255133e)) (q (w 0x1adc17082af12ba 0x376c6604255839e 0xd0c12a82710d02 0x268a12ac6b7087e) (w 0x2a1412a8b051ca6 0xc6c57383bf115e 0x12e42d6815d131e 0x6b42c888d9095e)))))) (q (q (q (q (q (w 0x2674481814902b2 0x37040d38b670362 0x10220a4c8d3132e 0x29cc34e82771c96) (w 0xf244c7895d0612 0x5664698997077e 0x1b5a0aec5a71cad 0xc4c0ae86b509fe)) (q (w 0x10540ae42559cd2 0x268246cc1490886 0x2bb462e4b3b9b76 0xc3c184894112ba) (w 0x23662d3859111b2 0x22bc18d8a8514e1 0x1d8c4ae899f131e 0x1a3434e869b171a))) (q (q (w 0x236404d825502ba 0x5642c888d3132e 0x32fa0acc1491cd2 0x104c0ae42558e9e) (w 0xd240ac82ff0886 0xdc03d41498292 0x10e40c5835902c2 0x11041898b0482b3)) (q (w 0x36f459d4349888e 0x2366469899716ce 0x265c6dd8b651341 0x2364221841311a6) (w 0x1d3c1a4838b1282 0x25dc469899702ba 0x396a0aece690292 0x395c35b874f0826)))) (q (q (q (w 0x265c0ae81a71b82 0x169c73485a311a6 0x101c13d83aa82bb 0x2cee2af8b7a91b3) (w 0x2f864ce815d1332 0x310e3b582cb0ecd 0xae262ec32f1a79 0x69c5b34c8580ea)) (q (w 0x1dea65fce270692 0x26842e78d3d8d72 0x10e458d871d0be2 0x376e469899716ce) (w 0x160c3ba87191635 0x266466485ad0afe 0x1c7458d4e27933a 0x376c71386b91342))) (q (q (w 0x26745f089a3197e 0x5744cc88d3132e 0x19642f8873e97c3 0x1d3c35a899f170a) (w 0x14b44698997173e 0x240c2b1838b1282 0x25dc5f081b1088e 0x39940ae89990292)) (q (w 0x5744cc89030ac6 0x57467f8998973f 0x31c20aec9a31206 0xc4c0ac815d0d6a) (w 0x14b45cf8b670612 0x25dc5f085a90362 0x234c4cb81570292 0x1c5446f83608293))))) (q (q (q (q (w 0xc3c4a0838f00ce 0x4cc0c584430882 0x5ac01c803702ca 0x2aac29841578292) (w 0x2f3c0accb1b1332 0x267455585f682bb 0x5042c58bcf02b2 0x2d9c2218b050812)) (q (w 0x1ec007803902ae 0x5940b588d3132e 0xb7c36b40398292 0x2d9c04d844302af) (w 0x562296c8d3132e 0x1dec35c89a10e3a 0x62c2fc899d02ba 0x13540b2852d031a))) (q (q (w 0x5ac01c84cf09b6 0x17e472b40398292 0x59c01a807b099e 0x2d9c220818b0326) (w 0x234c65f80390292 0x242a0acc447132e 0xb8c17f829104ca 0xd2c3ff87ed0886)) (q (w 0x1a5420483c903ca 0xa462b18c7882bb 0x25dc07a89991206 0x234c5c680d902ba) (w 0x212c1d6415d932e 0x9fc19c86050382 0x1ec25784d509b6 0x4cc4858167006a)))) (q (q (q (w 0x110c2048b6705fe 0x265c204815d133e 0xe44ae814911a6 0x1356075838e82bb) (w 0x135626a8523071d 0x524296c0f500cd 0x110c187838f1282 0x1fb601c815902ba)) (q (w 0x55c3628665071d 0x136c26786d70db6 0x4b40b3807b095e 0x29843fc82a50732) (w 0x3d407989770636 0xf9401c80d90292 0x268c3a681590872 0x265c46987ed160a))) (w 0x5744c7895d0782 0x2af 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1008895386771816544),(17,217903139613398485610763853829),(22,129659803073003585993244677),(25,1026937276964839561),(28,3914970573972014887894427079147574),(36,10847144907794660253730),(45,1188963496839159812),(46,1188972292932182020),(50,92368641532036),(51,8117522257819062239273),(54,22838394147670992534588661047346903572227323732101),(69,14351918195407746891782),(102,14362566807),(116,207993875130454222513822023684),(126,954862087452139652),(129,11437512782895235981337),(131,10256777031044749778962),(132,10256777044239291965458),(136,100066162565266),(137,117658348609682),(138,121501739647029),(139,117659959279767),(158,986391685037916307),(164,8154330178674012430390),(171,4320631147259198868524384449069110),(172,3914970574576846786628061257400374),(174,3914970575483541151339033138430006),(196,609128766129402734851728318598),(205,11806353092076122857503),(208,3568263527607189239452275158109090302256349190),(209,237708063293524588112805756934),(210,237708063957665923211175526406),(222,127243058301481241373081635),(233,119988322805682997972582406),(239,5152341179578190681795455718834308),(262,4300120929181640248120101539487769),(263,4706083584322330994628697533776004),(269,1648386740300070958),(270,10847144912193109426215),(280,819750800968704162),(281,1035923583082487970),(282,4949482416687028394395379795402885),(295,53199119357142800555049013),(298,140204243247294),(303,8560118005452542083217),(314,8670816488142069334179),(322,465521676315952699018382164108),(328,139650191237145),(329,119686534117683002794442758),(334,436895896656183316),(335,436895897461628953),(338,3383611),(339,927846538478362758),(340,18740564079057115447328794),(342,1744450650320982405170890815881220),(345,36875632095519254342238228),(361,9372008967614943248592),(365,8338788606713825362083),(372,983017480915965245561271164934),(379,510089633756252594936701231238),(380,36875816549438196097187865),(381,69823399110544168339185798),(394,12544222866021097349140),(403,11584834533905108590618),(414,41543364945226588714589561438342660276),(420,77076621928289072747643014),(428,846777897163456660),(433,56825896815999337094086801),(444,855785096552431766),(448,15385070996815083905060),(463,539804124335263322627856769187),(468,7919673385),(471,855787295844155546),(476,11806208975238712369193),(496,9002826354621578190995),(509,1040450275608289427),(516,7600927858112328761478),(524,6936818045461833441437),(533,1144019321196298385),(548,3286111874179291240596150509764612),(550,4685950429615417294919),(551,1531274456747122755),(553,887298196832829572),(554,109412279795844),(555,950348591616016516),(556,1022406185653944452),(558,534980375038277396597455464525082944225286),(559,25390246427773483714920452),(560,1459221259950268420),(570,1711434935120339004),(571,1062977070777917636),(573,15436792007),(574,1071986469257142469),(577,9076798001593969721481),(595,14942340130748496445506),(597,923326993851793540),(600,1026913077574279192),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(612,9261278953679904940192),(618,55919534528713237984354358),(620,3547451),(622,1144042962843959422),(623,8191345281055680061597),(631,1777791),(643,12544200349672429223955),(644,14647120165776485146642),(651,981902380739747986),(657,6715430083433273114678),(662,544749839014657448603961958441),(664,990910679573102740),(668,7121271974300132548756),(673,103367511405016791560798230),(674,9408911453614627152062),(677,999917878962077846),(680,77077323026176456141308038),(702,129661795582611912733114394),(727,1035927430970384486),(728,1400689311020204094),(729,15033352277),(731,135801968222359),(732,9076667381809868628134),(733,12913153249393756520478),(734,58493130969887786164267673541648056350),(744,1008928926708973726),(745,1144037465621479582),(746,1144036915530088606),(749,93393098625440303915671572),(752,1031430429822328876),(753,8032705742153564118512365650313222),(754,1787984032748314628),(760,14362787959),(774,1053968771944571042),(780,383798287810446297137320206386),(790,14794640053176776130566),(792,9003074083389556687011),(793,1062977070777794724),(795,945824577910340330971661320231),(799,8560284665580145475760),(801,130855642439825),(804,1071984270166769830),(806,1071983719336976550),(828,124826092376219787239112746),(836,8670825501389309190301),(844,140203706269759),(854,14093884496543895527471),(855,1648378493627318318),(856,1396185707433091094),(864,9408965512754416304303),(866,1144045712696983726),(883,15384998937023700566076),(887,14056968488198980911154),(957,140203706269886),(958,7600927858112060326022),(960,1148555359705112759),(961,14352044320389790793794),(962,14499438098204019703812),(963,222849155601905810708910620676),(964,14647012050793696116740),(965,14794586003383372529668),(966,14794766178158820032578),(967,14610172612439680614406),(968,3318039),(969,15089733908562725355524),(970,15089787958356128956422),(971,217903139096943700241056792596),(972,93393504530379917767442468),(973,3481897),(974,15052948535398095282194),(975,3514709),(976,3547417),(977,436895897058975769),(981,3219725),(982,3350797),(983,3481959),(984,28412966877252667945926681),(985,9224227824150619857043),(986,1071984270166999255),(987,71333523232275341860118673),(988,7600855791170697257094),(989,3320801272524500590615),(990,3252503),(992,9003002020299303198868),(995,3449113),(996,3514649),(997,1607852144429072444),(998,3186971),(999,33551602663466231138893870),(1000,6778445865),(1001,28683330126454147512456834814838543505086860214290),(1002,77077802695573816066187432),(1003,3416379),(1004,10883930309550351187974),(1005,3350823),(1008,11400556238304780271652),(1009,3547433),(1010,8744815141316982169778),(1011,2251510887994791519974630409420804),(1012,3350827),(1013,3416365),(1014,3914975527545929747763790028603446),(1015,3547437),(1016,193133457167108237248782532614),(1017,3285297),(1019,3350833),(1021,63475342889754390547310885662106796150),(1022,6936768500368374268013),(1025,9261373514976482222246),(1026,869298644482179126),(1028,3449143),(1030,28683330126454147512456834814838543505086860214295),(1031,3547447),(1032,9408852908468806017184),(1033,14499618272979467206722),(1035,7121271971551957483677),(1039,3350847),(1040,4787228088294237820824163638861981),(1044,2892097),(1045,3547457),(1046,11363649242107861958661),(1047,1148555359436677295),(1048,3252549),(1049,12953559221),(1050,3252585),(1051,269902968788186869195566759980),(1052,71939609518613187676946601),(1053,14610298737421724516418),(1054,262472305979671137239970709570),(1055,89070240825423),(1056,15053020595190753755202),(1057,106115556081708),(1058,774708206148550700),(1059,756693807639068712),(1060,73752924434039987816964244),(1062,31435797948646748888268820),(1063,983017480915942727563469815814),(1064,3383639),(1066,1144003375592931454),(1069,1026909785281298532),(1071,9076653869361651851427),(1075,89070912028804),(1077,3514721),(1078,1035916984536039526),(1080,3416421),(1081,3449189),(1082,7600927850414807957638),(1084,3383655),(1086,3449191),(1087,963859390498111574),(1088,810737003167514676),(1090,864780198695960640),(1091,7564011843719496286348),(1092,15033426005),(1095,819744202422255670),(1098,89070240825368),(1099,15237560108916392214578),(1100,954852191243370580),(1101,619032286222306828269533659270),(1102,36225641566653671964313710445479657612),(1103,108312365498509),(1104,4949452701291341407418559786696836),(1106,36875816589985437895327776),(1107,1053962173800874068),(1109,36876074875930963876356137),(1112,1908824),(1113,65894279507321682803384404),(1121,41543121430028463827984601657904504986),(1125,1040454672580345942),(1130,837765198806908986),(1132,75566534564927061634728111),(1133,11437512784544503603238),(1134,11437512784544503603222),(1136,1130522268021588116),(1137,8670816494189181952154),(1139,1008912432087433260),(1145,1044961019779457187),(1172,47152018080079915230937104),(1173,8707894651364685938852),(1175,5704704025),(1188,1112493574183149722),(1202,9408708775686597656730),(1204,1053962173263740972),(1214,62870636635070970534658181),(1216,1053962173263806516),(1225,1148521271623344298),(1235,510088726951234441669277515834),(1236,140204578537530),(1243,14647012061241271173124),(1245,1053962173263904832),(1252,986394433817075869),(1254,1031445275444158674),(1256,986391134744920196),(1258,1148520721598988442),(1260,75566940582470409327886514),(1262,9224430509775969018029),(1264,35665599345142918407176212),(1291,15034138713),(1292,73752924596187718491054169),(1293,14362091609),(1294,8523224525002375504008),(1295,855784546460819582),(1296,8301962670360853979270),(1297,8670825501939333521581),(1298,584365431650461100515561529484),(1299,15637332056),(1300,3416373),(1301,57180443566105),(1302,7919689829),(1303,1071984269763879057),(1304,208914457526331),(1305,3449141),(1306,2150158270771006118228631549427716),(1307,3416405),(1308,1387141674270367764),(1309,3481957),(1310,1607818055877279780),(1311,1148547663124029610),(1312,2629913),(1313,1053968771944571045),(1314,1026915284316102803),(1315,8707894628272794050705),(1316,3383607),(1317,2629943),(1318,75566940623001157109170323),(1319,14563590248),(1320,852071),(1321,1013431976714305681),(1322,3416445),(1323,3121473),(1324,1044961020786155693),(1325,1715907196317302816),(1326,9408708773487305949344),(1327,584378427639960483573290868876),(1328,169328750534676),(1329,3121461),(1330,11363649245956488470569),(1331,1044961022799421613),(1332,63144820948319891804539543058653790253),(1333,8301962680807086891142),(1334,8560284664479895568580),(1335,11363649245956354228269),(1336,1387164214124494893),(1337,869299193298288797),(1338,11363464594523139973161),(1339,73752334156244027620753565),(1340,23575750763100529028571140),(1341,12215083159),(1342,3121467),(1343,2531609),(1344,26297272793356932942602248),(1345,9076798002144061595846),(1346,3547445),(1347,9224227824150619988131),(1348,40878466961410820043467013833714229301),(1349,1044956624082018502),(1350,121506639339669),(1351,9076870067985375895718),(1352,3383679),(1353,959370087072440467),(1354,9076770979996407218326),(1355,3984911086825136062496),(1356,73752777004220180549836948),(1357,73753035317186206864400548),(1358,9076761955752708743331),(1359,2150158270771006118235229424582662),(1360,1004422574141300882),(1361,75566940623006104307515555),(1362,1071984268623225001),(1363,1148547113166889158),(1364,7859114700806403817619),(1365,1777782),(1366,123709823819936),(1367,954858789118541908),(1368,9003033546046450606276),(1369,7919558741),(1370,1044958823105216648),(1371,8412530542063915925548),(1372,2629941),(1373,8449401512213265809544),(1374,97318120980524),(1375,12544182333624451440660),(1376,9076843046387410722982),(1377,9408839395470833500310),(1378,14362787928),(1379,1531271707766587412),(1380,1031427681110368419),(1381,1008895386771816537),(1382,9002857885867424686243),(1383,7600927850414539522182),(1384,127557846032520),(1385,131403183644834),(1386,127008962683044),(1387,1144045712361414830),(1388,4501419918139754577940),(1389,1148555359906439351),(1390,1044961022799683748),(1391,11437373172956055093273),(1392,139653010145369),(1393,57430913249740898260172950),(1394,15385021453370891902996),(1395,208913383776309),(1396,1711437684167639085),(1397,1040450275608510614),(1398,123157516853302),(1399,1148555360443621566),(1400,1144041864070701175),(1401,1071984268623085677),(1402,109412682227752),(1403,73751411787513495148585108),(1404,9003074085041173471428),(1405,852023),(1406,5071112489035516588560464538108038),(1407,9224218816401341014189),(1408,9002853382267797348521),(1409,8560118009301034098824),(1410,9408767325230800699526),(1411,3137917),(1412,720983),(1413,7919640663),(1414,1013430876934611104),(1415,1022438076189417620),(1416,77078097640791172657332374),(1417,62266210636771150550663302),(1418,1908854),(1419,75564800543957036674867354),(1420,9261373532570816012438),(1421,7919640661),(1422,1076462577201275042),(1423,1148555359034204350),(1424,7121298999747529744544),(1425,9408767324131020636294),(1426,720951),(1427,1008900880973963325),(1428,1603340847884836900),(1429,9224227823600461521050),(1430,963859390498111577),(1431,9003074085041038721187),(1432,1040453574143393942),(1433,1044961021926940841),(1434,1062977070778040533),(1435,75564800543959785789448349),(1436,9039760383413524512922),(1437,8523620437),(1438,208913383784499),(1439,1053966022695256104),(1440,3449173),(1441,1148553159742546110),(1442,1148545462288375977),(1443,606652885829453025520542392454),(1444,1720444882952634419),(1445,94905362591999278646181930),(1446,1540282755446382614),(1447,8560329700476840099990),(1448,1144040755968016425),(1449,169882734657596),(1450,208915732987964),(1451,101166412513425),(1452,13134568226422474448932),(1453,1387144423317872676),(1454,156),(1455,631419546256490775023692816518),(1456,130857454403729),(1457,1040453574210543766),(1458,77078245412914240096157830),(1459,927847637989965958),(1460,9003002018649834406093),(1461,1148545463832068286),(1462,77078097843478997297979561),(1463,9408767324130752200838),(1464,9039949558238112309417),(1465,1062978720045375657),(1466,1099007517265797316),(1467,927838841360072838),(1468,3121463),(1469,1040472),(1470,11806488200064943972400),(1471,2023512),(1472,9076811514592278274246),(1473,843864),(1474,1148555359906701527),(1475,8560320698775009304709),(1476,869299194305028256),(1477,73752924596188818204934349),(1478,77076621928288521381191814),(1479,2555776747748960717202868393869318),(1480,9002880405515030405284),(1481,843877),(1482,927838841628508294),(1483,1387137825644060708),(1484,62266579589669222207414406),(1485,11363577188362316185625),(1486,36876222431851013101453337),(1488,17047535735),(1489,89464311135655545251635236),(1490,208914457845820),(1491,114861087431616193936982052),(1492,11437445230550093021225),(1493,127008962699430),(1494,1387141124380270633),(1495,9003056068993060470917),(1496,9003002017000365523033),(1497,71334187369106840803901597),(1498,129756332163241),(1499,712789),(1500,102761941677051505598177305),(1501,66498484090646673965162644),(1502,73753182900152593737392292),(1503,4462669911486872350414054800654482),(1504,1130533264211386532),(1505,8117414155483206656027),(1506,9076793500193768792262),(1507,84628386424216046014742548),(1508,71334777741484990446018724),(1509,32644797613767974040444964),(1510,6980042807),(1511,17047142519),(1512,968375087236694163),(1513,1099008066954502308),(1514,9003042556543501631629),(1515,73752924452054386326478996),(1516,8449478083853298319529),(1517,134155788370125),(1518,6980042839),(1519,74357461157846844609806505),(1521,64878099079256),(1522,129757943013552),(1523,1148545463832297687),(1524,24483625881570601938845702),(1525,58035376137028564436680852),(1526,1004422576154566802),(1527,1144031415488389246),(1528,6980034645),(1529,73752334156245677089636509),(1530,869295894964731967),(1531,1777768),(1532,14462598659850004201478),(1533,1582191373794443236556237485244420),(1534,628941247846624910751009652919),(1535,1387138925357015076),(1536,1076460377775333538),(1537,73751374907537796214587549),(1538,14056905430107817787428),(1539,32644834507276463230050340),(1540,68010047306128971646927005),(1541,65289853454974268908798100),(1542,1040457421293019305),(1543,1013427027301343380),(1544,9003002018100078592148),(1545,1098999269787607188),(1546,1387144423317872660),(1547,217895582757101217208311382024),(1548,217897094172621145327458762760),(1549,208923114831932),(1550,9002853380617992962196),(1551,1067482319874031792),(1552,240186059693377558900690329608),(1553,1144019866924589109),(1554,7121289988698977632404),(1555,227807566732857313112256561172),(1556,77078245471474781429055651),(1557,1148545463832297670),(1558,1720444884563509310),(1559,8560118009301034123409),(1560,1013430876934242449),(1561,8523238030303229690019),(1562,56826413396899792099238028),(1563,1130524467246309524),(1564,56523776100114064710279313),(1565,9076770979996205047831),(1566,720947),(1567,169883070070844),(1568,414379548256673812),(1569,14093884496544902397999),(1570,7932955736791659724959),(1571,1445703862924517396),(1572,14362026069),(1573,869299194036560032),(1574,869299193969451168),(1575,140203236565190),(1576,1013431976379154592),(1577,1067476271821963476),(1578,35968937730808280984756244),(1579,15033114709),(1580,208913384013884),(1581,1026943871617933408),(1582,819754649997312054),(1583,1058469072567173324),(1584,140202833838295),(1585,6980116565),(1586,815240603533221972),(1587,130857723273424),(1588,13134550210374361522217),(1589,12214534168),(1590,105565330800704),(1591,15570952368),(1593,77077618196594137348055174),(1594,94563973373996),(1595,123709958095008),(1596,17047142488),(1597,2089338269688743300261433269583892),(1598,11437553316941149913126),(1599,140202162643094),(1600,11363464595622852927529),(1601,9076820523440800456902),(1602,71333560125763489279221893),(1603,6510256183),(1604,963875881293094976),(1605,1148541614467563670),(1606,32644834507276463230066724),(1607,5172524538564969086168087057793158),(1608,64877964754985),(1609,55531243233321),(1610,208915732856892),(1611,1148547111555825837),(1612,1148545463832150192),(1613,58337607591931672511447200),(1614,100067101573164),(1615,140203236393136),(1616,74357719601440902033899735),(1617,15772475607),(1618,12214919256),(1619,9408965512754416640190),(1620,127556100997208),(1621,1044961020786090153),(1622,6936768500367971418221),(1623,1148547662922703024),(1624,1044961020786090148),(1625,139649520173100),(1626,8670816486492600565900),(1627,130855843790957),(1628,7919542297),(1629,4462669911486872444990746554245260),(1630,869295895300382880),(1631,77076621928289072747618438),(1632,6715389554328785559589),(1633,1715904446934171684),(1634,74356870862036485904154771),(1635,8634089657922559262883),(1636,130856716443824),(1637,9002857885867424587923),(1638,66497856869815823421767813),(1639,9002857885867424719011),(1640,1013430876934242399),(1641,11363577188362316300313),(1642,11843079940439588315177),(1643,1099008066954502349),(1644,13134568225872584024105),(1645,75566940622992358264578211),(1646,9003056068993060610181),(1647,9076761955202818711715),(1648,2810137),(1649,1053962173263822902),(1650,1008892082800304153),(1651,74356833941526190629372053),(1652,4501491975733792620580),(1653,119688341966159519812812806),(1654,1261056275853246471),(1655,1391648023146627120),(1656,1873533183275270192),(1657,62266801000143201791901830),(1658,1053962173263708200),(1659,1860053724232704050),(1660,1720444884832141391),(1661,14093884496544901898271),(1662,14462679751585358856222),(1663,8523522073),(1664,8560320693277451124884),(1665,11806208974139200626713),(1666,1531272257522393108),(1667,1585320401054588960),(1668,619044377583409274917980520580),(1669,73751559392992931148497044),(1670,6778716201),(1671,9002880406064719110292),(1672,1261056276323049479),(1673,11806488200064876781609),(1674,815240603533221912),(1675,510089633645599152091604164742),(1676,84628054292737532555853841),(1677,9002880406064719110308),(1678,2150158270771006118239079124484100),(1679,1148541614803312800),(1680,1013431976714674336),(1681,1148555359705088183),(1682,1040488),(1683,1044962122311327855),(1684,954869236559683668),(1685,77078097838972098464899285),(1686,71334740861516989100040349),(1687,11806208975238779363353),(1688,64878166073369),(1689,980472087565787576298069237766),(1690,887309743919513732),(1691,564532698138107373520033136656),(1692,425883413369146834369548369936),(1693,1058448727910678691),(1694,140203236507838),(1695,1008905833206161504),(1696,777463219196383572383053897751),(1697,106115557138476),(1698,1008910232527306796),(1699,11806208974137992618001),(1700,77077581321130277935513686),(1701,115457101795695841518247991),(1702,11437445230550361497641),(1703,105565196361787),(1704,9408852907919050186912),(1705,130857387352227),(1706,11806488200064943906857),(1707,58337054090504974547550261),(1708,123709823836320),(1709,140204243247326),(1710,792376530320781445275872280607),(1711,11437553318590417379350),(1712,954867036999491668),(1713,999917328065290387),(1714,12214665240),(1715,127008962420909),(1716,128654404575399),(1717,1062970472097415308),(1718,102266661511229),(1719,302090014161723499326904541209),(1720,102266796204086),(1721,8449478083853298245780),(1722,9003002018649834152084),(1723,1112518865903722660),(1724,14094388902452215595102),(1725,465521676315952699018717667461),(1726,2393557092557860895820887300947988),(1727,8707908163812835106949),(1728,62266801000143200986570886),(1729,75566940623006105717063858),(1730,9003002018649968648388),(1731,74356907868128918665347221),(1732,127558852665510),(1733,1040435979809480854),(1734,1441187619047604269),(1735,4685959419220137009184),(1736,208922041335868),(1737,544758907139085341769740632196),(1738,510089633866982605022106460294),(1739,1387190602873348132),(1740,567611260799824630936899450311975282876422),(1741,450662164308777353670369443894),(1742,63144577386121457702204973639172268082),(1743,11806353092076122742801),(1744,980563363568345038370747465788),(1745,118780098020886115820675078),(1746,73752777004220180550033565),(1747,12986944728738130296857),(1748,12986944728738130567193),(1749,77078097811945552831103158),(1750,122607761547410),(1751,11806353092076122800153),(1752,208914390417453),(1753,1071986469256929449),(1754,1387141674270367780),(1755,75566055071195379098968221),(1756,7919689769),(1757,843817),(1758,140204511649951),(1759,8523427204578195865762),(1760,7600927848764735201414),(1761,7564011842069960360093),(1762,102261628534842),(1763,1108014716520554662),(1764,8560158544446459527332),(1765,9408668240540568248489),(1766,107598382910851808959569961),(1767,91882088771732427979923472),(1768,982954919004746136508650536964),(1769,9408852906269715611846),(1770,314469414812993869586142437412),(1771,7919640601),(1772,208914390753340),(1774,7859128224800969097373),(1775,70730204155725629590044821),(1776,42373889006630359676255567456345555030),(1777,896316943174353028),(1778,1148553160010981566),(1779,98967589724219),(1780,8560118009301034107025),(1781,1144045712898310318),(1782,140204511772879),(1783,7084364974254185283648),(1784,1148555360443285679),(1785,1148555360443310255),(1786,7121289991998519304368),(1787,74357461130824696754151574),(1788,169881795002428),(1789,68614657803417266240544902),(1790,8560329700476840345736),(1791,4178654280638284606856798135361670),(1792,9002880403315805626516),(1793,1711437684167680045),(1794,8412530538214551748708),(1795,631424986976067842369496899746),(1796,9371761233896812986494),(1797,1044949476518174896),(1798,1031425481550143621),(1799,74355948497810652570755219),(1800,70126147105814232777859205),(1801,8560118009301034123397),(1802,794711),(1803,9002839869818506813587),(1804,1107986675685277831),(1805,7785341243557791547526),(1806,604179122256514814108337602694),(1807,77078245480485829914345686),(1808,75566165760667020611002522),(1809,963870937585008791),(1810,5071211541165059919798140304507026),(1812,1148553160883134647),(1813,1026920231715643492),(1814,105557210341400),(1815,105565196361752),(1816,9076626847213796245663),(1817,66497819940297229112336524),(1818,130857454854279),(1819,9076870068535265927331),(1820,66499000599488434212601996),(1821,9076640358562769789097),(1822,4361228154418754740303500282036358),(1823,9003042551046480740500),(1824,114910240514180),(1825,75566534542408513138040986),(1826,1035923583283822759),(1827,5152276789468475225108085965226110),(1828,345767763136843860664083333211401401696419),(1830,9371972910221762240575),(1831,7564011843719496237213),(1832,1744480360882367976155257424183302),(1833,8523620377),(1834,123157517164598),(1835,139653010604086),(1836,66498041368780108037496965),(1838,8080529691580627828893),(1839,56826413396900891879309452),(1841,8375632551966338752644),(1844,8634071639123922493494),(1845,9003069581441411858596),(1846,8671001163217266835620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2459456,get4 s2459456 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2459456 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c3288bcf0e75 0xd403d84db099e 0xa941cc812d02ce 0x52418d8a610ff2) (w 0x10e41f2803901b2 0x2c144d1874d02b2 0xf044cb88d30fda 0xe60ae898f12ba)) (q (w 0x25dc1c580671281 0x5640a481570072 0x2d644d0403982ba 0x1b5c36d86b90ca2) (w 0x17fc64f89a082af 0x19ec36c86510c36 0x183c34a81570d52 0x197464c415792ba))) (q (q (w 0x26742cb899882b3 0x5762c785f90a1a 0x136e34d86b50dad 0x1b5c3b9815d0ebd) (w 0x338c3a8875d0d1a 0x7940ab415d89b6 0x1c4058815d133e 0x22a41cc812d02ce)) (q (w 0x1ffc51982a51476 0xf9418d8a610ff2 0x2e34221898f1ae2 0xc4c0a488d3132e) (w 0x25741e480d90072 0x28cc4548ae882af 0x5761e481e50696 0x13543f6c27d11c5)))) (q (q (q (w 0x1b6c32e866b0d8a 0x2aec66044d58dae 0x230c1d8834b038e 0x1d5c4e88a85111e) (w 0x2d5467188af027a 0x267c26a868d0d36 0x52c05580b102ba 0x244469807100d6)) (q (w 0x268c4ae83c901b2 0xe418984430856 0x732055c97702ae 0xe3c30281ed04a6) (w 0x574017899f111e 0x25dc06c8313017e 0x52c2808e548297 0x59c06583a50746))) (q (q (w 0x524221842b0156 0x268c4ae80390626 0x19a055c97702ae 0x250467f89a3171a) (w 0x3d41c589991206 0x52446989970156 0x2ae01c8313088e 0x39542fe855518f1)) (q (w 0x524055816b0162 0x2ca20a5c7650072 0x1c744d041579476 0x267c57681590e7a) (w 0x25741e082a903ca 0x26846cd899e82b3 0x1c541b08c2903e6 0xe2c62e894100ce))))) (q (q (q (q (w 0x32fc096815912ee 0x35c4189844307ca 0x2e344c7895d0782 0x16343a8899711a6) (w 0x17e472c8139111e 0x5ac05881650b16 0x268c01c81490156 0x79415441598296)) (q (w 0x1c54033415d8782 0xe2c4a0820b06c2 0x136c4cf815d12ee 0x504671801901a6) (w 0x110c4c783e502b2 0x52c4d18cbf171a 0x59403880b1025a 0xc4c0558e5902d6))) (q (q (w 0x265c4ae8039011e 0x5aa01cc14911a6 0x2ae4a0806f0a5a 0x267c058c2031bb9) (w 0x5ac03a83a918ba 0x323c5e7806701ea 0x234c4cb818b0156 0xe2c4a080390292)) (q (w 0x34e53980388157 0x34c055852d02c9 0x32f40a4838b1282 0xf9453940ab8072) (w 0xa940b3812d0732 0x155466840d38ff2 0x2f3c72b873d0ed6 0x110c1f28b051346)))) (q (q (q (w 0x1fe454880d300de 0x234c4cb80d914c2 0xefc18d8d710612 0x52401c80ab12ee) (w 0x73c3fe40d3931e 0x28cc45183430eba 0x26c40a82a505ae 0xc6c1f2818b0732)) (q (w 0x265c539812d077e 0x25dc6b8830911a6 0x5ac037898f0156 0x52406981650072) (w 0x1a9434e8ce28157 0x1bc0b38a250276 0x52446989970812 0x2e2405580390612))) (q (q (w 0x330c5aa40398072 0x14dc33484768157 0x133436940d38e22 0x1d4c6f941498db2) (w 0x5660d88e568297 0x6c457688b11951 0x34344cf415d8072 0x574582815884a7)) (q (w 0x265c01c81ad11a6 0x56620383ae8073 0x2c5a0aec0dd0a0d 0xf5409d875713a2) (w 0xe8e196835c8553 0x28a452a8b3d0689 0x13562578c5e8857 0x1ea26dc3fd18f9)))))) (q (q (q (q (q (w 0x1ee0b28169015a 0x2992283c6dd0eb9 0x14d2296c42f1572 0x14ba3fec46b01e6) (w 0x72425c4630b56 0x7bc6ee48c38d4e 0xad4352889c91bf 0xb6c0c5809a913b)) (q (w 0x1dc00e860b11c6 0xce40f48c351872 0x5c00882a907aa 0xaac345490b84e6) (w 0x226c21482db05be 0x182c47187550316 0x1bc00e84091646 0xaa41ea833900ee))) (q (q (w 0xb6e13980170022 0x14b2214c31915bd 0x261c4ce89c1078a 0x230a296ca0b12a6) (w 0x16ac00e460b8d3e 0xaa41ea816711c6 0x230e13980170022 0x2e54485c90b1139)) (q (w 0xb6c00b80110552 0xf541d583b10316 0x20924e8c33904e6 0xe061e2842f0702) (w 0x25dc49f8bcb1315 0xada1c0c3811312 0x17d2305c1f10c16 0xa9c4854a258b4e)))) (q (q (q (w 0x9cc16d833911be 0xf5400b80110552 0x230c1d389d09217 0xce446f82db1216) (w 0x30d41818b129187 0x237c44e490b802e 0xebc099890b0672 0x230c1cf807704e6)) (q (w 0xf5400b80110552 0x230c1d78133172a 0x230e139801707aa 0xe7a532c2231865) (w 0xaa41ea807705b6 0x264216dc0170022 0x2e641d7439f878a 0x2aee61d876a94e7))) (q (q (w 0x59a589c0b500c9 0x29fc0924b1789ae 0xabc0f7889c94ff 0x9cc17b8a6505b6) (w 0xf5400b80110552 0x253c32c89fc967b 0x640898d8a96b3 0xaa416d889c9713)) (q (w 0xf5453280170022 0x182411681cd03de 0x10645ca833904e6 0x2e661ea801704e6) (w 0x2e7e1e28cef0695 0x2e7c5f0c1151379 0x73c0b0816701b2 0xebc15b83e5054e))))) (q (q (q (q (w 0x2e5400e81330d4a 0x274444e875505c6 0x5c00882a907aa 0xcfc46182db04e6) (w 0x2e9a44ecb3d14ca 0x1ffc5198a3b1152 0xdbc37183669187 0xaa434e801c86cf)) (q (w 0xad21b7c0170022 0x238c099836f172a 0xaa413982db003a 0xdbe1ea80170022) (w 0x2a4431d844d0ed5 0x8545d187dd10f2 0x113639185ff0caa 0x1f761e2842b19e1))) (q (q (w 0x26244c6868f0899 0xe043ee898b12ee 0xc6463d4381846e 0x25ec4e189c51322) (w 0x16a406c852d0702 0xe9c0b381610b22 0x7bc4e887430ea6 0x9cc16d860b039e)) (q (w 0x12f41ea80110552 0xb8c1f2823706de 0xada1c0c017054e 0xb6c1c083a78d4a) (w 0xe061b783d504e6 0xf5413982db110d 0xe04539444d86de 0x9cc1ea8017089a)))) (q (q (q (w 0x11365ca88868703 0x9cc16d83af0266 0x14b61b783d5002e 0x28e23eec273110d) (w 0xf1421788e39572 0x5840f780d9127e 0x2e543528133056e 0xb8c1f289451282)) (q (w 0xdbc1c087dd054e 0x14b41ea82db04e6 0x4cc58b4381802e 0xe040f4890b056e) (w 0xb6c29687dd054e 0xdbc1ea801704e6 0xe0417b88868703 0xf5400b827305b6))) (q (q (w 0x106422642f786de 0x9cc16d836f05ee 0xe9a17bc3d5002e 0x2bec4bb438183de) (w 0x9cc16d836f0702 0xbdc44e8b9907aa 0x262432c893e874f 0xb6c30583a70702)) (q (w 0x5c00882a904e6 0x2274532836f07aa 0x295c57442a985ee 0x336216dc3c71b1a) (w 0x372217bc1e1147a 0x4041b6436f8cde 0x295c5aa4381864a 0x158c48743a796fa))))))) (q (q (q (q (q (q (w 0x1c7439e8add13ca 0x14b62aa8ad08833 0x28b2305c6651b11 0x28f430d47dd8e46) (w 0x22763988dec910f 0x1ffa485c38706b5 0x11a4248415782ae 0x1cf42aa855713ca)) (q (w 0x10624f2c4e909ce 0x1cf42aa84910c4e 0x27cc313c4e909ce 0x1c6437e866b0c16) (w 0x19ac0fe8dc894e7 0x1524384841895a3 0x279439e89e90aaa 0x27cc27484eb0e3a))) (q (q (w 0x1aa4539866b0c16 0x189a20cc4b30952 0x19ac30589f30e3a 0x12a435484190c46) (w 0xfcc63e44198966 0x183c354460b8632 0x2dea254c4b30952 0x14b439e44b38a5a)) (q (w 0x27dc62789f30e3a 0x31bc12884e90966 0x106425489ef0cd6 0x12a633786d88833) (w 0x27ca259c2ef153d 0x1c6c38e89f7189e 0x10644a6452d89d2 0x188e061836c8833)))) (q (q (q (w 0xc1427684e70951 0x2d5220cc419129a 0xf1c1d34627878a 0x157448743a785d6) (w 0x191439989e90e7a 0x13b46dc89f30c02 0x14b620c852d09d2 0x27bc487c6591a49)) (q (w 0x1cea4a6c4190a5a 0x154c4f489e58e3e 0x18243bf823106ee 0x362439687030e12) (w 0x27dc5c989f31856 0x26427584ed129a 0x27bc32c823709d2 0x36aa04cc4190a5a))) (q (q (w 0x3fc2a944198e5e 0x25362b1873e8a5b 0x193a4f7c2870d51 0x227463f870306ee) (w 0x27cc4cb89e90ef6 0x1c74390871f13ee 0x13ac27687190e36 0x264274cb1509d2)) (q (w 0x3d438a8e008133 0x136e19084da89d7 0x321244ec1f51849 0x122c299499783ee) (w 0xbac6d749e98a6e 0x27de0cb85f893e7 0x3072539cc830c9d 0x73258bc7130406))))) (q (q (q (q (w 0x13b43684b3d8dfa 0x266274809909ce 0x2fca273c65715f5 0x143c22b44e98e2a) (w 0x2e660f9820709db 0x16de1bd85b706f1 0x2f5a53bc71514ed 0x9b41ce4b9f8e26)) (q (w 0x3c403a816884db 0x2f5e1f3842e9747 0x37ea5f9c3b70861 0x2a0c5fe804f0afe) (w 0x1c2423c856b15d6 0xccc1bf4c298c12 0x2fce1f68bf29867 0x124261ac4690a61))) (q (q (w 0x5aa61dc66309f6 0x2cc0324c5f835e 0x168428884de98df 0x31c62b589cc89bf) (w 0x2776303875513b9 0x1c3a61fcc3f0685 0xf42994c798b12 0x11e45b8403d8a5e)) (q (w 0xbc2984b718cce 0x2f1e0728bc698f7 0x31f630f845b0a61 0x18ca63fc3c5124d) (w 0xf244b04c8388e2 0xf244ba4c85878a 0x1842338dfc991f 0x320e3538c829933)))) (q (q (q (w 0x2cd2654c3c51389 0x288265fc6010d46 0x26404d4a218132 0x102604c84088137) (w 0x2bf244dc0991135 0x2645af4afd8132 0x29ae04c8a6a96bf 0x2d9a5a3c099168d)) (q (w 0x2645ca4b678132 0x269e04c89a6972b 0x2c125c6c0991719 0x2645914b058132) (w 0x2dbe04c8b6e9647 0x1df2153c099054d 0x26400e477d8132 0x21d604c8874803b))) (q (q (w 0x4a00dc0990035 0x26467940138132 0x208604c88209983 0x37025bbc09916ed) (w 0x2646394cc38132 0x2d9604c8b6498e7 0x3602668c0991a2d 0x2647084cd98132)) (q (w 0x33c604c8e3c99df 0xcf20c4c0990311 0x2646f0433d8132 0x345e04c8dde99e7) (w 0x1ee26b8c0991b29 0x2646ff47b98132 0x331e04c8cc69b03 0x27421a4c0990691)))))) (q (q (q (q (q (w 0x26456749d18132 0xbee04c82fa959f 0xaa2226c0990899 0x142c63840998132) (w 0x18aa6c4c5a70553 0x15226c5c7090d1a 0xcec00f4d959b5a 0x1ca4393899a9b37)) (q (w 0x28a452a8d9c8e4f 0x25026d5c6dd0dc6 0xafc53c47298e52 0x1ae43234dad82fa) (w 0x376e23286329b83 0x3fc3e280d90249 0x36644124dab9b56 0x27f410681e10862))) (q (q (w 0x253c4f189cb11ca 0x36660288378841b 0x3946efc59718a9 0x36660278d989bc3) (w 0x37b638d8de11401 0x15426fecde11379 0x67c10645519442 0x26a106c3c5053e)) (q (w 0x1ddc2e78dff8d7a 0x153a708cb6f0ef2 0x284a713c04f00a6 0x15fc4e68e3d9a1a) (w 0x1c642858a8317fa 0x2e8423c8ae1179e 0x392e38d871f1412 0x392c72ac29f1401)))) (q (q (q (w 0x392e38d89c7141e 0x1c7c504856b1ca9 0x271c5078e4b0e36 0x118c26e4e4b8e36) (w 0x15b423c8ca31876 0x2e8423c856d1702 0x1c6438d871f1412 0x39665788a129caf)) (q (w 0x158c3a08d0d0ca2 0x392c38d8e571402 0x2812725c71b12b2 0x1a346744e5b9a1a) (w 0x180456a8b35039e 0x33a636e86e30cbe 0x398623580f30a61 0x3102732c3c519d1))) (q (q (w 0x31c429a859101b2 0x281c285856b1ccf 0x1c742348e651952 0x1c3a737c7110e3e) (w 0x8f43a04e718666 0x2a146d7823d8686 0x1b8c3af88af1056 0x39ba739c5650dba)) (q (w 0x1ff47204e6f8aca 0x15ac23c84950922 0x142c38884690cbe 0x39c63a98e709ceb) (w 0x27144df8e75124d 0x39be38f871d1cde 0x39bc4e08e651419 0x159472d4e658e3a))))) (q (q (q (q (w 0x2bac6d585329cdf 0x1644737850b0ad6 0x67c2b2871f1ce6 0x39ce3318be69b57) (w 0x39ba73bc6631855 0x1c7c6d586f51ce6 0x39be6868a109b57 0xf146d54e738aca)) (q (w 0x36ae38e8e731c96 0x2a547138dfb0f69 0x232c2aa86631aa6 0x22a43af87410b22) (w 0x142c1a18a330d72 0x280c62d83c503c2 0x36ac5058a0d133a 0x392c36e86e30e32))) (q (q (w 0x3994390871f0e3a 0x39e62b28d0c9b57 0x39946d589c31382 0x211c37a87fc9b57) (w 0x198c6a983fb0f6a 0x247435c850b0ad6 0x1c844ab89511282 0x392c6d5871d0e3e)) (q (w 0x27e423c8c4e9b57 0x39ee12084329ccb 0x3946108741188e 0x27fa73ec19f0aca) (w 0x39f673e8e659cca 0x39f273fc71d1cdd 0x36ac72586e3078a 0x1b74106871f0e3a)))) (q (q (q (w 0xa7c4a7420d9b56 0x26ea106cdab041a 0x221409d86511906 0x1ecc1d687410d12) (w 0x1d4c04c83330836 0x7844d289611386 0x31fc1df83c9039e 0x3946fe829d076a)) (q (w 0x8344de89451322 0x1c846d58e4b0aca 0x282c3288d48841b 0x254c2b18d0d0e82) (w 0x1c7438f820d13f6 0x1b42106ce4b1b56 0x2c4a641c6b90cc6 0x2c4e56a8c9f0062))) (q (q (w 0x2b0c01780c901f1 0x142c2e28d890a6a 0x12642488b1308f6 0x1c4423484fb0cd2) (w 0x27fa589c9f90ade 0x15bc6954dab8d72 0x230e46183429cfb 0x281434681e10cb2)) (q (w 0x1b8c5038b131906 0x1c7438f84fb067e 0x2a1411e84329627 0x65c3af88af1056) (w 0x15b42f985fb0b22 0x1b8c27d8b130b8a 0x83472583c50dba 0x3a0627d8c82847b)))))))) (q (q (q (q (q (q (q (w 0x39ec60b4e83940e 0x347c7414c178dc6 0x141c3468c17032e 0x1d042c88a331152) (w 0xf146208c4719a6 0x392c371823d01ca 0x8f638f871d041a 0x305e27b85a50be5)) (q (w 0x1d3c3a88b6f1376 0x389c35c8b850ef6 0x271438c850b0ad2 0x171439089910e3a) (w 0x2dba620c71f137e 0x13c2f9877909fa 0x15b42a4854b0e0a 0x1c744e2871908f2))) (q (q (w 0x26fc2e287211322 0x31044de81150e3e 0x2c461998b109883 0x834725823d1881) (w 0x2c4e1e28b12847b 0x327c5ae85a713fd 0x22bc415843305c6 0x17ec2c881970ebe)) (q (w 0x2c4c2e284fb0be6 0x158c2aa871d0dba 0x392c106823d078a 0x26fc69589bc9627) (w 0x15542b18b13138a 0x8347258719047a 0x33d211ec71f0e3a 0x1d3c3a88b6f182e)))) (q (q (q (w 0x389c35c8b850ef6 0x255c38c850b0ad2 0x171439089410e3a 0x392c38f823d12a2) (w 0x1ae45c24b13841a 0x255457c86f3182f 0x141c22d86150d1a 0x28cc3cf88a91772)) (q (w 0x1d0466986511002 0x2c4c4a78563078a 0x8f44a2895712a2 0x392c106871d0e3e) (w 0x264a106c6e10dc6 0x13fc31f423d8546 0x198c3ea42a38626 0x38f23eac4790d72))) (q (q (w 0x28245708ba11cea 0x280438d893b0e3e 0x1afc56d4ae18e36 0x74009886c9627) (w 0x1ae456d4c418036 0x26b411e896c988f 0xed41df83c9166a 0x33a456a865f0be2)) (q (w 0x8f6300871f1cea 0x19a471382a31c21 0x172c285856b18e2 0x114a32fc4110ef2) (w 0x12ec638c01b003a 0x281a695c47308de 0x1c6411e89a10cbe 0x1c8438f871d041a))))) (q (q (q (q (w 0x311c4ce465f95c2 0x311c4914e11941a 0x197c390871d1272 0x17c232fcae1041a) (w 0x1f541064e4b988e 0x94c623820c9ceb 0x159432f8ae10e42 0x197c38e85651cde)) (q (w 0x1c8438e820d1c22 0x311c4cc465f95c2 0x1c74106865f13fe 0x82232fcae10e42) (w 0x8f45704e118026 0x1ff400e8208847b 0x2cd42b586a10d46 0x15943a0865115ba))) (q (q (w 0xcfc11e8a0d140e 0x1bcc381871f0e3a 0x197c3a8874f0e0a 0x1c7c72d423d95c2) (w 0x280a72dc5651cea 0x83472d8e6f8faa 0x396e11e8ae10e3e 0x8f472d8e731419)) (q (w 0x19a11ecb5d0e3a 0x335c1178c531986 0x287c3a08b591756 0x229c2b284111262) (w 0x27ec4fc89ff1332 0x1d4c3a78751047a 0x2b8432f87070de6 0x1c7c38e820d0e36)))) (q (q (q (w 0x1f54502423d8e42 0x2b863ea8e4a8cbf 0x137434686511bb5 0x2724344875b0e82) (w 0x26d450988a9080a 0xefc68681cf1682 0xa742cb8315191e 0x1b745e78a0f1bda)) (q (w 0x39428c871b0dc2 0x274443649c98ac6 0x1ecc2368ae112e6 0x19446e286330816) (w 0x22a43ad87410d1a 0x76c6138b41076a 0x165c18a87a3039e 0x1b8436e86e3053a))) (q (q (w 0x158c072871d067e 0x2746106823d1392 0x2744570ce6f1419 0x8f44e4871f0e3a) (w 0x1a9c66b49d1841a 0x76c4d489b312be 0x1bcc072829d0f46 0x1c744e88ae10ea6)) (q (w 0x83411e89c90e3e 0x343432f8e7e8f47 0x8f44e485630e3e 0x7a11ec7a3041a) (w 0x197e00d8013003a 0x21fa11ec23d16b9 0x1e8e009801b003a 0x104456d8de50d7e)))))) (q (q (q (q (q (w 0x1c7438c85f1140e 0x116c61d49c98e3e 0x158c42684790ada 0x1062426ca0101ca) (w 0x392c503441988f2 0x2b8627e8c5093a3 0x26a264c5690991 0x171c5d584fd045e)) (q (w 0x2f3c47c85fd0bee 0x1c6c38f8a091742 0x1c6c38f8a090ada 0x1c7c6c48a08984f) (w 0x323e38d893b0e36 0x45449d81b1184d 0x10b438d8c8f1402 0x2c32613c23d041a))) (q (q (w 0xcf2586c5a50ade 0x20446a889d90b4a 0x104c0888a6b019e 0x2c7c20884150816) (w 0x17145618e270e22 0x13c42f940cf8ad2 0x1c7458f89d0867b 0x142c06749d18e3e)) (q (w 0x274461340cf9332 0x26a4e8c20d047a 0x234c2e28a6b14a6 0x104420a84130be2) (w 0x83411e8c2713a2 0x16944fc49d18e42 0x33a4e4c71f1392 0x4544e48b1f0822)))) (q (q (q (w 0x10b419f871913a2 0x1c84106823d184e 0x1bcc3818bda819f 0x33c3a8874f0f46) (w 0x347a4e4c71f184e 0x1ae44e8c9390362 0x27242e2877b0e3a 0x323e106823d184e)) (q (w 0x34ac68fcd170a69 0x35462d285a70ad2 0x354445385a91261 0xcfc4e48c8f022a) (w 0x1bcc11e820d085a 0x33c3a8874f0e0a 0x4542fc49c9984e 0x29ac26484f71332))) (q (q (w 0x17c44698ce30136 0x1dc420884150826 0x33c3a787511392 0x8342168c270e42) (w 0x213411e40cf847a 0x284c32c81e11742 0x1c6c38f8a09019e 0x2c4a264c23d1cae)) (q (w 0x15a419e44f78e9e 0x31cc65b433d8b8a 0x28ec50f8b5f0c36 0x1ffc38386b909ea) (w 0x1b7c37183471c96 0x13dc3d1865903c2 0x379438e8a070be2 0x2c321a3c71f0e32))))) (q (q (q (q (w 0x13dc3d189330362 0x1c646f285f1140e 0x345a30dc71f0e3a 0x204461b81b1067a) (w 0x186c58f85690e9e 0xcf638c8de5067e 0x28144fc80e5068d 0x34f21a3c71f0e36)) (q (w 0x33c19e83470b8a 0x274411e820d0992 0x132438e833d068e 0x33e106823d019e) (w 0x17145358a531609 0x104c39085f111a6 0x8f426480cf0822 0x186c4fc40cf841a))) (q (q (w 0x1154541433d8e3e 0x15a466380130036 0x1d3c6d583478b4a 0xcf42e28b1f0ef6) (w 0x45438e87191bca 0x1afc3ba433d885a 0x17142cf83470e9e 0x10442f889a11332)) (q (w 0x1c743908115067a 0x1c6411e84c9019e 0x255a067c20d085a 0x1c7c4a8871d0faa) (w 0x1c6c0678959041a 0x83619b8de2819f 0x8f6285856b1095 0x199419ecc291581)))) (q (q (q (w 0x2e845e782290e32 0x1c6c38f8a09019e 0x1c6c4e38a0f1caa 0x2e8438f8a0905f6) (w 0x33c38d88f9179e 0x60c05681b48993 0x18ba30dc16502d2 0x212e3a888119a56)) (q (w 0x4243dd800904d9 0x1f405284030246 0x1fa43fb881f05e6 0x1a542c987bd1082) (w 0x36846ec82bf098e 0x36bc218875d0ebe 0xa943e488271152 0xd143fc88011466))) (q (q (w 0x8dc38d86dd0dc6 0x261e2819f019e 0xe0c09882250135 0xbcc08680d7013a) (w 0x1fdc37c846b08a6 0x21042998531036e 0x1a542c885930f12 0x37641f282bf098e)) (q (w 0x10c43ae875f1b42 0x1c6441388a91b5e 0x142c0cf82370dba 0x1ad43bf426d8ad6) (w 0xccc1c147bb8e9e 0x4ec32f47bd8836 0x1ae4114864c8fd3 0x14cc23f85368fef))))))) (q (q (q (q (q (q (w 0x168c2d587a2909b 0x191c37a8709109a 0x1ae406c8dc70c92 0x33a450280090cca) (w 0x273c50182291266 0x33c38c85f113ce 0xf14390871f0992 0x342464c80129393)) (q (w 0x172c3b6870b0c12 0x389c2a4864b154e 0xfec23c86670c9a 0x8a4285856b16e2) (w 0x33c4e4871913a3 0x39a45874ac18992 0x328c23c87b51b0e 0x248c586c50b0ad6))) (q (q (w 0x272433286b91582 0x1c8426480cf0e32 0x15ac2348e669393 0x16f2560c7110a16) (w 0x373c2c9807d0152 0x21ac21882bf0bc6 0x219445788ad1056 0x1e242838b9d0fea)) (q (w 0x76430b800b0f16 0x9b451983430e82 0x2406c80e101b6 0x15ac5608e271422) (w 0x1c6c36e86e30e32 0x1c844d083c5019e 0x142c4f889db11ea 0x67c38f871d140e)))) (q (q (q (w 0x1d3c4ec40098aca 0x283400489388017 0x2642004c71d1392 0x244e289bf13a2) (w 0x1c6438e871f0e42 0x392a004c4c9019e 0x10441c4837b0e0e 0x33c38c85f10452)) (q (w 0x14d2136c0090992 0x384c10645bd9b0e 0x83638582290c96 0xe241bd8707188d) (w 0x1c642f1c2290822 0x1ae4586478b819e 0x1c643c589230cca 0x9b400484c9019e))) (q (q (w 0x178c4ce426d8e42 0x1c7438f8a068feb 0x62402885b890cb 0xefc56041898712) (w 0x1c6449c81891366 0x2439089a110ca 0x1c745068565019e 0x1a545a949c984da)) (q (w 0xf6c4b989d194e2 0x26cc1df830f087e 0x272450889390312 0x1c844d084110712) (w 0x1c64004826d0e3a 0x132406786dd0dc6 0x9b635c864c8013 0x32b24e4c3c51379))))) (q (q (q (q (w 0x226c3ad830300de 0x2d044d289611152 0xc546a783c9039e 0x1b7414f829d0b2e) (w 0xed4067833f0dc2 0x394390839f18fe 0x221214ec0091392 0x540068017053e)) (q (w 0xc566a789a4853f 0x244e4829f0539 0xa7e1e28314853b 0xa7418ac33f0ea6) (w 0x5fc5c7429d8992 0x10c40528dac9393 0x2f1c21980231a0e 0x33c11b819f1842))) (q (q (w 0x28cc413886b0f92 0x15943718cd31002 0x26444cc80238dc2 0x1f2614e87210012) (w 0x37f4011826d13f1 0x2426480cf0452 0x1f2414e85650e3e 0x27fc01189c48f93)) (q (w 0x1c74004829d0f92 0x280c3fb899c8047 0x13240678023141a 0x8e390871f0e3a) (w 0x248a14ec3bf1355 0x178c1da87c98072 0x1c6406784c90046 0x1e2c26445e38e42)))) (q (q (q (w 0x37844cc478b8046 0x242b285e30f16 0x33c38c87f50e42 0x132601187210992) (w 0x178e00a800d10d9 0x24e41df81891365 0x283407285631bbe 0x8c26489ff1342)) (q (w 0x1c64004871d0e42 0xf144df4009819e 0xcfc14f40238e3e 0x132620d8b1e853f) (w 0x308c18a8023053e 0xe7a011c0090e36 0x193a011c0230e42 0x37ea18ac6bf0c0e))) (q (q (w 0x181c30484dd0b4a 0x11e45a7864b1702 0x1c642b488f90cce 0x282406782290012) (w 0x284a1cfc71b0e3e 0x2ee428386151756 0x2004519879f1152 0x28042b18cd30e82)) (q (w 0x1b8c38f8a09073e 0x8a4011871b0dc2 0x2d1404d439f819e 0x1c0c27d8dbd145e) (w 0x199c38c8e350c8e 0x1ae432446078d72 0xd1a3c5c6650c9f 0x181c00443478b3e)))))) (q (q (q (q (q (w 0xe7e1cf80cf0452 0x2438c8e7d0be1 0x338a303c39f179e 0x2e04553849109e2) (w 0x116c2b6866708f2 0x334c400879f1772 0x1c842f889990ac6 0x1c641cf8bcf0c0e)) (q (w 0x2406786e10dc6 0x167c31f439f8046 0x19bc27d8b770be6 0x142c713854d021e) (w 0x171406787190ad2 0x26840048ba110ca 0x181e1cf871d0e42 0x31543cfc59118c1))) (q (q (w 0x181c4ff80e50ac6 0xe7c4328ba10e3a 0x1de2011c0090046 0x8a420883891006) (w 0xdec2e48e22873f 0x10441c4839f06f2 0x15b420c43798452 0x29ac1868a5c8833)) (q (w 0x2822303cdcb19e2 0x23e45e78ba105f6 0x1c7c01180cf0e36 0x1c641bc85f08feb) (w 0x17141cf841886f3 0x1fd4067871906f2 0x181a1bcc0230012 0x1de442f87070bc6)))) (q (q (q (w 0x26842e284110712 0x1c843fa837910ca 0x33c00480230e3a 0x172c3bc40098e32) (w 0x26c5b78c448047 0xde6116864a819f 0x1b4a1cfc7511a55 0x287205ec6d1017a)) (q (w 0x1b7423a441996ee 0x178e0098cf288eb 0x28fa303c5a31a55 0x7442d47f584ee) (w 0x244a3fbc0130036 0x2252395c9030e56 0x19743da48018036 0x1d442e587749007))) (q (q (w 0x28fe3328db2943b 0x16b2057c0af02c5 0x1d4c3d9416389a2 0x2c36602875c9583) (w 0x329a589c5cf0135 0x1d440114b538e9e 0x2d7e27f8c9e8047 0x2e7638d80091235)) (q (w 0x244c5ce86b91005 0x200e00486010e3e 0x2438f8aeb1225 0x4c5368dfa9773) (w 0x225461585cb08d6 0x328c6a986631506 0x1ae42858e2708f2 0x1c642858bb9021a))))) (q (q (q (q (w 0x240c38f8913173a 0xd0a536c0090e42 0x243718a851c5a 0x244462b87409773) (w 0x200c48b865914da 0x11e461d4a6d8012 0x2ee443b861d08b6 0x245c32c82370962)) (q (w 0x244c53686df1006 0x26a258c0090e3e 0x1a34741461d8266 0x1d3c3a8801c94db) (w 0x1c7c00489129773 0x246868916978f 0x12c640184b10aaa 0x2006009801d1001))) (q (q (w 0x244a401c07102d5 0x2e7438f80090faa 0x2e72258c4b1046e 0x2c4c3bc426d84da) (w 0x12c400488fc9627 0x8a41368bc68963 0x1c8400489030962 0x1c74004891884db)) (q (w 0x3dc684400984da 0xfc249426d81de 0x18241bc44b18062 0x18240f58e4886f3) (w 0x2e761c382290656 0xe0a406cd411019 0x105e39a822f082e 0x105e20b8b370135)))) (q (q (q (w 0x76c5ad8ab91a25 0x310c3e787669573 0xf141e3895a978f 0x308603a8898980b) (w 0x11c025854311d1 0x150e17584328097 0xad2611c03f0a6d 0xb541194c27972a)) (q (w 0x10ba614c3830756 0xae2621c3c305d6 0x71c1d54c55972a 0xd8c04d4c738706) (w 0x30a263fc015026e 0x28c0d14c8f98e6 0x329e32b87409933 0x10bc21882f10345))) (q (q (w 0x32de16a8e44995b 0x2472674c6a318a9 0x7a679c94307a6 0x228268bc20703e6) (w 0x7ec44c48a188ae 0xb9c0d14d3d83d6 0x3506218842f014e 0x353e0f581fb003d)) (q (w 0x2c0a6a8c3030135 0x3422581c66f16ee 0xccc6474d53837e 0x36863888e3e991f) (w 0x25426d5ce1513f1 0x19a42484dad9c2a 0x19546344dcf88d2 0x36ec4a94c698bfe))))))))) (q (q (q (q (q (q (q (q (w 0x16362c685169bb7 0x125a6efc2650399 0x1b944434de189fe 0x30cc21348878dd2) (w 0x14404980951b32 0x19bc6f04c33809e 0x39241d081cc9b33 0xe86110885f0c0a)) (q (w 0x378618e831f01d1 0x378e10381f3108d 0x584020858502c5 0x30020b1c07502d6) (w 0x16163258645037e 0x310a600c2eb1b19 0x29ca621c3c319aa 0x2d243b485b50d56))) (q (q (w 0xd9c1b582110dd2 0x2d6439d4a738e66 0x335610083609693 0x11e45b180ff14e5) (w 0x27e2539ca911492 0x390c00d4b639616 0x29326f6c33b026e 0x62c09f4a4d8676)) (q (w 0x388e1dd895e9bfb 0x37f61d58dfd0761 0x29245488abb11b9 0x30b42da8a729577) (w 0x1cea539c8231522 0xbd472f4e3f98b6 0x392605485e69c8b 0x3872725c1f506b1)))) (q (q (q (w 0x88c12e4e1d8e2a 0x18dc3054e5583d2 0x182e1f98a491522 0x14ca31bc51d1929) (w 0x32545bd85910aaa 0x363a72bc8b514aa 0x2e6429a4d8f8d2a 0x302e2348c0b1733)) (q (w 0x2e662348b9915a9 0x66c6d884b30341 0x29c434a8df88337 0x12ce30b873a8343) (w 0x37e62b28c571221 0x1e1402ec7a700b9 0x396e301862a8f4f 0x10ac1a285951a39))) (q (q (w 0x15c095442b9452 0x29546d8842a80af 0x347635586d48857 0x397e0f581fb1129) (w 0x275a414c8290861 0x112e228844b0c3e 0x1b52228c32d0755 0xe1c1ae4e67859a)) (q (w 0xcc44224e698656 0x3ac07888469cdf 0x39ce48e893d0132 0xe1c5668d3f06b9) (w 0xb6452f4e758656 0x39ee583875a94bf 0x2c6273ec0991a29 0x2c661998b37021e))))) (q (q (q (q (w 0x1532579c6ab15e5 0x33a273fc513021a 0x38c02b4ce9840a 0x3c4075845880af) (w 0x3a0e04c8b1714ce 0x299e5cf870b14cd 0x24dc4b880991c09 0x38160238e50926f)) (q (w 0x39461ae8ac91a29 0x4a26e2cdc50e81 0xf842914e859c0a 0xe1c4ae89230132) (w 0x3a1e19683611ce6 0x1dc38285151bd9 0x4dc30d8e3301ae 0x186e0f98b2e8a2b))) (q (q (w 0x211a597c19d17f1 0x2fe649e820103de 0x7d40f581fb1089 0x1cd45ef4bf997f2) (w 0x378e0fe8de297bf 0x3a2648e81fb10cd 0xeaa745ca23167d 0x16543af43e387c6)) (q (w 0x2ddc72f825a9d1b 0x1cdc1958e3117a2 0x3a463378ab49d1f 0x3282749c1c508b1) (w 0x1aec04d4ca18e66 0x3a5e110825a9d2b 0x19bc5bb8de90135 0x42c09880d69bd3)))) (q (q (q (w 0x37a4112825a8217 0x5aa098c66f16ee 0x5d46564e998b52 0x148a0bacd550862) (w 0x148c60e4cad81d6 0x6a74dc92307c2 0x16a46f6cded0eaa 0x1d5c6f64e9d8b42)) (q (w 0x3a7e03b806f15fa 0x592750c2110485 0x59a751c1371d3a 0x3a961d7826f1442) (w 0xe5c024c1bb0091 0x20ac0ba8c2c8377 0x5d645188af1522 0x21fa699c1991a65))) (q (q (w 0xe940b04ea781e2 0x38cc03b8dec9d53 0x8041a8888f1d3a 0xf4c4ae80991d36) (w 0x6bc57e4eab9246 0x4ec2d081651d5b 0x3a6c75583510eae 0x234c1ee832d0132)) (q (w 0xc646694eab92ba 0x2cbe0cc8b2e99a7 0xcac61480cd1655 0x32660228c989853) (w 0x2eea757c7131a15 0x217c7154bbb8b52 0x2c041ac86f10e26 0x3ac61e881f5070e)))))) (q (q (q (q (q (w 0x3ace67180751d31 0x26a75ac2f50135 0xd1275bc04f021e 0x37e06f831f863e) (w 0x237a62ec32b18b9 0xf5c44e48df865e 0xde639a8378913b 0x2d4a18ac72d0629)) (q (w 0x1cc45884b538e5a 0x1ef639887bc9623 0x186a50ec72f1439 0x175c6fc461b8e26) (w 0x39fe39b8e7e9bf3 0x237246dc00911b5 0x13c6fd48dd8012 0xe61ec80389bf7))) (q (q (w 0x2e8a65fc65d197d 0x1cc47384ba387ba 0x2a6e3888a9a9ce3 0x36626f6c3d51bd9) (w 0xccc59b4d9980c6 0x42e19b810a966f 0x83274ec3d51d39 0x34674420d8e02)) (q (w 0x3a8e1ea8ea299d3 0x1cfa75cc0090e79 0x244f04ebb8012 0x19e11b806693c3) (w 0x391a11ac1ff0469 0x1c541364e478132 0x2e7639a8b9c9d7b 0x31ca63fc3d518fd)))) (q (q (q (w 0x1c445cc4c73866a 0x6861e481a09733 0x1cfa58cc7371631 0xccc20b4ebf8caa) (w 0x182e004860a882f 0x1b21d0c3350741 0x2455d406d811e 0x66e1e3819a9577)) (q (w 0xe8275fc71d1d7d 0x3aac49143a183da 0x1b6256806c9d57 0x15f2215c3c90855) (w 0x6ec26d457d8a0a 0xdaa0ddc3210e9a 0x68c0b88cfb0dd2 0x4c00e8d089d83))) (q (q (w 0x35606a858c9d87 0x21b22c6c1f51839 0x1cd46fb4ec5826e 0xe1c5ef4df7870e) (w 0x1abc3ed88929d8f 0x1da416486770376 0xa9454884db1696 0x39420ddc3211492)) (q (w 0x349c3b448938e26 0x208c39e8a911892 0xf4c48283ed1a26 0x18046b388ff1126) (w 0x23ec48789170cba 0x224e3a2832b0e36 0x8a47478c490e79 0x30cc44988fd0cca))))) (q (q (q (q (w 0x1d9421689190e6a 0x3a841bd48938e36 0x35541f283f71932 0xf1c1758c010a86) (w 0x1f4a619c7e31056 0x3bc44a4d27898e 0x2c5c47f4d5581ee 0x39461dd83c7120a)) (q (w 0x3a3e2d585a31bd9 0x3cc44a45158a2a 0x39744004ea181da 0x3b2619983d50d12) (w 0x3b2e301869b1669 0x367431381cf1b15 0xf143fc88a31b6a 0x365a6c5c3190e8a))) (q (q (w 0xaf47604d97950a 0x2df421888db014e 0x244128807116a 0xfc2294ec1878a) (w 0x39ae3018e6a9d9b 0x3752767c09918c9 0x1a546b74dd58d2a 0xf1c6c74d6f878e)) (q (w 0x13d43528d2c9b1f 0x2c1e5838e029a5b 0xcb4274c3d309d1 0xf407684529da3) (w 0x169c54c8ed38a5e 0xf601e8d929533 0x364e07680f3003d 0xba276ac591187d)))) (q (q (q (w 0xbbc457878f150a 0x16ac67a4ed79c06 0x3b6e079816a9db3 0x2c5a769ced30a65) (w 0x213a76ec09918ca 0x74e17481d301b6 0x349a427c3c712b9 0x2b9c0bd857b01b6)) (q (w 0xe646168a610c4e 0xa945488a2914aa 0x243a28823104a 0x5ee18d83ed078a) (w 0x5ea0e9c3c503a5 0x243a2882319ee 0x1a84314417b8636 0x18a61e98a768af7))) (q (q (w 0x33de0378ea91871 0x2a1421982e91a65 0x7944578ed71056 0xfd41fb83c51c06) (w 0x37560f28dd49a4f 0xb9c76b882b1a5d 0x380c0f282db115e 0xe1c27442db878a)) (q (w 0x141415944e98666 0x1d544ec45058b2a 0x1a5c34888409a5f 0x3b5e06e87929d53) (w 0x32546d884c71079 0xcac0584edf96aa 0x7f41c38c028163 0x18a2601c3330e26))))))) (q (q (q (q (q (q (w 0x1a843194629865a 0xf4c1e8891e9dc3 0x24841ea895a9dc7 0xf7449e4ee59dc6) (w 0x182401e4ee7923a 0x2cdc0894ee98e12 0x323e382850f191e 0x194018802f1a01)) (q (w 0x11a424a8491016e 0x2de69382da8063 0x1bf4381860504d9 0x19b40fe862f1a02) (w 0xe42136c4690e22 0x1bac30f42db83ea 0x86410b8bfa9a4f 0x24ca10cc36906d6))) (q (q (w 0x2f1a5fdc9ad07a6 0x2f1e67c881319fa 0x224c32c838711f9 0x240c38d87dd0e76) (w 0x38cc23388949127 0x26403b8d2d1a2a 0x33f647f88fb1d92 0x187a449c3f31125)) (q (w 0xd2c39e86eb0a3e 0x22a4542887314e2 0x1a5457481e5115e 0x4dc7524d158e36) (w 0x119c44a80151d4b 0x2641ea80771a5a 0x345447f88fb1d92 0x24141f288931202)))) (q (q (q (w 0x24441f9890307da 0x38bc1e38cfc88cf 0x10b4482890308ce 0x119e1f983ed07ca) (w 0x245a449cec713fd 0x16cc488446788ce 0x1f7448c45b38e36 0x16842d488011946)) (q (w 0x245c5bd8c4911f6 0x119e2d984671222 0x225267ec3a911f9 0x114a68ac015001a) (w 0x30ec1bc804d00c2 0xfec23c84fb092e 0x1554624891911fa 0x1cf432886530cb2))) (q (q (w 0x1c6c2d989170e76 0x1b542e38e949dd7 0x10bc0cb82e30bea 0x7d46e14e958862) (w 0x3bb61da83c711fe 0x134c7768a731d29 0x3a44400804d0b52 0x13ec6cc8b811876)) (q (w 0x24643998ca308f2 0x194432985551892 0x240438d873b0e7a 0xd12539c8fb11fa) (w 0x1cf45148a550c6e 0x29cc76083191c5a 0x22f438d85d7085a 0x16cc481890f121a))))) (q (q (q (q (w 0x2612233c4671dd6 0x245a31bc98b08f2 0x185c5aa446788ce 0x119e233891094e7) (w 0x18046518bdb1001 0x1cf46dd8c491232 0x119c38983d31cba 0xccc1f288fb0e36)) (q (w 0xfb448283f31206 0x1a5c2ca8bc69d2b 0x2d5464a8db10aae 0x30cc45788bb0e7a) (w 0x349432b89190e6a 0x3a54480839303b6 0x16cc2eb842d046e 0x1d1448689090e36))) (q (q (w 0xfcc481833307ee 0x2dda619c3ed120a 0xa5c34686d3117e 0x119477042978fde) (w 0xa5c0e78e6b1002 0x16fc2e387670d56 0x115a14bc66b0b6a 0x39ac38781ff03da)) (q (w 0x200445f86030eaa 0x17d473f85a10b52 0x23ec3358333052e 0x200214bc4fb0e6e) (w 0x1aac36986a10d36 0x16fc2e3876716ee 0xeca301c66b0b6a 0x54c75b880104f6)))) (q (q (q (w 0x17d42a685a10b52 0x1bcc37b8e270c06 0x1cdc19988fb052e 0x78c215427b89f6) (w 0x325434b851d0696 0x12aa14bca5516aa 0x34b403b84711d4a 0xf5404c8ec90b52)) (q (w 0x7545cb442b917e 0x1b4a238c789136e 0x2ddc04d869b0d6e 0x397458c85a91002) (w 0x27c301827b0bea 0x65c0d188b5013a 0x20ac5428433052e 0xccc3a288bf0bae))) (q (q (w 0x13ec62485550cd6 0x23f4601890116f6 0x240c21588ff1866 0x23ec1f2890507e6) (w 0xfb41fb83f508ce 0x1c6c45e8909121a 0x34743b3409f8b66 0x6a42dd8b7704f7)) (q (w 0x165440985f510c2 0x180c34686970b22 0x22ec5aa8c951b62 0x243448485d7115e) (w 0x180e3358745117e 0x11c407381e30695 0x37c1778ceb01cf 0x13ec3018a85013e)))))) (q (q (q (q (q (w 0x2dec2aa85571892 0x30cc47e8c031202 0x2414481842b11fe 0xf941f683f307ee) (w 0x22f438d84670b66 0x27e47d890d1212 0x119c6a0882b0c05 0x31242ab855511f6)) (q (w 0x22f404f873d09f6 0x16cc38d85d7121a 0xa5c45a8cfa8857 0x1c6c4158a850862) (w 0x2bcc3b442978e8a 0x1d1445788bb16aa 0x11942df88008c07 0x1a342c886330bea))) (q (q (w 0x39ac52a8b55192a 0x33ec38981fd116a 0xa5c2188901032e 0x5b45bb86031056) (w 0x1d1445f84670856 0x31242aa873b0ca2 0x22f404f873d09f6 0x16cc38d890d1212)) (q (w 0x1da404286ae82db 0x129c5488bc71122 0x36c441186970b2a 0x30046dd8b55192a) (w 0x1d140b688fd02ea 0x22f404f873d0aae 0x16cc2eb890d1212 0x19c440040858e36)))) (q (q (q (w 0x166c2fa88370b7e 0x2d5464a85910b2a 0x1da40cb88b514aa 0x119441586ab0862) (w 0xc1465886030daa 0x19443a2860f03f2 0x13ec62485550e76 0x2434484809f0e7a)) (q (w 0x23fc35185b30e36 0x2002042c467010a 0x328c5c08c3b08ca 0x36ec48c873308f2) (w 0x1554624808511fa 0x1c6c23385b30e7a 0x23fc73e8904810b 0x39441e383bb11f6))) (q (q (w 0x21404fc42d1c5e 0x264436408588ce 0x5d62ab8b7a82db 0x315214bc3c71c45) (w 0x10ae00680750402 0x16ce71980771bd9 0x3ac7198e9f1d45 0x390a35bc32d002a)) (q (w 0xb243b448138eaa 0x21861c381308593 0x33d2448c063017d 0x3974344816b00ee) (w 0x2bce48e8941127a 0x187258cc74519f1 0x1876137892311a6 0x2e06026805104b9))))) (q (q (q (q (w 0x25ca619c7491d19 0xeaa61dc95d1d8e 0x1bcc1c383ad0c3a 0x30ec0fa8c1d06b2) (w 0xf9465c871d0e42 0x27406c8ee3065a 0x226c5fc8bea8c3b 0x24f446387531582)) (q (w 0x3156771891d12b2 0x42608487911039 0x2c9460c871f0806 0x315402c82f10e7a) (w 0x33fc216809d0c3a 0x37406c839507ca 0x343446242f18ac6 0x23d45cf8ec711e2))) (q (q (w 0x1c845c788c911a2 0x33fc1788cb90e3a 0x3b8c196839507ca 0x2c7a178c56301b2) (w 0x25bc4b6861d8ea6 0x6bc579479192ea 0xcb448e8c5512a6 0x1874505481d9dc6)) (q (w 0x1e445cf8a051426 0x4c44748d1865a 0x9dc5608e5d1b86 0xeac5438bcf1246) (w 0xd841ac86f3070e 0x3b8c1968c3b03ea 0x34344684af38e3a 0x10b42c88597103a)))) (q (q (q (w 0x158c06c8ee319fe 0x254c745881c9963 0x1d04120893d1282 0x229445787a10252) (w 0x33fc2168cb10ebe 0x2bcc38f86dd1dc6 0x32c606c85631972 0x207640e865911a1)) (q (w 0x295423a875f0b22 0x32c42198741104a 0x32e436e871f15e6 0xbc41f8817d02fe) (w 0xf9467f842d0ac6 0x1e32178c0d91dc6 0x1b9c22787470986 0x30cc51b875f0ec6))) (q (q (w 0x2bcc39e43f194aa 0x113e216809d18aa 0x11c02282f31831 0x1163f9844f0c5a) (w 0x1a344108eb10a45 0x3ac3388dd91876 0x1e3438e85071cba 0x30cc2cd873d16ba)) (q (w 0x28dc52a83f11a0a 0xb8c052812b0f8a 0xbce2b18ee3065a 0x295428386150cb5) (w 0x1e5c3a0871d104a 0x158c179873d0866 0x26422442f39ce6 0x232446080eb01e2)))))))) (q (q (q (q (q (q (w 0x18b40008005000e 0x206c41a804505e6 0x33fc49784031032 0x158c178839507ca) (w 0x34645208d468003 0x196474188f0800b 0x232446087410ca2 0x24bc5c740078086)) (q (w 0x33fc0008005000e 0x62b182f1072a 0x234404c8a591c55 0x149422d86150f22) (w 0x1cf45ae86e10a0e 0x28dc52a8ae5169a 0x1f0c3e2865110a2 0x5f40bf81250e82))) (q (q (w 0xf9467f85630002 0x2a7a000c2f11dc6 0x15f2003c505157e 0x248a021c7490b2a) (w 0x2072022ce9b0132 0x1c7c771842d15e6 0x2be430d85ae85e3 0x116c30a89370e26)) (q (w 0xbc406c80f10f2e 0x19443af868d0b22 0x1b7438e84750a0e 0x158c39e874116ba) (w 0x10cc4128a5519fe 0xf9400082bf07de 0xbc658f89ce8003 0x1c4c4cf838712a9)))) (q (q (q (w 0x73c0eb836106b2 0xcb41d58265052a 0x24ec58f893483af 0xa561ca83d317f6) (w 0x1ea4179c06903ad 0x112641d87830f12 0xbc64e982f113bd 0x266a227c6dd0e79)) (q (w 0x130e5c287770e62 0x24d44ce8c031415 0x254a282c6950986 0x284a282c5050986) (w 0x268c49d857d9806 0x1d7434a850512b2 0x1e240db8ad3089e 0xa541d582f11076))) (q (q (w 0x6de6d88287065a 0x268c49d83d31cd1 0x1416379875312b2 0x158c06e80e3036d) (w 0x6de2cd85971866 0x1c7428386950cb5 0x129c44187410e7a 0x36c4619856305e2)) (q (w 0x15f2253c59b0b2e 0x25644d1893b0d2a 0x15f63a187530eba 0x158c1f28b09094d) (w 0x129e2b18c590afa 0x222c3c487ab05e5 0x112433c821b111a 0xcb428283ab04ca))))) (q (q (q (q (w 0x6f43ed821c8437 0x1a441468ea9146a 0x14141d582650436 0x75c3d3421b865a) (w 0x166c34b8521098a 0x37428282f10436 0x4946d4802101b2 0x5f40bf80430252)) (q (w 0x1b8438e871f02f2 0xf4c37186dd0dbe 0x34445ae873d171e 0x1e843f78b4110d6) (w 0x228c45788a9115a 0xbbc175892f094e 0x41ca83e519fe 0x6dc09240218ac6))) (q (q (w 0x3aa440f840302fa 0xe541f2857d05e2 0x10e2b18d111866 0x100c06e81091831) (w 0x33fc03e800500b2 0x9940de8a34800b 0x283a02cc3ab05e2 0x37402c87531cb2)) (q (w 0x3064092823f0476 0x15c0028b8f02fa 0x1a5c34a83d30086 0x36c423a8d1116ba) (w 0x1f1c3ae875f1866 0x1b7c38f865114aa 0x209441386e30dba 0x10cc592873d0e82)))) (q (q (q (w 0xe541f28cff0042 0x162b18001065a 0x149441d80250bc9 0x15f40db82f10256) (w 0x866d88c330ac6 0xa3c3cb81d11dad 0x1eb4418806908c2 0x30cc3f58ea91076)) (q (w 0x1d7434a86971b62 0x209452a873d0dba 0x209c3e3856300ae 0x1d4c17840438866) (w 0x1a54010804313be 0x1d743af84750d2e 0x1c7c51b8a550f8e 0x209441386dd0dc2))) (q (q (w 0xb0c1f784330e7a 0x14041807f057e 0x41f28cff0ac6 0x1634b87628003) (w 0x21ac68889c91b4d 0x158445788ad0f42 0x10e3428d688043 0x1c3a02bcad30eed)) (q (w 0xeac28b8ad30396 0x1d4c72e87b30eee 0x16a403b8ccc80b3 0x1ecc26e885500d3) (w 0x24ec54382771cba 0x215203fca0f12ea 0x391c0b380cb01e2 0x137404c85a900ee)))))) (q (q (q (q (q (w 0x1d5c50789751276 0x20e77187530eaa 0x2a7a002c59b0009 0x316a084c9cf11d2) (w 0x283476381259a92 0x1cf43a0871d0ca2 0x158c58f899d0257 0x15a0bcc32d07ca)) (q (w 0x266c066873118e6 0xeac1d6828702f2 0x24ca0bcc32d07ca 0x5e20bfcce5163e) (w 0x5e64978001033e 0x3b1c4ac86591cb1 0x1cf43a08ba10ca2 0x3c41038360836f))) (q (q (w 0x6dc4d141bd8e26 0x33fc0bc8a0f03a3 0x40cf832d07ca 0x33fc14a892f0ac6) (w 0x2c24000819f07ca 0x2c940e841798ac6 0x33fc0bc8753141e 0x40cf832d07ca)) (q (w 0x148c5dd41798ac6 0x3a620e8c99d0bc6 0x75e43f87a301e2 0x3c471587131a11) (w 0x1bc58f81d68437 0x9dc0e88a1f1136 0xeb40998a870756 0xcb47718e5d0f66)))) (q (q (q (w 0x2d43db41d78106 0x5ac1008c5302c6 0x1bc0eb8d3f003e 0x9dc0e88a1f1136) (w 0x1ecc0998791150e 0x3b8c1d583ad1cba 0x5fc0b1c32d0106 0x67c67f80830a32)) (q (w 0x10c3bb417f832e 0xeac4ae87310f7a 0x3acc44741d1865a 0x34220ebc99d0a46) (w 0x32da10ec0f106a6 0x2c443de838715de 0x24bc584817e847f 0xf9400081790ac6))) (q (q (w 0x3b8c04183ab00fe 0x40cb819f02f2 0x619683e519fe 0x74203fc5591611) (w 0xeb43c8853b019a 0x75a0bcc32d076a 0x58a0bfc8d31442 0x58e1968a1f1442)) (q (w 0x9bc0bf85631612 0x14640bc8a8704ee 0x39741d583c719fe 0x7461da87b3065a) (w 0xd641c38c5b0e81 0x34fc00f8b9f0402 0x25bc4ce8a870ac6 0xed41e387b303a2))))) (q (q (q (w 0x33411f41d1865a 0x248c49a8731163e 0xeac1d6892f03a2 0xcb41f28001076a) (w 0x1374510806883a3 0x9bc72e87b310aa 0x25d449d8a8704ee 0xeac0e888f9141e)) (q (w 0xed419683e519fe 0x12aa034c001078e 0x50c09b83610402 0x288404c826f075e) (w 0x283c4ba893b09ba 0x1d543ab808311f2 0x33fc03486f30ea6 0xf1c1da832d07ca))) (q (q (w 0x158459240698002 0x343449e408380d2 0x6f41c381d192e2 0x9e416a88450b6e) (w 0xcb41d583ad0ac2 0x22c436a41d78f66 0x13540b587b90176 0x9fc078806b0fca)) (q (w 0x175c28c8ad3108a 0x26c3d983ab0ac2 0x4cc67f8a1f03ae 0x25ca035c32d075a) (w 0x194432b854706f2 0x24f41a987411ce2 0x1d7870e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,463044281722367593822342840345),(2,1711414592812843053),(3,254429350158607517175638761557458390969057633546403846),(4,974901),(5,77078097856988695796269234),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(16,4248463478751625508294244072930140115192455184),(17,1148553159608295614),(22,129659803073003585993244677),(24,8560320693277451403432),(25,1026937276964839561),(28,869294795788623926),(30,604181238061297200779406622854),(33,131403183644839),(34,73751374898530596624302134),(36,10847144907794861588519),(37,12618536781614682906631),(43,77078245480459438145233058),(44,347128892969665464603634666951195453915293),(45,1188963496839159812),(46,1765433045235605508),(50,92368641532036),(51,990908478737612841),(52,463044282128227495788304392217),(53,22838081910012632847207362089679345924461153320985),(54,340316931007193313763440874919893052563589),(61,544755279439118144216222564484),(63,5839167513),(65,463044281722367593822342799385),(66,954832945695694872),(69,14351918195407746891782),(76,102815948365981),(77,95668115996806),(79,125898443956248),(85,4685959416470888136740),(87,66497450946868960168149137),(88,8449568153097066619037),(91,2576116107128186536122944961323014),(94,130857723297937),(102,14362566807),(103,631414406587574302241830600838),(105,8707894648066151055508),(106,117661972979867),(111,1387155418501259283),(115,8052879209406021859830113964802054),(116,207993875130454222513822023684),(126,954862087452139652),(129,11437512782895235981337),(131,10256777031044749778962),(132,4340698125673790103975380327317520),(133,7748456757111532191891),(136,100066162565266),(137,117658348609682),(138,121501739647029),(139,117659959279767),(146,631419545997979596181170028630),(149,5172569103499504563744962912125014),(152,6789226070776663490694),(158,986391685037916307),(164,130857454641328),(165,1148553157863235759),(171,1391671665398423588),(172,7121289991997915218074),(174,12544200349672429264915),(177,190834208500835287540482827929181357498730671635873836),(182,69520134489333801914761318),(186,8523538517),(188,347129556488346380332420041353487295365164),(189,97020982848385222518939673),(191,21376970576556754378638333863338990422802821808182),(196,9076667381809801404573),(205,4237577165269192257023071354952499991641694214),(208,454914143456477229),(209,237708063293524588112805756934),(210,237708063957665923211175526406),(219,628941549044913508799019466840),(221,68623971450508982361529346626880462888),(222,8449455562006669271173),(232,1026915284315471916),(233,983017480915965245561606709254),(235,23295202621842609228393688984789088075914513416236),(239,5152341179578190681795455718834308),(262,70126220762173494709846185),(263,4706083584322330994628697533776004),(268,421969743184182849975524084990973204103172),(269,41543364789229216736900999116141674596),(270,41543364799133644335867085042306138246),(280,819750800968704162),(281,1035923583082487970),(282,604184865318240770800217137285),(286,1098996520874254493),(295,53199119357142800555049013),(297,1026920776504623145),(298,140204243247294),(303,8560118005452542083217),(310,69218973125743601157218438),(314,8670816488142069334179),(317,7748464846418852977324119278141534),(322,465521676315952699018382164108),(328,139650191237145),(329,119686534117683002794442758),(331,102266124640317),(334,954865381221572661),(335,105565599014965),(337,8560284665580145352849),(338,3383611),(339,105015240040582),(340,125908847091925),(342,1744450650320982405170890815881220),(345,36875632095519254342238228),(356,115457101795695838296924199),(361,9372008967614943248592),(365,7084382990303237611685),(372,983017480915965245561271164934),(379,32644797613770723155132457),(380,36875816549438196097187865),(381,8523364142088851890310),(394,1148547113099509926),(399,1387141674135879699),(403,11584834533905108590618),(414,5152341175953073637112926468235430),(419,74357571995958167096451285),(420,9408708775686396182662),(428,846777897163456660),(433,56825896815999337094086801),(435,1396149973036613654),(439,869294245227577508),(444,1044962120432017571),(448,11437512780695071825939),(463,9408970009756571443397),(464,5152341175044940268721173840601251),(465,9002857887516893552788),(467,4685959419219801382953),(468,7919673385),(471,855787295844155546),(476,11806208975238712369193),(496,9002826354621578190995),(497,5071077827318879516736628261732508),(504,126045311397951756458115132),(509,1040450275608289427),(516,869299743993495686),(523,5071174386037480880090008339480710),(524,69822255308815611099938950),(532,11437373172956055117849),(533,71333560148281487013421189),(549,1603406818917769252),(550,61964385010237664622903430),(551,1007704),(552,9224227824150620053674),(553,887298196832829572),(554,109412279795844),(555,950348591616016516),(556,1022406185653944452),(558,534980375038277396597455464525082944225286),(559,25390246427773483714920452),(563,1026937271796375576),(568,983017480915911197966488092676),(570,1711433285852897340),(571,1062977070777917636),(573,15436792007),(574,1071986469257142469),(577,9076798001593969721481),(596,130855843791017),(597,923326993851793540),(600,1044949476048150661),(601,64878501732389),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(609,77078245444449883787018294),(612,9408965501208202010807),(618,129207650459860),(620,3547451),(621,1396185707433091110),(622,1144042962843959422),(623,8302034752697527656605),(627,6912663593),(628,7859155249148049301661),(629,959372835784401053),(630,959382729979379844),(631,1777791),(635,1148547113099468983),(643,208915196117052),(644,14647120165776485146642),(650,37222704510649023746098831004185821331),(657,6715430083433273114678),(662,9076798001593970114583),(664,990910679573102740),(668,7121271974300132548756),(673,11806208974138261184544),(674,9408911453614627152062),(677,999917878962077846),(680,77077323026176456141283462),(701,9003056068993060806852),(706,609136625549358428175966994597),(710,9002853380617993003156),(727,1035927430970384486),(728,1400689311020204094),(729,66498963701488990584733843),(731,7010591510958326464667),(732,9076667381809868628134),(733,12913153249393756520478),(734,4990076942527409508389027770302646),(744,1008928926708973726),(745,1144037465621479582),(746,1144036915530088606),(749,93393098625440303915671572),(752,1031430429822328876),(753,631420150498008126055739801686),(760,14362787959),(769,1069650319314744444029474684988),(771,8634107672321068671133),(773,1022576860345975360118189383733),(774,1053968771944571042),(780,383798287810446297137320206386),(781,1062977070777671843),(782,1148541614467563707),(785,93696104699460626340290579),(787,1711437684637442101),(788,959369537115160733),(790,14794640053176776130566),(792,9003074083389556687011),(793,1062977070777794724),(795,896315288739037236),(799,8560284665580145475760),(801,130855642439825),(804,1071984270166769830),(806,1071983719336976550),(807,1148545463832068262),(815,1053965472738410592),(836,8670825501389309190301),(844,140203706269759),(854,14093884496543895527471),(855,1648378493627318318),(856,1396185707433091094),(859,4564086911265324832126876584722579),(864,9408965512754416304303),(866,1144045712696983726),(887,14056968488198980911154),(915,117659958960231),(916,819747499144962088),(917,117659958960152),(957,140203706269886),(958,869299743725060230),(960,1148555359705112759),(962,14499438098204019703812),(963,222849155601905810708910620676),(964,14647012050793696116740),(965,1148544911861424294),(967,14610172612439680614406),(969,15089733908562725355524),(970,15089787958356128956422),(972,93393504530379917767442468),(973,3481897),(974,15052948535398095282194),(975,140202833797213),(976,3547417),(977,1053962173935091798),(983,3481959),(984,28412966877252667945926681),(985,9224227824150619857043),(986,1071984270166999255),(987,71333523232275341860118673),(989,1148553160682094782),(990,1148520721598955670),(992,9003002020299303198868),(996,106115490037814),(997,1607852144429072444),(998,3186971),(999,33551602663466231138893870),(1000,6778445865),(1001,28683330126454147512456834814838543505086860214290),(1002,1148544913002471592),(1003,3416379),(1004,10883930309550351187974),(1006,8523669605),(1008,11400556238304780271652),(1009,3547433),(1010,8744815141316982169778),(1011,2251510887994791519974630409420804),(1012,70730425507637967457575008),(1014,1058449279075770522),(1016,193133457167108237248782532614),(1018,9408902456312050704557),(1019,1053967671761666148),(1021,63475342889754390547310885662106796150),(1022,9002984002601855721605),(1024,128657491853336),(1025,66498484090639526938181777),(1026,869298644482179126),(1028,3449143),(1030,3501383072076922303766703468608220642710798359),(1031,3547447),(1032,604185469892033728732838142116),(1033,8670816494189718904986),(1035,7121271971551957483677),(1044,1589806406750928928),(1045,3547457),(1046,11363649242107861958661),(1047,1148555359436677295),(1049,12953559221),(1051,269902968788186869195566759980),(1052,71939609518613187676946601),(1053,14610298737421724516418),(1054,262472305979671137239970709570),(1055,89070240825423),(1056,15053020595190753755202),(1057,106115556081708),(1058,774708206148550700),(1059,756693807639068712),(1060,73752924434039987816964244),(1061,5172635968584006336684446965211300),(1062,9003002017000365547668),(1063,819749694543994934),(1066,1144003375592931454),(1069,1026909785281298532),(1071,9076653869361651851427),(1072,6752323575429989646470),(1074,15436791927),(1075,89070912028804),(1077,3514721),(1078,1035916984536039526),(1080,3416421),(1081,3449189),(1082,869292046472691846),(1084,3383655),(1086,3449191),(1088,810737003167514676),(1090,864780198695960640),(1091,37178453918299658996064292),(1092,15033426005),(1095,819744202422255670),(1096,7674638261117061832844),(1097,524944007385756511821154271316),(1098,89070240825368),(1099,15237560108916392214578),(1100,954852191243370580),(1101,75564763632451740893315206),(1102,869294245496037524),(1103,108312365498509),(1104,604181237950387018668943917188),(1106,36875816589985437895327776),(1107,1053962173800874068),(1109,36876074875930963876356137),(1112,1908824),(1113,65894279507321682803384404),(1121,32644834507258870574235684),(1125,1040454672580345942),(1130,837765198806908986),(1132,75566534564927061634728111),(1133,1396149973036736550),(1134,1396149973036736534),(1135,959366238043398301),(1136,1130522268021588116),(1137,1445688469426184212),(1139,1008912432087433260),(1145,1044961019779457187),(1157,73751411796522344006361252),(1159,8523653161),(1172,47152018080079915230937104),(1173,8707894651364685938852),(1175,5704704025),(1188,1112493574183149722),(1190,64878166056985),(1202,9408708775686597656730),(1204,1053962173263740972),(1214,62870636635070970534658181),(1216,1053962173263806516),(1225,1148521271623344298),(1227,71333560125763489614766213),(1235,57430765657768410838335546),(1236,140204578537530),(1243,14647012061241271173124),(1245,1053962173263904832),(1254,1031445275444158674),(1256,4501460450536401027117),(1258,1148520721598988442),(1260,75566940582470409327886514),(1262,129208119943341),(1264,2287666511357753344020),(1266,852055),(1268,9003060567644013478036),(1271,1067481769849749549),(1273,96717644530287597777657881),(1275,1013431976714698785),(1291,15034138713),(1292,73752924596187718491054169),(1293,14362091609),(1294,140203706245335),(1295,855784546460819582),(1296,1013405584475791494),(1297,8670825501939333521581),(1298,68010268680586249578479773),(1299,15637332056),(1300,3416373),(1301,57180443566105),(1302,7919689829),(1303,1071984269763879057),(1304,208914457526331),(1305,3449141),(1307,3416405),(1308,1387141674270367764),(1309,3481957),(1310,1607818055877279780),(1311,1071986469189820585),(1313,1053968771944571045),(1314,1026915284316102803),(1315,8707894628272794050705),(1316,3383607),(1317,2629943),(1318,75566940623001157109244051),(1319,14563590248),(1320,852071),(1321,1013431976714305681),(1322,3416445),(1323,3121473),(1324,1044961020786155693),(1325,1715907196317302816),(1326,9408708773487305949344),(1327,4848080273700389191806966281101452),(1328,169328750534676),(1329,3121461),(1330,1040434329870999715),(1331,8560320677882140926100),(1332,63144820948319891804539543058653790253),(1333,1013416030708703366),(1334,9408852905163089559638),(1335,11363649245956354228269),(1336,1387164214124494893),(1337,14020097510903074226213),(1338,11363464594523139973161),(1339,7859159751647963676829),(1340,23575750763100529028571140),(1341,12215083159),(1342,3121467),(1343,11400484171913575448596),(1344,26297272793356932942602248),(1345,9076798002144061595846),(1346,3547445),(1347,9224227824150619988131),(1348,40878466961410820043467013833714229301),(1349,1044956624082018502),(1350,121506639339669),(1351,9076870067985375895718),(1352,3383679),(1353,959370087072440467),(1354,9076770979996407218326),(1355,3984911086825136062496),(1356,604182749218571719064599896198),(1357,8560320693827207323812),(1358,9076761955752708743331),(1359,2150158270771006118235229424582662),(1360,1004422574141300882),(1361,75566940623006104307515555),(1362,1071984268623225001),(1363,1148547113166889158),(1364,7859114700806403817619),(1365,1777782),(1366,123709823819936),(1367,954858789118541908),(1368,9003033546046450606276),(1369,7919558741),(1370,1044958823105216648),(1371,8412530542063915925548),(1372,4685765761137155350569),(1373,68626385290013864731876430770409496629),(1374,97318120980524),(1376,9408695264887715373203),(1377,9408839395470833500310),(1378,14362787928),(1379,1531271707766587412),(1380,1031427681110368419),(1381,1008895386771816537),(1382,9002857885867424686243),(1383,869292046204256390),(1384,1031430429688012966),(1385,131403183644834),(1386,127008962683044),(1387,1144045712361414830),(1388,4501419918139754577940),(1389,1148555359906439351),(1390,1044961022799683748),(1391,11437373172956055093273),(1392,1013431976378761361),(1393,57430913249740898260172950),(1395,208913383776309),(1396,1711437684167639085),(1397,1040450275608510614),(1398,123157516853302),(1399,1148555360443621566),(1400,1144041864070701175),(1402,109412682227752),(1403,73751411787513495148585108),(1404,9003074085041173471428),(1405,852023),(1406,619026846056096037842839535750),(1407,9224218816401341014189),(1408,9002853382267797348521),(1409,6789163017082942587014),(1410,1148524020670529670),(1411,1724948483049791533),(1412,720983),(1413,7919640663),(1414,36876222463396004252581924),(1415,1022438076189417620),(1416,1148520721666203798),(1417,631424986976036317172239302790),(1418,1908854),(1419,1031427131153162388),(1420,210015244697679),(1421,7919640661),(1422,1076462577201275042),(1423,1148555359034204350),(1424,7121298999747529744544),(1425,1148522920890466438),(1426,720951),(1427,1008900880973963325),(1428,1603340847884836900),(1429,9224227823600461521050),(1430,963859390498111577),(1431,118477608307068424572575750),(1432,1040453574143393942),(1433,1044961021926940841),(1434,1062977070778040533),(1435,9224218816401340883101),(1436,9039760383413524512922),(1437,8523620437),(1438,9113493306615820222627),(1439,1053966022695256104),(1440,3449173),(1441,1148553159742546110),(1442,1148545462288375977),(1443,74053606357933454424907910),(1444,1026937274548273236),(1445,94905362591999278646181930),(1447,8560329700476840099990),(1448,1144040755968016425),(1449,140203505017022),(1450,208915732987964),(1451,101166412513425),(1452,1026937274548166740),(1453,1387144423317872676),(1454,156),(1455,140203236130961),(1456,130857454403729),(1457,963886876409471060),(1458,9408965504504119541894),(1459,106114751643782),(1460,9003002018649834406093),(1461,1148545463832068286),(1462,77078097843478997297979561),(1463,1148522920622030982),(1464,1103508916728684713),(1465,1062978720045375657),(1466,1099007517265797316),(1467,97318121750662),(1468,3121463),(1469,1040472),(1470,11806488200064943972400),(1471,2023512),(1472,1044931881915940999),(1473,843864),(1474,1148555359906701527),(1475,8560320698775009304709),(1476,8523359636839957029022),(1477,73752924596188818204934349),(1478,9408708775135029731462),(1479,2555776747748960717202868393869318),(1480,9002880405515030405284),(1481,843877),(1482,97318390186118),(1483,1387137825644060708),(1484,69823915664425223462224006),(1485,11363577188362316185625),(1486,628943362507443418936215150755),(1487,8449455562006669402260),(1488,17047535735),(1489,8117382639083049926789),(1490,208914457845820),(1491,114861087431616193936982052),(1492,11437445230550093021225),(1493,127008962699430),(1494,1387141124380270633),(1495,9003056068993060470917),(1496,9003002017000365523033),(1497,71334187369106840803901597),(1498,129756332163241),(1499,712789),(1500,140204578537635),(1502,73753182900152593737392292),(1503,4462669911486872350414054800654482),(1504,1130533264211386532),(1505,8117414155483206656027),(1506,9076793500193768792262),(1507,4259615216634865379300079022350520556188090398),(1508,71334777741484990446018724),(1509,32644797613767974040444964),(1510,6980042807),(1511,17047142519),(1512,968375087236694163),(1513,1099008066954502308),(1514,9003042556543501631629),(1515,11806208974139200823344),(1516,8449478083853298319529),(1517,134155788370125),(1518,6980042839),(1519,8523251547150365376681),(1520,995412078766850101),(1521,64878099079256),(1522,129757943013552),(1523,1148545463832297687),(1524,24483625881570601938845702),(1525,58035376137028564436680852),(1526,1004422576154566802),(1527,1144031415488389246),(1528,6980034645),(1529,11806488200064876847136),(1530,869295894964731967),(1531,1777768),(1532,815242252061605928),(1533,963874236253519930),(1534,628941247846624910751009652919),(1535,1387138925357015076),(1536,1441187619047579689),(1538,98967589756989),(1539,32644834507276463230050340),(1540,68010047306128971646927005),(1541,604183958144391321600421691526),(1542,1040457421293019305),(1543,1013427027301343380),(1544,9003002018100078592148),(1545,1098999269787607188),(1546,1387144423317872660),(1547,1148555359436939479),(1549,208923114831932),(1550,9002853380617992962196),(1551,1067482319874031792),(1552,64079451742694310860136532),(1553,73752592523266992284795013),(1554,7121289988698977632404),(1555,71333560112251040726876294),(1556,2787928025885023881085566890022869592475762850),(1557,1148545463832297670),(1558,1720444884563509310),(1559,8560118009301034123409),(1560,1013430876934242449),(1561,208913316880444),(1562,1031445275444158612),(1563,1130524467246309524),(1564,56523776100114064710279313),(1566,720947),(1567,4685887358876850208804),(1568,1053968771273293926),(1569,2398355981899552628777),(1570,7932955736791659724959),(1571,1148555359436677303),(1572,14362026069),(1573,869299194036560032),(1574,869299193969451168),(1575,140203236565190),(1576,1013431976379154592),(1577,1067476271821963476),(1579,15033114709),(1580,208913384013884),(1581,1026943871617933408),(1582,99517815881782),(1583,68010194767478374821666956),(1584,140202833838295),(1585,6980116565),(1586,815240603533221972),(1587,130857723273424),(1588,1603338098971090985),(1589,12214534168),(1590,105565330800704),(1591,92369782382724),(1592,8634058123378244501636),(1593,619044375591205964700001263766),(1594,94563973373996),(1595,123709958095008),(1596,74357940935343790536409266),(1597,8117540287062857556101),(1598,7221082577807133477003678033133604),(1599,463042169349179571497212215443),(1600,11363464595622852927529),(1601,140203572125904),(1602,105564659490869),(1603,6510256183),(1604,963875881293094976),(1605,1148541614467563670),(1606,32644834507276463230066724),(1607,334876068696045345795347235086906942619805),(1608,64877964754985),(1609,55531243233321),(1610,208915732856892),(1611,1148547111555825837),(1612,29017097570010325697363977),(1613,58337607591931672511447200),(1614,100067101573164),(1615,140203236393136),(1616,8781695141207789469911),(1617,15772475607),(1618,12214919256),(1619,6912933929),(1620,1035933474257084469),(1621,1044961020786090153),(1622,6715430083433810010166),(1623,1148547662922703024),(1625,139649520173100),(1626,8670816486492600565900),(1628,7919542297),(1629,4462669911486872444990746554245260),(1630,869295895300382880),(1631,127008962683053),(1632,7121289989799294533766),(1633,869290396399935622),(1634,74356870862036485904154771),(1635,1053966022695624867),(1636,130856716443824),(1637,9002857885867424587923),(1639,9002857885867424719011),(1640,58337460022478833164984454),(1641,11363577188362450542617),(1642,73751411787513495148462213),(1643,1099008066954502349),(1644,7121289989798489202822),(1645,75566940622992358264578211),(1646,9003056068993060610181),(1647,9076761955202818711715),(1648,2810137),(1649,1053962173263822902),(1651,74356833941526190629372053),(1652,8449455557607280443525),(1653,119688341966159519812812806),(1654,1261056275853246471),(1655,8560320691625230835845),(1656,532372554352735999789439778950),(1657,851279846650101800),(1658,1053962173263708200),(1659,31739131955413126791725489957255676049),(1661,14093884496544901898271),(1662,92366896406552),(1663,8523522073),(1664,8560320693277451124884),(1665,11806208974139200626713),(1666,1531272257522393108),(1667,1585320401054588960),(1668,619044377583409274917980520580),(1669,73751559392992931148497044),(1670,6778716201),(1671,9002880406064719110292),(1672,1261056276323049479),(1673,11806488200064876781609),(1674,10872741912),(1675,8449617691592382103648),(1677,9002880406064719110308),(1679,40546200495094335596389152312161370268),(1680,1013431976714674336),(1681,1148555359705088183),(1682,1040488),(1683,13134568224770857787428),(1684,954869236559683668),(1685,1053968221517553861),(1687,74357608907455764484284594),(1688,64878166073369),(1689,119686534126683053747281926),(1690,887309743919513732),(1691,564532698138107373520033136656),(1692,425883413369146834369548369936),(1693,1058448727910678691),(1694,7822234731705210650708),(1695,1008905833206161504),(1696,53171067135856878937267547814341312518),(1697,106115557138476),(1698,1008910232527306796),(1700,77077581321130277935513686),(1701,115457101795695841518247991),(1702,11437445230550361497641),(1703,8264956589474239889504),(1704,6530931123547442233478),(1705,5071211541163288802656540727230596),(1706,959366237305085976),(1707,58337054090504974547550261),(1708,123709823836320),(1709,140204243247326),(1710,792376530320781445275872280607),(1711,11437553318590417379350),(1712,954867036999491668),(1713,999917328065290387),(1714,12214665240),(1715,127008962420909),(1716,128654404575399),(1717,1062970472097415308),(1718,102266661511229),(1719,36875964177433980161040409),(1720,58337681405931763667280006),(1721,8449478083853298245780),(1722,9003002018649834152084),(1723,1112518865903722660),(1724,14094388902452215595102),(1725,465521676315952699018717667461),(1726,2393557092557860895820887300947988),(1727,8707908163812835106949),(1728,477902286040499523664370442374),(1729,75566940623006105717063858),(1730,9003002018649968648388),(1731,74356907868128918665347221),(1732,1031448024156119197),(1733,68460191265339855663671668193704206389),(1734,1441187619047604269),(1735,4685927894022409789472),(1736,208922041335868),(1737,8265100700813488201824),(1738,609131789255712101706524450962),(1739,1950140556294660132),(1740,118760544739473),(1741,8264983616569360810080),(1742,63144577386121457702204973639172268082),(1743,11806353092076122742801),(1744,1031443076219551892),(1745,118780098020886115820675078),(1746,73752777004220180550033565),(1747,12986944728738130296857),(1749,117661972045908),(1750,117659019255848),(1751,11806353092076122800153),(1752,208914390417453),(1753,1071986469256929449),(1754,1387141674270367780),(1755,75566055071195379098968221),(1756,7919689769),(1757,843817),(1758,140204511649951),(1759,8523427204578195865762),(1760,9408947490659057287334),(1761,7564011842069960360093),(1762,12482969658),(1763,1108014716520554662),(1764,8560158544446459527332),(1765,9408668240540568248489),(1766,107598382910851808959569961),(1767,1031443076219535558),(1768,982954919004746136508650536964),(1769,9408852906269715611846),(1770,38387232150449250344804397),(1771,7919640601),(1772,208914390753340),(1773,123156577443936),(1774,7859128224800969097373),(1775,8338730053320861573163),(1776,207993875831552096154192756740),(1777,1031423831544315944),(1778,1148553160010981566),(1779,98967589724219),(1780,6789185538380017156230),(1781,1144045712898310318),(1782,8043699253277296402579),(1783,7084364974254185283648),(1784,1148555360443285679),(1785,1148555360443310255),(1786,7121289991998519304368),(1787,8523220020303370723478),(1788,14227873881),(1789,8375812720143709257879),(1790,619035913036677177452637946002),(1791,1148549307223376006),(1792,9002880403315805626516),(1793,1711437684167680045),(1794,212949262803023434589264822288),(1795,631424986976067842369496899746),(1796,9371761233896812986494),(1797,1044949476518174896),(1798,1031425481550143621),(1799,74355948497810652570755219),(1800,579421832369809290518511001762),(1801,8560118009301034123397),(1802,794711),(1803,9002839869818506813587),(1804,1107986675685277831),(1805,7785341243557791547526),(1806,64383085249239957564981382),(1807,77078245480485829914345686),(1808,75566165760667020611002522),(1810,5071211541165059919798140304507026),(1811,1108004270019068039),(1812,1148553160883134647),(1814,105557210341400),(1815,105565196361752),(1816,9076626847213796245663),(1817,66497819940297229112336524),(1818,130857454854279),(1819,9076870068535265927331),(1820,66499000599488434212601996),(1821,9076640358562769789097),(1822,1144039658134110249),(1823,1026943871618039904),(1824,114910240514180),(1826,56826413392396192471875724),(1828,106389051208817214545461265),(1829,6936804533563641110676),(1830,9371972910221762240575),(1831,7564011843719496237213),(1833,8523620377),(1834,70126220726139199461548168),(1835,115763650198590893023289404),(1837,9003074086690508021924),(1838,8080529691580627828893),(1839,815244452360765464),(1840,990910679572783237),(1841,8375632551966338752644),(1842,9408870918461617520724),(1843,8781713156155114905771),(1844,9002857885317668872340),(1845,1099007517265797284),(1846,8671001163217266835620),(1847,6678527593585029709868),(1848,9408938480159858057399),(1850,73752739984614748943884384),(1851,140203236540614),(1852,55531847098393),(1853,210564664885340),(1855,999917878961954963),(1856,140203572125921),(1858,3122224121478226526502498200514960752812097544),(1859,4949373465269887063959373967884328),(1860,6678464537692285845544),(1863,8154420250116200046739),(1864,1013428676703101064),(1865,1022407834921386116),(1867,70124486763723117422739619),(1870,8302030231502895423635),(1872,959355791609077784),(1873,68008977214817165452148883),(1875,64684209800406805001683030),(1876,15053034105989635784749),(1877,604182748148534446607990964268),(1878,5071159530757009433010910906237062),(1879,69218087569438071743348884),(1882,6530926617748053295238),(1883,968374536876777616),(1884,720949),(1885,6980042805),(1886,619044376439724661944037318790),(1887,56631627546665),(1889,5071211541165355067697819817230470),(1890,69520134439794206617665638),(1891,8523251546600475345065),(1893,129208187396309),(1894,887299847174111366),(1895,6899897530218219479124),(1896,959369537316626589),(1897,604181238061297200778131513478),(1898,8154032870721203879972),(1900,70730314890238214372827176),(1901,66498779238544706290942085),(1902,8449451058406706356308),(1903,7707630115175153710719401860759597),(1906,103916398608428),(1907,851279846649987112),(1908,604184563013161039129321316486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2459456 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c7578d0d12e1 0x16dc0668387127a 0x7040e381cb18e6 0x20c4ae873100d6) (w 0x1a42b083c7085a 0x41da83ad0756 0x10aa035c32d07ca 0x2184423423f8d4a)) (q (w 0x34241ab87410cb2 0x3c42918a1f0436 0xe1c1ac421b865a 0x216c6868bf9108e) (w 0x2a1c3d98561111e 0x4a147c32d173e 0x158410d828f047e 0xeb409987b31cba))) (q (q (w 0xcb41d58277150e 0x804022428f99fe 0xa3c3788731111e 0x1ecc0358a870106) (w 0x41e383b507ca 0x1372022cb5d00d2 0x1ecc0998855047e 0x24ec54382771cba)) (q (w 0xeb41d5804512ea 0xed419683e519fe 0x3352022c001078e 0x34344ac406b81e2) (w 0x2e7c50981f50107 0x1ac42a80eb07c2 0x1d4c4ba893b0132 0x1a42b080450de6)))) (q (q (q (w 0x33fc00083b5078e 0x16a44014001865a 0x9f400e8a210136 0x704569404584f2) (w 0x9e62c58aa080d3 0x158c584861d13cd 0x34e214accff13ea 0xed41e3892d051e)) (q (w 0x295439e872108ea 0x27ac0cf8d0710d2 0x2c244f3872f052a 0x21c04083e50ac6) (w 0x128c250849b0112 0x33fc00089f50ea6 0x9a46d180068003 0x2242003c74b04d6))) (q (q (w 0xf9458f426996ee 0x263a14ac563158a 0x158c00082c3964a 0xbc635c877e85ab) (w 0x1c7445289a10b6a 0x2c6c0cf85970e32 0xeec3a583e7133a 0x158c1f2829505aa)) (q (w 0x1ddc2e48dfe852b 0x2c244d642d58ef2 0x21a47248dae85e7 0x100c40d83f1104a) (w 0x67c2b18cff171e 0x295423a43538b2e 0x158c6d7873d104a 0x8423a873c87c3))))) (q (q (q (q (w 0xf8415f835300fa 0x860cf856319fe 0x1f62b180011b89 0x1ae415fc8650e79) (w 0x1cc42b18b1f0eee 0x12fc0548be886a7 0x138c68885210bce 0x22943d08b4110d6)) (q (w 0xf8445788a9115a 0x1b8423a819f0b2e 0xcac2b1873d0256 0xeec2b1873d0e3e) (w 0xfac1a9812b8e96 0xf9414a807d07d2 0x367c1208e84852b 0x256406e882b0f42))) (q (q (w 0x11d476382b3115e 0x2e840cf859707c2 0x1d0450786e10e3e 0xcac06ec1b70e7a) (w 0xfa41f583e71346 0x27d44da83bb0e96 0xf9467f8563052a 0x16a452941b78002)) (q (w 0x1af451042959442 0x13d42d4877b0bf2 0xd4c0278c8a86a7 0x158c16143f18b8a) (w 0x338c1f889228587 0x11263a787510807 0xf9416183e7158a 0x11862b181b70002)))) (q (q (q (w 0x11d64d483f11249 0x98a179c56305e6 0x12ac744805f1162 0x21b2253c23707e2) (w 0x2ddc25380131706 0x1d4437d838710be 0x3adc086810f0e9e 0x1dec35e86b91916)) (q (w 0xfc45ae44a78b8a 0x2ee46dd886c897f 0x129c25f801319ea 0x1dec35c8c8b021a) (w 0x158c3a787510b8a 0x12fe3838cff143e 0x1c1c2b18ec7057d 0x138e5848950898b))) (q (q (w 0x8bc0a488651629 0x138c0338a21059e 0x9043a045058b52 0x20ac3d084330252) (w 0x22c43684241915e 0x65c120875d0d1a 0x3fc584895100ce 0xd4c3b685050706)) (q (w 0x1d0c37d85190b52 0x1c1c67f8a1f0ac6 0x13d417983bb098a 0x141625f8b5d05e7) (w 0x141428bcb090f45 0x1d3c3a88001097e 0x11840db83e50ac6 0x263c64389ae88c3)))))) (q (q (q (q (q (w 0x1ae43da85f08a0b 0x1c743a089a10ca2 0x14141f3899d1636 0x158c0db87030002) (w 0xfa41f5812a8a0b 0x11841f2850500fa 0x268c2b180dc80fb 0xeec1f483eb07ce)) (q (w 0x1d0c03e89f5136a 0x33fc00081b70e0e 0x41453f400187ca 0x394669855900fb) (w 0x4264f3810881bb 0x44978eb912ed 0x2c244c2412b8ac6 0x41f28b1f036f))) (q (q (w 0xfc40db44618ac6 0x24843a8874f1302 0x41f2856308c2 0x12c6708cec836f) (w 0x3ae2025c5590a76 0x6de0db84618ac6 0x13e4352806d0f6d 0x4dc4c0830b1102)) (q (w 0x288c44d80990276 0x30144c983ad1242 0x25e40108333076a 0x233c095836507ca) (w 0x6dc4c388cd12fe 0xbc44c540218002 0x2c6c452871d0b6a 0xf9401083bb0e96)))) (q (q (q (w 0x15840cf812b0e62 0x40db89870b2e 0x2ecc036801e8043 0xc2c22686a50f66) (w 0x13e4477809907aa 0x118401042f180e2 0x6342c585d08043 0x90453c81288617)) (q (w 0x2a41598e0501c6 0x2c6c1f08e150dc2 0x2d040ae88af0f42 0x22b443585e71152) (w 0x67c2cb85610ebe 0x261c4bc83e907d6 0x6dc095836512fe 0x843a98d6d0e86))) (q (q (w 0x2632010c4610002 0x8400080a988c2 0x6c761400199fe 0x38e0358d088043) (w 0x82094c6570e7d 0x183438740218976 0xd8416d835c8257 0x26bc1f3899c82bb)) (q (w 0xace178865e836f 0xe1c0758e0906b5 0x369a16dc32b1cd2 0x26742da819f1052) (w 0x1cbc0008b1f0ef2 0xf8622782f885e3 0x158c59282f11335 0x113635a85e285e3))))) (q (q (q (q (w 0x288452985a1052a 0x14162d48d20889f 0x14863ba86b50042 0x14962e2844f0ee9) (w 0x2640358ccb111d 0x248c46985248a8f 0x2672292c99b0e5e 0x2c8c292855987c2)) (q (w 0x107c0008b2511a6 0x42ac4525883a 0x158c2924559964a 0x158c2ac42f185e2) (w 0xbc617882c28a4b 0xb0e17887530585 0x266a178c4c71019 0x14447104559925e))) (q (q (w 0x1c7460b89a08ac3 0x24bc4cd85630e7a 0xe645e184308afb 0x228c45782a51056) (w 0x24bc201899a8b2b 0x100e2be874f0ea2 0x20ac26789f70861 0x16562d488af0b2a)) (q (w 0x141427a82a70dad 0x165661e859489eb 0x16543ae868d09e9 0x234c4918ce30ac6) (w 0x100c3b78771125e 0x42be87510e9e 0x2672201c2c30e96 0x100c2b1857d964a)))) (q (q (q (w 0xb0c000874b05f2 0xcb475585468587 0xb0a17cc95d1246 0x19bc517407f80fe) (w 0x16a40388cba8587 0x16413980e280e3 0x1cc43a989930f66 0xbcc3d140e38656)) (q (w 0x1c43d142f38e9e 0x1ddc16a86b5035e 0x17142e480e305e6 0xcac67f8a1f0a32) (w 0x33d2038c7311bca 0x6c253886d1b76 0x1ad40098bb90f46 0x1dec1a987790d72))) (q (q (w 0x33fc50f8de500e2 0x1c62b1832b0e62 0x39a466f8ccb1d4d 0x194436c40e3870e) (w 0x20ac217874105c6 0x19c2c8875f115e 0x1d2c28080e312a2 0x23ac4d68b6f1442)) (q (w 0x108439885c50ee6 0x22c451740e38836 0x14843a7876f167e 0x2dbc5108a530b42) (w 0x231a179c4210e62 0xbcc201ce19070e 0x2b82179c32b0e62 0x151e2108b6f1442))))))) (q (q (q (q (q (q (w 0x13c029856d0a95 0x1d3c3d145478a8e 0xa5452985a10a42 0x151c4758b6f1442) (w 0x1464038842101c6 0x158c19587310002 0x38e195840280e3 0x100e19581f51215)) (q (w 0x254a038c07116b9 0x41f0454b9cea 0x194409243e18ac6 0x152c092c7411b76) (w 0xf842b180711cea 0x152e3d98d0880e3 0x1fc2b18b0900e1 0x14842d08a5280e3))) (q (q (w 0x2c7c497844880ff 0x14142b08ce28893 0x234c2128a210316 0x2e1449786b50d7a) (w 0x148622485c5085a 0x65c2b0ca5b0eb9 0x338c27a85050d1a 0x1d3c3b7892f11a6)) (q (w 0x112429087430ea2 0x14942ac85c50002 0x2d742b18b0907a6 0x13d63508c668893) (w 0x1de2097c329025d 0x2fec2e282f308ea 0xf842b18731135e 0x129c67a432987a6)))) (q (q (q (w 0x171458f83530e9e 0xd4e3988de501c6 0x385c38781fd1485 0x1ad42e4811301a2) (w 0x3b1c261877906fa 0xd4c4a884c5070e 0x158c195873106ca 0x1dcc161895081a3)) (q (w 0x3441798b6f0b8a 0x34639880e30ac6 0x1b845978007072d 0x340c39e82e70dc6) (w 0x20ac5a08431085e 0x228c45788a9054a 0x1e3a585630002 0x19ac1af861b1a7d))) (q (q (w 0x1a3434a8a0b03fa 0x274c3a580070eba 0x35141f088ed13d6 0xe1c6e580cf013a) (w 0xca40688a0312a6 0x1cc407183e10656 0x492068c5631612 0x1d7c2c8823718c2)) (q (w 0x209452a873d0dba 0x42b183e11802 0x151c25f8778824b 0x1cc40928d450b8a) (w 0x36ec536412587c2 0xee44128a550eba 0x280c5fd896d0e96 0x41ee83e1024a))))) (q (q (q (q (w 0x2d742b180d11612 0x4966d1845c81a3 0x1c603880d10891 0x1af45918a2100fd) (w 0x1d4c19687750ef2 0x4dc74e86b680ff 0x2e1420f844c81a3 0x14ec3a984df163e)) (q (w 0x11844c342f38b8a 0x2c9400489768653 0xee62b183538e7a 0x82194c3e10651) (w 0x226c4b944498d6a 0x3142226c9b311ee 0x2e0a22ec4fb0b8a 0x11844c584758ac6))) (q (q (w 0x29542838cb8894f 0x327c171842f104a 0x474084fb0d1a 0x1c41948071094e) (w 0xca6031849280e3 0x129e18c831b131d 0xb5225fc56d0a99 0x1dda16ac73116de)) (q (w 0x1cc404d8b6f0d86 0x141627f8bb4898b 0x11747138a2116b9 0x1bc45c286bd0ada) (w 0x148603886f70de6 0x11d450688cb1ced 0x14ec37a852107c2 0x295c3b1452180e2)))) (q (q (q (w 0x1bdc37884be8a4b 0x11760cb845c897f 0x37c22a3c56317c5 0x32e22acc09b1646) (w 0x1722cac5210be2 0x1cfc01287850476 0x49c1b38ac71a0a 0xc8c3d0880f146e)) (q (w 0x215c429819d064a 0x42a08d7d0f62 0x12c08285030ac6 0x25b4003875c8003) (w 0x1a344d68b950e96 0x130c641841b16ca 0x36f404e80910a02 0xd9437982d50d72))) (q (q (w 0xf8450188eb0b2a 0x279c4748475140e 0x1e2908071139e 0x9650887131315) (w 0x1a025cc3105a9 0x4fa003c5631612 0x1764ea83ab07a6 0x962038c0070521)) (q (w 0x38240ef82d100c2 0x8a4087810d084e 0x28245ce8df71d8e 0x32e438c871f1742) (w 0xcac1c382db07a6 0x24ec47c842d00e2 0x33fc054800719fe 0x2bc465c4071800e)))))) (q (q (q (q (q (w 0x33fc1f08a0f0cd2 0x158c6864127800e 0x77c0938a1283bf 0x33fc003807112b2) (w 0x2f3c5b88a0880e3 0x11d450a80710e3e 0x33fc00381df12b2 0x158c3898a130e7a)) (q (w 0x2a40038cff00e2 0x3422003c00719fe 0x7dc020407183e6 0x172c2a6405f80be) (w 0xa5417941278a22 0x77e591841d0b8a 0x134c4be814300bd 0x26c1818997099a))) (q (q (w 0x9dc4c0813300ea 0x39741d6888104de 0x26446787b30756 0x4cc6a889968477) (w 0xeac1d684ab04de 0x154a16ac0990f66 0x211216dcac308fe 0x12ec1e38bf91b86)) (q (w 0x356c00a800d002e 0xed42e284df00fe 0xf1c42242f3846e 0x5400680170647) (w 0x35606a870e87c3 0x2c8c03f87730585 0xcb41da805907c2 0x2e0410e405985e6)))) (q (q (q (w 0x2c0460e80d1060a 0x19bc02c809903ea 0xcb400383b50a32 0x1fe1e3896c80b3) (w 0x8761da83c705f1 0xb0e4a4814318ed 0x10745918a2114a5 0xf1c5fc42c38586)) (q (w 0x1c6465c42f3846e 0x77a02cc05905f3 0x1c1f08b1f0836 0x39740e58e2483bf) (w 0x3541d8447f8756 0xe441ad81c1038a 0x34240ef847f0836 0x146421680f101d6))) (q (q (w 0x1c1f0832d076a 0x106c1e3817881ab 0xd741c8817986ca 0x175c19683b5085a) (w 0x3560038cff01aa 0x7041d8814d0585 0x3c400083230b6a 0x332c1ae835b01b2)) (q (w 0x1cc403f8391043a 0xf8406a87190e5e 0xcb400383b5085a 0x1ef4592821c8003) (w 0x1c2b1804f00a2 0x1fc17c8d0880ff 0x404c806b01a2 0xcb400383b500b2))))) (q (q (q (q (w 0xe1c592884e8003 0x3c40758323159a 0x1660038563076a 0x1fe0b480ad02c9) (w 0x2c8c03f84d504fd 0x4dc3d983b1083a 0x1641b081eb05e6 0xf8419683b50a32)) (q (w 0xf1c0eb4059800e 0x72c1ad839118e6 0x10b41d5847f0382 0xcb42b183b50a32) (w 0x1c07580f10646 0x75e497884e81ab 0x16400380d50836 0x9fc3f286d481ab))) (q (q (w 0x6d404880bb0172 0x132c73340bb95a6 0x13542d68c5304fe 0x1d0432880bb02d6) (w 0x7046848ad3006e 0x264c59b87b31cba 0x342c1ae83910836 0x1464216805901aa)) (q (w 0xf841968563076a 0x3a1a02cc2f9000e 0x8dc0fa8b01164a 0x1c1da82870ac6) (w 0x1443de8ca48177 0x158c0758d09009e 0x1c1da806b0132 0x152a06ac059065a)))) (q (q (q (w 0xd741c8841b143e 0x33fc21680bb01aa 0xed402c806b0132 0x417c832d000e) (w 0x158c20d83528003 0x8ec199835280b3 0x30142b183b500b2 0x393a02cc001000e)) (q (w 0x22044c084f900da 0x269c3d98e5d172a 0x106c4c98b370d12 0xe4c1dc833315fe) (w 0x3014467809900b2 0x1c1da842d0002 0x381c1d54001872a 0x1a02cc6f10df2))) (q (q (w 0x171402c406d83ae 0x2cdc3d9885f0226 0x1b41c38b110836 0x43788007076a) (w 0x158c592852280b3 0xed406880990177 0x24bc0bf40d5800e 0xeac72e826f04ee)) (q (w 0x34404c85d70df2 0x402c8007076a 0x28841818cf682ff 0x171425f41d78136) (w 0x107c65281d683bf 0x158c06a817f083a 0x1640fa8007076a 0x44c29d816281ab)))))))) (q (q (q (q (q (q (q (w 0x2c446e5841b166e 0x34406a8365070e 0x33fc28c8059050e 0x437c8007076a) (w 0x5e403640598bae 0x3562eb800719fe 0x2fac1008b25111d 0x2642b1842d0176)) (q (w 0x2ee00383b501a2 0x2642e28aef1851 0x1de420d8007076a 0x16406a80bb0836) (w 0xb5202cc0010de2 0x26c03a805f09a6 0x234c291888f19c6 0x4cc72e87b30132))) (q (q (w 0xeac13b826f1656 0x1be400383b5125e 0x2edc16d899a8177 0x1bc4088888f00be) (w 0x2f9c4d0405f8dee 0x45c3a08b930ca2 0x314c2bf805f01ae 0x30e41d28cad00fe)) (q (w 0x26c181806f0f6e 0x146449788d3133e 0x1bd42b18007076a 0x26438986f70df2) (w 0x2ec20f841d03ea 0x17e03680590002 0x158c49782531281 0x17e000805f0e26)))) (q (q (q (w 0xbcc42f821b06b1 0xd942b18cff070e 0xed420d87b3166e 0xf1c0e8406d800e) (w 0x1b603680070ac6 0xa3a05dc6f90565 0x106c00383b5050e 0x1a2459b80bb06ca)) (q (w 0x1c4c72e806d1136 0x33fc20d8a1f0de2 0x17c00383b50df2 0x220202cc00100b2) (w 0x2cdc5a387b319d2 0x1c5c04c83b90836 0x402c8c05119e 0xf1400383b50a32))) (q (q (w 0xeec6e24001800e 0x2d7400380010ac6 0x1d4c2b18dc48003 0x600383bb0002) (w 0x1cc411284210705 0x17e2e68db680b3 0x2152036c0010521 0x392a05dc0f101d6)) (q (w 0x284c04180d1870e 0x26403680bb162e 0x1c1da83c712ea 0x24ec2b18cff0002) (w 0x26d2036c00119fe 0x1c67f806d0776 0x79c6e840078002 0x33fc00080a880db))))) (q (q (q (q (w 0x292c46e4001800e 0x2d142a840078862 0x1f603e8a388107 0x1f5c52a882314d1) (w 0x1d2c1e388071492 0xd1406d84708153 0x3560f28db48177 0x197a05dc9b70175)) (q (w 0x27f208bc5ab0b46 0x1c0c42541638d2a 0x7b412d41798e22 0x2b9c5318a6082ff) (w 0x75e114878a83a3 0x96a10dcd2b0af5 0x2cca10ec25f1d6a 0x169c041423b8cde))) (q (q (w 0x20e33784fb0ade 0x6d404883031af5 0x331212fc18104a7 0x1684453427f866e) (w 0xace34f8e5a851f 0xb0e29a86070a65 0x145216ac5a31c71 0x4a16dc3d50676)) (q (w 0x4ec0b242f38d3a 0xc8e0cf843085f3 0x2abc046844f1261 0x2c7c5c2841d083e) (w 0x14ec3a980010b8a 0xf862b28b248773 0x27e4227c55d0e79 0x27ec4cc87210772)))) (q (q (q (w 0x1e7c3af43b98002 0x10c223fc82514aa 0x2b7c4fc847f08ba 0x1d2c19083e70152) (w 0x25ac1e383b91356 0xf8400089fb1332 0x13221dcc0011332 0xa3c529445d8ea6)) (q (w 0x39fa147c1af052a 0xddc0ef42958ada 0x1bcc0178b1f04b2 0x34f41ac835b01f6) (w 0x117414783df052a 0x17140678d5b0622 0xcac1c38dcb0e62 0x96638f844e83bf))) (q (q (w 0x10b40ef829593f2 0x10c02e41df8002 0x1ddc13f837b0b96 0x1cc43a9841b0ef2) (w 0x291c0b140438656 0x1c74449405d8d1a 0x20ac191873d07ca 0x15941958001115e)) (q (w 0x58c02e875c82c7 0x26ac3a581df13f6 0x372c067808f0086 0xf1c195838701c6) (w 0xee4398800112d6 0x37941f888a68087 0xa3a02ec5c51ab6 0x10842118aaf011a)))))) (q (q (q (q (q (w 0x1cc46ad893100ba 0x375c4fd405d8b8a 0x10c4c1800900ba 0x2752021c3b90002) (w 0x15e398875300ae 0x10e00080430529 0x318202ec5651d71 0x17143978d5b068e)) (q (w 0x33e0418932811f 0x36620b1c55d1649 0xb9c6c641df88f6 0x46c39e428f87de) (w 0xc841f380a906d6 0x113c47580ce852b 0x78c17440cf8be2 0x23c06740bb8176))) (q (q (w 0x1fc57e40cf8086 0xee61f089ae868f 0x640e582790765 0x1ad4521860d0c52) (w 0x1de4387826d0d72 0x6dc3a9832d0eee 0x1cbc713871507ca 0x164477441cb8a16)) (q (w 0x1a543298763141a 0xcb4387826d1416 0x1cbc71387150ea6 0x273450543b38a16) (w 0x1d7c3ae85910d2a 0x1cec1d989af0e96 0xece285882514aa 0x353c27f8b231581)))) (q (q (q (w 0xf4c31485a30c7e 0xa5407a83b90a66 0x10bc218893505c6 0x2c9c33781cb0766) (w 0x15542b28e2712de 0x1cbc39080cf164a 0x72e02187150a16 0x18c27c84630931)) (q (w 0x172c2e7809b0cbe 0x1ddc3bc86b50d7a 0x389c1f281b70ea6 0xa56337850b0e5e) (w 0x1c218811911c5 0x46c08f89e0800f 0x261c14a8007800e 0x301459285550aca))) (q (q (w 0x72e06780430396 0x1c8414aca170e79 0x338a0e5c0cf0396 0x1ae45a98a1d0292) (w 0x1d0438e86511342 0xf946d782e30e7a 0x3d42a285328767 0x248c2c886b916d6)) (q (w 0x1c74328875f1342 0x295439e87410dba 0x25dc38a83b3104a 0xece1f2850b00ba) (w 0x28740fe8e6b1a55 0x1ae44cf80f50a6e 0x268434a89230b22 0x1c7428386510ebe))))) (q (q (q (q (w 0x295439e87410dba 0x142c1d98323104a 0x2b1402e89770e2a 0x2574427899d15da) (w 0x33e06780430396 0x34bc15485a30041 0x36920e5c23d0a16 0xc8e28585690e2a)) (q (w 0xece195838506f5 0x70e0df81c306f5 0xee60fe866b04c5 0x17442c484b90255) (w 0xfbe3a8858e8257 0xfbc1f8c7bb0035 0x9841bb82290256 0x2e4059848b08c6))) (q (q (w 0x2aa4085810d036a 0x7ac29985371142 0x56c5108e1d03f6 0x372c071835f028e) (w 0x1c5411b83871cd2 0x3d427587310656 0x56c611820a8167 0x1c541ae835f07ba)) (q (w 0x1a0c3bf445d81ea 0x6c1b9874f0e1e 0x1cc419587151552 0x216c75f884686e7) (w 0xfbc1b9447f90da 0xcac23f810b0256 0x118c23585550e62 0x3d438a85370a66)))) (q (q (q (w 0xdcc25d845288ff 0x12fe38a853707de 0x114c55483750c9d 0x12fc0c381b5011a) (w 0x122c231847f154e 0x14cc29b884d08d6 0x13ac38a814702b6 0xcac059845d01ea)) (q (w 0x56e3a78d82828f 0x114a22ec5a31db1 0x6d4046807f0272 0x39da02fc02100be) (w 0xfc231805f0e06 0x17e0ad8537109a 0x1e8c3fb871f1921 0x138c02f85a30b56))) (q (q (w 0x29dc05980f509d6 0xcac398815b028e 0xa5202fca170e2a 0x114a02fc05f10ca) (w 0x17a0a3c0930216 0x303c38a85350ad6 0x1964502429581ea 0x1cf43a0871f15ea)) (q (w 0x270c38f83a888ff 0x44a25fc9bf128a 0xf7403544c38306 0x132638a88df08aa) (w 0x2b540f9820708a9 0x1dfc2d58448899b 0x82c0a88c268893 0x332c53b8e6906e6))))))) (q (q (q (q (q (q (w 0x6400a800f01ea 0x1d3c38786870cfa 0x1cc4287832b0e2a 0x13562d585a30036) (w 0x9a41b9820b06bd 0x13541ee815f02a6 0xa542b585d109fe 0x14d400c8015001e)) (q (w 0x16ac2d1832b0b4e 0x3d438a850f0a6e 0x57e211801516de 0x14d2134cbb919b5) (w 0x1c5407a850b0ad6 0xa561958a77007e 0x1dd2224c5a30891 0x17442d580210d6a))) (q (q (w 0x1c5439885a30b4e 0x1d3c28b44d58656 0x169c50b85ab0b46 0xe0c01b8d5289bf) (w 0x6340c881611552 0x24c2118449030e 0x1cc438a84df09aa 0x13561958a7701ea)) (q (w 0x1d7c2da852d0481 0x15940cf8455114a 0x26ec40080130776 0x1d3c4d4845d0cbe) (w 0x168c2d385910e86 0x2f8a120c50b0b56 0x216c565845d8e3a 0x56c4ec829510da)))) (q (q (q (w 0x169c27582410042 0x9a407a8e690b46 0x16ac53b84d50a16 0x90638a832b0e62) (w 0x54433e8687184d 0x2764554870f0416 0x42c00d810d0e9e 0x9a4120800f002a)) (q (w 0x29dc73484d50a16 0x1cc419580f50e2a 0x1122120c5ab0b46 0x2aa40af810d0256) (w 0xcac07a87150216 0x9040a985a70e62 0x4340ef809a82bf 0x114c1058aa91b96))) (q (q (w 0x9a401f8e19028e 0x16ac398832b069e 0x14d4120815307ba 0x17420efc71501ea) (w 0x42c5548373021a 0x168c2d3832b01ea 0x54e12081530b56 0xa5650685651231)) (q (w 0x169c3a0873b0e3a 0x114c5fb88e086e7 0x8400984bb003a 0x16ac1b9815b0036) (w 0x3d419587310b46 0x115461543738e2a 0x84009801d0e06 0x1126328815b0036))))) (q (q (q (q (w 0x4c3fb865310d9 0x216a26ac74f1772 0x140643684df8ca6 0x1ff42aa856b057d) (w 0x2a8c01045038e2a 0x135622484d50a02 0xd7c0af852b03bd 0x6400d81530e9e)) (q (w 0xdcc224850309aa 0xcac39885a30b56 0x378a0a9c71501ea 0x2fdc32881790cae) (w 0xb0c22a8c4f10da 0x6c0108013003a 0x3d438a81530016 0x16ac2d187310656))) (q (q (w 0x281432c895082a7 0x57e3a0873d0e3e 0x81c0384179942e 0xd7c70c8e1d02f2) (w 0x143c28585a701ea 0x1c5419581530e0a 0x39b40af40718e62 0x1c41c3834f142e)) (q (w 0x1c1428585290042 0x16ac12081530e12 0xcac38a85a70b46 0x2a9c43240718e62) (w 0x1d0439e847f0ca2 0x25446b7891282a7 0x1c7c5018a0512da 0x57e25f873d0dba)))) (q (q (q (w 0xe1c275832b1bba 0xe1c0af4179942e 0xf044d241df942e 0x2efa120c29712c2) (w 0x23404987bd036a 0x1ac684804f00a2 0x5e41a781df11be 0x1c54382850f0a1a)) (q (w 0x1cc4275832b01ea 0x2dbc3bf417980e2 0x50401080150d06 0x38d20dac7310ba2) (w 0x4e452184b50d72 0xcac38781b50972 0x6c0a041b58e62 0x264c0da87510e9e))) (q (q (w 0x5940b5806f0542 0x37741ee805f028e 0x1c5429b832b11be 0x122c0ef807101ea) (w 0x14dc299846b08c6 0x5e403880f50e2a 0xfc749405f89d6 0x18a473887b3143e)) (q (w 0x1d941e9841b0ea6 0x3d438a85370656 0x1c54608414780e2 0x17c285807101ea) (w 0x1cec36f88aa80bf 0x34c20dac65902f3 0x3a0450841df8e3e 0x12a150c68d0d2a)))))) (q (q (q (q (q (w 0x22bc4158543032e 0x12e6dd82a10eba 0xa8647e855d12a1 0x54c59680170096) (w 0x30dc287850d0042 0x11ac231856f1b4a 0xcac07a8715181e 0xc8c1c380710e62)) (q (w 0x19640ef404b8e96 0x24144d6894302a7 0xc8c1c3804b1362 0x17c1918387097e) (w 0x24f2025c4eb0482 0x25b447f897102a6 0x17c19183870096 0x2cb4432873e8097))) (q (q (w 0x132402883150a02 0x143c2868d090042 0x118c2b78da5186e 0x237c6ee8201181e) (w 0xcac07a87150096 0x17c19180710e62 0x105c01b8c5e8097 0x323c02280cd1142)) (q (w 0x2cdc72e8147143e 0x18a41d583ad0f66 0x12c1e9841b0ea6 0x1c543b2805f0646) (w 0x1c4398832b01ea 0x7cc22b4045870e 0x51c0de8a1f0097 0x106c3a986290f66)))) (q (q (q (w 0x17e195876507a6 0x123c0108bd50081 0x11cc31787311cda 0x342423982070a62) (w 0x1c24382850f0a1a 0x1cc419580f50e2a 0x11a429b404180e2 0x3d438a8041028f)) (q (w 0x313c436404180e2 0x3402980e31b76 0x1143988041002a 0x17445108c308083) (w 0x142c31885271ab6 0x12e43a789d90d02 0xdc45b781cd0502 0xcac38a84210846))) (q (q (w 0x2c402f80710e62 0x1040f98605002e 0xe7c387405f808a 0x24aa005c5370016) (w 0x1c1469580210d42 0x1cc4038800b0a1a 0x8638a80f50656 0x2c01087051a45)) (q (w 0x10430281f300be 0xcac07a8715008a 0x44a010c0710e62 0x9a4211837f0a16) (w 0xd7c00c81c3037e 0xcac01080f50e2a 0x2ba020c4630e62 0x1161bf8261019a))))) (q (q (q (q (w 0x2aa41f7837707e1 0x92c09580bf029e 0x15bc24280450452 0x27a404d856b091a) (w 0x2cc70e810b0a66 0x1041058ecd1b96 0x1cc470c807108c6 0xd7c01f835d07ba)) (q (w 0x3d419587150042 0x3b34287800a8083 0x1c402081f30c4a 0x386407a871506be) (w 0x2e398832b0042 0x57a020c2070095 0xd741ee84eb181e 0x14c42aa8e1d0a16))) (q (q (w 0x2c29b850f0082 0xd7c3988e1900e2 0x3d419587150042 0x861f38d4c8017) (w 0x33a022c695174d 0x19945b6404b846e 0x3b416d405f8e62 0x12b425c86a880e3)) (q (w 0x2c62b48d84815f 0x2ce353869f0035 0x11dc5ed869b1375 0x2fe23487090a1a) (w 0x3702066c5911761 0x44e33280e38e5a 0xffc1cb82c50ed1 0xdec5ab8b6e8257)))) (q (q (q (w 0x97c685414f8e62 0x2e8c100832d02d6 0xd0a0a9c06b00ea 0x22a454288731a4e) (w 0x57e34a8ae9115e 0x6f619583871091 0xf54661826f02b1 0x7941de834282b3)) (q (w 0x8446ef41df8636 0x13644078369072e 0x1f845cb420b8642 0x92e0ed8319042a) (w 0x200212fc0851221 0x1a6c35089cd0a1a 0x245c3008b350ade 0x98647e86510cb2))) (q (q (w 0x1c3a140c7350679 0x15fc01e8ee9065e 0x2a0c0c885d30b12 0x1ccc285847915d6) (w 0xb0e38a8555142e 0x97c3b288bf16f6 0xb6e70a8912858b 0x245a18ac91508f2)) (q (w 0x2ff42bf82a90752 0x155450b8a830a16 0x97c3b288fd16f6 0xcf639a83150e36) (w 0x199c114828105b5 0x245412f8765067a 0x37ec3a28a888503 0x174c088857f0032))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc54a8a830322 0x1cec2aa8a170ca2 0xa0448183f316f6 0x1d941628901062a) (w 0x357a140c71b04be 0x2a0c07f85b50b62 0x240c1f9871b152a 0x1554399847904be)) (q (w 0x2d5430b8916858b 0x1fe44518d8b0686 0x38b418c865104be 0x29cc1a142db885a) (w 0x30b218ac7f91146 0x2924548836b0a7a 0x245a19ec3f30e36 0xcf416d83150e22))) (q (q (w 0x155412f842d1c5a 0x7b427642db8632 0x180456a89cd170e 0xb1416d8912867b) (w 0xb1638d873b1206 0x2e6456a81f31aa9 0xb6e2aa825f117e 0x24147018a6511fd)) (q (w 0x22ec45a820b14aa 0x18243a283f30e36 0x12041828e548417 0x65c6c7852f11fe) (w 0xa0427d825f0bea 0x228c0dd8904869f 0x1644663875f1a76 0x192471b86ff069e)))) (q (q (q (w 0x30b43b485b50d56 0xcbc11181eb0416 0xfcc14086350e36 0x23f43a2825f0e2a) (w 0xd3e2d388fa8417 0x2cb21b8c28104be 0x14c4285850f08d6 0x35541b885550a66)) (q (w 0x97c38a85550416 0x23ec0fa8c088417 0x23f410583c711fe 0x240416d89170cb2) (w 0x97c39d8651058a 0x240c2aa82810e36 0x9841c38e1c8417 0x1cec38a88bf0a66))) (q (q (w 0x1c6c47d80f50b4e 0x82c12f82810aaa 0x3643758c7c858b 0xd2a16dc34b0686) (w 0x22d45428a5514e6 0x28942da87671176 0x245c35d84fb1442 0x155438d88bf067a)) (q (w 0xb1471789010e8a 0x38dc35580d9085a 0x82c39a88fb1d42 0xa0469282610ca2) (w 0x288455642c584be 0xb1458786470d76 0x1944130822911f6 0xa0412f88bf1a4a))))) (q (q (q (q (w 0xd3c10587350aaa 0x23fa105c25f0502 0xcbc57b42618132 0xb1635c8e288503) (w 0x352a19ec74b112d 0x1bac586434f8e9a 0x14ba1b8c8c3110e 0x4c00d845308ae)) (q (w 0x26121b9c4bb003a 0x25ca1bbc0090e3e 0x1b021cfc971145a 0x118c63843a98e9e) (w 0x2b3c5fa43bd88d6 0x17ec2da85c70ed6 0x30c0dc87e687df 0x1ac426d8b4b0ed2))) (q (q (w 0xfc6095802707fa 0x41a105c20b1231 0x41e1b6836902fa 0xffe63486950f95) (w 0x836332820d17bd 0x3ab220bc58b17d9 0x3a8c1ea81370de6 0x11fe19d850f1532)) (q (w 0x20ea242c0090e75 0x123e6d880051866 0x225a25cc6011779 0x169c4de44bb8aea) (w 0x196424244bf822a 0xc7e06d831e8993 0x19442b780bf1399 0x270c4de8711090a)))) (q (q (q (w 0x241c65c84bf0992 0x159448340bf8012 0xcec09b8346897f 0x270425f8eb8868f) (w 0x2c4c840bf817e 0x135638d8721138e 0x1cf2276c6691669 0x2fc4bd84bf09aa)) (q (w 0x12fe3348a66817f 0x196423c8c4f1385 0x1c7c4e289bf0e82 0x2dec4e38b1b0e3a) (w 0x2fe05f89bd0abe 0x281a036c06d05d1 0x2439e855d1b12 0x347a174c00113fe))) (q (q (w 0xba449c44d58b3e 0x140e242898a85d3 0x295443881dd0089 0x5cc1638c988a0f) (w 0x20ac21782450492 0x1a8400941738fc6 0x1d5462042c78d36 0x33439e45158eae)) (q (w 0x1bcc51988a90ebe 0x24e2066c7430e0a 0x12ec41e45178b4e 0x325439d86930c22) (w 0x28cc4548dd90eba 0xc643908a390ff2 0x12ee4f889db0e8a 0x24e40d885a71ab1)))))) (q (q (q (q (q (w 0x23c50a84bb1952 0x175c4c58a110a32 0x148603a8eda8977 0x148443680ed1d45) (w 0x26cc0d885a70132 0xefc65489731272 0x1d72291c3b50792 0x16ba293c39914fa)) (q (w 0x14a61ac835b065e 0x14ae4ff80011231 0x29c11c87d90091 0xda41cb8d5d057a) (w 0x203c26c8bd70862 0xf9c19087211056 0x5c42ef81a28093 0x10c415e80a70236))) (q (q (w 0x1d2c1dd875f17ae 0xc84390836906d6 0x15dc3e9423987ce 0xa941cc8177018e) (w 0xc841b582391046 0x1d7c263873d07ce 0x1cec02488af0eba 0x14b63a583bb0e42)) (q (w 0x15dc33a85df1079 0x208c1cc83970862 0x14b44038a490fae 0x22bc3af875d098e) (w 0x1c8439d873d0092 0x1d2c1dd83e70642 0x151600589388a83 0x271448c800113fe)))) (q (q (q (w 0xa5439e454b942a 0xa562eb854b0e36 0x24e22a5cb7b1429 0x157450383238646) (w 0x246414a8a0d0a96 0x15742a68a06852b 0x194456e454b8aaa 0x271414a852a8aa3)) (q (w 0x14d42cf8d2a852b 0x151414a457b8a66 0x24e214ac9c50a56 0x151614a852b89d6) (w 0x255c508841116a1 0x14a45668ac90386 0x6400880fb07b2 0x158c39b8295070a))) (q (q (w 0x16bc48c854513fe 0x3ec700893881f7 0x49444540fb852a 0x1bb433b82670d5e) (w 0xc9c1cc839b0ed2 0x4b41528a911682 0x2ba406b88a31152 0x25cc060810d0782)) (q (w 0x7ac0fd81f510da 0x158c19589db11ea 0x1bdc48c854513fe 0x1d2c5d083e5004a) (w 0x104450a84051366 0x3ec1ab833f052a 0x30464889568183 0x24642a289ff0ac6))))) (q (q (q (q (w 0xa542088ba1004a 0x3242060c33f01f6 0x24642a289ff0ac6 0xa542088ba1004a) (w 0x96a012c33f01f6 0xe142d78221144e 0x24642a289ff0ac6 0x2b3c06084111742)) (q (w 0xa54207802512ae 0x14e449c402591ee 0xe14060802501af 0xe1406b4025852a) (w 0x1102060c5af052a 0x3adc49c83d9035a 0xdf41d980c10456 0x1cdc14a8385004a))) (q (q (w 0xb3c21f40c18656 0x70c43681fb0466 0xecc13f80c106aa 0xe1439b80fb004a) (w 0x30615f8025852a 0x3042ab852b13fd 0x960128a07052a 0x111c220840f159d)) (q (w 0x35e07b83588183 0x1dda07dc2ff087d 0x6c449c410d8e5e 0x26cc2058a14824b) (w 0x2ba2115c74b0e8a 0x1cec32c81bb1146 0x8ce390874b07fa 0x1d141158b1f1429)))) (q (q (q (w 0xc8c4ff422b8e86 0x24642ae8563140e 0x9459289a084cf 0x15bc6e7426784ce) (w 0x375c506429589f6 0x2684390891904ce 0x375c48c4025804a 0xafe2278a0684cf)) (q (w 0xb5409d803700f5 0x15546804037895a 0x262c00482668647 0x74c3c74267804a) (w 0xc6c1ce41d38fe2 0x9bc0a282b4864f 0x5fa0a2ccc302b2 0x37ac282417f8442))) (q (q (w 0x13fc048866f0db2 0xd5674781648123 0xd5e00483150e75 0x2c4a0ddc3fd0375) (w 0x10221cec72f160a 0x113e22084470626 0x6b4661840901f5 0xd0a07dc3cf089e)) (q (w 0x3b12294c31b077e 0x14ae04c81650a42 0x5b607980ed02d9 0x111c22083070811) (w 0x11c6238848e860f 0x14aa29cc13b00f5 0x11844c5452b87aa 0x27fc2a2c919004a))))))) (q (q (q (q (q (q (w 0x38ec39b82be8b1f 0x283400488f714d6 0xc644d0891904ce 0x944c5831b1366) (w 0x26844d984051896 0x944c583190636 0x38ec5358c4a8b2b 0x99c50688f7080a)) (q (w 0x24642ae8a070e6e 0x13f43a683ee8b2f 0x111452e877d142a 0x944c5800911ee) (w 0x152a1f7c267141a 0x99c506810f0b8e 0x24642ae8a070e6e 0x217c709886c8a97))) (q (q (w 0x29ac206822504fe 0x26cc2a58acf07de 0x283447b87370b2e 0x281c285855504ce) (w 0x19442c789190aba 0x8ac6c882a887df 0x1cec1f789a10976 0x157454888a9140e)) (q (w 0xd1475c87f91466 0x99c50680090b2a 0x163c012898b1232 0x171c567820e8457) (w 0x11a423584870912 0x14c42fe85f7140e 0x9447b85550aba 0x163c48c8267141a)))) (q (q (q (w 0x24e40d885a70e7a 0x2834004822b01b2 0x163c012898b04ce 0x24e40d88816841f) (w 0x99c506820f0602 0x2834012898b0a46 0x4aa107c58f04ce 0x6743f882a51522)) (q (w 0x340c5f9842f062a 0x5ec1f6873b1422 0x244f888f505d2 0xc6c48c8267141a) (w 0x4ae3a580251316 0x24047c08f057d 0x148c0958a151232 0x262c2c78267141a))) (q (q (w 0x8dc10789c5004a 0x23e0478a1482f7 0x246413382e91419 0x2842115c0251316) (w 0x1d2c0bd822b13a2 0x99c50685230636 0x2714012898b0b1e 0x145c16d417b841e)) (q (w 0x944c58267141a 0x26423f886c857f 0x98c030893902da 0x73c0f28973060a) (w 0x2a14439856f057e 0x1cec45788a90ca2 0x148c00488f70eba 0x262c2c78267141a))))) (q (q (q (q (w 0x1860bd89b3004a 0x38cc1a380770a29 0xf54295899710da 0x23dc2d3816d0132) (w 0x24e415fc267141a 0x1a3434a8973060a 0x5ec4d9858f00c2 0x1843a2808e80c3)) (q (w 0x99c50689190012 0x186012898b0b1e 0x246403082e91421 0x99c506820f138a) (w 0x140a030c0251316 0x284432c808f804a 0x3102030c06112ae 0x2c42d2859f1d96))) (q (q (w 0x194414a846908f6 0x1841338a0d011e 0x27fa030c0610e22 0x262c48c806108c2) (w 0x2ab44ff4061804a 0x23e1338a0d0a8a 0x27fc13385171419 0x49404740b18a8a)) (q (w 0x23e1338a0d0162 0x6bc35285150899 0xa1c182852b057e 0x94047838d0726) (w 0x99c50685a700c2 0x2c61ca854513fe 0x2dc041c0831429 0x27c44ed88f711ea)))) (q (q (q (w 0x27fc48c8267141a 0x271403083930a8a 0x496012898b011e 0x283447b812b0105) (w 0x8dc2a289ff04ce 0x27141e280610726 0x494012898b011e 0x26cc0b680b0804b)) (q (w 0x27fc0928973004a 0x8ac50840258a8a 0x24e404789c5004a 0xce413c83ac804b) (w 0xcec13c40618032 0x18456983ab075e 0x1863a987770ef2 0x1a543cc8c0714e9))) (q (q (w 0x23e0f2815e8107 0x2dea058c0df08e1 0x1ef447c81258aba 0x23ac45f804f00a2) (w 0x235446987370257 0x57e049808d012a 0x2a520b6cb2d16f5 0x5ee029804f09de)) (q (w 0x2264042c0010109 0x54006888502f6 0xe0c202812b002e 0xccc3de88f902be) (w 0x234028804f11aa 0x4ae46980950126 0x4557800b10cd 0x34541c28885084e)))))) (q (q (q (q (q (w 0x5462e83831c32 0x14400b800d009e 0x234c04a8093011a 0x7a028c12b072a) (w 0x2a542b48d1500ba 0x5c006804f002a 0x23602888cf00a6 0x22640288461119d)) (q (w 0x5c00a800d011a 0x2cb439e4051917e 0x1c7c00b8015001a 0x2dfc028c05111d6) (w 0x3400a8b2c811b 0x234c0288737002e 0x2ad44774051811a 0x1554029804d0abe))) (q (q (w 0x134748408d8ca2 0x23439d404d80a6 0x5c00680151132 0x1402046c0510e42) (w 0x54328804d0062 0x1cec0298017001a 0x54596850b15d6 0x1c8400b800d009e)) (q (w 0x2b2c046855500a2 0x1cf400b800d002a 0x20b2006c0510e42 0xc3c221401581c2) (w 0x13632b8bcc802f 0x55a027c69b0da1 0x14618c8a6f03ca 0x14e19683cb12c9)))) (q (q (q (w 0x23620587530219 0x1b12049c65d0049 0x18d423d40958c6a 0x4ae3008024821b) (w 0x920abc6410049 0x1914012415f8d72 0x83e325802482f7 0x92115c6470049)) (q (w 0x198c01242678c92 0xb6e39a8024857f 0x92174c6670049 0x1ccc01243158cc2) (w 0xe0e3968024868f 0x92114c2290049 0x18f401243938c12 0x109e359802487df))) (q (q (w 0x92226c6bf0049 0x11e401244718d76 0x8b6116802488f3 0x92111c2230049) (w 0x8bc0124227844e 0x11ee5758024845f 0x9223fcbab0049 0x2b540124487969e)) (q (w 0x12ee64f80248913 0x92280c8390049 0x32bc0124503954e 0x145e5e980248a2b) (w 0x92291ccd70049 0x313c01243fb87f6 0x15166de80248a57 0x922a5cdc70049))))) (q (q (q (q (w 0x36fc012458f9946 0x165e3da80248b2b 0x922d7cb650049 0x18d416945b19512) (w 0x16de6b3802485a7 0x922e6c82f0049 0x1fec01245e38c9a 0x179e53280248bcb)) (q (w 0x92300cb310049 0xbec012460793ba 0x182665f802485f7 0x92306cb890049) (w 0xde4012461196e2 0x1856623802486f3 0x9230bc7d50049 0x2be4012461b9906))) (q (q (w 0x13de27b80248c3b 0x2e82312cb530049 0x106401246318c6a 0x18f651f80248833) (w 0x92320cb5f0049 0x2a3c01246458fea 0x16162c280248c8f 0x92324cb990049)) (q (w 0x3b1c012464b981a 0x193e71b80248c9b 0x9232dcca10049 0x75c012465d9dd2) (w 0x1316262802483af 0xe7a071c0e30049 0x56c012439f8c6a 0x44e089802482b7)))) (q (q (q (w 0x9202fc05f0049 0x83401244cd899a 0xb0e1618024841b 0x9225cc4b90049) (w 0xb1401244498892 0x24631a8090804b 0xb1635e84130ef5 0x14d231acd950a9d)) (q (w 0x18d43788a9901f2 0x114c22b84550ad2 0x2a6407c4635801a 0x12dc22b87110af6) (w 0x13fc194457b801a 0x374c59643298cde 0x115c22a85551596 0x184431a4661801a))) (q (q (w 0x2b2c596865306e6 0x12dc39e873b0aaa 0x444c84ab096a 0xdce0068009067e) (w 0x1cec1b98659108d 0x1554565857b10b6 0x444c85911d72 0x165a1b9c009067e)) (q (w 0x1cec355865109be 0x228c2da8a910ece 0x1cdc3a28c951506 0x19842bd863510aa) (w 0x11542aa8acb165a 0xcfc000889908b2 0x341b983c50012 0x369443343739d72)))))))) (q (q (q (q (q (q (w 0x1c5422b85551596 0x444c83731102 0x15ac0184459801a 0x1c7462e844889bf) (w 0x1cf43a087190e42 0x12d422c8b7b10aa 0x220438a84570956 0x34000889906e6)) (q (w 0x11262b5854886e7 0xab222cc7c91321 0xb3c1184047808e 0x26e006809a8463) (w 0x226a156c00d0811 0x3457e4409801a 0x15ee0068b668957 0x2e3231ac00d1729))) (q (q (w 0x345824663801a 0x199e0068b228ccb 0xa9a338c00d16dd 0x343be42a7801a) (w 0x93e006824e8cef 0x12da22bc00d08ad 0x3425a44b7801a 0x114e0068452896b)) (q (w 0x330233cc00d10e9 0x346844683801a 0x1a1e0068b768d0b 0x330a34fc00d1a69) (w 0x342d746b3801a 0x1ade0068cd08b5f 0x33c235cc00d19b1 0x3470d46bb801a)))) (q (q (q (w 0x1b060068d708d7f 0xd22361c00d1b01 0x345674349801a 0xbee00682fa8d8b) (w 0x106236fc00d1d79 0x3470e4419801a 0x1b8e0068c0a8dc3 0x4c2324c00d0c91)) (q (w 0x3401e4131801a 0x1b9e0068de8807b 0x1972376c00d1605 0x34430465d801a) (w 0x1c5e0068ed28e0f 0x1312136c00d04d9 0x3410e44c5801a 0x15660068558843b))) (q (q (w 0x53a396c00d1d99 0x341de414f801a 0x5660068158877b 0x102161c00d0585) (w 0x340a24041801a 0xe76006839c828b 0x3ea227c00d089d 0x3418340fb801a)) (q (w 0x30600680c0860f 0x1cf2006c00d1aad 0x2a1446e8a390232 0x2d5445188af1492) (w 0x1c3a392c7250792 0x37f2399c50b068e 0x1cd600c82730132 0xb3c0c180b90135))))) (q (q (q (q (w 0x89c04d40b98882 0xb3e19c8d9a844f 0x10923a3c2ad0759 0x64c33382d10ce2) (w 0x1ddc3ba86d3017a 0xb460af82e9017b 0x1212212c379003d 0x2e4c505474d8ca6)) (q (w 0x1dbe2aa8eb88edb 0x2a4c00f8d4f01ad 0x1dc62b5847a81af 0x24d23bec15f0ee9) (w 0x1e0e4c3877f81ea 0x1e1626680ef0c91 0x1e2e1978331003d 0x10628780411535))) (q (q (w 0x35023c6c3bf1461 0x10c439e81710236 0xbc208dc3c90012 0x274c573878d0aee) (w 0x1d2c1e4839913d6 0x197c286814685e3 0x27ec388866b1cd6 0x15dc42084bd0b36)) (q (w 0x3143b087930b22 0xe5c1cc828b04d6 0x27ac4e988ed0e96 0x29bc5058a550fae) (w 0x2e5c0ea81e3039e 0xd1406c8a7512a6 0xf2418c88071452 0x30d44fd40c592de)))) (q (q (q (w 0x23b439e80b10aaa 0xf2400489eb13a6 0xe0c0af8776828f 0x51a135c75303ab) (w 0xd1406c8b9703c6 0xf2418c8a6f1416 0x34a0a3c59112de 0x197c69586a10b56)) (q (w 0x12b42d1853881a7 0x1c447358cef01a6 0x3944fd44bd8cd6 0x245449a83cf097a) (w 0x29bc505834501b2 0x29d44a98b97039e 0x25bc1e488071452 0x31606289af0632))) (q (q (w 0x10bc14681470ec5 0x28a45cb8a550792 0x3144e08319100e 0x316524882312de) (w 0x2d542b984c70f9d 0x30b43b48db1192a 0x51e1e480090e8a 0xa36049812b01c5)) (q (w 0x22a40a38a0f1c7e 0x84c3fc8a331522 0x274c4a98c811752 0xc644b783c90012) (w 0x84e06288db0422 0x27041878df30b5d 0x29c451988270236 0xa340898a0b0e06)))))) (q (q (q (q (w 0xc644f588ed0706 0x22dc1648146897b 0x51e3a280091152 0xd1439e81191229) (w 0x12f450781471466 0xc641e4800913a6 0x14141ce41198422 0x1d8c507868d0296)) (q (w 0x26bc2c880cd192a 0x27ec17882a908d2 0xf240048a1718ae 0x28cc45487f9054a) (w 0x34945074147861e 0x283c76a82a88593 0x285c62b872f13f6 0x1420a3c3c9028e))) (q (q (w 0x197a028c3c90d2a 0xbc61d486bd0292 0x1cf21d4c6bd143a 0x209c08d89c1028e) (w 0x27ac4768bff1466 0x84c08c80511416 0xc64062836b11b6 0x120a08dc96f0012)) (q (w 0xe7404d87050b9e 0x1cbc33283a90e5e 0x153c37b8e6a828f 0x123423284810cbe) (w 0x3aa46bb86330ae2 0x51c50787250d1a 0x8645018793013a 0x97448a84290202)))) (q (q (w 0x274c476830f0cd6 0x85c10880ff13d6 0x236c08c80511416 0x406004831906d6) (w 0x1cf406c832313f5 0x28a452a83450162 0x27ac4e988ed104a 0x96a058c3c90012)) (q (w 0x10bc1718147871a 0x19ac08089c10162 0x282c08d81cf03c6 0x844109811900a2) (w 0xcfc062836b11b6 0xd944b783c90012 0xb18632 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(2,1711414592812843053),(3,26900997842411247316148249),(4,974901),(5,1148535015250239645),(6,7121222423154057019445),(9,128657491853445),(10,11363649242107861999621),(11,869299194304995488),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(16,11437445232199628939305),(17,1148553159608295614),(18,1148553157460549734),(22,129659803073003585993244677),(24,8560320693277451403432),(25,1026937276964839561),(27,4462672394922811202347218836365460),(28,869294795788623926),(30,73752592536779443454517410),(32,8560320693827207323829),(33,77076843194631911740080153),(34,114861087413600143408472100),(35,212945636025510547506212257796),(36,71946939985828455861025151938879479814),(37,9408659227293394673689),(38,56630754861097),(39,1071985919501574352),(40,463926290647785517),(41,1148524020402397338),(43,77076031605454366693408922),(44,9408663734191960432790),(45,1188963496839159812),(46,6509994009),(47,1148542162075721830),(48,77078097654304170831085724),(50,92368641532036),(51,990908478737612841),(52,131403183644837),(53,73751411787513495148535941),(54,8052879214241725160806627458301958),(56,67707705076188578455986323),(61,544755279439118144216222564484),(62,217903743264660562530653118484),(63,8117414155484147122321),(65,257522056942775521245957267492),(66,116556756066369),(69,14351918195407746891782),(70,1148548761293168827),(71,4685927895672012841005),(72,1144011073717936231),(73,15638241382),(74,1144045712696524903),(76,102815948365981),(77,11678236816),(79,125898443956248),(84,11474167581911940481069),(85,4685959416470888136740),(87,130307430506668),(88,8264916016938506182709),(89,1067479020399337619),(91,2576116107128186536122944961323014),(92,58337681405931764204232855),(93,8052879203663587323172477965901830),(94,77078245480485830719766720),(95,864777446627999785),(96,7121289990349184639136),(102,11401218358170115555388),(103,77075736389987489166983193),(104,6936800029964013740180),(105,579425157653854153022213619808),(106,11363649245956488470573),(107,554661519836549375721733374048),(110,26297272793356932942659609),(111,1387155418501259283),(113,1148545463496261734),(115,8052879209406021859830113964802054),(116,207993875130454222513822023684),(125,106115422945437),(126,954862087452139652),(129,11437512782895235981337),(131,6288235307460345269194200354848786),(132,529870376669163829950157144080),(133,7748456757111532191891),(134,14362927207),(136,100066162565266),(137,1148542161136173158),(138,121501739647029),(139,8634085154322931490912),(146,8523538457),(147,9408947483511224983702),(148,64878098972713),(149,15369789542),(151,10404369013977666273307),(152,828762948092854430),(158,986391685037916307),(162,584366036150313937223810293917),(163,574462213383183537285149016228),(164,130857454641328),(165,1148553157863235759),(167,9408668240540568199334),(169,40545997675942804759440921044477706373),(171,135805726679142),(172,7121285480700766822554),(173,77078097897524390775898214),(174,604172774547402602715880464532),(175,17114718310),(177,5838921753),(182,963859390498111615),(185,589386341418315082868859843807320327069720),(186,8523538517),(188,4501473983875741229097),(189,9076870068534930620518),(191,70126146975197199670255779),(196,9076667381809801404573),(205,4237577165269192257023071354952499991641694214),(208,454914143456477229),(209,237708063293524588112805756934),(210,237708063957665923211175526406),(218,549494683903303721),(219,8264979114614571147327),(221,8376949639954709760927775741894696),(222,9003042532902391062676),(225,9076653869361651818659),(229,5071211541165170586751232246169757),(232,50581494734868),(233,3434420939639644749683349699738549208182030342),(234,140204511314022),(235,1148526768912932966),(239,1387164214527172653),(261,572013233742290968),(262,7010591510958192271462),(263,9076843043636752203878),(269,604185469892033728732838142157),(270,70124486718683272657010846),(273,92919941062758),(275,761200156850913382),(276,100616656707686),(277,9076870068534930358374),(278,100616522457190),(279,100617059360870),(280,819752450236145826),(281,38387158363452064718577709),(282,604184865318240770800217137285),(284,7708108024707812296371281290780678),(285,125908376985769),(286,1098996520874254493),(287,61964385046268110909448325),(288,105565599924285),(293,31435871586986662495100969),(295,6494033124647932264501),(297,37222278570143221767277705540612104325),(298,140204243247294),(300,712729),(303,116556755902488),(304,842262751052398616),(307,1071984267951915110),(308,631423777976407215946939539619),(309,140200484757606),(310,8449581680388623188137),(314,8670816488142069334179),(316,122606016749714),(317,7748464846418852977324119278141534),(319,9076766462650938220691),(320,9002857884217620324500),(322,465521676315952699018382164108),(326,140203101831270),(327,1441187618577834029),(328,139650191237145),(329,119686534117683002794442758),(330,125909182619846),(331,102266124640317),(334,954865381221572661),(335,105565599014965),(336,117659019190312),(337,8560284665580145352849),(338,3383611),(339,12819243169),(340,125908847091925),(342,106115691405456),(345,9003069581441411424420),(351,1908838),(353,9371954912871119110233),(354,140202632290479),(355,130307497607301),(356,139653009965152),(359,1008909132881756256),(360,77078245480484728254832742),(361,9372008967614943068263),(362,66196547783655892404306060),(365,16577388646),(372,15637749862),(376,5172623585556467026084497643135072),(377,1067472972145860741),(379,32644797613770723155132457),(380,66499000599488434414002324),(381,968380035039043686),(387,7121289991998519222432),(389,123160269340827),(394,128108473950310),(399,1387141674135920659),(403,94905178115550792137392154),(404,108864805871761),(414,15237542083521692524594),(419,16577650790),(420,1148524020469530784),(423,14093884494345341984823),(425,12215287896),(426,4320618767556242464379806395039891),(427,15200689129418710753330),(428,846777897163456660),(433,56825896815999337094086801),(435,1396149973036613654),(439,869294245227577508),(440,3984965149811873849380),(441,729663412841750553),(443,14362771575),(444,1044943977483362406),(448,11437512780695071825939),(449,17114783846),(457,15235047526),(462,9408965495709167370384),(463,1026915280960151596),(464,5152341175044940268721173840601251),(465,9002857887516893552788),(467,4685959419219801382953),(471,855787295844155546),(473,9076667383459068944550),(476,8449437547608025669768),(478,128657491927237),(496,6510010393),(497,5071077827318879516736628261732508),(503,131406874861670),(504,2341888177456319076855661271398141874608073662858923253766),(509,972895729294139494),(511,36876037982439517922369577),(513,9002857885317668905129),(516,9224214310602019152016),(523,122608030015634),(524,6789226070776260657254),(530,574471885380049758980976459872),(531,16040943718),(533,71333560148281487013421189),(548,9076798001594171539654),(549,1603406818917769252),(550,140203773485158),(551,869298094726381728),(552,9224227824150620053674),(553,108312768168068),(554,109412279795844),(555,116009349562500),(556,103366307348534),(558,6913040472),(559,25390246427773483714920452),(560,5704687641),(563,1026937271796375576),(568,16040452198),(570,6912909337),(571,1062977070777917636),(572,14430036070),(573,972895731106103398),(574,1071986469257142469),(575,125908511146086),(578,852021),(579,8560262145929385263206),(580,125908376911974),(583,119697676050193161264791597),(595,102266795630643),(596,130855843791017),(597,75564800543957035869487248),(600,1044949476048150661),(601,64878501732389),(602,120407396073604),(603,129203489095812),(604,9003074083387744747622),(605,140201692627046),(607,1031427680908976276),(609,117658549936274),(610,9408965478114632269926),(612,6778429481),(614,8449568161893159420006),(618,332154474597802044738379554713016718491804),(620,3547451),(621,1396185707433091110),(622,1144042962843959422),(623,8560320692727695589544),(625,117659019182120),(627,6912663593),(628,7859155249148049301661),(629,959372835784401053),(630,129757741859029),(631,1777791),(634,130857253339341),(635,1148547110549250150),(640,71938096822548198619160678),(641,1148547113166618726),(642,129754184622225),(643,15385052987364376682537),(644,14647120165776485146642),(650,1148547662922252390),(651,1099008066819752038),(656,66498779238551853317988485),(657,1099008066820087910),(658,176478864769084),(659,36876222274222277297324058),(660,169328750534692),(661,140203102093414),(662,767553654843325292293596307462),(664,990910679573102740),(672,252565158334418832104274452486),(673,11806208974138261184544),(674,140204511060070),(675,531481387657240601),(677,1108014716520022118),(680,1031448573777313897),(684,9408965512751194816656),(688,4501491978483175751712),(701,12953460894),(702,123157516910680),(706,609136625364764877852272533606),(710,9002853380617993003156),(711,15772344422),(714,8449577159745693040742),(715,1071984269831364710),(727,1148555355745534054),(728,40878466949022954550415721220490584117),(729,66498963701488990584733843),(731,125906229502054),(732,9076667381809868628134),(733,12913153249393756520478),(734,4990076942527409508389027770302646),(742,1148555356886392934),(744,1008928926708973726),(745,1144037465621479582),(746,1144036915530088606),(749,93393098625440303915671572),(752,1031430429822328876),(753,1071974920156921958),(754,63475342877371967802991994564554702950),(755,842268249416818790),(760,14362787959),(768,999917328870326374),(769,1069650319314744444029474684988),(771,129205167038566),(772,125908376985702),(773,1022576860345975360118189383733),(774,7896062248093142466662),(776,1103500118488064102),(778,1148555356886458470),(779,1148536115432849510),(780,383798287810446297137320206386),(781,140203571937382),(782,9003074085041038983270),(785,93696104699460626340290579),(786,140203504681062),(787,1711437684637442101),(788,959369537115160733),(790,14794640053176776130566),(792,17046626407),(793,1062977070777794724),(794,11879686302),(795,896315288739037236),(798,1071986465297473638),(799,8560284665580145475760),(800,140199544889446),(801,130855642439825),(802,9408902456309097799782),(803,9076870066881837711462),(804,8449581680388622942310),(805,1031433178601300070),(806,7010587006259187490918),(807,9076870068531105128550),(813,8781695136259584483430),(814,73752850809212523366490214),(815,1053965472738410592),(816,1148506975220301913),(817,1148524020402225309),(818,140200686117008),(819,140200551866512),(824,140200551833744),(827,106115691372688),(828,106114751766686),(833,869298094457921696),(834,75566940622974765004636292),(835,11879653534),(836,8670825501389309190301),(844,140203706269759),(847,108314177724548),(854,14093884496543895527471),(855,1648378493627318318),(856,1396185707433091094),(857,106114550341789),(859,7121271975400248189085),(860,869298094457823389),(861,64986884076261718724296848),(863,950359038520238226),(864,7121298999747529744541),(865,58337681401428164509810845),(866,106114751733918),(879,75566940483364826897465493),(880,7859263336088862007444),(881,73752924578172768750051476),(883,828758000290529438),(886,828755251108757640),(887,14056968488198980911154),(899,824258248953856158),(907,73752592536779443454361757),(915,117659958960231),(916,819747499144962088),(917,117659958960152),(918,108312969625746),(921,75566866754954021261688934),(922,75565907353110007013286051),(931,75564985015906321535549584),(934,6913040437),(950,125359358795872),(951,1777717),(952,968391031967105126),(957,140203706269886),(958,1148555360443547750),(959,1008923426667274336),(960,1148555359705112759),(961,1008923424519356468),(962,8449581680389831172198),(963,222849155601905810708910620676),(964,14647012050793696116740),(965,1008905834346872928),(966,208914457518133),(967,14610172612439680614406),(969,15089733908562725355524),(970,15089787958356128956422),(973,3481897),(974,15052948535398095282194),(976,3547417),(977,1053962173935091798),(983,3481959),(985,9224227824150619857043),(987,71333523232275341860118673),(992,9003002020299303198868),(998,3186971),(1000,6778445865),(1001,28683330126454147512456834814838543505086860214290),(1003,3416379),(1006,8523669605),(1012,70730425507637967457575008),(1014,1058449279075770522),(1016,193133457167108237248782532614),(1019,1053967671761666148),(1022,9002984002601855721605),(1024,128657491853336),(1026,869298644482179126),(1028,3449143),(1030,3501383072076922303766703468608220642710798359),(1031,3547447),(1032,604185469892033728732838142116),(1033,8670816494189718904986),(1045,3547457),(1049,12953559221),(1051,269902968788186869195566759980),(1053,14610298737421724516418),(1054,262472305979671137239970709570),(1055,89070240825423),(1057,106115556081708),(1058,774708206148550700),(1066,1144003375592931454),(1069,1026909785281298532),(1071,9076653869361651851427),(1080,3416421),(1081,3449189),(1084,3383655),(1086,3449191),(1088,810737003167514676),(1092,15033426005),(1095,819744202422255670),(1098,89070240825368),(1099,15237560108916392214578),(1100,954852191243370580),(1102,869294245496037524),(1103,108312365498509),(1107,1053962173800874068),(1113,65894279507321682803384404),(1132,75566534564927061634728111),(1133,1396149973036736550),(1134,1396149973036736534),(1139,1008912432087433260),(1145,1044961019779457187),(1159,8523653161),(1172,47152018080079915230937104),(1175,5704704025),(1188,1112493574183149722),(1190,64878166056985),(1204,1053962173263740972),(1214,62870636635070970534658181),(1216,1053962173263806516),(1227,71333560125763489614766213),(1245,1053962173263904832),(1254,1031445275444158674),(1266,852055),(1271,1067481769849749549),(1273,96717644530287597777657881),(1291,15034138713),(1292,73752924596187718491054169),(1293,14362091609),(1294,140203706245335),(1299,15637332056),(1300,3416373),(1301,57180443566105),(1302,7919689829),(1304,208914457526331),(1305,3449141),(1308,1387141674270367764),(1309,3481957),(1310,1607818055877279780),(1314,1026915284316102803),(1316,3383607),(1318,75566940623001157109244051),(1319,14563590248),(1320,852071),(1322,3416445),(1324,1044961020786155693),(1325,1715907196317302816),(1327,4848080273700389191806966281101452),(1328,169328750534676),(1336,1387164214124494893),(1339,7859159751647963676829),(1341,12215083159),(1344,26297272793356932942602248),(1345,9076798002144061595846),(1346,3547445),(1347,9224227824150619988131),(1349,1044956624082018502),(1350,121506639339669),(1352,3383679),(1353,959370087072440467),(1355,3984911086825136062496),(1358,9076761955752708743331),(1359,2150158270771006118235229424582662),(1362,1071984268623225001),(1364,7859114700806403817619),(1365,1777782),(1368,9003033546046450606276),(1369,7919558741),(1371,8412530542063915925548),(1372,4685765761137155350569),(1373,68626385290013864731876430770409496629),(1374,97318120980524),(1376,9408695264887715373203),(1380,1031427681110368419),(1382,9002857885867424686243),(1384,1031430429688012966),(1385,131403183644834),(1387,1144045712361414830),(1388,4501419918139754577940),(1389,1148555359906439351),(1390,1044961022799683748),(1391,11437373172956055093273),(1393,57430913249740898260172950),(1395,208913383776309),(1396,1711437684167639085),(1405,852023),(1411,1724948483049791533),(1412,720983),(1413,7919640663),(1415,1022438076189417620),(1418,1908854),(1419,1031427131153162388),(1420,210015244697679),(1421,7919640661),(1422,1076462577201275042),(1424,7121298999747529744544),(1426,720951),(1428,1603340847884836900),(1429,9224227823600461521050),(1430,963859390498111577),(1434,1062977070778040533),(1436,9039760383413524512922),(1437,8523620437),(1438,9113493306615820222627),(1441,1148553159742546110),(1444,1026937274548273236),(1445,94905362591999278646181930),(1450,208915732987964),(1451,101166412513425),(1452,1026937274548166740),(1453,1387144423317872676),(1454,156),(1456,130857454403729),(1457,963886876409471060),(1460,9003002018649834406093),(1465,1062978720045375657),(1466,1099007517265797316),(1468,3121463),(1469,1040472),(1470,11806488200064943972400),(1473,843864),(1475,8560320698775009304709),(1477,73752924596188818204934349),(1480,9002880405515030405284),(1481,843877),(1485,11363577188362316185625),(1489,8117382639083049926789),(1490,208914457845820),(1492,11437445230550093021225),(1494,1387141124380270633),(1495,9003056068993060470917),(1497,71334187369106840803901597),(1499,712789),(1504,1130533264211386532),(1506,9076793500193768792262),(1507,4259615216634865379300079022350520556188090398),(1508,71334777741484990446018724),(1509,32644797613767974040444964),(1511,17047142519),(1512,968375087236694163),(1515,11806208974139200823344),(1516,8449478083853298319529),(1517,134155788370125),(1518,6980042839),(1520,995412078766850101),(1521,64878099079256),(1522,129757943013552),(1525,58035376137028564436680852),(1527,1144031415488389246),(1528,6980034645),(1529,11806488200064876847136),(1532,815242252061605928),(1535,1387138925357015076),(1536,1441187619047579689),(1545,1098999269787607188),(1546,1387144423317872660),(1549,208923114831932),(1550,9002853380617992962196),(1551,1067482319874031792),(1552,64079451742694310860136532),(1554,7121289988698977632404),(1558,1720444884563509310),(1559,8560118009301034123409),(1561,208913316880444),(1562,1031445275444158612),(1567,4685887358876850208804),(1569,2398355981899552628777),(1570,7932955736791659724959),(1572,14362026069),(1574,869299193969451168),(1579,15033114709),(1580,208913384013884),(1581,1026943871617933408),(1582,99517815881782),(1585,6980116565),(1586,815240603533221972),(1588,1603338098971090985),(1589,12214534168),(1590,105565330800704),(1591,92369782382724),(1594,94563973373996),(1596,74357940935343790536409266),(1597,8117540287062857556101),(1599,463042169349179571497212215443),(1600,11363464595622852927529),(1602,105564659490869),(1603,6510256183),(1604,963875881293094976),(1606,32644834507276463230066724),(1609,55531243233321),(1610,208915732856892),(1611,1148547111555825837),(1612,29017097570010325697363977),(1613,58337607591931672511447200),(1614,100067101573164),(1619,6912933929),(1621,1044961020786090153),(1625,139649520173100),(1626,8670816486492600565900),(1628,7919542297),(1630,869295895300382880),(1636,130856716443824),(1639,9002857885867424719011),(1646,9003056068993060610181),(1651,74356833941526190629372053),(1653,119688341966159519812812806),(1655,8560320691625230835845),(1657,851279846650101800),(1658,1053962173263708200),(1661,14093884496544901898271),(1662,92366896406552),(1663,8523522073),(1664,8560320693277451124884),(1669,73751559392992931148497044),(1670,6778716201),(1671,9002880406064719110292),(1673,11806488200064876781609),(1675,8449617691592382103648),(1677,9002880406064719110308),(1682,1040488),(1684,954869236559683668),(1687,74357608907455764484284594),(1688,64878166073369),(1689,119686534126683053747281926),(1691,564532698138107373520033136656),(1695,1008905833206161504),(1697,106115557138476),(1700,77077581321130277935513686),(1703,8264956589474239889504),(1706,959366237305085976),(1709,140204243247326),(1710,792376530320781445275872280607),(1712,954867036999491668),(1713,999917328065290387),(1714,12214665240),(1716,128654404575399),(1717,1062970472097415308),(1721,8449478083853298245780),(1722,9003002018649834152084),(1724,14094388902452215595102),(1727,8707908163812835106949),(1730,9003002018649968648388),(1731,74356907868128918665347221),(1732,1031448024156119197),(1734,1441187619047604269),(1737,8265100700813488201824),(1739,1950140556294660132),(1740,118760544739473),(1742,63144577386121457702204973639172268082),(1744,1031443076219551892),(1749,117661972045908),(1750,117659019255848),(1752,208914390417453),(1753,1071986469256929449),(1754,1387141674270367780),(1756,7919689769),(1757,843817),(1761,7564011842069960360093),(1764,8560158544446459527332),(1766,107598382910851808959569961),(1767,1031443076219535558),(1770,38387232150449250344804397),(1771,7919640601),(1772,208914390753340),(1773,123156577443936),(1774,7859128224800969097373),(1776,207993875831552096154192756740),(1777,1031423831544315944),(1779,98967589724219),(1782,8043699253277296402579),(1783,7084364974254185283648),(1785,1148555360443310255),(1786,7121289991998519304368),(1788,14227873881),(1789,8375812720143709257879),(1793,1711437684167680045),(1796,9371761233896812986494),(1797,1044949476518174896),(1798,1031425481550143621),(1799,74355948497810652570755219),(1800,579421832369809290518511001762),(1807,77078245480485829914345686),(1812,1148553160883134647),(1816,9076626847213796245663),(1822,1144039658134110249),(1823,1026943871618039904),(1824,114910240514180),(1826,56826413392396192471875724),(1830,9371972910221762240575),(1833,8523620377),(1835,115763650198590893023289404),(1838,8080529691580627828893),(1839,815244452360765464),(1840,990910679572783237),(1841,8375632551966338752644),(1842,9408870918461617520724),(1844,9002857885317668872340),(1845,1099007517265797284),(1847,6678527593585029709868),(1848,9408938480159858057399),(1852,55531847098393),(1853,210564664885340),(1855,999917878961954963),(1863,8154420250116200046739),(1867,70124486763723117422739619),(1872,959355791609077784),(1876,15053034105989635784749),(1883,968374536876777616),(1884,720949),(1885,6980042805),(1887,56631627546665),(1895,6899897530218219479124),(1896,959369537316626589),(1902,8449451058406706356308),(1903,7707630115175153710719401860759597),(1906,103916398608428),(1907,851279846649987112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2459456 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc382852f13f5 0x75422d851b0b22 0x1a5402886210106 0x283c3ff8a3b03b6) (w 0x320439f85551a4a 0x282a062c0090792 0x40632880c50cd2 0x159c24a853b0219)) (q (w 0x4662aa89fb08d2 0x155c02d8003020d 0x1e9442c87bf0232 0x5f408e808b0c5a) (w 0xdb417682e500aa 0x854026824b048e 0x244f588ed0cae 0x1fe452481db0632))) (q (q (w 0xf2464087ff0f36 0x146198bc68007 0x283c3a284011b62 0x244e985571a92) (w 0x28cc45487f91522 0x40400183c91902 0x16443b1400587ca 0x197c28689cd009b)) (q (w 0x13b45ed868d0d36 0xf246408a331152 0xf9408080030256 0x144fd87110aaa) (w 0x2439e896f0162 0x282c62d80c48007 0x2c41f282370006 0x146c41e400392de)))) (q (q (q (w 0x1b943a4861f0982 0x274c6d8875d0342 0x22a43ff8a3b13d6 0x79418c8a711466) (w 0x282c39e83c90d2a 0x27ea002c96f0012 0x1d3c32f405598ae 0x18fc151839d09e6)) (q (w 0x27041878b4305e2 0x3254507872f019e 0xf941b283c90b22 0x14335896f0162) (w 0x22a4154800312a6 0x14d406c8a391466 0x11a448a8a170a16 0x1c442aa896f0792))) (q (q (w 0x132c24c4003800a 0xc02a400589a2 0x8e39780228007 0x3ae202ac5a301a5) (w 0x19dc10640038006 0x8a41c4830f16ae 0x22e359866280b7 0x1a1c098837504b9)) (q (w 0x153407c810f005e 0x72c32f857f1cfe 0x2b7431987030d42 0xc5c4d781cf1a5e) (w 0x3641a28a610696 0x11a415487110a6a 0x19bc2858737067e 0x283c23c81d68163))))) (q (q (q (q (w 0x6244e080b71726 0x282c0ef89af126a 0x27ac4e988ed0162 0x2c639b89150792) (w 0x27040eb80b7141d 0x794594805b08f2 0x27ac4e988ed0d2a 0x26c0318004818b)) (q (w 0x49c02c85cf0cbe 0x71433080c91cfe 0x18cc5b98d7f0e16 0xaa4337873709da) (w 0x142c38884690a6a 0x155462b89fb142e 0x164464a8a0f1836 0xf240628a0b0552))) (q (q (w 0x22a43ff8a3b122a 0x315c4fd80b11466 0xdc2002c555142e 0xf245058c5b0d2a) (w 0x398a02cc95303b6 0x1a3427686331afe 0xd2c51988a9009a 0xaa4388853501b2)) (q (w 0x76c02c866908d2 0x27ec285800512a6 0x3ae42aa8c57142e 0x26744b783c9067e) (w 0x194c1b840038006 0x161e4869503ca 0x209c1218c990a85 0x28cc1f483eb0f36)))) (q (q (q (w 0xc6c5d68c430ffe 0x13617581db0792 0x375202ccc5b0909 0x2c61e486530bfe) (w 0x1792062c3d91269 0x15ec2d740f985d2 0x41e190833c8203 0x283a08cc66d175d)) (q (w 0xe2c1af411b8016 0x387a08ec32f03d6 0x49e382850b0a1a 0x44e1c982230225) (w 0x14da098c66915b9 0x143c2348b7500aa 0x261c07a87151a2e 0x1e2a02ac0930006))) (q (q (w 0x15453b862f08e6 0x261c38a812b0126 0x1c2c09840558006 0x261c49a83d914ee) (w 0x293c29a417d8006 0x1c8407a87150397 0x11a400189870cae 0x1540be8d170a1e)) (q (w 0x116407a8d7312a6 0x10b449a84eb07b2 0x1db402ac003130e 0x3d46128e3e82fb) (w 0x13ac1ec84590e42 0xc4c3842d126a 0x1cb40e541df80aa 0x72e38a870d065e)))))) (q (q (q (q (q (w 0x114c13484ad0779 0x56c08b8537007e 0x1c541c1815f024e 0x316c52281cb02fa) (w 0x1164390805503be 0x3d421684eb07b2 0xb240018987126a 0x35a01fc05518b6)) (q (w 0xf6401f838b023a 0x261c38a893501ea 0x3144c3403f8006 0x32e44fd40558006) (w 0x3163908915007e 0x154687811d933a 0x1820adc003130e 0x254a030c14b0116))) (q (q (w 0xfc4fd85631a1a 0x56c3898a0b122a 0x267402d8003130e 0x25344fd408b818a) (w 0x194c38e8915007e 0x56c3898a0b0116 0x254a045c003130e 0xfc4fd85630252)) (q (w 0xd22062c71d122a 0x1f7410f8a0f0d66 0xe2c04589351a7e 0xc4c38055018a) (w 0x261c1b780c48297 0x7ac69f415b8006 0x261c505814b02b6 0x52e062808b0006)))) (q (q (q (w 0xee45ec802f0f15 0x3141c5830f0116 0x52c02a8003130e 0x15616d85b8805f) (w 0xc4c3822d1a7d 0x402062c02f0116 0x15f2080c5450b9a 0xfc4fd8563018a)) (q (w 0x353c6e4403f922a 0xcac1bf80c905d2 0xbc16d8003130e 0x316045803f023a) (w 0x1c6c062847f1c7d 0xdec6738411141e 0xfc08e832b05b6 0xbc0458003130e))) (q (q (w 0x261c1c2811c805f 0x2dea017c02f0006 0x44fd87650586 0x261c48a802f1382) (w 0x1d44387403f8006 0x2dd402083310cbe 0x11a45ed8785099a 0x270400089fb0e2a)) (q (w 0xc4c38915005e 0x14ac1c180930256 0x197a020c03f141e 0x163c2e5865d1516) (w 0x285c32d859708f2 0x44fd87150aaa 0x261c48a802f1382 0x22e15f815f0006))))) (q (q (q (q (w 0x27044a98229019d 0xfc5078915005e 0x3140458d0c818b 0x104505803f141e) (w 0x14d2045cb930083 0x22c50584690efe 0x1c542aa8a170a16 0xbc4e0800113f6)) (q (w 0x1cf40018987122a 0xd7a020c0410e3a 0x9b2045c32b070e 0x2dec09885550e16) (w 0xbc4e0800113f6 0xc4c381fd122a 0xcac1c3814e818b 0x245401789c1019e))) (q (q (w 0xc4c382370082 0x3240628a0e8193 0x34a062cddb0eda 0x24c68b854b027a) (w 0xb6c507871b1c7e 0x31402083910016 0x27ec3148ed101ea 0x245401789c10002)) (q (w 0x106001898707a6 0x12c01fc03f141d 0xc4c3804109d2 0xbc4e0800113f6) (w 0x10649a80c5122a 0x282c064c12b09d9 0x29543ae868d0d2a 0x27ec4b783c7104a)))) (q (q (q (w 0x245401789c10002 0x1044d7874b018a 0x344c08d81b681a7 0x25bc06989351802) (w 0x44fd8003130e 0x26bc48a802f1382 0x2c06740d38082 0xfe062803e8237)) (q (w 0x46c1c383df01ad 0x254c01f80cf0226 0x27ec062804101a6 0x245401789c10002) (w 0x8ec001c003130e 0x45a017c00113f6 0x54c4cb82af0d02 0x3d46ee878b00ea))) (q (q (w 0xfe00183dd0e2a 0x5a416a813504a5 0x1a0408b865f0a42 0x1d40798997055e) (w 0xe3413140418006 0x14dc245869f091a 0x51a062c70d0a66 0x121419a81c90ca2)) (q (w 0x33e01f89871b26 0x99419b81b7072d 0x228c158801f054a 0x45c573869d04ea) (w 0x1d2c06780c50b22 0xf1418b82cf135e 0x370c020803f130e 0x27ec49a8003060a))))))) (q (q (q (q (q (q (w 0x2372062c42d0002 0x228c4ce81b71492 0x26c07f8ae70216 0x5442878aa9135e) (w 0x7c13b827100de 0x9d415882b91b26 0xc2c881170d3a 0x34e003873c819f)) (q (w 0x26741e28009036e 0x264038801e81af 0xde438b40718006 0x1944329850b08f2) (w 0x1cf439d8555142e 0x314067807101ae 0xbc5058dc30082 0xc1401f89870012))) (q (q (w 0x44fd89350006 0xfec21240c5885a 0x194c28584790ffa 0x1cec2aa8a170ca2) (w 0x3141ea80d70e7a 0x261c004802f1416 0x24d40018305007e 0x316216800113f6)) (q (w 0x1cec50b86530c21 0xbc50580d70e7a 0xc1401f89870012 0x44fd89350006) (w 0x10201fc0c5085a 0xfc1ea80711b86 0x27ec2168003060a 0xfea01fc9350002)))) (q (q (q (w 0x1cec2aa8a170ca6 0x1c400480d70e7a 0x7d40fb801f130e 0xbc505803f03d2) (w 0xc00089fb126a 0x8e439e402f885a 0x28a428e8a60807f 0x150445788070ebe)) (q (w 0x1063a580490a5a 0x2452038c74d03a9 0x12ac0b2402f805e 0x164430c407f80fe) (w 0xefc3a5816b02c2 0x2a441f840c58636 0x30fc4518a49054a 0x1d2c0048ae703a2))) (q (q (w 0x14a2067c31b077e 0xb5c51982b1039e 0xe6404d868d102a 0x594096818b0a4e) (w 0x283c4ce80cf0b22 0x31403786650cee 0xf6c14389d311da 0xefc3a583e50006)) (q (w 0x2bec4ce40c58636 0x73411182210ca6 0x333c37a80f10f16 0x227469f8ac91416) (w 0x27041ed838b03ea 0x312067c003005e 0x20545198a6101b2 0xe2c4c383bf072e))))) (q (q (q (q (w 0x99416b86b3088e 0x2674190874b0602 0x270400183db0d72 0x6ea062c3e5005e) (w 0x1d2c39d83570ca6 0x35e1df80090642 0x283c06b86a31415 0xac4157806f0cca)) (q (w 0x1ae44ce8301046e 0xbc4e0800307b6 0x42e06280cf130e 0x1b4c50786ab069d) (w 0xc03782ab0cca 0x18042e58a0e823b 0x1a7459480d70cbe 0x47415a868d0d4a))) (q (q (w 0x282c18082370cde 0x1ffc51d8a9103f2 0x144c004836b01fe 0x1fe45248adf1406) (w 0x33c4c381cf0a52 0x267419083e5018a 0xbc4e083db0d72 0x7dc0f4801f122a)) (q (w 0x1b4a062c0030216 0x1a8c33582b105b2 0x35c50540cf83f2 0x110c3598237019e) (w 0x261c35c899d0602 0xf6c06286c10716 0x35e01789c10006 0x1a7450185cb0cbd)))) (q (q (q (w 0xdb46e182b10a7e 0x84412688970c76 0x140417086530bfe 0x1b0439083210e96) (w 0x1af416286b9133a 0x33c50580d7141e 0xf6c06284430d66 0xc01789c10602)) (q (w 0x370a067c8791492 0x172c32f82f104ae 0x1e1a085c0030e5e 0x38406d85cd042e) (w 0x1f42b8875106da 0x280c50b85d1020a 0x99413883270216 0x29241528103019e))) (q (q (w 0x1d2c48a89d311da 0x1c840d381970642 0x261c1df86b9133a 0x1acc16286c10716) (w 0xf6c18080c50886 0x283c01789c10006 0x1a343c6407d81ae 0x1f4451866f0da6)) (q (w 0xc0422186b30d7a 0x314360838b130e 0xbc4e0800307b6 0x1fa203ec0d7141e) (w 0x5140ac86a50d3a 0xbe2062c00307b6 0x1a9434e865f022e 0x33e00180991b26)))))) (q (q (q (q (q (w 0x265c00f813706a9 0x93c4fd8d93019e 0x27041ed8301018a 0x227200fc0030132) (w 0x261a062c0031a7e 0x26bc04c80c5003e 0xc01789c100fa 0xd1c23c8d86803f)) (q (w 0x60c0c08ae2805f 0x7e00f893480fb 0x31618182f50135 0x2532067c88913f5) (w 0x254c38e80d78cae 0x36e4fd8915003e 0x283c22186410cc9 0x27044738309019e))) (q (q (w 0xc14389150002 0xbc2067c9fb01b6 0x104c2e68751057e 0x44e083090706) (w 0x2dec50741058006 0x315c06786b3020a 0x245400089c1126a 0x376a067c0db13f6)) (q (w 0x10439e40db803e 0x1061e28009090a 0x1acc33c8407087d 0x4161e68307034e) (w 0x2f22085c3bb17ad 0x182400141178d4a 0x162001c0db019e 0x186a02cc003003e)))) (q (q (q (w 0x1643c1411d89e6 0x12144c34059819e 0x163c50e83bc825b 0x1c7c2aa8a030a6a) (w 0xe0c093873b0e82 0x33c6928a0f02be 0xc62d805901b6 0x1c540964059803e)) (q (w 0x33c0018c5b00b2 0x139431c4003803e 0x195c242401f89c2 0xaa46c484d480b3) (w 0x15bc5ba810d0a16 0x33e3888469052a 0x36e0048cb913c5 0x15bc2d28d850219))) (q (q (w 0x1c440678469052a 0x33e335833f01b6 0x240678dd70005 0x16602c894b121a) (w 0x2402c8a2d13d9 0xd1c23c820e80b3 0x6c009883e819f 0x23418540db803a)) (q (w 0xf3c0d687470d7a 0xb143a98df30e02 0x49e33181b10d66 0xa096c56f0005) (w 0x17a400141318362 0x4f60d78002826b 0xa0a2c5a70005 0x16a4001414789e2))))) (q (q (q (q (w 0x53e2d280028297 0xa0a9c5c50005 0x170c00141598b82 0x5a62e4800282b7) (w 0xa0bec5c70005 0x17b400141838bd6 0x6be27d80028317 0xa0d8c4fd0005)) (q (w 0x15b400141b78bde 0x7262b480028377 0xa0e5c59f0005 0x16fc00141cd8b42) (w 0x6ae0d5800283bf 0xa0d4c1a90005 0x17f400141b38366 0x7a62f9800283c7))) (q (q (w 0xa106c5f70005 0x17d4001420f8bf2 0xe2fd80028427 0x16b210bc5d70ba5) (w 0x19ac65542198bae 0x3561e180d4843f 0x30211cc4f309e9 0x61403e40c18712)) (q (w 0x6161e389f280fb 0x18202bc41b00ad 0x12b410d40618816 0xde2d180368437) (w 0x149a047c3c9011d 0x10b4006423b8e96 0x20e0ed8082801b 0x1b6208dc2370235)))) (q (q (q (w 0x76e04d857b08e2 0x7a40f181870366 0x140c1de85348487 0x24a2123c4790a16) (w 0x54c084424b8016 0x93e0d786da849b 0x356a129c1af03d1 0x112212bc72f02a6)) (q (w 0x81c720425d88f2 0x122424a849103fa 0x24c096878508d2 0x51c0a781e884c7) (w 0x1d1473d8b1884cb 0x1dec38f868d13ea 0x109c15389e70da2 0x72c06d863f0b1e))) (q (q (w 0x6bc0f480030b22 0x9a60968265057e 0x259c3378c691295 0x1dec1538c970db2) (w 0xc0e580db0d6a 0x4b413281af03d2 0x2c644fa887b10e2 0x17fc00f887d116e)) (q (w 0x9a438e89ed0ca6 0x2dd40e580da84d3 0x6bc234866903d2 0x9a4388812d04ca) (w 0x1c7c12689f484d3 0x22404380810e36 0x93625184a10936 0x9b62bf85870a5d)))))))) (q (q (q (q (q (q (q (w 0x36c0a78ab117b5 0x11a43348b7504da 0x9c61348711025a 0x1cea00fc5ff003d) (w 0x124213ac269049a 0x77c23c858f077a 0x99a14ac1af025a 0x36a128c6d904a2)) (q (w 0x11c4213809b02b6 0x124424b846304a2 0x6bc09682691b32 0x36c0a781e28557) (w 0x120404d826d030e 0x36e096826900c6 0x1c3c01e834d0dd9 0x15fc2c3815b0f82))) (q (q (w 0x36c24c83bd0b12 0x9a40ab847107de 0xaac0d7812d0e2a 0x36c1de8498807b) (w 0x1b6434382fd02b6 0x4b438a8269007a 0x2c6201ec2ab035e 0x5a44b389f5160e)) (q (w 0xc3c34383051372 0x6bc01e84270db2 0x194432c86531296 0x93413889ed04ea) (w 0x1574486403d84d2 0xafc14a89e70e7a 0x93401e897f00b2 0xcbc41f403d84d2)))) (q (q (q (w 0x159448640db8662 0xf601e81578e7a 0x193a00fc653003d 0x143422b83bd084e) (w 0x56e23586ff0a1e 0x11e42c78bc50779 0x1bd432e824d868e 0x92c4ca42698ad6)) (q (w 0x1c6c390897f13ea 0x21c040803d0012 0x128c250849b0112 0xf45db89e2807b) (w 0x430b89b88497 0x42411b803d13c6 0x126c250890d0496 0x128c0408089010e))) (q (q (w 0x9b467f89f484db 0x9b6486803d13c6 0x42417d8b251329 0x22404380810496) (w 0x158c25184a10936 0x278c48680011372 0x426136894b007a 0x1242125c1af0921)) (q (w 0x1522136c4790376 0xf6449442718376 0xaae0d7800284eb 0x9d2157cdbb0211) (w 0x224043849b0942 0xa13ac4a30102 0xeca161c1b10366 0xb0c35d8677044a))))) (q (q (q (q (w 0xe1c48680011372 0xcac39b82af1296 0x1644bf803d13c6 0x2432164c1bb0212) (w 0x265401e89e3125e 0x448642c98592 0xb3e4dc803d13c6 0x383406d827517b1)) (q (w 0xabc4a5838b0d8a 0x21c38e801f1a6e 0x204044849b0942 0x42402c897f0946) (w 0x2c6445c87af059e 0xb240be815313ea 0x279a00fc1090e3a 0xf44f1801f1566))) (q (q (w 0x26a00fc1090e3a 0x55c00f403d8356 0x248a00fc1090e3a 0x7f455b40398072) (w 0x23fc000896080b3 0x21e33588f28103 0x31e2044c6350571 0x103c33c40db8b0e)) (q (w 0x1adc084c441088e 0x9d600e8e1082af 0x19da157c55503c5 0x8a432342c98366) (w 0x3c00c8208859f 0x82600f878e801f 0x1e5216ac01f1075 0x7c41e42d7803e)))) (q (q (q (w 0xbc600f883685cb 0x33aa17ac01f153d 0x7c0d242f9803e 0xa4e00f8292834b) (w 0x203217dc01f0fa5 0x7c0d14303803e 0x66e00f819a8347 0x34ca183c01f0fe1)) (q (w 0x7c76f430b803e 0xc9e00f8ea88647 0x123a05bc01f016d 0x7c2964335803e) (w 0x5ce00f8172867b 0x74a024c01f0091 0x7c02641d3803e 0xfe00f803e809b))) (q (q (w 0x253a00fc01f0081 0x260a020c1fd010a 0x692020c041010a 0x37454083f90146) (w 0x292408185db15be 0x2418d83450ff2 0x3763c482088147 0x32d2081c1451221)) (q (w 0x204c1b981510402 0x229c04c8ded1166 0xe0a0a8c32d07a6 0x1a620d2c719145a) (w 0xb8c31a842f02d2 0xd1c285825c868b 0x4e42d1807a84bb 0x1df203dc21b0036)))))) (q (q (q (q (q (w 0x109c02741398706 0xcac16d870e809f 0xd3e0e68b5c869b 0x1cfa1aac0091299) (w 0xa521b6c6570c62 0xd1c23c8449057e 0xdbe50482958a16 0x349432c82951409)) (q (w 0xdd62ae856506de 0xdfe5008b591a49 0x1cea1cec1451275 0xdfc1ba86570c62) (w 0x13721bac563046e 0xaa45ba814f0396 0x282433483a988d2 0x15742b286571a4a))) (q (q (w 0x27321dcc3750e22 0x9d41e1c50d0396 0x12243048bdb16ea 0x4ac388846904c6) (w 0xfa60a28b5c879b 0xfae3888e6b1021 0x14cc1f7c0f516b9 0x349432883cc87e3)) (q (w 0x155411b83b906de 0xdbe1ba855d0aca 0x229c28881df0a91 0x6bc2c7826d08ca) (w 0x36ec328834708f2 0xdbc50089f91a4a 0x15942b1855d06ea 0x6ac0ed436f8aaa)))) (q (q (q (w 0x8bc1d941db8366 0x358c66e885486eb 0x2f6c11684dd01b6 0x1c4c23f84790b1e) (w 0x2f3c4c68a090656 0x1cf438c80090e3e 0x2dec1b6812b0126 0x2a2c01940db86de)) (q (w 0x76c13681e3092e 0x6bc15f81bb08f2 0x2dec06d8e3c86db 0x70439640db86de) (w 0x1d543458607001e 0x109c7358b750d36 0x36c12f400f8256 0x1d543ab88a68383))) (q (q (w 0x260c2db896a86df 0x36a1dcc3c5078e 0x1d940e043f98eca 0x542200c9bd0383) (w 0x1fa203c14b039a 0x27e203fc7570276 0x19cc17844258aba 0x36cc4a742f1898e)) (q (w 0x1a8c39d86510802 0x10a621686ab0012 0x163c35281df114d 0x6bc4fc86d50cb6) (w 0x2dec72985550aba 0x19443298b59060a 0x10a423389fd0d56 0x3082214c0090e76))))) (q (q (q (q (w 0x2640b2816b026e 0x8fc179842a8893 0x16cc44c8ba30302 0xcb4632807f0892) (w 0xb3a0c0c09907aa 0x2e9430f423f85b6 0x1ffc5198a3b1152 0x1a8445342cf9b6a)) (q (w 0x1a1c36c42f38d36 0x25ac621894e8857 0x1de2239c6350d0e 0x93a240c72f02a6) (w 0x1d44453424f8cde 0x19c43ba8d5b0c86 0xa241c77b0e62 0x1a74453448b8aaa))) (q (q (w 0x4c4221448d8d4a 0x3494500448f879e 0x126e0d88002892b 0x26ac119c7dd0465) (w 0x19dc1568a011332 0x37e468644a18cca 0x12ae0f28bfe8947 0x732256cafb1331)) (q (w 0x266439084bd9bae 0x100418344cb8836 0x10bc67d80a70582 0x2a4441587690862) (w 0x26f447288a3115e 0x4ba268c7450e36 0x1f341cd839702de 0x1674172885d0cea)))) (q (q (q (w 0x22ec26c8b7b0bbe 0xb0417a412f898e 0x4bc3b48cfb0ce6 0x272c218842f014e) (w 0x131c3a2871b11ca 0xbd62ec82e4825f 0x30b43b48b7b0ce6 0x131c09788231522)) (q (w 0x272c2688b550ebe 0x4be3a2871b137a 0x7a21cdc3f3000d 0x15944fc81af03be) (w 0x3ae426ac5550aba 0x13860e6893089bb 0x4e450e8b6302b1 0x1cf2272c75102be))) (q (q (w 0x32c13c44e99bf2 0x226213ccedd162e 0x40a035c06b1582 0xadc26b821902a2) (w 0x4dc03788990402 0x26f449883d10302 0xcb439a840b074a 0x40e2c583d10ea6)) (q (w 0x40c1d586431165 0x162c1e88753065a 0x54635989308207 0x135c44c82010571) (w 0xade1e881811582 0x1cc044c48d0111 0x9dc453826f0136 0xeb42c5818d0756))))))) (q (q (q (q (q (q (w 0xe961e88753065a 0xe9414c82b71261 0x9bc04d8073150e 0xeac13b88a7031a) (w 0x1d4c19683ad0b16 0x4dc498407387a2 0x7be0f782011132 0x4fa039c77300e5)) (q (w 0x32e54680cb0302 0x119c49884070301 0x9e40c68a01042e 0x199c1d2413f8b16) (w 0x40e03981ef0206 0x253c0f7c0db1221 0x4fc4de889d04df 0x162c0c680cb0206))) (q (q (w 0x40e06d894e8197 0x24c209fc38b04dd 0x32c029813f020a 0x6ac0d9809a80a7) (w 0x6360c08930827f 0x2804137cdf916f5 0x64c1d6875304ef 0x63213cc32d07a2)) (q (w 0xd8a14cc2170afe 0x18d436b42b798ca 0x199c15b893086c7 0x1d4c1d88b2b04e6) (w 0x9e419683d10532 0x332410c42b78196 0x1d4c59582a70afe 0x9e414c8073056e)))) (q (q (q (w 0x30b210cc18d0196 0x62c0c642798e36 0x45c0f1418d8432 0x5f445380c5028e) (w 0x15542ae89f903be 0xf4440989110e7a 0x7d438d818d065a 0x32c10c8401129e)) (q (w 0x199a029ca0100a6 0x56459588a70c86 0x864029875300e6 0xcb41e880cb1026) (w 0x224265891080a7 0x60420f83d103ea 0x2faa039c66700de 0x2442044cecf07a2))) (q (q (w 0x31fc09e80c59bae 0x1cc04482011132 0x199c20e80991d9e 0x24c4205841f0836) (w 0x1d4c02981390e3a 0x1bc4035893080e7 0x1d4c0398779150e 0x14e029832d07a2)) (q (w 0x1ae60e8ecf1261 0x1ce2168401129d 0x280403981f500d5 0x1f744fe406b80a6) (w 0x14c500806b0e26 0x370c25e88a680d7 0x2d640fa89310302 0x181c233871b07a2))))) (q (q (q (q (w 0x1ac0298a010b6e 0x1ae0298a011a4a 0x3b74082838b06fd 0x24c403589bd00a6) (w 0xd1c23c8bc480a7 0x135432989f900d7 0x2dec39d85550aba 0x2444246872113fa)) (q (w 0x4e43298afa80e7 0x226246875102b2 0x224065c72109d1 0x1ce4fe80731402) (w 0x2261ee838502ad 0x26f41dd83ed025d 0x26ac14389310112 0x28744fc410580a6))) (q (q (w 0x36ec39d815f0e3e 0x2e4c08941178cb2 0x45c4a780d118ca 0x414500893107ba) (w 0x2664246857113fa 0x37e40a9407380e6 0x1ce351807281a3 0x183c5ac830517c9)) (q (w 0x27f42328a58820b 0x37e41a24105820a 0x20ac500874102be 0x1d7439d88af0e36) (w 0x253c4de83bb1b76 0x44e3a583050612 0x133c08bca5f0569 0x41408986d30db6)))) (q (q (q (w 0x12bc03980531356 0x45c03b8930825f 0x45e257805300e6 0x44c08b84f30dad) (w 0x14c4d5812f0ca2 0x12b2089cd6100e6 0x55403c4117870a 0xae465e8035015a)) (q (w 0xf5c0fa838b113a 0x32c4cc40358612 0x1e649880890262 0x45c06d86510a29) (w 0x1d6c4518a491752 0xf942c889110642 0x1a0c22180671332 0x26ac3a58079088e))) (q (q (w 0x253c18483d700a6 0x1e60398113006a 0x120c38f80d113f1 0x26640af873b0e82) (w 0x16dc19e8a0116b2 0x272c11b8dbb0802 0x1d744518a4911ca 0x1d2c03c89bd0776)) (q (w 0x18f2056c0531356 0x37e412740d182be 0xc14068871d0e7a 0xeec1f684d081a3) (w 0x3445004113937a 0x1d7403982870226 0x1d2c03c89bd0776 0x2b44a780531356)))))) (q (q (q (q (q (w 0x19d42ef82e480e7 0xe6421884c70aee 0x1f5c411875f072e 0x1244038a49115e) (w 0xf9c39d833d0e7a 0x1c84190874b0776 0x41401a8b5880f3 0x1cc34686510b6e)) (q (w 0xafc28a8494806b 0xd4039868d0612 0x23940398079137a 0xd602989ab1396) (w 0xd40fa84e7129d 0xae4632889e80f3 0x141425f821f010e 0x194c4a789fd060a))) (q (q (w 0x1cc3468afb0cae 0x35844cc8079006a 0x108c0b48778806b 0x25c0e38b1c80f3) (w 0x1c1c15886d304b6 0x7d41c383050cde 0xd4039868d00a6 0x14c6dc894e80a7)) (q (w 0x96a029c71d1ac2 0xe1c11482e9060a 0x1d3c453408783ea 0xafc08e80bd0ea2) (w 0x21c1bf809782be 0x1a34029803505b6 0x14e02985b700e6 0xd402980891261)))) (q (q (q (w 0x19dc0d980c0806b 0x1ce0d9844680a7 0x18fa044c3c11461 0x27f2056c66f061e) (w 0xc4404840bd9726 0x1994694843e8123 0xb1401e80028183 0xf60d781530586)) (q (w 0x6ac068c17d0005 0x1a541e38a96820b 0xc0f481970b22 0x44e0d781bb02a6) (w 0xf0449880fb1355 0x1861e5806081f7 0x1aa406584f71331 0x253c17485150292))) (q (q (w 0x32e0af89fd0946 0x1aa40d886650c49 0x45e0af81490db2 0x27e42ae871f144d) (w 0x45e08b8514823b 0x13e466481b3041d 0x356c3bd88a70942 0x45c08e8153143a)) (q (w 0x24444fe896b0196 0x5a2065c15f0706 0x10544a7877b0946 0xf04065857b061e) (w 0xe0c0af80611356 0x2f44fe803512d6 0x2dec1b6842480c3 0x24440308a011ca6))))) (q (q (q (q (w 0x16d40f44061817a 0xcc3558a8b0ece 0x11e4136849704a2 0x6bc2aa855d13f2) (w 0x2d645488e5316f6 0x1d1439d88a30ca2 0x27f438d84671c06 0x32e11b80428067)) (q (w 0x34342ae811313f1 0x32c4a782eb0946 0x26f40198a011222 0x25ac4fe80bd00c2) (w 0x1c7c2724061806a 0x2f6c732869b114e 0x1840958713012e 0x25e06d8383085a))) (q (q (w 0x14ac049847d0c39 0x1d4408040bd82be 0x2f6c05e869b114e 0x2f6030812b0e26) (w 0x253c04b89bd0206 0x27e42c080f8812f 0x2dec2aa855d09aa 0xee45aa88a31522)) (q (w 0x4063a2871b0256 0x26ac5aa8b7909b5 0x8a45c880fb1332 0x26f4568838b0422) (w 0x1a3401a896b0202 0x1c4c0fe84b905e6 0x26f2080c061012e 0x40450080cb017a)))) (q (q (q (w 0x4e204bc097006a 0x25c48840bd82b2 0x37e427084d4812f 0x1841798b7b1222) (w 0xb4c06281ae8203 0x1c4c19f80411cd6 0x19a404b87230eca 0x10044de810100c2)) (q (w 0x1b4c16e8ad68083 0x4144fc40c58c56 0x37e42ae8707035e 0x2dec48889990aaa) (w 0x2e444d5821109b6 0x1a345aa88a31492 0x19ac568830f018a 0x3ec389876503fa))) (q (q (w 0x10401a896b0716 0x1d940f7404180c2 0x15ea020c041129e 0xf2c3418df500fa) (w 0x6b44984061870a 0x1f60208a010182 0x1f603e82ff02a1 0x3063678a4f0005)) (q (w 0x280403e8d290691 0x13cc24b407d8082 0x195c38e8d30818b 0x13a40dd803c81f7) (w 0x10450080fb13f2 0xe2c4a789110e3a 0x229a01ec09700fa 0x294404b407d8296))))))))) (q (q (q (q (q (q (q (q (w 0x253c021891081f7 0x25c01a80fb0cae 0xf44de80411402 0xf609e809a806b) (w 0x6bc0d480d113f1 0x3ae44888df90aba 0x1dbc34380351306 0x1372020c0351306)) (q (w 0x37e412782f3039a 0x244401a89831d72 0x27f2020c9310082 0x244a78041145a) (w 0x1066dd80351306 0xd8a04bc1af03c5 0x19bc12540d182d2 0xaec144830681f7))) (q (q (w 0x2d2c6ae878d014e 0x136452a842f17e6 0xc6c45d88b51056 0x4061f6874b076e) (w 0x10a411f803312d5 0x266408087690d56 0x10041f6894f003e 0x10b400488e51396)) (q (w 0xce3a580351306 0xb44272848d0085 0x253c02f87031222 0xd44c1842d0012) (w 0x123436b40438706 0x6c4621847312d6 0x15140ea84c507ca 0x4060af80351306)))) (q (q (q (w 0x34624680d10905 0x1cec2ae8e6516b1 0x10c11b80091d72 0x272c472801f1332) (w 0xd44c180331402 0x8441468b488207 0x13611b8009009a 0x1d3c082c147114d)) (q (w 0x120c0ac810101a2 0x10c081804d12d6 0x28040af801f1332 0xc6c47289cb0066) (w 0x3ae200fc0351306 0xce01a89831bf2 0x24069401f803e 0x10400f4043876e))) (q (q (w 0x1954242401f9356 0x26aa020c0351306 0xeec498896b1dba 0x37c073404d878e) (w 0xac014834a81a3 0xba4114854a8053 0x8a471884188057 0x4cc3a340d38656)) (q (w 0x246a06fc6c5061a 0x375c1ce40e78522 0x2f3c073891b1402 0x14cc2858a088203) (w 0x3d439e85550aba 0x246c50087151276 0x39e5e780e70202 0x1ae2080c1fd1cd5))))) (q (q (q (q (w 0x39c4e3893b07b2 0x1c545f7808a8207 0x246c08180011402 0x964504410381ce) (w 0xe1c5c9822917a2 0x284c704891b01ce 0x2b72073c10303fa 0x7941b841038cda)) (q (w 0xe2411480548227 0x44e34a811280ab 0x10fa08bc03912ed 0x14e1c4830f00a6) (w 0x46208ec55b1649 0xe2c47e411983fe 0x3b444a7412f920e 0x249a0a8c943123a))) (q (q (w 0x98475040bf817e 0xf320aac90511f6 0x6bc36841578126 0x63604986a30303) (w 0x34020e3c6690061 0x4b404b42198cda 0x9460988145043f 0x6bc1074261823a)) (q (w 0xe4c11180ce8523 0xa6615e83068447 0x34652a80d10669 0x27e2158c50f08ad) (w 0x1c5404542b5810a 0xae60058b5c856f 0xb16328865701c5 0x12c2168c2bf01c5)))) (q (q (q (w 0x1b1461742d389fe 0xb761c4840f0cee 0x143c28584c306f9 0x19da179c70d0dfe) (w 0x4fc22240918122 0x19943b9849a85ff 0xc3635e813f05fe 0x196432b864912e1)) (q (w 0x2a4c07b8844866b 0xd160c88216867b 0x102c4b0811b0721 0x46e0058ed111fe) (w 0x46c3bb80690755 0xcfc772832d0ea6 0x1c6c585814480d3 0x2fe419a8d248237))) (q (q (w 0x3d438a85330a1e 0x1c6c08d8aab0693 0x64410b81448237 0x11e423d8a830692) (w 0x46c4b6856b0a16 0x3d401b806912ea 0xe7a01bc33f1dca 0x3b9407a87150dc6)) (q (w 0x1a601b871d067e 0x25747348ca71279 0x4b42b5896d023a 0x1c5401b80690aaa) (w 0xde19f8ee501ea 0x15ac034c11b12d9 0xe0c5c989708237 0xd2601b811b12ea)))))) (q (q (q (q (q (w 0xe44422840b1581 0x3b940fe81f3040e 0x25d43988349067e 0x46e01b8ed10236) (w 0x6941a3806912e9 0x46c3718971073e 0x3d438a80370e32 0x2a0a01bc33f1dca)) (q (w 0x1a623c847b068a 0xd1c2b585330b46 0x34bc0a789688237 0x36a0d2c3c30552) (w 0x23fc4ad891f0016 0xd1649e808112d6 0x1c54566833d1cd1 0x4b438b433d870e))) (q (q (w 0x1c6c0f58dd7028a 0x3d44ba808b0dc2 0xe1c47f83df0016 0x25ac1a2833d0e2a) (w 0xcf4772895b0102 0x2044b5895b068a 0x40e3028102867b 0x8b41c982bf019d)) (q (w 0xd7c54e86de868b 0x1c5419583870d7e 0xd26285850f0dfe 0x25b201bc0370c51) (w 0x1cf4329855d0c22 0x25c419e80090e76 0xa544b6435f8e22 0x1cec39e86530aba)))) (q (q (q (w 0x3640e843718012 0x142c15485350b22 0x157475c437f88d2 0x25c41bf839d92da) (w 0x1744af812d06e2 0x23fc19e893d06be 0xdc6040896a86bf 0x33bc48f435f86be)) (q (w 0x4dc1f1439f8cd6 0xcfc714805715a6 0xe7c1b987530666 0x25ac4ba87310836) (w 0xcf449e835f0102 0xfaa02bc8ff12c2 0x18140f68e710a1a 0xd7c49e866b00ae))) (q (q (w 0x25d4040896b0e22 0x1cdc0d2405796f6 0x15942ae896d0a16 0xd7c19980570aaa) (w 0x15e040896b11fe 0x15944b5874d0529 0x25c419e855d12da 0x15e47f808100ae)) (q (w 0x4de16582c1085d 0xcf20d2c1af0da9 0x132402bc0571d72 0x15541e642c1867a) (w 0x1cec39e8dbb0ca2 0x25ac11b80091bae 0xb044b880570002 0x25a202bc961067a))))) (q (q (q (q (w 0x15c47f42c18436 0x172c585896c80af 0x243a8877902b2 0xb2e02b87310822) (w 0x1bcc388807112e1 0x1e02038c0570822 0x132449e433d8e9e 0x1d3430a870300be)) (q (w 0x2c5410d405f80ae 0x247a1afc0090e06 0xc32093c057024e 0x2af41c4837f1436) (w 0x36ec39e893d0aaa 0x75456d812712be 0x10b402f897106be 0x25a403884110012))) (q (q (w 0x25ac1658057067a 0x15602a893c80bf 0x1594038c48112d9 0x3c16041278aba) (w 0xb0638880930256 0x50c46c807b1089 0x5fc37e86fb1292 0x62459086c319de)) (q (w 0x10b455e83890cd6 0x1ee388833300ae 0x50e02f8d2512e9 0x15c32c865300a9) (w 0x24f432b82c080ab 0x25c41998e5d00f6 0x15619f891f00aa 0x1ee49e80db11fd)))) (q (q (q (w 0x15c02a83cf123d 0x394c11282fe80ab 0x2af41c488ff04b6 0x73c03d8057085a) (w 0x1e344578a850a52 0x50c328805512be 0x15602f897512d6 0x1a6285856b00d1)) (q (w 0x93a0a1c05f00f5 0x2af447f868d1ca6 0x1540a18057085a 0xb7202ac05f12ea) (w 0x15c048822905d2 0x15602f805500f6 0x1544ad84eb123d 0x15a02ac05712d6))) (q (q (w 0x3afc49e405f9a86 0x3c4422885f045a 0x1c4c1bd8971123e 0x17c68d83590de2) (w 0x256a03dc0570656 0xb3435940919d72 0x15ea0a1c43f0882 0x2e421f417f8356)) (q (w 0x1ec04840b986fa 0x17e02f809080f7 0x346c1ac86f11c1d 0x1ec02f8091066e) (w 0x1044659405f80ae 0x17e02b805f00f7 0x210a0c4cc7500a9 0x5fc21f422d9d72))))))) (q (q (q (q (q (q (w 0xb0602b817f8882 0x1ee0c4807b00ad 0x25b438f81890e79 0x15c11682c08597) (w 0x25c2116c07b0312 0x15449e81ff0a8e 0x62402f81c3108a 0x1c7403d873704fe)) (q (w 0x15638e81890252 0x8b4195805d12b5 0xafc169412991fe 0xdec1be822f1d6e) (w 0x23fc02a84790252 0x1cdc13f81c3108a 0xb2c03d818900be 0x17e2bd844280ab))) (q (q (w 0x62402a83850121 0x195c49e405580ae 0x1944319861d00b2 0x327202bc9710e26) (w 0xc94311405980aa 0x2460e5896880f7 0x25746428261123d 0x1be46ba412980aa)) (q (w 0x70e1978e6e8313 0x1544ae85551649 0xde01b895a83ff 0x25745fc833515f5) (w 0x25ac4ad80f500aa 0x98650d873c845b 0x642878717028a 0x1544ae8721045a)))) (q (q (q (w 0x664b5895b0e2a 0x46c1238bc50a65 0x142c14a8479068e 0x3d438a82bf0032) (w 0x1c84516895b12d6 0x1b8c4b8805512ba 0x25ac4ad871501ea 0x154085895c8033)) (q (w 0x46e00084668217 0x6bc4b681530005 0xf9c02188fe845b 0x8b2021c05512ba) (w 0x1642ab89750aaa 0x1c844b580851636 0xe5414b8431032e 0x8b602a895d07ce))) (q (q (w 0x194c298815b0a65 0x1cec07a81450ca2 0x23fc6eb812d123e 0x256c11687150e42) (w 0x25743e8893d0086 0x8414c424780aa 0x22bc524804906d2 0x8ec3ae816f1146)) (q (w 0x1d2c1f383210e42 0x11a402b4021814e 0x25c457d80210d1a 0x10c4ad822d048e) (w 0x232408582970862 0x1544ae83e7072a 0x15dc26382fa8043 0x1d743af8177018e))))) (q (q (q (q (w 0xa943a583bb0732 0x29241b5882514aa 0x1c841f383211046 0x25744b180210087) (w 0x4b41e1402180aa 0x15e2b288fe8093 0x36ec49e40c780b2 0xdc154839c8217)) (q (w 0x844af891f028a 0x2044b588ff018e 0x7242994081885a 0x2440f4416f8a16) (w 0x6bc0a9825704ca 0xdc4af40918ad6 0xdc401bc91f0042 0x25b20bbc42d190a))) (q (q (w 0x25ac4b4855704ae 0x78c0a281cd0296 0x199c063813d0362 0x155448f802112be) (w 0x155c038422d80b2 0x844af875300b2 0x2444b54021845a 0x157447f40218042)) (q (w 0x31c02c802112da 0x25d4042896a8043 0xd1c55d40718042 0x14f44b640918a16) (w 0x2a4404888dd185a 0x12141ab86531492 0x1d1403880370632 0x5dc010897507e6)))) (q (q (q (w 0x2044b880590aaa 0x8602a895d0e42 0x76c05780ad043d 0xc3c0d7812d049e) (w 0x19443298659127a 0xde307802112c2 0x1544ae811d1a4a 0x1ac6fd80f880e3)) (q (w 0x1a42b5847b0446 0x196401b8347127a 0x142c69286510ca6 0xd5c548807112da) (w 0x1544ae83190e42 0x92a038c7450eca 0x19440868469025a 0x73c34680aa8103))) (q (q (w 0x2460958489166a 0x1a844b48e530091 0x23fc234871116ea 0x2ae03889710ca2) (w 0x23fc055805d049d 0x24432b893d157a 0x257418c80210ca2 0x3494038897100aa)) (q (w 0x155410c810a80e3 0x23fa048c48900b2 0x334055c40b024e 0x3640e88a3912be) (w 0x844b087210122 0x1c44ba805512ba 0x1212048c46900b2 0x16444e687090aa2)))))) (q (q (q (q (q (w 0x24602c85550122 0x156c0df808105a1 0x25b4384850f108a 0x30d415489cd0076) (w 0x2ac4af40818aaa 0x1cec040859115ce 0xd0c51980cd1152 0x1c842348091039e)) (q (w 0x257418c802112c2 0x164038897500aa 0x1cec02b803680e3 0x1c8402c807112e2) (w 0x14d201bc05512ba 0x15e38a846b01ee 0x29da038c70d0386 0x256c03885190032))) (q (q (w 0x1c60ff891f0033 0x844b08843006e 0x1c8406b4037806e 0x16663a80588103) (w 0xde01b809192d6 0xce419d87fd1089 0x9f442240ab8df2 0x25a43aa87b30756)) (q (w 0xed472e87fd047a 0x2be28580ab006e 0xcfc0558de712bd 0x2ae01b83b50032) (w 0x394c0d8814503c5 0x102c1568975035a 0x6419f8de712be 0x247c010896111fe)))) (q (q (q (w 0x232063c037076a 0x123c359821705b2 0xe3c2a680df0886 0x1bc40a1813314f6) (w 0x397405783ab075a 0x257c28580ab018e 0x258400c833f1bce 0xed448f80550042)) (q (w 0x8f44b44021806e 0x8437987570eaa 0x6419f8de712be 0x24401b83b5123e) (w 0x4a44ad401983fe 0x25b402c896b006e 0xed403840198032 0xcfc02c896b006e))) (q (q (w 0x3afc49f40198032 0xde0f681028043 0x241a02ac0091615 0x6a401e405981b6) (w 0x1c634a8088807b 0x2260d782bf04d9 0x2402046c3090031 0x2ae4c180918002)) (q (w 0x5141548a2d1311 0x2a0c31b89210e3a 0x15942aa872f02a6 0x158c4c1855d130a) (w 0x1cec3298294815f 0x5141548989018f 0x26142b189831242 0x263438d85650aba))))) (q (q (q (q (w 0x33648080af815e 0x94a06bc7210e7a 0x7e400c40df82a6 0x244c00089f881f3) (w 0x11e40af82668217 0x49e328828d140a 0x4a610a821108fd 0x11520a1c001122d)) (q (w 0x5de00e80130036 0xf320e1c1f10031 0x166418141ed825a 0xefc573878d0d62) (w 0x292418c874507fa 0x28cc45487f9054a 0x49c06d41f18b26 0x49e10a82110cb2))) (q (q (w 0x4a609381291225 0x49c0948659122d 0x49c2ab8b24824f 0x8dc08e81ed03de) (w 0x84432880e3024e 0x245a071c2150256 0x49c32c8b250aba 0x46c5ac40e381c6)) (q (w 0x4a61288b5c824f 0x7be07980ed10b5 0x22045458c7b0189 0xde41fd8981077a) (w 0x18dc2b585cb0a06 0x1c841bb897704ba 0x263439e871d0e3e 0x2ac3a0865116f6)))) (q (q (q (w 0x31635180188157 0x15540868a1b01f5 0x7e63ee820a81f7 0x35520ffc4690c65) (w 0x20042868da10206 0x7f408081ff0d42 0x40633587110aaa 0x3674234868d08ed)) (q (w 0x182c3fc88a316aa 0x40448084850632 0x1c443a2820b0aaa 0x7e448b866b04be) (w 0x3642c88ad88203 0x11dc29a8d85039e 0x1c442aa80fb0c66 0x168c47d41038cd6))) (q (q (w 0x40c35081ff9002 0x36143358b751202 0x11a407d87110aaa 0x245c04f820b04be) (w 0x2b32081c74503f2 0x40c6aa83870742 0x3ec28587370a6a 0x27c080890308d2)) (q (w 0x10b40fc89170e22 0x82c2aa825f0eca 0x3ee6dc88fc813f 0x2dec105871b013e) (w 0xc440d886d4813f 0x245c32c88fc8203 0x246c38e852b03ae 0x244c38e84790e36)))))))) (q (q (q (q (q (q (w 0x24c5d741038e3e 0x80c00c41d7840e 0x240400588fa83f3 0x80e38d891b0012) (w 0x4e2103c2bf0b2d 0x40c3a0420b82a6 0x244c381820b1bf2 0x1c7438d891b0e3e)) (q (w 0x54c3bd41038406 0x86632180188407 0x1c7c4898103040d 0x1c7438d891b02be) (w 0x12640dd810c8207 0x2024451803e821b 0xfe3908815054a 0xe5c6ae82bb060d))) (q (q (w 0x10c45eb80a7007e 0xf9c1dd874b0086 0xafc0ed403f8642 0x19dc21f4043835e) (w 0x8b604f89068447 0x260a098c13116b9 0x19a436d423b806a 0x20cc223423d835e)) (q (w 0xa2c1448244848f 0x29543cd83970ec2 0x2ea4403880b0fae 0xf043a58321042a) (w 0x92e1ee8018848b 0x62128c3d50031 0x7d400c425f87b6 0x99e182801883eb)))) (q (q (q (w 0x62102c2050031 0x7dc00c42018402 0x9b6352801883ef 0xa0a13ec69d0031) (w 0x1a9c00c427f850e 0x1de03b80188507 0x62144c3010031 0x1d400c427384e6)) (q (w 0xa2e14d801880eb 0x62037c06f0031 0x2ecc00c428d8812 0xa663448018852f) (w 0x6214dc6350031 0x19e400c42a58f6e 0xb061438d688577 0x62142c2850031))) (q (q (w 0x26400c42cb913a 0xb361438c848133 0x62159c2b30031 0x100c00c421d843a) (w 0xb4e747801885a3 0x6216cce450031 0xa0400c415d82ba 0x12e143804a8503)) (q (w 0x62120c2870481 0x148400c40b38166 0xbee304801885bb 0x6217fc5b70031) (w 0x181c00c400d801a 0xc0e32280188603 0x9d2182c5e70031 0x42400c4275850e))))) (q (q (q (q (w 0xc2639a80188213 0x62065c2870195 0x21c00c418d831a 0xc362d98018810f) (w 0x62188c4490031 0xa1c6f3432586c6 0x662c68018850f 0xcd626984d70a5d)) (q (w 0x270a03fc07f0619 0x80415841438286 0xac61b988948403 0xd82186c01b0026) (w 0x27f2100c2810402 0x448141438286 0x21a140c9911332 0x7418640878ca6))) (q (q (w 0x2ee1e380ba861b 0xcde15681b3089d 0xc64253880508b1 0x3974186433d885a) (w 0xea214cc29904a2 0x1d34509435f8e22 0x28042ae8a09052a 0xd7a1b1c5650ac6)) (q (w 0x282450083630cd2 0x3ae42b2855d0ac6 0xd8e06d895886bf 0xd8a1b8c3c70a85) (w 0x39e1af898d01ce 0x141a1afc6f91671 0x1cc403c4363878e 0xdde133824e80f3)))) (q (q (q (w 0x35521bcc50b0ee1 0x3be07780f706e6 0x6638a8019060a 0x822182c0c50a2d) (w 0x74a0d1c1a30176 0x15cc17841d38332 0x2d543a2876904f2 0xb9626082e48413)) (q (w 0x126a178c33702fd 0x194c0af41c98392 0x39e073891a866f 0x39a12fc25f16b9) (w 0x157447e40bd817a 0x155424382a086e7 0xa8607f86530ca2 0xa821bec1af0975))) (q (q (w 0x1ba41b4836b0422 0x29543ae873b0e7a 0x1c8441188251492 0x24fa150c3c70d2a) (w 0x39c11980b702a2 0xb8c000837d0722 0x251c1508d8d11fa 0x2504329842d118a)) (q (w 0x9ac4a140b7878e 0xf941f983e701ce 0x2de3298941016e 0xa544a883730e79) (w 0x194c307871b024e 0x138c26b82ae824f 0xf9412a820313de 0xf1c2198d8d032e)))))) (q (q (q (q (q (w 0xb8c03888af1056 0xcdc30d837d1286 0xb6c09380e7004a 0x183c32981af016e) (w 0x2de419894480e3 0x2de05b800111f9 0x14cc0a28dd711f9 0x25043908b250aaa)) (q (w 0x2d7407a87150016 0x2e05b894f0a16 0x5143af85dd14b5 0x2dec2aa85330b22) (w 0x1c6c1f68e570ed6 0xed4285800b01ce 0x2dc4a780f50e2a 0xf644a28cf30e96))) (q (q (w 0x49e271800b96ba 0x30d44aa80710e75 0x49c2aa855b028a 0x251400589510e3e) (w 0x2d7477383d901ea 0x3682005c0b7129e 0x71a05bc50b0ad6 0xae44a740f58f0a)) (q (w 0x23f421680010722 0x5461f08940824f 0x23f40938945070a 0x1fe169807e824f) (w 0x49c0e3cb7b01cd 0xb62093c8fd0aca 0x2fc4a241f783ee 0x8ce06b89768407)))) (q (q (q (w 0x25ea12ac283114d 0x2acc4de426b97c2 0x28a40684283937e 0xf94011863e81a3) (w 0x65c219843105c6 0x94c0d786510006 0x157c0a9873b104a 0x1cf462480d10aaa)) (q (w 0x39c00488bd1212 0x8e1668519010a 0x26f2020c041129d 0xf45ae40d1803e) (w 0x2514000894e8543 0xae62ae8eba855f 0x2552166c30f049d 0x27f2169c6530cae))) (q (q (w 0x2d7216cc9c30236 0x4f45ae41a98352 0x2624066802086d7 0xdce2b184248043) (w 0x11c4117827f05c1 0x4f40f1422f8c1a 0x108c3bd413d8362 0x142c02b427f82d2)) (q (w 0x2d72170c99b111e 0x53c5c54395879e 0x3cc5ae43978e22 0xe661e2839a81e7) (w 0x10021cec3cb05e1 0x4ac2c28add010a 0x266c4cf834708f2 0x195c2168651046e))))) (q (q (w 0x137a1cfc0e70cb2 0x194411b81c108f2 0x2d721d0c0e70cae 0x1a442d806b1cc2) (w 0x15ac1a2829507f6 0x196421683a105b2 0x1a6073865705b6 0x2f6c2868b750f45)) (q (w 0x2d721a2c4690dee 0x2dec50c83a18b46 0x2dd435087a30092 0x11a459a83450e22) (w 0x1a4502812b056a 0x39c32c86570ca2 0xd3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,999917878492004448),(2,56631627259949),(3,26900997842411247316148249),(4,974901),(5,103915996905512),(6,869282694717415468),(7,604185772123488610947104571494),(9,128657491853445),(10,11363649242107861999621),(11,869299194304995488),(12,64382199792007019057651756),(13,128657491853459),(14,128657491853475),(15,116560715481153),(16,1026919682362105908),(17,7083932566010479353880),(18,1148553157460549734),(20,1387146622408237061),(21,1108014713231712358),(22,129659803073003585993244677),(23,7969961829223346905190),(24,8560320693277451403432),(25,14227873876),(26,14228562004),(27,125908376952995),(28,106115087376438),(30,95668317429856),(31,19949674366113581162102790),(32,954855486892318804),(33,106113677443168),(34,114861087413600143408472100),(35,212945636025510547506212257796),(36,125908779966560),(37,9408659225637147746329),(38,8449563648391417176125),(39,1058473471150522470),(40,463926290647785517),(41,869298094457823328),(42,6510272565),(43,972894631594729605),(44,139650862153769),(45,106115154387046),(46,6509994009),(47,869299194304921758),(48,106115422937269),(50,92368641532036),(51,990908478737612841),(52,9371770205906393374761),(53,995415928669397094),(54,8052879214241725160806627458301958),(55,86321394720812),(56,50778758694986247628496936),(57,7121289990348714680416),(58,86321126219820),(59,112710479093804),(60,1148555356215173216),(61,11437512780695071793171),(62,70730314890237663878316116),(63,527419283148977895300878458924),(64,463917494554664985),(65,31435797966647402495844393),(66,116556756066369),(67,6752323575426029756460),(68,118210654158944),(69,9002835366219215044756),(70,12953460780),(71,572012682577092653),(72,98961751285812),(73,15638241382),(74,1144045712696524903),(75,120960775880800),(76,102815277228076),(77,11678236816),(79,8523358232),(81,14457078617451731602601359737585041414),(84,11474167581911940481069),(85,98961952612404),(86,8154442784059604607145),(87,98962019614745),(88,572013784303312941),(89,1067479020399124524),(91,125908511531156),(92,609124837009813027014976094375),(93,983017480915965245561875144710),(94,1126020311822418016),(95,105559626350633),(96,72241508873567923124109408),(98,15906676780),(99,968391025792688224),(100,129757741752422),(101,9408794333625968861209),(102,12080324660),(103,1044959372793659494),(104,116561118969940),(105,74355727132377068313051238),(106,11363649248705267540013),(107,12080046132),(109,17045987353),(110,163421989087109479419942584324),(111,1148538865755807840),(113,57728051781671),(115,2080894),(116,207993875130454222513822023684),(119,959366237305086017),(121,14295408773),(122,8449581680388623106150),(124,125905424130092),(125,92366896422936),(126,954862087452139652),(128,8781713156152497414240),(129,12281896984),(130,8634058127777096007764),(131,15237542083521692524599),(132,7121289990349184565292),(133,117661971955777),(134,70125372279507242420330592),(136,100066162565266),(137,468429890610700333),(138,121501739647029),(139,106115086336052),(140,1099004218327769221),(141,1026937271796539457),(142,6510272567),(146,8523538457),(147,833265448140939304),(148,14295769184),(149,15369789542),(150,14564368480),(151,833265441161150488),(152,12953329760),(154,122610379333728),(155,1441212908016468015),(156,140204511576166),(158,990910675814588512),(159,106114550341728),(161,125358554218596),(162,121510330343520),(163,14027432032),(164,130857454641328),(165,121509793472608),(167,121510330736736),(168,819747497668050969),(169,140202699579488),(170,959348638138859544),(171,8449581680387750150240),(172,140202699612256),(173,8560248632933560426598),(174,604172774547402602715880259628),(175,17114718310),(177,5838921753),(180,140202699120736),(182,963859390498111615),(183,9003002018100078084192),(185,71946574880161486195829882326192758808),(186,8523538517),(187,128657491853511),(188,4501473983875741229097),(189,9076870068534930620518),(190,122609976205408),(191,869299194305118304),(192,130857723297888),(193,122610379268192),(194,11806353092075116109849),(196,990910679572963476),(197,122610378874976),(198,1071982612241449004),(205,517282368807274444832554790810963528753158),(208,454914143456477229),(209,419243828121345588043434122485662302208006),(210,1071986469256953952),(212,10805829728),(213,106113677910112),(215,1712224),(216,14026940512),(217,106113677795424),(218,549494683903303721),(219,122609573568608),(221,14564384864),(222,9003042532902391062676),(224,116556755902505),(225,125905155678252),(227,2080856),(228,8191322759755652538464),(229,121510733455456),(230,121510732996704),(232,50581494734868),(233,419238843496049273235390389540412283027462),(234,140204511314022),(235,9003042556541890764902),(237,8560226105037402456160),(239,122610245099616),(241,990910679237263456),(244,999920078052524128),(246,8560320691625163276384),(247,8412674653403164614756),(248,765085331252224995716797751349),(250,99517145063468),(251,56826413392393991502209068),(252,125906229436460),(255,1053963823135424536),(256,604179122256532828507451064364),(257,105564391350336),(258,125905155432492),(259,130857052069990),(260,63478344428851557545850794264207261740),(261,1148555358362189920),(262,999920078052130912),(263,999920077515260000),(265,8191345279406278180960),(267,1144036915529629793),(268,130855642210348),(269,73753109117679898526916813),(270,70124486700667224745820204),(271,120960574554208),(273,7121289990349184696464),(275,761200156850913382),(276,100616656707686),(277,9076870068534930358374),(278,12885942296),(279,38884259782837407471264726673250893869),(280,819752450236145826),(281,12215287860),(282,604184865318240770800217137285),(284,15973785805),(285,14227767348),(286,129757741449312),(287,1071982617677865062),(288,105565599014957),(289,70125815077932806009831520),(290,257522661405694339059005366313),(291,869295895300407456),(293,103915996815404),(294,8154433776310929629286),(295,129754184622176),(296,103916399468588),(297,122060556402784),(298,71637488919837450334535724),(299,140203504885856),(300,712729),(302,122060220833894),(303,12953559084),(304,14362263649),(305,1031441424803741792),(306,999917878827917408),(307,11879653420),(308,8375790200495231377510),(309,995412078767800384),(310,15906480172),(311,14228119649),(312,9076798001593970114656),(313,102815814148140),(314,70730204146705235390537773),(315,139652204601428),(316,210015244501054),(317,7748464846418852977324119278141534),(318,15906725932),(319,1148548759145406560),(320,116561118937142),(321,963886881375699008),(322,465521676315952694070445441068),(323,98960140623917),(324,106114751733804),(325,103915728494636),(326,9224214310600945303596),(327,1441187618577834029),(328,122060555944032),(329,14610105065593773359110),(330,118211795009632),(331,71334187369106840199864364),(332,505136966904773387210893828140),(333,11879563308),(334,954865381221572661),(335,105565599014965),(336,11678261344),(337,8560284665580145352849),(338,71333523232270393587933228),(339,12819243169),(340,125908847091925),(341,122060287508576),(342,106115691405456),(343,954868685393428505),(344,89070240825409),(345,9003069581441411350572),(346,963886877013360705),(347,7859137233649222844564),(348,57180443549721),(349,106114751643692),(351,1908838),(352,128654337433645),(353,999917877485248608),(354,1148542160934346793),(355,130307497607301),(356,869299743725199456),(357,869294245227429932),(358,129755325472864),(359,32644723678175640747941924),(360,9002857885317668872236),(361,125355600715879),(362,1783483732595408962),(363,1841997538375368710),(364,1026937276158959716),(365,16577388646),(366,66498779238544706290884652),(368,534854478986608841193046065206),(370,32040076413534074370039874),(372,15637749862),(376,869298094726381664),(377,7859263339387598332065),(378,262472003748216236331858755650),(379,32644797613770723155132457),(380,14610393299268996825094),(381,125908376404012),(383,125906228920364),(384,129205166456876),(385,9408902456309097218092),(386,1099004214166470700),(387,14811038588914364519153670),(388,75565907353110007013204012),(389,14610114065644726198278),(390,128657491853377),(392,4462655056206437819338353069948972),(394,128108473950310),(399,1387141674135920659),(401,940872816793842005702246629421),(402,1071986467646193708),(403,1837528577391214637),(404,108864805871761),(410,9003078579843499704525),(411,140203772420197),(414,106115086327859),(419,16577650790),(420,9224331419586164859049),(422,75566866754951270469378150),(423,14832853088),(425,12215287896),(426,57180309331993),(427,15200689129418710753330),(428,846777897163456660),(431,1103486374928408730),(433,15385052987364712226857),(435,1396149973036613654),(437,10805715040),(438,8412683688092625584224),(439,1130520068394278996),(440,1441187617906696224),(441,117661971980313),(442,74356059205296692793827430),(443,129753714262060),(444,118211795402854),(446,140199544537184),(447,73752924578173869938401333),(448,11437512780695071825939),(449,17114783846),(457,15235047526),(458,12953559227),(459,8449581680390569566304),(460,4685873850826881409049),(461,38386678585976561416445977),(462,869297544769216608),(463,76773504633297027107045417),(464,14832853205),(465,9002857887516893552788),(467,4685959419219801382953),(471,855787295844155546),(473,9076667383459068944550),(478,128657491927237),(496,6510010393),(500,14832803936),(503,14295670933),(504,9003002018649834406069),(508,8523161625),(511,36876037982439517922369577),(523,122608030015634),(531,16040943718),(533,1071984268623028382),(549,1603406818917769252),(550,140203773485158),(552,9224227824150620053674),(553,108312768168068),(554,109412279795844),(555,116009349562500),(556,103366307348534),(558,6913040472),(559,25390246427773483714920452),(560,5704687641),(563,1026937271796375576),(568,16040452198),(570,6912909337),(572,14430036070),(575,125908511146086),(578,852021),(580,125908376911974),(581,999913477223743577),(596,130855843791017),(597,1387164214258737197),(601,64878501732389),(602,120407396073604),(603,129203489095812),(604,9003074083387744747622),(612,6778429481),(614,8449568161893159420006),(629,959372835784401053),(631,1777791),(644,14647120165776485146642),(651,1099008066819752038),(657,1099008066820087910),(658,176478864769084),(664,990910679573102740),(677,1108014716520022118),(684,9408965512751194816656),(688,4501491978483175751712),(701,12953460894),(706,609136625364764877852272533606),(711,15772344422),(714,8449577159745693040742),(715,1071984269831364710),(728,40878466949022954550415721220490584117),(732,9076667381809868628134),(733,12913153249393756520478),(734,4990076942527409508389027770302646),(746,1144036915530088606),(752,1031430429822328876),(753,1071974920156921958),(754,63475342877371967802991994564554702950),(760,14362787959),(769,1069650319314744444029474684988),(782,9003074085041038983270),(787,1711437684637442101),(795,896315288739037236),(799,8560284665580145475760),(805,1031433178601300070),(806,7010587006259187490918),(813,8781695136259584483430),(827,106115691372688),(833,869298094457921696),(834,75566940622974765004636292),(835,11879653534),(854,14093884496543895527471),(855,1648378493627318318),(881,73752924578172768750051476),(883,828758000290529438),(887,14056968488198980911154),(915,117659958960231),(916,819747499144962088),(917,117659958960152),(918,108312969625746),(921,75566866754954021261688934),(951,1777717),(952,968391031967105126),(957,140203706269886),(966,208914457518133),(969,15089733908562725355524),(974,15052948535398095282194),(976,3547417),(977,1053962173935091798),(992,9003002020299303198868),(1000,6778445865),(1014,1058449279075770522),(1019,1053967671761666148),(1024,128657491853336),(1028,3449143),(1031,3547447),(1045,3547457),(1049,12953559221),(1069,1026909785281298532),(1081,3449189),(1098,89070240825368),(1099,15237560108916392214578),(1100,954852191243370580),(1107,1053962173800874068),(1133,1396149973036736550),(1134,1396149973036736534),(1159,8523653161),(1175,5704704025),(1190,64878166056985),(1214,62870636635070970534658181),(1216,1053962173263806516),(1245,1053962173263904832),(1266,852055),(1271,1067481769849749549),(1293,14362091609),(1300,3416373),(1301,57180443566105),(1302,7919689829),(1305,3449141),(1308,1387141674270367764),(1309,3481957),(1310,1607818055877279780),(1316,3383607),(1318,75566940623001157109244051),(1319,14563590248),(1322,3416445),(1328,169328750534676),(1336,1387164214124494893),(1346,3547445),(1352,3383679),(1353,959370087072440467),(1355,3984911086825136062496),(1362,1071984268623225001),(1365,1777782),(1369,7919558741),(1372,4685765761137155350569),(1374,97318120980524),(1380,1031427681110368419),(1382,9002857885867424686243),(1390,1044961022799683748),(1395,208913383776309),(1396,1711437684167639085),(1412,720983),(1415,1022438076189417620),(1421,7919640661),(1426,720951),(1430,963859390498111577),(1434,1062977070778040533),(1437,8523620437),(1438,9113493306615820222627),(1450,208915732987964),(1451,101166412513425),(1452,1026937274548166740),(1453,1387144423317872676),(1454,156),(1456,130857454403729),(1460,9003002018649834406093),(1466,1099007517265797316),(1469,1040472),(1470,11806488200064943972400),(1473,843864),(1475,8560320698775009304709),(1481,843877),(1485,11363577188362316185625),(1492,11437445230550093021225),(1494,1387141124380270633),(1499,712789),(1504,1130533264211386532),(1507,4259615216634865379300079022350520556188090398),(1509,32644797613767974040444964),(1512,968375087236694163),(1516,8449478083853298319529),(1517,134155788370125),(1518,6980042839),(1521,64878099079256),(1528,6980034645),(1535,1387138925357015076),(1536,1441187619047579689),(1545,1098999269787607188),(1546,1387144423317872660),(1551,1067482319874031792),(1554,7121289988698977632404),(1558,1720444884563509310),(1567,4685887358876850208804),(1569,2398355981899552628777),(1570,7932955736791659724959),(1572,14362026069),(1574,869299193969451168),(1580,208913384013884),(1582,99517815881782),(1585,6980116565),(1588,1603338098971090985),(1589,12214534168),(1590,105565330800704),(1591,92369782382724),(1603,6510256183),(1604,963875881293094976),(1606,32644834507276463230066724),(1609,55531243233321),(1610,208915732856892),(1613,58337607591931672511447200),(1628,7919542297),(1651,74356833941526190629372053),(1658,1053962173263708200),(1662,92366896406552),(1663,8523522073),(1669,73751559392992931148497044),(1670,6778716201),(1677,9002880406064719110308),(1682,1040488),(1688,64878166073369),(1697,106115557138476),(1706,959366237305085976),(1714,12214665240),(1717,1062970472097415308),(1721,8449478083853298245780),(1724,14094388902452215595102),(1730,9003002018649968648388),(1734,1441187619047604269),(1739,1950140556294660132),(1744,1031443076219551892),(1749,117661972045908),(1750,117659019255848),(1754,1387141674270367780),(1757,843817),(1766,107598382910851808959569961),(1767,1031443076219535558),(1771,7919640601),(1772,208914390753340),(1776,207993875831552096154192756740),(1777,1031423831544315944),(1783,7084364974254185283648),(1788,14227873881),(1797,1044949476518174896),(1816,9076626847213796245663),(1830,9371972910221762240575),(1833,8523620377),(1839,815244452360765464),(1842,9408870918461617520724),(1852,55531847098393),(1867,70124486763723117422739619),(1883,968374536876777616),(1884,720949),(1885,6980042805),(1887,56631627546665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2459456 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd417d868d074d 0x194450282b50256 0x27a15ac6590cae 0x161424443458002) (w 0x194411b81c108f2 0x1a41cf82b5068e 0x70607386570256 0xd9c40488b704f1)) (q (w 0x1dc412e80ff0b6a 0xad40e082d90a16 0x1a41cf80e307e6 0x39c32c8657085a) (w 0x39c06d809e80d3 0x3fe2c1853681c7 0x35aa0e0c0db122d 0x189a03bc5ab00ee))) (q (q (w 0x19640e042b594aa 0xd9e2758b5c8383 0x5d601a817501cd 0x78c032806b0545) (w 0x10c23c81bb092e 0x36c4894065835e 0x4ac0eb806502ea 0x195c32882370e26)) (q (w 0xd3c10741758382 0xa8e59d80e683af 0x5d419f8b3b0475 0x47431b417581ce) (w 0xa8c13b439f92ee 0x10c27781e284ef 0x73403e42a3835e 0x6bc0278b5d0546)))) (q (q (q (w 0x78c2aa81c680fb 0x38c08a8043035e 0x195c0e0827700fa 0x2402021c65101ce) (w 0x10e0ba804301b6 0x1f64de858f1911 0x84a06dc71b0505 0x11b463789bb03be)) (q (w 0x6ec044849708ca 0x9ac03e80db08f2 0x1f638d8237035e 0x10e071804300b1) (w 0x7cc1a68d5501fd 0x200428689011206 0x1c440958bdb16ea 0x1666eb848908d2))) (q (q (w 0xe7c4c283470b09 0x1c6c02c8365023a 0x368202cc4890256 0x1d742aa88af1b2e) (w 0x143402c83c916f6 0x12240e7874504ea 0x2f6c17d8b350d1a 0x1c442348b750256)) (q (w 0x16427780f480b3 0x39c32b81c10086 0x10c0f682370ca2 0x8dc32886570382) (w 0x16623180768087 0x1de30281f315b9 0xe1434182c902fd 0x36e0b58b5c8113))))) (q (q (q (q (w 0x1c5429981890401 0x27f4230891681c7 0x266423c864a81eb 0x39a07fc94f13f2) (w 0x944188416b82a6 0x31c4e741759356 0x12ca063c0091396 0x37c07341898012)) (q (w 0x194c5ae8d25028a 0x10b44a882af052a 0x37e75c855d0aaa 0x48a0e0c1370d5d) (w 0x117c023861f0682 0xb2023c319063a 0x11c0f380e10052 0x10cc05280a1005b))) (q (q (w 0xfd41fb82f90616 0x127425281c10ed2 0x223418f80090002 0x1abc24f802c808f) (w 0x16ec05280a10ece 0xdf407383f705f2 0x2a44439873d0aca 0x1d7445188a9115a)) (q (w 0x2e4c00480010dd2 0xc7c3d0888d10c6 0x10cc1718431150a 0xb61e2882b0616) (w 0x243a2889706ad 0x296377875c8143 0x39c052874303a9 0x7643c9879d0142)))) (q (q (q (w 0x40168343002a 0x2a1418f8b930012 0x20ac185843107ca 0x184c39d4015878a) (w 0xb600486eb0686 0x296472829511d1 0x99c343827f0095 0x282070c33706fa)) (q (w 0xfd400a8579008e 0x2e4c00487690ece 0x20ac4518a91115a 0x1b445488730f42) (w 0x22bc542802d063e 0x52023c3c50eba 0x11c09b86af094a 0xb4070888d01ce))) (q (q (w 0x2a1406f831f00da 0x1cec45786591056 0x2941e280090eba 0x45c98eb90aba) (w 0x106c003899a802b 0x82c0ea89ad07ca 0x1d0c3a2874b01ce 0xf1475c855d002a)) (q (w 0x292003c05d1726 0x52c0ba4015945a 0x11c4186803d00b2 0x10cc17186d5084e) (w 0x36408f8b5d0ae2 0x1b41a58b5b05aa 0xf144158a85063e 0x1a3c34986950d1a)))))) (q (q (q (q (q (w 0x1c00a8189035e 0x402e8eb90aba 0x2439d86530ca2 0x1b546bc80e6802b) (w 0xaba016c1af06fa 0x2f1a023c951052a 0x325401683f70ae6 0x99c07387450c06)) (q (w 0x22bc45d804701c2 0x194432c8653002a 0x1a4c34781af0e76 0x1574003868d0d2a) (w 0x24216805d1d72 0x15740634007878a 0x375c00380011d72 0x1c241cb40078012))) (q (q (w 0x373c5ba81770436 0x4b423481af0cd2 0x37200ac7110092 0x9c0b882bd0372) (w 0x237446d80a70186 0x2df42188a391b6a 0xfcc4158a85101e 0x19cc2b982f4804f)) (q (w 0x1d7c3b48279098e 0x9c45788bb0c4e 0x1d1438d83f30e7a 0xf140268982804f) (w 0xa641288296805b 0x1365ae80478666 0xf4099817d0329 0x16617e86871d6e)))) (q (q (q (w 0x15cc3b386ab0daa 0x189c3af83230d1a 0xdcc5488a55035e 0x10cc5bd8823104a) (w 0x19ac3a2871b05de 0x272c11d83f9129e 0xb404f819d013a 0x99c023406d96ba)) (q (w 0x2d7403680c501f2 0x253c1f283ed1356 0x11e4cc809f07f2 0x131c10480bb05a9) (w 0x9e43af86730ae6 0x2a445148a550ed2 0x10c42b08823104a 0x272c472819d008e))) (q (q (w 0x27c30787450e36 0xb52023c23b005a 0x9e405d875f0ae6 0x20945488a2914aa) (w 0x1a4434b87451046 0x2760d7860280db 0x6640d182e3150a 0x19ac38d8431085e)) (q (w 0x27c11d83f9129e 0x28647289cb005a 0x284412806d0569 0xb404f89cb11ca) (w 0x40402c40a18476 0x6bc5ae86ab0daa 0xc9c2b983730ece 0x189c3af873d0d1a))))) (q (q (q (q (w 0x1fe45198a911152 0xbe44d582d70176 0x2841f283ed07ee 0x253c33587450e36) (w 0xb404f823b07f2 0x13202cc8e51396 0x3e4062801f07ca 0x2664023805904ce)) (q (w 0x8ec1fc894f004e 0x23944e5802d013e 0x10c40e9842e809b 0x1d7c10488bb1056) (w 0x1d1438d8a2914aa 0x10bc0cc83068143 0x13405088250862 0x9c4cc804700b2))) (q (q (w 0x27c11d83f90c1e 0x9e47289cb005a 0x3e41528bc10519 0xb9c5ae868d003e) (w 0x2954217862705c6 0x1ab445d88b51056 0xe642ae899901fe 0x1d1438d83f50e7a)) (q (w 0x27c11d83f9129e 0x375c013401f805a 0x7e00f809f0e36 0x119c013c0070475) (w 0x27f200fc01f13fa 0xd0a013c911004e 0x2442016c34b1bc2 0x7c07380478196)))) (q (q (q (w 0x10b43a980d0809b 0x39a02cc01f01ce 0x14ec732409f82be 0x286013801f01ce) (w 0x24c28b82b304a9 0x148c18188a6814b 0x8140e188990166 0x13400740a5814a)) (q (w 0x3e013833f0126 0x229c09c8dab02b1 0x4ac5ed8059001e 0x7c07380270142) (w 0x70c526872c801f 0x31418280a50c3a 0x7c0738383001e 0x9c04980590256))) (q (q (w 0x3e11d842d01a2 0x92050c3d316b9 0xf9462140258706 0x944cc831903aa) (w 0x260c02c801f01ce 0x96013800f0e26 0x39c0128047129d 0x9621680d1003e)) (q (w 0x39940af855b0319 0x94013801f01ce 0x1c4c4c180090e7a 0x3e6dd8027001e) (w 0x253a00fc25116b9 0x96026800f801e 0x9c01280c506ed 0x2d72007c033001e))))))) (q (q (q (q (q (q (w 0x2c6c007402581e2 0x9c00480aa804f 0xda2013c00f0abe 0x12bc10d403387ce) (w 0x51c70540478e22 0xcac05c83b2809b 0xcec03f4059870a 0x9940e5830c80ff)) (q (w 0x2960a9825704a6 0x15542ae8007140a 0x20ac30140a7802a 0x2ce1e280090862) (w 0xf2052c0a5001d 0x216c03a82dd03ee 0x94404c81ef00fe 0x47c60a403d9362))) (q (q (w 0x6bc30180b3150a 0x71c1f6873b0ca2 0x1d607383c50012 0xfe44aa8267007a) (w 0x2d74000800f028a 0x1c0738e5301ce 0x174053873c807b 0x40078009007a)) (q (w 0x155400080a4807b 0x1fe2ae8a050aca 0x1cdc087817d0a99 0x255434380748133) (w 0xe6c4cf80991572 0x142c1e2807f01ce 0x15745028001001e 0xf475c85550aca)))) (q (q (q (w 0x4f4398855880eb 0x267c3a9807980f2 0xc2c17c828f01ce 0x5144788433033a) (w 0x9ea052c001001e 0x2642b9868d0d0e 0xc8c5aa8c950e8a 0x39344aa81af0a16)) (q (w 0x19440348a0501ce 0x1cf439d855d00fe 0x20945488a5500d3 0x3c1e280091046) (w 0x2664eb803d0002 0x28cc54888a900d1 0x26405280bb0ff2 0x400783c50012))) (q (q (w 0x275c478803d16ba 0x2d52034c0751362 0x1cf403f80e700da 0x1a46c6882514aa) (w 0x23c401e83c50012 0x274073406993ae 0x1cf439d807f0ca2 0xf14004882b00db)) (q (w 0x1b203fc06905c6 0x10c40cc81a3150a 0x23c41e2800900fe 0xb9c17782e313ae) (w 0x692036c03d00d2 0x15cc34687670d56 0x22a41918b55192a 0x19443fc8a331522))))) (q (q (q (q (w 0xbe43a28d250176 0x23c400083c50012 0x1a417782e313ae 0x12a036c06d007a) (w 0x1b4073875300f2 0xf403482eb12aa 0x3c0a280751362 0x245558b5d0002)) (q (w 0x1e00380091bae 0x2d7201ec15901cd 0x17400a404b81da 0x1e000800f000e) (w 0x26f2034c24b16b9 0x214007406d801e 0x1e608d800e80eb 0x6f203fc32b0c99))) (q (q (w 0xb6c01540858e26 0x26638283488057 0x13a04ec3c51b69 0xb14021404f8126) (w 0x29619c83088087 0x932053c7150dc5 0xba40ad40b38ad6 0x2ee1c380d28173)) (q (w 0x1c2061c3c90225 0xa541b640718cb2 0xce1908032818f 0xb3a041c3c90105) (w 0x1c441bf40cb878a 0x28e00080a281a3 0x39a069c75301cd 0x1cbc07340dd8e62)))) (q (q (q (w 0x3863a780e681bf 0x39a076c75101cd 0x1dcc07340f18706 0x3fe35a80e681f3) (w 0x39a080c6bd01cd 0x102c073410f8822 0x46e2e580e68227 0x39a08fc42301cd)) (q (w 0x104c07341238842 0x4e620a80e6826f 0x39a09ec41f01cd 0x11340734145883a) (w 0x54e0b480e6828f 0x39a0acc77b01cd 0x1de4073415b8eee 0x39e3ba80e682bf))) (q (q (w 0x2520b4c7650ba9 0x1d9410b40958eca 0x5d63b2875882e3 0x2d72099c13316b9) (w 0x16ac5ae413b8276 0x3ae0758b5c8313 0x2d720c6c1ad16b9 0x1bc5ae414d829a)) (q (w 0x6560d38b5c80df 0x2d720a5c14b16b9 0x59c5ae416582ca 0x5860b08b5c82cf) (w 0x1f40d7809f0da1 0x307c1de41998cae 0x7a40c3803d0d0e 0x61e0d7821f0cde)))))) (q (q (q (q (q (w 0xc920cec10102b5 0x1a1c25441a384fa 0x19bc0268328834b 0x13408641a78d0e) (w 0x26c34381a700c6 0x75a026c66f035e 0x6a404d410d86d6 0x5c60c88170834f)) (q (w 0x9cc052813b0761 0xfa4298401f803e 0x4ee0e587c0814b 0x6460f08a3d1b99) (w 0x2dec2aa815700f9 0x24c19f8237017a 0x270c024807c82af 0x3b469286510cb2))) (q (q (w 0xfa410f4049867e 0x1b414a89be80fb 0x196475d85630aba 0xc20d6c0bf120e) (w 0x24c03689bf08f2 0x241c2aa85630aba 0x26ec02481568063 0x6b44e186a10d36)) (q (w 0x19440cc4049817e 0x2fc19f80090e7e 0x32411b80310092 0x34940b540318092) (w 0x1cfc2ae89bf04ba 0x253403640498012 0xc44e186590092 0xc60048907017e)))) (q (q (q (w 0xa6a024c2bf0301 0x32636d820f0352 0x8320abc06f02cd 0xafc5b0418182d6) (w 0xde40b8825c8333 0x6b65ab809a82e3 0x26a07ac0f51311 0x4e42bd81370332)) (q (w 0x135c36841b982b6 0x3b4070817709e6 0x4e41c9815b02f6 0x27c078857b0462) (w 0x7060bb817a837b 0x3c438180ed01c2 0x71e49789168387 0x74009801b02d9))) (q (q (w 0x31245bd4013869e 0x20cc044416d806a 0x6c404a86d88397 0x25633b840d086e) (w 0x5620e6c30d1375 0x3c40e041d38202 0x10aa05ec1c3017a 0x39c0ad81830326)) (q (w 0x2a920c1c2e901e2 0x26a0e0c66f035e 0x91a0eac139026e 0x15fc31f41d78262) (w 0xd3c0e641df8006 0x77a0f0c67b09ae 0x75c0e641df8aaa 0x135c33d86cb069e))))) (q (q (q (q (w 0x76c0ef8b7a83db 0x1b2436586c7013e 0x135c1a78cf51b76 0x7b40f0838b0cf6) (w 0x77e419844283b7 0x7861c5830f03ad 0x4ac05e85970025 0xafc0ed84d70d36)) (q (w 0x3c40de854a8027 0x27bc419808902da 0x1b640468013018e 0x135c0d781c1057e) (w 0x2412009c3e903b6 0x164422c82450102 0x5041a881608103 0x7400d806f050a))) (q (q (w 0x135c040827d069e 0xfa401a8013085a 0x253447e4141870a 0x75409b81410e52) (w 0x10d469281390226 0x4c1c284390876 0xf9401a81db0382 0x15ec039413787d2)) (q (w 0x3494039c13903aa 0x20cc04041418016 0xfa401a8013085a 0x2340eb4081873a) (w 0x4dc0a083e50102 0x72c16981db0382 0x2060ed81c10026 0x64c00181bb02d9)))) (q (q (q (w 0xc4c2bd82a703aa 0x76c04086690db2 0x4fa040c3e9035e 0x323209bc18b03a6) (w 0x37c073414183ca 0x43c08840e782d6 0x154c0ac818f039a 0x6c0bb816b01be)) (q (w 0x5640ea81cc8223 0x12442498135016a 0x7400d86d908a6 0x1a6c33482c702ee) (w 0x73205ac1af09ae 0x4d60d786d9011a 0x27bc09a865113c9 0x77a09ac0b509ae))) (q (q (w 0x27f209bc081026e 0x2d41f48bf10082 0x10615f866f0ca2 0x58606e812302b5) (w 0x5b61f48bf100d9 0x1c7c1698d3111f9 0x4b45f181428317 0x56415380030aaa)) (q (w 0x6bc0c581a502a6 0x62e0d786d90e3e 0x25544a280710e75 0x60e38f818b0306) (w 0x270c1e385251801 0x56c1f2873b0cb2 0x19fc346859101e2 0x195c0b6418b84fa)))))))) (q (q (q (q (q (q (q (w 0x19fc38f81830316 0x54c0ac416d84fa 0x5b4189857b03aa 0x6bc09a80410db2) (w 0x54c2bd4041816a 0x4dc0b6c159026b 0x196404189850102 0x28142c881c112a2)) (q (w 0x1043d1827d016a 0xfa4085408189ae 0xd3c0208081137e 0x3b407081108083) (w 0x135c02080e70e0a 0x229c18681148083 0x135c31f8981025a 0x1b2c33d86c7035e))) (q (q (w 0x1061a7804103b6 0x1242007c001001d 0x5dc00e801b08a6 0x163a00dc69b058e) (w 0xb644dd89bf0ca6 0x19440d7801b00f2 0x762aa806d0aae 0x155c08a80131309)) (q (w 0x15ec5ac82d302fa 0x18fc00d80ad0006 0x742168131035e 0x2dec2aa834f09ae) (w 0x4e0208d250ca2 0x4a00dc0311289 0x5a407c401d87d2 0x7400186d70afe)))) (q (q (q (w 0x1e60f58e968063 0x38a040c14f16d1 0x2b61f7806907d2 0xd82035c06b02e1) (w 0xfbc1ae40b583d6 0x2d619780b481c7 0xe8a088c16f1409 0x46422b41378e2a)) (q (w 0x56a08cc6f70a26 0x2bc0554169813e 0x342a0bec00702ef 0x155402b418380d2) (w 0x209452a8c5880af 0x17c42b582e08317 0x63e39e871f0e42 0x15c216800100da))) (q (q (w 0xcc4197832b0562 0x10b4000806d02fa 0x5ac0af41938e1a 0xcbc198818e837b) (w 0x15e38680570656 0x63c2aa85bd1659 0x1be402b845508a6 0xcbc198870d0e02)) (q (w 0x70c0b440578656 0x3c404f81d5031f 0x43c06e815a8383 0x76e1f7814283a7) (w 0xb4c0d7809f0db1 0x38c20efc2370ca2 0x1e410e828b167a 0xb4404580ef0442))))) (q (q (q (q (w 0x7d438a832b070e 0x22e091837a80f3 0x6fc0e280431a49 0x7ec0f5885a8087) (w 0x15741f4811081df 0x76c4cf8b2507c2 0x10b40a18715122e 0x28142aa8b088223)) (q (w 0x2641f4816f0a66 0x76c08881430e2a 0x2f4450241bf885a 0x375c38e871f0452) (w 0x3bc1c38917037e 0x50c0ed8111056e 0x1c7c5024111885a 0x159439e8c13037f))) (q (q (w 0x5bc12c8a04838b 0x50c38a81db038a 0x6fa0e2c42d122e 0x15943fb873d0b1e) (w 0xfa41d081891b76 0x50c0888955038a 0x59a088c42d122e 0x4c4075820f082e)) (q (w 0x44404489c28287 0x216c07b8c248113 0x1c545498acd01de 0x4444e181c713fa) (w 0x3dc197885a81df 0x2a4c38a835906b6 0xec02b835c81ef 0x3dc549871510b6)))) (q (q (q (w 0x71c4fe80f70086 0x2244cf80ef12aa 0x5fc08889c300e6 0x394c01dc1111386) (w 0x63415d82228087 0x16202bc109032a 0x267a02cc10f01ba 0x270c02c807387c2)) (q (w 0xee021803b0222 0x195c0ef809f02d9 0x44409a89c28087 0x5240d881c08113) (w 0xea077c09f0db2 0xee08889c31066 0x17a07bc12d0159 0x27a02fc1330262))) (q (q (w 0x6dc36b41099b76 0x22422141678886 0x424419813102b2 0xe2c4aa83e11a4a) (w 0x270c01d8385133e 0xe1403940898222 0x1ce08889c30076 0x72410780130dad)) (q (w 0x28140b581090362 0xe144cf81d51456 0x10ec21c838b12aa 0xec08889c30112) (w 0x7436b401380e6 0x34940094073841e 0x10e45bd81de8027 0x2245bd80428113)))))) (q (q (q (q (q (w 0x25540638a050aba 0xec1c5801305a6 0x267c1f081111386 0x4444e1803b070a) (w 0xc601881e28027 0x36a009c013122d 0x394c48b403b8286 0x7e19c801e8113)) (q (w 0x44633e867b0b2d 0x245a0a1c08d0885 0x4e415d417f800e 0x17448b41b78882) (w 0xc3c17480ee837f 0x1f400980f4838b 0x245c00389c30262 0x245a07ac0131312))) (q (q (w 0x71e07a899f07c2 0x26240bfc17f1385 0xd5448b41c98026 0x26244aa89fd0086) (w 0x71c0e4810f0026 0x10e0e4813100fa 0x726098810f1899 0x4c4c4804302fe)) (q (w 0x6fc4c44043838e 0x3d2009c0430026 0x90a009c0130112 0x6bc15f8049003a) (w 0x22600e81e88087 0xafc0cc81490381 0x34c0a2819c81eb 0xb7c09e809a828b)))) (q (q (q (w 0x20ac0b98432827b 0x5ce5ee89be8293 0xc9200fc0d3003d 0x52c00e830d01fe) (w 0xc0f18153007a 0x22bc022417f835e 0x774175814910ee 0x9b44dd4045878e)) (q (w 0xf408081a3064a 0x6a41b581e90136 0xfa410f81af025a 0x39c0b9414980da) (w 0x52c0e680e101fe 0x5ce4838563069e 0x26440b5812302b1 0x48e38f8721137e))) (q (q (w 0x6ec4df871f1299 0x19640b9890703c6 0x117415f4173835e 0xa6c04d81010db2) (w 0x6bc0b981a906d6 0x4c0a489070ac6 0x5ce081873a8293 0x146400087d10502)) (q (w 0x2bc3a0419d8cb2 0x4c32c84c91202 0x5240ce806d01ee 0x5ac32d41498026) (w 0x253438f89bf0376 0x158c75f809f057e 0x26fa0cec65900da 0x5ac08081231a62))))) (q (q (q (q (w 0x6a41b581e90136 0xfa40d7821f025a 0x241c0098659033a 0xdc409082488247) (w 0x1141b188250fbe 0xbac32c81dd1a1a 0x11600981490246 0x1c49f80f7055d)) (q (w 0x3de022894511fa 0x157407b80710e7d 0x1c540b789510e3e 0xabc49f83e907de) (w 0x1144a288fd000e 0x47c04d40458026 0xef40a7853081ef 0x486096813b061a))) (q (q (w 0x3b607680e10619 0x83a091c7d11205 0x26ec01e810d034e 0x7413e826d0202) (w 0x19bc0d783770db2 0x22a086c045157a 0x84403d408b844a 0x39c09e815e80f7)) (q (w 0x39e0b580df01a6 0x744dd80ff0da1 0xa4209dc34f0296 0x27ba09ec1a902a6) (w 0x3fc080809f009a 0x4f434381a5049e 0x11433781af0276 0x374045404d821a)))) (q (q (q (w 0x43608f8c448117 0x1b4000872b1565 0x3ae4480411f8216 0x21c39c413b8002) (w 0x47c38f85570276 0x93a08fc06d0216 0x5fa044c1af0112 0x1c8439e836b0aaa)) (q (w 0x241407380011206 0x242411b8903007e 0x39e0368001117a 0x1b9a09ec5550111) (w 0xcac1c3810d0116 0x99c09e813b03ea 0x4c08f816b01ce 0x39e026806d008a))) (q (q (w 0x692086c00118d5 0x374114809f1c62 0xcac1c381af17c6 0x42c624871f021a) (w 0x402280231202 0x134009806d01ce 0x65c2c88a968217 0x22400181e905c6)) (q (w 0x6ec1e38695035e 0x4c073810b02d6 0x572044c04d008a 0x39e38a806907de) (w 0x112c065874905c9 0x1a546ec87630eba 0x22a43ff8a3b03ca 0x32e00980d51466))))))) (q (q (q (q (q (q (w 0x4b41bb81870a61 0xfc04483e902aa 0x13448488bd046e 0xfc48240d5808a) (w 0x6a407f81a48217 0xfbc0d7821f0242 0x8cc086c71507d2 0xd9406a83c70196)) (q (w 0x22428c804d008a 0xa8408086d88197 0x5fc33781af04ce 0xcd44f740d5825a) (w 0x12437a8709023f 0x8a4015822b025a 0x30c0028651013e 0x32c48180d501ba))) (q (q (w 0x4c022804d0112 0x1c541f483f0800b 0x240404c812d0057 0x1140658903000a) (w 0x33405540058112 0x39c03482d08133 0x5f400240cb8e2a 0x134022810d009a)) (q (w 0xf9403f40058112 0x10a022c5f10ac2 0x34c228404d813e 0xaec64d40898796) (w 0x97c09883650272 0x1412f81310286 0x1cc01e880081ab 0x4240d882190346)))) (q (q (q (w 0x4c409c81d50576 0x39e12f81310286 0x39c09781b703ad 0x10b4098825f01aa) (w 0xf44c040d5800a 0x6c410c81a300e6 0x51c0ad40e78212 0xc2086c0f101c2)) (q (w 0x15ec039816b149e 0x4e40ea81090362 0x4c400986590e42 0xf40824121800a) (w 0x155428d820d03c6 0x4342c88c930322 0x14418c80830792 0x5b2041c6590d2a))) (q (q (w 0x240441984430212 0x48403e81310106 0x4c06a80050262 0x97c221407d91fa) (w 0x43c04680838262 0x35603e80051206 0x8ba04bc555012d 0x3840b5831b05ee)) (q (w 0x5140b08159120a 0x6ac09f857b0202 0x323475d8591012e 0x77432c86950792) (w 0x41647e810f01ba 0x2404086c83300b1 0x140098903020a 0xb0a03ec0d500fa))))) (q (q (q (q (w 0x97c22340d58aaa 0x4e415d833f071e 0xea082c1d50366 0x4240d883250082) (w 0xaec12f806f01ce 0xc201dc0050366 0xea018c555035e 0x44c09c81d5020a)) (q (w 0x350c1c7403b800a 0x20a020c4450886 0x102073c1530576 0x564080813f011a) (w 0xee002803b01ce 0x1401d810f0105 0x33d201dc005011a 0x3e40d882190346))) (q (q (w 0x20c01e815303aa 0x2542020c005011a 0x27c1698a2b0376 0x6cc0d8800300e6) (w 0x1408781d51282 0x234020808301cf 0xee03e80050076 0x4e432c80310e7d)) (q (w 0x5ac2f881d50366 0xc609c857b021e 0x6c404f857b00e5 0x6cc01880d51d7e) (w 0x1e8a018c13903aa 0xdcc0b386810102 0xf2c04485550aba 0x3c402880211d7e)))) (q (q (q (w 0x4240ad86f10dfe 0xf40b580130062 0x34c00281530af6 0x3afc07881688083) (w 0x34c020899b0aba 0x4c002816b0062 0x15d428482928083 0x29240838ba90702)) (q (w 0x2f2c1ff886f05da 0x1d2c2ff8c69042a 0x23a402183210782 0x15542ae8563135a) (w 0x42439f81dd0d2a 0x34c44cd40438cb2 0x5ac2f880410086 0x10600980050cb2))) (q (q (w 0x27c75f85550555 0x10e0ac8101027e 0x4c00280310082 0x5042c880968083) (w 0x8409f8ebf0792 0x34c030814502d2 0x4c32c8695000a 0x38408f402181ba)) (q (w 0x1c540e986d705e6 0x4fc0668101070a 0x16445428097175a 0x13463483ff10ee) (w 0x26b40d783c10e96 0x15ec2aa855d06e6 0x1040b5802102a6 0xec00980050062)))))) (q (q (q (q (q (w 0xafc077402180fa 0x54c2bd80211d7e 0xc40218013000a 0x3ba010c013000a) (w 0x1cfc018c6510ca6 0x5ac4a8855d0af6 0x39a020c72102a6 0x10e00281390af6)) (q (w 0x24fc00580c10885 0x27c09f82d300a2 0x10402181590202 0x10600980050e42) (w 0xae2021c00b00b1 0x5ac2bd89510062 0x122c22e404d82a6 0x564080809f027e))) (q (q (w 0x10c49f81af009a 0x840208941021e 0x1f400280130076 0xee00e82cc8043) (w 0xc3c018873f012e 0x8409881c50e3a 0x6f2002c013000a 0x3f406d402181be)) (q (w 0x48c009403182ae 0x10432c81728083 0x4a020c8fd0026 0x10e02080051cf2) (w 0x2c38a812701c5 0xabc0038193127e 0x140208043128a 0x10604f82068017)))) (q (q (q (w 0xd82021cc6300d9 0x1d02026c0b51bde 0x21c63640518aca 0x1744bd856500a2) (w 0x14600280130016 0x241a030ceb912f5 0xadc6b2405180a2 0x40c481407387de)) (q (w 0x21c2af8c6a80fb 0x10e013806d0086 0x121448081f500e5 0x2c3c02040738086) (w 0x15439e89130aaa 0xf1400487630b22 0x96c03d80e88103 0x2740e781e703b2))) (q (q (w 0x22bc5248a851472 0x1ee1e280091146 0x244c186811b04b9 0x1a3436a805509e6) (w 0x2414180807b0102 0xd9401f838d02aa 0x27c28c8267046e 0xfe19f88bd1212)) (q (w 0x8a402ac5e304c1 0x1944004803f1206 0x240a01fc653013e 0x8dc03c80190216) (w 0x240200cc8bd1212 0x194c3288019007e 0x14009804300e6 0x2aa00cc0510016))))) (q (q (q (q (w 0x2aa01fc0070aca 0x1c00585650196 0x403680050326 0x4da00cc0510032) (w 0x38c40d640438142 0xe1c045845d0452 0x2c944c880dd0656 0x241c2b2805d12f6)) (q (w 0x14600580050026 0x16642c9828f0335 0x28cc0d088271152 0x12ac18c8909117a) (w 0x152039c0d7000e 0x27c01f82290206 0x240c0038976807f 0x1c5c9803e800f))) (q (q (w 0x9a429a400780e6 0x1c54285856b040e 0x1563908260807f 0x304c29a8a2d0165) (w 0xfbc02a850b0ad6 0x1c8458d806d0e2a 0x1fc03180f680ab 0x1ce404586530176)) (q (w 0x37419583870206 0x1b46fc82810002 0x240c081873c80c7 0x375c36e804480e7) (w 0x286c1e38073033e 0xfbc04f803f008b 0x1c02a80631726 0x1400980510d2a)))) (q (q (q (w 0x4a003c0190016 0x9425b400b9726 0x6340ea401981d6 0x6e201fc43f088e) (w 0x1c005809f01e2 0x165c1878dac80a3 0x1c0c04f82bf01ea 0x1c005800500a2)) (q (w 0x34c089816880a3 0x14432c80c280ab 0xc3c07a40638026 0x24fc0058007013e) (w 0x1d2c0bc407380c6 0x25e203cc659050e 0x4c039807900aa 0x18c00580f1000e))) (q (q (w 0x20cc02c845880ab 0x1c3e88059885a 0x4c028805500c7 0x27c04680f480a3) (w 0x14400380130ca6 0x364530815480ab 0x154242890080e7 0x97c046803e80ab)) (q (w 0x1402e8054807f 0x24fc1c4835280ab 0x334686803f019a 0x1540098051000e) (w 0x24441f782ca80ab 0x4bc01f405d91fa 0x14402a8007085a 0xfe02a801300c6))))))))) (q (q (q (q (q (q (q (w 0x592028c72100f9 0x12031c3a10b16 0x15402c803f07c2 0x4cc2bd4005800e) (w 0xfe22183ad000f 0x1402ace530459 0x5c4031825c80b3 0x23f402d890280c7)) (q (w 0x2a145ff80b100b2 0x2ba472981e5115e 0x1e600280130792 0xb203dc3c90369) (w 0x2dec1a580290a3e 0x112c4578a85011e 0x1457488a910e6 0x4c34a81e50792))) (q (q (w 0x155406c80a48053 0x2dec1a5806d08b6 0x7941168b9b011e 0x1457488af150a) (w 0xa2016c0130792 0x16c4a84029917a 0xcf4014855d018e 0x2a140588a7116f6)) (q (w 0x1ec1e48ae9115e 0xb400980050e8a 0x4c3a2807b00f2 0x394c0024029800a) (w 0x1e60668b7a805b 0x12014c0050052 0xfbc488407b9676 0x24445498e5e80fb)))) (q (q (q (w 0x1f4419838b184a 0x4c002871b19fa 0xb4014805900f6 0x1f6692800480b3) (w 0x251203fc1e10051 0x1c6692865900e2 0x1fc040c22d0009 0x72c6b2407f80b2)) (q (w 0x4c03f88fd0cb2 0x1fe01480590102 0x20603f8cff0009 0xac29880b900e1) (w 0x1400983e907de 0x204036812d0052 0xd2015c00b00b2 0x20cc0948459125e))) (q (q (w 0x10b403f80290396 0x196a014c0590056 0x30b43b485b50d56 0x4944df402b8e8a) (w 0x1660058294806b 0x8b201ac0350009 0x16401a80ad02fa 0x4a4014822d025a)) (q (w 0xab40a14035800a 0x32e447e405984be 0x1c6002871b03c2 0x1c403fccff0459) (w 0x32e44804071800a 0xa4038871b001a 0x8b2006c0050262 0x3403f40719972))))) (q (q (q (q (w 0x14009890f000a 0x1b434682cc801b 0x1b203fc00d006a 0x344a7808183c2) (w 0xf940154083806a 0x194c2aa83731522 0x1cf445180170ca2 0x20c4c1878d1a4a)) (q (w 0x97c38d80131356 0x1403681310052 0x344a7891100fe 0x340404017806a) (w 0x25f4018402b806a 0x97c02c81b100de 0xac01d82890262 0x253c0368029002e))) (q (q (w 0x1f2006c035001a 0x4c00680178cb2 0x7fa015c07b001b 0x5c00940318312) (w 0x3cc02588948027 0x2c3c11380ce802f 0xba40ca818d0742 0x1403181710ad6)) (q (w 0x2444014825f001a 0x3408e89130056 0x1cc0f881d0806b 0x240401a80d902aa) (w 0x174488890311fa 0x14014802b0026 0xe2402b402b801a 0xa412f801311fa)))) (q (q (q (w 0x32005c00b0056 0x2e002800b1ca6 0x26a009c02d0019 0x6540c6867706ea) (w 0x394c484402985b6 0x2e0058005001a 0x2c00280130459 0xfbc4198d72800b)) (q (w 0xc4c0cc400b800a 0x24c023809f0382 0x2bc5bd80050256 0x4e00a8004801b) (w 0x116200ac2ff0009 0xae419842d07c2 0x3401582630009 0x24c03b8594801b))) (q (q (w 0xb60bb897a8057 0x7e438883ef0305 0x64c1b04035800a 0xc545c381fd009a) (w 0xee002812b0e22 0x12e0028e5304c5 0xb2026c185017d 0xd202bc00d0096)) (q (w 0xd61f780690076 0x317402280ed0e65 0x1a3423783e11322 0x2e1c0fe84b90c5e) (w 0x140958711062a 0x1401a826302a2 0x164415485f08077 0x1594026818b0e7a)))))) (q (q (q (q (q (w 0x10c1208263000a 0xd401d82370722 0xb402b800507de 0xac002400d801a) (w 0x1c3c28784cc8057 0x27c02381c302f6 0x3c409587110126 0x34480402d800a)) (q (w 0x244c005802a806b 0x141318903023a 0xca005c035001a 0x84448283e70152) (w 0xb41158317065a 0x3c400a8093013e 0x8b4483890300a2 0x3400580050256))) (q (q (w 0x43c0c7400b806a 0x24c0238079013e 0x2c00282db0256 0x3404c897a801b) (w 0x563888004801b 0x12015c66d0009 0x1c4c002403388d2 0xee0fe8004806b)) (q (w 0x12021c0c50009 0x1a8400240458c56 0x1363348004808f 0x12028c62f0009) (w 0x2f6400240578d36 0x1762f0800480b3 0x12031cbdb0009 0x8d400240699ae6)))) (q (q (q (w 0x1ce564800480df 0x1203bc2a90009 0x378c002407b814e 0x1fe11c800480fb) (w 0x12040c0850009 0x11fc00240838a2e 0x21e2ca8004810b 0x12044c12b0009)) (q (w 0x8fc002404f809e 0x23606880048117 0x1201bc0370009 0x2dc002408f847a) (w 0x1608c80048127 0x26600583670019 0xcac016804b0459 0x2e005800d0132))) (q (q (w 0x24a006c06b00ed 0x155450d850b005e 0x4c00580090e7a 0x15540068a1a805b) (w 0x22a006c01316f6 0x11e450d402f813e 0x5ec00980090e7a 0xb6c044809f057e)) (q (w 0x26005800d005a 0x164408a8ae71355 0x36004826e8017 0x702016cbb71335) (w 0x27c07a807f0626 0x1ae006804b857e 0x1cc198806f08a5 0xe2c01a805900d2))))) (q (q (q (q (w 0x321c03640599066 0xb2034c06b0012 0x3403480890082 0xb6004806b00da) (w 0x13bc1214069859a 0xba400e806b835e 0x16c2034c02d00d2 0x58c4fc834708f2)) (q (w 0x26ac488874507fa 0x25ea037c0090112 0x1de004806d068a 0x2403684610459) (w 0x3122034c06900ee 0x45475c85550302 0x22e034804a80ef 0x1b4048c09112f5))) (q (q (w 0x1413840998012 0x3c4044816b08f2 0x146248352800b 0x16004806d003e) (w 0x118400fc023120d 0x264004806d000a 0x242445e810a800b 0x1b411b8461120e)) (q (w 0x1044df409b8012 0x39446b89a50146 0xa0404d801f001e 0xa7c004806d0112) (w 0x1a40458099000a 0x1bc4cc4005805a 0xbc200fc2bf0012 0x90a00fc01f072a)))) (q (q (q (w 0x7c08a81af0ede 0x19200fc42d057e 0x7a008c0870022 0x1e4002802d071e) (w 0x26403a801a803f 0x7e0028009003e 0x10604f80430091 0xd3c0a58115114d)) (q (w 0x19600f804a8093 0x10400d80010045 0x7c119806500da 0x16004802d000a) (w 0x2f2008c2bf0021 0xafc0d7807f009e 0x8b200dc089013e 0x24036801f925e))) (q (q (w 0x14400480590502 0xd401d808905d2 0x2411d4041800a 0x24bc47e404f867e) (w 0x446248b2480a3 0x104027801f009e 0x2642008c02d000a 0x24008803900ea)) (q (w 0x16016801b000a 0x4601e834f0419 0xfc1af806306dd 0x4c4004808900be) (w 0x7e1ca84050666 0x1d403c811500d5 0x7e00f82bf0012 0x179408886f70105))))))) (q (q (q (q (q (w 0x15541b981cf1522 0x2c5bd8c3f1146 0xc6c03385910092 0x244414e894f0e8a) (w 0x1c6c04489831356 0x2e15f800900ea 0x454033846111f9 0x7c005807900ea)) (q (w 0x4c4004800500b6 0x1c4036400b801a 0x2438d800b001b 0x23f200fc04b0017) (w 0xbc101402d855e 0x7c0058005004e 0x2e005801b0012 0x10f41608007075d))) (q (q (w 0x1a140ba84050b72 0x3ac0128019096a 0x174014835d00e6 0xd416d83851066) (w 0x21467340078656 0xb6c1148081070e 0x1c00640198656 0x1c6c00580050012)) (q (w 0x40818b1a800f 0x434004806d0406 0x140058019000e 0xd72000c0070036) (w 0x24a002c33101d6 0x2003ca1b002e 0x159400340099706 0x2e01b8009000f)))) (q (q (q (w 0x24c0a683950fd9 0x361404689050062 0x15940668a1b000e 0xcc00a80090aaa) (w 0x1c9c555807a800f 0xd9c1f788330126 0x2e0a003c0070002 0x1e00080071bf2)) (q (w 0x1112006cdbb0001 0x14c1878057012a 0x41c4802b059a 0x4c449f82330392) (w 0x2dec01e4015800e 0x83c0f188a70aaa 0x6bc00e8057008e 0x5e0988013059a))) (q (q (w 0x5e00b8129129d 0x78c2aa8b7b00ed 0x10b408a8131035e 0x560038015002e) (w 0x195c38e80cd0e7d 0xa00bc001002a 0x13404b863f026a 0x34940088555035e)) (q (w 0x195c0988ebb0aaa 0x1c00a80170002 0x784028894e8023 0x5619f81170026) (w 0xe1468d800500f9 0x3400a8833006a 0x112002c0070022 0x56438186cd0d96))))) (q (q (q (w 0x22003c16b0042 0x1594030400d8aca 0x1402a4011800a 0x1c8c39e40158026) (w 0x54036822d0ac6 0xa6a00ac001000a 0x6bc04780c902a6 0x264200bc043009a)) (q (w 0x441f7808107c2 0x141018005120e 0x11d400040118026 0x14008806d120e) (w 0x3400580fa8023 0x2e00980010e3a 0xd3c0a580ff1001 0x6bc00b804d0da2))) (q (q (w 0x24401180150086 0x2c013800f00da 0x1a006c0050022 0x23c01682a70076) (w 0xc0f4801d1b76 0x37e4624816b035e 0x2c03680090aaa 0x140068035002a)) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h76 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,Z4139,Z907,Z907⟩,Z1572,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z306 7),Z3795,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1073 u69 69),(R u100 Z1848 100),(R u101 Z2736 101)⟩,⟨⟨Z496,(R Z3942 u76 76),Z496,Z496⟩,Z1219,(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z733 71),Z4024,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1392,(R u101 Z2307 101),Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z1597,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1108,(R u37 Z1879 37),(R u120 Z2791 120)⟩,⟨⟨Z564,(R Z3962 u14 14),Z564,Z564⟩,(R u57 Z1248 57),(R Z2138 u58 58),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z778,Z4045,Z778,Z778⟩,Z1475,Z2359,Z3339⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,Z989,(R Z1655 u128 128),Z2637⟩,⟨⟨Z387,(R Z3897 u14 14),Z387,Z387⟩,(R u7 Z1139 7),(R u37 Z1910 37),Z2847⟩,⟨⟨(R Z651 u69 69),Z3982,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1296,Z2193,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z843 65),Z4072,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u62 Z1509 62),Z2411,Z3428⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3752,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1021,(R Z1735 u36 36),Z2677⟩,⟨⟨Z454,Z3919,Z454,Z454⟩,Z1177,(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z699,Z4002,Z699,Z699⟩,Z1339,Z2236,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z879,Z4102,Z879,Z879⟩,(R Z1551 u126 126),(R Z2456 u64 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4146,Z911,Z911⟩,Z1582,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z316 7),Z3813,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1080,(R u100 Z1857 100),(R u101 Z2746 101)⟩,⟨⟨Z519,(R Z3946 u76 76),Z519,Z519⟩,(R u120 Z1223 120),Z2086,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z742 71),Z4028,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1425,(R u101 Z2316 101),Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,Z952,Z1604,Z2588⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1114,(R u101 Z1889 101),(R Z2804 u126 126)⟩,⟨⟨(R Z571 u28 28),(R Z3966 u14 14),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1254 57),Z2148,(R u57 Z3014 57)⟩,⟨⟨Z788,Z4055,Z788,Z788⟩,Z1494,Z2370,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z996 u28 28),Z1659,Z2643⟩,⟨⟨(R u65 Z415 65),Z3901,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u101 Z1932 101),(R u120 Z2888 120)⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,(R Z1313 u58 58),Z2217,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u65 Z851 65),Z4083,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u62 Z1518 62),Z2418,Z3437⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3759,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1028,(R u100 Z1752 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z462 u14 14),Z3923,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1187,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z703,Z4007,Z703,Z703⟩,(R Z1363 u28 28),Z2250,(R Z3233 u64 64)⟩,⟨⟨Z891,Z4117,Z891,Z891⟩,Z1555,Z2462,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z4153,Z917,Z917⟩,Z1586,Z2542⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1098,(R u100 Z1865 100),(R u62 Z2762 62)⟩,⟨⟨(R Z540 u76 76),(R Z3951 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R u121 Z2980 121)⟩,⟨⟨(R u71 Z749 71),Z4035,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1445 u76 76) u124 124),Z2329,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,(R (R Z1629 u28 28) u64 64),Z2592⟩,⟨⟨(R u71 Z364 71),Z3880,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1124,(R u101 Z1895 101),(R Z2831 u56 56)⟩,⟨⟨Z626,(R Z3971 u14 14),Z626,Z626⟩,(R u121 Z1271 121),Z2165,(R u121 Z3038 121)⟩,⟨⟨Z800,Z4059,Z800,Z800⟩,Z1498,(R Z2380 u126 126),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨(R u65 Z428 65),Z3905,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),(R u101 Z1936 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z687,Z3991,Z687,Z687⟩,Z1328,Z2221,(R u121 Z3143 121)⟩,⟨⟨Z865,Z4088,Z865,Z865⟩,Z1531,Z2430,Z3445⟩⟩,⟨⟨⟨Z288,Z3776,Z288,Z288⟩,Z1053,Z1757,Z2700⟩,⟨⟨Z483,Z3927,Z483,Z483⟩,Z1199,(R u100 Z2048 100),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z710 7),Z4011,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1372,Z2276,Z3253⟩,⟨⟨Z897,Z4122,Z897,Z897⟩,Z1559,Z2474,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,Z1591,Z2557⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1103,(R u100 Z1870 100),(R Z2776 u56 56)⟩,⟨⟨Z550,(R Z3955 u76 76),Z550,Z550⟩,(R u57 Z1239 57),Z2117,Z2999⟩,⟨⟨Z764,Z4041,Z764,Z764⟩,Z1470,(R u62 Z2343 62),Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,Z977,Z1637,Z2615⟩,⟨⟨(R u71 Z368 71),Z3884,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨Z632,(R Z3975 u14 14),Z632,Z632⟩,(R u121 Z1279 121),Z2169,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z814 1),Z4068,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1502,Z2388,Z3412⟩⟩,⟨⟨⟨Z158,Z3725,Z158,Z158⟩,Z1017,(R u101 (R u65 Z1704 65) 101),(R u60 Z2662 60)⟩,⟨⟨Z440,Z3910,Z440,Z440⟩,(R u71 Z1171 71),(R u101 Z1940 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z693,Z3998,Z693,Z693⟩,Z1335,Z2227,(R Z3155 u126 126)⟩,⟨⟨Z873,Z4092,Z873,Z873⟩,Z1538,Z2436,Z3501⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3784,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1060,(R u100 Z1799 100),Z2722⟩,⟨⟨(R Z487 u76 76),Z3938,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u120 Z1212 120),(R u120 Z2053 120),(R u121 Z2934 121)⟩,⟨⟨(R u7 Z719 7),Z4018,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1388,(R u37 Z2287 37),(R Z3260 u128 128)⟩,⟨⟨Z903,Z4132,Z903,Z903⟩,Z1564,(R Z2485 u128 128),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z4140,Z908,Z908⟩,Z1579,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z312 7),Z3799,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1074 u69 69),(R u100 Z1853 100),(R u101 Z2738 101)⟩,⟨⟨Z499,(R Z3943 u76 76),Z499,Z499⟩,Z1220,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z736 71),Z4025,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1393,(R u101 Z2310 101),Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,Z1598,Z2574⟩,⟨⟨(R u7 Z339 7),Z3873,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u37 Z1880 37),(R u120 Z2792 120)⟩,⟨⟨(R Z567 u28 28),(R Z3963 u14 14),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1250 57),(R Z2140 u58 58),(R u57 Z3010 57)⟩,⟨⟨(R Z780 u14 14),Z4049,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1485,Z2362,Z3341⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,(R Z991 u28 28),(R Z1656 u128 128),Z2638⟩,⟨⟨(R u1 Z389 1),(R Z3898 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1143 7),(R u37 Z1911 37),Z2850⟩,⟨⟨Z679,Z3983,Z679,Z679⟩,(R (R Z1310 u28 28) u58 58),Z2194,Z3105⟩,⟨⟨(R u65 Z845 65),Z4073,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1511,Z2412,Z3432⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3753,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1022,(R u100 Z1749 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,Z1182,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z700,Z4003,Z700,Z700⟩,Z1340,(R u60 Z2239 60),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z881,Z4114,Z881,Z881⟩,(R Z1552 u126 126),(R Z2458 u64 64),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4147,Z913,Z913⟩,Z1583,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3820,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1083,(R u100 Z1858 100),Z2748⟩,⟨⟨Z531,(R Z3947 u76 76),Z531,Z531⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z745 71),Z4029,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1431,(R u101 Z2317 101),Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,Z1605,Z2589⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1121,(R u101 Z1890 101),Z2806⟩,⟨⟨(R Z572 u28 28),(R Z3967 u14 14),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1265 121),Z2154,(R u57 Z3015 57)⟩,⟨⟨Z794,Z4056,Z794,Z794⟩,Z1495,Z2373,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R u37 (R u1 Z1666 1) 37),Z2644⟩,⟨⟨(R u65 Z418 65),Z3902,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u101 Z1933 101),(R u120 Z2889 120)⟩,⟨⟨Z683,Z3988,Z683,Z683⟩,(R (R Z1314 u28 28) u58 58),Z2218,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u65 Z856 65),Z4085,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1527,Z2420,Z3439⟩⟩,⟨⟨⟨Z284,Z3762,Z284,Z284⟩,Z1032,(R u100 Z1753 100),(R u120 Z2686 120)⟩,⟨⟨Z472,Z3924,Z472,Z472⟩,Z1193,(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z704,Z4008,Z704,Z704⟩,(R Z1364 u28 28),(R u100 Z2251 100),(R Z3234 u64 64)⟩,⟨⟨Z892,Z4118,Z892,Z892⟩,Z1556,Z2463,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z4157,Z922,Z922⟩,Z1588,Z2545⟩,⟨⟨(R u71 Z327 71),Z3825,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1100,(R u100 Z1867 100),(R u62 Z2770 62)⟩,⟨⟨(R Z541 u76 76),(R Z3952 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,(R u120 Z1228 120),(R u121 Z2106 121),(R u121 Z2981 121)⟩,⟨⟨(R u71 Z751 71),Z4037,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1446 u76 76) u124 124),(R u62 Z2332 62),Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R (R Z1632 u28 28) u64 64),Z2593⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R u101 Z1896 101),(R u120 Z2833 120)⟩,⟨⟨Z628,(R Z3972 u14 14),Z628,Z628⟩,(R u121 Z1274 121),Z2166,(R u121 Z3039 121)⟩,⟨⟨Z804,Z4060,Z804,Z804⟩,Z1499,(R Z2381 u126 126),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1004,(R u101 (R u65 Z1692 65) 101),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z430 65),Z3906,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1165 71),(R u101 Z1937 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z688,Z3992,Z688,Z688⟩,Z1330,Z2222,(R u121 Z3144 121)⟩,⟨⟨Z866,Z4089,Z866,Z866⟩,Z1532,Z2432,Z3449⟩⟩,⟨⟨⟨Z289,Z3778,Z289,Z289⟩,Z1054,Z1758,(R u37 Z2703 37)⟩,⟨⟨Z484,Z3928,Z484,Z484⟩,(R Z1205 u56 56),(R u120 (R u100 Z2049 100) 120),(R u121 Z2931 121)⟩,⟨⟨(R u7 Z713 7),Z4012,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1373,(R u37 Z2278 37),Z3257⟩,⟨⟨Z899,Z4123,Z899,Z899⟩,Z1560,(R Z2482 u128 128),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,Z1592,(R Z2563 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3854,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1104,(R u37 Z1873 37),(R u120 Z2780 120)⟩,⟨⟨Z553,(R Z3959 u76 76),Z553,Z553⟩,(R u57 Z1242 57),Z2128,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z768,Z4042,Z768,Z768⟩,Z1471,(R u62 Z2346 62),Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1638,Z2618⟩,⟨⟨(R u71 Z369 71),Z3886,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1132 7),(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120)⟩,⟨⟨Z635,(R Z3979 u14 14),Z635,Z635⟩,(R u121 Z1280 121),Z2170,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z823 1),Z4069,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z1504 62),Z2404,Z3424⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3739,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1018,Z1712,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨Z443,Z3912,Z443,Z443⟩,(R u71 Z1172 71),(R u101 Z1941 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z694,Z3999,Z694,Z694⟩,Z1336,(R u60 Z2229 60),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z875,Z4093,Z875,Z875⟩,Z1540,Z2439,Z3506⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3786,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1064,Z1817,(R u101 Z2729 101)⟩,⟨⟨(R Z488 u76 76),(R (R Z3939 u14 14) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1213,(R u120 (R u100 Z2054 100) 120),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z720 7),Z4019,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1389,(R u37 Z2291 37),(R Z3261 u128 128)⟩,⟨⟨Z904,Z4133,Z904,Z904⟩,Z1565,(R Z2486 u128 128),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z4141,Z909,Z909⟩,Z1580,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1075 u69 69),(R u100 Z1855 100),(R u101 Z2742 101)⟩,⟨⟨Z503,(R Z3944 u76 76),Z503,Z503⟩,(R u120 Z1221 120),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z739 71),Z4026,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1421,(R u101 Z2311 101),Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,Z948,Z1600,Z2577⟩,⟨⟨(R u7 Z340 7),Z3874,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R u37 Z1885 37),(R u120 Z2795 120)⟩,⟨⟨(R Z569 u28 28),(R Z3964 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1251 57),(R Z2141 u58 58),(R u57 Z3012 57)⟩,⟨⟨(R Z782 u14 14),Z4050,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1487,Z2366,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3701,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z992 u28 28),(R Z1657 u128 128),Z2641⟩,⟨⟨(R u1 Z392 1),Z3899,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1145 7),(R u37 Z1912 37),Z2858⟩,⟨⟨Z680,Z3984,Z680,Z680⟩,(R (R Z1311 u28 28) u58 58),Z2201,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u65 Z847 65),Z4074,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u62 Z1513 62),Z2414,Z3433⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3754,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1023,(R u100 Z1750 100),(R u120 Z2680 120)⟩,⟨⟨Z456,Z3921,Z456,Z456⟩,Z1183,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z701,Z4004,Z701,Z701⟩,Z1341,(R u60 Z2242 60),Z3211⟩,⟨⟨Z882,Z4115,Z882,Z882⟩,Z1553,(R Z2460 u64 64),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z914,Z4148,Z914,Z914⟩,Z1584,Z2537⟩,⟨⟨(R u71 Z319 71),Z3821,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1089,(R u100 Z1859 100),Z2753⟩,⟨⟨Z535,(R Z3949 u76 76),Z535,Z535⟩,Z1225,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z746 71),Z4033,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1443 u76 76) u124 124),(R u101 Z2320 101),Z3324⟩⟩,⟨⟨⟨Z61,Z3620,Z61,Z61⟩,Z958,Z1606,Z2590⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1122,(R u101 Z1891 101),Z2824⟩,⟨⟨Z599,(R Z3969 u14 14),Z599,Z599⟩,(R u121 Z1268 121),Z2161,(R u121 Z3036 121)⟩,⟨⟨Z798,Z4057,Z798,Z798⟩,Z1496,(R Z2376 u126 126),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,(R u37 (R u1 Z1672 1) 37),Z2645⟩,⟨⟨(R u65 Z424 65),Z3903,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 Z1934 101),(R u120 Z2892 120)⟩,⟨⟨Z685,Z3989,Z685,Z685⟩,Z1317,Z2219,(R u57 Z3118 57)⟩,⟨⟨Z859,Z4086,Z859,Z859⟩,Z1528,Z2424,Z3441⟩⟩,⟨⟨⟨Z285,Z3763,Z285,Z285⟩,(R Z1046 u5 5),(R u100 Z1754 100),(R u100 Z2689 100)⟩,⟨⟨Z473,Z3925,Z473,Z473⟩,Z1194,(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z705,Z4009,Z705,Z705⟩,(R Z1365 u28 28),(R u100 Z2254 100),Z3251⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,Z1557,Z2465,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4161,Z926,Z926⟩,Z1589,Z2553⟩,⟨⟨(R u71 Z328 71),Z3830,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1101,(R u100 Z1868 100),(R u62 Z2771 62)⟩,⟨⟨(R Z543 u76 76),(R Z3953 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1229,(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨⟨Z754,Z4039,Z754,Z754⟩,Z1447,(R u62 Z2335 62),Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,Z1633,Z2594⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1126,(R u101 Z1898 101),(R u120 Z2834 120)⟩,⟨⟨Z629,(R Z3973 u14 14),Z629,Z629⟩,(R u121 Z1276 121),Z2167,(R u121 Z3040 121)⟩,⟨⟨(R Z809 u76 76),Z4064,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1500,Z2382,Z3386⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,Z1005,(R u101 (R u65 Z1698 65) 101),Z2651⟩,⟨⟨(R u65 Z431 65),Z3908,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨⟨Z689,Z3993,Z689,Z689⟩,Z1332,Z2223,(R u121 Z3149 121)⟩,⟨⟨Z869,Z4090,Z869,Z869⟩,Z1534,Z2434,Z3469⟩⟩,⟨⟨⟨Z290,Z3780,Z290,Z290⟩,Z1056,Z1763,(R u37 Z2710 37)⟩,⟨⟨Z485,Z3929,Z485,Z485⟩,Z1209,(R u120 Z2051 120),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z714 7),Z4016,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1375,(R u37 Z2281 37),(R Z3258 u128 128)⟩,⟨⟨Z901,Z4130,Z901,Z901⟩,Z1562,Z2483,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3611,(R u65 Z33 65),(R u65 Z33 65)⟩,Z942,Z1594,(R Z2565 u58 58)⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,Z1105,(R u37 Z1875 37),(R u120 Z2783 120)⟩,⟨⟨Z555,(R Z3960 u14 14),Z555,Z555⟩,(R u57 Z1244 57),Z2130,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,Z1472,(R Z2351 u14 14),Z3336⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,Z983,Z1653,Z2632⟩,⟨⟨(R u71 Z370 71),(R Z3895 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),Z1905,(R u120 Z2841 120)⟩,⟨⟨Z644,Z3980,Z644,Z644⟩,Z1282,Z2177,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z833,Z4070,Z833,Z833⟩,Z1505,Z2408,Z3425⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3742,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1019,Z1732,(R u120 Z2674 120)⟩,⟨⟨Z444,Z3913,Z444,Z444⟩,(R u71 Z1174 71),Z1957,(R u57 Z2919 57)⟩,⟨⟨Z696,Z4000,Z696,Z696⟩,Z1337,(R u60 Z2233 60),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z877,Z4094,Z877,Z877⟩,Z1543,Z2442,Z3508⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3787,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,(R u100 Z1845 100),(R u101 Z2732 101)⟩,⟨⟨(R Z490 u76 76),(R Z3940 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u120 Z1215 120),(R u100 Z2055 100),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z722 7),Z4021,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1390,Z2299,(R Z3262 u128 128)⟩,⟨⟨Z905,Z4134,Z905,Z905⟩,Z1566,(R Z2487 u128 128),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,Z4142,Z910,Z910⟩,Z1581,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z315 7),Z3810,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,(R u100 Z1856 100),(R u101 Z2745 101)⟩,⟨⟨Z515,(R Z3945 u76 76),Z515,Z515⟩,Z1222,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z740 71),Z4027,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1422,(R u101 Z2313 101),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,Z1603,Z2586⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1113,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨(R Z570 u28 28),(R Z3965 u14 14),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1253 57),Z2145,(R u57 Z3013 57)⟩,⟨⟨Z787,Z4052,Z787,Z787⟩,Z1489,Z2368,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3706,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z994 u28 28),(R Z1658 u128 128),Z2642⟩,⟨⟨(R u1 Z398 1),Z3900,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),(R u37 Z1913 37),(R u120 Z2886 120)⟩,⟨⟨Z681,Z3985,Z681,Z681⟩,(R (R Z1312 u28 28) u58 58),Z2211,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u65 Z849 65),Z4078,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 Z1515 62),Z2415,Z3434⟩⟩,⟨⟨⟨Z247,Z3756,Z247,Z247⟩,Z1025,(R u100 Z1751 100),(R u100 Z2683 100)⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,Z1184,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z702,Z4006,Z702,Z702⟩,(R Z1362 u28 28),(R Z2245 u36 36),(R Z3232 u64 64)⟩,⟨⟨Z884,Z4116,Z884,Z884⟩,Z1554,(R Z2461 u64 64),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z4152,Z915,Z915⟩,Z1585,Z2541⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1097,(R u100 Z1864 100),(R u62 Z2758 62)⟩,⟨⟨Z538,(R Z3950 u76 76),Z538,Z538⟩,(R u120 Z1226 120),(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z748 71),Z4034,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1444 u76 76) u124 124),Z2325,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R (R Z1628 u28 28) u64 64),Z2591⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1123,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z3970 u14 14),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u121 Z1270 121),Z2164,(R u121 Z3037 121)⟩,⟨⟨Z799,Z4058,Z799,Z799⟩,Z1497,(R Z2378 u126 126),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u37 (R u1 Z1677 1) 37),Z2646⟩,⟨⟨(R u65 Z427 65),Z3904,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),(R u101 Z1935 101),(R u120 Z2895 120)⟩,⟨⟨Z686,Z3990,Z686,Z686⟩,Z1325,Z2220,(R u121 Z3142 121)⟩,⟨⟨Z864,Z4087,Z864,Z864⟩,Z1529,Z2427,Z3443⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,Z1051,Z1755,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z476,Z3926,Z476,Z476⟩,Z1196,(R (R Z2034 u36 36) u56 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z707 7),Z4010,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1366 u28 28),(R u100 Z2260 100),Z3252⟩,⟨⟨Z895,Z4121,Z895,Z895⟩,Z1558,Z2470,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,Z1590,Z2554⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1102,(R u100 Z1869 100),(R u62 Z2773 62)⟩,⟨⟨(R Z544 u76 76),(R Z3954 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,Z1235,Z2112,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,Z1469,(R u62 Z2341 62),Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1634,Z2601⟩,⟨⟨(R u71 Z367 71),Z3883,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1127,(R u101 Z1899 101),(R u120 Z2836 120)⟩,⟨⟨Z631,(R Z3974 u14 14),Z631,Z631⟩,(R u121 Z1277 121),Z2168,(R u121 Z3041 121)⟩,⟨⟨Z811,Z4066,Z811,Z811⟩,Z1501,Z2385,Z3390⟩⟩,⟨⟨⟨Z155,Z3724,Z155,Z155⟩,Z1011,(R u101 (R u65 Z1703 65) 101),(R u60 Z2656 60)⟩,⟨⟨Z436,Z3909,Z436,Z436⟩,(R u71 Z1169 71),(R u101 Z1939 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z691,Z3994,Z691,Z691⟩,Z1334,(R u60 Z2226 60),(R u121 Z3150 121)⟩,⟨⟨Z871,Z4091,Z871,Z871⟩,Z1537,Z2435,Z3481⟩⟩,⟨⟨⟨Z293,Z3783,Z293,Z293⟩,Z1058,(R Z1787 u36 36),(R u37 Z2716 37)⟩,⟨⟨Z486,Z3930,Z486,Z486⟩,Z1210,Z2052,(R u121 Z2933 121)⟩,⟨⟨(R u7 Z716 7),Z4017,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1384,(R u37 Z2285 37),(R Z3259 u128 128)⟩,⟨⟨Z902,Z4131,Z902,Z902⟩,Z1563,(R Z2484 u128 128),Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3612,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1595,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1107,(R u37 Z1876 37),Z2786⟩,⟨⟨Z559,(R Z3961 u14 14),Z559,Z559⟩,(R u57 Z1245 57),Z2132,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z777,Z4044,Z777,Z777⟩,Z1473,Z2356,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,Z986,(R Z1654 u128 128),Z2633⟩,⟨⟨Z386,(R Z3896 u76 76),Z386,Z386⟩,(R u7 Z1137 7),(R u37 Z1906 37),Z2843⟩,⟨⟨(R Z647 u69 69),Z3981,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1288,Z2185,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u65 Z840 65),Z4071,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u62 Z1507 62),Z2409,Z3427⟩⟩,⟨⟨⟨Z179,Z3746,Z179,Z179⟩,Z1020,(R Z1734 u36 36),(R u100 Z2676 100)⟩,⟨⟨Z450,Z3914,Z450,Z450⟩,(R u71 Z1175 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z698,Z4001,Z698,Z698⟩,Z1338,(R u60 Z2235 60),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨Z878,Z4101,Z878,Z878⟩,(R Z1550 u126 126),Z2448,Z3509⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),(R u100 Z1846 100),(R u101 Z2734 101)⟩,⟨⟨Z493,(R Z3941 u76 76),Z493,Z493⟩,(R u120 Z1217 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z725 7),Z4023,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1391,(R u101 Z2304 101),Z3263⟩,⟨⟨Z906,Z4135,Z906,Z906⟩,Z1568,(R u57 Z2490 57),Z3568⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
