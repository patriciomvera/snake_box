import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2334231 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227943) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 69823216705567) (lf 140202699612375)) (node (node (lf 6198790635083801870468) (lf 11543085063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 117111478853765) (lf 1908841)) (node (node (lf 117108257235077) (lf 105564659515436) (lf 117108257235077) (lf 117108257235077)) (lf 792728653582860428) (lf 8707854109071898083468) (lf 16040911023)) (node (node (lf 120409073901723) (lf 14362001475) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 53332287332425) (lf 572024230805094494))) (node (node (node (lf 872488965) (lf 3309885) (lf 872488965) (lf 872488965)) (lf 93469629776035) (lf 140200551866551) (lf 123710025212121)) (node (node (lf 385055) (lf 14362001415) (lf 385055) (lf 385055)) (lf 97318121808009) (lf 40136939708425) (lf 15638241481)) (node (node (lf 84022336846697872777953286) (lf 1597620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702695) (lf 15101206733) (lf 17248886993)) (node (node (lf 990879889489084556) (lf 14228774996) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115288719541) (lf 123709622493385) (lf 17249067233))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (lf 99517145063557) (lf 292768064666468384) (lf 6913040483)) (node (node (lf 9731940489) (lf 125354526933016) (lf 9731940489) (lf 9731940489)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 13745439023113) (lf 12214460470) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605713) (lf 46734814781461) (lf 679987)) (node (node (lf 14966595743) (lf 16913186902) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 53332555817045) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3195245) (lf 40134925950981) (lf 40134925950981)) (lf 56628540203047) (lf 565315) (lf 61029808365639)) (node (node (lf 10134659219) (lf 17046929534) (lf 10134659219) (lf 10134659219)) (lf 33538393350187) (lf 6241787981) (lf 15906480301)) (node (node (lf 119309428007049) (lf 123157785346106) (lf 119309428007049) (lf 119309428007049)) (lf 106114751733905) (lf 122060287959238) (lf 7986798679)) (node (lf 10625756950164884619280) (lf 173726931304492) (lf 1826911) (lf 3326229)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671490523280) (lf 96114251522628260181950494) (lf 9371954918371161129118)) (node (node (lf 1207006482650996740) (lf 12214255623) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 26940786663433) (lf 8412670172895966150788) (lf 7047274569)) (node (node (lf 7822230218758660702340) (lf 11543371820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1062946280693858444) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 531454995955236886) (lf 48933972287513) (lf 572022031244836926))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (lf 55528357404707) (lf 140200551833759) (lf 123709890961569)) (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 6789194545579406164104) (lf 3837319124235667931144) (lf 1049465172316979368)) (node (node (lf 118207768879251) (lf 14228553812) (lf 118207768879251) (lf 118207768879251)) (lf 12819226795) (lf 14027399313) (lf 1153052362329948336)) (node (node (lf 2214846487) (lf 15435874383) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 1008925627905638600) (lf 17249050817))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (lf 8412526040113757855906) (lf 35738154827808) (lf 6913024035)) (node (node (lf 10805715081) (lf 12483526714) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 876621) (lf 1639370194860736556)) (node (node (lf 396330512580509704) (lf 125356540198966) (lf 396330512580509704) (lf 396330512580509704)) (lf 97318524526761) (lf 396363501956268052) (lf 2072757)) (node (node (lf 12819095703) (lf 16913268832) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 139103322218715) (lf 3178765))) (node (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100616656707747) (lf 1614019) (lf 4353927054535982596134)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 59927477755949) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 7969822186296669536392) (lf 139650460008506) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 999917878962077846) (lf 8523833435)) (node (lf 106113677910169) (lf 35738356244527) (lf 69825498701911) (lf 3326231)))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 1597573) (lf 1597573)) (lf 6644080675) (lf 140200686117051) (lf 53332690051153)) (node (node (lf 112710479126669) (lf 12886007872) (lf 112710479126669) (lf 112710479126669)) (lf 468396903785332744) (lf 98531217785703672605851654) (lf 7047258153)) (node (node (lf 30238247673875) (lf 123156845821996) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 1958095) (lf 16040960177)) (node (node (lf 86322065875085) (lf 17047249022) (lf 86322065875085) (lf 86322065875085)) (lf 101717107859607) (lf 6510288921) (lf 140754603065566))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 9371810785588751483038) (lf 123709622460577)) (node (node (lf 1187857) (lf 2064519) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 110514274869385) (lf 7449960547)) (node (node (lf 100615985488019) (lf 15436513382) (lf 100615985488019) (lf 100615985488019)) (lf 16040583343) (lf 6107603027) (lf 974947)) (node (node (lf 6375596059) (lf 123159530176596) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 6376104027) (lf 3187075))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (lf 8412526040113757855876) (lf 141300197744801) (lf 55531981545509)) (node (node (lf 14027071633) (lf 13423050824) (lf 14027071633) (lf 14027071633)) (lf 129205167038635) (lf 1794253) (lf 139104127639781)) (node (node (lf 101715094462613) (lf 105565599039546) (lf 101715094462613) (lf 101715094462613)) (lf 11879702697) (lf 47834326425623) (lf 138553767657652)) (node (node (lf 35736342749209) (lf 16913317990) (lf 35736342749209) (lf 35736342749209)) (lf 4501284809600976371738) (lf 139103322218701) (lf 3211535))) (node (node (node (lf 92918464454789) (lf 3309935) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 55531042054213) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 3984712917445207425036) (lf 14027432133) (lf 69826438324271)) (node (node (lf 1270064574955216914) (lf 116561118134336) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 3959840787) (lf 48934106603593) (lf 17249050845)) (node (lf 106113677893785) (lf 35738356211743) (lf 69825364418591) (lf 3326235)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (lf 3615787041520735256611) (lf 140200686117039) (lf 436900847076180048)) (node (node (lf 918828891648401540) (lf 1105999) (lf 918828891648401540) (lf 918828891648401540)) (lf 92919941079177) (lf 8486430125394151096454) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 12215287862) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 53331750363153) (lf 16040730801)) (node (node (lf 121506572181645) (lf 125357748158536) (lf 121506572181645) (lf 121506572181645)) (lf 104465954168982) (lf 119311441764505) (lf 140203706269886))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (lf 125905424130211) (lf 35738356260913) (lf 9445746397716005191840)) (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (lf 58827026571307) (lf 128106595147913) (lf 16040960235)) (node (node (lf 7895918115861830975622) (lf 105565330604086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416622125) (lf 6107586579) (lf 1007699)) (node (node (lf 3468267126628559306774) (lf 139652204838996) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 833265998702641304) (lf 14832853147) (lf 3260675))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 1153027620231119008) (lf 486444291670442020)) (node (node (lf 1543675923) (lf 15033663584) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 1925339) (lf 15906676941)) (node (node (lf 119307280507017) (lf 12482895930) (lf 119307280507017) (lf 119307280507017)) (lf 11879686313) (lf 4353827965996922093590) (lf 974903)) (node (lf 53328528744465) (lf 104466155389082) (lf 9298167940976811344076) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 55531042021381) (lf 1071984270166769830)) (node (node (lf 86321931657349) (lf 16912810024) (lf 86321931657349) (lf 86321931657349)) (lf 97318390292645) (lf 13758931085) (lf 16040943847)) (node (node (lf 120407194837147) (lf 16913006656) (lf 120407194837147) (lf 120407194837147)) (lf 12148056213) (lf 6510288983) (lf 2089087)) (node (lf 123708011454621) (lf 34638576148527) (lf 140202833862875) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (lf 8265006124671624773784) (lf 69823216672815) (lf 122610245099679)) (node (node (lf 7379382255801213173892) (lf 11543830572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 125907571875973) (lf 7047274597)) (node (node (lf 117110136316053) (lf 11543273516) (lf 117110136316053) (lf 117110136316053)) (lf 1062946280693907620) (lf 663631) (lf 17114718383)) (node (node (lf 120409073868947) (lf 14362894422) (lf 120409073868947) (lf 120409073868947)) (lf 279253416822489110) (lf 6510288981) (lf 572024230805094462))) (node (node (node (lf 1409359877) (lf 3326269) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 140200551866543) (lf 123710025212113)) (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104984289445) (lf 44535120453641) (lf 15638241449)) (node (node (lf 84023517438318590189256710) (lf 13423247432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819243183) (lf 14027432081) (lf 1153052362330144976)) (node (node (lf 990878240020267148) (lf 14362001487) (lf 990878240020267148) (lf 990878240020267148)) (lf 101717107974313) (lf 123709622493337) (lf 17249067201))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (lf 125906229469349) (lf 35738289143856) (lf 7181475939)) (node (node (lf 10805715085) (lf 16912678936) (lf 10805715085) (lf 10805715085)) (lf 10994736881380318609451) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 18143619768329) (lf 13893025846) (lf 18143619768329) (lf 18143619768329)) (lf 35737416572945) (lf 51132995510293) (lf 549504032302579762)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 53332555767885) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 581699) (lf 61029808365607)) (node (node (lf 10403111059) (lf 12080971816) (lf 10403111059) (lf 10403111059)) (lf 59927477723179) (lf 7315529805) (lf 139104127590605)) (node (node (lf 6789122479188201341064) (lf 125356808634426) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953460905) (lf 999917878962077846) (lf 7986798647)) (node (lf 88521357631641) (lf 173727132655660) (lf 53332690034775) (lf 3211543)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 106115691405495) (lf 9371954918370892693662)) (node (node (lf 86321394720901) (lf 12214919222) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 1630279) (lf 7047274537)) (node (node (lf 7822230220957683957892) (lf 13892943916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1433647) (lf 1712335) (lf 16040960233)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 531458844581478422) (lf 5973385241) (lf 141304358887647))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (lf 24741763391493) (lf 7084410014100092207262) (lf 123709890896033)) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 3837319128084159971336) (lf 1925227)) (node (node (lf 100615985504407) (lf 14362771542) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 15101206673) (lf 1153052362061512880)) (node (node (lf 4228128799) (lf 2064463) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 1008925627905638552) (lf 141304224555201))) (node (node (node (lf 73735) (lf 3195229) (lf 73735) (lf 73735)) (lf 8412490009117514285188) (lf 106115691389105) (lf 7181459491)) (node (node (lf 11879456905) (lf 12886179904) (lf 11879456905) (lf 11879456905)) (lf 129204361732267) (lf 876635) (lf 15906726117)) (node (node (lf 396334361072549896) (lf 126456051843126) (lf 396334361072549896) (lf 396334361072549896)) (lf 106114751783085) (lf 414379549934518292) (lf 1876181)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 4501284810151336230954) (lf 123709890977949) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127004935774371) (lf 1630403) (lf 4353900032388126785574)) (node (node (lf 46730922074117) (lf 13087604776) (lf 46730922074117) (lf 46730922074117)) (lf 59927477723173) (lf 5167947789) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 13087801408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 122060220711062) (lf 8523833403)) (node (lf 123705863954585) (lf 35738356244511) (lf 53332690001951) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 106115691372719) (lf 53332690051105)) (node (node (lf 95118293049477) (lf 1105987) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372936) (lf 98531217821735768159698950) (lf 57731139051561)) (node (node (lf 47830433718291) (lf 125355869110316) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 1712209) (lf 17248936169)) (node (node (lf 121506572230805) (lf 116561655005256) (lf 121506572230805) (lf 121506572230805)) (lf 105015642742935) (lf 5973286937) (lf 140754603065534))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (lf 10773096719422698307588) (lf 9371810785588483047582) (lf 141302345441441)) (node (node (lf 1140957193) (lf 17046757502) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034107016) (lf 114912455614601) (lf 7449960491)) (node (node (lf 118209782145171) (lf 2064564) (lf 118209782145171) (lf 118209782145171)) (lf 8781505959783715651750) (lf 5704933395) (lf 974931)) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 6376087579) (lf 3195139))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 141300197695665) (lf 486445941139456068)) (node (node (lf 14027202705) (lf 1695900) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 1925325) (lf 130307900350637)) (node (node (lf 119307280507029) (lf 12482797626) (lf 119307280507029) (lf 119307280507029)) (lf 12953460911) (lf 52232641372183) (lf 1040503)) (node (node (lf 53328528793625) (lf 17047715966) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 123709890863261) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 46734143692805) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 3984766962290204688396) (lf 14832771277) (lf 69826438291503)) (node (node (lf 1270064576834289691) (lf 117660629778496) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 11289668611578869858322) (lf 5973401685) (lf 141304224653533)) (node (lf 123705863938201) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3195197) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 140200686117023) (lf 436900847076180000)) (node (node (lf 918828892453707908) (lf 1695879) (lf 918828892453707908) (lf 918828892453707908)) (lf 128104447402149) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 30238650327059) (lf 12483723322) (lf 30238650327059) (lf 30238650327059)) (lf 7449468967) (lf 12396576851988690042896) (lf 17248919785)) (node (node (lf 720662262378037388) (lf 126457259802696) (lf 720662262378037388) (lf 720662262378037388)) (lf 101167352037526) (lf 123709622509769) (lf 17249067261))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (lf 99517413499043) (lf 35738356260897) (lf 9445746397716005126304)) (node (node (lf 3288604689) (lf 13087473688) (lf 3288604689) (lf 3288604689)) (lf 32438613270563) (lf 128107668906121) (lf 15906726059)) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416622121) (lf 1744981) (lf 1007667)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 864792845495894168) (lf 14967070875) (lf 3285391))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 1153027620231053472) (lf 486445941139210276)) (node (node (lf 1812127763) (lf 15302099044) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 15906676909)) (node (node (lf 119309428007063) (lf 13893058618) (lf 119309428007063) (lf 119309428007063)) (lf 106114751766673) (lf 4353854988144777674774) (lf 8523800679)) (node (lf 53330676293657) (lf 12550750362) (lf 8265136760400524181660) (lf 3195157))) (node (node (node (lf 110511187435657) (lf 10201653272) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 97926681079912863791333380) (lf 127558852591782)) (node (node (lf 99516339658901) (lf 12081004588) (lf 99516339658901) (lf 99516339658901)) (lf 130303739125925) (lf 15906611405) (lf 17114718443)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (lf 101167217803412) (lf 53332287348761) (lf 69827243663455)) (node (lf 106113677861009) (lf 34638576148511) (lf 123710025195679) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 69823216672799) (lf 140202699579551)) (node (node (lf 7379454313395251101828) (lf 1474567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663461) (lf 8412670172896167502018) (lf 57731273498697)) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (lf 1062946280693907596) (lf 647239) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 531458844581576742) (lf 53332287332377) (lf 572024230804963390))) (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (lf 24741763391523) (lf 140200551866527) (lf 141302345490653)) (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (lf 128105521160357) (lf 57729796874249) (lf 128108474212521)) (node (node (lf 84023517546408279781031942) (lf 1474639) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040468655) (lf 15101206729) (lf 1153052362330144944)) (node (node (lf 990879889489035404) (lf 15033172047) (lf 990879889489035404) (lf 990879889489035404)) (lf 101717107974297) (lf 119311307448473) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 35738289143840) (lf 6778806307)) (node (node (lf 11879456909) (lf 1474716) (lf 11879456909) (lf 11879456909)) (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 59930162339885)) (node (node (lf 18143619751945) (lf 116560447045686) (lf 18143619751945) (lf 18143619751945)) (lf 11215841098488869093392) (lf 414379549934633028) (lf 2072805)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 67624193466427) (lf 1567305453124927564) (lf 3211529))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952352403462) (lf 680003) (lf 61029808136231)) (node (node (lf 84672462880915) (lf 100066832859176) (lf 84672462880915) (lf 84672462880915)) (lf 33538393350181) (lf 5436448781) (lf 130307497500845)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11879653521) (lf 122060287959190) (lf 7986667575)) (node (lf 106113677910173) (lf 1564735) (lf 69825498701915) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 106115691405487) (lf 9371950412022486253726)) (node (node (lf 95117487743109) (lf 12482723847) (lf 95117487743109) (lf 95117487743109)) (lf 216195324652584968) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 1695943) (lf 17248936173)) (node (node (lf 88521223397517) (lf 2064451) (lf 88521223397517) (lf 88521223397517)) (lf 105015777091751) (lf 6510288969) (lf 141304358887615))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (lf 55528357437477) (lf 9371810785588751548590) (lf 141302345474209)) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 8560081976655523119240) (lf 3837319128084159954952) (lf 7449976939)) (node (node (lf 118208171548823) (lf 15033860192) (lf 118208171548823) (lf 118208171548823)) (lf 12819226791) (lf 8265082710607389065360) (lf 1153051262549885104)) (node (node (lf 6375612447) (lf 2064591) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 977398781112287384) (lf 17248821441))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (lf 8412526037914533249156) (lf 141300197744825) (lf 106993846205060452603936802)) (node (node (lf 14026940553) (lf 1278019) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 12175328519692063703106) (lf 16980484331)) (node (node (lf 396334361072533512) (lf 16912924726) (lf 396334361072533512) (lf 396334361072533512)) (lf 11879702701) (lf 990910679573102740) (lf 1876149)) (node (node (lf 14966841503) (lf 16913301604) (lf 14966841503) (lf 14966841503)) (lf 4501284810151336230938) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059377319) (lf 1613893) (lf 4353927054535982366758)) (node (node (lf 1243006692703223812) (lf 109962437656616) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 2213825486369090469900) (lf 7315628109) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 109964048269376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 1777753) (lf 8255266875)) (node (lf 123708011454623) (lf 69823350956091) (lf 69825498701855) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (lf 3422871587) (lf 106115691372703) (lf 53332689952801)) (node (node (lf 112710479093893) (lf 1597575) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277356552) (lf 127008023060679) (lf 7047028777)) (node (node (lf 30238650343447) (lf 16912842796) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 53331750395977) (lf 17248936145)) (node (node (lf 121506572230797) (lf 117661166649416) (lf 121506572230797) (lf 121506572230797)) (lf 855785096552431766) (lf 123709622509781) (lf 140754602934462))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 9371806279240076607646) (lf 9445746397716005191888)) (node (node (lf 2214731785) (lf 12080840728) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 128107668906183) (lf 7181459499)) (node (node (lf 118209782210711) (lf 17047126142) (lf 118209782210711) (lf 118209782210711)) (lf 1450033) (lf 6107619411) (lf 974899)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (lf 864792845495992488) (lf 4501428942933745877018) (lf 3227907))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 869299194036617376) (lf 486445941139456036)) (node (node (lf 7674638256168252833928) (lf 14228357204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 1794243) (lf 139104127639725)) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766697) (lf 4353854988144777773126) (lf 974951)) (node (lf 53330676293663) (lf 12752216234) (lf 139103322218653) (lf 3260687))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 127005338427555) (lf 55530236715013) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 3984766960640735870988) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 12416622757) (lf 48934106603545) (lf 16980484317)) (node (lf 106113677893777) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3277089)))) (node (node (node (node (lf 873787397950718084) (lf 3244349) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 105015911309487) (lf 436900846807679008)) (node (node (lf 253969) (lf 14227767303) (lf 253969) (lf 253969)) (lf 101716168335497) (lf 1646665) (lf 15638257833)) (node (node (lf 47832446984211) (lf 12886376512) (lf 47832446984211) (lf 47832446984211)) (lf 7449600047) (lf 12396644407632502292496) (lf 15906709713)) (node (node (lf 8117288054694580748428) (lf 16913072200) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855785096552431766) (lf 123709622509721) (lf 141304359002337))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 35738356162593) (lf 9445746397715736690848)) (node (node (lf 5436088337) (lf 116558433779736) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 1253401) (lf 13087719478) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 51132995625029) (lf 811091)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 864792845361676440) (lf 122060556427418) (lf 3293443))) (node (node (node (lf 22541666164741) (lf 3342691) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 9445602264933327044768) (lf 1062977070777794724)) (node (node (lf 3422740499) (lf 15436316774) (lf 3422740499) (lf 3422740499)) (lf 1053944579064422562) (lf 1679437) (lf 16980484301)) (node (node (lf 119309428007061) (lf 116560715481146) (lf 119309428007061) (lf 119309428007061)) (lf 12953460909) (lf 122610110881991) (lf 8523800663)) (node (lf 53330676293649) (lf 35738222026797) (lf 9298167940976811344028) (lf 3227925))) (node (node (node (lf 110512261177481) (lf 1278087) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 117111747322053) (lf 1071984270166769830)) (node (node (lf 117108525703317) (lf 100067101294636) (lf 117108525703317) (lf 117108525703317)) (lf 130303739125901) (lf 14832738445) (lf 16040943791)) (node (node (lf 120407060603027) (lf 13423370312) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 5973401673) (lf 69827243663423)) (node (lf 123705863905425) (lf 69823216705591) (lf 140202833862871) (lf 3326245))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 8265006124671624741008) (lf 96114251527134608856825886) (lf 8265145767599913156766)) (node (node (lf 1155085) (lf 1474695) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 8412634141899923931268) (lf 57731273498665)) (node (node (lf 117108525670533) (lf 109962706092076) (lf 117108525670533) (lf 117108525670533)) (lf 1062944631225090188) (lf 778319) (lf 140203773485231)) (node (node (lf 981886983952629915) (lf 15302418532) (lf 981886983952629915) (lf 981886983952629915)) (lf 531458844581576726) (lf 5973385289) (lf 572024230268092478))) (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (lf 55528088969251) (lf 140200551833775) (lf 123709890961617)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 128105521225897) (lf 3837319128084159971396) (lf 15638012073)) (node (node (lf 100615582834835) (lf 1695924) (lf 100615582834835) (lf 100615582834835)) (lf 11745452199) (lf 123709085524113) (lf 1071986469257216176)) (node (node (lf 1302559) (lf 15302516836) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 123709622395033) (lf 17249050849))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 35738289045536) (lf 7181492323)) (node (node (lf 14026940557) (lf 12215091254) (lf 14026940557) (lf 14026940557)) (lf 96218878664867) (lf 8560262142083443753096) (lf 1639370194860933196)) (node (node (lf 396334361072549908) (lf 117659958689846) (lf 396334361072549908) (lf 396334361072549908)) (lf 11215908654132681342992) (lf 414379549934632980) (lf 2072789)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 67624059232299) (lf 1567303803656110156) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (lf 96218610196643) (lf 811075) (lf 4353927054535982596166)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 59926672416805) (lf 6241755205) (lf 139104127393965)) (node (node (lf 7969822190145161576596) (lf 16912957498) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953460881) (lf 118761685827734) (lf 8523833451)) (node (lf 123705863954589) (lf 35738356244535) (lf 53332690034719) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (lf 3422855203) (lf 106115691405471) (lf 1843297)) (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277372964) (lf 98530627489893313900199942) (lf 7047258185)) (node (node (lf 17044108140563) (lf 117659287601196) (lf 17044108140563) (lf 17044108140563)) (lf 3288719399) (lf 1827023) (lf 16040960209)) (node (node (lf 121506840682651) (lf 2064579) (lf 121506840682651) (lf 121506840682651)) (lf 105015777091735) (lf 53332287234073) (lf 140203773386943))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 9371810785588751548574) (lf 141302345441489)) (node (node (lf 927837191354318982) (lf 2064391) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118005452542083208) (lf 119310502125765) (lf 7315742763)) (node (node (lf 118209782161559) (lf 15302295652) (lf 118209782161559) (lf 118209782161559)) (lf 16040452263) (lf 5839167571) (lf 1007735)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 1794139) (lf 1157564759124213952))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (lf 8412526040113556504708) (lf 141300197744817) (lf 1876069)) (node (node (lf 11879587985) (lf 1597596) (lf 11879587985) (lf 11879587985)) (lf 129204227498147) (lf 1679555) (lf 15906726061)) (node (node (lf 84122774184073) (lf 139650191573046) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783081) (lf 1761367) (lf 1745077)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 4501284810151336165402) (lf 123709890928797) (lf 3162383))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 55530505183301) (lf 131407277777095)) (node (node (lf 86321931657363) (lf 13892911144) (lf 86321931657363) (lf 86321931657363)) (lf 3984766962290204688420) (lf 7315496973) (lf 61030076833839)) (node (node (lf 1269787) (lf 13893107776) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 53332287348821) (lf 8255135803)) (node (lf 88521223381137) (lf 35738356211759) (lf 69825364451415) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3309875) (lf 1335443) (lf 1335443)) (lf 6644097059) (lf 140200686117047) (lf 53332555735073)) (node (node (lf 112711552966797) (lf 13422878792) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824421) (lf 7896134315035445444742) (lf 15638257893)) (node (node (lf 47830836387863) (lf 139649520484396) (lf 47830836387863) (lf 47830836387863)) (lf 7449468971) (lf 53331750395921) (lf 17248936113)) (node (node (lf 121506840682637) (lf 123158724870216) (lf 121506840682637) (lf 121506840682637)) (lf 104465954168998) (lf 119311441764553) (lf 1153061708313116862))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (lf 99517145063587) (lf 1581121) (lf 8302034753247350751392)) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 119310502125705) (lf 4501501009324950700074)) (node (node (lf 6715326495144419672198) (lf 102266795671606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 26941189365801) (lf 5839151123) (lf 1007715)) (node (node (lf 6375858207) (lf 16913170516) (lf 6375858207) (lf 6375858207)) (lf 864792845495992472) (lf 14967087323) (lf 3252619))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 1153027620231119024) (lf 468429893160960036)) (node (node (lf 1204243) (lf 14362574934) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 1925315) (lf 16980484325)) (node (node (lf 119307817394327) (lf 109963645616186) (lf 119307817394327) (lf 119307817394327)) (lf 97318390276241) (lf 4353854988144777773078) (lf 974935)) (node (lf 35736342700049) (lf 12752216218) (lf 139103053652125) (lf 3293455))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 55531042086981) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 3984766962290204639244) (lf 15906480325) (lf 13503584176538449985582)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 12416622741) (lf 53332287348809) (lf 140754468831452)) (node (lf 123705863938193) (lf 69823350956063) (lf 123710025195735) (lf 3326241)))) (node (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 105015911309471) (lf 436899747296051232)) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (lf 128105521160359) (lf 44535120453701) (lf 128108608430249)) (node (node (lf 47832447049751) (lf 1474627) (lf 47832447049751) (lf 47832447049751)) (lf 4058562945784431853606) (lf 14027432137) (lf 15906513073)) (node (node (lf 990879889489084564) (lf 139651399532616) (lf 990879889489084564) (lf 990879889489084564)) (lf 104465886920854) (lf 119311441666201) (lf 141304359002305))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 35738221944865) (lf 9445746396616225063072)) (node (node (lf 5436219409) (lf 117657945423896) (lf 5436219409) (lf 5436219409)) (lf 58827831861283) (lf 7969930299079227113608) (lf 130857723322538)) (node (node (lf 18143619768341) (lf 109963377180726) (lf 18143619768341) (lf 18143619768341)) (lf 26941055115281) (lf 51132995624981) (lf 811059)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 1810525) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 1153027619828400288) (lf 1892455)) (node (node (lf 3025491222364862709779) (lf 2064540) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1417261) (lf 5436448837) (lf 16980484269)) (node (node (lf 119309428072601) (lf 117660227125306) (lf 119309428072601) (lf 119309428072601)) (lf 11879686289) (lf 122609976533143) (lf 8523800631)) (node (lf 10625612834976808763408) (lf 173727132655674) (lf 9298167940976408625308) (lf 3277077))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707362447494) (lf 112713432342661) (lf 130857387475110)) (node (node (lf 99516071190661) (lf 102266124582956) (lf 99516071190661) (lf 99516071190661)) (lf 130303739076749) (lf 15906480269) (lf 17114718439)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 5973401625) (lf 69826438225983)) (node (lf 123708011454617) (lf 69823216705583) (lf 140202833862815) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27564d785791361 0x22fe2bc8591117d 0x275e4dd857d132d 0x275c2bc858d1329) (w 0x155c3a0838693af 0x47c2f583f113b3 0x4642bd855893b7 0x1cfc1c249dd8eca)) (q (w 0x724efc25d0cd2 0x11c42a244d789ae 0x258e4ab896312ba 0x278634e82710561) (w 0x278e11b82410039 0x2ba4f2c7030f25 0x1e524f3c1f703ce 0x21dc40749e98f42))) (q (q (w 0x27ae05183450f9e 0x1efa4f6c3b308bd 0x1caa4f7c0090f82 0x20e24f8c52b06ca) (w 0x2426687b510ea 0x27d6086838693e7 0x243dac7b70f69 0x1ecc43c87d08f6f)) (q (w 0x92a4fbc0090146 0x19524fcc00d002e 0x27f632089fb845a 0x248a4ffc08f0611) (w 0x14ac31d4a018e92 0x28160ed84449407 0xc24182821d05b9 0x277e3b189de940f)))) (q (q (q (w 0x116a504c25d0709 0x87c1404a0b86ba 0x283e04780d4941b 0x1f62508ca011339) (w 0x20cc3ecc0a30f82 0x285635189989427 0x1f0a50bc17707ad 0x28c03687cf10ee)) (q (w 0x286e345899a9433 0x234250ec1fd015d 0x9743344a1f81f6 0x70c07181369443) (w 0x2896332828e9447 0x4e2513c10d01c9 0x28a61cb839b0392 0x1f44515c879106d))) (q (q (w 0x1e12516c0a3099a 0xd8c3954a2f87fa 0x28ce3a789b69463 0x28544764a358e92) (w 0x28de350892e942b 0x25564aa888f0039 0x278e4be889713c5 0x28e644f89a1015d)) (q (w 0x24724bfc97f0039 0x201a51dc3b10766 0x3cc0b4480790f2 0xd8c4804a3d8b4a) (w 0xeb4154490186b2 0x1faa51fc355047a 0x29063f187eb90f2 0x1522521c4950cf5))))) (q (q (q (q (w 0x291e2b98a458a5e 0x131426184f10911 0xac410d824e89e3 0xd3c057424f8566) (w 0xd3c13682b09493 0x293620983949497 0xc8c527c1bf015d 0x294e134839494a3)) (q (w 0x2ba526c26d1499 0x11ac2614a55881e 0x296600e8a5788d2 0x195a52dc4170f25) (w 0xe6a52ec6410d06 0x6fc22b4a5f84d2 0x8f41594a6188be 0x12542b34a6386aa))) (q (q (w 0x299e37f879294cb 0xe62534c271055d 0xd641594a6b8852 0x8e41574a6d847a) (w 0x29c619480ae94df 0xe62539c26d015d 0x86c1594a758816 0x106c0574a778562)) (q (w 0x169c31f4a798832 0x29ee2ea81f30a4a 0xbb417b86af0589 0x9b420e839494fb) (w 0x2a0621183d494ff 0x29c2541c4210731 0x29c61eb83db037e 0x17a43c241bb8376)))) (q (q (q (w 0x29562068a54950b 0xe623e0c7c1107d 0xb341ed4a87883e 0x2a2e04b83009513) (w 0x1e74546c5fd0f29 0x2a462928636951f 0x2ba549c36308a9 0xf4254ac423084a)) (q (w 0xf744b346b58d6a 0x2a6620e83d4952f 0xc0a54dc8370999 0x5ec0724a9d8dbe) (w 0x2a8624a856a953f 0xac2531c3ad14c5 0xb2454c4aa3865a 0x5dc20f83d69533))) (q (q (w 0x2a9e54c80af154b 0x2aa63af83fd070d 0x1e12555c08f154d 0xf2a556c7350e76) (w 0x1cbc3c343cb8ed6 0x2e425347878f12 0x14bc2ab47898952 0x71c2dd8608955f)) (q (w 0x1ab435886529563 0x2dc05a84469567 0x80c0528208956b 0x126c34f84968407) (w 0x2ade43c87b28413 0x299255cc6410ca9 0x20d42664abb825e 0xc9405747b18f62)))))) (q (q (q (q (q (w 0x14a40574325819e 0xd9c1a980ae906b 0x1d424084c2957b 0x2b061a880ae957f) (w 0x1c8a561c6f90ce9 0x21bc4134ac58d9a 0x102605184090faa 0x7ec1b083b308b9)) (q (w 0x9240078250904f 0x94620583d68493 0x2b1e12e868d0521 0x1a1c564c25d051d) (w 0x13402783889597 0x28263b18a08959b 0x2872567c12f0735 0x4340a34a1d83d6))) (q (q (w 0x19c2c9814895a3 0x2b560e1818895a7 0x2b5e193821f05b9 0x2b6612c83f90709) (w 0x19aa56dc0970611 0x1eec41d4add84a6 0xf7422147bb899a 0x2b7e11582949077)) (q (w 0x1cb2570c269072d 0x5541544ae38d4e 0x2b9e1b1872c95cb 0xe62574c0970349) (w 0x532575c12f0756 0xe5a576c58900ce 0x4bc1cc4aef87ca 0x2bce238854a95e3)))) (q (q (q (w 0x2bca57ac4711489 0x1cf42a44af38b02 0x38c56a4af78cae 0x16140ed814695ab) (w 0x2bee129828e95f3 0x194a57ec12f0acd 0x14bc2a24aff8c82 0x20e641c84cc9603)) (q (w 0xe6a4a7c759129d 0x122c33d4b038266 0xf9c5044b0584a6 0xf941cc4b0786d2) (w 0x151a585c10d1613 0x9c41cb4b0d8a5e 0xda41f38384961f 0x2c4e3738ada9623))) (q (q (w 0x28c42088770f9d 0x25c1834b158a36 0x71e0e38188962f 0x199a58cc33d0891) (w 0x1f440514b1b8c82 0xd6c1a580ae8fa3 0x2c76246866a86b7 0x2c7e08c8765070d)) (q (w 0x19aa590c2691451 0x11c457f4b2384ae 0x45408889f695ff 0x2c9e39c8546964b) (w 0x27ca594c4950ce9 0x130a595c6470c92 0xf941cf4b2d80fe 0x159425b856a965f))))) (q (q (q (q (w 0x2cc6193839e896f 0x293a599c6bd0e4d 0x293e1cd8399065a 0x133259ac253073d) (w 0xeb41bd483f907e 0x29361d38a4c966f 0x52259cc6ff0ce9 0x4342ac4b3b8222)) (q (w 0x2cfe03f82b0967b 0x20b25a0c30f0709 0x7bc0d2482d90ea 0x178c2aa4b43811e) (w 0x1f41584b458a6a 0x1c0433b4b4786ca 0x5ec0cf426f84de 0x2d2e16682209693))) (q (q (w 0x15925a6c6bd05b5 0x2d460868b4f8bc2 0x1772447c88f015d 0x117a2eec5df09a2) (w 0x16c14645df86c2 0x2d5602d829096a7 0x15625abc4d90bb1 0x1ce42a24b598a5e)) (q (w 0x2d7603c80d496b7 0x2d7e2138429015d 0x23b2524c3611491 0x1a2447b4a1b9436) (w 0x2ba50dca1b0d2a 0x12f25b0c4150826 0x155a5b1c4f509e6 0x7240574b65821a)))) (q (q (q (w 0xf94375878296cf 0x2dae136839696d3 0x29ca5b6c12702c5 0x29ce1cc83970256) (w 0x2dbe39e85410cad 0xf525b8c1c901c9 0xb3c35f4b7385a2 0x14bc2b9854496eb)) (q (w 0x1bec367872896ef 0x1a6c37f872a96f3 0x1226234848896f7 0x283a5bec6e10e51) (w 0x17a44af4a0f8a52 0x251a4b0c96112d2 0x26ea4b4c7570eb2 0x17625bfc5830ae6))) (q (q (w 0x1d4c4a74b8189f6 0x19f6375867c929f 0x1f525c1c5530cd5 0x16c0b247d590de) (w 0x15a624a8568970b 0x2e1e05380a50869 0x1fca5c4c6eb0ced 0x77c3f9c7cf10ee)) (q (w 0x21bc40841df8146 0x186424f85549717 0x1fce3f980a2893f 0x1f0626687c10fed) (w 0x15123fbc5e10c31 0x23c5034b8d96de 0x13cc27d8728971f 0x2e4e37d87929723))))))) (q (q (q (q (q (q (w 0x223a5cac07f02d9 0x15c1ca488f92b6 0x4bc2b14b9780aa 0x2e6638187288ac7) (w 0x2e6e02a8057073d 0x2e7627d84fd0609 0x11625cfc1350731 0xec04d4ba18752)) (q (w 0x1e45ae816d09fa 0x204443787f49747 0x2e962d38a909023 0x1bd441b887910d1) (w 0x2ac2164837899a 0x17843c2442d885e 0x243da87ec885f 0x1ec50747b582e2))) (q (q (w 0x283e16683d48fdb 0x21725d3c2c907a9 0x2432687bf1052 0xd7c1a680ae8c9b) (w 0x18ec38c8796869b 0x5ec1eb47bf8bfe 0x2ea6099839890bb 0x29425d5c73f0ca9)) (q (w 0x11c432d4a51819e 0x2ebe2f08798975b 0xa425d8c2cf0605 0x11c42544bb384ba) (w 0x1ece3d98008976b 0x28ae2668a2b10a5 0x2ade0048ab70fc5 0x1f540514bb78246)))) (q (q (q (w 0x2cb25dcc7e70fab 0x4642ab4b2d892a 0x19043344bbb8a5e 0x288e02a8a22977b) (w 0x2d32558c50f1561 0x11ac24c4b4d8656 0x1c2628887088933 0x126a24bc46b092d)) (q (w 0x143c305449b88d6 0x181e28786068c17 0x121a306c50f0c19 0x11a4242448788d2) (w 0x18262878608890b 0xa024eacb7f13a9 0x15c13d428180ae 0x9f602b827c84f7))) (q (q (w 0x283213fc05704fd 0x15409b4a0d864e 0x4ee02a813a826f 0x14b209cc0550271) (w 0x14c041450b8a16 0x20602980808107 0xc92042c0530109 0x10843cc43258a22)) (q (w 0x9be34e826e8a23 0x492091c04d0245 0x140c28e4125809a 0x123e028848e8a3b) (w 0x124a248c0510921 0x12c034449380a2 0x1ae025806a80d3 0x17ca036c04b00d9))))) (q (q (q (q (w 0x141c2fa452d8a0e 0x17d628486f48be7 0x146a23dc46108f5 0x142437b451b8a06) (w 0x98e02782628deb 0x992090c04d0241 0xe9c5254265809e 0x292e1b48aa88def)) (q (w 0x2ae2104c46b0411 0x169455f4aa98d06 0x2afe3538b469573 0x28625a3c5751775) (w 0x1a1c4fe4a198096 0x13c652b84f093fb 0x2c32056c0ad0375 0x119c59541bb8ae6))) (q (q (w 0x20de284883694af 0x2c924edc76513b5 0xeac5394b25809a 0x127e2bb849e94e7) (w 0x223dcc7b90011 0x1f4c05140098f7a 0x1f3e3e780a28f7b 0xdca051c7d70145)) (q (w 0x20f42664373902e 0x1f4e43b8850899b 0x1f3a3ebc8771009 0x21e43e547cf90ee) (w 0x1f6e43c87da8f97 0x212a402c8791035 0x21e4430481790f2 0x1ece43c87b29037)))) (q (q (q (w 0x20c241ec8791535 0x21d43ee483190ea 0x1f9643a87e48fbb 0x21b2400c8751001) (w 0x21bc3dc484b90de 0x2642c80088f73 0x1332051c8590145 0x20a43e344cd90b2)) (q (w 0x1f3641487cc8f8f 0x1fa23f0c8290fc1 0x20a43f847e99052 0x1ff641487fc8fe3) (w 0x2052406c8291019 0x20a441148159052 0x11a6234801c9047 0x72267c4cf0039))) (q (q (w 0x135400e446b88d6 0x20a64be801c89ab 0x72428c9050039 0x264400e485991d6) (w 0x21b64c3801c90c3 0x72437c8cf0039 0x260c00e48759316 0x21e6490801c90ef)) (q (w 0x72467c96b0039 0x22ec00e48eb927a 0x24164c7801c9177 0x136a00ec9850039) (w 0x4426d40198032 0x6e00d84da8023 0x123a26dc89509b5 0x118c248448f88c6)))))) (q (q (q (q (q (w 0x124e23184928923 0x1242247c505091d 0x141424944918a0a 0x126628684988927) (w 0x126a24bc50d092d 0x15c506449b8a1a 0x11ae02c846a912b 0x82226dc89b09b5)) (q (w 0x225c41442098a1a 0x20a644188508a1b 0x2182428c87f10b1 0x22ac43648599166) (w 0x21b643e886e90c3 0x21da437c8ad10e9 0x227c4bf48759146 0x21e6443887890ef))) (q (q (w 0x23aa43ec891119d 0x21ec45d487f9116 0x220e458890490f7 0x2d1a00ec8a70039) (w 0x2a405648978eca 0x6c008824c8153 0xc1418086cf0db6 0x226e00c8876815b)) (q (w 0x1d0a44fc18309a9 0x190c3a148a38c8a 0x22ee03880d4915b 0xf62467c42107a9) (w 0xf5a475c177083e 0x5fc128489f913e 0x1ec29480d4920b 0x24f638286be9243)))) (q (q (q (w 0x25ae29587a10c7d 0x4ea4bec08f0601 0xe124bfc1c301c6 0x8b414a49838ebe) (w 0x261e3608654930b 0x262e2828a130925 0x263e12a82250521 0x1e524c8c2551649)) (q (w 0x9644c84a0d8bc2 0x226e00d889a9323 0x2a6e00d801910d9 0x2cae00d801912a9) (w 0x292c5bfc9910709 0x2eee1fe875f06d2 0x48a41dc33d1075 0x290606d81711482))) (q (q (w 0x2efe00c801b1051 0x6940d080f50311 0x2f0e3498bb49783 0x17d25e2c6d50d7d) (w 0x1acc5e3c0a310e2 0x1dac3c183d1062e 0x14b43f8885a862f 0x5c23f8c5b302e2)) (q (w 0x4443e485b8b66 0x21e25e4c01b0032 0x2f2e00d80190022 0x21825e6c5330a8d) (w 0x445df4bcf8032 0x37a485c90b0dba 0xa4206fc5330222 0x192410c4bbf80ba))))) (q (q (q (q (w 0x7640a64bd18576 0x17b45164bd380c6 0x1b7c3bb4bd58bca 0x7140e685bc97af) (w 0x11643a483b897b3 0x2cae0088b2a97b7 0x1a4c5eec47115ed 0x1a1c320866a97bf)) (q (w 0x12425f0c76304ba 0x2a125f1c7bd1062 0x14545ea4a858eba 0x170c41f4be58a32) (w 0x2fa64f78be78b82 0x195a5f5c4710cad 0x1dac5424bed88da 0x2fc6196827c97df))) (q (q (w 0x6c008801910fd 0x11c425649439286 0x2f2e4938bca97e7 0x2fd63b583ed1509) (w 0x1b4637186d11795 0x146c371c7b11081 0xfd41fb87bc97ef 0x122c375867497f3)) (q (w 0x134025814897f7 0x2a6e0088a9a97fb 0x2f222c4c58917bd 0x4341cf496f92de) (w 0x10541ad4bc984a6 0x1f225ffc45f08b2 0xbbc04482bd0f62 0x17842ab4c0185ee)))) (q (q (q (w 0x226e008889a9807 0x301614782530ced 0xe7a200c4010f09 0x151a226c39b089a) (w 0x1e4a603c5310b82 0x302620b845b0e22 0x1872605c80104c9 0x105455e4c0d8a36)) (q (w 0x6c00c8850981f 0xfb43c248518022 0x214647788509823 0x14cc3a186510a91) (w 0x1946113822f0f66 0x23be2a484790f65 0x89c3228b6f0e85 0x30563d4891c9827))) (q (q (w 0x305e3b585ed0801 0x1e02609c36f1825 0x1ed260cc5090a0e 0x6b43c247b581b6) (w 0x139c23d41ad8356 0x1ecc29985470a92 0x306e3e787d11056 0x10063b581b50801)) (q (w 0x4922d9c5b30f69 0x14bc29987b5956e 0x17042f285b4956f 0x17a409245b58a62) (w 0x1d0c3208316983b 0xdc429980db1836 0x1f543f38125000a 0x534223805d0676)))))))) (q (q (q (q (q (q (q (w 0x76c5fa8af915da 0x307e1f6876b1832 0x308629885b10a8d 0x307c611c7a71259) (w 0x162c3a9891f110a 0x7440da8146984b 0xd0c0eb8446984f 0x1e146138c249853)) (q (w 0x1d4c1f68c290ed6 0x2f145e54c258b16 0x21e41e8817d056a 0x2f160b7820b06de) (w 0x2bc0e281c30731 0x1dac60c87d10616 0x30ae4938885110e 0x1ecc61585ed1845))) (q (q (w 0x23c04b8093178a 0x3a407581a5033e 0x23ec6148c2501ce 0x1bac442891f118a) (w 0xef441d87850f06 0xdf460a843707da 0x51a5e2c7530ed6 0x308e3b581ad0802)) (q (w 0x1f443f58171062d 0xe14610811104b2 0x1e141b48a4b1412 0x306460a83ed184a) (w 0x1d4c6118bfd0ed6 0x214c2964c258b16 0x24743d5892c9857 0x18c5e9814d03ae)))) (q (q (q (w 0x3052612c58b184a 0x247c1fe8bbb1852 0x2f1461280eb1232 0x2f163a9876b1832) (w 0x305619d83e90885 0x744612c3eb0889 0x2f143cd8934985b 0x11942308548978b)) (q (w 0x30c6610852c985f 0x1dac1fe8b1f0f0a 0x30d650483169867 0x30de3b58c1907fa) (w 0x1d0c23b86431079 0x142998c1b0a92 0x5c261cc7d1185e 0x30cc1324c3b8fd6))) (q (q (w 0x2eea619c7ff10a6 0x307c0a68c3d80ba 0x2ff43b58c1903b6 0xfb46148c2f1846) (w 0x151c27385c4983f 0x215c296852f148e 0x30843e787d51092 0x1eec42685c49093)) (q (w 0x291c2a384e70b8b 0x1522426cc2f0a5e 0xa5261fc54709ce 0x1eda620c05d0062) (w 0x17cc3a1811306de 0x146c23d861d0c86 0x30bc2a48c3f107a 0xf9c5bf4c43980e))))) (q (q (q (q (w 0x1d042978533024a 0x310c3b6883c96ff 0x215c3f38b7f187e 0x1f543de882b1082) (w 0x301c61787cf0fa2 0x141c30e4b7f83b6 0xfa42234c438a06 0x11ea623c33b188b)) (q (w 0x20ac624c36f1146 0x312e41f87b113de 0xf8a35ac6b50e85 0x313641189ef0576) (w 0xf42410c0091041 0x313e1b7876d057e 0x211442187b7107a 0x17cc30e4c518a36))) (q (q (w 0x1f5442088570a36 0x162c5768c470f9e 0x1740a64c4783b6 0x138426f854a98a7) (w 0x315e28d861e98ab 0x3166026804b0295 0x186a62dc6490cd5 0xc4c3c14c5d8b82)) (q (w 0x31861f6883a98bf 0x318e14a8145088d 0xa4a5e2c7491789 0x1712632c28f004a) (w 0x30842a38c67987e 0xd0c19d87d098d3 0x1ac4309883d088e 0x14cc3a18547187e)))) (q (q (q (w 0x1d2445a4c6b86e2 0x31be111828e98db 0x5325e2cbc518d9 0x31ce0318c7183ae) (w 0x246a59ac3e51669 0x6cc0a34c758e92 0x195263cc1d318ef 0x5041494c7b844e)) (q (w 0x31f612a836b0712 0x31fe20284030fa1 0x1e4a5e2cbc518e9 0x1d6448c4c8187ca) (w 0x1b9c36a8bca9907 0x4341cc4c8591f6 0x322663088fa990f 0x2bdc02e84eb1801))) (q (q (w 0xcf4116829505ee 0x2f2c47d85af07ba 0x24bc36686dd0dbe 0x30bc3608c73124a) (w 0x221c55e4c018b16 0x106c38887910a1e 0x30241dc8bdb08be 0x1d2449a8c01123a)) (q (w 0x24ba287c7450eee 0x1d243a2850f0d22 0x2f6e292863a8a1f 0x24ba600c757155d) (w 0x1bfc4984c098dae 0x16ec11687911552 0x1b7436f8bcb11f6 0x67c3608c090d9a)))))) (q (q (q (q (q (w 0x1d2449a88c50eee 0xbc2287c50f01ce 0x1f3419b82b70112 0x2f4c41e883f0fa2) (w 0xa3a3e6cbfd0b82 0x20043ec8265067e 0xffc2fa886b10e6 0x31a43c0878507fa)) (q (w 0x191432185470f9a 0x195423b84790e7a 0x30641168af71552 0x30bc5fe8c230ed6) (w 0x2f3a3e6c58b0ea6 0x269c36e801b0022 0x2f3e290863a934f 0x1b7c60487cd11f5))) (q (q (w 0x1f363a487770d82 0xa52645c6dd12dd 0x190c6254c8d867e 0x2dbc32a847708e2) (w 0x23ec2d7822d0cb6 0x1b3436e86df1796 0x1d24442891f1812 0x1dac60c87770d82)) (q (w 0x1d4c3e680eb01d2 0x269e36b89a68f9b 0x1a443bb87491811 0x1dda287c50f0f9a) (w 0x143c63a47cd8dba 0x1d14460450f978a 0x143e2878c6c9183 0x24a244dc9a11135)))) (q (q (q (w 0x143e28789a1946a 0x6c00880191105 0xdc43db4bc5935a 0x324620b8398991f) (w 0x2c941c34c938742 0x3a40878146992b 0x324c4a6410f8b16 0xe1a649c10d022a)) (q (w 0xe844a643fb87f6 0x325e1f283fd08aa 0x25e264ccbc90525 0x30fc4e98c470f46) (w 0x22bc39987530eae 0x311e2c58c071356 0xfa464dc05d16fd 0x2be42238aed029a))) (q (q (w 0x32765e981db183e 0x323e1138c8f0ca1 0x24543c1835d192d 0x190c32a86c30d5a) (w 0x263457b8477107e 0x323a64fc76b1356 0x1ef43e88c9f045e 0x26ac4c688af0fb2)) (q (w 0x1a6c5944c9f8ed6 0xa4c0338ca1933a 0x1bcc18d89c113a2 0xffc3c18bef0dd6) (w 0x1e8c4e9876b193e 0x2f4c6238c9d12f2 0x162c4d588af180e 0x1d043288852993b))))) (q (q (q (q (w 0x21341478c690a5a 0x3084424831b0de2 0x1dac1f687850f06 0x25e44e98c730ea6) (w 0x32744e487ad0f42 0x162c4d5898d115e 0x94c071839e909b 0x82c11382191106)) (q (w 0x18c1328292993b 0x1edc3d987bd0ffe 0xf0c48a8093193a 0x111c1ee83e507d2) (w 0x1e8c4bc81db0892 0x1d643aa89d3129a 0x22bc39a87310ea6 0x20fa132c9ab131a))) (q (q (w 0x195c3b6876f08ee 0x1edc32282271826 0x31121e1c7d90f7a 0x31bc1bd47ff83b6) (w 0x25343c183a10636 0x274c3b58bbb07fe 0xf0c3ff89790f46 0x39c4d5898d115e)) (q (w 0xeea1ffc0eb01d2 0x2cbe21b8c29165e 0x325c3b583690799 0x113422989d3129a) (w 0x2cbc4bc83e30f46 0x4341bd87b7103a 0x88c113822d04a6 0x76414a82930296)))) (q (q (q (w 0x22bc13283ff00c6 0x3ac074858b131a 0x237c0cf816f034a 0xa4a132c0e71186) (w 0xf0c0a283ff8636 0xfb461484470f06 0x25e44e987530ed6 0x9944e487ad0f42)) (q (w 0x22bc42680e901d6 0x99646189ab131a 0x994226c74d1399 0x2bb464d814c84cb) (w 0x76c57c833b183e 0x325c62f445397a6 0x1e8c4e9876b193e 0x2f4c623845312f2))) (q (q (w 0x162c4d588af180e 0x21243c24453866a 0xcec3a9876b07da 0x1e844bc89d318e6) (w 0x26ac45789c90f5a 0xcf448a484d8b16 0x2134229844c965f 0x213623b86c888a7)) (q (w 0x195460fc657057e 0x1edc5af8227193a 0x1ef4047809310be 0xd0c19d89150f9e) (w 0x25343d18979067a 0x1cc43a9875913a6 0x26ac4c688af0e6a 0xf0a622c8b1135a))))))) (q (q (q (q (q (q (w 0xb02623c3430676 0xcfc1f183cf0d66 0xc4c404881d0f7a 0x325c60987830f6e) (w 0x25e43d189d30ed6 0x26344578c45188e 0x5bc46f83351356 0x237c0cf81a5089a)) (q (w 0x114c07380e901d6 0x99649988c304ca 0xf3e1f581d1088d 0x31421f1c7531845) (w 0x186c30e805d09c2 0x43c576814d035e 0x301c63c8af9184e 0x1e8c4e4897903a6))) (q (q (w 0x22bc1f189d30f42 0x2742c589ab131a 0x1c0c13c833288a7 0x25344e882b516be) (w 0x1d643aa83d113a6 0x26b439a872f0ea6 0x15043294c239162 0xb0435786430d6a)) (q (w 0x150c62b454187a2 0x2cc235ac47708e2 0x1b040a58303021a 0x195c32982230516) (w 0xda44a684270d6a 0x202442285410e7e 0x26344578c130f6e 0x245419a80eb01d2)))) (q (q (q (w 0x1ad42e185448a83 0x24f2404c8451072 0x6436089d10596 0x220c32a825702fa) (w 0x1edc10582270432 0x1db43b783c71012 0x150439d87370e72 0x263445787a11392)) (q (w 0x3ac07489ad1356 0xf1e48a816f11be 0x27044ce859b1521 0x52c2f085f100ce) (w 0x1ebc3b584010f0a 0x2bc61183c713a6 0x245404b808f0126 0x20ec2228335139a))) (q (q (w 0xfac0e883cf0e9a 0x162c45889ad086e 0x24cc0d3809d0142 0x237c0cf816f034a) (w 0x230c132845301ce 0x274c3a98c16878f 0x25e43d687a31392 0x26dc4b38265078e)) (q (w 0x83414942658a1e 0x1d3449943c7852a 0x1a44548c9cd08a7 0x99628782651663) (w 0x1db43b78c3f107d 0x8bc14a4c458e72 0x32844e04c5180ba 0x1e5a62bc9d30dfe))))) (q (q (q (q (w 0x31be2fe8a0316be 0x315c57681db1392 0x27044a689d10dfe 0x1d5c3ac875513a6) (w 0x315e45889ad0ea6 0x1745bf833b0ffd 0x76c57c8aed029a 0xdbc3a14b7f98e6)) (q (w 0x44c24887b70c82 0x27042978555155e 0x149431d85e10bfa 0x31146478589133a) (w 0x1f643de87d11066 0x323e4d5898d115e 0x17e4057808f1781 0x19c5f94c978bfe))) (q (q (w 0x2fce2898525133a 0x20ec46f8c971229 0x11e4647830b07d2 0x18ec2fe89c1148e) (w 0x24cc45889ad17e6 0x2dfc4e489d318e6 0x26ac4b3858b18ae 0x994499844d115e)) (q (w 0x2dfe28789b71186 0x31ac0a68c3d0249 0x1f9c0ed8af917ea 0x1e0c63987d51092) (w 0x1dac1f687851842 0x14944ce4c3d8b16 0xa4c4e480670c76 0x30f419d831b0ffe)))) (q (q (q (w 0xfb43c287830bc2 0x22bc62b8b7f0ed6 0x230c4b389ab131a 0x2dfe28789b704ca) (w 0x2dec2948c23015d 0x22c44d6875513a2 0x1904247866a987b 0x2dec42289d11062)) (q (w 0x315e4ce85130a36 0x27245f985fd0c75 0x2bdc23b8c570c3a 0x11344e0858b15da) (w 0x6bc1458289187a 0xcd44e9899d022e 0xf8c5768147029a 0x309c1f581d1079e))) (q (q (w 0x24cc6398b7f034e 0x994461858b12ce 0x111a576c50f136e 0x1ad432b4b7f9902) (w 0x1edc3a689cd044e 0xcec3e787bd1082 0x27240ed8b7f0686 0x25344e886ff18de)) (q (w 0x1d5c3ac87551382 0x26ac4c688af0e62 0x162c49988b1135a 0x2dfe46180eb01d2) (w 0x18c61ecc990295 0x25343a689cd0786 0x1ffc22383e507ce 0x26ac4c688af03b6)))))) (q (q (q (q (q (w 0xf0e46180eb01d2 0x25341498b35088d 0x225c0868141027e 0x17842fe89c1155e) (w 0x1ffe0eb87bc8283 0x2cd631d8bf30899 0x230c1e189c90282 0xf0e623844c8283)) (q (w 0x26344578b7f0282 0x3a42c589331356 0x27220a0c8c301d6 0x230c22381db166a) (w 0xfb43c285e10786 0x5044e987530ed6 0x24cc4d5898d115e 0x230c07580e90b16))) (q (q (w 0x11dc37186b48283 0x20243db82270cae 0x1cdc39c876d0ede 0x26ac4c688af0a82) (w 0x2f121e1c0eb01d2 0x2fcc31d8b790bf2 0x5bc19a83c31392 0x39c0d28097033e)) (q (w 0x18ea1e1c91511be 0x1e144e485e117e6 0xf0c4e9876b182e 0x23c4e680af1846) (w 0x67c0d2874d02de 0xf3c41d8335122a 0x2740d383eb03a2 0x39c46f81410142)))) (q (q (q (w 0x259c4d6893315da 0x26dc2c582651162 0x11620a0c50f1186 0xe121e1c4170742) (w 0xda41c343cf84b2 0xf0c0a3894d0356 0x2e7c55e45419926 0x253420b83a108b6)) (q (w 0x26b43ab87591382 0x26441c346b59162 0x30e43db46e3870a 0x1944147858904aa) (w 0x1ef43e887d9188a 0xda462886e307f2 0x89412a828e8b13 0x2f4c2c4844c8ca3))) (q (q (w 0x26ac4c688af180e 0xf0c4a6858b0d6a 0x1efc55e458992f2 0x17f44e047bf88b6) (w 0xf9453c8b1f1406 0x1efe45889ad0f7e 0x5c41e682e107a1 0x1fac4078c45068e)) (q (w 0x4443e887cf0fb2 0xf941c28387061e 0x2f4c2c4833508b6 0xda43df89c9180e) (w 0x263445783c3129a 0x162c4bc86b51356 0x202602e8ade8b13 0x274a328c6510f6e))))) (q (q (q (q (w 0x31f43db45898b12 0xfe422d87bd066a 0xfe61b486e307ca 0x9743cb86ff13a1) (w 0x2af44e082930c0a 0x52c22d8119066a 0x2c403181d914f2 0xda43df89c907f2)) (q (w 0x3a407583c3129a 0x263445786b50b12 0x162c45889ad1356 0x1b8a1fcc9d312f2) (w 0x3ac4a683e506d2 0x2af42a083c308b6 0x1ad41fc809d034e 0x26ac4c689d31266))) (q (q (w 0x230c2c588b1135a 0x303c22c43c392f2 0x1f421fcc3a108be 0x292c0888c371876) (w 0x9643b587851842 0x15061b483fd070a 0x310429284ad1339 0x2ec05e863b0f66)) (q (w 0x2f4c0a689c91866 0x95412c854100c6 0x1e141c281110bc2 0xda41fe8a4b1412) (w 0x1dac4d5898d115e 0x15041fc894c8a83 0x1d4c2c588b1135a 0x1acc43985f48a83)))) (q (q (q (w 0x1e0c1e6809f189a 0xff45dd83d11412 0xfe40b7894d06d2 0x3a407588df033e) (w 0x26ac4c688af01ce 0x1dac4bc88b1135a 0x16241f185408b13 0x24cc3a989790b16)) (q (w 0x26dc4b381410786 0x2cc4132850f1186 0x2ad463841418a1e 0x23e43a488e284cb) (w 0x31ea1f1c1410787 0x2b34444450f8c8a 0x6cc0d783d08a83 0x119423085448b13))) (q (q (w 0x140c28386188d6b 0x2b362c989928f7f 0x2b7e0e981150295 0x2bb61a181d70891) (w 0xd1a598c6f10f05 0xff41e848139026 0x2dfe1fe8782966b 0x2cd25f9c2cb0d7d)) (q (w 0x8bc57b4b3586d2 0x9dc33b4c0f88f2 0xcec1fa84429847 0x30de1c082929867) (w 0x1eda61cc48b0ad5 0xe5a61dc8390c8a 0x1e42620c28f04a6 0x1cf43354c478df6))))))))) (q (q (q (q (q (q (q (q (w 0xda408a83fa989b 0x2b661b48ad887f7 0x20da62bc6430ca5 0xc4c1474c6b8626) (w 0x14cc3a14c6f8636 0x228a1b8c37118e3 0x21a42fa48a386de 0x6d430d4c7b900e)) (q (w 0xeec1bd4c7d8352 0x323e32189fa9903 0x692649c0e7148d 0xff45f74c978132) (w 0x2c362ba8b0c9933 0x21fa522c5751489 0x1512463c8c7020a 0x117a64dc6530e7a))) (q (q (w 0x1bec5c74c9d86ba 0x15545fd8780971f 0x17a43c04bfb8eba 0x1d7c3c24c9f8eba) (w 0x1c1c3c94ca187e6 0xd7c2918b7c8e0f 0x328e08c838a96fb 0x1eca565c22d1595)) (q (w 0x27da652c36b06da 0x882089c1170226 0x14dc4f94ca785ae 0xe941cd4ca98a6a) (w 0x323e3618c8e9957 0x28b2656c73b0f05 0x284c2474caf84b6 0x284e334866704b6)))) (q (q (q (w 0x123c658c8311071 0x32d623684be9967 0x2b0265bc76b12cd 0x87c16d4ac186ca) (w 0x217450788829973 0x32e61938cb89977 0x1e4a65ec82f091d 0x42a197c32d065e)) (q (w 0x42e0b5816903de 0x1ee40d987e70245 0x111265fc389070a 0x2c82660c3f103aa) (w 0x15c44b14b218746 0x330e297853b12ae 0x177a565c33d1595 0x76c2234cc583ea))) (q (q (w 0x33262f48618998f 0x1b8a665c48d0ccd 0x155a399c7410e66 0x4642bd8b1f0e82) (w 0x333e39e8666999b 0x334602d83350551 0x32d632b805b1969 0x2f52669c7691459)) (q (w 0x48266ac7870ece 0x2ab41c24cd781ba 0x336e297855499b3 0x222669c76719a5) (w 0xe7a3e4c7cf0f92 0x3640904cdd84ee 0x1e34198843099bf 0xc0435d82dc8f1b))))) (q (q (q (q (w 0x8fc04982dd8612 0x338e0de839899c3 0x33961a181dd0891 0x33041f781dd1459) (w 0x1152673c4430892 0x52a674c3e5039e 0x3ac3d94c37986e 0x33b60a48ceb81d2)) (q (w 0x464677c48d16b1 0x9544fb4cf18ec6 0x12342ad49f784b2 0x33d60e9814a99e7) (w 0x155267bc48d0aa9 0x2d430e4cf9989a 0x7343c94cfb8172 0x1e4267ec6ff0f22))) (q (q (w 0x34062fe8cff8f42 0xc92681c1cf028d 0x105c22c845719c6 0x27b60f889ec864b) (w 0x20d65bd8cfd1069 0x67c0cd84fd0131 0x34162cb856099c7 0x2b6a683c1e5015d)) (q (w 0x122c66d4d0986b2 0x343637c86769a17 0x343e1b183ad0555 0x341a688c6f91651) (w 0x1e6c5334d0783ea 0xc4c187866894cf 0x5a40de8ac09a27 0xeac13882b102da)))) (q (q (q (w 0x5b40de81689a2b 0xeac095816a9a2f 0x29a61d58a689a33 0x346e238858715ed) (w 0x159a68ec5bf0eed 0xe7268fc12f0b32 0x2d84057839d8256 0x34861d98361069e)) (q (w 0x194a61dc6431875 0x2ec2691c5490e7a 0x167409b4bb18d9e 0x21d42fe856b0ac2) (w 0x158600c801b08d6 0x3496194832d0441 0x163e033858f0299 0x19ea469c8d31535))) (q (q (w 0x2a6e122823908d6 0x349e15580cb055d 0x5aa01cc0390911 0xe6a694c167006a) (w 0x1be433f4d2b84ee 0x34be2fc87949a5b 0x12d633b84b50cfd 0xaca0e1c1c30271)) (q (w 0x1fc1594d3180fa 0x1f442f687849a67 0x279269ac75f18fe 0xca416d49e58832) (w 0x34e627b84889a6f 0x34ee43080f511b5 0x216269ecb4d0f31 0xaca69fc2370482)))))) (q (q (q (q (q (w 0x350e03b8d41848a 0x1d6c1fa86f30f05 0xe6c0e4878c9a8b 0x1e361388677072e) (w 0xe6a071c0e30385 0x120c26041c384e2 0x31342ac4d4780ee 0x3860708398989b)) (q (w 0x35261368427072d 0x352e02a80570735 0x1e4a6a6c5cb0b79 0x41469d4d4f8842) (w 0x2ac42b548db91b6 0x35460e6856a9a77 0x354e1cd81c9072d 0x17a454287390aa9))) (q (q (w 0x11bc23a89f29aab 0x11d628c84ac88df 0x1a1458ec6411639 0x35660bd81a29aaf) (w 0x356e28c81dd0c3d 0x1ada6aec1330ad5 0x9ac33b4d5f857a 0x11641a78d069ac3)) (q (w 0x175c3bb4d0788ae 0x9b420e83969ac7 0x2d845cf80ae9acb 0x125e02c84969acf) (w 0x19ea514cd4b1451 0x33145b04d698d32 0x3dc43c4cc59a0e 0x179465940f7820e)))) (q (q (q (w 0x1a7c52141078bd2 0x102c1cb4a4384e2 0x341e23885489967 0x35a26b5c3611a61) (w 0x333c2ac4d6984e2 0x227c69b83da999f 0x60c00b800d09b2 0xf6c10e82da8307)) (q (w 0x63c0c2489f881a 0xbec1eb80d50a02 0x34022803705f2 0x12344cf418f811a) (w 0xbee16883da85f3 0x2faa69bc0e702d1 0x2f9a6b6c6410d0a 0xca42194d6f8fb2))) (q (q (w 0x35ce10f827c9ae3 0x6541e882b50609 0x16424c4d7582de 0x126e02c849a8933) (w 0x2caa104c0590411 0x1ea45eb495b92b6 0x344634d8d109657 0x242a054c0a50151)) (q (w 0x1444c5490b8dbe 0x30062b98c009317 0x27922dac7690b69 0x1a946a149e58f46) (w 0x351e3528d469a87 0x37a57fc68515fd 0xdbc5e840df86da 0x34263708d0897a3))))) (q (q (q (q (w 0x2a6a678c57119e1 0x167c55d4a9b8d32 0x293e6a58a4e9577 0x2ada0a0c2830281) (w 0x11946544ab7809a 0x2c8600b8b209953 0x3312670c00f19c1 0x141c0834cc5874e)) (q (w 0x333e3b08cce820f 0x31e25eac50717a9 0x1340894c798b22 0x328e3b28ca28227) (w 0x1cca666c7651999 0x13c4fb473388ca 0x27663b289d893ef 0x2f926aac75d1aa9))) (q (q (w 0x11842374be58a0e 0x345634e8d1488df 0x2122634c50718d1 0x30bc60d48498a0e) (w 0x312e2308c4a9837 0x37a0c1c0130305 0x119455b40df81d2 0x2c8600a8b20956f)) (q (w 0x31a2083c463020d 0x1e40b14c69985e 0x16f26bcc3b31aef 0x1be435f4d7b82fe) (w 0x2f126bec2d10d9e 0x2e226bfc6e10d9e 0x7346b84b8984a6 0x1a4c4c24d7187b6)))) (q (q (q (w 0x2d2e11a8b4a930b 0x220a6c0caad1411 0x361611d8d83848e 0xe623f9c7f303c1) (w 0x1b2c5e24d878752 0x19c0a54d898db2 0x273c1f989489b17 0x1f543f381249293)) (q (w 0x3c40f98b489b1b 0xc8c0658b669693 0x2d9e029845f08b2 0x25346c7c7491231) (w 0x364e35d83d49b23 0x1c926cac17f07ad 0x1d244a642a5854a 0x366616a83d49b2f))) (q (q (w 0x117c22c836714f1 0x36662068d989b37 0x52a6cec0a310e1 0x1e026cfc1d900c6) (w 0xc226d0c785063a 0x1b343bb4da38126 0x369e0bf81a09b4b 0x36a623885871a45)) (q (w 0x1bec3944dab8d1e 0x36be16b83da9b5b 0x2f326d8c1070ccd 0x3ac6074bcd81d2) (w 0x2a260bf8a889b67 0x260a5abc4d316ad 0x1b9400d498387fa 0xc1437080ac8dcb))))))) (q (q (q (q (q (q (w 0x1b9c36a801a815b 0x34940e280ae8dab 0x5411a897d07b6 0xbfc35f4db5859a) (w 0x2a9c2198d250662 0x295454a83db038a 0x2a2404b808f0036 0x1b926dbc2cd002a)) (q (w 0x36d405646d38da6 0x36dc00a8a89069a 0xb341ea83db038a 0x1b0411186548dcb) (w 0x2d2a6dac3050602 0x36dc5074b4b84d6 0x302e6058bf89b6f 0x36dc183823b0dc9))) (q (q (w 0x1b546bf46e5859a 0xe12372ca890dca 0x24aa398c73f0e62 0x5441cb4db98eba) (w 0x2b26ddc27719ba 0x8ec5a58a891b6e 0xd3416682770442 0x23ae00a82cd11d6)) (q (w 0xe0e1c587350705 0x238a1c5c0fb06f5 0x338a39ac92f0d22 0x5400780af02ee) (w 0x35940574a898dca 0x173400d4b4b9aa6 0xda44c14ce38bae 0xdb408883889307)))) (q (q (q (w 0x26b43a489269b6f 0x26b61118aa8924f 0x20f419c83410fa1 0x36fe06c83889b7b) (w 0x260a6bfc6df1afd 0x4341c14dc184ba 0x2a14674861a9b87 0x15443354ce98bd2)) (q (w 0x37161b483848aa3 0x368a59bc23d166d 0x9741c14da3847e 0x37260ee87d89b8f) (w 0x5ec42e838f01c9 0x372e2a18656871f 0xe6a6e6c5d50eed 0x33ac3e84dcf824e))) (q (q (w 0x374e086855a9ba3 0x8626eac21f04f5 0x17a45574dd78c8a 0x376e0f884549bb3) (w 0x37760cd80330109 0xf5a6efc7e917cd 0x27dc1c4489f913e 0x41404981a29bc3)) (q (w 0x243fd82329bc7 0x37964f788328ff7 0x18726f3c3e70885 0x24526f4c61b09c2) (w 0x2026f5c9d11afa 0x172c6bd4ded8192 0x37c61c6845a9bdf 0x37ce06680d30561))))) (q (q (q (q (w 0x1e1a6fac0b117f1 0x2ac42b24df78bc2 0x6942dc81889bf3 0x1d8c4bb41898336) (w 0x249c4f34dfb9272 0x2be49380ae93cf 0x2a9a52ac92714a9 0x249c5384aa7924e)) (q (w 0x28764938a1c94e3 0x2af2555c9271555 0x249c5274abd924e 0xd36493834c949f) (w 0x29e2539c92714e5 0x249c54a4a79924e 0x2d7e4938b5e952b 0x2d82528c92714a1))) (q (q (w 0x249c00d4b61924e 0xd6e493835a8037 0x4200cc9270031 0x249c5ff4011924e) (w 0xfe649383f897ff 0x3452560c9271581 0x249c41a4d15924e 0x33164938cc4906b)) (q (w 0x15826b3c9271acd 0x249c6904561924e 0x1b9649386e49a43 0x2b26cdc9271b35) (w 0x249c36940ad924e 0x1b5649386d48da7 0x2d9a524c9271491 0x249c4754b67924e)))) (q (q (q (w 0x2a264938a8891d7 0x338a5a5c9271695 0x1bfc33b4927924e 0x94c1f2839499c7) (w 0x37fe1f284449bfb 0x52a700c6c113fd 0xc9452d4e038366 0x296e38180ae864b)) (q (w 0x2d7c3ca87930c0a 0x1b7428f87229c0b 0x322e3668c8a9c0f 0x2ce2704c01b0a19) (w 0x9dc5144e0b8d36 0x383637f8d009453 0x6c2344e0f9382 0x146c30c4e118032))) (q (q (w 0x1a5434889989c27 0x6400d88749c2b 0x30c1034e178022 0x38660cf81a3037a) (w 0xe7a70dc26d015d 0x1d5c4df4e1d8842 0x1b9c4ff4e1f8eaa 0x1e7c1924e2186ae)) (q (w 0x388e382867e864b 0x389634e86ff0cf1 0x82633f82090ced 0x1e42566c58b1599) (w 0x3bc43e4e278f3a 0x294402082a89c53 0x38ae0398d2902d2 0x5b2716c3ab0385)))))) (q (q (q (q (q (w 0x1ec0574e2f83de 0x38be03d8e2e9c63 0x38ce4d785771325 0x38cc2b785811329) (w 0x38d624c8afc9c67 0x29ba102c0a70409 0x2d7c5394a6f84d2 0x2d7c5cf4e379a96)) (q (w 0x9dc33d4e39815e 0x1f063e081e09c77 0x1c8c71ec0d30e49 0x1fb60f787ec9c7f) (w 0xeac71b4e4186be 0x390e56089e09c6f 0x1582722c5cb1789 0x4b421545618022))) (q (q (w 0x6400d88609c8f 0x7bc0574e498022 0x4b403c80ae9c97 0x2ba096c16702da) (w 0x1762726c1fb03d2 0x18043cc4e4f89ea 0x394e1b3872c9ca3 0x348272ac605015d)) (q (w 0x4ac5354d2184e2 0x395e2948b7a94d7 0x38b2255c98b0955 0x7bc0b24e59825e) (w 0x39762eb80109cb7 0x129a72fc5bf0c35 0x2440d2498b9316 0x395672a87949cc3)))) (q (q (q (w 0x1a2731c0791c85 0x24d2732c4a90f12 0x5c5144db99b72 0xdc02284c09453) (w 0x4cc6fc80e49ccf 0x3945588d5c9cd3 0x7bc5274e6b8266 0x67a737c15f1cdb)) (q (w 0x10741cf4e71924e 0x175c2424e7384f2 0x22c73ac1a5008e 0x2a940574e7780de) (w 0x7bc73b4e799ce6 0x329c1e98e709cef 0x39ee13b822119ba 0x21da73ec127153d))) (q (q (w 0x21d273fc0ef01f2 0x220a740c0ef01f2 0x39b2741c0ef01f2 0x20dc3c04e8582ae) (w 0x5647214e879b42 0x1a7433d4e899aa6 0xdc0424e8b84e2 0x2940df81631d1b)) (q (w 0x2940e28ddc9d1f 0x75430d4ddd8862 0x11ce23985449d23 0x2e362388b8d15e5) (w 0x111405d86151315 0xfb460b87850886 0x248c48d84710ed6 0x23ea4c5ce15125e))))) (q (q (q (q (w 0x23e2749c91b07ba 0x35f40084b2f965e 0x69412485cd0bae 0x2c73c808b1cee) (w 0xe3c43c87450a76 0x5ec235856a871f 0x1bc060819b1562 0xe3c6a581631cf2)) (q (w 0x92473d4e77825e 0x1d140978e770dca 0x39ee304856a9cef 0x34ac6a5846b09aa) (w 0x39dc0ae80ef01f2 0x16a40978e6f154a 0x19c43914e778a76 0x142c2b5839f0ce6))) (q (q (w 0x1dc40528ab1038a 0x6240cd85d70eea 0x19c67498093034a 0x19c44718c331315) (w 0x21e43a2854f0cbe 0x185463584468ce3 0x129c559898b8a2a 0xfb423887850f06)) (q (w 0x246c39a892f0ed6 0x5bc2da891f1246 0x19c473580e50916 0x4bc737865f0ada) (w 0x39dc3a2853b0b52 0x58c13c8ddc8b6b 0x129a338c39b0732 0x2acc2b5848b1316)))) (q (q (q (w 0x1e143c185e10bca 0x1cd4497876b08e2 0xf9448f89231236 0x197c2b685b519ba) (w 0x1d1429d85a9025e 0x34ac43c45b59cee 0x16d40ae80ef01f2 0x24cc29d85a9025e)) (q (w 0x322448d45b5926a 0x35f444d498b91c6 0x24345a185cd0bae 0x1b34485490d9472) (w 0x37763a385a89913 0x24a273bc74711e1 0x16d62da8e958e8e 0x24aa74bcbf511e5))) (q (q (w 0x2fd447f4e9997ea 0x16d449948ff921e 0x27045fa89668b6b 0x334c25183fe9d37) (w 0x10ec5428d550f0e 0x186c28a843f03aa 0xffe2f48d5b0c32 0x111a21fc33d051d)) (q (w 0x3a763de8bf90676 0x20e22dac5b51189 0x301c61f8e9f8ece 0x75421d8cdf150a) (w 0x137c6584ea18a5e 0x18643b387690922 0x17a45428d5516ee 0x1445ac88a09963)))))))) (q (q (q (q (q (q (q (w 0x35544c048a1809a 0x2c43a4ea388c6 0x1b947208aa70026 0x2f8e2828be29d4b) (w 0x1d0a753c5e919b5 0x2a1435883f719ae 0x20f266bc767193e 0x3aa630d8de90b82)) (q (w 0x7747508c3317c5 0x1fa466b8ea903aa 0x124441788331062 0x17a42978ea71802) (w 0x24d4471892b1252 0x1694442891f124a 0x4f42da849d0b3e 0x24b432f856d06fa))) (q (q (w 0x3a863a289748b6b 0x17d22dac5b51239 0x213c43985c70996 0xe6c6a58e88909f) (w 0x3a2a755c3ab04e2 0x2bbc5424ead892e 0x2d941cd4aef84e2 0x2b02757caef0e72)) (q (w 0x21e2758cd4b1aa6 0x3aac2da4eb381f2 0x3aae1388eae8b6b 0x2702757c9730bd2) (w 0x3ade3c38eb58bd2 0x16a475b86eb0969 0x32ac09787490e9e 0x16d41d2839707ca)))) (q (q (q (w 0x27242da874913a6 0x176225ac5b50e92 0x1bc0d284cf09aa 0x352c73c8e7d0182) (w 0x3a1407d81630e92 0x167c3388eb7874a 0x3a1407d812f0b32 0x12d413b85b5074a)) (q (w 0x3ae63a785a88ce3 0x379275dc6710b6a 0x26cc2488dd7003e 0x119429b889d10ee) (w 0x155c600855b0e82 0xf5415a89c10bd2 0x88c75b810d0726 0x15b41bd8e7d0e9a))) (q (q (w 0x1d2407d83a50cbe 0x300244ec27704a6 0x227474d49b3821a 0x3aec24e85a50e92) (w 0x274c25a85b50ce2 0x1d244e485b50e92 0x1d244bc44b58b6a 0x12d62da84b50ce3)) (q (w 0x227607880ff10d9 0x12d46f2c74911bd 0x37644db44b58b6a 0x17a46004dd99382) (w 0x3ade46a88d71cfb 0x3aee07880ff10f9 0x32aa75ec3310411 0x352c25a82711d12))))) (q (q (q (q (w 0x9f225ac5b5074a 0x16d61cf83d5064e 0x3a260c481c50335 0x6241cf80ab04f9) (w 0x24c43c4e899d12 0x57c0ae8e891316 0x3afe2e6819e9d13 0x2a942b58ab10c12)) (q (w 0x1264735815f1d12 0x3a260ae84b50b3e 0x2312760c34d0611 0x24400d4e899d12) (w 0xe7c10f83d49d87 0x2ac46538e709d8b 0xe343a2856b0492 0xe3624c86e51d8a))) (q (q (w 0x258a653c7170d7d 0x1e1c3c083ed0e72 0x1dd416786bf0dd6 0x2ac40cf8e710b7e) (w 0x262c3a2856b0bc2 0x167c24c8599071a 0x57c0ae856d096a 0x34ec1ed438d9d12)) (q (w 0xe361c688c492c7 0x258e2cf849912c5 0x12644b18d510861 0xe641968d730b3e) (w 0xe361c6839b096a 0x337c0ee87e517f1 0x17a40dd8c010c36 0x2f2a4b1c7bf07ee)))) (q (q (q (w 0x28943c3498b8dba 0xcf42f48d55045a 0x23ec4958735125e 0x1d142da83e51262) (w 0x28962b684b5071a 0x2c5a744ce41015d 0x3a2400584db049a 0x1d1454c86df0d7e)) (q (w 0x93655283db02fe 0x17342eb84db1555 0xf4c168819f0336 0x17a43c386eb049a) (w 0x28942da83e51d4a 0xe342d4815d02be 0x14c718424d896a 0x18741a18bf6944b))) (q (q (w 0x3aca555c4471bd2 0xc9c1ea4b1781de 0x2aaa718c41d072a 0x1d9c3b48505039e) (w 0x17a45428d5502c6 0xf94751892b162e 0x38c413e8a25072a 0x127425a856d049a)) (q (w 0x238c552838d0b52 0x30fc3f38cde849b 0x24c2744ccd30faa 0x7540ee8e890de6) (w 0x14143c38c011556 0x17a429787670ed2 0x3a8c4958a851aaa 0x238c4948ea59142)))))) (q (q (q (q (q (w 0x4f41268ec507ca 0x127425a856d06fa 0x246a126c38d0b52 0x7747444eb398c2) (w 0x30045558e8983aa 0x1ce43b387690de6 0x25944ac888d12ba 0x17a45fa8a850f0e)) (q (w 0x377a763cea31256 0x5f400c81210d56 0x24c04b895501ae 0x5740af81a5033e) (w 0x16fc4a98959027a 0x1ddc65383028243 0x223c0bc86d512b6 0x9cc10d821f012e))) (q (q (w 0x4840d28b43033e 0x39bc1cf839902ba 0x257460089630b7e 0xfdc4b0895f111a) (w 0x23fc76383e507da 0x15b41be813d1d66 0x4862d4849d096a 0x9340908e9711cd)) (q (w 0x123441b4121871a 0x111c6f48aab0676 0x1d1c090424d8a0a 0x1bcc744824c8243) (w 0x2a143c387670ed2 0x1414231852f0bd2 0x134028855a849b 0x1b5624688d0871b)))) (q (q (q (w 0x16d2090c1211189 0x48449a45b59d8a 0x22361f285b48243 0x24b205ac0b50fe5) (w 0x169449141218242 0x156c600848d1252 0x15b4498892b0bd2 0x484097810d096a)) (q (w 0x223e2e68e5c8243 0x48649681211269 0x25c247fc1e30335 0x48448e49538e8e) (w 0x255666987428243 0x11944c085e90aa9 0x33ec14a446588c6 0x486090893292b3))) (q (q (w 0x110c22283430fe5 0x25860588aa692b7 0xe5c4c0c3271ae5 0x2fc41cc4b4387aa) (w 0x1d240904ca78736 0x7341ed84309bbf 0xcb46b9856b1562 0x167c65583990932)) (q (w 0x12d44e083a5025e 0x2742558cddf0242 0x30040868b09049a 0xdf409e8ea71142) (w 0x17a42a783a50ada 0x48425a8ddf1562 0x35ce2cc88d49563 0x2ac60908ab11469))))) (q (q (q (q (w 0x23e272ec48d1d4d 0x2722558cab11bbe 0x2ac40908ddf8e92 0x2fc65f88caa9563) (w 0x2ac655886710241 0x484744c74913a5 0x354405741219562 0x3a14196816300f2)) (q (w 0xeac6a583990736 0x1dac6084ab1825e 0x2ac26a8c9651823 0x3a5e29d85a90932) (w 0x3ace1cd826910f1 0x3a5c763c0ef01f2 0x14ec2d4812f0756 0x3a5e09084b5118a))) (q (q (w 0x3b2639b877b0cd1 0x1e0c6a286ed17a9 0x3a1458b81629d97 0xeac1cd8269118a) (w 0x386c1ca4e8580fe 0x3a140904b97972e 0x3a6448d4e859d2e 0xacc01e88749d33)) (q (w 0x1a9c560892114ee 0x257a766cc0100fe 0x2bc6008d651822 0x24aa608c3ab1d9a) (w 0x30466088ecd8bd2 0x3042767ce7d137d 0x4ac2cf810d02ae 0x3a5c7428055024e)))) (q (q (q (w 0x3e45584c118242 0x392e0f18e4a9d0b 0x2ac2737ce6f02c5 0xeac2cc8a5f1cfe) (w 0x1e40f781629d2f 0x48474b8ddc9da3 0x3b4e25a84991822 0x30447698d731bb9)) (q (w 0x39fc1348abe9da7 0x29fc5438a391da2 0x2fd44ae88d50756 0x3b4c2cf85a5135e) (w 0x257a73fcc110242 0x3b4e39c876b0aae 0xfb44ab8cf312bd 0x3b346a88ed30f0a))) (q (q (w 0x29cc01e89209d9b 0x2b041598a7710ee 0x1ce43c283e50d4e 0x16944d785e90aae) (w 0x4ac0ab81591bba 0x43402a812f024e 0x4841d5856d1cfe 0x3a5c6b94ddd9822)) (q (w 0x3b445438b969ae7 0x22c40574e7f8756 0x3b4453f8e7f083e 0x267274bc3ab01fa) (w 0x3a5c46f4ed3891a 0x12646b985a91d36 0x37746088121096a 0x3a5e2d289b69ae7))))))) (q (q (q (q (q (q (w 0x27444e08ed30ab5 0x35cc086812f1d6a 0x12d42b68ddd1d2e 0x107c0574c119822) (w 0x3f47688a7f1cfe 0x3a147144d738756 0x107c0578a5f1da2 0xeac6a58a7f15d6)) (q (w 0x1e143b589511196 0x12d42cf84990242 0x38a60f180ae9bbb 0x3e4742ced102c6) (w 0x2c246ee4e9780e6 0x1c9a584c1210756 0x1fb412785290dae 0x3a5c5438ac1015e))) (q (q (w 0x1bac4bc8a7f0d4e 0xeac5f7878712a2 0x3a12127c07f1122 0x224474b887d01de) (w 0xf94529839504da 0x25cc2d4807f049e 0x4841d5853b1612 0x94c67c424f9822)) (q (w 0x12345f783e5072a 0x25cc4b689510d12 0x25c42cc85a51ae6 0x4841d5856d049e) (w 0x304444884b512ee 0x1e146fe866a849f 0x1fb62aa87390e7a 0x93e608824f1195)))) (q (q (q (w 0x25b2448cc0112e5 0x22444b885a519e6 0x93c086812f12e6 0x304425a89770ada) (w 0x167c24c856a849f 0x17842f48973025e 0x93e25a8c11049e 0x3794448c0fb1561)) (q (w 0x48425a859f0932 0x39ba558c24f1d72 0xeac6f28b0981f6 0x93c558812100fe) (w 0x8dc12088749563 0x21da679c37b1823 0xdec67cc2370482 0x35ce1d58cf31cfa))) (q (q (w 0x49c0a98eb90b4a 0x484558810d025e 0x1fc584424f849e 0x3ec4654ab18756) (w 0x8dc120887c9bbb 0x38a67688e289bfb 0x110c05d83390fe5 0x2b041544e6f888a)) (q (w 0x3b56127892c9d0b 0x236276bc0ff0039 0x3b6624c8eb91122 0x7611b82410039) (w 0x3b5476c8ab111b1 0x236612784b50242 0x2ac63538ac10565 0x56400e874f0b52))))) (q (q (q (q (w 0x236409781270256 0xeac12788a71daa 0x352c057401d8242 0x3b4453f8e7f083e) (w 0x9b415441598756 0x1cc74b8349047e 0x21e4749824f8016 0x81421848a78756)) (q (w 0x37fc5cb4205837e 0x3a5c0b180ab039e 0x56442c88a700e6 0x297c4598e6b1da2) (w 0x238476383ab025e 0x2382055c12f0756 0x167c24c80ab1122 0x5661ab80ae8157))) (q (q (w 0x224611a82a90692 0x1fc47083ab1611 0x12d44bd80ab1d72 0x229e090801d126a) (w 0x49c0958d3f1561 0x3ae403f88b3114e 0xeac25a897b0156 0x76090801d126a)) (q (w 0x1872055c4b915f9 0x1142638513169e 0x1cac36f87ae8243 0x7342b244b58e4e) (w 0x1b4c30184b6898f 0x179462e46038cba 0x1ec442f86c88da7 0xb7c459c477114f)))) (q (q (q (w 0x88c1248a5d1552 0x3a4c54e893291b3 0x2944194841d088a 0x12d2470c1cf07ca) (w 0xcf41cf88fb0662 0xa4414a8253066a 0x16c25c8a250966 0x1bb446c44b5874a)) (q (w 0x28dc35086410cce 0x238c3458925123e 0x9cc43c48d98916 0x2bc20e8121073e) (w 0x1c9c289861e8243 0x24cc5ea86df0b86 0x1bac37683350686 0x1e0c3c2844711f6))) (q (q (w 0x246c3b583ed18c2 0x2bc18588d90242 0x5940e781ef0da6 0x22147348223096a) (w 0x16432f8e35123e 0x4bc471868b0ace 0x325a090c3a5003a 0x1ebc36e87730dbe)) (q (w 0xc8c198872b0e4e 0x1d443c8273073e 0x1ec25c8a250966 0x1d14499407582ca) (w 0x94c3358641125e 0x7bc05788e1073e 0x122c02c812100ea 0x238c3458e690ace)))))) (q (q (q (q (q (w 0x197c71a83a5025e 0x1b6c4974075803a 0x1904375872711f6 0x19ac3368335067a) (w 0x131c1cf82530526 0x2ac57e848b0966 0x1d40f1816500b6 0x238c345865f1c6a)) (q (w 0x231400e83a5025e 0x1d61d2892b074a 0x238c48d888d0499 0xe3432f837d027a) (w 0x2fd42f48c011d4e 0x14bc5b28075074a 0x396a03ac0750bd2 0x107c20e80af144a))) (q (q (w 0x1d62c180748157 0x1ce4090c42f0ac9 0x1d41d2891c885f 0x19ac61f8cae80eb) (w 0x30bc39b87390ece 0x122c0ea81dd0242 0x3b141f28567088e 0x12ce3458583180e)) (q (w 0xf944958e5d1d49 0x23ec19e8ec50966 0x3e407788790dca 0x197c00e837d027a) (w 0x22142c1815101ce 0x1d446283a5124a 0x12ce1d288e3074a 0x2fd43c28b4f1255)))) (q (q (q (w 0x12cc48d876b07da 0x1d40a883a5003a 0x2aa03ac3a5123a 0x38d42b385b500b2) (w 0xa540e78b848157 0x12ce05f861c82a3 0x24ca25ac0fd1189 0x131e49484b98e8e)) (q (w 0x293a03ac075074a 0x16d60b481670192 0x324057466d825e 0x3260b481671c62) (w 0x5a40b3805303c6 0x17a4557810d118a 0x19b44ea866d1256 0x24aa36dc7491252))) (q (q (w 0x7448d8bf50cda 0x1d400e86db0e92 0x59c7178a4e8db7 0x237c246810d133a) (w 0x27042f48ea7155e 0x19b44ea89b70cda 0x1b6e00e80750db6 0x2bc51287490215)) (q (w 0x5c0078273083e 0x329c1cd83990932 0x1dce09785671a96 0x3e40778ec510f1) (w 0x43412688c507ca 0x238c2f48aaf1d4e 0xdf409e88a11256 0x1d43b989d50db6))))) (q (q (q (q (w 0x1dce3a4801d0cbe 0x1dcc3d7c7491251 0x24cc07d88de8ee7 0x180a3b9c7730db6) (w 0x5ac51b892f0962 0x23ec33581e30c82 0x86c630868b0862 0x246c471832d04a6)) (q (w 0x3bc23583990736 0x122c09788c501f2 0x1d24258c65f0932 0x180e00e812f0ace) (w 0x1d430187491d31 0x12da301c7730db6 0x814218816b039a 0x32ac1cc846b04e6))) (q (q (w 0x12c407880fb01fe 0x7409785670932 0x1dcc3018e9b0cbe 0x1d1c102c0750db6) (w 0x12de3a789328963 0x12d2102c2050962 0x2a1c06444b18206 0x300408685b4896b)) (q (w 0x17a44a9866d12e6 0x7403a866d12e6 0x1d61028979040a 0x2472301c33f12b1) (w 0x1d603a82051bba 0x1d4102cddf1259 0x3046fc819a80eb 0x16405781ef02ca)))) (q (q (q (w 0x4bc05585671ce6 0x5dc47f40ab954a 0x74055892a8db7 0x1ec1c740ab918a) (w 0x23ac55381ef02ca 0x1e1c3b38c6a871f 0x37a43698447150a 0x5941cf81cf07ca)) (q (w 0x17a41c7805300ae 0x352c064438f8af2 0x2a94486838f0193 0x24321c7ca9905be) (w 0x2a641c7810d1802 0x11942f4801d05be 0x15e43a38931154a 0xffa1c7c0750a9e))) (q (q (w 0x248c0d286950b7e 0x7bc0b2807b0182 0x258a1ffc9250af2 0x110c06081a50b7e) (w 0x39e40f783ff02ca 0x23ec086833d110e 0x24c41c78929155e 0x741be813d0e8e)) (q (w 0x11942f4838d00ea 0x2ac499854f0af2 0x1d244e040ab918a 0x22c408684b4871f) (w 0x17a41d28749155e 0x12d63a489b687ff 0xe3c2bc83ff1469 0x7405583a50cda)))))))))) (q (q (q (w 0x1dac1f681208157 0x2ac097801d1236 0x1dce66b8ea887ff 0xffe05583ff1d31) (w 0xe9433687491d35 0x2ae055801d07fe 0x127c5bb43ff91c6 0x1d2447c449f8a5e)) (q (w 0x2ae05583ff111b 0x11c41ffc745125d 0x248c21788d98a92 0x3b141f289311576) (w 0x3e4077856708d6 0x2ac0738075003a 0x24a44628583025e 0x246c3b58120885f))) (q (q (w 0x21e44988cdd07ca 0x10bc46280f901de 0x4bc0558075003a 0x1bac3c341218e8e) (w 0x36ec13b83e50cfe 0x2754753848b10f2 0x3bc498892b0bd2 0x1d4462892901f2)) (q (w 0x24cc3a381210156 0x159c695846a8243 0x34ac44e442f825e 0x23742178eb7021a) (w 0x3c407d80ff0206 0x1d400e8121074a 0x2ae48e80758156 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,76775054664260659010805878),(28,1026937276964839561),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(58,42207532601346586579499362530500550721),(64,756688309946753156),(65,900803498022609028),(66,900812294115631236),(81,14942214005766452543494),(84,12550676639),(85,42207532601346587022288788588195659873),(86,65893098789592479042961548),(87,95668115996806),(90,237708063293524588112805699590),(100,534846621042577327398950453396),(111,382836206641291283),(112,855785096552292499),(113,117658147291287),(123,959365687549337749),(131,38387305919409498479984711),(133,35893456212645044486814573693890527364),(135,382823562593116179),(137,1764762774112797123438590556241924),(145,10256777031044749778962),(146,10256777044239291965458),(150,4381532844222661455497714086346886),(155,819742003801809042),(156,963857191877664914),(157,963870386419851410),(160,8117522257818525302825),(168,4381379329380961078131889765908513),(172,6530931123547442233478),(193,120409074008211),(196,56220954281838906400981132),(199,296760788041313190439944448717391366594693),(214,572024230804463647),(221,50583374045204),(225,1040432681274646678),(227,1004422576154566802),(239,193137990638882247014325813254),(257,1008911880453062808),(258,1835104),(260,1071983719269867686),(292,1026919682631073957),(294,95042091964300885019782366271679062774464026324951046),(295,455617249196601954610082660485),(296,106115422937242),(305,10847144907794660253730),(306,3246919725035198513169),(311,15503581353),(317,819750800968704162),(318,1035923583082487970),(319,1035927981531660455),(320,1035927981531652258),(338,77380034168466581625315493),(366,56221544649715656311455884),(380,9371846778646071795783),(381,129205167038618),(395,172883050577773483907645679318907003994118),(402,9408978994412817670278),(407,140754602549415),(422,97318390186118),(429,869292046472691846),(440,4501537032622934810643),(441,14905230450025941975058),(449,34088551759894),(453,828761848245624985),(454,531476438982516743),(455,14362779734),(462,7010591510957521100953),(481,1376296),(483,468400752277348360),(485,4685752250888431747114),(487,4353710854812276744233),(497,8117522257819062239384),(508,9445602261084834889862),(509,531457195313979417),(511,16980017252),(512,572022027821768727),(516,2555776747748960717202868393869318),(534,1144019871287689398),(543,3837215526049129218084),(550,16912916580),(553,2064613),(562,7895778485578060464195),(564,887298196832829572),(565,109412279795844),(567,2150185509078721673959301611405318),(569,3394597273064513806341),(570,31435650374687562141933576),(573,11953940561512800755716),(578,1026937276964864197),(579,1026932878649892996),(580,1026937276964839556),(583,179226167279687),(584,179227241021511),(585,179227241136199),(587,14362935495),(588,15436677319),(589,15436792007),(591,35666890770370808653717577),(597,17282032968886920589289217169884839944),(600,14295441557),(601,3579091737046426058769),(602,14228562004),(603,2064597),(604,1745076),(611,1474644),(614,14942340130748496445506),(615,923326993851793540),(618,986377388634980484),(619,1058434982672908420),(621,128657491853447),(632,574473094970082794893887996036),(645,1008921229187940496),(646,900808995714924616),(647,486445941138989091),(648,1148548761762881719),(653,1513254010118275088),(654,1513262256791060496),(662,12913153249393756520478),(672,100063477383175),(680,292185285143130405016711774231),(688,631420150498008126055739801686),(689,8191327264457341984921),(692,8523395679932774949014),(708,4501271293853754974231),(711,3578997135614587117588),(729,235228555994759613458237407236),(730,7969822202789545296020),(738,32040076413534073967444034),(750,1135030266232471708),(751,9445602261633785397393),(761,12913288357382577635358),(762,1648378493627318318),(769,257520848090868979302872154129),(771,1008928926708973726),(772,1144037465621479582),(773,1144037465621446814),(774,1144036915530088606),(806,2150187987981889525463080228667396),(808,65965048824849939653355528919397318662),(822,7969961814929762885780),(824,12886384704),(830,1044962120431878255),(858,50583441154115),(872,1139541013222342836),(873,4685909893919766388768),(874,900805694293991495),(877,6899798442230055862412),(881,19607695129203419520865495694713159684),(882,102815948365981),(890,1648386740300103726),(891,8560158545546373832840),(899,1153061708111528111),(900,1144045712696983726),(920,54429986775078),(921,205521622862499596563317391364),(922,125356406538345),(953,161684783809664035323938947995463500309727292320747581157499142167),(963,69826371108926),(964,3837319124235667931153),(966,636371306413483665239481704617),(983,16980279380),(984,14352044320389790793794),(985,14499438098204019703812),(986,1744450650320982405170890815881220),(987,14647012050793696116740),(988,14794586003383372529668),(989,14794766178158820032578),(990,14610172612439680614406),(991,53332488683599),(992,17614218278324869805389432158800773136),(995,3350793),(996,193141617416327572405648146436),(997,3219725),(998,140754468700365),(999,14351918195407746891782),(1000,14462598659850004201478),(1001,3187039),(1002,14794640053176776130566),(1003,3186987),(1004,15089787958356128956422),(1005,3219733),(1006,3252501),(1008,3350805),(1010,3252503),(1012,3350807),(1013,3219739),(1014,250478231186890202044514501159534199496774),(1016,3542202751397847588882),(1017,237708063293524588112805756934),(1019,1004356049392304208),(1021,163421384845592134983488684036),(1022,3350821),(1023,980472087565787576298069237766),(1024,3252519),(1026,3219773),(1027,3219755),(1028,3837138964855463813125),(1030,3350827),(1032,2498849),(1033,14905257468874591666192),(1034,3350833),(1035,3219805),(1037,3219821),(1040,11695532999000167858180),(1041,3350845),(1043,9445602264932320223377),(1044,774708206148550700),(1046,3252549),(1048,3252551),(1050,77380661335255885706281094),(1051,33551602663466231138893870),(1052,14610298737421724516418),(1053,292768064599334953),(1054,14499618272979467206722),(1055,15053020595190753755202),(1060,1947346557157528768147616300138502),(1061,3285359),(1062,110016271452576415123808300),(1063,123314529237294834260738094),(1064,1053962173263708200),(1068,1144003375592931454),(1069,1270067323734286354),(1070,104466155282579),(1072,1026909785281298532),(1078,89070912028804),(1079,1035916984536039526),(1082,963859390498111574),(1083,954852191243370580),(1084,98966919331972),(1085,729666712316706840),(1086,864780198695960640),(1087,819744202422255670),(1089,138549337931908),(1094,12148080680),(1095,1139539363417530501),(1096,455614226734465457947457683590),(1098,126456052408487),(1099,423386199433338905),(1101,1053962173800874068),(1103,8633945524040033935514),(1104,963835197349601287),(1105,4501537034272000925731),(1107,32947139699609123953328172),(1110,4501537037571811065906),(1113,2211045120615058318880037296160812),(1117,62870636635070970534658181),(1119,117657945514073),(1120,139098422280216),(1123,6715430083433273114678),(1127,140200283398314),(1129,128657491853468),(1132,76471199314855332695056404),(1133,1026920231715643492),(1143,65300374034207100688569364117673099270),(1152,97318120980524),(1154,986394433817075869),(1157,1139541013557887020),(1168,7416383839136856023180),(1171,1139539363417579677),(1182,1148547663124029610),(1185,1053962173263822902),(1188,9371972910221762240575),(1191,17047142519),(1193,139101106503744),(1194,1416257949668587551536609857461702753658208262),(1196,257520848090868980952139595793),(1197,15952318138319020976258692068065607686),(1200,6899906537417474097169),(1204,14362787959),(1205,9408852908468805566609),(1207,1053962173263904832),(1214,6494033130150792765585),(1215,117659959255191),(1216,126455314186407),(1217,69822948237350),(1218,3726571092053426774024),(1219,1067410293070250020),(1221,1139541013557887156),(1223,3837170490052855488520),(1224,1582191373794258791633498526580740),(1232,1736788),(1235,1139541013557887076),(1238,90716957892709),(1241,83019436843093),(1258,123159665344601),(1259,123159665246297),(1260,3468384250457521315862),(1261,3579064714899979952159),(1262,3579060208551909056537),(1263,4058752127206357917737),(1264,8523224525002375504008),(1265,7379512873936181411912),(1266,17114341551),(1267,1013405584475791494),(1268,140202833854654),(1269,193133457167108237248782532614),(1270,9445602257235738861721),(1271,15089733908562725355524),(1272,9445804950009054306449),(1273,2150158270771006118228631549427716),(1274,680108419080183858),(1275,1582191373794258791636246970105860),(1276,1026915284316102803),(1277,3984965149814423920681),(1278,486445391383207977),(1279,8707655931444088512657),(1280,16980181064),(1281,9445746397716004733073),(1282,436884902144081945),(1283,71335257271255916770336908),(1284,463904850171019305),(1285,1153027620231028896),(1286,140754602672223),(1287,104466155413667),(1288,1638472),(1289,1315893708236805254329856215789287278739849222),(1290,1049448671051579432),(1291,104466155298973),(1292,193140408490553001469529890820),(1293,126457260343401),(1294,1013405584475758726),(1295,900819441545289800),(1296,35667370430758769427669033),(1297,100065961246871),(1298,905319193217540233),(1299,84672328654871),(1300,8523359633541422145688),(1301,12950091770787864870978),(1302,2150158270771006118235229424582662),(1303,4686022498754260066359),(1304,9445804950007913652393),(1305,16912916564),(1306,1482836),(1307,128106594992228),(1308,954858789118541908),(1309,101716168220736),(1310,64382716314343088936083592),(1311,7121258459103539544200),(1312,3320801259330159706135),(1313,1040449724912951465),(1314,391859901389021204),(1315,47834460618772),(1316,869292046204256390),(1317,69822948237334),(1318,869295345141883030),(1319,828762947555868816),(1320,105015240040582),(1321,7010591510957722460310),(1322,869299743993495686),(1323,255045572327589054522597621764),(1324,574469467638996418572978274436),(1325,1148549307223376006),(1326,56631627382820),(1327,828762948092846230),(1328,1153027619828400287),(1329,8560158544446727987336),(1330,1040450275608436886),(1331,140204712976574),(1332,70126220757662197494259848),(1333,1148519072331456665),(1334,8560118012050081652872),(1335,70126146975197199200444552),(1336,842261651340263558),(1337,7010586999660439797894),(1338,869297544769233046),(1339,8560118009301034098824),(1340,1148524020670529670),(1341,9445872500153563455641),(1342,6044306632224107511002792215199756),(1344,140200283332778),(1345,1148520721666203798),(1346,572024229395619902),(1348,56523702268096275570393232),(1349,7563957798874499023005),(1350,1153061707440644286),(1351,1148557008301646014),(1352,2064484),(1353,869299194036560032),(1354,1148522920890466438),(1355,1135009365041324077),(1356,102816619552941),(1357,8523427179288354660498),(1359,842259452048605331),(1360,1040453574143320214),(1361,70124745022643749386526856),(1362,102816619421853),(1363,6899906537417474179206),(1364,59380540940324),(1365,1182071540700742935863330639093768475816304672),(1366,69825297104947),(1367,4353854988144777797654),(1369,499958389490360388),(1370,35738288791561),(1371,25692736069540179337207812),(1372,8560248627436069265541),(1374,106114751643782),(1375,905324691513983121),(1376,97318121750662),(1377,129208187412678),(1378,9445872507302671352016),(1379,3800358072196287201288),(1380,3837386668332997222436),(1381,3800484178484351311913),(1382,116561655046169),(1383,968375087236694169),(1384,680091924392255508),(1385,328785314464317460),(1386,119859250946199),(1387,128655344099495),(1388,531457195314110505),(1389,8707786537483153735837),(1390,6161744002556537618502),(1391,3579064697305511960584),(1392,855785096552456355),(1393,9445795929614049476777),(1394,455615133428830169469295992983),(1395,9445795942808658911401),(1396,8117490725474308169876),(1397,968378385771602073),(1398,292766963879583761),(1399,571983915489817469087329820759),(1400,968378385838825625),(1401,3726679202636424093716),(1402,3726638667490998689812),(1403,31435797948646748888268820),(1404,3579051192003785310228),(1405,752158315597078564),(1406,972895730301067417),(1407,486445391383535689),(1408,414379550068875332),(1409,968375087236694163),(1410,127558851551271),(1411,463906499706937385),(1413,101167351193623),(1414,414379000178352148),(1415,1040435979876753577),(1416,531460494117494822),(1417,9334975835989278490781),(1418,200569863221943473470368251910),(1419,810737003905884309),(1420,292766964148150304),(1421,4353927054535982620742),(1422,35667149065325185036001318),(1423,391847256133091353),(1424,7896030721796641939608),(1425,35667149065323534627446819),(1426,1582191373794443236556237485244420),(1427,553993337607725076),(1428,1071984270166909129),(1429,139102986444973),(1430,574474001664461016664517189785),(1431,1135001675372175409),(1432,4686022498755132506159),(1433,8707921676260649337003),(1434,4686022466316049661978),(1435,869294245496037524),(1436,140203303690438),(1437,3246874668697624141832),(1438,5571448183400665071686),(1439,70125113957525223174881433),(1440,4353710854812276760623),(1441,8486358060652280864936),(1442,4353868500592994476102),(1443,4353854987594887520281),(1444,68010194762987969937875091),(1445,56524071293054690715107462),(1446,131403183644834),(1447,118761685434463),(1448,118761684983831),(1449,617019539980599332),(1450,617050326306177060),(1451,1135036313747824852),(1452,4353827965997123420182),(1453,553993337607725124),(1454,62870636635070971071570060),(1455,1148522920622030982),(1456,869299743725060230),(1457,8560284664479895593158),(1459,9445602261633181343881),(1460,1076465322825826422),(1461,855785096552505513),(1462,55617339931263982684496008),(1463,3837377677628765667349),(1464,860274950338150547),(1465,129205368479917),(1466,1071986469458256035),(1467,50583374045252),(1468,9445881512850846253229),(1469,9445881510651823202480),(1470,1153052360249286801),(1471,4686022498755333808183),(1472,9298226489421435977940),(1473,292185285143130409415026720791),(1475,1144019321196298385),(1476,127558851878951),(1477,3285297),(1478,257522057127387096415266742308),(1479,5172606255603440708665695660122257),(1480,1153052361323290800),(1481,140754603040958),(1482,65289410679062857581273236),(1484,9445881513400602067119),(1485,12752183431),(1486,995408229403304106),(1487,968378385838825631),(1488,9445602264933259804825),(1489,300845505733192607123278528083850012336273),(1490,8302034753246343725209),(1491,104466155430061),(1492,968378385838825619),(1493,486445941139071012),(1494,3984965149813551734820),(1495,140203706007647),(1496,1058442681066487971),(1497,3837386668332527419400),(1498,31435797948646749224091656),(1499,1744450644276205706123557501714436),(1500,10293634499191645536262),(1501,2576059158259343650326785458044932),(1502,4353927054535982620710),(1503,3837107435809445978117),(1504,544759510605740353169678114956),(1505,30528623955072464741277704),(1506,138554170360012),(1507,274854729019061305799199555590),(1508,104465885880343),(1509,128657491853492),(1510,414379549934166035),(1511,9445746397716005101728),(1512,3800295016303744548899),(1513,3579064689608527872017),(1514,2576128492272046993798200480104454),(1515,140754468700333),(1516,120960977461407),(1517,9445746397716005068960),(1518,31435797948646749223813140),(1519,30528623955072462795079700),(1520,463926291654434857),(1521,30830265051100522454581254),(1522,2576128492272047016320048250077190),(1523,123314344747336099095494722),(1524,17614238568164229386743440200291106820),(1525,3837377684775725768740),(1526,887266307975430180),(1527,572010484828979259),(1528,569510151031485099876788936854),(1529,1071986469458272429),(1530,572010484829003835),(1531,262470492148165809933201719312),(1532,119688341966159519812812806),(1533,574473998380521677947751030866),(1534,48380189507591),(1535,77378373727311667429376134),(1536,51682885672982),(1537,8227779330014840504342),(1538,71939646596709328875757604),(1539,436899197540278292),(1540,139104127189092),(1541,172880391634971897449285331096375063085062),(1542,831925026319285443900576366608),(1543,31435797948646747076198405),(1544,7896021708000048857174),(1545,2474746156930573076588095393259541),(1546,292766965087723561),(1547,572022030372134943),(1548,69827176611919),(1549,1115157053444316988857010559924295777032126468),(1550,688333048816540419273290604562),(1551,495469239077949664570969906485410153136163),(1552,427891998285537300),(1553,1071984270166646947),(1554,292766965087600671),(1555,3505277726508231893012),(1556,292768063391211537),(1557,14462679751585358856222),(1558,292766965087592473),(1559,48384216424468),(1560,866587045224714681586307809300),(1561,571992890830872617),(1562,1416257946345111866834178198059927356884254726),(1563,2109588495269298967992738181750792),(1564,122060220317767),(1565,2048768509300306193827614299308036),(1566,3854110942183513982863246497095688),(1567,396363501956341780),(1568,57430765657729920548544548),(1569,53332220174368),(1570,1010196249772833259991398309908),(1571,140754603040990),(1572,53836208575439373411277148594419032068),(1573,11145265872909527110849665386693454350641667293188),(1574,292185285143085369019565654038),(1575,481919248948813850),(1576,3837377657284981891077),(1577,3246811622151467204613),(1578,396363501889232916),(1579,486447590608248900),(1580,48380659310599),(1581,4353900032386247475235),(1582,3579091738698311180320),(1583,4686022498752112500783),(1584,571992890763747369),(1585,257511175503540295367609491477),(1586,468400752277372933),(1587,17614218285756137261368010798925365268),(1588,32040076422540174180368404),(1589,33551602663466231138893873),(1590,16979787800),(1591,499956736397221924),(1592,4501537032622934736915),(1593,3246919713490326421521),(1594,16980066362),(1595,3246910701343672049684),(1596,436883800551792660),(1597,1346637318593495086),(1598,436899747295649815),(1599,118479416146543790589607942),(1600,58035154771588933200576660),(1601,12215287927),(1602,1139541012483833900),(1603,104465954168855),(1604,139104127500332),(1605,1139541012483932224),(1606,3837125451857222836232),(1607,481942341511651369),(1608,1148524020201087126),(1609,81919455436868),(1610,160626238498434412714930163254036747386884),(1612,572010484828954679),(1613,32644834507276465109377092),(1614,1153027619828375712),(1615,572024230268117079),(1616,572024229194113079),(1617,391847256132993049),(1618,14499438109751106387972),(1620,262469585527588075253608267780),(1621,824258248752439446),(1622,572022031244574771),(1624,172880392020404536237792513048343057285182),(1625,869297544769233062),(1626,4381515518200931344485162485579785),(1627,138550948388987),(1628,128654404575399),(1629,9298014799894762725508),(1630,215510050996295),(1631,160627567726412864958653021312499385942020),(1632,436884902009823263),(1633,68916151253383460843855930),(1634,9445602261084029558918),(1635,436884902143983641),(1636,4685909894469522219088),(1637,35667370430758769427931209),(1638,3579091736497542848537),(1639,33249297426088779860983830),(1640,6789163018732611969033),(1641,2576170576490284032236265043787782),(1642,172883881507577172867102991872554245947398),(1644,4686004471159463534630),(1645,4353854988144777797702),(1647,10256632915856673923093),(1648,56221544649715656646959237),(1649,140203303690406),(1650,436884902009708561),(1651,144295842289536806560234485352461299482630),(1652,3914960668636651497293875316981847),(1653,118780098020886115820675078),(1654,7971204877374129493704384326991878),(1655,35667112104275346490728470),(1656,3800421139085892444185),(1657,64684320566446237181689942),(1658,3579064684110969749512),(1659,35667112131297494145056841),(1660,7822234731705210650708),(1661,436900846807162889),(1662,140754603008159),(1663,140203706294494),(1664,140203706294487),(1665,725127920196173844),(1666,999917329072070854),(1667,3726638666391285735444),(1668,923333042709495965),(1669,7342335617775384059989),(1670,129208187412646),(1671,8560158544446459527332),(1672,129208120172745),(1673,4353900032388126613551),(1674,571993586896374400416123781254),(1675,7969822189595405746312),(1676,65288746528717261757423752),(1677,3837377677628094578708),(1678,140754468831325),(1679,968391031162069145),(1680,69822587350213336656715910),(1681,32644834507274265884655636),(1682,105015105847459),(1683,8560118005452542083217),(1684,7969822190145161576581),(1685,1040432681274597526),(1686,129208120033446),(1687,1153061707440677054),(1688,70125113957525223174865041),(1689,70125113957525223174865049),(1690,7951019038277249810684646955024390),(1691,7969822186296669437973),(1692,1067478470241067140),(1693,9371954913971772022934),(1694,9408839381174296338594),(1696,70126146975193350909526149),(1697,8449514110450958409861),(1698,572024229798092847),(1699,8449545644995675234437),(1700,1148519072331587753),(1701,12349530247),(1702,1013431976647172250),(1703,1153061708312830135),(1704,69520097388658628206772289),(1705,101167352037535),(1706,4685909892270431715390),(1707,4353895527688249614374),(1708,8117409651884117090444),(1709,3579082729848782200849),(1710,999917328065290387),(1711,36876296268389996135145517),(1712,1071984270166532259),(1713,1153060608667132061),(1714,842274297670394025),(1715,64986884076261718455615622),(1716,1040457421293019305),(1717,70125113998062017867710609),(1718,463926292661215268),(1719,17614238568164229386743446798166261766),(1720,76775017658181971420299418),(1721,291316934338340767840518859108206963859478),(1722,39216708723984610932953954258514305074),(1723,55616823422429918951276689),(1724,58336906516562834594365585),(1725,999920078253678749),(1726,129208119943341),(1727,15906586797),(1728,4685936917165052977193),(1729,9297974259800998166674),(1730,1135006623510864018),(1731,869299193969320086),(1732,138554371776730),(1733,3246955742287815188502),(1734,1744480360882367976155257424183302),(1735,16980033590),(1736,1490998),(1737,130307900031163),(1738,120409275457693),(1739,12215296054),(1740,129205569806511),(1741,9445881489759491326086),(1742,13540261456164526620678),(1743,3579064689608527888401),(1744,572024230804963375),(1745,8707655931444424056965),(1746,140754468823260),(1747,8117553783565672751244),(1748,3984965149813551734804),(1749,486444290798067732),(1750,9445881513402414268592),(1751,129205166956698),(1752,172883050740102098074403659647592524513352),(1753,31435797948646747076239365),(1754,53199119402182096639008866),(1755,531454995149824019),(1756,139652339499127),(1758,17614096554156082120668578286408024070),(1759,4353679326865300561939),(1760,572013781484757033),(1761,83017289097254),(1762,531458844850053158),(1763,463904850170945558),(1764,1012664271464551554390421651462),(1765,31435797993687144349335573),(1766,1153060608667295901),(1767,828762947891437715),(1768,14124629646585805067005501169647878150),(1769,5571448186699267104838),(1770,819750801170038951),(1771,3726467505962992566307),(1772,623986465153172550493227646998),(1773,7121298997547969519769),(1775,15033868384),(1776,160626238498417080042890779954383341879300),(1777,8117382639083049926789),(1778,1482908),(1779,292766965087789104),(1780,436900846807654432),(1781,1135036311263821868),(1782,756693258285949060),(1783,1013431976647418013),(1784,77378373731815267258130592),(1785,8560230603689764896913),(1786,119689006269629702058008582),(1787,122604070223934),(1789,1035933479626268736),(1790,7084364968756828586048),(1792,6494033126851788021869),(1793,3246910701343672049672),(1794,9445881501854051991686),(1795,9445872507302469804233),(1796,70730204146716229030150216),(1797,140203236335814),(1798,140203236532439),(1799,1148556458948567126),(1800,8634058123378244501636),(1801,831925026319303464896424378384),(1802,125357748199465),(1803,1053962173935091798),(1804,554663635604186041877978603668),(1805,6752269531134546804870),(1806,1148520721598955670),(1807,15436791927),(1808,76472122034911171491111057),(1809,1148547113099509926),(1810,1148544911861424294),(1811,1148557009174143198),(1812,3732394221288635107801040443048070),(1813,4381473423100591276289134458617989),(1814,1040432130579177622),(1817,963886881912397913),(1819,1148518521636069520),(1820,77076953929147253422948486),(1821,1044962120432017571),(1822,9445804952208547651729),(1823,1153052362330144913),(1824,905318643394617489),(1825,69822255308815611099938950),(1826,9298212979172309565597),(1827,532372252379549026161985265815),(1828,1053967671761666148),(1829,783714856385847430),(1830,869290396399902854),(1831,9298167940976811344069),(1832,1148548761561784510),(1833,9445795942808658911377),(1834,77380661263192244219936902),(1835,9445881510651353235601),(1836,1040449723704877209),(1839,995348850271780896),(1840,8117490718327281189009),(1841,571983915489817486131840819334),(1842,5354813653491273922465216791248900),(1843,8560226109437932511365),(1846,6789226066378147176598),(1847,1947304460244021115265403127529478),(1848,76473191901026502099288212),(1850,344403642622235656689043412658842315587717),(1851,139099495890984),(1853,76775054668776904028569750),(1854,572010484829167638),(1856,7895936133009253769302),(1857,1134996177076560021),(1858,55616823449457564566225030),(1859,2576168112700570624422408457125954),(1860,17047134334),(1861,127006882062505),(1862,900812295524974729),(1863,4056954869442127651517530127909012),(1864,3579091739248066830367),(1865,837768498280669245),(1866,16980017236),(1867,455614528965879823710009999493),(1870,8032148663392491718352965956927494),(1871,119688342168835247946956866),(1872,139101106634816),(1873,7895778474032584220734),(1875,38387748641263419956830278),(1876,7971249446843354487133664939884576),(1877,38385190794793653917787806666421108823),(1878,1040449175090028713),(1879,314456467778512647889927874333080394858560),(1880,828762948629766310),(1881,55617340021344771459137668),(1882,1135024762365157471),(1885,7084364964907732607040),(1886,8523359637389176021158),(1887,9335038877586894831764),(1888,8707642415697001283718),(1889,8634058100835571867789),(1890,855786745819848854),(1892,38387933203288546393972774),(1893,1416263397509954253663455898288411655410941958),(1894,313095338473093121717200949058925322838038),(1895,69521130406317959513022486),(1896,55616823408919120069165201),(1897,1135017064173068359),(1899,67706524349441178915192928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2334231,get4 s2334231 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2334231 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa081ccfb0525 0x10be078812181fe 0x4bc33685671a56 0x19c4055489d874a) (w 0x377c496807580ea 0x14a4262407580ea 0x237620e80ae8157 0x1e123f6cdd30fd9)) (q (w 0x1fb2470c5e107ca 0x5a2475c689091a 0x11aa47fc12701de 0x19b457e8a5f01f2) (w 0x293a486c3ab025e 0x2964093816b01a2 0x29bc26284c30906 0x120e03f83ab0d4a))) (q (q (w 0x258e24685e90fd9 0x29dc52c497b8d06 0x2ae35380aa94ff 0x30042ad848d1325) (w 0x258e3448962950f 0x1a9c5608ab914fd 0x3bc4864a7f80fe 0x42a486c3ab0cda)) (q (w 0x3a5c064807901de 0x255c20f841d015e 0x1fb4086848d0732 0x352c3a38683150e) (w 0x324c064410b8756 0x3b3c238810d154a 0x42c4da8d511336 0xffc2f487470756)))) (q (q (q (w 0x39b40b540c997ea 0x35940558a388217 0x4340958c0112ba 0x2fd4064807f0216) (w 0x17a424d87470756 0x7448689d51256 0x2ae462874700ea 0xe5c1988e63015d)) (q (w 0x396413882091aa6 0x1d405583ab1a96 0x1d41d58eaa8157 0x32646b85790bd2) (w 0x9c434c8a9b14d1 0x155c39c8aee8217 0x243446542098bd2 0x3e443e4699803a))) (q (q (w 0xeac47f8a5f02d2 0x43460089528fdb 0x23ac4b6807f0fda 0x232c1d585e90af2) (w 0x744bb869912e6 0x15e4757469980ea 0x2ac34c8e5912e6 0x11aa055c0750756)) (q (w 0x237a34cca3d0202 0x1fb603a801d121a 0xeac52f8e8302d1 0x24340868dd8921b) (w 0x2744475899d00fe 0x24364e085e90756 0xeac0b38ed1149d 0x29fc766495381fa))))) (q (q (q (q (w 0x5b40f780af1aca 0x43407e849b0756 0x255e4a9812b024e 0x1fc0578d651d99) (w 0x434095895700f2 0x746a5890d12a6 0x2ac3f680750756 0x345c02a8a7e921b)) (q (w 0x3f403f88ff02d2 0x7448689d513ae 0x1fb424d80750756 0x1fb605588df0156) (w 0x2704716810d0411 0x2702486c3ab13aa 0x15e449542098412 0xeac4a9810d0412))) (q (q (w 0x1fb472c80c9121a 0x25e40558075003a 0x2662055c92d0156 0x32671989bd12c6) (w 0xeac07d88ff19e5 0x4346b9420991ae 0x3ec47f81690fdb 0x35b467c48ff8756)) (q (w 0x243612982a90446 0x5a456081271aae 0x2c724a9c3ab1a2e 0x24324abccab04a6) (w 0x255c0958d571582 0x23441d5895301e2 0xeac064820911fe 0x34da064c6a30d02)))) (q (q (q (w 0x11c46008a47021a 0x26fc4da899b0bd2 0xeac35180c91396 0x4ac5278d188193) (w 0x8261d58ac106ca 0x23fe078812702d1 0x21bc430897b0a19 0x29dc12082431822)) (q (w 0x23fc06482090566 0x352c0558e330756 0x1d41d5849915fa 0x297c76b40c9803a) (w 0x12345ac810d02d2 0x26c44cb89bb13aa 0x23fc57e80c9138e 0x7403a83ab0156))) (q (q (w 0x297c09040c98932 0xeac097866d15fa 0x13c412082b28243 0x120c1d586a70412) (w 0x23fc6a581210936 0x7403a83ab0156 0x354c72140c98192 0x1d3c06482711a96)) (q (w 0x32605580750756 0x297c086814f1ae5 0x48603983ab10ea 0x143450f87ed14bd) (w 0x17a471983ab11d6 0x2d2c5f789648413 0xeac104886f04d2 0x14c0908a7307ca)))))) (q (q (q (q (q (w 0x48603f807900e6 0x2754341848d1769 0x26c44cb89bb138a 0x2ac3a68121138e) (w 0x1fc24c8afd00b6 0x48600e80750192 0x3c40938a4f02cd 0x2ac1d5801d0242)) (q (w 0x48603a80c900f2 0x29cc6a98ebd015d 0x1d3c090889d04e2 0x74064805300f2) (w 0x7605580750756 0x24d203ac1d51849 0x1f6c3f140ab9d12 0x7600e80aa8193))) (q (q (w 0x392090cd6d139d 0x97421f42099a76 0x1f541a18c64887f 0x1f8c3f38ca50907) (w 0x1bcc23185ed0246 0xdb4556804d0a12 0x371c4ef87310cd6 0x365c278c25d1412)) (q (w 0xfb449b47ed8d1a 0xfcc6cb486187e6 0x4f444687ed113b 0xed4338801d076a) (w 0x286c27847ed803a 0x23fe49f88ed07e6 0x243634583f309e1 0x23fc2cf894711e6)))) (q (q (q (w 0x167c4b948f3827a 0x743f688f312da 0x1fb43a489d08fdb 0x25123f6c01d076a) (w 0x1ce45048557049a 0xe345428d55155a 0x19943c3424d8bd2 0x328439d83851d4e)) (q (w 0x15b409e824c91ff 0x23c41f988fe926f 0x24da472c5e911ca 0x23941da801d113a) (w 0x227600e856d0fda 0x1df63a1877d0cd1 0xdfc3a689750c82 0x1a2c2978d81155e))) (q (q (w 0x24e4474897104ba 0x741da856d113a 0x20da44ec7ed0bd2 0x1e1c1c288e584b2) (w 0x1cec3b387690b86 0xfcc6508cb111d3 0x23dc4bb89b51296 0x127444e89891352)) (q (w 0x1fb42a785e90b52 0x1f423f6c56d003a 0x20f42238c6f0686 0x190c2e186130f06) (w 0x11c432b8b8d0e6e 0x241a44ec5ed0bca 0x3282478c91308e2 0x23c444e86570e6e))))) (q (q (q (q (w 0x22044848903120e 0x151a440ce151226 0x3294299838701b2 0x17d247bc6b50f66) (w 0x2faa47fc81f1096 0x24544e6899d045a 0x242670a8ca10e6e 0x12a430a828b088d)) (q (w 0x241c4788881094e 0x8b444e48f19c2a 0x22bc4e6898d133a 0x141c2b5848b11e2) (w 0x23c670a89090bc2 0x66c02385b91c9d 0x11aa483c093034a 0x94c33f8a9f0dca))) (q (q (w 0x1dac1c286eb12ce 0x244e6508aad0f0e 0x1844223828b1719 0x11c425384a90c2a) (w 0x122c4e6899d0c2b 0x241c48985e10ad6 0xdd451a8e1511e2 0x5742b6859f0e92)) (q (w 0x365c0ad816102be 0x24de0118c0e91e3 0xe3a49cc4790cad 0x14245e348f191e2) (w 0x2ab43c387670a82 0x18544e645419942 0xed43a688f09297 0x39d2478c7ed003a)))) (q (q (q (w 0x241e48389538126 0x26145c680651add 0x255e19e822d191e 0x1b9443f8247120d) (w 0x1d344a4895711fa 0x2a7c2cf893f0d2a 0x222449d8941128a 0xfdc1fa8861128e)) (q (w 0x5742b688f107e6 0xed40ad816102be 0x170c41e415b803a 0x1d9c3b48cb1105e) (w 0x3a9c54285050922 0x19e2430c54f1d46 0x94c24586eb0d36 0x1ce41c285550f0e))) (q (q (w 0x25142f48ca10e76 0x15b424e865f10c2 0x153c2d487ed003a 0x1fa43b9487f82b6) (w 0x2f8c417883303ba 0x14bc5578ea70922 0x222449d8941128a 0x21fc1f983f707ea)) (q (w 0x153c2f485a9093a 0x15b400e813d02b6 0x98a0adc7ed0cbe 0x20e43c1831b1002) (w 0x1cdc32186450e62 0x2e3432b84ed0b82 0xed23b9c4710cb6 0x56e0ad801d111a))))))) (q (q (q (q (q (q (w 0x1cdc39888e50f05 0x2e3432b85c30b82 0x1fb6238822d191e 0x12ca400c2590be9) (w 0x56c33844b38176 0x1eca0adc01d076a 0x48c3f187e70906 0xdac1b681b50de6)) (q (w 0x28246c08dc713be 0x2e0a241c3f304ba 0x1a2c6c08dc70e62 0x5fc75f487f84ba) (w 0x2ddc276865a9113 0x377c1da48f188ee 0x48a0adc15b003a 0x1ef447b87e50002))) (q (q (w 0xed66ad8c7d0fa2 0x4f447bc4f11261 0x7448c85a90a9e 0x23cc4df49079436) (w 0x24ee126886091e7 0x186449fc4df0a89 0x7743ec8cd317ce 0x24ec12689b49283)) (q (w 0x241c24e859f11e6 0x23ce2b6801d027a 0x1f7e3dc87df01d9 0x1514113822f0a66) (w 0x241e2388b8d15e6 0x18524a2c1bf0865 0x2ab408685e11872 0x20da4a3c3850706)))) (q (q (q (w 0x185465087870ece 0x1ddc389867f0916 0x1e1a4a4c65f0dbe 0x19ec375848b0c2a) (w 0x94c12c89490cee 0x16fc2e185c1128e 0x24bc3f6890711f6 0x221448f89230c2b)) (q (w 0x24cc32f856d0e8a 0x23cc48c85a9027a 0x1d144ce4947803a 0x251c70a86951293) (w 0x255e3758df6928f 0x24aa4a3c9471251 0x257624e865f10c2 0x251c494859f0ada))) (q (q (w 0x2732479c91d11e6 0x244a3f6c98d0fda 0x4a4104848b1296 0x3ec1bd82470e9a) (w 0x2204123823b1106 0x153c27889d10fda 0x88c09e874d1c2a 0x1d244ce80fb06f6)) (q (w 0x15b42d484b51b2e 0x4f449d838e8413 0x8242cf849d0ada 0x4a454f4209896a) (w 0x7410488f2871f 0xfcc6c8415b82b6 0x24720adc01d02b6 0x56e0ad82098ce2))))) (q (q (q (q (w 0x29743b944f191c6 0x1fb634784710ee7 0x56c47c874909e1 0x13c63a4892c82b7) (w 0x56e0ad89c902b6 0x56a440c03f090d 0x56e0ad84b70e8e 0xe0a479c7491189)) (q (w 0x1e0a489c04d009e 0x56c479494796b6 0x37220adc15b11be 0x1454472494b83aa) (w 0x18643b38769070a 0x1e146c08aad0f0e 0x23961b587b68a2b 0x1bcc55581d51281))) (q (q (w 0x1e1c39c87670ed2 0x3bc1c749418f0a 0x258e00e8918871f 0x22ce55488b314b9) (w 0x25344b1c74912c5 0x247c30a4965803a 0xfcc489854f121a 0x385447b89231c2a)) (q (w 0x24a42a783f3027a 0x19fa30ac9650e8a 0x94c39d87830dd6 0x299247bc383070e) (w 0x24c424a88f7021a 0x56c09e890d0c2a 0x18564b2854f07e6 0x238c30a85831251)))) (q (q (q (w 0x170c41b46159266 0x24ec48689be92ef 0x7409e849d12ba 0x23a24aec9d507e6) (w 0x241c2f48a85049a 0x3854491892b125e 0x7409e895d0e8a 0x18544ea89131d46)) (q (w 0x24a4499896507e6 0x1d04239424d91c6 0xed43e88387194a 0x12aa1dac9131ab6) (w 0x184422383430512 0x9541da84738c26 0x23da255c50704b2 0x15a624a8569021a))) (q (q (w 0x328230ac7490499 0x1ad425548e9996e 0x3b2239c25908e6 0x7c3f084ab81b2) (w 0x11c44418be70a92 0x24244ce86e50a2a 0x1d9c1c3810d14ca 0x26ac4e889cd0e72)) (q (w 0xfcc6508aad131a 0x14562a7890d0b06 0x11cc1c1810d0ac9 0x17b42f083f30a9e) (w 0xa4c632806a88e7 0x3854239899c8fc3 0x11ce2a7890d0b06 0x1784239856913a1)))))) (q (q (q (q (q (w 0xfcc1c7851508e7 0x1d3409e854f121a 0xe3c23988e8871f 0x4f448686150e9a) (w 0x9344b283f302b6 0x1ab4237415b8a9e 0xdb45d587830cae 0xe3e39d873f06d6)) (q (w 0x56e126815b0969 0x36c2239c22f1271 0x111a25ac7670ef6 0x23a60ee85158682) (w 0x1e0c76586ed1166 0x29742388477096a 0x12d632086830bca 0x56e126815b1119))) (q (q (w 0x1d9c49d8977093d 0xf3c3c387850ed2 0x3a8c6c08aad1382 0x26dc4ea8eb507e6) (w 0x259400e813d0c2a 0x56e126888d02b6 0x56e0ad861511bd 0xe12126c0bf13d5)) (q (w 0xc3c18983cf995a 0x18563a4891c893f 0x822446c25d1779 0xbec00c415b82b6) (w 0x173400c42fb82f6 0x25140cd819f012e 0x21741ed82d10592 0x226a47bc0ef02f6)))) (q (q (q (w 0x7140c249078d9a 0x14bc2998122830b 0x24363a3815a9213 0x56a453c4e3114d) (w 0x1f620adc90d096e 0x17d441b88730a2e 0x187418d86650a2f 0xe144ed85550f0e)) (q (w 0x1cec39c87670ed2 0x15e42f483f31942 0xf540c283da921b 0x1a2c43f8482830b) (w 0x544223448387e6 0x32820a8c33d045a 0x21fe3b58a4b16a2 0x56c4e4815b09e1))) (q (q (w 0x1dce347877282b7 0x24e628485070f0d 0x38a424283491625 0x1d9c5f3415f82be) (w 0x28404e8c7d1a6a 0x1ee43d987e70246 0x57c4a9409d93de 0x1cc04980470016)) (q (w 0xbc4a3415f847e 0x1f6c3ea80ed0636 0x36409187e30fce 0xc6c3ea47b99272) (w 0x1ce448487830fce 0x1ee649c87b90a8e 0x248c497868f071d 0xbac1738ce6871f))))) (q (q (q (q (w 0x11c43298ab30b86 0x24bc1c7868f076a 0x244c48f88fb1246 0x17941b5873f1272) (w 0x1e0c18d8aad0bda 0xfcc1c183870e76 0x15221c7c13d0e92 0x8c404e853301b2)) (q (w 0x24bc23887730452 0x244c48f88fb1246 0x4f41c787491272 0x1d142a783f30506) (w 0x15b42cf838f82b6 0x19941c247db92c6 0x21847538787155a 0x24aa49dc3f30bd2))) (q (q (w 0x127449d89478e92 0x15b43ed895d8b52 0x23dc43c47db92c6 0x2ad43ec48f78dca) (w 0xed45f28be7095a 0x1e0c106831b1566 0x1dac4c18c171942 0x11c41f989391226)) (q (w 0x55c0af43b58d1e 0x23dc03980f912a6 0x1dcc11183b51236 0x4f43a2892f08e2) (w 0x15b40ad8283003a 0x258c1f989390fb6 0x167c491891f0a9e 0x15b44ae8749118a)))) (q (q (q (w 0x9041bd415f92c6 0x26840af8614876b 0x111c05f861e82bf 0x20dc3c3477383ba) (w 0x12cc1a247db8b86 0x2f9c40a894b088e 0xc6c2a048159272 0x3a9c3c381dd091a)) (q (w 0x17a4486893b13b6 0xfcc2c189391226 0x187c189824c8a83 0x17b4748424d888e) (w 0x151423c87de921b 0x1f7e3a0836b0a8e 0x1ee61c287b9070d 0x1ee41b687df07fd))) (q (q (w 0x247c442813d121a 0xfcc2c188fb11d2 0x15a449849538a9e 0x2ab476585e112bb) (w 0x247c44283f30e76 0x25de1188a5c92cb 0x24c412f809d08f2 0x249448f888514ca)) (q (w 0x4342a788fb0b06 0x19041308954813b 0x24c434f8b2c92ab 0x46c2a4846d12aa) (w 0xe1c04e80d90a66 0x1d144978965070a 0x4f41c789530b86 0x249448f888502b6)))))))) (q (q (q (q (q (q (q (w 0xfcc2c188fb11d2 0x17a42a08cd8813b 0x24343dc411b87e6 0x1f7a1c7c3f30ee6) (w 0x1d14497838f06da 0xe3e2c1891f110a 0x15063b38b4f1941 0x1ee605085ed1029)) (q (w 0x20563c3831b1029 0x20542f084b512b9 0x8cc2a484711246 0x2424002800101b2) (w 0x1fa43fe87b90246 0xe1c086854117ce 0x247c44283f3070a 0x15064958583124a))) (q (q (w 0x111400f882107c1 0x2ab448d861311ee 0x15041b5836d06d2 0xe3c4628745125e) (w 0x46c495809d05be 0x7409e8885123e 0xfcc0af815b0506 0x2e3204ec74912c6)) (q (w 0x2c6a0afc5830d1e 0x17342de438f8d06 0x27430a454182fe 0x27451a8929013b) (w 0x127449d89c0813b 0xec449946138b52 0x26743f689cc8f73 0xa0c1f98939131a)))) (q (q (q (w 0xdec49982430446 0x237c49987b901f6 0x1fb611e838a8487 0x1ff62b6859f0485) (w 0xdea40ac3b10fd9 0x1ff430948f7847a 0x184e4bc894d0ada 0x220a3fec0e706f5)) (q (w 0x5a411b82410252 0x1fc46f80fb06f6 0x253412189330f72 0x3a8c08d89c08487) (w 0x160c4a6824307e6 0x56c00e89790c26 0x7604e89b7013a 0x22245e5409d8e8e))) (q (q (w 0x1d3c04e893282b7 0x1a3c559401d803a 0x90e3208742813b 0x744e4801d09e1) (w 0x13c64178490803b 0x2ba309c06513ed 0x8b45d647b98596 0x254e3a489349277)) (q (w 0x27d40724955803a 0x1f7e06b817b0fbe 0x7600e895513a5 0x25566608dbd19cd) (w 0x25761f284391881 0x258e3b485e50f09 0xc4c3f48c1d0f0d 0x170c3b38cd317ce))))) (q (q (q (q (w 0x4941898bb892cb 0x25964b28a850f06 0x25ee0a68cd1088d 0x152a4c4c24d0f05) (w 0x3a9c092499788ee 0x369a003c463000e 0x37a423d499b8b9a 0x1409285e9148a)) (q (w 0x27fa23dc5851836 0x52a4d4caa706be 0xc6433449b199f6 0x2f544238e12936b) (w 0x12d44a049bb8fb2 0x195c39b87849283 0x31b244ec471113a 0x175c3e649bf803a))) (q (q (w 0x304c51b8922938b 0x2be40a58ceb00ce 0x76c2c2891f110a 0xda461a49c78d02) (w 0x1bac39389c7024a 0x5c41f0876b0f06 0x1f9436f87ef103e 0x3a7447d87d50fa2)) (q (w 0x1dcc19a833d0676 0x24944428445198e 0x187c289890d0da6 0x16140ed861b0bd2) (w 0x242c0c789a8938f 0x23ec43c80af1796 0x344410f827902fe 0xf541eb885d1632)))) (q (q (q (w 0x2e7c4ae8b43072e 0xfcc1f689191236 0xa0c44389c707ca 0x24ac30f8513118a) (w 0x16140ed861b0bd2 0x16145e6815f1246 0x1bac66a8782831f 0x24c4495869b1652)) (q (w 0xcec1a1892310c2 0x2214663889d1282 0x22762c28925123e 0x28b457c86431b95) (w 0x25741cc8ce5021a 0xfcc1fb83f51232 0x249448f888507ca 0x170c0ed85850da6))) (q (q (w 0x1cd40c785c3113a 0x26fc4968745125e 0x63e00e8283077a 0xf941f983991231) (w 0x24b40af83fe913b 0x3ac0748be89217 0x195c57b86450c86 0x1d1449784710d1e)) (q (w 0x249448f88851216 0x370a485c92d0b0a 0x19ec550891904a6 0x229a4a0c4951486) (w 0xba430e87870d5a 0x11143698aa9096a 0x25044ab8b28896b 0x12d449888611256)))))) (q (q (q (q (q (w 0x22142238745125e 0x1a9c4968925123e 0x2cca430c8e31246 0xcac38449418d9a) (w 0x2f2c52186dd0e4e 0x17a4289892b1282 0x2b04353861b0c3e 0x386a384c887154a)) (q (w 0x43450c839f0162 0x150c23c8147029a 0x221c521893114ba 0x2a9449188e3124a) (w 0x144c03b84c49283 0x3b1430e848b10f2 0x16ac07185e91d4e 0x1d1449789411256))) (q (q (w 0xf541eb817f0e12 0xfd448c891b10ba 0xf941f983ed07ee 0x242c49186a710c2) (w 0x238c0ed8585003a 0x231449689bf031e 0x21862c28c58831f 0xa4409280eb1321)) (q (w 0x16141b8814d0296 0x33ac39e8b229217 0x1614345854b0a8a 0x255e60b83e09283) (w 0xdbc0928ceb028d 0xdc40b8831706d2 0x1b4c5ea8ecb0d62 0x1ef43f287d10bd2)))) (q (q (q (w 0x310c2f687d50fde 0xc5e3c181db0b0a 0x2cc24aec33d1309 0x210441e87cf0ece) (w 0x2e324c2c51b1086 0x208c41f49918d26 0x1dac3b3876907c2 0x26a462f89ea9353)) (q (w 0x63e3a4818e937f 0x52c10c825f0249 0x286417087e50f6e 0xc4c12687bd0a2e) (w 0x1d0439c873d0f06 0x137c62a854501d6 0x2f3435a89850992 0x187c48686d31272))) (q (q (w 0x111c502861b0bd2 0xb862c2877303b6 0x4941b5864b0e85 0x207c3f287b70f76) (w 0x28640a6464b903a 0x272e32c854308f2 0x1ad439c893f1351 0x145c2478940927f)) (q (w 0x1ad44c284c909be 0x250649c87d10b0a 0x2f941f086b11215 0x20144a080670d2a) (w 0x3a743e888310fca 0x24fc3c1824d0626 0x1b4c2238939088a 0x187c48686b50ee6))))) (q (q (q (q (w 0x16140ed861b0bd2 0x170c5ea87da849b 0x17b434789ca8fb7 0x1d9c32187850caa) (w 0x19c28d47db8fb6 0x242e3ec884713d6 0x15143a0873d0431 0xa2426484df0586)) (q (w 0x112467589eb1216 0x4941f08af90296 0x1f443f2881f1016 0xfcc5fc87d50146) (w 0x1ad41fa83f707da 0x17a430f8c43179a 0xb0e2c281db0c36 0x4941f088050fc5))) (q (q (w 0x2e405f814b0892 0xfdc1f683f30586 0x186c2f4861f179a 0x1d0a05cc58503b6) (w 0x28b467586b1042a 0x1a540a58291000e 0x184428d890b0f02 0x211c3e885c10b86)) (q (w 0x14fc2c28c430fb2 0x2fe06e8742800f 0x1b8a161c0210f91 0x24e44df4611994a) (w 0x184439d8d348f93 0x3a123f1c9390dc6 0x2ad4424480b9aa6 0xc6c3458bc69217)))) (q (q (q (w 0x2c9a4a0c28d052a 0x25040a2898598ce 0x1e1c39c87670ed2 0xcac50349418f0a) (w 0x243648689889397 0x263412685c31351 0xf842e183169313 0x1f5440f898d049a)) (q (w 0x24e44c487850bda 0xd0c19d81db10c2 0xc5e47c8a05198e 0x273e47c833d198d) (w 0x740c788c3062e 0x26a46728cd2862f 0x207c4b087d493ab 0x163c28d496187c2))) (q (q (w 0x492003c5c3000e 0x14f457c874301ba 0x1a4432186570a86 0x1c30e85e9089a) (w 0x28b43ec87e5108e 0x2584672844917f2 0x259c2e185c113aa 0x245446f80b9129a)) (q (w 0xfcc4c689ab1162 0x16141fa83f707da 0x146a003c1db10c2 0x1f9442381251b16) (w 0xfdc1f98bf90fb2 0x1c47c40b987ea 0xbc415a83d4800f 0x17a405c84e309ca))))))) (q (q (q (q (q (q (w 0xf945e6861f0c36 0x2e619e81db0b0a 0x2f9c2268691191d 0xfd41fb87d90172) (w 0xfb44b389ab131a 0x367c5e4828c8173 0xf944a680b900c6 0x76c430858507e6)) (q (w 0x230c00388f9067a 0x740c78933062e 0x1ac461d864c800f 0x260c3a1821714ae) (w 0xe8c1f0894d06d2 0x3a429f837b0c96 0x5340a580e701d6 0x111c2f687c9016e))) (q (q (w 0x26243c18a850f0a 0x111411e85c30b82 0x26344d58915049a 0x76c43085850506) (w 0x1e14283890c8173 0x2e605c88c281bb 0xa0c170815f0899 0x273425a87da824b)) (q (w 0xce417481250e9a 0x111447484470da6 0x76c430898d1356 0xa0c05c88c30b0a) (w 0x3d408288828173 0x220c07383b4824b 0x2b84086813315f2 0x376210bc3a30732)))) (q (q (q (w 0x25341d18217190e 0xf941f988c30b0a 0x63c49980070172 0x4cc2b24007803a) (w 0x63e0758c528173 0x9361a1833b0fc5 0x1a146c04d1b19 0x1e3bc84370a76)) (q (w 0xb8611187fd15f1 0x230c1708c871299 0x1d244b342e18e92 0xfcc1f282e085e3) (w 0xc5e3a488c285c3 0xf821dac437003a 0x2014224847b045a 0x1f44145882d0fca))) (q (q (w 0x2be45e9814d17f2 0xfd41f983ed0b1e 0x76c2c2818f07ee 0x1edc6fa8aa688f7) (w 0x27341168227122a 0x11ec07488df0e9a 0x22c44c689ab031e 0x12d60ed88610b0a)) (q (w 0x16140ed8c4308f5 0xeec3a484b488f7 0x7417083b50506 0x12d63bc8007086e) (w 0x138e4a683a311f1 0xb841f984b50e92 0x10dc3bc801d000e 0xed2170c3ed05e2))))) (q (q (q (q (w 0x20744ab43b58ef2 0x89c67587b70fa2 0x534074874d139a 0xcec172828b0686) (w 0x26ac2228cc7031e 0x76c4308585131a 0x1c17083b50e92 0x139659380dc896b)) (q (w 0x26a43c285ed0f91 0x53455a84e50b86 0x13960ed8585088e 0x37606e893f0c3d) (w 0x1d0c33186b1106d 0x192c1f083691306 0xc4c4df8ab50296 0x26a43c287830bda))) (q (q (w 0x46c06e85c30a7e 0x3ac1bd83a309c6 0xb9427280e701d2 0x23e422284470da6) (w 0x1614111898d1356 0x111a08dc1db10c2 0x14f60ed8a0505ca 0x24e429e8c2f09c9)) (q (w 0x13962c281db088a 0xed425a87490235 0xf8208dc00705c2 0x1edc4028449044a) (w 0x52c5fc87d10516 0x2274074810d1b3e 0xfb41fa83f708f6 0x249448f8885000e)))) (q (q (q (w 0x76c14183bd031e 0x46c00e88b50b0a 0x246a170c779086e 0x271c5538965182e) (w 0x52c18480e9011e 0x23ec48c86df029a 0x93419a828b0686 0x231417084470a7a)) (q (w 0x24cc0038223031e 0x249448f8887110a 0x46c45a858503b6 0x93621b8779003a) (w 0x5fc5538e211795 0xb861eb8b73110e 0x2fe43db822907fd 0x1de438489231ab6))) (q (q (w 0x76c492891f110a 0xf5c0bf83d50b0a 0xfcc48c82e111f6 0x238c1f283ed1236) (w 0xed607580e90446 0x241b98e9f0e85 0x24bc1148c3b0f6e 0xed42e1853f0e8a)) (q (w 0x1b4c48f80e901d6 0x231417088fb03b6 0x22d444289250b0a 0x246c1f98919003a) (w 0x93447183e507da 0x10dc00382231266 0xab2004c11b0ef2 0x2bc1a883270d4e)))))) (q (q (q (q (q (w 0x23644918a190162 0x1d144978229156e 0x51c0a6805b004a 0x2a9417088fb0012) (w 0x246c48c83d5118a 0xfb41f983f507ee 0x24cc003822307ca 0x16140ed8925110e)) (q (w 0x934471801d116a 0x2608d8779086e 0x83c10889a90e85 0x3743fd85c30a7e) (w 0x14f427280e901d6 0x242c281db088a 0x221448f8925049a 0x74003811b116a))) (q (q (w 0x1e0a003c779086e 0x1f42004c9831712 0x1c102402583ae 0x3760938398800f) (w 0x33da08dc57119dd 0x2b72107c52f0ae2 0x4bc2b18cab0916 0x9362ce8afc8423)) (q (w 0x19b41268a5f085d 0x220a126c59d025e 0x1b0455442e1846e 0xdce13c843086a3) (w 0x59c0b6812b1449 0x7821dac5a7143a 0x1e40b6409f813e 0x7cc07d816c885f)))) (q (q (q (w 0x11ee2ce8eac8863 0x2ba25ac2690555 0x13963538ac11a62 0x4c6098817501c9) (w 0x2b04272826d0555 0x174c0d2453d8d4e 0x4bc08d89c08a7f 0x174c17d411b821a)) (q (w 0x23c53842fb8b96 0x19366ca8bc48c97 0x67a331c0670525 0x21e2358c17b05f6) (w 0x6940cf809302f6 0x279c0d047098dca 0x118423386528f93 0x49609288de88c3))) (q (q (w 0x26723edc1d10ffd 0xf4c0cd47e39652 0x1ff60fb8a708ff7 0x1ffe00c80111c11) (w 0x1abe32b86af1099 0x92416c57115e9 0x2c142ac402583a2 0x14bc2ba81190706)) (q (w 0x2d602580b4909b 0x49432685d315d1 0x227646f86e516e6 0x1da446cc7391309) (w 0x1fc218490d8ece 0x32941c344318b4e 0x15409a80ae927f 0x25860b783d692af))))) (q (q (q (q (w 0x22024b2c3271ba9 0x1b5c6c4488189f2 0x26261d7838a930b 0x35e24dfc0fb162d) (w 0x1d846ab49c783f6 0x275e0288be293ab 0x372107c761041d 0x1e8c6cd40dd874a)) (q (w 0x224600a889093b7 0x22324efc75d1d4d 0x1cbc76446878d0e 0x22360058e968e5f) (w 0x38aa4facd4b1695 0x7247474a098016 0x28762338c3a9437 0x229a059c0b30585))) (q (q (w 0xe9412642c38a06 0x11ee2d3847a849b 0x202a281c11719e9 0x310c754480b9a96) (w 0x145e2848516914f 0x26ea2b4c75f0ad1 0x15bc4ef47bf8f7e 0x1a1e3b186869377)) (q (w 0x140a025c04b0165 0x1a3c5d640b38af6 0x15ee2c08b8c8a07 0xe1a444c0e71111) (w 0x6c60d881af155a 0x6a40d6873b070d 0x277e3a4892e8353 0x6a43f94a1f8e8a)))) (q (q (q (w 0x28de0998a9e944b 0x52c033806313ad 0x126251cc57516b2 0xe8c1cc4a3d8b36) (w 0x70e1d181c29487 0xa32534c3a3161d 0x230a06dc1af01b6 0x19aa53fc9c1025e)) (q (w 0x259a027c051009e 0xed44ce4a8787da 0x2d0c111841d1ada 0x259c1dac0fb06f6) (w 0x1dac45889cd11be 0x8462ce82109537 0x22c446f83b51399 0xed632f8753000e))) (q (q (w 0x22cc10885ef1381 0x1e1411186ed0bc2 0x3184320837b0f06 0x259c4e680fb07da) (w 0x30641da898d11be 0x1a2c3a68283000e 0xa0c3a68a9b0ea6 0x84632f8753000e)) (q (w 0x1132170c24105c1 0x58c02d84a908e2 0x15cc24686890236 0x7cc21889c1133a) (w 0x23e446f824d01f6 0x1d4c00388c30422 0x4c41b98caa8237 0x1f0206ec0dd024e))))))))) (q (q (q (q (q (q (q (q (w 0x17bc4788447156a 0x29fc1f28c010be2 0x94c0b18397021a 0x323c14a828f00b6) (w 0x26ac4c6860f067a 0x1d4c00388df03e6 0x1ac46c142118d22 0x88c10889150dca)) (q (w 0x3ec3a6837b139a 0x1d4c00388df03e6 0x91c06e88828423 0x318448a838b0476) (w 0x237c07d821112ce 0x230c3bc843713a2 0x84603c89f481bb 0xdce23d82711a2a))) (q (q (w 0x37321c5c0610c25 0xfd460543b58dbe 0x184e022846888f7 0x2b6a3e0cd851229) (w 0x22ce6ca864d1afe 0x1472004c75f0011 0x25f24fac7cf1082 0x16f23fdc08f0ff6)) (q (w 0x2c7a54dc56b1446 0x1aec1ed4a9d86d2 0x2576033895c8d77 0x2c8a54fc5e91999) (w 0x97c5924aa7891e 0x2aae1c2838704c2 0x2ac608d83a51185 0x3744e88a6911f1)))) (q (q (q (w 0x25341f28ab1074a 0x2ac61f989b71186 0x306441e8c2b1d0d 0x2ac655889329577) (w 0x372536c07f14d9 0x22f206ec3a50236 0x1de421b801d000e 0x2f5c47d4adb8ea6)) (q (w 0x2ba66d2898a95bb 0x1e9c2ea8dcd1b2a 0xf9456d8aef918a 0x29ee3d38a7a95eb) (w 0x246c558874915e9 0x2ac655883ed0e92 0x237c4e880fb06e5 0x3741d288f91162))) (q (q (w 0x230c56d83a50236 0x20440f043739266 0x125c33e41e1868a 0x10c4138869d0f06) (w 0x23e44e8876b049a 0x37408d896711be 0x1d4c56d8933074a 0x3764618ab106e6)) (q (w 0x46e57f82e71ad9 0x372126c6a70e55 0x3224394437398da 0x196c3608dcc8cfb) (w 0x248c47d8471045a 0x23142ea8a7b17ae 0x20463d386910e92 0x9c472182111235))))) (q (q (q (q (w 0x69c0d689310ed6 0x110c2228e6f0236 0x221c44289390ea6 0x222469142118756) (w 0x369436086dd1796 0x11c41088e930eee 0x248c47d868f0b0e 0x7cc2ea8a7b17ae)) (q (w 0x20443a488e3118a 0x2ac456d87a70c1e 0x3744ef837301ba 0x84663688c281bb) (w 0x30cc22281a912b5 0xdce48989390ea6 0x1d4c241846317c1 0x1fd404f84468907))) (q (q (w 0x17c43dd8c6b106e 0x289204fc9390bde 0x31bc14a844700ca 0x1a443a9822d067a) (w 0x2002032c9131272 0x43440f83831096 0x167443f856507c2 0x12b414387308be3)) (q (w 0x23c427684e10ca6 0x244c241809f16ee 0x2acc3c285871272 0x1d4c34884710f06) (w 0x1dec2f889c109c3 0x244c24183730bc2 0x11c4559898d1272 0x17c6307869100ca)))) (q (q (q (w 0x26a432984ed0a89 0x17c43c287370e72 0x1a441b9893900ca 0x161c3a9898d0c1e) (w 0x13b44d4406588e2 0x194c32b8545045a 0x1943c187370e72 0xdcc49c858708e2)) (q (w 0x1d4c4c6860f0d22 0x111c55a8a2480cb 0x8b419e8c6f052a 0x244c49c86910ea6) (w 0x11dc355809e8be3 0x172c2e98b77178a 0x15a45d289c10b7e 0x26344e8860f0bc2))) (q (q (w 0x27e2d388df03e6 0xe141f0825911fd 0x2ab42b4c7670ed6 0xdcc2f8809f0f0a) (w 0x24e448984830c1e 0x27e3a98065133a 0x174c0a88deb1789 0x259c5d2810d0b96)) (q (w 0x1cec3b585e1070e 0x169c04f87830f0e 0x24cc07d8065133a 0x244c24188df03e6) (w 0x1d4c3488939129a 0x111c19a867c80cb 0x18f431a81cf0b92 0x1e9c50085a70a4a)))))) (q (q (q (q (q (w 0x9640d480b4813f 0xcf41478447052a 0x24e43488753045a 0x292c20087d8816b) (w 0x201424983e10f12 0x21ac43488731062 0xdb441041518bea 0xe1463283e1044e)) (q (w 0x96456c833b18de 0x2acc0a845f19226 0x120c2c3847109c2 0x2d42f889391226) (w 0x27c3a9869106e6 0x8440328d8f016a 0x17843758adb0c1e 0xed204fc7530f0a))) (q (q (w 0x233448181518f4e 0x27c39d856889c3 0x24e4489848306e6 0x183c6c780b509c2) (w 0x1d4c56d821100ca 0x1f4c08e852c813f 0x6d440e88190f6e 0xe14239825507c2)) (q (w 0x1cdc3b4876b070e 0x27c3c187870e76 0x244c1b980b509c2 0x183c34880651b1e) (w 0x196108875315b6 0x194a04fc0dd1b21 0x1cdc66984770d8a 0x6b418981e0816b)))) (q (q (q (w 0x24520f0c0bb0f06 0x6a41d88e6f0fda 0x237c45789ab1266 0x183c47c8753088a) (w 0x2d242df87de86e7 0x90411b85871106 0x3ec218837b133a 0xf7449989670762)) (q (w 0x1d4c46f88af131a 0x245440a89328863 0xdcc47c88df0862 0x374032821115b6) (w 0x24aa1b9c09f1562 0x39ba218c931092a 0x24e43a984450352 0x2ac456d860f1226))) (q (q (w 0x2d043f94483813e 0x2ec0f081a90e76 0x244c49c8443088a 0x2b6c30784830ea6) (w 0x27c55880dd00ca 0x5fc6b88d7a80cb 0x369436e8aef1796 0x231474985d51b9a)) (q (w 0x10dc16f87a70e92 0x23141da88fa813f 0x27c3a481a98f4e 0x2b6c3bc837300ca) (w 0x277c4e6806581ba 0x1a9c393406580ca 0x1a9c536409f8a4a 0x1944db40dd8762))))) (q (q (q (q (w 0x1d34032c0650f5e 0xdce3a2806483c3 0xdce1b9845300c9 0x27446138d451091) (w 0x183c1f6876b0f0a 0x1d4c2c58bfd000e 0x120e54b8914876b 0x1f22229c74508a5)) (q (w 0x14ec3a844e18652 0xb7c0d4452d88a6 0x17c64998e930ad3 0x279c48680e71ce1) (w 0x1784194878505b6 0xf940bf8d7b07b6 0x369436e8aef1796 0x1e9c2ea82df1b9a))) (q (q (w 0x221c492891f0352 0x1d4c003860f118a 0x3a4a296c58b0a5a 0x14b42f8467d82a2) (w 0x3b02296c753000e 0x17c60058093048e 0x1dee0d1864b033d 0x5dc0bd85f11105)) (q (w 0x1b9445881250ef6 0x356432586b08f5f 0x14b2009c01301ea 0x24c183464b8f5e) (w 0x2f146c2888305a2 0x174c17d87af8dca 0x14b4003864b0b96 0x5fc3bd464b8ea6)))) (q (q (q (w 0x22c40928bc50b96 0x1b3c37087df8dca 0x1d4c29680070c96 0x174c3e4464b91be) (w 0x36541ec801b05a6 0x23723e4cdaf002a 0xdec1dd83d7154a 0x414005803d0116)) (q (w 0x1fce3fe819a8fdb 0x67c05285d30131 0xf6c19489450866 0x1fd61bd83a307ae) (w 0x6a3feca71033d 0x28dc4e048018b7a 0x2f145868daf09ae 0xf942df85cb18c6))) (q (q (w 0x7dc1eb8433033e 0x10dc04c80a7014a 0x22c43a980070ef2 0x1ff2408c915067a) (w 0x20443fec5d30122 0x1d4c0038691045a 0x24544588453139a 0x1a746b689d09023)) (q (w 0x1af404f8727133a 0x2f1429580c507b6 0x88c45887fd0132 0x1fd411b88830306) (w 0x10dc3bc8753000e 0x1aec27f86e88feb 0x20443fa88f88ffb 0x114c29687fd139a))))))) (q (q (q (q (q (q (w 0x193447088009023 0x46455d48019b5e 0x1bcc18d86f10706 0x99442446f18f06) (w 0x107c4a686f104cb 0x30841ed8329015e 0xf5c1f28785184e 0x243440084dd0122)) (q (w 0x204407381250332 0x1d4c2c580070c1e 0x22c4457898d1356 0x28aa400c52d0c96) (w 0x3284618853108ee 0x243458685470a96 0x1d4c2c580070c1e 0x27c281899c9023))) (q (q (w 0x27e19a82e905ca 0x9439d831b0f05 0x4fc1c38383194a 0x1aac408809f088e) (w 0x2bc16d85bf034e 0xfcc1948b4d033e 0x138c1eb83db14e2 0xf4045828306f6)) (q (w 0x3c00f81050fda 0x10dc09e87fd1002 0x26ac3a9852d000e 0x114c4e688af131a) (w 0x27e32589151162 0x2f141ed85cb09c1 0xc2c48544e19162 0x6840e789e7029a)))) (q (q (q (w 0x1e1461384e10ba6 0x24346d787c907ca 0x27c3f980e7024a 0x26ac4c688af1162) (w 0x1d4c2c580070c1e 0xe8c29e409f8a5a 0x190429980be89c3 0x33ac23d87b7028e)) (q (w 0x2fe41f987530b16 0x2fe1fb83f50fa2 0x1b143a185311459 0x2fc322850f042a) (w 0xfdc1fa843b016a 0x18c1478c8f1b66 0x162c348822d052a 0x212205ac33d0ea6))) (q (q (w 0x7444a0878318de 0x2d46318447121a 0xcf4116829500c6 0x162c003860f0d22) (w 0x24432640b58ea6 0xf5416982d71512 0x8566928432817f 0x174c4f380bf0349)) (q (w 0xf5416982d70c9a 0x267205fc8b1042a 0xcb457f82ad0d4e 0x1afc1ea89d10d82) (w 0x2f1437e82d504de 0x22c04a8033015e 0x22ea019c8b11582 0x1dc02342158a56))))) (q (q (q (q (w 0x2bfc329899d08da 0x274436086410d06 0x1bf416a826f0d7e 0x174c5e28215015e) (w 0x1de4588ac1034a 0xba41728aa913a1 0x73c4f3844704de 0x2fc441803300ee)) (q (w 0xdec27183a307e6 0x1d4c0038779086e 0x1de47c82e11162 0x9a41cb83d30441) (w 0x1b146d540bf8746 0x212403e86f1133a 0x22bc058852b01aa 0x183c4c689ab121a))) (q (q (w 0x8563a9858b1842 0xc2c42481d70a29 0x32846138215015e 0x243405f894d07e6) (w 0x39c092818b0322 0x23e456082e100ee 0x27344588915016a 0x5ec4d5898d115e)) (q (w 0x183c04f817f02ee 0x14b4229858b000e 0x1d2446f864b0ea6 0x2e424d40778a5a) (w 0x1ca434d8633097e 0x88204fc5250e4e 0x1a9c04140b584e6 0xe8c13482a90556)))) (q (q (q (w 0x99c11040b9801e 0x23c05782c7017f 0x5600a823d034a 0x1ee210ac07d01a9) (w 0x2f1444186bf0262 0x174c049808f1afe 0x22c41f1819b0b96 0x35fc5f9801884e7)) (q (w 0x68c2de8883012e 0x35fc394430b9bc6 0x172c316862b0867 0x79c4f3834d0616) (w 0x22c41bd83bb04e6 0x17bc2388c4a84e7 0x270429788f116ee 0x434525894d0266))) (q (q (w 0x174c00c86ab01ca 0x14ec1f185bf0b96 0x1dac45789ab0ea6 0x88c47c869112ce) (w 0x1004146430b81ae 0x19c254814b0aa6 0x122404f440188e2 0x10ca04fc2ff012e)) (q (w 0x27c0d185cb0c5a 0x2534200899d0a4a 0x2041a683431776 0x73c0fb81e7088e) (w 0x91c63780d70616 0x49413982231b0a 0x1c29d8437027a 0x26344d584830a5a)))))) (q (q (q (q (q (w 0x17843c186eb1162 0x259c3b583ed0f0a 0x23e43488db300ee 0x1d4c2c58453139a) (w 0x35fc5ba801a813f 0x2532123c5cb0ba6 0xb1c1a18bbb016a 0x5040e789e7088e)) (q (w 0x36cc04f823b048e 0x14ec09e88f90d22 0x26ac241852d000e 0x22c422989cd131a) (w 0x1dac1f687830dd6 0x1d4c2c5807712ce 0x292c5138882813f 0xdec0cd84e30126))) (q (q (w 0xc6c13240b5824a 0x309c05c894d1306 0x67c0d080e7011e 0x2d45d88bc50b96) (w 0x22bc003860f027a 0x162c1f687850f06 0xd6414189670ed6 0x14b404f823d1a12)) (q (w 0x2d603b84830ea6 0xccc15a87f107a1 0x10b458f82530222 0xda44c18a4b07f6) (w 0x1d4c3bc84e30746 0x2e614189670ed6 0x39c092826712f5 0x73c4f380b906f6)))) (q (q (q (w 0x27c11e8359016a 0x14b4003860f086e 0x1bac3c288b10906 0x259c3b583ed0f06) (w 0x27e3a9858b00ee 0x31a412981450525 0x111c0e28741073e 0xeec19a834d07a2)) (q (w 0xdec18486ab056a 0x35fc56a8bc5060e 0x172c2e981950326 0x1c3078437027a) (w 0x1e1445884830a5a 0x1dac3a9858b07da 0x27c0b7807712ce 0x114c4e688f90d22))) (q (q (w 0x434145814a816b 0xca41e8839f1756 0xeec36082b5064e 0xd341bd83090602) (w 0x6340c589e7088e 0x2d40a081cf03ce 0x10dc09e88f90d22 0x14b42c580070a76)) (q (w 0x114c4e684830ea6 0x259c3b583ed1162 0x2d604f816f00ee 0x220c0478175015d) (w 0xdec05c8ce105ba 0x8ee1ac88b1024a 0x138c1da871b0f19 0xda40588a03129a))))) (q (q (q (q (w 0xad416383d1015e 0x39c0c883090602 0x5bc2f088b1002a 0x2f140bc85cb0506) (w 0x1e0c375823b1762 0x259c1f6876b0f0a 0x10dc003860f0a5a 0x1d4c05a8d0906b2)) (q (w 0x5604f80770906 0x62c4f380b906f5 0x10dc05a8359002a 0x120c29680070c1e) (w 0x1e0c37587851162 0x1dc4b3876b07da 0x1b2200ac09f0ea6 0x195c4f7847710ce))) (q (q (w 0x1cfc1b78bab0d56 0xb7c2e98d750032 0x140205ac17d01ae 0x2f1439f852117da) (w 0xc1415a82cb07a2 0x2d40a0818d13ce 0x35fc1a686911b66 0x8f40be817511f2)) (q (w 0x5bc00a82231b0a 0x259c1f6876b013e 0x263445789cd1162 0x1c29d813d0906) (w 0x14b422987530b16 0x3794296874900ee 0x15a400340158a5a 0x2bba03bc7490ea6)))) (q (q (q (w 0x1d4c003874907ca 0x24344248784813f 0x1b740ad40b58ea6 0x17546e680e71b4a) (w 0x221448f88c5016a 0xce43d389390c1e 0x2ec0e781d111f6 0x1dc04f8443088a)) (q (w 0x1d4c2c580070e92 0x30bc05a4077802a 0xaec1e5409f9272 0xc4c05a8dd106de) (w 0x221448f81a90176 0x24e422184450f06 0x246c1f6876b185a 0x1c30780770e92))) (q (q (w 0x1de00a87530b16 0x21745b98d851165 0x195a05ac8df122a 0xcd405a40b9943a) (w 0x541f280770892 0x56e44e8914816b 0x1d4c00380b5039e 0x23e205ac3e500ee)) (q (w 0x5d603b80151632 0xbcc11286b30589 0x84c53e418b85ee 0x1a4411682ed051e) (w 0x62e0c586ad0d8e 0xac0a48a470519 0x62c044804b0002 0x2a9c3d940018b16)))))))) (q (q (q (q (q (w 0x1a2c146880915a6 0x17d439e85330a5e 0x1e0400084c9187e 0x1d4c2c5890d1092) (w 0x21c4403881b0f96 0x1a4422640018146 0x51467583c70057 0x1f6c01288310002)) (q (w 0x183c457898d11f2 0x1d4c03b8015000e 0xfd41fb83f3077e 0x2d40ba843d03ae) (w 0xdec42e82e08003 0x12c57081248097 0xa0c46f894d09c6 0xf9403b89ab0002))) (q (q (w 0x1c2447d400187e6 0x403b8932816b 0x136436787ae8003 0x342409287df0d62) (w 0x51646f823d0dca 0x5ec3f987fd0fe9 0x138c1bd824105c2 0x39c075813f127e)) (q (w 0x245419c809f004a 0xa0c3a689cd028a 0x2ec4d580070c1e 0x22bc0e881cf0886) (w 0x111446f898d1162 0x543a9858b0002 0x261c2f8414580ee 0x107c34882270c8a)))) (q (q (q (w 0x25340ad89cd1106 0x18443a686e50d62 0x39c07480eb0f6e 0x27c3ed8025122a) (w 0x51447c8c33067a 0x183c45788df131a 0x2ec03b89ab000e 0x11140e881cf0886)) (q (w 0x543a9858b0002 0x2a1a000c0771266 0xf320a2c00100ee 0x1edc3f5836f10b6) (w 0x1f6c01280e901d6 0x1e0c3c28313013e 0x22bc4b3898d0ed6 0x1dc4d580070c1e))) (q (q (w 0x74422180bb0002 0x1d4c2c58145088a 0x1e845464001802a 0x245c488890f000f) (w 0x1de1888448802b 0x32e204fcdd71649 0x18940d240bb8d7a 0x14443c981050116)) (q (w 0x3b1405780bb1052 0x244447e8b9b1c3a 0xf5c0bb885d07aa 0x38c70e832713ce) (w 0x23f45cd80150a9e 0x17c200ac3d507ae 0x2b4454141458dc2 0x5d607388c706ee))))) (q (q (q (q (w 0x279c05785d31cc1 0x62e16982d70036 0x310a0c6c75719b5 0x8520d4c9a503b6) (w 0x17fc52d41d79582 0x8563d087950f26 0x8ee2828cdb1345 0x91e4f385d31405)) (q (w 0x2444b581d70b59 0x17fc546821513ce 0x1e843c987030f2a 0x283460042658a42) (w 0x6dc60042678232 0x6ac63b42738366 0x8ee283823a858b 0x2702162c2c50811))) (q (q (w 0x1e8454682c7928e 0xbce3a489cc85bb 0x12946d442ff8e9a 0x1b0c2f9861d0a36) (w 0x28b44f588571082 0x301c05b87d50f9e 0x76c0008449029a 0xc2e2e18996860f)) (q (w 0x377c17f8307860e 0xbfe14183f107de 0x24cc496830707fd 0xfc41f7828305fe) (w 0xdfc145809e85ff 0x63c15a89cd0702 0xf543a68af9029a 0xf9447c844919ca)))) (q (q (w 0x377c3a481db07de 0xcf472f8adc813f 0x76c3ca84490bc2 0x24cc49688e30f36) (w 0x30bc1f282ff013e 0x31d44b3409f9b22 0xf9416e809f05ff 0x22940ed8860813f)) (q (w 0x9bc12f89d0860f 0x82c11482db1bae 0x1ef43e887b7194a 0x1d3448a89cd0682) (w 0xad44c682e11a12 0x32989a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69824693149721),(3,140202833797310),(4,70126220505434772992385079),(8,128657491853445),(9,557139515498397458527434260627),(10,2843651298515841453836839785257394632881782828),(12,128657491853459),(13,128657491853475),(14,1144037463540572278),(18,118477608307068424572575750),(21,138550612664361),(25,343040851112420179316547543314421265506389),(28,1026937276964839561),(37,623979210676174398850910625940),(39,531481937547378695),(50,1026937271796375576),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(58,436884902009856031),(59,292768614422274080),(64,756688309946753156),(65,900803498022609028),(66,900812294115631236),(78,499958389288804420),(79,23294711832568015626900088360409783465821165748230),(81,14942214005766452543494),(84,12550676639),(85,2080894),(86,65893098789592479042961548),(87,95668115996806),(89,436896994691325960),(90,66497819971824076375359532),(92,17282012691426659095524608977703845892),(93,131403183644839),(95,788223404620939427),(100,2285845),(109,25994783057009696403808272),(110,905323042515001497),(111,382836206641291283),(112,855785096552292499),(113,117658147291287),(123,959365687549337749),(129,257520848090868980952139612177),(131,38387305919409498479984711),(133,69823915515782244624121992),(135,382823562593116179),(137,1764762774112797123438590556241924),(141,3800484189480675581997),(144,76775201828336747751743524),(145,10256777031044749778962),(146,138550613131413),(150,4381532844222661455497714086346886),(152,824246153520513171),(155,819742003801809042),(156,963857191877664914),(157,963870386419851410),(160,8117522257818525302825),(162,7563980316871830511749),(168,139103321825437),(172,6530931123547442233478),(173,76170628526341552990322732),(175,3726679202636424093732),(186,42372935624423337525967488070663274521),(193,120409074008211),(194,981887534513750162),(196,56220954281838906400981132),(197,4564081959202345858818721358971014),(198,423386749323616326),(199,3247009785483343634437),(212,1008854700344746009),(214,572024230804463647),(216,4686004453566807531547),(221,50583374045204),(225,1040432131384615062),(227,1004422576154566802),(235,515043811100873989199422914694),(239,193137990638882247014325813254),(240,954862635328217112),(257,1008911880453062808),(258,1835104),(260,1572928),(263,463922444504834121),(264,1245208),(266,1148541612789465222),(267,41875043055762165068785461156169392153),(285,963835197349601359),(289,4501537035372787810354),(291,633893310382745725958129590406),(292,1026919682631073957),(294,9445804936813304217769),(295,455617249196601954610082660485),(296,106115422937242),(305,10847144907794660253730),(306,42373706452562712992681981549235863686),(307,77380661150545622713425945),(311,15503581353),(313,47834460577823),(317,819750800968704162),(318,1035923583082487970),(319,1035927981531660455),(320,1035927981531652258),(326,212949262803023434589264822288),(338,77380034168466581625315493),(353,4021867639112643133484),(354,171516936018290566721339834957208913838086),(355,1753174),(366,140202833592406),(368,1135006623242428562),(376,12483731514),(377,15302303844),(380,9371846778646071795783),(381,8302030231502895423635),(383,1523770),(387,1008853050137452551),(389,3726679200437400870932),(395,12147949592),(402,9408978994412817670278),(404,12655893880338959866861905444716218234978300401485459258130436),(407,140754602549415),(422,97318390186118),(424,130299040931876),(429,869292046472691846),(440,4501537032622934810643),(441,116556755902488),(449,34088551759894),(453,1582208708279871308746537518120969),(454,531476438982516743),(455,531485236082286662),(462,7010591510957521100953),(481,1376296),(483,468400752277348360),(487,4686004479955556556838),(497,8117522257819062239384),(508,9445602261084834889862),(509,531457195313979417),(511,16980017252),(516,2555776747748960717202868393869318),(535,65288783422205408773832849),(536,905332938588864598),(543,31435871632023758079074340),(560,59380608049219),(562,7895778485578060464195),(564,887298196832829572),(565,109412279795844),(567,2150185509078721673959301611405318),(569,3837377684775725506565),(570,31435650374687562141933576),(577,1135009372222005309),(578,1026937276964864197),(579,1026932878649892996),(580,1026937276964839556),(583,179226167279687),(584,179227241021511),(585,179227241136199),(587,14362935495),(588,15436677319),(589,15436792007),(591,4686004453566807679023),(597,1243006692837466116),(600,14295441557),(601,436900846807425041),(602,70124486763723117422739619),(603,2064597),(604,1745076),(611,1474644),(614,14942340130748496445506),(615,923326993851793540),(618,986377388634980484),(619,1058434982672908420),(621,128657491853447),(624,60755274759210546018631814),(625,1135008823070081064),(626,60755311621173496046141574),(632,215511124738119),(641,486444290798067748),(645,1008921229187940496),(646,900808995714924616),(647,486445941138989091),(651,18445188629502782599727253331441336326),(653,1513254010118275088),(654,1513262256791060496),(670,60755311661705892692476038),(671,8301958159064376705164),(672,1139532766213791901),(680,292185285143130405016711774231),(688,631420150498008126055739801686),(689,8191327264457341984921),(701,31435797989182994966454308),(708,4501271293853754974231),(711,3578997135614587117588),(729,235228555994759613458237407236),(730,7969822202789545296020),(738,32040076413534073967444034),(750,1135030266232471708),(751,9445602261633785397393),(760,8707678449441822711941),(761,12913288357382577635358),(762,1648378493627318318),(769,257520848090868979302872154129),(771,1008928926708973726),(772,1144037465621479582),(773,1144037465621446814),(774,1144036915530088606),(777,887299847174111366),(778,16980115520),(806,9298212967625356959901),(808,65965048824849939653355528919397318662),(817,3837251556495415623705),(822,7969961814929762885780),(824,12886384704),(830,76472859963226961872429117),(835,495452590638030889),(844,4320650957624447180485462869581960),(855,7383066998093570240899471028609060),(858,50583441154115),(861,130307900006554),(872,1139541013222342836),(873,4685909893919766388768),(874,900805694293991495),(877,6899798442230055862412),(881,19607695129203419520865495694713159684),(882,102815948365981),(890,1648386740300103726),(891,8560158545546373832840),(899,1153061708111528111),(919,4686026994657910317094),(920,54429986775078),(921,205521622862499596563317391364),(922,125356406538345),(953,3579082729848245305361),(957,66497819940297229514997894),(958,2576158204948905274243567503949862),(963,69826371108926),(964,3837319124235667931153),(984,14352044320389790793794),(985,14499438098204019703812),(986,1744450650320982405170890815881220),(987,14647012050793696116740),(989,14794766178158820032578),(990,14610172612439680614406),(991,1416241615949024695872086655212401595296907270),(992,1135006622973837356),(995,3350793),(997,3219725),(998,140754468700365),(999,14351918195407746891782),(1000,14462598659850004201478),(1001,3187039),(1002,14794640053176776130566),(1003,3186987),(1004,15089787958356128956422),(1006,3252501),(1008,653663775470538107444107870224),(1009,9298230997419780923464),(1010,3252503),(1012,3350807),(1013,3219739),(1019,1004356049392304208),(1021,3874403277071281158368234816307345),(1023,1053962173263970376),(1026,3219773),(1029,6789226070776797757576),(1030,3350827),(1033,14905257468874591666192),(1034,815246651652546713),(1035,3219805),(1041,3350845),(1043,9445602264932320223377),(1046,454911396825079828),(1048,3252551),(1050,77380661335255885706281094),(1051,33551602663466231138893870),(1052,14610298737421724516418),(1053,292768064599334953),(1054,14499618272979467206722),(1055,15053020595190753755202),(1062,574473998048322653684473716761),(1063,123314529237294834260738094),(1064,1053962173263708200),(1068,1144003375592931454),(1070,104466155282579),(1078,89070912028804),(1079,1035916984536039526),(1082,963859390498111574),(1083,954852191243370580),(1084,98966919331972),(1085,729666712316706840),(1086,864780198695960640),(1088,125357748953229),(1089,138549337931908),(1094,55617007930405251917725829),(1095,1139539363417530501),(1096,55616971036922052972101768),(1098,126456052408487),(1099,423386199433338905),(1101,1053962173800874068),(1102,76170628526341552990429344),(1103,8633945524040033935514),(1104,963835197349601287),(1105,4501537034272000925731),(1107,973052910991620420792683610144),(1110,4501537037571811065906),(1113,623992508970884132264461238429),(1117,62870636635070970534658181),(1119,117657945514073),(1120,139098422280216),(1127,140200283398314),(1129,128657491853468),(1132,2494998853555024443811660122570772),(1133,1026920231715643492),(1138,119988322814695693510295556),(1140,436884902143959057),(1141,3732416491514034475475223639154761),(1143,65300374034207100688569364117673099270),(1144,3837377678728411848740),(1145,2072732),(1147,828761848849703060),(1152,97318120980524),(1154,986394433817075869),(1155,9335119974269716103252),(1156,10256772556582583205911),(1161,4161200135),(1168,7416383839136856023180),(1171,1139539363417579677),(1179,31435797948646747076108293),(1181,32644834507272615811719209),(1182,1148547663124029610),(1183,973056536625236998775969464324),(1185,1053962173263822902),(1187,16980295766),(1188,15369568328),(1189,123616244075262640916799494),(1191,17047142519),(1193,17047724158),(1194,144295842289536806560234485352461299458054),(1195,968374536876777616),(1196,257520848090868980952139595793),(1198,3726571101399275610137),(1200,12752216091),(1201,572022030372397118),(1202,100067035119783),(1204,14362787959),(1205,9408852908468805566609),(1207,1053962173263904832),(1211,463926291520135173),(1214,6494033130150792765585),(1215,117659959255191),(1216,126455314186407),(1217,69822948237350),(1218,15906676954),(1220,869294244891959449),(1221,1139541013557887156),(1223,3837170490052855488520),(1224,250093207781369743351019282468),(1229,9335038892430503157900),(1232,1736788),(1235,1139541013557887076),(1238,90716957892709),(1240,29319919509874975954878481),(1241,83019436843093),(1242,35667370430758769427734575),(1245,572010484829167686),(1247,89070979195029),(1250,140754468577437),(1251,7121204404911619604625),(1253,591806674035683027318484590732),(1255,76168525178615306559791129),(1258,463926292795432998),(1259,3763460089245669244944),(1260,3468384250457521315862),(1261,1148524020200898694),(1262,3579060208551909056537),(1264,8523224525002375504008),(1265,7379512873936181411912),(1266,17114341551),(1267,1013405584475791494),(1268,140202833854654),(1269,193133457167108237248782532614),(1270,9445602257235738861721),(1271,15089733908562725355524),(1272,9445804950009054306449),(1273,2150158270771006118228631549427716),(1274,237708971168674583382570696710),(1275,1582191373794258791636246970105860),(1276,1026915284316102803),(1277,3984965149814423920681),(1278,486445391383207977),(1279,8707655931444088512657),(1280,16980181064),(1281,9445746397716004733073),(1282,436884902144081945),(1283,71335257271255916770336908),(1284,534847829968333896031388483717),(1285,1153027620231028896),(1287,104466155413667),(1288,1638472),(1289,1315893708236805254329856215789287278739849222),(1290,1049448671051579432),(1291,104466155298973),(1292,193140408490553001469529890820),(1293,495233748711197223085636001940),(1294,250093812170447533423001124868),(1295,2072676),(1296,35667370430758769427669033),(1297,100065961246871),(1300,8523359633541422145688),(1302,2150158270771006118235229424582662),(1303,4686022498754260066359),(1304,9445804950007913652393),(1305,16912916564),(1306,1482836),(1307,7932942225441276723347),(1308,19608181959034339802322495421376831510),(1309,101716168220736),(1310,1035951623917723847),(1311,7121258459103539544200),(1312,3320801259330159706135),(1313,855784546662424726),(1314,391859901389021204),(1315,47834460618772),(1316,869292046204256390),(1317,69822948237334),(1318,869295345141883030),(1319,828762947555868816),(1320,105015240040582),(1321,7010591510957722460310),(1322,869299743993495686),(1323,255045572327589054522597621764),(1324,574469467638996418572978274436),(1326,56631627382820),(1327,828762948092846230),(1328,1153027619828400287),(1329,8560158544446727987336),(1330,1040450275608436886),(1331,140204712976574),(1332,1040435979809628329),(1333,1148519072331456665),(1335,70126146975197199200444552),(1336,842261651340263558),(1337,7010586999660439797894),(1338,869297544769233046),(1339,8560118009301034098824),(1340,1148524020670529670),(1342,6044306632224107511002792215199756),(1343,1135007721545449496),(1344,140200283332778),(1345,1148520721666203798),(1346,572024229395619902),(1348,56523702268096275570393232),(1349,7563957798874499023005),(1350,1153061707440644286),(1351,1148557008301646014),(1352,2064484),(1353,869299194036560032),(1354,1148522920890466438),(1355,1135009365041324077),(1356,102816619552941),(1357,67103500542410880582074520),(1358,391847256401567769),(1359,4685909891718998056985),(1360,1040453574143320214),(1361,70124745022643749386526856),(1362,102816619421853),(1364,59380540940324),(1365,19608202219155280939571775580621897732),(1366,69825297104947),(1367,4353854988144777797654),(1369,499958389490360388),(1370,35738288791561),(1371,25692736069540179337207812),(1372,8560248627436069265541),(1374,106114751643782),(1375,905324691513983121),(1376,97318121750662),(1377,129208187412678),(1378,9445872507302671352016),(1379,3800358072196287201288),(1380,3837386668332997222436),(1381,3800484178484351311913),(1382,116561655046169),(1383,968375087236694169),(1384,680091924392255508),(1385,328785314464317460),(1387,128655344099495),(1388,531457195314110505),(1391,3579064697305511960584),(1392,855785096552456355),(1393,9445795929614049476777),(1394,455615133428830169469295992983),(1395,9445795942808658911401),(1396,9445872506751908790452),(1397,968378385771602073),(1398,292766963879583761),(1399,1139534413535076532),(1400,968378385838825625),(1401,3726679202636424093716),(1403,31435797948646748888268820),(1405,752158315597078564),(1406,972895730301067417),(1407,486445391383535689),(1408,414379550068875332),(1409,968375087236694163),(1411,463906499706937385),(1413,101167351193623),(1415,1040435979876753577),(1416,531460494117494822),(1418,200569863221943473470368251910),(1420,292766964148150304),(1423,391847256133091353),(1424,7896030721796641939608),(1426,1582191373794443236556237485244420),(1428,1071984270166909129),(1429,139102986444973),(1431,1135001675372175409),(1434,4686022466316049661978),(1435,869294245496037524),(1436,140203303690438),(1437,3246874668697624141832),(1438,5571448183400665071686),(1439,70125113957525223174881433),(1441,8486358060652280864936),(1442,4353868500592994476102),(1443,4353854987594887520281),(1446,131403183644834),(1449,617019539980599332),(1450,617050326306177060),(1451,1135036313747824852),(1452,4353827965997123420182),(1454,62870636635070971071570060),(1455,1148522920622030982),(1456,869299743725060230),(1457,8560284664479895593158),(1459,9445602261633181343881),(1460,1076465322825826422),(1461,855785096552505513),(1462,55617339931263982684496008),(1463,3837377677628765667349),(1464,860274950338150547),(1465,129205368479917),(1467,50583374045252),(1468,9445881512850846253229),(1469,9445881510651823202480),(1470,1153052360249286801),(1471,4686022498755333808183),(1472,9298226489421435977940),(1475,1144019321196298385),(1477,3285297),(1479,5172606255603440708665695660122257),(1480,1153052361323290800),(1481,140754603040958),(1482,65289410679062857581273236),(1484,9445881513400602067119),(1485,12752183431),(1486,995408229403304106),(1488,9445602264933259804825),(1489,300845505733192607123278528083850012336273),(1491,104466155430061),(1492,968378385838825619),(1495,140203706007647),(1496,1058442681066487971),(1497,3837386668332527419400),(1499,1744450644276205706123557501714436),(1501,2576059158259343650326785458044932),(1502,4353927054535982620710),(1503,3837107435809445978117),(1504,544759510605740353169678114956),(1505,30528623955072464741277704),(1506,138554170360012),(1508,104465885880343),(1509,128657491853492),(1510,414379549934166035),(1511,9445746397716005101728),(1512,3800295016303744548899),(1513,3579064689608527872017),(1515,140754468700333),(1516,120960977461407),(1517,9445746397716005068960),(1518,31435797948646749223813140),(1519,30528623955072462795079700),(1520,463926291654434857),(1523,123314344747336099095494722),(1527,572010484828979259),(1528,569510151031485099876788936854),(1530,572010484829003835),(1531,262470492148165809933201719312),(1533,574473998380521677947751030866),(1535,77378373727311667429376134),(1536,51682885672982),(1537,8227779330014840504342),(1538,71939646596709328875757604),(1539,436899197540278292),(1540,139104127189092),(1542,831925026319285443900576366608),(1543,31435797948646747076198405),(1545,2474746156930573076588095393259541),(1546,292766965087723561),(1547,572022030372134943),(1551,495469239077949664570969906485410153136163),(1553,1071984270166646947),(1555,3505277726508231893012),(1556,292768063391211537),(1559,48384216424468),(1563,2109588495269298967992738181750792),(1566,3854110942183513982863246497095688),(1567,396363501956341780),(1570,1010196249772833259991398309908),(1571,140754603040990),(1572,53836208575439373411277148594419032068),(1573,11145265872909527110849665386693454350641667293188),(1574,292185285143085369019565654038),(1575,481919248948813850),(1576,3837377657284981891077),(1579,486447590608248900),(1581,4353900032386247475235),(1582,3579091738698311180320),(1585,257511175503540295367609491477),(1589,33551602663466231138893873),(1590,16979787800),(1591,499956736397221924),(1592,4501537032622934736915),(1593,3246919713490326421521),(1594,16980066362),(1596,436883800551792660),(1597,1346637318593495086),(1598,436899747295649815),(1599,118479416146543790589607942),(1600,58035154771588933200576660),(1601,12215287927),(1602,1139541012483833900),(1604,139104127500332),(1605,1139541012483932224),(1606,3837125451857222836232),(1607,481942341511651369),(1608,1148524020201087126),(1610,160626238498434412714930163254036747386884),(1612,572010484828954679),(1613,32644834507276465109377092),(1614,1153027619828375712),(1615,572024230268117079),(1617,391847256132993049),(1618,14499438109751106387972),(1620,262469585527588075253608267780),(1625,869297544769233062),(1626,4381515518200931344485162485579785),(1628,128654404575399),(1629,9298014799894762725508),(1630,215510050996295),(1631,160627567726412864958653021312499385942020),(1633,68916151253383460843855930),(1634,9445602261084029558918),(1636,4685909894469522219088),(1637,35667370430758769427931209),(1639,33249297426088779860983830),(1641,2576170576490284032236265043787782),(1645,4353854988144777797702),(1647,10256632915856673923093),(1649,140203303690406),(1652,3914960668636651497293875316981847),(1653,118780098020886115820675078),(1654,7971204877374129493704384326991878),(1655,35667112104275346490728470),(1656,3800421139085892444185),(1659,35667112131297494145056841),(1661,436900846807162889),(1662,140754603008159),(1663,140203706294494),(1664,140203706294487),(1665,725127920196173844),(1666,999917329072070854),(1667,3726638666391285735444),(1668,923333042709495965),(1669,7342335617775384059989),(1670,129208187412646),(1671,8560158544446459527332),(1672,129208120172745),(1673,4353900032388126613551),(1676,65288746528717261757423752),(1677,3837377677628094578708),(1678,140754468831325),(1679,968391031162069145),(1680,69822587350213336656715910),(1683,8560118005452542083217),(1684,7969822190145161576581),(1685,1040432681274597526),(1686,129208120033446),(1687,1153061707440677054),(1689,70125113957525223174865049),(1692,1067478470241067140),(1694,9408839381174296338594),(1696,70126146975193350909526149),(1697,8449514110450958409861),(1699,8449545644995675234437),(1700,1148519072331587753),(1702,1013431976647172250),(1703,1153061708312830135),(1705,101167352037535),(1710,999917328065290387),(1711,36876296268389996135145517),(1712,1071984270166532259),(1713,1153060608667132061),(1714,842274297670394025),(1715,64986884076261718455615622),(1716,1040457421293019305),(1717,70125113998062017867710609),(1718,463926292661215268),(1723,55616823422429918951276689),(1725,999920078253678749),(1726,129208119943341),(1727,15906586797),(1730,1135006623510864018),(1731,869299193969320086),(1736,1490998),(1737,130307900031163),(1738,120409275457693),(1740,129205569806511),(1742,13540261456164526620678),(1743,3579064689608527888401),(1744,572024230804963375),(1745,8707655931444424056965),(1746,140754468823260),(1749,486444290798067732),(1750,9445881513402414268592),(1751,129205166956698),(1753,31435797948646747076239365),(1754,53199119402182096639008866),(1755,531454995149824019),(1756,139652339499127),(1759,4353679326865300561939),(1760,572013781484757033),(1762,531458844850053158),(1763,463904850170945558),(1766,1153060608667295901),(1767,828762947891437715),(1771,3726467505962992566307),(1773,7121298997547969519769),(1775,15033868384),(1776,160626238498417080042890779954383341879300),(1779,292766965087789104),(1780,436900846807654432),(1782,756693258285949060),(1783,1013431976647418013),(1784,77378373731815267258130592),(1785,8560230603689764896913),(1789,1035933479626268736),(1790,7084364968756828586048),(1792,6494033126851788021869),(1793,3246910701343672049672),(1794,9445881501854051991686),(1795,9445872507302469804233),(1797,140203236335814),(1798,140203236532439),(1799,1148556458948567126),(1800,8634058123378244501636),(1802,125357748199465),(1803,1053962173935091798),(1804,554663635604186041877978603668),(1807,15436791927),(1809,1148547113099509926),(1810,1148544911861424294),(1811,1148557009174143198),(1814,1040432130579177622),(1819,1148518521636069520),(1820,77076953929147253422948486),(1821,1044962120432017571),(1822,9445804952208547651729),(1823,1153052362330144913),(1824,905318643394617489),(1825,69822255308815611099938950),(1826,9298212979172309565597),(1827,532372252379549026161985265815),(1828,1053967671761666148),(1829,783714856385847430),(1830,869290396399902854),(1832,1148548761561784510),(1833,9445795942808658911377),(1834,77380661263192244219936902),(1835,9445881510651353235601),(1842,5354813653491273922465216791248900),(1843,8560226109437932511365),(1851,139099495890984),(1853,76775054668776904028569750),(1854,572010484829167638),(1856,7895936133009253769302),(1860,17047134334),(1861,127006882062505),(1862,900812295524974729),(1865,837768498280669245),(1866,16980017236),(1872,139101106634816),(1880,828762948629766310),(1881,55617340021344771459137668),(1885,7084364964907732607040),(1889,8634058100835571867789),(1896,55616823408919120069165201),(1897,1135017064173068359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2334231 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e41bd833d0f81 0x1f421dac4370776 0x24542f08341114e 0x1aac37d82d10f32) (w 0xf541da8329178a 0x237c6ca885d0892 0x76c3a48329931a 0xfbc1f2813d1bbe)) (q (w 0xf2e0d4830707e2 0x1bec1e6c9c51795 0x1e543c9860107db 0xf2c49988c50f36) (w 0x27c07380e901d6 0xb746c883070352 0x27e17f83e5058e 0x31cc63c80770811))) (q (q (w 0x1de4d588af03b6 0x1dc47c8ad11485 0x76c1f2800106fa 0xb1203bcddf0e92) (w 0x381405884490622 0x2214496879b03b6 0xdf403b8933124a 0x1de1f280011736)) (q (w 0x32ea025c3a30095 0xcf448a8d7f0be2 0x2a9402588f90892 0x76c3a488df1b2a) (w 0xfb43c9404b9bbe 0x24cc462879b1b2a 0xf9403b80e70096 0xb7404f82c705fe)))) (q (q (q (w 0x1502025c58b07ca 0x22c0c440778c02 0x4cc44181251c72 0xe8c5708d49026a) (w 0x27e46f88b11486 0x27041f280071391 0x1a8c08d89cc800f 0x1124159899d13d6)) (q (w 0xb84058807109c2 0x255c4e888831582 0x2b846a481350266 0xa0c5218a690746) (w 0x6264d588b1115e 0xcf448a8d7f140d 0x2f140488449066a 0x1e4c05386010df6))) (q (q (w 0xb164588e050f2a 0xc2418086cf15ad 0xc0c3868e5085bb 0x220c5d8821f178a) (w 0xb7616e8093012e 0x143c44186c10be1 0x4d40a38ceb0416 0x1a4416e839f021a)) (q (w 0x22bc6c2874d139a 0x86209ac8f9131a 0x143c11386450d5e 0x1a440a38ceb06de) (w 0x1d341cf89cd04a6 0x4d406b8133051a 0x28c3e8891510ca 0xf9419a8343067a))))) (q (q (q (q (w 0x22bc1f583e9077e 0x25344e0898d1356 0xf8a09ac8f907ce 0xb12101c2030bba) (w 0x23e42248203026a 0x14ec21b813d0312 0x183c4a689c107ca 0xfac1f3800703b6)) (q (w 0x24cc02583bf07d2 0x237c2e989c8800f 0x89412b8bd0826b 0x80e116828e8313) (w 0x1d1447d811b125d 0x186c28d85bf17ae 0x211c26e84490c3a 0x180437d87d91796))) (q (q (w 0x1e4c49880b10bc2 0x1e6c5338e050f2a 0x249444383eb07d2 0x76c1f38919110a) (w 0x1d241f28a8f125a 0x1c4a380070096 0x37c19440078b16 0xf9409e83d702de)) (q (w 0xfc41f789ab115e 0x76c4a683e712ce 0x76c0a380e701d6 0xf9413387a11392) (w 0x12e4a681190aea 0x46e2628ed313a1 0x1bac37f8bbd13a1 0x44c3b688a2858b)))) (q (q (q (w 0x17041888a2d0812 0x76c6f4861b0892 0x17843d08aed1392 0x36cc16287990f26) (w 0xe7c27182530d22 0x408681b30732 0x22bc2ba852f07ca 0xdf43ab898d1356)) (q (w 0x12e3a689cd0096 0x1d5c3ca85e1155d 0x122c02d811a85ff 0x52c38987150dfe) (w 0x17840ed879916b2 0x1e8460089c90b56 0x14ec09e804b05fe 0x1d5c2ba854f07ca))) (q (q (w 0x1e52025c0071266 0xf9460085e10f36 0x46e003804b0232 0x221c37d82651795) (w 0x17543ce87931a5e 0x26cc1cc42658a76 0x178421b8265077a 0x2314132c79d0f2a)) (q (w 0x46c48c83e5027a 0xbfe003804b0e92 0x1314498820f1245 0xef414f829d04e2) (w 0x122c2898399073e 0x30040c6861d021a 0xf9421b87950bc2 0x16ac0ed879b1232)))))) (q (q (q (q (q (w 0x1d2408d82ff125a 0x1c2a785750096 0x2532003c53b027a 0x9c2a4404b87ce) (w 0x1ce467587b3029a 0x1b0c5a686b70416 0x201432183e105be 0x2c42e087d1145a)) (q (w 0x2bc06f8de90c36 0xf5c15a832b02de 0xfbc1f8896707aa 0x22bc21d83e507ce) (w 0x162c4c689ab1162 0xa1c52e40278dd6 0x138c0a3814b0a86 0x94c1cf8397021a))) (q (q (w 0x1d5434182c50c36 0x162c1f286ff13a2 0x2734013811b929a 0x27242f086050e9a) (w 0xf9454687950f26 0x270449980070876 0x1a3c3f189d0804f 0xb6a0c6c6810d06)) (q (w 0x29c51686ab1166 0xcc0d282070162 0x26ac45781251106 0x36543a689cd131a) (w 0xce4588ac105c2 0x1b0c3d982310ca9 0x2c451687d10c86 0xb341698915015e)))) (q (q (q (w 0x26ac45888af0416 0x27dc147429f931a 0xdec0318223056b 0x7c47c83bb186e) (w 0xa7c09288830066 0x186c2df85c1031a 0x17842fe89c91bd2 0x26344d5813d0f32)) (q (w 0x21741ea874d139a 0xf5c0b780df02ee 0xce4a6858b07ca 0x17c4e88aa11339) (w 0x8c423c814d14ba 0x2d3410587b319d6 0x1f4440c83e105be 0xcac05780b10f9e))) (q (q (w 0x288c06f80330f16 0xf541eb816f02ee 0xf9c1f783f112ce 0xf9421b813d129a) (w 0x22c4457843b0872 0x27342c5898d1356 0x1c4e080270e9a 0x323c1f040339266)) (q (w 0x146c4218805114e 0x23e461e806700c6 0x10e41f283bf042e 0x18746f48933131a) (w 0x30c184405f8876 0x27c11e8d4912ae 0xdf447c84e31486 0x19c0318b14813f))))) (q (q (q (q (w 0x35fc1a6809f187a 0x259c24183e907d6 0x27246f4861d00be 0x6342f085fd0c0a) (w 0x10e41f287991ca2 0x26ac45888af0876 0x27043a689cd0b16 0x17e0198933000e)) (q (w 0x22741bb80bb072d 0x22c44f385d3034a 0x27e35e864d0656 0x1a0c20483190589) (w 0x46c4e881b70eaa 0x24404f89c90dfe 0xcac32680af0162 0xefc1ea8aa50d7a))) (q (q (w 0x22c445783e50002 0xdf43a689cd1356 0xe7c09882dc813f 0x255c057837706ea) (w 0x1bec503808f1c72 0x120c38687170e06 0x9c019805f013e 0x22c4003843b07ca)) (q (w 0x9e46f89c11266 0x279c32680950a7d 0x62c19586bd1106 0x3654073879902ee) (w 0x17841ea83d710ba 0x46444b8967028e 0x15d445883e507ce 0x279c116815a8067)))) (q (q (q (w 0x94c1938691051e 0x38c1cc839f09c6 0x253445883d507ae 0x30f4031811280bf) (w 0x23e40c786911472 0x1d0c32089d114d2 0xf141e083e91146 0x253402f80bb92ce)) (q (w 0x4f43a689cd0066 0x26ac21d843907ca 0x9cc297854f131a 0xce46f85750eae) (w 0x27442628cf11339 0x1e6437f87130e2a 0x1784245805b0f2a 0x46444b89dd0296))) (q (q (w 0x16ac4e485750a5e 0x46e2a7853b027a 0x2a94303809f0f31 0x253405d83e51b2a) (w 0x237c3a689cd0236 0xf943ab82730066 0x26ac003843b0872 0x14bc2a78933131a)) (q (w 0x1d24013c0270aea 0x17cc61f8c0c8067 0x2f2c2df87cc813f 0x1e4c2f086bd0c36) (w 0x365405dc79b0f2a 0x2a3c49685850876 0x46e48d83d51256 0xf94003803307ce))))))) (q (q (q (q (q (q (w 0x56e01988c5004e 0x9c1f2811b000d 0x299c498411b8066 0x1e4c0538b8e842f) (w 0x1e6c70286df06be 0xa7e3758bae84e7 0x46c1df82731d25 0x1c013892b110e)) (q (w 0xcc0ad891907ca 0x246a08dc033118a 0x99448c83e715de 0x46c01383e5027a) (w 0x10ec05d415b8066 0xf54019892d0aea 0x9c0ad8d950236 0x85a0adc3e5000e))) (q (q (w 0x1d0c3a2892f0c82 0x56c48d83c50782 0x9c00383e50eae 0x2314019811b0a5e) (w 0x1e6c5eb40078066 0x51c5e9828c804f 0x400380aa8067 0x46e37d8560800f)) (q (w 0x28120adc5d3179d 0x1c2224217800e 0x56c6a68bc484cb 0x1bec21589e7038a) (w 0x17f445887910662 0x16b431c415b951a 0x1a9c4f8427397b6 0xb7654e8966858b)))) (q (q (q (w 0x13442e980911781 0x172c5bc8bc485ff 0x50617f81410a56 0x4a17fcceb11dd) (w 0x1b2009c17b05f6 0x109408d42fb8162 0x1e846f78a8d1a02 0x380208dc5fd0a9e)) (q (w 0x1f426043118446 0x19a435982188633 0x6fc215432994ae 0xe7e3008a9a8687) (w 0xc7a1dec2171259 0x1dbc46c42b7856e 0x28f42b2431f8eda 0x2d7c10a43c18ad6))) (q (q (w 0xf1619a8440842b 0x2a521e5c52915c5 0x56c458811b048e 0x3404546870311be) (w 0x1d2421b87a10bfa 0x46e3a482171392 0x7dc1238e450c75 0x311c381852b11be)) (q (w 0x1e842fe8d01042a 0x85c4e443e99162 0x46e3a4811b07d2 0x280a1f5ce0d0781) (w 0x24cc46289e70baa 0x1c0c0e48055015e 0x383468087950782 0x15608d85fd0f42))))) (q (q (q (q (w 0x15602a811b0779 0xf1c149825b0225 0x155c5e486688237 0x1e543c985e10dd6) (w 0xf1e50f8a90877b 0x6ec2df8d0304e5 0x14ec09e8b470bc2 0xfb608c87a10b16)) (q (w 0x9454a82fb0295 0xda413087c512ce 0xe0c6e3893f19e2 0x22bc2c58007163e) (w 0x464458898d1356 0x1bfc601879085f7 0xfb407582fb13a2 0x162c4a6811904ce))) (q (q (w 0x99e3d0852f12d2 0x1c5778a9d1235 0x246c55f8a9485f7 0xda412988e31246) (w 0x2c7c1c18dc719e2 0x389a1f6c119110e 0xfb449886ff1806 0xedc48c811905f6)) (q (w 0x10dc09e82670e92 0x14bc4b4858b000e 0xbee02a8267858e 0xbee17d82170409) (w 0x46a1dbc055058d 0x344c47c84410286 0x300c3c78113058a 0xc7c4f388a304e6)))) (q (q (q (w 0x267410a80b111be 0x14ec09e88b112ce 0x15411d8217000e 0x19041de8421084e) (w 0x30bc17d87a10a5e 0x11e40dd85bf105a 0x1d5c2c58683148e 0xdc417f80248237)) (q (w 0x110c18f8d131146 0x85c297800704ca 0x162c3418c2f0c82 0x46c3a4891b0eae) (w 0x108402a88a10476 0xf1c3418641077a 0x1d5c3d0852f0b16 0x297208dc2fb076e))) (q (q (w 0x1bd423b8669041a 0x21cc3b6876f107a 0x44c3ec87d11146 0x1a0c3ab852f022e) (w 0x91c72241438c82 0x279c3d08c4704e6 0x344c22042479162 0x300c0a1c13f0286)) (q (w 0x237c10a80b1048e 0x4f44c688b112ce 0x8ec00380010a76 0x108421380551142) (w 0x162c3418641077a 0xbec3ab87a10a5e 0x50c557424781d6 0x279c05882730bc2)))))) (q (q (q (q (q (w 0x246c46282150baa 0x91c3a48887123e 0x109c210811b01d6 0x19041de823b1142) (w 0x429d813d0d06 0xbec2c58055000e 0xf1c1db87570a5e 0x1d24498411b8f42)) (q (w 0x382c4ce414393a2 0x1d2466d882d0916 0x1bfc3c885e10eae 0x382c491423b8f42) (w 0x8ec66d882d0916 0x1bfc3c885e10eae 0x257448a423b8f42 0x1ca441a8d7f133a))) (q (q (w 0x4fc0e183c511f2 0x8542958c03021a 0x17e43ab87491162 0x1bfc3c984270f22) (w 0x342c705413f8f42 0x17544f3896b0b5a 0x221c49988c5042a 0x1784213823b027e)) (q (w 0x50c37f87910f26 0x14ec09e87a10236 0xbec2c58055000e 0xf1c1db87570a5e) (w 0x274a02ac217040a 0x1544a980550002 0x8fc02340558002 0x5646d1411b80e2)))) (q (q (q (w 0xf5c26782c902ee 0x4fe372885d07aa 0x5662b284af0ad5 0x108c1ea832b0f31) (w 0x8ee50b80ae842f 0x64c0928daf0035 0x68c061819e8327 0x8fe5ab82da8187)) (q (w 0x15ac3cc866f0781 0x2bc69382670bfa 0x87c16981771446 0x22c409e83d507ae) (w 0x99c2fe83ea848f 0x4f41238425026e 0x91e1708377024a 0x17842fe88971381))) (q (q (w 0x99e69e83d484cb 0x12145bb8159058d 0x11c2df85d308da 0x4dc0458071034a) (w 0x220c1338425152a 0x85c4f3874d0a76 0x62a0acc2e11162 0x882139c3d51b2a)) (q (w 0x37bc1e0818b04d6 0x62c2e580c2858b 0xe0c129822107a6 0x9cc16289c10232) (w 0x56454480a5026e 0x1c09e82e1048e 0x2534132821713ce 0x2d3467f41599162))))) (q (q (q (q (w 0x56400b817b07b6 0x99a0acc94d04ca 0x217457081390bfa 0xe8c5418421154a) (w 0x143209cc13d02b2 0x133c2b0882d09ca 0x56616882c90dca 0x5640c5cd0909b5)) (q (w 0xf546ca817705a2 0x414073823d07ae 0x91e00986e511b6 0x2bc0ac835712f9) (w 0xaa20acc6e509aa 0x564029805706b2 0x236c1238423084a 0x1d340738377020a))) (q (q (w 0x14e11e80130dca 0x23c0d285d31789 0xb440c580af13ce 0xf546ca81770592) (w 0x4e4029823d07ae 0x279c1ab87fa82b3 0x172c26d418b815e 0x17e46bd42478ba6)) (q (w 0x91c0d1809709b6 0xf02123c2d107a6 0x2ad403642738bfa 0x940a3814b01d6) (w 0xdac13082ff0f8a 0x46458f8cf10706 0x21bc13988750a5e 0x2a2a012c58b000e)))) (q (q (q (w 0x388c33d84db054e 0x5bc0bf80df004a 0x22ac445824707b6 0x2264449805700b2) (w 0x4dc0c5800b0092 0xdec0ac8423084a 0xa0c3a6813d00a6 0x4e411e80130dca)) (q (w 0xe8c092837a8017 0x4e4372823d0016 0x6846bd8ec28017 0x174c2e58192804b) (w 0xf4c16b80248093 0xe0c08c8e0e804b 0x94110825304fe 0x41407a88830092))) (q (q (w 0x279c4a6800706f2 0x22c44f48a95042e 0x1a446318546804b 0xed447c89cd0e66) (w 0xf40d285bf1356 0x2534003800d003e 0xdec11180b10b16 0x12609e84370776)) (q (w 0x69406387a10c75 0x7446d982b480a7 0x23e44e684470d22 0x16fc35a89ab076a) (w 0xf6c0b780df00a6 0x1241258017043a 0x2c4012837b0446 0x85c4f389e9152a)))))))) (q (q (q (q (q (q (q (w 0x4f44a683bb04ca 0x1d342c58007086e 0x17a012c8b10016 0x17f447c89cd067a) (w 0xdf4210801513d2 0x1d34000813d004a 0x320200ac00b0c1e 0x10dc09e81251b0a)) (q (w 0x2272009c0130dca 0x2a642108b9b13ce 0x2e00580150026 0x287417282e90ca9) (w 0x24544e6818d0b82 0x1784303861b1bd2 0x220c1338b4d003e 0xf544e481db0b16))) (q (q (w 0x1bfc6b0401380aa 0x140c0a1899d0d3e 0x273417282e91552 0x37c0098015922a) (w 0x36541eb816f02ee 0x6a4183874d10ba 0x76c003858b088e 0x4e00580551392)) (q (w 0x196439f86451929 0x273417282e90672 0x11c236898d122a 0x7c082808b00e2) (w 0x1d643a682e11106 0x162c4a684470352 0x1544e481db000e 0x8fc70c40258162)))) (q (q (q (w 0x3d40bd80e507b6 0x14ec21b813d004a 0x4c2118a95002a 0x253422388b10e9a) (w 0x1544e481db000e 0x76c2238b2f0016 0x4e00580071392 0x24c08d84f7027d)) (q (w 0x32ec0928bc5015e 0x5dc16482d11162 0x1b941eb83d51b2a 0xc3c65185f2802b) (w 0x186c2d783450142 0x1dec22385bf1702 0x25f45c587d307a6 0x2064058835713fe))) (q (q (w 0x49405781db103e 0x22c44a689c907c2 0x8f400a8423084a 0x1c000853b0506) (w 0x2c1df858b00aa 0x5600986e505be 0x35c61488e50dc5 0x20746408d851b66)) (q (w 0xf8409287590d22 0x22bc4a688f9139a 0x1b9400a89ab131a 0x10dc09e801305be) (w 0xefc2c58055000e 0x5d41bd40138e9a 0x162c1d182e115c2 0x56210885d06fa))))) (q (q (q (q (w 0x76c00a89cf1229 0x193200ac0071392 0x545b98cbb028a 0x2c0098421154a) (w 0x4e2fc8dee8017 0x1b8a005c00b1265 0x56a00ac0071852 0x1c58f89c10f42)) (q (w 0x10dc4b3894d06d2 0x1db41e840258016 0x1fac41e821302e2 0x3ac42a88530f6e) (w 0x170c2e0814d0be6 0x43b98ab50966 0x1260ed8007088e 0xfec16f828313d5))) (q (q (w 0xe1418788af1356 0x14e3ac896706d2 0x14c47c818f0029 0xe1c22381110092) (w 0x76c1fd8b1f070a 0x1d641b480251392 0x26344578967129a 0x120c2c580071356)) (q (w 0xa3200ac0550016 0xfa4590402598fa 0x8f41d1837b024a 0x24cc00a8483027a) (w 0x502024c0550016 0x85405281f706be 0x12447c88b10f42 0x54241853b027a)))) (q (q (q (w 0x12600580551266 0x39c0928ad114bd 0x14e11e83a306f6 0x14cc42b8841013d) (w 0x163c01987d50f9e 0x229a019c58b180e 0x211442187b7189e 0x309c2e1861d0a36)) (q (w 0x36c019810f18fa 0xcec0c78c290002 0x51c2c78007088e 0x3122019c58b03b6) (w 0x1f3c3ec882b188a 0x291408b8113187e 0x51c019852f0eae 0xcec0c78c290b1e))) (q (q (w 0x76c003858b088e 0x2e418882068067 0x69c1f18a1d0ca6 0x16fc2e185c10a86) (w 0x9629d8025051a 0x143c3228c1f1bad 0x1f4442f87b306de 0x150c05c40578f9e)) (q (w 0x86202cc5c30b82 0xb0c3db82bf06de 0x287428d8655108a 0x187c2a285e709be) (w 0x2dbc02b80590c36 0x162c145828900ce 0x23c4364405781d2 0x89c287876d10be)))))) (q (q (q (q (q (w 0x2cc08988a30f9e 0x52c012852f0eae 0x3a43a689cd00ae 0x63c19a833b0066) (w 0x23e401584471852 0x1244e481db00a6 0x162c0038437027a 0x541be848305be)) (q (w 0x26344d580551266 0x237c0058967115e 0x2ba200ac7490017 0x1e6c2ea8dcd0026) (w 0x21342188e0a8027 0x140c49889230d3a 0xf1c17282e91552 0x1c223875911f6))) (q (q (w 0xcf4471402580aa 0x111c48c802511f6 0x311a003c007002a 0x24b45e5861b0bc2) (w 0x2f5c2df85d70b9a 0x162c3cd8151004b 0x1e0058015000e 0x1afa009c0131259)) (q (w 0x1d24009402b8df6 0x1c019c00b03b6 0x12600a88c4800f 0x2ec0094007800e) (w 0x14e2eb8bca8027 0x2c467858b0025 0x1c2108d95002a 0x23140198015118a)))) (q (q (q (w 0x1e6c0124007802a 0x5433e8e930b16 0x4e02a800b000e 0x4c0ed867d1259) (w 0x1c0058055002a 0xe8c47b40078092 0x1c0008e888017 0x60008007126a)) (q (w 0x3892003c2390555 0x122c1cf401384e2 0x9600089b6802b 0xce2848d9d0de9) (w 0xe5a024c1ab1c05 0x393400e40558742 0x120c4bc401d83fa 0x17e34e8b3880af))) (q (q (w 0x275a038c2691121 0x27e2ab8555023e 0x28626884d90dd1 0x2ce1cb8abf16bd) (w 0x2e9a05dca551b25 0x17a42ad40db881a 0x44e294872a821f 0x16208bc68d0cc5)) (q (w 0x36cc4c88bdf01d2 0xfec6f040598d26 0x33b4417411b86d2 0x6dc4eb849100c6) (w 0x2c7c12a825d04b2 0x14bc2ac88970712 0x1dac5bf41398232 0xbdc275865a827f))))) (q (q (q (q (w 0x11f470841418d8a 0x6cc09141458902 0x29520a5c389070a 0x53622f845703f6) (w 0x12220a8c1290acd 0x71a01fc03f09f2 0x1a640b441598b76 0xeac0978d1f14be)) (q (w 0x1c920adc07f0b32 0x2bda0b7c69b0df2 0x146430c40eb81d6 0x1b6400841718aee) (w 0x31ec16041758d96 0x2fc41cc418b84aa 0x6361d28017024e 0x2db20c7c74f00c9))) (q (q (w 0x1054524419381e2 0x28ba0d4c45f08b2 0xdc06a41ab8ed6 0x13040b084bc8367) (w 0x1e134800682c3 0x38da0e3c0731a81 0x39520e8c7a3104e 0xecc0a641db94f2)) (q (w 0x81e1b38a54829b 0x117a109ca550475 0x2932103c459040e 0xf5210ace4d02ae) (w 0x1e7c3ca42178816 0x41b94221882e 0x221c3a488b08477 0x4540e98146847f)))) (q (q (q (w 0x91e0ec89b0828f 0x1e0a132c0671765 0x2dc148426798de 0xd541dc40b7851e) (w 0x50a139c45b08b2 0x27840a1427f8d2e 0xa3632f84988513 0x50a153c65f0935)) (q (w 0x19d40a142ab8dfe 0xafe33d8142856b 0x50a162c6770285 0x19fc0a142db8cf2) (w 0xa0632f828085cb 0x225213ec65f04f9 0x1a6c0a142e98cbe 0xbee32f86a885ef))) (q (q (w 0x50a183c69f0285 0x9c40a1430f8d3a 0xc4637c814284e3 0x50a18fc7050285) (w 0x12540a1432b8e02 0x9de13b81428677 0x50a135c26b0285 0x9e40a143458ce6)) (q (w 0x9d613a814284f3 0x50a1b9ca650285 0x2dec0a143799672 0x9be1378142876b) (w 0x50a1dbc93d0285 0x308c0a143bb980a 0xf065fd8142877b 0x50a1e2ccfd0285))))))) (q (q (q (q (q (q (w 0x34340a143e194ce 0xfa6688814287c7 0x50a1f5cb290285 0x2a840a143ed9a5a) (w 0xfde6be814287eb 0x50a200c65f1301 0x38ec0a144099c5a 0x10b632f8dfa881b)) (q (w 0x50a218ce430285 0x197c70f44339cae 0x10ee51481428873 0x50a21ecd210285) (w 0x42c0a144419a56 0x113632f8b428217 0x50a229ce8b0285 0x2c3c0a1447b9ad2))) (q (q (w 0x70e0e1814288fb 0x50a240cac30285 0x4c0a140098012 0x120e67181428027) (w 0x50a02fc05f0285 0x197c0c6414382de 0x1c0c20c879682df 0x12163a38876831b)) (q (w 0xc6224ac3ad08bd 0x39ea18cc6a70a52 0x126657e812f0b3a 0x121644180010909) (w 0x186a21fc68b087d 0x1ed20d6c5ed035a 0x123c62d404d809a 0x129611685028937)))) (q (q (q (w 0x2ba257c32104f5 0x8fc52a40af847e 0x137611f8a7089b7 0xd3226fc23f1579) (w 0x8fc539434d847e 0x138e11f8a7889c3 0x2d7a275c23f1529 0x8fc52844f7847e)) (q (w 0x140611f8b6089f3 0x135a267c23f099d 0x8fc52c44d7847e 0x135611f84d48a0b) (w 0xd6a234c23f08d1 0x8fc5ff435b847e 0xfe611f83f88a0f 0x3312284c23f1581))) (q (q (w 0x8fc6b34511847e 0x146611f89da8a2b 0x10c228dc23f1491 0x8fc0964431847e) (w 0x14b611f8e4c825b 0xc9221ec23f0879 0x8fc29e4325847e 0x139611f84e48a7b)) (q (w 0x184a0ebc23f03ad 0x8fc059453f847e 0x150611f8e4a8167 0x2ea0a2c23f0289) (w 0x8fc00e40bb847e 0x76e11f81da803b 0x84a0a6c23f0299 0x8fc1034213847e))))) (q (q (q (q (w 0x85611f8214840f 0x11520d4c23f0351 0x2a626d80af0152 0x5c16686e50309) (w 0x8fe1b08b5c830b 0x2ba05fc2d3017d 0x116419081bd019e 0xef45b48396819f)) (q (w 0x464525432184ee 0xef609580ae86c3 0x146a2a1c3ab08f9 0x113e1d9844f073a) (w 0x1ac04487cb0f89 0x117c1b385008113 0x154e1d4854988b2 0x11720e8c41703a1))) (q (q (w 0x1e428045618a02 0x104c296456788fa 0xf5a2b4c55308ae 0x6f422d457589b6) (w 0x10aa2bbc1370392 0x734275832309ee 0x1e4c3c887251c7e 0x163a2ccc6810b1f)) (q (w 0x347a2c7c2ab061e 0x5aa0adc15b051a 0x1e40b545d38a5a 0x1b3418887248bbb) (w 0x179e18787a906c6 0xdca2f7c3110d7d 0xaac3c843738b2e 0x54619d81508b2f)))) (q (q (q (w 0x7a62b481e909bd 0x2ba2b4c3b3167d 0xb5405745f193ca 0xecc0f8845c85ab) (w 0x2afc280847c8c0b 0x125a23ec271074e 0xeac009843100fe 0x271c28083988027)) (q (w 0x7ec2714611874a 0xd8c309c51908ae 0x10be0fd842e8c4b 0x8dc135830f1a1d) (w 0xa4c03187bc8c5b 0x1a9c69946338ca2 0x16262c48cde8c97 0x30e06184dd033d))) (q (q (w 0x10ca0edc9e503b5 0xa221a8c3cb06a2 0x2b9452642898ace 0x2ba219c52d04da) (w 0x184a1a4c3570692 0x12845f043578f46 0xff400444a1958e 0x13762be8cf68013)) (q (w 0xafa2b3c3630ad1 0x1d1c03245698676 0x1ea41b1814c8c27 0x19361888ac4829b) (w 0x8122d0c5a10409 0x7e410246518f56 0x19663d2820483f3 0x81232fc7a70409)))))) (q (q (q (q (q (w 0x1eb410245a38b46 0x188631082048cc7 0x8122eac5d50409 0x7cc10241f783ee) (w 0x173e2e7820483e7 0x812337c7a10409 0x148410245d18ba2 0x17f62fe82048a43)) (q (w 0x8122fcc5f90409 0x17fc10245fb8bf6 0x188e31182048bff 0x812292c5250409) (w 0x18bc10245278a4e 0x14ae29582048c5f 0x812318c6310409 0x18ac10246278c4e))) (q (q (w 0x169e2d382048c57 0x8122cdc59b0409 0x1654102459d8b3a 0x7fe0ff82048b2b) (w 0x812314c6290409 0x172c10245c98b92 0x17de2fb82048b97 0x8120f6c1ed0409)) (q (w 0x79c10241eb83d6 0x806100820483cf 0x8120fec1fd0409 0x18d4102463f8c7e) (w 0x18e631c82048c6b 0x81231dc63b0409 0x18f410246378c6e 0x182e307860a840b)))) (q (q (q (w 0x1822303c60f0c0d 0x183c28546098c1e 0x176630785d88a17 0x16aa2edc60f0bb5) (w 0x183c2d445ab8c1e 0x76053801c8b53 0x6a20c6c7a30319 0x1d7c0d541a9874e)) (q (w 0x4fe3af813e8357 0x5420fdc1fb047d 0xecc21741518b3e 0x10be3538566847f) (w 0x43a0ebc0a503ad 0xea40f4410f8eba 0xa261d9828883d3 0x6c2219c3b30865))) (q (q (w 0x1a3413241b18ebe 0x27e3b2809e84cb 0x2aaa2b3c75b11d5 0x14194460f8ec6) (w 0x169c0ff863e800b 0x137c195872a8653 0x17f43c8463d815e 0x19d63a489248ce7)) (q (w 0x18d233bc5250e59 0x341233cc63901a2 0x19d44d5467b8676 0x19f629584e28ceb) (w 0xcec1f481450979 0x51629285a10bee 0x19fe19d859b0979 0xaa2346c5ff0f2d))))) (q (q (q (q (w 0x354c280851b00fa 0xe8c11b826915c2 0x149c10082048747 0x60c35d80188d27) (w 0x64401d84ff0212 0x646388868c8213 0x14020f4c1e90aa5 0x148431f44ff8402)) (q (w 0x9f610d827c8aa7 0x126657884150931 0x292c64c8255176d 0x104c13e468d9306) (w 0xe6e1d4839b1b0e 0x2c9234bc6751431 0x19d45dd46998cea 0x1a7633a87bc8d37))) (q (q (w 0x1f3a34fc6751071 0x19d405146a98cea 0x1abe33a87d08147 0x1f62358c6750fa9) (w 0x19d441f46bd8cea 0x1b6633a883c8d8f 0x1ec2370c6750f75 0x19d426646e58cea)) (q (w 0x1ba633a8c4a899b 0x31fa378c6751459 0x19d437146f58cea 0x1be633a8a128dc7) (w 0x27da37ec6751951 0x19d45f346ff8cea 0x11be33a846e8e03 0x252a0efc67503bd)))) (q (q (q (w 0x19d450e47058cea 0x1c3633a8cd28e13 0xe2a38ac67512a9 0x19d4307438b8cea) (w 0x2e633a80b88c1f 0x27ca38bc67513e9 0x19d4002471b8cea 0x171633a85c4800b)) (q (w 0x2fda02cc67500b1 0x19d408d47278cea 0x18ce33a86328237 0x311a33ac7b70d39) (w 0x25a4399c5fd0cde 0xbdc0a2475b929e 0x18f20a2c33b1a0a 0x18f6331820103da))) (q (q (w 0x18fc2628b630071 0x166c19d863d0cfe 0x182233fc52505ee 0x5fc061475d8b76) (w 0x1d7e43585f48187 0xab23b1c5090e55 0x17f43ca42ad80fa 0x19de35386768ef7)) (q (w 0x1e060fc85cb0c75 0x158629586310ac1 0x8ac19b833f0d31 0x19c1328117131e) (w 0x14ac102478b84ba 0x1e7629284c48f1b 0x36942ed8d990425 0x176e36e89068427))))))))) (q (q (q (q (q (q (q (q (w 0x1e860f68201015d 0xc123d2c34d0e51 0xd6457143059396 0x1e9e24b82b486b3) (w 0x115c22c81ed0a35 0x140410081a88f57 0x15f42f485668f5b 0x183e058860e8acf)) (q (w 0x1c1a3d7ccb50529 0x174444d43238646 0x2bec1f647078b92 0x1ed62fc85968f63) (w 0x332a0fbc1f7015d 0x49c08547b98d12 0x4c4057410b8812 0x1eee09380ef1da2))) (q (q (w 0x184607881270c21 0xca3dec2290e35 0x1b0c3de47c98636 0xf9c22247bd8d8a) (w 0xc6c55980328f97 0x27543338789036a 0x1904238820f16b2 0x198c64e420f891a)) (q (w 0x158633185608f9b 0x1f3e2808b6b0a29 0x2bea3e8c07f133d 0x2efa3e9c33d045a) (w 0x9543d947d5845e 0x329449f83850222 0x31c06084c08fb3 0x1a64418849a8183)))) (q (q (q (w 0x126e08c81150d3a 0x115a3d6c6630f59 0xe9c1b187ad0cc6 0x12ce2f484b28f5b) (w 0x1f6e33181ff08b9 0x40e2f484b30205 0x1f7e25684e7106d 0x155424888310ebd)) (q (w 0x2a143c387390ece 0x18623afc5e90af2 0x33ec3ef47e3817a 0x122c16d86810ebe) (w 0x145c30c82530dd6 0xc6c39c85550cca 0x276408f8aad070a 0x153c23287870ece))) (q (q (w 0x15e454287691226 0x98a3afc5e90eb2 0x12b41c580690006 0x1c343e1880309ce) (w 0x1d7c35480a3013e 0xb6c28b86810c32 0x94c18d848b0cca 0x1d9c37583850aaa)) (q (w 0x47c08e87390ed2 0x27645428787155a 0x153c3ac891308ca 0xe54f85e90af2) (w 0x22d4471814d1239 0x22f40a6897080d3 0x232208fce770e8e 0x25441b187a90c0a))))) (q (q (q (q (w 0xf9408f88e71172 0x47e00183fd07e6 0x23241b187a913d9 0x139e47388b912a2) (w 0x145e39b8661193d 0x23d20a6c14d1181 0x139c750814d0e8a 0xe0428b877d0d06)) (q (w 0x1d6460089bb06fe 0xc1fe83f30bd2 0x1df208fc11f0a5e 0x145c2aa414d8aa2) (w 0xe2228bc5e90e7a 0xdfc2ab414d829a 0x145c0a6837f8e82 0x1d6408f825d0d16))) (q (q (w 0x47e00185e90af2 0xe2439c8665193d 0x4641bf85570ab6 0x17a42bc8759023e) (w 0xc3c47a411f8006 0x17d4356865504fe 0x1cf4131820d0d02 0x91c05188711006)) (q (w 0xb6c2018405071a 0x155c39c8c9f0dd6 0xdfc1c48253023e 0x15e42ad848b0006) (w 0x5362f481190eb2 0x1acc35682f5068d 0xa42fa83df052a 0x19c37f8ad3005a)))) (q (q (q (w 0x1bac16d8681029a 0x327c402880f10e2 0x275c35480a304a6 0x1ce429b848b0dea) (w 0x155c2ad82470712 0x464232838d06fe 0x17a42bc854f0eb2 0x100c20283fd07e6)) (q (w 0x186a014c11f0006 0x8360ef814d8b8e 0xa5425986f5102e 0xfcc2f485790716) (w 0x91e0018403080a 0x17a42bc84b312b1 0x17d4264824684c7 0x14dc29a8c9f13ae))) (q (q (w 0x30042ab855b0e72 0x1194014811f0702 0x98c05188710a9e 0x15e42f48759071a) (w 0x91e0018403080a 0xb6e25181df0c39 0x17d217ac5e9071a 0x1cf464f82190d66)) (q (w 0x1ecc17a85550e72 0x21c42a7846500c2 0x8662f4838d0146 0x327c2fa84c90419) (w 0x336c5a28739041b 0x47410c89d7013e 0x21c412383890522 0x98c37a80a3102e)))))) (q (q (q (q (q (w 0x47c201840507e6 0xc1bf838d0052 0x8663ac85790bd2 0xd1c115898f0f65) (w 0xe043f082478516 0x275c04f810f0a6e 0x1f0c37a83f30bd2 0x101420186a9101e)) (q (w 0x14bc29a820c813f 0x21c440b85e90e72 0xb6c149410f8146 0x155408e8381048e) (w 0x203c04f810f0aae 0x10141f986f50d52 0xe342a784650806 0x171c30c409f8bd2))) (q (q (w 0x43c05e814c821f 0x20c443585f50992 0x1ecc01884750922 0x27ba05eccfb102e) (w 0x11d4264884f0062 0x21a424885f502e2 0x14d464f80bd105e 0x155c2ad87390a6e)) (q (w 0x33ec1c082551802 0xc201809f0206 0x153c2328029023e 0x15e42f48759071a) (w 0x1a441e340318432 0x1d2403440318062 0xc401483fd09ce 0x186a014c00307e6)))) (q (q (q (w 0xec0d040318fc6 0xd3c2964069833e 0x2f60148932813f 0x1a7a081c3af1bb5) (w 0xa4519410f9062 0x2d4c47c411f817a 0xb841118163066a 0x7c408180fb075e)) (q (w 0x237c461885d1312 0x4341c0897912ce 0xfcc01483e51802 0x225c00183fd017a) (w 0x2a4a001c5e9023e 0x4742ab40298766 0x149439140bd8a6e 0x4763a286128207))) (q (q (w 0x2e5208fc74f03c1 0x18f431d414d8b4e 0x18ec0e6860c82e3 0x18fa0f0c4d10a42) (w 0x16b2106c5a10a4a 0x86631d86390a4a 0x15a2123c1bf015d 0xce434e426384d6)) (q (w 0xcc41a1426b8682 0x1e54145c4f709d6 0x149c05742db8f22 0x19e4145863885eb) (w 0xa2e2ce877b0f22 0x2ba198c4211b29 0xa221a0c1fd03d6 0x159c42c4289887a))))) (q (q (q (q (w 0xd0e07988750a1a 0xd1e1d583630c95 0xd0e1468d1f0685 0x1d44308898910d9) (w 0x58c5ae803b0686 0x9a41c986a30e42 0x140403c82a90566 0xd8c01483570f52)) (q (w 0xd1c14482150756 0x159c33142158cc6 0x1e42808454868f 0x113c21982a9069f) (w 0xef40b343578756 0x8fe29683ab047e 0x4bc1c0ce8111ad 0xd5c136823f04d2))) (q (q (w 0x1f3c1c0438b842a 0xeac1c5816b00f2 0x9b411f852d04d2 0xa221c0c21506ae) (w 0xd1e1d58381068e 0xd1c28680ef11a1 0xeac0b58d2900fe 0x9b411f852d04d2)) (q (w 0x1b521a3c21506ae 0x18dc293850d01f2 0x39f40dd85e10b7e 0x39c2b98c4d155e) (w 0xe2e093810d0eaa 0x94c1c5864b1325 0x2bc144838104d2 0x146c15986810a5a)))) (q (q (q (w 0xd1c0a783ab0256 0x8541ab826d047e 0x11a418c850c8717 0xe2a1c6c54f054e) (w 0x9a4144838d0202 0x85411f81270702 0x9b41a3812b015e 0x15f4626438b86ae)) (q (w 0xacc340838b091a 0x434095814f0a36 0x94c1d58381068e 0x8541ab826d047e) (w 0x31320a7c2890eaa 0x15f424686890eaa 0x1e428084e0868f 0xeac1a3810d02d6))) (q (q (w 0xd5c136852d04a6 0x5aa1c0c289042a 0xe2e1d58c910fa2 0x4ac1c9851b08a9) (w 0x14b41d583810716 0x53c10a835704da 0x4bc2ee87ce8703 0x1e8c4e1438b8756)) (q (w 0x14b41c5814f0702 0x53e10a835704da 0x53c0d4809f0865 0x1fc2d3816a813f) (w 0x856351892e829f 0x26e04d84fd03c1 0xa6403c85010729 0x58a0f0c09f0756))))))) (q (q (q (q (q (q (w 0xd5e1d58a4d0a5a 0x168a1c0ca4d0ba5 0x1444468438b97de 0xd5a1c6c99d0f52) (w 0x5b2079c12701e6 0x29fa1dec1ff0b46 0xeac09e85670e8e 0x1f2466743f38512)) (q (w 0x1ea44e94433989a 0x7441f9843d83d2 0xeac0208357077a 0x159a1f9c38d013e) (w 0x18fa227c2890756 0x140429584659746 0xeac11a87db0cc6 0x128e0ff809f0546))) (q (q (w 0x1f6c331878d0a01 0x135430684b383fe 0xef468c80fd0946 0xeac22781ff0b46) (w 0xa3468f809f0546 0x3f63bc80f30512 0x27043d4851111ad 0xa3468f838d01fa)) (q (w 0x10f207ec3f30512 0x74442c43bd83a2 0x3f607e83bc87e7 0x26bc4dc85670f59) (w 0xeac0938b031922 0x26c0fd43bd8512 0x198c28085110a56 0x26e42b381ff0fb6)))) (q (q (q (w 0x8d456789af03a2 0xa8c14483ab10ee 0x2d7204dc09f0536 0x1f6c0b685010ac2) (w 0x26e44d7856703fe 0xf41ab81d1025e 0x3f41de809b0082 0xa8c14483ab071a)) (q (w 0xe0204dc09f0536 0x1a9c04d40fd8756 0x141428d8a768137 0xeac2d28ab91a32) (w 0xa9c07986f70a5a 0xd1a0fdc28902b6 0xac4286887504a6 0x3464086851b14ee))) (q (q (w 0x1bdc29683ab01fa 0x7ec079828902b6 0xd5c0e88342846b 0x14341d58347021a) (w 0x3cc144815b10ea 0x168c1d582b104a6 0x3ce1b181fb046a 0x146c0adc4150739)) (q (w 0x27c1d5821b14ee 0xac41c9845483f7 0x1041ab812b0a36 0x14b404f83ab01e6) (w 0x16a2079c1fb0dee 0x209c317821b8632 0xa9c15888bb0726 0x4ac097851b015e))))) (q (q (q (q (w 0x10401e8357047e 0x27c14483ab008a 0x26c07986f70a5a 0xd5c07788d4807b) (w 0x3cc01e8877024e 0x115201ec09b03f6 0x9b4296809f052e 0x1ea446f409b8756)) (q (w 0x126410d87ac81e7 0x3bc29f846b09aa 0x140420b81a901e6 0xd5c0b580410136) (w 0xf429d809f0756 0x26e136852d04d2 0x1432079c21b0fb5 0x8fc0208875068e))) (q (q (w 0x43414d82530986 0xa9c13481270a7e 0x9b404d8289025e 0x2bc15380f3013e) (w 0x4ac09783930a7e 0x9a414b809b024e 0x27c14483ab04da 0x1eb204dc03d0a76)) (q (w 0xf429d842f0b52 0x14ac31f40f38136 0x198c30685b70a02 0x7fc0e884b30fb6) (w 0x26c1d5815b0a36 0x159c09041fb81e6 0xcca090c8d711a2 0x265210dc52d08a2)))) (q (q (q (w 0xbe211ac9bd17ba 0x39c11a8b591cfa 0x7a4389821b02da 0xa243aa822303a2) (w 0x56c28d82b10d02 0x3f4086809b0756 0xf40fd858301e6 0x1a9c04f8239043a)) (q (w 0xeac0ad851b0562 0x744090415b8136 0xa2404f8223085e 0x7c401e81fb0136) (w 0x48607983ab02da 0x7c4090824510d9 0x49c1d5809f02da 0x4860ad80f301fa))) (q (q (w 0x10443a8e7d07e5 0x49c0fd815b0242 0x27c07980fd021a 0xeac04d8acf007a) (w 0x7840aa834e807b 0x27c01e82a10756 0x9a47588006807b 0x9b405740078756)) (q (w 0x1a0c4a489988137 0x8dc157409f8d12 0x38dc74440f384d2 0xacc3a7836500ca) (w 0x3cc286874d0482 0xf44b683ab027a 0x38dc0c7899e81e7 0x3cc03c894901fb)))))) (q (q (q (q (q (w 0xf44b6813d1246 0x4f403c80fc81e7 0x234207ec03d12da 0x19a2090c3ab1da2) (w 0xe4c4ca8c01053e 0x38dc090810d025e 0x264c03282531d12 0xeac09e874f1016)) (q (w 0xf44b6809f0eaa 0x1434134880a813f 0x19041d5809f01fe 0x1a8c07e8283142a) (w 0x27e49189e301e6 0xeac567826d0f75 0x350c0698d4681e7 0x3f629580d481a7))) (q (q (w 0x2314090c9bf1da1 0x35940578a5f02ab 0xeac0978aeb083e 0x2a0c178415b9236) (w 0x1d343a780651d12 0x4bc1d5813d02b6 0x2454092800a82b7 0x93c43c418f8e92)) (q (w 0x63c4628e9301e6 0x297c0ad83bf07ba 0x24720adc3ab025e 0x232a0c7c15b007a) (w 0xdec02b8dfd146e 0x63c3a48ebb0016 0x4bc52f803d02b6 0x2a0c0c3400b8756)))) (q (q (q (w 0x35740e285bb0eba 0x167409787bb01ca 0x232a02bc3ab0cda 0xf409783ab111a) (w 0x56c0538a4e82b7 0x4bc1d5807302c6 0x167c146805682b7 0x2ea4336826d04e2)) (q (w 0xf40ad887d1606 0x56e1d5812f14be 0x56c01e80ef1195 0x3e44654187858e) (w 0xf40ad818710fa 0xb1c1d5812f14be 0x61e57582c682b7 0x63e03c81fd02d5))) (q (q (w 0x7460e6828d0ac5 0x63c52780af029e 0x1674567826d04e2 0x61c163812f0756) (w 0x9c40e880ae829f 0x1fc03c8acf04da 0xb1c09783ab02d6 0x2c222416b830e)) (q (w 0x73c1f2815b0017 0x5ae0c3816b058e 0xb1c0c383e50015 0x9b4567400b82b6) (w 0x23120adc2c70756 0x2c0e7816301fe 0xeac039815b111a 0x13da005c2c7025e))))) (q (q (q (q (w 0x1354304886d0242 0x53c1d58a5f0016 0xb1c097856b039a 0x3cc462400b830e) (w 0x2c0c136805701e2 0x2c16381870756 0x24a411d89348017 0x2c146840880af)) (q (w 0xb1c097816b0b3e 0x10741c5891a8017 0x58c0df801d015e 0x36e402b89350202) (w 0x1cc1f2800b0a9e 0x13da00ec3ab1412 0xeac007801d02aa 0x3acc1d58dce803b))) (q (q (w 0x16a200ec01d0756 0x3ce0b3816300fe 0xeac4628541137e 0x9a4136800b0a9e) (w 0x4c443c40ff803a 0x55444680f7015e 0x3fc07bc3ab118a 0x7600e826d04d2)) (q (w 0xeac005854f01e5 0x231407b8541137e 0x74529839504da 0x352449a401d8756) (w 0x3ce1d5813d00ca 0x125c4918cef08f5 0xaba07bc7570a9e 0x21e412280d30136)))) (q (q (q (w 0x1a940858a6f054e 0x153c1d580f700fe 0x4ac093810d0016 0x4ac07980ae8137) (w 0x24a4005856f0136 0x1a1410740d3803a 0xeac0598013013e 0x4ac09388850a9e)) (q (w 0x15bc04d892f0eae 0x27e49a801d0016 0x248c18c804509c9 0x4c1538683041e) (w 0x4ac442854f0756 0x19449a892f0eae 0x24a4005856f0136 0x34c053813d003a))) (q (q (w 0x49c1d58ae110f2 0xe4c04f4045803a 0x4f404d8065008a 0x2c494856f003a) (w 0xaa435689ac808b 0x38dc05880790866 0x94c667855b0bd6 0x4c28489d5091a)) (q (w 0x22142a783ab1246 0x24bc00e812b021a 0x15e43ab86810ef2 0x37ca04dc6a70016) (w 0x2ae4262887904d2 0x27e03c83ab0b4a 0x275412983650561 0xeac153809f1246)))))))) (q (q (q (q (q (q (w 0x11400e81270a9e 0x11603c892f0016 0x74095854f0026 0x26e71b809b0016) (w 0x9b41d585090561 0x21e42b3840c813f 0x1fc03984971246 0x2c2a783ab013e)) (q (w 0x159c3538922813f 0x246c20e80b38a86 0x49c1d5809f17ea 0x26c49a801d0256) (w 0xf94059409f8016 0xeac2ab87390f0a 0x15e43ab801d021a 0x2c04d89350bd2))) (q (q (w 0x26c02284308137 0xeac04f80af00f2 0x21e2022c01d0256 0x1424003c007038e) (w 0xeac003409b8756 0x8e46938e36800f 0x1a8c04d409f8756 0x74093812b008a)) (q (w 0x21e410a809e803b 0xeac49a864f1b9e 0x49c0aa8e36808b 0x24d4022826910f2) (w 0x169c3ce40458756 0x8ec494409f80fe 0x642022c0450e96 0x15c32e866f0852)))) (q (q (q (w 0x34a40b185a30086 0x1c04d812b03d6 0x193c00e83ab042a 0x1141228073001a) (w 0x24d400e866e800f 0x1c09e84b900ca 0x19471b8934808b 0x1ce003813d0972)) (q (w 0x5b423281990c7d 0x26e0fe807901aa 0x297c43c82531b9d 0xeac0a9803b13aa) (w 0x2cf40b1403b8016 0x15c4246809b0076 0x35401f83191246 0x142429582a70ec2))) (q (q (w 0x24bc2a783ab0026 0x24d400589290a5e 0x1c09e84b900ca 0x7f403c80a5008a) (w 0x3f2022c01d00e6 0x7f40938879011a 0xeac05280710692 0xec06a407180f2)) (q (w 0x1c40b180130a56 0x153c1d585a71246 0x19449a800b125e 0x1e4003813d0972) (w 0x1141a4801d03fa 0x63a003c073014a 0x1cc022800700e2 0x3a22003c3ab003a))))) (q (q (q (q (w 0x4f408f83a514d6 0x761d285b48027 0xaac17b849705c9 0x172431d403b8906) (w 0x1a9c04f40458bf2 0x1ce2fd863a80e3 0x14bc2b785e90781 0xc40d681de80f3)) (q (w 0x17943b486d31b42 0x23ec3a489148137 0x2ce1838262813f 0x15a2069c5250c69) (w 0x18ea079c27705ee 0x3de3d1818d0f42 0x137a07ec6630ced 0x6f405740ff83da))) (q (q (w 0x33e06784568203 0x115a070c0e106f5 0x3fe331845901fe 0x2882085c36d18e1) (w 0x36fa08fc7590d16 0xb4148412186da 0xcd41dd412b8046 0x53e32887768263)) (q (w 0x12aa0a9c00100c9 0x24242a28547005e 0x31f434e87dd0fca 0xbe2c180010ee6) (w 0x4540d885ed0371 0x31f41f8838682ab 0x5ae26c8c8882b7 0x61e48086a70e49)))) (q (q (q (w 0x18e431f85ff05e9 0x2dc24d418d8f42 0x329418e82270712 0x123c41787d90f66) (w 0x9743438be11b6e 0xe220c7c6910eb2 0x5b20c8cca306fe 0x5520d8c5a703fe)) (q (w 0xf520aac1d3080a 0x1dac00441b992ca 0x6f63a389a08013 0x71e0eb803f0631) (w 0x142a0e8c9fd11c5 0x79c0fb41d79c7a 0x163c28d872483bf 0x7861e282ab061e))) (q (q (w 0x79e4c68749123d 0x195c17582e70891 0x7ae320868f0ca6 0x1c6a0f6c31d1369) (w 0x7de2a285330a62 0x13c35781ed0885 0x7ee0ee81d50eaa 0x268410ac747096d)) (q (w 0x8762e085448437 0x1b643d985390436 0x1b140f381eb03f6 0x8a417382eb0d86) (w 0x13c32b86530462 0x190434787550b1a 0x15640da84dc83cf 0x7540ee86ae836b)))))) (q (q (q (q (q (w 0x79c238821a83d7 0x1b0c36286d883cf 0x1bf40da871683f7 0x194c253809d0d8a) (w 0x1d54347804f0cce 0x79c246857d0c82 0x1904333831b0452 0x2754246868f0eaa)) (q (w 0x12342be868f0f12 0x254a04ec97714ba 0xb120dac3a7064a 0x8d65a682d9064e) (w 0x1efa11cc3b30c49 0x2b211dc0311b42 0x26fc0cd40ad869a 0x93e366898a847f))) (q (q (w 0x27a131c4f70f29 0x445a426986ba 0x371448d426d9252 0xe1c1b4891a84e3) (w 0x27a13bc3e50822 0xc435742898a0e 0x162c26342979b42 0xa7e18682c08537)) (q (w 0xa86497868f1245 0x18d2151c3410409 0x9b2154c5250cde 0x812136c5a70b42) (w 0x175446942af8bfe 0x174409a42b3978a 0x13542ec41358566 0x29dc14042b3899e)))) (q (q (q (w 0x8427780888503 0x11aa010c2ed05de 0x22600d80110032 0x4d2160c5250651) (w 0xae435b42e78b96 0x83c49142b98dde 0x18fc2fe826d1256 0x1a0c49a88850c76)) (q (w 0xcd4101809e85df 0x2bc29587290f4a 0x238c01d8253065e 0x93c49781e10b32) (w 0xaac2fe85f90e8a 0x197c21b8597078a 0x13e4127872883c3 0x197c3c887930bf2))) (q (q (w 0x1de417783410e06 0x1d1449781e10eaa 0xbbe00088b50cbe 0x83c49585fd0515) (w 0x22d417785251246 0x1de421b88850002 0x1d1449786830eaa 0x78674a81e10cbe)) (q (w 0xc8c0578341055d 0x149425f872900f6 0x1ee37d879b04da 0x248c107c20f07fd) (w 0x14bc2a2846d00f6 0x2f2c399892b054e 0x16fc2e485d1049e 0x445a888503c2))))) (q (q (q (q (w 0x83a03dc7550ef2 0x24a43aa8779110a 0x83e23883c683c3 0x1aac62382c30fed) (w 0x4bc1c3891884db 0x1e542b583e5021a 0x14c462428b8e82 0x2bfc136828b0c02)) (q (w 0x15142988a1f03ce 0x445a891f0b7e 0x83c24e828d0f36 0x27a029c75500f6) (w 0x1d1449781e717ae 0x1e6c0f0892b00a6 0xa8a029c92900f6 0x1dc1e641e18a4a))) (q (q (w 0x1d541c7420f8f36 0x15940978e4684db 0x24a400088b50b3e 0x1e44381820f0e8e) (w 0x4be3cd8437188e 0x1c04f883b11c5 0xf94057842b1c82 0x27a107c4371236)) (q (w 0x170c01386f111d2 0xbc3b6876f0b7e 0xda41308743070e 0x83c0d384291232) (w 0x14c45a89230cd2 0x247c442800100f6 0x15cc462875507ca 0x1ee48d89290a5e)))) (q (w 0x1f4294803f01a9 0x1ee447189230632 0xd9c1108919023e 0xa9c3aa84e303ea) (w 0x7d9256 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,69825498636343),(2,1315889624848402183258230679008083862689464324),(3,824257699197952065),(4,1044904939383906359),(5,100616656592982),(8,128657491853445),(9,824258248282677313),(10,77077138554231570199412807),(12,128657491853459),(13,128657491853475),(14,7969817698090406297748),(16,1460482058776404747670351113224201),(18,138552692711449),(19,140204712886445),(20,869299193029853337),(21,140203572158634),(23,240188176051454170395798855686),(24,436900847076179985),(25,38085258972452033805811718),(28,1026937276964839561),(29,140202095198310),(30,106115154387097),(31,125358554259597),(34,77380661434344975260450912),(36,396351403905458184),(37,1135007166018084923),(38,212945636025510547506212257796),(39,531481937547378695),(41,5172640910670764096398521734340673),(42,869299193969549478),(43,139652205281345),(44,2048763556935944383391690479837190),(47,140201021481062),(50,1026937271796375576),(52,990879889489084549),(53,9740205143287027277828),(54,9740205152083120300036),(56,905332388095271008),(57,77379370009131377726054496),(58,436884902009856031),(59,9408979008708549238941),(60,70122383560138450501558357),(61,23295503677820065623027710458869837255930865705025),(62,23295503699603288432438141479680708604728024293474),(64,756688309946753156),(65,900803498022609028),(66,900812294115631236),(68,128657491853511),(77,21103887997606946652376657574936903686),(78,31133566489232894897692717),(79,1409068),(80,1135037413527871660),(81,1823983139865886726),(84,7121285486749087547536),(85,2080894),(86,65893098776080030759108748),(87,11678236816),(89,968384432145981542),(90,66497819971824076375359532),(91,468396903785332753),(92,2109620689871344523598971118075908),(93,1067482317256614032),(94,4353854988144777551891),(95,842269348928454819),(96,8560194582591139094669),(97,990912327095394452),(100,2285845),(103,9445602264933326971031),(105,9445732885817342894176),(109,106115422871725),(110,905323042515001497),(111,382836206641291283),(112,7010591510958527774867),(113,117658147291287),(117,257522056795314166892698214405),(121,968384433085505638),(123,9408839397669386854496),(126,8707768532430694457440),(127,106115624271968),(128,95668317380752),(129,9445804952208547586144),(131,38387305919409498479984711),(132,4807456019166026561267962911826061),(133,4501537032622934777875),(135,1472735358306844738),(137,9445804950007443751057),(139,3800358068347996520473),(141,19607451722954899014019324377672318980),(142,139096744271896),(143,495452590436704297),(144,531454995149791251),(145,10256777031044749778962),(146,138550613131413),(149,468396903785209861),(150,534855083523274103454310801556),(151,5172640913694370354417802880983105),(152,71939646353514952621629476),(154,128657693294688),(155,819742003801809042),(156,160627900459416695916788569122126245863430),(157,963870386419851410),(159,69826370822199),(160,31435797899093407749742628),(161,9445795944457456451686),(162,968391031362732128),(163,3579064697305511960596),(165,688330328327437770552456183826),(166,60755311598650549368684640),(167,1139540462862344288),(168,968384431072108646),(169,1026937271796539457),(170,572010482681241625),(172,122608030015634),(173,292183169117072661701265342495),(175,3726679202636424093732),(176,70125372288515545213903001),(181,139104127639596),(183,6752323574879495544935),(184,633895426002997624247709122656),(186,130307497607301),(193,120409074008211),(194,119859318202531),(195,77380034168475377247715372),(196,463903200232415267),(197,2251609940123301666887350513639463),(198,633902377252655413823825887328),(199,17115859182048210539405743432115732484),(200,292182262275129489041381335062),(201,55617340025843423485517960),(212,1153027619761234080),(213,69825297080375),(214,38387896309796549945917471),(216,60755643707594021924831328),(217,62870636617056572025176197),(218,1139516820879122558),(220,855786745752780967),(221,50583374045204),(222,2072660),(225,824258248953741414),(227,564564738657323847751528874129),(232,6641584530653377765421),(235,633897239908289924001361887329),(237,1153061706769375376),(239,95668317429856),(240,77379443782593026330927200),(243,3800484196077745479725),(244,140750441865369),(245,14462684238689358585862),(246,4353900032388126728239),(249,88521223381088),(251,17614137143736810661759566212719755268),(252,106113677893728),(253,14499631789826468495405),(254,88520954880096),(255,106113677860960),(256,106113677795424),(257,3837377657285250457638),(258,9445732883617782431840),(259,1153027620029792416),(260,1572928),(262,9445723874768790487136),(264,1245208),(265,42540427896644744549175138768412344417),(266,213),(267,106115422937258),(268,633892403614634591978979000416),(269,84),(270,3579078226249960276036),(272,1148557008100139191),(282,8560127014301399793766),(284,1153061705292783769),(285,11602029752402043706506979018667421191080977350662),(287,5977465742144272801932),(289,4501537035372787810354),(291,105015038714000),(292,1026919682631073957),(294,9445804936813304217769),(295,139104127500468),(296,106115422937242),(305,1153061707239055504),(306,3800358072196287201305),(307,314473646569884845858921717796),(308,12953460780),(309,14610114067294798987270),(310,60480052568134),(311,11745435750),(312,6862999508228227129382),(313,633883637795493608715499864216),(314,96218475946086),(315,77076142303931554568003606),(316,100617059360870),(317,819750800968704162),(318,783718705347731559),(319,15638241382),(320,4705974644994263388395753490677863),(324,9445602261634724921388),(326,13423403111),(331,65134747961573578010833545138756894726),(333,12080324633),(335,10994736876432382058530),(336,125357748813929),(338,77380034168466581625315493),(339,14362927207),(340,9408839397669923790944),(341,17114718310),(342,70125113921492577663877265),(343,77380661267705738512556128),(345,76170481051454408871673953),(346,130857454583910),(347,33247747701406211737231398),(348,36876222476907902646214701),(351,127556637737062),(352,9445723868171183792224),(353,4021867639112643133484),(354,130857454321766),(355,1753174),(362,1058448728246173840),(365,9445881505702946807952),(366,9297996730513221935129),(368,1135006623242428562),(370,130855172620390),(371,128657692794976),(372,100067035111527),(377,15302303844),(379,15638012006),(381,1049464070926041191),(383,65300374034207100688569364118008643590),(386,72242025639121463295713420),(387,128106594902118),(389,3726679200437400870932),(391,15637749862),(392,16040943718),(395,12147949592),(396,905332389907341457),(399,140203773485158),(400,574459795568361208039364018278),(405,16040452198),(408,1148538314053574813),(413,118210990497894),(416,95668317397088),(418,131404995551334),(420,97318390276254),(424,633902376551498977442360238116),(428,9445795929614049452201),(429,106114751766686),(432,572004985391734809),(440,4501537032622934810643),(441,968391031363125350),(444,140203303420006),(449,34088551759894),(461,58337423061432292751884391),(463,77077138554231571273400472),(465,7416460412976784285859),(474,9445881498006969516134),(475,1148547663123529830),(481,1376296),(483,100),(485,9445795925764081000593),(487,4686004479955556556838),(496,140204712640614),(497,129208186880102),(500,129207046316134),(501,1071984269093052518),(502,129205905178726),(506,999917328266346598),(507,129205167038566),(508,1153027619761332384),(509,531457195313979417),(512,94019519832167),(534,864791192000061504),(540,14362271847),(541,7896035226495378194534),(543,3800322043399536713764),(544,828762947690086502),(550,7010605022307299950695),(553,108863933456486),(560,59380608049219),(564,108312768168068),(565,109412279795844),(567,262473817026188621641226010630),(569,3837377684775725506565),(570,31435650374687562141933576),(574,905329640255856742),(576,129208187142246),(578,729663412841750553),(579,1026932878649892996),(580,1026937276964839556),(583,179226167279687),(584,179227241021511),(585,179227241136199),(586,9445602259984987791520),(587,14362935495),(589,10779734354274032176319467837779868041422905065476),(591,4686004453566807679023),(592,31133566426180300218638372),(594,3984951630217771065385),(599,819752450236145826),(600,14295441557),(602,70124486763723117422739619),(603,2064597),(614,1824016129241743426),(615,112710814679172),(619,129203489095812),(621,106115691405456),(623,12953460894),(624,855784545856987280),(625,140200686117008),(626,7416419875631530279070),(629,140200551866512),(632,215511124738119),(636,12819243169),(639,869299743725199456),(640,106115691372688),(641,486444290798067748),(642,70125667436400930001584260),(644,11879653534),(645,941364485729419361),(647,486445941138989091),(650,7932969247590541803664),(652,140200686059680),(654,1513262256791060496),(656,14027432032),(658,14027399264),(661,14026940512),(662,106114550341785),(670,7416419880579332604062),(672,95668317429913),(676,1153027619828457632),(681,9445723876418326364256),(692,1044953324540182630),(698,106115422699664),(699,77378373718300618474578066),(701,31435797989182994966454308),(708,5638811945018398323523224925822997),(714,119311441764448),(715,140754602934374),(717,119311441666144),(718,119311441272928),(720,119311307448416),(721,119311307055200),(723,119310501748832),(725,977398781111894113),(729,235228555994759613458237407236),(738,3911142140323983622210),(740,139103053766752),(741,121510732996704),(743,121510330343520),(744,139103053652064),(746,139103053258848),(748,9298154428528259072097),(749,1139541012484096084),(751,9445602261633785397393),(755,1139539911294394470),(759,129758144053350),(760,140200685846672),(761,12913288357382577635358),(763,122610245099616),(764,140202699612256),(765,122610244640864),(766,140202699579488),(767,140202699120736),(769,257520848090868979302872154129),(771,1004422578033639521),(772,1144036915529629793),(773,1144036915261194337),(774,1144036915530088606),(775,359033743667864827568477904900),(778,16980115520),(784,122610379333728),(785,122610379268192),(787,121510599204960),(788,121510598811744),(789,121510061940832),(790,869294245227552870),(792,119311038685280),(793,1159728594007875671700569129997916985918373894),(796,9445732885817342558304),(797,9445732885816805687392),(799,9445723876418527690848),(806,9445872505653202387046),(812,141304358510688),(815,17249050720),(817,17248559200),(823,17249067104),(824,12886384704),(825,1153061708313059424),(826,163421989087109479419942584324),(828,9445732885817342435424),(829,999917329072070758),(830,1148532816898154592),(831,633894216818887559941291032672),(835,495452590638030889),(838,172879560624070758934241969925280336232452),(841,77379443782593027605930080),(843,21762362033678585266511876),(844,163424709612943488351884935172),(845,314456719431473752424658894852),(846,1783450743219552262),(847,1783483732595408962),(852,1751925545827958790),(855,1765436344710070278),(856,1805968741356404742),(858,50583441154115),(861,130307900006554),(862,1841997538375368710),(867,1837526928123854914),(872,1139541013222342836),(876,1769972933713297474),(877,6899798442230055862412),(880,1806001730732261442),(881,2393487760056462351299445629517828),(882,1751958535203815490),(884,1360506088001651258648036183776827110831734788),(888,262470491963644309505084358662),(890,14462819345579271913478),(892,160631556181250641397687499302824799502342),(895,163424709428498568361369796612),(896,15053020599040051159106),(898,15089873537195483340806),(899,9335106465120100548692),(900,30529029805961730265759748),(906,17614238560733868625210678562731171846),(909,262470491963644302907209203716),(915,32039854998554296940249104),(919,4686026994657910317094),(920,54429986775078),(922,125356406538345),(941,129204831051872),(945,9445804950007913455774),(960,77379443796107674778837088),(965,2109625636493197938334576721207319),(976,106114550341728),(978,9445804952206936744094),(979,1071984269025935462),(981,9445602264933326987360),(982,106115154387040),(983,35893375125102029574022451082675167268),(984,71031697281443092557537316),(985,14499438098204019703812),(986,1153061707037065312),(987,14647012050793696116740),(988,4353927053985891147849),(990,2211032737889233837254991509766148),(991,1416241615949024695872086655212401595296907270),(992,1135006622973837356),(995,3350793),(997,292766965087789088),(998,869295894763405408),(1001,6161680950509936418857),(1002,3837377653436489867269),(1003,3186987),(1004,7971279148033941493983188487290884),(1005,7121298997547969486944),(1010,3252503),(1012,3350807),(1023,1053962173263970376),(1030,3350827),(1033,14905257468874591666192),(1034,815246651652546713),(1041,3350845),(1043,9445602264932320223377),(1046,454911396825079828),(1048,3252551),(1051,33551602663466231138893870),(1053,292768064599334953),(1064,1053962173263708200),(1070,104466155282579),(1084,98966919331972),(1085,729666712316706840),(1088,125357748953229),(1089,138549337931908),(1095,1139539363417530501),(1099,423386199433338905),(1103,8633945524040033935514),(1105,4501537034272000925731),(1107,973052910991620420792683610144),(1110,4501537037571811065906),(1119,117657945514073),(1127,140200283398314),(1140,436884902143959057),(1145,2072732),(1152,97318120980524),(1154,986394433817075869),(1156,10256772556582583205911),(1161,4161200135),(1168,7416383839136856023180),(1171,1139539363417579677),(1179,31435797948646747076108293),(1181,32644834507272615811719209),(1183,973056536625236998775969464324),(1185,1053962173263822902),(1200,12752216091),(1201,572022030372397118),(1202,100067035119783),(1207,1053962173263904832),(1215,117659959255191),(1217,69822948237350),(1218,15906676954),(1223,3837170490052855488520),(1229,9335038892430503157900),(1232,1736788),(1235,1139541013557887076),(1245,572010484829167686),(1247,89070979195029),(1251,7121204404911619604625),(1260,3468384250457521315862),(1271,15089733908562725355524),(1276,1026915284316102803),(1277,3984965149814423920681),(1278,486445391383207977),(1280,16980181064),(1283,71335257271255916770336908),(1285,1153027620231028896),(1287,104466155413667),(1288,1638472),(1293,495233748711197223085636001940),(1304,9445804950007913652393),(1305,16912916564),(1306,1482836),(1309,101716168220736),(1311,7121258459103539544200),(1312,3320801259330159706135),(1317,69822948237334),(1319,828762947555868816),(1326,56631627382820),(1328,1153027619828400287),(1329,8560158544446727987336),(1338,869297544769233046),(1342,6044306632224107511002792215199756),(1343,1135007721545449496),(1344,140200283332778),(1355,1135009365041324077),(1356,102816619552941),(1358,391847256401567769),(1361,70124745022643749386526856),(1364,59380540940324),(1367,4353854988144777797654),(1371,25692736069540179337207812),(1375,905324691513983121),(1380,3837386668332997222436),(1381,3800484178484351311913),(1382,116561655046169),(1385,328785314464317460),(1388,531457195314110505),(1391,3579064697305511960584),(1395,9445795942808658911401),(1401,3726679202636424093716),(1403,31435797948646748888268820),(1407,486445391383535689),(1408,414379550068875332),(1409,968375087236694163),(1411,463906499706937385),(1413,101167351193623),(1416,531460494117494822),(1420,292766964148150304),(1423,391847256133091353),(1429,139102986444973),(1434,4686022466316049661978),(1435,869294245496037524),(1437,3246874668697624141832),(1446,131403183644834),(1450,617050326306177060),(1452,4353827965997123420182),(1457,8560284664479895593158),(1459,9445602261633181343881),(1463,3837377677628765667349),(1464,860274950338150547),(1465,129205368479917),(1467,50583374045252),(1470,1153052360249286801),(1475,1144019321196298385),(1480,1153052361323290800),(1481,140754603040958),(1484,9445881513400602067119),(1486,995408229403304106),(1488,9445602264933259804825),(1492,968378385838825619),(1496,1058442681066487971),(1505,30528623955072464741277704),(1506,138554170360012),(1509,128657491853492),(1510,414379549934166035),(1512,3800295016303744548899),(1513,3579064689608527872017),(1516,120960977461407),(1520,463926291654434857),(1527,572010484828979259),(1536,51682885672982),(1539,436899197540278292),(1540,139104127189092),(1543,31435797948646747076198405),(1545,2474746156930573076588095393259541),(1546,292766965087723561),(1547,572022030372134943),(1576,3837377657284981891077),(1579,486447590608248900),(1582,3579091738698311180320),(1589,33551602663466231138893873),(1590,16979787800),(1591,499956736397221924),(1594,16980066362),(1601,12215287927),(1602,1139541012483833900),(1605,1139541012483932224),(1606,3837125451857222836232),(1607,481942341511651369),(1613,32644834507276465109377092),(1615,572024230268117079),(1618,14499438109751106387972),(1625,869297544769233062),(1628,128654404575399),(1630,215510050996295),(1631,160627567726412864958653021312499385942020),(1633,68916151253383460843855930),(1636,4685909894469522219088),(1645,4353854988144777797702),(1652,3914960668636651497293875316981847),(1653,118780098020886115820675078),(1667,3726638666391285735444),(1671,8560158544446459527332),(1677,3837377677628094578708),(1678,140754468831325),(1692,1067478470241067140),(1703,1153061708312830135),(1711,36876296268389996135145517),(1713,1153060608667132061),(1717,70125113998062017867710609),(1718,463926292661215268),(1723,55616823422429918951276689),(1727,15906586797),(1736,1490998),(1737,130307900031163),(1740,129205569806511),(1743,3579064689608527888401),(1745,8707655931444424056965),(1746,140754468823260),(1749,486444290798067732),(1750,9445881513402414268592),(1753,31435797948646747076239365),(1754,53199119402182096639008866),(1755,531454995149824019),(1760,572013781484757033),(1763,463904850170945558),(1767,828762947891437715),(1771,3726467505962992566307),(1779,292766965087789104),(1782,756693258285949060),(1784,77378373731815267258130592),(1795,9445872507302469804233),(1802,125357748199465),(1803,1053962173935091798),(1823,1153052362330144913),(1828,1053967671761666148),(1833,9445795942808658911377),(1842,5354813653491273922465216791248900),(1843,8560226109437932511365),(1854,572010484829167638),(1862,900812295524974729),(1865,837768498280669245),(1866,16980017236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2334231 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246434381c711c5 0x108427585410a52 0x14c03d88b51246 0x15cc03e891d0002) (w 0x1904494892b054e 0x14a03dc8c50d06 0x24a409789230b0e 0x15ac086827680a7)) (q (w 0x5203ec755051a 0xf2c136824f0eea 0x1f408f88e31476 0xd9c11085191232) (w 0x14c48e81db03ea 0x1bac3ca88c500f6 0x1d1c3a287910e06 0x165c1e386830c82))) (q (q (w 0xbc1c340159266 0x1ee17b83ea80a7 0x1f633785fd0b2d 0xe6208fcb7d013d) (w 0x1234136412f819e 0x71e32f8776834f 0x1a9c1a882230559 0x94c37583ce83b7)) (q (w 0x83e19d82bf07d6 0x204a110c687078d 0x17e415440a38146 0x1f3404f42778b92) (w 0xca145c1ff075e 0x119c3354033867e 0x17cc01842a388c6 0x1f9c3f286b110aa)))) (q (q (q (w 0x6ec60385471212 0xa6c45a40318b06 0xa6e180809e8377 0x1ee2154c2c9013d) (w 0x183c26d42ad8c82 0x3a459d42c987ca 0x1edc024869c85df 0x8ac6e3833f066e)) (q (w 0x9943c58117131e 0x101a024c25d00ce 0x123c44b877f036e 0x439f83690cd6) (w 0x45e18e8825105e 0x45434c833f0c65 0x1ecc18e81170712 0x89412e8db70456))) (q (q (w 0x19ac08c848e822b 0x20bc08a87310706 0x36dc11582250f66 0x329408b411584ba) (w 0x17424d8dc70712 0x45414880b718de 0x36dc110858b0092 0x1263ac825d0d16)) (q (w 0xada02ec40b0899 0x31bc19b825b03da 0x4560318c8c816f 0x27a061c5cd0185) (w 0x1b7c04f4117847a 0x7b6367809e836f 0x27a112c309013d 0xb7c124422b8606))))) (q (q (q (q (w 0x926373809e847b 0x27a04bc097013d 0xb7c16c4265940e 0x26616f80988523) (w 0x27a125c2df0495 0xb3404f42b786aa 0x24e049809e859b 0x27a167c2cf013d)) (q (w 0xd2c04f42d185a2 0xbc61af809e85b3 0x27a17ac2fd013d 0x23404f42cb8596) (w 0x23e047809e811b 0x27a17cca3f013d 0x2a6404f42fd94c6 0xc0e5b9809e8603))) (q (q (w 0x27a184c2df1699 0x2cac04f430d973a 0xc761ad809e8637 0x32e2191ca0b013d) (w 0x2ec404f432585be 0x60e16f81828653 0x27a197c2df113d 0x36d404f4333941e)) (q (w 0xd0e6bf809e866f 0x3a4a1a3cb37013d 0x37404f434b85be 0xd366d1809e81bb) (w 0x27a1a7c815013d 0xb7c4fc4027804e 0x28616f80a086a3 0x27a06dc0db013d)))) (q (q (q (w 0xfdc04f427384e6 0x42616f810886ab 0x27a1a4c349013d 0xc1404f4185830a) (w 0xd5e1ac809e860b 0x8d21acc7a5013d 0x2b404f423585be 0x44242887a813f)) (q (w 0x11e407540ad8032 0xb3e16786be81d7 0xac2056c01b0159 0x9446142818502) (w 0x136c1008206804b 0xac6146826e840f 0x1a440c7825d0fa9 0x18ec2fb85ac831f))) (q (q (w 0x2f8445442df8c7e 0xb6422b405180a2 0xea4144852d0826 0x1b2426688648513) (w 0x2bdc2748bd1000a 0xdbc12b82270a62 0x11cc4518c130a1e 0x23cc46f40058c82)) (q (w 0x64e1d2819286b7 0x31721aec79b0f25 0x1db4456435f8bc6 0x2cc0a8850486db) (w 0x12b2059c30700fe 0x81c07f41518c2e 0x1a9c08942078cc6 0x230c16e89c0860f)))))) (q (q (q (q (q (w 0xdbe0fc835a85bb 0x5340f9c1f306b5 0xdfe2e7835a829b 0x522059c59f0165) (w 0x2d9c0b341498d2e 0xe0e12f8dd68703 0xd6a1c4c7b50155 0x137c3ed40fb81f6)) (q (w 0xe3645386ae8717 0xc8a1c7c28d0ad5 0x17541ad432389b6 0xe5432f8da4872b) (w 0xeae238809c873b 0xeee2e485d112dd 0xe741dd82db0c75 0x7cc31d43bd8cbe))) (q (q (w 0x197c1de800118da 0xef42e48134877b 0xd6a1dec1bd073a 0x2b402281df83be) (w 0x29c32f839d0dba 0x1c1c3bb43bf877a 0xe7432f83bf0e8e 0x7f4383863a877f)) (q (w 0xe7432f83bf0b46 0x11409a43bf877a 0x31b40fe863b0783 0x197c1ce83bf0002) (w 0x77c31d41fd877a 0xef405381fd0776 0x8620efc65f073a 0x189c31881fd8e8e)))) (q (q (q (w 0x2b41cf81df0cbe 0xa343138521073a 0x197c2cb81df0a4a 0x1ee41cf8972877b) (w 0x25bc4b6842d0c82 0x14841ce83bd12ea 0x1d142cb8525051a 0xa3632f81df0c4e)) (q (w 0xa34375867303f9 0x197c0ef86270c62 0xa361d58e4883fb 0x16f470b82ad1c91) (w 0x1bac38180af038a 0x284421c87950f22 0x1d1413181fd0b3a 0x148429585250c4e))) (q (q (w 0xe7432f859703be 0x7f6310877683bf 0x2142131c65f03be 0x17c01d82ad8fa6) (w 0x1ffc2ed868f051a 0x2b423585a70b46 0x6c00880191c2e 0x1b740db8c8b134e)) (q (w 0x17f42fc874504c6 0xab20efc39d03be 0xde401d805f0d02 0x6c008801908d6) (w 0x1f42fc8c8b134e 0x1b741ce865f0b2e 0x19e416d403b836e 0x17e42e4805f8c72))))) (q (q (q (q (w 0xe7432f8e4900fb 0x98e36e86d703be 0x2b4428846b00e1 0x9dc00d80110032) (w 0x2bfc5084071873a 0x27f403887471342 0x6dc36e86c103be 0x17a01dc03b04c6)) (q (w 0xec1dd896f0bf2 0x77c1ce865f0dba 0x77c32f807c8077 0xec0e3839d026a) (w 0x8041e0818c8077 0x197c292839d014e 0x1e84157405f8076 0xd4c5cc4071815e))) (q (q (w 0x1f402f807080fb 0x17e32f803b0a4a 0xec1ce813501ed 0x1e84022805f03fa) (w 0x149432f803b00fa 0x18fc2fe85ac80bf 0x1e84022813501ee 0x1d1c1ce865f00fa)) (q (w 0x17c202fc05f0076 0x138c038c7950bfe 0xec32f805f0a56 0x138c32f807080bf) (w 0xbea038c03b0a56 0x1cb4155878f104e 0x17fc26f80af0e52 0x17c3a280f70582)))) (q (q (q (w 0x4d432f803b00fa 0x7fc1ce865f008a 0x116038803b00be 0x197c07b867d0f29) (w 0x93a01dc3950076 0x1143a4803b0bf2 0x1163a4824e8077 0x11432f81350eed)) (q (w 0x1c66b1835a80bf 0x1f632186c30ca9 0x11c423b84790dd1 0x17bc4b283ec81ef) (w 0x94c5aa41358d9a 0x71e1168d6c831b 0x4b202fc39d00bd 0x1ef2096c3410b3a))) (q (q (w 0x9e408041df8462 0x1c6a080c3970732 0x26820fec2bb057a 0x1d1c30a815382a6) (w 0x98e3a2803b0156 0x2620e8c1d1125d 0xd6c034c1a100d2 0x18fc31c852b0b76)) (q (w 0x98c0ff831b09a2 0x26632f805f0b92 0x117c26f871f00e5 0x17c2e4865f0eee) (w 0x2bfc476407384c6 0x1c3c15a8c0913fa 0x67c2dd87810e3a 0x1cc36083b302ba))))))) (q (q (q (q (q (q (w 0x125c1ad81bd0eee 0x7fc16080990b3a 0x172413187490636 0x15aa04cc05f0cbe) (w 0x10d409b83b90562 0x5e40be85010432 0x1a422d85bb02fe 0xec16f852b0e3e)) (q (w 0x1d1c3a4831b09a2 0x7e403987770132 0x197c02f85c904c6 0x162c66d892a80e7) (w 0x3040e882f6826f 0x2e1c3d681370916 0x68422d803f0212 0x16ec26f8069033e))) (q (q (w 0x18ec2cd85e10bf6 0x1b0403985250c7e 0x13440fc81bd0eee 0x1d243a3831b0e8a) (w 0x17c32f85c904c6 0x2ac3a9809918da 0x25e201dc35b0076 0x1d1c566405f804a)) (q (w 0x7c41ad4069933a 0x266173835a80e7 0x6e2060c5cd06b5 0x426107856907ca) (w 0xd6a09bc5cb06b5 0xec4db415d920a 0x6e601d893282f3 0x394a0f8c03b12f1)))) (q (q (q (w 0x13fc07f41f98a52 0x83e1d0866307f2 0x19fa10cc6c31abd 0x6941ad42638cc6) (w 0x1c3c385816084ef 0x75e0eb872282c3 0xcfc63586f50f05 0x1e8c11c42798db2)) (q (w 0xd241a642398156 0xab62fe80aa851b 0x2aa157c641009d 0x6bc52042b18cde) (w 0xaee1a7835a835f 0x2aa15ec2a91501 0x4141ad42ab8556 0xb44146809e820b))) (q (q (w 0x150405a888f02d6 0x1b6c03280ab057a 0x3e406180930e8a 0x27e4d08001116a) (w 0x8f421f86d1076d 0x2d6111891911c6 0x1e6c12785090795 0x914497815f1246)) (q (w 0x26844998223016a 0x3b40648122816b 0x1d04299815b070e 0x11b42a58b770a8a) (w 0x66c1e980b5008e 0xf9427581ef00de 0x160c04f80c3003e 0x445a80f90db6))))) (q (q (q (q (w 0x24cc44785bf1342 0xd7200fc9191906 0x7c023c3d50612 0x7e499809f001e) (w 0x233c18487711a9d 0x24cc04f800f003e 0x7bc2758046803f 0x27c007801f034a)) (q (w 0x445a80f91266 0x474055401f9342 0x2684000801f008f 0x5dc16a401f9266) (w 0x2ac27583d707aa 0x22c5e5874500ca 0x3e4061801f012a 0x268400088b51266))) (q (q (w 0x1e6c1278dac803f 0x31c062893309b2 0x403280ab015e 0x2b2c471406f9342) (w 0x248c3cd83b503b6 0xf6c48c882d043e 0xcc449580e7137e 0x2f2c03b80c302fe)) (q (w 0x19449780ab00de 0x268400088b51266 0x31c0628091011e 0x1be4998745015e) (w 0xf5442e82d310f1 0x19405584eb00ef 0x268400080a70e8a 0x19427580aa8117)))) (q (q (q (w 0x2940bb874507ae 0x4499808b00de 0x1dda037c01f1342 0x19405589330f36) (w 0x22e36e89a10002 0x21e416b89271796 0x266c00f83d510ba 0x445a806f0a82)) (q (w 0x22a048c9331342 0x8fa045c9330bae 0x2aa04ac3d305ae 0x268400080650056) (w 0x22c5e580950d9a 0x22d403785411336 0x268400080911266 0xac21180768057))) (q (q (w 0x268400080650156 0x7e4998745003e 0xd6a00ac79b0029 0x1c471401f803e) (w 0x22d43e58b191232 0xce4029402b8002 0x24646f3836907ce 0x90a029c8851906)) (q (w 0x14c43b783c90eaa 0xf94378802107c2 0x15ec64782950282 0xcf4116883b182a) (w 0x14c00388e30e6a 0x247c327802b03ba 0x1d400088b5110a 0x24cc1a5891b078e)))))) (q (q (q (q (q (w 0x305464786f08043 0x221448f88e30e6a 0x1f944844053925e 0x1c54135838706da) (w 0x24646f3836907ce 0x77402980071906 0x170c3a2892f0056 0x221448f80210b82)) (q (w 0x15c4998001116a 0x7c48d834b00ea 0x16dc01340079342 0x1e6c3ca8b931796) (w 0x18642898358803f 0x16fc2f0878f039a 0x6dc3cd8027002a 0xd6c2eb8026802b))) (q (q (w 0x11c2c18015003e 0x1c4d089330002 0xe840978054800f 0x7e2fc80aa802b) (w 0x862bf81190321 0x17ba013c59300d1 0x1d9405e402b8d9a 0x14e1b180fc808f)) (q (w 0x38202ac365060d 0x14c410e40578742 0x1a62d381e080cb 0xd7a037c6470571) (w 0x1db410c40758ade 0x22e0a2826280ef 0xe6a048c591028d 0xc4c0194095807a)))) (q (q (q (w 0x27e33181708067 0x16205ac913127d 0x100c24f40598b0a 0x863b28020817b) (w 0x1be2061c9130fb1 0x1d9409c40c5809e 0x386109803a8193 0xa5a076c6b503ed)) (q (w 0x1e7c05540fd835a 0x48e3d180aa823b 0x2aa097c4210155 0x1c0c05541398df6) (w 0x51620b80aa8283 0x2aa0a3c4110155 0x10a4055415b8c02 0x5c621380aa82d7))) (q (q (w 0x2aa0c8c4190155 0x109405541a58836 0x77621180aa83b7 0x2aa0f0c31f0155) (w 0x17fc05541f78cb2 0x8663cb80aa8427 0x2aa10ec7930155 0x1e44055423d8f2a)) (q (w 0x2ae3cc80aa847f 0x182a121c7790c19 0x1de430442458ef2 0xa363bc843484d7) (w 0xd6a0bdc17b06b5 0x5dc1ad417d82fa 0x6560ca835a82ef 0xd6a0bfc17f06b5))))) (q (q (q (q (w 0x25c1ad42978bae 0x3d607a835a812f 0xd6a077c0ef06b5 0x7d41ad41ef83de) (w 0x3e607c835a83eb 0xd6a049c09306b5 0x65c1ad41998332 0x23e047835a832f)) (q (w 0xd6a0f2c1e506b5 0x67c1ad41e383c6 0x68e0d1835a833f 0xd6a0cec19d06b5) (w 0x66c1ad41a18342 0x18e40a082468337 0x91e11f8679047a 0x69e37581a70555))) (q (q (w 0xd6215cc1410439 0x142412642bd83da 0x13840b880ae849b 0xb4604b82248583) (w 0x125a169c2531b6d 0x78411f82e5055a 0x72e0e5826a83c3 0xb340c2817f07b5)) (q (w 0x12c41bf854c830b 0xb5e097821c85ab 0xfd2081c2f70205 0x68216dc5e1021a) (w 0xab42b242df811e 0x16cc3c242e78b2a 0x44a183c76b07a2 0x1ea4038411385ee)))) (q (q (q (w 0x1c2184cbcb049e 0xc3c57343138dba 0xc263a48308863f 0x894394808f0a15) (w 0x88c471822d04d2 0x34743a485e702be 0xc2436684d30622 0x1d2449787a90076)) (q (w 0x248c3a489290e8a 0x1cc22f43098e92 0x3043bb43318766 0xcfe68e857a8673) (w 0x1d24360893b1811 0x1ea406083390636 0xc243a28e151342 0x124c73243419402))) (q (q (w 0x1a7c3e380e91062 0x15142e187010e12 0xb439b873d00f2 0xc3c32d8c570ca6) (w 0x238c442891f08e2 0xce43a486c11812 0xec2c085af0f52 0xd243a482a08693)) (q (w 0xd0450083090e8a 0x1b046d542a19342 0x1d143a4892f0672 0x28043d489a10612) (w 0x1ea419c42a18542 0xd061b183308613 0x19ea150c7470541 0x2020e5c3730396)))))))) (q (q (q (q (q (q (q (w 0x16ac25e84c30a52 0xc4a181e908a6 0xbdc01d87a91c2e 0x116a1a4c7470542) (w 0x2bc26081e50e32 0x1140fc85010102 0xbdc3d481e908a6 0x70422d40458656)) (q (w 0x2bc2bb856b039a 0x9ec18c83630166 0x1ec2b4832b008a 0x11ac23484cf0692) (w 0xa843d482f709ae 0xc661898010808b 0xd2615087a907d2 0xd140f485ab0979))) (q (q (w 0xc7c3968723095e 0x193400886dd08fe 0xd2e17b803b0f52 0x1c94193829104d1) (w 0xc44366802b01c2 0xd2c294851f0022 0xc62008c2f70f52 0x1141a4801107c6)) (q (w 0x1d1c15087a905ee 0x116189801a8023 0xbdc15a87a90622 0x381c00d42918542) (w 0xbdc10f83450056 0xc641f180448633 0xa843d482f70522 0xf8c1898018808b)))) (q (q (q (w 0x4415082f70f52 0x8d41344291808a 0xac0fc814301c2 0xd1470380890d9a) (w 0xa8417b87a90522 0xafa015c0450e8e 0x130404081e904f6 0x1ddc18f832b09ea)) (q (w 0x147c36e8e0703f2 0x3401584810032 0xbdc3d480450022 0xae06080118542) (w 0xe625e80390989 0x1161c98391019d 0x2ba067cdf10a91 0x50e0e080e183ea))) (q (q (w 0x16ac02280cf0ad6 0x1ddc388870f0072 0x1d1c01d81e90056 0x4426887a90e8a) (w 0xbdc15a832b057e 0x37b4260402b8542 0x116388870f08be 0x16ac38c857707e9)) (q (w 0x2042db84c30982 0x122402281f90eee 0x9ec1dc8017001e 0x1ea43a282f70076) (w 0x4200bc32b09a2 0x16ec0d140458612 0x10c00685770ad6 0xd8c2608d39007e))))) (q (q (q (q (w 0x1dd43a4802b002e 0x1c3c01c85ab057e 0x4426882b5008a 0xa8417b87a90e8a) (w 0x139201fc7470076 0xfc14e829914c2 0x1d1c3d4801706c6 0xcac15f87490022)) (q (w 0xac15082f7056a 0x117c3888338802f 0x5c29680110f52 0xa8417b82b50656) (w 0x12240b08338807f 0xfc1d9827b001e 0xad4195802b002e 0x1ea43a282f7057e))) (q (q (w 0x4426887470542 0x115c0df80e0801f 0x1ea4195871108be 0x2f640f28458802f) (w 0xa32015c7a909be 0x6fc196850109b6 0xac22f84570226 0xbdc3d48017058a)) (q (w 0xce43ba82a10022 0xb1a00bc0110f52 0xec1d089291376 0x3c19d848b0e8e) (w 0x16f200bc0170542 0x114008877502fe 0xa84007833b048a 0x6042ba402b8076)))) (q (q (q (w 0x46008802b014a 0x3644001800912bd 0x3c19d82f70076 0x3e00880170542) (w 0x4636e85230e51 0xae238822d15ed 0x248c49788e30b06 0x3bc26b82cf1342)) (q (w 0xee40b280e701f2 0x1a0406680d108be 0x75c394855d0abe 0x1d142f386cd026a) (w 0x2bc00887470226 0x181c0a284df0322 0xaac10e81a5047e 0xfe01d800f0f52))) (q (q (w 0xad4172830f04f5 0x51401f80890036 0x137c0c880af0022 0x3c155821d034a) (w 0x9c448c40118f52 0x125c17282531906 0xf9411f801102b6 0x2bc0898145028e)) (q (w 0x8740d284df0322 0x1d243d4800f0556 0xda4661895e8023 0xab46c8875b070a) (w 0x6c3a78a350bb2 0x51c0c885b704f6 0x4410e823f07ca 0xaac09185bf04a6)))))) (q (q (q (q (q (w 0x87201fc2f704fe 0x2e44021c4df034a 0xfe1558123007e 0x10e15581230085) (w 0x188c022c74f0bb1 0x1cac11f85b70103 0xaac01f80431722 0x159201fc0110246)) (q (w 0x125c057845b0392 0x1494315852b0c4e 0x9d415a8081008a 0x116a022c72b0022) (w 0x187a040c5d90c56 0xebc28581cb117e 0x116c22b81cf0c56 0x1cac04085130b7e))) (q (q (w 0x9ec053832d0022 0xa6a022c03f008a 0x116c22b819706ea 0xfd400189c08103) (w 0x136c196828d0392 0x1d3405040a58022 0x259408980a50102 0x36442db8725007e)) (q (w 0xddc22f40818022 0x142c06380d10336 0x1142dc872b0102 0x7242b287a68103) (w 0x116c26d832d051a 0x1494315852b0c4e 0xfc02285b70102 0x4dc5e2403f8e56)))) (q (q (q (w 0x352022c4fb0076 0x112c0ca872b0976 0x1ae46c980bb0d76 0x189c3148663008a) (w 0x2702040c3af0b5a 0x3644461896706c2 0xebc1d080a18076 0x90c0408204814b)) (q (w 0x2ec3d0840f0a56 0x11426c8d991b26 0xdea040c663014a 0x73403480fb1436) (w 0xd4c26f80a100d3 0x198c1b7845f06c6 0x20407f820f040e 0x2860a2823c8103))) (q (q (w 0x117c1a9806909bd 0x25ba034c1ff01fe 0x7343b140a5815a 0xc3c11f821d0c46) (w 0x58c2ce813a814f 0x198c51840ad82da 0x2ba05dc6a70a4a 0x117a063c1a50322)) (q (w 0x3ec1bd40cd86de 0x23e4110894c819f 0x38635c804481ab 0x198c1d683630199) (w 0x198c38f80cc81df 0x4d6365804481ff 0x23e44e684a51339 0x1cac13481350277))))) (q (q (q (q (w 0x384360803b01fe 0x3fe0778663146a 0x28d4077813b04d1 0xb120adc03b0d82) (w 0xe8407784fb007e 0x384331815b01fe 0x204021403f8e9a 0xbdc39581350116)) (q (w 0xdfc33180e10a4a 0x20604482e48087 0xc3c022813b03d9 0x28d4021803f04fe) (w 0x273201fc6c10076 0xec47c404393fa 0x25346e08966808b 0x3fe156823e81c3))) (q (q (w 0x1a3c2c384711935 0x56e4ce89cd136e 0xec2df86c106fe 0x31c0524135826a) (w 0x18842d380cb0432 0x1cac23484bd0982 0x5d4044801b0032 0xac427d86cb0d42)) (q (w 0x2f1200cc1350a4a 0x23e200dc03b09f6 0x1b0417b86a70086 0x7b401d8019026a) (w 0x168402f40898036 0x84c10c84f9040a 0x149415888f9049a 0xdfc01c40a58076)))) (q (q (q (w 0x13ec15380a50b4e 0x4d429282b10e56 0x29405388f8814b 0x2732052c2b10076) (w 0x29e0f6803b0406 0x94c05386911399 0x1cac19a803b058a 0x10c09a85250562)) (q (w 0x7b401d86c1014a 0x31c10982188087 0x1cac021836709be 0x1494158801b0112) (w 0x3fc09b8019026a 0x1ae400d40198562 0x24ca00cc1370032 0x23e436089fd007e))) (q (q (w 0x2f1435c81350176 0xd0c4c289cd09f6 0x54a00dc03b026e 0x261400d897906fe) (w 0x6601d8019026e 0x6e58080ff1381 0x40c4ce858708e2 0x26dc00c85bf0562)) (q (w 0x2dba01fc03b06fe 0x152c298853303be 0x1a3c2c384710a8a 0x198c081899d02b6) (w 0x16fc01f815312f2 0x193c4c688af0032 0xfe01d837f136e 0xfe01f83110131))))))) (q (q (q (q (q (q (w 0x24ca01ccb630071 0x54c4bc8043841e 0x193c375813901aa 0xec02140898076) (w 0x149419e87ae8087 0xcd456440a5845a 0x2240218729129a 0x23e4116853b0d06)) (q (w 0x25e4021c6630076 0x14943208683014a 0x22601d86a711f2 0x7cc15882ad0409) (w 0x2964bc805f02a6 0x1a9c04482a70086 0x14ec292864f0076 0x29601d80a48113))) (q (q (w 0xa9c05280530085 0x193c00c80890072 0x14ec04c8525007e 0x10e107894c8073) (w 0x14c47c80491266 0xe42d3805f1186 0x263445780190a76 0x26da00cc03b007e)) (q (w 0xec00c803986fe 0x26740e3803880a7 0x14c01d803f11f2 0x14e3a781528073) (w 0x54a044c2370969 0x14e02989330e8e 0xccc441817b0ae9 0x296047809309b6)))) (q (q (q (w 0x9da053c2a907a9 0xdea05dc09301f2 0x48c10e40d58f82 0x6cc11240f98556) (w 0x23604684fb09e6 0x259a07fc48f04d9 0x12dc012404b8096 0x27042f18aae804b)) (q (w 0x2702081c10d0252 0x5a40e7859f00ea 0xe0a03ac10302c6 0x1c5438d82e306d6) (w 0x3c4362847900ea 0x2aa452e807d01ae 0x22bc11182e1022e 0x1a0c1d8807f131a))) (q (q (w 0x1d3c4db85830eaa 0x55c0f78a4e80eb 0x1d64005894c81e3 0x1a54015400b8eae) (w 0x3e606380f88057 0x40e0a281390439 0x332209ac5290e51 0x6b411d41378af2)) (q (w 0x32943f4814a82af 0x32fa0a5c82f1066 0x123c335873f0c92 0x974090812b0296) (w 0x5dc1eb41218d16 0x52e0a5848e8257 0x4aa053c1dd014d 0x4e415e415b83b6))))) (q (q (q (q (w 0x2bc0b8810082c3 0x35dc160416983de 0xe6400e816b01e2 0x8042ef401d8762) (w 0x116416c87a081e3 0x51400a416b88ae 0x15d40bb80ae802b 0x42617b810882e3)) (q (w 0xc7405781f508b5 0xaaa0bac0a702b6 0x116a0c0c6eb0442 0x2f405141a386de) (w 0x2f637f82930147 0x48c10c82130715 0x117c0d284de8367 0x6fe1d7807308b2))) (q (q (w 0xd8c03441c18246 0xe040d84069819a 0x3a320d8c1ff0b4e 0x2dc426b40cb8196) (w 0x23c04980af08b6 0xb2c0cb8199032a 0x9a4194822b044a 0x666179892e832b)) (q (w 0x68426d82f507b1 0xb420e4c17f05be 0x10413b41cb8492 0x23c0fa82970396) (w 0x72e3a380068083 0x117c22c81a50639 0x23416682b2839b 0x5fc0bd85d9061a)))) (q (q (q (w 0x23604782770336 0x7bc0f180a7015d 0x48c08980f882ff 0x75e0ee82b88227) (w 0x18e40b282ad12fd 0x29c0ad80ae82cb 0xe2408f808082b7 0xb5c1aa815b04f6)) (q (w 0xaac15880a7030a 0x14ac178872a814f 0xac4053815b05f6 0x1b943fc8232823f) (w 0x194c62b802d0c8a 0x11c43478dab0cb6 0x6e2df801a805b 0x5960b683a502c9))) (q (q (w 0x1f943eb829f0b11 0x217c588828f1802 0x1b2412985b110c6 0x190c32282e50b8a) (w 0x13b432b873f0e6e 0x125c3ab8b010a06 0x2140b2859d1382 0x9dc0cf808f0126)) (q (w 0xaac05389670036 0x7cc09e8d6d15ee 0x3ec4c682b10d22 0xec4ce858708e2) (w 0x94c0f08080810b 0xda41c280970712 0x259c0258277160e 0x1d640c0811f0036)))))) (q (q (q (q (q (w 0x88c1bd83a5129a 0x26742388587010a 0xac401d819903e6 0x84c0b0408181f6) (w 0x149431f82050132 0xac449980810b4e 0x82410a89a10076 0x2f12040c04503e6)) (q (w 0xab400f84970f62 0xac401d86390aa6 0xa3c12982e4803f 0xaac00f859d092e) (w 0x1a444ce81c7007e 0x18fa00fc03b045a 0x7c2d385250032 0x75c0ac401f8562))) (q (q (w 0x121c0ce80af001a 0x154c440852b0426 0xb54106863f0c72 0x26841bf84b10b46) (w 0xac44bc833d003e 0x2040f981990076 0x31b402f400d808a 0x82410d853b0002)) (q (w 0xbdc162400d801a 0x84415d8932803f 0x340f889a10002 0x69c18782b4807f) (w 0x12742388497013a 0x5344ce40459382 0x24cc1d880fb008a 0x2060cc81f1001a)))) (q (q (q (w 0xac40a0801b048d 0x24cc1d880fb025a 0x167415684710b0e 0xac400c80d28037) (w 0xab42ce801b133a 0x268400681990102 0x26840008211007e 0x97c38d400d83e2)) (q (w 0x12dc01d800c8033 0x51c0ba400d8076 0x286c06580ac8037 0x3340d8845906a2) (w 0xdbc07d83af06f6 0x7fc1d781cc807f 0x844006893303ee 0x7dc01f89328103))) (q (q (w 0x204108800d06fa 0x2060a28d90807f 0x2040b583a91b21 0x68a040c00d03ee) (w 0x20445b814504d2 0x20601f800d03ee 0x6cc10987190c75 0x5145d040858716)) (q (w 0x117401c80848127 0x25340ff81450752 0x66401f80810422 0x9a01fc00d03ee) (w 0x68a013c56d0d26 0x2060a28213063a 0x4644ec83e50345 0xab418e89c10afe))))) (q (q (q (q (w 0x25340fb85e10426 0x43417389b6810b 0x1b8c1c3822f01d6 0x9c1b48b1f1382) (w 0x51c06389670162 0x1a444c681f707ca 0x60410c40278eb2 0x25340428027804e)) (q (w 0x23e40cc800d03ee 0x7dc0408085807e 0x7dc04280a1001a 0x11bc2784081801a) (w 0x14d44fd865703f6 0x155c12a825d0e7a 0x46402380210ab6 0x1d5c2bf8c8f045a))) (q (q (w 0x2abc51940218d22 0x24cc1d08399021a 0x1d5c010894d028a 0x178415689c10afe) (w 0x6644c688af001a 0x11e040803f11f2 0x23e40fb80271299 0x66401f80470142)) (q (w 0x24ca013c00d03ee 0xfe0068027075a 0x9c0fb80f1018d 0x1eaa023c03f001a) (w 0x9c01f804703ee 0x25e2006c03b001a 0x21ea013c00d000e 0x23407a810501f6)))) (q (q (q (w 0x340ad818505e2 0x2e406c8d1a807f 0x544223404788e2 0x12b2040c285050e) (w 0x11c32180610586 0x11c404085030cae 0x170c2e086910b06 0x11c00f899c808f)) (q (w 0x2b641c38253005e 0x259c1b48b071622 0x22bc01f801f8096 0x25340c08759131a) (w 0xc2017c199001a 0x1bfc38080b501b2 0x111c0ea870503d6 0x96419e875911d2))) (q (q (w 0x1c040af806a8063 0x180c35486bd0f86 0xf941f880ab0bc2 0xa3c12c89370062) (w 0xcf41168c8f052a 0x160c3488181005e 0x34457898d129a 0x25e447c81991342)) (q (w 0x6346e74027804e 0xe9411187c10326 0xbe1d28691019e 0xf940978a970885) (w 0x8b41478253072e 0x17c1d2802f067a 0x340cc80070d22 0x9e47c802712f2))))))))) (q (q (q (q (q (q (q (q (w 0x17c0c0817f003d 0x25343ac898d115e 0x180c1c6401f9342 0xfbc1f880ab0bc2) (w 0x323c155844707ca 0x7c19e822d1596 0x26344a685830d22 0x26840068979115e)) (q (w 0x7e01381cf0332 0x1f02017c0070019 0xe94067816902de 0x1132018c05f0026) (w 0x111c54b816907ca 0x4c018833d1632 0x73c02f802f074a 0x23e400f8979004e))) (q (q (w 0x451a4013896e 0x4c4bc80019266 0x14ec01786150027 0x4c0de80130e92) (w 0x7e0e5800c8027 0x25e400682bb000d 0x1e25b80131186 0x1a013c4b71341)) (q (w 0x326a000c9790002 0x1854000400788ee 0x326c2e1802c805f 0xb62c1847100ca) (w 0x401787490395 0x49c00e4001801a 0xec407d837b05c2 0x140c11180ce803b)))) (q (q (q (w 0x12a40118e64805f 0x1f14175849315ee 0x1b0c0fd8715105e 0x1942a7802f0d8a) (w 0x1a3c23881e7008a 0x22bc1d8813d0506 0x33a011c583131a 0x5ec072402f8762)) (q (w 0x2d64588810d12ce 0xad4162848b04a6 0x1d405982ab1382 0x1a9c017824105c2) (w 0x2c07d8023133a 0x744a6400b8b06 0x25e449989a10016 0x4c0cc800d0002))) (q (q (w 0x25e401289330e9e 0x43a4801f0003 0x164404881488017 0x1abc0368ade8027) (w 0x1a640098ceb0f8a 0x400586148027 0x117455182808003 0x1cc1b181230d4e)) (q (w 0x403f83b3007a 0x1ca429480c68017 0xa3c360833508b6 0x8b40c0825d1552) (w 0x6643418d9111c6 0x48c04980010246 0x2e000800b00e6 0x69406384df0269))))) (q (q (q (q (w 0x2c0e08000803b 0x411c88e28017 0x248c0e38e94803f 0x7e0058199003e) (w 0x7a2011c23911f1 0x2974250894d0246 0x7c011822d133a 0x70400580010332)) (q (w 0x64415c400b8002 0x50c11e401f823a 0x48c0a381d708b6 0x1c9409c8bca8047) (w 0x9608e80710672 0x1c6c260805b05dd 0x1c3c13680770916 0x31a017c6410dd6))) (q (q (w 0x16bc017821d00aa 0x248c3538025049e 0x8a4118846d08ee 0x1904554865315fe) (w 0x6d448c891f110a 0x1d1c4d083630d06 0x1940ef402f823a 0x1a9c4918d6d08e2)) (q (w 0x1b0468e8025179a 0x26841b1891f110a 0x246a012c11d0e8e 0xd8c0128023005e) (w 0x340dd88b511c6 0x9600081990016 0x8740e3801d1245 0x1d1c5e589a10272)))) (q (q (q (w 0x1b0408e80710672 0x4012828303a2 0x31a012c9330332 0x125422b802f83ea) (w 0x92018c3ad06c6 0xbc22f403f8e92 0xc447c402f88ae 0x94018c0010246)) (q (w 0xfec4b34045807e 0x1b0c19a80330046 0x22bc46189fd051e 0x88411687550d06) (w 0x48c00a8d9104ba 0x2c012803f008a 0x2005c0010332 0x4a012c00b0022))) (q (q (w 0x9449940138b06 0x3e4068845e8067 0xaac18783630e56 0x41d6800b0246) (w 0x9601288f90066 0x4ec17b81310225 0x664348822d0506 0x2c15580010022)) (q (w 0x7e407c403f804a 0xca022c12305ee 0x2672019c0010382 0xfc360804500b2) (w 0x22bc0cc822d001a 0x400880331186 0x4401380250016 0xa92005c00b0002)))))) (q (q (q (q (q (w 0xbea012c1950272 0x4e471f801d803a 0xce422d8851018e 0x2c0db826900e2) (w 0x411c8073023a 0xba019c0010022 0x9ca012c2b7004a 0x9940478197018e)) (q (w 0xc6c00f8023004a 0x6d415b811d036e 0xcc000800b11c6 0x60400e8724803f) (w 0x6dc1348d9108b6 0x2c14480730506 0x4400f8001023a 0x40c5e5401d8002))) (q (q (w 0x1c419c802f0772 0x2c08e81b704d2 0x7400f82830002 0x32140388bca803b) (w 0x8e15b8330803f 0x9615582690225 0xc200ec01d1265 0x230a017c01d0e92)) (q (w 0x743a48123037e 0x1a6408d40318002 0x19c11382ef08ea 0x36cc56c847100b2) (w 0x3240c780248067 0x26344578033133a 0xda43ac85910d22 0x253400d8967146a)))) (q (q (q (w 0x7d4046401b8246 0x6e1be801a804b 0x6c4a681230029 0x743a4802f0062) (w 0x2c000800d0332 0x2e1d688f88003 0xea447c87a90a91 0x7a2006c073007a)) (q (w 0x41c13640158f52 0x1c9428986eb0c32 0x248c68e86a70e5a 0x35b403e86c10d8a) (w 0xec2c187a91552 0x40cc80110d06 0xb244b0401b86c6 0x1dac38d891b01be))) (q (q (w 0x247c442873b0ece 0x763a389290022 0x1c6c41786ed01fd 0x221400e810b0f66) (w 0x1d1c4948641123e 0x664029891d0022 0x24cc01d80030ea6 0x17040ab401d8002)) (q (w 0x132c3b4802f8bca 0x160c48f8885003a 0x24cc01d87471252 0x1a00ec0010ea6) (w 0x3b2003c5c30d8a 0x2bfc36086c31a3a 0xc6118822908e2 0x6a41d381e50a79))))) (q (q (q (q (w 0xc4491801d1232 0x6c11182290462 0x24a42c18007110a 0xec00886830e8e) (w 0x1ea41a088b50332 0x4029891d1266 0xc65e8be08037 0x5404d891903f6)) (q (w 0x35b448f8885027a 0x27ec3608d1d045a 0x190400087530b06 0x24a40cc80110d06) (w 0x24743d4803b0e8e 0x186412b872e803b 0xc63b487270e36 0x1efc2f486f30189))) (q (q (w 0x45401881ad02ae 0x347400e88b5179a 0x27ec2398d6d0d82 0x6c471822d191e) (w 0x1a0c4948583000e 0x1ea400887470c82 0x14c499891d0076 0x221400087530332)) (q (w 0x14a428a4011923e 0x123c603810e8037 0x160c6b68be10242 0x4fc4b18836803b) (w 0x42018c3fd15b2 0xf600080530ce2 0x271c13781c5015d 0xa4170812901ca)))) (q (q (q (w 0xdec00788f91382 0x9ac1c7403f875e 0x59c0e2817d0b3e 0xa4170812901ca) (w 0xc01f88f91382 0xdec039800d1b22 0x422006c0fb075e 0xc5453e402986fa)) (q (w 0xf7c13c82ed051e 0x208c39b8645010e 0x1c0432b8277101a 0x57c23885bf0b82) (w 0xc44b38029133a 0x14c00189c1003a 0x1c4c688af00e6 0xa0c51a858300fa))) (q (q (w 0xebc1bd82230ea6 0x1d24006869101f6 0x6640008011007a 0x43473e8a7e803b) (w 0x110401b824a8063 0x3644018809502c6 0x341418a35003a 0x1cc07d837b0e92)) (q (w 0x4401e8001075e 0x5ca006c011062e 0x1fbc06f810b0ed6 0x1f407586e10e36) (w 0x7600087530332 0xdc452581fd060d 0xc63b5836907fa 0x1c6c3f7817301bd))))))) (q (q (q (q (q (q (w 0x258c00c40378dc2 0x1dac1fe83711306 0x6ac16d8a4a8033 0x2dc1b88674807f) (w 0x1163b58189182e 0x72023c7490021 0x1644000800702aa 0x454022401d8332)) (q (w 0x11602e88f912ce 0x746c883a10746 0x13c0758d6d133a 0x39c603898d0c82) (w 0x43a985910d06 0x44092820b0332 0x2bfc0588012803b 0x1b0c3b3806f0152))) (q (q (w 0xc44b38037017e 0x1644027800702aa 0x1a0c00087530c82 0x23e4105898d0332) (w 0x341c29981de8027 0x36441d1899d15fe 0x2c47c83630026 0x74111822d0462)) (q (w 0xf40738125180e 0x342c8804f0022 0x1a0c00087530c82 0x4e023898d0332) (w 0xf6c2ba82e9157d 0x259c1bd82e102f6 0x12400c800b11f2 0x664c6875306fa)))) (q (q (q (w 0x14bc1298b031381 0x263438d80f717a2 0x1c3b5802f01ae 0x35b44c68641009e) (w 0x6643418a5d00fa 0x94200ec0010ea6 0xe8400e896702f6 0xb84022401d8022)) (q (w 0x36441d0837b003a 0x35b403e899d0032 0x1c008803d01d6 0x19040068591009e) (w 0x66434180010ea6 0x1e0098047131a 0x88c116800b06f5 0x11c00980070033))) (q (q (w 0x1e008803d0332 0x3cc2b482d31b21 0x20bc24889bb1382 0x301c64786d90e36) (w 0x267423c847705ee 0x8b4348802b15ee 0x494105862d11f2 0x1d4c0cc801101ce)) (q (w 0x2634457800d0b22 0x401e8007001e 0x134c2ec819e8027 0x60c054832f03ea) (w 0x9bc004896702f6 0xdec1b1830f05c2 0x26007800b11f2 0x267434d802912cd))))) (q (q (q (q (w 0x1a4402c8db3022a 0xc4e080090506 0x14ec2c887530332 0x4007898d115e) (w 0x114c09984968013 0x2e23e82e10386 0x1ec733832b0035 0xc844e088830676)) (q (w 0x6e17b800f00f2 0x29d419283e901c5 0x259c10b8cb304a2 0x1644ce801b0ed6) (w 0xdec00588f906a2 0x6640048d910742 0x44006813d0ea6 0xf4003800f115e))) (q (q (w 0x4c00c80130002 0x40cc8007001e 0x4451a8011007a 0x974151818e800f) (w 0x263418641009e 0x4410883af00d1 0x1c02981f10cc6 0x3bc0f8400b8002)) (q (w 0x1c008800100a6 0x440248042801b 0x2634457805303e2 0x3447c800b0002) (w 0x10a009c0070076 0x27c4e085e10042 0x44292808b05ee 0x7c401c898d115e)))) (q (q (q (w 0x3447c800100a6 0x2c0cc80070076 0xbfc42140138026 0x2dbc362851d0c8a) (w 0x140c256865701d2 0x267403384710056 0x22bc2c581150026 0x1a44116800b131a)) (q (w 0x1c01d800d11f2 0x1e0088a350332 0xb2005c7a90045 0x664347800708c2) (w 0x267406e8932801b 0x2462008c2090016 0x20c40d4869d04c2 0x123c0e781d903a6))) (q (q (w 0x9b433481370c3e 0x61c1ab86eb0a26 0x1a0c44288b51246 0x3c2df87490c82) (w 0x6640db831b0f52 0x4e0008753000e 0x260c092818512cd 0x220a00cc0070002)) (q (w 0x2534044850100ae 0xd46b582530032 0x45c1d68d0f05fa 0x267449986a7068e) (w 0x160c00882090026 0xd1a008c0071202 0x824005893301f6 0x65400f400b800e)))))) (q (q (q (q (q (w 0xcfc3a482230182 0x1c0db831b0f52 0xbe2009c1990d1e 0x8ac10f808f0106) (w 0x1b040928105044a 0x24cc0068347022e 0x127400582090026 0xf0c00389010022)) (q (w 0x2e4d0800102a6 0x19c56981110179 0x1d4c00380a318a2 0x360cc86910002) (w 0x4008c05303e1 0x6e3a4899c8033 0x443a480ef11f1 0x72464240118002))) (q (q (w 0x761b78933029e 0x682008c0110371 0x1154052831d02ee 0x26400e83a10e92) (w 0x761b7840b0606 0x3ec0cd817b01a9 0x7e49980a5075e 0x18c2498bc30035)) (q (w 0x1a6c54e8263105e 0x364407082dd0186 0x6e40d183f907ca 0x26344b382690cc6) (w 0x1d4c6d9836f000e 0x8442c582150002 0x6e0cc80110d22 0xb341e981250335)))) (q (q (q (w 0x2c4371873f066e 0x68c1918d9107ca 0x198c00e80a50372 0xec4c6801b04d2) (w 0x1d4c108858b1b66 0x66400886910002 0x24ca008c36f000e 0xec00880070516)) (q (w 0x62c59a40118032 0x1c0008983027e 0x4410a81788033 0x6e06d81708023) (w 0x1ec1f4808f0609 0xcb413e840b0a02 0x761348b031752 0x312010c0f30875))) (q (q (w 0x1d2443c40238dda 0x16fc05d8c75030a 0x1cc06b85330a8e 0x21e40208bca8057) (w 0x5740b8817b063a 0xc0c1eb812b0666 0xb648d840b0602 0xbe112808f0035)) (q (w 0x6bc23986430031 0x370406b868d12c6 0x305c56c83fd1496 0x3ec4b380d50ed6) (w 0x1cc499801f075e 0x66434880071186 0x46c880030ea6 0x7e008853b0016))))) (q (q (q (q (w 0x9a407380250035 0x6e29d8011000e 0x3400480291339 0x2704141801b17a6) (w 0x6642c181550006 0x54c008800b0ea6 0x2672004c0010a76 0x259c0708033007e)) (q (w 0x1a444e0801f0012 0xc3a981990b06 0x14ec00580011b22 0x88c0af40098022) (w 0x6dc2df8121005e 0x246c134831b001e 0x2c3a980070332 0x400880030a76))) (q (q (w 0x2f84579814a801b 0x3c01585bf04ba 0x3460788b50636 0x6642c18691000e) (w 0x2c00080030ea6 0x2cd2006c0110a76 0x258c0d780190d66 0x4fc1fe8a4b1b82)) (q (w 0x1d4c006876b15b2 0x14ec00580010006 0x63a006c7490022 0x24006800f0026) (w 0x46c880030332 0xe008853b0016 0xc4578051001d 0x4429d800b1b22)))) (q (q (q (w 0x16fc2bd40038002 0x3ec06782770446 0x23c490899d1266 0x1cc1d484550a02) (w 0x4429d800b0d22 0x1c13480030332 0x190420083368013 0x32cc22a81f50202)) (q (w 0x1a44141840b014a 0x664008853b0016 0x2fba006c00704d2 0x40088e7d1616) (w 0x1a741f28266801f 0x1edc1118ba91b3e 0x304c1bd80d5009a 0xdf400380e701d2))) (q (q (w 0xc1d086911b66 0x14ec0058c170ed6 0x1d4c0cc80110b06 0xd0a00cc9c10002) (w 0x4cc072801d02fa 0x84092837b01aa 0x89c55b401b8742 0x267402c8ad31a0e)) (q (w 0x3c4e080190036 0x36cc003837d0506 0x344b38c170d22 0x2446189330742) (w 0x160c29d800b0006 0x43a981990022 0x33a43768700801f 0x40088583193e)))))))) (q (q (q (w 0x2b4c01186c68037 0x1341858c0717a6 0xdc44f7801b0032 0x305c0078641000a) (w 0xe8400689670ed6 0x244618db31266 0x14ec005869104d2 0x1d4c0cc80110b06)) (q (w 0x1c001837d0002 0x3600a8c6c8013 0x367c335825b0d5d 0x20cc2f4804d091e) (w 0xdc44f787b301fa 0x305c32080050b7e 0x5c18d80130ed6 0x1d240068db3005a))) (q (q (w 0x14ec00586910012 0x1d4c0cc80110b06 0x1c001837d0002 0x22bc1578016800b) (w 0x14ec0058691000a 0x43a981990022 0x16fc18d40038006 0x1c001898d0d6a)) (q (w 0x54c10480110b06 0x9c000c0010a76 0x24a40008a348007 0x600180010e8e) (w 0x1d1400040038e9a 0x400189328003 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h56 h58 h60 h62 h64 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2334231 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1569,Z2420⟩,⟨⟨Z188,Z3901,Z188,Z188⟩,Z969,Z1753,Z2647⟩,⟨⟨Z481,Z4002,Z481,Z481⟩,(R Z1123 u94 94),Z1957,(R u120 Z2839 120)⟩,⟨⟨Z641,Z4087,Z641,Z641⟩,Z1358,Z2234,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z859 u89 89) u113 113),Z1592,Z2462⟩,⟨⟨(R u7 Z314 7),Z3923,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1008,Z1822,(R u120 Z2685 120)⟩,⟨⟨Z514,(R Z4021 u26 26),Z514,Z514⟩,(R u71 Z1161 71),(R u120 Z2051 120),(R u120 Z2902 120)⟩,⟨⟨(R Z702 u94 94),Z4115,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1421,Z2260,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,(R (R Z1627 u28 28) u160 160),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z361 71),Z3954,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1046 u5 5),Z1867,Z2753⟩,⟨⟨Z548,Z4039,Z548,Z548⟩,Z1196,Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z740 71),(R Z4145 u62 62),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1448,Z2330,Z3328⟩⟩,⟨⟨⟨Z157,Z3811,Z157,Z157⟩,Z935,(R u37 (R u1 Z1666 1) 37),Z2606⟩,⟨⟨(R u65 Z415 65),(R Z3979 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1078,(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨⟨Z592,Z4058,Z592,Z592⟩,Z1225,(R (R Z2217 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨(R Z780 u14 14),(R (R (R Z1525 u14 14) u26 26) u62 62),Z2382,Z3420⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,Z1579,Z2432⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3905,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z976,Z1763,(R u60 Z2655 60)⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,(R Z1128 u94 94),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨(R Z651 u69 69),Z4093,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1365 u28 28) u155 155),Z2238,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,Z871,Z1598,Z2474⟩,⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1017,(R Z1842 u164 164),(R Z2697 u124 124)⟩,⟨⟨Z523,(R Z4025 u26 26),Z523,Z523⟩,(R u71 Z1169 71),(R u120 Z2056 120),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z710 7),Z4122,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1426,(R Z2270 u124 124),(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,Z912,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z365 71),(R Z3964 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u37 Z1876 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4044,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1209,(R (R Z2141 u58 58) u170 170),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z748 71),(R Z4151 u62 62),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1458,Z2358,Z3372⟩⟩,⟨⟨⟨Z162,Z3820,Z162,Z162⟩,Z945,(R u101 (R u65 Z1692 65) 101),(R Z2616 u179 179)⟩,⟨⟨Z444,Z3984,Z444,Z444⟩,Z1091,(R u37 Z1911 37),Z2804⟩,⟨⟨Z596,Z4064,Z596,Z596⟩,(R u57 Z1248 57),(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨Z790,Z1555,Z2388,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z821 1),Z1583,Z2437⟩,⟨⟨Z288,Z3910,Z288,Z288⟩,(R (R Z994 u28 28) u148 148),Z1788,(R u60 Z2662 60)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2889 120)⟩,⟨⟨Z683,Z4102,Z683,Z683⟩,Z1375,(R u60 Z2242 60),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,Z1603,Z2479⟩,⟨⟨Z334,(R Z3936 u62 62),Z334,Z334⟩,Z1021,Z1848,(R u37 Z2712 37)⟩,⟨⟨Z531,(R Z4029 u26 26),Z531,Z531⟩,(R u71 Z1175 71),(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z720 7),Z4133,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1434,(R u37 Z2278 37),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z916,Z1642,Z2551⟩,⟨⟨(R u71 Z369 71),(R Z3968 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1058,(R u101 Z1891 101),Z2784⟩,⟨⟨Z575,Z4050,Z575,Z575⟩,(R u120 Z1215 120),Z2185,(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z764,(R Z4160 u62 62),Z764,Z764⟩,(R Z1473 u157 157),Z2369,Z3384⟩⟩,⟨⟨⟨Z179,Z3824,Z179,Z179⟩,Z952,Z1726,Z2630⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,(R Z1099 u150 150),(R u101 Z1932 101),Z2821⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4070,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u57 Z1254 57),Z2225,(R u122 Z3196 122)⟩,⟨Z796,Z1559,Z2401,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z833 u145 145),Z1588,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z296 u69 69),Z3919,(R Z296 u69 69),(R Z296 u69 69)⟩,Z999,Z1814,Z2677⟩,⟨⟨Z503,(R Z4017 u26 26),Z503,Z503⟩,(R u7 Z1146 7),Z2029,(R u120 Z2895 120)⟩,⟨⟨Z696,Z4108,Z696,Z696⟩,(R (R Z1390 u89 89) u123 123),Z2253,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,Z894,Z1608,Z2484⟩,⟨⟨(R u7 Z341 7),Z3944,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1027,Z1854,(R u101 Z2729 101)⟩,⟨⟨Z541,Z4035,Z541,Z541⟩,Z1184,(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨(R Z728 u143 143),Z4139,(R Z728 u143 143),(R Z728 u143 143)⟩,(R Z1444 u124 124),(R u101 Z2311 101),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R Z1655 u94 94),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z389 1),(R Z3973 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1070 u69 69),(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨⟨Z581,Z4054,Z581,Z581⟩,(R u120 Z1221 120),(R Z2194 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z776,(R (R Z1497 u94 94) u125 125),Z2376,Z3390⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z961,Z1732,(R Z2643 u113 113)⟩,⟨⟨Z477,(R Z3997 u62 62),Z477,Z477⟩,Z1103,(R u101 Z1938 101),(R u120 Z2833 120)⟩,⟨⟨Z629,(R Z4077 u62 62),Z629,Z629⟩,(R u122 Z1334 122),(R u60 Z2229 60),Z3211⟩,⟨Z800,Z1564,Z2411,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,Z807,Z1571,Z2421⟩,⟨⟨Z189,Z3902,Z189,Z189⟩,Z970,Z1754,(R u60 Z2649 60)⟩,⟨⟨Z482,Z4003,Z482,Z482⟩,(R Z1124 u94 94),(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2235 60),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,Z1594,Z2463⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3924,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1009,Z1825,(R u120 Z2686 120)⟩,⟨⟨Z515,(R Z4022 u26 26),Z515,Z515⟩,(R u71 Z1163 71),(R u120 Z2053 120),(R u120 Z2906 120)⟩,⟨⟨(R Z703 u94 94),Z4116,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1422,Z2262,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,Z905,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z362 71),(R Z3958 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1047 u5 5),Z1868,Z2760⟩,⟨⟨Z551,Z4040,Z551,Z551⟩,Z1199,Z2135,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z742 71),Z4146,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1449,Z2340,Z3351⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,Z940,(R u37 (R u1 Z1672 1) 37),Z2607⟩,⟨⟨(R u65 Z424 65),(R Z3981 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1085,(R u37 Z1908 37),Z2796⟩,⟨⟨Z593,Z4059,Z593,Z593⟩,(R u120 Z1226 120),(R Z2218 u105 105),(R u57 Z3014 57)⟩,⟨Z785,(R (R (R Z1526 u14 14) u26 26) u62 62),Z2383,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1580,Z2433⟩,⟨⟨Z284,Z3906,Z284,Z284⟩,Z982,Z1765,(R u60 Z2656 60)⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,Z1129,(R u101 (R u71 Z1988 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z679,Z4094,Z679,Z679⟩,(R (R Z1366 u28 28) u155 155),(R u60 Z2239 60),Z3245⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,Z876,Z1600,Z2476⟩,⟨⟨(R u71 Z330 71),Z3928,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,(R Z1843 u164 164),Z2700⟩,⟨⟨Z525,(R Z4026 u26 26),Z525,Z525⟩,(R u71 Z1171 71),(R u120 Z2057 120),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z713 7),(R Z4128 u62 62),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1428,(R Z2272 u124 124),Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3743,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z913,Z1637,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z366 71),(R Z3965 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1053,(R u37 Z1885 37),(R u120 Z2780 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4045,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1210,(R (R Z2143 u58 58) u170 170),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z749 71),Z4153,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1469 u157 157),Z2359,Z3373⟩⟩,⟨⟨⟨Z163,Z3821,Z163,Z163⟩,Z947,(R u101 (R u65 Z1698 65) 101),(R Z2618 u179 179)⟩,⟨⟨Z455,Z3986,Z455,Z455⟩,Z1094,(R u37 Z1912 37),Z2806⟩,⟨⟨Z597,Z4066,Z597,Z597⟩,(R u57 Z1250 57),(R (R Z2222 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨Z791,Z1556,Z2389,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),Z1584,Z2439⟩,⟨⟨Z290,Z3913,Z290,Z290⟩,(R (R Z995 u28 28) u148 148),Z1791,Z2663⟩,⟨⟨Z497,Z4011,Z497,Z497⟩,(R u7 Z1139 7),Z2011,(R u120 Z2890 120)⟩,⟨⟨Z685,Z4105,Z685,Z685⟩,Z1384,(R u60 Z2243 60),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z885 u26 26),Z1604,Z2480⟩,⟨⟨(R u7 Z335 7),Z3938,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1022,Z1851,(R u37 Z2716 37)⟩,⟨⟨Z535,(R (R Z4032 u26 26) u62 62),Z535,Z535⟩,Z1177,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z722 7),Z4134,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1437,(R u37 Z2291 37),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,Z1650,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),(R Z3970 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,(R u101 Z1892 101),Z2786⟩,⟨⟨Z576,Z4051,Z576,Z576⟩,(R u120 Z1217 120),Z2188,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z765,(R Z4167 u62 62),Z765,Z765⟩,Z1487,Z2370,Z3385⟩⟩,⟨⟨⟨Z181,Z3825,Z181,Z181⟩,Z954,Z1727,Z2639⟩,⟨⟨Z470,Z3991,Z470,Z470⟩,(R Z1100 u150 150),(R u101 Z1933 101),Z2824⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4071,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R Z1256 u26 26),(R u60 Z2226 60),Z3198⟩,⟨Z797,Z1560,Z2404,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3599,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),Z1589,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z298 u69 69),Z3920,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1000,Z1817,(R u120 Z2679 120)⟩,⟨⟨Z505,(R Z4018 u26 26),Z505,Z505⟩,(R u7 Z1148 7),(R Z2034 u56 56),(R u120 Z2896 120)⟩,⟨⟨(R Z699 u94 94),Z4109,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1391 u89 89) u123 123),Z2254,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,Z895,Z1609,Z2485⟩,⟨⟨(R u7 Z342 7),Z3947,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1028,Z1864,(R u101 Z2736 101)⟩,⟨⟨Z545,Z4036,Z545,Z545⟩,Z1187,Z2117,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1445 u124 124),(R u101 Z2317 101),Z3324⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,Z924,(R Z1656 u94 94),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z398 1),(R Z3974 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120)⟩,⟨⟨Z582,Z4055,Z582,Z582⟩,Z1222,(R Z2195 u171 171),(R u57 Z3010 57)⟩,⟨Z777,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2377,Z3413⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,Z964,Z1735,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z478,(R Z3999 u26 26),Z478,Z478⟩,Z1109,(R u101 Z1939 101),(R u120 Z2834 120)⟩,⟨⟨Z631,Z4078,Z631,Z631⟩,(R (R Z1335 u89 89) u94 94),Z2230,Z3225⟩,⟨Z801,Z1565,Z2412,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,Z1572,Z2427⟩,⟨⟨Z190,(R Z3903 u26 26),Z190,Z190⟩,Z971,Z1759,Z2650⟩,⟨⟨Z483,Z4004,Z483,Z483⟩,(R Z1126 u94 94),(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨⟨(R Z647 u69 69),Z4090,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1363 u28 28) u155 155),Z2236,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,Z865,Z1595,Z2464⟩,⟨⟨(R u71 Z320 71),Z3925,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1011,Z1837,Z2689⟩,⟨⟨Z519,(R Z4023 u26 26),Z519,Z519⟩,(R u71 Z1165 71),(R u120 Z2054 120),(R u120 Z2907 120)⟩,⟨⟨(R Z704 u94 94),Z4118,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1423,Z2264,Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z3962 u14 14) u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1049 u5 5),Z1869,Z2772⟩,⟨⟨Z557,Z4041,Z557,Z557⟩,(R Z1205 u56 56),(R (R Z2138 u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1451,(R (R Z2353 u14 14) u62 62),Z3352⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,Z943,(R u37 (R u1 Z1677 1) 37),Z2613⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3982,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1087,(R u37 Z1909 37),Z2798⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,(R u120 Z1227 120),(R (R Z2219 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨Z787,Z1553,Z2385,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),Z1581,Z2434⟩,⟨⟨Z285,Z3907,Z285,Z285⟩,(R (R Z991 u28 28) u148 148),Z1773,Z2657⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2887 120)⟩,⟨⟨Z680,(R Z4099 u62 62),Z680,Z680⟩,Z1372,(R u60 Z2240 60),Z3246⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,Z877,Z1601,Z2477⟩,⟨⟨(R u71 Z331 71),Z3930,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1019,(R Z1844 u164 164),(R u37 Z2703 37)⟩,⟨⟨Z526,(R Z4027 u26 26),Z526,Z526⟩,(R u71 Z1172 71),Z2059,(R u120 Z2911 120)⟩,⟨⟨(R u7 Z714 7),(R Z4129 u62 62),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1431,(R Z2273 u124 124),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z914,Z1639,Z2511⟩,⟨⟨(R u71 Z367 71),(R Z3966 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,(R u37 (R Z1888 u5 5) 37),(R u120 Z2781 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4048 u62 62),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u120 Z1212 120),(R Z2165 u105 105),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z751 71),(R Z4156 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1470 u157 157),Z2365,Z3380⟩⟩,⟨⟨⟨Z164,Z3822,Z164,Z164⟩,Z948,Z1712,(R Z2619 u179 179)⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z3987,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R Z1097 u150 150),(R u37 Z1913 37),Z2817⟩,⟨⟨Z598,Z4067,Z598,Z598⟩,(R u57 Z1251 57),Z2223,(R u57 Z3123 57)⟩,⟨Z794,Z1557,Z2392,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z825 1),Z1585,Z2444⟩,⟨⟨Z291,Z3914,Z291,Z291⟩,(R (R Z996 u28 28) u148 148),Z1799,(R u60 Z2667 60)⟩,⟨⟨Z499,(R Z4015 u62 62),Z499,Z499⟩,(R u7 Z1141 7),Z2022,(R u120 Z2893 120)⟩,⟨⟨Z687,Z4106,Z687,Z687⟩,(R Z1388 u89 89),Z2250,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,Z1605,Z2482⟩,⟨⟨(R u7 Z339 7),(R Z3942 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,Z1852,(R u37 Z2719 37)⟩,⟨⟨Z538,(R Z4033 u26 26),Z538,Z538⟩,Z1182,(R u57 Z2076 57),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z723 7),Z4135,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1442 u124 124),(R Z2299 u173 173),Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R Z1653 u94 94),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z386,(R Z3971 u14 14),Z386,Z386⟩,Z1064,(R u101 Z1898 101),Z2788⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,Z1219,(R Z2191 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z768,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2371,Z3386⟩⟩,⟨⟨⟨Z182,Z3854,Z182,Z182⟩,Z956,Z1728,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,(R Z1101 u150 150),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,(R u122 Z1329 122),Z2227,(R u122 Z3201 122)⟩,⟨Z798,Z1562,Z2408,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3601,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),Z1590,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z304 7),Z3921,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1004,Z1818,(R u120 Z2680 120)⟩,⟨⟨Z509,(R Z4019 u26 26),Z509,Z509⟩,(R u7 Z1149 7),(R Z2035 u56 56),(R u120 Z2897 120)⟩,⟨⟨Z700,(R Z4112 u62 62),Z700,Z700⟩,(R Z1392 u123 123),Z2256,Z3293⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,Z1614,Z2486⟩,⟨⟨(R u7 Z343 7),Z3951,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,Z1865,(R u101 Z2742 101)⟩,⟨⟨Z546,Z4037,Z546,Z546⟩,Z1193,Z2122,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1446 u124 124),(R (R Z2325 u105 105) u125 125),Z3325⟩⟩,⟨⟨⟨Z155,Z3774,Z155,Z155⟩,Z926,Z1657,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z401 1),(R Z3975 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1075 u69 69),Z1905,(R u120 Z2793 120)⟩,⟨⟨Z588,Z4056,Z588,Z588⟩,(R u120 Z1223 120),Z2201,(R u57 Z3011 57)⟩,⟨Z778,Z1502,Z2378,Z3415⟩⟩,⟨⟨⟨Z186,(R Z3898 u14 14),Z186,Z186⟩,Z966,Z1749,(R Z2645 u123 123)⟩,⟨⟨Z479,Z4000,Z479,Z479⟩,Z1112,(R u101 Z1940 101),(R u120 Z2836 120)⟩,⟨⟨Z632,Z4080,Z632,Z632⟩,Z1341,(R u60 Z2231 60),Z3226⟩,⟨Z802,Z1566,Z2414,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,Z809,Z1577,Z2430⟩,⟨⟨Z247,(R Z3904 u26 26),Z247,Z247⟩,Z973,Z1761,Z2651⟩,⟨⟨Z484,Z4005,Z484,Z484⟩,(R Z1127 u94 94),(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨⟨(R Z649 u69 69),Z4092,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2237 60),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,Z868,Z1597,Z2472⟩,⟨⟨(R u71 Z321 71),Z3926,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1014,(R Z1839 u164 164),(R u120 Z2692 120)⟩,⟨⟨Z522,(R Z4024 u26 26),Z522,Z522⟩,(R u71 Z1167 71),Z2055,(R u120 Z2908 120)⟩,⟨⟨Z705,Z4121,Z705,Z705⟩,Z1425,Z2267,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,Z907,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z364 71),(R Z3963 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1050,Z1870,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4042,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R Z1206 u56 56),(R (R Z2140 u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1456,(R (R Z2354 u14 14) u62 62),Z3359⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,Z944,(R u37 (R u1 Z1678 1) 37),(R Z2615 u179 179)⟩,⟨⟨Z440,Z3983,Z440,Z440⟩,Z1089,(R u37 Z1910 37),Z2799⟩,⟨⟨Z595,(R Z4063 u62 62),Z595,Z595⟩,(R u120 Z1228 120),(R (R Z2220 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨Z788,Z1554,Z2386,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z819 1),Z1582,Z2435⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,(R (R Z992 u28 28) u148 148),Z1787,(R u60 Z2661 60)⟩,⟨⟨Z494,Z4009,Z494,Z494⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2888 120)⟩,⟨⟨Z682,(R Z4100 u62 62),Z682,Z682⟩,Z1373,Z2241,Z3257⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,Z880,Z1602,Z2478⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3935 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1020,Z1846,(R u37 Z2710 37)⟩,⟨⟨Z529,(R Z4028 u26 26),Z529,Z529⟩,(R u71 Z1174 71),(R u57 Z2067 57),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z716 7),Z4132,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1432,Z2276,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z915,Z1641,Z2541⟩,⟨⟨(R u71 Z368 71),(R Z3967 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1056,(R u101 Z1890 101),(R u120 Z2783 120)⟩,⟨⟨Z574,Z4049,Z574,Z574⟩,Z1213,Z2170,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,(R Z1471 u157 157),Z2368,Z3382⟩⟩,⟨⟨⟨Z178,Z3823,Z178,Z178⟩,Z950,Z1724,Z2626⟩,⟨⟨Z467,Z3989,Z467,Z467⟩,(R Z1098 u150 150),(R u37 Z1915 37),Z2819⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,(R u57 Z1253 57),Z2224,(R u57 Z3124 57)⟩,⟨Z795,Z1558,Z2394,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3560,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z827 1),Z1586,Z2450⟩,⟨⟨Z293,Z3916,Z293,Z293⟩,Z997,Z1813,(R u120 Z2674 120)⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,(R u7 Z1145 7),Z2026,(R u120 Z2894 120)⟩,⟨⟨Z693,Z4107,Z693,Z693⟩,(R (R Z1389 u89 89) u123 123),Z2251,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,Z892,Z1606,Z2483⟩,⟨⟨(R u7 Z340 7),Z3943,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,Z1853,(R Z2722 u181 181)⟩,⟨⟨Z540,Z4034,Z540,Z540⟩,Z1183,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z725 7),(R Z4138 u62 62),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1443 u124 124),(R u101 Z2304 101),Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R Z1654 u94 94),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z387,(R Z3972 u14 14),Z387,Z387⟩,Z1067,(R u101 Z1899 101),(R u120 Z2790 120)⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,Z1220,(R Z2193 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z775,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2375,Z3388⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,Z958,Z1729,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,(R Z1102 u150 150),(R u101 Z1937 101),(R Z2830 u56 56)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,(R u122 Z1330 122),Z2228,(R (R Z3208 u94 94) u125 125)⟩,⟨Z799,Z1563,Z2409,Z3475⟩⟩⟩,⟨⟨⟨⟨Z35,Z3602,Z35,Z35⟩,(R u65 Z849 65),Z1591,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z305 7),Z3922,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1005,Z1819,Z2683⟩,⟨⟨Z512,(R Z4020 u26 26),Z512,Z512⟩,(R Z1151 u151 151),(R u120 Z2049 120),(R u120 Z2901 120)⟩,⟨⟨(R Z701 u94 94),Z4113,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1393 u89 89) u123 123),Z2258,Z3294⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,Z1620,Z2487⟩,⟨⟨(R u7 Z344 7),Z3952,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1041,Z1866,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z547,Z4038,Z547,Z547⟩,Z1194,Z2124,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1447,Z2329,Z3327⟩⟩,⟨⟨⟨Z156,Z3810,Z156,Z156⟩,Z932,(R Z1658 u94 94),Z2594⟩,⟨⟨(R Z410 u137 137),(R (R Z3978 u14 14) u62 62),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1076,(R u37 Z1906 37),(R u120 Z2794 120)⟩,⟨⟨Z591,Z4057,Z591,Z591⟩,(R u120 Z1224 120),Z2214,(R u57 Z3012 57)⟩,⟨(R Z779 u14 14),(R (R (R Z1523 u14 14) u26 26) u62 62),Z2381,Z3417⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,Z968,Z1751,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z480,Z4001,Z480,Z480⟩,Z1121,(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨Z635,Z4086,Z635,Z635⟩,Z1353,(R u60 Z2233 60),Z3231⟩,⟨Z803,Z1568,Z2418,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
