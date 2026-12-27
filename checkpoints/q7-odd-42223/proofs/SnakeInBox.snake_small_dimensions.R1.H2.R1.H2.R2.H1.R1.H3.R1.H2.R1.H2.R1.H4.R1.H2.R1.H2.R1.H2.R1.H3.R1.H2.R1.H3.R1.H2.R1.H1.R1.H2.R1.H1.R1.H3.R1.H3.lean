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
private def s2475657 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (lf 319523) (lf 581699) (lf 141302345441441)) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 96218878664867) (lf 876621) (lf 15906726059)) (node (node (lf 117108525670533) (lf 12214460470) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766673) (lf 1744981) (lf 679987)) (node (node (lf 981886983952621714) (lf 14362001487) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362575917) (lf 14832853147) (lf 3260681))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 368645) (lf 125907840344261) (lf 7315693637)) (node (node (lf 1695903) (lf 1278019) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 1679437) (lf 16980484301)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 3959840787) (lf 122610110881991) (lf 8523833451)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 123709890928797) (lf 3277083))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 14026940553) (lf 11274838056) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 8707854109071898083468) (lf 16040911023)) (node (node (lf 84122774184073) (lf 16913006656) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 5973401673) (lf 572024230804963390)) (node (lf 14966579351) (lf 140200551866551) (lf 53332690001951) (lf 3260721))) (node (node (node (lf 92919001325701) (lf 15033491552) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222823) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 84672462880915) (lf 13087637548) (lf 84672462880915) (lf 84672462880915)) (lf 35737416622121) (lf 14027432137) (lf 17248886961)) (node (node (lf 7969822190145161576584) (lf 15436636262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 123709622509721) (lf 17249050817)) (node (lf 106113677910169) (lf 35738289045536) (lf 8265145767599913156766) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 1630403) (lf 9445746397716005126304)) (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 876635) (lf 59930565189677)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 12953460905) (lf 396363501956268052) (lf 1876181)) (node (node (lf 121506572230797) (lf 15301640271) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244527) (lf 53332555817045) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 10773348923201055637508) (lf 125907571875973) (lf 61029808365639)) (node (node (lf 2214731785) (lf 1695900) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907596) (lf 6241755205) (lf 130307497500845)) (node (node (lf 100615985488019) (lf 16912957498) (lf 100615985488019) (lf 100615985488019)) (lf 4026941460) (lf 999917878962077846) (lf 8255135803)) (node (node (lf 4228112407) (lf 16913186902) (lf 4228112407) (lf 4228112407)) (lf 96114251522628260181950494) (lf 139103053717709) (lf 3277089))) (node (node (node (lf 22541666164741) (lf 1105987) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 1646665) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 778319) (lf 140203773452463)) (node (node (lf 119307817394327) (lf 1695811) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168982) (lf 53332287332377) (lf 140754603065566)) (node (lf 35736342749209) (lf 140200551833759) (lf 105785658228184424664121374) (lf 3244349))) (node (node (node (lf 110511187435657) (lf 15436144742) (lf 110511187435657) (lf 110511187435657)) (lf 128105521160329) (lf 128106595147913) (lf 15638241481)) (node (node (lf 5704425491) (lf 116559775957036) (lf 5704425491) (lf 5704425491)) (lf 35737416572945) (lf 14027432081) (lf 1153052362329948336)) (node (node (lf 1270064576834289691) (lf 17047249022) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 4501284810151336230938) (lf 119311307448473) (lf 3187075)) (node (lf 106113677893785) (lf 141300197744825) (lf 53332690051153) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 368675) (lf 55531042054213) (lf 7181475939)) (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 1794253) (lf 15906726117)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 450611) (lf 1761367) (lf 974935)) (node (node (lf 720662262378037388) (lf 2064591) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356211743) (lf 123709890978005) (lf 3178773))) (node (node (node (lf 13221666949) (lf 1278087) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 7822338331541218279556) (lf 4353900032388126785574)) (node (node (lf 5436088337) (lf 15302099044) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 14832771277) (lf 69826438324271)) (node (node (lf 7895918115861830975622) (lf 109964048269376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 1777753) (lf 140754468831452)) (node (node (lf 10805829787) (lf 16913268832) (lf 10805829787) (lf 10805829787)) (lf 140200686117051) (lf 9298167940976811344076) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 1695751) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 57729259986953) (lf 7047274569)) (node (node (lf 5570207763) (lf 125355600674856) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 1827023) (lf 16040960177)) (node (node (lf 101715631349909) (lf 14228676692) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719529) (lf 6510288969) (lf 140203706269886)) (node (lf 53328528744465) (lf 9371806279240076607646) (lf 123710025195679) (lf 3244351))) (node (node (node (lf 7379382255801213173892) (lf 17046757502) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044936279962468488) (lf 128107668971721) (lf 1049465172316979368)) (node (node (lf 5704425477) (lf 126455380754476) (lf 5704425477) (lf 5704425477)) (lf 106114751783085) (lf 15101206673) (lf 974947)) (node (node (lf 102814874558611) (lf 117661166649416) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 977398781112287384) (lf 3252619)) (node (lf 123708011454621) (lf 869299194036617376) (lf 436900847076180000) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 3020234757) (lf 46734412128261) (lf 106993846205060452603936802)) (node (node (lf 1695889) (lf 11544002604) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 1794243) (lf 139104127639725)) (node (node (lf 84023517438318590189256710) (lf 109963645616186) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 4353854988144777773126) (lf 8523800631)) (node (node (lf 990879889489035404) (lf 123159530176596) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638576148527) (lf 121510733455517) (lf 3326231))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 10805715085) (lf 94569274638376) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 13758931085) (lf 16040943847)) (node (node (lf 396334361072549908) (lf 117660629778496) (lf 396334361072549908) (lf 396334361072549908)) (lf 531454995955236886) (lf 48934106603545) (lf 69827243532351)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 140200686117039) (lf 1826911) (lf 3326247))) (node (node (node (lf 79791760605864921497911300) (lf 14228185172) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 3837319124235667931144) (lf 7047258153)) (node (node (lf 3025491222364862709779) (lf 100067101294636) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8781505959783715651750) (lf 53331750395921) (lf 16040730801)) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105565532897448) (lf 123709622509781) (lf 17249067233)) (node (lf 10625756950164884619280) (lf 35738356162593) (lf 140202699612375) (lf 3195205))) (node (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (lf 32438613270563) (lf 8560262138234951729288) (lf 8255299691)) (node (node (lf 117108525670547) (lf 105565330604086) (lf 117108525670547) (lf 117108525670547)) (lf 12953460911) (lf 5704933395) (lf 1007699)) (node (node (lf 120409073901723) (lf 16913072200) (lf 120409073901723) (lf 120409073901723)) (lf 12550750362) (lf 6241869907) (lf 3326211)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 123710025212113) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (lf 352291) (lf 680003) (lf 9445746397716005191888)) (node (node (lf 112711552966797) (lf 109961363914776) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 745551) (lf 16040943787)) (node (node (lf 954846693886673028) (lf 13893025846) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953460909) (lf 51132995625029) (lf 549504032302579762)) (node (node (lf 88521223397525) (lf 14362992726) (lf 88521223397525) (lf 88521223397525)) (lf 1423172670715281452) (lf 14967070875) (lf 3326217))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (lf 827437) (lf 112713432342661) (lf 486445941139456068)) (node (node (lf 1695919) (lf 1597596) (lf 1695919) (lf 1695919)) (lf 97318390292621) (lf 5436448837) (lf 16980484269)) (node (node (lf 100615985504407) (lf 123157785346106) (lf 100615985504407) (lf 100615985504407)) (lf 499763) (lf 122610110881943) (lf 8523833435)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 139103322218701) (lf 3326235))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 7896134315035445444742) (lf 127558852591782)) (node (node (lf 11879587985) (lf 13087604776) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 1695823) (lf 17114718383)) (node (node (lf 101715094462613) (lf 139650862661696) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 5973401625) (lf 572024230268092478)) (node (lf 14966841503) (lf 140200551866543) (lf 69825498701855) (lf 3309873))) (node (node (node (lf 110511187370117) (lf 15301640199) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 119311039013063) (lf 15638257865)) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 114912724066449) (lf 1153052362330144976)) (node (node (lf 7969822190145161560200) (lf 2064451) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 67624059232283) (lf 119311441666201) (lf 141304224555201)) (node (lf 123705863954585) (lf 35738154827808) (lf 9371954918371161129118) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (lf 11409866915) (lf 1613893) (lf 9445746397715736690848)) (node (node (lf 385055) (lf 117657945423896) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 12175328519692063703106) (lf 59930162339885)) (node (node (lf 30238247673875) (lf 125356540198966) (lf 30238247673875) (lf 30238247673875)) (lf 11879653521) (lf 414379549934518292) (lf 16913301716)) (node (node (lf 121506840682645) (lf 15302516836) (lf 121506840682645) (lf 121506840682645)) (lf 35738356244511) (lf 53332555767885) (lf 3260687))) (node (node (node (lf 13221568645) (lf 10200743943) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 117111747289221) (lf 61029808136231)) (node (node (lf 3288473609) (lf 14228357204) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 7315497029) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 139650460008506) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 122060287959190) (lf 13946306040904549089338)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 106115691405495) (lf 121510330736797) (lf 3178789))) (node (node (node (lf 40134925950981) (lf 1597575) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 44535120453701) (lf 7047274597)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 119307280507017) (lf 1597519) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 5973385289) (lf 140754603065534)) (node (lf 53328528793625) (lf 7084410014100092207262) (lf 105785658223678075989245982) (lf 3309885))) (node (node (node (lf 110512261177481) (lf 2064391) (lf 110512261177481) (lf 110512261177481)) (lf 828759099802173576) (lf 114912455598217) (lf 15638241449)) (node (node (lf 1677893637) (lf 117659287601196) (lf 1677893637) (lf 1677893637)) (lf 11215841098488869093392) (lf 15101206729) (lf 1153052362061512880)) (node (node (lf 87421711769747) (lf 13422420040) (lf 87421711769747) (lf 87421711769747)) (lf 4501284810151336165402) (lf 123709622395033) (lf 3195139)) (node (lf 123705863938201) (lf 141300197744817) (lf 53332690051105) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 6778363939) (lf 46734143692805) (lf 6778806307)) (node (node (lf 1187975) (lf 16912678936) (lf 1187975) (lf 1187975)) (lf 837765199746654370) (lf 1925325) (lf 16980484331)) (node (node (lf 47832446984211) (lf 105565599039546) (lf 47832446984211) (lf 47832446984211)) (lf 483379) (lf 52232641470487) (lf 974903)) (node (node (lf 990879889489084564) (lf 17046683727) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823350956087) (lf 139103322218715) (lf 3211543))) (node (node (node (lf 882786900221427845) (lf 11274616839) (lf 882786900221427845) (lf 882786900221427845)) (lf 56628540153895) (lf 8412634141899923931268) (lf 4353927054535982366758)) (node (node (lf 5436219409) (lf 15436316774) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 15906513101) (lf 69826438291503)) (node (node (lf 1253401) (lf 12885549120) (lf 1253401) (lf 1253401)) (lf 279253416822489110) (lf 53332287348821) (lf 2089087)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 106115691372719) (lf 8265136760400524181660) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 1105999) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 57729796874309) (lf 7047274537)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 1958095) (lf 17248936169)) (node (node (lf 119309428007061) (lf 14362001475) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719513) (lf 53332287234073) (lf 17249067261)) (node (lf 53330676293657) (lf 1581121) (lf 140202833862871) (lf 3277119))) (node (node (node (lf 7379454313395251101828) (lf 10470227992) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 1925227)) (node (node (lf 10182981044251920580612) (lf 16912842796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11879702701) (lf 8265082710607389065360) (lf 974931)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (lf 12752216234) (lf 1008925627771322520) (lf 3260675)) (node (lf 106113677861009) (lf 1153027620231119024) (lf 436900846807679008) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778363945) (lf 55531042021381) (lf 1876069)) (node (node (lf 1302663) (lf 12215091254) (lf 1302663) (lf 1302663)) (lf 3288703019) (lf 1925315) (lf 16980484325)) (node (node (lf 84023517546408279781031942) (lf 12482895930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405347) (lf 4353854988144777773078) (lf 7986798679)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (lf 34638576148511) (lf 139103053766813) (lf 3162395))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 98530627489893313900199942) (lf 131407143297191)) (node (node (lf 14026940557) (lf 100066832859176) (lf 14026940557) (lf 14026940557)) (lf 3154468903) (lf 15906611405) (lf 17114718443)) (node (node (lf 396330512580509704) (lf 123158187999296) (lf 396330512580509704) (lf 396330512580509704)) (lf 531458844581478422) (lf 53332287348809) (lf 69826438225983)) (node (node (lf 12819095707) (lf 16913317990) (lf 12819095707) (lf 12819095707)) (lf 140200686117023) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 14362001415) (lf 84122371432581) (lf 84122371432581)) (lf 3288670247) (lf 3837319128084159971336) (lf 7047028777)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 53331750363153) (lf 15906709713)) (node (node (lf 7969714099905612644488) (lf 15301640259) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105565532897432) (lf 119311441764553) (lf 17249067201)) (node (lf 88521357631641) (lf 35738221944865) (lf 122610245099679) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 58827831877675) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 86321931657349) (lf 12214362166) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 6107619411) (lf 1007667)) (node (node (lf 120409073868947) (lf 139651399532616) (lf 120409073868947) (lf 120409073868947)) (lf 4362575931) (lf 8255168603) (lf 3350935)) (node (lf 8264866511433774596240) (lf 1153027619828400288) (lf 123709890961617) (lf 3227987))))) (node (node (node (node (node (lf 286739) (lf 3244381) (lf 286739) (lf 286739)) (lf 811043) (lf 811075) (lf 8302034753247350751392)) (node (node (lf 918828891648401540) (lf 10201194520) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 876623) (lf 130857723322538)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (lf 11879686289) (lf 414379549934633028) (lf 2072805)) (node (node (lf 88521223397517) (lf 15033172047) (lf 88521223397517) (lf 88521223397517)) (lf 1564735) (lf 122060556427418) (lf 3162383))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 6778363909) (lf 125908377215173) (lf 129757943210180)) (node (node (lf 927837191354318982) (lf 13423050824) (lf 927837191354318982) (lf 927837191354318982)) (lf 96768634470540) (lf 6241787981) (lf 15906480301)) (node (node (lf 118208171548823) (lf 125356808634426) (lf 118208171548823) (lf 118208171548823)) (lf 417813) (lf 122609976533143) (lf 8523833403)) (node (node (lf 4228112411) (lf 125358687682646) (lf 4228112411) (lf 4228112411)) (lf 69823216672799) (lf 123709890863261) (lf 3178785))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 14027071633) (lf 109962437656616) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 663631) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 13422362691) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 53332287332425) (lf 572022031244836926)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 69825364418591) (lf 3326257))) (node (node (node (lf 110512261111941) (lf 15301927012) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335497) (lf 128107668906183) (lf 15638257833)) (node (node (lf 1677893651) (lf 11543371820) (lf 1677893651) (lf 1677893651)) (lf 26941055115281) (lf 15101206733) (lf 1153052362330144944)) (node (node (lf 1269787) (lf 2064579) (lf 1269787) (lf 1269787)) (lf 2287666513556575436826) (lf 123709622493385) (lf 17248821441)) (node (lf 123708011454623) (lf 106115691389105) (lf 9371954918370892693662) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (lf 3020234787) (lf 46734412161093) (lf 9445746396616225063072)) (node (node (lf 647199) (lf 123155503644696) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 1695949) (lf 13429720636300764741676)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 12953460881) (lf 14832836821) (lf 1040503)) (node (node (lf 121506840682637) (lf 15435874383) (lf 121506840682637) (lf 121506840682637)) (lf 69823350956091) (lf 1567305453124927564) (lf 3293455))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (lf 30239321546787) (lf 125908377182341) (lf 4353927054535982596166)) (node (node (lf 5435957257) (lf 14362574934) (lf 5435957257) (lf 5435957257)) (lf 129753983303820) (lf 7315628109) (lf 1957999)) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 118761685827734) (lf 17249050845)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 139103053717661) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 13422362631) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 1712335) (lf 16040960233)) (node (node (lf 119309428007063) (lf 1695939) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 48933972287513) (lf 140754602934462)) (node (lf 53330676293663) (lf 9371810785588751483038) (lf 123710025195735) (lf 3326269))) (node (node (node (lf 110512261243017) (lf 2064519) (lf 110512261243017) (lf 110512261243017)) (lf 1044936280432255142) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 46730922074117) (lf 123156845821996) (lf 46730922074117) (lf 46730922074117)) (lf 11215908654132681342992) (lf 123709085524113) (lf 1153051262549885104)) (node (node (lf 102815008792731) (lf 13893173320) (lf 102815008792731) (lf 102815008792731)) (lf 4501275802401721630746) (lf 1008925627905638600) (lf 3219847)) (node (lf 106113677893777) (lf 141300197744801) (lf 53332555735073) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (lf 827427) (lf 55530236715013) (lf 7181492323)) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 1794255) (lf 15906726061)) (node (node (lf 47832447049751) (lf 12482797626) (lf 47832447049751) (lf 47832447049751)) (lf 417827) (lf 47834326425623) (lf 8523800679)) (node (node (lf 990879889489084556) (lf 17047347326) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956079) (lf 123709890977949) (lf 3227927))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 30239724199971) (lf 8412670172895966150788) (lf 4353927053985891008550)) (node (node (lf 2951695242168969035784) (lf 2064540) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719399) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 13745439023113) (lf 13893107776) (lf 13745439023113) (lf 13745439023113)) (lf 531458844581576742) (lf 48934106603593) (lf 69827243663455)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 106115691372703) (lf 9298167940976811344028) (lf 3260711))) (node (node (node (lf 79790579942186610048679940) (lf 1695879) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 3422740499) (lf 16912810024) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 1712209) (lf 16040927441)) (node (node (lf 119309428072601) (lf 14362894422) (lf 119309428072601) (lf 119309428072601)) (lf 101717107875993) (lf 6510288921) (lf 141304359002337)) (node (lf 53330676293649) (lf 35738356260913) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 7379454317793297612932) (lf 92369177608216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1044936280432255112) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 86321931657363) (lf 139649520484396) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 5839167571) (lf 974899)) (node (node (lf 120409073885339) (lf 125357748158536) (lf 120409073885339) (lf 120409073885339)) (lf 12752216218) (lf 1794139) (lf 3285391)) (node (lf 123705863905425) (lf 1153027620231119008) (lf 436899747296051232) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 335877) (lf 97926681079912863791333380) (lf 6778806341)) (node (node (lf 1433735) (lf 12483526714) (lf 1433735) (lf 1433735)) (lf 4094042157) (lf 1925339) (lf 15906676941)) (node (node (lf 87421443301523) (lf 13893058618) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 4353827965996922093590) (lf 7986798647)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 123709890928845) (lf 3195163))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 130857454854342)) (node (node (lf 10805715081) (lf 102265856147496) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 14832738445) (lf 16040943791)) (node (node (lf 396334361072549896) (lf 125357211287616) (lf 396334361072549896) (lf 396334361072549896)) (lf 105015777091751) (lf 6510288983) (lf 572024230805094494)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 105015911309487) (lf 69825498701915) (lf 3178801))) (node (node (node (lf 92918464454789) (lf 14362402902) (lf 92918464454789) (lf 92918464454789)) (lf 3288670217) (lf 3837319128084159954952) (lf 15638257893)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (lf 26941189365801) (lf 12396576851988690042896) (lf 15906513073)) (node (node (lf 7969822190145161576596) (lf 15302418532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717040758936) (lf 119311441764505) (lf 141304358772929)) (node (lf 106113677910173) (lf 35738289143856) (lf 140202699612319) (lf 3211591))) (node (node (node (lf 112711552868493) (lf 105563317338136) (lf 112711552868493) (lf 112711552868493)) (lf 58827831861283) (lf 8560262142083443753096) (lf 4501501009324950700074)) (node (node (lf 117108525703317) (lf 13087719478) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 5839151123) (lf 811091)) (node (node (lf 981871590655615122) (lf 14227767375) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 6376087579) (lf 3178761)) (node (lf 8265006124671624741008) (lf 1597507) (lf 141302345474265) (lf 3277139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 1614019) (lf 9445746397716005191840)) (node (node (lf 253969) (lf 13892780056) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 876611) (lf 1941613)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 414379549934632980) (lf 2072789)) (node (node (lf 86322065875085) (lf 15034081376) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244535) (lf 1810525) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3195259) (lf 9463472261) (lf 9463472261)) (lf 827397) (lf 117111478853765) (lf 1892455)) (node (node (lf 1187857) (lf 1278031) (lf 1187857) (lf 1187857)) (lf 129754184655018) (lf 7315529805) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 126456320278586) (lf 118209782161559) (lf 118209782161559)) (lf 499733) (lf 122060287959238) (lf 8255266875)) (node (node (lf 6375596059) (lf 126458199326806) (lf 6375596059) (lf 6375596059)) (lf 96114251527134608856825886) (lf 139103322218653) (lf 3244321))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 8486466157489704943750) (lf 130857387475110)) (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 647239) (lf 140203773485231)) (node (node (lf 88520954929289) (lf 13423370312) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168998) (lf 6510288981) (lf 140203773386943)) (node (lf 1318945) (lf 140200551833775) (lf 105784551419033653416149022) (lf 3178813))) (node (node (node (lf 92919001391241) (lf 15435874311) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160359) (lf 119310502125705) (lf 128108608430249)) (node (node (lf 46730922074131) (lf 13892943916) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605713) (lf 123709085556881) (lf 1071986469257216176)) (node (node (lf 1270064574955216914) (lf 17046683715) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 4501284810151336230954) (lf 123709622493337) (lf 3162371)) (node (lf 88521223381137) (lf 106115691389089) (lf 1843297) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (lf 335907) (lf 55530505183301) (lf 6913040483)) (node (node (lf 647215) (lf 125354526933016) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 1679555) (lf 1639370194860736556)) (node (node (lf 47830836387863) (lf 16912924726) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 990910679573102740) (lf 974951)) (node (node (lf 121506572181645) (lf 2064463) (lf 121506572181645) (lf 121506572181645)) (lf 35738356211759) (lf 1567303803656110156) (lf 3326223))) (node (node (node (lf 13221601413) (lf 1277959) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 8412670172896167502018) (lf 4353927054535982596134)) (node (node (lf 3288604689) (lf 15033663584) (lf 3288604689) (lf 3288604689)) (lf 129754184654988) (lf 14027432133) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 30239992635415) (lf 122060220711062) (lf 16980484317)) (node (node (lf 3468267126628559306774) (lf 126458870415456) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115691405471) (lf 139103053652125) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 13422878792) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 1695943) (lf 16040960209)) (node (node (lf 88520954912905) (lf 14227767363) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 5973385241) (lf 1153061708313116862)) (node (lf 35736342700049) (lf 9371810785588483047582) (lf 140202833862875) (lf 3211583))) (node (node (node (lf 6198790635083801870468) (lf 17046683655) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915957384) (lf 119310502109321) (lf 15638012073)) (node (node (lf 5704458261) (lf 125355869110316) (lf 5704458261) (lf 5704458261)) (lf 97318524526761) (lf 14027399313) (lf 1007735)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 4501284809600976371738) (lf 1008925627905638552) (lf 3227907)) (node (lf 123705863938193) (lf 141300197695665) (lf 436900847076180048) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 368681) (lf 55531042086981) (lf 6913024035)) (node (node (lf 1433745) (lf 11275567144) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 1925327) (lf 130307900350637)) (node (node (lf 84022336846697872777953286) (lf 13087752250) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 417811) (lf 52232641372183) (lf 8523800663)) (node (node (lf 990878240020267148) (lf 117661971955796) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823350956063) (lf 139103053766869) (lf 3277079))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (lf 56628540137507) (lf 1630279) (lf 131407277777095)) (node (node (lf 9731940489) (lf 17046929534) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 15906480325) (lf 13503584176538449985582)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581576726) (lf 5973401685) (lf 69827243663423)) (node (node (lf 14966595743) (lf 16913301604) (lf 14966595743) (lf 14966595743)) (lf 140200686117047) (lf 9298167940976408625308) (lf 3309863))) (node (node (node (lf 79791760533807327459983364) (lf 14227767303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 3837319128084159971396) (lf 7047258185)) (node (node (lf 5570224147) (lf 139649252048936) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 53331750395977) (lf 17248936113)) (node (node (lf 119309428007049) (lf 15033172035) (lf 119309428007049) (lf 119309428007049)) (lf 106115288604825) (lf 5973286937) (lf 141304359002305)) (node (lf 10625612834976808763408) (lf 35738356260897) (lf 140202833862815) (lf 3178821))) (node (node (node (lf 86321394720901) (lf 94568200896536) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 8560226109437932765320) (lf 7449960547)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 6107603027) (lf 1007715)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 6376104027) (lf 3293443)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 123710025212121) (lf 3244369)))) (node (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 827433) (lf 117111747322053) (lf 7047258181)) (node (node (lf 1433759) (lf 12886179904) (lf 1433759) (lf 1433759)) (lf 4094009357) (lf 1053962173398220994) (lf 15906676909)) (node (node (lf 100615582834835) (lf 116560715481146) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 4353854988144777674774) (lf 7986667575)) (node (node (lf 4228128799) (lf 16913170516) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 139103322218709) (lf 3244315))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 88859811120685952352403462) (lf 98531217821735768159698950) (lf 130857454854310)) (node (node (lf 11879456905) (lf 105564391079976) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 15906480269) (lf 17114718439)) (node (node (lf 396334361072533512) (lf 126456722931776) (lf 396334361072533512) (lf 396334361072533512)) (lf 105015777091735) (lf 53332287348761) (lf 572024230805094462)) (node (node (lf 12819095703) (lf 17047715966) (lf 12819095703) (lf 12819095703)) (lf 105015911309471) (lf 69825498701911) (lf 3244337))) (node (node (node (lf 110510650499205) (lf 15033171975) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277372936) (lf 128106595147973) (lf 128108608659657)) (node (node (lf 10403111059) (lf 11543273516) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 123709085556937) (lf 17248886993)) (node (node (lf 7969822186296669536392) (lf 15435874371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105565532782744) (lf 123709622509769) (lf 17249050849)) (node (lf 123705863954589) (lf 35738289143840) (lf 140202699579551) (lf 3227975))) (node (node (node (lf 95118293049477) (lf 10201096216) (lf 95118293049477) (lf 95118293049477)) (lf 10994736874783114616866) (lf 647245) (lf 16040960235)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (lf 11879686313) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 981886983952629915) (lf 14228774996) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124077) (lf 14967087323) (lf 3211529)) (node (lf 1335331) (lf 565315) (lf 123709622460577) (lf 3342675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27064cb853d1331 0x270e4d1854112e5 0x270c29e855112e1 0x146c38083369387) (w 0x4542e08391138b 0x166c2d7849e938f 0x18bc37f83349393 0x126c00d49cb8466)) (q (w 0x247c20885048937 0x9ca4e6c919124a 0x1d2a4e7c6650496 0x77c05249d18d86) (w 0x1d643a649d383de 0x1e1441287bc93ab 0xfea4ebc09105d6 0x1dec3bc49d986ae))) (q (q (w 0xb6c1ee4779800e 0x1dbc41187ea93b7 0x105c4eec0070916 0x27264e488a493bf) (w 0xca24f0c107066d 0x88c4ba49e38622 0x2796351869b11c6 0x1c4f3c7710edd)) (q (w 0x24641e088fe93d3 0x1e1a4f5c3130622 0x1c048876b1052 0x1c9c394848a93db) (w 0x29c05283c51232 0x1dc43c387eb0122 0x1c3b5876f0eda 0x21343118227082e)))) (q (q (q (w 0x213c4b6896b128a 0x1a1c4e487308edb 0x45411c82370eda 0xcdc19a87030226) (w 0xe144b6894709ea 0xc44325870f0c1e 0x25c44f0852e8edb 0x1aec36183110eda)) (q (w 0x213c4b68947088a 0x1c3c1c2870712de 0x25d43a486bf12ee 0xaba3b6c74d0e0a) (w 0x2294185876f80f6 0x87c11188c511c6 0x23fc1e480a513ca 0x1c143a689750eda))) (q (q (w 0x1d24361884f12da 0x1dc627886088edb 0xca2426c1d307bd 0x19c139496d8626) (w 0x1c744e549c98616 0x279611983349397 0x95a4f7c30307ed 0x1ec06449f18412)) (q (w 0x1db63b6897893e7 0x1dee048877b0f1d 0xce23c7c66b12e9 0x27d638e862f0dfe) (w 0x1df24fbc16d06e9 0x24402c8785104a 0x27ee329897693f3 0x18224fec1f50149))))) (q (q (q (q (w 0x150c4b849ff8d9e 0xabc05d86ec9403 0x18ba501c69f060a 0x16fc2f84a058466) (w 0x6e406f812e940f 0x282e330863e9413 0x122c3c388290fd1 0xe743a04a0d8122)) (q (w 0x28460de817c941f 0x1baa3dac81d0f69 0x1e3c4624a138612 0x285618486e48f1f) (w 0x285e2b581f702c1 0x6a50cc7551275 0x183248bc9171082 0x25fc0524a1b89d6))) (q (q (w 0x13ac23d4a1d90b2 0x25464a8801a943f 0x28862b480f702bd 0x2372511c66d04dd) (w 0x1e72512c2ff0612 0x289e3c9879d9052 0x1422514c4410c85 0x28b629b8a2b89ea)) (q (w 0x292517c3b10e99 0xecc1a24a3185ea 0x28d60da80a49467 0x90c1a24a378592) (w 0x28ce1238a329473 0x11e251dc3af0149 0x28f600d84070812 0xd2a51fc3b70e95)))) (q (q (q (w 0x9041374a418486 0xfec0da83f29487 0x291e3b183fa948b 0x1f82524c4410a59) (w 0x292e3cb87e1903a 0x9c2526c6bf0e95 0xf241a44a4f8496 0xbfc35186ec94a3)) (q (w 0x295616780a494a7 0x9d252bc38506e9 0xe044794a5985fe 0x297612380a494b7) (w 0x297e1dc83bb0149 0x9d2530c75707ea 0xdec46d4a638cde 0x15ac3064a658702))) (q (q (w 0x169c0f58a6789d6 0x91c1de834494d3 0x29b61e1837294d7 0x2952537c3c10691) (w 0x29561ba8379036a 0x16fc3a04a718362 0x28ee1d68a3a94e7 0x56a53ac3bf0691)) (q (w 0xe744a14a7783d6 0x29ee2e9874c94f3 0xc241f84a7d8eaa 0xf0c1e280a494ff) (w 0x2a0e333893e9503 0x122a542c3bd06e5 0x5c40704a878fd2 0x2a2e220852e9513)))))) (q (q (q (q (q (w 0xdd2542c2831509 0x294546c16d077e 0x15ac53b4a8f950a 0x2a4e177826a9523) (w 0xcda523c1f7148d 0x1baa54ac719073a 0x266254bc6c305ee 0x1ec5474a998ebe)) (q (w 0x1bd437d87409537 0x2a7e3928366953b 0x1d0e3a286ef0e85 0x1d1619487010a11) (w 0x115a550c0ef0a9a 0x146a551c459015a 0x160c2f14aa589ea 0x19dc3114aa7837a))) (q (q (w 0x2a41f04aa98cea 0x199c2214aab8156 0x20a43b54aad888e 0x8e411b89ec955f) (w 0x2ac619b83350226 0x1da63b487e70915 0xb2e06182cb0149 0x292559c4ef0149)) (q (w 0x18fa55ac30d05f2 0x109c23c4ab78496 0xbdc0524ab980c6 0x2af60e383de9577) (w 0x149a55fc1230149 0x1ae431e4ac18b9a 0x2b1634986e29587 0x20943c84ac78d76)))) (q (q (q (w 0x3ce00380f30ece 0x1f4a3c8c0c30149 0x2441d4878b103a 0xc1c1ab83f88fa7) (w 0x16040be4ac983e6 0x2b361d583749597 0x2b3e01c803b0671 0x2792568c66104d9)) (q (w 0x197c32149e58e3a 0x49c1a54ad38882 0x27f60f189fc95ab 0x4e256bc28b0559) (w 0x155c09d4ad9820e 0x6e40c04adb80a6 0x2b7e3af89b295bb 0x2b861668209052d))) (q (q (w 0x2b8e11783990669 0x1fb2572c083055d 0xf723bac48b0eea 0x90c1a3437d86fa) (w 0x2b9e33786ec8fdb 0x1bb20a3c14704d5 0xb6c1f84ae98612 0x2bb6077850895d7)) (q (w 0xd22577c0830331 0x26f2578c12706aa 0x14c09f4af38e1e 0xe141a34af58a9a) (w 0x2be6093834895ef 0x28aa57dc4110a15 0x151457d4afd8822 0x2b7606f8adc95ff))))) (q (q (q (q (w 0x2c062a481d30271 0x14b2581c5eb0271 0x183c3114b05824e 0x1fae3f5848a960f) (w 0xd2a584c7131221 0xe1c4f24b0b8256 0xe141a44b0d8632 0x2c4627a8506961f)) (q (w 0xcd2589c24b068d 0x1aac5724b15870e 0x2c6604182ac962f 0xf8a58dc1bd0301) (w 0x38c1944b1d85c6 0x2c86307862c963f 0x22da3c3c7870121 0xbc40524b2381fa))) (q (q (w 0x10e43184b258602 0x44438f8336964f 0x2cae10f89b89653 0x141a596c5b90a5d) (w 0x10445834b2f8e02 0x43408589ec960f 0x2cce37c85069663 0x277259ac4410c79)) (q (w 0x9aa59bc6150c2e 0x4fa59cc13f008e 0x119c2974b3b81de 0xb4c51a44678a56) (w 0x116a51ac34b0692 0x9941a74b3d89b6 0xc4419c4b3f8692 0xc4c1bd83289683)))) (q (q (q (w 0x2d16115834e9687 0x1c23f8c7f10915 0x53e05e8029029e 0x28ca5a3c2fb07e5) (w 0x1afc31e4a3386a2 0x2d2e085813a9693 0x75a5a6c40b0a09 0xad419a4b4f81de)) (q (w 0x2d4e1c2833496a3 0x1a3edc8230fb5 0x6625aac8250ece 0x2a3c54d8b5783ce) (w 0x2d5e03d8b5696b3 0x2d6e27d85bb0a31 0x2d7635f86630c7d 0x2d7e185806b04e5))) (q (q (w 0x2d8612486c10c7d 0xa925b1c2870415 0x1a0c14a4b65850e 0x41c2dc852a96cf) (w 0x2cbe597832896d3 0x21040524b6b81de 0x2db618483f89083 0x1afc3a44b6f86a2)) (q (w 0x2dce37a832896e3 0x16d62db84910b69 0x16c22dbc30707f5 0x13d428e4b75893a) (w 0x134c26686ea96ef 0x2dee03380c896f3 0x14aa5bec12702c1 0x2925bfc5d3024e))))))) (q (q (q (q (q (q (w 0x28c25c0c3c70792 0x27ec4624a31860e 0x101c204847293f7 0x196c32888d29707) (w 0x1c4c48649fb93f6 0xfdc0b68ab4970b 0x19125c3c3b106ea 0x23425c4c043008a)) (q (w 0x11ca5c5c223042e 0xecc0524b8d8816 0x41c1a64b8f876a 0x2e4e083851a9723) (w 0x149a579c70d15e5 0x1ab439f4b958afe 0x16d25ccc385172f 0x127a2dac1e903ee))) (q (q (w 0x1bac37684bb0cfe 0x2e7612383469737 0x5725cfc12702b9 0x48c52e4ba193c2) (w 0x2d4a52ec349068e 0xe141b94b538456 0x2e9603f82ac9747 0xdca5d3c1bf01c1)) (q (w 0x14dc2824ba98516 0x1a543744bab89ea 0x71c1fb4bad8d76 0x198c35f86ea975f) (w 0x20c4548882c9763 0xfda5d9c041007e 0xe141fb4bb58762 0x10d62038434976f)))) (q (q (q (w 0x6425c1cb831735 0xc4419a4b9b80f6 0x27ce27789f29773 0x248c49585bf1241) (w 0x1c4438989069777 0x2efe2c08374977b 0x2f062a385371345 0x16c25e1c31113c9)) (q (w 0x87c4774bc58976 0x2f26115826e978f 0x2f2e2a3854f1119 0x1912584c70d1611) (w 0x1a1c15746458d5a 0x2f3e28b8630979b 0x5723c5c81d0f15 0x3bc44a4bd1820e))) (q (q (w 0x2f5635686e497a7 0x18fa5ebc69f0c49 0x20943d24bd98d5a 0x2440eb8bdb8f0a) (w 0x21742dc852883af 0x17bc225851897bb 0x2f6e5ed809097bf 0xfea5f0c66b1191)) (q (w 0x3bc4f14be386ba 0x12c425d86e897cb 0x2fa610f888e97cf 0x24744204beb90ea) (w 0x10402183449083 0x2fbe093852897db 0xd3a5f8c6c30dd1 0xaaa5f9c0410086))))) (q (q (q (q (w 0x21ca5fac4bb097a 0x4b41a44b6b96d6 0x1f0440e87a897ef 0x1fa441488188f83) (w 0x18123f4c48b0d6a 0x16e43a04bf989da 0x1c4f3879e97f7 0x2ff607889e782ce)) (q (w 0xdca4f9c06913e5 0xa0c1b94bff850e 0x300e07489ec9803 0x301618282f30149) (w 0x180a603c17106e9 0x14aa604c4eb0abe 0x49c2b08c0b8ba6 0x209440b868c981b))) (q (q (w 0x1eaa346c48b0fce 0x1c1148767104a 0x1eae09583488ecf 0x28da3f3c0ef0651) (w 0x54c3034a378186 0x30462dc8750981f 0x9aa609c289054d 0x1d941fb4c1580ba)) (q (w 0x1dae3b58006982f 0x27a260cc1110671 0x306e18b8315043a 0x2abe0038aaf0f25) (w 0x1e2c0484c1d8232 0x146a60fc7970f17 0x18ba610c4f50222 0x1045044c238c1e)))) (q (q (q (w 0x2a9e2688aa69413 0x2d9a0a7c03f029d 0xfc03a4b6785a2 0x1116204844480eb) (w 0x110a365c4d30d95 0x102422344438812 0x179626885e4888f 0x10ca2f0c4d10bc1)) (q (w 0x101c2174433880e 0x178e26885e2885f 0x95a4e0cbc11381 0x10c12942578086) (w 0x956021825484a7 0x4ba4f8c2cd13e1 0x104098412f8082 0x13ce26684f28263))) (q (q (w 0x1ba038c03f00e1 0xfc039406f807e 0x10c6203843080e7 0x1d42165c4d30595) (w 0x19945b04bc18782 0x46601c811896c3 0x10ea08dc0390235 0xf421e443b807a)) (q (w 0x10fe01e843e887b 0x15a02ac03700a9 0xdc02c4057806e 0x172626485c880b3) (w 0x172a2e3c4c90b8d 0x132c35a45cb8992 0x10761ff841c8d6b 0x1ada26ec4c509b9)))))) (q (q (q (q (q (w 0x101430c46b78996 0x13fe20184fe8c33 0x45a11ec03b0479 0xec11d41178072) (w 0x8fe01d823e8477 0x2a5252cc66b14b1 0x10245564a958632 0x2b1e3a98ac6955b)) (q (w 0x2ae256bc69915ad 0x19843124ab98ad2 0x2d7e3378b5e984b 0x308259dc54f1675) (w 0xdc4fc4c278a72 0x29c60508a7093f3 0x2cda614c5371621 0x132c3f44b37880a))) (q (q (w 0x271e38f89c68fd3 0x2e0a598c0391661 0xd5452e4b7996f2 0x2e0e29d8bde94bb) (w 0x1a558c71b1561 0x1ddc00347738ee6 0x1dde3c48090800f 0x2423c2c7850121)) (q (w 0x1fbc24540918f1a 0x1e263fe84fe8917 0x13fa3c6c7ff09fd 0x205430c44ff8ff6) (w 0x1cae413872a8c33 0x1e6a3f7c8251015 0x20943c2479b904a 0x1f6641487d88f0b)))) (q (q (q (w 0x1daa3fdc8291005 0x20a4543476b9052 0x186641486188ffb 0x1f7a395c8290e55) (w 0x208c3ca47df9046 0x1eb641187ac8f2b 0x13fa3d9c8230f65 0x20743c044ff9046)) (q (w 0x1dce40e87728f03 0x1a3f1c8130fc5 0x204c04840079026 0x122e409848a8123) (w 0x1e623c1c7d50f05 0x1f543d147998faa 0x1ee63ea87b88f47 0x1f323e2c7d50f89))) (q (q (w 0x101c00d47cd8faa 0x123e247801a880f 0x6a1fec3fd0035 0x126400d44098812) (w 0x1f56423801a8933 0x6a3ffc94b0035 0x251c00d4803929a 0x204e470801a9017)) (q (w 0x6a40ac8c30035 0x257400d481d92d2 0x2096451801a9047 0x6a413c9610035) (w 0x24bc00d482992aa 0x228e47e801a908f 0x6a440c8810035 0x256400d48c392ca))))) (q (q (q (q (w 0x5e00b849e8037 0x127a007c00f093d 0x212c24f40198032 0x10ee200843a893f) (w 0x10fa21ec4010879 0x131c21d443f8802 0x10f6263843c8877 0x200a21fc4c7087d)) (q (w 0x133c222480390aa 0x110e2678442888b 0x27c2223c4cf088d 0x21241fe484b8086) (w 0x1026022840887fb 0x1ffa3eac0350fa9 0x215424f47ff90a6 0x23862678aac893f))) (q (q (w 0x204a405c84f1015 0x20d440a48139072 0x2076438881c902b 0x2092411c8651045) (w 0x21a441348259062 0x20a642e8828904f 0x211a418c85912a1 0x20f44514847908a)) (q (w 0x2206416888090b3 0x6a451c86d1185 0x1c7c613401b90c2 0x23f604d8a709187) (w 0x292497c75b170d 0x251e14182871006 0x3c4a5c0171061 0x25364bf82870516)))) (q (q (q (w 0xcda4a8c17b0931 0x87c45849558622 0x3824aec89712b3 0x1c0a08ec11d02ee) (w 0x1dd43c487790c26 0x25862de85bf0fe2 0x3224b2c6110e05 0xf041b9496980ba)) (q (w 0x5b41df837693e3 0x25464a8837494e3 0x27a2543c1791599 0x2b32556c315062e) (w 0x13bc0644b8782ea 0x15444414bdf80d2 0x155c4454c278aaa 0x28044414c2b8a82))) (q (q (w 0x17342c24a019856 0x14f44c14c2b82f6 0x2ea400b4c2d930e 0x305e1818c16985f) (w 0x30c617d835707e1 0xfc459281230691 0x292619c3ab06a6 0x4740ac8a6b00ce)) (q (w 0x82a08ec0f7023e 0x1bb261ac2870486 0x27b261bc4f10eb2 0x8544ab898510be) (w 0x1ec1524c39935a 0x30f638c83349877 0x2cc261fc4130a15 0x16e43a64c41845a)))))))) (q (q (q (q (q (q (q (w 0x310e59488c3070a 0x252a620c22f1881 0x5c412494b8032 0x5c48b4c458032) (w 0x310419a4c478032 0xe7438c8319152a 0xdf6171837c9893 0x289e0b38a270231)) (q (w 0x644094c4b81a6 0x1eec13f4c4d802e 0x1eee33d827f800e 0x313e048881f0d69) (w 0x1cfc1b782bf0cf6 0x15f40b34c518e4a 0x5c007884698a7 0x13e42834c558032))) (q (q (w 0x316600b882298af 0x1a84626c00f1899 0x42c06c4c5b91ce 0x1345984c5d89f2) (w 0x4fa62fc13f0272 0x2832630c04d03a2 0x1cc2631c5bd0b86 0x3c6234c658d46)) (q (w 0x318410e8c48988f 0x319e30786309893 0x31a63bb87df0879 0x300a539c71714e5) (w 0x1fc2601c20f043a 0x1de4635c5890b16 0x31be3928a7298db 0x2162638c2d304a9)))) (q (q (q (w 0x240c00c800f002e 0x31d60e988ae98e7 0x29ca63bc1070275 0x1fca63cc725071a) (w 0x1dda63dc4dd0ed2 0x46a63ec395072e 0x1ab431e4c7f8b86 0xdc09d4c81886e)) (q (w 0x85c5e34c838072 0x31160078c44978f 0xd3a62ac93518a9 0x2c92642c22b020e) (w 0x321e1fd83f5076a 0x1fe24a5c00f1295 0xe843a04c898f32 0x13dc2c485069917))) (q (q (w 0x322664484dc991b 0x40a647c6d10e95 0x5c40a4c91801a 0x1d02649c00f0032) (w 0x3bc5a14c95871a 0x324e4648c92992f 0x141c284858b0839 0x1e1c3ec876b09f2)) (q (w 0x1c942e18c8a9933 0x100c20287029937 0x132c264873c993b 0x162c30a87fc993f) (w 0x97c3818507047e 0x196c02982ed09f2 0x32643de87b70ed6 0x32743c280910f0e))))) (q (q (q (q (w 0x279a64cc54f191a 0x6843a04ca181a6 0x12a420e4ca3833e 0x1dac27c85070a12) (w 0x32963c287870fae 0x322e39281ab1915 0x46a650c57d1941 0x13d427c8ca7955e)) (q (w 0x87c3b0893c9953 0x32b62df811a9957 0x141a655c7051955 0x4e2657c4f70aee) (w 0xf82658c1c90356 0x32aa659c2e9039e 0x322c09c4cab992e 0x26e2645c7251946))) (q (q (w 0x1d4c4a14cb58e0a 0xe241ee4cb78ec2 0xe2c1ef4cb985c2 0x142265ec1c91977) (w 0x171a65fc40307fe 0xe745948741195e 0x27946284cc18e4a 0x31463928c9f073a)) (q (w 0x8fa661c79d02cd 0x33063d8880d1982 0x1632662c76b0f61 0x13d451685070952) (w 0x1e2c40088110b8e 0x1632663ccaf0f0a 0x1422664c775100e 0x28b2665c5070952)))) (q (q (q (w 0x13242f94ccd883a 0x1c3e54ccf898a 0x1c9c13e836e8f97 0x1fd44f487fd063e) (w 0x142a13ec4dd0fee 0x2b7a668c4a50946 0x28644a14adf8ea6 0x1d5c3b189b29433)) (q (w 0xe401b813c99a7 0x335e2c485f099ab 0x336664e831911f5 0x97a66dc38d06f9) (w 0x1d4c44a4cdd803e 0x33266658cc899bf 0xda2670ccaf0a0e 0x64c0b2831306f6))) (q (q (w 0xe344398b4301c6 0x21f266fccdf0e4a 0x32ae6558cdf0ec2 0x4fa66fc7531255) (w 0x31f2671c04d039e 0xc5418b821d13d2 0x4fc12e83e099cb 0x83c10f8ca499cf)) (q (w 0x1246738395072e 0x248c0e9813f15ea 0x337c0778ce30ebe 0x153c48d8915107e) (w 0x6a409c4cdf90f6 0x2492674c1cb19cf 0xe8c3c34ceb843e 0x1d844894ced874a)))))) (q (q (q (q (q (w 0x1d2a655ccab19be 0x87c49e4cdf870a 0xfdc1db835c99df 0xc4c3f34cf187f6) (w 0x33d63828cee99e7 0x2a9267bc69b11dd 0x3c62c4cf98e22 0x31664c586a10032)) (q (w 0x2f1a67dc4e50c11 0x33f639887050d46 0x1cc262cc69b18b1 0x32ac67e4cff8d42) (w 0x33f6382888e9957 0x21324a5c97f1295 0x1d8449b838d06f6 0x247c3a989a11532))) (q (q (w 0x340e10b88e89a03 0x222468087310d46 0x5c4514cab9956 0x34064c88019001e) (w 0xd225a2cb4504bd 0x42409c4d05876e 0xcda084c54f01ce 0x1d6c4a04d078736)) (q (w 0x342e161825e9a13 0x712686c2e311e5 0x16e44d48165025a 0x2943a08c6f06de) (w 0x1ec158839f171e 0xabc64c890f04ee 0x1c343928c49054e 0x26c44df869f18c2)))) (q (q (q (w 0xc0c3b2875b136e 0x874107821f116a 0x85c64b88f31282 0x258c43580ef0626) (w 0x153c4368991131e 0x1c3464541c59126 0x124252827c9893 0x4fc0d185f10be6)) (q (w 0x2c04658810915ea 0x25040e58c8d19d2 0x26fc3ac875b1362 0x263c4b1886b1892) (w 0x71407780870a9e 0x32ac4cf89291126 0x716100825e8213 0x1dda13ec07f0065))) (q (q (w 0x325c4944c8b839e 0x32ac449899f1933 0xcd4620833699d3 0x83410c89e89a1f) (w 0x23cc1818cf09a23 0x33c64a089bf042e 0x42c6288cc30f0d 0x1c943a08caf152a)) (q (w 0xc641ce8335045e 0x13ac22e897898a3 0x2c4304876b004a 0x318409f89b11982) (w 0x8b41178c51009a 0x1d0419a810b0b72 0xc641ce8a9513ca 0x1c944c7896310d6))))) (q (q (q (q (w 0x330666589dc98a3 0xfdc34f876f171d 0x243c18188b5136e 0x312462888f3043e) (w 0x33c438680ef042e 0x24a44c88ce91282 0x224c4cf854f10da 0x243a624c1091956)) (q (w 0x16e4088874f076e 0x13d438885190a3a 0x2d2421b84411352 0x26a2628c54f0d7e) (w 0xcd4594822b15a6 0xfda661c319073a 0x23cc1818a03171e 0x243c4368991042e))) (q (q (w 0x31444df870d1986 0x25e44dd8c971282 0x196432d8653136e 0x24a40848c490c92) (w 0x426655899f1126 0x22e4624c37f19e5 0x1d8445f4c5198ca 0x29ea655c8d5192e)) (q (w 0x32ac6284cc3876e 0x22f4465887511aa 0x32fc5064c518212 0x2b3c41d4cab9906) (w 0x100c1ff850499d3 0x131426485ee99e3 0x34562ab896e9a27 0x345e17481cf07c5)))) (q (q (q (w 0xdba3fac7f509b9 0xe7439f4d19873a 0x3476107876a9a37 0xc6468c4d1f8f0e) (w 0x348e127863e9a43 0xe541ee4d258cc6 0xcc412f4d2785c2 0x34ae2e98b709a53)) (q (w 0x184e3f5861313d1 0x18c2696c6bb0e91 0x67457a4d2f8dfa 0x4346834d3195b6) (w 0xc645714d078632 0x34ce357862c95c7 0xda269ac2b90fd1 0x13e43814d378336))) (q (q (w 0xf7a190c3211a73 0x17c269bc38b1a6e 0x142269dc19d0356 0xc043b74d3d89f2) (w 0x35062208b489a7f 0x31ba6a1c0e31459 0x19dc3814d45873a 0x2c4629c8b109a8f)) (q (w 0x1412515c5391455 0x94a6a4c6230dfa 0x320439e42d585aa 0x1cf2640c7170a32) (w 0x18b26a5c7170b7e 0x1c643a04d4d8d5a 0x8cc12f4d4f8726 0x1b1e363874a9aa3))))))) (q (q (q (q (q (q (w 0x1daa6a9c5d30a4d 0x82a18dc31b063a 0x13543734d558522 0xd241288abe9aaf) (w 0x2afe1a98b8f068e 0x11f26acc6fb0e7d 0x2da42f84d5b89d6 0x1f7c3f54d5d8272)) (q (w 0x347e10e8d1e9abf 0x35861888393066d 0x2aea6b1c7251251 0x82414a4abb8616) (w 0x301c5ff88a29acb 0x35961668d649acf 0x35a63b587dd0875 0x1bcc27a84f90c62))) (q (q (w 0x57c0f381049ad7 0x7341ef4d6d82c2 0x1d226b8c3911adf 0x1cec2f94d4d9a9a) (w 0x35d63e583829ae7 0xf826bbc1ed0b6d 0x16fc2f74d7983a6 0x35f621c862c9af7)) (q (w 0x14fc59487010a35 0x1bf43164d7f8222 0x360e16d826a9b03 0x41c2944d85808e) (w 0x36263918a0c9b0f 0xcd26c5c0d5022d 0x13d428c4d8d953a 0x36263908d889b1f)))) (q (q (q (w 0x4ba6c8c5b90be5 0x14b429381c101b6 0x365635f86469b27 0x188a6cbc24f069d) (w 0x19e43814d998816 0xb4c0e183cc9b37 0x45a6cec52b0696 0x8ac3194d9f819a)) (q (w 0xa9434082969b43 0x369603f8da3855e 0xca26d3c02904e1 0x31423a4c1b9836) (w 0x1d3429183489b53 0x36ae55687028a47 0xca26d6c1b30691 0x1ddc3b58aad01ca))) (q (q (w 0x16e46a64daf8f0e 0x36c60e381589a9b 0xba46d9c1d507c5 0xe3c0ea8a0c9b6b) (w 0x36de1ee83e31ae2 0x36e61c281c707e1 0x2ee26ddc25b0669 0x36f638c86430456)) (q (w 0x36ee1888dbb07b9 0x36fe1c987191771 0x2dda694cd290279 0x8b44f64dc18872) (w 0x20342e44dc3845e 0x371e21c851e9b8b 0x1b926e4c2111b5d 0x10445504dcb85fe))))) (q (q (q (q (w 0x373621c85189543 0x14626e7c16f0b09 0x2a42f94dd19a5e 0x70c3a54dd3815a) (w 0x1d226eac6bf0e92 0x2d226ebc5d30eb2 0x36b41654dd98cba 0xb2e1db83f507e6)) (q (w 0x27626d6c5af188d 0x19bc5ea4ddb83d2 0x2ec46ea8ab297ab 0x377638289249567) (w 0xbc38484b90861 0x377e34f8c25055e 0xb5656982d51669 0x64c0c884bd0109))) (q (q (w 0x37860ee80a495a7 0x1c146f1c2231249 0x8546ba4de591b6 0xbfc5724d758446) (w 0x24742cd8dac9bcf 0x37a635c863e9b5b 0x37826f5c6b91669 0x88c1754de183da)) (q (w 0x37be10a89e89bdb 0x294a6f6c21f1bd9 0x1d4c5264df18ebe 0x92c1aa83469be7) (w 0xae415a862e9beb 0x2cc0d687769bef 0x37e615b85f50be2 0x58c0af81b31575)))) (q (q (q (w 0x37ee1aa824b04e6 0x37f60b181b302bd 0x5826ffc355139d 0x1f4a700c3550246) (w 0x19bc5e44e038156 0x293e1aa8a4e9c0b 0x381e36483b90e95 0x293455a83b91565)) (q (w 0x161c3984a4d9baa 0xd5c17d8a469c13 0x49c2ae852c948f 0x383608f8a209c17) (w 0x2941a6c1230699 0xd5c18382f5171e 0x184e30886129c1f 0x1fac3c487210e05))) (q (q (w 0x142437e86228f13 0x304e34a8c129c23 0x4ba709c0dd0b09 0x174c29785270ac2) (w 0x5c00c84091052 0xb3c169820a9c2b 0x1be45fd85849c2f 0x1e460d887909c33)) (q (w 0x1cf270dc7611425 0x1c5c2df862d0dee 0x22a46224e1d8872 0x9b405f82709153) (w 0x387e1bd83de988b 0x232c46785331199 0xae01584349c43 0xa60ae802902c1)))))) (q (q (q (q (q (w 0x191a711c24f0695 0x173c3a64e258d72 0x3f42b4850e9c4f 0x38ae0dc81309c53) (w 0xd9c10182b313d9 0x9d2716c1d507b2 0x1b413a4e2f80d6 0x38ce33f86ca9c63)) (q (w 0x38d626984d10e91 0x1e1c71bc5c30e81 0x274271cc71919da 0xeac1f94e3b8772) (w 0x38fe16782949c7b 0x10d2720c7c50fe1 0x1fcc26e4e43896e 0x391e03282749c8b))) (q (q (w 0x1c541ca86b30e7d 0x38ae06f8e2a9c93 0x23ca725c21113d1 0x92c1a54e4d86fe) (w 0x19421484769c9f 0x394e27784769ca3 0x9d2697cd2f0a39 0xd1a72ac2fd00ba)) (q (w 0xd2a72bc247078e 0x178272cc0410086 0x396e3a587490386 0x1d2a72ec0770321) (w 0x2a9c2974e5f8782 0x398e0e1852e9cc3 0x39961a581bf068d 0x16fc53986f90a31)))) (q (q (q (w 0x103c20a89dc9ccf 0x39a626d845c882b 0x2c9e326860f164d 0x17d2735c171032d) (w 0x14ba736c4db03aa 0x19346334e6f8256 0x39c6122863e98cf 0xfcc1fa82f51bc1)) (q (w 0x39d62d787309ce7 0x39de12383bd068d 0x2fde5c78bf70149 0x9b2221c0450885) (w 0x2bfa73cc24705ea 0x19843214e7b8b0e 0x39cc6bb8b8e9cfb 0x92c3338a289cff))) (q (q (w 0x14bc232852a9453 0x36663438d9888cb 0x1422740c3ab068d 0xc1c7174e838822) (w 0x39f61258e7c9d0b 0xde26c0cd810a39 0x2c24e89511c7e 0x1cc24a8c17b002a)) (q (w 0x192431f4e3f8d32 0x6400b881c9d0f 0xe1c4aa4e89932a 0x3a3614583789d17) (w 0x3a3e08381c702b9 0x952748c2cf079d 0x15ac6ad4e938412 0x26540078e889d2b))))) (q (q (q (q (w 0x3a5e0ea87769d13 0x3a661ee83e30712 0x64c03f81711039 0x1142224e9b8332) (w 0x111e0228446888b 0x311a470c04511c1 0x239c6264c47923a 0x3a763b08c64989b)) (q (w 0x286267bc6a319ed 0x198c6f54a1999a6 0x23f604a88fc99a7 0x33e262dc6a318b5) (w 0x1d6c71d4cf98a6e 0x38ee3368e469bd7 0x2c1a723c66d1ca1 0xbf460a464d8c9a))) (q (q (w 0x305618e8c5c960f 0x379a16ac65f05a9 0xd4473c465f8d4a 0x28d672c8a3498bb) (w 0x32a2084c2590211 0x1d4c5264ca98072 0x36960068da4949b 0x36026f3c3511cfd)) (q (w 0x13246314d818e36 0x4761aa811c98c7 0x370a6bfc71f1afd 0x1c7c4e24dc38076) (w 0x394638b8e66938b 0x105270cc6f31c31 0x19946fd441587fe 0x37e66678df89bf7)))) (q (q (q (w 0x33826b5c6fd1ad5 0x13246634ce18992 0x329665f8ca4998f 0x25424b0c4c912c1) (w 0x39c60a49518022 0x32a62018ca8982b 0x4726efc2ff1bbd 0x100c6b5411d8022)) (q (w 0x338665f8ce09ad7 0x16124b0cc9d12c1 0x1ae43424c9d82ea 0x65a733c28b0d2a) (w 0x1a546804e7982ea 0x8ac5ec4e7f8d4a 0xde40e18e9097b3 0x358638c8d609d23))) (q (q (w 0xc4438e82330671 0x3a8654e89e49d3f 0x181a5edcbdb03b1 0xd22751c5d30ac2) (w 0x1a446804ea586a6 0x83c4f44ea78d3a 0xe4c4854ea9843a 0x1a4c6394eab9372)) (q (w 0x242a757c59b1d5b 0x3ac638288d90446 0xdca759c07f055d 0x5d41ba4eb58d02) (w 0x3ae614182a49d6f 0x13ca757c4bb1d5d 0x1a0c37486e50cde 0x236418482a71a7e))))))))) (q (q (q (q (q (q (q (q (w 0x242c10f82231176 0x16bc7578c730e0a 0x243c3b085a70b36 0xa3e14783729a7f) (w 0xfec1fa830d14bd 0xa3e1d6828e9d5f 0x1cf275dc091103d 0x22ea75ec741058a)) (q (w 0x1a4c3984ebf842e 0x3b0e0ba81949d83 0x3b16208854b1c21 0x3ac44874ec78cae) (w 0x3ac474e890e9d63 0x12cc3724d3f9a7e 0xeb41bb4eb18dd6 0x3b2e0738c569d93))) (q (q (w 0x2dd2766c0ef0a0d 0x4c4054b758926 0xe7461e4ecf8012 0x65c05c8084987b) (w 0x1cec28c4ed18326 0x279431886330dfa 0x8cc21c871f0a82 0x14459e4ed38caa)) (q (w 0x3b5e35480189dab 0x3b6635586990031 0x6ec5478e17079d 0x1ec51d8a8106f2) (w 0x224a76dc2870026 0xc445944edd83a6 0x1a5e34b8ed69dbf 0xa9276bcedd07c1)))) (q (q (q (w 0x6ec76d8013180a 0x3b76143837306f2 0x26d2156c6970559 0x16ac2604ee1843e) (w 0x2d8e1228b629dc7 0x367a76dcedb17fd 0x2abe07880e9155e 0x3b9667880e90ed5)) (q (w 0xcd25b4cb690e81 0xd1a378c6ff0de2 0x3b9e1278d970286 0x30141438edb0549) (w 0x29c6009828714e2 0xcca3d3c7a703b1 0x223a199c33b0dea 0x2b4a19dc99b01de))) (q (q (w 0x4c00680a502da 0x39dc0524ad39dba 0x28ec7394edb9cca 0x1c846314e739aee) (w 0x16bc2cd801898c7 0x30f618c8c3c9dd3 0x3bae18e810b0671 0x316c776c22318b1)) (q (w 0x125424b89911ddf 0x38d63a98e349de3 0x1ff416f82e70f0d 0x3bd671a89949de7) (w 0xce277bc7611321 0x1a8c73f4ef9819a 0x3bee1198c3c9cff 0x17c277ac70d1de9))))) (q (q (q (q (w 0x36e62df8a731b72 0x1ba277ec21711cd 0x134c1818ef79dee 0x3bf449a8ef1099a) (w 0x3bfe715834e9dfb 0x18c2780c55d0a4d 0xc2477b45158a2a 0x134c49a8efd1192)) (q (w 0xcca77bcef1099a 0x7543bd4efd8466 0x301c19f80e09e07 0x2f844c54f0582e2) (w 0x36ca5f0c2170446 0x3c1e63e8db385ce 0x38b25f0cbe111cd 0x8c1ee83df019e))) (q (q (w 0xdec1c6872506d2 0x130c1898c9b1686 0x251a784c94910a2 0x87c4c54f0b80fe) (w 0x3c3617f88c90e0a 0x3c341538f0b055d 0x13442468e6f1152 0x12540508099092e)) (q (w 0x13467788855099e 0xae425280b31419 0x43c1f085f10be6 0x252442884c303a6) (w 0x221c07a80e0821f 0x1c8c28d8107021e 0x29cc3a186f90e42 0x200c0b88c07070a)))) (q (q (q (w 0xa1c15785bf00fe 0x12344548ef1054e 0x367a087c495092e 0x73420884171912) (w 0x13d467c8ecd03aa 0x17c42f78bab1852 0x1c1c2c3898b12fe 0x43c37087310e0a)) (q (w 0x13444c18c2d0b7e 0x3c24623832b1de2 0x3bd44c38e35132a 0x264424b8495091a) (w 0x2ffc7598802821f 0xf3c7848c47180e 0x2843708753132a 0x43c1e98ef10146))) (q (q (w 0x264477a88a917c2 0x125424b89871dee 0x3c34374410f891a 0x3bc426684d3021e) (w 0x1cc2087cbe11322 0x123445484d18b4e 0x3bc43af8495092e 0xf72087c991021e)) (q (w 0xd543f64803871a 0x26424b830f052a 0x25fa187c9030146 0xca42d68ea901d2) (w 0x7407d8aad0332 0xbfc4a382a31192 0x215442880a10132 0xc3c1b98c071292)))))) (q (q (q (q (q (w 0xe141c98c7d06e6 0x71c0ea88a907ba 0x125424b848d07c6 0x261c16d88510986) (w 0x1d8449a875f0dce 0x3bc43718753132a 0x239a04cc4d3099a 0x97a050c9350702)) (q (w 0x1bdc31742a38462 0x26478680a0861f 0x134c37386e30ec2 0xd1a04ccef1099a) (w 0x134c31e835f04aa 0xbfc5ff84cf0146 0x3bc437187610dce 0x240c05084d3099a))) (q (q (w 0xf8c1f083850726 0xb6c04c888703a6 0x1d7c4c38995126a 0x1b9c37187610ea6) (w 0x43c77884cd09a6 0x24741bd88028133 0x265449a82db0132 0x1b9c37187610ea6)) (q (w 0x43c77884cd09a6 0x28608f834a8133 0x147a04cc0991321 0x82412940a3820e) (w 0x1fc07d8198821f 0x12562df8aa4891b 0x9e0c8802700e5 0x65a039c79918d5)))) (q (q (q (w 0x8044f6449780fe 0x39407587788987 0x133e226813a899b 0x2e42269c7790fc9) (w 0x1f341c148038456 0x21561c383dc90a3 0x387a443c41115d9 0x16a445448c9871a)) (q (w 0x34022d4c5ad0b2e 0x267c45a85ab0b32 0x17c425285f291cf 0x26ec73388f2894b) (w 0x33dc34f88f29207 0x12742cb88e6923b 0x24d621b84588b2f 0x26924a3c0bd00dd))) (q (q (w 0x165464e4949843e 0x260e19e83f692ff 0x28c41f5812d0689 0x3bc58049878132) (w 0x264652d89409317 0x6024cacaa70a55 0x27b60c881990b02 0x2e4647c871d127d)) (q (w 0x2924e9c09913a5 0x26451d40a58132 0x2a3e04c8a8e9477 0x2952530c09914c1) (w 0x2644fe4a558132 0x2a6e04c8a9a93fb 0x2d6255ac0991569 0x26451a4b598132))))) (q (q (q (q (w 0x2f8604c8c04946b 0x24ba52ec09914b9 0x26452f492f8132 0x2a0604c8a8094bf) (w 0x28da5c0c0991701 0x2645c74a378132 0x301604c8c32971f 0x2c9200cc0990031)) (q (w 0x26408e4b258132 0x30b604c8c2e823b 0x3a00bc099002d 0x264643400f8132) (w 0x2aee04c8aba985f 0x293255fc099157d 0x2646f04a4d8132 0x321e04c8dfa9867))) (q (q (w 0x379a559c0991565 0x2645fb4c898132 0x378604c8e1497ef 0x1e426f3c0991c1d) (w 0x26476e47918132 0xab604c82ac9bf7 0x1a5a707c0991d5d 0x26476c46978132)) (q (w 0x28c604c8a309c2b 0x2b4a538c09914e1 0x26476d4ad38132 0x39ce04c8e729c6b) (w 0x372204cc0991dd1 0x15dc2e54eaf8442 0x2f1c45c4ed98bea 0x1d3276ecb8b1db7)))) (q (q (q (w 0x1c144cf4ee98bc2 0x3bd62a688869de3 0xd1277bc6bf0c7d 0x36ba784c22b070a) (w 0xe141ef4f0b856e 0x3c3e0d4813c9e1b 0x3c464d985a7116d 0x3c4e4cc85a71155)) (q (w 0x2dca78acb2b11ad 0x87c4db4b7381de 0xb2e1658a3e9e2f 0x29278ccf1711a9) (w 0x1d2c2ef8f1b8d86 0x14b278ecb810e9a 0x26fa78fc041008a 0x3c8e3868f218e0e))) (q (q (w 0x26fc65ac21f1969 0x1c245954f258e1a 0x3ca638289be9e4f 0x3c9446b4f159e2a) (w 0x13843714f2b8e1a 0x16b444f4f2d8d42 0x3cc61bd88bc9e5f 0x143a799c0191015)) (q (w 0x198c6a04f35884e 0xd24083813c9a83 0x25e449480530782 0x3cde389837b121e) (w 0x235438487071e2d 0x376279dc7071e73 0x3cfe4cb8f3d8882 0x24947a0c3c11be5))))))) (q (q (q (q (q (q (w 0x3cac389821f1216 0x1c3c7704f4386f6 0x3d1e10f899a9e8b 0x1c147a28f430fce) (w 0x26a27a1cf3b0dea 0xd7c4dd8f371e7a 0x1c443878f2b0266 0x1a7c6ab845a9e6f)) (q (w 0x2c741f188e905b6 0x10dc4b7865b00a6 0x376435f865d1e7e 0x1bd479b87e7133a) (w 0x1c443878f3b1e56 0x3c5c7a181d30aaa 0x2d0c45e4d579e86 0x22ec07788d51e82))) (q (q (w 0x3cac6ab88cb11a6 0x355e389870f1e76 0x22fc79bccf51281 0x26b26abcd571e77) (w 0x3cfe3828f3d843e 0x3d264d88f43919e 0x198c3714d579aae 0x1c244cb4f4b8d7e)) (q (w 0x110c6ec89a69e9b 0x3d4610b88ea9e9f 0x375a7a9c7111291 0x3c4144f558d7e) (w 0x3d2c2e786a1002e 0x13ac6918ac50e92 0x2ef44d386630d7e 0x1d64388870f1352)))) (q (q (q (w 0x180c2d388b29a47 0x1c3c3a484eb0d7e 0x355c2af8f2b0ba6 0x3d5c6a089ba9eaf) (w 0x355c3ac870f1a46 0x3d3c4a44d239e56 0x1c147aa89ba9e9f 0x3d5e38787111e9e)) (q (w 0x3d5c3a486bf1dc1 0x1d646918f4f0ba6 0x355c388870f1e56 0x3d2e2758f4a9a47) (w 0x25e25b8c75516e1 0x3d544694f4f8e0e 0x1c4469188cd0e1e 0x209a691cd571e56))) (q (q (w 0x355e00b8019001e 0x348c44d83b71be5 0x1d6c35f8a3e9e57 0x5c00c8406947f) (w 0x3d6651f8bbc9eaf 0x3d6e32d865912e9 0x26ea7aeca3f121d 0x3d727afc70f0e0a)) (q (w 0x1c4c6918f5f0e0a 0x28fc69f4f5d9e4a 0x3c947ae8f450e26 0x1c1445a4f459a46) (w 0x3c00c801a9ec3 0x3cac78c4f63802e 0x3d744598f250e26 0x3ca2792c70f1e8a))))) (q (q (q (q (w 0x644144f2b8e1a 0x234a7a2c00f002e 0x1c4c45d870f147e 0x1c3479288d71a46) (w 0x3c96083898a9a47 0x1c444d58a291611 0x3d763868af31a46 0x26847ae8ef512f5)) (q (w 0x1bcc79589b91e46 0x2e40fe4f238e1a 0x3d760c981970366 0xdd27b2c2470149) (w 0xdec49083c11dfe 0x14042d488e69dff 0x3d9e1e0834e8b53 0x26ea7b4c707121d))) (q (q (w 0x92c77f4f6b8e0e 0x1c443878bbd134e 0x3db62928bc09dff 0x92c77bc6651ded) (w 0x1c3c7b48f6b1edf 0x2aec5594f698e26 0x19046ea83c70886 0x26a412587531be6)) (q (w 0x1afc5c48711177a 0x3041374ab38cca 0x1d4c78e830b0dd6 0x348c7b48f229713) (w 0x348c3328ab69ed3 0xd441a34ab78d7e 0x226a7b8c24b076e 0x1c444d34d3f9a7e)))) (q (q (q (w 0xc241f94f738e1e 0xedc1a8875b1eeb 0x3bfc49c4f77921a 0x16bc6394eff8e22) (w 0x37cc7914f798b36 0x3df61bd891e9ef7 0x1afc5c44f7f926e 0x92c0998eff0cca)) (q (w 0x245a5c4cf231a46 0x4c4238f8186f6 0xf045c480110012 0x38ba5c4cf7b1e46) (w 0x20f454082fd0cce 0x6540a782749f07 0xde41458f791cd6 0xbf472a885902e2))) (q (q (w 0x3bd4485414f80f6 0x3e0c47f814f0cc2 0x236447b8b631502 0x24141c0837b1136) (w 0x2e241ad88f9107a 0x348c09986f31ef6 0x53e3898f691e46 0xdec4948ad91ecd)) (q (w 0x2504077855503a6 0x267c389890f1e46 0xdec4944ad99ed2 0x243c1258ad89f07) (w 0x2b663898d23029e 0x5d417e8b17001d 0x2fcc1ba8827151e 0x37ec1e08ba9180e)))))) (q (q (q (q (q (w 0xdec45988f1124e 0x24fc48689bb0702 0x1c3c7918d2315b2 0x213449b4ad98e26) (w 0x3dec1c28ad91ed2 0x3dee56c86f50fce 0x3da47bd8b73133d 0x2dcc4ce4f7b95b2)) (q (w 0x1c3c7b48ad91ef6 0x26bc7b7890895b3 0x1c3c7918d2315b2 0x3dc469f4ad98e26) (w 0x1c4c6918f2315b2 0x44004882696e7 0xb2e3ab82ca9ed3 0x1c4c56c8b731eed))) (q (q (w 0x2b666918f230e1e 0x227c5b9c37b1139 0x3242738d009eef 0x1fc02e82fd02ea) (w 0x24a46b38a8f06ea 0x264445a894106f6 0x1d4436286c913a6 0x25027bdc8b50ba6)) (q (w 0x2fcc7bd4f859f06 0x26fc77f8f850782 0x348c38681331712 0x1c4c4874b8995b2) (w 0x29ea0a7cb89029e 0xdec3aa89270782 0x2b64387893f1376 0x2e260a78af31ee6)))) (q (q (q (w 0x53c5c4870f1709 0x1c1c3f389a0829f 0x2e16386814f0dea 0x348a5c4c6c50c8d) (w 0x2e143aa8d2b1566 0x1c344df4b8595b2 0x1afc3204b85970a 0x3bfe2218d2b8cca)) (q (w 0x18fa55bcab71709 0x3452470c64711c2 0xb6c1364b858a9e 0x3dee7aa8bbc9a2b) (w 0x2ade55b8b0915b2 0x26727c3c7550e91 0x16445bc4f898fce 0x19bc2758abb0c06))) (q (q (w 0x14ac222812d0eb2 0x348c2ac85271e3e 0x2b645798f730ba6 0x2adc3878713121a) (w 0x53c55b870f1f12 0xedc3a6414f8dea 0x3e262e68e88956f 0x2dc27b8cf711779)) (q (w 0x174c55b890f0ba6 0x1c4c6918f710eba 0x2ade0a78ad91e46 0x2adc7b98cc31219) (w 0x1c3c3898f230eba 0x3aa20a7cad9029e 0x3d44234ab781d2 0x8ac21b864495b3))))) (q (q (q (q (w 0x2dc61aa8e4e8c8b 0x292661c1e702c5 0x7347164d2380d2 0x330e0348cc29c5b) (w 0x25ba727c05b02c5 0x25c2791c9970a76 0x151679185330a8a 0xca401180e91a39)) (q (w 0x11145824d1d8dea 0x3dc612182709e47 0x3e2e72c8b8114b9 0x1b8c7c6c0c70dc9) (w 0xc140f389f29f1f 0x1e1c1748e9893e7 0x1bbc37a8cb91a6e 0x3e2e1aa8f8a9f23))) (q (q (w 0x37827c9cabb139d 0x644114de1801e 0x3ca7cac00f002e 0x79c0524f97819e) (w 0x49403380a49f33 0x22027cdc15d02c6 0x3ec13e4f9d802e 0x1d227cfc06104fb)) (q (w 0x19946e54fa18bb2 0x7cc0f080a49b97 0x20c25a81989f47 0x379c1394fa58862) (w 0xc343764fa78496 0x3eae2ef80a49f53 0x379a7d6c07b13d9 0x13bc5d84de78496)))) (q (q (q (w 0x3ebe4f98a8e9763 0x1c345954fb191ea 0x2cac5b888d69657 0x1c444d58b09024e) (w 0x3cac386814f112a 0x2cae0938b709613 0x1e1a795c0f5116d 0xdec69b8cb91a3a)) (q (w 0x29ba7d9c6ef0dea 0x3b547d9887b1eda 0x2cd421b88830cb6 0x2f2c35f865d1bb2) (w 0x2c2444687091112 0x222c415887f110a 0x53c38988790e22 0xd7c43e8b091eaa))) (q (q (w 0x53c388888b04b2 0x224c7a0887a9edb 0x53c7b68bea9f67 0x1c144d44f6d84b2) (w 0x3ede3848ef09f6b 0x56a7dcc7111f69 0x3ec02d8fbb83ce 0x359c7dfca8f1f7b)) (q (w 0x22d44c8886d0782 0x49c58487051f0a 0x2a3a7e0cf6d1f72 0x2f847c889290ede) (w 0x263c45a89e90ed6 0x2474479896310d6 0x3c40748217041e 0x3c7c29585df0652)))))))) (q (q (q (q (q (q (q (w 0x1c14093861b0dea 0x3f0438289b11612 0x3ede7db8fb91eda 0x2d327dcc705121d) (w 0x3edc7dc4b4d8b0e 0x1c144a04fb78e26 0x3a7dbcfb71f73 0x3f065ac81750b5e)) (q (w 0x3d1a7a9cfb71ea5 0x3d045b94fc38e0e 0x3f0e7db8fc29e83 0x3c5a7e2c5870be1) (w 0x3eea7e1cfb71f86 0x3efc4114fc781f6 0xf046fd8bf3180e 0x87c7dfc8ef124a))) (q (q (w 0xdec1c081271612 0x25727e4cb091e82 0x27a43b58f911f7e 0x83c4c4886312b6) (w 0x3c40748217043e 0x96458486f50652 0x3cf67e48f3d024e 0x3cf47dfc21f1215)) (q (w 0x3d4c7db8f6d0e26 0x3edc78b4f3d9f86 0x33be7db8cef1e7a 0x252279ec6ab1e89) (w 0x3ede3888f538e0a 0x3a8c2c985a318e5 0x302c020812713fa 0x174c3a486c50d92)))) (q (q (q (w 0x2c2438987551f6e 0x26a2364ccef1eda 0x243c5848b7f0e22 0x1c4c7b686c919de) (w 0x2dfe2d78b568d93 0x1c44605cfb51291 0x53c7d9887899df 0x3a8e1bd87131612)) (q (w 0x161c7b6c3270a0d 0x3ede0a98b589f67 0xf04537858717e6 0xc9c4cd89250a0e) (w 0x49c7a0821f178e 0x15741bd8b090de6 0x1b2475187050a62 0x1c143898fbf19de))) (q (q (w 0x3f0e25a80329e83 0x1fc07d800f16ae 0x359c547817500b6 0x21b41e08ba906ea) (w 0x3e144c888b5121e 0x2c243898ea31e82 0x9640a78bea9d47 0x2fcc7e088229e83)) (q (w 0x2ea45ff8375180e 0x3aa47c889250782 0x266c0748d1d12ba 0x2624431895b135a) (w 0xca4071821f178e 0x96437a8f410aba 0x2c247518cef0d92 0x1c4c3828fbf0e0a))))) (q (q (q (q (w 0x1c246a085729a3b 0x3d0667786c91612 0x3e442908bc11251 0x1dac75486bf1bb2) (w 0x83c4b1886b131e 0x1bd419480f101d2 0x33bc2ae899f1612 0x1b247518d1d1e82)) (q (w 0x1c4c4878d1d1362 0x96468e8f191a3a 0x1b244a08cf50d93 0x1b265848cef1eaa) (w 0x3e72677cb091eb2 0x21e268ec00f0032 0x2c243648713147e 0x49c7524ea3829e))) (q (q (w 0x1b2458483b719de 0x1c4c69f4cef9d46 0x2c22364ccef0d92 0x33c7164cef9be6) (w 0xf7471683de9d47 0xca40788f4181d2 0x1bbe1bd86ef0dea 0xf0443d87071112)) (q (w 0x22145848cef070a 0x53c446882b10fe 0x3d6451f887c9eb3 0x293a7accb09029e) (w 0x23327c8c06d0cce 0x1b2458487111566 0x1c1c37788ca9567 0x230441988cf117a)))) (q (q (q (w 0xe1436488bf118e 0x33be5848cef0782 0x33ba7cec22311d9 0x3d64559812716e2) (w 0x1b9251fcb09147e 0x2aec7588fa11d5a 0x1afc33287531baa 0x3eac3a64ab3907a)) (q (w 0x2ef455988ba99df 0x1b245848713147e 0x2ace0338f92947f 0x222c5848f911dfd) (w 0x1b24466824b029e 0x2a8c02a4ead8e22 0xedc7524eff88b2 0x28fc36488d49eb3))) (q (q (w 0x92c77b8b088d93 0x28fc48746c98d92 0x3ab2364c7130d92 0x3dec58486c91eaa) (w 0x3d7c364cb090d92 0x1c3c36488d31dc2 0x3fc5208826947f 0x11140368a2102be)) (q (w 0xd54093855d1c16 0x57c0368f229613 0x1bd458f8355024e 0xd54537892706f6) (w 0x28fc49f8af3024e 0x53c4488713121a 0x2c7e364870f1ee6 0x1bbc3a983850a45)))))) (q (q (q (q (q (w 0x2c244ce8b1f1376 0x28fc1aa8a6f124e 0x257c4338af3127e 0x53c4488127131a) (w 0x3dcc3878713121a 0x49c5798f590d92 0x1c4c486814f1122 0x148e3648f730e1e)) (q (w 0x3dcc3898c0d1219 0x26bc579814f1122 0x53e364870f0a46 0x148e095899501c1) (w 0x4ac0708aa71cdd 0x1b260f38a348257 0x2640c946ef82aa 0x2bce7548e96947f))) (q (q (w 0xdec584c38d06d1 0xd3a58fc7250626 0x10ba606c251077a 0x3a5e0cc80330b5e) (w 0x292756c05b00ee 0x3ab27accc0d151a 0xdc451f4ead83ce 0x93c1058d971aaa)) (q (w 0x3dee0748e2c9ebf 0x20c27c8c11f1511 0x20a27d5c0f501f6 0xaba7dfc0f501f6) (w 0x6640c88175178a 0x37ec7c888a300fe 0x3d407d88a29f83 0x3f2e0a486c89f93)))) (q (q (q (w 0x37ec7e482db1f81 0x3a40788e2c9f83 0x3e4a7e7cb431f9b 0x190a7e8ce650296) (w 0x9a7e9c24b0cca 0xca2013c0950376 0x1c941c6801d1e82 0x230441988bd102a)) (q (w 0x16c4514f41918e 0xf341df8f91014a 0x564128824f004e 0x39647e5834b0692) (w 0x9e280856d024e 0x662128c1cd0be1 0xf72040c5af0102 0x218c4c4895b1c5a))) (q (q (w 0x87c392838d1192 0x38b61948ceb01d2 0x38b6716831319d5 0x3d0645e83131e81) (w 0x6442c08fc30b61 0x3d6403b8fc38332 0x15b4093886d1146 0x23527eac5011f22)) (q (w 0xe1452d83dd1a1a 0x49c7ea8dfb1b2e 0x25b2686c5010ada 0x3d627eac9171f02) (w 0x1c1428080091d5a 0x3f6610f88149faf 0x3c147eb8fdb9046 0x10242974fd78e0a))))) (q (q (q (q (w 0x2dc0c88aa702e2 0x39640ac8f5900b6 0x49c7af81271fae 0x12642f1852e9ebf) (w 0x3ec7118e590812 0x2a347af815301ea 0x14042b681270dde 0x18ec31c86e29ebf)) (q (w 0x6ec279852f069e 0x1cbc3968095154e 0x6644f681910b5e 0x3d0231cca6500fe) (w 0x1c1400e86391c5a 0x33aa31cc7051fb6 0x38b2396cf3106f6 0x1c945844ceb843a))) (q (q (w 0x1cb467588bd0626 0x1bbc31c80e102ca 0x1c14280856d024e 0x1c947e746399ebe) (w 0x230441988bd0626 0x33ac1ee83df118e 0x365c1c28b098e5a 0x14042b681270c72)) (q (w 0x3f5231ccf5f0e0a 0x54c07a80fb1c46 0x49c7af863901c6 0x343231cc5010ada) (w 0x49c377802702ae 0x9e31c85010ada 0x34360a98e231f91 0x83c6cbcee50f0d)))) (q (q (q (w 0x38b60ea85eb043a 0x232464d8b430e82 0x24a46938725071a 0x3e1446a886b131e) (w 0x14c431c8d0d004e 0x9e280856d024e 0x3c5231ccf291371 0x85c46d4027804e)) (q (w 0x20dc2f58d969a1b 0x327c3a081d5041e 0x23241be8c9b1686 0x349c6868725071a) (w 0xa6c1ee437d843a 0xc4c392838d06ce 0xa6e1be88bd1172 0x3dea1bec21711e9))) (q (q (w 0x34365a183dd043a 0xc4c392838d1192 0x16bc733894a9b2f 0x28744748b570b36) (w 0x3d7e3498c5a9e53 0x30347bdc7071e51 0x5365468153029a 0x3dee6068a8d1ef5)) (q (w 0x3dec7e7c0fd1f55 0x1c1c2b64f7b9c46 0x5347bd81271fb7 0x3dee38388ca829b) (w 0x9c7bd82170299 0x3f763838f7e829b 0xda41ee821d1d45 0x1c941c688c91686))))))) (q (q (q (q (q (q (w 0x253c42b891f0626 0x3f743838fdf92fa 0x23327eec14d004e 0x22f42ae8fe198f2) (w 0x9c7ee8fe39196 0x1c1c4d0414d829a 0x536013814d1fbb 0x3f964758c7911b5)) (q (w 0xdf47ef855d042e 0xdf47f188d686fb 0x3f44368b5886fb 0x3f9e10b88f29fc7) (w 0x3fa64cf850d1fc6 0x23527f5c2c10fa5 0x3fa60a680271fd2 0x296c1eb8fc51fc5))) (q (q (w 0x3f7e7ef88ca9fdb 0x3fbe4d48c791251 0x26827f8cfdf0aba 0x3e147f888d71e4e) (w 0x9e013814d1fd2 0x87c0a6c7051161 0x22aa7f4c8971e4f 0x9c7f44ff18e0e)) (q (w 0x229c6cb889c9fe7 0x22dc44b88a1105e 0x31e444e4d9796e6 0x3fcc45a4ff5915a) (w 0x1c843f54027804e 0x367c5398c8d1996 0x3fce27a81cd07ae 0x19dc1cb8d8b0e05)))) (q (q (q (w 0x1ff43908d4b14e6 0x3fde2f884a50b12 0x1f943ef87991fe6 0x33e428c843d0fba) (w 0x23942df8ff989ea 0x3fee1c088eb11be 0x1c8c21e84a31abd 0x39445d585ef0e42)) (q (w 0x26926afc5bf14e6 0x357c7a94ffd8e0a 0xf5c29884490c4e 0x10f428c89489ea7) (w 0x1be439087fd0fba 0x16242f587050e82 0x11243138f530b16 0x216a4a4c3d70a62))) (q (q (w 0x3d4e01c803d16ee 0x3ffe2008e5112a5 0x25242638e511301 0x252629883d71ffe) (w 0x2a3c00880091051 0x400e6fd89f32003 0x129439087231a69 0x400c2df8a730e86)) (q (w 0x10c7db500587c2 0x41c2c3834f0692 0x400c2df8cf90be2 0x40127dbc5630a62) (w 0x25247db83851ffe 0x189c22485631ff6 0x2526099832b0a62 0x245448d8bbb1ff1))))) (q (q (q (q (w 0xcac09989491242 0x14c42b184490c4e 0x27cc50e494986f6 0x2a34802ca851ff3) (w 0x15a44a4891f11d2 0x29ca4a4c38106f6 0xe142c487fd0e42 0x3fcc7db85f1094a)) (q (w 0x1f743f287df0f32 0x13d467c8519087a 0x22f446688b90b7e 0x252446388c11196) (w 0x1124313832b0266 0xdec29885690ac6 0x3ec449549498702 0xdec1c0894910e2))) (q (q (w 0x131c6344949804e 0x3ec62df8d8e98d3 0x31a47d890031ea1 0x3d4c22481cd03aa) (w 0x3ec47a850079a4e 0xe141cb8c691f6e 0x401c1f183df05d2 0x158c7a984490c4e)) (q (w 0x2d0a7dbc5311a4e 0x248455bc777156e 0x31a47d8898112a6 0x401e7a981cd03aa) (w 0xe5c4908c691f61 0xf8c1ef88c905d2 0x189c6938fb7200e 0x14c42b18f530892)))) (q (q (q (w 0x45c06a83289f6f 0xe5c6b740d59b3e 0x10f452580d49adf 0x292e2df8fb119f2) (w 0xcac0998fb7119a 0x35bc2b184490c4e 0x40144744fb78a62 0x232c7ef8a8d042e)) (q (w 0x3eba7dbc5691f6e 0x32e455b500590e2 0x85c47a90051256 0x259c43781cd03aa) (w 0x300a55bc9a11326 0x2a3c4958b430716 0xb8417188f513e6 0x2adc1f183df05d2))) (q (q (w 0x264c43888d71342 0x25247db886f12ce 0x3f121c5c0270ad2 0x1bbc3cc81991fe6) (w 0x41c3f287df00fe 0x3e4467c843d1146 0x26a47e485bf1f62 0x296c6fd8963131e)) (q (w 0x4cc4df8f85133e 0x252631385310656 0x35bc4cf8a4b1351 0x4cc1c58949137e) (w 0x158c22486270656 0x9e29880270ad2 0x9c1c5cfe91169 0x12942c487fc804f)))))) (q (q (q (q (q (w 0xc9c65749498be2 0x7643d287ef0b8e 0x44004801a8b8f 0x1da41938cca8fdf) (w 0x1e9437c87210e46 0x171e2e381d90e82 0x83c66580d913b9 0x1c843918327043a)) (q (w 0x6746518a9d0df2 0xf5c2e381a10336 0x217c4ab89850266 0x37ec3f78f59014e) (w 0x248c457838111da 0x2dfc7b140d986f6 0x2ea41a4817502a6 0x1a8c15745c786ea))) (q (q (w 0xe141f082db1497 0x3d6403d80d90b8e 0x233c2b68511024e 0x1fbc4d885010a62) (w 0x248c1c088ed1bf6 0x1fbc7d788af06f6 0x22bc49188ed1bf6 0x3664d9837b0702)) (q (w 0x1ad40748ea91035 0x1d0c54e87210652 0x349c1cb81a11946 0x10fc3f187b68fdf) (w 0x71412f845b047e 0x2f6c17480510162 0x71632d8d270fde 0x3f0443085c7151d)))) (q (q (q (w 0x23b41c289230dde 0xf8c58e83df1192 0x49c2b18973038a 0x261419581330a22) (w 0x14c4467885f12ae 0x85c47641c58a02 0xe344918861151e 0x2f6c05382e907ba)) (q (w 0x261431381330fde 0x8fe693885f12ae 0x31a43ca80d516ed 0xf7c174839718fa) (w 0x268c224823f07c6 0xcac09981c50ada 0x140442f89850c4e 0x22bc29888cf1a4e))) (q (q (w 0x26c206cc9b301b2 0x2bc5ed41c58e0e 0x7144cc423f87ba 0x24f2013c02701b2) (w 0x1c1449e40d99f72 0x9e0138f3a8b8f 0x20842c784890d69 0x83c07947e39012)) (q (w 0x1c0427e8329043a 0xd2c72c8fd08fdf 0x3f4a404c3550496 0x2bdc1ee4ab78886) (w 0x1b4333827305b6 0x3e5a601c3550496 0x2bdc5394f918046 0x2e4c1a54f978496))))) (q (q (q (q (w 0x2aea7dbcf970df2 0x9a7e0ce591cca 0x92c7db40279012 0x3ede49c85bf1013) (w 0x1d0c7e2c5bf1351 0x3fce0838cf89fa3 0x12564d48495133d 0x22b4802c5bf19f1)) (q (w 0xb5c47050079156 0x402e1668254a013 0xf72806c34f06e6 0x642807c38105c6) (w 0x952808c9ed0376 0x40444f6834f013e 0x299414d837ca023 0x35bc579429b8a62))) (q (q (w 0x20c446480e91a4e 0x245c1fe87ff0faa 0xa6c03f8fd51f02 0x5540a9855d2022) (w 0x2bce2cd819286fb 0x2a342978aa70bc6 0x1114095815506fa 0xdf60a980270ac6)) (q (w 0xaba808d00f1131 0x365c455501397c2 0xdf61be8f269b2f 0x40561a7820906e5) (w 0x14bc5538d55147d 0xcf62229015067a 0x27326aac6d70d09 0x1d0c39e838d0df2)))) (q (q (q (w 0x1cbc14486850d5a 0x2a9c0c98a3f0b0e 0xa6c382852f0b72 0x158c222855d067a) (w 0x5540a98531004e 0x39841bc429b86fa 0xe148088287139b 0xdf414d8d97202a)) (q (w 0x9c2b184450aba 0x1dc73081908537 0x2a3480683bd014a 0x3d021bec009088a) (w 0x55440a837d1e62 0x54c01384450256 0xa6c4658563112e 0x1c145844a3f8aba))) (q (q (w 0x28fc19e88bd071a 0x157414d88cb112e 0x5540a980270ac6 0x158c22289cc8537) (w 0xcf473183cc867b 0xb4c7498563088a 0xa6c1a580270692 0x161c7b683dc8537)) (q (w 0x1dc5ef819905b6 0x204c27a8009014a 0x1de80788eb11d2 0x367c0ea879518f9) (w 0x16fc6148cf90be2 0x313219ecd13072e 0x1da040c8130102 0x40347828385077a)))))))))) (q (q (q (q (q (w 0x9c546829b0ada 0x1de0aa81530a62 0x440b88b9b0149 0x27364f980a4879b) (w 0x1a144e68b19093d 0xde40ba8a850d46 0x127c54d49cd951a 0x64c0c8859b0b5e)) (q (w 0x1ab44e683710516 0xe1480185bf0e86 0x54c0aa8077201a 0x1de013829b0ada) (w 0x348a4e6d00f11d5 0xba463d4a3f807e 0x2e6e1f084a50be6 0x3d407d900f1025))) (q (q (w 0xd14166837298f7 0x71c5cd4d23877a 0x5643908723098e 0x31ec2df8a731ca2) (w 0x1acc5064c7b939a 0x3d407d8ccb104e 0x7340ea815901c6 0xf42638b9b038e)) (q (w 0x1d0c37c87210e46 0x16fc5398e511ff2 0xe147ff8c7b2006 0x348c12a8a3f068a) (w 0x1124013853100ee 0x1de546829b0ada 0xf7c35981d50f15 0x1e547838d6f0e86)))) (q (q (q (w 0xe046b780d50f2e 0x44004881498f7 0x31ec45c89f3151e 0x233427a85bf0a36) (w 0x234c46388331196 0x14c4195813300ee 0x1de14d856d004e 0x1e2c66587971b3d)) (q (w 0x1acc7fd4d979b12 0x7340ea8d971a4e 0x131c3a18cf91736 0x16fc27a87210e46) (w 0x3ffc4e68a731ca2 0x146a730cd031ea6 0x22e42df84f518f6 0x231c41988cb119a))) (q (q (w 0x40541c28e6111a6 0xcac09980771bf6 0x15b422480270a62 0x31ec67c40778536) (w 0x2eec490883f123e 0x398666d89271236 0x2d0c3a08e491c59 0x24843928c9b1192)) (q (w 0x216c4c08997134e 0x7340ea8d969c5b 0x1acc67c8b9b1d27 0x247c37c87210e46) (w 0x1d0c493891b107e 0x38b42df8c7914e6 0x19cc0394f319ffe 0x32c0b98017022e))))) (q (q (q (q (w 0x64c03f8083122e 0x4cc0a981550332 0x1ce2c389151236 0x311c3988d55054d) (w 0x20c420816f1c2a 0x2d5c0c9824d0412 0xd240a980730332 0xcf42c386ef069e)) (q (w 0x248441f891f19f2 0xe141c683971776 0x4cc7308fe51e62 0x112401385310656) (w 0x3f8445e40738ada 0xa6c03b8073107f 0xb8421c87e880e7 0x131c1f084a51736))) (q (q (w 0x1ce383807280ef 0x1c8c3598e9300ed 0x16fc53987430e42 0xa6e263840109ea) (w 0xa6c1c28bff2019 0x21062df8cf90656 0x311e01c803d0a3d 0x22cc6aac4391149)) (q (w 0x39862808ff09c2b 0x4032039c0730715 0x32d446b4e93a02a 0x3a22039c0731e83) (w 0xe147494f6d8b5e 0x26cc66d900f1246 0xdf400d4cdb919e 0x9541a581531e0a)))) (q (q (w 0x1bbc2b18a851bf6 0xe3405783dc86fb 0x232465c8d3717b6 0x3c16392831306f6) (w 0xdf61be8cdb11d9 0x15b266dc0a917b5 0x2a3c3838fe193e6 0x248c1be821711da)) (w 0x217c4c281331e0a 0x22bc4d988cf10c2 0x39c02700e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(19,628943363688174656190011351158),(20,7969822190145161576581),(21,1026937276964839561),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(55,756688309946753156),(56,900803498022609028),(57,345768926170837252073484820574486563569729),(58,900812294652502148),(59,10140349680523839737973929577654507862107072307232),(64,42041581990339065887597072992567443500),(72,14942214005766452543494),(76,1139539363417579677),(80,828762947891437715),(81,5571448186699267104838),(82,95668115996806),(106,10256659950648980340759),(108,12885721152),(121,207993875130454222513822023684),(132,8117522257818525302825),(135,819750801170038951),(139,10256632915856673923090),(140,10256777031044749778962),(141,10256777044239291965458),(142,64382199801014222205427859),(149,76775054655256758290907283),(151,819742003801809042),(152,963857191877664914),(163,55617081717386495095152791),(166,16979820644),(167,119),(226,15034130528),(235,193137990638882247014325813254),(285,10846928735012546469922),(286,10847144907794660253730),(287,15952318138319020976258687670019096582),(296,3579091739248066830367),(297,819750800968704162),(298,1035923583082487970),(299,1035927981531652258),(318,7231902885951610880133),(319,2150098839976533167854894152990724),(327,129205569806511),(333,95042091964300885019782366271679062774464026324951046),(337,3837386664484639416328),(342,8449590665596907053196),(357,9408978994412817670278),(362,69823915659915026832359586),(391,4538430527368699109414),(397,14499438109751106387972),(400,4501537032622934810643),(409,34088551759894),(413,1026937273474383893),(414,172879561151485218824493981046802707841030),(422,7010591510957521100953),(453,1376412),(486,463042169349179571497212215443),(510,89070240825411),(515,887298196832829572),(516,109412279795844),(522,2150185509078721673959301611405318),(526,11953940561512800755716),(535,1026937276964864197),(536,954875284611965060),(537,1026932878649892996),(538,1026937276964839556),(541,179226167279687),(542,179227241021511),(543,179227241136199),(545,14362935495),(546,15436677319),(547,15436792007),(562,1049460773398061206),(563,999917328266346633),(581,14942340130748496445506),(582,8117346603139205374085),(583,923326993851793540),(586,623986465153172550493227646998),(587,8117346601489736564869),(588,986377388634980484),(589,1058434982672908420),(591,128657491853447),(594,436900846807654432),(609,1582191371074101869988042638409732),(614,15089733908563195240454),(615,26599061575950111810437140),(616,1153060608667295901),(617,12064467880474358890500),(622,1513254010118275088),(633,1008921229187940496),(639,14647120165776485146642),(650,292185285143130405016711774231),(657,76775054659769703767113875),(674,963886881912397913),(715,121510733455444),(724,15705284821),(730,9298154425228448768153),(731,9445602261633785397393),(739,139101106634816),(740,12913288357932669026334),(741,12913288357382577635358),(752,1008928926708973726),(753,1144037465621479582),(754,1144037465621446814),(777,2048768509300306193827614299308036),(780,14499618279578013556770),(796,17046683748),(802,1044962114592628775),(806,486445391383535689),(815,112711553065117),(838,269902968788186869195566759980),(843,1067479020399337635),(858,1648378493627318318),(859,1648386740300103726),(867,1153061708111528111),(868,6789226066378147176598),(869,1144045712696983726),(887,8006711175242977583254),(888,54429986775078),(917,14499708363115835637818),(918,1026922980896677949),(929,69826371108926),(930,396363501016678420),(947,247607956756593337525648539652),(948,14352044320389790793794),(949,14499438098204019703812),(950,1153061707239194696),(951,1062946280693801105),(952,9445746397716004733073),(953,14794586003383372529668),(954,14794766178158820032578),(955,14610172612439680614406),(956,15089733908562725355524),(957,15089787958356128956422),(960,3285257),(961,3350793),(962,14351918195407746891782),(963,14462598659850004201478),(964,36541956653704932515147708198584287634233619791890),(965,14794640053176776130566),(966,15052948535398095282194),(967,1049448671051579432),(968,797232802361991302),(970,3252503),(972,3350807),(973,3186971),(974,3219739),(977,3350811),(979,14610253670086147768336),(981,968378385838825619),(982,3252517),(985,3252519),(986,3285287),(988,3350823),(989,2251510887994791519974630409420804),(992,2498849),(994,3350833),(997,11695532999000167858180),(998,3350845),(1001,2555776747748960717202868393869318),(1002,89070240825351),(1004,3219781),(1005,3252549),(1007,3252551),(1008,3285319),(1009,123314529237294834260738094),(1011,46733271121945),(1012,33551602663466231138893870),(1013,14610298737421724516418),(1014,855785096552456355),(1015,215426957340324861844408958982),(1016,15053020595190753755202),(1018,1765455589251022864),(1021,3219805),(1022,14499618272979467206722),(1023,89070240825423),(1025,855785096551391255),(1028,38385190794793653917787806666421108823),(1029,900808995714924616),(1033,774708206148550700),(1034,756693807639068712),(1038,1144003375592931454),(1041,1026909785281298532),(1042,89070912028804),(1043,1035916984536039526),(1044,963859390498111574),(1048,954852191243370580),(1055,64684394294852643696681000),(1056,94625903712081691128632213458146217935646253339800219688317943814),(1059,864780198695960640),(1061,126456052408487),(1062,436884902144081945),(1064,1842007436060737580),(1066,292766965087789104),(1068,819744202422255670),(1088,729666712316706840),(1091,3726638666391285735449),(1105,138549337931908),(1108,128657491853468),(1121,423386199433338905),(1124,69823350923296),(1136,1071983719269867686),(1139,138554170384468),(1150,12550676639),(1153,1135036311263821868),(1163,837758600931737658),(1166,130307496640556),(1175,9408708775135029731462),(1178,7342272564081059201032),(1187,756693258285949060),(1188,7971249446843354487133664939884576),(1189,1053962173800874068),(1190,65894279507321682803384404),(1192,120409074008211),(1194,64875347238934),(1196,15302098985),(1198,15302197404),(1200,11602029752402043787644045980056605914803732529156),(1202,4501537037571811065906),(1204,62870636635070970534658181),(1206,4027015188),(1215,1013431976647418013),(1217,77378373731815267258130592),(1219,5213111640692832034953682929107078),(1221,436895897461399574),(1224,138551351410749),(1226,9371954914522668687510),(1248,123159665344601),(1249,123159665246297),(1250,3468384250457521315862),(1251,3579064714899979952159),(1252,8560118005452541993105),(1253,4058752127206357917737),(1254,7895981129966958395433),(1255,8523224525002375504008),(1256,140754602672303),(1257,1013405584475791494),(1258,140202833854654),(1259,193133457167108237248782532614),(1260,9445602257235738886297),(1261,97311141642300),(1262,2150158270771006118228631549427716),(1263,144296506903552030783294527340900364894212),(1264,680108419080183858),(1265,4026982420),(1266,463904850171019305),(1267,222849155601905810708910620676),(1268,14647012050793696116740),(1269,1148527868960636979),(1270,56220954281838906400981132),(1271,1153027620231028896),(1272,140200283398314),(1273,905318643394617489),(1274,4058752127205888016406),(1275,104466155298973),(1276,193140408490553001469529890820),(1277,126457260343401),(1278,1013405584475758726),(1279,77380071066480321991770272),(1280,117661167190105),(1281,1153049063325016209),(1282,35667370430758769427669033),(1283,4685909894469522219040),(1284,100065961246871),(1285,1071983720276500646),(1286,2150158270771006118235229424582662),(1287,4686022498754260066359),(1288,1004422574141300882),(1289,9445804950007913652393),(1290,9445804952208547520681),(1291,68009493813736415738118280),(1292,1157564200911634496),(1293,9445746396616225005728),(1294,954858789118541908),(1295,8560302678878136615048),(1296,64382716314343088936083592),(1297,8449514106052442112136),(1298,97318120980524),(1299,27204003916432668312657938),(1300,1040449724912951465),(1301,391859901389021204),(1302,47834460618772),(1303,1153061707239137467),(1304,869292046204256390),(1305,869295345141883030),(1306,828762947555868816),(1307,105015240040582),(1308,7010591510957722460310),(1309,869299743993495686),(1310,574469467638996418572978274436),(1311,905319193217540233),(1312,828762948092846230),(1313,8560081979954259320968),(1314,1153027619828400287),(1315,9335065917327674777753),(1316,1040450275608436886),(1317,139100033491084),(1318,9408979015304679530630),(1319,8560329682331811127432),(1320,1148519072331456662),(1321,9445872504002324045993),(1322,842261651340263558),(1323,12550619199),(1324,1031425481348817032),(1325,138550008356925),(1326,7010586999660439797894),(1327,1148524020670529670),(1328,77078355922229800811495558),(1329,905324691983769736),(1330,102266124640317),(1331,9445746396615218036889),(1332,9445872500153563455641),(1333,6899911046515867852950),(1334,140200283332778),(1335,1148520721666203798),(1336,842273747243393181),(1337,572024229395619902),(1338,842274297670262934),(1339,68010047053911997807755400),(1340,9371810715761507786807),(1341,1153061707440644286),(1342,1148557008301646014),(1343,869299194036560032),(1344,1148522920890466438),(1345,8597088067438211022912),(1346,102816619552941),(1347,986394433817075871),(1348,842259452048605331),(1349,1040453574143320214),(1350,102816619421853),(1351,6899906537417474179206),(1352,68009493651589786521206920),(1353,6789190044179003392136),(1354,69822948237334),(1355,9445881511201578803369),(1356,1157564206682996820),(1357,6899906537417474154630),(1358,69825297104947),(1359,4685752250888431747114),(1360,454910296508039193),(1361,3837319124235667931153),(1362,4353854988144777797654),(1363,139653010940059),(1364,499958389490360388),(1365,35738288791561),(1366,1787965339372404740),(1367,1724168240717330734747493656076294),(1368,140210792108072183817423701499176711929860),(1369,571983915489817486131840819334),(1370,106114751643782),(1371,1040449175090028713),(1372,8560248627436069265541),(1373,97318121750662),(1374,88515048620092),(1375,8523265057397478129798),(1376,1013430327178879174),(1377,129208187412678),(1378,9445872507302671352016),(1379,1148557008972873936),(1380,9445602264932320223377),(1381,995382389537726610),(1382,106115422937242),(1383,64874877435911),(1384,8523427187535362990246),(1385,56523702268096275570393232),(1386,968375087236694169),(1387,1139539910891774092),(1388,58034416793731346417614912),(1389,328785314464317460),(1390,119859250946199),(1391,141304223744096),(1392,128655344099495),(1393,531457195314110505),(1394,1062962223813861533),(1395,9445795929614049476777),(1396,9445795942808658911401),(1397,869299194036486193),(1398,396363501956268057),(1399,8117490725474308169876),(1400,968378385771602073),(1401,9335038877586894831764),(1402,3136275277845557878804),(1403,101167352037439),(1404,968378385838825625),(1405,3726656682439263985684),(1406,3726638667490998689812),(1407,3726679202636424093716),(1408,3579051192003785310228),(1409,29319956425911907836411924),(1410,972895730301067417),(1411,6789181034780523896965),(1412,564556879163423504861728612414),(1413,968375087236694163),(1414,463906499706937385),(1415,101167351906367),(1416,414379000178352148),(1417,1040435979876753577),(1418,4353724367810517680166),(1419,1139523417479159965),(1420,1062962223612510365),(1421,1004422576154566802),(1422,292766964148150304),(1423,69823350923290),(1424,4353927054535982620742),(1425,1144031413609341054),(1426,869292046472691846),(1427,4353895527688249614374),(1428,391847256133091353),(1429,1040449723704877209),(1430,118210788769887),(1431,414379549934452756),(1432,1582191373794443236556237485244420),(1433,553993337607725076),(1434,1071984270166909129),(1435,255045572327589054522597621764),(1436,455615133428830127679196045332),(1437,46731391868936),(1438,31435650374687562276151304),(1439,855784545856962697),(1440,64874877337622),(1441,4362559508),(1442,57430728615622985426214920),(1443,9445602264933327020201),(1444,140203303690438),(1445,3246874668697624141832),(1446,995403825450491986),(1447,87045795246994351309627408),(1448,4353710854812276760623),(1449,860279345967980594),(1450,14351864145614343290884),(1451,8117346601489669456017),(1452,544750141319921844904694808710),(1453,4353868500592994476102),(1454,140203236335782),(1455,905324691513983121),(1456,15503581353),(1457,1040434329870999715),(1458,842269898952695948),(1459,131403183644834),(1460,65289926931165901346029591),(1461,5756068748724181573692),(1462,9445602264933326987424),(1463,9445602264933259878560),(1464,1040432130579177622),(1465,102265050898493),(1466,1135036313747824852),(1467,4353827965997123420182),(1468,633895425966095133300089233584),(1469,62870636635070971071570060),(1470,65289927187904618030112904),(1471,76472122034904573683073169),(1472,1148522920622030982),(1473,292183169190877664491053064261),(1474,116561655046169),(1475,986394433817075869),(1476,1148547113099509926),(1477,15302197293),(1478,8560262142083443769413),(1479,869299743725060230),(1480,1035933479626268736),(1481,5571448186699267104850),(1482,995415928669397190),(1483,1076430138118160446),(1484,1076465322825826422),(1485,1182071540700742935863330639093768475816304672),(1486,855785096552505513),(1487,65289927187904618030112916),(1488,4381456084685895986383111464607794),(1489,12550750271),(1490,1062944631225032837),(1491,860274950338150547),(1492,129205368479917),(1493,50583374045252),(1494,9445881512850846253229),(1495,1153027620231053345),(1496,9445881510651353235601),(1497,1013420427010170904),(1498,9445881489759692783776),(1499,1153027619291398207),(1500,64875347238950),(1501,9371954913421210411066),(1502,14362787959),(1503,121510733267131),(1504,1148548761762881719),(1505,56629010030633),(1506,9298226489421435977940),(1507,15302230057),(1508,1044931881915711527),(1509,123155503587413),(1510,96768634224749),(1511,292185285143130409415026720791),(1512,7969822190145161560087),(1513,1143997876692230165),(1514,9445795925764081000559),(1515,127558718357677),(1516,127558851878951),(1517,237708063293524588112805756934),(1518,7969885235041178214486),(1519,7416383839136856023180),(1520,97318390186118),(1521,77378373718300619548393624),(1522,46733271162905),(1523,1153052361323290800),(1524,125354526449688),(1525,125355601100824),(1526,104465954168967),(1527,8191327264457341984921),(1528,9445881513400602067119),(1529,12752183431),(1530,995408229403304106),(1531,64986884076261718455615622),(1532,68010268698602296885641361),(1533,1004372544080232510),(1534,1825627334083859390163212736544774),(1535,104466155413667),(1536,104466155430061),(1537,69822882498114116888567868),(1538,58337570702943275355152518),(1539,104466155282579),(1540,9445746397716005183689),(1541,14362001449),(1542,1040434330542137494),(1543,633893310382813286000055492757),(1544,140203706007647),(1545,129204428841123),(1546,382836206641291283),(1547,1013416031782543520),(1548,4353823444802960932889),(1549,14647012065088890896390),(1550,1744450644276205706123557501714436),(1551,10293634499191645536262),(1552,35666780062882019718651929),(1553,4353927054535982620710),(1554,1062976521021980841),(1555,109961364119641),(1556,50583374045204),(1557,8302025745498272915603),(1558,8043699254927503499411),(1559,77378373727311667429376134),(1560,7121298991500185829529),(1561,869290396399935622),(1562,842273747243442339),(1563,9408902454662380519569),(1564,564568361302013868816759652356),(1565,792728653582803089),(1566,69822948237350),(1567,3394597273063909392389),(1568,1582191373794258791633498526580740),(1569,77380660686673759569330201),(1570,1044936279962468497),(1571,531476438982516743),(1572,46733203972121),(1573,3320801259330159706135),(1574,1053962173263740972),(1575,274854729019061305799199555590),(1576,8117522257819062239384),(1577,1270067323734286354),(1578,1053962173263904832),(1579,414379549934125075),(1580,1139541013557887076),(1581,1139541013557887020),(1582,1044941228704391337),(1583,119792354467904463218360025467838519214084),(1584,3579064689608527872017),(1585,2576170582233382696727547050328070),(1586,140754468700333),(1587,4353895527687310065702),(1588,30830265051100522454581254),(1589,123314344747336099095494722),(1590,17614238568164229386743440200291106820),(1591,572010484828979259),(1592,1035932928931324066),(1593,1053962173263822902),(1594,1008892082800304153),(1595,680091923922452488),(1596,572010484829003835),(1597,172880558173908958089307422139775419867142),(1598,119688341966159519812812806),(1599,688333048816540436867087261714),(1600,574473998380521677947751030866),(1601,48380189507591),(1602,104465885880343),(1603,571993586896374400416123781254),(1604,9445602261084029558918),(1605,980472087565787576298069237766),(1606,436899197540278292),(1607,1153061708245745841),(1608,954852741401976978),(1609,1053962173263708200),(1610,4686022498754260115515),(1611,46733606739993),(1612,1135009366383534105),(1613,572022030372134943),(1614,999920078253678749),(1615,69827176611919),(1616,235228555994759613458237407236),(1617,572024230804463647),(1618,1115157053444316988857010559924295777032126468),(1619,1744450650320982405170890815881220),(1620,25692736069540179337207812),(1621,144294679174493007316924108101138809782288),(1622,688333048816540419273290604562),(1623,427891998285537300),(1624,3505277726508231893012),(1625,292768063391211537),(1626,139654956302377),(1627,141304223744064),(1628,292766965087723561),(1629,292766965087600671),(1630,292766965087592473),(1631,48384216424468),(1632,1182062011797446725844367808645153241495027716),(1633,65289410679056260041703569),(1634,10883876259756947587076),(1635,1947346557157528768147616300138502),(1636,17614218285756137261368010798925365268),(1637,396363501956341780),(1638,802215371812533100444062482436),(1639,53332220174368),(1640,396363501889232916),(1641,129208120172745),(1642,48380659310599),(1643,3579091738698311180320),(1644,819722210310119483),(1645,237708063293524588112805699590),(1646,468400752277372933),(1647,140754603065407),(1648,32040076422540174180368404),(1649,3246919713490326421521),(1650,2576059158259565047289965623508998),(1651,3246910701343672049684),(1652,100063477383175),(1653,564556877650655376230312280105),(1654,118479416146543790589607942),(1655,77380661263192244219936902),(1656,50583441154115),(1657,46733271195673),(1658,139101106339881),(1659,139104126533676),(1660,51682885672982),(1661,9445746397716005101728),(1662,139098422280216),(1663,140754468700365),(1664,138554170360012),(1665,116559775957033),(1666,1148524020201087126),(1667,531457195313979417),(1668,141304358993984),(1669,4095645585116200509448),(1670,11145031686499229551403426625787486587769833398278),(1671,19607695129203419520865495694713159684),(1672,14647012056842553671686),(1673,53332488683599),(1674,1044936279962468401),(1675,292766963879583761),(1676,38387896044061079367925786),(1677,4686022498755333808183),(1678,1053962173263577112),(1679,193138595101828083125529477126),(1680,4686022466316049661978),(1681,842274297670394006),(1682,1071983718397567139),(1683,571992890830872617),(1684,2109588495269298967992738181750792),(1685,1148544911861424294),(1686,140754603040990),(1687,292185285143085369019565654038),(1688,3136275277845490769940),(1689,38387748686308213397405766),(1690,33551602663466231138893873),(1691,4501298320950218342431),(1692,4501537032622934736915),(1693,436899747295649815),(1694,396363501016350739),(1695,12953501750),(1696,140203236450505),(1697,81919455436868),(1698,572010484828954679),(1699,4501537039771236974642),(1700,32644834507276465109377092),(1701,572024230268117079),(1702,633902373489015165746366111814),(1703,572024229194113079),(1704,3837386668332997222408),(1705,1148541614534877382),(1706,900805694293991495),(1707,1053968771273293926),(1708,572022031244574771),(1709,8560302678878136598664),(1710,534855080313171294920592531476),(1711,172880392020404536237792513048343057285182),(1712,69823350890518),(1713,138550948388987),(1714,128654404575399),(1715,9298014799894762725508),(1716,212947450041573385342862540804),(1717,2109625640120602663034315274764292),(1718,4381525416581650894388878852030596),(1719,572010483352567839),(1720,436884902009823263),(1721,38387490386846387553165344),(1722,250083837573128449810143166468),(1723,9445602261633785372817),(1724,436884902143983641),(1725,4685909894469522219088),(1726,35667370430758769427931209),(1727,3579091736497542848537),(1728,33249297426088779860983830),(1729,828755251309903921),(1730,828755251309191177),(1731,999917878962077719),(1732,2576170576490284032236265043787782),(1733,10256632927401948676119),(1734,4686004471159463534630),(1735,4353854988144777797702),(1736,1004356049123803168),(1737,7969961822626277163157),(1738,140203236311206),(1739,95043918740990111035729778863724153886535669910732806),(1740,1067461420562292834),(1741,4353931559784541732914),(1742,5152266894411342786261776615268502),(1743,10256632915856673923093),(1744,6161744005855139651654),(1745,6862981524623493185676),(1746,6862981524623493144709),(1747,8560118005452541960325),(1748,65289410742128095838478472),(1749,982961267783963183703075635204),(1750,9335106465118356217914),(1751,12961311746503479386745019325762027524),(1752,6789090952341407989793),(1753,436884902009741329),(1754,436884902009708561),(1755,144295842289536806560234485352461299482630),(1756,3914960668636651497293875316981847),(1757,4353724369460120707113),(1758,8560329690575329017911),(1759,69823350890534),(1760,35667112104275346490728470),(1761,1582191373794258791636246970105860),(1762,14462814860124271362078),(1763,35667112131297494144983062),(1764,12961311746503479792573388947372163076),(1765,9445804952208480247977),(1766,35667112131297494145056841),(1767,999920078253449373),(1768,292185285143112391168226803750),(1769,436900846807162889),(1770,140754603008159),(1771,140203706294487),(1772,140203236565190),(1773,9445602257235738861721),(1774,139100703981626),(1775,1040457421427155113),(1776,631420150498008126055739801686),(1777,125356808290349),(1778,139100704571450),(1779,69822587350213336656715910),(1780,129208187412646),(1781,17114341551),(1782,1369149815346544656),(1783,14647169694372840128516),(1784,9335097460119601258665),(1785,140204712976574),(1786,1040435979809530009),(1787,4353900032388126613551),(1788,980477830959744093445263982598),(1789,102815948365981),(1790,7969822189595405746312),(1791,8523220017553987543176),(1792,65288746528717261757423752),(1793,20936923117559486195339417478492135430),(1794,905320293467226151),(1795,1153061707843117231),(1796,140754468831325),(1797,968391031162069145),(1798,64382716314359581811826824),(1799,9445881489759491326086),(1800,32644834507274265884655636),(1801,999920078253367443),(1802,1035937875927687239),(1803,12819226787),(1804,8117553765421515694142),(1805,9335124485565656342697),(1806,38387453524891685003911241),(1807,35738289135648),(1808,8265105231901643972648),(1809,1040432681274597526),(1810,129208120033446),(1811,1153061707440677054),(1812,8117526769666905841817),(1813,117658147291287),(1814,2564877014765420715560318961898200188200665129),(1815,8560194574893215719569),(1816,8560194574893215719577),(1817,1144045712898310318),(1818,56524071293054690715107462),(1819,4686022498754461417503),(1820,7951019038277249810684646955024390),(1821,8449514110450958409861),(1822,9445602263284059660464),(1823,1153060608600146093),(1824,11252991316006586122306),(1825,1067478470241067140),(1826,1747441190741540880),(1827,8449545644995675234437),(1828,572024229798092847),(1829,14647012056841010069508),(1830,138550008324155),(1831,65288783381669163501232261),(1832,4685909892270431715390),(1833,8560194582591139094664),(1834,8560118007651766509701),(1835,1148519072331587753),(1836,12349530247),(1837,9445881514501187780822),(1838,5903665253400882323589),(1839,1153061708312830135),(1840,16980287644),(1841,968382784354902166),(1842,101167352037535),(1843,129208119943341),(1844,31435650374687562141933576),(1845,8117409651884117090444),(1846,3579082729848782200849),(1847,999917328065290387),(1848,1071984270166532259),(1849,77378373740823015798841478),(1850,1153060608667132061),(1851,842274297670394025),(1852,8117553783565471350924),(1853,8153915797474005032980),(1854,1040457421293019305),(1855,15906586797),(1856,869297544769233062),(1857,3726638666391285735444),(1858,8560194579841554915473),(1859,130857387212905),(1860,1144042962843959422),(1861,531460494117494806),(1862,129205167038618),(1863,7969822186296534376471),(1864,76775017658181971420299418),(1865,8486358060652213633174),(1866,8560302670631463493768),(1867,42041460281034625913086776372433584261),(1868,8032074386990134681119709544562694),(1869,5152276789468475225108085965226110),(1870,139102986444973),(1871,56628540153878),(1872,4685936917165052977193),(1873,91300099497732746570372565925034172453720278687596548),(1874,869299193969320086),(1875,138554371776730),(1876,1787965338701414406),(1877,9371972910221762240575),(1878,5132014194462234595018102726074501),(1879,1582191375305600560616868767989766),(1880,1153052362061488304),(1881,1062946280693801093),(1882,130307900031163),(1883,120409275457693),(1884,842269899086995596),(1885,13540261456164526620678),(1886,572024230804963375),(1887,100066832859181),(1888,140754468823260),(1889,8117553783565672751244),(1890,3984965149813551734804),(1891,486444290798067732),(1892,869297544165146778),(1893,414379549934166035),(1894,414379549934632985),(1895,109960961777736),(1896,66498447125092136012382340),(1897,38387195193896963911598121),(1898,31435650374687562276347921),(1899,9297843613623650861104),(1900,7099155351487940967603626408411166),(1901,125355869667372),(1902,15302230184),(1903,47832917008409),(1904,126459138850857),(1905,71334482607099957166186636),(1906,973048679419169814176044466180),(1907,8523251546599267180693),(1908,77380661303740036713791646),(1909,531454995149824019),(1910,1139541013557887021),(1911,139104127631578),(1912,15369666644),(1913,17614096554156082120668578286408024070),(1914,454910297112125465),(1915,140203236073638),(1916,4353679326865300561939),(1917,572013781484757033),(1918,463904850170945558),(1919,5354813653491273922465216791248900),(1920,999917329072046233),(1921,1012664271464551554390421651462),(1922,314465787076142182837384314886),(1923,8032148669135369084971806485749766),(1924,828762946816958503),(1925,106179065888238398801889620266577150656516),(1926,105007723020320),(1927,3246910701343672049672),(1928,1144053408405110880),(1929,1139532215987470420),(1930,17047027838),(1931,16913301545),(1932,16913301672),(1933,1148549307223376006),(1934,9445881501854051991686),(1935,14497276039),(1936,17047396478),(1937,8486475169636829028505),(1938,680096875751677977),(1939,16979820585),(1940,344404141082701892613715093762369957560364),(1941,1143998427992055934),(1942,9445872507302469804233),(1943,1139532216055365696),(1944,172125982760618610703320129010646981765898777856909336),(1945,70730204146716229030150216),(1946,8117540287063193190533),(1947,12885426217),(1948,16913178792),(1949,12886278208),(1950,76473302901278407562469462),(1951,139103254085673),(1952,139654956646526),(1953,139103254675552),(1954,1053962173935091798),(1955,125358553333801),(1956,15033761888),(1957,9445881513402145972425),(1958,125908443381844),(1959,14295826504),(1960,117659287601193),(1961,963835197349601287),(1962,140203236532439),(1963,8634058123378244501636),(1964,69822365989273455750676614),(1965,125357748199465),(1966,554663635604186041877978603668),(1967,139104127500332),(1968,1876124),(1969,1053965472738410592),(1970,6752269531134546804870),(1971,1148520721598955670),(1972,126454709936230),(1973,15436783718),(1974,76776124651994073097543806),(1975,140203236188329),(1976,8560118013149324796040),(1977,15436791927),(1978,1153027620231119017),(1979,105565599793213),(1980,9335106465118087782454),(1981,139099495890984),(1982,954865381221605437),(1983,954868686601748541),(1984,6862918458832794951741),(1985,138550947881021),(1986,138551351525437),(1987,1148557009174143198),(1988,76775423635187974798934142),(1989,1148518521636069520),(1990,9445804952208547651729),(1991,1153052362330144913),(1992,25389877335262174677999622),(1993,69822255308815611099938950),(1994,1053967671761666148),(1995,571983915489817469087329820759),(1996,6420192104062886551686),(1997,4381532844222661455497714086346886),(1998,123156845863008),(1999,7231902892548949221509),(2000,1153061708313092311),(2001,869290396399902854),(2002,524947030216778343764529938564),(2003,4706091014682797406519399298433158),(2004,9445795942808658911377),(2005,7822149156714415562836),(2006,460565986559529553624057397393),(2007,60755422342172533503238278),(2008,38387748641263419956830278),(2009,995343901865427005),(2010,15369683030),(2011,314456467778512647889927874333080394858560),(2012,15369502784),(2013,65287787225962336526409864),(2014,7969700589106730508421),(2015,7895936133009253769302),(2016,828762948629766310),(2017,5111721881336792902023310201651333),(2018,1135024762365157471),(2019,65287787225962336325009541),(2020,1134996177076560021),(2021,8006715690937501327513),(2022,11145031686499229551403426021287642759360887824390),(2023,729669461565677652),(2024,9298122853296242434110),(2025,127006882062505),(2026,6862918458832794951700),(2027,23112570648622300674919770482814882223938000289877),(2028,756693807639068773),(2029,1139533865591423176),(2030,139654956302420),(2031,524942797906291336064889528380),(2032,554662729721725778574519246993),(2033,623988278579065712301279781017),(2035,16912842793),(2036,16979919004),(2037,2555776747748960717199020103172102),(2038,2810183846665891626593665409634700729065660477),(2039,9298122885732976304193),(2040,16979820628),(2041,83019436843093),(2042,7896044218848809590849),(2043,161684783809664035323938947995463500309727292320747581157499142167),(2046,139102583029846),(2047,7895778474032584220734),(2048,529894860848497284354952790102),(2049,529899092236484930190328406102),(2050,572010484829167638),(2051,7896161312439121223702),(2052,8523359637389176021158),(2053,1035921933815046306),(2055,35738289020969),(2057,1062944630419587206),(2058,855786745819848854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c1bed00511d5 0x247a7f2c7071a06 0xe344908bbb19f2 0x15b42248faf1e62) (w 0x9c298832b0266 0x1040838fe50e0e 0x3dea798c073024e 0x3cc446685bf19f2)) (q (w 0x3cc60398127020e 0x29412682810415 0x27b403f807b103a 0x3ebe2d68fe093db) (w 0x27b45478dfb1d36 0x3cc446b821711ea 0x48c08f81270082 0x27b60398149028a))) (q (q (w 0x27b40838e61200d 0x27b445b8073024e 0x2a3c7d78b5693db 0x3c1410b892311da) (w 0x233c42f89850266 0x5144f689b3115e 0x1ce0398041024e 0x22fa4f6c1db0321)) (q (w 0x1c1c49b4e6199ea 0x1ce0398e609d37 0x3622798c797022d 0x1d0c0e684d70d66) (w 0x39b42f885ef0e82 0xe142c38cf1165a 0x2f148058b189f5f 0x3ebc0ba800f069e)))) (q (q (q (w 0x1fc0cc819116ea 0x1bbc7e4812b1146 0x11142ae81271bf6 0x263c2b189791376) (w 0x3f341ee4b198a62 0xe341898b431192 0x2c647c289290e4a 0x263c4b180271fce)) (q (w 0x26fc039886b00e6 0x1cc2ae899f00e6 0x161c7e48b589633 0xa6c479833d1bf6) (w 0x12542df8fb118f6 0x26a44c78fef10da 0x140419581331376 0x2d664df85311ea6))) (q (q (w 0x14625bac79301a9 0x100420189530b7e 0x28341eb84a4978b 0x1abc35983970fde) (w 0x39445ad85191daa 0x25e42df84391c3a 0x4cc7d7cbc51352 0x2d644cf85691376)) (q (w 0x25aa7e6c531004e 0x132c4c689811c3a 0x267c2b489fb1f9a 0x9c0398b1916b2) (w 0x216c2df8c4696b3 0x26fc58c853116b2 0x1e5406a4b1980e6 0x1cc58c88d496b3))))) (q (q (q (q (w 0x38761eb85f09633 0x2c660398b191169 0x2f6a7e6caa70325 0x3f861ee83df05d2) (w 0x26c27f2c0a7151d 0x75a58cc0731632 0x2c644a04ff98162 0x31c41a4407380e6)) (q (w 0x1a7c8094b198696 0x3fee2ae88aa98e3 0x5640338e630149 0xd241a58fcb05a6) (w 0x398e09383551cb2 0x249c64ac7251929 0x91c7868344a00f 0x71c0f381db014a))) (q (q (w 0xd54004806102b2 0x402c64a8916a017 0x15b42228e62a017 0xefc2f1500d8a02) (w 0x90c24c8fd50a5e 0x3ec72c83490696 0x404e071901181ea 0x49c2228355201a)) (q (w 0x2262806c5010ada 0x22c41c0864d179a 0x22cc45283df0e0a 0x71c51a8a370172) (w 0x4034412806102b2 0x9c222812b1cb2 0xd241a58243070a 0xd54280856d024e)))) (q (q (q (w 0x36c41ef4bcd80e6 0x1be45fd852e9b63 0xf7c2f58a9c97f7 0x10440a650178652) (w 0x11144528bfb0a12 0x49c2988349070a 0xd545e680e30ada 0x14040138073201a)) (q (w 0x88c4f98812979b 0xefc05287051046 0x38c07a80fb1faa 0xb4c72c8fcb02b2) (w 0xbaa7eac3490696 0x1c8439186b31c82 0x1d0c1f084a518f6 0x20bc453851b0e82))) (q (q (w 0x29c720c5bf1142 0x13d419581c7146a 0x394a806c349070a 0x294516840b0cde) (w 0x5640718ff5077e 0x3f5445688b3201a 0xd241a5824305a6 0x96429881331cb2)) (q (w 0x158c223806d06aa 0x2fb47b2834485a7 0x1cc01382d297db 0x2d7c05242d3979a) (w 0x3d9605983e09ca7 0x19bc7eacabb04e9 0xd5480cc06d201b 0x407680289a6a037)))))) (q (q (q (q (q (w 0x10480dc1232035 0xb4e0398bcd05a6 0x19c0ac8fc91169 0xefc72c80a50486) (w 0xd545358af10696 0x404445a4bcd824e 0x4046093835501c6 0x49c5e686ef1169)) (q (w 0x4ac80588b48ddf 0x11143778f852022 0x49c52082d3004e 0x1cc1aa85010ada) (w 0x2f3607d8e628ddf 0x15b40938b2d0ddd 0x1bbe2808027088a 0x29047e58fc902b1))) (q (q (w 0xefc7294b2d86aa 0x29ac729c2431472 0x3e660ed8f989f97 0x3fcc039806d1659) (w 0x158c45a89a90b7e 0x398a169c2d30dde 0xd542ae8a411f56 0x19c0f381588ddf)) (q (w 0x1cc3778fda965b 0x402e013844505a6 0x1d0437c8e411159 0x402c7fd8fda9c83) (w 0x3a8c1ee500b85a6 0xe3439283691192 0xca4011837b0626 0x2d7a751c31306f6)))) (q (q (q (w 0x28745968fab0486 0x22ac1aa8a6b14ea 0x15a44cb8c79123e 0xb4c039900b0ac6) (w 0x1c9428d8920a017 0x371c49050118df2 0x40443a0838d1232 0x254c7515011a00e)) (q (w 0x2eec26485bf10b6 0x40347ed5011a022 0x10409381230296 0x3f6e03983552016) (w 0x2fb2377c6ef1ff5 0x3fee1aa8b2d14ea 0x3fec1df886d0149 0xd5407e8b2d14d6))) (q (q (w 0x403621c8978a017 0x15b47f7900b1169 0x1cc01384450dde 0x267a377cfdb05a6) (w 0x403428f500b8ad2 0x49c7e289bb1352 0x3f6c80586ef020e 0xb4e16980270a62)) (q (w 0x292377c6af1a95 0x2cb45358ffb077e 0x2b627e2c35501fa 0x2945208b2d179a) (w 0x39645358af1077e 0x1c94489889f06aa 0x158c22280730e82 0x76c0524ad9804e))))) (q (q (q (q (w 0x402e59681591fb7 0x2b6280fc06101f6 0x2b660398355161e 0x162c4a487f50be5) (w 0x1c846cb8d3b033a 0x19bc53a8fd48feb 0x21141aa8c6f1226 0x3d4805494980da)) (q (w 0x91c422901f108e 0x25241c28a39068a 0x2b6449c856d00da 0xb4c03983550a02) (w 0xd141158dd09293 0x194421c8c6f070a 0x3f1449c89311226 0x252449b855d0ad2))) (q (q (w 0x24fc03983550a62 0x25261698845004e 0x1bf43a08f090c61 0x227a53ac5190df2) (w 0x24e24a4c2d31292 0x371c4984ad999f2 0x24e456c89370ad2 0x14c44a48107024e)) (q (w 0x25261698027127e 0x49c2b184450a5d 0x25242dc85bf1272 0x22ba169c02705a6) (w 0x3d400d49499cc6 0x25244578bcd15b3 0xd542b18a41088a 0xd9c1018f909293)))) (q (q (q (w 0xc4c1bd83691686 0x3f144918725071a 0x218442f89570266 0x1ec411d4bcd8a02) (w 0x36841a24c6f8ed6 0x22ba6d0c3850e76 0x3f6a5e6c56d179a 0x29ac4578dc7965a)) (q (w 0x5640e388c91246 0x21841aa8bcd00da 0x29ac4308e529cc7 0x3ec56c4e5386aa) (w 0x2f3472988af15b3 0x398c0718b431246 0x7142b649499292 0x3242388e54838b))) (q (q (w 0x2a3c03d82fd0036 0xd541c088ed186a 0x183c6fb447190c2 0x2bc71d8bdb135a) (w 0x26141ef83dd05b6 0x2aec71d4bcd90be 0xc5418b8c6e9cab 0x26b430787030c5e)) (q (w 0xe5439d87391caa 0x255c12c801d179a 0x2f6a5e6c86110be 0xf7c1ee80af05be) (w 0x3c2655d826a9cc7 0x23b473183850fd9 0x4cc5e6801b186a 0x217c4c283550656))))))) (q (q (q (q (q (q (w 0x395400d4bcd9276 0x192432589ad1ee2 0x11c45e64f9190c2 0x11c61aa8f911276) (w 0xdec4648e49047d 0x11c44918725071a 0x24ec42f89850266 0x13d467c85c5115e)) (q (w 0x268c0e285691332 0x47c09181490296 0x1cc4a48107024e 0xb4c49d8027135e) (w 0xefc72c80a4838b 0xd545968a6b1ff6 0xb4e123826a847f 0x18480f847185de))) (q (q (w 0x3e0453289498012 0x3c345f64f9186aa 0x407c0ac809f038e 0x8fc40e8f9100c2) (w 0x2904438812b165a 0x22dc8098355024e 0x158c222812706aa 0x24ac1c28e1e8257)) (q (w 0x371c0ed8a6b17da 0xd545968159038e 0x21c480d423f90e2 0x2fb64a1806d047e) (w 0x9ac17782fd0149 0x20747e5892a9c3f 0x51407d80f51686 0x15b445b8bed01c6)))) (q (q (q (w 0x4ac43883550a02 0x7144a1802700e6 0x3cc1008630828b 0x33428e4bed966e) (w 0x945f68f9189fa 0x116422d8b430946 0x8fc7e280471256 0x264c4b3886f0266)) (q (w 0x22dc21c89a110e2 0x2fb621c8b5b0ca2 0x18c411588711e11 0x48c0a5851d0dfa) (w 0x10e43288355020e 0x26f44d0856912f6 0x2c8c5f6414b8a62 0x26842b4897b0296))) (q (q (w 0x26ac4de8531028a 0x26cc01380730256 0x2c72013c1c51286 0x234447780738702) (w 0x117c019807f0cd2 0x1fc76e412b8a5a 0x71c095861b0066 0xa9a095c52d08be)) (q (w 0xf7c5328f850d46 0xe1451b82cf077a 0x4ac204824d069e 0x79c2968045014a) (w 0x49c0ad81c703b6 0x9c3138f230a46 0x4ac2348b048257 0x4ae01386271e46))))) (q (q (q (q (w 0xa920a2c4371609 0xf7c532814b80fe 0xe1451b82cf077a 0x61452a41c5838e) (w 0x3b7222fc4290066 0x292a0a5c45f0296 0x1cc46d845f80fe 0xb340a588bd1252)) (q (w 0x23240e2834f058e 0x14b402280a5038e 0x93470b834e8297 0x2940a58a3d038b) (w 0x76c0f3852d008a 0x3c8c291812702b6 0x64a0a5c0270c4e 0x11a655385e30afe))) (q (q (w 0x14b451f81c50811 0x52c0318523024e 0x71601386271e46 0xefc1a7901504a9) (w 0x70c2954a4b813e 0x2c8e10b88d4963b 0x1c1476e4bed91e6 0x119a5f6cbed1c2f)) (q (w 0x119e31286970bb6 0x218c4ad89891d45 0x192c3184697924a 0x119c34b8fc58c1e) (w 0x954582846117da 0x9c791834f0456 0x189c0938a4b013e 0x52c0e28127163a)))) (q (q (q (w 0x9c0958145004e 0x16f466b412b8716 0x1da440b868e828b 0x24846fd90008297) (w 0x79c03988c911d6 0xe344904073838e 0x302c46641c59c5a 0x2104471412b8256)) (q (w 0x10e463c86271232 0xf545ac8c7c84ab 0x2d12233c39705d2 0xc9c5164841808e) (w 0xf8c26a84750816 0x21040ad81c70be6 0x194c1c2825508ce 0x189c22380270536))) (q (q (w 0x33e46238c7b0a22 0xcac7d884c70b7e 0x3d942f942558266 0x56c35981c70fea) (w 0xe1451f8a730e86 0x22f47498a8d150a 0x31ec12a88c51172 0x189c013832b0266)) (q (w 0x311c2888bc509ea 0x131c63c85bf19f2 0x9560958fb10872 0x1e643ed8d9f1999) (w 0x1cf43908c6b0fd6 0x97c10f821d0c56 0x194c21c84c70b7e 0x28323edc5890b16)))))) (q (q (q (q (q (w 0x1f6c6e98d970dde 0xcf4233858b0b12 0x13d414d8397072a 0x33e46238511178a) (w 0xcf67d884c70b7e 0x13d45c982550715 0x3eea095c12b0b7e 0xefc1de80a5147e)) (q (w 0xc4c68683de84ab 0x151c095446786f6 0x37ec70b412b9e76 0x1f6e29684090ddf) (w 0x1fd67e48dfb1fcd 0x37ec80a83851399 0x3d43fa87db1f7e 0x4ac0a1802701f6))) (q (q (w 0x4cc1958547067a 0x1bbc40a48418716 0x225c377c0fb01ea 0x2106095884111aa) (w 0x2d0c4e6c21f1bb9 0x2d0c49488bd1497 0x4ac4208b1d81c6 0x37ec10b88dc8257)) (q (w 0x227c07d80f5108e 0x4ae0958f3a9083 0x2d161e6805b1061 0x2a1450e81e702b6) (w 0x9c3838d031bf6 0x11412a4b59951a 0x2fb6791852d1d26 0x21b443582551f5d)))) (q (q (q (w 0x3f4426586530266 0x239c7f14255870a 0x954666cba9133e 0x189c0138fe717da) (w 0x26a43138bec84ab 0x4ac5ac82550a7a 0x4ac7f84b59804e 0x2d665ac88b516b2)) (q (w 0x340c4a68b7f151d 0x1c1c4e04b7f8e0e 0xdcc0ba8b7e99af 0x33344794b7f86ea) (w 0x14f44d44ccd842e 0x2dfe5bf8ccc9a1b 0x2dfc666cff11169 0x4ac5ac8041067e))) (q (q (w 0x3eac6fd8d0296b3 0x365e7f88b7f81fa 0x4ac5ac8b7f116a 0x377605985f296b3) (w 0x38b6465870711a9 0x3f7a5acc12b16b2 0x4ac3838f239efe 0x1c2478b4f6596b2)) (q (w 0x3d9446a8faf9e46 0x22725accb590256 0x3c8c07e8f659686 0x4ac74d4fbb81c6) (w 0x49c5f6412b96b2 0x2d6409589409f97 0x57405e8a348257 0x3f460938b5982be))))) (q (q (q (q (w 0x2a3c6fd805b1051 0x10408f8f511fab 0x22b4039815d02c6 0x3f441958133067a) (w 0x348c51f40738a8e 0x10e408388c502be 0x2a342df8fb119f2 0x151c0398897119a)) (q (w 0x2f405240739fa2 0x2f60af815d1a46 0x1ce013812b00e5 0x28740f38b4502c5) (w 0x340c5468a851bf6 0x4ac03988cb1156 0xcf40e24073804e 0x4cc2a38fd1107e))) (q (q (w 0x3c8c31380270656 0x35b2039c12b00e6 0x9341df80a5147e 0xd242228015001a) (w 0x14b472c8b190696 0x37ec7a841c5824e 0x4cc19e88ad1f7e 0x31ec6fd88b8849b)) (q (w 0x3d42df8aa5102a 0x231c44b88cd01f6 0xcac7a98133049a 0x4ac0e289c100e6) (w 0x22aa0e2c0270c4e 0x1cc0e288cb16fe 0x71458e8072838b 0x29ca0e2c70700e7)))) (q (q (q (w 0x146c37c87ef1fda 0x14040998255020e 0x26a42df8c47178a 0x3f4468680271fa2) (w 0x71446a88b5004e 0x11ca126c12b00e6 0x365a12ac4250cd2 0x225c12680730a02)) (q (w 0x22d4039824d01fa 0x936039824d01fa 0x9c0e28fd11fdd 0xd220e2c24d0256) (w 0x3f47fa81271b3a 0x1cc0958027038a 0x41c5ac4073849a 0x3a6c7e8893919f2))) (q (q (w 0x4ac7e889390b7e 0x1cc4a08073004e 0xca47308f848257 0x38c42089130626) (w 0x1ce03988bf0256 0x16c7e3833f1751 0x166c2d7801b1ec6 0x2a340f38b57079a)) (q (w 0x4ae4308a8f150a 0xf340b1805b0035 0x2a1454681c583ce 0x37ec4d8812b151e) (w 0x2184457821711da 0x217c782424d919e 0x9344918133130a 0x37ec476424d919e)))))))) (q (q (q (q (q (q (q (w 0x233c457821715b2 0x9c039893b049a 0x9347828922849b 0x261442f88cf1276) (w 0x642039c13300e6 0x79c0ad80b7132a 0x14b46068045014a 0x936546812717da)) (q (w 0x247ac8fd51f8d 0x79c7ac433d8016 0xcf44148011079a 0xcf65428a71151a) (w 0x20a480187051d59 0xcf4020811f151e 0x269c3838f5114e2 0x5b44f6433d849a))) (q (q (w 0x1fc7de80a5067f 0x21b44798a711146 0x76c0cc4841981a 0x3f2c10b8840932b) (w 0x26a401381270a46 0xcf60398027067a 0xcf4291cf271169 0x3ef41e68826867b)) (q (w 0x2a147b48a8f03ce 0x41c10b88f11bf6 0x2a34013899d203a 0x2c6638288ee93db) (w 0x3f5a58ec217043e 0x2a3c0f3815b00d2 0x1c8469a4a7194e2 0x5141f08a730e86)))) (q (q (q (w 0xd3c0e38385094a 0x29c401f804302b6 0x2f2538c53d0b7e 0x3ca453880bd9cb2) (w 0x29c65428299151a 0x29c40838cf91e51 0x16fc0138299150a 0x1c1c4f68a8d178a)) (q (w 0x2c7403985110a7a 0xa64544884093db 0x29cc7f6899e9083 0x33e428d86f90fde) (w 0x311c7f38841020e 0x144429e8bc50b7e 0x9c4f681331376 0xcf6291833d00e6))) (q (q (w 0x119a396c7050e59 0x33aa3f7c725071a 0x3c8c19e872d0e0a 0x1fba420c707067a) (w 0x24a44c7896310d6 0xcf44208faf0fdf 0x2a943cb80d4867b 0x246c5dd89210f16)) (q (w 0x327c23348419ea6 0x36d44208725071a 0xcac3968d6f1a4e 0x27047918f53178a) (w 0x225a233c1330e0e 0x3a8c45e8027049a 0xcf441988c1118e 0x13d45c18baa849b))))) (q (q (q (q (w 0x1dac6b78b748e5b 0x3a40788215064e 0x1c144688411145a 0x16fc55288331182) (w 0x71c7fb48418a7a 0x1f743f2815b0f32 0x2104462843d147e 0x2a940838a8d181a)) (q (w 0x232c44b8fb109ea 0x234c013832b0266 0x16fc46088c700e6 0x934466853d107e) (w 0xcf446a8707067a 0xcf680788f0849b 0x9c07d80f50fb5 0x292c7938127049a))) (q (q (w 0x40523edc24d01c6 0x37ec083833d070a 0xcf64ce901d104e 0x23bc7738385201d) (w 0x3ec10f88231bf6 0x3d419e870501ea 0x9340398f2701f6 0x119a039c7070fb6)) (q (w 0x22d2039c0730fb6 0x1fbc7dd433d8fea 0x1ce1268073067a 0x3a8c44b86ef1179) (w 0x20cc46088c7049a 0x1ce03988d500e6 0x1ce03989411cc2 0x146a126cdd304bd)))) (q (q (q (w 0x85c46744678352 0x2b6409581c48ddf 0x23b45428dfb151e 0x3c144918a8d0dde) (w 0x217c4c28133115e 0x9c49d88cf10c2 0x1ce03989b100e6 0x29d2095c4ef08f5)) (q (w 0x38547d840a38146 0x3a8c49041c59156 0x1bbe4c0885b12a6 0x197c5eb80610861) (w 0x28a3edc66b14b2 0x57a3f7c6510872 0x39523fac11f01ea 0x3dc451e80fb1bfa))) (q (q (w 0xd5403687f50cda 0x290407d8408907f 0xd540938fd1160a 0x22b42a281c49083) (w 0x151611188ea838b 0x39024f6cfc51165 0xd240e380a7070a 0xcac0998161146a)) (q (w 0x27044558cf9020e 0x292e45685bf1166 0x25ba095c66f0255 0x29c667c851f0872) (w 0x11e253ac03f02bd 0x109603684250cda 0xd547e880f51081 0x37ec7df81629083)))))) (q (q (q (q (q (w 0x2942a2806703ce 0x39643778e77151a 0x208a2a2c9a506aa 0x290480f80bd01ea) (w 0x2a9473b8107151a 0x218c4ad8ea3124a 0x1c14383899b1312 0x2d162df83551cb2)) (q (w 0x2f403380f51ad9 0xefc1de80a5203e 0x41c21c83491232 0x1c1c3258a710146) (w 0x2f2538c3551cb2 0x10440838a8d1a86 0x26748038977203a 0x16fc383835514e2))) (q (q (w 0x58205ecc79168a 0x4ac50e46c98d92 0x48c67c891f1cee 0x2f403686c9020e) (w 0x111c383835518f2 0x21044e085450b7e 0x1c143838073004e 0x10dc11589ec817b)) (q (w 0x4ae0938b050696 0x4ac0e2806d1495 0x96401380bd1162 0x1c14383807306aa) (w 0xb5c55980a4817b 0x92c4708e65068e 0x4ae1aa8e591656 0x202205ec073017a)))) (q (q (q (w 0x14f42df807306aa 0x198452741c5915a 0x146c37c8f968a8b 0x210444f46c98b7e) (w 0x3ec4234809804e 0xd543fa8a4102be 0x41c67c8e9a91c3 0x1fbc498806d11c2)) (q (w 0x227c1aa85bf0a7a 0x9c49f88091272 0x48c7c9480980e6 0x24e429e8fb691c3) (w 0xd5405e88091656 0x3fc20440bd80e6 0x210445a48099442 0x57a4f6c073004e))) (q (q (w 0x28861aa8a411f92 0x1b451081070929 0xd544dd87ef12f2 0x28d224ac9a90b7e) (w 0x3f41aa815d165a 0x39dc80c90109443 0xd540b181e7014a 0x2884091810701fa)) (q (w 0x29473b90109497 0x48c525806700da 0x396424a8a21020e 0x27b40398355004e) (w 0x10480c4495817a 0x3f4036815f1bfa 0x9c24a89c11386 0x2f44f6807306aa))))) (q (q (q (q (w 0x1b2224ac0bd116a 0x27044d48b71020e 0x1b244d449ed86aa 0x39dc46489208d93) (w 0x330c0b180a5038e 0x1b2429e89c300da 0x3f451081070246 0x2cac0e289ed06aa)) (q (w 0xd5401384951cb2 0x2f44a080bd00e6 0x2d0c7298922817b 0x1b40af80e315b2) (w 0x1fbc5528973020e 0xef449141c586aa 0x76c5a18a39014a 0x5840718ad903ce))) (q (q (w 0x1256430835502be 0x24ec1c087db11d9 0x2c43ca87a68d93 0x26b436483df01aa) (w 0x11c22c845b0822 0x14740838da1092a 0x4cc4b986510872 0x171427a83550656)) (q (w 0x2f449d8999038a 0x330a06ac02700e6 0x23b46fd8a8f15b2 0x21841bd83811246) (w 0x71c46489228d93 0xd543fa8163179a 0x24ec03684950246 0x90c70f8f9c8f4f)))) (q (q (q (w 0xd5432587a715b2 0x1b424a812310c2 0x20fc4d647a79276 0x171406a86c90f4e) (w 0xd544cc84f5038a 0x268c4d7893b10c2 0x9c0398841017a 0x9c4208cd70e0e)) (q (w 0x26c405e88af00e6 0x40243f640d5817a 0x47c091801b014a 0xd5403080670696) (w 0x12520e2c24b10c2 0x22bc430835511c2 0x35459581c51276 0x1ce0398027017a))) (q (q (w 0x32ea05ec42904f9 0x32e468f40d5839a 0x9f60398f14838b 0xe0413982db07c5) (w 0x25ec23888f50cde 0x14740528439048e 0x37f408381c703ce 0xd54438823f02c6)) (q (w 0x1c1411189b8847f 0x24ac61a849591ea 0x38c07d8b43103a 0xd543fa89bf047e) (w 0x26ac27a89bd0a8e 0x250c4d988b71082 0x8fe039802704fa 0x1e5c6e382b10f15))))))) (q (q (q (q (q (q (w 0x141c0718d9f02ba 0x170408385e909b6 0x10e428c8b7708b6 0x11c036897b0ca2) (w 0x21044d584f5047e 0x9c1958133137a 0xd54438899310de 0x26cc2a388b704fa)) (q (w 0x268413e812b00e6 0x9e0398f2100e6 0x1ce011820101e5 0xc6c3c582e919b9) (w 0x170c08c87930f2e 0xe426586b30802 0x1bc4318831d153a 0x8cc4f28efd1396))) (q (q (w 0xe4c1c688f68257 0xe4c4fd812a847f 0x4aa13ec8ff118a 0x23342f4c6530726) (w 0x4cc13e8563120e 0x146c14d890484fb 0x394454e86f913ca 0xa6e2df8c4714e6)) (q (w 0x3ec4364c62b0e85 0xe4c6a786fb066a 0x1e9e2df88bb1196 0x1fb638187370c5d) (w 0x1fd6477841111c5 0x13e419b80cd0a0d 0xc6e678876b0636 0x313a41fc07f1f85)))) (q (q (q (w 0x1d0c3908ce90996 0x3a5a420cd4f153a 0x162c3fe48e180fe 0x1c843918d5f0fba) (w 0x3ec453984c7087a 0x37724e1c5111ffe 0x1bc45e749ed815e 0x8cc3298ea11dfa)) (q (w 0x28e60588bda9443 0x242a525c17515e5 0x2ace10f8a718e0a 0x408c4af3921e) (w 0x1e1c3bb831b0f2a 0x3b82000ce6d1a76 0x4ac4dd431b8256 0x1444099831b0e0a))) (q (q (w 0x27ec0138af30ada 0x9f613e89a68257 0x267218dc29b1385 0x158c13e831b0536) (w 0x9c099812b0892 0x29c4487412b8a62 0xc6e0da83ce84fb 0x148464e8ae51f29)) (q (w 0x1cc437086d30c8e 0x14c44c480010b0e 0x399c35187050a22 0x1cfc76a8c62879f) (w 0x190c35684370e86 0x42c583cf0c7e 0x14c410f895b1312 0x8ac4aa87050a22))))) (q (q (q (q (w 0xf3e5dc822d045e 0xf3c370c21f12e9 0xc445848ce91dba 0x265463843cf8e0a) (w 0x2a242c388a300fe 0x8b419e8dfb0002 0x3e1452d8107045e 0x2ee4674898f10da)) (q (w 0xc444bc8dbb12aa 0x1c2c28885310266 0x2bcc2b68133079e 0x25e21e7c0270256) (w 0xf3c7ad865b0e0a 0x26563828f46879f 0xf3e1e789a7933e 0x112431389c31815))) (q (q (w 0x2102582c5630a62 0x2e6c1178b2b83aa 0x1c843918bb9138e 0x25f44cb85bf1a9e) (w 0x158c5828905129e 0x4ac31383cf0892 0x4ae79b8531004e 0x2bca1e7c1211511)) (q (w 0x4ae09580270726 0x2c162f88ff90bdd 0x324a095c12b1e6d 0x2d162d7859b15ae) (w 0xf8405282db1d71 0x6645acc1c703b6 0x2403f8b4516ae 0x37ec45f83cf102a)))) (q (q (q (w 0x3ec07a8814968b 0x1c1476e8dfb168a 0x270a5bac56d168b 0x11242b188cd0f4e) (w 0x22ec1c988cb0a62 0x2dd475188bc96ff 0xe4c41988c1118e 0x4ac45f8b7f1176)) (q (w 0x4ae09588d5004e 0x4ae09589b11e86 0x4aa5bac02f0865 0x15744d44b7f8e0e) (w 0x21040ea80769737 0x14643a18bbb845e 0x3ffc5108dbf138e 0x353c37c87210e46))) (q (q (w 0x157429883930b7e 0xcd2510c90f1736 0x1d0c39087231776 0x288446a4b9b953a) (w 0x4ae095802716fe 0x4ae0958b7f1281 0x4ae0958b7f1361 0x288601c803b0665)) (q (w 0x4ac45a812b1e4d 0x2eee0e68f0296ff 0x4ae0958b7f112d 0x3ffc28c80770e85) (w 0x353c37c87210e46 0x22ea03bc5bf0726 0x3d41e74af395e6 0x2bce0138af296ff)))))) (q (q (q (q (q (w 0x2f25e6cc010149 0x3ec24b40bd80c6 0x208c5538587092f 0x8b46fd852b0002) (w 0x23bc4c48107045e 0x87c6b08bb9201e 0xe4c51085110266 0x4ac3708b0916fe)) (q (w 0x2bcc3828f470726 0x1cfc35686468dc3 0xccc19b822b0df6 0x2c240838a489613) (w 0x17a43708ee10882 0x14441c9812b0266 0x26522f4caf30e0a 0x22f22f4c5e90a8e))) (q (q (w 0x23044198ea3168a 0x2bcc1c985e9118e 0x1fc0ed8c708bd3 0x2dfc19e88a302ba) (w 0x23cc7c281071bf6 0x403c6dd8d6110da 0x4ac78b83590726 0x23542f48af3004e)) (q (w 0x162c3f445e98bd2 0x271c59580768dc3 0x87c11789a50b7e 0x1c141c98bc31772) (w 0x2bcc2f489c1004e 0x29cc14d8b9a9613 0x265c2df89c71ca2 0x1da14dc3931ffe)))) (q (q (q (w 0xcf42df8cf91d1e 0xa6c5848fef1352 0xd6409581331382 0x1de2f48af3004e) (w 0x1cb43a182c30dc1 0x353c39087231772 0x38842df87a71386 0x1dc46088cb119a)) (q (w 0x2bcc1c980270bd2 0x97c66e805680ef 0x1c945b48a948257 0x22d403b8fe88537) (w 0x2cc4eb407780ee 0xae46ac8334867b 0x8cc61145e9856a 0x1de03b8f3a8dc3))) (q (q (w 0x18cc4fa84371b0d 0x5a396c2330ca6 0x5a3d3c1711d1a 0x6440c980830b36) (w 0xde414582830636 0x2bce07a8171180e 0x2ee47d886450e85 0x2c2609285288c8b)) (q (w 0x315a0bec1bb02f9 0x13e408c4b2b81d2 0x14cc3224b4589ea 0x2e6e21486248c8b) (w 0x1dc79c870700ed 0x52e253814a80ef 0x1fa441084d90ef5 0xb0c3158bcf8d6a))))) (q (q (q (q (w 0x271c28c87430be6 0x1be43908723066a 0x16fc1c98d4f0df6 0x5f41bc4bed8a7a) (w 0x2da44aa417d86e6 0x195421c8dd096d3 0x1dc7a14c0b8a76 0x3b9203bc0771362)) (q (w 0x303659780f10422 0x162c2f58d890e81 0xb7c1738787181a 0xe046b783dd07be) (w 0x1dac6d98786981b 0x1c141118eaa989f 0x240447d883b181a 0x3ae262bc54711f2))) (q (q (w 0x5546e38c6385de 0x318c0524c798292 0x3de40cc8b5703b6 0x216407d807f15ae) (w 0x3a8c47b8dfb15e6 0x1dc62b889b11b2 0x20f448088fb1076 0x9c482802711f2)) (q (w 0x14bc2c38fcc83b7 0x189c11c84450002 0x20247dc511020e 0x9bc6f4830b15a6) (w 0x23c45258b610cca 0x1c14477821511f6 0x4cc2b18b7f11c6 0x35841c9853100ee)))) (q (q (q (w 0x5540ab8dbf0456 0x237c75188db02a6 0x22640ed88e5106e 0x1b244e1408191ba) (w 0x23ac22485bf1f62 0x31b2364c5310ada 0x142438180e90e42 0x8e4222800117f6)) (q (w 0xe4c18886270c1e 0x14446b081071b7e 0x190c02389348003 0x4478866504e2) (w 0x1fd432b8215044e 0x204471870511de 0x36fc11586c90ac6 0x237c41b88e50726))) (q (q (w 0x76c03b813311ba 0xb6c13740018a62 0xe4c6df83dd0456 0xe040ab866b0103) (w 0xf741158d148d93 0xe0433583931b7e 0x256c3b546c98d92 0x46410882230f26)) (q (w 0x3c40748a211ac2 0xc441ef8329039a 0x1b2447dc3810726 0x202364c5110266) (w 0x2b4e1c089358cde 0x1b26364856d00da 0x1c1462bc2231279 0x1914315893e98db))))))))) (q (q (q (q (q (q (q (q (w 0x19162df8bb90e86 0x1d0c322862b1505 0x315a322c5bf1772 0x1dc00086c91f72) (w 0x884079400183b6 0xca46b080cd0422 0x215c4a788e90702 0xc440998001126e)) (q (w 0x2aac59e400183b6 0x8d411b843f0eee 0x1e5c3ca876b0fc2 0x31aa364c1190f26) (w 0xf8439082eb0f8a 0x170c0e68d3b1a9e 0x2884364808b010e 0x18413746c98726))) (q (q (w 0x5545498dc69507 0x3b3c405806111c2 0x229448c8dfb15e6 0x132c26487429527) (w 0x195c3d7822898af 0x315c51086c9000e 0x208a364c2010726 0x22c434b8dfb15e6)) (q (w 0x115a3d7c01d044e 0x195c19383df0bda 0xffc4ad8cf1197e 0x3e7c41145ed8802) (w 0x104445886971bf6 0x3a427c85090816 0x4cc2f686c90196 0x35841c9829904b2)))) (q (q (q (w 0x3ec40545ed9b7e 0x24645498dfb15e6 0x17b44a288a51d46 0x8ac3828c570f5e) (w 0x28846b08dbf020e 0x42988077004e 0x158c28881db0726 0x10bc1778b168bdb)) (q (w 0x292a34bc1551b8e 0x108c1388f4502aa 0x1fc0198ad708da 0x1bbc6fd8af31052) (w 0x2ac2236c06d115a 0x2fb44e189c703aa 0x11b46fd8fbe8d93 0x1b24236c8ad0dde))) (q (q (w 0x315c11587050f5e 0x40138fff1b7e 0xe4c1888531159e 0x17b42b6844903b6) (w 0x1c8463545ed80ee 0x22c0438d3b1c72 0x1dcc3b587970232 0x3a469e46c98ef2)) (q (w 0x1fc51282ae928b 0x2bcc32688470d0e 0xe8c489823d1bf6 0x1edc4aa8a950672) (w 0x227c4a280070d92 0x24f42088215044e 0x14442b189310e0a 0x1dc12c80270266))))) (q (q (q (q (w 0x24b449982990622 0x3152549c5311086 0xcc56b81750846 0x211c07d807f092e) (w 0x244c2c38dfb15e6 0x4541ce83a3160a 0x3ec4552889f0c8a 0x15b449c806d0b7e)) (q (w 0x17b449988431526 0x76c03b80270266 0x23822f6c0010a62 0x1fc01980090d2e) (w 0x71c525464580c2 0x11b42118bed1296 0xcc56b86450ac6 0x20c4030807f0e0a))) (q (q (w 0x22ac6fd8af31f56 0x35846df81070456 0x253c4be8ea3123e 0x42f6893710ae) (w 0x60ed8077004e 0x1d0c54e862b0669 0xe4c2df89c31f62 0xf8405985f488db)) (q (w 0x8d43c585ed83aa 0x34ec08c86c90f2e 0x35845108cf11656 0xe4c2a38c571b7e) (w 0x236c74883748c8b 0xf844f682ea8d2f 0x315c63587c51776 0x37ec57984088f8b)))) (q (q (q (w 0x1f144508915092e 0x1a5c3d786450b0e 0x16e455387430586 0x14b447d87250e42) (w 0x14443828b690a56 0x1dc12c80270266 0x36fc1c98a210002 0x76c2a38d61020e)) (q (w 0x210616188408d2f 0x3ec43a181d50872 0x16fc5f6846d138e 0xe4c2a38c571442) (w 0x3c16d8b1691c3 0x65c0e3817507c2 0x1fc2c3815b15ae 0x3efc414864500c2))) (q (q (w 0x37ec57987050f5e 0x238437788eb115a 0x41c34b8fff181a 0x28846b08dbf18ae) (w 0x1dc01381330a8e 0x1a5e0ed83930002 0x1b2408c8235183d 0xb7c60f8118846b)) (q (w 0x1bbe1ee8d7105ce 0xcf23d7c2b50679 0xcf61f085f50572 0x289a128c5c304a1) (w 0x326c3a080d30afa 0xc441c98d6106d2 0x363247dc37b0e4a 0x23861c985bf11c2)))))) (q (q (q (q (q (w 0x1ebe1f087af0be9 0x270e04585c30f89 0x1f163a182c30f89 0xc4419480f10c89) (w 0x23841ff8baa8c8b 0x1f3463546458c8a 0x1c0c39287210706 0x2cac4a283290c3a)) (q (w 0x89c36480e909f2 0x24b44998705127a 0x8042a383111086 0x25545dc813318da) (w 0x289e100823c8f9b 0xb0c5828c6b0f72 0x4543a1862b0e42 0x1f342df8fb114e6))) (q (q (w 0x9640998bb912aa 0x210c496893300ee 0x192c59047cd8a8e 0xcc32f842e9497) (w 0x18407d842f80fe 0x5d42cd85849527 0x2a4c2118c551643 0x24cc0998b050b72)) (q (w 0xcc56b85471086 0x18444f80fb00fe 0x2d5c0b68bcc9527 0x3ec5498587092e) (w 0x227c6038705108e 0x31b446e8bff108a 0xe8c1d2838500ee 0x76c3e6839d1226)))) (q (q (q (w 0x2d640ad46978d2e 0x24030807f1f7a 0x1f366fd88311f56 0xe0437780cd0651) (w 0x22ac5bf87cd11d2 0x3a8c48f8d61020e 0x253c42b81330622 0x1bbe4cb839312fa)) (q (w 0x1d0c420c62b1081 0x4540ea8dbf1ca2 0x215c013895517da 0x16fc1c9897d129e) (w 0x434b89370dde 0x23a2377c07703b6 0x24dc1c987cd15a6 0x125a3e6cb7f00da))) (q (q (w 0x255224bc1750b36 0x403b87cd020e 0x270449b81db0726 0x1a5c377855112de) (w 0x447d891e8003 0x24dc0ed81331156 0x634b86ef0a7a 0x76e5bf8dfb1145)) (q (w 0x21ac4c78ea31251 0x3034479469792c6 0xe4c4b1886b131e 0x1a5c41f81da8ddf) (w 0x26a23e6c8b50dde 0x14c42b6844908da 0x1fc63c87cc88db 0x76c004806101f6))))) (q (q (q (q (w 0x22d4377846d0d2e 0x11b64a0890f0a62 0x1fc7de8b59107d 0x76c083806101f6) (w 0x22d434b8d6110da 0x76e48786ef0726 0xe4c7ff88e11351 0x11b42a3890f03b6)) (q (w 0x403b80271282 0xaaa000c001133e 0x1c1c00041db8516 0x1d0c0ea884088db) (w 0x315c5f689c71ca2 0xc445678fff1b7e 0x1ca2b6c5bf0726 0x1ce6df8d61019a))) (q (q (w 0x26a234bc1b70bc5 0x14c4487856d8ada 0x165c0cb46ef8aba 0x56c2958aa70d2e) (w 0x18403f8d61020e 0x3f46fd83cf1146 0x140445a89911f0a 0x258c4358072879f)) (q (w 0x140409983110652 0x1bbc03b890f079e 0x6000802708da 0x44878d0d0ad9) (w 0x1e32000c46d004e 0x11b44a040738ef2 0x6745ed40018002 0xf741ef82b5015e)))) (q (q (q (w 0x184382842e879f 0x2bcc6fd8ad90036 0xdec45788ed1246 0x25546df83cf0702) (w 0x217c4c280770266 0x4484893b0726 0x2f400d43cf804e 0x22bc4768af31bf6)) (q (w 0x19b4040893b0702 0x20603689091276 0x3d8c0ba859b032d 0x1fc56b80330846) (w 0x2bcc6fd8ad90036 0x9c03b8f9d00da 0x2044d688af0002 0x41e7802700ee))) (q (q (w 0xf3c03689348103 0x1dc040892306f6 0x449d80271212 0x328c5ed40778e0e) (w 0x2061ef80af0572 0x600080771361 0x197c74440779e82 0x207403f8ad7092e)) (q (w 0x24ac6fd8af3017b 0x250c1c0837b11ea 0x2bc15a84c2879f 0x10be1ee83df1772) (w 0x2f2236c211189d 0x301c23688f51bf6 0xe141c783871256 0x35c407880e9085e))))))) (q (q (q (q (q (q (w 0x21bc45b83cf0652 0x2444188899312ce 0x44a189b3004e 0x9e0008fdd00ee) (w 0x26fa03bc0511b85 0x10ba000c001004e 0x9e0118955019a 0x2f66b88ef31b6d)) (q (w 0xf3e2aa8bcb1111 0x1c8c2de8e1d0e81 0x215c4c5882a885f 0xb6c3b744c38072) (w 0xd241c28d7919ee 0x223c4cd898b020e 0x1c843a0456d8702 0x253c576887e8d2f))) (q (q (w 0x1d021ffc40307fe 0x15b2377c7230b7a 0x2c7472c8a8f043e 0x412c835f0e0a) (w 0x317a2b6c37b139a 0xcec0e98b3b0092 0x26541ff821f111e 0x8b411783cf0e0a)) (q (w 0x2acc1c98dbf18ae 0x9647f480010ada 0x7c10a8ca88093 0x1a641458ba4845f) (w 0x166c3d38d1d1102 0x22022b6cdfb0b5e 0x1e361e6819900fe 0x10ec5148d331121)))) (q (q (q (w 0x105c3f2888b0fd6 0x220c37e84f50c3e 0x141c285877913d2 0xc9c113821515fe) (w 0x10bc689888f10ea 0x10be00087051656 0x8543c987d90839 0x32a4668811b08aa)) (q (w 0x17d400f8b110a16 0x2cec4c580ef1d9a 0x944595842f03a6 0x252c355876e885f) (w 0x2a345428a1d1752 0xbf4351876e8f9b 0x23a45428a1d107f 0x130c546842f1196))) (q (q (w 0xf3c024838107fe 0x854485442f8002 0x3b34382801f1952 0x24140e98b3b1316) (w 0xf3c128842f10f2 0x1e0402c442f8002 0x142c08d84550f2e 0x30a42fa801f015a)) (q (w 0x2cec4c580ef1d96 0x10bc43d891f03a6 0xf3c128804906f6 0x89c11a442f8002) (w 0x1eba11acd13111e 0x8d23c0c2511a26 0x222459588e10e0a 0x35842f6878103a6))))) (q (q (q (q (w 0x10bc19583931b7e 0xf3c1ff84c304a2 0x8d602483810002 0xdd40ba865f1a39) (w 0x92c743442f9752 0x19d428188911c22 0x1cfc38186ad0d5e 0x184c4f487eb0e42)) (q (w 0x20fc54745ed910a 0x32c44080090f03 0xc9c11382150bda 0x37ec21783850646) (w 0x21e443b8875111e 0x16242c583810002 0x32b46e945ed8e0a 0x1e4c02c80870f5f))) (q (q (w 0x2bb420d876b0efe 0x1c0418a8317110e 0x1c0c39087fc907f 0x2bb402c861d0efe) (w 0x38dc6544841910e 0x2cec55588410df2 0x89c0e98ccf1316 0x1ce438148fb842a)) (q (w 0x2bb4420861d1ba6 0x85447d83971952 0x262c59d883f044e 0x31fa39cc1d3199e) (w 0x115422685f31f62 0x2d543c987d7083a 0xc5c57680210ed6 0x1d0a226c701062a)))) (q (q (q (w 0x31ac15c8799195a 0x1e662c587211b12 0x1cfc08d82b9183d 0x208a3ccc79914e6) (w 0x23bc3cc80cb08be 0x270a22fc3e105b6 0x2aac22f85c30d2e 0x2c5c7ca445f999e)) (q (w 0xd241a7817504c2 0xe144858ba906ea 0x23444778dfb08be 0x2cec4c581070e72) (w 0x162c1c085ed03a6 0x119222fc7050b12 0x1943e282710b72 0x104438188830e42))) (q (q (w 0x13e44a288810c3a 0x89c10a86c90196 0x21d4447888b1bf6 0x2384188870510ee) (w 0x315c000832b06b6 0x41c6df822b0726 0x80459845ed9ac2 0x2aac15a801f0d2f)) (q (w 0x17b40e98b3b07c2 0xe4c6df8d6118ae 0x360a22fc38108be 0x36fc1ad83e10456) (w 0x249439c832b0726 0x74c59d80470e0a 0x162422f887b117a 0x117e1bd80010b16)))))) (q (q (q (q (q (w 0x1cfc2e186b10f15 0x201c3ba87210e82 0x2532358c6ef0b1e 0xdd41b98175162e) (w 0x327456b894a8d93 0x1ac425084a50b72 0xbf403d86c9070a 0x2a145468a1d014e)) (q (w 0x7f2358c97d0b0e 0x1fc583819911fa 0x2ce23ccca891062 0x41c16d879901c6) (w 0x36fc6b083e10456 0x1ac41ad89050726 0x3dfc47481d31bf6 0x161c22f88891196))) (q (q (w 0xf3c1ff84c3046a 0x8d602483810002 0x27e45458e491165 0x11542dc88ad114a) (w 0x142c00f86f9015a 0x3b342fa85f11622 0x74c59d88a704a2 0x22ac4c5810701de)) (q (w 0x80415a8b3088bf 0xf8455582270d63 0x22c439c83931b7e 0x51422f858b0e0a) (w 0x229c0e98b3b1316 0x12411a88731156 0x41e783ff0986 0x36d46938d1e8093)))) (q (q (q (w 0x3c1c60641459ade 0x3c3211ac21113d2 0x2a143c6842f038e 0x117e2b68dfb151a) (w 0x21dc22f864510f1 0x21ec0a28875046a 0x2cac07180ef01e2 0x344c7518049165e)) (q (w 0x41e783ff0986 0x1f3475788e8828b 0x2cc482837502ea 0xe141c9839505b6) (w 0x74c42683e30bea 0x35bc0a28889123e 0x130c6898ea30092 0x51600083cf07fe))) (q (q (w 0x1240a28b6b1155 0x405a0a2c001079e 0x10bc22f838501c6 0x88c2f6887710f2) (w 0x1c144478beb043e 0x44428ea310f6 0x97441f844c846b 0x1f9c4c583e30726)) (q (w 0x10be0e98b3b109a 0x162c217823510e5 0x1b2447442358002 0x22ac382899b0446) (w 0xf8c1c2891f05b6 0x25f40e9884d1d46 0x1240a282351112 0x41e784c307fe))))) (q (q (q (q (w 0x233c43087808093 0x36141f04145843e 0x1c846704235827e 0xb0c39f87430df2) (w 0x8ac11a81cf1662 0x24241c98dbf1ac2 0x87c467814506b6 0x1c144d68227042a)) (q (w 0x26141c088af11da 0x325c49180ef12ae 0x516000888d1796 0x88c63e8fe511d9) (w 0x1c142bb89ad153a 0x218442f89850b1a 0x2ac63e444d900a 0x31d41ef83e3027e))) (q (q (w 0x2bb40128aad089a 0x2cbc38089091996 0x248c0a2832913c6 0x26640778bcb192e) (w 0x22344c2895710be 0x1cfa024c0010092 0x1dfc02c4145867a 0xc5c443833d8ed6)) (q (w 0x512226c701062a 0x74c76682510df2 0x2a3c03d8c70828b 0x1ce44db886d151a) (w 0x3b5c12e81450b16 0x263c43589630702 0x3bc64681d3027e 0x83c4fc4145921e)))) (q (q (q (w 0x17d46548455015a 0x7c0778ecd0a16 0x14c1078ca484a3 0x7c077821f009a) (w 0x46c27a870288bf 0x1eb41148005040a 0xe5c63e8d890f2a 0x117c39c8fe5072a)) (q (w 0xe5c1ca82510b16 0x21b41c0890f028a 0x7c1918c8d1602 0x4fc4b1886b131e) (w 0x1ac20a2c1d301de 0xe4c19a8ed71556 0x4fc191801f028a 0x263c1e781d31602))) (q (q (w 0x3e1407789b112c6 0x444988b51322 0x162c59741458092 0x15244b1886b085e) (w 0x5144d8889301de 0x1244cf80490002 0x16bc2cd8d1c8093 0x8a620b850a828b)) (q (w 0xa9a128c59b1d85 0x126a217c6990516 0x3d8c3d38ad700fe 0x1632261cdfb10c2) (w 0x59a2b6c9e9100a 0x9ba2f6c4f709f2 0x1dba322c22b008e 0x1c0a358ca8f060a)))))))) (q (q (q (q (q (w 0x4f227fcaad09fe 0x20fc49e46c99ba6 0x315239cc139027e 0x277a3c6c5af0b36) (w 0x1f241c14799842a 0x1f166ba893c8f5b 0x25123e6c07f108d 0x1f1241fc3210c3a)) (q (w 0x94421892d0e0a 0x1e0c3fc47c586c2 0x334422a84dd00b2 0x142c2fa813f015a) (w 0x1e7c2f644558a92 0x9dc10a836f13d2 0x1a8c38282a7127a 0x244c1bf88dd144a))) (q (q (w 0x170c67a88bf0f8a 0xc8c37c80250e82 0x2cbc283850b1d96 0x15240778843125a) (w 0x17b6000887d1276 0x23e44f4810b12a9 0xe0c35186b10f92 0x854113822311ba)) (q (w 0x21f41b08fb9127a 0x2114421892d0002 0x279c1b747c5913e 0x9dc00f8215107e) (w 0x1c14153813f127a 0x237451285eb0d46 0x1c941bf8c9b0e82 0x33d445f87c51226)))) (q (q (q (w 0x3234421892d0646 0x17b443e854901de 0x12449d89370002 0x3ee467a87388647) (w 0xca44f18a9d0bd6 0x210c49685ed0646 0x24dc43e854901de 0xc8e02480011276)) (q (w 0x33d22f6c2c10c5d 0x1f3415747398092 0x237451286a317fe 0x301c7dc893d0446) (w 0xe1439c88bf113e 0x4e239cc0490646 0x1e1c0e8813f0f5e 0x89c41f876b0f26))) (q (q (w 0xe84382893d042a 0x244c392839d073e 0x210c49689330e72 0x24dc43e854901de) (w 0xc8c00080491276 0x1412024c0491282 0x152466a4323971a 0x1ce67328f088a93)) (q (w 0xaba3d7ccc91665 0x199436544bd897a 0x1f3634f86ec8f8b 0x142a3fcc02f0861) (w 0x1404024483f804a 0x4e2420c73307a6 0x3d74070488787ae 0x2f6439f48e182e2))))) (q (q (q (w 0x73c3c348fb987a 0x262e15c89d6926b 0x18ca4cac5351b81 0x1fbc32884390e76) (w 0x10e439d8d809383 0x37324e1c7ef0ca2 0x18b24e6c4f50a6a 0x25c24efc401080a)) (q (w 0x287a514c44517de 0x2a262238a1f8cde 0x362a39ac7350c59 0x28c3818b770b8a) (w 0x28a549c4f50656 0x8ea051c6f70e6a 0x392418a87970f6a 0xcac3818a9318ce))) (q (w 0x1cd6307843909ea 0x1ed60b0824713f9 0x111a549c06702c5 0x1b450f815f024e) (w 0xaa78ad6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(19,19607695129204326473529667391718596614),(20,7969822190145161576581),(21,1026937276964839561),(36,9371954912322101698678),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(55,756688309946753156),(56,900803498022609028),(57,1825629815405912092242252031639556),(58,900812294652502148),(59,12961453738228705761251635348446978052),(64,1416263397510116510459266692501293739859443718),(72,14942214005766452543494),(76,1139539363417579677),(80,828762947891437715),(81,30575955898484482133814916792388870214),(82,95668115996806),(94,144295842289536806560234485352461299458054),(106,436884902009856031),(108,12885721152),(121,207993875130454222513822023684),(132,8117522257818525302825),(135,819750801170038951),(139,10256632915856673923090),(140,10256777031044749778962),(141,10256777044239291965458),(142,64382199801014222205427859),(149,653663775470538107444107870224),(151,819742003801809042),(152,963857191877664914),(162,9335106465116410019864),(163,55617081717386495095152791),(165,32947139699610773354987564),(166,16979820644),(167,119),(190,981887534513750162),(226,12961311758887111942354219307156766726),(235,193137990638882247014325813254),(237,8707921651519490203788),(276,3726656682439264018452),(279,30528513265590375184261129),(282,3732381840978854250271356559237140),(285,10846928735012546469922),(286,10847144907794660253730),(287,837769594772398143),(294,257520848090868980952139612177),(296,9335038892430503157900),(297,819750800968704162),(298,8449581680390435315910),(299,1035927981531652258),(318,12214632502),(319,2150098839976533167854894152990724),(327,129205569806511),(333,65289926931163698564653111),(337,3837386664484639416328),(342,8449590665596907053196),(357,9408978994412817670278),(361,6789226074625692475528),(362,69823915659915026832359586),(391,4538430527368699109414),(397,9371810785588483047585),(400,4501537032622934810643),(401,4706053881015717925476176705003602),(409,34088551759894),(413,1026937273474383893),(414,1460496911638618596537382763282436),(415,6899798442230055862412),(422,7010591510957521100953),(446,64683877601354501627150358),(453,1376412),(486,463042169349179571497212215443),(487,1008922874964877401),(510,89070240825411),(511,116558433812547),(515,887298196832829572),(516,109412279795844),(522,2150185509078721673959301611405318),(526,11953940561512800755716),(530,69218973125754597615673497),(535,1139539910891798701),(536,954875284611965060),(537,1026932878649892996),(538,1026937276964839556),(541,179226167279687),(542,179227241021511),(543,179227241136199),(545,14362935495),(546,15436677319),(547,15436792007),(550,137488699468181013124662991723106607874052),(554,240188176051341563911030865924),(559,1785062518503776279558220224208902),(562,1049460773398061206),(563,35666780062882019517390879),(564,76775054691264662911295636),(566,132042519677083010935252104571315283869700),(568,6789226074075802443912),(581,14942340130748496445506),(582,8117346603139205374085),(583,923326993851793540),(586,139654956679294),(587,76472638606797828695203973),(588,986377388634980484),(589,1058434982672908420),(591,128657491853447),(594,436900846807654432),(606,1062971021853065389),(609,626465367768000091610036805728),(614,15089733908563195240454),(615,26599061575950111810437140),(616,1153060608667295901),(617,12064467880474358890500),(622,1513254010118275088),(633,1008921229187940496),(639,540388671790952996629501863867461339758596),(650,292185285143130405016711774231),(657,1277993),(674,8523427186985137283208),(676,436895895246807047),(694,1947341606001502585114695955431428),(715,121510733455444),(724,15705284821),(730,9298154425228448768153),(731,9445602261633785397393),(739,139101106634816),(740,12913288357932669026334),(741,12913288357382577635358),(752,1008928926708973726),(753,1144037465621479582),(754,1144037465621446814),(756,4686004453566807679023),(758,35667370430758769427734575),(777,2048768509300306193827614299308036),(780,14499618279578013556770),(796,17046683748),(802,1044931881914916873),(806,486445391383535689),(815,112711553065117),(838,269902968788186869195566759980),(843,1582191373794443259074235622096900),(856,8707705476538151706758),(858,1648378493627318318),(859,1648386740300103726),(867,1153061708111528111),(868,29319919509874975954878481),(869,1144045712696983726),(880,35667370430758769628995625),(887,572022030372397118),(888,54429986775078),(917,14499708363115835637818),(918,549710667369599468961834393641),(922,1128053666536735308433278945656534107193742213200421912600),(924,6789226070776797528198),(929,69826371108926),(930,396363501016678420),(947,247607956756593337525648539652),(948,14352044320389790793794),(949,14499438098204019703812),(950,1153061707239194696),(951,1062946280693801105),(952,9445746397716004733073),(953,14794586003383372529668),(954,14794766178158820032578),(955,14610172612439680614406),(956,15089733908562725355524),(957,15089787958356128956422),(960,76471457997162713579757702),(961,3350793),(962,14351918195407746891782),(963,14462598659850004201478),(964,36541956653704932515147708198584287634233619791890),(965,14794640053176776130566),(966,9335106465118758871104),(967,1049448671051579432),(968,797232802361991302),(970,3252503),(972,17614319690375003757726382730969661444),(973,3186971),(974,3219739),(977,3350811),(979,8043699253277296402579),(981,968378385838825619),(982,1783460640904921132),(983,20439030608322760243705121923928702996),(985,3252519),(986,37388918837542396735250138798589280390),(988,3350823),(989,2251510887994791519974630409420804),(992,2498849),(994,9372022478413892010153),(997,11695532999000167858180),(998,9445777926760881848493),(1001,2555776747748960717202868393869318),(1002,89070240825351),(1004,3219781),(1005,567040618440670128184413626521),(1007,3252551),(1008,3285319),(1009,123314529237294834260738094),(1011,46733271121945),(1012,33551602663466231138893870),(1013,14610298737421724516418),(1014,2576158204948905274243567503949862),(1015,3732416491514034475475223639154761),(1016,15053020595190753755202),(1018,8412616112100734443564),(1020,954875284611965069),(1021,3219805),(1022,14499618272979467206722),(1023,89070240825423),(1025,855785096551391255),(1028,4320650957624447180485462869581960),(1029,900808995714924616),(1033,774708206148550700),(1034,756693807639068712),(1038,1144003375592931454),(1041,1026909785281298532),(1042,89070912028804),(1043,1035916984536039526),(1044,963859390498111574),(1048,954852191243370580),(1055,414379549934125061),(1056,1008876143438897217),(1059,864780198695960640),(1061,126456052408487),(1062,436884902144081945),(1064,1842007436060737580),(1066,292766965087789104),(1068,819744202422255670),(1088,729666712316706840),(1091,26598766392011737392136212),(1105,138549337931908),(1108,128657491853468),(1121,423386199433338905),(1124,69823350923296),(1136,554663635604321151516067135635),(1139,138554170384468),(1149,574473998380521691140145504311),(1150,12550676639),(1153,1135036311263821868),(1163,837758600931737658),(1166,130307496640556),(1175,9408708775135029731462),(1178,970568567251504534098876243974),(1186,48384216432659),(1187,756693258285949060),(1188,455617249196601954610082660485),(1189,1053962173800874068),(1190,65894279507321682803384404),(1192,120409074008211),(1194,64875347238934),(1196,15302098985),(1198,15302197404),(1200,11602029752402043787644045980056605914803732529156),(1202,4501537037571811065906),(1204,62870636635070970534658181),(1206,4027015188),(1215,1013431976647418013),(1217,77378373731815267258130592),(1219,5213111640692832034953682929107078),(1221,274846264582816005895898660870),(1224,138551351410749),(1226,4353895519991534002198),(1235,14227767337),(1248,30575955898482970423066009903496159270),(1249,30575955898482970423066009903496159254),(1250,3468384250457521315862),(1251,3579064714899979952159),(1252,8560118005452541993105),(1253,4058752127206357917737),(1254,4353895523839959015497),(1255,8523224525002375504008),(1256,140754602672303),(1257,1013405584475791494),(1258,140202833854654),(1259,193133457167108237248782532614),(1260,9445602257235738886297),(1261,97311141642300),(1262,2150158270771006118228631549427716),(1263,531485236149411907),(1264,680108419080183858),(1265,4026982420),(1266,463904850171019305),(1267,222849155601905810708910620676),(1268,14647012050793696116740),(1269,1148527868960636979),(1270,436900846807425041),(1271,1153027620231028896),(1272,140200283398314),(1273,905318643394617489),(1274,4058752127205888016406),(1275,104466155298973),(1276,193140408490553001469529890820),(1277,126457260343401),(1278,1013405584475758726),(1279,77380071066480321991770272),(1280,117661167190105),(1281,1153049063325016209),(1282,35667370430758769427669033),(1283,4685909894469522219040),(1284,100065961246871),(1285,1071983720276500646),(1286,2150158270771006118235229424582662),(1287,4686022498754260066359),(1288,1004422574141300882),(1289,9445804950007913652393),(1290,9445804952208547520681),(1291,68009493813736415738118280),(1292,1157564200911634496),(1293,9445746396616225005728),(1294,954858789118541908),(1295,8302007721203017785480),(1296,4161200135),(1297,8449514106052442112136),(1298,97318120980524),(1299,1324114368627277863),(1300,569519521424157798756376035400),(1301,391859901389021204),(1302,47834460618772),(1303,1153061707239137467),(1304,869292046204256390),(1305,869295345141883030),(1306,828762947555868816),(1307,105015240040582),(1308,237708971168539468246924066822),(1309,869299743993495686),(1310,574469467638996418572978274436),(1311,905319193217540233),(1312,828762948092846230),(1313,8560081979954259320968),(1314,1153027619828400287),(1315,9335065917327674777753),(1316,1040450275608436886),(1317,531485236082286662),(1318,9408979015304679530630),(1319,8560329682331811127432),(1320,1148519072331456662),(1321,9445872504002324045993),(1322,842261651340263558),(1323,12550619199),(1324,1031425481348817032),(1325,138550008356925),(1326,7010586999660439797894),(1327,1148524020670529670),(1328,77078355922229800811495558),(1329,905324691983769736),(1330,102266124640317),(1331,9445746396615218036889),(1332,9445872500153563455641),(1333,6899911046515867852950),(1334,140200283332778),(1335,1148520721666203798),(1336,139100435546166),(1337,572024229395619902),(1338,7969822186296669536391),(1339,68010047053911997807755400),(1340,9371810715761507786807),(1341,1153061707440644286),(1342,1148557008301646014),(1343,869299194036560032),(1344,1148522920890466438),(1345,8560081976655523029125),(1346,102816619552941),(1347,986394433817075871),(1348,69521536635569527590297736),(1349,1040453574143320214),(1350,102816619421853),(1351,6899906537417474179206),(1352,68009493651589786521206920),(1353,65288783422205408773832849),(1354,69822948237334),(1355,9445881511201578803369),(1356,1157564206682996820),(1357,6899906537417474154630),(1358,69825297104947),(1359,4685752250888431747114),(1360,454910296508039193),(1361,3837319124235667931153),(1362,4353854988144777797654),(1363,569520427565048129924006879380),(1364,499958389490360388),(1365,35738288791561),(1366,1787965339372404740),(1367,1724168240717330734747493656076294),(1368,140210792108072183817423701499176711929860),(1370,106114751643782),(1371,1040449175090028713),(1372,8560248627436069265541),(1373,97318121750662),(1374,88515048620092),(1375,8523265057397478129798),(1376,1013430327178879174),(1377,129208187412678),(1378,9445872507302671352016),(1379,1148557008972873936),(1380,9445602264932320223377),(1381,995382389537726610),(1382,106115422937242),(1384,8523427187535362990246),(1386,968375087236694169),(1387,1139539910891774092),(1389,328785314464317460),(1390,119859250946199),(1391,141304223744096),(1392,128655344099495),(1393,531457195314110505),(1394,1062962223813861533),(1395,9445795929614049476777),(1396,9445795942808658911401),(1397,869299194036486193),(1398,396363501956268057),(1399,8117490725474308169876),(1400,968378385771602073),(1402,3136275277845557878804),(1403,101167352037439),(1404,968378385838825625),(1405,3726656682439263985684),(1406,3726638667490998689812),(1407,3726679202636424093716),(1409,29319956425911907836411924),(1411,6789181034780523896965),(1412,8191327264457341788313),(1413,968375087236694163),(1414,463906499706937385),(1415,101167351906367),(1416,414379000178352148),(1417,1040435979876753577),(1418,4353724367810517680166),(1419,1139523417479159965),(1420,139099764457516),(1421,1004422576154566802),(1423,69823350923290),(1424,1139532766213791901),(1425,16912810029),(1426,869292046472691846),(1427,4353895527688249614374),(1428,391847256133091353),(1429,50583441154067),(1430,55616823408919120069165201),(1431,414379549934452756),(1432,1582191373794443236556237485244420),(1433,553993337607725076),(1434,1071984270166909129),(1435,255045572327589054522597621764),(1437,46731391868936),(1438,31435650374687562276151304),(1439,855784545856962697),(1440,64874877337622),(1441,4362559508),(1442,10256772556582583205911),(1443,9445602264933327020201),(1444,140203303690438),(1445,3246874668697624141832),(1446,995403825450491986),(1447,87045795246994351309627408),(1448,4353710854812276760623),(1449,860279345967980594),(1450,14351864145614343290884),(1451,8117346601489669456017),(1453,4353868500592994476102),(1454,140203236335782),(1455,905324691513983121),(1456,15503581353),(1457,1040434329870999715),(1458,842269898952695948),(1459,131403183644834),(1460,65289926931165901346029623),(1462,9445602264933326987424),(1463,9445602264933259878560),(1464,1040432130579177622),(1465,102265050898493),(1466,1026932878649893005),(1467,4353827965997123420182),(1468,633895425966095133300089233584),(1469,62870636635070971071570060),(1470,65289927187904618030112904),(1471,968376734759198867),(1472,1148522920622030982),(1473,292183169190877664491053064261),(1474,116561655046169),(1475,986394433817075869),(1476,1148547113099509926),(1477,15302197293),(1479,869299743725060230),(1480,1035933479626268736),(1481,5571448186699267104850),(1482,995415928669397190),(1483,1076430138118160446),(1484,1076465322825826422),(1485,1062977070777835653),(1486,855785096552505513),(1487,65289927187904618030112916),(1488,4381456084685895986383111464607794),(1489,12550750271),(1491,860274950338150547),(1492,129205368479917),(1493,50583374045252),(1494,9445881512850846253229),(1495,1153027620231053345),(1496,9445881510651353235601),(1497,1013420427010170904),(1498,9445881489759692783776),(1499,1153027619291398207),(1500,64875347238950),(1502,14362787959),(1503,121510733267131),(1504,1148548761762881719),(1505,56629010030633),(1506,7895778485578060464195),(1507,15302230057),(1508,1044931881915711527),(1511,151102985252886795056965713345359145844742),(1512,7969822190145161560087),(1513,1143997876692230165),(1514,9445795925764081000559),(1515,127558718357677),(1517,237708063293524588112805756934),(1518,7969885235041178214486),(1519,7416383839136856023180),(1520,97318390186118),(1521,77378373718300619548393624),(1522,46733271162905),(1523,1153052361323290800),(1524,125354526449688),(1525,125355601100824),(1527,8191327264457341984921),(1528,9445881513400602067119),(1529,12752183431),(1530,995408229403304106),(1531,64986884076261718455615622),(1532,68010268698602296885641361),(1533,64987068390549278136361022),(1534,1825627334083859390163212736544774),(1535,104466155413667),(1536,104466155430061),(1537,69822882498114116888567868),(1538,58337570702943275355152518),(1539,104466155282579),(1540,9445746397716005183689),(1541,292184982690296558075722932262),(1543,633893310382813286000055492757),(1544,140203706007647),(1545,129204428841123),(1546,382836206641291283),(1547,1013416031782543520),(1548,4353823444802960932889),(1549,14647012065088890896390),(1550,1744450644276205706123557501714436),(1552,35666780062882019718651929),(1553,4353927054535982620710),(1554,1062976521021980841),(1555,109961364119641),(1556,50583374045204),(1557,8302025745498272915603),(1558,8043699254927503499411),(1559,77378373727311667429376134),(1560,7121298991500185829529),(1561,869290396399935622),(1562,842273747243442339),(1563,9408902454662380519569),(1564,564568361302013868816759652356),(1565,792728653582803089),(1566,69822948237350),(1567,3394597273063909392389),(1568,1582191373794258791633498526580740),(1569,77380660686673759569330201),(1570,1044936279962468497),(1571,531476438982516743),(1572,46733203972121),(1573,3320801259330159706135),(1574,1053962173263740972),(1576,8117522257819062239384),(1577,1270067323734286354),(1578,1053962173263904832),(1579,8523472958),(1580,1139541013557887076),(1581,1139541013557887020),(1582,1044941228704391337),(1584,3579064689608527872017),(1585,842269349196931212),(1586,140754468700333),(1588,30830265051100522454581254),(1589,123314344747336099095494722),(1591,1338772745269375909803418336673796),(1592,1031419433027993734),(1593,1053962173263822902),(1595,680091923922452488),(1600,574473998380521677947751030866),(1601,48380189507591),(1602,104465885880343),(1603,571993586896374400416123781254),(1604,9445602261084029558918),(1605,980472087565787576298069237766),(1606,436899197540278292),(1607,1153061708245745841),(1608,954852741401976978),(1609,1053962173263708200),(1610,572022030170857531),(1611,46733606739993),(1612,1135009366383534105),(1613,572022030372134943),(1614,999920078253678749),(1615,69827176611919),(1616,235228555994759613458237407236),(1617,572024230804463647),(1618,1115157053444316988857010559924295777032126468),(1619,1744450650320982405170890815881220),(1621,144294679174493007316924108101138809782288),(1623,427891998285537300),(1624,3505277726508231893012),(1625,292768063391211537),(1626,139654956302377),(1627,141304223744064),(1628,292766965087723561),(1630,292766965087592473),(1632,1182062011797446725844367808645153241495027716),(1634,10883876259756947587076),(1635,1947346557157528768147616300138502),(1637,396363501956341780),(1638,1278036),(1639,53332220174368),(1641,129208120172745),(1642,48380659310599),(1644,819722210310119483),(1645,237708063293524588112805699590),(1646,468400752277372933),(1647,140754603065407),(1648,32040076422540174180368404),(1649,3246919713490326421521),(1650,2576059158259565047289965623508998),(1651,3246910701343672049684),(1652,100063477383175),(1654,118479416146543790589607942),(1655,77380661263192244219936902),(1656,50583441154115),(1657,46733271195673),(1659,139104126533676),(1660,51682885672982),(1661,9445746397716005101728),(1662,139098422280216),(1663,140754468700365),(1664,138554170360012),(1665,116559775957033),(1666,1148524020201087126),(1667,531457195313979417),(1668,141304358993984),(1669,4095645585116200509448),(1671,19607695129203419520865495694713159684),(1672,14647012056842553671686),(1673,53332488683599),(1675,292766963879583761),(1676,38387896044061079367925786),(1677,4686022498755333808183),(1678,1053962173263577112),(1680,4686022466316049661978),(1682,1071983718397567139),(1683,571992890830872617),(1684,2109588495269298967992738181750792),(1685,1148544911861424294),(1686,140754603040990),(1687,292185285143085369019565654038),(1688,3136275277845490769940),(1691,4501298320950218342431),(1692,4501537032622934736915),(1693,436899747295649815),(1695,12953501750),(1696,140203236450505),(1698,572010484828954679),(1699,4501537039771236974642),(1700,32644834507276465109377092),(1701,572024230268117079),(1702,633902373489015165746366111814),(1704,3837386668332997222408),(1705,1148541614534877382),(1706,900805694293991495),(1707,1053968771273293926),(1709,8560302678878136598664),(1710,534855080313171294920592531476),(1712,69823350890518),(1713,138550948388987),(1714,128654404575399),(1715,9298014799894762725508),(1716,212947450041573385342862540804),(1717,2109625640120602663034315274764292),(1719,572010483352567839),(1720,436884902009823263),(1721,38387490386846387553165344),(1723,9445602261633785372817),(1724,436884902143983641),(1725,4685909894469522219088),(1726,35667370430758769427931209),(1727,3579091736497542848537),(1728,33249297426088779860983830),(1729,828755251309903921),(1732,2576170576490284032236265043787782),(1735,4353854988144777797702),(1736,1004356049123803168),(1737,7969961822626277163157),(1738,140203236311206),(1740,1067461420562292834),(1741,4353931559784541732914),(1745,6862981524623493185676),(1746,6862981524623493144709),(1747,8560118005452541960325),(1748,65289410742128095838478472),(1749,982961267783963183703075635204),(1750,9335106465118356217914),(1751,12961311746503479386745019325762027524),(1752,455608181404310030357679816764),(1754,436884902009708561),(1756,3914960668636651497293875316981847),(1758,8560329690575329017911),(1759,69823350890534),(1761,1582191373794258791636246970105860),(1762,14462814860124271362078),(1764,12961311746503479792573388947372163076),(1765,9445804952208480247977),(1766,35667112131297494145056841),(1767,999920078253449373),(1769,436900846807162889),(1770,140754603008159),(1771,140203706294487),(1772,140203236565190),(1773,9445602257235738861721),(1775,1040457421427155113),(1776,631420150498008126055739801686),(1777,125356808290349),(1778,139100704571450),(1779,69822587350213336656715910),(1780,129208187412646),(1781,17114341551),(1782,1369149815346544656),(1783,14647169694372840128516),(1784,9335097460119601258665),(1785,140204712976574),(1786,1040435979809530009),(1787,4353900032388126613551),(1788,980477830959744093445263982598),(1789,102815948365981),(1790,7969822189595405746312),(1791,8523220017553987543176),(1792,65288746528717261757423752),(1793,20936923117559486195339417478492135430),(1794,905320293467226151),(1795,1153061707843117231),(1796,140754468831325),(1797,968391031162069145),(1798,64382716314359581811826824),(1799,9445881489759491326086),(1800,32644834507274265884655636),(1801,999920078253367443),(1803,16979951784),(1804,8117553765421515694142),(1805,9335124485565656342697),(1807,55616971036922052636377222),(1809,1040432681274597526),(1810,129208120033446),(1811,1153061707440677054),(1812,8117526769666905841817),(1813,117658147291287),(1814,11274977320),(1815,8560194574893215719569),(1816,8560194574893215719577),(1817,1144045712898310318),(1818,56524071293054690715107462),(1821,8449514110450958409861),(1822,9445602263284059660464),(1823,1153060608600146093),(1825,1067478470241067140),(1826,1747441190741540880),(1827,8449545644995675234437),(1829,14647012056841010069508),(1830,138550008324155),(1831,65288783381669163501232261),(1835,1148519072331587753),(1836,12349530247),(1837,9445881514501187780822),(1838,5903665253400882323589),(1839,1153061708312830135),(1841,1947304460244021115265403127529478),(1842,101167352037535),(1844,31435650374687562141933576),(1845,8117409651884117090444),(1846,3579082729848782200849),(1847,999917328065290387),(1848,1071984270166532259),(1849,77378373740823015798841478),(1850,1153060608667132061),(1851,842274297670394025),(1852,8117553783565471350924),(1853,8153915797474005032980),(1854,1040457421293019305),(1855,15906586797),(1856,869297544769233062),(1857,3726638666391285735444),(1858,8560194579841554915473),(1860,1144042962843959422),(1861,531460494117494806),(1862,129205167038618),(1864,76775017658181971420299418),(1865,8486358060652213633174),(1866,8560302670631463493768),(1868,8032074386990134681119709544562694),(1869,139101106503744),(1870,139102986444973),(1871,56628540153878),(1873,38386973792431835131109382),(1874,869299193969320086),(1875,138554371776730),(1876,1787965338701414406),(1877,9371972910221762240575),(1880,1153052362061488304),(1881,1062946280693801093),(1882,130307900031163),(1883,120409275457693),(1885,13540261456164526620678),(1886,572024230804963375),(1887,100066832859181),(1888,140754468823260),(1890,3984965149813551734804),(1891,486444290798067732),(1892,869297544165146778),(1893,414379549934166035),(1894,414379549934632985),(1896,66498447125092136012382340),(1897,38387195193896963911598121),(1898,31435650374687562276347921),(1900,7099155351487940967603626408411166),(1901,125355869667372),(1902,15302230184),(1903,47832917008409),(1904,126459138850857),(1905,71334482607099957166186636),(1906,973048679419169814176044466180),(1908,77380661303740036713791646),(1909,531454995149824019),(1910,1139541013557887021),(1911,139104127631578),(1912,15369666644),(1914,454910297112125465),(1915,140203236073638),(1916,4353679326865300561939),(1917,572013781484757033),(1918,463904850170945558),(1919,5354813653491273922465216791248900),(1920,999917329072046233),(1925,106179065888238398801889620266577150656516),(1927,3246910701343672049672),(1928,1144053408405110880),(1929,1139532215987470420),(1932,16913301672),(1933,1148549307223376006),(1934,9445881501854051991686),(1935,14497276039),(1938,680096875751677977),(1939,16979820585),(1941,1143998427992055934),(1942,9445872507302469804233),(1943,1139532216055365696),(1944,14757638469841804517394),(1945,70730204146716229030150216),(1946,8117540287063193190533),(1949,12886278208),(1950,76473302901278407562469462),(1951,139103254085673),(1952,139654956646526),(1954,1053962173935091798),(1955,125358553333801),(1956,15033761888),(1957,9445881513402145972425),(1958,125908443381844),(1959,14295826504),(1961,963835197349601287),(1962,140203236532439),(1963,8634058123378244501636),(1967,139104127500332),(1968,1876124),(1969,1053965472738410592),(1970,102265050898452),(1971,1148520721598955670),(1973,15436783718),(1974,76776124651994073097543806),(1975,140203236188329),(1976,8560118013149324796040),(1977,15436791927),(1978,1153027620231119017),(1979,105565599793213),(1981,139099495890984),(1982,954865381221605437),(1984,6862918458832794951741),(1985,138550947881021),(1986,138551351525437),(1987,1148557009174143198),(1988,76775423635187974798934142),(1989,1148518521636069520),(1990,9445804952208547651729),(1991,1153052362330144913),(1992,4353827965996116385811),(1993,69822255308815611099938950),(1994,1053967671761666148),(1996,783714856385847430),(1997,4381532844222661455497714086346886),(2000,1153061708313092311),(2001,869290396399902854),(2002,524947030216778343764529938564),(2003,4706091014682797406519399298433158),(2004,9445795942808658911377),(2006,460565986559529553624057397393),(2008,38387748641263419956830278),(2009,995343901865427005),(2010,15369683030),(2015,7895936133009253769302),(2016,828762948629766310),(2020,1134996177076560021),(2023,729669461565677652),(2024,7969961814929762885780),(2025,127006882062505),(2028,756693807639068773),(2030,139654956302420),(2032,15952318138319020976258692068065607686),(2036,16979919004),(2037,2555776747748960717199020103172102),(2041,83019436843093),(2046,139102583029846),(2050,572010484829167638),(2054,1135017064173068359),(2055,35738289020969),(2063,455614528965879823710009999493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292559c561156d 0x2ade3378abb1c5e 0x4a6094816b01c1 0x2aec55b824704d9) (w 0x26544d4416b8cde 0x3f824cac107024e 0x2b3e69383df0342 0x1e9a569c19d004d)) (q (w 0x295256cc5950b4a 0x33943f34af380f6 0x945564b019a2e 0x2c7675b8d00960b) (w 0x64a59cc05304bd 0x6525acc17115b2 0x81c11e4b6b93a6 0x724645420786ce))) (q (q (w 0x2e960d08bda971b 0x1e9a5ddc3710321 0x3225e5ce6b0106 0x164c454405b80b6) (w 0x2f663558c72979b 0x2fb62d186ab0e61 0x303600b800f1e65 0x24d229ac53515f9)) (q (w 0xdc66d49358392 0x2b3e567874095fb 0x3f2458e85a515dd 0x7ac4798dfb1752) (w 0xe1445a8893042e 0xf5c22f8b3a95df 0xe5c577854f1602 0x21ac4c78963072a)))) (q (q (q (w 0x1c8c37c87ae9603 0x200c4e047af8e42 0x2b4c4f148039386 0xca24e0cd6107be) (w 0x2b4e07489c3862e 0x164c44c8ba91151 0x216260fc5a70b46 0x12366038bff091a)) (q (w 0x43a627c06704d5 0x12e45ba410f859a 0x317e34d8ea696eb 0x24722cbc5010b2d) (w 0x179c1e7491d8c36 0x2ee60a78bb8879f 0x3d2a4aac14f12a9 0x1c6c5934c678eb2))) (q (q (w 0x31a601e8c68964f 0x383a4e6c71b1399 0x53c5a04c6d8eb6 0x31d60a78e8a9683) (w 0x3ec263cc0131c3d 0x193c3704c7b8e2e 0x1b86004901e8c9f 0x261a638c00918e1)) (q (w 0x396471a43ef87de 0x184e2028612930f 0x2aca0a5c4c50295 0x131451c4ab38ad6) (w 0x31f61a88fa69473 0x302a379c6f317f5 0x396439c4bfb8e36 0x2f3e2658bce8e73))))) (q (q (q (q (w 0x2da2558ca211561 0xdc22f4b69829e 0xde01b844c88bf 0x1cc2226c38108d9) (w 0x31ea236c4b10966 0x1c7432744b18a66 0x302e0788ee48c9f 0x9a396c71d0e59)) (q (w 0x8842264027864e 0xf740578ba4889b 0x15845cf4ba587be 0x2a7419b4b9f81c6) (w 0x142a63dc1a70346 0x81c61e44198832 0xcda103c3190e4a 0x31fe0ce8ca30df6))) (q (q (w 0xd3a645c55f0889 0x1ee44104ca98496 0xb0c33d82070d6a 0xc6461e8a9f0e7e) (w 0xf401d8630840f 0x19443258974807b 0x20862b08fd08f73 0x92c6438067130d)) (q (w 0x16643d34ab39566 0x23864708c878b56 0x1da656c0ff1c9d 0x28c39a40778096) (w 0x1342051c439029e 0x1cec31647358d46 0x32fe3b98f309977 0x19a403184291d29)))) (q (q (q (w 0x2bc45898a889987 0x2a262b5835500da 0x3802664c0ff1e69 0x19bc6f84cd183c6) (w 0x336e5ba850e99af 0x662672c6a50dd9 0x53c0244ceb8202 0x23ee38c88fa99eb)) (q (w 0x2eee03d8bbb1875 0x18925b5c08316d5 0x28242c24c3b8d3a 0x1a041bc4d0d8a5e) (w 0x39406981388d03 0x129472285f29a2b 0x348e2df8d7e9a3f 0x137229fc53f140d))) (q (q (w 0x2cc2503c5f3094a 0xcd419b8239046e 0x25dc6fa88c49a67 0x34d632586590cae) (w 0x34f657881271d25 0x2c4c4d480a31375 0x23542a5835515e2 0xe1469a89791602)) (q (w 0x350e1c688931252 0x183c21c8cbb0fdd 0x2c4c4cb899d0a82 0x87c465835515e2) (w 0x350c444896f1a6a 0x123265dc3850e1a 0x8fc46c889b03d6 0xe141118cbb10f2)))))) (q (q (q (q (q (w 0x235211fc9b70726 0x24a4246ca891602 0xe4c487838d070a 0x2a2410f88ca9977) (w 0xe4c1c28cbb120a 0x8fe4db823f1126 0xf4c00088411111 0x26a265dc70d0e66)) (q (w 0x104446a8bab15e2 0x161c1c289791602 0x12344498cbb047e 0x24a44498cbb070a) (w 0xe4c48789b7071a 0x10443a2423f933e 0x3adc44c448d8a96 0x3b0439886a318b6))) (q (q (w 0x1d7c1118c1f1a6b 0x29a260fc3851976 0x307c11f4a698ebe 0x13447608c58983f) (w 0x22c43af85a71d6e 0xe1411f8c1f1a87 0x88c46d4c1f9976 0x1d7c44e85a718ca)) (q (w 0xe3465d8c1f124a 0x24440423f847e 0x76c6804c1f8022 0x5b42d28e7f17c2) (w 0x1fc0c8819902ea 0x37ec7e48b591146 0x21b445a88f303d6 0x1f040ec41dba01e)))) (q (q (q (w 0x14dc05147c185d6 0x2c4c4d489791376 0x23541aa8af11512 0x1ec11188f28147) (w 0xefc05284f116f6 0x7ac43680a3077a 0x300c4bc40a391aa 0x28c32586571376)) (q (w 0x28e46a83dd05b6 0x25e4030899502b1 0x2acc55388a31376 0x296c6fd8fc916b2) (w 0x23540f583550146 0x32ec0ed886d116a 0x28e449870d047e 0x24a439280810e7d))) (q (q (w 0x3e1462b83dd10d6 0x32ec2f383d30146 0x2064db870d047e 0x21da051c66f0dd5) (w 0x21cc2d38c650446 0x32ec44781db8ebe 0x22c17549958102 0x2d543d287bd03b2)) (q (w 0x2bc10a82270446 0x1ba20ecc3dd07be 0x16e43a186ad1ebe 0x71c533860b0b26) (w 0x1d7c1ee83df05b6 0x238a175c4eb0ad6 0x1e963af88a50e6a 0x88c41b88df03b1))))) (q (q (q (q (w 0x1cc42688bcc954f 0x762559cbed085e 0x2a9c39a88a1105e 0x38420ecc75f0bce) (w 0x2a9e2a58657064e 0xc9c2854bcd8822 0x1a1c39885871807 0x10444a281d9179a)) (q (w 0x1e920ecc75f0a96 0x2262175c22305d6 0x13ac534889719ae 0x76417583810f4a) (w 0x20411f8cbb043e 0x403c47742eb932a 0x1d7c45885a718ca 0x1ebc5cf89a48f4b))) (q (q (w 0x6840ce8ca319f2 0x152c1c08e6307be 0x29a4632897511de 0xd5445881eb0b4e) (w 0x26243af87a511a2 0x2654175886312b6 0x8fc65d85e70102 0x76c44940818e1a)) (q (w 0x31fc7f041db9976 0x315c3868d2707be 0x12b428242eb9442 0x1d7c39a47a58c46) (w 0x29a40ec88fe932b 0x76c65d889b121e 0x76611f8081043e 0x1cfc65182b90f81)))) (q (q (q (w 0x263c4e047c1815e 0x29a6386886b12c6 0x37ec7e48b591145 0x1a1c157807f1f06) (w 0x2a425cfc1eb0c9a 0x25546fd81071f92 0x23cc45a806d1f06 0x2d6454188a29523)) (q (w 0x36fc6fd822b1f92 0x2e7c4dd86651f06 0x23cc17f8a9112f2 0x235445a81eb0702) (w 0x87c0ed8cbb14d2 0x398a0edc1d9047e 0x315c38683df18fe 0x2a0e2f38a699442))) (q (q (w 0x2a460ec823f1976 0x1d7c45c8735112d 0x1bec5a88bda8e6b 0xf7c05787c118fe) (w 0x1c345108c5707ba 0x87c65d85e71522 0x2aca0ecc1d9047e 0x22743e0c6a305fe)) (q (w 0x1cd43af837b1132 0x32ec0ed821f0702 0x3a4475b4a9183b2 0x236c62d8175193a) (w 0x169c6328ec10e62 0xe043af837b1522 0x1ccc1e981db03b2 0x26dc0ecc0811976))))))) (q (q (q (q (q (q (w 0x23bc1c08a6883b7 0x76c3af85a718ca 0x242c11f8cbb0bce 0x2060ec88b10102) (w 0x88c4cd41d9933e 0x319211fc08103b7 0x179c11f88e91532 0x22ac65d81d90b4e)) (q (w 0x108461d40818102 0x8fe382808083b3 0x14dc4014a699126 0x2c4c4d489791376) (w 0x243c1aa8af11512 0x32ec1c983850e1a 0x47c3da480394d2 0x11455d8a3d04e6))) (q (q (w 0x1b450f8cd11ee2 0xd54335856b1986 0x26a407188208f6b 0x6746518cf90f5e) (w 0x263c2f38bdb174a 0x1c341ef886b12c6 0x152c1ee82e705be 0x32ec1aa87b512f2)) (q (w 0x20864018a690102 0x243c65d88031505 0x8ac6df48219042 0x1b43da8a23121e) (w 0x1f6c45a47b585fe 0x263c4e0890f06aa 0x1ed4386886b12c6 0x32ec401882111e6)))) (q (q (q (w 0x23623daca690102 0x1ed459147db9bf6 0xe3457789289007 0x1ac449448219976) (w 0xbac567890f0e4a 0x32ec2f388b51042 0x2354435898f0e1a 0x20448e886d0f6a)) (q (w 0xbae11f880311e6 0x2f5c3dac4b90ff1 0x19ac34f82ff055e 0x30aa3fcc8d514b6) (w 0x228c3d389a90b0e 0x10a42108a2d0a16 0x37ec3348bd70816 0x1d046858cc69007))) (q (q (w 0x2c040e483db0e7e 0x25e432d805315ea 0x3bc67187af1006 0x263c4b1886b116a) (w 0x1c342a788410bce 0x20863828a5b1f06 0x1fe407788031169 0x1c147c18a5b1042)) (q (w 0x1c342a788410a02 0x200c280870a9007 0x287e268895c9043 0x287a541c21f19ed) (w 0x20841c08a830ebe 0x964401870d1082 0x18446d58804943f 0x332c670841b0b1a))))) (q (q (q (q (w 0x1d0470c8aed1d9a 0x4cc28083ff01de 0xe1475b441b8aea 0x1f0220dc1750836) (w 0x106c62d47c18ebe 0x169c26887af1d82 0x1f04477889911ca 0x3bc2f3870d0ebe)) (q (w 0x4cc280854f07fe 0xe0464187350837 0x153c420882101de 0x200e50f88030e1a) (w 0x3ddc410c99514c9 0x21041e988031f06 0x2bcc0c948038e1a 0x2a0e0ba8a1f832e))) (q (q (w 0x82a4c5ccb11315 0x1ac064420b8482 0x1cfc4c587408483 0x26540a6498b8e1a) (w 0x210414c8735043e 0x2e2a39ace170e1a 0x331c3a04a898e0a 0x2102548c70d0f5e)) (q (w 0x2a6639a870d0f82 0x106e41b87050835 0x106c11187051a85 0x1cd43868841070a) (w 0x320c5484ab39532 0x106c16f80ef07fe 0xf741ef80af0392 0x4cc54c8ab318ae)))) (q (q (q (w 0x153c42085e70a02 0x106e39a88030e1a 0x9e618f8279153d 0xc7e44e89951bc9) (w 0x210420d8735992e 0x2ac59d441b8e1a 0x2c146d78b8d07c6 0x1f9c3a28315004a)) (q (w 0x200c435896301de 0x2a462a7841b131e 0x262a1cbc397072a 0x3bc17082df0f5e) (w 0x72443589631522 0xe5c1ee83df015e 0x263c40188410bce 0xe5e386854f0836))) (q (q (w 0x22bc4598f551159 0x1d6453d441b916e 0x106607684189007 0x28324c5c6831ac9) (w 0x14a2548c95310b6 0x20a42e98a7b0c02 0x2a664e98009008a 0x363a508c5831421)) (q (w 0x74c6674ab38e22 0x902577c985159f 0xe1440142419576 0x27562dc89d49007) (w 0x1d343a585d71e35 0x16943b84af38eb2 0x26045484b0193a6 0x18bc228843a9523)))))) (q (q (q (q (q (w 0x67c67344518c6a 0x2d460d684668c6b 0x2d66654835f14dd 0x2e7e29c85111ea5) (w 0x2b9618286a515c9 0x2f6e274830519c9 0x8a24fcc41113f1 0x176459042298b16)) (q (w 0x22d42d289b09857 0x1d4c36a874a9877 0x32c627b85069953 0x1d3265dc5870211) (w 0x33e42dc8cc38ea6 0x33467f98348998f 0x242266bc387121d 0x25a2671c923070e))) (q (q (w 0x2354273c4e705fa 0x1fc22f8b1d014a 0xa0c0b68a091532 0x2ffc6b38b3b0516) (w 0x26441b98375180e 0xf4c099832907ae 0x263c43680ef070a 0xc441c8838f0a9e)) (q (w 0x25a648783871252 0x153c077888717c9 0x117c32f88d4910f 0xdcc1458b3b163a) (w 0x26c40e983291322 0x3bc1c283d312d2 0xe441c7854f131e 0x4441c389290622)))) (q (q (q (w 0x25a645a890f110e 0x2cea401c8031351 0xc4c15b86351c06 0x74c672c32907c6) (w 0x3bc1cb88031362 0xcac2a7898f10d6 0xd2432f835e9007 0x2ea458e8139020e)) (q (w 0x4cc1eb8f851322 0x107258ec38507a6 0x26ec31789cd0c3e 0x15dc67c810716b2) (w 0xadc1f181d30b1a 0x1f5c1d482c50582 0x2c145aa87d1100a 0x24a43a28ccb004a))) (q (q (w 0x1bfc1898315062e 0xf4c0998329165e 0x258c4358385072e 0x53c27a8b510656) (w 0x2c7440180ef0a9e 0x22d44b4854f01de 0x18dc31d8da68753 0x17f430084450332)) (q (w 0x1d44297852b0abe 0x1dba2feca7b0ba6 0x29475b8e7f17c2 0xdd40b683730506) (w 0x29c00e8c388c03 0x3d8c052848f0e0a 0xa1c0ba816d02e2 0xdcc1ba828b0506))))) (q (q (q (q (w 0xe0445788ed10c2 0xe44443810b17ca 0x29f44848ce3071e 0x339230fc3850752) (w 0x1bb231bc0ef072e 0xd3c1af826704c2 0x217c31b47d18692 0xe141d48a7d130a)) (q (w 0x2b947b147d78656 0x248c5478ba91d6e 0xe041bd88af11da 0x29f4430861f0fae) (w 0x18da30fc3850752 0x187c5f28549199e 0x29c10a8b308a93 0xdcc0b68283014a))) (q (q (w 0x1f5e1c7838514ae 0x3d9c74982611d65 0x3822401cb590692 0x176435d85f118b6) (w 0x1d4c3a6874b0b72 0x187c2a4838112d3 0x18da2a4c3a9070a 0x15244c0885b17ca)) (q (w 0x254c4c087d68c3f 0x1c144d2801d0012 0xe146038dfb1052 0x200c75b8f3c90b7) (w 0x41c42d89071752 0x37ec60388290272 0xdec45688eb1242 0x4cc2a4861f0702)))) (q (q (q (w 0xea4077838507a6 0x11446f989ae8a93 0x1e5c3f2811b0276 0xb1416087730ef2) (w 0xc5c57687d3004a 0x1c041888313062a 0x217c4c283290dfe 0x724077814f12ae)) (q (w 0x15241eb81d3039e 0xe141d483970a9e 0xd3c5f68d648393 0xdd43418e2b1e8a) (w 0x2484713874b06e6 0x2f9419489070626 0xf5c0e4875514fa 0xe14099854f0a92))) (q (q (w 0xd7a0e4c3a901de 0x99e1a4834f04ce 0x18dc26384c91565 0x2f940a78b9f0a72) (w 0x18bc64b8fea88a3 0x1c14485864b0c1e 0x1d2c57986ad014e 0x13d45a88b9f072e)) (q (w 0x20f44808539029e 0xea41c28df3121a 0x262c4f845499212 0x30dc579461f8d46) (w 0x1f4c2368f628fa7 0x1d2c35d861f0fa2 0xd7c7b3826104ce 0x160c1ba461f94de)))))))) (q (q (q (q (q (q (q (w 0x187e3a68bf30c3e 0xd7c1308eef186d 0xd241a7826715e6 0x325c491426197e6) (w 0x1d2c35d82610fa7 0x16e428d81070c3e 0x13d40a785390e9a 0x1f4a130c13307a6)) (q (w 0x4cc30f82610b9e 0x16e428d810707a6 0x13d40a785390e9a 0x114622881c884c3) (w 0x34d23e9c75318c9 0x1f4c53248038ea6 0xe0458885871006 0x7241d4838508a2))) (q (q (w 0x1d542a4445181de 0xea419483111212 0xf5c0e980ef0392 0x1d4c30f454988a2) (w 0x200e0e983d30266 0x41c401831f1245 0x20142c6857719f2 0xffc3a28ccb160a)) (q (w 0x15241948313165e 0x2e7c22881d307ae 0x4cc0e484f50a72 0x3bc0a783850a02) (w 0x89c3eb41c98752 0x22dc194838111ea 0x26e444380ef0622 0x24441c3892b0e0a)))) (q (q (q (w 0x26fc4b388711326 0x25ea18fc1c9072e 0x1a6c4dc8c091d8e 0x1a843498f890d0e) (w 0xea61cb81c9137e 0x24aa228c1d30c6d 0x13444df4549992e 0xe5c45b83970392)) (q (w 0x7241cb89b30392 0x264c43784508b1b 0x11462a783970392 0x11444d980ef0751) (w 0x163439783970392 0xe5c4df832b08a2 0x180449543a98392 0xe041bd88b711ea))) (q (q (w 0x21c41c2831f0752 0xc7e0e483971356 0x26fc5f2845115bd 0xc7c1d4c3970392) (w 0x22dc30088f4863f 0x325c495831f0702 0xe5c0e48871070a 0xc7c0888886863f)) (q (w 0xd3c3558d648c6f 0xdcc75a8e2b1d12 0x15243ebceb706ea 0x14441c28133116e) (w 0x26fc31b8911063e 0x16322a4c3970392 0x18dc22885490752 0x25ec27184c08753))))) (q (q (q (q (w 0x3bd474485870816 0x2ea45478ecd15da 0x24ac3eb8eb71536 0xe041bd88b711ea) (w 0x1c1431b89b91222 0x144427a85390752 0x7244df8871063e 0x7261cb8133070a)) (q (w 0x165458086bb1bc1 0x33ea18fc9d30ee2 0x72442643a98b4a 0x1a7433486e288a3) (w 0x138e1e083468983 0x241a29cc1ab0b91 0x2f9444d454997ca 0x18de03584768b1b))) (q (q (w 0x31623ebc1b50795 0x176468648038d26 0x174c4ff8f8690b7 0xc4418988f6910f) (w 0x3e1c16b83ca920f 0x29f42e98887036a 0x27c676f89a2910f 0x27fe64b84511245)) (q (w 0x14aa53ec55f17f1 0x2bca54dc52f1916 0x13bc5734ae59702 0x243c3aa89089603) (w 0x27c64f88908960b 0xea43b885951f29 0x22c443289d31e3a 0x375c36185d30eb2)))) (q (q (q (w 0x1dc67aa8a9a8753 0xf0464c87050751 0x1d643a68d2d04fa 0xc7c2c643a98ba6) (w 0xc7e36180a50eb2 0x1f9c09d8227006d 0x153c32589df043e 0x249a2c6c0ef029e)) (q (w 0xc7c1e0858d192e 0x29405389550752 0x1b0c0df81070082 0x375c3a68a9b0d5a) (w 0x7242e987591eaa 0x2a044e8431f8a22 0x319447643a9814a 0x153c59785870446))) (q (q (w 0x1c144d6875301de 0xc7e228831f1362 0x18ba2c6c3c113fd 0x16e4356851b190a) (w 0xf724ffc74d0e96 0x7244f84a9b856a 0xc7c2a449f188a2 0x8ac5af88ba8a93)) (q (w 0x183c47f862f043e 0x1ab448685350c96 0x3bc3a58df315e6 0x9f41e9813306b6) (w 0x3b7c582883d121e 0x11444f881c90a92 0x2ada4f8c31f177a 0x27ac45d83c3078a)))))) (q (q (q (q (q (w 0x1f9c10f8535120e 0xf4c099835b01de 0x152476f883d04fa 0x187a29ac9f10392) (w 0x248401b83c118ee 0x1f9c64b821f044e 0x3bc2a783d30266 0x2b94053875912a6)) (q (w 0x11444d1885d0a6a 0xc7c4d48705134a 0x16e45c987d0806f 0x4cc713874d18be) (w 0x13d40a7854f07a6 0x14043858759006e 0x14d44368ae509e2 0xc7c1e08c98863f))) (q (q (w 0x1144130431f8a6a 0x152629a8759006e 0x15241e08c971249 0xc7e29a831f0e0a) (w 0xc7c4d687051361 0x98429a431f88a2 0x1c2c3a9803708a2 0x986280831f0c36)) (q (w 0x140430d87350e15 0x14d418f82610782 0x183c2c689fe84c3 0x53c29a854f0c96) (w 0x1c2c3a9803709ea 0x984280831f0c36 0x26bc2c68df2806f 0x186c3858261006e)))) (q (q (q (w 0x114429a8501063e 0xdc1cb89be806f 0xc7e11188f484c3 0x26cc38289b9132a) (w 0xdc1308451116e 0x1740194037872e 0x9862ec852a80bb 0x301c3d383c316d5)) (q (w 0x292228c17115b2 0x2e40c9453593ee 0x174c3b84549832e 0x274c17e8bba8b1b) (w 0x165424f461f814a 0x14bc42e47358b4a 0x173c4bf4771808a 0x41c2fe89a88fa3))) (q (q (w 0x359c03f89551dbe 0xdc48789910392 0x17f61e9813306b6 0x2c1c30f84510205) (w 0x26a411585d312fe 0xf0c0998edf1772 0x17f44368a81078a 0x1404099890f06b6)) (q (w 0xdc1e989910392 0x3c03d84e688a3 0x2a3c75b8d6713a6 0x11441e08a851752) (w 0xdc43683d31322 0x2ee4115823488a3 0x4cc487835b046b 0x139e07781c907a6))))) (q (q (q (q (w 0x74c27383c10c01 0x26442a784511362 0x114601b886d07a6 0x139e0e48cb31a1d) (w 0x17f6188814f043a 0x23544b1898f121e 0x2b6c4bc461f88a2 0x38ac2d285d314fa)) (q (w 0x359c4e9800f020e 0x2a3c5378eb706ea 0x187c1e08a851752 0x2354436899101de) (w 0x4cc228835f006e 0x3c9453745a587a6 0x16944d885fd121e 0x258c22888d506be))) (q (q (w 0x32641e98133131e 0x4442c688ac88a3 0x114445a458d820e 0x1f441c08f5e88a3) (w 0x2ee22d2c75309a2 0x2aac1c089d7056a 0xf8409c813f021a 0xdc2a78cd50392)) (q (w 0x153c57780ef04b2 0x1f461c088d88c3f 0x1f4430f83811db5 0x114401b87050b4a) (w 0x3bc11384548c3f 0x964759801b1046 0x7c4fc88d08fa3 0x2ee42fe810d056a)))) (q (q (q (w 0x72457787d112aa 0x142c59d8cf105b6 0x115215ac54f01de 0xad4010890904ba) (w 0x3bc59d850b1556 0x161c2d7859b0f4e 0x1d4c4ca86a318ca 0x37ec0e4854f07c2)) (q (w 0x86228861f0e0a 0xcf215ac01f00b1 0xe04476433d842a 0x1aec34245a58b4a) (w 0x1a8c2d2461f8516 0x11440e9875509a2 0x130a268c0370042 0x268c4678c2b0cbe))) (q (q (w 0xe0476f85fd11da 0x13444848957130a 0xdc0e4802103a6 0xe0444c402188a2) (w 0x226c2c6895489a3 0x1a5a2c6c0210392 0x22c44aa8bb9044e 0x169645088a71136)) (q (w 0x3bc11384e708a9 0x22bc45887130622 0x161c45088a71136 0x1d4c35187050e62) (w 0xdc01084d108a2 0x8e420d44e78b1a 0x1c142d28edf1772 0x139c0e781d31136))))))) (q (q (q (q (q (q (w 0xe5c22881c90042 0x16bc35d8c4c8043 0x3adc3a98d350e96 0x2fcc1c08f5f0d62) (w 0x841e08eb708a2 0x99c5ed441b806e 0x28440528c2d01be 0x1d4c3a68583037a)) (q (w 0x134454283c106ea 0x2fcc1e981330836 0x114401080370782 0x89c2c384548043) (w 0x3bc2fe875318ca 0x246c47b8923124a 0x29943828821122a 0xdec2288021006e))) (q (q (w 0xdec49140df806e 0x24844838b2884cf 0xdc0e4837b11ee 0x169c44387308837) (w 0x74c20d82670eaa 0x114401b83d301be 0x8bc59d40df8042 0x161c4928ecd1a76)) (q (w 0x1d4c63281390e0a 0xcac2a7892301de 0x844108a6501be 0xdc1bd803708a2) (w 0x8be2ee8dce81bf 0x37c0e9882104cd 0x3ddc0108451006e 0x8601b83d30042)))) (q (q (q (w 0x26ca06fc2271bdd 0x72411a4267932a 0x84488854f01de 0xf4c099835b072e) (w 0x74c3e089b2846b 0xe0447a89bf046a 0xe5c01b837b1256 0x22dc43887810042)) (q (w 0x23d41bd892b11ae 0xdc01089bf0702 0x99c47a4235872e 0xdc4df88b70702) (w 0x2cea010c3970042 0x840e98d7904ba 0x354a010c1c9046a 0x8043b340378ab2))) (q (q (w 0x8d61258d2a8393 0x97608385b90a3d 0x26a2133c5991cf1 0x13c05a43978222) (w 0x106e34e86ec816b 0x275a228c021133d 0xf7c055838f0722 0x1ada22ac13d07c6)) (q (w 0x188a268c4cb1d76 0x67c78744e78952 0x10e432886308b1b 0x3e8c00045a58e22) (w 0x6ac4aa45dd83ea 0x1a5e33582748bfb 0x2d22358c04114e9 0x19ac3e647818cca))))) (q (q (q (q (w 0x1f3607c88e08f83 0x146c28c811518d1 0xd9c15f873e8fa3 0x3cbc49b4821873e) (w 0x173c7c3482381de 0xda40d38740910f 0xeb460041a78742 0x23860cf8afc8743)) (q (w 0x2702488c7071125 0x244453449158726 0x254e2df851e9223 0xce24bfc4ef0dd5) (w 0x33d44a1425b84b6 0x1d340de83749383 0x2ce24e9ca810752 0x3b461f46558caa))) (q (q (w 0x88c512827493e3 0x13c0e8813c93f3 0x284635f8e5e93ff 0x8f2534c7251a35) (w 0x107c7ab4a758f6e 0x8043dd4a7d884e 0x30f454f873f019a 0x2084011839d152a)) (q (w 0x80c067827e951f 0x2a7c1b4873f0cf6 0x462067c8210046 0x46619c83350352) (w 0xfec1f981f31475 0x1dac025845a953f 0x3b54506878709ae 0x486090852c8097)))) (q (q (q (w 0x53c18987250e05 0x3d407d8fd889af 0xbc25c84349557 0x2b962c18b1a95b3) (w 0x14b2577c66d1735 0x20a1c1530286 0x53c2938ac10bb2 0x2904404815e9583)) (q (w 0x15741aa81271c16 0x199c138415f80da 0x1b0c3a8480980da 0x14dc5594af38b72) (w 0x270e07289c295fb 0xce416281130095 0x1bfc30b86150de2 0x16945ad86330b82))) (q (q (w 0x1c44119843917f6 0x107c714404b8cb6 0x1ae4372441f8b56 0x265445945ab8cc6) (w 0x14ec26d85ee960b 0x1a4434e800e8a77 0x2c1e03f8cea8d3b 0x53c1c38d71004d)) (q (w 0x2cb47c54b1b86f6 0x3e2a58ec355023e 0x2ce61aa8243189e 0x209c6d2806105a5) (w 0x28c2169c3551672 0x2d461fd83f5076a 0x29ea5accc331165 0x271253dc3b10eba)))))) (q (q (q (q (q (w 0x43409c86350342 0x25c04f81fa8c6b 0x6f60de85e083f7 0x11ca507c725141d) (w 0x355a0abc47702ae 0x2b5c3e984970b5e 0x301c41389bb00fe 0x249c22688f11bf6)) (q (w 0x9c58d8385071e 0x22cc448832901d2 0x26344af88670042 0x2b5e6b88311029e) (w 0x267258dc2231369 0x26f456b8b6b9ed6 0x257c433891495af 0x2b5e56b814f131a))) (q (q (w 0x3c2a5c9c54716d5 0xf8c0d480ab003e 0x74c09c813f07be 0x200a09fc329062a) (w 0x1d4c39882231d6e 0x37ec4dd858711e2 0x3ec4ce88270a0e 0x22cc07180fd01ea)) (q (w 0x249c1e0813f1122 0x38c1948b430e02 0x24344c6895f10ce 0x23c2413cb9315ae) (w 0x16b463287051636 0xb4a5c9c9bb0ea6 0x88c46988f1163a 0x26ec38289b51dc2)))) (q (q (q (w 0x209c56b890d05b6 0x1c144da42d39166 0x2b4c06f88279376 0x26724dac95f10ce) (w 0x73474c89b51726 0x219c49382d307c6 0x6f2169c8b3131a 0xdd43a68eb71a7a)) (q (w 0xb4c4dd83c10ea6 0x2b5c48685e71166 0x22440108b6a837b 0x1220dec9bd037a) (w 0x53c0de87331ed6 0x355a024c3d30bce 0x1f4c2cd85af0c3e 0x1c1c4ce8841137a))) (q (q (w 0x22cc49388f10d46 0x53c4dd837b0702 0x7166da81c4837b 0x1262f381bd0091) (w 0xdb20dec14f09fd 0x90c13642d38626 0x187e030827489ff 0x19bc3758e331601)) (q (w 0x32224c6c4ef012e 0x12449f88b310d2 0x2b5e3b089ba936b 0x26d6024893f136a) (w 0x24fa103c39d040d 0x23c256bc04915ae 0x267411185ad1d3a 0x24fc19480ef1166))))) (q (q (q (q (w 0x81a5b5c8270092 0x7cc52f89bd0e4a 0x2a7c1f983fb124e 0xd5c12c814f10d2) (w 0x24fc1848b6b1122 0x243456b83110092 0x33ba103c9bb136a 0x2d6449f490d94be)) (q (w 0x355a4dac8690092 0xdcc14782d11d62 0x24fc56b83091d6e 0x1af46ab49bd8092) (w 0x1a8c2cd85af0dca 0xdfc4dd88f118ca 0x26d40fd89bd124e 0x2b5c18485e707ce))) (q (q (w 0x24fc1ab866f040e 0xd5c54f41fb8092 0xa8406f87ac8d7b 0x3bc2088ec5128a) (w 0x1af44488f6b133a 0xc244af886706c2 0x81c41386570aa2 0x21a4024893f15ae)) (q (w 0x26740778afe8543 0x319444885870b5a 0x22cc4dd88f11bb6 0x209c150892706fe) (w 0x24fc56b82070612 0x1a0c15342a18092 0x166c2d786e51aae 0x26ec4788c650d46)))) (q (q (q (w 0x81c184837f1166 0x19bc024893f15ae 0x28ea103c2a112ee 0x7ec1fb892f131a) (w 0x249c15089771ce6 0x24fc56b8309040e 0x12645988690092 0x209a0fdca3b0a69)) (q (w 0x12602488d3043e 0x1faa103c56316f9 0x37c3e442a181be 0x1b41ab82748a6b) (w 0x3c40128744904f 0x10962b484248e8b 0x5267d181491465 0xdca433c0671f15))) (q (q (w 0x1c9406748918756 0x22ce3928a8e819f 0x23c2469c38d019d 0x89c3cc48f1960a) (w 0x1e662858cb11656 0x26ba493c30907ed 0x1822024c04911e2 0x221c36186cf13fa)) (q (w 0x2c6a443c5930b9e 0x1264dd80490e0a 0x2a7c1fa83071475 0x37457248f186ae) (w 0x24be00c829681bb 0x4c00480111049 0x257e010823e927f 0x2400889779062))))))))) (q (q (q (q (q (q (q (q (w 0x84175498d8026 0x26760f88c1685d7 0x21924d7c70710d9 0x20d410f89b58e0a) (w 0x8441683551377 0x211c41e89af1062 0x21b400980090022 0x20f402180410696)) (q (w 0xd2c1a889ba937b 0x21b441e80430082 0xd5c4dd483d937a 0x26344228a171377) (w 0x20b429485d310e2 0x153c42e8861109e 0x20c429b85470a96 0x2402080110e0e))) (q (q (w 0x14c4022803f0026 0x2f742f8486190da 0x218402280411852 0xb6c52b83e0937b) (w 0x1c144328aab04d6 0x7a443688471f02 0x4140a889e30306 0x26bc021803f01c6)) (q (w 0x20f400980110012 0x1f4c4094151838e 0x244f183810307 0x27f641e80130022) (w 0x2400882230305 0x438288650026 0x161c412886d03d2 0x4c00880090e26)))) (q (q (q (w 0x366c05e4183907a 0x20e459b862d0702 0x19ac6ec8bd70092 0x1044229844b10ca) (w 0x102c2518475109e 0xd6427a8bab0b76 0x7a442e88470002 0x16e426a88250a52)) (q (w 0x26f42f885f501e2 0x54435881831656 0x214c01a8041038e 0xcac022803f1092) (w 0x20c4188801b0e26 0x4c0088009135e 0x217205ec861107a 0x20c40228c290286))) (q (q (w 0x56c07181610026 0x4401f8041017a 0x26d20a1c009135e 0x20a8c0131556) (w 0x5441ab884713fa 0x4140a1858710da 0x2f40ad816101c6 0x1c4c01f8041135e)) (q (w 0x4c0048011107a 0x230c0888b02817b 0x1c2406f8864820b 0xb043bb8849006a) (w 0x271438084fd0672 0x287405485eb0a36 0x18d4082813b0272 0x24c42980350222))))) (q (q (q (q (w 0x20f4389809d0136 0x50e4d78a1c820b 0x27404d809301de 0x3c7c42e8861020a) (w 0x307c00480110036 0x2c42082c013017a 0x307c082818381de 0x26c0a18013017a)) (q (w 0x217205ec093013a 0x1b2205ec0bd1e3e 0x1c14436410583a2 0x14444d7856e88a7) (w 0x117c15a45bb817a 0x1e2c3d48b4f0276 0x214c01a87850efa 0x2f4224855b1062))) (q (q (w 0x74c2dd885d10c2 0x307c0e881cb0582 0x4c00480110036 0x2f44d78572856b) (w 0x1c4c19b8339056a 0x87462042b5907a 0x18d641e884910a6 0x1dc2358c30904dd)) (q (w 0x11a604d804108d2 0x97a364c75b124d 0xcac41a835d15d6 0x1b2423447a9907a) (w 0x11a61c285bb0f52 0xd475486b11069 0x1924021803f1092 0xfd4184835c8d93)))) (q (q (q (w 0xe8c40e875b07ee 0xcc423486c90eee 0xd40048011070a 0x307c085832b10a6) (w 0x1ac2234c83d0026 0x20d4021803f0cde 0x40c2348bb90c6a 0x20f405e89af0ae6)) (q (w 0x21140e581d1038e 0x4400d882503a6 0x307c15a81370012 0x1043b842b58026) (w 0x219410f833c88d3 0x16e46e9886d0e0a 0x42c424803508d2 0x2cec077801f0272))) (q (q (w 0x219200fc83d10c2 0xa6438283830a6a 0xcf64368849006a 0x20c42b98449003d) (w 0x4400d82b5135e 0x4c60f80bd0012 0xc4441e401f8b76 0x5d424f401f803e)) (q (w 0xad60cc81930106 0x9aa234c151003d 0x1040ac84690612 0x7c0f48043007e) (w 0x4c412801f1376 0x32a2234c0090022 0x9bc2178bad0796 0xbfc3a9859b093e)))))) (q (q (q (q (q (w 0x10c01f87d30cbe 0x20f4195809d0136 0x20f438980010b77 0xe3c2264635803e) (w 0xca45698d71004e 0xc4431a88390702 0x20c44248853006a 0x4400d8847135e)) (q (w 0x20f438980130012 0xfc020815906b2 0x18d641e832b003e 0x10c5e18d9510d1) (w 0x3ba232fc83d008a 0x1f4c3a989690b36 0x197c358c3850532 0x2184000809b106a))) (q (q (w 0x4c00480110036 0x18d40e3883d0e26 0x26c358465f803e 0x4400d88610002) (w 0x20f438980130012 0x1ac600f8635038e 0x197c3588d8307c1 0x444238043007e)) (q (w 0x5540e380130012 0x2f605e801f0c6a 0x11320aac38107bd 0xe3c1c8838115a6) (w 0x71c05e883902aa 0x212442980350c6a 0x211c41289af1062 0x4c00480110036)))) (q (q (q (w 0x204a05ec83d08d2 0x44f183810b76 0x211c41e801f0e26 0x54400980110012) (w 0x7c23480bd01c6 0x240088013104a 0x169c436401f90da 0xfdc1818812817b)) (q (w 0xfc0208a7682a3 0x20d410f886482ab 0x169c3988a470d4e 0xdfc43688130ec6) (w 0x40c5a189e3108a 0x245c41e801f01c6 0x26bc00980090022 0x16ee4ca881288d3))) (q (q (w 0x4448b837f10da 0x219231ac0130012 0x20d410f845388a6 0x197e416815906ae) (w 0x20f401f804117ca 0x4400489af1062 0x7c0f886350026 0x6741ef446988d2)) (q (w 0x2d0c0138955033b 0x214c01a8f81070e 0x245c41e87131092 0x18d600980090022) (w 0x18d442284691049 0x11a600980090022 0x2e8a31ac56702a9 0x127c0428edf0516))))) (q (q (q (q (w 0x143c78f84b910ba 0x5d40cc883d0126 0x307c0f885a10326 0x2400888250c6a) (w 0x267225cc01301c6 0x156442e8edf070a 0x18d460f84690972 0x240088845104a)) (q (w 0x7c188832901c6 0xdca358c83d0026 0x1ac40428493052a 0x156442e8edf070a) (w 0x66431a8c1f0972 0x38c04e80930b42 0xc44194882503e2 0x44009801f107a))) (q (q (w 0x12e623488450012 0xe1432e8bc30091 0x3e943b289ef17ae 0x87c10b88651026) (w 0x2ecc0ac8357106a 0x12e44188be5105a 0xca4071882503e2 0x4c00480410022)) (q (w 0x20f4188801f007e 0x10432f44b9908a 0x7c42281f1007e 0x21460a833c8c6b) (w 0x64c0cc84bf02ca 0x2443685a70e62 0x21140f8883d0126 0x7c25c846906c2)))) (q (q (q (w 0x7c42287650c6a 0x21143b2801e8c6b 0x16e460783f48cbf 0x1ac639f873d070a) (w 0x19744278bcd10c9 0x19d4434864114ce 0x1ebc35886ad0d5e 0x114021884910a6)) (q (w 0x20f438988610bce 0x38c42281f10972 0x4400486350206 0x19cc39a865f0a02) (w 0x139424f4675803e 0x54c303860d0b9e 0x19d440e83b107ea 0x11a400986730e6a))) (q (q (w 0x40c00f884503e2 0x18d428080110012 0x44c19e449f8cbe 0x16e410b8cf91026) (w 0xd5c2c38607106a 0x21741fa8c2902a6 0xd840098a7b0762 0x21140f884b908d2)) (q (w 0x440048103003e 0x20f431a80e30a02 0x85c0a8433d8cbe 0x4c1fa8357106a) (w 0x24081884503e2 0x18d432f85010022 0x104c6604151803e 0x213c27a8a2d0226))))))) (q (q (q (q (q (q (w 0x181c2b0856b10ba 0x1d0410085b9195e 0x5441c289551772 0x40c42281f1006a) (w 0x197c28080110012 0xcf443887af093e 0x18d407188531092 0x1c4c430801f0bce)) (q (w 0x2f600f80bd107a 0x5462b380fd02a9 0xfdc1fa82fb06b9 0x24c05e814282ab) (w 0x44412809d0136 0x116a049c0130012 0x9c1c788e11472 0x273421c86510342))) (q (q (w 0xd45f28bb3109e 0x7c2f3884910a6 0xca407187130126 0x26e41e88610622) (w 0x37c1c78b8d08a9 0x4444e1821f0446 0x1c2460f88651dbe 0x214c01a801302a2)) (q (w 0x24fc049801f1092 0x273205ec83d10c2 0xf7c427838513aa 0x20c45f2809b1766) (w 0x4419480e3017a 0xc4400f80130012 0x2e240248093107a 0x204a04dc0450086)))) (q (q (q (w 0xe042d387551c7e 0x4c004801110da 0x2f942b0882c817b 0xdc2e988310a52) (w 0x4405e809b10ba 0x11400980090082 0x24fc049883d003e 0x21b4383898c806f)) (q (w 0xde049803710e2 0x4443683810b75 0x20d2022c0130012 0x2a64135811104b6) (w 0x307c1ad838505b6 0x71c0f583df07c6 0x274021803f0082 0x207418883d30656))) (q (q (w 0x7c49f8045122a 0x214c01a88490126 0x24008883d0e26 0x88c22940098026) (w 0x38c00482b51072 0xdc39a80450652 0xc442348093127e 0x1bb2004c83d003e)) (q (w 0x1b8a008c3090cd6 0x197402440138d22 0xd64e78048803f 0x1b2a01bc6270889) (w 0x189c223403f8c4e 0x10e35f80488083 0x122022c63d0091 0x18fc02440938c86))))) (q (q (q (q (w 0x27632080488137 0x95a05ec6470091 0x189c42541438c4e 0x686331804882a3) (w 0x12212bc6270ce1 0x1984024425b8cce 0xcf63328048856b 0x122125c24b0091)) (q (w 0x1b14024435b8d72 0x111e3608048888b 0x122220c4410091 0x914024424f849e) (w 0x114e31d8048848b 0x122124c2490091 0x2d7402444559492 0x127e5a4804888d3))) (q (q (w 0x27ea25ccc250091 0x2d8402445298c4e 0x18d669280488b77 0x12231dcabf0091) (w 0x2934024463d9902 0x19066ea80488c7f 0x122321ca4f0091 0x37a402446479be6)) (q (w 0x197e66980488cbb 0x12216ac2d50091 0x36f40244661966a 0x19966ef80488cc7) (w 0x122333ce070091 0x2d8c02446719c4a 0x1ac654580488ceb 0x12235ccad10091)))) (q (q (q (w 0x31f402446bf96e2 0x1b163138b908d83 0x122364cd410091 0x3e4c02446cb98ce) (w 0x1dc66e580488e6b 0x1223d4cbb10091 0x189c7b9482d9416 0x20e66f38048906b)) (q (w 0x3a4a41ece230091 0x151402448458c4e 0x21267e980488a8b 0x122313c6271451) (w 0x2c4c024484b9cfa 0x214e7388048909f 0x12242ecac30091 0x23ec02448619bfe))) (q (q (w 0x8d611a804890cb 0x122434cef70091 0x2024024486d9ede 0x1e063c080489013) (w 0x122438ca110091 0xee43a740498b56 0x1c1c41845ab8d86 0x19bc277863691c3)) (q (w 0x228c01088e08c6f 0x23ee383897691c3 0x24562e18ca30be1 0x329a49fcd3f11f1) (w 0x1f6c44d49698072 0x10ac77147db91ee 0x25de16382528857 0x28ea052c0090149)))))) (q (q (q (q (q (w 0x24530498d8012 0x26760048a54932b 0x2f824d7c0091569 0x2452e49b58012) (w 0x26f60048a5e9377 0x2e024e7c0091501 0x2451b49d58012 0x27f60048b8e93f7)) (q (w 0x123a505c0091809 0x2424d448f8012 0x28460048a3c8937 0x101a24cc0090931) (w 0x2459244078012 0x28a60048c2e943b 0x18ea51bc0091575 0x2431f463b8012))) (q (q (w 0x28e60048c328c7f 0x2fda51dc0091911 0x243c84a3d8012 0x291e0048c6c8f23) (w 0xfba518c0091461 0x2436043ef8012 0x29260048f1c8d83 0x3e6a39ac0090e69)) (q (w 0x247d14a4d8012 0x20e60048838949f 0x5aa165c0090595 0x2455b416b8012) (w 0x906004824094ab 0xea250fc009143d 0x2430043a98012 0x29760048f988c03)))) (q (q (q (w 0x2a0a52fc00914f9 0x244e94a618012 0x177600485dc93a7 0x1af2486c0091219) (w 0x240fd46bd8012 0x526004814883f7 0x23c2443c009110d 0x245a848f18012)) (q (w 0xa1c6fd817c8013 0xa7412f417d802a 0x82e146820a94cf 0xb1c0d980c30149) (w 0x13c59e428d87ea 0x2514078861294ef 0x29ee0888a948c27 0x3eb2013c19d004d))) (q (q (w 0x395c7c58a5d012a 0x2920cec355163a 0x2a063708a7d8246 0x2a0e1aa824b1011) (w 0x2b7a545c355109d 0x26640a789b11082 0xfac1a68a30951f 0x1d8449d434d86ae)) (q (w 0x3a721f5c9b1151e 0xc344fe4a8f8b0e 0xd4c54cc3f507f6 0x2aae79f89b0953f) (w 0x2ad61848ddb115d 0x2ade427806713f9 0x2a7c1f983b3149d 0x2aac55a88ce9577))))) (q (q (q (q (w 0x19f255ac3eb111a 0x1044310897317aa 0x142c59982770c22 0x1a8c2c382a70f32) (w 0x26b411188ed1d3a 0x217c4ab89850e0a 0x26341ba46218612 0x6fc0d983f68cfb)) (q (w 0x3bc31041b3825e 0x11c63b41bf8a9e 0x188612580350696 0x26641f581bf1361) (w 0xf2a0dfcf49156a 0x70c4e782c913aa 0x1d2c3a486e51f1e 0x6a3ccc0430593))) (q (q (w 0x2dfc1b882911cba 0x79c3a58e5b0d0a 0x23b200dc9d30d76 0x1a6c4d682230d46) (w 0xb2242fc9b10523 0x26b24abc043067a 0x25ce47687050446 0x70c0ce82cf0795)) (q (w 0x34b400d874b0d0a 0x166c2d78f630d76 0x22bc42f89730e62 0x22344d883eb01c6) (w 0x24ec42089b30042 0x233c4cc814f037e 0x16bc261401b9556 0xf0457844c38b36)))) (q (q (q (w 0xc4418989091246 0x26cc010888d0652 0x26640a7893b1082 0x248c26188ec9083) (w 0x21041bd8381115e 0x1cc42c38c291346 0x6c14889991276 0xfac0df8aab119e)) (q (w 0x814317401b9362 0x6a0dfc6ad0402 0x382a00dc9b10e0e 0x3312148c15f006e) (w 0x30f454a823d0216 0x130e033816087d7 0xc24349835b0dc9 0x1a12420c33d0ec2))) (q (q (w 0xbd43c8485f86b6 0x38f41d58acd07ea 0xcf404e479186a2 0x22be0218748911b) (w 0x26ba467c4410241 0x292476cabb03c2 0x7a41fc49099bd6 0xb1435b492386ae)) (q (w 0x2d7c4fe884e9277 0x1b024b9c24b06a2 0x7cc31d498580da 0xfcc0f989bc9333) (w 0x26b618489a3948e 0x20220f9c1f31525 0x1343bb4809848a 0xaa24d8cd1104be)))))))) (q (q (q (q (q (q (q (w 0x19bc71842a995c2 0x291e08f8a6e9367 0x53c1948027066d 0xd5452340278622) (w 0x15244ce81929527 0x26766f5890c8a93 0x28ca555cab70069 0x51e5278247028e)) (q (w 0xbbe17e82ef0149 0x293a4d1c75b1345 0xa843464a339bd6 0x10ae352842a8543) (w 0x53c00089111129 0x4fc0758dc88d1b 0xf8c1738ccf19aa 0x2ad60e985550702))) (q (q (w 0x847ee870719e9 0x1a541554ab78d1a 0x65c0b681fd0186 0xa2c080807f160e) (w 0x26a41938d5c8187 0x14341c2853f07be 0x23840618ba90b0e 0x232449487cd1bf6)) (q (w 0x23cc00d855503a6 0x267c0a78001137e 0x30e55b868d0042 0x23f40fe80c50855) (w 0x30c2d48d01160e 0x238403f810104ce 0x267c4798dfb0f9a 0x26fc46489290042)))) (q (q (q (w 0x53c000868d03a6 0x2ad2000cab70036 0x35bc42683e3056e 0x258c00083810187) (w 0x1a340e98ab7137e 0x74c06140018036 0x33d438388b48187 0x600088b70002)) (q (w 0x44a087071381 0x2d626d80b48003 0x23520fec39d10c9 0x132c3164267843e) (w 0x1c144c7442b898e 0x14362a08dcc8997 0x2b3a346c39318ad 0x192c21547cd8aaa))) (q (q (w 0x10ae0a784cb1312 0x10ac30784cb1311 0x25f4383898e8857 0xe145d744cb8a96) (w 0x263c62b8ccf0ec2 0x2196383897c909b 0x262432b84570822 0x263c26384c50e0a)) (q (w 0x10ac31f44578996 0x131622b896b1326 0x221c350800f1c85 0x1b43658d5b0d26) (w 0x24cc01088850ad6 0x1d54215825b098a 0x25ac383897d1326 0x110404944c588ae))))) (q (q (q (q (w 0x1b2e38380808997 0x221e49984c50266 0x2706442854f10c9 0x23c40838a951235) (w 0x7dc478c901142e 0x221c360876306ae 0x25ac12d89c100da 0x1b06262842b08ae)) (q (w 0xd5c0fb898511e1 0x115c4b5825b00da 0x286a443c7630856 0x229a478c7630b4e) (w 0x23c4453498583e2 0x229e22b896b130a 0x115c4b5842b12e5 0x2604610897c91e3))) (q (q (w 0x2404453855f0aca 0x53c443888511e2 0x131422b896b0992 0x132c4c048878d82) (w 0x240437c824b0a32 0x221c499868d193e 0x131c0a784c50d82 0x115c4b5825b0992)) (q (w 0xf0432344c58856 0x221403686428d1b 0x115c4b5825b0f9a 0x131400d89330856) (w 0x10ac22b896b12e6 0x18fc42689928c87 0x155441388848d83 0x88c47282fb0d82)))) (q (q (q (w 0x10ac22b896b04b6 0x1b06262801b1312 0x1d8435ec3090d79 0x191c1e28a36909b) (w 0x1d4c3d489ce910f 0x10ac00088870c8e 0x115c4b584c50d82 0xb6c5e48bb88c8f)) (q (w 0x246c1bd838710aa 0x1f34442806d0c8e 0x190c48086c11266 0x10ac22b896b04b6) (w 0x1ffa262c4c50036 0x190e00c8017001e 0x1312323c5471a25 0x1d7c00044c58e0a))) (q (q (w 0xd6c56240018ea6 0x15962b2801a8d83 0x6a3b1c7630035 0x1d7400d41f183e2) (w 0x1d563aa801a8ebb 0x6a3afc75f0035 0x159c00d459f8b3e 0x1d963b2801a8acf)) (q (w 0x6a2fbc5f70035 0x7bc00d45a78b4e 0x7ae0f5801a83df 0x6a2d0c5a10035) (w 0x137c00d47598eb2 0x168e2d1801a89bf 0x6a2cec59d0035 0x174c00d44e589ca)))))) (q (q (q (q (q (w 0x173e2e7801a8ba7 0x6a2e8c5d10035 0x175400d45d78bae 0x17e62fc801a8bab) (w 0x6a275c4eb0035 0x13c400d44ed89da 0x17fe2ff801a89e3 0x6a2fdc5fb0035)) (q (w 0x157c00d456b8ad6 0x15862b0801a8abf 0x6a2acc5590035 0x164400d41f783ee) (w 0x164e2c9801a8b23 0x6a2cac5950035 0x79400d45cd8b9a 0x78e0f1801a83cb))) (q (q (w 0x6a0efc1df0035 0x7d400d41f983f2 0x1836306801a83eb 0x6a301c6030035) (w 0x182400d46078c0e 0x1816302801a8c13 0x179200dc60b0035 0x179c2f045e58bce)) (q (w 0x178e2f385e28bc3 0x16c2279c5e709e5 0x179c2d945b18bce 0x15be2f3856e8b67) (w 0x22b9c5e70ae5 0x167c78940018ec2 0x179e2b48cc88b3f 0x1772305c66b17ad)))) (q (q (q (w 0x1d6c2d545dd812e 0x130627084c08b57 0x283a004c3510011 0x1c6453447a98e32) (w 0x1ffe2b188ce8f9b 0x9020f9c35703e5 0x154c4ff4241812a 0x1c5e38b895290ab)) (q (w 0x29da442c71b1b99 0xd4c47645538aa6 0x229e1ab8aaa910f 0x31ea0a3c357028d) (w 0xec63748cf8e32 0x143638d850c91db 0x69a0cfc19f18fd 0x1c9441041a78e4a))) (q (q (w 0x1f4638f87d09043 0xa6a3f7c7150fdd 0x1c74699429b8e32 0x164c360864291e3) (w 0x161c32385a309d6 0x1832321c1a110ca 0x1baa323c56b03ee 0x7e405289af088e)) (q (w 0x2406301860d036e 0x190c74e821711c9 0x13163b084c5118e 0x2bf2321c5d30e91) (w 0x3a263c4c9098e 0x12be23d8479095e 0x2fba264c50112bd 0x1b244c948c78ba6))))) (q (q (q (q (w 0x11fc24184c71522 0x1214044808f011a 0x1404010823f10ca 0x226262893310ca) (w 0x226044845712d5 0x222046c4eb0dd9 0x31430140898856 0x2244c7408f8c0e)) (q (w 0x8fe27889bc8113 0x10ae272859d0c05 0x174c22bc5610a4d 0x21dc01088dc88ff) (w 0x254434080168907 0x61c01684bf0206 0x11d62768474830f 0xcbe37f832f0c61))) (q (q (w 0x23ea242c887153d 0x315400b8019001e 0x22ac3f38872897f 0x131e189889c898b) (w 0x2a546a2822d1839 0x473a4681987a 0x21960448ab08d93 0x1dda443c0891661)) (q (w 0x2243f547778112 0x1e1604487848fd7 0x1e1a048c0890121 0x2243c547878112) (w 0x1dee044877a8f17 0x1ff23f8c0890fe1 0x2243ba47fd8112 0x1da604487688eeb)))) (q (q (q (w 0x32aa245c0890915 0x22450648e58112 0x24ce0448cec9237 0x343a4a9c0891949) (w 0x2246d7495f8112 0x25f60448dc292d7 0x10524c0c08918d5 0x2243c444158112)) (q (w 0x26160448e988f13 0x75a4c4c0891d45 0x2246c441d78112 0x117e044845e931f) (w 0x11324c9c08913ad 0x2245d2444d8112 0x1ebe04487ae9383 0x24d24ebc0891719))) (q (q (w 0x22403b49358112 0x23c604488f080ef 0x12a4eec08913b9 0x22409f404b8112) (w 0x71604481c4827f 0x26c2309c0890c25 0x22401349b18112 0x22604482a0804f)) (q (w 0x34b2150c69917b1 0x4a4ffc5d30eb2 0x1f84408401386b6 0x28362c185e28fc3) (w 0x58403489fd15f1 0x1a6093835303ee 0x1ad22a4c1750a91 0x28dc3754a0f9036))))))) (q (q (q (q (w 0x1ae035826e942f 0x286e1aa886704e9 0x232534c5d30e99 0xb3c052408d8cde) (w 0x1a9434a894a94ef 0x7c42ca86089523 0x2aae0f883f6953f 0x86416e82e5110d)) (q (w 0x2ac61198655041a 0x11ea55ac4f10035 0xa3c0fd4ab789d6 0x23a20fdcec10b66) (w 0x1da4400428f8702 0x129433c88018b1e 0xf3c3a087430be2 0x32740e381ef0b72))) (q (q (w 0x253c2ba859b04a2 0x1b2233cc1330e1a 0x20433c894b0d56 0x1ec4d0899f0e0a) (w 0xf041de8e8d014a 0x19e67be8385077e 0x166c364c5af1295 0x65255dce8d143e)) (q (w 0xc6a128c2510d92 0xa0c1e9818b0fa6 0x70c709418b86f2 0x20c41880a5129a) (w 0x94403f818f00f6 0xde455d82830316 0x37ec33c899f1d1a 0x5d475b828f1efa)))) (q (q (q (w 0x946398899e8317 0x944351822311d1 0x9464cf87051336 0xa3e455899f0b36) (w 0x19e60f281f90149 0x29da364c9b50dd1 0xabc15380b9036a 0x6d626a8d908173)) (q (w 0x1d3253bc2ff15cd 0x28c255dc3c90bae 0x2afe1f983f503ca 0x2b0e4fe81f90011) (w 0x2b162a085bf0fdd 0x2a5a567c0a711e1 0x27f41f94a978cde 0x164c2d1894a95a3))) (q (w 0x2b7e2e788ae95af 0x1c0a572c1ef0149 0x37c3ba80d10e4e 0x15d42c78805100e) (w 0x1aac311894b0952 0x253c71f87310d0e 0x267c189814f10ae 0x1aae11188e90b0e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2105597),(3,14942159955973048942596),(4,1153027619761234080),(7,128657491853445),(8,9445795941159391469737),(9,9445791439210440949862),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(15,15638241382),(16,5704785945),(19,2435262985794327339014),(20,7969822190145161576581),(21,1026937276964839561),(26,6789226074625289551974),(27,13423403111),(30,531481937547378695),(31,1144045712696524903),(32,14362927207),(33,17114718310),(34,130857454583910),(36,9445795944457456451686),(37,2089328376143321511229624991162374),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(45,62870636594534725597626501),(46,7231884866604762235013),(52,65289927264471310797054048),(53,8560194570494699421841),(55,756688309946753156),(56,900803498022609028),(57,1825629815405912092242252031639556),(58,900812294652502148),(59,180759195041015678651917811721),(64,1026937271796375576),(68,269902968419188930727374897158),(70,9445795925764081000544),(71,9445732885817342435424),(72,1823983139865886726),(73,127556637737062),(76,1139539363417579677),(77,130857454321766),(78,1071984267951915110),(80,828762947891437715),(81,9445804936813304217769),(82,11678236816),(90,29319144566479895058849804),(92,1062954527232467105),(94,130855172620390),(97,38386973738388089511190553),(103,21103887920845596129207214610399272966),(106,436884902009856031),(108,12885721152),(110,122608030015637),(111,1787984581832622086),(121,207993875130454222513822023684),(130,3579091737044815364113),(132,8117522257818525302825),(135,100067035119783),(139,10256632915856673923090),(140,688330328327437770552456183826),(141,10256777044239291965458),(142,64382199801014222205427859),(144,972895730300821651),(148,824246153520513171),(149,653663775470538107444107870224),(151,819742003801809042),(152,963857191877664914),(159,240186966424658279864740249606),(161,819750800901554279),(162,9335106465116410019864),(163,7121267467952061685913),(164,8006756223334684565657),(165,4021867639112643133484),(166,16979820644),(167,119),(168,100067035111527),(170,77378373754332715437785240),(171,70125372288515545213903001),(175,7933059328928938008729),(181,905324692453531806),(190,119859318202531),(193,50583374045209),(195,586847658589566814673588887693),(197,66196510885647647783788605),(206,631405641838443567087678070932),(207,572022027553349663),(208,15638012006),(211,4686004452467564494879),(217,77378373718300618474578066),(218,1004417622379003936),(222,65965413987461547400737329299561955332),(223,1076425189107752995),(226,1967557159286656145080659310952454),(228,247607956756593340274427609092),(235,19344510362924130062434310),(236,127558718431433),(237,125358553333805),(239,88521357631584),(241,88521357598816),(242,106113677910112),(245,88521223381088),(247,88521223315552),(248,106113677893728),(249,7969862727489610219665),(250,88520954880096),(251,106113677860960),(252,106113677795424),(253,42540427896644744549175138768412344417),(254,8559861274430962884663),(259,64987179224166896868991112),(261,102816082632867),(276,3726679200437400870932),(279,1148538865956675741),(282,1148526768912932966),(285,10846928735012546469922),(286,10847144907794660253730),(287,1148532816898154592),(288,7674750851107746095244),(290,92919941062758),(292,96218610196582),(293,100616656707686),(294,257520848090868980952139612177),(295,100616522457190),(296,140752254042196),(297,819750800968704162),(298,8449581680390435315910),(299,1049464070926041191),(301,128106594902118),(302,8227927965295285297222),(304,1148538315999994006),(307,16912810085),(316,4685752250888431706147),(318,12214632502),(319,2150098839976533167854894152990724),(326,77378373754333815217905815),(327,140752186933332),(328,7933059319032393703527),(333,7969961783585560551479),(336,9335119974267702583350),(337,3837386664484639416328),(340,71335257271255916703178892),(342,8449590665596907053196),(346,128108473950310),(356,9445881514501993201856),(357,1148557006153908407),(361,549472143847800858),(362,69218936178212807294337126),(373,954832945695694908),(375,97318390276254),(391,4538430527368699109414),(397,9371810785588483047585),(399,139649520484453),(400,4501537032622934810643),(401,4706053881015717925476176705003602),(407,35667149065308140458106903),(409,34088551759894),(413,1026937273474383893),(414,15637749862),(415,6899798442230055862412),(422,77680605177708426292412569),(429,16040943718),(446,64683877601354501627150358),(453,1376412),(459,1135024757532729367),(464,106115422871725),(468,1153061704890040464),(486,463042169349179571497212215443),(487,116558433886297),(501,172880391391568124506847047286924408569860),(503,77681416879486964858167462),(510,89070240825411),(511,116558433812547),(515,108312768168068),(516,109412279795844),(522,262473817026188621641226010630),(524,3394597273064177868805),(525,9445777926760882086064),(526,11953940561512800755716),(527,959379434061930649),(530,8449568162993812086937),(533,9445732883618118344800),(535,1139539910891798701),(536,954875284611965060),(537,1026932878649892996),(538,1026937276964839556),(541,179226167279687),(542,179227241021511),(543,179227241136199),(544,118210990497894),(545,14362935495),(546,140203773485158),(547,16040452198),(550,240180317295671334617938542598),(552,138552692711449),(553,131404995551334),(554,972895730502123622),(555,999917328065044576),(559,26599504185202497328193545),(562,1049460773398061206),(563,35666780062882019517390879),(564,140201222783078),(566,140754468610253),(568,6789226074075802443912),(570,65289410742128094764662880),(575,1148536115768270944),(577,864785696656367660),(578,140750441865369),(581,1824016129241743426),(582,454910296508039188),(583,112710814679172),(586,139654956679294),(587,76472638606797828695203973),(588,120407396073604),(589,129203489095812),(591,140203303420006),(594,436900846807654432),(599,579426064126848921316006887557),(600,572010484829167686),(604,1062975419295539302),(606,1062971021853065389),(607,9335106463470297022591),(608,1153052361860161737),(609,65288783422205408773849233),(610,954848893110550578),(611,12483526707),(612,139096744435777),(613,1044953324540182630),(614,15089733908563195240454),(615,26599061575950111810437140),(616,38085258972452033805811718),(617,12064467880474358890500),(619,69825565704251),(622,1513254010118275088),(623,114912724066400),(625,1148520721666203814),(626,14027432032),(627,3984965149814424313933),(629,14027399264),(630,114912455172192),(632,14026940512),(633,941364485729419361),(639,8560118013149794607267),(646,463922444504809545),(650,292185285143130405016711774231),(657,1277993),(660,109962437927015),(666,1427696611642982406),(668,12913288357932669026327),(669,3579091739247999787025),(671,4685909894469454659609),(674,8449433037409784758374),(676,990912327095394452),(681,3837359656632313913361),(684,119311441764448),(687,119311441666144),(688,119311441272928),(690,119311307448416),(691,119311307055200),(693,119310501748832),(694,1947341606001502585114695955431428),(695,977398781111894113),(697,977397680794959969),(710,396351403905458184),(712,121510733455456),(713,139103053766752),(714,121510732996704),(715,14832853205),(718,121510330736736),(719,139103052759124),(720,121510330343520),(721,139103053652064),(722,463924643527991334),(723,139103053258848),(724,15705284821),(725,140202632290479),(728,9298154428528259072097),(729,8154442781860312612961),(730,9298154425228448768153),(731,9445602261633785397393),(733,11745435750),(739,139101106634816),(740,12913288357932669026334),(741,12913288357382577635358),(742,122610245099616),(743,140202699612256),(744,122610244640864),(745,140202699579488),(746,122609976205408),(747,140202699120736),(750,1144002826306986102),(752,1004422578033639521),(753,1144036915529629793),(754,1144036915261194337),(755,990909029500002437),(756,4686004453566807679023),(758,35667370430758769427734575),(763,122610379333728),(764,122610379268192),(765,121510599204960),(766,52230963519519),(767,119311038685280),(768,104466155413661),(769,9445732885817342951520),(770,8191345279406278180960),(771,9445732885817342558304),(772,9445732885816805687392),(773,125907236135081),(774,9445723876418527690848),(777,2048768509300675169246986050379782),(780,14499618279578013556770),(783,8560118009301034016901),(784,455617249307282388811407106068),(787,549710666816489904365827178568),(794,1071967224515027046),(795,905332389907341457),(796,17046683748),(797,869295343665283174),(798,574442566124654184859565744210),(799,1148557006690852966),(800,140754602418278),(801,1153061708313059424),(802,1044931881914916873),(803,77379369959587935748825184),(806,486445391383535689),(807,495452590638030889),(810,3800358068347996520473),(814,129208186880102),(815,129207046316134),(816,1071984269093052518),(817,8560181032753285283895),(818,1031434277441839206),(819,1153061705292832870),(824,129205905178726),(826,842268249416818790),(828,106114550341728),(830,106115422699664),(832,172879560624070758934241969925280336232452),(838,1148557005751246950),(843,1031425481550143624),(846,130307497607301),(853,5192821776547282623454197840306197),(856,999917328266346598),(858,1648378493627318318),(859,1648386740300103726),(860,8449437544858776813670),(862,1153027620029669529),(863,824251650810232934),(864,9445872505653202387046),(866,864791192000061504),(867,1153061708111528111),(868,9445804952206936744094),(869,1139536058573660184),(880,55617007930405251917725829),(887,572022030372397118),(888,54429986775078),(889,7932991746893222142014),(907,4685909892270431715350),(917,14499708363115835637818),(918,67103352950386161659338793),(922,6789226070776260657254),(924,828762948092870792),(929,69826371108926),(930,48384216367109),(938,141304359002208),(940,17249067104),(942,141304358510688),(943,17249050720),(945,141304224292960),(946,17248559200),(947,247607956756593337525648539652),(948,1751958535203815490),(949,14499438098204019703812),(950,1153061707239194696),(951,1062946280693801105),(952,9445804952204587901030),(953,14794586003383372529668),(954,1806001730732261442),(955,1783450743219552262),(956,15089733908562725355524),(957,1841997538375368710),(960,140201021481062),(961,3350793),(962,1751925545827958790),(963,1765436344710070278),(964,4460688068079215394915491723459994948917936146),(965,1805968741356404742),(966,9335106465118758871104),(967,1049448671051579432),(968,1153027620029784233),(970,3252503),(972,9445881513402212810854),(973,3186971),(974,3219739),(977,3350811),(978,257522057164262568514707628100),(979,8043699253277296402579),(980,69825297080375),(981,968378385838825619),(982,1783460640904921132),(983,38387933104200557290602516),(985,3252519),(986,116561655931021),(988,125357748199527),(989,2251510887994791519974630409420804),(992,9445764404414980137129),(994,9372022478413892010153),(997,11695532999000167858180),(998,69826370822199),(1000,2069038538899434169059723526389776),(1001,140204712886445),(1002,89070240825351),(1003,7084410014100092207265),(1004,3219781),(1005,819744746271850540),(1007,3252551),(1008,2875719),(1009,123314529237294834260738094),(1011,46733271121945),(1012,33551602663466231138893870),(1013,1783483732595408962),(1014,2576158204948905274243567503949862),(1015,455617247499204227614418591817),(1016,1837526928123854914),(1018,8412616112100734443564),(1020,76170776199380473509027880),(1021,3219805),(1022,1769972933713297474),(1023,968384431072108646),(1024,3911128627875431415874),(1025,139104127500388),(1028,7416419872882348466278),(1029,900808995714924616),(1033,774708206148550700),(1034,756693807639068712),(1038,1144003375592931454),(1040,4686004452467564494895),(1041,9335047902372093435925),(1042,89070912028804),(1043,8560194579841018044569),(1044,963859390498111574),(1046,1071982616738316390),(1048,954852191243370580),(1050,14362271847),(1052,7121267468501817434214),(1054,828762947690086502),(1055,414379549934125061),(1056,1139539911294394470),(1058,7010605021756537356391),(1059,864780198695960640),(1060,108863933456486),(1061,1031433178601300070),(1062,1139516821147558041),(1063,855785096552456294),(1064,1842007436060737580),(1065,1071984266005733478),(1066,436889297707253777),(1068,819744202422255670),(1069,77077138554231571273400472),(1070,129208187142246),(1071,129758144053350),(1072,6752301057431114416230),(1074,2089303610692521377466390006595588),(1075,1148518521636069513),(1076,140199075299430),(1078,140200014848102),(1080,1153061704890245222),(1088,729666712316706840),(1090,3800452665933491224649),(1091,163424709612943488351884935172),(1094,1071965574308085862),(1096,106115422937258),(1105,138549337931908),(1107,7121267467952061620326),(1108,128657491853468),(1111,140754602934374),(1113,21103887920844991629385904749883334662),(1121,423386199433338905),(1123,77076990962255236231798880),(1124,69823350923296),(1127,571991241227755547),(1129,21103887920846502823571925582280302598),(1136,729663412841750553),(1138,17614096578917603358319619334601867280),(1139,138554170384468),(1142,163424407381515613989675089924),(1144,255035597656455968619560566788),(1149,9334782164709875376193),(1150,12550676639),(1152,633895425929192633554361434208),(1153,1135036311263821868),(1155,12483739699),(1156,140200685846672),(1158,9445881501854723326096),(1160,83571407069208),(1162,38387896309796549945917471),(1163,837758600931737658),(1165,262470491963644309505084358662),(1166,15906676780),(1169,77378373754329416634441881),(1171,1153027620230996128),(1175,8634058123377506631851),(1177,14462819345579271913478),(1178,14462540113055049785350),(1181,1648386740300103743),(1183,12214337590),(1186,48384216432659),(1187,756693258285949060),(1188,455617249196601954610082660485),(1189,1053962173800874068),(1190,65894279507321682803384404),(1192,120409074008211),(1193,136127570000512113039902304929704971386884),(1194,4161200150),(1195,9445881513399528267878),(1196,15302098985),(1198,15302197404),(1199,2393487760056462351299445629517828),(1200,11602029752402043787644045980056605914803732529156),(1202,4501537037571811065906),(1204,212945636025510547506212257796),(1205,1338787600549625932900488028667908),(1206,4027015188),(1209,905329640255856742),(1211,819752450236145826),(1214,163424709428498568361369796612),(1215,9445804950007443751057),(1216,15053020599040051159106),(1217,77378373731815267258130592),(1218,980477829963493810476291440646),(1219,6899911046515465175184),(1220,4685909880174327324678),(1221,131403183644839),(1222,106115691405456),(1223,314473947251642101741538902022),(1224,138551351410749),(1225,14811038588914364519153670),(1226,9408978994412817481872),(1228,869295344202227814),(1230,1153061706769375376),(1233,1148524020201029785),(1235,14227767337),(1238,9445881489759491399833),(1239,12953460894),(1240,141568431743745191417538003266524261007366),(1241,905324691983769753),(1242,11879686302),(1245,855784545856987280),(1246,140200686117008),(1248,237713201929364845971105841158),(1249,4026736659),(1250,3468384250457521315862),(1251,3579064714899979952159),(1252,8560118005452541993105),(1253,4058752127206357917737),(1254,463922444504834121),(1255,140200551866512),(1256,140754602672303),(1257,140754602647696),(1258,140200551833744),(1259,14610114065644726198278),(1260,9445602257235738886297),(1261,97311141642300),(1262,262470491963644302907209203716),(1263,531485236149411907),(1264,680108419080183858),(1265,4026982420),(1266,463904850171019305),(1267,222849155601905810708910620676),(1268,14647012050793696116740),(1269,1148527868960636979),(1270,436900846807425041),(1271,1153027620231028896),(1272,3394597273063909433349),(1273,905318643394617489),(1274,4058752127205888016406),(1275,104466155298973),(1276,8560118005450528301120),(1277,12819243169),(1278,106115691372688),(1279,140203504885856),(1280,117661167190105),(1281,1153049063325016209),(1282,35667370430758769427669033),(1283,101553347939365898644881424),(1284,100065961246871),(1285,7121285486199130292377),(1286,1144036911503073377),(1287,1783486482448433198),(1288,70125667436400930001584260),(1289,9445804950007913652393),(1290,9445804952208547520681),(1291,9445804950007913455774),(1292,1157564200911634496),(1293,9408884413322547765401),(1294,106114751766686),(1295,8117409660680814149780),(1296,4161200135),(1297,8449514106052442112136),(1298,97318120980524),(1299,1324114368627277863),(1300,9445602261634725028000),(1301,391859901389021204),(1302,47834460618772),(1303,1153061707239137467),(1304,106114751733918),(1305,140200685871257),(1306,828762947555868816),(1307,11879653534),(1308,106114550341789),(1309,1153027619761234077),(1310,7932969247590541803664),(1311,905319193217540233),(1312,828762948092846230),(1313,8560081979954259320968),(1314,1153027619828400287),(1315,9408681751889541537939),(1316,1153061706769293456),(1317,531485236082286662),(1318,534855083523274103454310801556),(1319,106114550341785),(1320,1148519072331456662),(1321,9445872504002324045993),(1322,905324691849552030),(1323,12550619199),(1324,1031425481348817032),(1325,138550008356925),(1326,95668317429913),(1327,1053962173867958469),(1328,8117553783566545166484),(1329,905324691983769736),(1330,102266124640317),(1331,3837197511650619736072),(1332,1153061706769350752),(1333,6899911046515867852950),(1334,140200283332778),(1335,1148520721666203798),(1336,139100435546166),(1337,572024229395619902),(1338,14905428604010761609250),(1339,9445795929614049452201),(1340,9371810715761507786807),(1341,572004985391734809),(1342,824254399589310608),(1343,869299194036560032),(1344,455617249233495442757501714565),(1345,905324141758062694),(1346,102816619552941),(1347,986394433817075871),(1348,16979918893),(1349,855784545856987238),(1350,102816619421853),(1351,139101174341725),(1352,1067472972682731604),(1353,9408681751338846199955),(1354,69822948237334),(1355,9445881498006969508009),(1356,1153027619828457632),(1357,292768064666460199),(1358,69825297104947),(1359,77379443796107674778837088),(1360,454910296508039193),(1361,3837319124235667931153),(1362,4353854988144777797654),(1363,3984951630217771253821),(1364,499958389490360388),(1365,9445602264932790018144),(1366,1787965339372404740),(1367,1724168240717330734747493656076294),(1368,255037713424214244062587461655),(1369,423386749323616326),(1370,9445732883614561083488),(1371,8560262138234951237728),(1372,8560248627436069265541),(1373,1153061704621613152),(1374,88515048620092),(1375,9445602264933326987360),(1376,8080646800015084748953),(1377,9445602265483015692384),(1378,55617339782617703767531593),(1379,1148557008972873936),(1380,9445602264932320223377),(1381,995382389537726610),(1382,106115422937242),(1383,359033743667864827568477904900),(1384,9445602261634725052560),(1385,5704744979),(1386,968375087236694169),(1387,9335106465120100548692),(1388,125358554259597),(1389,328785314464317460),(1390,119859250946199),(1391,1153061707037065312),(1392,128655344099495),(1393,531457195314110505),(1394,783714856452989024),(1396,9445795942808658911401),(1398,396363501956268057),(1399,1062975419631083653),(1400,968378385771602073),(1401,140200484659295),(1402,3136275277845557878804),(1403,101167352037439),(1405,3726656682439263985684),(1407,3726679202636424093716),(1408,9445795925764081000593),(1411,8117526754271327133829),(1412,8191327264457341788313),(1413,968375087236694163),(1414,463906499706937385),(1415,101167351906367),(1418,4353724367810517680166),(1419,1139523417479159965),(1420,139099764457516),(1422,77075773269958246540673171),(1423,69823350923290),(1424,1139532766213791901),(1425,16912810029),(1427,463926292795432998),(1428,391847256133091353),(1429,50583441154067),(1430,55616823408919120069165201),(1431,414379549934452756),(1433,553993337607725076),(1436,9408663733092046102681),(1437,46731391868936),(1439,855784545856962697),(1440,3691298838),(1441,4362559508),(1442,10256772556582583205911),(1443,9445602264933327020201),(1445,3246874668697624141832),(1446,995403825450491986),(1449,860279345967980594),(1450,14351864145614343290884),(1451,8117346601489669456017),(1453,4353868500592994476102),(1458,842269898952695948),(1459,131403183644834),(1460,7969961783589587107895),(1462,9445602264933326987424),(1463,9445602264933259878560),(1465,102265050898493),(1466,125357748953229),(1467,4353827965997123420182),(1468,633895425966095133300089233584),(1469,62870636635070971071570060),(1471,968376734759198867),(1473,292183169190877664491053064261),(1474,116561655046169),(1475,986394433817075869),(1477,15302197293),(1482,995415928669397190),(1483,1076430138118160446),(1484,1076465322825826422),(1486,855785096552505513),(1488,4381456084685895986383111464607794),(1489,12550750271),(1491,860274950338150547),(1492,129205368479917),(1493,50583374045252),(1494,9445881512850846253229),(1498,9445881489759692783776),(1499,1153027619291398207),(1500,4161200166),(1503,121510733267131),(1504,1148548761762881719),(1505,56629010030633),(1506,7895778485578060464195),(1507,15302230057),(1508,1044931881915711527),(1509,66498963701488990584733843),(1511,18445188629502782599727253331441336326),(1512,7969822190145161560087),(1513,1143997876692230165),(1515,127558718357677),(1517,1153049061714403473),(1519,7416383839136856023180),(1521,77378373718300619548393624),(1522,46733271162905),(1523,1153052361323290800),(1524,125354526449688),(1525,125355601100824),(1527,8191327264457341984921),(1528,9445881513400602067119),(1530,995408229403304106),(1534,1825627334083859390163212736544774),(1535,104466155413667),(1537,414379549934518333),(1539,104466155282579),(1541,118780356374410377707036678),(1542,1053962173263970376),(1544,140203706007647),(1545,129204428841123),(1546,382836206641291283),(1548,4353823444802960932889),(1549,14647012065088890896390),(1553,4353927054535982620710),(1555,109961364119641),(1556,50583374045204),(1557,9408979008708549238941),(1558,8043699254927503499411),(1560,7121298991500185829529),(1562,842273747243442339),(1565,138553297838176),(1566,69822948237350),(1569,77380660686673759569330201),(1570,1044936279962468497),(1571,531476438982516743),(1572,46733203972121),(1573,3320801259330159706135),(1574,1053962173263740972),(1576,8117522257819062239384),(1577,1270067323734286354),(1578,1053962173263904832),(1580,1139541013557887076),(1582,1044941228704391337),(1583,15906676954),(1584,3579064689608527872017),(1585,842269349196931212),(1586,140754468700333),(1588,3763460089245669244944),(1592,1031419433027993733),(1593,1053962173263822902),(1594,35738087776278),(1596,55616971036922052972101768),(1601,48380189507591),(1603,8154420250116200046739),(1606,436899197540278292),(1607,1153061708245745841),(1608,954852741401976978),(1609,1053962173263708200),(1610,572022030170857531),(1613,572022030372134943),(1616,235228555994759613458237407236),(1622,65289853400915678338359429),(1623,427891998285537300),(1624,414381199403425812),(1626,139654956302377),(1627,141304223744064),(1628,292766965087723561),(1629,7822257244754672328745),(1630,292766965087592473),(1631,1338772741642229448518014897012740),(1633,140204712902846),(1635,9408978992757039865878),(1637,396363501956341780),(1638,1278036),(1640,7010591510952688672853),(1642,48380659310599),(1643,1135007166018084923),(1644,819722210310119483),(1645,68916889258320926084333709),(1646,468400752277372933),(1647,140754603065407),(1648,32040076422540174180368404),(1652,100063477383175),(1656,50583441154115),(1657,46733271195673),(1659,139104126533676),(1660,51682885672982),(1662,139098422280216),(1663,140754468700365),(1664,138554170360012),(1665,116559775957033),(1666,1148524020201087126),(1667,531457195313979417),(1668,141304358993984),(1674,396334361206792211),(1675,292766963879583761),(1676,38387896044061079367925786),(1678,1053962173263577112),(1679,117269383594356077916061712),(1680,4686022466316049661978),(1681,4685909891718998056985),(1684,2109588495269298967992738181750792),(1686,140754603040990),(1687,292185285143085369019565654038),(1688,3136275277845490769940),(1691,4501298320950218342431),(1692,4501537032622934736915),(1693,436899747295649815),(1695,12953501750),(1699,4501537039771236974642),(1700,32644834507276465109377092),(1701,572024230268117079),(1702,633902373489015165746366111814),(1704,3837386668332997222408),(1706,900805694293991495),(1713,138550948388987),(1714,128654404575399),(1715,9298014799894762725508),(1716,212947450041573385342862540804),(1717,2109625640120602663034315274764292),(1719,572010483352567839),(1720,436884902009823263),(1721,38387490386846387553165344),(1723,9445602261633785372817),(1725,4685909894469522219088),(1726,35667370430758769427931209),(1728,33249297426088779860983830),(1735,4353854988144777797702),(1737,7969961822626277163157),(1740,1067461420562292834),(1745,6862981524623493185676),(1748,65289410742128095838478472),(1750,9335106465118356217914),(1752,455608181404310030357679816764),(1754,436884902009708561),(1756,3914960668636651497293875316981847),(1762,14462814860124271362078),(1769,436900846807162889),(1773,9445602257235738861721),(1777,125356808290349),(1781,17114341551),(1782,1369149815346544656),(1787,4353900032388126613551),(1788,980477830959744093445263982598),(1789,102815948365981),(1790,7969822189595405746312),(1792,65288746528717261757423752),(1794,905320293467226151),(1796,140754468831325),(1797,968391031162069145),(1798,64382716314359581811826824),(1800,32644834507274265884655636),(1803,16979951784),(1805,9335124485565656342697),(1814,11274977320),(1821,8449514110450958409861),(1825,1067478470241067140),(1827,8449545644995675234437),(1829,14647012056841010069508),(1830,138550008324155),(1835,1148519072331587753),(1842,101167352037535),(1844,31435650374687562141933576),(1846,3579082729848782200849),(1847,999917328065290387),(1850,1153060608667132061),(1851,842274297670394025),(1853,8153915797474005032980),(1855,15906586797),(1856,869297544769233062),(1857,3726638666391285735444),(1858,8560194579841554915473),(1862,129205167038618),(1869,139101106503744),(1870,139102986444973),(1871,56628540153878),(1874,869299193969320086),(1876,1787965338701414406),(1877,9371972910221762240575),(1880,1153052362061488304),(1881,1062946280693801093),(1882,130307900031163),(1883,120409275457693),(1886,572024230804963375),(1887,100066832859181),(1888,140754468823260),(1891,486444290798067732),(1892,869297544165146778),(1893,414379549934166035),(1896,66498447125092136012382340),(1897,38387195193896963911598121),(1898,31435650374687562276347921),(1900,7099155351487940967603626408411166),(1901,125355869667372),(1902,15302230184),(1903,47832917008409),(1909,531454995149824019),(1910,1139541013557887021),(1911,139104127631578),(1912,15369666644),(1916,4353679326865300561939),(1917,572013781484757033),(1918,463904850170945558),(1919,5354813653491273922465216791248900),(1920,999917329072046233),(1928,1144053408405110880),(1932,16913301672),(1939,16979820585),(1941,1143998427992055934),(1942,9445872507302469804233),(1949,12886278208),(1952,139654956646526),(1954,1053962173935091798),(1955,125358553333801),(1958,125908443381844),(1959,14295826504),(1967,139104127500332),(1968,1876124),(1970,102265050898452),(1971,1148520721598955670),(1974,76776124651994073097543806),(1976,8560118013149324796040),(1978,1153027620231119017),(1979,105565599793213),(1981,139099495890984),(1985,138550947881021),(1986,138551351525437),(1989,1148518521636069520),(1990,9445804952208547651729),(1992,4353827965996116385811),(1994,1053967671761666148),(2000,1153061708313092311),(2004,9445795942808658911377),(2009,995343901865427005),(2010,15369683030),(2015,7895936133009253769302),(2016,828762948629766310),(2020,1134996177076560021),(2023,729669461565677652),(2024,7969961814929762885780),(2036,16979919004),(2046,139102583029846),(2050,572010484829167638),(2054,1135017064173068359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c1b482bd0f0d 0x1c0c06889e70ed6 0xdec189814f1a6e 0x33463a890481a3) (w 0x253c44480f3033a 0x22ac071891f10ae 0x1dac0df874a857b 0x253c1c283890f0e)) (q (w 0x9a0dfc14f10ae 0x286c4828807870e 0x286e1bd8857129e 0x17d2573c9891341) (w 0x13541e781d30d56 0xa3c54886ed011a 0xc4c1bd83290266 0x247c11188e905fe))) (q (q (w 0x286c4d0428f8cde 0x19bc14788890102 0x266c11188e905fe 0xaf44d0428f923e) (w 0x6fc1ef42bd8102 0x1f4c2cf8e6d03a6 0x8c307899f0d56 0xca41bd8cbd01ca)) (q (w 0x88c474831306f6 0x6fe778899b0c96 0x2e140df88d31341 0x23a4147896f057a) (w 0xca41118023042a 0x3bc44cd864b0c1e 0x53c42b894f1196 0x269c48f837b0626)))) (q (q (q (w 0xa3e3288d7c837f 0x9464cf859f04a1 0xaf63cc801f1e8d 0xf4c15e869f1e8d) (w 0xaf643688cb1a06 0xdec42b894f100d 0x167c15e89048b3f 0x215c4a7825115ce)) (q (w 0x275c01189e884a3 0x2d0c4e182b30406 0xc4c1b383dd07be 0x6fc128420386f6) (w 0x1e7c62941bf923e 0xc6413f89e91a32 0xe3c1ee42518e4a 0x36d43bb82e104ff))) (q (q (w 0x3d440e42bd9ae2 0x4a4052459f81f6 0x4a608f80f5165a 0x1972109c21313b9) (w 0x84a355c33d0496 0x28d2109c68b0d12 0x81e10381270bba 0x11f633784eb08f9)) (q (w 0x6ac1618aa909a1 0x2ddc593862d1546 0x10e43078411139a 0x1a2e2dd8a388d13) (w 0x1e664fe8b9d1479 0x25ea39ac0670e69 0xe145e1486d80da 0x1e9c759881c91a7))))) (q (q (q (q (w 0x88c47a82ff1bf6 0x275e349849d0926 0xbfc15386830dc9 0x286e349822311ea) (w 0x1252548c59b1ed9 0x183224aca9118ca 0x2a8e27581eb0ad6 0x19bc3828a1b1371)) (q (w 0x12567a0897b092a 0x1a6c351831f1371 0x275c068892a863f 0x39b437c86fd09ee) (w 0x89c10a850511ae 0x26e4208821f0a16 0x2a442d387050a96 0x1c1c39889a10b0e))) (q (q (w 0xc7c24a896710de 0x376c5e98afe81a3 0x87c11188d7144a 0x161c2d387051372) (w 0x250c38389a10e62 0x424a831f01a2 0xc7e4c683f681a3 0x12561808079055d)) (q (w 0x235e33e81770149 0x3a024d0c4e50861 0x28524ebc3510496 0x1d945614a158eca) (w 0x286c3b283f29437 0xfca50dc3510612 0x2b0c0f28a919462 0x2aa61a887630012)))) (q (q (q (w 0x9a561c2e91aa1 0x16fc4f64ae78726 0xbb2126c5bf049a 0x1fa2533c25f14ce) (w 0x283a3f4c45d0952 0x1c8428c843d0fbe 0x14f453987430df2 0x2c42f74a0f8b7e)) (q (w 0x283c6e987e895d7 0x1ab421b809d0c92 0x18ac5e785ef0456 0xcd416186f90a32) (w 0x1c844e28115153a 0x28842888bc50e86 0x1c4c29e8a730e46 0xc11e47e98b7e))) (q (q (w 0x12a422e807700aa 0x1f444c7877d0f6e 0x17bc3f487850122 0x18ac04e8bcf0c92) (w 0x146411582c3086e 0x1c8c39086ad066a 0x2a7408a81130df2 0x2f144e28a730e86)) (q (w 0x14f428887131442 0x58a001cd230b7e 0x24da03bc06d0ad2 0x3dec3838889109a) (w 0x1d84491889c813b 0x22f443d89130612 0xe741c98385013a 0x1d846ed409d8006)))))) (q (q (q (q (q (w 0x21ec489889d0612 0x18a46a544a9917a 0x213467e46298dee 0x1fa438288d08fd3) (w 0x1fb432584a90b8e 0x12c419683310c52 0xe4c2df871319f2 0x27427a8003073a)) (q (w 0x145628a87ec813b 0x16fc37e86290a31 0x145628a83388c53 0x1c06380832d0a35) (w 0x8cc32986290a2a 0x14f4389809d0a2b 0x352a04ec0030b7e 0x147c19c86f90c56))) (q (q (w 0x27408887010a36 0xc2df853d0e26 0x2443db8a26813b 0xe8c1d28c47020a) (w 0xc3808339013a 0x16fc08887130a7a 0x1fa410e897c8fd3 0x146c082833909fa)) (q (w 0x1c4c0888bc50e02 0xe942df853d0a22 0x163c2f841058006 0x17ca3f6c1d70fd3) (w 0x1fb2491c44f03ae 0x1fb66a586b50902 0x27166c78b5b0df2 0xbb410c820d0ed5)))) (q (q (q (w 0x13f4198812b05db 0x16fc63487d10e2e 0x1ef43be89330726 0x4ae1d283a30f0a) (w 0x1be427a84fb0fd9 0x24440f87fb0b7e 0xbb4491825e8e2f 0x146c28c81130662)) (q (w 0x1e143de812b0e2e 0xe8c1d283931266 0x16fc6238511178a 0x1c5e2c785ee8257) (w 0x120438b80b10fd1 0x10f43ef881b0d6a 0x1fec3b580251cd2 0x943bc47bd9ba6))) (q (q (w 0x14ec73484810fc6 0x1f7440c843d0d6a 0x13f427d8d4b0f7a 0x33e428d851f0df2) (w 0x9346e98331045a 0x27400183a30256 0x311c2888bc5020a 0x4ae29e85bf0e26)) (q (w 0x2f1438b8ea91009 0x14f43898c470a22 0x8b627e84f50b7e 0x196449e8e9d11dd) (w 0x12062c382170e0a 0xe4c11680b10be2 0x8b62df853d0006 0x120626c84810bdd))))) (q (q (q (q (w 0x14f40018393045a 0x18643ee422d8b7e 0x1c0c21e82050cee 0x13ec11642058a32) (w 0x1c0404e8737040a 0x4ac32d86590006 0x816389853d0b7e 0x10f43ee84810ff9)) (q (w 0x1be439187210a32 0xe4c2df82051a96 0x14445e2809d0006 0x4ac32d87130a7a) (w 0x1fec40f89c4840b 0x24cc0488c690fa2 0x311c095865b040a 0xe4c2df853d0e26))) (q (q (w 0x27400183a3074a 0x2c40eb412b820a 0x17c2102c5f10bde 0x1c1c4cd422d95d6) (w 0x244c3b08f748903 0x293c1fb44d9917a 0x1c1476e83030742 0x91424c44fb8ec2)) (q (w 0xfdc34588728a33 0x21f443a87610612 0x64c01681948a77 0x14145c187d08c33) (w 0x1362345c22d09ea 0x4ac29d8357109a 0xe4c1ce809d020a 0x16ca26cc003070a)))) (q (q (q (w 0x1cc42368bbf0f1a 0x1a8c2178a530e0e 0x171c1118a2511ba 0x1364489833d0002) (w 0xe141c9839d013a 0x13ec45e44d98006 0x4ac29d84d9117e 0xe741c98385020a)) (q (w 0x145204ec09d0006 0xc2df853d0e26 0x4ae17a8a4e820b 0x2acc5d5844b0bdd) (w 0x1f7c3f5444b8a7a 0x2f226cc677087a 0x10dc6a586ad0c56 0x146c28f822b0df2))) (q (q (w 0x16fc44981111682 0x1456389853d013a 0x136229dc35714fd 0x136639b87030c52) (w 0xe14082853b11a9 0x250445a81e9020b 0x145404e80030726 0x1f7439087fc8b67)) (q (w 0x10f626c843d1a96 0x13663908d471a95 0x14ec46a865b0499 0x162421e891b049b) (w 0x2acc4b183850b16 0x14f427a84d90b7e 0xcc40f485b30d16 0x25044cf8cf9116a))))))) (q (q (q (q (q (q (w 0xe8c1d283930b7e 0x14f4674809d0006 0x145419583110e26 0x122435a8d4a887b) (w 0x207c252858f131e 0x24cc04881d70ff6 0xe4c1d283a3040a 0x359c04244d98b7e)) (q (w 0x93220fc41f0bce 0x1ab405e424d8a7a 0xcc428d86f91a96 0x110c4bc824d0456) (w 0x144426c80a7083e 0x25042808963070a 0x6641ce809d1252 0x33a409982050b0e))) (q (q (w 0xe8c389832b0622 0x16fc0018393074a 0x10f428a80fd0a7a 0x25040828514849b) (w 0x41604e80030726 0x274082824d1169 0x9360f488b4820b 0xc1c989410a2a)) (q (w 0x1b8a001c105013a 0x5e41bb409d89d6 0x107e38286ca820b 0x1fc221ec765124d) (w 0xe7459444d990a2 0x16ce275860c8a37 0x13ac2b845c78aca 0x132a2f3c6090c0e)))) (q (q (q (w 0x79c1e64245848a 0x301c4e783c3078a 0xdec40341e781ea 0xb9c16f8776878b) (w 0x7d4276801a85bf 0x18a44ea8a688c53 0xb5c3eb46298ba6 0x1d243a689d5139e)) (q (w 0x19de27680a48c57 0x2612345c1f50149 0x35410889e905be 0x1042a246b58702) (w 0x57e036815f084a 0x78e0fa81e30149 0x228a212c839114d 0x2072380c99f01fe))) (q (q (w 0x3dc414880b158a 0xd5418489b28e2f 0xdc70587168e47 0x5645bd802d0e16) (w 0x90c1a1866b0dbe 0x27f4033826b04ea 0xc2429d89a30ec2 0x1c8c212814906aa)) (q (w 0x2b143b2402d8eca 0x19c4fe83f08293 0xd541a6814704d6 0x7cc53e815c869b) (w 0x22b20aeca4f06aa 0x90c09386df9f7e 0xb41a6824702ba 0x19c3cc86de8e17))))) (q (q (q (q (w 0x90c1aa870b02c2 0xd34123815d149e 0x52421246df805a 0x22920a4c3550dbe) (w 0x1b40a4880b01ea 0x90c1aa81610052 0xd34123815d149e 0x3ec6aa4029805a)) (q (w 0x161c30284ed1016 0x2a948028c290b72 0x1c3c07185371a5e 0x25ba0a4c11f020e) (w 0x90c11581491366 0x293c05284250dbe 0x48c51882750c92 0x574014814106aa))) (q (q (w 0x526016834d048e 0x10420386371015 0x3fc0a446058a22 0x1b7c12184250c0a) (w 0x294016815d023e 0xd3412380290246 0x10e42a08d2e8293 0x28c413a86490292)) (q (w 0xa408381230282 0x57411583550dbe 0x1c3c016834d048e 0x1c3c6974029884a) (w 0x150421c86510283 0x19c4fe89ba8293 0xd540a4810702c2 0xd341238a4f0456)))) (q (q (q (w 0x5820aec425005a 0x10961aa8d0510da 0x48c1a18a3107e1 0x293c1aa815d084a) (w 0xa4016834d048e 0x49c261879882bb 0x1d6c4d5442586aa 0x293c212802902ba)) (q (w 0xa6016834d048e 0xa4004812b028d 0x1b42b581608053 0x90c7e084fe805b) (w 0x98c732412b86aa 0x25ba0a3c355146e 0x91c052415d85d6 0xd540a381bb04da))) (q (q (w 0x3dc0708b3f00ce 0x1c143fc4147823e 0x24c412c814702ba 0x202c7c5897b0052) (w 0x51e03380610256 0x6c4131ca3704e9 0xd5407b80e102b2 0x25d408f8649028e)) (q (w 0x98a1a6c6510c96 0xd340ae897b14a2 0xa4498811f0702 0x19240a38a5911c6) (w 0x1944325897506aa 0xd3637088a482bb 0x187c51b82f70246 0x4ac0ae82f79016)))))) (q (q (q (q (q (w 0x5761aa86490ca2 0xbde1aa812b05ed 0x3fc6fe868b02c5 0x14c429b853d12de) (w 0x174c2a3896e81ff 0x3fc4b886270522 0x3fe03083550a62 0x10961aa81270699)) (q (w 0x2a921a6c3550699 0xd3408383431822 0x3d3c4b7434d848e 0x183c31786ad069a) (w 0x3fc21289710456 0x9ac123870f02ba 0x18411188e305fe 0x463240ff86aa))) (q (q (w 0x229447189790b5a 0xd364bd80810446 0x1e3c335813301fe 0xa4498825905ee) (w 0x2ce41858f8a81ff 0x3fc405834d084b 0x96417b878f0cd6 0x3fe01489310266)) (q (w 0xbde0718b1d1149 0x25ec1a489eb0652 0x47c1aa850105d6 0xf7a1a6c0291262) (w 0x3dc0ac81c7161e 0xd541c0834d12de 0x3fc08f80291262 0x25d43c78146869b)))) (q (q (q (w 0xd361a682590446 0x291c17b8b431231 0xbde014893106aa 0x186c3c7814714b1) (w 0x96417b897b0102 0xa449883550266 0x5dc53580a4828f 0x246408e85dd05ef)) (q (w 0x24c41aa8733163e 0x47c07081650052 0xe146d8416581ee 0x2c741a4806716e6) (w 0x5944bd8a471f16 0x47c1aa814701ee 0xd3447180291262 0x3d9207bc70f01fe))) (q (q (w 0x2af207fc0e301ea 0x291c58e815916e6 0x47c1aa8349070a 0xd5452380ff028f) (w 0x3cac0ac40ff80ce 0x47c1aa80ff0bba 0x131c19440ff80ce 0x3fe38780fe82cb)) (q (w 0x3fc7c582230c71 0xbde17b80e0869b 0x169459386170ecd 0x2b5412381288987) (w 0x1a2407944c786aa 0x150426182010ece 0x8c45b84c71356 0x3cac17b892b1686))))) (q (q (q (q (w 0x3e2c4378967069a 0x964065811f01fe 0x57438783550266 0xb0c47640ff81ee) (w 0xd362b088c685ef 0x26a227fc0670149 0x4cc30d80810e0e 0x181601489391356)) (q (w 0x26243a088211381 0xc4c1c687250e1a 0x18147da89a48c4f 0x1a2e185861e8c0b) (w 0x31e71d80c71c8d 0x1841aa830b0d2d 0x1b7e1aa8a808d2f 0x1a5e34b8f8b0c09))) (q (q (w 0x24e434b80ff1051 0x212c30287330052 0x219c39c46978886 0xd5434b870b8486) (w 0x25452a46978c0a 0x1c5e1aa8f8b1cae 0x98a34bc6970c0a 0x3e2c033809506aa)) (q (w 0x88c4d242638c0a 0x17436f47238d2e 0x22b42388fbf00fe 0xd5407f88671052) (w 0x181439980291272 0x1c8c4758605084a 0x176131833d0cde 0xd54238876f0dbd)))) (q (q (q (w 0x188c34388ad05fe 0xd44d9815d0c1e 0x1a5c4d2835505fe 0x1814433805d0816) (w 0xd602e840711d6 0x124c25b807d0551 0x10cc706843484c7 0x19c17e82630016)) (q (w 0xd452380a11f16 0x1a5c302835511d6 0xd54385872300ba 0x23ec2cf40358c0a) (w 0x290426380fb1f92 0x22da02ec355024e 0x17445a88ab0992 0x29bc0a785dd02b2))) (q (q (w 0xefc73b80a500ce 0xd2c125829115e2 0x245a02ec355024e 0x29945b984c71292) (w 0xd540938a4100ba 0x2524423405d86f6 0xdfc7bb88dd098e 0x49c520802906c2)) (q (w 0x362131c05d06aa 0x38c29886f31d06 0x5640b080371262 0x19c2ee8937040e) (w 0x250c12580a50522 0x39dc1a583bf070a 0x98c4898af114de 0x49c0148355029e)))))))) (q (q (q (q (q (q (q (w 0x29bc0bf405d80ba 0x39bc0dd8583141a 0x1584093812901c2 0x227a06cc3551fa2) (w 0xa409383550dc2 0x38404b8a3481c3 0x49c1aa806102b2 0x158c01b80d881c3)) (q (w 0x1eac7e882470496 0xa407088471616 0x3861aa81271482 0x38401480f5113d) (w 0x3ec44f4129806a 0xa40708129108e 0xd41aa81271482 0x4a6578803481c3))) (q (q (w 0x5fe03381f502c1 0x81e0e1803717dd 0x5fc51a80a5005a 0x158456a82470496) (w 0x4a401a812706aa 0x92c10380a482ff 0x1b40338ad5048e 0xd4093835502c2)) (q (w 0x1741ef42078252 0x71c1c280e104c7 0x81e0948207006a 0xd4094838504c5) (w 0x91c56a426381c2 0x592148c03506aa 0x38c17588b714de 0x98c0e381591156)))) (q (q (q (w 0xd5403082910dc2 0x81c2ae80e100ba 0x25b20b2c035024e 0x275448b8b2d01c6) (w 0x12642f1882514de 0x1741aa8a4102ca 0x49c29781c302fe 0xca20b2c129006a)) (q (w 0x38402e80ff153a 0x14bc2dc8563070a 0x364071824b024e 0x4a41aa8b0b048e) (w 0x17601a820702ca 0x158c02e80370d7d 0xd601a8127040e 0x1761b286fb06d5))) (q (q (w 0x15ac55b40d98566 0x1ff46e240e180da 0x2f207fcccb195e 0x164c30441278886) (w 0xbfc4d941298b9e 0x109c6d48cac82cb 0x19bc070417f8ad2 0x81e2e8860881c3)) (q (w 0x27720dcc1b90b09 0x156429642638ce6 0x90627782408523 0x13d429985bf0c79) (w 0xace30d8edc8553 0x21dc475806911c5 0x1faa034c5370a96 0x1c14477822901be))))) (q (q (q (q (w 0x237c41b80ef191a 0xd2e2a38b2b0ce6 0x3b741b2c70511e5 0x21dc0148e1686d7) (w 0x16bc2d38c4d0696 0x23cc2c388990b36 0x169c44c434b91d2 0x91612d8244884b)) (q (w 0x132a213c3c11089 0x279c06c44338342 0xf7c1ee81cf12d6 0x39407582030e52) (w 0x36665e83130652 0x130a0e7c70711e5 0xc2c43041c98392 0x72225bc64b1f16))) (q (q (w 0x212c5a18ad301e2 0x237c41b88e30886 0x144446d88dd14ca 0x23a445c8483006a) (w 0x1b7a0e4c8ef039e 0x9c44098247018e 0xca444c80e3163a 0x19b42a28f710082)) (q (w 0xc4c47781c900da 0xbac47a835511b6 0xd428888dd14ca 0x73c47488b90906) (w 0x1fc420b87a4818f 0x1de438187290e4e 0x8545418ad30c1e 0x237c41b806d096e)))) (q (q (q (w 0xc4c27a8227029e 0x72624180350a6e 0x110c32b86890469 0x14dc06381c911c6) (w 0x120c47a80350a22 0x29940e788e905d6 0x23740a7883711b6 0x276c13540c79172)) (q (w 0x2a2c4c3838500ce 0xd5406388dd0496 0x3e4417b41c99172 0x183c5938439051e) (w 0xca401182150392 0xd42a0832b11be 0xa3a0e4c14f1172 0x1cd217bcb2705ee))) (q (q (w 0xbdc12589871cca 0x1bfc18a8317044e 0x31c19588df0392 0x53c45c803506aa) (w 0x138c20f88f48393 0xbde1aa81330496 0x8ac27186cb11e9 0x7244c882f7164e)) (q (w 0xd5409980c711ba 0x72630d88b9006a 0x22e40e4871711c5 0x204c3378ab885ef) (w 0xd428880410486 0x105e03683551c1a 0x20420b866f04e1 0x4cc46e82f711ea)))))) (q (q (q (q (q (w 0x238c036861b06aa 0x261a138c8b90392 0x9c4125825b1392 0xd5406381c911c6) (w 0x31144c341c99172 0xd5415a824b04e3 0x31c1aa8270856b 0x724477866b1172)) (q (w 0x19ac47742719172 0x338217bc8b90392 0x185438488e9155e 0x171428985a50c2e) (w 0x15040a48ac50fde 0x4cc19588df106e 0x23bc15a803506aa 0x9c411580c70392))) (q (q (w 0x1c144c841499172 0x238c0af88e905d6 0x23bc45c88dd0292 0x1a2c40941498392) (w 0x52447a8a471f16 0xd54138824305ee 0x23b2063c0c71172 0x8ea0a4c9c30402)) (q (w 0x57e31686310586 0x120c0e4c1cf11d1 0xae41ee40c7818e 0x1c1c4744271858a) (w 0x9c613886b6856b 0xbde1158c230495 0x25aa063c21f018d 0xd9447744179a2e)))) (q (q (q (w 0x19e430440c7818e 0x11721b2c75b0b56 0x171a22ec4ab094e 0x129e3b281f10b42) (w 0xfd2255c7650119 0x12de06381e90002 0xfcc1fa82c71471 0xdf2163c0c70002)) (q (w 0xfc41fa8aa907de 0x41c09c81c718a2 0x21dc07782c7068a 0x724280834b096e) (w 0x23cc16588f506c2 0xb3474042c7818e 0xfc21a5c8911472 0x236c546834b135e))) (q (q (w 0x26ba163c0c7058e 0xb1c44c41e583ca 0xa3614683f2858f 0x23ca1a5c9af07f5) (w 0xd2c063837d8ec2 0xd2e06382c7076a 0x31c4fe81ed1131 0x1a2163c2c70696)) (q (w 0x31c298854f0a8e 0x7941f940698392 0xb1a0e4c76507ea 0xd441b5406980d2) (w 0x34e2034c069018e 0x194c50240c7863a 0x26bc5db41e58e26 0xd2e0f88898858f))))) (q (q (q (q (w 0xb6218ec31d1df1 0x174c22142d9888e 0x10c19e874f093e 0x16e4286436b8eb2) (w 0x127e7af873087df 0x12de3a581c30bc1 0x80412886af07d5 0x89c3898d07043e)) (q (w 0x30f41618a950216 0x1d5c6bb899484a3 0x158c475800311ea 0x23641ab806d02c2) (w 0x3b6a263c1e900d2 0x25522a2c7051bb6 0x1d422cfc159020e 0x1b3c3a44445888a))) (q (q (w 0x1cc47af85cf0252 0x16ae44c85a703d6 0xf122eec0210101 0x1a446c88df106e) (w 0x233c2e181ae8c0b 0x3594234462d821a 0x295c1bc80a710ca 0x5d447589d3138e)) (q (w 0x237c3498f5f1856 0x23d43a9860511b6 0x151c28080210102 0x1c1447782271132) (w 0x1a446c8311056a 0x2b1c33782b288d3 0x166c2d784ef189a 0x2264234873113a6)))) (q (q (q (w 0x1d4c477860511b6 0x84382808111ea 0x120c2d582b50a02 0x20447a875307a6) (w 0xad428080210e0a 0x11a632687808567 0x13dc339845d0111 0x29c2828c4d00aa)) (q (w 0x274c2c3859b0b5e 0x10dc23486870e62 0x8543b5877f1dfe 0x251444c821f1172) (w 0x1fd42a58657044e 0x23d43a982b311c6 0x20dc38288ef0102 0x140430288db11be))) (q (q (w 0x9a02ac2b50042 0xcda159c3db07b2 0x302c41f42b58722 0x23ca1edcb2b0ed6) (w 0x192c31f405580aa 0x289433786e488bb 0x18342eb867688d3 0x236a241c6790c0e)) (q (w 0xd2c46e45ab86ea 0xe94316434b80aa 0x376c43b41cb8396 0x23a45128be51132) (w 0x117446e4605839e 0x181445c445d80aa 0x1a446c8b19043e 0x23cc02a88dd0ec2))))))) (q (q (q (q (q (q (w 0xeb61d683748c0b 0xdf602a837d11b9 0x3134316cf5f1ce9 0x1a44aa88d88c7b) (w 0x41c09282c70c7f 0x15446e81e906fa 0xd5c263802c824b 0x23740f481251c2e)) (q (w 0x94439f402d80aa 0x1f2439083830e82 0x42c10a80df13ba 0xcdc1138229191a) (w 0x153c07783110e26 0x243417a83f6824b 0x115447880a7137a 0x20dc09288f5044e))) (q (q (w 0x22e4188860511be 0x23bc0e788e9043e 0xdf402a88dd0e0a 0x127a128c06911b2) (w 0x21dc1be82510b4e 0x37ac47a4251805a 0x9440f88a39024a 0x23bc30288df106e)) (q (w 0x236402a88dd0e0a 0x23a4016887700d2 0xcc46114251839e 0x71c51c81390cce) (w 0x177c3568a3107ee 0x1c4c22e874d0e96 0x3bc2a7821f1172 0x1c1447781cf11d2)))) (q (q (q (w 0x23641be805511ba 0x37a163c38500d2 0x1e6c6468169182a 0xe941c187c90f8e) (w 0x20dc16388f5073a 0x1c14477860511be 0x3bc03488d900aa 0xb1e0e788e90a9e)) (q (w 0x181c1fb85d51461 0xe1416385a703e2 0x1c14477821f1172 0xb1e1be805511ba) (w 0x21dc16389e104a1 0x23641888713005a 0x36c768402d80d2 0x1a450481b30016))) (q (q (w 0x1732128c05511ba 0x98429588f5024a 0x87c45c830904a2 0x236446f88370266) (w 0x181402a88dd00d2 0x22e2128c49111d2 0xc44263845513ca 0x21dc551806911b2)) (q (w 0x166c0e788ef04a2 0xdf402a88dd0e0a 0x41c31f4251805a 0x323c47a425184a2) (w 0x236c0f4839d07ee 0xe141638eb710ee 0xb42cd873104a2 0x15446e806911b2))))) (q (q (q (q (w 0xb6479889906fa 0x16aa128cf5f11e5 0x23d40928385073a 0x1cc412885d90b06) (w 0x1a446c88df106e 0x946479860500aa 0x32c4765822913b9 0x19cc11380ef042a)) (q (w 0x9442c3859b189a 0x1c1447788df106e 0x1244316425191e6 0x14c4479825104c3) (w 0x34540cd816884a3 0x1fc460a87a306c6 0x28bc46d419b93ba 0x66c390872711ea))) (q (q (w 0x384430e85030e06 0x20dc2c387310d0e 0x181402a88dd11be 0x85411380ef11e6) (w 0x1a446c87130622 0x29c15d8886858f 0x26f45dc833706de 0xbd6188874d070a)) (q (w 0x23d2092c39d0249 0x341c4f3812505ea 0x2ccc06f87c90706 0x8a464682c71d96) (w 0x237c41b8227042a 0x181402a88dd0e26 0xb1e077806911b2 0x197c46d8b210c79)))) (q (q (q (w 0x117432588f5024a 0x1c144778251058e 0x1a446c88df106e 0x21dc2af860500aa) (w 0x156c47488f30ac6 0x23743b0802d0a62 0xb644c88f300aa 0x18142c383271851)) (q (w 0x1c1c474802d11d6 0x8bc4d7854484a3 0x21dc12887311ebe 0x236418888991886) (w 0x23a401688eb00d2 0x237447a87570e0e 0x10f476e425180aa 0x237476f834b070a))) (q (q (w 0xb1e03488d900aa 0x13ac163864710ed 0x1c1402a88dd0ec6 0x1a446c82510006) (w 0xc212802d11d6 0x23ac03488d904a2 0x98a016c8f3005a 0x3bc7634069842a)) (q (w 0x169c1938afe84a3 0x2a9c34387310b0e 0x181438288ef0fea 0x22640e788e911c6) (w 0x23743b0802d11e6 0x1cc2016c8f300aa 0xdfc4b640559cf6 0x7f639281fc839f)))))) (q (q (q (q (q (w 0xb4c1b381a513cd 0xc4c244827b0e4e 0x15f411089e6834b 0x9e43a08c9b01a6) (w 0xc440a78a9506d2 0x76a069c72506fe 0x98e383802d0e0a 0x225413cc5151115)) (q (w 0x93c31a812684f7 0x93e7c684f2824f 0x2b92163c4eb1341 0x28c437241df83be) (w 0x1904021833d12ae 0x1b944d782c885eb 0x34b2164c6410086 0x8ea1a5c6bb096e))) (q (q (w 0xb142f642c18582 0xda62c4850486c7 0xdf60e681d50f0d 0x10962fa85770be5) (w 0xf8c6b882e70f0d 0x156429342e786fa 0x1404175868888ab 0x4f201ec60f007a)) (q (w 0x2c6027845b0162 0x116e4cd8707136d 0x22da22ec7610f21 0xd44165849f81a2) (w 0xa4c166809a8597 0xd5c4d6409b96ce 0x131e2998504896f 0xa92281cbdb0059)))) (q (q (q (w 0x27543a64515936a 0x1516181802c8a67 0x28144fa8617110d 0x27322bec2330e3a) (w 0x162638d84391a9a 0xb22d5ca290059 0x8b43c345d597ae 0xa2c1e545ed9d7a)) (q (w 0xb3e34c8685059e 0x180a1e5c1e30035 0x119a302c4eb0eb2 0x1c3c18744678b82) (w 0x18762eb801a861f 0x18b668085a71151 0x18b431ac5a31875 0x123c24c85b08c5b))) (q (q (w 0x13cc06082748c7b 0x102231fc6eb1d62 0x190600c800f002e 0xfca323c4eb0c8d) (w 0x199e18186a30172 0x6ba33bc5950c59 0xe9469d88cf033e 0xebc082419f8b86)) (q (w 0x6be3368826820b 0xf2a1d2cc650059 0x1c3c52543cb89d6 0x323420c88e48b87) (w 0x172076c0ed1302 0x1761cc8bb90576 0xb20a2c6bb0289 0x247437643999406))))) (q (q (q (q (w 0x189a171c2db05c6 0x152c444441986f6 0x1a2e0d086608c4f 0x2fa234bc6a11a39) (w 0xbd41648875003e 0xb2434986968593 0x3472164c0431f42 0x87c43a46978b46)) (q (w 0x1c14221888f046a 0x8d644984490592 0x21ca164c4390b85 0x1dbc439469983be) (w 0x1a8c4ea86b7860a 0x224c111802d0d7f 0x222c35b8a488d97 0x1d2c35685c30872))) (q (q (w 0x8d4111802d0d46 0x1a5a11ac6cb1126 0x169c43946978b26 0x173c67f8d1c8d6f) (w 0x1822365c75f0d6e 0x1d2436186d50d32 0x3b043af86b70d96 0x1cc234cc75f0d6e)) (q (w 0x88c01646cb8ebe 0x223c36586d58d46 0x17e469646df8e0a 0x1a6436f8697158e) (w 0x88c44746978ebe 0x1adc74e802d0e0a 0x1a5c44a891110fa 0x1a6618c87028d2f)))) (q (q (q (w 0x1f4c35f81450e95 0x3c435a802d0ea6 0x2224194887301d2 0x21fc1bd83130e0e) (w 0x244444a86971056 0xea4337806a828b 0x138c0e0835f146e 0x220c317822b1ece)) (q (w 0x53c11a864b0c1e 0x1ab43a6887107a6 0x244444a83c10e96 0x51443d875319fa) (w 0x21ca0a2c911112a 0x51443e87611476 0x21f20a2c70517d6 0x386c43a42359222))) (q (q (w 0x1ac42978efb08c6 0x1cfc08386ad08ca 0x1ccc13d8719152a 0x51443c839d0e4a) (w 0x1ea42dc86970ae6 0x1a5c399827b16d2 0x51443c839d0e4a 0x193c67e427b8e0e)) (q (w 0x72449e435f9126 0x7264f2864f070a 0xea632a8cdd1ad1 0x15f43bd80ed08b5) (w 0x27d408680390c9e 0x2a3c2fa40ed8466 0xba40e884db127a 0x27d4558802d01da))))))))) (q (q (q (q (q (q (q (q (w 0xadc32789b70466 0x8c63040ed9396 0x1f743f2876b0ef6 0x8c076843a8047) (w 0x185c30a83a9056e 0x18cc01c8111021a 0x272c4fa89df03ca 0x8cc32987131dd6)) (q (w 0xd740e440ed8aaa 0x272c19682590656 0x3b4119865313ea 0xa444cd41c986be) (w 0x10dc4d281c90042 0x193c31981070222 0x8cc329871313ea 0x1c14076c35f01da))) (q (q (w 0xb6c55588b48393 0x272c31983850752 0x7943b286171dd6 0x21ac4cf80211282) (w 0xd7c38981c912c6 0x3b438486530466 0x194c08889f48393 0x14b44d4432d8466)) (q (w 0x112438485730e0a 0xea415b80230876 0x41c0868617086e 0x79431989cb0072) (w 0x1c4c77589f513be 0x155407682330ca6 0x8e1af832d0392 0x3bec49e84fb1249)))) (q (q (q (w 0x96419589b91d56 0x194c4e583850046 0xc0c5e340ed8c9e 0x8c3ab8a3307ee) (w 0x3b432989cb070a 0x29c1ed87868393 0x1c1c4e985871336 0x249467b80010e62)) (q (w 0x24f41c3838f042e 0x1c4c4ef80ed0392 0x27d40d480390c9e 0x185c32989cb0466) (w 0x3b632789b703ca 0x24a445a807f1acd 0xfdc3ad89bf1df6 0x250418182af049a))) (q (q (w 0x194c4e583850046 0x1c1401680ed0d3e 0x17ca076c21701da 0x1f8421d41c99db2) (w 0x2b0c05680510392 0xca418e89e880a3 0xacc1eb8cdd057a 0xf5412f40ad8e26)) (q (w 0x10ec066844f13c6 0x1e5c3f281c90232 0x1443c5877b1022 0x8cc3298713015a) (w 0xe3c1c981a90072 0x18cc4ef80230266 0x1bfc11989f50e26 0x272c07681e50c2e))))) (q (q (q (q (w 0x374c3bb40518ca6 0x2b666e825f13d2 0xba41ec87851a3d 0x12c0898517015a) (w 0x185c076838f00a2 0x18cc4e580390352 0x1c4c4fa89df03ca 0x2692025c2330ca6)) (q (w 0x194c4e540519e9a 0x193c2a38050815b 0x41c296804b0a7a 0x8cc319843713ea) (w 0x12c29887130ca6 0x1463278ffc8097 0x22c2066c5a71161 0x25d43af80cd1546))) (q (q (w 0x194c38986330872 0x33602580230466 0x332076c4390c65 0x146028864f0e0a) (w 0x1d640568393137d 0x161c19140ad8096 0x15ac27586470cd2 0x14dc27a80ed12f2)) (q (w 0x2b417140cd8eca 0x334023894104be 0x954334899f08f6 0x15ac275864f136e) (w 0x1444d480ed12f2 0x8c11986530e26 0x1bb2023c0410096 0x58a028c4eb0cd2)))) (q (q (q (w 0x18e2056c16101b6 0x1bdc2dc85d30e7a 0x1c4c32781e50e5a 0x8c02580470ac2) (w 0x11e1c38a788047 0x22b2066ca1d07ed 0x250206dc8730222 0x1d2c076ca190eba)) (q (w 0xb2089c385008e 0x1d3c10b85d7019a 0x44c0fb838501da 0x8cc61e831913ca) (w 0x33601186ad161a 0x334089c49f137d 0x3142066c233187a 0x3c440f881618e0e))) (q (q (w 0x5820f2c9bf116e 0x224a0b0c1f10b4e 0x174c06d8161072e 0x36e0f280ed0e9e) (w 0x4440768a691271 0x36c1c2887d008e 0x8c3568259019a 0xce461e8b0d06c2)) (q (w 0x27941c287130466 0x27b469440478632 0x1014318404d809a 0x32dc68440cd8802) (w 0x36e1198c3d161a 0x59c0298a6706d9 0x1224393867b09ba 0x13443e187f30f3a)))))) (q (q (q (q (q (w 0x13404887850f0e 0xe6c18c85f3094a 0x1f0c176404d8466 0x4dc048878704be) (w 0x1d3c2dc804d03a2 0x1ab4775855501b6 0x30f45718b0d0046 0xe141958ce90672)) (q (w 0x11c18c89e50736 0x1c4c3298233019a 0x2a4057825e809b 0x1d5c3a5409183ae) (w 0x13443e88930153 0xe1458680230d5a 0x32d4026c31913ca 0x1344df8233187a))) (q (q (w 0x26fa026c233187a 0x22dc1198c3d01a2 0xb2066c233187a 0x8142c387d3042e) (w 0x27941cd804d0266 0x2b8c18c832b19d2 0x11c58689410e26 0x32dc3a740d1819a)) (q (w 0x8c35680d10b72 0xc644f28385187a 0x33458689410466 0x3442a38e9a81a3) (w 0x11e0238b0d1282 0x2a601186ad0151 0x85c016875b13dd 0x11c05488b503d2)))) (q (q (q (w 0x27941c2804d019a 0xd445f40478632 0xa94016404d91f2 0x3360d685fc8153) (w 0x34616182c51771 0x293206dc2830059 0x3b61ab809f03c2 0x34a09bc0e917f9)) (q (w 0x940cd40d3873a 0x1be439085091996 0x161c1ed416181de 0x75e307828e8337) (w 0x7861c28acf1319 0x1dda073c0e71695 0xb9416e89e90b1a 0x195410682191dfa))) (q (q (w 0x79611980531562 0x230c39d81ad074d 0x1bfc18c86310876 0xb143e787dd0042) (w 0x221c17289b0849b 0xb141268339021a 0x8cc77582190ed6 0x44421d410d841a)) (q (w 0x43437883330c62 0x864106876b0fba 0x153c0f282331dd6 0x8cc3298eeb0046) (w 0xc04016410d8e26 0x83617f802c83cb 0xb210cc2fd0059 0x1a8c016424d8d4e))))) (q (q (q (q (w 0xa0e352802c84ab 0xb2152c6950059 0xa9c01642af855e 0xace354802c854f) (w 0xb203ec07d0059 0xaac01640838106 0xa4e14c82928557 0x21214ac2990529)) (q (w 0xbec01640858532 0xa1e143802c857b 0xb203fc07f0059 0xa2c01642898512) (w 0xb16178802c8517 0xb216ec2f30059 0xa0401642e3860a 0xa16142802c8503))) (q (q (w 0xb203cc0790059 0x294c016407b80f6 0xba6542802c85cb 0xb2176cb570059) (w 0x2eb401642f19752 0xbee4da802c85e7 0xb217ecb650059 0x1dbc01642ff9416)) (q (w 0xc0e5fa802c8603 0xb2182cc350059 0x287401643239d3a 0xcce618802c865b) (w 0xb219ccc2d0059 0x27bc016435f929a 0xe5e14c8d6486db 0xb21cdcda30059)))) (q (q (q (w 0x304c01643a7968e 0xf5614c89508753 0xb2156c2ad0059 0x39fc01643d997fe) (w 0x116e6fd802c889f 0x2642231c9f30059 0x1e9c01644658532 0xf361e6802c8913)) (q (w 0x296a24fcc790059 0x31c401644a58532 0x125e24b802c89a3 0x262a217c42f0059) (w 0x3acc01644dd8532 0x13ee746802c89c7 0xb22beca1f0059 0x182c016458d8fa6))) (q (q (w 0x17f6643802c8be7 0xb2305cc630059 0x1f0401646018c02 0x18e6530802c8c67) (w 0xb21d0c3a10059 0x2c5c016464f8cca 0x1996583802c8cab 0xb20aac1550059)) (q (w 0x19d4016467b8ee2 0x61e14c81868ceb 0xb2177c2ef0059 0x674016417d82fa) (w 0x2e605c802c833b 0xb234acbcb0059 0x29dc0164495892a 0x79e0f3802c8d3f))))))) (q (q (q (q (q (q (w 0xb2351c6c90059 0xa6472642a18542 0x12f625e802c8d4b 0xb20b2c1650059) (w 0xa64131447188e2 0x26e14c809a84c7 0xb214cc5150059 0x199c01642cf859e)) (q (w 0x14562a48694805b 0x5c00788e11101 0x241401088788ccf 0xa2434246a791f2) (w 0x199e00c86668513 0xf7c6fb80af1bd9 0x53c325860f07ba 0x210c01488328d53))) (q (q (w 0xd2a35bc82b1076 0x18ac00d434b893a 0x224a35fc0a50bae 0xa2c155445188a2) (w 0x13a42d846c9854a 0x45608a82b48dbf 0xad61e98311127d 0x149c370c0370b75)) (q (w 0x16442e686070cf2 0xa9a378c7650ab2 0x139420d46f38d06 0x2f9c3e286ec8837) (w 0x2852236c49308da 0x17342b846fb86b6 0x1882385c60d0c12 0x227a38bc30906a2)))) (q (q (q (w 0x266417f471d8f1a 0x1cb61d080a48e47 0xfca39ac20f110d 0x16ac52783b3058a) (w 0x42c3e542c586a6 0x2f9411381390706 0x20bc5da81c701de 0x21cc2a783d31142)) (q (w 0x227422e889b0d7a 0x2e41fd4737857a 0xd5c1118255074e 0x2e644b83090ec2) (w 0x279c68c8277054d 0x1c9418c82270446 0x30f4381823709ee 0x228441788b70e4a))) (q (q (w 0xc6444b83090c1e 0x3b2c44e870f1a0e 0x21cc2a7889b0b0e 0xc6645889590172) (w 0x22b44528b011339 0x3bc2858c290822 0x225c18487610632 0x22c405c88730a9e)) (q (w 0x22c436a858712b2 0xc6411183228633 0xb42d543199162 0xc641a887610446) (w 0xb64588959112e 0x7842368bbf1151 0x95419187370742 0x8541138223085e))))) (q (q (q (q (w 0xc24439889b056a 0xd844ae86bd08ba 0x22844588761005a 0x3fa016c8b50e0a) (w 0x6ac30b8615155e 0x574286858916ee 0x228441788a51aaa 0x22d445b87550e1e)) (q (w 0x226c01a84f50a6e 0xb444f802110e6 0xd4288804101c2 0xbac44d802110e6) (w 0x3fe016889f0a02 0xc660f183c713a1 0x18b445484df0c19 0xf1c363874d0b9e))) (q (q (w 0x18321d3c8b50eaa 0x28fc2768475169a 0x13d418c83a7014a 0x18a445680410a6e) (w 0x2aec01088730ad6 0x140417588b70eaa 0xc66016889f116a 0x1bfc30b8aaf0651)) (q (w 0x16245bb81ab074f 0x22b427a8d550a1a 0x229401b854b069a 0x3fc44b86530632) (w 0x1c3c450882f0eaa 0x226c45a802110e6 0x227c28082eb116e 0x17041d340ff805a)))) (q (q (q (w 0x3554286858916ee 0x1c3c450882f09ea 0x140417588b70042 0x3fc2a3802d113e) (w 0x225a18cc8a50ca2 0x21cc18c8523006a 0x226c016889f0042 0xa8a18cc8b50002)) (q (w 0x6b450342a385c2 0xa8c1be878707be 0x1dac3fb877d00ae 0x36d410789e916aa) (w 0x15e2a380210ca6 0xf7c15b84670f0d 0x2920d6c82f07c6 0x102c0ac81230c6e))) (q (q (w 0x17ac5978bab01c6 0xdf408b82b119f2 0x1e4c0d681c7039a 0x13d403683550e1e) (w 0x225c01a85110082 0x1d1418c844900ae 0x228456980ff0a8e 0x84439889b105e)) (q (w 0x2bba0d6c02d113e 0x51c4588825049a 0xca40718211042a 0x51e03681ff062a) (w 0x29c08b89d5198d 0x1dac3cb81ad010e 0x225c01a81470ee6 0x1d1418c844900ae)))))) (q (q (q (q (q (w 0x20bc56980ff0a8e 0x22d401088731142 0x140417588b71136 0x22b202bc02d113e) (w 0xdc2a5868908fe 0x21cc387882f114a 0x140417588b70042 0x22c4325802d113e)) (q (w 0x83404640ff9ec2 0x22c411180ff04aa 0xbac45b87551ec2 0x22d4016889f0a02) (w 0x20bc01340ff8716 0xb444f80571142 0x2efc03e88a8828f 0x1cc44e982af085e))) (q (q (w 0x2b4c2268255041a 0xe141c3838f113a 0x3fc6b888a1105e 0x22dc45a875300ae) (w 0xb444f850105d6 0x337c5e140ff828e 0x3fc44b80230d5a 0xbac45b80570ea6)) (q (w 0xb444f88b50a02 0x22dc3a9874a80af 0x227c45a83850726 0x2f0c01186ad005a) (w 0x47c56540ff912e 0x109c3988375012a 0x412a83c113a6 0x3ddc20f8381116e)))) (q (q (q (w 0x8443980ff1136 0x15c016889f116a 0x152c2088c0281ff 0x274c2c38b01114a) (w 0x412a820d0e62 0x22c407f80570702 0x8420f88b70e0a 0x3ddc45a802d113e)) (q (w 0x2592016c02d00ae 0x49444d40578e4e 0x153c07785930e2e 0x21cc26288a9116e) (w 0x2e442084bd05ea 0xaf43b0832304aa 0xf4c111821f112e 0xb428088a1105e))) (q (q (w 0x227418987051162 0x219c10c826a8173 0x3fe12583551f16 0xe1c19a822b10d1) (w 0x88c44b80ff1136 0x177443988b7043e 0xc4c05c889f0042 0x140438288b1029e)) (q (w 0xd9a05cc89d005a 0x17415d81670e52 0xe1c19a823d0116 0xaba02ec313029e) (w 0x9bc11180b704aa 0x8ac382833d1162 0xe144c68bb9060e 0x14d2045c0b9005a))))) (q (q (q (q (w 0x88c09c83830216 0xc241fb88b1038e 0x153c07787610e0a 0x22844178873098a) (w 0x22c18883610a02 0x213444b889f0172 0x22e44b80b9113e 0x2de000825505e9)) (q (w 0x186c11185dd116e 0x22c44b802d0a02 0x22da045cf27029a 0x226c01684c90d1a) (w 0x3fa207fc0b90116 0x226c07f889f13ae 0xb601680b90116 0xcf412589c91f15))) (q (q (w 0xb601688b48117 0x1b412287ff1421 0xaf40d740b984b6 0x1c941c6820281ff) (w 0x333209cc419024b 0x1f4157402d805a 0x5dc052833905de 0xdcc1ba80db02f6)) (q (w 0x32e465e841680fb 0xdb20a3c21d041e 0xb20a6c7650cf2 0xcfc268416783e2) (w 0x7ac016417780fe 0x6b62d0802c82f7 0x6be4c680670b3d 0xb20f5c5630171)))) (q (q (q (w 0x18420440fd81fa 0x2e456084ae8407 0x1b4337865f0882 0xc46640b98ac6) (w 0x8f656f81128433 0x1452126c4391a5d 0x36c14c425b8bfa 0x1bdc1b187428547)) (q (w 0x33a41028ebd0d66 0x81439d8bc2840b 0xc02025c19f0096 0xdb2102c9d305c6) (w 0x169c01642b1931a 0xaec3af8ec08577 0xbd60df893685c3 0xc062c985a318a9))) (q (q (w 0xb84180862b0c11 0x5ec30443198ebe 0x1d7c18c80210d2e 0xc642c9862c8633) (w 0x1c1c17a431985c2 0xc663af89cf0632 0x4a419cc1df0059 0x1d7c17086a10cce)) (q (w 0x1cc21a6c319012e 0x1d7c1a6870715ae 0x2b5c304434d85c2 0x1d7c1a6856703ea) (w 0x18b21a6c31905c2 0xdb630483678252 0xd34010869703ea 0xd3618c875f05c2)))))))) (q (q (q (q (q (q (w 0xd3418083390c11 0x1d7c1708319012e 0x1d3c36183388603 0xb841b683010ebe) (w 0x1c1c2f343018ebe 0x1d7c2fd85ff0633 0xb84333885b0602 0x13ac01b85fb09ca)) (q (w 0xce63af88af0602 0x183c147885b1271 0x24f462a89310d8a 0xdc27282e10672) (w 0x17ec38288af09d6 0xc6219cc75f0602 0x17fc19c86ad0c86 0xc663af83010bf6))) (q (q (w 0x277219cc2231f29 0x75c7ca434d881a 0x2940dd85851e8a 0x1d343a486ad0d86) (w 0xc642b0876d106a 0x13ac2fd87050a66 0x22bc18084e509e2 0x1cc20ddc2e10ebe)) (q (w 0x1d7c0dd81d78bee 0xc6610d8c928603 0xc04350833904a9 0xb840dd85cf0e0a) (w 0x181c047862a8377 0x3e54047c5cf0b26 0x1a6c0dd82e10ebe 0x102407043018d42)))) (q (q (q (w 0x3c00b86671926 0x1b5418043398032 0x6ec3af808e8603 0xc0436582e10c5a) (w 0x7e41b38482811f 0x1d7c27582e1012e 0x19e430e4097811e 0xbe45f841bb814a)) (q (w 0xc0404b81ba8603 0x25e3af808f09d6 0x23c170862d06c9 0x19e4094809703ae) (w 0x13ac3af808f0602 0x18342e98570812f 0x19e4094862d06ca 0x1c1c170875f0602))) (q (q (w 0x242204bc097011e 0x26f40ddc74d0bae 0x23c3af809709e2 0x26f43af81ba812f) (w 0x95a0ddc08f09e2 0x1bb402187471592 0x175c4d780a50dd2 0x25c38283650c8e)) (q (w 0x18b43af808f0602 0x7dc170875f0252 0x25e0dd808f012e 0x1d7c1b2823f0e99) (w 0x3bb2047c2bb011e 0x25c12a808f0b9e 0x212418c408f85c2 0x5c2048c5904aa))))) (q (q (q (q (w 0x25e350800f0032 0x3bbc3af862d0e61 0x6ee73a802c8253 0x19c20ebc1f713b1) (w 0x8fe349885f021e 0x2342094c2e10251 0x266a12bc64b0ca6 0xe9215dc93d0bba)) (q (w 0xb4170c75f0b4e 0x84e11282128603 0x1cc412a82230575 0x23c08987050e0e) (w 0x8963af81290b26 0xb215dc68704a1 0x186404241ef83de 0x160c0168085832a))) (q (q (w 0x1244306860709e2 0x164c11281f70646 0x81a18cc75f0252 0x1cc41fd89af0dba) (w 0x89409485930ebe 0x86c32688c4840f 0xd945e188d086cb 0x1b3c1fb8045070a)) (q (w 0x5bc54f89af0db6 0xd5c0a981930b06 0x121449f82070d0e 0x110c01682630e62) (w 0x7dc32383190ac2 0x89419183d30e0a 0x54e094875f0b26 0x4bc1ae86e10a5d)))) (q (q (q (w 0x5cc4fe85e707a2 0xfdc2c1817502de 0x1c2c27886dd010a 0x1c1c1918491011e) (w 0x7c4103873102a6 0x1d7c0948593044a 0x1a5c6248924810b 0x64c0ca81870446)) (q (w 0x21427586090b06 0x1c140f882630e62 0x164c11287070646 0x2160a981290ebe) (w 0xb2047c4470dc9 0xa143424085810a 0x54e22889408253 0x5be06d867902a9))) (q (q (w 0xa6a0c3c4a70059 0xd443cc41f1873a 0x8963838b84840f 0x25e2131c1010059) (w 0x7a40164225844a 0xa6e042897883d3 0xb218cc6770059 0x165401643658b36)) (q (w 0xb21b6c60906cf 0xc487438b970e 0x267a1d3c9a9071b 0x2144a04417810a) (w 0x107e23586e68833 0x6a213c4ef1f51 0xc7a233c55f0b9a 0x109c1d080a511fa)))))) (q (q (q (q (w 0x11ae3b0854504aa 0x55a236c1990059 0x1b8a0abc6cf0d9a 0x1d6c25b424f849e) (w 0x1d940eb44758226 0xdfc15e447f8612 0x174c0894483924a 0x12be3ac8112894f)) (q (w 0xbd425bc001133d 0x1a1217ac3d306c2 0x30c04244bd8516 0x2044cf894f0702) (w 0x161c2fa44c59de2 0x9540e985550e62 0x2044cf84c5010a 0x30a25bc4b71de2))) (q (q (w 0x2cc4c940c38702 0xf7c1f18d6f072a 0x19521cac0c303a6 0xdcc0b6835f05de) (w 0x30c465838506ea 0x1c1404083950316 0x215c4a789a7096e 0xbd448f802d133e)) (q (w 0xb6c21784be86bf 0xe540c5835f07c2 0x74c25b89a710ae 0x1c1404080c304c2) (w 0x247c1e98001129e 0x2144cf802d05ea 0x3344c94081933e 0xf844828a050472)))) (q (q (q (w 0xf04325860f0c5e 0x1d3445786ad070a 0x161c2f885b90e92 0x53c4e98731014e) (w 0x9540e98555037e 0x215c4cf80850ea6 0x30e4cd80810226 0x187a0c5c1a31895)) (q (w 0x267a0d1c20d067a 0x6fe0408113016e 0xf1448f81e70059 0x204089894f10ae) (w 0xb4231896e84c3 0x2847c5822b164e 0x9844828355006a 0xbba130c0810226))) (q (w 0xd541218b391cca 0x8ac2d2896e85eb 0x20c4030826b02ca 0x183c1aa803505ea) (w 0x2f5841a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2105597),(1,69825498636343),(3,14942159955973048942596),(4,1153027619761234080),(7,128657491853445),(8,9445795941159391469737),(9,9445791439210440949862),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(15,15638241382),(16,5704785945),(17,60480052191273),(19,2435262985794327339014),(20,106115154387097),(21,1026937276964839561),(22,156),(26,100616656592982),(27,13423403111),(30,19608222563472465615807667543755726908),(31,1144045712696524903),(32,14362927207),(33,17114718310),(34,130857454583910),(35,56628808704041),(36,9445795944457456451686),(37,16625997382589686629092938503602780513077391859736),(38,7084238822330750910504),(40,9445795941158921568352),(42,633901773379523445728943349780),(43,4353913542086423437362),(44,9740205152083120300036),(45,62870636594534725597626501),(46,48854848737163303372935807856091086866),(52,581862347161830241713740890116),(53,8560194570494699421841),(55,756688309946753156),(56,900803498022609028),(57,1825629815405912092242252031639556),(58,900812294652502148),(59,64382716314351885700243604),(60,79724056453164),(61,86321394720812),(62,8707718989535788556332),(63,86321126219820),(64,116556756058177),(65,112710479093804),(66,2072672),(68,269902968419188930727374897158),(69,9408668240539964088422),(70,9445795925764081000544),(71,9445795942806511280230),(72,2109529069008961982502910709399558),(73,127556637737062),(75,9335119983066211606630),(76,1139539363417579677),(77,8560127013751039508525),(78,9445804952208547586144),(80,828762947891437715),(81,9445804936813304217769),(82,11678236816),(84,96768432898092),(86,7969822190145161552008),(88,31435318265738588806365201),(90,29319144566479895058849804),(91,1148557004542623788),(92,7933005280784667582566),(94,130855172620390),(97,8412670106916408885273),(99,4501537032622934777875),(102,6375792671),(103,21103887920845596129207214610399272966),(104,7449534511),(105,38386973738384790640762886),(106,436884902009856031),(108,163427732517905447566274928646),(109,102816082649132),(110,122608030015637),(111,1787984581832622086),(112,905332388095271008),(115,3247009793179455217672),(118,65289927228429318027944084),(121,207993875130454222513822023684),(123,7379521881134630494280),(126,14295441557),(127,8449514115398290841644),(130,986394433816969375),(132,8117522257818525302825),(134,255041340201673087950111580166),(135,100067035119783),(137,2080894),(138,4353823450300854714399),(139,10256632915856673923090),(140,688330328327437770552456183826),(141,10256777044239291965458),(142,64382199801014222205427859),(144,972895730300821651),(146,4685770268035720093702),(147,1071974371340607590),(148,1071986469458272300),(149,1044935730206630041),(151,819742003801809042),(152,963857191877664914),(155,222854899180158616963282804742),(156,571993440922329094),(159,240186966424658279864740249606),(160,31435871735624143372337174),(161,819750800901554279),(162,139100503080984),(163,19949674370619379611279366),(164,163426221065419963260645613572),(165,4021867639112643133484),(166,869299193364873260),(167,119),(168,100067035111527),(169,138552693751960),(170,77378373754332714565304364),(171,72242062383997421423632537),(174,7379521881134630510695),(175,5963320608758734235036160794886178),(176,172883881101906699988613673470940667912198),(178,905324691513876524),(179,12953329760),(181,905324692453531806),(183,5192774760820868119044211188957228),(187,69217902962370351694127148),(189,10805780576),(190,119859318120492),(191,527423212563747031865845940357),(193,50583374045209),(195,117111478820960),(197,405371247275474967),(205,118785115634381396918943750),(206,631405641838425546091830345772),(207,38387748641265619046948895),(208,15638012006),(209,6789163011583706447916),(210,2170381253811978618259454057037828),(211,4686004452467564494879),(214,14832803936),(215,32071499801590584419009971985347756087),(217,77378373718300618474578066),(218,1004417622379003936),(220,999920078253449367),(221,140754468831437),(222,65965413987461547400737329299561955332),(223,7822180651670606192684),(226,1967557159286656145080659310952454),(228,866596112242148767599620784158),(229,572010482681241625),(231,3959791636),(235,9445602257235738828896),(236,127558718431433),(237,125358553333805),(239,95668317429856),(240,3914978003120861800617744380665860),(241,95668317397088),(242,106114751537196),(243,9408681737044121247788),(244,12953329817),(245,7933005268139209949286),(247,10805715040),(248,972895725535322167),(249,7969862727489610219665),(250,88520954880096),(251,106113677860960),(252,106113677795424),(253,42540427896644744549175138768412344417),(254,1044904939383906359),(257,7342565338744137859209),(258,9445881513399192625196),(259,968380035039043728),(261,102816082632867),(262,11879653420),(265,32946955232161787707277318),(268,7895963138110584709160),(274,109957136056345),(276,3726679200437400870932),(278,436900847076179985),(279,1148538865956675741),(282,105563317854232),(285,10846928735012546469922),(286,1153041909586640992),(287,9335110956073331523686),(288,905316444572622988),(290,968384432145981542),(292,96218610196582),(293,100616656707686),(294,292185285143085369019766980630),(295,77380034168492422027870305),(296,486444290798067737),(297,819750800968704162),(298,16980484140),(299,125355600715879),(301,7859155234852183367724),(302,8227927965295285297222),(304,4300289305954268995353262311350316),(305,14295408773),(307,16912810085),(312,13503584176538449879100),(316,7895891080516546781208),(317,9334921779596522643480),(318,12214632502),(319,292766964819296303),(320,96218744381484),(321,15906480172),(322,129204361715756),(323,102815814148140),(324,1071986469458173996),(325,129205167022124),(326,9445602264933326971031),(327,4353927053985891147849),(328,968391031161798752),(329,837765199679471661),(330,1053937981793255469),(332,93469092708396),(333,13422559304),(336,9335119974267701608492),(337,842269348190060588),(338,15906725932),(339,129754184630316),(340,70122383560138450501558357),(341,1062946280492335148),(342,8449590663947169660972),(343,129754184384556),(344,9445602263282448728108),(345,130307497500716),(346,12953501747),(349,1067408642728861721),(350,106114751733804),(352,10846969271807239315490),(354,1153027619761102892),(355,954878033189175392),(356,495452590638293065),(357,1139516820879122558),(359,626469599635504000322371829804),(361,549472143847800858),(362,69218936178212807294337126),(364,7010555477762724118630),(366,11879702572),(367,14610114067294798987270),(368,139098757791788),(369,11879456812),(370,9445872504002324013100),(371,970574309649210766077941096454),(372,102816619552812),(373,954832945695694908),(374,8117274541696272703532),(375,97318121750572),(376,129205368479788),(377,9445881512850846253100),(378,42373442689617304742627894291765821484),(379,55314591999032214910992485),(381,11879563308),(382,842269898281418796),(383,7121285486198257819692),(384,16979329068),(385,995408229403279404),(386,842273746974957612),(391,554003234286264358),(396,15705284704),(397,9371810785588483047585),(398,531454995149791251),(399,9445602263283522601104),(400,4501537032622934810643),(401,139102986444844),(406,106114751643692),(407,35667149065308140458106903),(409,7121298989300558536748),(412,70730204146716775429972008),(413,1026937273474383893),(414,15637749862),(415,6899798442230055862412),(421,1153061708111724641),(422,17614096571486336086984150956850069508),(429,16040943718),(433,4353900032388126728239),(434,16980353243),(435,14832853088),(436,3579078226249960276036),(437,9408740301982292295776),(438,9445732885267049873504),(446,14462684238689358585862),(453,120409476784311),(454,1135007170179113047),(459,128654337433645),(460,1153049063324786732),(461,6862981524622754807852),(464,106115422871596),(466,140754468700204),(467,1135024766056390753),(468,129204428759084),(470,106115422871706),(482,297273313494228998),(485,77379443782593026330927200),(486,463042168869555217831149330476),(487,116558433886297),(490,120409073803309),(492,104466155331628),(493,118780356374410379854626822),(501,172880391391568124506847047286924408569860),(503,1004359347591594057),(510,89070240825411),(511,116558433812547),(515,108312768168068),(516,109412279795844),(522,262473817026188621641226010630),(523,14227865684),(524,12885688384),(525,9445777926760680521824),(526,11953940561512800755716),(527,71939794175218854493814921),(530,436899197540237344),(531,9445795942808189149329),(533,9445732883618118344800),(536,954875284611965060),(537,118210990227558),(538,1026937276964839556),(541,179226167279687),(542,869299193029853280),(543,179227241136199),(544,118210990497894),(545,14362935495),(546,1148547112495464550),(547,16040452198),(549,3579091739247999885385),(550,240180317295671334617938542598),(551,15906586668),(552,138552693424193),(553,131404995551334),(554,999917329072046176),(555,999917328065044576),(557,102815277228076),(558,1139516821147672745),(559,26599504185202497328193545),(562,138551350501421),(563,77379333097628834548940896),(564,77380034168475377247715372),(565,9335097446924455206956),(566,120957017686156),(568,6789226074075533738028),(570,106114214731902),(574,7969898771131109802080),(575,106114214731872),(576,139103522553940),(577,68915892999013163657363517),(578,140750441865369),(580,8043699253276222578732),(581,1824016129241743426),(582,454910296508039188),(583,112710814679172),(586,1062955624663392300),(587,76472638606789032333582380),(588,120407396073604),(589,129203489095812),(591,55616823449457014810411052),(594,138542827675693),(595,122609975935072),(596,9334890206015988760600),(597,8707768532430694457440),(599,17248010336),(600,572010484829167686),(604,1062975419295539302),(606,1071986469458370604),(608,1153052361860161737),(609,17115575196125504194146204192090406916),(611,3579082729299831832644),(612,139096744435777),(613,1044953324540182630),(614,15089733908563195240454),(615,26599061575950111810437140),(616,1031411185482768428),(617,12064467880474358890500),(619,69825565704251),(620,262470491963644319402769727532),(622,131403116503085),(625,1062946279619862572),(626,14027432032),(627,3984965149814424313933),(629,14027399264),(632,14026940512),(633,941364485729419361),(637,129205166882860),(639,783719254499467401),(641,1153049061714173996),(646,463922444504809545),(652,8080435104440829116518),(653,4685864840329091760153),(660,109962437927015),(668,12913288357932669026327),(669,869299193029853337),(671,4685909894469454659609),(674,12953460780),(676,990912327095394452),(681,3837359656632313913361),(684,119311441764448),(687,119311441666144),(688,119311441272928),(690,119311307448416),(691,119311307055200),(693,119310501748832),(694,1947341606001502585114695955431428),(695,977398781111894113),(697,977397680794959969),(702,8117409651884519751724),(710,140204712886316),(712,121510733455456),(715,14832853205),(718,121510330736736),(720,121510330343520),(722,463924643527991334),(724,15705284821),(725,9445602261634724921388),(728,9298154428528259072097),(729,9445723876418057928800),(730,9298154425228448768153),(731,9445602261633785397393),(733,11745435750),(737,60480052568134),(739,9445723874768790487136),(740,12913288357932669026334),(741,12913288357382577635358),(743,140202699612256),(744,122610244640864),(745,140202699579488),(746,127558718357548),(747,140202699120736),(750,1026937271796539457),(752,1004422578033639521),(753,1144036915529629793),(754,1144036915261194337),(756,4686004453566807679023),(758,65134747961573578010833545138756894726),(761,125907236102188),(763,122610379333728),(764,122610379268192),(768,104466155282476),(769,9445732885817342951520),(770,9408839397669923790944),(771,9445732885817342558304),(772,9445732885816805687392),(773,842269348928258092),(774,9445723876418527690848),(777,2048768509300675169246986050379782),(783,8560118009301034016901),(784,455617249307282388811407106068),(787,954846689859543064),(793,9445764404414980104236),(794,14832738400),(795,905332389907341457),(796,8117553783565471350828),(797,869295343665283174),(798,76170481051454408871673953),(799,633897239760571842477834969185),(800,128657491853511),(802,1044931881914916873),(807,1031434277172854828),(814,129208186880102),(815,129207046316134),(816,1071984269093052518),(817,8560181032753285283895),(818,8117526747124300029996),(819,1053962173263577153),(826,842266049990410284),(827,128657692794976),(828,106114550341728),(829,9445804952204318916652),(830,106115422699664),(832,172879560624070758934241969925280336232452),(836,20937734515468317633197828346332389382),(837,130856313757798),(842,66498963701480193887723564),(843,139098422247448),(844,4501537032622733484087),(846,130307497607301),(847,9445795929614049419308),(849,9445804952206936621100),(850,138542559223853),(851,954868686333870134),(852,11216084323106726330428),(853,129204898570342),(856,999917328266346598),(858,240180317295729881412288954372),(859,288260065650212871),(860,8449437544858776813670),(862,1153027620029669529),(863,633902377105045427488052871264),(864,9445872505653202387046),(868,1058448728581570604),(879,76170481078503498654556257),(887,572022030372397118),(888,66196621683229327168446560),(889,1076490069085650988),(893,71335294371918992561193056),(896,9297888680411887976532),(907,58337423065901253399879700),(910,1139539363417817152),(913,7121285486197787639852),(917,14499708363115835637818),(918,869297543024082988),(922,163424709612975013549276528644),(930,48384216367109),(940,17249067104),(942,141304358510688),(946,17248559200),(947,247607956756593337525648539652),(948,1751958535203815490),(949,14499438098204019703812),(953,14794586003383372529668),(954,1806001730732261442),(955,1783450743219552262),(956,15089733908562725355524),(961,3350793),(964,4460688068079215394915491723459994948917936146),(970,3252503),(980,69825297080375),(982,1783460640904921132),(983,38387933104200557290602516),(985,3252519),(986,116561655931021),(988,125357748199527),(989,2251510887994791519974630409420804),(998,69826370822199),(1002,89070240825351),(1004,3219781),(1005,819744746271850540),(1007,3252551),(1011,46733271121945),(1013,1783483732595408962),(1015,455617247499204227614418591817),(1022,1769972933713297474),(1024,3911128627875431415874),(1025,139104127500388),(1028,7416419872882348466278),(1034,756693807639068712),(1040,4686004452467564494895),(1041,9335047902372093435925),(1043,8560194579841018044569),(1046,1071982616738316390),(1048,954852191243370580),(1054,828762947690086502),(1056,1139539911294394470),(1059,864780198695960640),(1060,108863933456486),(1062,1139516821147558041),(1063,855785096552456294),(1065,1071984266005733478),(1066,436889297707253777),(1068,819744202422255670),(1070,129208187142246),(1071,129758144053350),(1072,6752301057431114416230),(1090,3800452665933491224649),(1091,163424709612943488351884935172),(1094,1071965574308085862),(1096,106115422937258),(1105,138549337931908),(1111,140754602934374),(1113,21103887920844991629385904749883334662),(1124,69823350923296),(1129,105010273116201),(1131,869297544097849488),(1139,138554170384468),(1144,255035597656455968619560566788),(1150,12550676639),(1152,633895425929192633554361434208),(1153,1135036311263821868),(1155,12483739699),(1160,83571407069208),(1162,38387896309796549945917471),(1166,15906676780),(1175,8634058123377506631851),(1177,14462819345579271913478),(1178,14462540113055049785350),(1181,1648386740300103743),(1183,12214337590),(1186,48384216432659),(1187,756693258285949060),(1189,1053962173800874068),(1193,136127570000512113039902304929704971386884),(1194,4161200150),(1199,2393487760056462351299445629517828),(1200,11602029752402043787644045980056605914803732529156),(1204,212945636025510547506212257796),(1205,1338787600549625932900488028667908),(1209,905329640255856742),(1211,819752450236145826),(1214,163424709428498568361369796612),(1215,9445804950007443751057),(1216,15053020599040051159106),(1217,77378373731815267258130592),(1219,6899911046515465175184),(1222,106115691405456),(1225,14811038588914364519153670),(1239,12953460894),(1241,905324691983769753),(1249,4026736659),(1252,8560118005452541993105),(1255,140200551866512),(1257,140754602647696),(1259,869297544702009446),(1261,97311141642300),(1262,262470491963644302907209203716),(1265,4026982420),(1267,222849155601905810708910620676),(1268,14647012050793696116740),(1270,436900846807425041),(1272,3394597273063909433349),(1275,104466155298973),(1276,8560118005450528301120),(1277,12819243169),(1278,106115691372688),(1279,140203504885856),(1280,117661167190105),(1288,70125667436400930001584260),(1289,9445804950007913652393),(1291,9445804950007913455774),(1293,106115154387040),(1297,8449514106052442112136),(1298,97318120980524),(1301,391859901389021204),(1302,47834460618772),(1304,106114751733918),(1307,11879653534),(1310,7932969247590541803664),(1313,8560081979954259320968),(1314,1153027619828400287),(1316,1153061706769293456),(1318,534855083523274103454310801556),(1319,106114550341785),(1322,905324691849552030),(1326,95668317429913),(1327,1053962173867958469),(1329,905324691983769736),(1334,140200283332778),(1335,1148520721666203798),(1336,139100435546166),(1338,14905428604010761609250),(1341,572004985391734809),(1347,986394433817075871),(1348,16979918893),(1349,855784545856987238),(1350,102816619421853),(1352,9445602264933326987422),(1353,9408681751338846199955),(1354,69822948237334),(1355,9445881498006969508009),(1356,1153027619828457632),(1357,292768064666460199),(1360,454910296508039193),(1366,1787965339372404740),(1367,1724168240717330734747493656076294),(1369,423386749323616326),(1370,9445732883614561083488),(1375,9445602264933326987360),(1382,106115422937242),(1383,359033743667864827568477904900),(1384,9445602261634725052560),(1385,5704744979),(1388,125358554259597),(1389,328785314464317460),(1390,119859250946199),(1392,128655344099495),(1395,4685770268035787448326),(1396,9445795942808658911401),(1398,396363501956268057),(1399,1062975419631083653),(1401,140200484659295),(1402,3136275277845557878804),(1403,101167352037439),(1405,3726656682439263985684),(1407,3726679202636424093716),(1408,9445795925764081000593),(1412,8191327264457341788313),(1418,4353724367810517680166),(1422,77075773269958246540673171),(1425,16912810029),(1427,463926292795432998),(1428,391847256133091353),(1429,50583441154067),(1431,414379549934452756),(1437,46731391868936),(1440,3691298838),(1441,4362559508),(1442,10256772556582583205911),(1449,860279345967980594),(1450,14351864145614343290884),(1460,7969961783589587107895),(1462,9445602264933326987424),(1463,9445602264933259878560),(1466,125357748953229),(1467,4353827965997123420182),(1468,633895425966095133300089233584),(1471,968376734759198867),(1474,116561655046169),(1477,15302197293),(1482,995415928669397190),(1483,1076430138118160446),(1484,1076465322825826422),(1488,4381456084685895986383111464607794),(1489,12550750271),(1491,860274950338150547),(1493,50583374045252),(1499,1153027619291398207),(1500,4161200166),(1504,1148548761762881719),(1505,56629010030633),(1508,1044931881915711527),(1512,7969822190145161560087),(1519,7416383839136856023180),(1521,77378373718300619548393624),(1522,46733271162905),(1527,8191327264457341984921),(1539,104466155282579),(1542,1053962173263970376),(1546,382836206641291283),(1548,4353823444802960932889),(1549,14647012065088890896390),(1555,109961364119641),(1556,50583374045204),(1566,69822948237350),(1570,1044936279962468497),(1571,531476438982516743),(1572,46733203972121),(1576,8117522257819062239384),(1578,1053962173263904832),(1582,1044941228704391337),(1583,15906676954),(1584,3579064689608527872017),(1593,1053962173263822902),(1601,48380189507591),(1606,436899197540278292),(1608,954852741401976978),(1609,1053962173263708200),(1610,572022030170857531),(1613,572022030372134943),(1616,235228555994759613458237407236),(1624,414381199403425812),(1627,141304223744064),(1629,7822257244754672328745),(1630,292766965087592473),(1631,1338772741642229448518014897012740),(1633,140204712902846),(1640,7010591510952688672853),(1642,48380659310599),(1643,1135007166018084923),(1644,819722210310119483),(1645,68916889258320926084333709),(1652,100063477383175),(1656,50583441154115),(1657,46733271195673),(1659,139104126533676),(1660,51682885672982),(1664,138554170360012),(1680,4686022466316049661978),(1686,140754603040990),(1688,3136275277845490769940),(1695,12953501750),(1700,32644834507276465109377092),(1701,572024230268117079),(1713,138550948388987),(1717,2109625640120602663034315274764292),(1720,436884902009823263),(1721,38387490386846387553165344),(1725,4685909894469522219088),(1728,33249297426088779860983830),(1735,4353854988144777797702),(1737,7969961822626277163157),(1740,1067461420562292834),(1750,9335106465118356217914),(1756,3914960668636651497293875316981847),(1777,125356808290349),(1787,4353900032388126613551),(1788,980477830959744093445263982598),(1790,7969822189595405746312),(1792,65288746528717261757423752),(1794,905320293467226151),(1796,140754468831325),(1798,64382716314359581811826824),(1814,11274977320),(1825,1067478470241067140),(1829,14647012056841010069508),(1844,31435650374687562141933576),(1851,842274297670394025),(1856,869297544769233062),(1858,8560194579841554915473),(1871,56628540153878),(1874,869299193969320086),(1882,130307900031163),(1883,120409275457693),(1887,100066832859181),(1891,486444290798067732),(1892,869297544165146778),(1893,414379549934166035),(1897,38387195193896963911598121),(1898,31435650374687562276347921),(1903,47832917008409),(1912,15369666644),(1919,5354813653491273922465216791248900),(1920,999917329072046233),(1932,16913301672),(1942,9445872507302469804233),(1949,12886278208),(1954,1053962173935091798),(1955,125358553333801),(1985,138550947881021),(1986,138551351525437),(1994,1053967671761666148),(2009,995343901865427005),(2010,15369683030),(2020,1134996177076560021),(2023,729669461565677652),(2054,1135017064173068359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc2718d990065 0x116c4188fcf00c2 0x24141e2891f005a 0x183c130820d05ea) (w 0x253c42b81bf0c96 0x30c44480810226 0x3d1c46540339336 0x29b2019c0330103)) (q (w 0x88c01940c381b6 0x10c08940339336 0xce77880328087 0xb7a0dfceb70059) (w 0x54415542619c96 0x5d436f805a85bf 0xcfc0c880a505f6 0x27da02dca5d00fe))) (q (q (w 0xaba17ac0a5139e 0xcfe04a82ef00f2 0xa9a1afc70d1929 0x26414b838513b6) (w 0x1d2436186bb0e9a 0x1ad204cc2550b1a 0x88c382886312b6 0xd8401680010132)) (q (w 0x151c1bd874515a6 0x13d4806851c872b 0xd4557808b02ca 0x224c0a7832b06aa) (w 0x172045c96310d6 0x22c48783870d52 0x1c3cf87bf0f6e 0xdec010821501be)))) (q (q (q (w 0x17646a896310d6 0xd54045c61f1145 0x80458a890f163a 0x26dc3b3866b03fe) (w 0x235402ec20d00ba 0x21ac4b181c50d6a 0xb401083951126 0x1d1456980d50626)) (q (w 0x53c5a180e30a8e 0xcc1bd82eb0226 0xe1466143958b72 0x8541008a71066a) (w 0xc5618a85b9029e 0x2621e2c4c90225 0x1caa04cc255040a 0x26422682e7090e))) (q (q (w 0x1ccc016832701d2 0x1632074c001078a 0x141c1c082058b0e 0x1c0c2bd80e913c6) (w 0x3341e285b90a8e 0x1632074c311029e 0x172c226880d0336 0x100c27b84f509f2)) (q (w 0x66e1e287330a8e 0x42c68fb30131 0xe04569844c8133 0x66c07484050132) (w 0x151c06682390133 0x16e400088af005a 0x2162074c03b078a 0x79c45d89d3067e))))) (q (q (q (q (w 0x88c10f82550fb6 0x23dc00087051216 0xf4c0cdc6a7005a 0x2ee41c780988473) (w 0x33418880e919d2 0x53c01685470472 0xf1418a83950b72 0x87c45d40998066)) (q (w 0x125c17a82a1067e 0x29c40f388590186 0xb447b86a70fb6 0x1c146f183a481d3) (w 0x34b43a683c11b5a 0xb41e280990002 0x2661ca85b90066 0xd540958a930115))) (q (q (w 0x1d3436986d71646 0x224c2dc83c11782 0x22e49481130042 0x8e6226826104fd) (w 0x2b4c045890f019a 0xcc1c0822105d6 0x22e4b1886b072a 0x297403f805b0331)) (q (w 0x44c0f380c31146 0x228a02dc45b1f92 0x16fc7da8b7f02ee 0x116c7e4805b0bba) (w 0x84449802d0116 0x2641ca89290066 0x35456981c48117 0x258c43589291f06)))) (q (q (q (w 0xefc52e83cc8133 0x3ed41c68c07077a 0x17740bb88a316fe 0xb422d805b1f92) (w 0x16e01980211126 0x2354071805d0225 0xd7c06a8ad30e8a 0x3e0c04c83131686)) (q (w 0xb42a3805b1252 0x84449808b029e 0x1764b1886b0066 0xf041aa8cd10069) (w 0xe046b882388133 0x243c04c8b22819b 0x44c35a8929019a 0xe0411082eb15a6))) (q (q (w 0x224c435896300ba 0x17604580330042 0x26667c80351511 0x8443b58793022e) (w 0x88401081450656 0x230208bc38115a6 0x10045598035042e 0x840a28547022e)) (q (w 0xd410b8832822f 0x2620bbc14f188e 0x45c0e683df0352 0x5142a3838102ee) (w 0xf1204cc0330042 0x67208bc0330b1a 0x45c2c38c2901c6 0xd467c810714de)))))) (q (q (q (q (q (w 0xf140a2802d06aa 0x45e04c80330042 0x324c10f87051f29 0x29220bbc59b0b5e) (w 0x4179834b05c6 0x161c2f784d502ee 0xb404c83c50a8e 0x22c02e81170066)) (q (w 0x22c04c83c50b1a 0xf1204cc05d0066 0x33c208bc033040a 0xcc1e28547040a) (w 0x45e08b805c82ef 0x2d1410083db0f25 0xf5c2838bb912aa 0x2a6a0ccc021064e))) (q (q (w 0x8041ed837d071e 0x6762a381cd0332 0x112c5d584a30839 0x1f643ca80df0232) (w 0x2ee41c7837d0eee 0x33a40cc8745033a 0x17bc11680210622 0x53c2f881cd1656)) (q (w 0x1aa405b41198a8e 0x37c3df87770712 0xdec0e288bb04fa 0x73408c883b01d2) (w 0x45c2f8822d1656 0x22c2a383d302ee 0x264019805d078a 0xc4c67486b48117)))) (q (q (q (w 0x2d0441d40b7829e 0x66a01cc0390076 0xf141e980b7019a 0xe41c08ad30442) (w 0x1c144ad403b8066 0x26404582230076 0x2b4c725403b80ba 0x3e4451408b8442)) (q (w 0x6c414c40998202 0x228c332807f032e 0x116c228809904b6 0xb41c083d31f0a) (w 0x3361b88600816f 0x228c03f8197016e 0x116c228809904b6 0xe0401683d31f0a))) (q (q (w 0x228c03f8298816f 0x116c04c825b01d3 0x2dc473828b005a 0xf4c7c284510a02) (w 0x273c18d41178702 0x5b454683770322 0xa2c08b809f012a 0x228c03f80b711ce)) (q (w 0x1144280809904b6 0xe041e98f8508b6 0x5b407440b7805a 0x127414584fb0912) (w 0xb41c0845b0926 0x292074c3d31f0a 0x34040b680830546 0x3f242a482ed0afa))))) (q (q (q (q (w 0x16c33b408388b6 0xb41c080830b52 0x3a405b83d31f0a 0x1c1c01d808480b7) (w 0x126202dc05b0107 0x116c31c80f90202 0x10ac2c88d00816f 0x174c4ff87590c0a)) (q (w 0x155c2a182251352 0x1c1c01940e98a62 0x45e4db81018042 0x239c2be80cd06e5) (w 0x24a409f82f101c6 0xb4010805b12c6 0x3362aa81d319aa 0xf7c46483850e0e))) (q (q (w 0x84019805b03a6 0x5de18081198226 0x19940ef860b04cd 0x26412d88a300fe) (w 0x16840bb892908b6 0x8401981170232 0x258c0924177805a 0x4640bb82e110d6)) (q (w 0xdaa08cc02d0226 0x258c43589790986 0x13ac54b86be824b 0x1d6408d81250aca) (w 0xf8c05380ab027a 0xe2411d893512d6 0x1e4c3d88385070e 0x3c6410a876b01b2)))) (q (q (q (w 0x3ac0728cbd028e 0x21ac02d83d30652 0x46408080e912c6 0x36618980210066) (w 0x228c33280c303bd 0x116c05b80990d2a 0xcc2d080d91252 0x464080802d0042)) (q (w 0xe1408080cc8133 0x2de0e9805b07be 0x9c433385c30889 0x144c2c780570942) (w 0x109409e85b90a2e 0x2cc05589ed0392 0x2014407881b1bf2 0xc4c10a80df12d6))) (q (q (w 0x8409980b701aa 0xadc1c289c30e66 0x3ac0e983e307be 0x21ac02d8963027e) (w 0x15e2aa814f0202 0x29c4f68af30149 0xe1406a821512d6 0x74c1f183df056e)) (q (w 0x16c4b1813f01d6 0x24a2055c55510d6 0x166411780ab0c72 0x155409f80e300ae) (w 0x16c43589630132 0x40401680210066 0x15e08089b70232 0x15e02b8223022d))))))) (q (q (q (q (q (q (w 0x15c01087090065 0x2662e7811280af 0xb2055c0f90059 0xafc3dd40b38b5a) (w 0x30e0198936816f 0xca066c2eb0065 0x155c11240d58bba 0x3a6349885e81b3)) (q (w 0x2c02075c66903b1 0x83431940f98616 0x45e02b88228203 0x4a08cc54d13e1) (w 0xc242554013803e 0x496335812a8237 0xcba095c15d0a51 0x17c0bf413d8dea))) (q (q (w 0x4fe27b836880bf 0x4520a3c56b0795 0x1c6c14741158e3e 0x5de38d824c82bb) (w 0x1cf20bfc3a30bd1 0x15043f741998e1a 0x67638d86888337 0x21201ec71b0079)) (q (w 0x121c0d241b183f6 0x67e38c819e834b 0x14aa0e2c9150bd9 0x1d5c08941c98ab6) (w 0x7663ad811283a7 0x44a0efc3c10225 0x1aec08941e78e8e 0x816361811283f7)))) (q (q (q (w 0x44a112c3b70225 0x177c089422d8762 0x8e62ec8112845f 0x44a11dc3c90225) (w 0xee4089424d878e 0x9861dd811284b7 0x44a138c3c30225 0x175c089427d8eba)) (q (w 0xa3e3a7811284ff 0x44a14cc74b0225 0x1d2408942a18e9a 0x44e3a881128547) (w 0x179201fc733007d 0x1ccc2f142b78e66 0xb8639983d0857f 0xb20b8c1710059))) (q (q (w 0x614016417382e6 0x5b60b6802c830b 0xb20c4c1890059 0x16bc016417582ea) (w 0x3d607a802c85c7 0xb20f6c1ed0059 0x1fc01640fb81f6 0x63e0c7802c80ff)) (q (w 0xb20c6c18d0059 0x774016407b80f6 0x64e0c9802c83bb 0xb20cbc1970059) (w 0x6440164195832a 0x1ab41648042805b 0xb2610282988323 0xdb2051ca370145))))) (q (q (q (q (w 0x3ec0b141ef83de 0x13d4263406380c6 0x14b40e082be82c7 0x5f40ba8378857f) (w 0x6b428742e7850e 0x2dd423642eb81fa 0x2760d0809c85db 0x1ac2179c07b08d9)) (q (w 0x65217ac5b9020e 0x10c446430180f6 0x38044fd83448617 0x1b424f826b0246) (w 0x1d02121c2430ad2 0x9ae392836f1942 0x25fa18ac351109d 0x1a840dd431b8342))) (q (q (w 0x13ca19fc761065f 0x95417282af0176 0x324c19e83090446 0x2143b0833f043e) (w 0xb960dd8f948177 0x1d8438280bb1006 0xcfe19e8ae88177 0x3bc25e82d30951)) (q (w 0x84c10a8327026e 0x1ec27941379066 0x86c2a282af0dd2 0x13e448a8623026e) (w 0x4fc28286f90dfa 0x21041e9841115fe 0x382467880e904ee 0x124c1ad824f0c92)))) (q (q (q (w 0x2142a880bb0d26 0x2eda09bc7610e1a 0x25f40d88bb9061a 0x10dc3408ed5124a) (w 0x7a449f823f033e 0x3c419d80ef090a 0x2cac4318cf107a6 0x210446885511c12)) (q (w 0x1d843498493010a 0x94107834c833f 0x2cac0cf850b1962 0x33c409b886311a2) (w 0x192442086731c12 0x1a4c249835b049e 0x1c1404285510176 0x210438280810ec2))) (q (q (w 0x87c46240258176 0x2ec420802512ea 0x85c19140258e0a 0x7a41fd408186ca) (w 0xd9439840bb86ae 0x2060408024826f 0x940cfc761026d 0xa5464881928427)) (q (w 0xf5433e837903da 0x2492169c49d02ea 0x2ec169833b039e 0x88c46883090b76) (w 0x84c12a876106ca 0x9638280250102 0x92040c3090175 0x13bc03740258e0e)))))) (q (q (q (q (q (w 0x21242b7847308f2 0x3d140018c73090a 0x940d080850ec2 0x1b641fb42138e0e) (w 0x1bc052847703ba 0x212404b842713fa 0x111c0d08761090a 0x70c0db83f6812f)) (q (w 0x7ac05281b30a5e 0x25c12986370612 0x84c34584cb088e 0x126c2048407091e) (w 0x25e01287610342 0x197c109c32f001d 0x11ca1a5c0250ec2 0x25dc22984850ade))) (q (q (w 0x108c19f86ed0dc6 0x1d84360800f0d42 0x15121a6c1a1010a 0x6c437282cd0526) (w 0x3c1ad869301d2 0x1d841a684ef09c2 0x1974109400f8342 0x68404b834b001e)) (q (w 0x3e38380250ec2 0xd6c04bc32f0031 0x940d080450ec2 0x3a479680188427) (w 0x8260d0820908a6 0x84c104865d012d 0x25e01287610342 0x1d8432e832f002d)))) (q (q (q (w 0x25c00780250342 0x6c404d85448413 0x1a4c07484270092 0x8242298f2d0c82) (w 0x1c1c01281a10ec2 0x94c0494049812e 0x12d423b806f090a 0x109c398833f088e)) (q (w 0x5c27086a11e5a 0x3c005804910ba 0x940d08761012e 0xfdc527835c801f) (w 0xd94007404987e6 0x11cc015847a812f 0xd0c1a0828c8057 0x3a64c18a988137))) (q (q (w 0x6dc104c1ed0149 0x26c074852f036f 0x1b44367802b0ade 0x21424280970e62) (w 0x12443b087050e0e 0x1142238093001e 0x11da04bc0250342 0x1b4436783fb128e)) (q (w 0x1b640d986b08137 0x15fc23c84770ade 0x26c213873100de 0xd7400a800d086a) (w 0x1c140d0808504a6 0x1be22384910ec2 0x65a04dc19f001d 0x2c0d9852f0b06))))) (q (q (q (q (w 0x11dc7218ad90062 0x1cbc04b806f0612 0x1b3c015856f0126 0x3c24880450136) (w 0x940d087610e0a 0x2952018c707010a 0xc240188265148a 0x3c383876100de)) (q (w 0x68402284470126 0x4da018c097004a 0x3c3b083fb0da2 0x1142238031149e) (w 0x4da037c0250342 0x94c006843502ae 0x25c018806f06ae 0x6840498045088e))) (q (q (w 0x1c1c01287610e0a 0x2482006c00f0922 0xc60ed84b11892 0xe5c09883ab069d) (w 0xc44488a8707aa 0x1c140428485028a 0x3c24e87070ec2 0x940068441086e)) (q (w 0x1612018c09b04aa 0x26c007872f02ea 0x940068441056e 0x5e433e406f810a) (w 0x3e007806f012a 0x127404f82950209 0xc0fe892080df 0x68404283d3127e)))) (q (q (q (w 0xc4012800d0882 0xbe4047400d801e 0x960e081b8801f 0xc635084e90dd1) (w 0x3d424d8b8b0511 0xfec1ae815b01f6 0x148429280c1018a 0x2104349823f0dd2)) (q (w 0x26bc12d80a50e0a 0x98415185e1044a 0x343b080430532 0xcf4129408f810a) (w 0x190400c8045017a 0x2940188225011e 0xa6413089af04b6 0xc63b0800d0086))) (q (q (w 0xcf41158bb91d7d 0xc8c2218045017a 0xa8c018857f0472 0x29418d8225070a) (w 0xa6413089af04b6 0xc63b0800d0086 0x7644d782610531 0x1904022408f8086)) (q (w 0x2141b38d00812b 0x199c62a40978976 0x12bc11e80948137 0x17e40e18a16812b) (w 0x2f619e82a30532 0x19bc27587651425 0x98412d80a48183 0xfc13a8067018b)))))))) (q (q (q (q (q (q (q (w 0x8c48740e985ae 0x1a4404b410591aa 0x2e142a58882812f 0x55e10d89b68263) (w 0x11520adc08511a9 0x129c1514179894e 0x152c2088d48833f 0x25e44db899f0cae)) (q (w 0x2142c38687035a 0x31404d4097812e 0x17dc2b580bf051e 0x1bac203847308ee) (w 0x1a743208019002e 0x12bc25d86910cd2 0x340204dc09709d6 0x235205fc0850976))) (q (q (w 0x26c04b866f02ae 0x6ce05f82a5010a 0x27ec00d856502a5 0x2354051827f051e) (w 0x6e604284eb095e 0x6e42b581ad0055 0x12bc37584bb0082 0x2352015c09709d6)) (q (w 0x12bc042802b017a 0xa9404281568057 0x9fc147402b8056 0xac18689af018a) (w 0x12bc05f81b30dd6 0xd9c04d809709d6 0x2fa015c4af033e 0xae1b3802b0cfe)))) (q (q (q (w 0xce48880210065 0x113c060821b11a9 0x340433f8c5f136e 0x25c04284bb06ce) (w 0x25040d680d48137 0xac1b38c5f0136 0x1c1c06a409b810a 0x2fe17682ea817b)) (q (w 0x4e64b1886b0271 0x4540bf82231325 0x2bc430890f0622 0x1c341ef83dd05b6) (w 0x26a4036805b10d6 0x224c32b89790172 0x235432583d300ae 0x2a2c48741578cb2))) (q (q (w 0x55c0bfc3850726 0x224c32c864b11aa 0x19c430415780ae 0xb6c1aa824b130e) (w 0x264a033c05b07ba 0x6ce111819b0b8a 0x1dc11182430e01 0x183c6fb81b312f2)) (q (w 0x71c057811d00ce 0x4e449483df07ba 0x23541aa80350e1a 0x2b9c4878501043e) (w 0x16c435896302ae 0x292033c0571126 0x1c044518dfd00be 0x88c7068471060a))))) (q (q (q (q (w 0x14044bc856900da 0x1cec0ae405f86aa 0x183c020805f0336 0xd54288806702fe) (w 0x243c10f88d5006a 0x224c09c892915ce 0x258c4db805b00ae 0x17e06a80bd10d6)) (q (w 0x2c9c0ae86b30291 0x7b41f840678c1e 0xeac1038077860e 0x215450d40af86a2) (w 0x69c10a896912d6 0x2bc49483131042 0x224c4e180671352 0x258c435832b0052))) (q (q (w 0x89c12c805f1282 0x1e22033c14f136e 0x1bbc73480af881e 0x13c0838291029e) (w 0xdc0a788f1066e 0xc4430782270892 0x336c23640bd8a22 0x4760d6855902ce)) (q (w 0x136c7348425015d 0x24cc027811d03a2 0x11240a78511017a 0x13e07183110c1e) (w 0x10e408880b11265 0x1dac02789a91652 0x3644e180df0ee6 0x17c4a0896310d6)))) (q (q (q (w 0x278c113899f0892 0x13e4db8311042a 0x1cb2057c00308fd 0x26a42ae81f301da) (w 0x13c44980af815e 0x88c07188b31252 0x19c487831113c6 0x17c4a0896310d6)) (q (w 0x13e4cf814f136e 0x38c45980af1251 0x243c18889e30446 0x25044b1886b0052) (w 0x19e0a789b700be 0xe8c5a0800714e9 0x2ca40888227042a 0x213a057c9c30622))) (q (q (w 0x88c1a880cf070a 0x275c49483130652 0x21ac4d480af121e 0x96402f894112c6) (w 0x19c449814f136e 0x25aa057c99f009e 0x2c60a78821034e 0x1cfc22c87210829)) (q (w 0xcdc37782c3026a 0x72c499896b1772 0x2c449489d7121e 0xca4071811d0aa6) (w 0x1dac06c805f1282 0x8543bc87e5087e 0x267c03388931386 0x26dc113814f0892)))))) (q (q (q (q (q (w 0x2bc288896310d6 0x275c4874067809e 0x19c18983111252 0x13e02f8941009e) (w 0x22cc1c281af1251 0x7a448782bd07e2 0xc9401483570446 0x2a84246889301c6)) (q (w 0x25044b1886b009e 0x13e0a789b700be 0x224c033c3571365 0x2502057c2bd0fce) (w 0x24a2033c97900ce 0x2c61c2898d019e 0x183c31880030875 0x29540b58249121e))) (q (q (w 0x243a05ec22b12f2 0xfc41c283b51772 0x9b411580bd03ba 0xaf44bc814f0cde) (w 0x1ec05840bd8446 0x6b40b3846d07e2 0xaf44b1886b017a 0xca4057899f01c6)) (q (w 0x2c61118979029e 0xb9c03f81711145 0x6b40b3846d0326 0x228c0b8867c819f) (w 0x1ec03f898d07b2 0x143c0ba8a5e81db 0x2a414588e7032e 0xc4d4855b01da)))) (q (q (q (w 0x243c4598929019e 0x13343f280b106a2 0x2bc4cf80671126 0x258c435832901c6) (w 0xaf410a8979029e 0x19e2033c9410446 0x91c3f283f1017a 0x1de41a88e810756)) (q (w 0xc4418b8929121e 0x85415e80670626 0x258c4358223044e 0x26dc02f804f1282) (w 0xeac76f890e809f 0x3ec2364067870a 0x76414c40af80fe 0x7641fc40b18086))) (q (q (w 0xacc24a40cf861a 0x98c2d4846c826b 0x1e425d82ae8273 0x1140cf844280f3) (w 0x5260218298808b 0x24a20abc43b0b85 0xe141ec817f99ae 0xf8c4f689928327)) (q (w 0x1b2409c41978aa2 0x71c0c988a300fe 0x16e4117819705de 0x1742ae8f010242) (w 0x243c0bf839100b6 0x26a443588d5006a 0x974089413980be 0x278a089c355068a))))) (q (q (q (q (w 0x147427e822701e6 0x243c198823700b6 0x8ac2e186ad0226 0x4e40ce8b270872) (w 0xe144b1886b0266 0x88c30d805f11aa 0xd8c22480370aa2 0x44e325870f0c1e)) (q (w 0x44e08980571125 0x4e62b0827f1611 0x1c443898035121d 0x64e06280b082ff) (w 0xdd20cbc53d1af5 0x87c45f419b82da 0x1a4c000824f067a 0x124c49e8941010a))) (q (q (w 0x197c02f819d86b6 0x13547048196834f 0x21434980010d82 0x67449c81a11282) (w 0xa620cbc05f034e 0x9341a3419d870a 0x6be0ef8348834f 0x8220d9c1f90b6d)) (q (w 0x2b420dcc3a111fa 0x16ac0ee81ed065a 0x76e3898c188383 0x7ce33e816d0149) (w 0x10a05bc0b704d5 0xfda0fcc6ad0046 0x79c304420782ce 0x48e0918ea483cf)))) (q (q (q (w 0x84e4a9888715b5 0x126a10dc13705c9 0x1fc05283f7174e 0x6340c7818900f6) (w 0xea415382af050a 0x86c191807f8a8a 0x103407c89748313 0x142c49289dd0362)) (q (w 0x2cbc1bf8ecb191a 0x6245c582110442 0xcec2a780851c12 0x124c4ad8863111e) (w 0x266c10d8673093a 0x1ee4184882681f3 0xa620c4c64904ae 0x2f0c35683850096))) (q (q (w 0xad404088d10046 0xc40c484851216 0x3e409983d3029e 0x3e64cd85471c12) (w 0x62635e84830175 0x3e638380f90109 0xe840ba830103e5 0x6c667b80f8831f)) (q (w 0x6260c4821b9716 0x6fa117c4750435 0xdfc4928803045a 0x24920dfc0f90362) (w 0x11741a881c106fe 0x6fc5f2423f9216 0x242a0dfc22f111e 0x120410d81bf0596))))))) (q (q (q (q (q (q (w 0x63c0f6867c837f 0x7841ba418f82ea 0x2494401803102ea 0x256c0d8837f0442) (w 0x624447831101f2 0x266a07cc21b047e 0x62644787070fce 0x3e410d82bd0176)) (q (w 0x34c49241b18622 0x86c4ad88630d7a 0x6240d881bf010a 0x2a4207cc0f90622) (w 0x240f681dd13fa 0x86c07c890b06a2 0x198c26e8ba281f3 0x62622080930cc2))) (q (q (w 0x27a40e38cbb1655 0x83c22f87771676 0x15540998c61043a 0x3e20d8c0ef0a02) (w 0x1c1c01d40f98ec2 0x3e4041893c837f 0x3f405f4083936e 0xfc205fc1ad0ace)) (q (w 0x18f207cc2bd06a2 0x16c41818079050e 0x11b4016817502e2 0x8b41fa407980f6) (w 0x10f210dc16704fa 0x3602117c167045a 0x44459484391276 0x90e2538bee847f)))) (q (q (q (w 0x2dba05fc5c7017d 0x92613e8167044a 0xd1c083822b02ed 0x7ca0bbc1df035e) (w 0x51a03bce7700ee 0xb7417d814784fe 0x76418d8192835f 0x93e13882c883bf)) (q (w 0x195c76386130c45 0x1a8a129c54b0822 0x18d404d833903f6 0x6c306827f0132) (w 0x6e2b584af09d6 0x6b40bd84af017d 0x6b610f8082817f 0x934147425782b6))) (q (q (w 0x97634b8892849b 0x51a132c56b0b65 0x7ec0cf409f813e 0x936102824c828f) (w 0xac22780990c05 0x9c6021867a84d7 0x28a0d3c247034d 0x28e2758043013e)) (q (w 0xf433d823d089d 0x6a01ec5370322 0x195c01e401b82f6 0x96402d801b12f2) (w 0x13ac135808c8037 0x26a201ec20d0ad6 0x8412e80c30036 0x2ad200dc4af0186))))) (q (q (q (q (w 0xdc09c408d83ea 0x2341028043014a 0x1584253803d033e 0x95c20c801b095e) (w 0x16c013401b8106 0x8400d825c804f 0x1baa00dc4190186 0x28a01ec043067a)) (q (w 0x88c041408d895e 0x2fc042801b0147 0x21420c80571126 0x2fe2a28be28037) (w 0x1ec18080dd08d9 0xc2413e820681bb 0x140c0f78d008273 0x26a413484a7028e))) (q (q (w 0x1ec2788b290192 0xc441ab889304fa 0xf9c06283851e32 0x20c111801b07ca) (w 0x67e15e82068323 0x6c78c81910271 0x6cc0624139921e 0x4e400d8f1904fa)) (q (w 0x64413e8abe8323 0x92400d8f190272 0x6e042801b1e32 0x6c02ec05d1281) (w 0x64603d8bde8273 0x1cc20d9c0571281 0x8ec2f041ef8e3a 0x7d60fd82990546)))) (q (q (q (w 0xa6415181c3059d 0x1c1c01d88be8387 0x8f60d68f190036 0x9ba05cc0b91271) (w 0xc74115830b0406 0x3cc02188530196 0xcf41948227042a 0x224c0bf896310d6)) (q (w 0x80e188805b0a02 0x25e418e806d1c09 0x89c10a811301e6 0x16c10189e3004e) (w 0x5fc4b1886b04b2 0x3ce10685011126 0x92c0d180a11145 0x14441aa8043024e))) (q (q (w 0x7344c940a1806a 0xf7c1ee82b903aa 0x183c435811302ba 0x44c0b289788227) (w 0xd5401a805b0142 0x224c09c80f3121e 0x8f412c801b0106 0x15e4a080571282)) (q (w 0x1cc438e81fb0385 0x2861958255196e 0x1cc438e836503e9 0x23e4026851104aa) (w 0x28665b82590142 0x32341148ecb00d1 0x161c08b871d044e 0x210c38387310186)))))) (q (q (q (q (q (w 0x28443e8555125a 0x6c0418cb704aa 0x94a034c057047a 0x104409f8d490b16) (w 0x6fc03440a18a8e 0x24c202bc01b00ae 0x88c02b40698172 0xc2453140578106)) (q (w 0x29205cc06d06ae 0x89452780cf0246 0xbe41fc40cf86a6 0x74c12d82c881e7) (w 0xfdc0db82a08227 0x45e0ec822d049e 0x7b406241238612 0x77a093c3f307f6))) (q (q (w 0x20446a408f811e 0x4e60f681928103 0x23544bc830903bd 0x77410441658086) (w 0x23e021808e82ff 0x6ec09b892f054d 0xc8c089811700fe 0x28c0e982550a8a)) (q (w 0x1ec157411380ae 0x984062832d026f 0x2ea0c9c0a300ae 0x6de13380bb857a) (w 0x6ee1c28acf0189 0x7740f682c90149 0x258c11381bb02aa 0x243c188889302ab)))) (q (q (q (w 0x59415d82708377 0xaf409383510376 0x6ee449899f11aa 0x6fe1898aad0f59) (w 0x7640db821f0375 0x28c02b80830226 0x165c22781928227 0xfdc062807b08da)) (q (w 0x44c07e81e90a8a 0x15c0ec80570146 0x243c18881548327 0xaf4449812706a2) (w 0x165c06e82a282ab 0x12cc227813909e6 0xf413881170892 0x235415e81650086))) (q (q (w 0x64c00d808302aa 0x28c089870711aa 0x21c02c401b80ae 0x4ec3228b40807b) (w 0x76400d4059910e 0x6e041821f00ae 0x15e0ec8545024d 0xa82043c18506ed)) (q (w 0x5b44d740dd8472 0x202089c3f706ea 0x2932040c0850eca 0x121208bc55d0b76) (w 0x1abc0ab41278ec2 0x31c3b589dd0fba 0x2d60e880b48273 0x1da09dce7702fd))))) (q (q (q (q (w 0x305203bc3ab06a2 0x1dd44ee87a102d2 0x1ea417a8a9482ab 0x596392869882af) (w 0x2ea039c10b00e5 0xb4401f410b8ec2 0x1ab45e4862e82d3 0x4036866f08d2)) (q (w 0x28c4a0893104aa 0x183c00d870d01aa 0x24620b6c0830c96 0x27e20c9c979109a) (w 0x20c0c9806d0cde 0x8dc05b419386ae 0x33641908a951936 0x1c9461e87cd073a))) (q (q (w 0x1c34307816d0326 0xe405180d5144a 0x20c00d82270656 0x7ac4bc40b78622) (w 0xd5c01881a31352 0x35405180b700d2 0x1c72034c01b0006 0x423487310de6)) (q (w 0x2de4a0893104aa 0x11ac43d416d8146 0x224c441866f04f6 0x4e20c9c0a30036) (w 0x8a4646821502c2 0x5b40c980ef0fce 0xe4001870d0c1e 0x151c00d82270656)))) (q (q (q (w 0x7ba09cc3110106 0x25040cb82550002 0x37a0b6c01b0146 0x5843e48611018e) (w 0x55c10a838302aa 0x1f9c0e58229191a 0x64c4d4897901de 0xffc09c816d0062)) (q (w 0x354512870d00d2 0xcac01c80030146 0x20c2a3801b044e 0xc9c45940698622) (w 0x1c741458aff1226 0x439882a70b0e 0x1c340518941125a 0xcac00d80390622))) (q (q (w 0x1c9469040c78106 0x25544c6818b1252 0x41c2807b04ee 0x2ec1f882af054e) (w 0x28c063835703d2 0x6c208813f0006 0x37e09980830a8e 0x28604186570141)) (q (w 0x63413d831f10f5 0x6c44983230ec2 0x348209cc0a300f6 0x72c0b0838313ce) (w 0x9dc3e481391542 0xffc15782a713d2 0x28434380c701be 0x104409f8945042a))))))))) (q (q (q (q (q (q (q (q (w 0xcac01c822700d2 0x35451285470106 0x662034c0a30036 0x1ab4325822b061e) (w 0x16fc234886104e6 0x4036866f06aa 0x24c447c804d04aa 0x6c04180a31282)) (q (w 0xa44d988fe818f 0x2da063c0c706ae 0x136205bc0a3144a 0x28c00d87210e4a) (w 0x2f427c84d281bf 0x37c0df8703042a 0x183c3258001009e 0x8a464682270382))) (q (q (w 0xd4438b8c8307fe 0x2dc0c980ef127e 0x151c3868083018e 0x28c00d80d5144a) (w 0x38240b1404f80d2 0x1364a0804d0002 0x1a1c0268029127d 0x104409986b70142)) (q (w 0x3bc02a404d8106 0x250411a82550002 0x156051801b0106 0x1abc29385b90331) (w 0x37c4d480370112 0x2a8451586210452 0x21ac44980a101de 0x24fc1a881c10002)))) (q (q (q (w 0x1342b983ff00aa 0x1124208813f128a 0x28c5128069009e 0x151c00d808301aa) (w 0xd9403f8c928003 0xc8c3b0825505c6 0x446a88bf0146 0x2412000c01b01aa)) (q (w 0x17d43e681c70012 0x11ac35684d5123e 0x35433784690d3e 0xc8c2c382550036) (w 0x13606187610146 0x13e5ca82bf0a4d 0x24140e383510b55 0x13c4cb80030a7e))) (q (q (w 0x222402680370ae6 0x342c3810b079e 0x30c46583230ec2 0x6c0518001133e) (w 0xdc6c9811c8003 0x1cec28f400d8ab2 0x44421c815d1652 0xc44307800d1352)) (q (w 0x6c386897901b2 0x20c0428893121e 0x2143788d00801b 0x16742728900809b) (w 0x113c37d404f8eca 0x156402786f1009a 0xb62026c33d0146 0x8ac494814d02de))))) (q (q (q (q (w 0x2ca40ed8a7b070a 0x61c006804d1352 0x224c50d890f0622 0x28c3b285450036) (w 0x23543b280bb010a 0x28c00d805f0832 0x98c451400d810a 0x3b4236404d8156)) (q (w 0x20c10f800c809f 0x15603d89fc801b 0x2bea034c7db10b1 0x13e42b6407f8a9e) (w 0x142410a822709ee 0x12b408d89790822 0x2144b1886b0d0e 0x113c2e882e08113))) (q (q (w 0x30408d860905ae 0x224128829b09d6 0xfdc00d80830b0e 0x3bc2a781670012) (w 0x1d942a281d704ba 0x119c5bc40098146 0x157c275866f0c1a 0x60c03f89a90536)) (q (w 0x90203fc0ef010a 0x944158829b00f6 0x3bc03f80890012 0x23540eb825d0a9e) (w 0x20c04285450eca 0x35420c81670146 0x260d6801b001a 0x26004800d082d)))) (q (q (q (w 0x1404006c21f0001 0x51203fc0090106 0x340044089824e 0x400440a18106) (w 0x26a41ab81168157 0x2400d80031c5a 0x2ac07e81e900fe 0x224c0d683d3127e)) (q (w 0x1fc4cf40ab8062 0x2b7441e839a816f 0x1ec236802d0b2e 0x15141f883b313fa) (w 0x7a41a980fd0e46 0x2ac05b88930146 0xe145d040ab8062 0x26a41ab83330aba))) (q (q (w 0x34fc001831111aa 0x240f480fd035a 0x28400d87150146 0x32050c8930156) (w 0x20c05080090e0e 0x2860598322801b 0x165c0c080150735 0xed403d846d005a)) (q (w 0x15141f883b313fa 0xd4c17f80b701fa 0x224c00680a303d2 0xaaa006c00d0112) (w 0x263405280db010e 0x560ee81ed065a 0x19d402681b9009d 0x21c48185a8810f)))))) (q (q (q (q (q (w 0xfaa043c0a311aa 0x1f3461e80d10402 0x89c43580871252 0x20c05b890f0036) (w 0x5fc0274087801a 0xbf4054804d01b6 0x13605182bd01da 0x59410a86ef00e5)) (q (w 0x2400d839d152a 0x13e041860f00fe 0x134054828b0b51 0x21c027892901da) (w 0x1c3405188d5057a 0x24113800310d6 0x20c05b890f0036 0xe041821f001a))) (q (q (w 0xd441d5813b01f1 0xe140e380f8809b 0x6c2de86ef0be2 0xbca027c0090146) (w 0x1c5c4fe83ed01c6 0x28c1a881c1062a 0x139a039c0090aaa 0x140de4087895a)) (q (w 0x18bc39f8d4b0582 0x200440286af0f66 0x135c2bc80870b1e 0x161c039860f0c96) (w 0x1c94435870d0656 0x23540268929044e 0xc03f801b0012 0x21e00680830146)))) (q (q (q (w 0x188c0af80d7099d 0x183c32580bd09ae 0x258400280e50c42 0x1edc3ef81c50d1e) (w 0x122c3f587fd102e 0xaf4435832b0ed2 0xc4c11383510e4a 0x13c041804d1252)) (q (w 0x155446a807f010e 0x6c3868009001a 0x25e2002c0a30006 0x226325865712e6) (w 0x267c03986ab0b51 0x154157407380fe 0x17d40e380f900ab 0x242aa86870296))) (q (q (w 0x2a605182bd001a 0x16e40e4812d02d5 0x128c20785ef12f2 0x13c00280a90c46) (w 0x21c6dc89a90e1a 0x155403f899f057a 0x22402689290e4a 0x2400d80a306a2)) (q (w 0xc46a80730c1e 0x2bda002c083001a 0x14357873f05ee 0x24a4392808900e6) (w 0x20c46a8351009a 0x3405180030e1a 0xe041821f0036 0x2405180a10001))))) (q (q (q (q (w 0x6041821f0006 0x253c05180a112c6 0x2502000c07f0002 0x1c1c000801b00be) (w 0x603f80010186 0x1c2400040038c36 0x260fe8928800b 0x2006c2250161)) (q (w 0x1084000401b8cda 0x13e3828000809b 0x202fc3990001 0x247400040738cd6) (w 0x20e312800080ff 0x2043c42d0001 0x19a400040898852 0x28e34880008143))) (q (q (w 0x2054ca230001 0x317c00040ab8baa 0x2ce35c80008163 0x205bc4d10001) (w 0x130400040bd8be6 0x3560808000818f 0x206bcaef0001 0x193c00040db8d3a)) (q (w 0x7e00f800081bf 0x2072c2d50001 0x4c00040fd905a 0x40609280008027) (w 0x2085c2ad0001 0x12e4000405180a2 0x3fe07f80008223 0x208bc41b0001)))) (q (q (q (w 0x3ac00040118022 0xe001821281d7 0x652000c1350001 0x9e443c411d82ea) (w 0xa0c1528d00824b 0x4b610c88ba824f 0x235c02f83e91d09 0xb44570849900fa)) (q (w 0xbc3308433048a 0x44415782a70f6a 0x1274002833d057a 0x43c2a282a680bf) (w 0x1ed4157407d8866 0x7c2a280ab8156 0x94295410f800a 0x1f408740258bb6))) (q (q (w 0x1184054405f80be 0x1ed40c78ae10126 0xaf408882af054e 0x1f624e8005067a) (w 0xadc2c28185055d 0x63c08481dd065a 0x1402f807d025a 0x16e46b1873c80fb)) (q (w 0x5d41d640938b0a 0x24a084c00505a6 0x914356849902e6 0x24e19e866101ae) (w 0x15cc48781f11251 0xe9c38681090126 0x1f4591800500fa 0x424004407d80fe))))))) (q (q (q (q (q (q (w 0x1f603e801f121e 0x4944cf81831351 0x1f42c3800500be 0x35c122863c80bf) (w 0xebc1ba4093800a 0x142b9852b025e 0x15fc1ea8b230126 0x17c1d3807d0b02)) (q (w 0x26004890e8127 0x24c084cb23067a 0x4bc295405f80be 0x6241ea83af0ae6) (w 0x73c00f892906ea 0x3bc0c189a900fe 0x17c4cf8893121e 0x1f42c3857f0b02))) (q (q (w 0x7c004405f800a 0x3d407d84988013 0x160417380ed005a 0x14004818f0b6a) (w 0x1464059402d80be 0x24a203ec33d0c3e 0x21ac4b1890f01a6 0xd5c184807c8127)) (q (w 0xb404983d51646 0xa2c00b402d80be 0x35c153804d080e 0x5f407282bd0222) (w 0xe9c004802d021e 0x24ca004c02d024e 0x25e43b58b69016a 0x102c0c489450ae6)))) (q (q (q (w 0xa7414f808302c2 0x323419e82110442 0x243c0778be51646 0x267c435889312c6) (w 0x42400283cf0012 0x8ac4e440178012 0x14ec1c2898d1772 0x2c8c19e805f86ae)) (q (w 0x5c004890f03d2 0x20a004c0090126 0x2c400440178816 0x172004c3a7005a) (w 0x26004802d800a 0x83c00183a312bd 0x3bc0e5821d18c2 0xe2a383110e1a))) (q (q (w 0x267a004c04f0011 0x2d4c0a4407d800a 0xc4402181d901fa 0x24e4878009029e) (w 0x76403f85450dc9 0x20a059c043003e 0x85c059404d809a 0xc4049800911aa)) (q (w 0x46c004c04f005a 0x26a4033825c8063 0x26c27589010abe 0x11fc19e843d0eca) (w 0xc600481670062 0x26a412e851b1251 0x46c04d89010abe 0xc4419e876509d6))))) (q (q (q (q (w 0x18c4048a1080cf 0xd5c2b5806d015a 0x243a031c167067a 0x24031803100ce) (w 0x18e02d80cc8063 0x1401880679282 0x54a049c08f0063 0xc4049808d000a)) (q (w 0x34444340318012 0x26344aa873f014e 0x884108843d070a 0x23607781670f5e) (w 0x258c12e890f0262 0x37c002814f133e 0x2423f80090062 0x37c1bf8be48127))) (q (q (w 0x267c12e890f1252 0x24c01880050012 0x332049c00908fe 0x24c03340a79f06) (w 0x12bc0224093800a 0xc404980458086 0x1bb2018c009067a 0x1d94275854500fe)) (q (w 0x228c143810a8127 0x2bc08e846d01ea 0x1d9405f40ad81da 0xfdc5cc86e4815f) (w 0x7c3b2854500fe 0x104c0788a2c8167 0x13c44c68928817f 0x3c37680490e4a)))) (q (q (q (w 0x1d942a2807f0166 0x53c0b38009003e 0xc459180310012 0x112007c00500ce) (w 0x126004801f011e 0x122047c01f0089 0xac04e4049801e 0x224c02184af04ca)) (q (w 0x140618f3b0042 0x84449817b011e 0x3c02480c31e76 0x3e00280090062) (w 0x1514010c07f0155 0x252015c005003e 0x11427580c70026 0x4e021801f095e))) (q (q (w 0x260048085001d 0x6c4330839f172d 0x1c941548c9b1352 0x258c44988d51252) (w 0x267c0d0870d10d6 0x244b9838b001f 0x340200fc02d000a 0x68409382f1009a)) (q (w 0x25cc1d588d5042e 0x2240414031805a 0x7c018800e8087 0x14004802d12e6) (w 0x3bc0e7802a801f 0x7e03e88931252 0xb400780090716 0x49c07682ae8063)))))) (q (q (q (q (q (w 0x8ac12f821705b6 0x14c56d8107069e 0x25e446a80ef0cb6 0xeac4eb807d1126) (w 0xc4016800f0012 0x3e016800f003e 0xd442218c451479 0x92c19e884918ba)) (q (w 0x59c3b28112803f 0x73c04940318756 0x97407789290342 0x3c004803100fa) (w 0x235410b802a801f 0x2504004800f003e 0x34007c0050066 0x4c002805d0012))) (q (q (w 0x1fc157400d801e 0x235410b807b03ca 0x3400480290c76 0x2400280668013) (w 0x3e29c8b76801b 0x14004805d0025 0x40a004c04f001a 0x5c419680790002)) (q (w 0xba4566819b03e6 0xa0c02640018756 0x54000400d8036 0x19446b88a28027) (w 0x182c0a1826f00d6 0x2400d82bd05fa 0x23540018056802b 0x243c076801506ba)))) (q (q (q (w 0x1f443589631126 0x49c0098d00802b 0x541d5838b05e2 0xde2009c07d0a02) (w 0x7cc183806b072e 0x5d424e801b0416 0x50c1cb8ec8802b 0x1264518806504de)) (q (w 0x127400d801500de 0x56004817507aa 0x5543c1803d01cd 0x7e2c5898113ba) (w 0x142c2058eb50105 0x84411081e1003e 0xc440778361191a 0x340200fc0090ce6))) (q (q (w 0x224c487801f01d6 0x151c224886b12c6 0x5600a801b04b2 0x224c487810d11a9) (w 0x2400a886b12c6 0x2c8a00ac01300fa 0x4e009801500ee 0xa5c05482d1083d)) (q (w 0x2f403f82a702a2 0x5624e80090036 0x2a4052846f0049 0xa0403d89a90b0e) (w 0xabc515850b02a2 0x2f403f840b054e 0xaf42a380150012 0x107c054401581de))))) (q (q (q (q (w 0xa9c041868302a2 0x224c00a81271a02 0x2400d82bd001a 0x23540238928802b) (w 0x4c03e8015121e 0x1a9467940158012 0x5400fc8931252 0x3e200ac01300fa)) (q (w 0x3a1412389fd02fe 0x6c15e835104da 0xfdc102817e8037 0x9611281d90dca) (w 0x6c457682311ad5 0x940418c9b0816 0x112403f85450142 0x87432985470e1e))) (q (q (w 0x23544948009041e 0x1f443589631126 0x5600a801b0026 0x54009801f00f9) (w 0xfc40c889fc8027 0x4c1a981e90a8a 0x13546b981d8802b 0x151405086e70dca)) (q (w 0x6a404886ad00fe 0x8cc5e18e9f01a2 0x235448781050ca6 0xf4c07f801510d6) (w 0x4c03e85470266 0x76407940158012 0x6e1128353019e 0x5459180b90025)))) (q (q (q (w 0x560148b228027 0x10f2012c0a10125 0x182404c803f05ae 0x30404d80b10146) (w 0x2427587650236 0x85c012402982ce 0x4e009802911aa 0x34410e8c610e69)) (q (w 0x258c46a81051d3e 0x96004890f0aaa 0x9ba009c04f0025 0xa9c03d815100e2) (w 0x1fc05e82af010e 0xa600483090026 0x2d447883a300b1 0x884108829f053a))) (q (q (w 0x82015c0090652 0x8600982bd00e6 0x62018c04f00f9 0xc46a40198752) (w 0x14042a383ff1126 0xe42808021121e 0xc24077802a8007 0x243c44982b500e6)) (q (w 0xffc0018b2312f2 0xc42a385010026 0xae00989788007 0xe2c17880011a01) (w 0x83c4b440018756 0x161c59581191852 0x2b6c0e3800118a2 0x23540778d3115ea)))))))) (q (q (q (q (q (q (w 0x841ff802b1126 0xcac01885470a02 0x1dc00f40018006 0xc01880011646) (w 0x9b43da82de8003 0x1cc18480bd00fe 0xe004801306ae 0x7a402585870159)) (q (w 0xc44099871507a6 0x2448780471252 0x4c001852911aa 0xe00485470a02) (w 0xd4c0f4805507e1 0x4001807f0a8a 0x1cc02f40038062 0x7a406989291646))) (q (q (w 0x544b1886b121e 0x602780010006 0x1cc001c0290041 0x400ac05706ba) (w 0x1ba40da828e803f 0xfdc0e3817f040a 0x309c0ec807f0a8a 0x400f82250026)) (q (w 0x1a940918928803f 0x224c07787e7004a 0x7c00082b500fa 0xfe462e817e8043) (w 0x2c8c1a880730612 0x84112801f03b2 0x7ec074401f8002 0x1cc18483f90c7e)))) (q (q (q (w 0x240ec801306ae 0xfdc09b80c48043 0x7a40ec807f0a8a 0x7a40108b22804b) (w 0x13c00f8001004a 0x67c4fe80028003 0x35427880730176 0x404288d50eca)) (q (w 0x286c046893e8007 0x267c07781cf1252 0x1c3c1e983ff1126 0x189a00fc009010a) (w 0x4c4bc801f01b2 0x784494401f810a 0x1f9c11086a5087a 0x59c1e982b5127e))) (q (q (w 0x86004808512c6 0x21446a8005003d 0x404080030002 0x36409888888007) (w 0x32405b8074803f 0xed44fe84f100f6 0x15140b38207015e 0x9600982590eca)) (q (w 0x9412c804f1645 0xa600180258002 0xb1410388d3121d 0x1d942a28009009e) (w 0x40018029042e 0x1bac04b81e68007 0x4c06284f10022 0x7a008c30904fa))))) (q (q (q (q (w 0x2401b8a0102f2 0x51c06e894a803f 0xd7410d402982f2 0x8fa015c001045e) (w 0x26a40d28007103e 0x270c01482210422 0x841bf8011022e 0x235400a80730612)) (q (w 0x7c13e8037004a 0x243c4b1886b02ce 0xc01589071252 0x13c00989790ca2) (w 0x1e004800104ba 0x94042824911a9 0x1e00380030002 0xe1437e83ef051d))) (q (q (w 0x50409e83350b4a 0x194438784390a82 0x445b640158012 0x7dc13e807306ae) (w 0x7e0948c0c8023 0x7c00a81291e89 0x1a8c27884e5014a 0x264253827f00fe)) (q (w 0x8cc01186ad051e 0x2144d4401f8012 0x8425384568043 0x8cc01186ad002a) (w 0x21448740218012 0xa6c008815b0042 0x2413e8013006e 0x1ab411980148023)))) (q (q (q (w 0x25e408288d51352 0xc00840138012 0x7dc00d8001000e 0x60008003000e) (w 0x6ca001c00f1b1d 0x54a003c04f0002 0x3e0008005009e 0x4600382211dfd)) (q (w 0x9ba00ac0010059 0x24030802f05be 0x1b4521401b801e 0x124424e8431007e) (w 0x860028009001e 0x10c4155849302d1 0x8e00280090f6a 0x84011800d0031))) (q (q (w 0xb1c06a86e7095e 0x2f400a801b080e 0x1403f8073041a 0x24e41888ed2801b) (w 0x15ac45f88f91262 0x3c00080090ac2 0x6e00089408033 0x9a010c00500c6)) (q (w 0xff442c81f9033a 0x12bc40a88470faa 0x10a011c001002a 0x56a012c07f0142) (w 0x234c00f4027802a 0x243c00fc009095e 0x840118025004e 0x2f42010c00d002a)))))) (q (q (w 0x23e400c8e9f02f6 0x240078359117e 0xb9c05340198002 0x1400a80190047) (w 0x13ac05086e28033 0x12bc03f81f9003e 0x8400c8027121e 0x36027800d002a)) (w 0xd54080861f080d 0x3c039820d017a 0x33 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,193),(1,7099155357834838423076876231286854),(2,213),(3,25),(4,102),(6,100065491435564),(7,152),(8,653663776060946523738429825064),(9,633901470336857705926353731639),(10,2064481),(11,15839592517),(12,100616656535596),(13,2064448),(17,9298113865889337581612),(18,13489971244),(24,84),(26,100616656592982),(27,13423403111),(28,1490951),(29,14227873857),(32,14362927207),(39,253),(40,1153051260469248096),(45,532541),(49,14228119617),(52,6715272440947533070380),(57,1908905),(63,1941548),(65,15839592644),(68,13490495621),(69,14647097636781621092358),(77,15906611296),(79,9445638276685834993760),(88,1941722),(94,13154721836),(95,47834460659717),(102,116556755902524),(106,140751448383532),(109,15906586757),(112,905332388095271008),(123,7379521881134630494280),(125,10268876933),(128,100616656674969),(138,391848905400533023),(144,972895730300821651),(149,900820541056557159),(163,1153050711652548704),(173,11275075624),(187,3793266213130324684526150419669065),(189,10805780576),(211,828762948495548542),(215,77378668843675153561550892),(241,95668317397088),(285,105015642677374),(289,65289927250955012343316576),(294,1153043562679885950),(333,13422559304),(355,954878033189175392),(396,15705284704),(562,138551350501421),(574,7969898771131109802080),(594,138542827675693),(595,122609975935072),(599,17248010336),(629,14027399264),(639,783719254499467401),(646,463922444504809545),(688,119311441272928),(693,119310501748832),(740,12913288357932669026334),(769,9445732885817342951520),(771,9445732885817342558304),(949,14499438098204019703812),(1090,3800452665933491224649),(1105,138549337931908),(1265,4026982420),(1288,70125667436400930001584260),(1307,11879653534),(1385,5704744979),(1425,16912810029),(1441,4362559508),(1450,14351864145614343290884),(1467,4353827965997123420182),(1549,14647012065088890896390),(1556,50583374045204),(1631,1338772741642229448518014897012740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2475657 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x90a00fc00500c5 0x32fa010c00f0ac2 0x2ddc56980278356 0x13d421c820f0a1a) (w 0x258c14d89a90a96 0x8402d815b10d6 0x740128037003e 0x54195870f1146)) (q (w 0x1c00d800d0032 0x8a012c0090062 0x6bc0284023800a 0xa600784af00fe) (w 0x2b4c013c0bf004d 0x13d421c850d16ee 0x258c14d89a90a96 0xa401b802110d6))) (q (q (w 0x940ff802300b6 0xcac38780150036 0x240188007001a 0x22423e400d809e) (w 0x5600780610ad6 0x38430184a70081 0x2425784eb0ad6 0x545084023801e)) (q (w 0x56007856b00da 0x129c0a383190c0d 0x3c0bd84af0ac2 0x15d406d8082804b) (w 0x10e400880030816 0x2d543be80251352 0x8440458ad3101e 0x228c328854b003a)))) (q (q (q (w 0x5401c829b12c6 0x96403184650e1e 0x14004803100e6 0x26c02840158002) (w 0x12bc04f8023146e 0x2c400b401d801e 0x17243be85750022 0x454442880f16aa)) (q (w 0x22c56984f50872 0x152c01282211352 0x243c14d83110ca2 0x7fc00e803912c6) (w 0x119412c8073002a 0x14018800900c6 0xec000cb230002 0x56002800d0036))) (q (q (w 0x41c0ac80611145 0x16e41268b7703c6 0x14dc07b850d0872 0xd54080801d09ea) (w 0x334257870f006a 0xc4007803b094a 0x6c59180050012 0x36027800d002a)) (q (w 0xca418980fb00d1 0x3c02d80e313c6 0xec000801b001a 0x203a000c0050036) (w 0x14342bb80031836 0x152c27a8c290872 0x258c46a829b1352 0xa401b802110d6))))) (q (q (q (q (w 0x1c3c00c806300b6 0x6c01d800d01c6 0x1400480310002 0x5dc5a18928802b) (w 0x7429b812b01ee 0x24018803506aa 0x3345918017801e 0xec0008015094a)) (q (w 0x1400680e30036 0xb1c06a4001809e 0x482006c005017a 0x243a00ac00f0ac2) (w 0xdc00680150026 0x2c00f84af0052 0x2400d803b0002 0x2c40414013800a))) (q (q (w 0x44001840b0aea 0x2d543b5877d101a 0x152c21c82110442 0x258c14d89a90ca2) (w 0x7401b8039002a 0x32c387825900e6 0x140048031019a 0x400984a51646)) (q (w 0xe002801b0076 0x1434107802716ed 0x26a42a584f50872 0x21ac4b188d50536) (w 0xa400680370042 0x2c387801f095e 0x6c01d80010196 0xc400380030656)))) (q (q (w 0x562003c0050012 0xd240bd823b09fe 0x5c1aa80e3034e 0x12940668b23001e) (w 0xec001811f000e 0x1400780010036 0x9e 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h14 h18 h26 h28 h56 h58 h60 h62 h64 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u82 := (R u18 Z864 18)
  have u90 := (R u26 Z1288 26)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u18 (R u1 Z814 1) 18),(R u37 (R u1 Z1672 1) 37),Z2480⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,Z1050,(R u37 Z1876 37),(R u101 Z2736 101)⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,Z1222,Z2117,(R u57 Z2928 57)⟩,⟨⟨(R Z651 u69 69),Z4116,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u26 Z1511 26),(R u101 Z2311 101),Z3355⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 (R u18 Z881 18) 26),Z1750,(R u18 Z2560 18)⟩,⟨⟨(R u71 Z331 71),(R Z3966 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u18 Z1094 18),Z1905,(R u120 Z2793 120)⟩,⟨⟨Z523,Z4057,Z523,Z523⟩,(R u57 Z1254 57),Z2201,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1569,Z2368,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z944,Z1799,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z367 71),Z3985,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),Z1957,(R u120 Z2839 120)⟩,⟨⟨Z574,(R Z4077 u62 62),Z574,Z574⟩,Z1375,(R u60 Z2231 60),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1592,Z2389,Z3548⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z1001,Z1848,Z2677⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4004,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1187,(R u120 Z2049 120),(R u120 Z2903 120)⟩,⟨⟨Z597,Z4094,Z597,Z597⟩,Z1447,Z2256,(R u120 Z3305 120)⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2430,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2485⟩,⟨⟨(R u7 Z306 7),Z3951,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,(R u37 Z1885 37),Z2760⟩,⟨⟨Z494,Z4043,Z494,Z494⟩,(R u120 Z1226 120),(R (R Z2141 u58 58) u170 170),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z687,Z4120,Z687,Z687⟩,Z1555,Z2330,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u18 Z887 18),Z1754,Z2606⟩,⟨⟨(R u7 Z339 7),(R Z3970 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1125 u82 82),(R u37 Z1910 37),Z2798⟩,⟨⟨Z531,(R Z4063 u62 62),Z531,Z531⟩,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R Z2218 u105 105),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z722 7),(R Z4145 u62 62),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1579,Z2372,Z3472⟩⟩,⟨⟨⟨Z155,Z3913,Z155,Z155⟩,Z950,Z1818,Z2647⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,(R u71 Z1163 71),(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨Z579,Z4082,Z579,Z579⟩,(R (R Z1390 u89 89) u123 123),Z2236,(R (R Z3258 u123 123) u125 125)⟩,⟨Z764,Z1598,Z2406,Z3601⟩⟩,⟨⟨⟨Z185,Z3930,Z185,Z185⟩,Z1016,Z1854,(R u120 Z2685 120)⟩,⟨⟨(R u26 Z450 26),Z4008,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1199,(R u120 Z2053 120),(R u120 Z2909 120)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4102,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R Z1470 u157 157),Z2264,Z3318⟩,⟨Z796,Z1639,Z2437,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 (R u18 Z869 18) 26),Z1726,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3955,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R u101 Z1891 101),(R u120 Z2780 120)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R u57 (R u26 Z1239 26) 57),Z2170,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z699 u94 94),(R Z4129 u62 62),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1559,Z2356,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3898 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,Z1760,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z343 7),(R Z3974 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R u101 Z1933 101),Z2821⟩,⟨⟨Z541,Z4067,Z541,Z541⟩,Z1358,Z2223,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u71 Z733 71),(R Z4151 u62 62),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1583,Z2376,Z3500⟩⟩,⟨⟨⟨Z160,Z3918,Z160,Z160⟩,Z961,Z1828,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z396 1),Z3993,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),(R u120 Z2889 120)⟩,⟨⟨Z584,Z4086,Z584,Z584⟩,Z1425,(R u60 Z2240 60),(R (R Z3263 u123 123) u125 125)⟩,⟨Z776,Z1605,Z2412,Z3609⟩⟩,⟨⟨⟨Z189,Z3938,Z189,Z189⟩,(R Z1020 u82 82),Z1861,(R Z2697 u124 124)⟩,⟨⟨(R u26 Z460 26),Z4012,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1210,(R u120 Z2057 120),(R u57 Z2920 57)⟩,⟨⟨Z631,Z4106,Z631,Z631⟩,Z1487,(R Z2273 u124 124),Z3322⟩,⟨Z800,(R Z1653 u94 94),(R (R Z2458 u64 64) u176 176),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u18 Z876 18),Z1730,Z2511⟩,⟨⟨(R u71 Z322 71),(R Z3961 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R u101 Z1898 101),Z2788⟩,⟨⟨Z515,Z4053,Z515,Z515⟩,(R u57 Z1248 57),(R Z2191 u171 171),(R u57 Z3012 57)⟩,⟨⟨(R Z704 u94 94),Z4133,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1564,Z2362,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z1773,Z2630⟩,⟨⟨(R u71 Z362 71),Z3980,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u101 Z1938 101),(R u120 Z2833 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4071,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),Z2227,Z3227⟩,⟨⟨(R u71 Z742 71),Z4157,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1588,Z2382,Z3506⟩⟩,⟨⟨⟨Z164,Z3922,Z164,Z164⟩,Z970,(R Z1842 u164 164),(R u60 Z2662 60)⟩,⟨⟨(R Z410 u137 137),Z4000,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1177,Z2026,(R u120 Z2895 120)⟩,⟨⟨Z593,Z4090,Z593,Z593⟩,(R (R Z1442 u90 90) u124 124),Z2250,(R u120 Z3298 120)⟩,⟨(R Z780 u14 14),Z1614,Z2420,Z3633⟩⟩,⟨⟨⟨Z285,Z3943,Z285,Z285⟩,Z1028,Z1868,(R u37 Z2714 37)⟩,⟨⟨Z473,Z4035,Z473,Z473⟩,(R u120 Z1217 120),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z641,(R Z4112 u62 62),Z641,Z641⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u37 Z2281 37),Z3327⟩,⟨Z804,Z1657,Z2463,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u18 (R u1 Z817 1) 18),(R u37 (R u1 Z1677 1) 37),Z2482⟩,⟨⟨Z293,Z3948,Z293,Z293⟩,Z1051,(R u37 Z1879 37),(R u101 Z2742 101)⟩,⟨⟨(R Z490 u90 90),Z4040,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u120 Z1223 120),Z2122,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z679,Z4117,Z679,Z679⟩,(R (R Z1524 u14 14) u62 62),(R u101 Z2317 101),Z3359⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3854,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u26 (R u18 Z882 18) 26),Z1751,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),(R Z3967 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1105,(R u37 Z1906 37),(R u120 Z2794 120)⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,(R u26 (R u18 Z1293 18) 26),Z2203,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1571,Z2369,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,Z1813,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z368 71),Z3986,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z1958,(R u120 Z2841 120)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,Z1384,(R u60 Z2233 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1594,Z2392,Z3550⟩⟩,⟨⟨⟨Z182,Z3927,Z182,Z182⟩,Z1002,Z1849,(R u120 Z2679 120)⟩,⟨⟨Z440,Z4005,Z440,Z440⟩,Z1193,Z2050,(R u120 Z2906 120)⟩,⟨⟨Z598,(R Z4099 u62 62),Z598,Z598⟩,Z1457,Z2258,Z3306⟩,⟨Z791,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2432,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z859 u82 82) u89 89) u113 113),Z1712,Z2486⟩,⟨⟨(R u7 Z314 7),Z3952,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u37 (R Z1888 u5 5) 37),Z2772⟩,⟨⟨Z496,Z4044,Z496,Z496⟩,(R u120 Z1227 120),(R (R Z2143 u58 58) u170 170),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨Z691,Z4121,Z691,Z691⟩,Z1556,Z2340,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1756,Z2613⟩,⟨⟨(R u7 Z340 7),(R Z3971 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),(R u37 Z1911 37),Z2799⟩,⟨⟨Z535,Z4064,Z535,Z535⟩,Z1341,(R (R Z2219 u105 105) u123 123),(R Z3129 u62 62)⟩,⟨⟨(R u7 Z723 7),Z4146,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1580,Z2373,Z3488⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,Z952,Z1819,(R u60 Z2649 60)⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,(R u71 Z1165 71),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨Z581,Z4083,Z581,Z581⟩,(R (R Z1391 u89 89) u123 123),(R u60 Z2237 60),(R (R Z3259 u123 123) u125 125)⟩,⟨Z765,Z1600,Z2408,Z3603⟩⟩,⟨⟨⟨Z186,(R Z3935 u62 62),Z186,Z186⟩,(R Z1017 u82 82),Z1857,(R u120 Z2686 120)⟩,⟨⟨(R u26 Z454 26),Z4009,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1205 u56 56),(R u120 Z2054 120),(R u120 Z2910 120)⟩,⟨⟨Z626,Z4103,Z626,Z626⟩,(R Z1471 u157 157),Z2267,Z3319⟩,⟨Z797,Z1641,Z2439,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z871 18),Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z319 71),(R Z3958 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1070 u69 69),(R u101 Z1892 101),(R u120 Z2781 120)⟩,⟨⟨Z509,Z4050,Z509,Z509⟩,(R u57 (R u26 Z1242 26) 57),Z2183,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z701 u94 94),Z4130,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1560,Z2358,Z3424⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3899,(R Z87 u82 82),(R Z87 u82 82)⟩,Z926,Z1761,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z344 7),(R Z3975 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),(R u101 Z1934 101),Z2824⟩,⟨⟨Z546,Z4068,Z546,Z546⟩,(R (R Z1362 u28 28) u155 155),Z2224,Z3211⟩,⟨⟨(R u71 Z736 71),Z4152,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1584,Z2377,Z3501⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,Z964,Z1830,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z398 1),Z3994,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2890 120)⟩,⟨⟨Z588,Z4087,Z588,Z588⟩,Z1426,Z2241,(R u120 Z3292 120)⟩,⟨Z777,Z1606,Z2414,Z3610⟩⟩,⟨⟨⟨Z190,(R Z3939 u14 14),Z190,Z190⟩,Z1021,Z1865,Z2700⟩,⟨⟨(R Z462 u14 14),(R Z4015 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u120 Z1212 120),Z2059,(R u57 Z2921 57)⟩,⟨⟨Z632,Z4107,Z632,Z632⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2275 u124 124),Z3323⟩,⟨Z801,(R Z1654 u94 94),(R (R Z2460 u64 64) u176 176),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u18 Z877 18),Z1732,Z2541⟩,⟨⟨(R u71 Z327 71),(R Z3963 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u18 Z1077 18),(R u101 Z1899 101),(R u120 Z2790 120)⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,(R u57 Z1250 57),(R Z2193 u171 171),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z707 7),Z4134,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1565,Z2365,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z938,Z1787,Z2639⟩,⟨⟨(R u71 Z364 71),Z3982,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1141 7),(R u101 Z1939 101),(R u120 Z2834 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4072,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1366 u28 28) u155 155),Z2228,Z3231⟩,⟨⟨(R u71 Z745 71),(R Z4160 u62 62),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1589,Z2383,Z3524⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R u18 Z971 18),(R Z1843 u164 164),(R u60 Z2667 60)⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1182,Z2029,(R u120 Z2897 120)⟩,⟨⟨Z594,Z4091,Z594,Z594⟩,(R (R Z1443 u90 90) u124 124),Z2251,(R u120 Z3299 120)⟩,⟨Z785,Z1620,Z2421,Z3635⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,Z1032,Z1869,(R u37 Z2716 37)⟩,⟨⟨Z477,Z4036,Z477,Z477⟩,Z1219,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z644,Z4113,Z644,Z644⟩,(R u26 Z1501 26),(R u37 Z2290 37),Z3328⟩,⟨Z806,(R Z1658 u94 94),Z2472,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 (R u1 Z821 1) 18),(R u37 (R u1 Z1678 1) 37),Z2483⟩,⟨⟨(R Z296 u69 69),Z3949,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,(R u37 Z1880 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z491 u90 90),Z4041,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u120 Z1224 120),(R (R Z2138 u58 58) u170 170),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z680,Z4118,Z680,Z680⟩,Z1553,(R (R Z2325 u105 105) u125 125),Z3382⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3866,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R u18 Z883 18),Z1752,(R (R Z2590 u82 82) u113 113)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3968 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1123 u82 82) u94 94),(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨⟨Z526,Z4059,Z526,Z526⟩,(R u26 (R u18 Z1296 18) 26),Z2214,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z719 7),Z4141,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1572,Z2370,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,Z1814,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z369 71),Z3987,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨Z576,Z4079,Z576,Z576⟩,(R Z1388 u89 89),Z2234,(R (R Z3236 u64 64) u191 191)⟩,⟨Z754,Z1595,Z2401,Z3551⟩⟩,⟨⟨⟨Z183,Z3928,Z183,Z183⟩,Z1004,Z1852,(R u120 Z2680 120)⟩,⟨⟨(R u26 Z443 26),Z4006,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1194,(R u120 Z2051 120),(R u120 Z2907 120)⟩,⟨⟨Z599,(R Z4100 u62 62),Z599,Z599⟩,(R Z1468 u157 157),Z2260,(R u120 Z3310 120)⟩,⟨Z794,Z1637,Z2433,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u18 Z865 18),Z1723,Z2487⟩,⟨⟨(R u7 Z315 7),Z3953,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u101 Z1889 101),(R Z2776 u56 56)⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,(R u120 Z1228 120),(R u122 Z2155 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z693,Z4122,Z693,Z693⟩,Z1557,(R (R Z2353 u14 14) u62 62),Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,Z919,Z1758,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z341 7),(R Z3972 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1127 u82 82) u94 94),(R u37 Z1913 37),Z2806⟩,⟨⟨Z538,Z4065,Z538,Z538⟩,Z1353,(R (R Z2220 u105 105) u123 123),(R u122 Z3196 122)⟩,⟨⟨(R u7 Z725 7),Z4147,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1581,Z2374,Z3491⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,Z954,Z1822,Z2650⟩,⟨⟨(R u1 Z389 1),Z3991,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z582,Z4084,Z582,Z582⟩,(R Z1392 u123 123),Z2238,(R (R Z3260 u123 123) u125 125)⟩,⟨Z768,Z1603,Z2409,Z3604⟩⟩,⟨⟨⟨Z187,(R Z3936 u62 62),Z187,Z187⟩,(R Z1018 u82 82),Z1858,Z2689⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,(R Z1206 u56 56),Z2055,(R u120 Z2911 120)⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,(R Z1472 u157 157),(R Z2270 u124 124),Z3320⟩,⟨Z798,Z1642,Z2450,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 (R u18 Z873 18) 26),Z1728,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z320 71),Z3959,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u101 Z1895 101),(R u120 Z2783 120)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R u57 (R u26 Z1244 26) 57),Z2185,(R u57 Z3010 57)⟩,⟨⟨(R Z702 u94 94),Z4131,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1562,Z2359,Z3425⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z928,Z1763,(R Z2620 u179 179)⟩,⟨⟨(R Z360 u136 136),(R (R Z3978 u14 14) u62 62),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1135 7),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z548,Z4069,Z548,Z548⟩,(R (R Z1363 u28 28) u155 155),Z2225,Z3225⟩,⟨⟨(R u71 Z739 71),Z4153,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1585,Z2378,Z3503⟩⟩,⟨⟨⟨Z162,Z3920,Z162,Z162⟩,Z966,Z1831,Z2657⟩,⟨⟨(R u1 Z401 1),(R Z3997 u62 62),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1174 71),Z2011,(R u120 Z2891 120)⟩,⟨⟨Z591,Z4088,Z591,Z591⟩,Z1428,(R u60 Z2242 60),Z3293⟩,⟨Z778,Z1608,Z2415,Z3613⟩⟩,⟨⟨⟨Z191,Z3940,Z191,Z191⟩,(R Z1022 u82 82),Z1866,(R u37 Z2703 37)⟩,⟨⟨Z467,Z4016,Z467,Z467⟩,Z1213,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z635,Z4108,Z635,Z635⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2276,Z3324⟩,⟨Z802,(R Z1655 u94 94),(R (R Z2461 u64 64) u176 176),Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R u26 (R u18 Z878 18) 26),Z1735,(R u18 Z2551 18)⟩,⟨⟨(R u71 Z328 71),(R Z3964 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u18 Z1087 18),(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨⟨Z520,Z4055,Z520,Z520⟩,(R u57 Z1251 57),(R Z2194 u171 171),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1566,Z2366,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,Z1788,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z365 71),Z3983,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R u101 Z1940 101),(R u120 Z2836 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4073,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1372,(R u60 Z2229 60),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u71 Z746 71),Z4161,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1590,Z2385,Z3545⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,(R u18 Z982 18),(R Z1844 u164 164),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z418 65),Z4002,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1183,(R Z2034 u56 56),(R u120 Z2901 120)⟩,⟨⟨Z595,Z4092,Z595,Z595⟩,(R (R Z1444 u90 90) u124 124),Z2253,Z3300⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2424,Z3644⟩⟩,⟨⟨⟨Z289,Z3945,Z289,Z289⟩,Z1041,Z1870,(R Z2722 u181 181)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,Z1220,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R Z647 u69 69),Z4114,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1502,(R u37 Z2291 37),Z3351⟩,⟨Z809,Z1659,Z2473,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),Z2484⟩,⟨⟨(R u7 Z304 7),Z3950,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1054,(R u37 Z1883 37),Z2753⟩,⟨⟨Z493,Z4042,Z493,Z493⟩,Z1225,(R (R Z2140 u58 58) u170 170),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z683,Z4119,Z683,Z683⟩,Z1554,Z2329,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3867,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 (R u18 Z884 18) 26),Z1753,Z2594⟩,⟨⟨Z334,(R Z3969 u14 14),Z334,Z334⟩,(R (R Z1124 u82 82) u94 94),(R u37 Z1908 37),Z2797⟩,⟨⟨Z529,Z4060,Z529,Z529⟩,(R u26 (R u18 Z1305 18) 26),(R (R Z2217 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z720 7),Z4142,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1577,Z2371,Z3471⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,Z948,Z1817,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1971 7) 37),Z2847⟩,⟨⟨Z577,Z4080,Z577,Z577⟩,(R (R Z1389 u89 89) u123 123),(R u60 Z2235 60),Z3257⟩,⟨Z758,Z1597,Z2404,Z3598⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,Z1005,Z1853,Z2683⟩,⟨⟨Z444,Z4007,Z444,Z444⟩,Z1196,Z2052,(R u120 Z2908 120)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4101,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1469 u157 157),Z2262,Z3317⟩,⟨Z795,Z1638,Z2435,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 (R u18 Z866 18) 26),Z1724,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z316 7),Z3954,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1064,(R u101 Z1890 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z500,(R Z4048 u62 62),Z500,Z500⟩,Z1229,(R Z2165 u105 105),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z696,(R Z4128 u62 62),Z696,Z696⟩,Z1558,(R (R Z2354 u14 14) u62 62),Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3897 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1759,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z342 7),(R Z3973 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1128 u82 82) u94 94),(R u101 Z1932 101),Z2817⟩,⟨⟨Z540,Z4066,Z540,Z540⟩,Z1355,(R (R Z2222 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨⟨(R Z728 u143 143),Z4148,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1582,Z2375,Z3495⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,Z958,Z1825,Z2651⟩,⟨⟨(R u1 Z392 1),Z3992,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2888 120)⟩,⟨⟨Z583,Z4085,Z583,Z583⟩,(R (R Z1393 u89 89) u123 123),(R u60 Z2239 60),(R Z3262 u123 123)⟩,⟨Z775,Z1604,Z2411,Z3608⟩⟩,⟨⟨⟨Z188,Z3937,Z188,Z188⟩,(R Z1019 u82 82),Z1859,(R u120 Z2692 120)⟩,⟨⟨(R u26 Z456 26),Z4011,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1209,(R u120 Z2056 120),(R u57 Z2919 57)⟩,⟨⟨Z629,Z4105,Z629,Z629⟩,(R Z1473 u157 157),(R Z2272 u124 124),Z3321⟩,⟨Z799,Z1650,(R (R Z2456 u64 64) u176 176),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 (R u18 Z875 18) 26),Z1729,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z321 71),(R Z3960 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u101 Z1896 101),Z2786⟩,⟨⟨Z514,Z4052,Z514,Z514⟩,(R u57 (R u26 Z1245 26) 57),Z2188,(R u57 Z3011 57)⟩,⟨⟨(R Z703 u94 94),Z4132,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1563,Z2361,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z932,Z1765,Z2626⟩,⟨⟨(R u71 Z361 71),(R Z3979 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),(R u101 Z1937 101),(R Z2830 u56 56)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,(R (R Z1364 u28 28) u155 155),(R u60 Z2226 60),Z3226⟩,⟨⟨(R u71 Z740 71),(R Z4156 u62 62),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1586,Z2381,Z3505⟩⟩,⟨⟨⟨Z163,Z3921,Z163,Z163⟩,Z969,(R Z1839 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z402 1),Z3998,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1175 71),Z2022,(R u120 Z2894 120)⟩,⟨⟨Z592,Z4089,Z592,Z592⟩,Z1437,(R u60 Z2243 60),Z3294⟩,⟨(R Z779 u14 14),Z1609,Z2418,Z3632⟩⟩,⟨⟨⟨Z284,Z3941,Z284,Z284⟩,Z1023,Z1867,(R u37 Z2712 37)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R u120 Z1215 120),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z637,Z4109,Z637,Z637⟩,(R (R Z1497 u94 94) u125 125),(R u37 Z2278 37),Z3325⟩,⟨Z803,(R Z1656 u94 94),Z2462,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3824,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u26 (R u18 Z879 18) 26),Z1749,(R u18 Z2557 18)⟩,⟨⟨(R u71 Z330 71),(R Z3965 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u18 Z1093 18),(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,(R u57 Z1253 57),(R Z2195 u171 171),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z713 7),(R Z4138 u62 62),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1568,Z2367,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z943,Z1791,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z366 71),Z3984,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4074,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1373,Z2230,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u71 Z748 71),(R Z4167 u62 62),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1591,Z2388,Z3547⟩⟩,⟨⟨⟨Z180,Z3925,Z180,Z180⟩,(R (R Z995 u28 28) u148 148),Z1847,Z2676⟩,⟨⟨(R u65 Z424 65),Z4003,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2048,(R u120 Z2902 120)⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,(R (R Z1446 u90 90) u124 124),Z2254,(R u120 Z3304 120)⟩,⟨Z788,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2427,Z3645⟩⟩,⟨⟨⟨Z290,Z3946,Z290,Z290⟩,(R Z1046 u5 5),(R u37 Z1873 37),(R u101 Z2729 101)⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R u120 Z1221 120),Z2086,(R u57 Z2927 57)⟩,⟨⟨(R Z649 u69 69),Z4115,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u26 Z1505 26),(R u101 Z2304 101),Z3352⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2479,Z3706⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
