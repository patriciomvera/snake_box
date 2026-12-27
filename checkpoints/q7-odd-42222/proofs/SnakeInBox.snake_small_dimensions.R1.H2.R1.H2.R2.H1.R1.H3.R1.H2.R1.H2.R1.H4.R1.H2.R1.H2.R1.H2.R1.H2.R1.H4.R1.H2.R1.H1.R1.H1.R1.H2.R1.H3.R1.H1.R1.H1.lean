import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2481723 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14228774996) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 14698586323) (lf 8523800663)) (node (lf 1187975) (lf 35737416572945) (lf 68725718556749) (lf 3326221)) (node (lf 100615582834835) (lf 105015911309487) (lf 486445941139456068) (lf 1105987)) (node (lf 53330676293663) (lf 114912455614661) (lf 16846282987) (lf 102266795671606))) (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 128104447402149) (lf 121510330671253) (lf 16980599019)) (node (lf 11879456909) (lf 531458844581576742) (lf 9298167940976811278492) (lf 3326245)) (node (lf 18143619751945) (lf 1153027620231053472) (lf 61029808365607) (lf 16912539772)) (node (lf 123705863905425) (lf 876635) (lf 68726792429645) (lf 13087752250))) (node (node (lf 1368199) (lf 59376849469452) (lf 999917328870719638) (lf 572024230805094462)) (node (lf 945840594210685075) (lf 1126004372998013082) (lf 140202833862815) (lf 3244363)) (node (lf 972861642219094152) (lf 55531042086981) (lf 860263) (lf 138548666662936)) (node (lf 1017906985415508131) (lf 6241755205) (lf 140203773485287) (lf 116561118134336))) (node (node (lf 110512261111941) (lf 12819226791) (lf 8255152219) (lf 141304291885248)) (node (lf 14295441557) (lf 35738356211743) (lf 9445746397715736690848) (lf 3342703)) (node (lf 2214846487) (lf 1630279) (lf 128108608659625) (lf 16912711804)) (node (lf 15369281669) (lf 6510223437) (lf 1007715) (lf 15301640259)))) (node (node (node (node (lf 1597573) (lf 15435874383) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 14698569875) (lf 7986667575)) (node (lf 1433735) (lf 106114751783081) (lf 123709890978005) (lf 3260687)) (node (lf 118209782161559) (lf 140200551833759) (lf 130307766132963) (lf 1105999)) (node (lf 53330676293649) (lf 119310502109321) (lf 7315742821) (lf 109963377180726))) (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957412) (lf 990909030104334484) (lf 17114816699)) (node (lf 11879587985) (lf 105015642742935) (lf 53332690034719) (lf 3195179)) (node (lf 17593863929864) (lf 680003) (lf 4353900032388126785574) (lf 92369177608216)) (node (lf 8265006124671624741008) (lf 1794253) (lf 139104127639781) (lf 116560715481146))) (node (node (lf 40133852209157) (lf 4228259887) (lf 123709622509769) (lf 141304358887647)) (node (lf 1243006692703223812) (lf 2072763) (lf 1843297) (lf 3178833)) (node (lf 1270064574955216914) (lf 97926681115943859833552900) (lf 7047274537) (lf 12483526714)) (node (lf 6778298403) (lf 14832738501) (lf 1144045712696787118) (lf 126456722931776))) (node (node (lf 110512261243017) (lf 3288719401) (lf 16846151899) (lf 3195139)) (node (lf 1237015) (lf 34638576148511) (lf 7181475939) (lf 10200743943)) (node (lf 6375596055) (lf 127008023060679) (lf 128108541542568) (lf 105564391079976)) (node (lf 30239321546787) (lf 6510223377) (lf 811059) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 17047347326) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 50583239802900) (lf 8389615707)) (node (lf 2214731789) (lf 3691405331) (lf 139103322218709) (lf 3195157)) (node (lf 6715326495144419672198) (lf 4362584112) (lf 128108474179749) (lf 14362001415)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 7315742821) (lf 117659958689846))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 3959775267) (lf 531476438915366982) (lf 8389607532)) (node (lf 1204243) (lf 12282282134) (lf 69825364451415) (lf 3195205)) (node (lf 88520954929289) (lf 1728707) (lf 1044962122311188646) (lf 10201096216)) (node (lf 2886000675) (lf 1794243) (lf 1957999) (lf 126456320278586))) (node (node (lf 40134926016521) (lf 7449468967) (lf 123709622493337) (lf 1153061709118423230)) (node (lf 117108257235091) (lf 16980123805) (lf 53332622934096) (lf 3244381)) (node (lf 981886983952629915) (lf 125908377215173) (lf 7047258153) (lf 13423050824)) (node (lf 6778298373) (lf 663631) (lf 60480388137008) (lf 13423370312))) (node (node (lf 1207006482650996740) (lf 3288719401) (lf 9224371956933029675162) (lf 3285391)) (node (lf 47830836387863) (lf 69823216672799) (lf 15504023779) (lf 11274616839)) (node (lf 14966595743) (lf 1646665) (lf 7315742763) (lf 11274936360)) (node (lf 56628540153895) (lf 123709085524113) (lf 2056403) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 468400752277372936) (lf 119311307530437) (lf 8523833403)) (node (lf 5435957257) (lf 1343636) (lf 139103322218653) (lf 3195163)) (node (lf 1253401) (lf 12953575601) (lf 1062975421309026468) (lf 15301640199)) (node (lf 106113677893785) (lf 745549) (lf 893029) (lf 138550679928886))) (node (node (node (lf 319495) (lf 139654889193596) (lf 319495) (lf 319495)) (lf 128655344124075) (lf 999917878962176198) (lf 17249050845)) (node (lf 3025491222364862709779) (lf 549473243359494186) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 119307280490633) (lf 55530505183301) (lf 7047274597) (lf 116558433779736)) (node (lf 11476967587) (lf 1679437) (lf 8523735087) (lf 13087801408))) (node (node (lf 79791760605864921497911300) (lf 12819243183) (lf 1008925627905540248) (lf 141304359002305)) (node (lf 10537345173) (lf 35738356244527) (lf 123710025212065) (lf 3318163)) (node (lf 14832345243) (lf 125908377182341) (lf 860201) (lf 14362574934)) (node (lf 15369281699) (lf 1695943) (lf 1007735) (lf 14362001475))) (node (node (lf 385055) (lf 401449) (lf 68725718605909) (lf 3178761)) (node (lf 84022336846697872777953286) (lf 106115691372703) (lf 15504007331) (lf 12482723847)) (node (lf 12819095703) (lf 468418346611163204) (lf 15906726115) (lf 125355600674856)) (node (lf 88859811120685952352403462) (lf 5704933395) (lf 974951) (lf 126457259802696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 14295916691) (lf 8523800631)) (node (lf 1302673) (lf 4362477609) (lf 12839366271999406669900) (lf 3162383)) (node (lf 118207768879251) (lf 105015911309471) (lf 486445941139456036) (lf 1597575)) (node (lf 35736342700049) (lf 110514274869385) (lf 16040943787) (lf 105565330604086))) (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (lf 97318121824393) (lf 990910679573217476) (lf 16980599003)) (node (lf 10805715081) (lf 531458844581576726) (lf 9298154428528259072156) (lf 3227943)) (node (lf 17593863946260) (lf 1597507) (lf 61029808136231) (lf 17046683655)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 8389501029) (lf 109963645616186))) (node (node (lf 1630343) (lf 59376849420300) (lf 123709622509781) (lf 572024230804963390)) (node (lf 1220629) (lf 1581243) (lf 140202699579551) (lf 3260747)) (node (lf 972865490711134344) (lf 55531042021381) (lf 7047274569) (lf 139648178307096)) (node (lf 1351717) (lf 7315497029) (lf 140203773485231) (lf 117660629778496))) (node (node (lf 92919001391241) (lf 16040452263) (lf 6241869851) (lf 141304157438144)) (node (lf 10537312389) (lf 69823350956087) (lf 9445746396616225063072) (lf 3252619)) (node (lf 4228128799) (lf 56630687899719) (lf 128108608430249) (lf 17046929534)) (node (lf 1026913085091496068) (lf 6510223433) (lf 1007699) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 16912449615) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 1744981) (lf 2056315)) (node (lf 1433759) (lf 106114751733905) (lf 139103053766869) (lf 3293455)) (node (lf 100615985488019) (lf 9371810785588751483038) (lf 130307497681093) (lf 1695879)) (node (lf 10625756950164884619280) (lf 8560262142083443769540) (lf 8389501035) (lf 12214460470))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 990910679573102740) (lf 9372081034554964132026)) (node (lf 14027071633) (lf 104465886920854) (lf 69825498701911) (lf 3277119)) (node (lf 88520954929301) (lf 811075) (lf 4353927054535982366758) (lf 100065759117336)) (node (lf 1335331) (lf 1925325) (lf 139104127590605) (lf 117660227125306))) (node (node (lf 40134925950981) (lf 7449485359) (lf 123709622509721) (lf 141304358756543)) (node (lf 1243039678052057092) (lf 16980074653) (lf 53332690051153) (lf 3244369)) (node (lf 87421711769747) (lf 117111747322053) (lf 57731273269289) (lf 12886179904)) (node (lf 2751766533) (lf 15906480325) (lf 7449976913) (lf 138551351017536))) (node (node (lf 6198790635083801870468) (lf 4362477615) (lf 14967070875) (lf 3227907)) (node (lf 30238247673875) (lf 69823216705591) (lf 6778806307) (lf 10201653272)) (node (lf 6375858207) (lf 7896134315035445444742) (lf 128108541313192) (lf 11274838056)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 679987) (lf 17046683715)))) (node (node (node (node (lf 1597603) (lf 117661971955796) (lf 1597603) (lf 1597603)) (lf 216195324652584968) (lf 46734747664404) (lf 8389615675)) (node (lf 5435957261) (lf 3959840803) (lf 123709890928797) (lf 3277077)) (node (lf 7895918115861830975622) (lf 4362584096) (lf 1062977070778040516) (lf 14362402902)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 8389501035) (lf 123157516910646))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 7181131819) (lf 531476438915366934) (lf 8389607516)) (node (lf 1543675923) (lf 104465886920854) (lf 69825364418591) (lf 3227973)) (node (lf 119307817394327) (lf 1859779) (lf 1071984270166769830) (lf 13087473688)) (node (lf 6644129827) (lf 1925315) (lf 7449960551) (lf 138550948364346))) (node (node (lf 40134926082057) (lf 7449600047) (lf 119311307448473) (lf 1153061708313116862)) (node (lf 10537312403) (lf 2072733) (lf 53332622934048) (lf 3277149)) (node (lf 981886983952621714) (lf 117111478853765) (lf 7047258185) (lf 1278031)) (node (lf 10773348921001831055364) (lf 647239) (lf 60480387940400) (lf 1597519))) (node (node (lf 253969) (lf 4362477615) (lf 1810525) (lf 3293443)) (node (lf 47832447000599) (lf 96111964126363120197550110) (lf 15772459235) (lf 11275395112)) (node (lf 10671579287) (lf 44535120453701) (lf 8255299691) (lf 116559507521576)) (node (lf 56628540203047) (lf 1728595) (lf 1859795) (lf 117661166649416)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 468400752277356552) (lf 117112149942421) (lf 8255266875)) (node (lf 3288604689) (lf 1499191) (lf 139103053717709) (lf 3326235)) (node (lf 18143619768341) (lf 17248559295) (lf 1062977070777794724) (lf 15301927012)) (node (lf 123705863938201) (lf 876621) (lf 8389501005) (lf 139650191573046))) (node (node (lf 581639) (lf 7315218469) (lf 999917878962176150) (lf 1153060609606910172)) (node (lf 10134659219) (lf 549473243359494170) (lf 140202833862875) (lf 3342663)) (node (lf 720660063086346376) (lf 55531042054213) (lf 7047274597) (lf 117657945423896)) (node (lf 15235063971) (lf 5436448837) (lf 69826438324327) (lf 109964048269376))) (node (node (lf 84122371432581) (lf 11745452199) (lf 1794139) (lf 141304358772929)) (node (lf 117108525703317) (lf 35738356244511) (lf 141302345474209) (lf 3342687)) (node (lf 14832378013) (lf 7822338331541218279556) (lf 7047028777) (lf 15033663584)) (node (lf 11342749829) (lf 1827023) (lf 974947) (lf 14362894422))) (node (node (lf 647199) (lf 4362477585) (lf 53332555767885) (lf 3211529)) (node (lf 84023517438318590189256710) (lf 140200686117047) (lf 15772442787) (lf 12483354682)) (node (lf 14966841503) (lf 468414498119122952) (lf 16846266603) (lf 126455112319016)) (node (lf 100616656707747) (lf 6107619411) (lf 974935) (lf 138551887888456))))) (node (node (node (node (node (lf 1106053) (lf 15033172047) (lf 1106053) (lf 1106053)) (lf 100617059360931) (lf 14698602707) (lf 7986798679)) (node (lf 1433745) (lf 3288670225) (lf 12839492374438441861196) (lf 3211535)) (node (lf 100615985504407) (lf 140200551866551) (lf 468429893160960036) (lf 13422362631)) (node (lf 53328528744465) (lf 119311039013061) (lf 9224444023324234498218) (lf 12214362166))) (node (node (node (lf 10000343173) (lf 139652339056726) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 990910679573217428) (lf 17114816747)) (node (lf 11879456905) (lf 531454995955236886) (lf 1826911) (lf 3309863)) (node (lf 13745371906056) (lf 565315) (lf 4353927054535982596166) (lf 17046757502)) (node (lf 123708011454609) (lf 1695949) (lf 7315693645) (lf 12482895930))) (node (node (lf 1122313) (lf 1433647) (lf 119311441764553) (lf 572024230268092478)) (node (lf 46730922074131) (lf 12953542813) (lf 8265145767599913156766) (lf 3293515)) (node (lf 972865490711117960) (lf 97926090784102505085681668) (lf 7047274537) (lf 11275567144)) (node (lf 2751766563) (lf 7315628109) (lf 140203773452463) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 16040583343) (lf 6376087579) (lf 3162371)) (node (lf 14295474325) (lf 69823350956079) (lf 1859683) (lf 3187075)) (node (lf 6375612447) (lf 98530627489893313900199942) (lf 128108474212521) (lf 100066832859176)) (node (lf 1368103) (lf 53331750363153) (lf 1007667) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 16913129596) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 46734814781461) (lf 8523849851)) (node (lf 927837191354318982) (lf 3959873587) (lf 121510733455517) (lf 3326223)) (node (lf 118209782145171) (lf 1581121) (lf 125909316706469) (lf 14227767303)) (node (lf 10625756967207516225552) (lf 7969930299079227113608) (lf 893035) (lf 13893025846))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 1761367) (lf 2072701)) (node (lf 14027202705) (lf 12752183462) (lf 53332690001951) (lf 3350935)) (node (lf 84122774184073) (lf 1614019) (lf 1071984270166999238) (lf 102264782405656)) (node (lf 2617548835) (lf 1794255) (lf 130307833233612) (lf 123157785346106))) (node (node (lf 22541666230281) (lf 4228243499) (lf 119311441666201) (lf 1153061709118554334)) (node (lf 86321931657363) (lf 1581213) (lf 53332690051105) (lf 3342673)) (node (lf 102815008776339) (lf 125907840344261) (lf 860261) (lf 1278019)) (node (lf 6778331173) (lf 13758931085) (lf 7449976881) (lf 139650862661696))) (node (node (lf 7379382255801213173892) (lf 401455) (lf 14698569883) (lf 3252619)) (node (lf 47830433718291) (lf 69823216705567) (lf 7181492323) (lf 1277959)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 1925227) (lf 13087604776)) (node (lf 30239724216359) (lf 123709085556937) (lf 549504032302579762) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277372964) (lf 50583239688212) (lf 8523833451)) (node (lf 2214731785) (lf 3959840787) (lf 139103322218701) (lf 3211543)) (node (lf 7896026205551489900678) (lf 35738289045536) (lf 1062977070778040484) (lf 15033171975)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 8389501029) (lf 125356540198966))) (node (node (node (lf 73735) (lf 138553901154406) (lf 73735) (lf 73735)) (lf 10994736881380318601250) (lf 531472590289027094) (lf 8389492828)) (node (lf 1812127763) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3293509)) (node (lf 119307280507017) (lf 1613893) (lf 1071983720075411622) (lf 109961363914776)) (node (lf 3615787041520735256611) (lf 1925339) (lf 8523735143) (lf 139650460008506))) (node (node (lf 79790579942186610048679940) (lf 11879702699) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 14295408787) (lf 1564735) (lf 53332622835744) (lf 3211615)) (node (lf 10805813403) (lf 125907571875973) (lf 7047258153) (lf 1695900)) (node (lf 11342749859) (lf 778319) (lf 60480119504944) (lf 14227767363))) (node (node (lf 385041) (lf 4362477609) (lf 53332555817045) (lf 3326211)) (node (lf 47832446984211) (lf 96114251522628260181950494) (lf 15369789603) (lf 12214255623)) (node (lf 12819095707) (lf 44535120453641) (lf 4501501009324950700074) (lf 117659019165736)) (node (lf 88858040197222780681601030) (lf 5839167571) (lf 16779067602) (lf 123158724870216)))) (node (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (lf 97318121824421) (lf 121510599237829) (lf 8255135803)) (node (lf 5436088337) (lf 34638307581975) (lf 121510330736797) (lf 3178785)) (node (lf 13745439023113) (lf 141300197744817) (lf 1892455) (lf 15436144742)) (node (lf 123705863938193) (lf 745551) (lf 1024109) (lf 105565599039546))) (node (node (lf 1122439) (lf 26391097933836) (lf 972895731106496662) (lf 69826438225983)) (node (lf 14161191059) (lf 549471593488007194) (lf 140202833862871) (lf 3162443)) (node (lf 7969714099905612644488) (lf 46734143692805) (lf 57731273498697) (lf 125354526933016)) (node (lf 11476983971) (lf 6241787981) (lf 69826438291503) (lf 12885549120))) (node (node (lf 110510650499205) (lf 12819226795) (lf 6376104027) (lf 141304224555201)) (node (lf 10268876933) (lf 69823350956091) (lf 9445746397716005191888) (lf 3285391)) (node (lf 8117288054694580748428) (lf 8412634141899923931268) (lf 7047028777) (lf 15302099044)) (node (lf 15369314469) (lf 1958095) (lf 974931) (lf 15033172035))) (node (node (lf 647215) (lf 532529) (lf 68725987057749) (lf 3326217)) (node (lf 84023517546408279781031942) (lf 140200686117039) (lf 8634112179769926238370) (lf 12885426183)) (node (lf 1318945) (lf 468418346611163144) (lf 15906726059) (lf 138549740404776)) (node (lf 127004935774371) (lf 5839151123) (lf 974903) (lf 139651399532616))))) (node (node (node (node (node (lf 1335429) (lf 15301640271) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 14430134419) (lf 7986798647)) (node (lf 1302663) (lf 4362477585) (lf 12839492372788973043788) (lf 3244303)) (node (lf 118208171548823) (lf 140200551833775) (lf 486445941139210276) (lf 13422878792)) (node (lf 53330676293657) (lf 128107668906181) (lf 1941613) (lf 13087719478))) (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 972894631594852500) (lf 17114816731)) (node (lf 14026940553) (lf 531458844581478422) (lf 53332690034775) (lf 3326247)) (node (lf 17593863946248) (lf 581699) (lf 4353927054535982596134) (lf 10470227992)) (node (lf 8265006124671624773776) (lf 1679555) (lf 8389501005) (lf 13893058618))) (node (node (lf 22541666164741) (lf 3288719399) (lf 119311441764505) (lf 572022031244836926)) (node (lf 46730922074117) (lf 1532061) (lf 9371954918371161129118) (lf 3342667)) (node (lf 50031738707987) (lf 97926681079912863791333380) (lf 7047274569) (lf 12215091254)) (node (lf 55528088969251) (lf 14027432133) (lf 1076488969238724782) (lf 125357211287616))) (node (node (lf 110512261177481) (lf 1450033) (lf 14967087323) (lf 3187075)) (node (lf 14295408773) (lf 69823350956063) (lf 6913040483) (lf 3219847)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 128108541542600) (lf 102265856147496)) (node (lf 25841275035683) (lf 5436416017) (lf 811091) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 17046683727) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 50583239802948) (lf 8389615723)) (node (lf 1187857) (lf 3691405347) (lf 123709890928845) (lf 3178773)) (node (lf 118209782210711) (lf 35738356162593) (lf 130307766132933) (lf 14228185172)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 68726792478821) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 52232641372183) (lf 68727664902236)) (node (lf 7674638256168252833928) (lf 12752183446) (lf 69825498701855) (lf 3178821)) (node (lf 119307280507029) (lf 1630403) (lf 1071984270166999206) (lf 105563317338136)) (node (lf 2885984291) (lf 1925327) (lf 138554371817676) (lf 125356808634426))) (node (node (lf 40133852274697) (lf 4228243495) (lf 123709622493385) (lf 1153061709118554302)) (node (lf 10268876947) (lf 2072769) (lf 53332555735073) (lf 3178845)) (node (lf 981871590655615122) (lf 112713432342661) (lf 7047258185) (lf 1597596)) (node (lf 55528088969221) (lf 15906611405) (lf 60480388137040) (lf 13422362691))) (node (node (lf 7379454313395251101828) (lf 35737416622121) (lf 16846119067) (lf 3260675)) (node (lf 30238650343447) (lf 69823216672815) (lf 6913024035) (lf 1278087)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 7449976939) (lf 109962437656616)) (node (lf 56628003282983) (lf 114912724066449) (lf 2056419) (lf 13422420040)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 121510599237843) (lf 8523833435)) (node (lf 3288473609) (lf 1351829) (lf 123709890863261) (lf 3277079)) (node (lf 7896026205551422750854) (lf 4362469408) (lf 1044961022799544484) (lf 15033491552)) (node (lf 88521223381137) (lf 647245) (lf 7315693645) (lf 126456051843126))) (node (node (node (lf 188423) (lf 139653412798566) (lf 188423) (lf 188423)) (lf 102266259726498) (lf 531476438915268630) (lf 17249050861)) (node (lf 3422740499) (lf 1531963) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 88520954912905) (lf 46734412161093) (lf 1908841) (lf 10201194520)) (node (lf 11208532131) (lf 1053962173398220994) (lf 7449927727) (lf 12885450816))) (node (node (lf 79791760533807327459983364) (lf 11879702695) (lf 1008925627905638600) (lf 141304359002337)) (node (lf 86321931657349) (lf 35738356244535) (lf 53332488618016) (lf 3277151)) (node (lf 10537361549) (lf 125908377247941) (lf 860233) (lf 14228357204)) (node (lf 125905424130211) (lf 909391) (lf 59380607877168) (lf 14228676692))) (node (node (lf 647185) (lf 3288670225) (lf 68725987057755) (lf 3350935)) (node (lf 47832447049751) (lf 106115691372719) (lf 15772475619) (lf 12214919222)) (node (lf 14966579355) (lf 44535120437257) (lf 16040960235) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 6107603027) (lf 1040503) (lf 125357748158536)))) (node (node (node (node (lf 2483200005) (lf 125358687682646) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 119311307415701) (lf 17114833147)) (node (lf 5436219409) (lf 279253416822489110) (lf 139103053717661) (lf 3277089)) (node (lf 18143619768329) (lf 17248559281) (lf 61029808365639) (lf 16912449543)) (node (lf 106113677861009) (lf 876623) (lf 893005) (lf 12482797626))) (node (node (lf 1237127) (lf 59376849469476) (lf 999917878962077846) (lf 572024230805094494)) (node (lf 10403111059) (lf 12819325099) (lf 123710025162911) (lf 3195211)) (node (lf 972865490711134356) (lf 55530236715013) (lf 57731273498665) (lf 126454038577176)) (node (lf 15235080355) (lf 7315529805) (lf 110621361574202983892762670) (lf 13893107776))) (node (node (lf 92919001325701) (lf 16040452267) (lf 6241869907) (lf 141304291885280)) (node (lf 117108257235077) (lf 35738356211759) (lf 9445746397716005191840) (lf 3309935)) (node (lf 2214846491) (lf 8412670172895966150788) (lf 128108608659657) (lf 15436316774)) (node (lf 125905424130181) (lf 1712209) (lf 974899) (lf 15033983072))) (node (node (lf 9961593105864873607174) (lf 401425) (lf 68725987057741) (lf 3178765)) (node (lf 87421443301523) (lf 140200686117023) (lf 1876069) (lf 12886007872)) (node (lf 35736342749209) (lf 468418346611146760) (lf 16040943843) (lf 139649252048936)) (node (lf 100617059377319) (lf 14430150867) (lf 8523800679) (lf 14227767375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ba41dc27d0621 0x108a41ec54d0a82 0x17ac151483f86a2 0x12b417088418866) (w 0x16dc293484381ee 0x17a4150484583e6 0x52423c1f10a4e 0x64404643b38766)) (q (w 0x184c3184849833a 0x19ac37186c09097 0x19aa426c0030746 0x1a12335c0030cda) (w 0xc03f86690dce 0x213e0c383128cdb 0x1a32428c3350825 0xa9233bc07f0cee))) (q (q (w 0x1a3630385270bd2 0x214e06884030849 0x10e242ac5870c61 0x7c4293485787fe) (w 0x13dc13285c890b3 0x80c15685310a66 0x217625584d290b7 0x44a42fc3ff0879)) (q (w 0x218615682b102f2 0xe8c34286e70d7d 0x774115486380fe 0x38421548658aca) (w 0x1e8437d801490cf 0x21a620180c08f43 0x200638788010119 0x1aa23ebc7d70029)))) (q (q (q (w 0x1b9c34c46a98dce 0x21ae1fa84128d33 0xe4c1c883c706bd 0x21b6200842486bf) (w 0xaaa437c2890119 0x5bc046487185ee 0x21c212cc25902df 0xcbc1c8487183fe)) (q (w 0x21d600a8873865a 0x21de273853b0a09 0xac243cc1fb044d 0xd4428b487b83f6) (w 0x21fe309863290fb 0x18c2440c403084d 0x221630688838b46 0x18ea443c3690879))) (q (q (w 0x80c11548898c3e 0xf2c1e4863a9117 0x223e18482ae911b 0x232448c1d70455) (w 0xbfc046489383fe 0x17cc21242fd85fa 0x22562d1863485ff 0x225e0ff83010555)) (q (w 0x190a44cc305055d 0xffc212489b8956 0x194244ec0db093e 0x228632b889f897a) (w 0xe8a451c1dd0531 0xd4428946bf8d7e 0x180c17582a2914b 0x177c2f28642914f))))) (q (q (q (q (w 0x191c2ec86449153 0x191e1fa84328c8b 0x5de0bb846b098d 0xdaa455c60d0c61) (w 0x175a456c36f0ac6 0x140a457c28707d2 0x42444348b189ce 0x199c35e83a29167)) (q (w 0x1af437286ae916b 0x37c21346bd868e 0x22e61718310916f 0x145a45dc1050119) (w 0x145a45ec1df06b2 0x22fe27883510abe 0x8aa460c4010851 0x1b7435548c383be))) (q (q (w 0x1fc17a88c58d12 0x62c02983ea918f 0x1a0c333869d0d92 0x85410d824f00fe) (w 0xa2c1904667813a 0x122c46048c9833e 0x14fc0f882149183 0x140c2f086309197)) (q (w 0x233e20d835a919b 0x234601b80390549 0xa82469c59d1095 0x14c246ac60703e2) (w 0x235e27883690abe 0xdf246cc1090561 0xd6a46dc55b07c6 0x145428b83cb0052)))) (q (q (q (w 0xa645e81df0456 0x145a46ec5e10a05 0x14c09248df86aa 0x238e0b9815291c3) (w 0x19c61d186710d85 0x72c10d46c38da6 0x239e0fd82ac91cb 0x1452098c131044d)) (q (w 0x42415748e98ac2 0x23b62fc883691d7 0xc5a477c2d50559 0xcec20a48f184fa) (w 0x23d619d886a91e7 0x23de28285e70825 0x23e627385990a05 0x86a471c0bf11c5))) (q (q (w 0x153c28348fb808a 0x133409148fd8676 0x2406084843c91ff 0xe8a481c4e70a01) (w 0x5d40a846c18d82 0x241e1698762920b 0xb5c41d49098c3e 0x243608682b09217)) (q (w 0x235614682d711a9 0x86a487c275062d 0xb5c188491184ea 0x23e629d88f89227) (w 0x8e248ac2030559 0x1a1403f425584aa 0x245e1b185288d0b 0x246607986090545)))))) (q (q (q (q (q (w 0x146248dc1fb10c1 0x240a48ec3350b0e 0x3ac33649038676 0x178c208491f81de) (w 0x248e23e84109243 0x2496155821f0531 0x5ba493c6131105 0x5be15882af04c2)) (q (w 0x10aa494c3e506f9 0xe8a495c493089e 0x101426346c78d8e 0x1aca496c43d087e) (w 0x199400146b38dc6 0x183432146658dca 0xfec2538430925f 0x3a4252843a9263))) (q (q (w 0x1bee37d808c9267 0x230a49ac60d0c65 0xf8c2eb48c380c2 0x24e61fa8434926f) (w 0x18cc49dc5e3081d 0xc1c184808c927b 0xab410185c6927f 0x194c32883dd0b02)) (q (w 0x21be145886e8b03 0x25063b785490ff1 0x25042ae85470ef5 0xbe417b808c9283) (w 0xbe62fb88ec85ef 0x224a476c1010275 0x224e15782ad020a 0x14124a1c1030875)))) (q (q (q (w 0x103a206c5e7081a 0x12ac3d5494587ea 0x1e424a3c7ad0f6a 0x1a224a4c5fb0bfa) (w 0x231403f46898dba 0x1af635e83a2918b 0x193a4a5c369087d 0x1b9434e494d8b82)) (q (w 0xdcc218469d8d06 0x1a7403f494f89a2 0x1036206840e8d3b 0x5124a8c60d0c5d) (w 0x1e9c37d495380d2 0x2556084843e8df7 0xaba4abc1ff0559 0xcd4207410f821e))) (q (q (w 0x256e27a81c092b3 0x85a12cc0a904b1 0xcec1bd495d83e2 0x19a6334800292bf) (w 0x1952179c8c505e5 0x1a2403f48c58c52 0xfd407984328d13 0x258e1b4852c92c3)) (q (w 0x5da4b2c9210c65 0xcbc1b6417787b6 0xdae197836a86db 0x13121b7c32f06dd) (w 0xccc27e44c587b6 0x17261ee85c889fb 0x131a1aec32d06b9 0x10410744c787b6))))) (q (q (q (q (w 0x82e020820a841f 0x8322e3c3dd0b8d 0xfc08a420d8082 0x44601f8110822b) (w 0x44a08bc03f022d 0xf40364113807e 0x1ae01e806a80db 0xd6a037c03d00dd)) (q (w 0xc14462435b865a 0x3ee01b80fa918b 0xfaa07ec03701f9 0xec1b243eb87a2) (w 0xd9e01d836686cb 0x15a02ac03500a9 0xd402c4057806a 0xd16192834480b3))) (q (q (w 0x12da1a4c3250691 0xf5425a44b787aa 0x12e61ea84b8896b 0xd1a2dfc3d70b7d) (w 0xe40fb4347864a 0x3e601b80f883ef 0x7e20fac03903e9 0x1a443241f98072)) (q (w 0x229e14688a690cb 0x22c2456c32f1159 0xcb446748b18a76 0x21163038844919f) (w 0x210a1afc87306bd 0x2401448438c12 0x21ce01b891e8053 0xa333c3d10ccd)))) (q (q (q (w 0x19bc00146758cea 0xe33980028cdf 0x1fa339c68700fd 0x1a2c03f46838d06) (w 0xe8e36283a280ff 0x1a42341c6e50d05 0x1b9c35846878dce 0x19a637386688d17)) (q (w 0x1ae2348c6e70d7d 0x1b8c35146b18dc6 0x19be36e866e8d47 0xa35ac6d90d69) (w 0x1b6403f40038db2 0xe8e36c83a280ff 0x1a0233ec6ad0cf9 0x1ab434d46818d5a))) (q (q (w 0x1a8635686a08d37 0x19d2353c6ad0d4d 0xccc00a46758d5a 0xcb619680148667) (w 0x521d3c3a70029 0xc8c00a43318662 0xcbe19780148647 0x521d8c3b10029)) (q (w 0x1f4400a46ad8fa6 0x1afe3b680148d73 0x52362c7ed0029 0x1d3c00a46d98fc6) (w 0x1b8e3f280148dbb 0x52372c7db0029 0x1e1c00a46e78f72 0x1cce39980148e9f))))))) (q (q (q (q (q (q (w 0x523b6c7e90029 0x441db40158fbe 0x2600483b68023 0xeda009c013076d) (w 0xc9c1b243b78e06 0xd9e193836686cb 0xd9a1b2c3d306c9 0xf641b6436787a6)) (q (w 0xdae1ec836a86db 0xc8a1b7c3d906dd 0x10c19743238e02 0x1ab638486ac865f) (w 0x22b21dbc70b076d 0xbc46743d987b2 0x1ae638386b88e07 0x1b1235fc6f30d7d))) (q (q (w 0x1c6c36c46c58e4a 0x1b7637786dc8db3 0x1b92371c71d0dc5 0x1c3c3eb46e58e26) (w 0x1b9e37f86e68ddf 0x1cca379c6f70e9d 0x1c843b647078dd6 0x5638b80148e17)) (q (w 0x199a387c60912c1 0xcb4214466782c6 0x3fc0a680c08e2f 0x13ac2f640ff8806) (w 0xf3c1e58428829b 0x1cce27985f48e3b 0x4ec44b80630119 0x1d3e068810101fe)))) (q (q (q (w 0x1db62e084f70b09 0x1e1e139858b10c5 0x45a3dcc5f10849 0x14b23e8c173017e) (w 0x16642eb47d38b82 0x14541e5835a8faf 0x9f42eb47db8a2e 0x7a40e282168fbf)) (q (w 0x1f9613c85d68fc7 0x1fa60f681e910e5 0x1b723f6c05311b5 0x1e8244bc0130022) (w 0xa82456c0130022 0x9d418848cf8fd2 0x247e2c385d691b7 0x14b24b0c3e110c5))) (q (q (w 0x17bc32649678be6 0x10f4324896692d3 0x166447e4649887e 0x4400486e692cf) (w 0xfe4208496b8026 0x25be142821a92db 0x6d611884ef0369 0x8c6029855b0435)) (q (w 0x25c602681850251 0x17d2456c0091159 0x139c29441bb8376 0x19cc358836692e7) (w 0x17fc2da864092eb 0x226e300889a92ef 0x14b419a836106f1 0x17542c385b10a26))))) (q (q (q (q (w 0x1b1a4bcc4f10bae 0x1e424bdc47508f6 0x18644bb497d9136 0x260630c889a92ff) (w 0x1d6a106c2610419 0x2ec0894983830e 0x261615682b102f2 0x140a4c3c5770b8d)) (q (w 0xb7444d4989839a 0xd4092498b8c32 0x2444b498d806e 0x25ae3df896a912f) (w 0x263e0f280e90569 0x26461a6855f0a25 0x1042176c2ed0c85 0x140a4c9c3f708ea))) (q (q (w 0x18fa2c4c58909d2 0x25fa4cac5b50bfe 0xd04348497f85ba 0x86a4cbc5890a0e) (w 0x12bc1764999838a 0xcac2f642ed8c32 0xf5431f499b8652 0x1a740c6499d87ae)) (q (w 0x58c0b28642831b 0x104c1e08346933f 0x1abc33483f90822 0x10424d0c6830d0a) (w 0xc424d1c3f708ba 0xc4a4d2c26f05b2 0x104a4d3c17f05b6 0x12124d4c329064a)))) (q (q (q (w 0xfd443584110782 0x1a2436786d7096a 0x1212435c9a30d06 0x104a4d5c6710da6) (w 0x13424d6c4110782 0x86223dc3e108f6 0x8c10d49af84f2 0x73410a49b1808e)) (q (w 0x26d62cc85d09367 0x233a4dbc187121d 0xfd41fc80fd05ae 0xf5426a48cf8bd6) (w 0x5341a349b987a2 0x22d433a86af0526 0x7342c4414d8d8e 0x26ee1418314916b))) (q (q (w 0x26f619883330be9 0x17442ea823b0ccd 0xe8423185bf057a 0x1fc36786df090a) (w 0x199e14182d90d06 0xc42367c6df0b7d 0x10444d6890f0cce 0x177c2ec85dd0bf2)) (q (w 0x17762ac898d0506 0x121436989a50d11 0xd1c1f587d6890b 0x1742333c6c90d5e) (w 0x17b415e85210476 0x6b433481f9052a 0x199c02982310432 0x1a0c03f86850d4a)))))) (q (q (q (q (q (w 0xa0c4d882d705b2 0x121430e846311b6 0x26fe4d484110826 0x199c34b88cf11c1) (w 0x26c44c686830d12 0x10544d282830ab2 0x26a44df83f7090a 0x12162ee8559131a)) (q (w 0x19a40d781b10429 0x3f415e8125008e 0x1a2434c86970292 0x263416b82d90d0a) (w 0xef41dd841481fb 0x3f418841af8bae 0x17ac2f183f507f2 0x26a42428399135a))) (q (q (w 0x26ea07ec5590506 0x175220ac2db02fe 0x105407e83d107ae 0x4a207ec5590506) (w 0x12a426944858306 0x199e169874a8bbb 0x233e4db8699859e 0x263601b8035024d)) (q (w 0x266e4cd828d0f09 0xb4c3ad86570ec5 0x26fe16e88da9363 0x48418a49c18d32) (w 0x27044d849c38436 0xb4c39348cf919e 0x34c0718706938b 0x85400c8218938f)))) (q (q (q (w 0x10444d689aa8033 0xb3c39749a39346 0x233e46789c49357 0x8c2242c04d0909) (w 0xb4c3a449c58386 0x272e0b381229393 0x1a120e3c1c70a05 0x27224e6c2f105de)) (q (w 0x260c18b48cf919e 0x273e16984c90d32 0x273c34c848501f9 0x3a415740fd84f2) (w 0x19a24e7c433090b 0x484342821b038a 0x10544d283170306 0x9e4376874d0ea6))) (q (q (w 0x31c2ac82d30d32 0x3f64e080fd018a 0x27224e0c5fb0c8d 0xb5432740fd81fa) (w 0x16c4167872f11b6 0x18ec2c382790ba2 0x27463a189090ab2 0x274416789bf0e5d)) (q (w 0x3f646780fd0e5a 0x3f4467c2d30ead 0x24008870a81fb 0x19aa4e8c80d0026) (w 0x14840f585ed052a 0x19cc36f85bf0bf2 0x2e2290c25100fe 0x19ac08f8295028e))))) (q (q (q (q (w 0xb640f383151386 0xfac36586c90d06 0x11c02685210baa 0xa0c11882150436) (w 0x2e630e83a10732 0x1a4208fc2fb055d 0x51e2c489970b2e 0x149a0f3c2e90545)) (q (w 0x17e429242e983de 0x22c42c485be8743 0x9e42cc81cd0ba2 0x9040e580708a43) (w 0xe6c2c68233047e 0x167c0d7439b84f2 0x23844c78218835f 0x104c0e5834700a6))) (q (q (w 0x6bc36383f70172 0x19dc46d82d5136e 0x1fc36f85210d5e 0x1a0c33f839b137e) (w 0xc5c0c189a5082a 0x266433540b984f2 0x2e406280c70242 0x60c16b86730f32)) (q (w 0xa0c4d283170622 0x2e640587e70e3e 0x1f2c090c2cd0ec1 0x1f2a05cc0b9035f) (w 0x1ecc05c8121134e 0x156407e87411032 0x3f627a85188173 0xa8a090c1830ce5)))) (q (q (q (w 0x8521cdc2a10fd2 0x239220ac1c503d2 0xa1c18b4047808e 0x165e16987448a43) (w 0x10142fa459f8efa 0x23860c388f08cff 0x218a05cc0b90b3d 0x1f8640387e10e32)) (q (w 0x18c2428c0c310a1 0x13ac0e348e58b3a 0xf441eb85ce838f 0xca4192840e89d7) (w 0xf441ea84d0931f 0x12042cd862e932f 0x1b0e3618482934f 0xc5a4e1c05306f5))) (q (q (w 0x275614089d38306 0x275e1a181cf11ed 0x276613782e50621 0x8624edc2910bd9) (w 0x1d34431429d853a 0xe8440449dd8dda 0xf5c1e984e509e2 0x20262f385288743)) (q (w 0x79e14680ef03cd 0x8520afc15f0575 0x17b24efc2510496 0x1bba4f0c29507f2) (w 0xc4a4f1c0e301a6 0x134a0afc2db02be 0x1e8a4f2c16102d2 0x1d224f3c7af11ae)))))))) (q (q (q (q (q (q (q (w 0x11f431949e9859a 0x434203888693d7 0x52434d86c693db 0x52615c82bb0ae2) (w 0x262234dc2630415 0x12ac31f49ef8b46 0x16c429249f18c02 0x27d62e1864e93e7)) (q (w 0x19ea4fbc0f3054d 0x19a24fcc3450d16 0x232a4fdc28f0522 0x19b2465c1cd04f2) (w 0x2132076c0f101da 0x22ea078c3fb07fa 0xbdc15682af0412 0x27f62f286409177))) (q (q (w 0x134a088c16d0221 0x23ba4ffc1231266 0x172c1bc4a0183ca 0x281630c87b29407) (w 0x281e33486b706c9 0x282613082630c9d 0xb84505c1810625 0xb04162814e941b)) (q (w 0xb062788530829f 0xeca162c9f30c99 0x7543d049f383b6 0x61c18a4a0f83b6) (w 0xf8c2ad85d49423 0x28561b185249427 0x3cc48c85eb0865 0x25861f48960942f)))) (q (q (q (w 0x17d21a9c353116d 0x179c29248b789ee 0x286e074843e9433 0x108a50ec61710c5) (w 0xfd42184a1f87fe 0x287630a8a1c9443 0x288e15682d50c89 0x10fc496817b021d)) (q (w 0x25dc2f08524925b 0x14542d5835a944b 0x1402513c4f50a2e 0xa62514c38d066a) (w 0x192c1574a2b81c2 0x3e2325c109087e 0xb944bb4a2d8166 0x28c60f2852a945f))) (q (q (w 0x218c519c60f0c61 0x28ca51ac2730f0e 0x1784280458b8b16 0xb1625282c49467) (w 0x218a51bc0e90561 0xc5a51cc4ad094e 0x218a140c2810312 0x283416f8a3b8312)) (q (w 0x18ca51ec311062e 0x18443194a3f899a 0xa740934a4188ee 0x3140638668853b) (w 0x3cc1b189389487 0x17ac21a4a458c0e 0x61c23e84d2948f 0x19261b486489493))))) (q (q (q (q (w 0x7a60f681e90cd9 0x19b623b847f0d21 0x1e1a525c6d5096d 0x18cc31a86110b36) (w 0x11dc23f8a348f0f 0x13523c3c2e10f0e 0x18c2526c099012a 0x2642eb4a339466)) (q (w 0x1a6c4b14097812e 0x279a527c4f111ae 0x1d9a4f3c5570a9a 0x279e2ac89e70406) (w 0x29460a2816d0281 0xd12529c1050285 0x253a357c6650d5e 0x4141594a55894e))) (q (q (w 0xa2417b808d0567 0x17a42814a578516 0x183c2c7863094b3 0x2486490862e8b1f) (w 0x27aa33fc6270cfd 0x190a52dc9230bc6 0x18fa52ec5f705c6 0x180425585250bc2)) (q (w 0x1d5444b4a5f86c6 0x75c1978530912f 0x8aa530c4f103be 0x50a052c229014a) (w 0xac2012c13f004a 0x5cc0894229840e 0x139c29c852682e7 0x1a14257864294c7)))) (q (q (q (w 0x8b24e6c603139a 0xcb2532c03d0082 0x299e212842301aa 0x298a534c3690721) (w 0x288a535c5b50c02 0x12ac53585b503ca 0x29be13e87c294db 0x1b12538c2d30e8d)) (q (w 0x27c2539c1d503b6 0x183431784d10b96 0xbda53ac47d0956 0x2994156822d00ce) (w 0x2fe05f817280cf 0xac20b9c59d1155 0x202421a4a658406 0x29de2f984289013))) (q (q (w 0x29e630285e10a51 0xab253dc1c30531 0xac253ec1ff060e 0xd7253fc03f0082) (w 0x2a0621384250792 0xcc2541c4730c69 0xa64542c1d503b6 0x8cc2ba4a878806)) (q (w 0x3a449c42338b66 0x2a26306863e8aeb 0x1102545c02f06b5 0x5e41564a8d82f6) (w 0x178c21841798562 0x2132547c4ab1136 0x245a19cc339067e 0x135a19fc53d09ce)))))) (q (q (q (q (q (w 0x11021f2c3e50312 0x246a48bc407021a 0x14f44b9491b801e 0x150c2da8a5e92e7) (w 0x7fc18082ac9523 0x294036822a8603 0xbdc087808c80db 0x43e021836a814b)) (q (w 0xb021b5ca7f10c1 0x159428942c18ac2 0x80c2b1806690c3 0x230e2b288c280cf) (w 0x19c14582890149 0xa2e10182c080cf 0x174a160ca190869 0xb0250cc09d0136))) (q (q (w 0x207a549c54306c6 0x1aa54ac7f71522 0x294408b406b814e 0x2a5e0ed8298822f) (w 0xa0c10a4a9981ba 0xb640c486729537 0xdb254ec311062e 0x10c1b7436d8086)) (q (w 0xf6602183d886df 0x22b207fc0d101fd 0x13dc3e947a78f4e 0x1db6312876c8fa7) (w 0x278a456c0d9138d 0x13c44c849c781ca 0x240e29e89029323 0x293a0dac2930369)))) (q (q (q (w 0x3448d49e38abe 0x293e2b08a609237 0xa2459c44d1165 0x29fc0b740299186) (w 0x230e3a989dc82df 0x289a078c32901e1 0xc9435749dd800e 0xb0630282c08d5f)) (q (w 0x27da076c03701d9 0x181c42349f78c12 0x285e3048a16908f 0x21020f4c03903d1) (w 0xf5451c48418c12 0x25861e88960944f 0xce2300c601151d 0xfec52a4339864a))) (q (q (w 0x295630482a49473 0x21aa4d1c3d51345 0x26a44d0486b87aa 0x28d61438a349343) (w 0x24d20a6c3250299 0x189c3d34a6188fa 0x1d3a547c6290c4a 0x26a44d1474f8016)) (q (w 0x2a7e031813a9347 0x2312550c5f30a25 0x1a740c54aa3894a 0xecc1d8862a8d3b) (w 0x974185462b937a 0x2a960bc82ad0382 0x18ca553c47f0c69 0x101c4a14aa98c16))))) (q (q (q (q (w 0x61402681269287 0x25b6062896c830b 0x24a2063c0c713ad 0x1764318492980a2) (w 0x15442ad87f693af 0x25f64be87929557 0x190a556c60d1135 0x176c15044b18962)) (q (w 0x81c15645db8bd2 0xa9c2ef829e8bd3 0x5e4180808c853f 0x20bc54a8826854f) (w 0xa4407582a48603 0x9ac13d868481d7 0x2a3c32a45df8d22 0x218a54ac2d505ae))) (q (q (w 0x23144084aaf84f6 0xf74309860d0f4e 0xeb41d783db074a 0xc41c3835c875b) (w 0xebe21484250a22 0xc423d3c1890ced 0x7bc10c48c585aa 0x2ace08082b09563)) (q (w 0xf6c1d283dd1529 0xf6e0748436874b 0xcc20dec1bd0415 0x7640f0820b8806) (w 0x2a5614188b887bb 0x239255ac1e90549 0x184443143ad875a 0x2ae62cd8634956f)))) (q (q (q (w 0x20ea55dc3630861 0x23943068811074a 0x28d21d2c3ad0f1a 0xc440af863308c6) (w 0x167431743ad8576 0xb343aa478d88e6 0x17521d2c3a50f7e 0xb4c3aa47bf8132)) (q (w 0x225a1d2c3a5101a 0x1d5624f848b0936 0x1d8424e848d13a1 0xef426a480d9032) (w 0xd44215481189a6 0x2afe1aa832c957b 0x8b2560c5510a05 0x1b2053c0a7015a))) (q (q (w 0xa62788a4f0052 0x2b0e211802f0849 0xe52014c5610051 0x17602e834f07de) (w 0x186030834f14d1 0x2321a7c3a51091 0xe9442d408d874a 0x5be1d2816e872b)) (q (w 0xbf21f7c3a51125 0xe9449f42fd874a 0x9661d282589093 0x4a17bc3a505ed) (w 0xe943a74013874a 0x461d280108e9f 0x22ea004c3a50011 0xe94496485b874a))))))) (q (q (q (q (q (q (w 0x2961d280a49127 0x21ba45dc3a514ad 0xe94033486f874a 0xa9e1d282a680cf) (w 0x20821d2c6050f21 0xe92496c7970c12 0x25aa1d2c92d0c0e 0xb54155492d8936)) (q (w 0x1d5a4b5c1e5127f 0xaaa52bc8150932 0x10f2534c03f0082 0x1ae2562c03f0086) (w 0x81c1b54ac78026 0x2b2e27a85f49593 0x126e24d85ab1111 0xedc00880130659))) (q (q (w 0x2b3e1ac8357159b 0x232568c4070be9 0x1d544064ad383fe 0x15343fb480d8816) (w 0xf041bc47f78aae 0x2b5e27885f495ab 0x2082399c6250e65 0x146256cc5f90bf6)) (q (w 0x13dc29a4adb8b52 0xf642974add8b82 0x65c0a2452f8a6a 0x2b86032808c95bf) (w 0x23256fc06515bd 0xab41578209020a 0x512571ca7f1092 0x1294329405b80b6)))) (q (q (q (w 0x2242329c2d50b62 0x21241f7489183f6 0x189c5674ae594fe 0xe00186de95cf) (w 0xc42574c1970119 0x2bb616f8aeb84e6 0x51408380630119 0xd3428b4aef827e)) (q (w 0x7f40818abe95e3 0x1a446b86490722 0x19262b0844d06d2 0x232050c0a102b9) (w 0x25320c9c19f0326 0x80c45d494d8c4a 0x2afe082888e9177 0xcc4046805d0011))) (q (q (w 0x10410482070986 0x235c4a587d3080a 0xda445989ed0abe 0x11cc4ac405d8212) (w 0x189431380128987 0x256601785169167 0x26f202ec44d00b9 0x2b224f6c0d501ce)) (q (w 0x188445b4ac9801e 0x13e40ea8aa48c43 0x76c5404af38406 0x70c4884af58532) (w 0x3040bb891695ef 0x5ba0bbc407021a 0x35c3724af9832e 0x4cc57c40d7819a))))) (q (q (q (q (w 0x2bee530877295f3 0xc2c013808300dd 0x2bf606c82c70532 0x23ca57fc18109a5) (w 0x1eca206c33b081a 0x1d22479c8231316 0x1d82580c7591316 0xf4c4ba4b0394c2)) (q (w 0x2c162558a2092eb 0x1a42583c2e71415 0x2c26269881108ea 0x23be10188ef1135) (w 0x2c2e163817311e5 0x2c2a586c9bf0f55 0x2c2e158810905a6 0xb1c3da861313d5))) (q (q (w 0x236c3bf4b0f9036 0xab416a8b0b1623 0xb1c4df87ac9617 0x2c5641687771627) (w 0x2bf409d4b0b9616 0x4242268b17855e 0x2c2c1048af901b2 0x2c5e06c8b169633)) (q (w 0x221440f898b0f5d 0x18ac0f08b1b91e6 0xa641638b170202 0xb4c57c80d914fe) (w 0x2c6458582070412 0x2ab44f588128c57 0x3a44e04b1d8c1a 0x251c3d587a9163f)))) (q (q (q (w 0x2c7416a82dd055e 0x114c16982c711e6 0x2a6a315cb190c56 0x1ff42ae82990386) (w 0x2c642298b0e9633 0x364315877f1072 0x2c5458581e505a6 0x4ec1048afc8c57)) (q (w 0x42422682b1055e 0x2ab257ecaf901b2 0x1f02585c2ad05aa 0x2c3e16987cb14c2) (w 0x22143e34b158f8a 0x2c5c08086e703c2 0x81c58a84530532 0x2bf43e18b0b0412))) (q (q (w 0x18ac3e687c50f96 0x18ae06c82d315f2 0xabc16a88db0e89 0x2c0c3ab4afd8212) (w 0x2bf63158afc9617 0x2c563ba898b0ecd 0x2c2a58bc2c91601 0xb5446d4b2181c2)) (q (w 0x1dd2592c2af1647 0xb54592877d155a 0x18ac57e8b17055e 0x11dc2c588c2964f) (w 0x23c3b0893508fe 0xb541568209011a 0x29fc46d8b0713b2 0x2cae25589c09653)))))) (q (q (q (q (q (w 0x2c9c0828b290e89 0x1d8c57e862b162e 0x2bf6315875b0c56 0xb5416489810f39) (w 0x18ac3a54b27855e 0x994297462b95fa 0x2a5c1994afd8666 0x4bc14c4b2989f2)) (q (w 0x2cbe10182b1165b 0x172459781d513e5 0x4bc594852f04ca 0xac415681090202) (w 0x99653f862b0406 0x10da315c03d15c1 0x1d424f9c0370076 0x25434e4ae186c6))) (q (q (w 0x1a2434b80f89653 0x28ee51d890e965f 0x12ac2184b318b16 0x2cce19383290fb2) (w 0x836158820d055d 0x1d64592c1091649 0x10b458b4b3585a6 0x208a59ac2d3166a)) (q (w 0x2c9659a8a61164a 0x23cc59bc2c70ec1 0x2cd4592842d14c2 0xb4c2238756964b) (w 0x2c5a59ac2d30eb2 0x2cd42168b3985a6 0x2cee2668312966b 0x206416a8935125e)))) (q (q (q (w 0x2cf60848447055e 0x2c1c23f84771661 0x20843068a2f126a 0x208c38888030fb2) (w 0x9945928b35167a 0x11fc23b8a3a967b 0x1ffc54489350b76 0x218a51dc8171032)) (q (w 0x169c59fc4771252 0x24d431883630b16 0x1e943d887a30c1a 0x2d064c582c70f66) (w 0xd8c2dd847f167d 0x1d4c3a88a89126a 0x2d0425587610ebe 0x2c1c51d84531282))) (q (q (w 0x10b459989f313b2 0x2c9459a8b3d0956 0x165e2cb8a3b84ca 0x102c2cb8afb0ef9) (w 0xb1c3a245979476 0x1dd44c58afb8ece 0x165c3b98447164b 0x2c4c3ad45979476)) (q (w 0x165e2cb8a3b8eee 0x199c589ca610f95 0x2cf62cb87c5166b 0x10dc49483fd165d) (w 0x46417689298862 0xd8c37e87bd0536 0x152452f85bd0956 0x297e163874a8b7b))))) (q (q (q (q (w 0x1eec2de8b2f8f3a 0x1f0422384530f86 0x1f243e28769167a 0x1ed22cbc2650b2e) (w 0x1d8c41c82c710fe 0x20b4483883908fa 0x28fc4874b3d8b2e 0x7bc30982db1252)) (q (w 0x236c1638b190f6a 0x20b440787230232 0x1ff41b180e10a92 0x1d8c223882508a6) (w 0x2cf440d89071072 0x20dc3bf87cd0536 0x2322cbc2650b2e 0x17c0318331151a))) (q (q (w 0x5dc0fd82610276 0x29fc15782b115f2 0x16d432249298212 0x29a456982aa947f) (w 0x251e4bf894694d3 0x4ea546c18f15d1 0x1c5a0cbc063032e 0xd8c1bd47178662)) (q (w 0x18061b1860086f7 0x190c30c87a30f56 0x2ba60f282aa95a7 0x179c321896b0a51) (w 0x24a24b5c4310bc6 0x24bc3b0492981b2 0x2cf616487489633 0x2c6632186191632)))) (q (q (q (w 0x2cfe41a82c90f61 0xa6258cc2d51631 0x2a141988b4181ba 0x2c642528441122e) (w 0x29fc157836d1252 0x165c132844d10f6 0xb4c1638b1a9633 0x1fec30088229687)) (q (w 0x28744ca4601925e 0x2044047875913e6 0x3fc0be81a71372 0xb9c17286dd0e9e) (w 0x76c0ea82c90c02 0x38414c81dd1686 0x2c64599859708ae 0x1ebc0f2833e81ff))) (q (q (w 0xb7415587ab0f46 0x77407f8ad305aa 0x2c6422b80e10532 0x221459f40ff8b2e) (w 0xb96410882f1316 0xb9407f84ab0eb1 0x38414c81dd1686 0x2c642cb826508ae)) (q (w 0xb1c1648b0a81ff 0x24bc16a8a6885cb 0x65c09d88f3031e 0xb9458080d905a6) (w 0xb9e034845305cb 0x12ac4a382c70eb1 0xb9e2cb8b1905ce 0xb9c41084ab05c9))))))))) (q (q (q (q (q (q (q (q (w 0x2c6407f845300d2 0x1b7207fc59704ca 0x7540ed81dd1686 0x76c37242e58532) (w 0x180614c82e783aa 0xa640ea81db0ddd 0xb923a7c6011656 0x3fc0848101025e)) (q (w 0x24a43a540ff8b2e 0x9942cb844d06da 0x79449f864285cb 0x1f1c21889730bc6) (w 0xd8c070829903ba 0x20463e187bb08ae 0x63c53482d5147d 0x1d2c034813b032e))) (q (q (w 0x3643a5418f8956 0x12ac408818f1043 0x1f242cb82e50f86 0x1b9a0c7c0ff04ca) (w 0x4bc14c81d503b6 0x165c07f818f0202 0x26c135869c81ff 0x520c7c3130622)) (q (w 0x520bbc177152e 0x21ec0bb80cf01ba 0xb24460890482ef 0xcd441582ab05a6) (w 0x25cc43b888503ca 0x77400a882710d2 0xa640e181d503b6 0x207422b836301c2)))) (q (q (q (w 0x20a41b687f502ee 0x7540ed801482ef 0xb74258814c85cb 0x20ac16487ad0c32) (w 0x22141e185910686 0x209c05888b110ee 0xa640e181dd05ca 0xdc438a88051052)) (q (w 0x2074229881507ea 0x165c3e28177089a 0x520a6c0ff04ca 0x33c0bbc0dd10f6) (w 0x53607f8597029a 0x40409782e50531 0x3fe2cb80ff029a 0x70c0ee88f91065))) (q (q (w 0x3fc13288370532 0x29cc14c414d8b2e 0x53406c876284cb 0x27c26a40ff81fe) (w 0x218c0c48317029b 0x28bc5448b070b76 0x12ac49a847f08ee 0x5c409e44b18c1a)) (q (w 0x109c2338383098e 0xffc1b6843b084a 0x5ba2cbc10910be 0x20460a0813f0146) (w 0xb4c58088c18212 0x2c0a482c2c901fe 0x12c440c4929858e 0x1ffc38687d51026))))) (q (q (q (q (w 0x1f5646089290e1b 0x1ea2494ca6111e5 0x230449488131316 0x3fc48287d501fe) (w 0x50c0be83128fab 0x81416a83030c56 0xac4157820d06da 0x81628e81091126)) (q (w 0x81438680d91605 0x81616487d501fe 0xb4c3a289bf0e91 0x1c361698b008607) (w 0x2c2a102c2050605 0x8163ea820501b2 0x27cc3b087530961 0xb1c59987590956))) (q (q (w 0xc0e16480ff1182 0x1f56273853f13dd 0xc0e10280e10605 0x147407f85970e19) (w 0x1eca482c303040a 0x1e9437c879f0962 0x165c58a8b0d1316 0x81428e80ff120a)) (q (w 0x81610280e10606 0x2c2434a430394be 0x278409f80f902fa 0x27c428f80e90b76) (w 0x4641768b051382 0x1b9a07cc4ab0c32 0x7840ec83511102 0x109c1f989ce85db)))) (q (q (q (w 0x260443b82d5066a 0x70c3dd82ed0f8e 0x3e43e082990b7a 0x1e7446087c30956) (w 0x1ef407f829b0606 0x3e610287690f6e 0x3e607c82051041 0x3e4102ca3b0f89)) (q (w 0x11fc0c488c281f3 0x24d4487858b08ee 0x2c1c4ec82c70ec2 0xb743d442ed8592) (w 0x76438b4303963a 0xc42018b1b14fe 0xc0c2158299084a 0x23cc530893508e6))) (q (q (w 0xbb407f88c10e1a 0xfd44a7894485db 0xbb44608b248607 0x8a419742ed81fe) (w 0x1d7c58b81091126 0x33c06c80dd1642 0xbb617680f901fe 0xcba258c1670865)) (q (w 0x8a4067851f81ba 0x165e08488c11126 0x12ac21980e9164d 0x16f658983f50b77) (w 0x1884212848b1259 0x18841f985ba8c43 0x16ee2de87c101c2 0x1f0c2dd81730f95)))))) (q (q (q (q (q (w 0x3fc17687c90b2e 0x224a07cc20501f2 0xf6c4b542058212 0x404066814085db) (w 0x50c055816e87b7 0xe441aa88750202 0x1a42b288910726 0x10dc1b187f08157)) (q (w 0x16f601e81408b77 0x80c2b08a4f1115 0x10cc2f188ee8c43 0xd8c17648218956) (w 0x191c2dd42ed8a8e 0x1ae454886e28b77 0xf6c30046478dca 0x5021edc75901b2))) (q (q (w 0x70243ac0cf0202 0x239c27a8aa5057e 0x374323888183f6 0x20d2323c1dd0532) (w 0x11f4449c75f05a6 0x205c3fc83e309a2 0xc041ed84ab14da 0xdb410288750c8e)) (q (w 0x502180c0ff01f2 0xd8c49c80e902ee 0x20a440a87f5103a 0x3e443a82050602) (w 0x1d420bbc36d01fe 0x29d4449430181b2 0x21ec28f4647902e 0x147e08488c1040a)))) (q (q (q (w 0x79429385e11329 0x12ac41e85b51446 0x26d21edc3db0c8e 0x298c0f2822704ce) (w 0x20a417285410b6a 0xdbc05583db104e 0x3e443a8a7f0a3e 0x109a0bbc17701fe)) (q (w 0xfc0ea8a85065a 0x3840a082991532 0x51406c875887b7 0x2084173822704b2) (w 0xac407482ad10ea 0x23d228fc2030b2e 0x89c12c81450186 0x1fd440e82e5104e))) (q (q (w 0x165c1ed851f102a 0x80c15688750c42 0x7540ed832e85cb 0xb942b183951116) (w 0x21d41ed817714fe 0x1f6a0bbc0f901fe 0x22041588333044a 0xf40ee8299025a)) (q (w 0x1802112c06900be 0x17c372887b025a 0x21ec074874e85cb 0x12ac17686b90602) (w 0xa9c4c087b08603 0xb5418086e303f6 0x17c01e82e507de 0x257a172c06900c6))))) (q (q (q (q (w 0x2074413853b06c6 0xb9441488150fea 0xdb41028045044a 0x3fc07c817700d2) (w 0x4040b7813e840b 0x18c07f8205019e 0x2a02102c0f902ee 0xa640ea81dd0416)) (q (w 0x1a402f803d01c2 0x2345798afc8417 0xac40bc82a70202 0x8142cb820307de) (w 0xf402f80630416 0x3e607c80ff02ee 0x5de105887507b5 0x1ff20bcc1010d89))) (q (q (w 0xd8c102c3df071a 0x3a40be843509ae 0x2ada112c141028a 0x18cc2c581810b4e) (w 0x93c48782810c6a 0x11413a83110432 0xfd44a28335044a 0x20e4412836f08fa)) (q (w 0x1c8c06c82d31182 0x1524416880f0fd6 0x8963b1877f106e 0x135c1b083730409) (w 0x514074817d086a 0x2cc2102c3350282 0x9d41888219049e 0xc0c19b8a39095a)))) (q (q (q (w 0x203c3f587230aba 0x241c41c847d128a 0x169c30886bc85cb 0x18d4319858b0b46) (w 0x8440787eb05ca 0x20e4491847d128a 0x81402283f5120e 0x11f449189450186)) (q (w 0x20941fa89071072 0x3fc3bf82250b2e 0x81607c882d0f9a 0x89606c887504c9) (w 0x28b406486870d29 0x103c0b480b30042 0xd8c21a84310822 0x2bcc0bc426587ea))) (q (q (w 0x20dc10182a70562 0x18c03487fd04ca 0x209423e822500be 0x36416988c11072) (w 0x1d8c392829b0232 0x3e441680ff040a 0x1a12102c0f91036 0x26942c586330cda)) (q (w 0x9d414083170302 0xb1c41c87b50c26 0x203c3f5872305a6 0x1f343bf882d0ec6) (w 0x3fc102817701f2 0x3fe0f88a9a81f3 0x1e020bbc33b10ed 0xb8c16e8205858e))))))) (q (q (q (q (q (q (w 0x1e02132c8db044b 0x236c14dc2e305ba 0xb960f086f2854f 0xc060f081d90d7d) (w 0x1dcc53082d30ef9 0x1e62132c0f904ca 0x2c3a181c78f14c2 0x186452e433784ca)) (q (w 0xe56163879c86e7 0x14ca1f7c3430a09 0x53228fc5b103ca 0x2cd43e0414d8136) (w 0x1ddc54a87c48b2f 0x27604e869c8c03 0x14c429681b70d35 0x19b61e285068c8f))) (q (q (w 0x1e4a34dc341128a 0x1af607c86018c02 0x1a4c0644337866e 0x183452e46bf8cde) (w 0xb6016835c8de7 0x812172c1d905c9 0x2a5422387911316 0x1df425586f2840b)) (q (w 0x814379c7650eea 0xcdc22380f905a6 0x2ab41758394840b 0x1f0c16987cb072b) (w 0x111c07c82050f06 0x81607c8601066e 0xcde54a80f90e8d 0x180601b8039053d)))) (q (q (q (w 0xcda392c93b0c81 0x6043d34337840a 0x81419b87448e9f 0x29c2102c2050e96) (w 0x3e4181833781f2 0x1dce12882a08607 0x1e9e0ec81e10dc5 0x24bc3edca0514b9)) (q (w 0x6402b47f585c6 0x73e0e783ee8ff3 0xd7e1af80310721 0xfbe0c4827b0629) (w 0x9941818a950e89 0xc0e4fe82a084cb 0x286a132c2650b2d 0x1524295868d06c2))) (q (q (w 0xfe407d459783e2 0x11ec50e43f987ea 0x11ee32286430b72 0x205621284731269) (w 0xb8c49a8b3b14b9 0x22743a348218c1a 0x3e41328205152a 0x20a444e87449053)) (q (w 0x2052414c265040a 0xffc3cc883d81c2 0x99410280f9152a 0x20f43be48819052) (w 0x8141ff88291102 0x20f659c882984ca 0x191426a825112c1 0x185430b82a11086))))) (q (q (q (q (w 0x12ac1718a5d0bca 0x1d1c1128aac9103 0x1bcc54a87990f22 0x89607c8829107a) (w 0x1bce20183010531 0x1f2c06d83ff1029 0x20541ca87c2902b 0x99410286990f96)) (q (w 0x81607c82250f06 0x186445389330c85 0x894102874a84cb 0xf5432242058d7a) (w 0x18544bd422587ae 0x1e403989e5139a 0x19bc334869701f6 0x8439240798cea))) (q (q (w 0x1a1c34480c904a2 0x2cc07d86950d2e 0x94434440fb844a 0x178c1fc86410d2e) (w 0x3ee11280fb0822 0x103c208802100f1 0xa842f5828f0522 0x263c4f283ef01f6)) (q (w 0x1e617182250c02 0x1d2403c84cd06e5 0x2cf203cc2c90626 0x4641698079114e) (w 0x135a03cc42d05c6 0x62418a809f813e 0x210c0c4847a86e7 0x89430084ab1102)))) (q (q (q (w 0x12bc57f418985c6 0xa8407d82a2844b 0x624192894481f7 0x8941b980fa8313) (w 0x3ee17186010312 0xb2416980791601 0x1e64678699066e 0x153c2cc83e30fbd)) (q (w 0xa3426680fa8313 0x1d8416387b30fea 0x29843cc82e30626 0x294404640fb8232) (w 0x2c4a112c0d915be 0x3ee03c80f901f6 0x1e3c3e088211031 0x1e607c807901f6))) (q (q (w 0x3ee03c84471671 0xcde070820b0289 0xdce14c81dd15e9 0xf6a0b8c171098d) (w 0x5c41cac9430416 0xffc212848b066e 0x3ec386817181c2 0x3ee03c82050592)) (q (w 0x82c1ed840306e5 0x119c1ca420b81c2 0xcdc1e4815b0942 0x111c1ff8427084a) (w 0xa6c4be433781c2 0x1e643068747058e 0x1d8416387da8537 0xa6c41088230956)))))) (q (q (q (q (q (w 0x81407c80fb066e 0x26043e140fb80f2 0xa6a1b9c4470537 0x1e74175837302e2) (w 0x3ec07c87830592 0x2cba0b8c20500f2 0xcdc3e18aad05d6 0x3ec3c181710f96)) (q (w 0x1e610280f900f2 0xa6207dc4f315b5 0x16d45124171819e 0xb2448587ac840b) (w 0x3e403c87930f8a 0x92c4cf869c8537 0x190445c83130136 0xb8c38a88050232))) (q (q (w 0x3e43c9882b0c1a 0x1e603c829b0f8a 0x1b1204dc05103d1 0x109a0f4c0cf01ba) (w 0x92e1a888bf07ba 0x28f214dc079120d 0xcde506858b155e 0x169c51e837384d6)) (q (w 0x18cc31a860f0c22 0x20b440787eb0e46 0xa6c41c80f90f36 0x244a1cac0790f9a) (w 0x1c8c16387b506e6 0x11dc3b1880f0fd6 0x3e43cd839508fe 0x20b43e6829b1072)))) (q (q (q (w 0x177c51e407980f2 0xf0433640f9941a 0xdce33e86cc8537 0x1cb21cac24f0a4d) (w 0x20ec16e83c98592 0xf762aa88b487b7 0x1eca071c0e30e15 0x43421d43ef966e)) (q (w 0x38c3b043f9880e 0x11ee0c1868481c7 0x122e273853f1311 0x1b72180c1dd0601) (w 0x23e2250c74503b6 0x18f429544af839a 0xbb6176854706c6 0x2aea29fc4790c65))) (q (q (w 0xcac292454f87ea 0x75438545df864e 0x190e0e188f88c7b 0x17bc27c8a991379) (w 0x19d613e89b48cdb 0x30234ac0630289 0x862085c10b0296 0x12d234bc0350072)) (q (w 0x14c10c44b58db6 0x1c36058866a8d7b 0x1c56192832b0a01 0x34e3b080d301c5) (w 0x2b1a071c17f0241 0xfaa090c0110012 0x11ea392c05706e6 0x15e427e447b82fe))))) (q (q (q (q (w 0x12042d0862e8f1f 0x1f0601a8b288b43 0x5cc41d82dd07dd 0x1fd64fd82a28fb7) (w 0x17442ea83bf07d5 0x20862ac8218902b 0xd401c86f10506 0x20b64f387b09053)) (q (w 0x89a16ec2dd1391 0x96c0de483d80c6 0xb61e6802c837b 0x2a7a12dc2111281) (w 0x181419f43cd833e 0xd4e2298352867f 0x153a440c03b12e9 0x158c030454f8c0a))) (q (q (w 0x8ce30d823280c3 0x16ea30dc6051525 0x17fc10245bb8c0a 0x2761e8809c840b) (w 0x165a119c58d0465 0x7b418145978c0e 0x2742eb43038b72 0x224e0db82b08b73)) (q (w 0x26f244ec1cd0461 0x1f6a45cc0090026 0x27f448c48cf8592 0x18644cd48ef8c06) (w 0xb7441d48f38f3e 0x1b8216ec7db119e 0x76c31e46a78d4e 0x1b8650082148c7b)))) (q (q (q (w 0x3743edc1e10531 0x5261e28148919f 0x23d607380d50e0d 0x17e034805f1501) (w 0x16a47cc45d10c5 0x12c04d405b81be 0x2416018832c8137 0x3cc477851f053d)) (q (w 0x11741fd84308a3f 0x23be5618a6687f7 0x248e0798a471231 0x15162a185450edd) (w 0x1b1a494c19d02dd 0x1b0a496c5a70b26 0x11dc496492f878a 0x24ee14689189267))) (q (q (w 0x2b324a1c5b50ce9 0x108e56184230696 0x250a4a2c4ab142d 0x1438349438a72) (w 0x183440549478016 0x184429f494f933a 0x257e2408ab88a7f 0x263c30783c30ce1)) (q (w 0x14fc3198635127a 0x8fc00e807092d7 0x1c44431401d8482 0xb1c461423f8fb2) (w 0xb7c29f858b12be 0x906478818302fe 0x257c36386810039 0x231c126853f0b16)))))))) (q (q (q (q (q (q (q (w 0xb1c3a686ed0b3a 0x5fc15b82dd0482 0x76478830f0306 0x2882120c60b11c9) (w 0x16742e9424d8bf6 0x741eb83d104fa 0x9f44e98862803b 0x174e29f858b12be)) (q (w 0x25ce3cf87a50df2 0x743c082df05c2 0x198c328497591a6 0x744b9497b894a) (w 0x25f60b188f092e7 0x1742416c5411059 0x20b641689818b3a 0x12dc4c5c4851381))) (q (q (w 0x162c4af86910daa 0xb7441687ab0a7e 0x924264879f0f4a 0x744be897304a6) (w 0x29223d2c97505aa 0xc343d287ad12f6 0x234c00e862d05aa 0x203c39185d28f4b)) (q (w 0xb6416d82dd0fd6 0x7416e87a50f6a 0x174e4418778803b 0x243a00ec2410039) (w 0x200c11f424182fa 0x59c0b589c0847f 0x1e960b189ca8ef3 0x20b630f86290f65)))) (q (q (q (w 0xb5444f8657166d 0x208a44fc01d105a 0x227e00e889f0592 0x227c00e88e11055) (w 0x23843d6489f8592 0x227c3d987ab1142 0x20b600e882d05aa 0x434069863d0531)) (q (w 0x2662069c2af11ce 0x25b440a866900a6 0x2e42ac8473008e 0x1a0c36480d30efa) (w 0x23c40c1830f08f6 0x20ac25e86550b62 0x1c7c16a840b0232 0x208c3cc87e71016))) (q (q (w 0xb6415b88e1003a 0x1b2641682d705b6 0x125e3b084971055 0x1df448781870172) (w 0x189c31289d101a6 0x46441187990d92 0xadc00e82d50816 0x6d205cc82d05ae)) (q (w 0x26ca069c1c503d6 0x4445c41b58aa2 0xfde1fb8410856f 0x228447882d31305) (w 0x2e416a82dd1212 0x1b2416987588d93 0xb5c1f740b98172 0x1eca364c01d0f32))))) (q (q (q (q (w 0x6cc15e482d858e 0x12dc30e84650bda 0x21ac52186db0526 0x14820d9c6850cee) (w 0xb640d941838306 0x1c7c416801d05ba 0x743b087e71016 0x12144e088e10306)) (q (w 0xb542fd86c90ef2 0xada0c1c0b907ea 0x97c2e341b3876e 0xb5c59e425f8b06) (w 0x23c2149c2d30e8e 0x12944c542b79306 0xb7448486570ca2 0xb5414982d3056e))) (q (q (w 0xade2a686748527 0x2e605c82930305 0x17d20c1c2d70f31 0xb5c3c9429389fa) (w 0x118c15e43b78f5a 0x11961648838857b 0x74242c9071071 0x7641d80b905ba)) (q (w 0x12da05cc3050559 0x182449144fd82d2 0x1ac41b389388a43 0x1b260ec89bc8c3b) (w 0x16ba36dc3bd0d85 0x1e1c42743cf879e 0x1de60c3831704f6 0x24623c3c8d30f51)))) (q (q (q (w 0x10d23d4c28d05ae 0x2a6a416c3270652 0xa643be81c30aba 0x1f2c15681e51532) (w 0x1d041a987fb01be 0x6840c9807886a7 0x227e0db82ac90d7 0x24ba1d6c6130759)) (q (w 0xaec319857108c6 0xae630986310572 0x54e201840102a5 0x78c10e821f015d) (w 0xac453f8849036e 0x15c60ae88e3055e 0x131423483b50525 0xed633185808527))) (q (q (w 0x8b415482030526 0x116405480a3070e 0x21a4085810d0352 0x75421284290e2e) (w 0x2a341a78a8703b6 0xa64169815502b6 0x3941668a7d14fe 0x6a631288b682ab)) (q (w 0x11a63d888770f5d 0x160641888771069 0x1f2c3ce89270f8d 0x7640f0832e9143) (w 0x127c33148b7917e 0x198c32649238ca2 0x109c1668445098a 0x17d42bf8493093e)))))) (q (q (q (q (q (w 0x127424680110c4a 0x15fe07284030852 0x564434810108b1 0x21a2497c49301ca) (w 0x15fc497810d02b2 0x3942018429084e 0x22cc0dd457f8612 0x22ce24989228377)) (q (w 0x248e3e5887f0f39 0x18cc30988950f5d 0x25b64db8740925f 0x15fc08682931165) (w 0xb34072810b10d2 0xd4a086c1590926 0x243c46d818705aa 0x4344de863d0efa))) (q (q (w 0x18942fa84fb0532 0x24bc390882b13a2 0x12741638923083a 0x3941668473091a) (w 0x21da086c49f0926 0xcd4418883514f6 0xb1c0868427125e 0x43624f80e508e6)) (q (w 0x4340d4892f1019 0x2032086c473058e 0x43439981b31552 0x43624e848d08e6) (w 0x1f2c0acc8db0ef9 0x6a644f82d5125e 0x24bc415896d0ef9 0x9c0a288a106a7)))) (q (q (q (w 0x6a653f81a9137a 0x2a1c0d481e10d91 0xb34072829914fe 0xb1c249849f08e6) (w 0x17c420b840302b6 0x220c411410d821a 0x6a62ec85fb103e 0x105e40e89b70e75)) (q (w 0x20b421983d311f1 0x93c15a80e9086a 0xd416a816303ca 0xc4404a829b042a) (w 0x9d448781cd0436 0x26dc41340358aaa 0x105c01a829b8e7a 0x1df430985d2806b))) (q (q (w 0xb5446d84178ece 0x73414d448d9142 0xa6e20b8aab042a 0x1da4397889d0f75) (w 0x1dda14dc29b0f8e 0x127e46d8729109e 0xad42bfc8e302b9 0xa6c18b81e502fa)) (q (w 0x228424f82d504ea 0x168c466429b882e 0x155424fc1cd056b 0x17660ec83308ba7) (w 0x10a43998ae70be9 0xd3c546829a8d93 0x5540f1889f060e 0xd741d483c70ae2))))) (q (q (q (q (w 0x29fc08682cd005a 0xa6401882d3058e 0x2b7c089429b81ca 0x212415883ff0832) (w 0x227c0db81bb0612 0x29fc0728299001e 0x2fc05041b78696 0xed2050c2b1045a)) (q (w 0x2bc0ab88690552 0x284101821d0526 0x114c1c4844f070a 0x10941d7808d088a) (w 0x29f40aa8a870216 0xd2c0db81e3120a 0x29fc08682cd0536 0x39414c803105a6))) (q (q (w 0x241420186c88143 0x43405081d90a1a 0x28653f80e50532 0x572057c1e10bb1) (w 0x2fe0c8888f017e 0x54c089892902b9 0x100c1ff8459017e 0x2be42bf813a817f)) (q (w 0x9c01580bf0227 0x100c0578a8703c6 0x10a4200829914fe 0x43416380a10856) (w 0xf7441840bf81ca 0x105c1a980350b16 0x2fc49588a10352 0x78c013802b0226)))) (q (q (q (w 0xfcc16982c7059a 0x10ac543840107fe 0x2842148403015e 0x39414c8a7f021a) (w 0x9c246889e804f 0x10a42018a87015e 0x29fc16382d30142 0x394166810d0532)) (q (w 0xae16b88da804f 0xd615a87950f5e 0xd43cc802b0f65 0xd645084171556) (w 0x283c31e89270e35 0x100c0e18035150e 0x1b9c01587a08143 0x7840ec86f305ca))) (q (q (w 0xb4c16680a103ba 0xae07284290806 0x7ac025870d1539 0x1e2c17287890f2e) (w 0xedc16d87850dea 0x236c48982150436 0x1ec2050c1c304ea 0x96c050878101fe)) (q (w 0x234c3be40a18386 0x7740508767017f 0x77416687688143 0x9a407b886281ff) (w 0x24c42c985a704ee 0xd8c318821514aa 0x1f24309828d03e2 0x1e743e187bb0f8a))))))) (q (q (q (q (q (q (w 0x1ef437e87cb0f06 0x3fc4a482cd0f6e 0x114416389410142 0xb4c0ee81c3088e) (w 0x774288850d0c8e 0xb1c223802b021e 0x201c07c40a1804e 0x266c2d187950e32)) (q (w 0x184c318858b08ee 0xe942348581125e 0xedc14682b881ff 0x1e4c3ee88051056) (w 0x70c23488a101fe 0x5743e8813a81ff 0x10410f8201151a 0x52c0cb808c821b))) (q (q (w 0x1c5c546815d0fa2 0x1c8446987a08227 0x25a4297414b8016 0x44c04585c5098a) (w 0x3fc08686630296 0xb4c166803503aa 0xb41ae83a90772 0xac19a80310142)) (q (w 0x9c072840b0386 0xa642238451058e 0xfc2de402b81ca 0x28608b8140806b) (w 0x28c041815302b9 0x2bc01680a100de 0xa641058031006a 0x10ac212885307fe)))) (q (q (q (w 0x9c07282c70056 0xbd4079882c8057 0xefc307861310c6 0x1a2435586350c66) (w 0x1b5c26b84b90bf6 0x5ac4dc898d0d12 0x6d2018c18709a6 0x3dc440406f84f2)) (q (w 0x8da041c4330862 0x6e4050c2bf04ba 0x1462051c76d129a 0xb1c39340ff94ee) (w 0x175c2db809c821b 0xffc2fa41138ba2 0xc442e688aa822f 0x52e30685f70c82))) (q (q (w 0x1b2a0a9c2390381 0x194c21b41558d66 0x55e07985210582 0x2ad20d4c54b0d79) (w 0x17b20dac28d03ce 0xbac13241b78c26 0x6ee14282188373 0x78e2f984fb0845)) (q (w 0x4420f3c62513e9 0x10f205dc12b0176 0x1b02081c4070206 0x4462c5895f0a7e) (w 0x8aa095c4f111d1 0x1e72100c0690ac6 0x1f2c163820b91a6 0x151c1b18156843b))))) (q (q (q (q (w 0x93c3e041578bf2 0xc4410a821b02c6 0x18cc4998630843f 0x184426786da845b) (w 0x162c31886350bae 0x118c0a442378b3a 0x57c3188633016a 0xa342fe82a30576)) (q (w 0x2b9205ac61305ae 0x2b920a4c101032e 0x1d7a127c1fb107a 0x76c371425b85a6) (w 0x99606c814903aa 0x83600781010419 0xa4e2e987a7105d 0xa6e40b80270ebd))) (q (q (w 0x99606c82650531 0x1dec10682930531 0x20d43af80d904ca 0x1cfc00e829a84cb) (w 0x26ea132c7c904ca 0x96c132429385aa 0x5cc41a4265906e 0x1d7a12dc26504b6)) (q (w 0x33c4764265858e 0x96c16788348537 0xb0c3d842b591a6 0x1ec212dc25b056a) (w 0x20d42ce82c31096 0xbbc18142b5859e 0xaee13c80468573 0x1ec215fc59d0fc9)))) (q (q (q (w 0x1f2412d87971216 0x243a12dc265056a 0x4cc4384265846e 0x75c43c41338326) (w 0x11f42ca8920856b 0x107421081448583 0xbd6170809c85cb 0x16fa10fc21f062d)) (q (w 0x38401a43038d4e 0xb4c36e434b88a2 0xd4e53f86f6869f 0x2040d380d90069) (w 0x36436e4035810e 0xf401f8035027a 0xd6006800b000a 0xd40a181990db9))) (q (q (w 0x2c002803d007e 0x3cc47f4035801a 0x271c212413d8e1e 0x2004266843307e6) (w 0x3cc09e81230dba 0x20400680050016 0xd4c2fe8089010e 0xfc42f413d88e6)) (q (w 0xb4439043858086 0x7423e86ff0dba 0x2c00a83850dde 0x173a168c00d000a) (w 0x2b3c29b871b0b2a 0x97c2d885830a62 0x132c25586c50caa 0x10941f9814f0866)))))) (q (q (q (q (q (w 0x11f440082ff0856 0x10400680050016 0x22404380810086 0xb2c390404188e6) (w 0x19644698720829f 0x229c37f86c50ca2 0x1400587a105ae 0x97e16a8353001a)) (q (w 0x10437382df066d 0xcc390847f08ee 0x97c16a87010e12 0x4f40618087098a) (w 0x17f4168871301e6 0x541a98035128e 0xb2400680050016 0x3cc04384c504be))) (q (q (w 0x251c1a982d10e26 0x1c82020c00d006a 0x1bbc23e86dd05a6 0x30c239804110da) (w 0x251c1688713027a 0x140058015006a 0x12ac4844041801a 0x1bbc23e870f0e42)) (q (w 0x34002800b0f72 0x1b7212fc47306a6 0x2c00a847d029e 0x1c820a7c00d000a) (w 0x53c06542cb8592 0x49c00b866f0d26 0xa4414684cd0df6 0xcc48c8a17051e)))) (q (q (q (w 0x22404380810e02 0x54389835301e6 0x10400680050016 0x1c4c09e80c304be) (w 0x14005801505a2 0x1060068035128e 0x2c09ec2cd0db9 0x1bfc0a7c00d000a)) (q (w 0x1bec01882ca84bf 0x21c04082d705be 0x1a12018c3530112 0xa7c3fa8315048e) (w 0x5c25380990062 0x48c09384d309ae 0x97c0c3884310ba 0x1c04384803301e6))) (q (q (w 0x251c002800b002a 0xd4c2fe800d006a 0x61c12f40318082 0x10fc25284d3053f) (w 0x251c0208043007e 0x2c0068015006a 0xc60188713000a 0x8e45880230a01)) (q (w 0x2c006829f0029 0xd60068947000a 0x1b72020c05312b9 0xb5c021c6fb058e) (w 0x34002800b0626 0xd4c04480870102 0x2c00286e7006a 0xaa01ac14f001a))))) (q (q (q (q (w 0xfc09d81a702b6 0x3840438081007a 0xd403c803108a6 0xae1a985fd029e) (w 0xf401f80d90275 0x2c1a740318332 0x1afa03cc00d000a 0xa44208840f0042)) (q (w 0x1c0401985eb051e 0x25ac349414f86a6 0x46438480b30192 0x1c8423e89650e42) (w 0x56e4b287208167 0xac377847d1279 0x5403c87210333 0xa3e00680050016))) (q (q (w 0xa3c059802102b5 0xd408c814f0546 0x1c8401586ef08fa 0x14005801500f2) (w 0x2ce1a985fd001a 0x1400581990029 0xc3c04f414f801a 0x183c1e18a3d10c6)) (q (w 0x53c4f5853f0c6a 0x1b9c05982df05c2 0xd4c38087090066 0x1bbc03c872108fa) (w 0x1400580150056 0xd436e8031001a 0x56006800b000a 0x1b74456819b0275)))) (q (q (q (w 0xfc005801d0dd6 0x5401e800d000a 0xac09e86fe8057 0xae00680050016) (w 0x541ff84431589 0x224043802b1002 0x1ea402140318102 0x21c00680050016)) (q (w 0xc438980810112 0x1baa002c35304be 0x200400a80050696 0x20404480870056) (w 0x2e23c83f6800b 0xdb2006c51d0ad5 0x14742b340158a3a 0xc628e85688057))) (q (q (w 0x96a019c51d06dd 0x13dc12d403589e2 0xfe296825a807b 0x96a021c53304b5) (w 0x147410740798a6a 0x21e28e85c68103 0x96a044c55f04b5 0x80c12d409f8ac2)) (q (w 0x53e27c825a8167 0x96a0adc5c104b5 0xda412d41998b8a 0x81e103825a8407) (w 0x96a0fec1fd04b5 0x221c12d42098412 0x97e46b825a841f 0x96a147c8bf04b5)))))))))) (q (q (q (q (w 0x1f4c12d429192f2 0xb2e3b6825a853f 0x96a168c99104b5 0x222c12d42ff90b6) (w 0xcde4f1825a861f 0x96a1a5c96304b5 0x19c12d434f949e 0xa6014825a80cf)) (q (w 0x96a1a9c94b04b5 0x18412d43698bd2 0xdb6297825a80c3 0x96a1b7ca6504b5) (w 0x2b7412d438595ae 0xbe628e82f88713 0x96a1d2c51d15b1 0x192412d405d80ba))) (q (q (w 0xed6571825a875f 0x96a1dbcac904b5 0x8a412d43b99176 0xf0e323825a8453) (w 0x96a1e3c62104b5 0xa2c12d424b8496 0xf7648a825a8517 0x1e3a1fbc66d04b5)) (q (w 0x147c12d44118a3a 0x107628e8986882f 0x96a051c0a304b5 0x80412d4423916e) (w 0x4ae095825a8403 0x812106c51d0419 0x16d430d80e9127e 0x26f2102c3630a8e)))) (q (w 0x1b7212dc0050c3e 0x11cc38b8437938e 0x1c2c00e86ef126a 0x7421b443d800a) (w 0x11643aa871688b3 0x10f400e86ef0766 0x43d800a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,13540207406371123019780),(2,135),(4,128657491853445),(5,68725584338964),(6,128106527785063),(8,128657491853459),(9,128657491853475),(10,13423403111),(12,468400752277372933),(14,5704785945),(17,3984965150914137309189),(18,972865490711134341),(19,140202028228765),(20,69218382631766610765037670),(21,128108407095399),(22,125357748953229),(24,128108406833255),(25,14362927207),(26,15369789542),(30,15772442726),(31,1071984269831225446),(32,31435871668052554829561881),(33,1071984267951915110),(35,468400752277266437),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(45,7969952794534355280005),(46,77077470577602801947582566),(47,564565947767651419570452988041),(48,65289927282490106413359206),(51,64987179264699294119149670),(53,941344691298836612),(54,70125076996477583451422852),(55,6778331174),(60,1071980969417031782),(63,14942214005766452543494),(64,819750800901554279),(65,2393576901411878191349221695012880),(67,131407344418919),(68,128108474212454),(70,95668115996806),(75,59380607361033),(77,1582208708279871308746537518120969),(78,29017208250474767954673670),(79,128108473950310),(80,12819194018),(81,9445881513402413916262),(82,7932969247040181764230),(83,1044950023857815697),(85,567041827403446286853348728966),(87,1031440324218732678),(89,100616656707686),(90,4612037335486569078839),(92,140200283398310),(93,100066363891861),(95,138549739872296),(99,3837377677625947004933),(105,56628808589347),(107,7895936133009253769302),(113,119686534126683053747281926),(117,531454995149824019),(118,1764762774112797123438590556241924),(120,262469585527588075253608267780),(124,2150175605558407404426254113759238),(125,1139539913710534820),(126,1062975419295498403),(127,71335072956957909446852756),(129,972895730300821651),(133,7748456757111532191891),(134,12550602776),(135,14362935495),(136,1783494177620344898),(137,2190757759855933611013261708427270),(138,963870386419859607),(139,137454121836757),(143,140200686051478),(144,1053962173263970376),(149,1062975417483559014),(152,53198971810228306418278551),(153,65591346981557735961862278),(158,106113744912516),(163,973052306676266550019525984292),(164,77075773269958246540673171),(165,69827377504318),(166,53332622581777),(167,15235047526),(169,70730499213542322781585571),(170,2761029),(171,77380660758732454326886425),(172,1134999473396129854),(173,140203773485158),(175,549474892626935839),(183,100616119697552),(184,11007107219),(185,1040509),(187,463926292661215268),(188,76773541783527192697798782),(193,9297978736455878959163),(194,436871705521209361),(196,55531847360577),(198,237708063957665923211175526406),(199,29017097655594661536006150),(201,869290396399902854),(203,6235706646178032681105),(204,140203772993638),(212,3800358068347996520473),(215,16912449600),(217,137454658732236),(218,160626238498426985074362314996870866403332),(219,4612217497064990793778),(220,65289927304967419196825655),(221,468396903785177096),(222,100067035119783),(227,486445941138989091),(231,3837377684775725506565),(241,68614657812426118185689251),(243,1153061708111528111),(244,1144003376062832766),(250,10846928735012546469922),(251,10847144907794660253730),(252,10847144912193109418018),(254,92919941062758),(256,7416352317238737576038),(257,118210990497894),(258,6752255998341740683337),(259,100616522457190),(260,100617059360870),(261,105565599539264),(262,824251101054394471),(263,7969961829224621981798),(270,138551351287872),(271,257520545269014684144710746136),(274,65289410634020263767900294),(276,100616253915238),(278,15053106181177134923842),(280,328789163828871193),(281,58830785101883),(283,37782769164069747378487329),(287,529870376669163829950157144080),(288,10805059625),(293,69218973125754594259943526),(294,51682885673030),(295,77075773301490041740353689),(298,128655344148651),(300,105015240040582),(301,1148557004073222276),(303,1031442525658071142),(306,309516444992059370525709172777),(320,53330676359185),(325,1031433178601300070),(327,1031441426146426982),(328,70126146614864692816453680),(329,105007722864672),(333,824246703007883400),(334,257510570782376071020819980296),(335,1148547113166618726),(339,837769594772398121),(345,855784545655709849),(346,8449433041259149418632),(347,7382802497),(348,572022027553464361),(349,57177356312581),(350,4501424438782214946858),(351,68726456713257),(352,563005485268770836),(354,5192928283517080798417406428700742),(357,1148547663123529830),(360,1062975419899781222),(366,1040449),(370,8154420255612885737608),(371,963863240063991894),(372,35667370430758769427603497),(374,453124442127117465080105000998),(377,1582186424452580546205703156662278),(378,1947311887884293698517751761666054),(379,869299743725060230),(380,17046626407),(382,1148524020670529670),(383,7121267455306000023654),(384,125905155538984),(385,10884146518071693852718),(391,8560113501852780265574),(401,89070240825411),(406,887298196832829572),(407,109412279795844),(408,950348591616016516),(409,1022406185653944452),(411,69218936178212807294337126),(412,2150185509078721673959301611405318),(415,463926292795432998),(418,11953868503918762827780),(419,11953940561512800755716),(420,11953940565911115702276),(421,8781695138458540515430),(423,8449369985366539518054),(425,8191327264457543041126),(429,954875284611965060),(430,1026932878649892996),(431,574473094970082794893888233608),(434,179226167279687),(435,179227241021511),(436,104465886896230),(437,963870936712544402),(438,8781668110260619231334),(439,100616656568422),(441,2760969),(445,3837386685926861209608),(450,137454323122278),(452,1148547110884655206),(458,35667370430758769427734575),(461,19607695129203419520865495694713159684),(464,125909315944527),(465,14942340130748496445506),(466,14362271847),(467,923326993851793540),(470,2535494342074613157980039253737478),(471,5213210686777451021100301595754598),(472,986377388634980484),(473,1058434982672908420),(474,1148518520562253926),(475,963870936511217766),(476,58337423101966888421343334),(481,70126036357782601903415398),(483,8449433037409314996326),(484,139098421936152),(486,7121204404911619604625),(487,138554371817693),(492,128107467563177),(493,1139494277131804696),(494,104465886945382),(498,436899746289295377),(501,12396644407632368042000),(503,16912449594),(507,8375583001923600564326),(508,999917878961954963),(509,531475889428029510),(518,3837377681477190885412),(520,1067478471247413351),(522,468404601037856803),(523,574464024742419781414476505113),(526,131407545745511),(529,8449568162993879007334),(539,729665063049265236),(542,5977402678003781607449),(562,139650527117436),(573,118477608307068424572575750),(578,17046683772),(581,59380540940329),(587,1135028615890567264),(589,9445881522747860492493),(591,68726456885289),(592,743183009428160552),(599,6913040425),(600,4353854987594686259231),(602,15052975561944064507934),(603,12913288357932669026334),(609,121509256011858),(610,1008928926708973726),(611,1144037465621479582),(629,7248609359),(638,12913288357932669026327),(671,8389353557),(674,109962437927015),(679,463922444504834121),(698,680108420758151238),(708,58830852235300),(709,1024107),(711,8389484645),(715,67103352950386161659338793),(719,11275305000),(720,563017030409297997),(732,2190757757738542530249385280995334),(733,7822320263809481760790),(735,13503584176538450182190),(740,139654017663150),(745,8389435433),(749,54429986775078),(750,436899747496984607),(751,531485236149411907),(768,4161200135),(782,119990241487768337496211478),(789,905319193217540233),(798,1135000025904070780),(801,11073806437),(802,69826371108926),(805,77682892722613246647263385),(818,14351864145614343290884),(819,16980115520),(820,14499438098204019703812),(821,14647012050793696116740),(824,14794766178158820032578),(825,14610172612439680614406),(826,60480119676993),(827,15089787958356128956422),(830,3350793),(831,140202900938967),(832,3350797),(833,14351918195407746891782),(834,14462598659850004201478),(835,3219733),(837,3219781),(838,4058752127205888016406),(840,14499618272979467206722),(842,7969754636150751002769),(843,57177826205703),(844,2072640),(845,3837377678728411848740),(846,237708063293524588112805756934),(848,3350821),(849,3252519),(852,3219755),(854,89070240825423),(855,207996898847158477818741964804),(856,3252551),(857,3252549),(858,3318085),(860,900808995714924616),(864,14610298737421724516418),(865,262472305979671137239970709570),(866,1144003375592931454),(867,15053020595190753755202),(871,14905536726140376105006),(876,1026909785281298532),(878,89070912028804),(880,6751976739976780259364),(882,963859390498111574),(883,864780198695960640),(887,954852191243370580),(897,950371684984594581),(899,729666712316706840),(901,1134996176338190460),(906,59380608049219),(907,66498779121444518171295876),(910,1067470223769706644),(914,237708971094869580593655521284),(921,140203505000658),(935,123616244075262640916799494),(953,4353931535042644164655),(956,309514329150460072294183280646),(963,116560715817044),(966,14832083066),(976,837758600931737658),(978,34636696854548),(980,391848905669009433),(988,1130524467246309524),(991,495453136836763657),(1002,68726389776425),(1003,57181383295024),(1005,15369142405),(1007,59380607877185),(1008,564532698138107373520033136656),(1009,468404600568045576),(1012,1582191373794258791633498526580740),(1014,436889300727308313),(1019,15302459497),(1020,5354813648654648176182131672875017),(1028,35667149065317487313469462),(1030,128657693253756),(1032,972878135094853780),(1034,101553827599752209413570576),(1040,26391030841352),(1044,11274821639),(1053,532542),(1055,8449599696438547857609),(1056,423386197889835030),(1058,468430992672481327),(1059,4058752127206357917737),(1060,1148522920622030982),(1061,8389492795),(1062,2150158270771006118228631549427716),(1063,53330676531225),(1064,108311895253074),(1066,15905824890),(1067,999917878962200774),(1068,35667370430758769427669033),(1072,8707894651363880632489),(1073,2150158270771006118235229424582662),(1074,1031434826929193113),(1075,990910679573102745),(1077,76773209737630265895862390),(1079,869292046204256390),(1080,869295345141883030),(1081,1582191373794443236556237485244420),(1082,972878135094829192),(1083,56631627382820),(1085,100616656674966),(1086,8560320698775009566884),(1087,8389361723),(1089,8389607525),(1090,8523849829),(1092,1153061709319864540),(1094,1153060609606656197),(1096,8560320675132556468360),(1097,100616388239510),(1098,8389435484),(1099,128657491853468),(1100,140200283398294),(1101,572024229395619902),(1105,15369314452),(1106,8707908163813708046537),(1107,69822948237334),(1108,69825297104947),(1111,486445940870750225),(1112,59380540940324),(1114,58830852235305),(1116,9224425999028039336070),(1118,8560320698775009304709),(1120,972895729294188692),(1121,47152018080079915230937104),(1122,12818325552),(1123,2555776747748960717202868393869318),(1124,9445602264932320223377),(1125,56631627276329),(1126,563009334029361188),(1127,15369183365),(1128,64874877435911),(1129,1024059),(1130,463906499706937385),(1132,118209782268057),(1133,4362584105),(1134,554002134774620196),(1135,8560320698774203957381),(1136,6510092313),(1137,119859250946199),(1138,1024122),(1139,104465886945443),(1141,118210252169369),(1143,8117540287063797284998),(1144,532512),(1145,837769594772832323),(1146,959355791273533464),(1147,3837377677627759034388),(1149,617050326775963684),(1150,486444290798067748),(1152,7969961829224420925593),(1153,486445391383535689),(1154,887299847174111366),(1155,17047724158),(1156,16980598910),(1157,4362559543),(1158,118209782268051),(1159,4362412064),(1160,468410098126192648),(1161,35738087776304),(1163,999917328065290387),(1165,963870936913961112),(1166,1031448570488528965),(1167,130299107868720),(1170,7010586999660238504073),(1171,8389435451),(1174,15053106174029839581250),(1179,486445940870815792),(1180,531472590490353686),(1181,391847256401567769),(1182,68725651447876),(1185,69825901404225),(1186,4685909891718998056985),(1191,138546988892239),(1192,69827377856604),(1193,7969898756287098986644),(1194,8191327264457341984921),(1195,104465886994601),(1196,8560320698771720806533),(1197,1031417784297619619),(1199,8389304397),(1200,262472608100405034160608231430),(1202,68725651447828),(1203,55531042054180),(1207,468396903650959368),(1208,436871705521192977),(1211,69827176489022),(1215,69825901109307),(1216,68726859563056),(1218,963870936712544405),(1220,486445941139456041),(1221,855784540823281749),(1225,53332421550100),(1226,69827176489054),(1227,6510313551),(1228,468400752277348360),(1232,136127071398036826470888273034426607255556),(1233,37480611550194927575646228),(1234,35738087710761),(1235,68727664713805),(1236,5704802324),(1237,139098421985304),(1238,46734747738132),(1239,57177356419080),(1240,141304223744096),(1242,60480119676976),(1243,53330676359193),(1246,1125988977083465860),(1247,69823350923305),(1248,51682885672982),(1249,3837251568591855493145),(1250,743134073912107033),(1254,7951019038277249810684646955024390),(1256,1135035763589218428),(1258,35736879570961),(1259,8389582956),(1261,4501537032622733451283),(1262,76473118411316372855619747),(1263,499956736397221924),(1268,12953534522),(1269,68727664812117),(1270,1126017015703838854),(1275,391847256132993049),(1276,9777152703221035737092),(1279,534855084482157975776111304724),(1281,4095668133902408007748),(1283,212947450041573385342862540804),(1284,1153061709118038183),(1285,53330676531231),(1288,436884902143983641),(1289,495449290224042025),(1290,35667370430758769427931209),(1292,60480387555345),(1294,2576170576490284032236265043787782),(1295,990910679707459780),(1299,2150175607069896720337866078683142),(1300,4381515518200931488604199255318626),(1301,14295531673),(1304,6161744005855139651654),(1305,563009334029361220),(1306,2535524053240387856300673834663942),(1307,12282282007),(1310,17614238560734473457059873699916021766),(1312,8389402715),(1314,3800421139085892444185),(1317,14462814860124271362078),(1318,53332622319625),(1321,7969817686545936883848),(1323,1139532215987470420),(1324,486445941139071012),(1325,68725986992148),(1327,12886433856),(1328,69827377766485),(1329,531485236082286630),(1332,7010586999660775391376),(1333,572013784303591462),(1335,117660629778481),(1340,4538367473124484104230),(1341,1212453),(1342,140200014897321),(1345,14832083052),(1346,950352441181880454),(1347,959382730449256582),(1348,572025880072536158),(1349,954875284611965077),(1351,140204578537530),(1354,69823350890537),(1355,11342610565),(1356,11342651525),(1360,1062977070777917636),(1361,1148548759414038623),(1363,68726725288013),(1366,572025878663061566),(1368,3837386664484639416328),(1369,100616455266451),(1373,4353895523839958990921),(1374,8449599696438547783828),(1375,140200014766233),(1376,486444291670220836),(1381,137454323122339),(1383,1053968221517553861),(1384,137454121836691),(1386,3837341646082565283910),(1392,900805694293991495),(1394,1148518521636069520),(1396,104465886789671),(1397,4362584111),(1398,4362526767),(1399,534855083154316699033710788742),(1400,8560320698774472695972),(1403,743151117483188232),(1405,11274764328),(1416,1144006672785088574),(1423,83019436843093),(1425,12818325545),(1430,119308018720919),(1433,963840147165290563),(1438,16979820602),(1440,11007107205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481723,get4 s2481723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e21e825b0d89 0xe9c1d88a8f1171 0x116636280050766 0x1c5c22c847310fd) (w 0x1421e801d0dde 0x1c2a21bc01d086e 0x26f212dc43704b6 0x73447e4437800a)) (q (w 0x116623e8634887b 0xbf2046c0050119 0x1442442fd800a 0x966002825888c7) (w 0xe9a17bc00505ed 0x1419843a7800a 0xece00283b28663 0xcca1d8c0050761))) (q (q (w 0x141964333800a 0xbfe00282fe865b 0x2a12052c0050149 0x144374469800a) (w 0x19e002806688ef 0x2bba23fc00513d9 0x140c9448d800a 0xebe00283ae8327)) (q (w 0x1c5a1dcc0050771 0x1405544b9800a 0x132e0028a868157 0x92a112c0050449) (w 0x141fb424b800a 0x13c600288ee87ef 0x2ba27bc0051209 0x1443540af800a)))) (q (q (q (w 0x16002813289f3 0x232099c0f3114d 0x28c410244fb820a 0x8162da854106c6) (w 0xc7618e82b308ed 0xc82286c5a91111 0x18e4190451d85ee 0x147e03181428643)) (q (w 0x287a290c1d701f5 0x1114107452d888a 0x9cc16f8314841f 0x1d6c169882a84e7) (w 0x14c637088da8a5f 0x2c7c158453384ea 0x14ca29ac21503ca 0x157e0b881c30ab2))) (q (q (w 0x108e21180d50495 0x29e220fc41f0531 0x4ea2a1c54306c6 0xf340c982f7124a) (w 0x114c12543cd90e2 0x67e0cf86948ac3 0x1eb20dbc28d036d 0x158e3188613058e)) (q (w 0x9e42ac801d04c9 0x1d6c2b1852e84cb 0xfaa297c52f0b3a 0x5561dd834502aa) (w 0x21c22b1c1011131 0x4c60c981ff0262 0x159e1e983d70a49 0xf5c1e882830ba9))))) (q (q (q (q (w 0xcec1bc45698a92 0xf4c1e8853d0ad7 0xf541eb8a888a7b 0x1574029837c8ae3) (w 0x160623e89968aff 0x4c00880090d59 0xb462d582d08b7b 0x14ba227c44f0a5d)) (q (w 0x196c29745c18cba 0x171e32b852e8b8b 0x14ba248c4910a5d 0x1264297445188a2) (w 0x6760ce852e8933 0x14ba0cdc19b0a5d 0xfb429744938926 0x125624a852e87db))) (q (q (w 0x14ba247c48f0a5d 0x12ec29744bd897a 0x1306260852e8977 0x14ba25fc4bf0a5d) (w 0xfc429744d989b2 0x115622a852e87e3 0x14ba224c4490a5d 0x110c297444b8896)) (q (w 0x68e0d1852e8887 0x14ba244c4890a5d 0x65429744db89b6 0x6460c8852e832b) (w 0x14ba0d2c1a50a5d 0x138c29741a18342 0x137626e852e89c7 0x14ba26fc4df0a5d)))) (q (q (q (w 0x132426244e189c2 0x131e26484c6898b 0x115a0d3c4c9034d 0x132432f44578992) (w 0x14be2488a568993 0x2aea27cc08509f1 0x180c15c45cd8c0a 0x1062a580408573)) (q (w 0x812041c6090105 0x17fc17642058bfe 0x1dc16988c285db 0xe741cb807d00f6) (w 0xf4c126454b873e 0x17a640185d987aa 0x25522f5c2d5055d 0x154c2b54609897a))) (q (q (w 0x1cda2b5c3d307a2 0x8fa30dc7bd003a 0x17643ff4621897a 0x18fe2fb863e8c73) (w 0x202c1ea83d70c1a 0x15c62b8880e8c8f 0x192604480351149 0x7740f080e100d5)) (q (w 0xa3c12583910716 0x1ae227842306a2 0x1ac125c5570fdd 0x201a1c5c5410a6e) (w 0x173a1c5c38b0a9a 0x202c1eb83d10b3a 0x1aa1c5c38b0a96 0x764356406b8112)))))) (q (q (q (q (q (w 0x17ec310880e8847 0x1f403d80770bee 0x18861cf839d072e 0x15fe1e983d10afd) (w 0xe841bc891d0b9d 0xe861eb83d307a2 0xafc3b8465383ba 0x12f42b846538ca6)) (q (w 0x139c2b345719016 0x16542a685ce8acf 0x152c40583d707a2 0xde41a8824a8caf) (w 0xf4419a83510fde 0x10c4401424b87a6 0x39421483f307fe 0xf4426884730ea6))) (q (q (w 0x92c1c583d507a6 0xde632b88068497 0x9c461424b8496 0x17dc2fe880f0f16) (w 0x1f403d80770496 0x9e1cf839d072e 0x202c01385810ffd 0x155c1d0424b8a96)) (q (w 0x1f842ab86528717 0x1ec03b83d10ad6 0xe7c1ce839700fa 0x9c3ff854b1016) (w 0x15ae06e86ac8743 0x18842e289550c35 0x203c01387ff0892 0x80c2fe878b0bee)))) (q (q (q (w 0xe5c1ce85fb047e 0xe7c03b807d00f6 0x9c3ff85810bf2 0xe843f7854b1016) (w 0x150451882b08c37 0xf5c1e9810900ba 0xe7403d86570fc2 0xe7c03b807d072e)) (q (w 0x174126880280bb 0x7439b83d507a6 0x4a02ec0270ffe 0x145428b84050796) (w 0xa7c21c83c3066e 0x80c1d78089006a 0x1dc40f28864849b 0x9342a085970a56))) (q (q (w 0x195c3f083d707a6 0x12f400e873708aa 0x9c3ff85d9047e 0x1f403d8397073a) (w 0x1743c5839f00ee 0xe843f7824b0cc2 0x17630d87bd0a96 0x1714126c94f101d)) (q (w 0x152c30d824b00ba 0xfc423e84d080bb 0x41c046862b0726 0x1ffc1ea83d106a6) (w 0x80c2a5880b004e 0xfc41c94107889a 0x113425f808d0c56 0xd2c13181070496))))) (q (q (q (q (w 0x224101825f006a 0x98e0ee8170820f 0x200c1a5c0270c71 0xd342de4107820e) (w 0x161c21c8aa1080a 0x16042e78449097a 0xf5c1e8829f0ab2 0x1ffc044854b1016)) (q (w 0xd2c11f8203004e 0x1f403d8397073a 0x203a1a9c39f00ee 0xd4e2a583530c8e) (w 0xe4e2fe854b129d 0x101c19880610b79 0xa7c25e8439080a 0x92c2248393101e))) (q (q (w 0x97c03381fd0f16 0x1dc1a5823f0406 0xe741cb807d00f6 0x743de8089073e) (w 0x9c3ff81070e6e 0xe2a030c3530ee2 0x1843f7806783ba 0x8fe0f08422820f)) (q (w 0x152c40583d1057d 0x1fbc08387710aba 0x2ec14c406180c2 0x1860308378820f) (w 0x1ef412fc2cd1185 0x1dc4aa8737003a 0xe741cb807d00f6 0x112401387ff073e)))) (q (q (q (w 0xcd42c38860853f 0x165c20784eb0ee2 0x1dc1eb86570fc2 0xe741cb807d00f6) (w 0x150401387ff073e 0x41c26f847300c2 0x10fc02e85f307e6 0x10e414f878b0892)) (q (w 0x15542b341078892 0x11a411f8771100e 0x1842fc8439080e 0x97a083c449020e) (w 0x1f403d8397073a 0x1ef211fc39f00ee 0x8fe030823f0ad2 0x424460887b0ad5))) (q (q (w 0xfc40d284e084bf 0x29417b8956834b 0x743de81a5014b 0x8fc3b8825f0e6e) (w 0x17401387ff07f2 0x1e3426e423f8892 0x189431385bd07da 0xe4c40786510c16)) (q (w 0x8fc3c5854b1016 0x14aa12fc05d0892 0xf4c14fc54903e2 0xd2e03085f907ae) (w 0x69412f82fd0499 0x1842fc805d0a96 0x128c26e41a58892 0x19fc28b834d0702))))))) (q (q (q (q (q (q (w 0x95c040822509ea 0x7742b28865045e 0x41c224805d0a96 0x1cdc3b88069047e) (w 0x18401387ff003a 0x6943de82dd101e 0x1e2c32b87e1053e 0x1dc1eb83d3047e)) (q (w 0xe741cb807d00f6 0x17603085f9073e 0x18429e80670fc1 0xe7403d80270ffe) (w 0xe7c03b807d072e 0x1e2c225895480cf 0x1dc42bf834b0e6e 0x1743f7801500ce))) (q (q (w 0x17e42a5857100c2 0x9c3ff85e900c2 0x24c03840278496 0x9f40e982430bae) (w 0xb0c209874b067a 0x234c31887490bc6 0x1b1c35086810b3a 0x162c4d4800b12be)) (q (w 0x6ac27f8211004e 0x17d2005c0c30aae 0xe3202ec46d08de 0xb7434c406187e2) (w 0x1dba038c90900cf 0x243408740778aae 0x231a03dc28b0166 0x9c439407d804e)))) (q (q (q (w 0x24e01386728103 0x1fa2083c0270d81 0x9c34141a5804e 0x1fe013807e83a7) (w 0x19da112c0270d09 0x9c348423f804e 0x92e01386708487 0x51a126c0270745)) (q (w 0x9c3614147804e 0x97e013886284af 0xe6a14fc0271341 0x9c0c642fd804e) (w 0x3b601380ec831b 0x28f2078c02701e1 0x9c51a434b804e 0xd4e01389cc869b))) (q (q (w 0x1a7219cc0270671 0x9c1794379804e 0xe2e013874e85e7 0x63a1c9c0271439) (w 0x9c07c418f804e 0x38e01380e281f3 0x26a1cbc02708f5 0x9c426409b804e)) (q (w 0xe76013892c8737 0xeb21cfc0270ef1 0x9c0da43a1804e 0x4460138110836b) (w 0x8da10fc027043d 0x9c05a4237804e 0x8b6013822c816b 0x2422013c02704c9))))) (q (q (q (q (w 0x2540c6426585ba 0x124428681b28747 0xc5a1d6c0710936 0x27e402c4237846e) (w 0xd14359810680b3 0x1004244883e875f 0xf2e23584c68787 0x19421e8c60d12ed)) (q (w 0x9dc04043d3897a 0x6a43f181cb04d2 0x1060f880530082 0x165431785e11581) (w 0x9de25e843884d3 0xc2618484c10ca1 0x233216dc2db1415 0xddc0aa43d58386))) (q (q (w 0x141c2eb80970036 0x16640e682790436 0x1a2c1a941558a9a 0xfa400d85e1068a) (w 0x262428383e307c2 0x55415c85d70436 0x9e40e6854d0b32 0xd1435a86de8573)) (q (w 0xf8c1f0801b0b7e 0x86c4ef88b50a0e 0x16640aa85d70ba2 0x232c13c81cd0a9a) (w 0xd8403c401b8572 0x3d421a42b983ca 0x163c2f186110672 0x17e42d185010c62)))) (q (q (q (w 0xce61b1853b09ce 0x2a9a1a9c19b0289 0x1e1c40c4377873a 0xf5e3ab82d3058e) (w 0x16742ac8279126d 0x6760ce808c87c3 0x22c12e812d14d1 0x95411c8227010a)) (q (w 0x9762a38a148117 0xf1e1b78101078d 0x2321f9c4910c75 0x40406681970216) (w 0x33c08083cc819b 0xb3c48587cc8217 0xfe616487b50f36 0x2242202c1dd1455))) (q (q (w 0x233c36289dd00d2 0x98c0ee840507f2 0xeac1ad852087f3 0x1e6c0fd81c10116) (w 0x1ed43e6827d1226 0x2c41c82c9059e 0x1c27a829901b2 0x15943fe840b03ba)) (q (w 0x2c5a086c48017 0x1d8a005c26303ba 0x22e46987b5058e 0x20e2005c00b07f1) (w 0x206a005c00b0116 0x2e0ee800b1456 0x1d8c16389270f69 0x1214005808b9066)))))) (q (q (q (q (q (w 0xfe616387b48017 0x1d8c1a9c0d906a5 0xf7c2e58a288827 0x149450189028847) (w 0x10d61b184e70676 0x1d8a21cc2cd0f99 0x145a21fc7cd059a 0x11260ee8351006a)) (q (w 0x206c14c80e50ec5 0x2c3a1843f003a 0x2c0ee808a8017 0x159443e400b890a) (w 0x10fe03487fc8117 0x4920ddc04d0375 0xe9a092c1230746 0x5321d1c0d501ce))) (q (q (w 0xf142eb414d8956 0xd9c26886b70486 0x185c30a843112c2 0x2ccc44d814d0bc6) (w 0x1ce03984ab085a 0x19ac0d681b10479 0x41c3698487067a 0x2441bf83c10496)) (q (w 0x2ab4039814d149a 0xd84021853701ea 0x134426a81e50b62 0x178c218852312c2) (w 0x3dc45482a104a2 0x2ccc32286151082 0x226c30b8601085a 0x7da039c4ab0bfa)))) (q (q (q (w 0xdfc04d80550002 0xe4c33c86a50782 0x1cc0e9807f0106 0x10c4b0853709a2) (w 0x79412883610a46 0x18542d882a10862 0x3dc07a85e30c2e 0x210444d86451152)) (q (w 0x10b42fe86011666 0x512000c9450956 0x145202ac06908a6 0xa240c94073806a) (w 0x26e4f4879c8123 0x26e04d82c314bd 0x600082eb05c6 0x1cb20a6c21d0e95))) (q (q (w 0xb8c0a5410d821a 0x6b60b987608297 0x6b20d8c45512a5 0xa340af41f7859e) (w 0xb243a4818f0c32 0x1d2c17181190dda 0x57e00081ad03ee 0x63e0d083f109c1)) (q (w 0x12f40c7846307a5 0x7de2018330831f 0x6560d081950119 0x3fe0ef835901fd) (w 0x77e22183ff04ed 0x89c09880630a39 0xccc2e4836c843b 0x76c46c82fb0766))))) (q (q (q (q (w 0x2141ee810b03aa 0xbfa11ec0b305fe 0xee411e822700c6 0x814411423d8166) (w 0x25da102c8390ff6 0x204c306827785da 0x114440d88190fe2 0x47c15584c903ca)) (q (w 0x150c318428991d6 0xbb640c87f11026 0x17d432a84010989 0x1c7431889d085ff) (w 0x17c430586250c4e 0xbb422884c905fe 0x89c0f281ff083a 0xa240828135025e))) (q (q (w 0x8f42c386370a12 0xbb618d88eb063e 0x131207fc0ff0971 0x21c32a42ff88ce) (w 0xc842f784f30992 0x3fc172851905fe 0x9dc40d408788a2 0x115c40985c50a86)) (q (w 0x7940ff80870fe2 0x4d40978227056a 0x1411e8101020a 0xbb418d88eb063e) (w 0xf32002c31b055e 0x1411781350272 0x3841e64005863e 0x115c2e08288810f)))) (q (q (q (w 0xc6c475823d010e 0x4d4015822e810f 0xc7c11e8005010e 0x24e436a84fc800b) (w 0xd8c4af858b0486 0x14fc41287eb0a9e 0x8f42fc820502e6 0x5cc3fd408791d6)) (q (w 0x17142e080870ffa 0x23ac002840b08ae 0xb3c26440058636 0x21c596811e810f) (w 0xa62002c00508aa 0x18c17b82ab025a 0x4fa07fc31d044e 0x4e60c9819f09f6))) (q (q (w 0x7ec08480d70eb1 0x1407f81ff0272 0xe3404383f081af 0x2943724087805e) (w 0x50c012810b00c6 0x64c0fd800501ae 0x4f206bc0ff03fe 0x1401281fb0216)) (q (w 0x9607f81ff0326 0x1ae40558a6b0db1 0x8f406e842d0066 0x40406b81fb03ca) (w 0x7fc01280050272 0xd8c404413d81fe 0x11dc1178537027a 0x940748105025a)))))))) (q (q (q (q (q (q (q (w 0x7fc09c81e501ae 0x8f42fc800501fe 0x151c2fc8808804b 0x47c0f440d786c6) (w 0x7ec0f280d701d2 0x1407f81ff0272 0x50a09ec025047a 0x1b1209fc11f087e)) (q (w 0x21e2168033010e 0x1b6438582c10ddd 0x1b720cfc0c301ba 0x19640cf805b01b6) (w 0x7ec05580870b8a 0x40411e842d0066 0x4fc0968105011a 0x4e40c98025027a))) (q (q (w 0x16e00280ff03fe 0x19643f88a5b0ff5 0x1ae43fe80df0b8a 0x4f409f810100b6) (w 0x4e4061819303f6 0x9400280ff03fe 0x296c06f881280b7 0x192c08088230dca)) (q (w 0x30c08f85c50cb2 0x42428f80a4810f 0x16c0438824814b 0xcc09c81fb004a) (w 0x3fc0ff8193014a 0x2322002c23d000a 0x960028ae505f6 0x23202dc0910261)))) (q (q (q (w 0x21e08282a91192 0x87423b83190565 0x140434091800a 0x50a043c09103fe) (w 0x1472052c06908aa 0x16c00280630446 0x178429340058122 0x3fe2da897701b7)) (q (w 0xb5430281e50016 0xabc18c822f0a6e 0x1411e80250122 0x94005411f810e) (w 0x34406f86e4804b 0x151c2f580fe81a3 0x17e4043809103ca 0x208a096c025047a))) (q (q (w 0x11544098a5b059e 0x2440fd87f301a2 0x1409d80c30286 0x4b408f805b010e) (w 0x16e2a080fe800b 0x9400288eb05aa 0x2440f2823d0bf2 0x512012c1d5000b)) (q (w 0x12043c1a308a2 0x17e402d409183b6 0xc0432186d880b7 0x8f400280910422) (w 0x8aa002c0250216 0x1eea012c1fb03aa 0x2a5a048c00505ba 0xaa068c6b901be))))) (q (q (q (q (w 0x51206fc22b119e 0x1ccc07e87030832 0x96412a83ab0afa 0x1ae4473895b0172) (w 0x89c115802b01be 0x34206fc0910ffa 0x1ae2068c0df03f6 0x2b9206fc1db03aa)) (q (w 0x37c06840fd80c6 0x34604887fd01fa 0xd6c46980fb0ff5 0x1e8c4ad82550756) (w 0x93c11580b90056 0x37c54c86b903f6 0x2443fe80fd01a2 0x33c0a487508123))) (q (q (w 0x143dd82dd0ffa 0x112c30440918122 0x1416e87c281a3 0x2a6437240df904a) (w 0x37c182856311ce 0x3fe13186e481f7 0x1484411410b9532 0x1c20588d306b6)) (q (w 0x106c0a240078756 0x204c39985190832 0x8e4054857d000e 0x2b9453e895b044e) (w 0x7ec0eb84f501fa 0x3ec3d580df0216 0x22441aa80fe800f 0x247a054c0690aca)))) (q (q (q (w 0x2a41c7851b07be 0x15040ee822f04ce 0x1a41e380330aca 0x12a426a4007800e) (w 0x1aec0a3823f0716 0x14a42db83650d6e 0x8bc0f281c30a4e 0xf7c05680a71026)) (q (w 0xe3c1d2845308aa 0xcc27385390722 0x1a41b887d90e22 0x2acc17340a7811e) (w 0x29c05982010153 0x1c40f80050f86 0xc3a053c0df15ca 0x2b9403180b30152))) (q (q (w 0x240c40940a981be 0x6240d0814508a2 0x9207dc59901ba 0x9606f8ae500c6) (w 0x62437281a10535 0x1fcc00287c301f6 0x37c572881f00c6 0x960548007004a)) (q (w 0x16c433a40a7814e 0x3ee1fb80a986da 0x29c29b80b31566 0x143e18007103e) (w 0x2b4596838c81ff 0x2b9415882e7044e 0x3fc015806907b2 0x37c55980a7000e)))))) (q (q (q (q (q (w 0x204c23a85dc8217 0x1154121823f0716 0xeec35b86bb08a6 0x16cc2db83650846) (w 0x298c29485010bae 0xdc427387d90e22 0x42c04781e5023f 0x17e4015806915ca)) (q (w 0x1f0c537859901fe 0xf6429b80df000a 0x29e003881f014e 0x14e413e8599023d) (w 0x1f0c1108025074a 0xcc0f2881f000a 0x2b94031808f0166 0x960b8800701be))) (q (q (w 0x29c0128a990659 0x51412c82ac804b 0x13dc1158227070e 0x2acc196802f01fa) (w 0xac05380df004a 0x29c27b822b000e 0x37c0128ab301fa 0x13dc115853701f6)) (q (w 0x1f0c0128ab301fa 0x1c40f80df000a 0x15340544025814e 0x207c00287c3029e) (w 0x1601281fb000e 0xcd4012c5990a01 0x14053853b09ce 0x542002c007103e)))) (q (q (q (w 0x5d423583cb1132 0x101c06680c1122e 0x1e460844b0212 0x50a015c8eb0009) (w 0x29e031802f8342 0x2a60bd801512a9 0x29c0b7808d014a 0x112c46c81ff0166)) (q (w 0x29e01580050212 0x7fc05980a90119 0x50c034806311b2 0x2a601580050212) (w 0x30600280dd1181 0x4dc43d8875065d 0x1405481091182 0x40c19840a98182))) (q (q (w 0x21ec06080a91202 0x10da054c0050212 0x21ec2f884071532 0x65a060c0050212) (w 0x131c36e846301b2 0x29c43d8a990762 0x424060844102f6 0x1a053c02b000a)) (q (w 0x29c48681ff019e 0xdba003c0050056 0x2a42268007002a 0x292a002c0050212) (w 0xb7458840078486 0x2afc08282af05aa 0x4bc44981e88057 0xc2c23e8464814f))))) (q (q (q (q (w 0x23ac46c8261081a 0x1554205830d08ae 0x68409d40a986e2 0x82410b808d008a) (w 0xc4a060c2b103ca 0x1b5425b816502d6 0x3a44e0845d0486 0x14141e284e90182)) (q (w 0x23f441283f5081e 0x5dc3f580a90896 0x70c2aa88f70186 0x91451340a98676) (w 0x13e43b1808d06a6 0x1441e284e9028a 0x2bdc2078505008a 0x17ec1fa88fd1382))) (q (q (w 0x2304408882501d2 0xcec47b80c30152 0x70c2aa87eb0e46 0xd9c0a386b680a3) (w 0xd841af80310fd6 0x17ec4e08939094e 0x42457b8825008a 0x70c27f840b01d2)) (q (w 0x155401580510ffa 0x13e40d340318efe 0x2a60a0814301b2 0xbe4054804515ed) (w 0x1dfc2aa802b061a 0x8a40f488108153 0xab2018c0310152 0x13e404682090526)))) (q (q (q (w 0x11420940a982fa 0x1dfc2aa803115ee 0x3a430e81068063 0x2a429a813b094e) (w 0x1a6c2fd82830b12 0x2a60e187eb0aaa 0x18ac09a82090561 0x209422a80a70152)) (q (w 0x2442053c7fd089a 0x1f5441c40a9808a 0x4ec27c81a705a6 0x15bc17440c1852e) (w 0x19ec33c824303a6 0x12b4253828100ae 0x30407489c115ee 0x139c45881cf0152))) (q (q (w 0x20942fd869b014e 0x1ff40188455089a 0x46418681c300a2 0x15543f587230056) (w 0x36414c40318efe 0x18ac01740518ec6 0xbe1548261011a 0x1840a183610ae9)) (q (w 0x15e046862b0342 0x29e1b08a371271 0x84a018c03100a1 0xc4402282d515d2) (w 0x40418b817d0276 0x7640f486c504ea 0x233c3bf80510386 0x2aca018c0311066))))))) (q (q (q (q (q (q (w 0x21da022c21503ca 0x70c2994051866a 0xa640ec88330aaa 0x5e415540a981c2) (w 0x85441981e5119e 0x15843fe40c1893e 0x15542ae85491066 0xb5406040cd81c2)) (q (w 0x12140e1827511b6 0x38414c80a9019a 0xc63bf80311036 0x42054c10f00f1) (w 0x1252060c5ab0b52 0x28c00882d108ae 0x115a051c0c11112 0xb2c2e3801105a2))) (q (q (w 0x100c20480c10146 0x20442fa8ad10142 0x8340808035055e 0x77446781d9086e) (w 0x54a050c61f0532 0x11c2051c14f0712 0x1154017405d80ba 0x22e27a808a805f)) (q (w 0x3e00781bf06d5 0x11fc208850b0851 0x12442e383f3001e 0x246c23f400f8bea) (w 0x100c234829901c2 0x9440fa40c187fe 0x287a066c5250a52 0x21440a240dd8886)))) (q (q (q (w 0x1154042806500ae 0x152442c405787ea 0x7c10b40658bfa 0x171c24d4017802e) (w 0x22bc0408122803f 0x160c03c40df830e 0x156070805481f7 0xa34318859b0741)) (q (w 0x208207ec61305ae 0xb8415140ff8ff2 0x7cc16f85da8207 0x289c0414105908a) (w 0x60417083148107 0x42616f8772820f 0x1092085c44f0785 0x28ca08fc3ff0886))) (q (q (w 0x175a096c5950a9a 0x9e43eb413187ce 0x10e2bb8042826b 0x3410380fb12b5) (w 0xd441ac83b3021e 0x2bc28a8519159e 0x17cc1ff84030802 0x3ee20085f4801b)) (q (w 0x6e209bc1910339 0x94c1ca41398886 0x16442d282428277 0x19ac07b8092827b) (w 0x154c2738024827f 0x4e61ff8138804b 0x24a0a0c30d0d31 0x13bc04041438d62))))) (q (q (q (q (w 0x7c430388590d1a 0xd8c162854e828f 0x2cc01441498c0a 0xe0426e402980f6) (w 0x287c25e85c710ae 0x1e94092407b8922 0x168423c839b018a 0x290407c40c5818e)) (q (w 0x3e622c85a70b26 0x195412f85b11431 0x257c29f82d505c2 0x2bb418883170b16) (w 0x272092c27d0b3a 0x8dc2eb82e1003a 0x9f42ab88f10622 0x12c204ecaed0b3a))) (q (q (w 0x155c49b414f895a 0x36e2fc80da82a3 0x225a0a9c4ed0465 0x125a0b2c9d10932) (w 0xd2a0b2c165092a 0x162c116861106ee 0x5d62ad873482df 0x22a0bbc1730e81)) (q (w 0x100c0fb810f069e 0x117412b417987fe 0xb24485872c82f7 0x5de1ed81768323) (w 0x64e0f0808911bd 0x1cba0cbc1dd15e1 0x17043a1819d82ee 0x5dc4d5419f8b8e)))) (q (q (q (w 0xb3c41d872e82ef 0x228c56588f48343 0x246c47a41a38182 0x16b4446871d01ba) (w 0x3042fa85790346 0x5dc484849107e6 0xb540d041a3833e 0xb3c0c8872e8343)) (q (w 0x1cec4c587388323 0x55439e41a78e56 0x102c0d183ad0e52 0x194425d84a5034e) (w 0x24243a181a107a6 0x67c0c8872b02ee 0x64613c89b482ef 0x1b320cfc2cd0e4d))) (q (q (w 0x4320d0c3eb047e 0x1cbc374873101fa 0x23541e441a3833e 0x67c39781a30e82) (w 0xa741248080833f 0x46e08e811b002e 0x4760d48019140d 0x177c0dd8019028d)) (q (w 0x51e14181f1020a 0x19a411f801712e1 0x50a00bc6b70d76 0x4741b280ef04e2) (w 0x14ac34684ef0076 0x17f407585df00ca 0xee2a481f10376 0x46c09482710319)))))) (q (q (q (q (q (w 0x3bc27780530352 0x211c0dd803b006e 0x51c34685df00ca 0x67c0f885490bfa) (w 0x1524079868c8077 0x1041b2411b83e2 0x13bc08e8249002e 0x14ac423803701de)) (q (w 0x3ac34685df00ca 0xec0f885490bfa 0x6ba00bc19f0236 0x1942f088e50d32) (w 0x1aec33e80fe8077 0x284c2ea836507d2 0x14ac00b811904ea 0x152401d81f10bfa))) (q (q (w 0x19ac52680928083 0x10bc14180190432 0xec16f804101ea 0x211c01b816709de) (w 0x1a342ef80650a56 0xde0f885490bfa 0x205201dc2850f7d 0x17541ba80ff06e6)) (q (w 0x17f413c852b0076 0x5c08c81f10a92 0x7c42a489af006e 0x1c9c0798758802f) (w 0xee33387ca806f 0x109a020c6670299 0x1344b74065865a 0x8ec4258234809b)))) (q (q (q (w 0x2f44ac833081d7 0x80c3e140bd8be6 0x2412d870681df 0x11fc53d40ff8022) (w 0x47623f82988237 0x206207fc01301fd 0x5ba0a1c741003a 0x3dc08141478716)) (q (w 0x40e20f851681ef 0x16740b3c84b0135 0x6363b0830d02df 0xbc46c41418282) (w 0xae002802b11d6 0x1d8c30584bd0249 0x1d3437682dd0c62 0x1c9c216802b0e8e))) (q (q (w 0x5043a5859d003a 0x1d34376809c8057 0xbe0a0874b0ea2 0x1d1c06882dd0ec5) (w 0x1c9c0158015005e 0xae0a0874b003a 0x5a4240860f000d 0x24e431a86310a7e)) (q (w 0x1d343a88ae10a9e 0x1d2c16e859d0bf2 0x16c4551402f8282 0x79407480db1382) (w 0x18c43a480b91132 0xb743b1859d1096 0x1d1204ec1410e96 0x14ec2a4875d0156))))) (q (q (q (q (w 0x1c9c0178455013a 0x1d640a0874b003a 0x208204ec02b0066 0x894141890f012a) (w 0x17e400b81f10212 0x5f41a68316802f 0x3a400b8745014a 0x3dc12180071382)) (q (w 0x14fc24085e50c1e 0x57c01786350c62 0xac3ac809d0e8e 0x1c9c2fc874d0dda) (w 0x16740a0874b003a 0x1c2ce8458800f 0x5e02b808c800f 0x194415584a5163d))) (q (q (w 0x15c00b84631412 0xfb4271402b8612 0x194425d8165112e 0x1d842e3830703ce) (w 0x18426184e2805f 0xbc046862b07e2 0x1d6401983f50482 0x743938455031e)) (q (w 0xb743b185c70612 0x1d2c003876104ca 0x9bc558402f8282 0x89416c8aea8067) (w 0x89202bcae5011e 0x15c3a28281134a 0xa7a02bc2db0dda 0x3a40f280c301ae)))) (q (q (q (w 0xabc15682990eb2 0x7340e581c511d6 0x236c29982d50386 0x1d2c00e87270dda) (w 0xa044d285490282 0xb243a482db0e8a 0x1d2c3a380070ec2 0x3244c940618282)) (q (w 0x21dc058813d0686 0x7543ae84a11162 0x743a681c303ba 0x84434381410e96) (w 0x264c0a98242811b 0x23414c80c3135a 0x15c030800507ea 0x1c9c16487490e9a))) (q (q (w 0x1d2c16e8763003a 0x1d1c00387610282 0xac25285ba80af 0x2b4074812f09c2) (w 0x754127887b0532 0x654031829b086e 0x2a640028a7d15ca 0x1c9c13285f90816)) (q (w 0x1d1c0a0874b003a 0xae00387610b8e 0x13b405080c31345 0x173421a81490eba) (w 0x54068875907ea 0x1d142a4802f0ea2 0x1d1c02b85c70056 0x99400e87270bf2))))))))) (q (q (q (q (q (q (q (q (w 0xb743b180070ec2 0x1d82015c1410e96 0x5841bc402f8592 0x244c1518313050e) (w 0x15e37682d7051a 0x242c3a48007005d 0x1e0a0874b0056 0xae36e8b2306d1)) (q (w 0x1a640e18b4102e2 0x233c067802a805f 0x14c2015c6990142 0xbc015875d0aaa) (w 0x1c16e876304ea 0xae34c801d0e4e 0x1b7405381d50145 0x1454c81010bf6))) (q (q (w 0xac3a2836f0166 0x1c9c00383b5010a 0x1a6416e8763003a 0xac48587468057) (w 0xae16486990e92 0x6b2017c07f0d9d 0xac0c640618056 0x1d42df8a1880c7)) (q (w 0x58c34f86df0316 0xc5c22c824b049a 0x14fc4af858b0622 0x1d2a03ac59d04fa) (w 0x1d34030807500c6 0x1e0158761000e 0x234c003801d0135 0x1d42003c02b0ec2)))) (q (q (q (w 0x15342ab875d0892 0xae00387570a6e 0x244c3a388c507b9 0x1d84164827d0e92) (w 0x9f411b40618e96 0x1c3a5874d00c7 0x83a015c0610056 0x156411b406187fe)) (q (w 0xb243b0807f84ea 0x852042c0070e9a 0xab40f282070236 0x1d843b182d50c3e) (w 0x1fc4df88db0e8e 0x1d5c3a685591216 0x2143a48275000e 0x39c12d88f4810b))) (q (q (w 0x1d2a046c0e101aa 0xae0158745010a 0x2160c3827301bd 0x282047c5c707e5) (w 0x77c038800f01c2 0x55c02b400f802a 0x1d64007874715da 0x1d243a8801503be)) (q (w 0x225c16484010216 0x23c00f85c70b52 0x1c3a587570bf2 0x2cf2007c02b00e2) (w 0xac007876312fe 0xef456a400f8e96 0x18a00fc3fb04ae 0x1c3a680578a82))))) (q (q (q (q (w 0x3c3b0808f8056 0x32c3d2400f8e96 0x19ac33280930d1e 0x1c9c0268a11008e) (w 0x7bc0f580b1041a 0x7640f082150dba 0x1c3a686ed0386 0x9d40158549001e)) (q (w 0x228c14c874b0e8a 0x1c9c4db874a8127 0x3c003875701c2 0x25443d8744812b) (w 0x1c9c0c3812301d2 0x24c06180e1011a 0x1d2c00780070eae 0x13c08280808127))) (q (q (w 0x48c3a885470092 0x1d140c3808b0252 0x25439381ab03b2 0x1d3406180e1011a) (w 0x3c01580070eae 0x3e04987470e96 0x1d2416480570ec1 0x1c015874d11aa)) (q (w 0x12604987470e96 0x3c02488a30e89 0x7440e486ae801f 0x2dc2cc85030a02) (w 0x1bb43ac8abb0866 0x11741cc853b000e 0x1d7427385f90bda 0x117c230802b001e)))) (q (q (q (w 0x13e047874a8093 0x77c221807b0029 0x11140f184f080f7 0x17d403d81890ea2) (w 0x116c239804907fe 0x3c3ae874b0056 0x1d8430f80070eae 0x70c0284049809e)) (q (w 0x13e07082990856 0x14600785990eb9 0x13c14c891b0119 0x1b442c58486809f) (w 0xf041a283af0d66 0x140c28081d10103 0x1d2c003874d0312 0x1d7401584e70a76))) (q (q (w 0xff44ed408b801e 0x1a8c33580cd0ae6 0x1d643688ae104ba 0x37412b848306e2) (w 0x72419a83c10102 0x122c28185010046 0x1c3ab874d0dda 0xac273853b0bf2)) (q (w 0x22c239800f0eba 0x2612011c04900a2 0x126027829908a2 0x171c0ab8a2b0e4d) (w 0x1243a383390ec2 0x140c3a281c30392 0x14ec37680510916 0xcfc0f2874b09ce)))))) (q (q (q (q (q (w 0xdc400a81df0eb2 0x1d7401580070eae 0x1ea43934015801e 0x13c3a480e10e8e) (w 0xcd422782c90856 0x14043a887450386 0x543ac848b0a06 0x1d84297807b00a2)) (q (w 0x1d2c0038757112a 0x1d7401584e70a76 0x1c9a00ac023001e 0x10ac06180e1010a) (w 0x74400387570e9a 0x140419a85030392 0xac00a84e70a76 0x1263a5800f0eba))) (q (q (w 0x135c1dd809900b1 0x1c9c01b8187024e 0x1c3ab804908a6 0x744280848b0046) (w 0x1d44273853b0a06 0x3c3ae802b0312 0x246a01bc0150e96 0x1d1c027811d08a6)) (q (w 0x187c0038757006e 0x1d1401188950ec2 0x14ec28181c30916 0x540c4875109ce) (w 0x1d2c007875d0056 0x1d5c0c487510a5a 0x542808335000e 0xac273853b0e96)))) (q (q (q (w 0x27fa01bc00f0eba 0x30c0708727030e 0x1c3ab83ff084e 0xeec25383ae8093) (w 0x1c9a027c4d709a6 0x1d5c0be818700aa 0x11140244051800e 0x15b4028804f0eb2)) (q (w 0x74419a8037101a 0x122c28185010e8a 0x1d44273853b0e9a 0x5444a802b0312) (w 0x1d2c007875d0046 0x1d742cc80070eae 0x250c0154007801e 0x3c3ae80070ec6))) (q (q (w 0x1eca003c1410e96 0x3e3a088231276 0x22d40e3830303f1 0x16640e6806f13be) (w 0x8e1698006802b 0x243c5768275028d 0x1fac01387cc8057 0x20e43a1800b0efe)) (q (w 0xde00382cd120e 0x1c00580310871 0x2d41fc400b806e 0x1c48388390fd6) (w 0x1c21c800b0f36 0xc61f182be8017 0x1a00fc363003d 0x294c00b40378926))))) (q (q (q (q (w 0x5e200bc45500d2 0x2cc01a8385117a 0x1a024c28b013e 0x364003404f8336) (w 0x1564698afa80a3 0x1c57d82d3017d 0x3841ea829880b3 0x206072800680f7)) (q (w 0x2163dd83e10f95 0x22e0ca844b0919 0x5b405d811f0229 0x24e0a187ca811f) (w 0x25620086230be9 0x1a04cc1bd0b09 0x76443e409d859a 0x122421240a189ea))) (q (q (w 0x2a051c40108a2 0xefc28340a5897a 0x13340bd40a78776 0xb1c00340ab8866) (w 0x2d625d800a815b 0x1fea05bc137000d 0x17542e883e30b3a 0xa2c216810e8173)) (q (w 0x24dc2dc40bb800a 0x3262288866817f 0x32e01a806b0151 0x65a066c3a30e39) (w 0x17c406040cf8aca 0x3460738a968183 0x64a06bc0e70fb5 0x183432040d9806a)))) (q (q (q (w 0x37e2a8819081b7 0xa2072c5510269 0x180c09c40298176 0x416314800a81ef) (w 0x2a085c6250015 0xc1400541158c4e 0x47617d800a8237 0x2a091c1990015)) (q (w 0x170c0054125860e 0x4a60ad800a824f 0x2a097c5c50015 0x193400541358c9e) (w 0x4de24e80068017 0x43a003c15d000d 0x4a40058079014a 0x29421d403d807a))) (q (q (w 0x4b209cc3ff0886 0xcc4032413d8676 0x38400480130022 0x1fea004c48908a2) (w 0x463be8831087a 0x19608a810b0241 0x2a2a090c01d07ad 0x26fc1f741418842)) (q (w 0x10c2d741438efa 0x145c039822b0706 0x1df401a81dd019e 0x14dc2ab87fb0ab2) (w 0x10e2a0854d1062 0x16bc05e857b0be9 0x77406780730532 0x153441880350a6e))))))) (q (q (q (q (q (q (w 0x10c0fe85570ff6 0x10e2a085590efa 0x4a4085809900f1 0x1ecc16b87ca80e7) (w 0x60c3d94099801e 0x17f40028798817b 0x234c3d740cf8bf6 0x49609282ac828f)) (q (w 0x8c41880ad028d 0x46e08d83dc828f 0x5262a085b51301 0x1640e68275043d) (w 0x4640a3816f0a9a 0xf6085803c82a7 0x86c2eb80970e49 0x155428383410686))) (q (q (w 0x166400840978506 0xdc404b4011828e 0x16640e681190022 0x54c3e58155028e) (w 0x54c2cf8023028e 0x25e0bb87408023 0x22d417e81a50189 0x13420a821513be)) (q (w 0x296400a80c70bfa 0x168c458826911ba 0x5542aa81cd1302 0x51c3db86fd04f2) (w 0x13601d80110e5e 0x174c04b801d02a9 0x1640268011028e 0x2624780088023)))) (q (q (q (w 0x13608a810b01fd 0x31602780510361 0x59a063c1ff0249 0x3fe0a387cb0b46) (w 0x5c00241258046 0xb7c17a4017832a 0x1c1441d83170fbe 0x1440d8813d0f12)) (q (w 0x7413e854d009e 0x46c3d1404f8b46 0x220c00b86130122 0x4f406380050bf6) (w 0x4940088147009e 0x24648583ee809f 0x16c415b411b8f32 0x2cc55983f700f2))) (q (q (w 0xdc419d810f004a 0x54c00b87fa82a7 0x13c067811b018e 0x5e0a381250022) (w 0x1f3c07e80ad0f45 0x1406287890e0a 0x4f40088017085a 0x2fa027c147024a)) (q (w 0x9f4478883b05c2 0x9142a9801d0b32 0x1e6438f80510116 0x1fea002c42d000a) (w 0x5c0278005018a 0xf5c0928011028e 0x220c309810c800b 0x51c1eb801d012e))))) (q (q (q (q (w 0x4d2002c125000a 0x16c413e831105aa 0x26c4484854d0cea 0x160028147024a) (w 0x136408581270015 0x514004819509b6 0x384265805f084a 0x2e00284510022)) (q (w 0x49400bc54d00c5 0x1d040a380050816 0x1092005c00b0e62 0x5a027c0370102) (w 0x51c2d187f70e2a 0x5e00281250816 0x113c21583350259 0x51c01b8081002e))) (q (q (w 0x2b404c4017800a 0x46401b8081023e 0x2e002800b002e 0x1c1d488e306dd) (w 0xb41ae87fb004a 0x2dc214844f066a 0xdc040804f015a 0x31c06080d1028e)) (q (w 0x4400580170f32 0x137a002c023000a 0x1e0528139011e 0x114408580090f71) (w 0x4a409a400981c2 0x274002400b8216 0x110c2478006800b 0x17cc1ff80a8800f)))) (q (q (q (w 0x20c07780788023 0x7940f683e90b62 0x1bf403780e501be 0x1eec2aa88b50f6e) (w 0x262405384e50bce 0x155407284af12ce 0xba00bc01b0b32 0x234408381090b12)) (q (w 0x9d452c80150bfa 0x22bc0e688b10cea 0x5200dc5550b32 0x166437e85d1002e) (w 0x155413c801b095e 0x1640028147039a 0x5e22c83d6802b 0x5a00dc0810531))) (q (q (w 0x2cc55940258b32 0xa640e1863d1162 0x94048802d8f32 0x1ea012c0510b32) (w 0xb2017c1470a9a 0xbc05687b31226 0x3fc13e8051004a 0x140a38599002a)) (q (w 0x960e1801a802b 0x15342cc8017119a 0x5c4708740802f 0x51c002801501fe) (w 0x56425810c800b 0x18c403e85e3029d 0x9ec1ee86f50f22 0x212c18b82d504d6)))))) (q (q (q (q (q (w 0x544eb8187109e 0x2740118004802b 0x3cc0308822800b 0x22140a3401781d2) (w 0x19c002402d800a 0x1600282dd035e 0xbe09980f70f85 0x1ecc17580f7001d)) (q (w 0x160168004801f 0x1e72016c08d0dcd 0x1e62017c783005e 0x3d409f400f801e) (w 0x17e1428130809f 0x45a030c4ff0009 0x19e0028035020a 0x1be04480a1066d))) (q (q (w 0x32c0e081230471 0x1da40a5876480f3 0x77442a812a80f7 0x1ee002860d00f6) (w 0xba041c9b70299 0x1ec0568083054e 0x1be41cf402f813a 0x45a03dc84b0f3a)) (q (w 0x1e0c00a804d809a 0x161c056835700f6 0x27c0ee812b0a2e 0x560028119006a) (w 0x1da43b286f1073d 0x4a42d74015802a 0x4ac28b803f06ae 0x1401a809f03ba)))) (q (q (q (w 0x47c087805500f7 0x20400a803700d6 0x9c1054015800a 0x2740178015015a) (w 0x16c415c8218802b 0x1fec05c80530fda 0x9e0028279006a 0x1c2c0c280b10369)) (q (w 0xaec01380d9002e 0x5e00285590bfa 0x7f420d814109e1 0x1b41ab82990206) (w 0x22f40ee8517051e 0xbe0028035013e 0x9a02ac06f0009 0x208c02a87fb0aba))) (q (q (w 0x1563be87990002 0x15408c82c3001d 0x1eca007c119005e 0x7dc00b85f5020a) (w 0x9c04480a101b2 0x5e0028559006a 0x2d4244840100b9 0x27dc4114055822a)) (q (w 0x2c08b81e505aa 0x1401a810b007a 0xa940f280788017 0x2744003882301e6) (w 0x39c06a870b0016 0x4bc2fe80550532 0x1ecc146811900d6 0x143cc80350586))))) (q (q (q (q (w 0x5c03587fb138a 0xbc3be800f04f2 0x1e00287990232 0x45c411810f082d) (w 0xa3c1ab85af0af6 0x27c0ee812b0a2e 0x1e643e582e3006a 0x1e641718159000a)) (q (w 0xd5c026400b8f96 0x1ec28b828f021e 0x1401a809f03ba 0x1fec0128230801f) (w 0x1df413a801700d6 0x1c3e5800b001e 0x1408c80150f32 0x7640fb85f4800f))) (q (q (w 0x2e515800903c2 0x1cbc007807f0e51 0x12007c40b033a 0x1fc3b24015880a) (w 0x3842b040178f06 0x20a40154025800a 0x102c00b8059010a 0xa94129804e8057)) (q (w 0x7942f280190542 0x1f0c2d880110c62 0x10544c0805f0bea 0x1674425879d00ce) (w 0x17f401a86fd0f76 0x1fc002855904f2 0x2400b840b00b2 0x9400a840b0056)))) (q (q (q (w 0x1cc287803e8023 0x2a0c0648acf0252 0x5401a8067021e 0x384051859d004a) (w 0x5cc0084017800a 0x3e003809d001e 0x28ac21385110521 0x441183ff088e)) (q (w 0x1fec2ae80e107c6 0x1400a877d004a 0x21c0e188fa8003 0x157407080011456) (w 0x543be80250ff6 0x16fc05880028003 0x86c4ef870b0096 0x35c14c81c303b2))) (q (q (w 0x105450985d70b1a 0x9e42ae871f07c6 0x9e4000800b000a 0x1df40708799006a) (w 0x1401287fb002a 0xa0c48983ee8003 0x543be80010f96 0x1c00787990e82)) (q (w 0xe28980048003 0xd22003c5ab0009 0x1841a3400b80c2 0x460ec8004801f) (w 0x1200cc5a90009 0x228c002402b959e 0xf60578004805f 0x1201fcabd0009)))))))) (q (q (q (q (q (q (w 0xd4002404b8112 0x1364678004806b 0x12027c3c70009 0x1924002400d801a) (w 0x17e06c800480bb 0x12014c0290009 0x28400240498092 0x19e05d800480c3)) (q (w 0x12035c0cb0009 0xa402c4005870a 0x3342bd85ae80db 0x18402f81f7000a) (w 0xb2025c05d0096 0x20c036402d81aa 0x42c015405d8096 0x6a02fc0050852))) (q (q (w 0xdc02f8403007a 0x6e01a80550102 0x6a016c0e70059 0x18c397403d80ba) (w 0xf402ac05902ea 0xbc0b9804b0816 0x45407d402d805a 0x3741db403d806a)) (q (w 0xf4009802b091e 0x4a408b806a8027 0x81c02e80130216 0xa42058055006a) (w 0x4e0b9802d0096 0x4dc29b803100c9 0x241e7802b0006 0x7dc002805f0216)))) (q (q (q (w 0x13402c82990022 0xf4014801301c2 0xe01a81730096 0x44004c55f0e15) (w 0x4e070804d0532 0x1f2c02580290285 0x1d04013801a8057 0x12c014877d0086)) (q (w 0xa43be80130056 0x27400187cb0096 0x156403b40018002 0x4e31680008007) (w 0xcac0db80ad0f3d 0x4c3c283290bfa 0x6e2ae89c28027 0x1f9a013c0230001))) (q (q (w 0x4e01380130046 0x1c4024800d0009 0x2540d940058026 0xd400280070032) (w 0x6c3e7400580e2 0x1daa003c325064e 0x1f3c01480031386 0x1cc419283270096)) (q (w 0xe00280130002 0x162fb82c311e5 0x1e12006c0150005 0x1edc006876b152a) (w 0xc8a002c001000a 0x15740e18011008a 0x13413a87cf0532 0x9400a80e100b2))))) (q (q (q (q (w 0x3600180010f6e 0x542002c005013a 0x9413e87cf0b3a 0xc00087e70f6e) (w 0x5c3cf4013813a 0x43f3859d1096 0x4e00980050006 0x234c16181010f41)) (q (w 0x13414c82af0022 0xc00087e701c2 0x60098005023a 0x8c000800d0025) (w 0xe16e87ca8003 0xa002c6b3001d 0x1cb2001c173013a 0x212c056809b003a))) (q (q (w 0x3600083d70b3a 0x184c3ce879f00e9 0xf5c08c80ad0c62 0xc006809d0b3a) (w 0x2443e5400d8002 0x8c0068799013a 0x19c034804e801f 0x7439880748027)) (q (w 0x27404983d702de 0x1f2a000c0010006 0x164008800d0012 0x1340288299013a) (w 0x8c00780010026 0xbc413f81a08003 0x5244d385cf05de 0xe30683d10b6a)))) (q (q (q (w 0x113c01b8081007d 0x16742a080028013 0x1408840038002 0x92402d400592be) (w 0x12d2006c001048e 0x9fc0b5845d047e 0x25dc4ca895104da 0x42ce860d0292)) (q (w 0x1e0038730801f 0x1dd2008c081005d 0x43b5876f003e 0xbcc52280028027) (w 0x18fc006827f0966 0x52400780db11a6 0x1bf42da860d14c2 0xe04e80010bfe))) (q (q (w 0xc006c0230125 0x2740ce801107ae 0xc00881208007 0x2001c09d033a) (w 0x9e401d800f8292 0x50a00ac09d0ed2 0x5413e8023001e 0x27402040038006)) (q (w 0x1df200ac8e1001f 0x3c4878017805e 0x184c09d807c8033 0x15a00dc0010bc2) (w 0x1cc4007801d8816 0x1d0200fc001002a 0x5600a801f0046 0x17e4009887f0ecd)))))) (q (q (q (q (w 0x2aa009c0010a8a 0x18cc2d380f101da 0x184c42589a501a6 0x162c38287a30fe6) (w 0x42fc89d5121e 0x3ac15e839c803f 0x1aa414a884b0c66 0x8fc335807d0036)) (q (w 0xe40f880e3072e 0x8c40d480331332 0x27540bf801f00a6 0x9d448788db008e) (w 0x442a28013000e 0x47c20585f90b16 0x2b400180090102 0x40078015006e))) (q (q (w 0xdf41dd800a800f 0x38c359804706f6 0x151c38f8019134a 0x14c007827506c6) (w 0x208c017877d0002 0x47c00387fb0f66 0xdc00480ad0046 0x1e00a840b0102)) (q (w 0x5404b87310039 0x1e000800f000e 0x243c46d81810035 0x151c1f2802f0e52) (w 0x30c01080f9000a 0x11f44f5893d12ca 0x1ba439883d70006 0x3c2fc80070242)))) (q (q (q (w 0x58c08940038002 0x9f42ce88f10622 0x48437480010a82 0x34001800f000e) (w 0x464001c09d000e 0xc5c26787de800b 0x9f42ce85410c6a 0x274316814d0002)) (q (w 0x260e18530800f 0x2005c5410001 0xa000c0050226 0x5bc0d7400380a2) (w 0xc0038016800b 0x3e001802e801b 0x20a43be859d0001 0xc440b1800d001e))) (q (q (w 0x1413e800b062e 0x243c0b18000801b 0x1a5c2ce8311000e 0x1413e800b001a) (w 0xa6400480bc8003 0x9f400580ad0622 0x4001800d000a 0x46)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h64 h89 h90 h92 h94 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481723 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,Z950,(R u121 Z2096 121),(R u57 Z3011 57)⟩,⟨(R u71 Z319 71),Z1199,Z2346,Z3380⟩,⟨Z522,Z1590,(R (R Z2562 u58 58) u178 178),Z3913⟩,⟨Z768,Z1845,(R u101 Z2740 101),Z4034⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1000,Z2161,(R u121 Z3136 121)⟩,⟨(R u71 Z363 71),(R (R Z1363 u28 28) u155 155),Z2379,Z3496⟩,⟨Z557,(R Z1657 u92 92),Z2607,Z3936⟩,⟨Z802,(R u37 Z1885 37),Z2770,Z4052⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u22 Z1100 22) u30 30) u150 150),(R Z2222 u123 123),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z436 u89 89),(R Z1499 u89 89),Z2418,Z3665⟩,⟨(R Z596 u92 92),Z1729,(R u60 (R u56 Z2652 56) 60),Z3958⟩,⟨(R Z859 u89 89),(R u37 Z1910 37),Z2843,Z4070⟩⟩,⟨⟨Z183,(R u71 Z1172 71),(R u37 Z2284 37),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u90 Z482 90),Z1559,Z2486,Z3825⟩,⟨(R u7 Z710 7),Z1765,Z2677,(R Z3978 u14 14)⟩,⟨(R u90 Z910 90),(R u56 Z2025 56),(R u57 Z2923 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨(R u71 Z328 71),Z1213,Z2356,Z3386⟩,⟨Z529,Z1598,Z2568,Z3919⟩,⟨Z778,Z1859,(R u56 Z2754 56),Z4038⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1018 u92 92),(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨(R u71 Z368 71),Z1384,Z2386,Z3519⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R Z2618 u179 179),Z3940⟩,⟨Z809,(R u101 Z1891 101),Z2784,Z4056⟩⟩,⟨⟨Z156,(R u7 Z1137 7),Z2254,Z3245⟩,⟨(R (R Z461 u14 14) u26 26),(R u94 (R u90 Z1533 90) 94),Z2435,Z3689⟩,⟨(R (R Z621 u5 5) u14 14),Z1737,(R u60 Z2656 60),(R Z3964 u14 14)⟩,⟨(R u22 Z871 22),(R u101 Z1936 101),(R Z2856 u120 120),Z4074⟩⟩,⟨⟨Z187,(R u22 Z1183 22),(R u101 Z2316 101),Z3319⟩,⟨Z493,Z1565,(R u57 Z2493 57),Z3895⟩,⟨(R u7 Z723 7),Z1799,(R (R Z2695 u120 120) u124 124),Z3984⟩,⟨Z919,(R u56 Z2031 56),(R u57 Z2927 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u7 Z336 7),(R u57 Z1251 57),Z2367,Z3413⟩,⟨Z540,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2583,Z3923⟩,⟨Z788,Z1868,(R u22 Z2760 22),Z4042⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u22 Z1028 22),(R (R Z2191 u44 44) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z387,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2394,Z3633⟩,⟨Z577,(R u101 (R u65 Z1703 65) 101),(R Z2644 u123 123),Z3946⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2806,Z4060⟩⟩,⟨⟨Z160,(R u7 Z1148 7),Z2262,(R Z3260 u123 123)⟩,⟨Z470,(R u94 Z1542 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨(R Z649 u69 69),Z1752,(R u56 Z2660 56),(R Z3968 u14 14)⟩,⟨(R u22 Z883 22),(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u56 Z1189 56),Z2325,Z3324⟩,⟨Z500,Z1572,(R u121 Z2516 121),Z3899⟩,⟨(R u71 Z740 71),Z1818,(R u37 Z2710 37),Z3988⟩,⟨Z926,Z2055,(R u121 Z2940 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z995 u28 28) u148 148),Z2145,(R u57 Z3118 57)⟩,⟨(R u7 Z341 7),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2371,Z3443⟩,⟨Z546,(R u94 Z1634 94),(R Z2592 u122 122),Z3927⟩,⟨Z796,(R u37 Z1875 37),(R u56 (R u22 Z2766 22) 56),Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4167,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1073 u69 69) u86 86),(R Z2217 u123 123),(R u94 Z3200 94)⟩,⟨(R Z410 u137 137),(R (R Z1469 u30 30) u157 157),Z2408,Z3645⟩,⟨Z587,Z1724,(R u56 Z2648 56),Z3951⟩,⟨(R u65 Z843 65),Z1905,(R u56 Z2815 56),Z4066⟩⟩,⟨⟨Z164,(R u71 Z1163 71),(R Z2274 u124 124),Z3294⟩,⟨(R u90 Z478 90),Z1555,Z2465,Z3756⟩,⟨(R u94 Z688 94),Z1758,(R u60 (R u56 Z2665 56) 60),(R Z3972 u14 14)⟩,⟨(R u90 Z899 90),(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z4087⟩⟩,⟨⟨(R u7 Z314 7),(R u56 (R u22 Z1195 22) 56),Z2335,Z3351⟩,⟨Z514,Z1585,(R u121 Z2529 121),Z3907⟩,⟨(R u71 Z748 71),(R (R Z1839 u44 44) u164 164),(R u101 Z2732 101),Z3993⟩,⟨Z943,(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4116,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u121 Z2100 121),(R u57 Z3012 57)⟩,⟨(R u71 Z320 71),(R u56 Z1200 56),(R Z2351 u14 14),Z3382⟩,⟨Z523,Z1591,(R (R Z2563 u58 58) u178 178),Z3914⟩,⟨Z775,Z1848,(R u101 Z2742 101),Z4035⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4145,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1002,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨(R u71 Z365 71),(R (R Z1364 u28 28) u155 155),Z2380,Z3501⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1659,Z2613,Z3937⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),(R u22 Z2771 22),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u22 Z1102 22) u30 30) u150 150),Z2250,(R (R Z3234 u64 64) u191 191)⟩,⟨Z440,(R u94 (R u90 Z1527 90) 94),Z2427,Z3666⟩,⟨(R Z597 u92 92),Z1732,(R u56 Z2653 56),Z3959⟩,⟨Z864,(R u37 Z1911 37),Z2847,Z4071⟩⟩,⟨⟨Z184,(R u71 Z1174 71),(R u37 Z2285 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u90 Z483 90),Z1560,Z2487,Z3854⟩,⟨(R u7 Z713 7),Z1773,Z2683,(R Z3979 u14 14)⟩,⟨(R Z913 u86 86),(R u56 Z2028 56),(R u57 Z2924 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,Z2117,Z3105⟩,⟨(R u71 Z330 71),Z1225,Z2361,Z3388⟩,⟨Z531,Z1603,Z2573,Z3920⟩,⟨(R Z780 u14 14),Z1865,(R u56 Z2755 56),Z4039⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1020 u92 92),(R Z2169 u122 122),Z3155⟩,⟨(R u71 Z369 71),(R (R Z1388 u89 89) u92 92),Z2388,Z3610⟩,⟨Z573,(R u37 (R u1 Z1678 1) 37),(R Z2619 u179 179),Z3943⟩,⟨Z811,(R u101 Z1892 101),Z2796,Z4057⟩⟩,⟨⟨Z157,(R u7 Z1139 7),Z2256,Z3247⟩,⟨(R (R Z465 u14 14) u26 26),(R u94 Z1536 94),Z2437,Z3691⟩,⟨Z626,Z1749,Z2657,(R Z3965 u14 14)⟩,⟨(R u22 Z876 22),(R u101 Z1937 101),(R u56 Z2862 56),Z4077⟩⟩,⟨⟨Z188,(R u22 Z1184 22),(R u101 Z2317 101),Z3321⟩,⟨Z496,Z1566,(R u57 Z2497 57),Z3896⟩,⟨(R u7 Z725 7),Z1813,(R (R Z2698 u120 120) u124 124),Z3985⟩,⟨Z921,Z2033,(R u57 Z2928 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4132,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z991 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u7 Z338 7),(R u57 Z1253 57),Z2368,Z3417⟩,⟨Z541,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2588 u122 122),Z3924⟩,⟨Z790,Z1869,(R u22 Z2762 22),Z4043⟩⟩,⟨⟨⟨Z88,Z4157,Z88,Z88⟩,(R u22 Z1032 22),(R (R Z2193 u44 44) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z389 1),(R (R Z1392 u92 92) u123 123),Z2401,Z3635⟩,⟨Z579,(R u101 (R u65 Z1704 65) 101),(R Z2645 u123 123),Z3947⟩,⟨(R u1 Z830 1),(R u101 Z1899 101),(R u56 Z2807 56),Z4063⟩⟩,⟨⟨Z161,(R u7 Z1149 7),Z2264,(R Z3262 u123 123)⟩,⟨(R u90 Z472 90),(R u94 (R u90 Z1545 90) 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨(R Z651 u69 69),Z1753,(R u60 Z2661 60),(R Z3969 u14 14)⟩,⟨(R Z888 u26 26),(R u37 (R u7 Z1971 7) 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1191 56),Z2329,Z3325⟩,⟨Z503,Z1574,(R u121 Z2519 121),Z3900⟩,⟨(R u71 Z742 71),Z1819,(R u37 Z2714 37),Z3990⟩,⟨Z935,Z2064,(R u121 Z2942 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z996 u28 28) u148 148),Z2152,(R u57 Z3123 57)⟩,⟨(R u7 Z342 7),Z1341,Z2372,Z3449⟩,⟨Z547,(R u94 Z1636 94),(R Z2593 u122 122),Z3928⟩,⟨Z797,(R u37 Z1876 37),(R u56 Z2767 56),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u22 Z1083 22),(R Z2219 u123 123),(R Z3205 u122 122)⟩,⟨(R u65 Z415 65),(R (R Z1470 u30 30) u157 157),Z2411,Z3651⟩,⟨(R Z593 u92 92),Z1726,(R u60 Z2649 60),Z3952⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),Z2817,Z4067⟩⟩,⟨⟨Z178,(R u71 Z1167 71),Z2276,Z3300⟩,⟨Z479,Z1556,Z2477,Z3757⟩,⟨(R u94 Z694 94),Z1760,(R u56 Z2666 56),(R Z3973 u14 14)⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),Z4088⟩⟩,⟨⟨(R u7 Z315 7),(R u22 Z1196 22),Z2340,Z3352⟩,⟨Z515,Z1586,(R u121 Z2532 121),Z3908⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u164 164),(R u101 Z2734 101),Z3994⟩,⟨Z945,(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨(R u71 Z321 71),(R u56 Z1201 56),(R Z2353 u14 14),Z3384⟩,⟨Z525,Z1592,(R (R Z2565 u58 58) u178 178),Z3915⟩,⟨Z776,Z1855,Z2748,Z4036⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4146,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1006,(R Z2166 u122 122),(R u121 Z3142 121)⟩,⟨(R u71 Z366 71),(R (R Z1365 u28 28) u155 155),Z2382,Z3505⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R Z2615 u179 179),Z3938⟩,⟨Z804,(R u101 Z1889 101),(R u22 Z2772 22),Z4054⟩⟩,⟨⟨Z141,Z1129,Z2251,(R (R Z3235 u64 64) u191 191)⟩,⟨Z444,(R u94 Z1529 94),Z2430,Z3668⟩,⟨(R Z598 u92 92),Z1734,(R u56 Z2654 56),(R Z3960 u14 14)⟩,⟨(R u22 Z865 22),(R u37 Z1913 37),Z2850,Z4072⟩⟩,⟨⟨Z185,(R u71 Z1175 71),(R u37 Z2291 37),Z3317⟩,⟨(R u90 Z485 90),Z1562,Z2488,Z3866⟩,⟨(R u7 Z714 7),Z1787,Z2689,Z3982⟩,⟨Z917,Z2029,(R u57 Z2925 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,Z2126,(R u57 Z3106 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1248 57),Z2362,Z3390⟩,⟨Z535,Z1606,Z2577,Z3921⟩,⟨(R Z782 u14 14),Z1866,(R u56 (R u22 Z2757 22) 56),Z4040⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1021 u92 92),Z2170,Z3158⟩,⟨(R u71 Z370 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2389,Z3613⟩,⟨Z574,(R u101 (R u65 Z1692 65) 101),(R Z2641 u123 123),Z3944⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R (R Z2802 u86 86) u120 120),Z4058⟩⟩,⟨⟨Z158,(R u7 Z1143 7),Z2258,(R Z3258 u123 123)⟩,⟨Z467,(R u94 (R u90 Z1538 90) 94),Z2439,Z3696⟩,⟨Z637,Z1750,(R u60 (R u56 Z2658 56) 60),(R Z3966 u14 14)⟩,⟨(R u22 Z877 22),(R u101 Z1938 101),(R u56 Z2863 56),Z4078⟩⟩,⟨⟨Z189,(R u56 (R u22 Z1186 22) 56),(R u101 Z2320 101),Z3322⟩,⟨Z497,Z1569,(R u57 Z2499 57),(R Z3897 u14 14)⟩,⟨(R u71 Z736 71),Z1814,Z2700,Z3986⟩,⟨Z922,Z2048,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u7 Z339 7),(R u57 Z1254 57),Z2369,Z3424⟩,⟨Z544,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3925⟩,⟨Z791,Z1870,(R u56 Z2764 56),Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4160,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1049 u5 5),(R (R Z2194 u44 44) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z398 1),(R (R Z1393 u89 89) u123 123),Z2404,Z3639⟩,⟨Z581,Z1712,(R Z2646 u123 123),Z3948⟩,⟨(R Z833 u145 145),(R u101 Z1901 101),(R u56 Z2811 56),Z4064⟩⟩,⟨⟨Z162,(R u71 Z1158 71),Z2267,(R Z3263 u123 123)⟩,⟨(R u90 Z476 90),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u94 Z681 94),Z1754,(R u60 Z2662 60),(R Z3970 u14 14)⟩,⟨(R u90 Z892 90),(R u37 (R u7 Z1973 7) 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4085⟩⟩,⟨⟨(R u7 Z305 7),(R u22 Z1193 22),Z2330,Z3327⟩,⟨Z509,Z1579,(R u121 Z2523 121),Z3905⟩,⟨(R u71 Z745 71),Z1825,(R Z2722 u181 181),Z3991⟩,⟨Z938,(R u57 Z2067 57),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4140,(R u1 Z41 1),(R u1 Z41 1)⟩,Z997,Z2154,(R u57 Z3124 57)⟩,⟨(R u7 Z343 7),Z1358,Z2373,Z3469⟩,⟨Z548,Z1641,Z2594,Z3930⟩,⟨Z799,(R u37 Z1879 37),(R u56 (R u22 Z2768 22) 56),Z4050⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u22 Z1097 22) u30 30) u150 150),(R Z2220 u123 123),Z3231⟩,⟨(R u65 Z422 65),(R (R Z1472 u30 30) u157 157),Z2414,Z3661⟩,⟨Z594,Z1727,Z2650,Z3954⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2824,Z4068⟩⟩,⟨⟨Z180,(R u71 Z1169 71),(R u37 Z2278 37),Z3306⟩,⟨(R u90 Z480 90),Z1557,Z2482,Z3823⟩,⟨Z700,Z1761,(R u60 Z2667 60),(R Z3974 u14 14)⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z4089⟩⟩,⟨⟨(R u7 Z316 7),(R u56 (R u22 Z1197 22) 56),Z2341,Z3359⟩,⟨Z519,Z1588,Z2537,Z3909⟩,⟨Z758,(R (R Z1843 u44 44) u164 164),(R u101 Z2736 101),Z3997⟩,⟨Z947,(R u57 Z2080 57),(R u60 (R u57 Z3003 57) 60),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨(R u71 Z327 71),(R u56 Z1202 56),(R Z2354 u14 14),Z3385⟩,⟨Z526,Z1597,(R (R Z2567 u58 58) u178 178),Z3916⟩,⟨Z777,Z1858,Z2753,Z4037⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1017 u92 92),(R Z2167 u122 122),(R u121 Z3143 121)⟩,⟨(R u71 Z367 71),(R (R Z1366 u28 28) u155 155),Z2383,Z3506⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R Z2616 u179 179),(R Z3939 u14 14)⟩,⟨Z808,(R u101 Z1890 101),(R u22 Z2773 22),Z4055⟩⟩,⟨⟨Z155,(R u7 Z1135 7),Z2253,(R (R Z3236 u64 64) u191 191)⟩,⟨Z455,(R u94 (R u90 Z1532 90) 94),Z2432,Z3670⟩,⟨Z618,Z1735,(R u60 Z2655 60),(R Z3963 u14 14)⟩,⟨Z868,(R u101 Z1932 101),(R Z2855 u120 120),Z4073⟩⟩,⟨⟨Z186,Z1182,(R u101 Z2304 101),Z3318⟩,⟨(R u90 Z486 90),Z1563,(R u57 Z2490 57),Z3868⟩,⟨(R u7 Z722 7),Z1788,(R (R Z2694 u120 120) u124 124),Z3983⟩,⟨Z918,(R u56 Z2030 56),(R u57 Z2926 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z334,(R u57 Z1250 57),Z2366,Z3412⟩,⟨Z538,Z1614,Z2579,Z3922⟩,⟨Z785,Z1867,Z2758,Z4041⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1022 u92 92),Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z386,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2392,Z3632⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),(R Z2642 u123 123),Z3945⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),(R (R Z2803 u86 86) u120 120),Z4059⟩⟩,⟨⟨Z159,(R u7 Z1146 7),Z2260,(R Z3259 u123 123)⟩,⟨(R u90 Z469 90),(R u94 (R u90 Z1539 90) 94),Z2450,Z3742⟩,⟨(R Z647 u69 69),Z1751,(R u56 Z2659 56),(R Z3967 u14 14)⟩,⟨Z880,(R u101 Z1939 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4079⟩⟩,⟨⟨Z190,Z1187,(R u101 Z2322 101),Z3323⟩,⟨Z499,Z1571,(R u57 Z2503 57),(R Z3898 u14 14)⟩,⟨(R u71 Z739 71),Z1817,(R u37 Z2703 37),Z3987⟩,⟨Z924,Z2050,(R u121 Z2939 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z994 u28 28) u148 148),Z2144,(R u57 Z3117 57)⟩,⟨(R u7 Z340 7),(R u94 (R u90 Z1331 90) 94),Z2370,Z3427⟩,⟨Z545,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2591 u122 122),Z3926⟩,⟨Z795,(R u37 Z1873 37),(R u56 Z2765 56),Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4161,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1070 u69 69) u86 86),(R (R Z2195 u44 44) u171 171),(R u94 Z3199 94)⟩,⟨(R u1 Z401 1),Z1447,Z2406,Z3644⟩,⟨Z583,Z1723,Z2647,Z3949⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u56 Z2813 56),Z4065⟩⟩,⟨⟨Z163,(R u71 Z1161 71),(R Z2270 u124 124),Z3293⟩,⟨Z477,Z1554,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u94 Z686 94),Z1755,(R u60 (R u56 Z2664 56) 60),(R Z3971 u14 14)⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R u7 Z306 7),(R u22 Z1194 22),Z2332,Z3328⟩,⟨Z512,Z1584,(R u121 Z2525 121),Z3906⟩,⟨(R u71 Z746 71),Z1831,(R u101 Z2729 101),Z3992⟩,⟨Z940,(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,Z999,Z2158,(R u121 Z3132 121)⟩,⟨(R u7 Z344 7),(R (R Z1362 u28 28) u155 155),Z2374,Z3472⟩,⟨Z551,(R u94 Z1647 94),Z2606,Z3935⟩,⟨Z801,(R u37 Z1880 37),(R u56 (R u22 Z2769 22) 56),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u22 Z1098 22) u30 30) u150 150),(R Z2221 u123 123),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u94 Z1475 94),Z2415,Z3663⟩,⟨(R Z595 u92 92),Z1728,Z2651,Z3955⟩,⟨(R u65 Z853 65),(R u37 Z1908 37),Z2832,Z4069⟩⟩,⟨⟨Z181,(R u71 Z1171 71),(R u37 Z2281 37),(R (R Z3311 u120 120) u124 124)⟩,⟨Z481,Z1558,Z2484,Z3824⟩,⟨(R u7 Z707 7),Z1763,Z2676,(R Z3975 u14 14)⟩,⟨Z906,Z2011,(R u57 Z2922 57),Z4090⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 (R u22 Z1198 22) 56),Z2343,Z3372⟩,⟨Z520,Z1589,Z2541,Z3910⟩,⟨Z764,(R (R Z1844 u44 44) u164 164),(R u101 Z2738 101),Z3998⟩,⟨Z948,(R u121 Z2093 121),(R u57 Z3010 57),Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
