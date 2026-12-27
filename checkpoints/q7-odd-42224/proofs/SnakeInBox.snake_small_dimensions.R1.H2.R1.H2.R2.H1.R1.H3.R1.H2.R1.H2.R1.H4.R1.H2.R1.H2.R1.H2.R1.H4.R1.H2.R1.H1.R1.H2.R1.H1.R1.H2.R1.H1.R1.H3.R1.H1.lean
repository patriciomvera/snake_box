import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650862661696) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 14832738445) (lf 9445881518900173848766)) (node (lf 5436088337) (lf 3691405347) (lf 68725987057693) (lf 3408193)) (node (lf 32437673631771) (lf 94902964506261946789871642) (lf 16175128777) (lf 10201653272)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 1666398938913718322) (lf 100067101294636))) (node (node (node (lf 10000375941) (lf 13893173320) (lf 10000375941) (lf 10000375941)) (lf 792728653582860428) (lf 132506252353737) (lf 3162371)) (node (lf 10403111059) (lf 11363464596172608782372) (lf 1135028616763637916) (lf 3178833)) (node (lf 51129505521691) (lf 33539064504365) (lf 16040943787) (lf 688135)) (node (lf 1351717) (lf 9445602264933327044768) (lf 16980549813) (lf 105565196386356))) (node (node (node (lf 10268844169) (lf 15435874383) (lf 10268844169) (lf 10268844169)) (lf 12819226795) (lf 1108007568553951430) (lf 3260687)) (node (lf 99516071190661) (lf 11437260579666835849238) (lf 6510321697) (lf 3424615)) (node (lf 1302559) (lf 1564735) (lf 132507057823917) (lf 100065759117336)) (node (lf 15369347237) (lf 1026932878649893058) (lf 8523833403) (lf 12214460470))) (node (node (node (lf 918820095555379332) (lf 16107880534) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460909) (lf 794649) (lf 3522861)) (node (lf 6715326495144419672198) (lf 3825655833) (lf 7181475939) (lf 3187075)) (node (lf 35736342732825) (lf 106115691372703) (lf 9372026984762365821102) (lf 94568469331996)) (node (lf 1368229) (lf 1794253) (lf 1153060609606975724) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 688195) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 778319) (lf 141304359002305)) (node (lf 11879456905) (lf 12282405043) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 10404368998033204142098) (lf 94905178115550791936065562) (lf 1974501) (lf 12080021511)) (node (lf 8265006124671624773776) (lf 35738356228129) (lf 2007251) (lf 109962706092076))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062944631225090188) (lf 8855446076609906966728) (lf 3227907)) (node (lf 46732801122323) (lf 11363464596172608667668) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 68726792478765) (lf 15033491552)) (node (lf 29140078338053) (lf 1614019) (lf 17114783927) (lf 13893009460))) (node (node (node (lf 7379382255801213173892) (lf 16913129596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 1108007568553853078) (lf 3227927)) (node (lf 810733704834072708) (lf 100617327796375) (lf 123710025212065) (lf 3285391)) (node (lf 6375612447) (lf 69823350956091) (lf 139104127393965) (lf 13087473688)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 16980598971) (lf 125356540198966))) (node (node (node (lf 647199) (lf 16107962464) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 6241869851) (lf 3391797)) (node (lf 88520954929301) (lf 11511056563710617616408) (lf 8634112179769926238370) (lf 3416479)) (node (lf 88521357631641) (lf 105015911309487) (lf 17248952559) (lf 105563585773596)) (node (lf 1368201) (lf 1925315) (lf 1153060609204256988) (lf 139650460008506)))) (node (node (node (node (lf 1335443) (lf 15301640259) (lf 1335443) (lf 1335443)) (lf 90671650296583557193433100) (lf 1827023) (lf 141304224686305)) (node (lf 1204243) (lf 12550856883) (lf 139103053766813) (lf 3342663)) (node (lf 120409073885339) (lf 1126004372998078618) (lf 7449976939) (lf 12483354682)) (node (lf 3422904355) (lf 106115691389105) (lf 2023635) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 139651399532616) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 5704933395) (lf 3350935)) (node (lf 46732801187861) (lf 1098979476296319124) (lf 123710025162911) (lf 3318163)) (node (lf 88521223348365) (lf 68723839311925) (lf 68726792233005) (lf 1966087)) (node (lf 10773348923200854310916) (lf 1613893) (lf 3080248) (lf 126455917625396))) (node (node (node (lf 24740957888517) (lf 15301640276) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 712777) (lf 3522845)) (node (lf 84023517438318590189256710) (lf 9076653869361651925142) (lf 141302345474209) (lf 3391859)) (node (lf 12819112095) (lf 69823216705591) (lf 69826438291503) (lf 10201235480)) (node (lf 56628540203047) (lf 936859236700815496) (lf 16846250171) (lf 139650191573046))) (node (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 16174686353) (lf 14832853147) (lf 3359031)) (node (lf 88520954912905) (lf 12953526455) (lf 13134568224772871192612) (lf 3359103)) (node (lf 123705863954585) (lf 140200551866527) (lf 16175177937) (lf 13892812828)) (node (lf 1400875) (lf 7315497029) (lf 1720444884832075838) (lf 12885549120)))) (node (node (node (node (lf 2483200005) (lf 1966275) (lf 2483200005) (lf 2483200005)) (lf 95119232770189) (lf 123709085556937) (lf 1157564759124345056)) (node (lf 3422773267) (lf 12550824083) (lf 139103053652125) (lf 3260747)) (node (lf 981871590655615122) (lf 35738222026805) (lf 16040960235) (lf 13422362631)) (node (lf 15235063971) (lf 869299194036617376) (lf 1859763) (lf 138550008840236))) (node (node (node (lf 84122371432581) (lf 14362992726) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 5704933445) (lf 3383707)) (node (lf 99516071190675) (lf 1499191) (lf 9371954918371161129118) (lf 3391845)) (node (lf 990879889489084564) (lf 33538661785629) (lf 132507057873069) (lf 17046757502)) (node (lf 99517413499043) (lf 55531042086981) (lf 8389615707) (lf 105565330604086))) (node (node (node (lf 112711552868493) (lf 17046683732) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 696393) (lf 3162407)) (node (lf 100615985504407) (lf 1515577) (lf 9445746397716005126304) (lf 3408249)) (node (lf 12819095703) (lf 106115691405487) (lf 132507192058031) (lf 126454038577176)) (node (lf 12282355879) (lf 876635) (lf 1711436586065690684) (lf 12482895930))) (node (node (node (lf 1433759) (lf 16913399932) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 68725987057755) (lf 3391803)) (node (lf 828746454143238280) (lf 106115288703129) (lf 1612345298024710182) (lf 3473791)) (node (lf 123705863938201) (lf 9371810785588751548590) (lf 9445818464107209818288) (lf 126454307012636)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 9445881521099734106334) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 15906480269) (lf 9408965512754617893054)) (node (lf 10805715085) (lf 3691405331) (lf 68725718556749) (lf 3440961)) (node (lf 32437539397651) (lf 94905178124558541550665770) (lf 1974503) (lf 10470088732)) (node (lf 123705863905425) (lf 1581121) (lf 2023669) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 13422461000) (lf 11074117765) (lf 11074117765)) (lf 1062946280693907620) (lf 123709085524113) (lf 3187075)) (node (lf 7748434236364146507923) (lf 11363464596172608782356) (lf 1135030266232406172) (lf 3178845)) (node (lf 51129237069845) (lf 33539064504349) (lf 9224444023324234498218) (lf 1106004)) (node (lf 29140078338083) (lf 1153027619828400288) (lf 16443547829) (lf 13087703092))) (node (node (node (lf 110511187435657) (lf 1966159) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 999917328870719638) (lf 3293455)) (node (lf 99516339626117) (lf 11437260579116744491030) (lf 12986944728738600452128) (lf 3457383)) (node (lf 2214846491) (lf 35738356244535) (lf 139104396091597) (lf 102264782405656)) (node (lf 12148056197) (lf 1630279) (lf 17114833147) (lf 13893025846))) (node (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 598041) (lf 3178801)) (node (lf 7895918115861830975622) (lf 4362543157) (lf 6778806307) (lf 3219847)) (node (lf 35736342732817) (lf 140200686117047) (lf 9372022478413690945710) (lf 98966515908636)) (node (lf 11879637129) (lf 1925325) (lf 1153060609606975708) (lf 126456320278586)))) (node (node (node (node (lf 1597573) (lf 1597524) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 909391) (lf 141304358904033)) (node (lf 11879587985) (lf 12550840499) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 102815008792731) (lf 105015911211163) (lf 1876169) (lf 12080701492)) (node (lf 1335331) (lf 11806208975238779568176) (lf 2007219) (lf 11543371820))) (node (node (node (lf 188423) (lf 126457259802696) (lf 188423) (lf 188423)) (lf 1062946280693858444) (lf 8855378520966094717072) (lf 3252619)) (node (lf 29139004497941) (lf 134702322458773) (lf 123710025195735) (lf 3244383)) (node (lf 85837127663781805736230924) (lf 68723570860061) (lf 68726792429645) (lf 15301640199)) (node (lf 55528894341157) (lf 1630403) (lf 16577781975) (lf 12080283700))) (node (node (node (lf 1155085) (lf 17046683727) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 5839167561) (lf 3162395)) (node (lf 1237015) (lf 105015642742935) (lf 123710025113761) (lf 3309935)) (node (lf 6375596059) (lf 69823350956087) (lf 9298240007368016167116) (lf 109961363914776)) (node (lf 125905692565637) (lf 8486466157489704943750) (lf 17114816747) (lf 126456051843126))) (node (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 6376087579) (lf 3424565)) (node (lf 84122774184073) (lf 106115288719541) (lf 1603340847750594628) (lf 3441021)) (node (lf 106113677910173) (lf 105015911309471) (lf 16175194321) (lf 13087506460)) (node (lf 1351817) (lf 1925339) (lf 2089087) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 1958095) (lf 141304224686273)) (node (lf 1543675923) (lf 12282388643) (lf 139103322218701) (lf 3162443)) (node (lf 102815008776339) (lf 1126004372998013082) (lf 7315742763) (lf 12885426183)) (node (lf 11208532131) (lf 141300197744825) (lf 2023603) (lf 123156845821996))) (node (node (node (lf 1237127) (lf 688207) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 14698602707) (lf 3416479)) (node (lf 46732801122309) (lf 9002839869819446395028) (lf 140202833862815) (lf 3342687)) (node (lf 121506840682645) (lf 35738221912093) (lf 13429720636300764741676) (lf 1966215)) (node (lf 11611185315) (lf 55530505183301) (lf 2056315) (lf 16107601972))) (node (node (node (lf 42334217805837) (lf 15435874388) (lf 42334217805837) (lf 42334217805837)) (lf 1369121227842879504) (lf 712729) (lf 3178785)) (node (lf 87421443301523) (lf 9076626847213796245654) (lf 1153045214564942032) (lf 3424627)) (node (lf 10671579287) (lf 69823216705583) (lf 13503516619794991923246) (lf 117657945423896)) (node (lf 10846928735012479320070) (lf 647245) (lf 16846119099) (lf 105565599039546))) (node (node (node (lf 1433745) (lf 16108011622) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 14967070875) (lf 3408183)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 1892455) (lf 3383707)) (node (lf 123708011454623) (lf 140200551833775) (lf 16175177905) (lf 10469670940)) (node (lf 32438613270563) (lf 7315628109) (lf 1720444884831944766) (lf 13893107776)))) (node (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (lf 130303739125925) (lf 132506252353741) (lf 1157564759124345024)) (node (lf 10134659219) (lf 1482805) (lf 1135030266232520908) (lf 3293515)) (node (lf 981886983952621714) (lf 35738222026797) (lf 16846266603) (lf 13422878792)) (node (lf 11476983971) (lf 1153027620231119024) (lf 1728691) (lf 139649520484396))) (node (node (node (lf 9731907717) (lf 15033172047) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 6241820693) (lf 3162383)) (node (lf 99516339626131) (lf 31339772796967) (lf 9371950412022486253726) (lf 3424613)) (node (lf 990879889489084556) (lf 68723570810925) (lf 139104127639781) (lf 85772107743256)) (node (lf 125905692565667) (lf 46734412128261) (lf 8389615675) (lf 12214362166))) (node (node (node (lf 95118293049477) (lf 123159664394326) (lf 95118293049477) (lf 95118293049477)) (lf 12953460911) (lf 696345) (lf 3195179)) (node (lf 118208171548823) (lf 35737953558581) (lf 1153045214564843680) (lf 3424633)) (node (lf 14966841503) (lf 106115691405471) (lf 140203907735727) (lf 16107372568)) (node (lf 15503646887) (lf 12175328519692063703106) (lf 1711436586065559612) (lf 13893058618))) (node (node (node (lf 927837191354318982) (lf 17047617662) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 68725718605909) (lf 3522875)) (node (lf 828750302635278472) (lf 12416622745) (lf 15503777959) (lf 3506559)) (node (lf 106113677893777) (lf 9371810785588751548574) (lf 1007715) (lf 16107405340)) (node (lf 96218878664867) (lf 14027432077) (lf 9445881521099734106302) (lf 126456722931776))))) (node (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (lf 102816082649251) (lf 663631) (lf 141304359002353)) (node (lf 14026940557) (lf 3959840803) (lf 68725718556701) (lf 3506497)) (node (lf 50029725442067) (lf 94905178124558541550665754) (lf 1892553) (lf 11543085063)) (node (lf 123708011454617) (lf 35738356260921) (lf 2056437) (lf 105564659515436))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 132505178546321) (lf 3195139)) (node (lf 1220629) (lf 11363446580124630417428) (lf 1826911) (lf 3244381)) (node (lf 51129505521685) (lf 68723570860085) (lf 1941613) (lf 14362001415)) (node (lf 55528357404707) (lf 565315) (lf 17114783975) (lf 109963242962996))) (node (node (node (lf 13490069641) (lf 1966287) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 1108007568553951382) (lf 3326223)) (node (lf 702645114753925252) (lf 105015642841255) (lf 123710025212113) (lf 3309933)) (node (lf 2214846487) (lf 35738356244527) (lf 139104396091565) (lf 105563317338136)) (node (lf 15369412773) (lf 98530627489893313900199942) (lf 16980599019) (lf 12214501430))) (node (node (node (lf 647185) (lf 139652339056726) (lf 647185) (lf 647185)) (lf 16174686381) (lf 1794139) (lf 3260721)) (node (lf 7896026205551422750854) (lf 3825639449) (lf 7181492323) (lf 3375485)) (node (lf 53330676293661) (lf 140200686117039) (lf 16175194349) (lf 100066027552796)) (node (lf 1450151) (lf 1794255) (lf 1153060609606910172) (lf 16107651130)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 59926672416811) (lf 1712335) (lf 141304358904001)) (node (lf 14027071633) (lf 12148170915) (lf 139103322218715) (lf 3227973)) (node (lf 102814874558611) (lf 855786745484361882) (lf 1974473) (lf 12214255623)) (node (lf 2617548835) (lf 11806208975238779568160) (lf 2056439) (lf 13892943916))) (node (node (node (lf 319495) (lf 16107765832) (lf 319495) (lf 319495)) (lf 3288719403) (lf 5839167571) (lf 3285391)) (node (lf 29139004465157) (lf 828761849185206420) (lf 140202833862875) (lf 3277151)) (node (lf 121506572230805) (lf 35738221977645) (lf 68726792429613) (lf 15435874311)) (node (lf 55528357404677) (lf 1728707) (lf 16577781943) (lf 117659824472116))) (node (node (node (lf 24740957921293) (lf 14362001492) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 712789) (lf 3195163)) (node (lf 47832446984211) (lf 7010591510958326464662) (lf 141302345474257) (lf 3482023)) (node (lf 10805829787) (lf 69823350956079) (lf 9298226494919463764140) (lf 10201194520)) (node (lf 1368103) (lf 1646665) (lf 17114816731) (lf 16107618358))) (node (node (node (lf 9961593105864873607174) (lf 126459138850916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460881) (lf 14967087323) (lf 3473717)) (node (lf 88520954929289) (lf 12416639157) (lf 1603340847750594596) (lf 3473789)) (node (lf 123705863954589) (lf 140200551866551) (lf 16175194289) (lf 109961632350236)) (node (lf 1450121) (lf 1053962173398220994) (lf 69827243663455) (lf 13087801408)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 1712209) (lf 141304224555201)) (node (lf 5570207763) (lf 12282388627) (lf 123709890863261) (lf 3195211)) (node (lf 120409073901723) (lf 1126002723126591642) (lf 7449960547) (lf 12886007872)) (node (lf 11476967587) (lf 141300197744817) (lf 2056403) (lf 126455380754476))) (node (node (node (lf 1368199) (lf 1695828) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 14430134419) (lf 3449251)) (node (lf 83418980732527781374738436) (lf 1098977826827436180) (lf 140202699612375) (lf 3490145)) (node (lf 121506572181645) (lf 68723839311917) (lf 132507057873125) (lf 16912449543)) (node (lf 12148056227) (lf 55531042054213) (lf 8523849851) (lf 138550545711156))) (node (node (node (lf 95117487743109) (lf 1966164) (lf 95117487743109) (lf 95117487743109)) (lf 11879702701) (lf 6510256201) (lf 3277089)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 1013431976714698912) (lf 3252619)) (node (lf 12819095707) (lf 69823216705567) (lf 140203907735787) (lf 123155503644696)) (node (lf 11745419427) (lf 745551) (lf 2072701) (lf 13087752250))) (node (node (node (lf 1302663) (lf 138553901154406) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 9224371956933029675162) (lf 3178809)) (node (lf 720660063086346376) (lf 12416639129) (lf 1612349146651181126) (lf 3408255)) (node (lf 88521223381137) (lf 140200551833759) (lf 141303419347153) (lf 117658213859356)) (node (lf 58826892337187) (lf 100344827939109294114897932) (lf 1720444884026638398) (lf 12885590080)))) (node (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (lf 130303739125901) (lf 123709085556881) (lf 1157564759124213952)) (node (lf 10403094675) (lf 31339638464533) (lf 1008927827197264028) (lf 3342667)) (node (lf 1286173) (lf 35738222026781) (lf 15906726059) (lf 1105999)) (node (lf 15235113123) (lf 1153027620231119008) (lf 9224480056518695862450) (lf 100067638165556))) (node (node (node (lf 10268778629) (lf 15034081376) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 5704818709) (lf 3211535)) (node (lf 86321931657349) (lf 11437260579666835947558) (lf 1843297) (lf 3457381)) (node (lf 990878240020267148) (lf 68723570810909) (lf 139104127639725) (lf 94568200896536)) (node (lf 12148121765) (lf 55531042021381) (lf 8523833451) (lf 13087719478))) (node (node (node (lf 112710479093893) (lf 125358687682646) (lf 112710479093893) (lf 112710479093893)) (lf 16174686383) (lf 794697) (lf 3326251)) (node (lf 118209782161559) (lf 3825655861) (lf 1153045214430625952) (lf 3449251)) (node (lf 1318945) (lf 140200686117051) (lf 140203773485231) (lf 138548666662936)) (node (lf 127005875364007) (lf 1695949) (lf 1711436585126035516) (lf 12482936890))) (node (node (lf 1187857) (lf 3557187603) (lf 68725718605853) (lf 3350935)) (node (lf 828750302635262088) (lf 12953526425) (lf 131407143297191) (lf 3539327)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 1007667) (lf 138548935098396)) (node (lf 102816082665643) (lf 15906480325) (lf 9445881521099733975230) (lf 16107700288))))) (node (node (node (node (node (lf 1204357) (lf 1597519) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 647239) (lf 141304359002337)) (node (lf 10805715081) (lf 3959840787) (lf 68725718491165) (lf 3522881)) (node (lf 50031738724379) (lf 94905178124558541550600218) (lf 16175112393) (lf 11543830572)) (node (lf 123708011454609) (lf 35738356228145) (lf 2007267) (lf 13087637548))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907596) (lf 132506252353681) (lf 3219847)) (node (lf 29139004465171) (lf 11363464594523139899412) (lf 69825498701911) (lf 3277149)) (node (lf 85835946946058649289785356) (lf 33539064438813) (lf 68726792478821) (lf 14362402902)) (node (lf 55528894275619) (lf 581699) (lf 17114783959) (lf 12080242740))) (node (node (node (lf 13490135177) (lf 16912449615) (lf 13490135177) (lf 13490135177)) (lf 16040452263) (lf 1108003719927611542) (lf 3178773)) (node (lf 810731505810817156) (lf 105015642841239) (lf 141302345490653) (lf 3211631)) (node (lf 4228128799) (lf 35738356244511) (lf 132507057627309) (lf 10201096216)) (node (lf 99517413499013) (lf 7896134315035445444742) (lf 16980599003) (lf 123157516910646))) (node (node (node (lf 385055) (lf 126458870415456) (lf 385055) (lf 385055)) (lf 106114751766673) (lf 6376104027) (lf 3375413)) (node (lf 1253401) (lf 4362543129) (lf 15772442787) (lf 3391869)) (node (lf 87046200935750735069642768) (lf 140200686117023) (lf 132507192107217) (lf 102265050841116)) (node (lf 1515687) (lf 1794243) (lf 1139548161054703836) (lf 138550948364346)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 59926672416805) (lf 1695943) (lf 141304358772929)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 123709890977949) (lf 3211591)) (node (lf 120407060603027) (lf 1126004372998078634) (lf 131956832239816) (lf 12214919222)) (node (lf 2885984291) (lf 11806208975238779502624) (lf 2023651) (lf 11543412780))) (node (node (node (lf 581639) (lf 138551887888456) (lf 581639) (lf 581639)) (lf 3288719399) (lf 6107603027) (lf 3326211)) (node (lf 46731190509573) (lf 1098979476296319140) (lf 140202833862871) (lf 3293535)) (node (lf 121506572230797) (lf 35738221977629) (lf 59930162339885) (lf 15436144742)) (node (lf 55528894275589) (lf 1859779) (lf 16577650871) (lf 125356405981236))) (node (node (node (lf 42333143965709) (lf 15033172052) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622125) (lf 794711) (lf 3326235)) (node (lf 47832447049751) (lf 9076653869361651925158) (lf 123709890896033) (lf 3359091)) (node (lf 10805829783) (lf 69823350956063) (lf 1957999) (lf 13892780056)) (node (lf 56628540137507) (lf 4899528773) (lf 17114816699) (lf 138550679928886))) (node (node (node (lf 1187975) (lf 16107995236) (lf 1187975) (lf 1187975)) (lf 16174817457) (lf 16846135515) (lf 3522869)) (node (lf 101715631349911) (lf 101717107974297) (lf 1603336999258325028) (lf 3539325)) (node (lf 106113677910169) (lf 140200551866543) (lf 17248952557) (lf 10469629980)) (node (lf 828759099600830600) (lf 6241755205) (lf 1720444884832075870) (lf 109964048269376)))) (node (node (node (node (lf 873787397950718084) (lf 1966147) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292621) (lf 12396576851988690042896) (lf 141303419248833)) (node (lf 1812127763) (lf 12550824099) (lf 139103322218653) (lf 3244363)) (node (lf 120409073868947) (lf 9224227823600260169882) (lf 7449960491) (lf 1597575)) (node (lf 12013838499) (lf 141300197744801) (lf 2056371) (lf 16107536428))) (node (node (node (lf 1630343) (lf 14362001487) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 14698569875) (lf 3547567)) (node (lf 86321931657363) (lf 1098979476296204436) (lf 140202699579551) (lf 3514795)) (node (lf 720662262378037388) (lf 68723839311901) (lf 139104396091627) (lf 16912539772)) (node (lf 15369281699) (lf 55530236715013) (lf 8389615723) (lf 102266795671606))) (node (node (node (lf 95118293082253) (lf 16912449620) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 794709) (lf 3178789)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 1153045214564941984) (lf 3375481)) (node (lf 14966579355) (lf 106115691405495) (lf 140203907735783) (lf 125354526933016)) (node (lf 12282290339) (lf 876623) (lf 1711436586065690716) (lf 109963645616186))) (node (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 1810525) (lf 3359035)) (node (lf 828750302635278484) (lf 12953526453) (lf 1612349146651181094) (lf 3441023)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 17248952529) (lf 123155772080156)) (node (lf 58827831877675) (lf 14832771277) (lf 140203773386943) (lf 117660629778496)))) (node (node (node (node (lf 10000343173) (lf 13422420040) (lf 10000343173) (lf 10000343173)) (lf 130303739076749) (lf 132505178579089) (lf 1157564758318907584)) (node (lf 14161191059) (lf 33538661720085) (lf 1135030266232520860) (lf 3457357)) (node (lf 18143888236565) (lf 68723839311931) (lf 16846282987) (lf 1695879)) (node (lf 8338730055520019054755) (lf 1153027620231053472) (lf 16980549861) (lf 102266661453876))) (node (node (node (lf 110511187370117) (lf 15301640271) (lf 110511187370117) (lf 110511187370117)) (lf 11745452199) (lf 1761367) (lf 3244303)) (node (lf 99516339658901) (lf 11437260579666835947542) (lf 6510338141) (lf 3359079)) (node (lf 990879889489035404) (lf 68723570745373) (lf 139104396091621) (lf 98966247473176)) (node (lf 11611185285) (lf 97926090784102505085681668) (lf 8523833435) (lf 109963377180726))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 6510157849) (lf 3457325)) (node (lf 118209782145171) (lf 4362543159) (lf 6913040483) (lf 3539321)) (node (lf 35736342749213) (lf 106115691372719) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 8486322024707295297670) (lf 1679555) (lf 9445872513900345131228) (lf 117660227125306))) (node (node (lf 3288604689) (lf 3959873587) (lf 68725987057749) (lf 3375425)) (node (lf 1269787) (lf 1531963) (lf 9076870067985174806694) (lf 10200743943)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 811059) (lf 98967589650476)) (node (lf 129204361732267) (lf 15906611405) (lf 9445881521099197104318) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdac188493783fa24da495c1fd125524e634a83da926f0da41874935843a04ea499c7b706421e02498c36f06e201ea497c50d10d124b625785a70bf91afe14986be9257042c03d4929836607ba493c50d0f99249610083149247143443d46318c621a7247cc35911f1129e25385f292170c4418a81511215248612a807a923f0db4168491d8a1a1dea48dc32d06321e0a48cc88b0dc9245e1b2836700f524560ec807a922708041114911865a0cc43cc490f82f203ea486c299052e005a485c24100f524260dc82b4920f16840dc82ae920b168415749038b86177a480c5b50a5a176232fc5bb0bb513f627e8602842b085432f85d891ff1b3437648fd83ae0a4c16948fb84ee0b7415248f986b601ea476c1d911da0d7c47bc59305a923d60eb8293059923ce28687fc91e308ec477c15100f523b61af82cc8c6f18dc328465f8dda1b3432f48eb8a1a1e5a474c25b00f51ae637486b891cf06d415748e586ba0c42471c5450bc1238614780b90561237e13081bd05ee07ba46dc8db11bb098413287fc91b71e14137879691b31b8c32d48d785f60bf43d046358d0618d436d85b09017202c00b48d589be13ba469c42109b91aee36e86ba91a31f543888016919f0bf445d48cd8a1a2152465c74b0a1a1d6a464c7a5118f14343d948bb830a03ea456c5a110ad229636788289147055c08c46b780da0f6c31e86e30d291ad635b86b48d831b74360488b8de61bc243ec6dd0db51b3e284882c8d7f0a5400b4691892a123c1f646698c6e19ba31cc5250bb118ce2c085db0d9e189e37986e48adb11344124123890a176a067c18300f50336452871b1042156c09187bf019e033416c82e105be1d2c3f7826f0c4e0d9c03d8181074513a63678580819b033c274882f114a048c3df80cd0bfa169c2b6462785f2231c1d0456d904a1c6c40284530e960bec43e42cb82160c420e8c74b08a62092066c5570e3620842ad83410b621b5c36c86390c6619c435c80cd0fde0d9c1ae807b0fae09cc13f82bd039a0bdc0e880870745074641581ef037a1e240d081c51052137c45640cd8a9e155c415855b0b621b5c31c86d90c661b9c35f871b104215b42b285091052137c27a84f703a203342be827f0fae0dc403d82cb066a0cdc3c4876d037a015c11542cb8bb60b2c41140cd8db618d434186d70c7219c41a0881f10061c6415f8627066a03341c6838b078a051403f86910c8b01b431886448c4f0d0438d8821103e1c643c481bd0c4e0c7c19b822b0fae1db41b8805700f5189e36b86390ce20afc36d86350d060e340a2888a819f13a441788a50aae20ac09187bf0ab6153c3d282dd1146033c0a0c6690c661b642d840cf82821efc13b82dd019e0a820a0c325066222ea067c3410f7e09dc16e871b104205043eb837106ba01ec3f7807d066216c415186d70032033a0a0c3410f7e09dc16e871b10420c940a082a306ce006403d807d0b621b5c067c6390ce21afc40f88030e320afc15e809303a2073c00186250a12189c414863d0d1e137c03684f5019e0f12451c8a30bf9231e0b7818100f5231619d88c383560a82460c19b03bd22fe0b9818700f505061a083250b760bfc3df827705ba207c38c87ef06ee05042d886d70db21b6c44586390c6618d433b86e70d060c0c2ec820d0715048e274882f114a155c38d8821100a0f242ad85a9024617f2456c52d09d9221644d86ea910709e4151487f8456089c0ca82088c5f1ba437342cb88ee1c6c410847f090a209c3b6816d0595048e091862e8597109c26c412386c61fbc1b687d7063e16ec410871b06ea01ec2d481230f4a0b2c36c86330dce17642ed85250a5a1e24442882285971c6c40285b105b20b9c3a582710082220c16580fb0892060c43f488385120b4c44181ee82470c7c2dd8341115a09e42d886d70db21b6c31c86330c6a19dc33486e70d060c1418182a1054617642ed838b03e206840d581230a4a09343c4876d00ae0892274c4e90b0622942ab88230b121c6c4108805079211342208824917b0bdc1cd44e9914a13a42b285de91771fbc1ae87d691731bcc35f48b788ae209a454c6f30ce113a62aa88a883330664274488381aa220a45ac0dd104918ae001806d0c4a1b8c31e4629800618ac31448b389da19b4458c6cd0d7922a641088051152209c457c457104522b617182dd0fde0d8c3df48ab84ee0a8a343c6370d0d22a6246849307d9229e00183db0c521b5434b48a58bf2228e2d3882511431134411489f87d6128244ec18709b5226e31a866a8c5f142441440cd866a0b7c29684df0b621b5c36c86390c6619c435c86e709da13ac2ec85dd035a06942be85b70b720fbc15f83db019a1a7400186310c5d22662dd8897863e22562ec88938b62224637386e90db1223e36c888d8dd219a2445c6d70db618e431a86710d060af41c5838d03a201fc331c06d04a618ec3708662911306f411548878616089a442c47f104e12143b684770e362084442837306ea05b403d826b00ae109c444808e910b16a4305871b10422014443816d110a12cc03d842709b922260f5822a910b182c26c88850bf905b60be816d00f5221e30582590ab617ec2bc88858b96173420d83ec910706d40e1801691030fa400b487f90fe113c22e882490ff216c228882690fb164c2c182af056202e406081b5002d) (ReplayFast.packedGroup 6 0x175445f847704ae1db42c885b30b6a2744418425788b2201438d88210d22095c13388f913191a4622c8821100a1a4438d88270a7220b2413c69104061744413822693af01bc4eac4590fdd1e4e22b8792935b173c1ae825f0c1a2554085830d0622164c14b89ad0bf5274e03786528c7718ec03648b78cfa1aca329c459116d18ee31d86e10ca50f9622b87f880df0394479850d00de0f9433549c79382113422d87530e760cf40588591138e16cc4e8c60f06ba24b24e1c07300e20e02335c45b0eb50116211804513850f96286879704c20f922c8c33d016219aa1f2c5d5117e0f9432044438886164422447d588ee197c3ea87e9067a1b9e2da85da87cb1434399850d07ca1b9a44ec8930cbd1b9e28684770fca197c37386e90db222721f2c29b0baa015442288f887bb0f741f284a080ab22fc2118043011e270c02b805508da136c1c988bb01fa026c064406f8eaa0394286879711e60984037498d80f6085e085830d0402085c4c6813680df23cc28685d500de22fc320c2fd0731126e364864080df0984037849b1297115c394449b8baa22fc4e589170c3226e2037c5d5093e22fc4a5806f00e6099c0218057011e0fdc24d8471026e02dc05e801706270bf40d9892904421414460430d8626165c186475588ae116c3aa485b88ae113442d49cf9256089a4e6c46f08e20c424e5c3dd07ca126a4e4c057026d271e22d875f0e8216d413b866a938b151c2bc49c3811e100402b84a093830b741728740937f0d741cf47d58faa1a443b34965823a12824afc5550a7215e248ac5d107d9209e02d812f121a0c52072c45b01ca26dc28685d504de116422b874b104e22fc17e8617074523a616882cf01b2245245fc177030a127a072c0e508b60cec23b87fd0eb621ec2da85db0dce1ba436c8459105a227622b844d10d221842d882d905ba1f342d5c0dd008e22ea0f3c5ab03cd147e0ac807a89470e741d1815911d110ae1b0835f00f50396251845b01ca16a4215851f0e8a1c043a7836305e222742fe8597059e076445f839c913b132425983a10c0309b4474451f85ea18040c2836312a60e84137825b0a3e13144af451f8b5216342fe84130b2e147c16781db0abd0dd61b9837500f5180638a87f305ea16a422c844d0fde1fdc02384af01ba03ec22281830b3623ba215c60b085517fe02384cf81ba03ea0f3c1db12c9039625181e701ca10ae30787fc81cb079c251845b0bfe1d6c3fe84cf08561ff417e889d05fa1804038804101c9180617e840d122e0e72215c4cf05fa26bc17e83f7099e10344dc842b04b6011c45d803301b601ea2ffc1e708b61d6c0f384a30ffa06142ff826d04b618024dec81907d9257e26d8411096601ec44ec033006203ea300c44d09b6104425784b30e4e01ea0f3c4a308b6182c4db826f03ce17fe0c289b88497010404741e7937a182c380874f0496079c1b289be83cf1d3c38087490c1622740f3424b895e11343a941e784de182c2ff84c908da12cc1d0807b0ab615e40f3895f049517fe30589c10b1b18042c685fe9383156c30589bf917e136a4dec26f0c16108426789b9137711643a549b985fa0e8a4dbc4590a1a1fba44fc3e3113d26d621084af09b526ce2c185f88947115c25149b18a5a21ba4a5c3df07ce126a251c45b0ff21d542ea849f02ee252c41e872905fa128c1b2836700f626be13683a289470bf42ea849f02ee0e841378868893f128c1f0849e92971834434466b8cd60a8a388c71100f519ae335894b0bb526b62908206883b015c4d58017007606fc0478221083a080c1f649ab8366080411049a9834206cc0df88fb002e02944d3c10d0271269613c8325054d268e2da85f29343015c0ba813e8c431b8431080028d1b1b54346499f845e0af2072c0fb01fa026c072499d878e0f424cdc58d0b06150c2ef48ed85e223b24ccc087003e03c402449978b7612042ed499585ee0ab234ec69d07b5264e375865e93230a2c15a498f84f20c6415148ef85a60b4412288ee8cbf0c9432f498d817a02dc00b498b8d7a13b24c0c5a31301262613b8960930f09dc1524883864a220a4bbc3b512ed23fe133825700f51af647f86bc930b170c4b78858930718f40364981838a0bdc157497f86820b424bec0df05a525ee18e89788d2f1a5c1ed497982c20e324bbc4df09d525d606e844692d302844b4497381ba0b424b8c0dd05ea0b424b7c5c308b21a9a4b6c04101f5248e0a082a281db03b40f746a7924620c234cc1d7059d18b635383db0c5a1a624b5c05f045525a60a9811a92cf080c11440cf82e2033a4b2c0dd05a603dc07d86bf803e1afa15bc0dd05a50ab6156858b056d24662f989190bb5258e276857b0bb1223e44782a092c30cec150495f87fe14741f6495d813a256e238811892a7060413689528c8f0a2c15741cb811601ea05ac003016a188437086468377072c0dd801692b3036403d46278c4e19da442c8851299255e37886f30ccd097612e807a92ab09cc12f807a92a70bf41d04693884e136a311c6230d260f6a4a8c27906320a824a7c4df09d90f1e1e58505078d25362da85d892971b7437549498a22145427549478b820c0a4a2c57d0be5250e42a8611109d25060bb81790ff124a613089288bd30d4415f45e58bca16142f4493f8c22238a49ec57d0bb524ee49b807b0216)) (q (ReplayFast.packedGroup 6 0xb641d182dd08ae1a443e341c18a4a088a072c2d907320b741ab88f90f7a015c4d0825701ca02dc05e81c086270004189864d881a104422b84d5107915d630b884489db0e8c1cc835d0c310c4e02280010baa0c4c17983a307320d5c1af83610856015c4d0813b016e02f408d83e107d60f9c43f801709da06ee30b854b037608840cd8041125113b6022831305e60e64215805706be0d5c000813b06c2268405b811b07d621fc1b183a30853175430c857504950c4e0228641008a000418943e9864a029421d81390cbe03fc377830507031a2433d43138626245c1f482fd07460e0430b83410852029409c80ff0b621b5c37986770fca09e42dd8325060910a62d886df0d1219bc44187e48703175430c850d0ca50c4e1f4807300e2015c4d08381027602dc05e811b07c20fac1f3887f0626005a1fcc6f30ced0c4e03982fd0496010418983a30aea183c21443e98baa23e402b89a101ca04ec05b80bd110e070617e824b135607041d1857507f2005c1f4854a8117022c47843e584c62482022c8dd008a10721bdc57f09d9015602a83e506f5187602b80e509d304fc09d8025021a031a022c61d0fa6011438a87f309d2193416c8457089a1fe44a087f7019e1da42d780dd03b21214058865105a9193622b89410ed2121444e44fd8282220a16bc4fd05ad1876274804505221c543f989e708ae11343fc87f70306037417a88ee89d3011422c87ef05ea011c4f240458f720b740228769016209dc19e8922808b011420ec45b0e890f9602f864c86f7187409f813b04420444086851d018e0fb400f83f9011d0156111896b04560804101805b002e0fb4486810d0ba60c42022c7b9008a01541bd42178de613a202ac7f30e2a015410b808b02d2248210bc7f30e2a01543f682170ffa0966135825900f5015602a837b8fa61ff422b894108ae1fe416e800108b211343f787f7083a1294257880106a2268c37e86f10d121bcc33786e5110610ec32f405580aa115c4a040558e2a1fcc3f680010baa0f9402a837b0c36173c32d89a1027e087c32a465b816e02f400b890d0c7b0804187405580aa095c32d805f00b6086431e465b939e04ea12bc0571342089c05b80bd04ad0f961f287fc8cab187402f80550c3a193602d821d0c7b2434186830f0222245230ec13b125608821f2c4570ff2000446989d486f7151c29c83ed022224d418640558456015c02a40d38ba20c3a02ac22b044625ac02d81fd0402080c486807b002e0fb408580b701a610dc05140458416236c3dc82dd00aa272c3dc80450e2a1fcc2ea837b02f205d4498861c86f71ee402283e506f60d043dc82dd00021754400861b0b6a11643f7841d094a17cc37886f30c631b5c2d840558f72011423f87f900aa0de41bdc60b0ff90de61bd807906f101563dc82dd00aa16c2119c42309a9015623f89410ff201141a087150fe600042ea86d70dbe1bcc34486f10cde015449888010c36268c252823288d70f6c2a986950dc61b1a20ec42109a908ce2bb84d480ab015c4d080e5014a068447d404585ba000402a83e5097a16c436d80450dba264c3e940e582760c2c110406f8cca1b2432a4055868209dc16e87f10fd6082c000847f08f6120c2d886d70db61b7c37986dd0d1219c433b86eb0cde0af402a80450fa501562dd832506060a842ec818f0466144c0fc83db0c621972022c9410ff20d0438a87f30fda1b5c37986f109ae12940ad89a310020dbc256807b083a02dc4d0400181ca01bc022878511b600042ea849f08d6175402a88bf05e60e8a000c0010f2611ae30b87968003000402ac45b0e79000623b811d0002175445f82f3073900063c687070f161c141a0836306ae10ac3cd878300fa16d413c83250cbe1b9437986770de2251c18285f11346145c11a814b08d601b431e86e30c9a196c084800103f101160378045136e098402a44d188de11b42fe44cd87fe100411344498c2e1d6a1eec89d08b61d0a02ac05507ba175424f82f1073213441cd43dd86ae0d8c1a085d507ba227c24f84770faa1b9437986f1098e268c25284490cd6061c30b869288930d841af835708561c442248700898f1d7c3f4844985ca227202ac5d507ba127c45f82f300aa0e8426684c705e60a6c45a8459089a079c02388bb01fa037406a880f133a009c06441e7900a20942d781e701ba0f2422440558536175445f82f3116a0f7402a842a916b0034019800500620324079405585e6175445f849f0536010402a8459089a22d407d49e98ab615e24f3c5af089a1fda4f2c44d01f603743fb4651867a1c540ae80cf0482197c37786890ca219bc09589a50096068411049e38b6a252e44985da808b01bc4a589b704c201124f0c0dd08851c463ed8710808b05fc4eb848f02fe175417883a30c2e1ccc422842b008a277e22c882c936f26dc3fe49dd8522276e2e88203061d272e44e87d2912322442eb494b87ca252c130806f07ca17544e5845710b61d5432980dd12820bcc1cc80fb008610aa4ecc3f707fe15e24ebc2f10731095e100801680df0394037825713a711643c449ad935a26fa4e8c33d064a1d9a4c6c4590fad095e12b806f1319271e13b89c6931b116422d874a84af01bc12b882788b21efa348c6170f99095e4eb89d300de11dc16e845904ae22743eb425788b21134412827705ba) (ReplayFast.packedGroup 6 0x1b56303860510d11b4e30a861310d1145628a85ee8da320ec30888428d9b1aa41ee4147828e05242f946c9881610242f746c7838e0ab2358c36112a91936005864c8d431fcc358469180161a42311c34d069e12a2202c4050c461a8235fc7a90d7d129e3e180150016004c32143c18b82129a11ec23d07811b0e26f84f88d3715142f24689906a1a6c34446958f1a1e5c2a1800b0d291afe00a801300161892358c0150026002c31f46938fb61a4a357c4a509ad1a4e34d86928d3f1eac1e5861d051e02ec158469b8bc617942e285c70a92002a34ac013002a1642349c5e30bca17142e38549002a004c4684691802a004c2d546898bc617942e285c70a92193600a864c8cfb015c110467b8b6a1b5c36f86d911161a1c31789a3071a0e2c2ed814908ce0f7403f86450d6519e614882010366075c0cf858f05a60b3c06c836900f6010413181ee8c83098432040d38402034c00a46778532276c00946738f8e19c623087408cdf09dc32b82a3111a19ca212c5d308e907460e8845108c61d4a10ec299052e0f9a047c043084a023a10dc21d043600a2332c27b04fa18a2330c5d30ca20c4201dc03b011d19762e788e48cb723e403d810b0619196614b83148caf09dc15f465584ee0af2328c11707cd193e41a82010406002c326c0130c3906c631086290cae1a5c29581b081cb183407240178e66005a325c7370c991926380864a8c871c3c324463f8e2a190a312c70b0c7d1876391880a8bff1c9c31245e98e5e18722d5c7030bfd164638385e8881f1c6c2d543c7881e0f1a1f6c71f07d90f2638e8590875700dc1d543c5806a0f220ddc40f037504b6207812c874f101c1d383c487db1c5c1f64015802a0fb2005c00b07d9004e00983ec802f206400b464d903a005a325c749002d19263de80168c871fb400b463f8f46005a312c80f002d187640a80168bff1dac00b45e98f0e005a2d5c805002d1646403801687cf0f9c00b43ab8756005a1d6c3ad002d0f7e1ef80168b0319f432743db8d620f6a036c6b100d915d635886ae8ac71b5432445618dc624e2001c6e30005157e37086588aa71b8432544ed8d12198225dc6dd097512e637484b889ab1ba433c43f58d9a0fd2263c6cd0d8512ee369858089731b442c043f58d3e0fd21edc69b07b501b6321806c895318fc03644a38066128a072c0e51359126e17a88e888d70a4449d4449881611aa072c26901c910ee29e8966878f0eac1e3441785c62542209c291126d10461468908881b09fc2f441d3805a074a202c405082d0fa6205855287bb102425443bf874a0efa1e2c02f0789034601580d087970a34483404980620122071c03301c5038601980e0879308fc46043c18826157a0efc03503bd0ebe20884b887530ea41e04257882615820ccc3af0331079e20884ba83770eac1e5418f8826158a096c3ab07910406018899880ab04b44ae4045808a082c000805504ae27441ee82d905ca115c226818f13821cec3aa8743090a02c41f482790cbe131c37286ef0de61a2433b86f10cde2694080834108920e820c7c3dd089a115c22c82d913a20a6c0dd849b090a113422c818f07d213b42da85db0dca1bcc37881e70876011c45d840d01ba20e221dc80508762092206c0fd01f6026c06e80d90192203c4128025004e07bc4ce81d9084601ea0f3c3411346129426a840d03ce108c21544ed90ca17fc418418f90b617fc32941018b760c0c18289a30be2145c0c782350202041c20481f9095222dc32e44e986c618341d0449b8eda1ddc2d5877483770b740dd443b8b5e037407d80f70d7e0b421f4c3630c1e0e821eec457089a0fa4242889d07ba1f6c3f087df08761fa42da831304ea09dc3db85af05e6037416880fb008210aa21dc60f095e135a1f4c5b10ece1b7c44e8689087619bc441425780aa0114000825705b20b741cc834106ae0d641ad835d0f861d9403d87d1067a12142da85db0dca1bcc37889a3094a116422b87bf04661f1a12bc0010c9a01141f4825700aa011422d87550e761d0424289c684af011412b82f306ae0e6212bc055008a000412b845908ae126c0ddc7bf0f8e06ec3e6449b88ae11642da827706261db43bb81bb0ef510a624d806c862712142c84257808a015400085d50536095c22c844d05fa0e6427688f906ba0104418886501f603f421180d701920084047425781ca116422b883110d606ee30b88d281cb18344df4055808a000414d80e500aa0b6417289c107321d3c0dd831280ab039412b805501ca0114000829b0852275c189c35f06c20c4c215442980aa01141f4c35713ad015602a80e504af116c3a7405581ca015422d874080ab015421480e5008a00041f48257073d000e312800287d30a6c1f4891706ce0d94189c057027604fc04e811b018e0fac00481bf06250fa61a0827709d20e4c22d84d70ebe1d0c25285b507d217cc4ab888289d30e8c12bc6170cd5015621480e5008a000414d81bb073e185c2d882570f7a015427481bf0366086400b810d0619095e14d8001008a03940dd86df0d1219bc40c8256885303943aa43138412088212bc29b135201520ddc61d11f10396022800106260b641d180e508ae15d441e40e585b20e641d185d501ca095c215835f06c2015c4d0813b016e02f408d83e107d60f9c43f80170376015c1b1842884af))) (q (q (ReplayFast.packedGroup 6 0xca43e785e5123214fc2a187c9094e171c382879d126609e40d582a50cce0fe418280ff027600840314329854e0e4c16587b7054e001c16c80a509f90b2e15380070f021c3c3e188f905961f3c19489348807044409d42cb80461c3c3e186130bca17241cf87f312aa0a5c16543298f861c3c07287d105b20294194839385ee1e72194c52d067606ac44282a8854f1c3c3e182a70f6e23e44ac42a78f861c3c44f87d1000e02943c0826f0746184c30b87cf0f8e0ca428487c912021bbc33482a70f3a02fc33842a784f20a9a003c0230e1e1f0c09c800707c20e4c2018969125605544acc26f073124ae38787c312aa0e8c30b80f70ce5100e47c810b12aa0e621c9c023027e001c1fd8403027224ac38787c312aa01ec1c9895d073d0e4e1c982490af1001e0118139027e1c3c3e18063000e25644aa895d073e23e408d8473126e135c3e3495d8c2e25024acc023027224ae0aa89299252185c137839905fa19ca494c26f073d246629b85e4918318342aa858c804723043ce89410c2e05fc494849512561f0c387895504d209cc011839d05f22462495c94102fe185c460892b0f39227e306889f072205ac4aa495780b608aa4a8c6bb129d1c461468710847317cc11c85ee928324dc3e3493b8386190a1c8c3a3073a09cc48b40238722055415681370046018a495c2f70745197e38787c30cbe1b9c49587b6927305fc3e381770ce124de22b87c4926b14243e4492992521e74460c8c10f8924a605f89188cb3174432c48c1870624a4460492b81ca1f42494c49708ae1f1a490c0010f8924663a0845b0f89230600087ce8cb7174c08883108a3f184c004870f0f86172428f88c104be196a460c7c508b61fa43a043a9875200a23f9c5c90c26150c29b84a7092204442f1858b11820c42382c6130b421c142f087f3092214dc253465b8c262554139835b0216196c18882070b16239e29b85e08a3f184c2a28269121a016c4738491044e080c253408980620e8c1ce823b0112147a484c0b902f2269a31dc63b02cd22ee18a815b1211109608884248cf3003c33c43a5874a22ea3c3c2f10f0d18861d286208cf30bd433c40d3852e034a477c89d11dd245619589968cc30034330483b8c1a20ea1b9c5a906e51f862d387e08dd316bc4ba40bb851e02ea34ac6e90d2920462d788108dbb02fc36e46e98a7a1ba2486c6130d3513ee01a84fa8de7174437947bd85161ef21e3c037078d06ee01b81ba825b00dc096490984820dfa483c1fd061d23ee06081c3056523de101831491e314942ee48e9876e06bc2774661822e0a64008800707d6172433088c1862a0d64103435786ae0a4416743b18a4a0ec2071c5af01c51e1e4608787085514ee29d85e091cf12642f248e58b36110246ec2e505c21e72460c39b073a096c0bd48bf821a04f245dc3b3076e229a45bc75d0e7e0cc43a248b58b9e0db42fd489f87460e6c1b2817a854f0cec0d582a6913b00cc01a82d286e707641b982ce90d70a4c34c40e38142038a2a8c34d0aa217c2434c28d11cd0f061a883c090b717243b84849866a240241ec6eb120120ee1b2855b0bf50b0e13f83510585038e0a980e2803f03dc00f80fa89f713ec0964839894a246240ec2930755206605880ab0ea1205619e832f0ffd204614a897c8ee30a2c18846918ee21a42166c8f70599072e0a681ca8de717242e986f2901f0904122819e8b3b17342d3859c900b0c9c18243ed87da004c00a83ad075620142ff4437886e027423a48078b6e149c2ec42d585fa09b412d842b00f6036416a47a99316240223ec47d0f511e6e19e82a90542029c056857d04f624f431485d908fa121c3cd468b835614b44b0857d0bb107762d681dc8c43188434583be8fb71f6c403480b85ea036407d48078fae11643ee4805895e169c220480183b616b417a82ce8007069c0d786650006029c15147f9854215fc27747f7834e18a23f9c4990a86179a3f6c22b044214e4104417b82f605ac03d47eb827204dc20080628fd305dc4dc47a38f4617623f0c4af0c1617e23edc50d0fc91f5608082b28a5316dc29485d88f7b0a3414788d088f311e43d4c5b90bb51e8e2bd84ea86f70dec150478d82f605ac215878c8f37149c34b479385be16c21d8c3b109d51e3647f839a8b7f06f448245bd8b7a16fc35b478b817e0ac2349c6930f051e1e0bd89ae8f0b070c0da88d08eef070c44047758f6e16ec3e7427186620c7c3cf423f847e09c231ec2970c79191e14c810d062109c60cd820684bb09c412e441f84ee0d2c15f414f837a191a070c14f01c10a0e2be85f083bb0bcc21582cf05a207744ac428185020a0c001426b84d6107c4e2455d8aba17ea3b5c2690745160618183050a2604242c0869c817702ec15a475f86821632399c3470e660e323a7c0c3017618723a4c5bb0656048a399c14306091c8e11884488e3f15542e585f88e3b168c0e482ae8d8b0c7c19287a08a670d442f843db8a660f6c362471788c6208a316c62d09111c4614786428e0f20fc408872b0d6d1676219859c8e0b16842f146b185d60e8c358839c874f0e9c27c470380b6192a379c849002a002c009864a8c9b20d432646f18b3e14fc2ef46e98a8a152442289bc8dc70a2417582ae8dc30c740b2838c8dbb02ec06186488db70a2417582b08dab1b5443d861110d5) (ReplayFast.packedGroup 6 0xb416049ab838e18724d4c28b12ad23560a8837e8f6f0d2c1a487b6876b0ed446a437d83560aa2169c635071901d6285807480ef115c3d5407588ae214201ac033006a01d403b87f305a60df207cc0d5016e03e24d3c4a5068217ca382c57d0af61c124d2c0b901820eaa4d0c45710a525f6085897c8ed30c743b4499d8b5e037407c80f7010e1f0a1f8c3f10c4126662cd881d903a1ba2379c6f30e21265e0d981ef04aa098c03d4993871a0e2c03f824f0c7526460da81c30c3922ce020817501e505a60b488b29317143443048458fe6211416645ed8af617b427b479f85c61e7a4c4c259045525f60b48136916300c44584975801a04344e4807a92e7150c35f47698ed21e7a4b8c3330ec5046e08d8155026d25ae05e862492d300f400b496782be058c2544085810a0a824aec05b0c39244648887b5066a1dfa48dc91b0f3e0c6c3bf405d8932017409f427184e21b143da49578b420ac2224c5c90bc108e611c84490bdd255605b80bd0c95250605b80bd0c3924f6086813692730cbc15449358c1621ca494c9290bf923fe005801511fd00e605e803902ea03d248bc2f5122d24ce0ed82d49263015c08d492b896e17f2494c4b700f524964c585d8923f173425a8602922f076c166490d830205bc03d490b8b9a12d42fc48ff8026192247cc0f701fa036c020807a91df1c64401881f10521fdc25448b382ea01ea1f6c00b07d9227644e8375093522c6021807a913f00f400f80f9011600940f741e983d203ea391c5110e451f4e28287be89ff116c38b43c7878e13fa362c29b113e1b1419887d2913f227c3ff47698ed20cbc18c8766913f0c643f3488f8fea0cc442b48878fea0c643ee47698fa60c8c3b448858a1221ca441c50910d921160ec807a903b0a5440e483d8016004c00a85fe906b004c00a800b0bd1209e148891e85970b2c1504821802a103a378c6050de120561ba85fd0bf612dc2ad807a8fe700cc01a82cc843f178c29e84910c99018e10f80628113087c0444601843e18021c8c21f0721072e10f81ca85ab087c16a43ed843e0fb23c3c21f0f0d1e3610f878c82f7087c0bd41dd843e077212ec21f04b91ac610f86b08017087c0054013843e004a33bc21f0ced1fa610f88fe8cf3087c33c4015843e0052215c21f0855022e10f808a86eb087c1ba47d1843e24c23e3c21f122d128e10f84a28937087c24d4259843e09623e1c21f11dd1dd610f8954819f087c0674711843e242a387c21f11f101ee10f807a82db087c0b6470591660a82370c87506621fea238c15b02b2111208dc137027e11c408d46af902a1df41988768800f1ee4003876485a70a44169467385be0d0c1c546718b5e0a444b8466d82ee1902330c1c30a3d197e13080448c570b744c44049809207ba0c6c18d0c551966061863980b604f2071c2cf01c60b32042c085055114fe2d080bf09f9147e06082ac8a0302fc15644fd85120bbc15844e78b5e25ca26ac4970bc911fe0de899088d70d0c37043e58b4607244c84393837e255a194c1bf004208aa184c1bd132908a6198894c843f2114286882108b220d210cc2ed055d070636f85b081a709dc16d82a080c7018c007820101a6087c4d5808b03660864114810b0381087e10080d3043e0c32031c00f0012018c10080d3002a087c32c42cb8cda226c45886eb12c50a9e00087f483830ffc09d40d3801e0024031805f0382034a152c79304ee223a10fc10b0433003c1f289aa83830804007800900c60a5c02f8057002a23e449884e70cb217440aa846b06fe203c124821f0a45043e2f083ff0bc5031e446862f127a0a8a042c0ad0cc9018e08885d3043a2492003c0070f99008e2cb883a800f24e40118383000e09a448687cf00c60e641c9870f008a1f12031c063000e09a4011870f0f8623e402b813b110e04442a38539094d018e0118085027203fc00387b7121a1f3c031879d064a09e43ba82690e1e1f0c06382d9113e0e8c1cc87d10c2e0d043e3830507f2135437286f50cbe12fc2f940c78046021409c80ff000e1edc48687cf00c61e7419282790eea09a42d886d70dbe1b641fc86690c5e0c2415085d903e206840e040858f6e008c003890d0f9e018c3ce832504f21dd4134870f0f86029404282d91106199c44580c700ae25741cf8341122e1f444a086af0be5031e44d86eb0cce0fe4134813b01fe0c240f88639044d021600382690549018e011800704d21c3c3e182f7113e1dac1cc89c30c2e031c38787c3027e04e4156805f00b6055410c81b9043e1c4403d86430562092408785870b0a148c2534007800e008c031813f010a250430b84dc80c7001c1398063054b25741d140c7817e19ca031c2f705b21e7406387d100c61f3c3c080a5126a0cec16c81ab0552039644d883c818f018c3e7878106760294003827300461c3c3e1860d01ca0e7c3db8775068209e4441866711360fe4375830501fe04ec04285d90a4a15e42fb85db09b21f1c23f87c480c7029400382730f02008c38787c30c26179448c83a30a4a14fc2a182d90f92129c2e387050f3a06ac3e280630fa2039449982a90cda22c44a787cb0a02209a031c0230c2624642f28543094e171c382800704e60e7c2f589c30a3e19843f480c6800f1e04011870f0f86001c05282a705b20b2c3db895d12520d0448b87d10b82)) (q (ReplayFast.packedGroup 6 0x8ca1c3c38710f1107e36b86df11521a1c334841f071a22ac21880d2870f116c1c387b30662210c398838f1002203e33d85b090031d6c3e4834106920d2c3f286710f990e1e1c3866a8cf716d436b888b0be21b7c343838f125e12f4226838b046219ea1c3c92f0b6a2004071877b05f60e1c02389de90030e3c44947d385da17ac1c180350f93113443047bb8e8e2004409479f85f6048a3bbc047070d1b761c1867904e21d0c3b389d705da048a33cc2910e1a0bd43bb87630efe05e432d867913ba0b4436e4777941a066a386c73f0e761cf417681bd13b1145603185148dbb13f424a86be8d7b120c29585d6856f16bc15b44498a8a1122359c0130016208234cc4930a92179217fc64512e20bfa349c48d0d210bfe3bf82ff0b921124349810f0a7a18ca322c4970ea918ce24686be8bbf0c2c09b4149829218ea28ac139027e043402d801689fb018c09f813900b6043431244e5821a04e4271c48f092a0af615e85d1002510c60a2818c885f03742258862871f0b9c10a43898926177a1c3c179017e03f210ac21508b20e1c16f8926870f0b7c3df438585be1d02186c04101f9085610a82e308b21e9417188c685a302dc4b542ab819e03dc07e80d911610856465845905b217ac1c1803503e9084e50389050fc9081e2d088e110d2103a01ac2890b5e03744ce803511fa26920fac56d089a262a0c5c33302c6062a0cac80f105d064e2c78522832314244304035851216bc06e899d0dd200d447e80c101720eb20c5c251071d054e414876d1092048c3c44129825a27844124123837a1402071c3370245026622c80918a1a1d2a028c47b0bb501361a5804d01320134028834106921e7c338844d01210266171879c81230b8c3d6405185c61cfa026c34b06820b6402680510f6e1d043e7828b0b4217244e54051809a1a64105834906820b641448051012228243c282d914121fcc144809909fa255c2c182cf032627da04cc025017e06d4325888107ce172442d830f023201e410340918e861d744d485c910b60094187809d032a1922028c289009a1a64105834906820b64028819b055e16843f340538ce21134431405182a61d0a026c699070a0e1c1a5892f0b6a038c15587b70e1a1f043dd80990342071449d87c9012202e4480852d0dde0854276804b042601343b28179127901362da834f069a12140288053009a188c31484e303ea064435b842f0c6502661a587b705160e141c482d901320acc2d187c9120214b437586bb02521f2c22c87d282530d2c4bb8105924e1efa04cc34b0f761f0438685b5069e0d3449784bd014a02fc06080b90eca190c242818b0bb61b94377888b0c6e04ac094844d00a2014c02686230c8a18a43598431020a026435b83dd0a2a18ca155c0e30d320e141c4834906820b6414487f314120c3415584fd0b06161416782d1061e1e12168c19304161ddc11f42ab8682282405f82ab05a221a42d5430d85b2038c156830d017e139234ec9010a5a1af44a745ab838616aa272c2d906821fcc06080b90b56075c47a80d901d607bc12e877a861b0b641a0828901c61a641c28389125e0b4415985830fe62342168c5b5090a176c372888b0d921bbc31b8289069e0d341a080a5018202e4095812900a2014c026844d05a216bc2d685ff101a1c9442f818b06190b4616880dd10d617fa186c6230c8a18a4218810501321a74272863281c71a641a4874305160d2c3a0820b070a0e1c1a082d902a606840e28757120214b437786eb09da1aec109894f03e21d6418681db01c5054e14582d9055e0ab42c1858505a20b3c188830f0136054c0eb823f0dba0fac08c48d1893601040c180fc8d330d2c1a4834105b217ac1c188cb0d321edc3c0814f037a0dfc4de82ac8d330b641448a09141e0abc156819b0b06030434c88d0941f0b64506ca09141706f40da81c30b21066e50487f305120abc15685830b0a02fc06082d1059e0c4418780d903360f9c08c4a0985120354470858305a1232e22c88ca920b0a2c48240df886a037c22249d9855a018c36e44cd899a10044ec887f848621fa503c1c3036a005a502c3ff04551a4e2f185c90d25280e14482ed0b7d280628687a4831f090c0c749ff8a86179210ec5d30222087418847558b92178a201c4910805179e24c85490bcd195623087550ea1063600c865701260b6c1c5838d0caa01fc117818c93fb0e3403f8231028e18ea497c9ef0ca724bc329484f911a1b643c9465393de194c42749fb851e02e415940e581ca23124fcc141115527de0e1864a901f143443c44a98a5a2252001c9830952000c042437f8b0a162c2c382010c7a0c54407815506fd27d613b82dd062527ce0de82ac93e31a0c43e879293df115c22e89ed919a208a31cc111092218e228fc2fb10d2238430e89910a3d1e2e2d082fb0f1527ae20584090be9279e17d803d11f607bc472850d09f524ee0da893a939f0c3c4e7831493cb059419b838c93af1e6418f878293a3030400b49cf82aa04624e5c957061e0abc05c80c1032a190a363c0c10d8d271e29b864c938b172405b8299021a191c18a820303fa235409b813900be124400949bf8a6e1a5215ec299021a23dc0094283845e08c414182bc922706e448949bd8172030432149ad838e0ad231cc0bd0c7123962c988e4858302c4455402b8056) (ReplayFast.packedGroup 6 0xed2017c215005a00bc395883f10e208cc01780990f5d00be0178215005a24bc25e838300a6084436285b10dae1b7c445868713d60e2c12987350fce17044fe85f0849708c40a44211842a16c404c86d7111627ac3da870904e219ea029c02f04220e1c10a802d125e12f4155829b0b621b5c36f888b0d0e094c3be817905ea014c488806312aa1394286864b105e00f421780f280a708541c5824d02f21cdc1c3821500a60da41b5807b084e092c02b87990a1a1b72129c2150b6a0cc427881678be20e2c1c6823100fe051c037c25300de059a155c02f04220854016892f01321ed43d387090e161d8c2d8867b12220cd427e80630cf2125427182f505a218941b482ab007a06fc02d83a8805f0e1c10a8459005e143441742518a0621d2108c215005a1bfc3a6875d042208ce198880e84231d743a686ff042a00b41088743063e203a108c75704221d7411983350e1908ce1088215127a1c32108c75d042a00ba016c02d06820d2c3e283490fba2154286847b0ea100b61a5802d03e31f3422c850d0f7d00b61a487db005a013643784590a1a20a2016c291125e0d041a4802d1196013410a82b104660d3428682910b920d043bd88170e62210c0bc84970b620c3c29f86df03e20cb40d5866909da0a8415480a904f602940598629027e188c0258251042108ce10a8341069e02c4286832f023a16c436f8669055206ac17a87970fe608ca1a7c3410692013446342b1852217241a0892f05620d3421e832d082614fc308834e8a7f1dec3cb81790c8e18f428ac515017a005a21ec2150b621b6435c86df0cd20a4449789df0c2210f40d58413069d10f6154843d0ff10d3e48c85e50a8a1a5432d8760869b1ecc3b18611092e135432d891912e50ac614885c9068224bc1a6832f06660c3c3d9877f0406184434c863305610d3610a83410b621b7c33482910b920d341a7892f13be14fc05884590552207c40187190e3606ac001878900fa126c2c1893e8a7f1e941a0867108961eb2158c69b0efd0136026844d0fbd013617787f30a7e16844d4885b104e21a406086510562036408c402d925e0e0c016804d08ee190c42b85b50d5e1eac447894a8d5f0d2c32187c506921f7442b8851125e00b423b804d06820a6c2d886d90c5e212437383370cf1190e497802d08ee01341a586430f9e16d435e86af0f391af63db847706960d0414589e3066a0cdc4e687810eca12544ed84a68c8724bc0168477009a190c43885b501321ebc357c3311295190e497802d08ee01341a486430fce16d404c82711295190e321892f005a11dc02683410b621b6431780530b6a212437380e3066219e2321c92f009a00b41a5834906820e0c3a887570e861d043ae86430e7e22dc278802f0e7a1cec24a88fa8c870d2c04c8740805b00b4466850d070d13c6296890103561bbc37586690d762314154857f087a13c2017c5b5005d00b6016819b90521164428402d8706066c0168271122222dc27e83310d5e05e40318955027e139438144fd9222082c13887b5066e13f2016c34b0c860d241a0802d0ea21f7423dc8230ce208e6228884c805b01340cd8909069226ec4c681b9068216c436c862f0d721b7c33486d7111622e41a785b5100e253437380e30d7a11ec27e80a9089a16d43648291097a00b43dd86c90ac21b3411c402d89be00b440686711049203626f83b511d2069c0d88671101913f63bf876302f2018c16884fc921324ec36ec5b10db218bc42481b988b220ba0cdc34b0336242419a83370dba1d043db81b90f011b764848337066a0a6c1a483410db924261a5885701321f3a0cdc04d0696066c321c7bf08b21f120dcc76502f202fc48480630c85066e4a78349068202643a887dd0f1e209c0cd81b91355253e1a5893b013212a43e7493d89521d723efc74312661f7a49dc857095316d4254493385120bbc273404d86960d241a0804d0ea21f743e28671109a2154493c50d123f114441147238f2a018c15e85e888cf253437383f308ce1c8a2a8c5510cc51ea60d587a88bbf015c2ef867c911b018c3a783e48453069c0d781ab0662223431782a30452201c23e827d03611ea629687a8901705c4405490b8a8a135247dc29113ba196c47f458187e6160204cc0990bd60e0c01a81f588b207d2017c89301c500b6017802d09f1026604c83868f7b218c06e875c8c8704fc02d864285631724145830f10b6168417687bd055e0ac443487f3004a027444047bd94060bb411f82cc8f17191c2f4428f8f1602fc17d828f14160ab23c2c78505591e0e145878a8b7f05140a3857d057d0a7618e8333053a1d0c3c182fb037a16fc15680c10f7923d6058832f1155164614585a105f620840a788e110d2164214fc0bd0bd105261c6838b00fe05220c6c29f03191a2e19d868a913b16a444e476985161c7214ec3830ed1063614e818c8387070c4f342d78b520b5a152c2db054900d61778034913f001444f48158b5220520cdc2ef033523460078996913b0bd444e48b18b5a24ca1c8c60d0721209e1778a088ed304743b4482185f623ea168c0bf05a1037e2d780de8cab12f432a4271870609c2400c5a7123d1a462d3890a886316a44134413892e124c246876113ba1a42054c0a904fa0a8a119c04705ea0a442e484130622033c155880b013a046403d895b08e6)))) (q (q (q (ReplayFast.packedGroup 6 0x198a15ac183125d0676008819d03e20c5a155c50d03a10a8e2848850853b116c147c28510a90a1e229884c850b143427f421f8bce087c2f042838a72002a0b6c1bf02d909c62e186f084a706bc3fb425185da27ca119c4af046505b603d816d04c6177a127c2630cf904f609e80830271092e30288e2847f21d42d087b0846716242c18444845f08bc2d384af0e3e10fc1f6848d0bc508be2a18388845305441bb42198c1626d210ac36d059d0426143810884270a240de8218841f181434d4207837e10ea0f9c051114d07c623988a2817706f405d41d5818626b20e1c547013107060de82b4837311342ff41a38906068a0d4c521047d068e29885dc80a316e4028418b8a121c1a0b3c6c90b6a211a0b1c28503e6251a0a9c6110b9217842f1810f0c8a094a0a4c1d5033d04962e888f6824704f409c805f00ae1bca059c8bf00be0af204cc00500b6071c4c44085805a1164367850b005901be03185e880db01341c34067889a11644124035806a02cc0d482a880a71d6c026c509005900d6314866503462582016c92f070600ac3a880350ee605e4026849700a61eac016832d110e01b43c7402d805600d43b9892f009a125c25e802d0f1e21544a1869a805b00ac3a88035009a014c3d582e310a21c84419802d125e12f40d585b10dae1b7c44586870cd20262026c02b006a1dcc3a8838310ae013444783350f561e7c3c7404d8056215c2da80350ee61d44016892f097a01343c7879f0f560b8c2d886d70dbe222c3438166809b00ac42b803510a21c844198751005a24bc25e890110aa1b94377888b0d0e268c026814900ce264a036c063128204fc272895c806b00ac3a8802d006a01b41978333053a16443d5406d80da01bc419872110aa16c436b86df1172222c343838b071a058c0af8663045e08c42f885f50bda140c429406f90a201b44048721106601bc3d581ab03821a1c334838b071a0214127896680df00d4029c5a10a3d00d642888090e4220cc42b833700a601b401a87ab0b620cdc36f86d90d0e19a4317838d0f361b9c0928228806b0cdc03688550bd60e0c28685b102461f1401a891f109901b6026885480a7214442a893b009b17ac1c182df05c61f143d58035124e2132017c50d104500ae026802b125e01b402985eb005e232c037815308b20b420a9c06f07061dec3cb8179092e0a3c3d983190fca2714031851480df0e0c105832d063601bc30881530ec6246c17f84970b9213542c585891232150c1a686bf022222ec21241538b420bec470886902a61e0c05f878482a71d9c2d5890480df1dec3d987830fc900ae02981f1005a085449784bd02a616c410a86d70dbe22a44458687005627ac1c5838d00fe01bc2df857d133e18ea0a9c05303e200b410a892f097a16c436b88a9111600ac4f586d70dbe22a44458687071a16fc4c9405380da232c029832f06660a740a985910561054e2c887b280a707c4016821500a616c4091c6d70dbe22a44458687041d014e029806d03e200b44658215125e11642d886d70dbe222c343866905460e2c1c6818b049a093c0af850d0b621b5c44589eb115200ac36c86b90f4a200c2d082fb046617cc2b684a50386081a029c06d03e200b4465821500a61e5c09187b3016222ac333889b1152222c341820e8247168417d81bd079623844e882ac80a700b403681f11196085402980e390e61164282882c80a7210c39888170b621b5c36f86d9083e22a434386b90f660e2c1c682fb00a60574416804701f603f406580b9081a084a036c1f1005a00bc4658215125e0e1c03680e302461df42d886d90d72054c3cc82650a1a20bc128817912ee0ed429281a10456016c0dc827100c62554272864a83730bec28041538efa082c48882fb0eee06e2091c0e3070e08542d886d90c5e0cc422c850d0f4a0bec0a940e3842a12f407185b10dbe1a1c10a838d0efa1cd440d88470dae107c454888b0f6a16fc17d899302461e62071c215097a038c2d8406f80fe17c40a3823100dd038e2da86d70dbe22a44458687005627ac4d185f104960e2a036c5eb070616c436b86df0db222a444586870c5e038c0368799041e0c743f38283065e1ed2141c2fb037a0ab406080b9029e0dfc325420f93d600ac1c5838d02c6057c141866280db16c436c862f01c6206c36b888b13d622a401586b90dbe1a1c199818b07160e34127815f085201b44c186ad0d9608cc10785f0846715ec2de83b90a5e13aa107c81b111612f42f9820f07d20f64270894907ba0ef42168281042d083e029819483e300bc0f840e38b6a038a017c04d119600bc10a802d125e16c436b86df11161a1c334820f05560a8c22c8233065a0b46286834e846708541688233069d0b4610a838b13d612f40d5824f054225140a4850d0e310a8e058832f05a20a8c1c5838d015211640d781ab0afa058c0af82330be208c4477434f8c221db4485878885a302c449c42ab85560ac622c8a008557116428685eb070600d42b642538a6e1a4a119c4210c220e2c1c6824d02ba234c26d848d094a17d42a789bf0af1083e0168215119616c436b888b0dbe19a434387d3041e24bc3bd82f513be011c487821181ba1f22107c7b30e6227ac058832f07160e344ef82a90546058c0af8505035615f42a888728133264c1c682a10afa051a029c977041e) (ReplayFast.packedGroup 6 0x72a16ac00505a9107e0028786881b00143c6417b800a05ea0eec00503b90976002825c87db001435843e7800a1fa21efc00507cd0f2e0028880875b00141d643c7800a0f7a022c00500890f16002842a811700140454375800a0dd21c4c0050fa10dfe00287c686b7001424d4259800a0962190c0050ee90c5e002871085af0014387407b800a01ea168c0050c010b3e24285dc858300142cd859307460e74238860081130224324429f8ab60d942c6423d89e608f20c7c4f3031d04a62798128805722c40154271922e00aa10cc2d70055077e1e3802a83bb077401541db8ab200aa0ddc1db005506662d2802a82db141401541538b5a00aa0a2c4f3078904b627981de8243155c01540f989e60662067c4f3037501be279850e806f13cc09640338a0600aa018c28b0cb9003e19182c0801b05141c64005806e00c400780050066003430e844d08ae116c39387290e02110c257873900de233c38a408988b61872037c00f000a0034036c3a90c3900ae4d0886700da1fec07c86150796061401587b10e5e048403782dd036a1f2a037c06f0f960484429806d0ff60f2c3978459019d01be04480a5005601bc4fc87b0824301b43fd82fd0795022603687fb07960bf403687fb01f2268443386150796061407e808901ed03e6429887500da00ac3d880011342219c1e587fb030a21cc30b88d307d9033e226882b0712217a037c0cf10ea01bc42940cf9342219c03687fb0c2a033a037c06d00561ec4000833b067a0c943ca877900de1f8a067c3cb00da1fec17e89a110ce061401587b10e5e0e8c1ce860104c20d6c3ca83210fc5021617e80e9073a09b4387406f9342219c1e5806d0ff606140378153027d01b601587b105c610343ca821910ea01b43f185bb00561ec413c83cb01ce214c042831310ee1de409087cb1342219c1e5817905ea09c407c880b01fa0b4414f406d8796039c036842510ed01b64398883043221d41e589a110ce21cc01587b105c6173c067817907061b842d886df0db219a4317868b0f2a01b4037816d04ca04fc1bf847711e20e4a0b6c0cf1342219c1e5817900de018c27285e900b6214c073808510ee25f4397836f02d9033e01587b1043221d41c186e107962684433872f083e0d0421687cb06da0da41b58877019e01ec2da8317059e21ca216c779085a21ca20fc77910e6107c3e5842d910600ac3d882db1126086443a802b0f620b6c1c186e11082204c396814106ab201c23e82db1156034c05680a706aa069c24388a6883f21cc1e586710a1a217c228882a881b221410c887500561ec417183830dc2104c4364317868226844338935043221d401587b105c60e0c3708813062e21da10cc873081a21dc2e1885307962684433872f04321134067885f0ab61f82209c1ab0a5a0b2a1c4c04701ba133c476890c86ff018c3c5415380c61cbc0a94271808209c414a889c84e316a417a872f007a01042f4837510d5094e129869684cf0e8c1ce82670e1d01be05b80bd00dd08fe1ce83a304e61c3a119c2fd01d108762d387c71251008e178826f0c1a13a42d48953121a008c44e415380ae016c02f870f0bd20e24323406d8f2a1cbc02d805700be1c8c3e8821c8057214c20f82330ff6214c22d808510ee1d64015806d10ea172414d823f0516054c3038755021e178424688350a3a273c17d88e082a700ac0368875053608fc08e815310e501b64d0886710e6175411987fb10a6116c03688770c1600ac2e787590e5e113410c885f03061f44496422f91261772021c605120500ae14d82330ff6010c3e587e3024208fc43a89ef10ce214c22d8271005621dc4b7860710e608bc21642718fc627bc433829b04661fec02187cb024208fc43a841310ee181c1bf82330ff6010c3e587e3024221d4209887704e221ca209c41304670bdc119437f892612341bf853b10690dfe2e385c5106908ce429845b0eb2214c1bf841f030a08cc1d1437f93420dfa21dc25b0735107e22b886686ff219c30b8872846709bc43941b587460e741b08600808710ec429837f10a606d4397828905d6139c215818101ba03ec02183ec836b2684433841f10a6116c3ac81b508760374119443b885a214a217c3350a5a1e8a216c44d10bd06d6429845b036a1d62212c08510a5107e43b84138ff610361d4885287db116441541b585de0a2415788e1104206d42f443d985ea035414a88b31139086622d844d08b2021442f882b043221da090c2df1082204c2d880978b760c7c1a1827f05be1b5c36f86d911520fe4343862f057e0c14399838d112a176c04b8469024216021e5c37f10a50ee618286270bb10ed616e89f88753116c04243898ba6174441a437f88b61d620f9c0a903e50d562ee852d0bb616dc23e81af034e16c40d886d9014e031a0d1c5290346014434b40d7886a035c223435386c624ca074c3a30736060438740e181d2026c070434f8b961572165c2cb0e0a15fc492434d8b8214ca199c5fb0482148a072c33b01c9046e0a8811a863716dc29385d6862f16c42da86d70dbe1b6444586870c5e268c2f88467071508562d4821482970d54182814b0be50bfe13c81ab06420a8211ac353060608d42f842d183ae2342167c42709ba136c23b8838857b14b44b1420d8b761b5c36f86d907f21a1c31783030e660e2c2ec822d041a)) (q (ReplayFast.packedGroup 6 0x1e3c0e085890b0a018c18a81fd050e01ec18b8159026e028c4ae4287866a1e3c02b8137050719540be421b88c2123a0ffc42709b5072e21385788387061c27284da832705fc24784d8829b0534272837f032601ec25988c10836108432688230b9a042c11c414d86fe064c03d84b309ca053426d419384d213942ad829f095a06642bc841b0c9a172c1a781ff032506662a385390c99053613484e502e601ec2ad829f095a132c4af85790a8e1932047c42709b6137425784ad109a1284229845100b21d440478822812f025c2d8413f89d21fd4134813f0ea205341d08173030e01ec14f84af050d0536274837f030e1daa09fc7f504d20e4209ec2df05c21fd41c887508273090403d411189d2159c21385f90b1a16a41bf83890f8a1fd43ee82df1131042e2d384af0bf902ce133839b030e0b5a043c06305161d3c0888139016618740e381d50cb2016c2c2810b027a04fc115822107fa07f410d808700f504fe0458907039504f6326864f13b6022c11040998baa1fd44478337063e1eac3b987dd00c60a2c3a78111027202cc30e8659029a070c14180988273018c09c813f021a2572088c5d3022204f2090c199024109ce1df868d04e5094e4d985e0849b13a41268259071612cc3af406580ca094a006c0650019034e03280d2812f019404b41a380ca068a202c06508090836032820c87b70194453400380ca000a1d2c06507490f5e032879a87ab019435b43d380ca18b21e4c0650ac10b06032842884e7019434b41b180ca06c2136c41b09b908f62858509043b20b40c5c45910a905be17187aa80db1a840098015001601b20b3c16f04e5037e206839d07460d841f340c184b208aa035c4af088101a613682d104b612dc11e821c80cb20cc22b883300ca113441b406588160194257884b02ce062c37c406589fa0f5c1ea83d300d601a403280c10f82037c3f882df0a0210241ed88b90c61037e20484070f4e0f24419840b108e0f5c1ea83d300d601a403280ef05ee037c1bf82d710961f640b386f50df218bc263874907b61dbc383817f0582260206fc3c90812101c3d3883305ee13cc023818501f60e8406d82d0818320cc06f80c109e7116c3a640ef8846061c26d40c18812101c3d382ed0b5e0a2406e899d11fa0302070c0ef01c20aca278c1c513f50f26419845709e20f243f8883308b2207c22d840b1096186c283802c879320cc22b84f2818303041e444f389ca210a278c4e910851256213837e811b135c04684d28817102c3f884f10a06210c368850509e61254425850f8b4e12bc38f450589e2102c3f885030a0a12bc24a884a8a0b13c442186d109a6108427ec81f08b220ca279c4f1092613ca205c84309e21b4c27e85c5081513f627886d30812101c3d385a111ce13f2281c837089a20ca280c50b0e0d062e263884308120f5c1ea83d300d601a403283db0315102e2e3840b092627fa27ec5e3021e13ce246840a89e3115c419443d830a13721dcc5bb077108d62e08234829717040a5431d870610f2076c2fd01d905be179816e82bf0c740af42db85b623d2186c2fd061900161788004853f183414f44bd897a18620c4c4bd0311127625e849c89db12f430f43af897a0eba24fc4bd093d136e26d865289b3136432944d789ae194a269c4d30ca5137626e86528307060c3294187830e194a0b8c1710ca505ce0b98652895712ac329448f891e194a246c48d0ca506160c28652884f109c32944cb8996194a211c4230ca5108621086528993132432944c5898a194a258c4b10ca512ce2598652895b12b432944af895e194a20dc41b0ca5124e24986528833106432944e98c16194a0bcc1790ca505f60be8652892f125c32944e58c2e194a271c6110ca51386307865282ff05fc32944d58c2224ba24ac3a91065102e00a801300160f22204c03310850f6e26f83da880f101c26f8495107d101e204840b07b622e436086d70dee210c2d882e505ba0b8c3a687c10fe209bc011884b02ce17bc3098233080d126e19c88c2892b142442144078b821f621edc407081613d2129c25307b50d6617282e30e8903e607c859c82f70be4363416b84ce05ac0bd83e706b20e6a1d3c68f074d120e13482f9072318341c8425584c6095403d40ed885a076407688ec86ab020c3f641f384c222f209ec13d062e04e2006c2770b620a9449186d70dbe22a4343800d057d034e19880d3034e00644038355016a177424181f286af054c1ab4011801200440628994861b0604186439187220e6c0c0837e86770cec26f87a888270cec2094467907601ea167c33d059d08f62c685cb047905be233816f0641048609085f888f710b407d447184f20c8c15043478b5222d20afc34702be0e32233c27307360d7c216402386c6008a1bec33906f909ce179839d074609cc1e2439585fa0e54168837381b20b320c6c0d900f501c617a83d906e622740b4807112610036006818c864b0c9423387e4840b099c074816f07cd052614b8205029111a6008820100c6273a233c33d06761dec0318796836b11743694005800a06d2042c0050109099e0028266847f001411f4233800a08ca10ec0050439008e002802282d300140b440e9800a03a221ec0050cbd048e002812280570014015442d800a2432215c00511f110960028814872300141c841cb800a) (ReplayFast.packedGroup 6 0x8ac11180830131018613481bd05ee0c24115876b0042020c09880608133054409c405f90aa012c04c805f0af20fec444405f87c600c43ee808b10ae16ec02580b300be01643b9832b018206f41118209051a00cc0c780c30fea225416c813d05ce1f1444e87508187053424186548183156c12181db10b2088c4a681a103921bac4a88850816721fc113409984ca2152045c04b0b4217842f285c50b8e19340188855010f0994266404b8096215c2a288548097012c2a088548097012c42a406d87c20fac2a5404b8332119402587c500da21640cc850d0aca208c348823880db00c43ee806d023a0cac4a686ef0d0e00443fa802d05ce0d24061401184ca06f40b383ed03e600441e2835f06a901b601887dd0ee601543fa831f005a0b9c1a4808a80ab0bac06f404b8096216402a850d08ba208a02ac1990b9a00c43ee8809095a044402a875105c2025c3fa81c302990156132880905f604f404b813e8097066402580550ea200b417d87f5030a1daa02ac19900960b842d880310fba0d440cc85bb0dae1b64445862f021e175c4a6847701320cac3b985710325012e01887dd00961dcc3cf865480970d4413f85d5023a0cac48a849f07721b9407f888b0782268c42684a5086611d42c284610a3e1d42018c0310fea012c3a8885504d20bdc23080b280970be4102403190aa00c442b88ad089100c60188859018216142d1802d05ce16c436f86d90d0e18dc31782e7051606f4132806d0ee60cdc0b08055018608ac1a0834b00960c443e280ff04a20294093406d8b6a021c23b86e70bae01b4292839300c61872061c33712f1030628f809d8a1a1c5c3a840558a4a151442b8337129900c601885cf00aa17f42d3884d0b06147c229875080ab173c42a80c1006204841a0837107120d741b682590fea1f1416f809d0ee60cdc0de82d3051605740b081650ea2109c17d804109b20ab40f78055028a0c52060c857115a092a04ec38900ae021c1b881bd0f3e030410d875080630a2c04e8125021200c42e7812f095a1dc4326811b071100c601887f510b2030c2d181328187027408481bd01860a2c092851f0ea2114c27f884d095612c43268255083213742008a04818700c43fa809d0516043406183410622173c42c834b04261f12061c10d018600c43fa81090992021c3b9833702ba129408c885913461bf4343838d05b2053a08cc1090516027409285cf025e12b418b811b0c99043606180310fea042426480870ee60cdc0ae809d094a0a2c2c28771062e0d040c1875105ce0e3433f888b021e268c42c812f06da04343e2410f894a12b44d188588213030c01887f5013a0a2c084810f0b9e04bc18a8771062e0d1c0fe83410f8a11843a881690ee6043425a844f1099043e04e8031021e1fd4252828b0212173c09783150ee208041a0838902320b64091877313ca0cdc0b284810d021a1431786b50bba130c292841510aa09642bc41238e9e272208cc031013a04242e7828b062a080423087510d8e187405c89f282131fd42528108821f1fd4252828b02b60c4442d85cf10ae042642c81090ed2118401641098fea0b642d886d71116268c1a587c505de1952018c0c3006207ca074c173030e01ea061c857115a043c236868880630274018885905ae01f40ad83e70682129414588090b6a0bdc133871d01d202cc0b5815d10a21d441d789a30ee6119437a86fb090218bc35a85d70636130c22f852b0809027604e812f037a04241c48122813b11cc0ab809d061606f412a82230332215204ec15708e60ebc061809d00f604643fa885902670a3c016410f90ae1724087411987ce061c1cf409d88e6055c04e828b03fa0c3c2c2847e813b015404e8087023104be2fb81bd0247173c145831108e6055c18782030c9a07f403d805910aa03060cc80c0821311cc2e7828b02120c3c327811b84d62152084c3470f8a11cc2e7810f051611a41a0835d06161fd4084810d0ee5043e42b88ad0bc2043c29e864c821b0b7c19b85b10dbe1a1c42a89e5049a06640e54109821a18740e3824e818722341f2809d03e102ee2a189c681470b9c17187510f3e1eaa045c5b50fea2024449894d0bb60fcc045867f1116268c2f88511097e0f4a045c3f30b6a1c84404838d071601fc04585f1028e144411883d481170fcc37e8381098212241e986a30a26154c183830302860422036c10d0c8e0e0c045806300da028c3d58331111e172408d8125062a030c0fe81230176016c09a805700be187403d864f02b610da091c5c902360c540fe83830266235410788548177100c05d813a823717242c581548187049409184910177126432640a38116018c145888d0e9e028c073802d10b20e2402b8175026d028e051812e80db022c031836b05220db41b4812500f601b43d5874f04a101b602b88590706223c036859f005a02ec32685490932179409d84d509da05f205dc0e70506100a036c05710b2172410f85e709aa01b4276817d0805022e1c187dd110e0c7c3d58857115a022c061869f05da0e0c1bc85c304962152045c383082202ec30e865900b607542488499023604dc144864d06ee022c29e8241044d055610f84d510a904be45681c081470cd418f83310f1e1f743d58063010e028c1858155021a04bc30e81c704aa0882051c31f0fba0cc43d5828b066a))) (q (q (ReplayFast.packedGroup 6 0xadc0f78047007a010444e83c506b60b342c7858301aa036407582b300f6017403280a30f5a17fc0cf81fb0f220cec0c8885c814700ac02882f5056e0e540f78047007a010444e83c506b6163c16680d501d6160c15980d900f6039c02e806508a2103c3d2819f03f61e2419d88a480cb2194228883080bb01743de81b510490176228882f0c2620b2028c2f500a201740f780ed059203ea02ec59303ca0b52028c59300a2078c16a4051852a0a4c01e8041078a011c20782f500a2117405d4051852a0a4c4b4402b85ea05b40dd802b00a207bc01e804103ba0f1414a829304e20f2c20783df078e0374228883c80a307ac0dd82f500ba0adc028405d80ba060417a859b00ca037407980251039019614982950b3201740c08073006606ec0a982f503be01941b182c704ae03cc01283ca80cb01740c0802b05ea0e6202ec3c504e20374028c03302da2184228882c806b00d442a403f830605c403d403985c616c436f866907ae06bc0d38064806b0b8c40b873100ba21e419880390b621b7c36c86690c5e00d40d14039807201443e6845b04221d6a01cc0390fca01443e6805d070e21ec22d875b05ea10c201cc05d070e21ec02887cd0b52116c3ad8457089a218425780dd088a165422d875b00a21f34226886101ba01741c3887b0b520b8c43c8457095e11142cd89e101ae09e42dd83130ef605e40518017017a03d401c803f06ea00dc10c40d784f20b8c02e88790b760c4c3bd838710f6116c3ad80b707b1028e02e838710f601443e685a908b61d6c226886101ba0bd447e405d814601741d484570da9028e22d896f047a00b202ec3a908ae017204cc5a7021617e404680a309ad017643d845b0eb60b8c40b873100ba125c3bd832f089a1164430882d021602641a0800d0f99017643d845b0eb60e0c2f18583089a1164430882d095e042c2fc8249021612bc04c805d09ae0e2411440a98b0617e42fe80a386ea0e241248228813312bc02e8375021501760c1842309b5014611e884f05be205c398886f0b621b64317805d10f2014442a406580ca028a028c27705be0cc415081af034e22ac403845b00a202a404c405d8e62205c03e87e50f2e172406b877b00c6215422d875b005a21ec0698017017a18e402d82070016179c02e858b02ea05a41c4890681af213c16d885480fb0b7c18c807c81a7173c05b864707120dbc1b8817512e9031621384dc818721e417e89588183096c21640bb89ca06141d040b589aa1122026c2f104de0134272839a809b139402640b385e206ec1ab40a3867a16c444a86d90afa15ec2db85b90d7218bc49184eb0bba0b3c05383ef074a188204fc5b101371b7c36c86690c5e0f5a032c52b0a4e0b8c19e85b10db218bc23e806504fa029c4914097835614b404b40998362034a04bc33d0595025629685dc812713943b5408b817e022a047c4cf01ba0ad43e140718d4e116442c401b803a006c15440618b460bec2784035815200d2001c00300c1006612e85788007000c42a80110f560b8c3ee831904f2142442884df0b62248c36b86df0db222a4334841705fe00640d3878f0a1a13fc3b980110f561f7413c8721101200b405a8859012a12e42d985bb10ae087c2c5807080fb0d0c006400380221eac171863510aa00443d582e30fba050400887ab05c6057c18c898f00fa0e2c1c6807f023e00443d582e3063209e42d886d707f2000c116830080fb00443d582e3131e20640af831906920d0c1a288590f8a000c03e889d0a1a165c41184250471000e390880900060a8a038c773014a1f7439088090ea202d403880930f8a0d0c32b401190aa1424008408b82f203f2008c855002200ca017c48d09261932008c855005e215400887f504de0bdc043845d030a0e8a008c01108a221341e6803710aa118c22e8751005a21642d384af01ae1c7c4728441088626442c4843301c2193426b83f709b50046176828908a2213442880110f1e022c3fa808f066a14b404b88490bb221642d985bb0fba0db41a3821503520c3a04bc4df0dca1bac45c86bb10fa13ac2d883cf05ce1b0c3a881cd056d023e228884d0512215c456808f10b2261442a82af0bc202ec29b80f8811f022c3fa84630059022e228884d0b5e0f3401b808b10b2023c45686e30db6264404d809f088d023e228884d079a00dc42880110f1e16d404786f508c61d4449989a713c1023e296862f0bb20cfc20f877281170d4c043c4630ea1015e0d683b709dd01561b3837f05a2061c1d1404d878a061c002404b8206041c1ed404985ee0e6c1ce817305a100c61b382d0802321540088857115a012c29285e10bca17142e3864d0062021a008c0310116012402a801110a901263fa808b05121754466882310aa012405182e7009901260258525037a022c109885504ca08ac12883290b06233441180310fba0a242ea85b10dbe1a1c02480e70f3e0132024c2ed05121d440248773018a25ec04d897e80930bb40de874f00ae075c024404d809a1d42045c7c510aa00c43ee88090116017c3fa408b83e609a40de804b0a4a026417b876a80c300cc42a405f85be025a025c8550116012c3fa805f01460b9c16f87510f8a14341448823009b0184026885880c3099444e845d0306023a02fc0310fba022c42b85bb0096225c3fa404b80be012c03088548133) (ReplayFast.packedGroup 6 0xc54131810a80bf009c1458525070626044d8806f11b6031c0bd8913002d013e05b875b006a1ff417e802700c21dec40b8731009e21ec1ae805f0a5a027c46d80fa80bf00d43fe80b70eb600143e6827700c21dec19e8923006a1ff4027887b10de0294285882d08ba009c1ae80b70eb60bf40728064809f02dc3ad80350ffa00143e680610ef616d44fa8854806f244c0374027804e038c42a402790aa115c01380bd0fca036c034887b06a2170413f885500be01843bd88170e621b4c43c832b090a1d2437286ef0dda22a41fc888b0c6e03d4182814b046a0d342f9845b0a2e040c08383dd0d561aa4356856311b20f2416080d1009e0b0c0e7862903f202bc1dd8531025602041fa402790aa19ac3f280db00d221ec1a8885500be01843bd818505fa009c3d9832301620b740454027817a218403480db0572017c17e81850222039c2c18589004e00da05ec44d10a901a642a845710aa17ac034896f00be138422c882d01be1f22034c87900be138442a838300d21ecc22d8001089a1d6c4308185017901a642a805f05ee03bc3e4885500be138403480fb0cd503be270885506fe113443080ef13bd046628589de81b721543e6805f000a19aa02fc7fd0fca046443c885508b61d6c06d881700bd046601a87b30b42045642a845b0eb6044617d86610229036e04787cc817b12bc26b406180c21d6c05bc45b10a9018603082fb05fa02863d980350ff9018642a845700c202fc3d980350ffa05dc42a80a107320b4422c844d105a218406d802681430d0403080bf0f6600d43fe80050f9a0b740bb8855017a02dc05280a110f20444045c66f0196022a050c061017e1ecc01a87fd000a05dc42a86d300620214073808b804e277a030c0a110de04643d98061038a168c1598855051a005c22b803d0115046601a87fd02ee046407e411b863a01ba08cc047043903960f680fa814304640bc80f701fa032c02080a1006a1ff400287cd05ba09dc25186d309c216c443c887b0dae0394454806f0cae0d0433640a1823205e407e8041007a03dc3d9879f055a1fac0508a068233115c42a411590d2238400b4037806e111a06bc1fd00dd02160428232818f02e418440318c1200c204fc5b10db218bc2098481067a027c18d80c70bba11f40d381af01ad041622e844f0caa0b7400f810482230c9400b40f181e21cfa086c18505f2024e049806e80ab00443d5404989c20122029c0530e89012602a8048812302443ad40dd81ba04340888750821b12bc3a9850d08a21d2a06ec751021a03743a9850d08961d2a088c45901f21d2a03fc27f06860b7c18f89f1071a19cc03f820d0f25043e2d886d90d721b7c334845d03560cb400d410d891a0432048c09108b21d42086c49311fd042e08a814900f503be25780ee82130ac43d5402585ce009439f4099895e0262012c2df004a1e7207fc421087903ee0c284e1074103e621084e909a503d613f8351128d03ce2e783890c0503c623188c881db09a403740eb847617ea018c2fd006210b41b2843a81cf0e741d189c302b208ec03d4031873a00c41d140ab81560df2070c5a7095e110442a859500e9012e19385c1100a058c02540c19382237439f408793da1fd4043861310a9021e06082fd010d030622e817f074609bc42a40858182021206fc4af021603bc1bf40dd89d2143a037c06f0f1d036622d802c81af029c0d840cf89ca0e741cd817306410316306829f01d21362051c4f509f208dc0e9401b85421fe41bd827b04fa006c1f8408f889a007a03ac4e9021501be47589d280bb139407483a080a3113c01d402b895a123426c4025803e1144464401f803e0bd4012802b133a03c42d7808e805700ac01280dd05ea0b1444f8998803f00ac01280dd05ea03ec00f80470082266415b81d9037601ec0ad803713c100ee020818301f500ae01285af01ba0bd4273859b00562664222801f0962060c422402b804a037413882f5059a0734273859b126600ac01d84df00a21b5c45c84f907861ba2028c5b108ae05ba01dc02501ba09c403a845d004500ae002802505ea16bc06e88fd007618fc02887ef0fea00f407d802b113e05440ec807b08aa060a015c0dd05ea139c138859b0055014600288f28077009400285af01ba0bd414a87f50076011c26787c308ae060a01dc02505ea20440dd8435005700dc374402590c2143441284591099008e41680050fde142407380231142209409488af095d008e0168830800b00ec00280dd00b90016028845701ae0bd406782d1000a00ac0c28025036e03640378023014602ec27281e708da03141e240d98a1a03644304025800a0bd40c280fd004a017406a81b900a10366226805081af078400240cf86c20dca02ec2f500b9014646680051046033c06b802500a2037411c40d7800a078417a861d032e0adc11c40cf85ea035402e40a3830a02ec27281ff078901960c280fc80bb23b423d405185ea23b421680f2807707ac0024027808e03ea002c027000a030407640278076114402881d900ba019407580d900f60354015803b087e033c0eb844d1046187401383d1089e108a032c05103b210b417a81e8807701440ec842d05ea07a402881d900ba10b40eb80d501b20374168807b0bfe008401d857710c1017621682f5061a063407b405180a200ac17a80e7072a)) (q (ReplayFast.packedGroup 6 0x172c03840378b4e01c201ac5a900e100be2e78070805316d42f8402185ce0082001c0d90005009600187f480430b843dc401d88b60242006c0ad014e0f6a004c2e30049000e11e801710a2000c04c807110121c8400487c505be003422e85b1021e1b6402a801d0c0a215a004c009002d007631786b9066a14b42178963012a11e408a801d013d003600b800310a20264038800b09d2215c02a82e30825002602c829d0ea1000e42880750ea2202439080e309be014400b803500b21f143c986d90d72000c17d87ab00fa1f7400480630c3a250401e804f00b602c41d8802880132024390807d0fba1e4c36c862f05be026403880e700720cbc42b800d054a002c302805f016a0d040d085e50b06018426884010939000e1c18017013201c402880590f8a1e4c36f86870dae22e416f84df004201242868823005e039c00185cf052e114442685a7001201cc0a4836f0ab606740794009813201c42e78049006a169c004854f09ee07340f780410ad201ec1c4892a8013020404c80710012010403c4003813201c41c187dd000611ac274402f90121c8405b80630f5601f43ee4009806a012400487c5013201c4073802f01920044274856f08d600dc3ee402f813201c42d387c5006a00bc23587dd0b9e01e403486030bf20d0430289e510ad01a607e84b5010601bc03440798b4e01ec25b80f28043005c01a861d007a013c0f7850d09f60514096882300e601e4123824508a22134070880100de01a402d8021031203f202cc927003d014600b809900e201643e282f5003e0a5406a80511139016602c87ab05f6009c05c82ac80b3026403888090e4201f402c87dd0342034c07d82a480b30b7c04c807110121c842d8807d0db21f7431785cf01a6039c01c832f10ae003402f834100b101d600b807500aa0264038846109d1026611e8132811b002c00b408989d201c203ac38305360a14050406b895e01c2021c26f09ca0062015c4570015006e36f801b0db1002e284850d0056002c038802d805a00c606c89d4805b1fd427f802c805f00fc215402b89c609bc286801909fe024200cc18513710056179899c80270bf405d400b89c60064046802b0a86002c00984af095a20f4229809101fe0332009c00b011a138c06284950239002e01585430032123400a800b00260224018808c8057023400c85c30056109c021837f005e01d406e402b811a02a40c2801909c600ac04c849300d5037622681188133138c046809901520314259832100f615e42fb89528153023427180dd0152026407484dd01ba02a4271808d013203a40158019092600bc28684590d6502a600c804308b600ba021c08d084e0dfc2e184e3008604742c184b308cd026612f89e8811b170c27180990152124c20d899b04da023407584af007e0aaa054c019015203e432684af089a20f2075c55b01d615e207cc0190152023407c85a7023e046207cc5c309c6006405480db0bf2156c01f856b09b5023604c85c309c60232054c0990b86138c256848d011b135c04680a9008502662a180190132048407c848d00d700bc00a800b0026113403585a70bfd048625784ad107a047e226864c8133150c00c8099095e12b441e80cd88a21aca04cc0190b86138c066845108b200bc04c884c823b170c2fe858d0b06159c48140198b86138c00c85550a6e094a001c0030fe9006629b855509c612cc00c84b30a6e170c27184c5084e010c03d85870b060cca08cc48d092620f2035c3ad0756113403585fe822f1e8415387fe822b18bc23e85290d7214b404a82bd0bb2121c0d6857b04e613aa089c6cb0aea11341ee4111867600ca085c17901cd040e03683a281f70cbc0734087865a021a077c50d002d021e19c808701cd038e019801681af05fc07340cf86820b5c1cb865701960bf44b640c789ca038c0674095866a025204fc3ef077e09cc34686a509160cd4294405985320c3c18880d7022e044c03d809f018e016403040e78ee6247422c876c803719a435c801a81cb0e0c13b800681c70b5c0c3823e81bf1d7422d885681b70054009800b011101be0cc806e81a7034c03740b5816a01ba068c20500dd031e12a806e817b07cc03740b78f3e01ba058c39300dd018e031806e815f0c24037409f8cee01ba047c64100dd0116022806e8117237c03740858416153202dc05b00dd0206100806e80db09840374069844a01ba02cc05900dd0186115806e80bf1514037404f837e01ba024c1b300dd00d6132806e804f06f40374017831620b40b680b70eb6005c01387b3006a0b743fe80050f99009e00b80b70eb601843bd88170e62013c43c81150b4621bc42a84df090a009c3e682df0ffa017c024887b0b6a175c37286eb11721aec275845908720ef4226821705760a041d34049802e009c3e682df0ffa215416c84570091009e05b875b011e215200bc0b70eb6005c43c80270f66013e2d08110804f215401a801710f202dc3ad80270ffa021422b86d2802f02dc3ad80170f6600d43fe80050f9a01843bd833d076a02c442a40178baa02dc3ad802705f60a2c027806f037a1da4363814f00d20ab42c2806d017211a400b404f80c21dec19f804f10aa1214117404f816e1d6c292804f0f6601a403789b102322152034c02705160bec0de86c7029e0ab42c385850172005c10084691226) (ReplayFast.packedGroup 6 0x5c28489ef00020094001804310a9000e0008751051e0006000800d0012000c00587a1000a001c46d80450216006a006c001000601d4005c007002e13940768019003900260028001000e0024013801a801300140048016800b001400a800b001e1eac17282dd003e1d42005c0050016215c4048721007a003c00687aa801f001400a801109ca2152005c00500162152002c01d002a001c002810d002d001600a8185000a003c1588016801f001c08d4005802a000400180070026001401082dd0b62003c00a4013830a1ed446b8012804306143e782fd0025003e36f86690dae22a4003800f0fb6061417e808f06820b5c01d86568037116c02940158002000c02340138da6040a003c017050a001a004c4e505ee00fa003c9ef003613941c1800705ee09bc063809f00261d0c286874b0066000401e8015067e240437584a90e8e1bfc35d86e5111622e41fc852d0baa001c14d84df0116015c27581a507660f3c00480a305d2157c33a4013803627bc00382f709ca09bc04f80c70536001400983410a1a0154000803d002a0cfc48086e51116268c01486eb0d760fe42da852d13de11643eb87bf04fe03d4182814b046a07dc083811307d2137c02c84ba8037143401280310001005600b850d09fe00044f7800300ea010c0484009864e09fc1a880f500360d32003c007002a00843d980f1007a000400587b5067e2404375887d0b6200240154021802a001c01e800103560ce401080230676240437780170cd218ac016802f009a0302017c1ab08e202ac3ed80b30e8100b61ac802e8047008400a8023002d0086010802c805f025c01e402d802a000400180750086005a00ac01500ed006e28b804a802b0414003803d08ae00542d886df0cd202ac3a84015800e00b419c803d035616c436f8669118609d413b85b10dbe19a415480a5089e117449b80150e4a006a016c0010006001c19c803d03561c4c22e801a800f001c08487b28057010c3d04007800e008600b8001022200f2003c007002e0084011c00b0122143401640218caa001e00b80010006008400280e5000e008c272807880470b7401e80010356115c2d886df0cd2230c04380228043000400187ff0056009200fc0050f890006077800108ba22ba00dc5b108ae006a000c08d003e000402d8021005e00dc3ae845310c601ac02f8035008100de02d8060805f007c010805b0072013a010c01f00020bf406f40018042007c02d801704de000402e80bb005d000600b8021003e0bf402d800101d200be024850d005e017a000c01f05fa0bdc02d838301e200dc000809c8043008400f804f030e016c0ff80168043007c035804f030e0144168805b002e109c010404180b6010201ac03501d101860c28041874209bc00b403789ba135c210802f80d60742016c463105d007e0468041004a007c22c8194803f07d421f801f00d6011c22c8017011200b4017850d006d010600e8024806f1efc38c807f0fad00b60c181fe804f009c17d802c806b012400b402f80d600dc017803500820182006c33d0019016621c84ea808f26dc012400d8b62011c36c809b0c5e069c0d7847d100e0f6c006827d1245011e243852b045d0106124805900f500ee065803a807b00f4437403f84de027a01ec50d0335008601084dc8073061c4d7402d80e20ab2011c02300e6030c2d886d711521b7c33480050f9e261c052827705fa0d0415f80cb01ed008e2d886d711521b7c334802d105e00143e7827705fa11c424d87e700da034422e8022805b00143e78987014a09dc17e804700ca03f4039847109361f9c068850d00dd008e0c280cf0731008601084db0af211b4034804080431434005802d007200842928477004500e6286803f07fe00e44118089089a20942b28034807300f401c86b2807f022427f845108b21d444268025030a01ac26d8567084e013c02f402d805a20ba01ac06b006e018a016c45910ad008e2da88910b6100862b2850d004600840058081070600b404c80830f4a116402a402d80161394040402180421394044850d0069008600583ff00ce00840168095021900d6012838f13a900b6016806700460ffc2b8803508da136a016c02100ce0b641ff800b0992042c0c2803f0ae614342848085004e00b44b2805f08de091403181ef0b26160c3ea402180ce008c16c83ff00160084272809301d2142403e8085048a02f2049c00b012a024a033c02305b20ffc00583eb00ce0084272826f12ca027e06b83a280cf0ffc1f5800b013e14d4286856f0ae2010c26d8025005a01ac033404f80a2013c03d409f92ca042a010c021070a1d1204cc7cf05ba1ed2041c2dd124100d625382df0d41008e2848099004601341ff808301b611bc2b28025006a000c20e40838a36146401a8083004900d604480348133008c026850d03a213fc029806a812b1424042408b8eba1a743ab4083871e107201ac03500c502060048116804700cc00f850d08a2008a03ec50d0a1202140578101011501e613782fd00e60e8a03ac7fd00161ffa039c17701cd01c605f80e680df17ac25e40698bd6079a031c5f900e101862fe807080bf1634038405b89c201c202cc37100e101461b38070809f0d9403840498ab601c2020c5f700e100f62e680708073)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h56 h58 h59 h60 h64 h84 h94 h106 h116
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1054,(R u101 Z1940 101),Z3262⟩,⟨(R u7 Z343 7),(R u57 Z1250 57),Z2345,Z3615⟩,⟨Z602,Z1468,(R u116 Z2679 116),Z3896⟩,⟨Z801,Z1605,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1123 u94 94),Z2054,Z3317⟩,⟨(R u65 Z424 65),(R Z1310 u58 58),(R Z2380 u106 106),Z3689⟩,⟨Z656,Z1505,(R u101 Z2742 101),(R Z3921 u106 106)⟩,⟨Z864,Z1657,(R u121 Z2979 121),Z4019⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4122,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1169 71),(R Z2217 u108 108),Z3386⟩,⟨Z480,(R Z1366 u59 59),(R u44 Z2448 44),Z3787⟩,⟨Z705,Z1553,Z2792,Z3943⟩,⟨(R u84 Z903 84),(R Z1759 u106 106),(R u57 Z3118 57),Z4039⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4143 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1219 84),(R u60 (R u44 Z2242 44) 60),Z3534⟩,⟨Z540,(R u60 Z1404 60),(R u57 Z2493 57),Z3866⟩,⟨Z770,Z1585,Z2856,Z3961⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u101 Z1891 101),(R Z3206 u94 94),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4085 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),Z3294⟩,⟨(R u71 Z366 71),(R u121 Z1265 121),Z2351,Z3620⟩,⟨(R Z621 u5 5),Z1472,(R u116 (R u84 Z2686 84) 116),Z3903⟩,⟨Z808,Z1612,(R u121 Z2933 121),Z4005⟩⟩,⟨⟨⟨Z87,Z4108,Z87,Z87⟩,(R Z1127 u94 94),Z2058,Z3321⟩,⟨Z450,(R Z1314 u58 58),Z2404,Z3752⟩,⟨Z675,Z1509,Z2762,Z3926⟩,⟨Z881,(R u101 (R u65 Z1692 65) 101),(R u121 Z3038 121),Z4024⟩⟩,⟨⟨⟨Z189,Z4129,Z189,Z189⟩,(R u71 Z1175 71),(R Z2221 u108 108),Z3425⟩,⟨(R Z491 u106 106),Z1381,Z2465,Z3823⟩,⟨(R u7 Z714 7),Z1557,Z2799,Z3947⟩,⟨Z908,Z1814,(R u121 Z3138 121),Z4044⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4149 u56 56),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1223,(R u37 Z2285 37),Z3564⟩,⟨Z573,(R Z1415 u20 20),Z2537,Z3875⟩,⟨Z785,Z1590,(R u116 Z2890 116),Z3965⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u101 Z1899 101),(R Z3210 u94 94),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1097,(R u101 (R u71 Z1999 71) 101),Z3304⟩,⟨Z387,(R u121 Z1274 121),Z2365,Z3651⟩,⟨Z635,(R Z1496 u94 94),(R u37 Z2703 37),Z3908⟩,⟨(R u1 Z828 1),Z1637,(R u121 Z2937 121),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4113,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),(R u57 Z2074 57),Z3328⟩,⟨Z459,(R Z1337 u94 94),Z2415,Z3756⟩,⟨Z689,Z1513,Z2773,(R Z3931 u56 56)⟩,⟨(R Z887 u20 20),Z1712,(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64),Z4029⟩⟩,⟨⟨⟨Z264,(R Z4134 u106 106),Z264,Z264⟩,Z1196,(R u60 (R u44 Z2231 44) 60),Z3458⟩,⟨Z515,Z1390,Z2477,Z3835⟩,⟨(R u71 Z739 71),Z1566,Z2824,(R Z3951 u106 106)⟩,⟨Z935,(R Z1866 u108 108),(R u121 Z3149 121),Z4049⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1227 84),(R u101 Z2311 101),Z3572⟩,⟨Z583,(R u84 Z1425 84),(R Z2566 u58 58),Z3880⟩,⟨Z791,Z1595,(R u116 Z2897 116),Z3970⟩,⟨Z1023,(R u37 Z1911 37),(R (R Z3233 u59 59) u64 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4096 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1108,Z2048,(R Z3311 u124 124)⟩,⟨(R u1 Z404 1),(R u121 Z1280 121),Z2375,Z3666⟩,⟨(R Z647 u69 69),Z1501,(R u101 Z2729 101),Z3915⟩,⟨(R u65 Z847 65),(R Z1653 u94 94),(R u121 Z2943 121),Z4015⟩⟩,⟨⟨⟨Z178,Z4117,Z178,Z178⟩,(R u7 Z1149 7),(R u44 Z2119 44),Z3341⟩,⟨Z469,Z1341,Z2432,Z3776⟩,⟨(R Z701 u94 94),Z1517,Z2783,Z3938⟩,⟨Z895,Z1729,(R u57 Z3111 57),Z4035⟩⟩,⟨⟨⟨Z289,(R Z4139 u106 106),Z289,Z289⟩,Z1212,(R u60 (R u44 Z2237 44) 60),Z3498⟩,⟨Z525,Z1394,Z2485,Z3859⟩,⟨(R u71 Z748 71),Z1581,Z2839,Z3955⟩,⟨(R u84 Z948 84),(R u37 Z1885 37),(R (R Z3180 u58 58) u64 64),Z4054⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4163 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1242 57),Z2332,Z3591⟩,⟨(R Z596 u108 108),Z1432,(R (R Z2618 u52 52) u59 59),Z3884⟩,⟨Z797,Z1601,Z2909,Z3975⟩,⟨(R Z1046 u5 5),(R u101 Z1934 101),Z3258,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4079,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,(R u101 Z1941 101),Z3263⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),Z2346,Z3616⟩,⟨Z605,Z1469,(R u116 (R u84 Z2680 84) 116),Z3898⟩,⟨Z802,Z1606,(R u121 Z2930 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4105 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1124 u94 94),Z2055,Z3318⟩,⟨Z436,(R Z1311 u58 58),(R Z2381 u106 106),Z3742⟩,⟨Z659,Z1506,Z2748,(R Z3922 u106 106)⟩,⟨Z869,(R Z1658 u94 94),(R u121 Z2981 121),Z4021⟩⟩,⟨⟨⟨Z185,(R Z4124 u56 56),Z185,Z185⟩,(R u71 Z1171 71),(R Z2218 u108 108),Z3388⟩,⟨Z483,(R Z1367 u59 59),(R Z2459 u64 64),Z3789⟩,⟨(R u7 Z707 7),Z1554,Z2793,Z3944⟩,⟨(R u84 Z904 84),Z1765,(R u121 Z3132 121),Z4040⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4145,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1220 84),(R u60 (R u44 Z2243 44) 60),Z3545⟩,⟨Z541,(R u60 Z1407 60),(R u57 Z2497 57),Z3868⟩,⟨Z772,Z1586,Z2858,Z3962⟩,⟨(R u84 Z1002 84),(R u101 Z1892 101),(R Z3207 u94 94),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),Z3298⟩,⟨(R u71 Z368 71),(R u121 Z1268 121),Z2354,Z3632⟩,⟨Z628,Z1487,(R u116 (R u84 Z2689 84) 116),Z3904⟩,⟨Z811,(R Z1628 u64 64),(R u121 Z2934 121),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4109,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1128 u94 94),Z2060,Z3322⟩,⟨Z452,Z1334,Z2409,Z3753⟩,⟨Z678,Z1510,Z2770,Z3927⟩,⟨Z882,(R u101 (R u65 Z1698 65) 101),(R u121 Z3039 121),(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z247,Z4130,Z247,Z247⟩,Z1177,(R u44 Z2225 44),Z3441⟩,⟨Z493,Z1384,Z2470,Z3824⟩,⟨(R u7 Z720 7),Z1560,Z2800,Z3948⟩,⟨Z909,Z1817,(R u121 Z3142 121),Z4045⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4152,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1224,(R u37 Z2291 37),Z3566⟩,⟨Z574,Z1421,(R (R Z2562 u52 52) u58 58),Z3876⟩,⟨Z787,Z1591,(R u116 Z2891 116),Z3967⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u101 Z1901 101),Z3211,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1098,(R u101 (R u71 Z2000 71) 101),Z3305⟩,⟨(R u1 Z389 1),(R u121 Z1276 121),Z2369,Z3661⟩,⟨Z637,(R Z1497 u94 94),(R u37 Z2710 37),Z3909⟩,⟨(R u65 Z840 65),Z1639,(R u121 Z2938 121),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4114 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1141 7),(R u121 Z2102 121),Z3331⟩,⟨Z460,Z1338,Z2418,Z3757⟩,⟨Z691,Z1514,(R Z2776 u56 56),(R Z3932 u56 56)⟩,⟨(R u84 Z891 84),Z1724,Z3105,(R Z4030 u56 56)⟩⟩,⟨⟨⟨Z267,(R Z4135 u106 106),Z267,Z267⟩,(R (R Z1205 u20 20) u56 56),(R u60 (R u44 Z2233 44) 60),Z3469⟩,⟨Z520,Z1391,(R Z2482 u108 108),Z3837⟩,⟨(R u71 Z742 71),Z1568,(R Z2829 u56 56),Z3952⟩,⟨(R Z938 u20 20),(R u37 Z1873 37),(R u121 Z3150 121),Z4050⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4158 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,(R u101 Z2317 101),Z3574⟩,⟨Z593,Z1426,Z2594,Z3881⟩,⟨Z794,Z1597,(R u116 Z2898 116),(R Z3971 u106 106)⟩,⟨Z1028,(R u37 Z1913 37),(R (R Z3234 u59 59) u64 64),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1109,Z2051,(R Z3312 u124 124)⟩,⟨(R u65 Z415 65),Z1288,(R Z2376 u106 106),Z3668⟩,⟨(R Z651 u69 69),Z1502,(R u101 Z2734 101),Z3916⟩,⟨(R u65 Z849 65),(R Z1654 u94 94),(R u121 Z2944 121),Z4016⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4118,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1163 71),(R u44 Z2130 44),Z3382⟩,⟨Z472,Z1343,Z2434,Z3778⟩,⟨(R Z702 u94 94),Z1518,Z2784,Z3939⟩,⟨Z897,Z1730,(R u57 Z3112 57),Z4036⟩⟩,⟨⟨⟨Z290,Z4140,Z290,Z290⟩,(R u84 Z1213 84),(R u60 (R u44 Z2239 44) 60),Z3519⟩,⟨Z526,Z1395,(R Z2486 u108 108),Z3860⟩,⟨(R u71 Z751 71),Z1582,Z2841,(R Z3956 u56 56)⟩,⟨(R u84 Z952 84),(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u64 64),Z4055⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4164 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1244 57),Z2335,Z3596⟩,⟨(R Z597 u108 108),(R u84 Z1434 84),(R u116 Z2630 116),Z3885⟩,⟨Z798,Z1602,(R u57 Z2923 57),(R Z3976 u56 56)⟩,⟨Z1050,(R u101 Z1935 101),Z3259,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),Z3292⟩,⟨(R u71 Z364 71),(R u57 Z1253 57),Z2348,Z3618⟩,⟨Z606,Z1470,(R u116 (R u84 Z2683 84) 116),Z3901⟩,⟨Z803,Z1607,(R u121 Z2931 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4106,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,Z2056,Z3319⟩,⟨Z440,(R Z1312 u58 58),Z2382,Z3745⟩,⟨Z665,Z1507,Z2753,Z3923⟩,⟨Z871,(R u37 (R u1 Z1666 1) 37),(R u121 Z3036 121),Z4022⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4125 u56 56),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1172 71),(R Z2219 u108 108),Z3390⟩,⟨(R Z488 u106 106),Z1378,Z2463,Z3816⟩,⟨(R u7 Z710 7),Z1555,Z2794,Z3945⟩,⟨(R u84 Z905 84),Z1787,(R u121 Z3136 121),(R Z4041 u106 106)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4146,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1221 84),Z2276,Z3548⟩,⟨Z545,(R u60 Z1410 60),(R u57 Z2499 57),Z3873⟩,⟨Z774,Z1588,(R u116 Z2886 116),Z3963⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u101 Z1895 101),(R Z3208 u94 94),(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1080,(R u101 (R u71 Z1988 71) 101),Z3299⟩,⟨(R u71 Z369 71),(R u121 Z1270 121),Z2358,Z3635⟩,⟨Z631,(R Z1494 u94 94),(R u116 (R u84 Z2692 84) 116),Z3905⟩,⟨(R u1 Z814 1),(R Z1629 u64 64),(R u121 Z2935 121),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4110 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),(R u57 Z2067 57),Z3324⟩,⟨Z457,(R Z1335 u94 94),Z2411,Z3754⟩,⟨Z685,Z1511,Z2771,Z3929⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),(R u121 Z3040 121),Z4026⟩⟩,⟨⟨⟨Z261,(R Z4132 u106 106),Z261,Z261⟩,Z1182,(R u60 (R u44 Z2226 44) 60),Z3443⟩,⟨Z509,Z1388,Z2475,Z3830⟩,⟨(R u71 Z733 71),Z1562,Z2804,Z3949⟩,⟨Z917,Z1818,(R u121 Z3143 121),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4153,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1225 84),(R u101 Z2304 101),Z3568⟩,⟨Z577,(R u84 Z1422 84),(R (R Z2563 u52 52) u58 58),Z3877⟩,⟨Z788,Z1592,(R u116 Z2892 116),Z3968⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u101 (R Z1904 u69 69) 101),Z3225,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,Z2011,Z3306⟩,⟨(R u1 Z396 1),(R u121 Z1277 121),Z2370,Z3663⟩,⟨Z641,(R Z1498 u94 94),(R u37 Z2712 37),Z3910⟩,⟨(R u65 Z843 65),Z1641,(R u121 Z2940 121),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4115 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),(R u121 Z2106 121),Z3333⟩,⟨Z462,(R Z1339 u94 94),Z2420,Z3762⟩,⟨Z696,Z1515,Z2780,Z3935⟩,⟨(R u84 Z892 84),Z1726,(R u57 Z3106 57),Z4032⟩⟩,⟨⟨⟨Z285,(R (R Z4136 u56 56) u106 106),Z285,Z285⟩,(R u84 Z1209 84),(R u44 Z2234 44),Z3472⟩,⟨Z522,Z1392,(R Z2483 u108 108),Z3854⟩,⟨(R u71 Z745 71),Z1569,Z2834,Z3953⟩,⟨(R u84 Z944 84),(R u37 Z1879 37),Z3158,Z4052⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4160,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,Z2325,Z3581⟩,⟨(R Z594 u108 108),(R u84 Z1428 84),(R (R Z2615 u52 52) u59 59),Z3882⟩,⟨Z795,Z1598,Z2899,Z3972⟩,⟨Z1030,Z1931,(R (R Z3236 u59 59) u64 64),(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1112,Z2052,(R Z3313 u124 124)⟩,⟨(R u65 Z418 65),Z1302,(R Z2377 u106 106),Z3670⟩,⟨Z652,Z1503,(R u101 Z2736 101),Z3919⟩,⟨(R u65 Z856 65),(R Z1655 u94 94),(R u121 Z2945 121),Z4017⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4119,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1165 71),(R u44 Z2132 44),Z3384⟩,⟨Z477,(R Z1363 u59 59),Z2435,Z3780⟩,⟨(R Z703 u94 94),Z1519,Z2788,Z3941⟩,⟨(R u84 Z901 84),Z1732,(R u57 Z3116 57),Z4037⟩⟩,⟨⟨⟨Z291,Z4141,Z291,Z291⟩,(R u84 Z1215 84),(R u60 (R u44 Z2240 44) 60),Z3525⟩,⟨Z529,(R u60 Z1398 60),(R Z2487 u108 108),Z3861⟩,⟨Z758,Z1583,Z2847,Z3958⟩,⟨Z961,(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64),(R Z4056 u106 106)⟩⟩,⟨⟨Z334,(R u57 Z1245 57),Z2339,Z3613⟩,⟨(R Z598 u108 108),(R u84 Z1437 84),Z2639,Z3886⟩,⟨Z799,Z1603,(R u57 Z2925 57),Z3978⟩,⟨Z1051,(R u101 Z1937 101),Z3260,(R Z4075 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),Z3293⟩,⟨(R u71 Z365 71),(R u57 Z1254 57),Z2349,Z3619⟩,⟨Z609,Z1471,(R u116 Z2685 116),Z3902⟩,⟨Z804,Z1611,(R u121 Z2932 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1126 u94 94),Z2057,Z3320⟩,⟨Z446,(R Z1313 u58 58),Z2388,Z3746⟩,⟨Z673,Z1508,Z2758,Z3924⟩,⟨Z873,(R u37 (R u1 Z1672 1) 37),(R u121 Z3037 121),Z4023⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4128,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1174 71),(R Z2220 u108 108),Z3412⟩,⟨(R Z490 u106 106),Z1379,Z2464,Z3820⟩,⟨(R u7 Z713 7),Z1556,Z2795,Z3946⟩,⟨Z907,Z1813,(R u121 Z3137 121),Z4043⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4148,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1222,(R u37 Z2278 37),Z3563⟩,⟨Z546,(R u60 Z1413 60),(R u121 Z2532 121),Z3874⟩,⟨Z780,Z1589,Z2888,Z3964⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u101 Z1898 101),(R Z3209 u94 94),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1089,(R u101 (R u71 Z1997 71) 101),Z3300⟩,⟨Z386,(R u121 Z1271 121),Z2359,Z3644⟩,⟨Z632,(R Z1495 u94 94),(R (R u116 Z2694 116) u124 124),Z3906⟩,⟨(R u1 Z817 1),(R Z1630 u64 64),(R u121 Z2936 121),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),(R u57 Z2070 57),Z3327⟩,⟨Z458,(R Z1336 u94 94),Z2414,Z3755⟩,⟨Z687,Z1512,Z2772,Z3930⟩,⟨Z884,(R u101 (R u65 Z1704 65) 101),(R u121 Z3041 121),Z4028⟩⟩,⟨⟨⟨Z262,(R Z4133 u106 106),Z262,Z262⟩,Z1184,(R u60 (R u44 Z2229 44) 60),Z3449⟩,⟨Z512,Z1389,Z2476,Z3833⟩,⟨(R u71 Z736 71),Z1563,Z2806,Z3950⟩,⟨Z932,(R u44 Z1820 44),(R u121 Z3144 121),Z4048⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4154 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1226 84),(R u101 Z2310 101),Z3570⟩,⟨Z578,Z1423,(R (R Z2565 u52 52) u58 58),Z3879⟩,⟨Z790,Z1594,(R u116 Z2896 116),Z3969⟩,⟨(R u84 Z1017 84),(R u37 Z1910 37),(R (R Z3232 u59 59) u64 64),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4095 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R Z2034 u56 56),Z3310⟩,⟨(R u1 Z398 1),(R u121 Z1279 121),Z2371,Z3665⟩,⟨Z644,Z1499,(R u37 Z2716 37),Z3914⟩,⟨(R u65 Z845 65),Z1642,(R u121 Z2941 121),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R u121 Z2109 121),Z3339⟩,⟨Z467,(R Z1340 u94 94),Z2427,Z3763⟩,⟨(R Z699 u94 94),Z1516,Z2781,Z3936⟩,⟨(R u84 Z894 84),Z1728,(R u57 Z3110 57),Z4034⟩⟩,⟨⟨⟨Z287,(R Z4138 u106 106),Z287,Z287⟩,Z1210,(R u60 (R u44 Z2235 44) 60),Z3488⟩,⟨Z523,Z1393,(R Z2484 u108 108),Z3858⟩,⟨(R u71 Z746 71),Z1580,Z2837,Z3954⟩,⟨(R u84 Z945 84),(R u37 Z1880 37),(R (R Z3179 u58 58) u64 64),Z4053⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1239 57),Z2329,Z3589⟩,⟨(R Z595 u108 108),(R u84 Z1431 84),(R (R Z2616 u52 52) u59 59),Z3883⟩,⟨Z796,Z1600,(R u116 Z2902 116),Z3973⟩,⟨Z1032,(R u101 Z1933 101),Z3257,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1121,Z2053,(R Z3315 u124 124)⟩,⟨(R u65 Z422 65),Z1305,(R Z2378 u106 106),Z3675⟩,⟨Z653,Z1504,(R u101 Z2740 101),Z3920⟩,⟨Z859,(R Z1656 u94 94),(R u121 Z2977 121),Z4018⟩⟩,⟨⟨⟨Z182,Z4120,Z182,Z182⟩,(R u71 Z1167 71),Z2170,Z3385⟩,⟨Z478,(R Z1364 u59 59),(R u44 Z2436 44),Z3784⟩,⟨(R Z704 u94 94),Z1520,Z2790,Z3942⟩,⟨(R u84 Z902 84),Z1734,(R u57 Z3117 57),Z4038⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,Z1217,(R u44 Z2241 44),Z3531⟩,⟨Z535,(R u60 Z1401 60),(R u57 Z2490 57),Z3864⟩,⟨Z761,Z1584,Z2855,Z3959⟩,⟨Z969,(R u101 Z1890 101),Z3205,Z4057⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1248 57),Z2341,Z3614⟩,⟨Z599,Z1447,Z2646,Z3895⟩,⟨Z800,Z1604,(R u57 Z2927 57),Z3999⟩,⟨Z1053,(R u101 Z1939 101),Z3261,Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
