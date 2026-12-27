import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2369363 : Store4 := (node (node (node (node (node (lf 155653) (lf 99517413499013) (lf 121510599237829) (lf 141304157438144)) (node (lf 1204243) (lf 401455) (lf 139103322218715) (lf 3277149)) (node (lf 100615985488019) (lf 35738221912093) (lf 15906414757) (lf 2080894)) (node (lf 12819095707) (lf 21878194247) (lf 1728691) (lf 12819095707))) (node (node (lf 10000343173) (lf 3288653833) (lf 8191327264458147414166) (lf 3260687)) (node (lf 29138736029715) (lf 3557187603) (lf 8265136760400524181660) (lf 3219847)) (node (lf 119307280507029) (lf 69823350956079) (lf 1126030764565946538) (lf 119307280507029)) (node (lf 53328528777233) (lf 1679437) (lf 8523849851) (lf 53328528777233))) (node (node (lf 1155085) (lf 2213825486369090469900) (lf 8255168603) (lf 3162407)) (node (lf 99516071190675) (lf 101716973740197) (lf 140202833862875) (lf 117658213859356)) (node (lf 1270064574955225115) (lf 1581121) (lf 139104127393965) (lf 1270064574955225115)) (node (lf 106113677893785) (lf 1712209) (lf 68727664902204) (lf 106113677893785))) (node (node (lf 2214731789) (lf 4228243495) (lf 68725718605909) (lf 3350935)) (node (lf 1237015) (lf 9076653869361651925158) (lf 53332488618016) (lf 117659824472116)) (node (lf 990879889489084564) (lf 869299194036617376) (lf 60480387940400) (lf 990879889489084564)) (node (lf 11476983971) (lf 14430150867) (lf 141304358985951) (lf 11476983971)))) (node (node (node (lf 1335429) (lf 810742502000967812) (lf 990910679573217428) (lf 3219847)) (node (lf 3025491222364862709779) (lf 35737416605713) (lf 139103053766813) (lf 3277151)) (node (lf 963857191877664914) (lf 68723570810925) (lf 1630375) (lf 138551351017536)) (node (lf 8191210140627843104918) (lf 5436399625) (lf 974935) (lf 8191210140627843104918))) (node (node (lf 13221666949) (lf 3221536776) (lf 9076798001593970114710) (lf 3326229)) (node (lf 46732801122323) (lf 12148170915) (lf 1826911) (lf 100065759117336)) (node (lf 101715631349909) (lf 11732417495893667069982) (lf 68726792478765) (lf 101715631349909)) (node (lf 53330676293657) (lf 6241755205) (lf 8523833435) (lf 53330676293657))) (node (node (lf 95118293082253) (lf 130303739125901) (lf 16846135515) (lf 3326247)) (node (lf 117110136283283) (lf 828761849185206420) (lf 140202833862815) (lf 100067101294636)) (node (lf 120407060603027) (lf 35738221944865) (lf 8523735087) (lf 120407060603027)) (node (lf 106113677861009) (lf 794705) (lf 140754468946156) (lf 106113677861009))) (node (node (lf 3288604689) (lf 11879702695) (lf 68725987057749) (lf 3227975)) (node (lf 47830836387863) (lf 9076653868811560468630) (lf 141302345474257) (lf 1490998)) (node (lf 1302559) (lf 9445602264933327044768) (lf 974947) (lf 1302559)) (node (lf 1351717) (lf 14430134419) (lf 9445881521099734106302) (lf 1351717)))) (node (node (node (lf 1409359877) (lf 1324087980348203042) (lf 1761367) (lf 3285391)) (node (lf 10403111059) (lf 401425) (lf 139103322218701) (lf 3309923)) (node (lf 13745439023113) (lf 11658900736126696718380) (lf 7449976939) (lf 138552693194836)) (node (lf 53328528793629) (lf 5369282568) (lf 7986667575) (lf 53328528793629))) (node (node (lf 1677795333) (lf 96218878664867) (lf 123709622493337) (lf 3326231)) (node (lf 46730922074117) (lf 819754100241744018) (lf 53332690001951) (lf 117657945423896)) (node (lf 119309428007049) (lf 106115691372703) (lf 68726792233005) (lf 119309428007049)) (node (lf 87046201075363972919820312) (lf 14027432133) (lf 17114816747) (lf 87046201075363972919820312))) (node (node (lf 112711552966797) (lf 1062946280693907596) (lf 14967070875) (lf 3244349)) (node (lf 99516071190661) (lf 34638307680279) (lf 1843297) (lf 117659287601196)) (node (lf 33537319477269) (lf 35738154827808) (lf 17114718383) (lf 33537319477269)) (node (lf 8265006124671624741008) (lf 123709085556881) (lf 2089087) (lf 8265006124671624741008))) (node (node (lf 10805715085) (lf 12819226791) (lf 68725987057693) (lf 3195211)) (node (lf 10256632915856673923090) (lf 106115288703129) (lf 9445746397716005126304) (lf 123157516910646)) (node (lf 2080595991) (lf 5704818693) (lf 1007667) (lf 2080595991)) (node (lf 3557138469) (lf 50583239802948) (lf 9408965512754617893054) (lf 3557138469)))) (node (node (node (lf 4630683653) (lf 12282355879) (lf 119311441748167) (lf 3244301)) (node (lf 14161240211) (lf 105564995960976) (lf 121510330736797) (lf 3285391)) (node (lf 13745371906056) (lf 1564735) (lf 15906726059) (lf 139652339056726)) (node (lf 18143888220177) (lf 1794253) (lf 2023639) (lf 18143888220177))) (node (node (lf 139273) (lf 128654538801323) (lf 123159866671256) (lf 3244321)) (node (lf 46732801187861) (lf 32988906012708) (lf 69825364418591) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 140200551833775) (lf 139104127639725) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 13758931085) (lf 68727732019261) (lf 106113677910169))) (node (node (lf 1433745) (lf 3288719399) (lf 1810525) (lf 3211583)) (node (lf 117108525670533) (lf 531458844581576726) (lf 53332555735073) (lf 100067638165556)) (node (lf 121506572230805) (lf 106115288670369) (lf 7449747505) (lf 121506572230805)) (node (lf 3422871587) (lf 6107603027) (lf 572024230805094462) (lf 3422871587))) (node (node (lf 14026940553) (lf 3288719405) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 118207768879251) (lf 105565532881048) (lf 194620672466978) (lf 1736788)) (node (lf 6375858207) (lf 13758931077) (lf 2023635) (lf 6375858207)) (node (lf 10773132750418740527108) (lf 121510599237843) (lf 141304224555201) (lf 10773132750418740527108))))) (node (node (node (node (lf 286739) (lf 12148121765) (lf 119311307415701) (lf 3162371)) (node (lf 1543675923) (lf 4362477615) (lf 123709890977949) (lf 3162463)) (node (lf 118209782145171) (lf 68723839311917) (lf 15839297700) (lf 116561118134336)) (node (lf 14966579355) (lf 1753287) (lf 137455463973042) (lf 14966579355))) (node (node (lf 13221568645) (lf 3288637449) (lf 9076798002144061571222) (lf 3293455)) (node (lf 46730922074131) (lf 3691405347) (lf 9298167940976811344028) (lf 85772107743256)) (node (lf 119307817394327) (lf 69823350956063) (lf 1941613) (lf 119307817394327)) (node (lf 53330676293661) (lf 5436448837) (lf 8389615723) (lf 53330676293661))) (node (node (lf 24740957888517) (lf 3984766962290204688420) (lf 4501428942933745877018) (lf 3211559)) (node (lf 117108257235091) (lf 101716973625493) (lf 123710025195679) (lf 123155772080156)) (node (lf 1270064574955216914) (lf 35738356260913) (lf 1957999) (lf 1270064574955216914)) (node (lf 123705863938201) (lf 6510223437) (lf 68727664771132) (lf 123705863938201))) (node (node (lf 2214731785) (lf 7449468967) (lf 51133398294557) (lf 3178821)) (node (lf 30238247673875) (lf 9076653869361651925142) (lf 141302345490653) (lf 123157382692916)) (node (lf 990879889489084556) (lf 1153027620231119024) (lf 7382630448) (lf 990879889489084556)) (node (lf 12013854883) (lf 14698586323) (lf 141304358985919) (lf 12013854883)))) (node (node (node (lf 1335443) (lf 1368103) (lf 972894631594852500) (lf 3227907)) (node (lf 10134659219) (lf 4362477613) (lf 123709890928845) (lf 3318163)) (node (lf 963870386419851410) (lf 68723570810909) (lf 16040648871) (lf 139650862661696)) (node (lf 1318945) (lf 5436383241) (lf 974903) (lf 1318945))) (node (node (lf 7231862348606289805445) (lf 3221520392) (lf 123709622509781) (lf 3211543)) (node (lf 29139004497941) (lf 12148170899) (lf 53332690034775) (lf 1245208)) (node (lf 101715094446217) (lf 11732696719620923834398) (lf 8389501005) (lf 101715094446217)) (node (lf 53330676293649) (lf 7315497029) (lf 17114833147) (lf 53330676293649))) (node (node (lf 112710479126669) (lf 130303739076749) (lf 14832853147) (lf 3244331)) (node (lf 86321931657349) (lf 99517749035156) (lf 140202699612375) (lf 1409068)) (node (lf 86871888846994) (lf 35738289143856) (lf 1648386740300103726) (lf 86871888846994)) (node (lf 123705863905425) (lf 6510223377) (lf 140754468946140) (lf 123705863905425))) (node (node (lf 5436088337) (lf 12819243183) (lf 53332555767837) (lf 3260743)) (node (lf 47832447000599) (lf 106115288719541) (lf 9445746397716005191888) (lf 105565330604086)) (node (lf 2214846487) (lf 1153027619828400288) (lf 974931) (lf 2214846487)) (node (lf 3020202019) (lf 1744981) (lf 9445881521099733975230) (lf 3020202019)))) (node (node (node (lf 2483101701) (lf 100617059360931) (lf 531476438915366982) (lf 3326211)) (node (lf 12013723795) (lf 4362477585) (lf 123709890863261) (lf 3342691)) (node (lf 18143619768329) (lf 11658900736126696718364) (lf 7449960547) (lf 139652204838996)) (node (lf 35736342749209) (lf 5369266184) (lf 2089207) (lf 35736342749209))) (node (node (lf 1677795333) (lf 129204361732267) (lf 123159866687700) (lf 3277083)) (node (lf 46732801155093) (lf 1482805) (lf 69825498701855) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 140200686117047) (lf 13429788191944845393964) (lf 6789122479188201341064)) (node (lf 87046201075363972919820304) (lf 14832771277) (lf 17114816731) (lf 87046201075363972919820304))) (node (node (lf 385041) (lf 1062944631225090188) (lf 14698569883) (lf 3277117)) (node (lf 117108257235077) (lf 34638307581975) (lf 53332690051153) (lf 123156845821996)) (node (lf 51131384602653) (lf 106115691389105) (lf 139654017663150) (lf 51131384602653)) (node (lf 1335331) (lf 14027423888) (lf 69827243663423) (lf 1335331))) (node (node (lf 11879456909) (lf 16040452263) (lf 68725718556749) (lf 3244363)) (node (lf 10256777031044749778962) (lf 105565532897460) (lf 9445746397715736690848) (lf 138550679928886)) (node (lf 6375596059) (lf 1459212463857246212) (lf 679987) (lf 6375596059)) (node (lf 3020201989) (lf 50583239802900) (lf 141304359002337) (lf 3020201989)))) (node (node (node (lf 4630814725) (lf 100067236438178) (lf 122610110881991) (lf 3162383)) (node (lf 7748434236364146507923) (lf 1466419) (lf 139103053717661) (lf 3309935)) (node (lf 17593863946248) (lf 35738356211759) (lf 16846282987) (lf 138553498501216)) (node (lf 35736342732825) (lf 1925325) (lf 2023607) (lf 35736342732825))) (node (node (lf 204809) (lf 128654538793122) (lf 1794139) (lf 3277089)) (node (lf 46732801122309) (lf 32988906012692) (lf 12913153249393756520478) (lf 1277980)) (node (lf 7969822190145161576584) (lf 140200551833759) (lf 16980484301) (lf 7969822190145161576584)) (node (lf 123705863954585) (lf 15906611405) (lf 68727731888189) (lf 123705863954585))) (node (node (lf 1433759) (lf 4228259887) (lf 53332555817045) (lf 3244351)) (node (lf 117110136348821) (lf 531454995955236886) (lf 53332622934096) (lf 1474612)) (node (lf 121506840682637) (lf 141300197695665) (lf 7315529777) (lf 121506840682637)) (node (lf 6644097059) (lf 5704933395) (lf 572024230804963390) (lf 6644097059))) (node (node (lf 11879587985) (lf 35737416622125) (lf 105181121531399715726917660) (lf 3178845)) (node (lf 100615985504407) (lf 35738221977645) (lf 1941701) (lf 1753174)) (node (lf 3468267126628559306774) (lf 14295801989) (lf 2023603) (lf 3468267126628559306774)) (node (lf 99517413499043) (lf 121510330785989) (lf 141304291885280) (lf 99517413499043))))) (node (node (node (node (lf 141839281831940) (lf 11611185285) (lf 121510330671253) (lf 3187075)) (node (lf 5570207763) (lf 4362477613) (lf 139103053766869) (lf 3211615)) (node (lf 118209782210711) (lf 68723839311901) (lf 1958087) (lf 117660629778496)) (node (lf 14966579351) (lf 5436399685) (lf 2023543) (lf 14966579351))) (node (node (lf 13221601413) (lf 3221536804) (lf 9076770979996205891734) (lf 3326223)) (node (lf 29139004465171) (lf 3691405331) (lf 9298154428528259072156) (lf 94568200896536)) (node (lf 101715094462601) (lf 69823216672815) (lf 8389501035) (lf 101715094462601)) (node (lf 35736342700049) (lf 6241787981) (lf 8389615707) (lf 35736342700049))) (node (node (lf 9887797112474236461060) (lf 3984712917445207425036) (lf 14967087323) (lf 3227943)) (node (lf 99516339626131) (lf 101167217918116) (lf 140202833862871) (lf 138548935098396)) (node (lf 87421711769747) (lf 35738356260897) (lf 8523735147) (lf 87421711769747)) (node (lf 106113677893777) (lf 663629) (lf 68726725247036) (lf 106113677893777))) (node (node (lf 3288473609) (lf 7449600047) (lf 68725718605853) (lf 3195205)) (node (lf 47830433718291) (lf 9076626847213796245654) (lf 141302345490593) (lf 138550545711156)) (node (lf 990878240020267148) (lf 1153027620231119008) (lf 7248412720) (lf 990878240020267148)) (node (lf 12013887651) (lf 14295916691) (lf 140204578693311) (lf 12013887651)))) (node (node (node (lf 10872832132) (lf 3691307043) (lf 990909030104334484) (lf 3252619)) (node (lf 10403094675) (lf 4362477585) (lf 139103322218709) (lf 3342687)) (node (lf 1253401) (lf 68723570745373) (lf 135255903748262) (lf 117661971955796)) (node (lf 18144022470681) (lf 5369282628) (lf 8523800663) (lf 18144022470681))) (node (node (lf 1122313) (lf 58826892337187) (lf 119311441764505) (lf 3227927)) (node (lf 46731190542357) (lf 12282388643) (lf 69825498701915) (lf 105563317338136)) (node (lf 119309428007061) (lf 11732696719070564040734) (lf 8389500973) (lf 119309428007061)) (node (lf 87045020344130017658339344) (lf 7315628109) (lf 16980599019) (lf 87045020344130017658339344))) (node (node (lf 95118293049477) (lf 792728653582860428) (lf 14967070931) (lf 3178813)) (node (lf 99516339658901) (lf 101167217803412) (lf 140202699579551) (lf 105564659515436)) (node (lf 119857371898002) (lf 35738289143840) (lf 17114718443) (lf 119857371898002)) (node (lf 123708011454617) (lf 663569) (lf 139105000063196) (lf 123708011454617))) (node (node (lf 5436219409) (lf 11745452199) (lf 68725987057741) (lf 3342663)) (node (lf 47832446984211) (lf 101717107974297) (lf 8302034753247350751392) (lf 116560447045686)) (node (lf 4228128799) (lf 1613893) (lf 974899) (lf 4228128799)) (node (lf 3557072931) (lf 51132995624981) (lf 9445881521099197104318) (lf 3557072931)))) (node (node (node (lf 4630585349) (lf 11745419427) (lf 531476438915366934) (lf 3350935)) (node (lf 14161207443) (lf 106114751783085) (lf 139103322218653) (lf 3178861)) (node (lf 18143619751945) (lf 11658900736126696652828) (lf 7449960491) (lf 123159664394326)) (node (lf 53328528793625) (lf 876635) (lf 17114783959) (lf 53328528793625))) (node (node (lf 73733) (lf 129204227498147) (lf 119311374647448) (lf 3178785)) (node (lf 29139004465157) (lf 33538661834789) (lf 69825364451415) (lf 94568469331996)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 16980484331) (lf 7969714099905612644488)) (node (lf 88521357631641) (lf 14027432077) (lf 2072701) (lf 88521357631641))) (node (node (lf 148437157003280) (lf 1062946280693858444) (lf 16846119067) (lf 3309885)) (node (lf 117110136316053) (lf 279253416822489110) (lf 53332690051105) (lf 138550008840236)) (node (lf 51131384569877) (lf 141300197744825) (lf 7449976913) (lf 51131384569877)) (node (lf 2617548835) (lf 1728595) (lf 69826438225983) (lf 2617548835))) (node (node (lf 14026940557) (lf 8781505959783715651750) (lf 68725718556701) (lf 3260747)) (node (lf 10256777044239291965458) (lf 101717040857240) (lf 9445746396616225063072) (lf 139650191573046)) (node (lf 4228112407) (lf 14295867589) (lf 549504032302579762) (lf 4228112407)) (node (lf 3557072901) (lf 46734747664404) (lf 141304359002305) (lf 3557072901)))) (node (node (node (lf 2508919334607006007301) (lf 3288653861) (lf 119311441649815) (lf 3211535)) (node (lf 1220629) (lf 3691421747) (lf 139103053652125) (lf 3252619)) (node (lf 17593863929864) (lf 35738356211743) (lf 16040943787) (lf 139653010145376)) (node (lf 53328528777241) (lf 1925339) (lf 16577650871) (lf 53328528777241))) (node (node (lf 84122371432581) (lf 1417261) (lf 6376104027) (lf 3326241)) (node (lf 83418980732527781374738436) (lf 29140413874196) (lf 12913288357932669026334) (lf 105563585773596)) (node (lf 7969822190145161560200) (lf 1144019871287591070) (lf 16980484269) (lf 7969822190145161560200)) (node (lf 123708011454623) (lf 14832738445) (lf 68726792364093) (lf 123708011454623))) (node (node (lf 11678236816) (lf 7449485359) (lf 68725987057755) (lf 3277119)) (node (lf 117110136283269) (lf 531458844581478422) (lf 53332622934048) (lf 105565196386356)) (node (lf 121506572181645) (lf 141300197695649) (lf 7382859856) (lf 121506572181645)) (node (lf 11208532131) (lf 6107619411) (lf 572024230268092478) (lf 11208532131))) (node (node (lf 14027071633) (lf 3288719405) (lf 105181121517887267174711324) (lf 3195229)) (node (lf 118208171548823) (lf 35738221977629) (lf 1941669) (lf 1835104)) (node (lf 12819112095) (lf 116561924366468) (lf 2056403) (lf 12819112095)) (node (lf 11611185315) (lf 121510330785941) (lf 141304291885248) (lf 11611185315))))) (node (node (node (node (lf 1204357) (lf 12148056197) (lf 990910679573217476) (lf 3195139)) (node (lf 3422740499) (lf 401453) (lf 121510733455517) (lf 3244383)) (node (lf 819742003801809042) (lf 33538661785629) (lf 1958055) (lf 123158187999296)) (node (lf 14966841503) (lf 4765294601) (lf 1040503) (lf 14966841503))) (node (node (lf 11074183301) (lf 2550431752) (lf 9076798002144061472918) (lf 3178773)) (node (lf 46731190509587) (lf 12282405043) (lf 9298167940976408625308) (lf 98966247473176)) (node (lf 119309428007063) (lf 69823216672799) (lf 7315742765) (lf 119309428007063)) (node (lf 53328528744465) (lf 7315529805) (lf 8523833451) (lf 53328528744465))) (node (node (lf 9887797121271134789636) (lf 95119232770189) (lf 14832853203) (lf 3309863)) (node (lf 117108525670547) (lf 101167217918100) (lf 123710025162911) (lf 139648446742556)) (node (lf 120407194837147) (lf 35738356162593) (lf 7449960495) (lf 120407194837147)) (node (lf 123708011454621) (lf 6510223437) (lf 1153060609606910172) (lf 123708011454621))) (node (node (lf 5435957257) (lf 11879702699) (lf 53332555767885) (lf 3211591)) (node (lf 30238650343447) (lf 9076653869361651826838) (lf 141302345474265) (lf 139650057355316)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 1007735) (lf 990879889489035404)) (node (lf 801734203301724323) (lf 14698602707) (lf 9445881521099734106334) (lf 801734203301724323)))) (node (node (node (lf 1089541) (lf 3691372583) (lf 990910679573102740) (lf 3260675)) (node (lf 14161191059) (lf 532529) (lf 123709890928797) (lf 3228003)) (node (lf 18143619768341) (lf 11658630518499183001628) (lf 1925227) (lf 123159530176596)) (node (lf 35736342749213) (lf 4698177544) (lf 8523800631) (lf 35736342749213))) (node (node (lf 13745036271621) (lf 1342130966160039970) (lf 123709622509721) (lf 3277079)) (node (lf 29138736029701) (lf 12282388627) (lf 69825498701911) (lf 116558433779736)) (node (lf 119309428072601) (lf 106115691372719) (lf 7315497005) (lf 119309428072601)) (node (lf 87046200935750735069642768) (lf 7315496973) (lf 16980599003) (lf 87046200935750735069642768))) (node (node (lf 112710479093893) (lf 1062946280693907620) (lf 16846151899) (lf 3195197)) (node (lf 117108525703317) (lf 1499191) (lf 1144037465621479582) (lf 116559775957036)) (node (lf 1286173) (lf 35738289045536) (lf 140203773485231) (lf 1286173)) (node (lf 123708011454609) (lf 6510223377) (lf 140754468831452) (lf 123708011454609))) (node (node (lf 2951695242168969035784) (lf 12819226795) (lf 53332555702301) (lf 3162443)) (node (lf 47832447049751) (lf 106115288719513) (lf 9445746397716005191840) (lf 117659958689846)) (node (lf 6375612447) (lf 5704884293) (lf 1007699) (lf 6375612447)) (node (lf 29140078338083) (lf 51132995510293) (lf 9445881518900173848766) (lf 29140078338083)))) (node (node (node (lf 2483200005) (lf 12282290339) (lf 531472590289027094) (lf 3178765)) (node (lf 12013756563) (lf 106114751766673) (lf 139103053717709) (lf 3244399)) (node (lf 17593863946260) (lf 11658900734476825231388) (lf 16040960235) (lf 138552827412566)) (node (lf 53330676293663) (lf 181426532859980) (lf 17114783927) (lf 53330676293663))) (node (node (lf 1677860873) (lf 95669055742114) (lf 123159866687640) (lf 3211553)) (node (lf 46731190509573) (lf 33538661720085) (lf 69825364451359) (lf 98966515908636)) (node (lf 7969822190145161576596) (lf 140200686117023) (lf 15906726061) (lf 7969822190145161576596)) (node (lf 106113677910173) (lf 14832738501) (lf 68727732019293) (lf 106113677910173))) (node (node (lf 1302673) (lf 1433647) (lf 9224371956933029675162) (lf 3326269)) (node (lf 99516339626117) (lf 531458844581576742) (lf 53332689952801) (lf 139649520484396)) (node (lf 3394471143134332141588) (lf 141300197744801) (lf 7449976881) (lf 3394471143134332141588)) (node (lf 2886000675) (lf 5839167571) (lf 572024230805094494) (lf 2886000675))) (node (node (lf 10805715081) (lf 1450033) (lf 68725718491165) (lf 3293515)) (node (lf 100615582834835) (lf 105565532897432) (lf 7181459491) (lf 1572928)) (node (lf 6375596055) (lf 117111747289221) (lf 2056439) (lf 6375596055)) (node (lf 29140078338053) (lf 50583239688212) (lf 141304358772929) (lf 29140078338053)))) (node (node (node (lf 9463472261) (lf 2617548809) (lf 9076798002144061571270) (lf 3244303)) (node (lf 15944596496403) (lf 3557187619) (lf 9298167940976811344076) (lf 3187075)) (node (lf 101715094462613) (lf 69823350956087) (lf 16846250155) (lf 139654889193596)) (node (lf 35736342732817) (lf 15705260236) (lf 2056315) (lf 35736342732817))) (node (node (lf 9664798852) (lf 59927477723173) (lf 6241869907) (lf 3178789)) (node (lf 86321931657363) (lf 32988905898004) (lf 12913288357382577635358) (lf 116558702215196)) (node (lf 1269787) (lf 1144019320927797406) (lf 15906480301) (lf 1269787)) (node (lf 88521223381137) (lf 15906480269) (lf 68727664902236) (lf 88521223381137))) (node (node (lf 1187857) (lf 4228243499) (lf 53332555816989) (lf 3309887)) (node (lf 7822230218758660702340) (lf 7010591510958326464662) (lf 53332622835744) (lf 116560312827956)) (node (lf 720662262378037388) (lf 141300197630113) (lf 7382859824) (lf 720662262378037388)) (node (lf 11476967587) (lf 5839151123) (lf 572022031244836926) (lf 11476967587))) (node (node (lf 7674638256168252833928) (lf 4362477615) (lf 123709890978005) (lf 3244381)) (node (lf 118209782161559) (lf 68723839311925) (lf 1613989) (lf 2064508)) (node (lf 10671579287) (lf 1630279) (lf 2056371) (lf 10671579287)) (node (lf 12148056227) (lf 117112149942421) (lf 141304291655872) (lf 12148056227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb62390c28b0695 0xe7a391c4150ae6 0x105a392c489093a 0x3c2393c59101d6) (w 0x181c3168005041a 0x187430f86090c1a 0x1ca60e383668c13 0x1cae2d885b3073d)) (q (w 0x19ca396c48d0b8d 0xe5c305872f8d3a 0x125c1cf4731800a 0xaea39ac4850e67) (w 0x18343054737853a 0x1a8430e460d800a 0x1ce600280550c0e 0x95412881df0475))) (q (q (w 0x1cf61eb85748e77 0x17239fc36d07e9 0xae23a0c1bd039e 0x11c426e474383e2) (w 0x15430a86248e8b 0x9523a4c66d0e8f 0x72c02e474b8092 0x1d3623a85c28397)) (q (w 0x1d3e06183e50811 0xe7a3a8c5230b81 0x17323a9c4930906 0xabc00647558936) (w 0x1d66103800c8eaf 0x66c1a8475b83fe 0x1d7e2cc85828ebb 0x140a3b0c3e50b05)))) (q (q (q (w 0x68c26e476386f6 0x126c2e5476588d6 0x172c29c87348ecf 0xdb420547698b92) (w 0x187435086708ed7 0x17323b6c055072e 0x14f42e4476f8afe 0x1dce06082c68ee3)) (q (w 0x11ac1fb47758556 0x1de62ca84228eef 0xb1416380c10eb5 0x1df61eb83f48ef7) (w 0xb123bfc3e30811 0xcbc16f47818552 0x1e160be805c8f07 0x15ec173426b84d6))) (q (q (w 0x1e0e3c1832f0f0f 0x1e2619985970bd1 0x1da23c5c29d0579 0x142c2f847698b56) (w 0x19ae34c866a8f1b 0xb123c7c5ab0b8d 0x7ec165479183f6 0xbec17f86d48f27)) (q (w 0x1e5e17f86b28f2b 0x1723ccc46909c1 0x1b2a3cdc335066e 0x17cc3b4479d85f6) (w 0x1b0c36286c70d6a 0x16b42d7839e8ed3 0x1e8625785da8f3f 0x18561cb86150cf1))))) (q (q (q (q (w 0x33c24d83e10811 0x1d5e15687568f47 0x1e9626285950bd5 0x13242f547a78be6) (w 0x1eae33883968f53 0x170a3d6c4cd00b9 0x15c42ed47af8ae2 0x159c2ee47b18ada)) (q (w 0x15cc1fa45dd8bbe 0x19c1c645df8576 0xf5c20a47b3871e 0x60c22884ce8f6b) (w 0x1ee62d085c08f6f 0x1eee14983cf0ac9 0xe5a3dec6a10c0d 0x102a302c6050cde))) (q (q (w 0xf8c20347bf81a6 0x1f0e07d805c8f83 0x10323e2c4c50705 0xdd420347c787c6) (w 0x8140fe800c8f93 0x180c34f86268f97 0x1972313c005017a 0xcb432ec6210d32)) (q (w 0x14641cf47cd80aa 0xc2415c47cf8776 0x1f4e05982be8fa3 0xe423e3c4850f8d) (w 0x6ec0e547d58792 0x1f5e1bf850c8397 0x1f662b1838d0a86 0x5323edc03b0231)))) (q (q (q (w 0x78411d47dd82fe 0x14412a47df84da 0xe5c30886748fc3 0x8aa33ac6810c23) (w 0xdd428147e383e6 0x1f9e2a085ce8fcb 0xd823f4c3b90a05 0x2cc15e47eb84ee)) (q (w 0x7a41b685028fdb 0x1fc605c82ba8fdf 0xfd23f9c5ab0e01 0x7040b347f58166) (w 0x1fe601d811c8fef 0x1fe23fdc36d07ed 0x3fc17147fd833a 0x1f7604887dc8fff))) (q (q (w 0xe5a400c1a9022d 0x162c37a48038ce6 0x20161e484e08deb 0xd42403c0ad0ff9) (w 0x66c3fc4809850a 0x203610182ca9017 0xd42407c3d707e5 0x14412948118346)) (q (w 0x20560c1814c9027 0x205e27a83b1080d 0x15f4203812d0819 0x205e2be88169033) (w 0x204240dc0d5058d 0x187402a481d8516 0xa5c14a805c903f 0x3ac2c882d89043)))))) (q (q (q (q (q (w 0x209610582289047 0xaf4413c57307e5 0x20ae29185029053 0x20b61fb85bf06da) (w 0xec417c3c90725 0x39c07187389063 0x20d614e87d09067 0x20b441bc56f07e5)) (q (w 0x20960168824905b 0x47241cc46907e5 0x1604205483b8166 0xb8c1388784907b) (w 0xf2c1c8478585ca 0x21062428456907f 0x1732421c29d05b5 0x82c17448458a46))) (q (q (w 0x212633c8396908f 0x1c2a425c0ab0239 0x11c42e1484d85fe 0x103c1f08436909f) (w 0xaea428c49b081a 0x215605c8853904e 0x109421383e7099d 0x21662c9858290af)) (q (w 0x159242dc0e30231 0x3ac08c485d8792 0x2cc05c81ac90bf 0x1a7c301800490c3) (w 0x16942d183968c07 0x1240df816690c7 0x219e2d085da90cb 0x108a434c7af0575)))) (q (q (q (w 0x16842e1486b81c2 0x129c1cc84a290db 0xc243d787428947 0x21be2b783f0894f) (w 0x116425348718b86 0x17bc2bb85ec894f 0x17be29685c48bdb 0x21ce19c833b00b9)) (q (w 0x1d0a43ac1f1057d 0xcbc02e4877853a 0x111420f48798662 0x7342514447888e) (w 0x15bc2df487b8382 0x21fe1eb83f090fb 0x1e6c02e829506cd 0x220e3a986ba9103))) (q (q (w 0xd9a442c30b10a9 0x12425248878632 0x1c02252c07f077a 0x1bea444c31910ce) (w 0x222e37e8701095e 0x22362c4858b0ddd 0x16fa37ac5870de9 0x15bc12a888f8a46)) (q (w 0x57441483f303d2 0x158a448c459013a 0x1882449c3cf0522 0x197402a46218d32) (w 0x4d2195c32b0cbb 0xeec39d4895805a 0x57c225849f0736 0x71414b80491122))))) (q (q (q (q (w 0x16d41f584a300b2 0x1e640d38832912f 0x7542df85550a92 0xfdc2d085d90036) (w 0xb5c16c87011052 0x1bf43cd80b3053a 0x226618c86ab0dd2 0x198a44dc459112e)) (q (w 0x38409b46638c0a 0x10842bc8426913b 0x109e44286ba8843 0x158a44fc5930f51) (w 0x1fc2450c3c10a86 0x15342f447f18616 0x229634f86349147 0x1540d688a78c36))) (q (q (w 0x22ae2a1850c9153 0x1432456c2f506c1 0x22940d648af8b32 0x1f541cb80390cde) (w 0x22bc1bf88050a56 0x222c2df85430a22 0x82c2d084ad0bb2 0xb5c380888902ee)) (q (w 0xc6444b879b05b2 0x16d41f584a3029e 0x1bf4374829d0dee 0xe14209466f88b2) (w 0xe411348a589b6 0x1443088b1841a 0x1a74350860b0c6e 0xadc1cb86730ce2)))) (q (q (q (w 0x2a42df85c30a4a 0x21840f688b09167 0x1a843058637000a 0x218c33986710d3a) (w 0x12ac25888051166 0xdbc1b880a9114a 0x1bec1eb887f101e 0x198434648618dfa)) (q (w 0xf6400284bf0c26 0xfcc0fa81ed07b6 0xdbc30a48b19052 0x21c430985a50b46) (w 0x7b415b80050b86 0x15230ac0a90176 0xe445448a7914e 0x264214837f0faa))) (q (q (w 0x57c3e582570fba 0xe6c1de87e10e76 0x14ac459843b093e 0x128c0a785bf0a46) (w 0x116437e85b507d6 0x150c2ae43bd8176 0xef42cf85b90be2 0x12a445886150572)) (q (w 0x17442ca84db02de 0x10442fd83c9100a 0x21ec337836710c2 0x1bf4374829d021a) (w 0x128c37b889108b2 0xd821dec5b507d6 0x9540ad82f51136 0x7a42b785bf0a46))))))) (q (q (q (q (q (q (w 0x1aac059882907e6 0x128c37b82b3077a 0x56e22c85b507d6 0x127c3e583b70a05) (w 0x3f40c4844b028a 0x1ba4086866f10c2 0xa5c14a805d036e 0x12a42da83eb0946)) (q (w 0xf242b2852309b6 0x9dc22c86f70dfa 0x17442fd43bd82b6 0x2cc1b2880f1162) (w 0xef4355889905ea 0xf240b481b709b6 0x56c14a829700ba 0x1bdc22c82b30dfa))) (q (q (w 0x56e2da83eb0946 0x56c1dec58b0dd1 0x128e1bf87d482b7 0x56e253815b0d95) (w 0x152337c5370ea5 0x83c20b80ef0c12 0x8ac1128039070e 0x203c1b880a9056e)) (q (w 0xe1e2c583d710fe 0x175c25c84b50ed9 0xe1c14082910aae 0xf6439844b58b16) (w 0x7d40f6860987b6 0x8aa3a9c82907e6 0x227416c4861912a 0xd841b5831909ce)))) (q (q (q (w 0x3842ab8860912b 0xe42430c2d90bb2 0xb41bf822b0ab6 0x17244cc1350842) (w 0x1f2c252824f0466 0x226407e80f9024a 0xc6439484e909c6 0x1bec30a842f10c2)) (q (w 0x16fc29584b50ea6 0x1c0433785a110da 0x220c2878483021a 0x109c4488895110a) (w 0x16d41f5887b053a 0x1432092c4590b16 0x164c2a685e70f8a 0x1ca418c82d70416))) (q (q (w 0xa7409285f70e56 0x109c24988851106 0x2262092c4590b16 0x131c07e809d0c2a) (w 0x14ac37d8753085e 0x168443685bf070e 0x1e6c44f4387821a 0xe1c38085f70e56)) (q (w 0x9dc14a829700ba 0x220c249850f024a 0x1bdc43d815b084e 0x116444285b507d6) (w 0xe1e05c8868824b 0x1d4a092c1250dd1 0x2cc28783f706de 0x53c22c86ab1106))))) (q (q (q (q (w 0xdbc2928752894b 0x116405984e987ee 0x2cc1f9856f0b7e 0x56c25288850d46) (w 0x1aea092c459024a 0x78c2c1415b8616 0x129c09286ca83c7 0x129644b8878824b)) (q (w 0x20e42b784e90b7d 0x19be35580b30c2b 0x1bf2351c0b30575 0x218617787c58cde) (w 0x21841b0887b0f89 0xfac0928459094a 0x10a2252c6f70b6a 0x10cc2f8850b8a16))) (q (q (w 0x32c09b815f0306 0x15fc2c08757009a 0x165c07d82e705c6 0x21841b285fb0f8a) (w 0x21e40db83eb0b6a 0xa5c14a845900ba 0x60e09286f7094a 0x17c2173c5a10b7d)) (q (w 0x1f7409b44a58a9a 0xdac273889102be 0x1240e3848305de 0x1f3c12647c590f2) (w 0x2cc41481e904aa 0x21e402487c50d56 0x1d4a3e2c48308b2 0x218617387cf8a56)))) (q (q (q (w 0x116438088830a1e 0x224635580b310f7 0x13a41734895829e 0x17dc177889489d3) (w 0x71c3e2872906c2 0x1f16198805c8e53 0x3ec0c48159026d 0x139c271805d1122)) (q (w 0x1f140a783650bee 0x71c3948295052e 0x165c39587a882b3 0x124c0a7805d10f6) (w 0xbbc35580b306b6 0xa5414b87c502b2 0x4940c186f70e52 0x112422285ea824b))) (q (q (w 0x167408282e282b3 0x116409284268307 0x1e2a092c4a70d96 0xe7a213c09d03d2) (w 0x79a222c53f0a6e 0x7d40024449846a 0x1a1c253c69d0c16 0x139e0ea84610976)) (q (w 0x1ca6234887d1071 0x22123d4c30b0575 0x11d41c347c588ea 0x1e363c682e8870f) (w 0x20a2135c07b04d5 0x148c394487b88d2 0xdac09684ee8e53 0x1cec39486fd0bee)))))) (q (q (q (q (q (w 0x2fc0a6839d08a2 0x219419f8163013a 0x16602c80570092 0x9440c0826f067d) (w 0xa7416b425182c6 0x22ca394c6e9067f 0x14ac40287530176 0x176425684b30a22)) (q (w 0x1c042d082e71112 0x1bd418c84690dd2 0x1643cd873b8dfa 0x15d243ec1250dee) (w 0x1a1425d83d709f2 0x19c434e86a10d1e 0x5dc2a283970ce6 0xb6444485d9041a))) (q (q (w 0xb9c230847305ae 0x1ba4380829d0b42 0x1e6c37a83190a46 0x140a338c4d100b2) (w 0x3ca442c1e906fa 0x1a4c31584f90e7a 0x184c30386610d42 0x1e2c05d80a9000a)) (q (w 0x8340bb8545110a 0xb5c16c88890bb2 0x1ba4380829d0b42 0x1bd418c810d07d6) (w 0x19c4128804d00a2 0x49443e80590f36 0x16d42fd40598dee 0x94637b805906ce)))) (q (q (q (w 0x17c2338c4690b7d 0x1cf626d86938952 0x124432812b00fd 0x1bec234880e80ff) (w 0x114c22887790dfa 0x2fc096811f029a 0x1244328163013a 0x5bc26d412b80ae)) (q (w 0x218c02a83c70f32 0x198435086790c3a 0x74c00286130c0e 0xa440a4804d001a) (w 0x11140b381610502 0x27405d80a910ba 0x11a4338856f1072 0x3230ec6fd0a46))) (q (q (w 0x8c4431c39f0292 0x8d4127487d8466 0x5141cf800d0f96 0x153c2904885828e) (w 0x93c3e58149073e 0x1cac442805d10fa 0x59c0b08051009a 0x1de411887ac8a9f)) (q (w 0x1f2c1ea86fb049e 0x47c41c880f001a 0x27405f80cb025a 0x1bf409584690a9e) (w 0xd84092861d04a2 0x1832095c6f700b2 0x15420b861f01da 0x1db2128c3cd070a))))) (q (q (q (q (w 0x15742b285450522 0xf5c128877c882f 0xe5c27b800484a3 0x198434e86790c16) (w 0x8aa2a7c6250c3e 0x153c02a829100ce 0x219421382548a9f 0x153c2ba44278092)) (q (w 0x11cc2de83ed082e 0x1ca22a7c5a108c2 0x152410e8417064e 0x15743c584730aca) (w 0x1ba437a870105ce 0x2fc1e0814d0876 0x219403f8163013a 0x1bea03fc0570092))) (q (q (w 0xf04276842f04a2 0x5dc4334251882e 0x17220bc32705b2 0x11440a3825104ae) (w 0x62626181888c3b 0x175c2a1821504e9 0x17412b82510952 0x2fc08f800d0312)) (q (w 0x58c0b0804d0492 0x11cc22284170c3a 0x7b42d082e708c2 0x148c3c5870103ea) (w 0x51c02e4215853a 0xadc2a7844504ae 0x1c0417387b9082e 0x27405d80a902c2)))) (q (q (q (w 0x1ba414e8523042a 0x1fe37a852300fe 0x856442887d00b9 0x8d402e8189073d) (w 0x2fc08f800d0462 0x93c026821502c2 0x6260f482550fc2 0xfc37d842f0269)) (q (w 0x14ac292810d096a 0x1f2c2a780910b7e 0x17415c824f04ae 0x1440268885042a) (w 0x2ec054816702c2 0x16840c4878b013a 0xa742138701082e 0x17dc374807f0dea))) (q (q (w 0x1641b383610256 0x160a02cc6f7024a 0x114c3ab807f8b36 0x2fc065814d08aa) (w 0x21e4024886502c6 0x16417783610662 0xe5a02cc6f7024a 0x8ec126412b88e6)) (q (w 0x7a41ce80090313 0x1bf443d814d01be 0x58c0b3809d011a 0x1e6c19b83350092) (w 0x16439d83eb0566 0xacc45681250dee 0x1210ac0590dee 0x3ac37d42518c0e)))))))) (q (q (q (q (q (q (q (w 0x1e2c273886084af 0x1aac059882301c6 0xa7420b82d905ae 0x16842ec854510ce) (w 0x17dc18c87010b16 0xacc17a836b06c2 0x85426880590dee 0x20ac33842158dd2)) (q (w 0x20e41fb856f06da 0x11a4337427588d2 0x109e02c86fd082f 0x24013839d0311) (w 0x59c04680df029a 0xcc443c804902c6 0x197419440df865e 0x157c0bc82910313))) (q (q (w 0xf6c2ba432f8bae 0x7d40f6800509f2 0x12d6347860b057a 0x844018801b044d) (w 0xa8414f87f5000a 0x182c32284b50ae6 0x118409544c38166 0x16fc1d587528257)) (q (w 0x1a74339812b07ee 0x16842a285490986 0xa0419744c38166 0x129a197c5d90abe) (w 0x19cc253c2a1053e 0x16f409582bb057e 0xcbc29287cf09cf 0x168435580b30986)))) (q (q (q (w 0xd9c2fb82cf0e02 0x49402c80df084e 0x85437b82b307d6 0x130e2c38700865f) (w 0x109c1b385f7065e 0xfac092805901be 0x16610a86f70566 0x18aa06fc4690c29)) (q (w 0x15210ac0050f7a 0x1cbc095432f8c42 0x1052095c545096a 0x1aea213c3d701d6) (w 0x170a0adc15b070e 0x1640ad4387906e 0x17b445084f080b3 0x157a0adc5f70992))) (q (q (w 0xaec2d085bd0256 0x1e6c0ad412b89d2 0x12d6154879082b7 0x2102274c2a90f25) (w 0x122c40b454f87c6 0x182e180881c8c0f 0x12309c6130009 0x187c02a40058c1e)) (q (w 0x185630d80548c1f 0xe5a02ac62300a9 0x1a3c27c43978cee 0x13e634884f88c37) (w 0x190230ec69f0d05 0x1a7c30a461f8d3e 0x1886350864e8c2b 0x19f2311c6a10cc9))))) (q (q (q (q (w 0x1a8412846258d42 0x190635087aa84a3 0x18b2327c69d0cd1 0x1a74322462d8d3a) (w 0x186e34e861a8c8b 0x152002c6990009 0x1a2c1cb40558d16 0x18a63308628872f)) (q (w 0x18f2318c6610c61 0x1984324463d8cc2 0x195e33086568c93 0x153a309c6610c25) (w 0x1644213454f8b5e 0x197614e82d8884f 0x1832330c5810819 0x1a32332c29f0542))) (q (q (w 0x14943b646698e8e 0x15f4204466f8506 0x5fc048810a8ce7 0x19e62c782d68cef) (w 0x19f635d83010d95 0x89a341c7490701 0x8a2345c20d03d6 0x1a3e419820f04f2)) (q (w 0xfda348c2870ac9 0x834419469986e2 0x7cc00e469d841e 0x2dc0218371006a) (w 0x10e01d87d4803b 0x16b42d78541073d 0x159205bc5cb0b9e 0xfbc27041f38a46)))) (q (q (q (w 0xec1e487f90726 0x58c062814c8d3f 0xf1c3b646a182ce 0xaac06282c68e53) (w 0x1cee154800c8e5f 0xfca3a4c4270df5 0x38c044475387b6 0xdc419408987b6)) (q (w 0x8aa3c8c11d022e 0x69c08e47938076 0xf3c03747ab806e 0x12b4259876c8f5b) (w 0x38c25681428f7b 0x45c26e81570c66 0x1eac0ce846b065e 0x55e2c687a08287))) (q (q (w 0x19023d0c37f0719 0xf0427847cf8a8a 0x2b423583f2902f 0x208e0d4834e903b) (w 0x66c3614841851e 0x38408c48618352 0x82c16482e5013a 0xa9c115822903d2)) (q (w 0x14ec29a839e90cb 0xc84191860e90f7 0x82c07082e890fb 0xd941988820910b) (w 0x150c2f4433186d6 0x14d42e648898632 0x15c14c48918b5a 0xb1202dc05b112b)))))) (q (q (q (q (q (w 0xa3c1a848978406 0x226e29d85ce9133 0xd56172835505d1 0x22761ec845b07e5) (w 0x156626f85590bb9 0xa3c44fc1a906a1 0x22b610082cc9143 0x10e2455c20b1155)) (q (w 0x15242ec48b189a2 0x157c1e387ce9167 0x14bc32047cf8aca 0x22d614387cf0a4e) (w 0x1eb601b82910f59 0x6ca45bc2110451 0x5bc2ed41b3914e 0x85407a48b982da))) (q (q (w 0x22ee1eb83db042b 0xf6422d84ad0885 0x1eb60d387ac8887 0x174445ec4d10bfd) (w 0xf6421e83f2917f 0x64c0bb81169183 0xe4407283809187 0x193c01d87db0792)) (q (w 0x231640f860f04a2 0x1b5c463c53d0b99 0x232e46084ba9193 0x1df41f983a908f5) (w 0x19ec34484bb07ae 0x19ee4608615065e 0x2336308868108f5 0x233e1f983a907e9)))) (q (q (q (w 0x8aa468c3c90ac5 0x158a469c0310036 0xec1e4822904c6 0xa3c1a748d58502) (w 0x2366018811c91af 0x236e02a869b0a95 0x1e4c11481d50421 0xe8c1fb48dd8076)) (q (w 0x69408e48df874a 0xb3415382f691c3 0xbac16348e38596 0xaac16548e5854e) (w 0x23a622d84dc91cf 0x8aa475c03b044d 0x4c11448ed822a 0x233c46648ef844a))) (q (q (w 0x23c646083f3119b 0x23ce0fd87e1073d 0x15943e783cf103d 0x12d41ad88f28f9f) (w 0x23d60f4822491e7 0xc5a47bc1a109c1 0x12fc0f584dd08d6 0x3ac310868d044a)) (q (w 0x207c3a387910d3a 0x22740ba80310f9a 0x8ba3c8c117023a 0x75c28a860d0c96) (w 0x10412586cb048a 0x1aec0f48167044a 0x2b405180b111c6 0x157c1328791013a))))) (q (q (q (q (w 0xacc2e685230f76 0xd4446b87f30682 0x8be355828f0352 0x92e36d88c70f39) (w 0x6a41478351045e 0x1c043f985f30dfa 0x191446e422f8d56 0x145618f828f10fa)) (q (w 0x1452325c03711c1 0x7a43c947918642 0xfd41b6850311c3 0x175c2a2864107b2) (w 0x167c40f85870cf6 0x16bc2d6839f0742 0x1e4247cc5230b9a 0x16a42ed48fb8c96))) (q (q (w 0x152440f867b0c82 0x15942af88df0a8a 0x152433d48fd8b0e 0x24062ed85d911ff) (w 0x23f429185cd0b3e 0x23ec46b81930336 0xd0414785ff09a2 0x23ee32585870ba2)) (q (w 0x7a4481c28f0f25 0xd0447d809d11c6 0x23f247dc6ab045e 0x1e4446b81930336) (w 0x45a3c8c28f0c96 0xb8c47c80e10336 0xc7c19083230dd2 0x15fc147864b0632)))) (q (q (q (w 0x1e4429185cd0aee 0x64c0cd88fe91f3 0x23e446b85d90bb6 0x192c2c385cd0b3e) (w 0x17fc26887910a46 0xbe405985d10682 0xd0411788fb0db6 0x5d408b422f8d56)) (q (w 0x3247cc1950f23 0x23f606288fb81ae 0x1aec02888f302ce 0x16b42d78143073e) (w 0x173436583110652 0x148c31088b50cbe 0x1c043e7881f00aa 0xacc2fc86fd0bea))) (q (q (w 0xbac16248b58dee 0x1ba40f488f3854e 0x22d41308325044a 0x22d637b85f50e02) (w 0xa1c47fc53d0d95 0x1f841618166920b 0x16b42d7839f00a2 0x50c35d89050b9a)) (q (w 0xbac31086e90622 0xa041b086cb103e 0x23e445a8277050e 0x1c0444e87ab0632) (w 0xacc2fc86fd0bea 0xe843de41438dee 0x17642ed839f0a8a 0xc462cf85ad0b5e))))))) (q (q (q (q (q (q (w 0x22d63e785230b9a 0x17642af859f1089 0x22d40ca869e920f 0x22743d589070a92) (w 0x24142e6469f8b0e 0xc4634f82810622 0x1c042c387ab0286 0x1bdc2fc86fd0bea)) (q (w 0x7b40fa88c48287 0x15432f83290f16 0x1b6c46a88f90f56 0x1eac0a183110d56) (w 0x1c042c385f90dfa 0x1aac11786f70bea 0xb6c08882288287 0x32188c20d0546))) (q (q (w 0x89c02681e911ce 0xb6c14381110d96 0x74c10682a30622 0xc9440f4329813a) (w 0x6540bd465f864e 0x197c419881f0966 0x152414089068d3f 0xca4128865f0d3e)) (q (w 0x1ba4020813f0f5a 0x1aec472816702c2 0x2b405180b10db6 0x161c0a1809d0166) (w 0x17d42fc87010dfa 0x106355822f0dee 0x50e143828f0d99 0x172a117c58b0db1)))) (q (q (q (w 0x9dc1b3469f8fe6 0x22d601b822a8f5b 0x472462c5890f69 0xe7a0ccc0370332) (w 0x16b42d7889b9136 0x10602088e78b96 0x1be247cc53b0f3d 0x22540a640418082)) (q (w 0x1f84409816304ce 0x8a23f0c53f00a2 0x7a41154813910a 0x24162a3855e912b) (w 0x8a2020c0410dfd 0x754114490784c6 0x12435049098456 0x1a8626484c100ba))) (q (q (w 0x90c12083af0089 0xebe409811a8487 0xd92409c1a50c1d 0x56c440490b85d6) (w 0x2436262843482b7 0x7e2485c3331215 0x1a7416c490f8c7e 0x834112469d85ae)) (q (w 0xc43f1491183d6 0x1f8e488860d0063 0x1e92489c3e70b05 0x27439f49158666) (w 0x140a39fc8e30a06 0x1fee29185bd0ff6 0x15742b282810a95 0x2466155800c922f))))) (q (q (q (q (w 0x1ad2088c111044d 0x80c0ff800d018a 0xa9c47282c5040e 0x17dc37846b585d6) (w 0x159248dc58b0dea 0x16fa48ec29100d6 0x2486239891f8a56 0x11e2491c1151211)) (q (w 0x15142ec44798cea 0xa0410782288ceb 0x249e01d838e924b 0x24a60ca80e70235) (w 0xa34495c1a506a1 0x24be10188e2925b 0x2743fd4931813a 0x24d610188e31267))) (q (q (w 0x94249bc3d907e1 0x81c166493983da 0xba42f188589277 0xe0c276841d0832) (w 0x14340f382310d42 0x80c2cb82a7042e 0x238c06280d7001a 0x150c2b283c10406)) (q (w 0x107637b828f0abe 0xb3415582a911f5 0xbdc2f1c203058a 0x16d430085fd083a) (w 0xc0c36583050d76 0x9943b6441d8dee 0x169423981930d43 0x17141a8834b0b46)))) (q (q (q (w 0x107442cc92d0b82 0x1bdc355828f0abe 0x1340288862883b 0x218e47e816702c2) (w 0x23f4006804d02cd 0x1be420e8040927b 0xc0c49a86ca883b 0x1be402089358dee)) (q (w 0xc841a5493f883a 0x16cc3f0494184fe 0xf542cb85830e56 0xaa4162873f05ee) (w 0x1aec47180c511fa 0xd44365819b0406 0x16d42fe828f0a5a 0x24fc29186f70d56))) (q (q (w 0x107620e86f90082 0x157c2ec82910cbd 0x188437486110a8a 0xacc18786b50ca6) (w 0x23d4162472b8682 0xb3c17582a70422 0xf6c15285748e7f 0x1cfc37487e30fc3)) (q (w 0x7ac3c9473f8c36 0x212440186490e7e 0xa1c2af85450a92 0x17dc38085870e56) (w 0x16ec23084730dfa 0x1a420f5c47508d2 0x1944401830f078e 0x1ba40b383290c1a)))))) (q (q (q (q (q (w 0x2c437e88e50d76 0x17dc04e80ad0146 0x168c2d2870107e6 0x16fc17385670ade) (w 0x7ae1a082b303d6 0x11a4194c5f70df9 0x19263dc85c50e02 0xaa449e41eb83d6)) (q (w 0x2b416586bb0556 0x80c3fd872b813a 0x1caa39fc52d0d96 0x1cfc0f5493f8406) (w 0x250e07381168e7f 0x22cc3b649459172 0x8a2459c6410cbe 0x176c148894785a6))) (q (q (w 0xdc08c80eb0976 0x251638089451166 0x1ba448d85f70d0a 0x118435a86fd0c82) (w 0x149423a84690b6e 0x1cac1c3852d0a56 0x7ac29686cb0406 0x11a443641eb8e7e)) (q (w 0x1040f5841c870f 0x200a0f5c6ab0df2 0x118423985c10a4a 0x21a40fa85710cca) (w 0xbfc20ec2bf0d46 0xad445a46b58166 0x152409584610eda 0x161c17388df0a8a)))) (q (q (q (w 0x1c042b2855f02d2 0x1642fb82771042 0xc2420b86cb0dfa 0x1ad437b80b30c92) (w 0x139c41346498d56 0x9dc38085870256 0x1b2c37e80590bee 0x2cc292852d082e)) (q (w 0x1ad432486f70d56 0x1be435581eb0db6 0xdfc21441eb8082 0x154323821089cf) (w 0x1926140890480ab 0x1cfe1158603121d 0x209e3ed816b0ff1 0x7e431f861f0421))) (q (q (w 0x221e13b88868c3f 0x89246fc02506f9 0x1fea482c26304ba 0xbac198490f8406) (w 0xdc48e811c9237 0x5ac0bb84dc9293 0x7e60fc82249297 0x243637e890d0e01)) (q (w 0xc8428a89310c95 0x12a448685870bb6 0x11a437e84f109ea 0xf040f580410b7e) (w 0x1be437b828f0aca 0x24c41f944f58d56 0x13d42b785bb0a2b 0xc0c36586f9126a))))) (q (q (q (q (w 0xcba27ac0410dee 0x7ec3958949104e 0xe5c287864910c6 0x7ee49085bf08c2) (w 0x80c1ec872b07e5 0x7ec2de85250c22 0x53c18786530caa 0x7ee490823d0566)) (q (w 0x2b423a890f0b7d 0xfda0fdc1fb0d76 0x1be21ecc3ab127e 0x7ee1a086ab03f6) (w 0x242c26287490dd1 0x28c4a446498952 0xbac374865f0fc6 0x1904401831906ca))) (q (q (w 0x1c042c3854510ce 0x1bf427884a90c92 0x157c23484610782 0x14b414385bf0aca) (w 0x1be40fd86cb1242 0x74c49e41fb8d56 0x220432881450c1a 0xacc11e8049061e)) (q (w 0x200a325c6bb0682 0xa1c2b287e30746 0x59c0b0864b0d96 0x2c448586bb0dd2) (w 0x1c0404e80ad0146 0x16942dc83f307e2 0x15bc2dd85a10b46 0x7ac02084f503f6)))) (q (q (q (w 0x7e20fdc6ab0df2 0x23f413081d311de 0xd2c0c9892f0eda 0x181431f828f06a2) (w 0x24b4159823d0a4a 0x11cc23085c10dee 0x7ec2e184750d76 0x7e602086f90d56)) (q (w 0x98427ac03b0451 0xd2c0c9876d0b73 0x1b2c142852906a2 0x170437b892d03f2) (w 0x7ec2e1847308c2 0x7e637c80410d56 0x1bdc14788590abd 0x10435581fb0df2))) (q (q (w 0x16ec2db85148b77 0x1be402081f90ade 0xa1449183508a2b 0x212430985150d96) (w 0xfcc1d580190146 0x1be42dd85b710e2 0x15bc37b81fb0d56 0x1040fc85a50b46)) (q (w 0x13c41e0891683f3 0x1bf41cb86490d36 0x1694380846908e6 0x17043dc85c50b46) (w 0x145614b874a8783 0x25143cd87ad02b5 0x148c101872b0a2a 0x246c374858b0782))))))))) (q (q (q (q (q (q (q (q (w 0x11a437e84750d76 0x11cc23086110d12 0x1be41e085250b86 0x24f40a288808a2b) (w 0x59c0b081d30092 0x28c42486bb0c26 0xf6400c809d015a 0x16dc380887107e6)) (q (w 0x15bc2d085a30b4a 0xf6637c83c10a2a 0xf041ec852d0d95 0x1040fd81f90df2) (w 0x1e4a0fcc6ab03d6 0x1c042c3812b056a 0xa5c20b86fd02b6 0xc24365805904ee))) (q (q (w 0x1aac35a86f70166 0x4ac059841c8257 0x1be435581f90db6 0x170a095c04103d6) (w 0x11d4436415b88d2 0x105408784dc83d7 0xf5c2c684af1072 0x144c2ba410f88d2)) (q (w 0x7ee147875c83f3 0x1ae215ac0c50595 0xaa43ac43c191f6 0xb1c16683d98556) (w 0x144e23085c2883b 0x14562c684af0bad 0x1b6c36585e30d75 0x16de17f8303060a)))) (q (q (q (w 0x9422ddc0eb05b9 0x1ce22f1c2a3054a 0x1f0a072c0e901ca 0x21e417082e30432) (w 0x15c42ec40e985de 0xa7418f82d88c7f 0x9c413985e88c93 0x9ce17f86da84e3)) (q (w 0xc74325c1970699 0x103428085cc8cab 0x1ad62d685828a03 0x45a395c5810811) (w 0x68c2704749833a 0x374006474b8792 0xa1c3c947598192 0x1e6e05b86ca8ebb))) (q (q (w 0x1ca23d6c0ab0ff9 0x8c09c4729879e 0x1db23e1c0d30816 0xf8420347e38b52) (w 0xc84141834e8ffb 0x218e1eb841290b3 0x60a3f1c5a70fc5 0x109442b8581030e)) (q (w 0x7c411541838842 0x1ca41d684da830f 0x15142d4876d0f9e 0x55c0cb81ab0a92) (w 0x158a42bc34f0bba 0xf2426f488189ae 0x166c10b82e891df 0xc0c1a548fb855a))))) (q (q (q (q (w 0x243604180f09217 0x1d12487c7cb0d95 0x129c15d4917833a 0x15143b644a7857e) (w 0x168c2e0491b8a92 0xa0c337876d1247 0x248e29289228cdf 0x24be19083230ed9)) (q (w 0xaea351c7af0d45 0x183c12886650142 0x2bc33247af903e 0x1022498c2bf0572) (w 0x24f604e893588b2 0x12c625884ab0ed9 0x24fe14681ab06a1 0x195418d81ab0ed9))) (q (q (w 0xae24a2c34b06a2 0x200a10ec2d7043a 0x170c2e083ad08ba 0x25362d285c29293) (w 0x1444398494f88ba 0x87610e834a92a3 0x251c08d4953853a 0x28c0588250928f)) (q (w 0x6a423484dc92ab 0x2566154891892af 0x24f615d893d0b85 0x1ce24adc21f0231) (w 0x170239cc20f041a 0x137a294c5a30a52 0x15924aec06700c6 0xaea4afc06500ce)))) (q (q (q (w 0x1943e64961814a 0x2156235885480cb 0x166c074496385fa 0x12ae25588a481d3) (w 0x117e22f84ad09b5 0x5560a8815509c1 0x25324b2c5710b81 0x2ac434446588ca)) (q (w 0x136a434c4710616 0x20dc2df494d8792 0x25a614e82b892cf 0x1dce15582f10ee5) (w 0x1fa23c0c1ff0f01 0x165448947e9877e 0xc7c2ed49138b66 0x1e1c16f496b8b0e))) (q (q (w 0x1e1e147834a85bf 0x1684427496d85fe 0xc2c17e8708909f 0x25c6156800c92df) (w 0x4ea4b9c475101d 0x4ea010c1370042 0x85c172413b807e 0x16cc2f54975855a)) (q (w 0x2bc46c49778982 0x4260bf810892f3 0xb8a0bfc1a90ff1 0xabc43c805d0202) (w 0x25ee25985da8203 0x10244bec0c90019 0x246048810892ff 0x1032084c52d0f71)))))) (q (q (q (q (q (w 0x175a045c3e50116 0x1edc21449818b42 0x2616014837c9307 0x12bc0ab856f0825) (w 0x261e1e584de8827 0x26261e581ab09c1 0x262e1f481030851 0x9524c6c5350b91)) (q (w 0xf8421c498f8a7a 0x15824c8c4290306 0xf4a2b0c06b00d2 0x1dc01f49938762) (w 0xe7a4cac1370272 0xf241c649978916 0xbec464871e9333 0x16744c548c985fe))) (q (q (w 0x110e2d484429317 0x22215ac2ab0569 0x16942894089854a 0x16ee2c885ba8a27) (w 0x104a391c5910e45 0xf7425544138b1a 0x19be149866e8957 0x22242bc4af10ad)) (q (w 0x163c45940898146 0x1fcc24285c69167 0x9c613882e89337 0x6ba324c58f0c91) (w 0x10bc27748a7914e 0x7b4306499d898a 0x11743b6499f83ea 0x268e23685c49343)))) (q (q (q (w 0x3d2498c2ff1261 0x5324d2c32f0c5e 0xdc08d49a78302 0x9942eb49a9834e) (w 0x7fc16549ab8bb6 0x26be1bd8660935b 0xb3416282a90781 0x26c60a7872f07b2)) (q (w 0xf0234fc4950d3d 0x1cbc4d882c70f02 0x190c10843c1829e 0x4aa4d8c2510e5f) (w 0x155426d49b386ba 0x26d62d484ad0bae 0xfca4dbc0a30ea5 0x16bc2e649b98166))) (q (q (w 0x2d433249bb8a7a 0x20fe01c883e937b 0x172a3b7c76f0595 0xe7a1ddc5c90776) (w 0x55a4dfc5410a72 0x14fc3f249c18b42 0xbfc3dc47e583fa 0x271617f86ea9387)) (q (w 0x9424e3c381107d 0x47c17049c98152 0x47e2cd821711f6 0xa624e5c1250e05) (w 0x9a612681e704d2 0xb5616e856d05a9 0xb7614e831f0cf1 0x239233cc08305b5))))) (q (q (q (q (w 0xc2c42749cd81b6 0x27460d58746939f 0x173a4e9c285113d 0x16743ff49d5892a) (w 0xa9c17682c68fff 0x276607b82e493af 0x276e15382ed0591 0x1cba425c19d1095)) (q (w 0x1024eec2510a92 0x78410d49df8316 0x27861f2800c8437 0x200a4f1c45910d9) (w 0x32c0b349e5933e 0x2a415d49e7809a 0x27ae2ff877093d3 0xafa4f6c0cd13ad))) (q (q (w 0x7c01f49bd937a 0x1164422401f82be 0x27c6178881a93df 0x27ce29584770b89) (w 0x17124fac35b0839 0x14ac4d149f78a56 0x27e603183929347 0xd4247bc3cf11ed)) (q (w 0xbec39049fb8526 0x27f62ff87668e43 0x1b1424c8487073d 0xe9426f49ff8e22) (w 0x14f43684a0189ba 0x1bb424d86b89407 0x17fc2e74a058de6 0xe7424289fe940f)))) (q (q (q (w 0x282e17e81fa9413 0x283615d809d0811 0xdf241cc56b1071 0xb8a012c0250fd2) (w 0xe4a1abc35d06ae 0x113c2c1435d86da 0x283e2b589b8889f 0xa620380290811)) (q (w 0x1af2426c84d0e3d 0x1af64b786c505fe 0x1e5438483090d99 0x59c225814c8f2b) (w 0x27143794a1182be 0x1d863ab8760938b 0x284e270843d097d 0x280a50ac3fb0a05))) (q (q (w 0x15b449e4a0383e2 0x16ac3b84a178ace 0x1b1a50cc7110d9e 0x10a50dc71d092a) (w 0x46c070818306fe 0x1c6437a85850076 0x1c2c38e81a90b12 0x5a426741838b0e)) (q (w 0x137423e80f50876 0x19b425486250c62 0xdfc1c089910cce 0xdb41c9838f0786) (w 0x3841f585b510a2 0x7b40ba87ae8c63 0xae4496834d04fe 0x1b1c318884d06a2))))))) (q (q (q (q (q (q (w 0x25e404e80ab0142 0x10e401d817f0236 0x161438e81a90306 0x1c2c37a810d0ada) (w 0x161c2c487190b16 0xaec50d88c88307 0x1fcc059856d1416 0x1d5c2c1427f8b0e)) (q (w 0x123401487f30c63 0x10ac1f086f50b0a 0xa62c385890e32 0xa438f884d142d) (w 0x162438c83e10856 0xaea014c5870306 0x1c4c059827f109a 0x1c2c0c184d10052))) (q (q (w 0xacc17c85870ada 0xadc0bf4029821a 0x6a4147879306a2 0x1734291885c8307) (w 0x1b1e22c880484ff 0x140a37ac1830ded 0xbfc37f470b83d2 0x1bd637a86fc8e33)) (q (w 0x10ac24787191419 0x1c4438b86c507c2 0x1cb2428c5890ada 0x1cb638687931406) (w 0x1c8450c87670ed1 0x17cc39687a50632 0x13442c388510b56 0xa4505828f0b12)))) (q (q (q (w 0x98402a40298dea 0x5b408a81ed0452 0xd4415d892d0572 0xa3c01482ff12da) (w 0x1fe2014c58b0ada 0xbfc4dc845913be 0x4342b5856d0576 0x1bdc01480b307d6)) (q (w 0x1bd61f08a168053 0x1a0a396c49b118d 0x1da63d587f9032a 0xdcc22c83ab0b7d) (w 0x274057840d10a3 0xdb433386230ed2 0x235402183930702 0xec2c485670792))) (q (q (w 0x1d9a4bcc3e11193 0x153439e47678bea 0x364206845913fe 0xab400683c906f6) (w 0xccc1f08583055e 0x1d9c38d86f30e2e 0x162c2c48585029e 0x1ae42a687888e7b)) (q (w 0x125c24287ad073e 0x1d9e2fa858b0b96 0x125c3c7c53b0f1d 0x1d9e3b380289323) (w 0x26e62a684cb073d 0x1bc419987890bd6 0x1d9c2fa89910e2a 0x162c2c480290b0a))))) (q (q (q (q (w 0x130c014873d0dfe 0x23543b480428e7b 0x103c31188508ecf 0xe4c1c0836d0cce) (w 0x10dc01d83c90086 0x2bc4bc810d0ace 0x1cf42c48767013a 0x1da61ba839e8e7b)) (q (w 0x26e239ec73d0df9 0x17d43c485eb0776 0x11b42df48518666 0x199c31183730756) (w 0x10c1c980af0702 0x1c4401d83c90ece 0x1c342b3858510a2 0xa42c586ed0b12))) (q (q (w 0x188e261873d0e1e 0x1bfc37e857d1191 0x1be426186230b56 0x2cc2c487668c47) (w 0x188c2c3871d0e7b 0x1d9e0f8875c8e3b 0x283a428c73d0c45 0x1c6c2fa85cb08b2)) (q (w 0x1c74311802910a2 0x16ac39e871a90a3 0x1c7638e862310a2 0x1c7405988390df9) (w 0x16ac37f46238c46 0x7c4143822a8e3b 0x1fcc01d87710dae 0x1b5e2c3871f0bf2)))) (q (q (q (w 0x1c5a39ec4950b95 0x1e3a41cc6f3122a 0x15341cf478f8922 0xccc3c4897710a3) (w 0x1e262fb8585111a 0x244c22b80970295 0x15341cf848107ce 0x13143d285e7066e)) (q (w 0x161439e878f0f12 0x162c2c488390bee 0x1b5e36b871d0bee 0xa2303c42b0c0d) (w 0x1ea236bc6230dae 0x71c095473d8ada 0x41c04985828f1f 0x17dc3d28333066e))) (q (q (w 0x41e21584c50ef2 0x1e943d4c5890df5 0xf8408348398bee 0xccc44681078dda) (w 0x162c08685851072 0x1e943c786c09073 0xfac2c485f7021a 0x130c41c80b30e7a)) (q (w 0x1cf636b80290c46 0xcd43c7c7410255 0x43441c83eb0e7a 0x1cf601486230986) (w 0x16243c4848b0e19 0x1e9419981068f13 0x161439e81250f12 0x17dc36b8341021a)))))) (q (q (q (q (q (w 0x162c01486230986 0x10ac3b487fc820f 0x1cf42a8878e8e7b 0x41c2d985b1021a) (w 0x17dc3d484c50bda 0x1cf601486230986 0x1cf409289970df1 0x1b5c31180290682)) (q (w 0x130c08385b30b62 0x1bb409284f08e7b 0x1743a0860707a2 0xcdc19a888d073e) (w 0x16cc39e85e50666 0x17dc2c581070b62 0x188c01483410986 0xfa42c140298dae))) (q (q (w 0x74603881d0820f 0x140a1e8c5b10b05 0xbfc38845f78a6a 0x1c6437b46078e06) (w 0x1aea36bc5ab0c47 0x1d0637b873d85fa 0x1ab23c4c54d0a19 0x15b415c478f8f2e)) (q (w 0x23423d2c2ff0f2f 0xf409e4839851e 0x232613289a0807b 0xae400b80a91271) (w 0x200a46ac56d0576 0x24562b389231242 0xd2a49cc1bf00b9 0x24524bcc31b0506)))) (q (q (q (w 0x17248ac5c308c2 0x320dcc1c90372 0x81428149918186 0xedc24f499786f6) (w 0x16cc26585f09343 0x228e2d888a29373 0x102c20481590ed1 0x277e341839082b3)) (q (w 0x1d5c3dfc37b0f7d 0x24564cf89149407 0x1022505c2bb0152 0x8643c14a0d8d8e) (w 0x1aaa0dcc2ef0372 0x14dc28147838052 0x1b0439686d0941f 0xbfc17e82fb0e2e))) (q (q (w 0x126c13f472d8dae 0x130c2d588110d82 0x286614785890e2a 0x25b42be888911a1) (w 0x286438b8601142e 0x130c3968715051e 0x162438685850b12 0x1c643d1873c8e2b)) (q (w 0x56447d89908e5b 0x160c2d885e10bca 0x1efc07f84230eae 0xa3c408415987c2) (w 0x1bc43d186b90bc3 0x162c2c284c302b2 0x179450b86f28bcb 0x1614261815907c2))))) (q (q (q (q (w 0x1be43c1872d0b16 0x56438145e58e2a 0x16142f287050dd6 0x1e0c261858b0b12) (w 0x1f3413288388bcb 0x22640cb81ab0f0e 0x201238ac58b0b0e 0x8ac01681350316)) (q (w 0x11641f9809d056e 0x1bf42b5828f04fe 0x130c36b862301fe 0x1cb63c185e50f52) (w 0x242411482610e5d 0x4d4016878711aa 0x226415d818b013a 0x1cb42c5856d051e))) (q (q (w 0x17943d4878301fe 0x1592396c58b0dd2 0x1cbe291853d0286 0x4d4210802d0945) (w 0x136c04e818b0952 0x173422c83f3100a 0x3fc2b583c90e5e 0x188c251c58b0dd6)) (q (w 0x204626187830dae 0x130c3c185ab0945 0x17943d4872d0e0e 0x128c0ad87088947) (w 0x1ea439687071022 0x2da251c5670bca 0x17cc17e879d1106 0x1ea426285e70a9a)))) (q (q (q (w 0x130c2f985ab0b0a 0x7c43b886d08bcb 0x17cc2d585890f2e 0x179625185e50986) (w 0x26742408491073d 0x179c2a685510396 0x16ac2f985e5098a 0x128c3c184c30b0a)) (q (w 0xdec3b0800c8397 0x1e2429b82170a06 0xe7c29f85028bcb 0x1efc318472d8ed2) (w 0x17962f2872d07c6 0x17942d885b30e59 0x1e940f481f10da2 0x223426185850706))) (q (q (w 0x282c3d245e58b12 0x15b42f2870d05fe 0x162438b85890ace 0x1e3418c87868bcb) (w 0x1de421085810afa 0x130c2f284c501fe 0xe041c744218b0a 0x170c016866d07de)) (q (w 0x274054813d0c26 0x1fc435c82bb0386 0x7d40f686f50dda 0x108417986f30f4a) (w 0x162415985670ada 0x72c25185e50c46 0x72e37b858b0f06 0x1e1c2e188c91071)))))))) (q (q (q (q (q (q (q (w 0x65c0d585250a56 0x236a210c8990b82 0x20142878905032e 0x1d0439288390072) (w 0xa3c13f822b08b2 0x116415b83f28947 0x1bf4147827f0946 0x130c36b856b0df2)) (q (w 0x72c3c1842d0b0e 0x231a13fc6230f52 0x14f428184390802 0xae43a181e90d4a) (w 0x9fc0e580290ada 0xe3221cc4c30b56 0x9941b684a38d06 0xf2441c85e58a06))) (q (q (w 0x1c3c367893f0a7a 0x20e439785e48d4b 0x1eca2f2c93f0792 0x140c1c081af06da) (w 0x235429e86670c6e 0x1a9405c85e50da6 0xa444c878702da 0x7a43a182bb0b12)) (q (w 0x231a2f2c56d0572 0x10b42f246a588b2 0x9fc3d481cb0872 0x248c0cb86a08873) (w 0x22643c3893f1072 0x1a8622e846d0bcb 0x159c38784210e21 0x1b5e13f87148843)))) (q (q (q (w 0xaec05489150571 0x10b421086d70e36 0x72c2b3856d0f06 0x1bdc21c827f0f52) (w 0x9fc21786aa84ff 0xa601481cb0f52 0x1b2439283070d71 0x1dc42e485cb0a6a)) (q (w 0x56621681588397 0x140c291838b0ac9 0x7a415b83f506da 0x56437c82250452) (w 0x9dc16f820b0ad6 0x161407f81b906c2 0x162419982ef0df6 0x56601484c30f06))) (q (q (w 0x4cc01687eb0451 0x82c2b682bb013a 0x1ea407f82df0372 0x130c19982ef02b2) (w 0xa61de87830052 0x320acc1250255 0x6e607f842d0f86 0x58213fc1bf0f09)) (q (w 0xfe42c142b78e4a 0x48e091827e877b 0xcf402b8181003d 0xb9417181330432) (w 0x21ea00fc59b0246 0x9fe2e585c90912 0xcf62bf82e58bfe 0xfac21980ff003e))))) (q (q (q (q (w 0x10861c386fe87f3 0x10e613986230dc9 0xfe61fc84c38842 0x17222b3c37107e1) (w 0x13c0b3456b8bfe 0x16bc2d6839f093a 0xb96172800d009f 0x160c1f3887b0ad5)) (q (w 0xfe409782e48ad7 0x15b63ce86da85cb 0x12740b383bf140d 0x1ad404d8149073e) (w 0x166c17282af07d2 0x4bc1f5843301fe 0x269c15b42e587f2 0x15ac00585ad0b5e))) (q (q (w 0x166c17282ad11f6 0x4bc1f5843301fe 0x25d2005c4c307f2 0xefe00682e58b36) (w 0x2c09680bf0196 0x2e1f5843301fe 0x17fc2e483c90e5d 0xdbc2f243f98fe6)) (q (w 0x56c23488710b4a 0xfe4426871f02b7 0x2062005c00b0dce 0x126c2d685af0ed2) (w 0x1f740b043f993fa 0x15fc2d78123003e 0x126c1fc89fd0b36 0x2e00586f9019e)))) (q (q (q (w 0x1c0437f86a110d9 0x241a005c00b0872 0x104c2ee87e30712 0xd240cb834502ae) (w 0x262426d84dd0786 0x17fc2e5401f895e 0x17821a4c4590247 0x258c35d438985fa)) (q (w 0x1cf42f086ba87f3 0xae2005c00b0db6 0xc144364413937a 0x21c15d44c388e2) (w 0x192a043c90d01e2 0xa844b040f18646 0x104e4cf84128b0b 0x17960c7819f0c1d))) (q (q (w 0xd441a6828d10f9 0x2c37e45e58bca 0x7b4313400b8dee 0xf7c15d82b903ea) (w 0x16a423e464b8ae6 0x189419789ab0b42 0x1896043862b0c5e 0x32350c1a1130d)) (q (w 0x7aa36bc0c101a2 0x1b5c4eb46e7860a 0x275a36bc2ed05ca 0x2e00586d70242) (w 0x486508818102bd 0xd340c0c7410db5 0xfe437c46f58346 0x18b443e43f98db6)))))) (q (q (q (q (q (w 0x1c7e14788568e2b 0x8ac396c063114d 0x7c440489410646 0x1cf617d82850e42) (w 0x1d86433834509b9 0x1d823bcc06b1151 0x1b423b0c38708d2 0x1b040068301096a)) (q (w 0x1e2626a834c8f07 0x1d823c6c1b51271 0x11644a64761895e 0x1e9617e834c8f2f) (w 0xfca3d4c4ad11d1 0x1a962cf856f0d4a 0x1f0e365856d10e9 0x20223f5c06d09bd))) (q (q (w 0x19cc09147f18602 0x12bc20a46738936 0x4dc03b87849023 0x1d8437d40778272) (w 0xbec43a41398dfe 0x12d440486d08ec3 0x1b043c1800d0346 0x17964a085e48da3)) (q (w 0x1794209c5850825 0x130c372458585fa 0x6d415b45e58712 0x16bc21187b7099e) (w 0x3fc2b5857d0b5a 0xcf41fc859d0016 0xade00587a307f2 0xf8449a886d0dfd)))) (q (q (q (w 0xadc21c84210df2 0x17fc05b42b78016 0x1bec2b6801f08b2 0x1ed43178086803f) (w 0x24fc44586fb065e 0xb3c00f80f11282 0x434339801f8df2 0x21e15b86db0016)) (q (w 0x192c49f86250829 0x21b4236888b0df6 0x10e437f80f10842 0x1aec15b86db010e) (w 0x183a043c2cf021a 0x250414686db0826 0x68c0c0835101e2 0x21e4eb8087029e))) (q (q (w 0x2de1eb88a510fd 0x12a4211857d0ad5 0x1be43e186a50bb6 0x3447d83190db6) (w 0xfe406580bf0eae 0x1674043809d0016 0xc6408f400b81fe 0xade37a86ba823f)) (q (w 0x30c3ab800d023e 0x21c00580cf01a6 0x33c2c286ba8017 0x21c08686db003e) (w 0x33c37c400b8016 0x10e42f284210d76 0xefa005c0870016 0x1ed437c401f81fe))))) (q (q (q (q (w 0x1b4436b84af01c2 0x34406a82ed003e 0x21c00580c1019a 0x7e17e884e8017) (w 0x1bda043c95d0451 0x5d420a400b8016 0x1c0400586fc823f 0xa7c15086268017)) (q (w 0xfa44c1809a867b 0xfe618f86e8877f 0x108637683870de5 0xefe2cc83bf0019) (w 0xe7c24e853b140d 0x10642c186b50b5e 0x1b2a1dfc599077e 0xefc20cc6ff0606))) (q (q (w 0x7fc37d8127025a 0x4b440682cb040e 0xe1c1df86d48ad7 0x4b41a582850d9e) (w 0x81c0ff8433024e 0x15ac096880d0596 0xb6404183f2824f 0xefe12885e307b6)) (q (w 0x57c015844b1341 0xbca015c04d02ce 0x207a093c00b024e 0x48c1078459077e) (w 0x6ac16b8911001e 0x1ba400686ff032e 0x1b2c1428303069e 0x27ac01589588897)))) (q (q (q (w 0xaac2bf829b0896 0x2c37c87870552 0xb04098812f025a 0xfe400582f3024e) (w 0x1044219402b8016 0x1a43f5402b8056 0xae01586f680d3 0x49e406857f13d5)) (q (w 0x242a097c06b114d 0xac37e4131850a 0x18b400080f28057 0x252c40f860f077e) (w 0x1c942e740019312 0x15b439789eb0b5a 0x17fc147834b0792 0x112e3118952877f))) (q (q (w 0x15ae2d089211235 0x17644c484ad0966 0x17962d0846910ce 0xefc225c44b0dca) (w 0x176a325c00b0dd2 0xf0c1a787e309ae 0x1a0c1c7838d0442 0x254a339c9891296)) (q (w 0xefc30346a585fe 0x192c37686df12a6 0x1072303c6f70016 0xfe40158607019a) (w 0x1de426d402b8016 0xac37b460789ba 0x1da4206402b8dfa 0x192e448857d0b5e))))))) (q (q (q (q (q (w 0x1b4624d86cf8246 0x3c431246d5819e 0x3c6436846d082a 0x1c7a312c42d0df5) (w 0x1ba431286d7863e 0x1bf437b802b0016 0x2c09386c88057 0x3443c0800c8c4b)) (q (w 0x189409686f58182 0x68c4b186d90fe2 0x189600586ed0d72 0x3215bc31f056d) (w 0x30406884b5896a 0x1cbe093812d0183 0xc7c3bcc1a311ad 0xac31286bb0f07))) (q (q (w 0x1b1418f85e48c4b 0x10822f2c6b90d7e 0x1de418f86f3060a 0xac00586250bca) (w 0x17960cb89d08843 0xd2a210c4210ded 0x1b8a312c2850602 0x189436985850e5e)) (q (w 0x1c1c00586f1063e 0xa340cf834e8d7f 0x1b9c35f871a8e5f 0x1c1c01586c30e1e) (w 0x1b5c36044218842 0x35436746bf8d72 0x1d1436c84590de6 0x1bbc257858509ba)))) (q (q (q (w 0xac35f87830346 0x1bdc0058421085a 0x80c20085028d7f 0x189436986cf0a7a) (w 0x1c1c2c286e3063e 0x1c6c18287868c4b 0x161437180d50c4a 0x1bc438386c3063e)) (q (w 0x2c01584210d7e 0x108600586e88057 0xefe210831f077d 0x1c42225c31f0895) (w 0xc7c22586df0d4a 0xb5a1dfc3bf0842 0x167c1a4444b84c6 0x23d21a4c96b129a))) (q (q (w 0xa6c36582cb050a 0x159a312c31f05ae 0x207c16c85e30ae6 0x277a000c9890002) (w 0x134c1a7828d0442 0x83c106800109aa 0xd2425986250003 0x3340868127063e)) (q (w 0x49e21083bf0822 0x88618f88670dfd 0xb5c312829b1019 0x6259831f0002) (w 0x1044066810d0442 0x160443582d88443 0x49c110428d8536 0x49e37c83bf0842))))) (q (q (q (q (w 0xfc41d185e51091 0x98c22c84db09ba 0x169c2d482d70246 0x1ec42ee859f0ade) (w 0xa32091c31f0bb6 0x12bc00042218af6 0x1084066810d0246 0x1c42000c6f9077e)) (q (w 0x409c870d1382 0x1aec0938421063e 0x2c1fc87788003 0x18fc16b40018002) (w 0x600086f68247 0x1d4a093c0d11159 0x1f8c2ec41398152 0x161435c428d9236))) (q (q (w 0xd2415982b68693 0xac000800b0f46 0x33c4f184088693 0x2714379801f0d72) (w 0xb7410786728747 0x11641b6831f0c92 0x254a16ec4090816 0xc7c16e80cf0d7a)) (q (w 0xb761f084110746 0xc7c436878912d5 0xd2416e43bf8b42 0xb7600580010056) (w 0x1ae450280cf0d9d 0xd262da83eb0b0a 0xd2415986d5056d 0x3c215bc0010016)))) (q (q (q (w 0x24fc00f83d5095e 0x271437983a30dde 0xefa00fc3eb021a 0x1c7c38b40f185fe) (w 0xadc00f831f01e2 0x4015800b05ba 0x3c63d186ba803f 0x12143b485990d69)) (q (w 0x1efc4ac84090816 0xade1f086d901aa 0xadc18f877901e1 0x4015801f0016) (w 0x1164139886c81e3 0x1b9406783e10812 0x4c437f42b78d6e 0x203415a873a85bb))) (w 0xc7c16e86cb0406 0x1aec06a83e10f7e 0x2b5856e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,628941247625155861385006989409),(2,220454363217924),(5,9371954901326381654134),(14,46732264316933),(15,5152286694499208755256542515175477),(16,7969822190145161576581),(18,116561454334093),(20,974901),(21,76775054664260656997326966),(24,26391299170309),(30,65288783381669163501232261),(32,990908476992716924),(33,6510133273),(39,9335182992774970638469),(42,1992455546986249306128),(44,53199119357137852752724021),(45,12886352031),(50,38083487850835427406888969),(52,53332622581777),(59,609131788111892360949530804372),(63,137453047832754),(67,436900844122980369),(68,382836206641291283),(69,990909029164441747),(72,117658147291287),(91,4353868502242530353237),(96,828761848849571989),(111,563003285439946772),(114,26295833830209098598187012),(116,869295345343078544),(120,42208120870462927284206627165787922497),(128,74356059178275094559613072),(131,1126035161202704531),(132,69827377463341),(135,4686035998007800537113),(136,171156578727288853),(143,4353854987594686259231),(144,7047376898419024085132),(145,4686004479955556556838),(146,995364242830393397),(147,828761848849571973),(149,120960507445400),(151,29017208250474767954706456),(152,68723839320109),(156,50583239565331),(157,65288783381669163635441796),(161,12886310961),(170,436893148413927445),(171,572024229395619902),(172,64078972082294801857773621),(173,563003285440045116),(191,53330676228116),(192,105565197140029),(193,53330676457497),(195,29140279730184),(196,2361466997901248151568),(204,15944596488209),(217,29016581061176261829951504),(220,532378599941069271115811201170),(229,77380587633837530709147701),(232,8265006124671624741005),(241,1126035160867070115),(245,572025877857533981),(249,15905456176),(252,4501537039771236974642),(253,35738154672153),(266,25993897523213369436422148),(269,100067236470951),(270,35665710034617308832768050),(272,67103352950424095817187383),(279,100067638698036),(289,5435834341092132150764012633718788),(293,9335178522162234925117),(296,216056316706820),(299,117651435364375),(308,475422778667898028170589372556),(309,12819243169),(312,5192928283521803552253829862252694),(313,98964435640381),(314,738659064875753492),(319,140754468946077),(326,314472436610921462312378548240),(346,41875063400077836595165171660903317532),(362,34088551759894),(367,855785096552431766),(370,101167352012950),(371,69827377856604),(392,4353679325765587640341),(404,141304358510688),(405,4648867771588662247440),(407,220455168622608),(408,9445602261634725028000),(414,25389397796478001650769924),(415,531458844581601318),(426,77682560577619534917451926),(427,77682560577619534917410966),(430,13221101576),(451,572025878663045180),(452,53330676457501),(459,222658218901580),(471,609123930057148788237962256392),(477,140754468946125),(478,9224480043873708187826),(480,828762399142289462),(488,1148553160681996466),(492,12148170917),(508,100064081485887),(521,218257085079581),(523,684615869347307573),(524,138550008356925),(526,12349513876),(528,9371954901324368101430),(531,423386199433338905),(540,1135012671293759549),(545,572010485097603098),(546,15906586797),(547,9076793500193768792262),(548,8670771450496058425507),(549,4353931535042644164655),(551,1108008118578200754),(559,572010485097562141),(562,68725584134173),(572,32040076413534074370097180),(593,3173200306034715115536),(594,9408965512754416566462),(595,218257085079572),(597,4353868501142951616581),(600,32040113316027771239383056),(602,828761848849514628),(609,572025878662881309),(627,9076798001593969721415),(628,99517413482644),(634,3221536793),(636,222108463161378),(640,76473782453571180180054164),(645,74357756449884256280567958),(649,68725584339004),(650,572024230268117079),(660,68726657876013),(679,1139532766214004890),(684,4685909895567288705056),(688,60480387555345),(693,38388006958731946050699280),(694,98967589756989),(706,69823350874141),(731,101163458895933),(732,34637837885465),(733,391847256132993049),(750,69826371108926),(751,382843355748802580),(752,53330676514845),(753,216057726263300),(758,1153061708313116862),(759,68725651243053),(763,139103993102500),(769,213857293451268),(770,213862125879372),(771,240188780772613882345525837848),(772,3911092595229584539652),(773,53330676391965),(774,218255339962372),(775,217706389553168),(776,220459195646028),(777,224852409729028),(778,213858098855952),(781,218260172464162),(782,3187039),(783,133713241975774694476219695108),(784,3219773),(785,138551350501429),(787,25388696716618210033680388),(788,3350805),(790,3252503),(792,1126035160867201156),(798,3350817),(800,216061149134924),(802,3252519),(805,1139548709199716500),(807,3252551),(810,436884902009823263),(811,3350845),(814,531458844581601302),(815,1765480877145907216),(816,990909029164671124),(817,178677753790540),(818,218256615301124),(820,192967377928208),(821,3285319),(823,37782252619199739263852574),(824,563017030879158357),(826,572024230805069886),(827,117659959255191),(828,4353679326865300561939),(829,2515256504055474295104290727034896),(830,94568469504061),(833,387348603703902224),(837,30239589949448),(839,136187005991353694465510408196),(840,7248412717),(841,9408965512754617630815),(844,50583239294981),(846,35665599322622169612156932),(847,1153060607928541310),(848,53332622417937),(849,4612100396326377136153),(867,14831853600),(872,76776124606953677032497300),(875,572010484829003831),(890,101167217713301),(901,15839297573),(906,1256574119387324432),(908,138542827675701),(910,17114816636),(911,572010484829003838),(912,35738289086509),(913,423386197889835030),(914,139103926198429),(915,391858252256043033),(916,3911146642273739325470),(917,990910679572963476),(918,29015916919841163728584713),(919,35738288889873),(920,3911115109376611991556),(921,1139539363418030293),(922,139103926198485),(923,32989040254996),(924,2029317504987400634372),(926,38386936840389744388177944),(927,15717806740598331898134532),(928,105563585749045),(929,32988906012717),(931,224853215133712),(932,436865108451442708),(933,53332488495133),(934,563017029335351325),(935,990910679572750483),(936,130300517498940),(938,1139548160517644445),(939,12282388612),(940,117110136389781),(941,12148056210),(942,3020193817),(943,137453383598258),(944,35737685041172),(945,129756667609221),(946,436900846606229533),(947,3557138457),(948,128657491927237),(949,972894631594459205),(950,3911115109377417396240),(951,9335115471767519658132),(952,140754468946093),(953,106115020038291),(954,101167217713299),(955,436895897662758932),(956,53330676531229),(957,101167217918105),(958,47834460618772),(959,990912329042010260),(960,12349513891),(963,4362584124),(965,30240126828564),(966,95668317429913),(967,9298023787845046935576),(968,283744370790965268),(969,3221520409),(970,1135012670756855861),(971,14831853662),(972,563003285440167968),(973,140754468700204),(974,94562362564661),(975,16980598988),(976,13355319364),(978,292768064196575261),(979,9408979025751650787518),(980,572010485097603104),(981,53327991832593),(982,53329870954521),(983,148568824678609120487421378564),(984,69825297104947),(985,4698177553),(988,69827377856572),(989,59380137992209),(990,38387305919409498479771664),(991,972894631594500229),(992,990912329042010308),(994,68725181423645),(995,1139531116543770772),(996,990910679573217485),(997,11611185298),(998,4648863263041232551952),(999,38387379706383042659860510),(1000,562979093835259940),(1001,382838957232390169),(1002,6510133256),(1003,135255903486023),(1004,1107976773167513648),(1005,1677901844),(1006,14631002263),(1007,15704875175),(1008,4501537032622934777875),(1009,4686026979260921790480),(1010,117111747092643),(1011,1153060607593390253),(1012,13758660749),(1014,382835108740366361),(1015,15838257189),(1016,35737148063773),(1017,16980598910),(1018,382851052867067929),(1019,8117436673482216865932),(1020,2147688468),(1021,6051095066059242709012),(1022,990910679707459780),(1023,7932955736791659724953),(1024,436884899660742676),(1025,217710416576588),(1026,6510313504),(1027,53332018438169),(1028,35738154803232),(1029,35736074264596),(1030,99517749108884),(1031,50583374045204),(1032,4686004472810408919062),(1033,14610114065644726239257),(1034,122610177499282),(1035,9445746397716004733009),(1037,959367887847833753),(1038,436895898602283033),(1039,215507366297616),(1040,106114751766686),(1041,436884902143983641),(1042,11208302640),(1043,2080579604),(1044,414377898519330836),(1045,13154680941),(1046,738659064540209172),(1047,6510116872),(1048,6510116889),(1049,16624427273292065200537604),(1050,562980193548214308),(1051,67626139820052),(1052,7382769729),(1053,382835107532316680),(1054,972894630655189140),(1055,6510133265),(1056,53330676531225),(1057,531454996156563478),(1058,139104999932013),(1059,9076653868811560337447),(1060,224307486343244),(1061,436878302859436040),(1064,140203773345996),(1065,414377898989232148),(1066,436895897126084637),(1068,69823350824992),(1069,247711724743057416),(1070,7248551984),(1071,391843405828882440),(1072,1008892082800304153),(1073,531476438915391558),(1074,74355727132377060191969288),(1075,572025880072405054),(1076,563003283292266521),(1078,69827377725500),(1079,67626139820100),(1080,563000536661000252),(1081,140200551833744),(1082,32988905971732),(1083,32989040255021),(1084,106115691372688),(1085,16980484314),(1086,1783495275789672464),(1087,50583374045252),(1088,495449291700437025),(1089,128657961754652),(1090,9076653868811559428119),(1091,1153027618216861745),(1094,14362787959),(1095,130300517498972),(1096,16980467932),(1097,7382769681),(1098,11073355784),(1099,101167217918125),(1100,4362567712),(1101,1153060608533037274),(1102,53332421550100),(1103,436884902009765913),(1104,53330676514841),(1105,1153061708850094270),(1108,19344510362924130330935312),(1109,135253218680871),(1111,130856313733286),(1112,119311239938145),(1113,314473646127099945392227467280),(1114,26390695190545),(1115,10846928736112460709896),(1116,572024230804463647),(1117,25692736069540179337207812),(1118,141304291393633),(1119,141300130111585),(1120,52232909922324),(1121,427877700808679444),(1122,51682885672982),(1123,139104999932077),(1125,105784551419031454325391380),(1126,2515281263158786803707249154031636),(1127,46734747738132),(1128,7382769712),(1129,37936372588549),(1131,4362584096),(1132,17593863929861),(1133,4649079464410648657936),(1134,1324087980482478105),(1135,116561924366477),(1136,11073355801),(1137,864790645264547988),(1138,106115154485396),(1139,17181941980),(1141,2550431769),(1142,216192575537881109),(1143,6510329888),(1144,307041169819196846699693965332),(1145,106115154485412),(1147,53332488200209),(1148,16980599021),(1149,104465886896278),(1150,99516675235989),(1151,16980484140),(1152,172884047904517560147555347534515714293776),(1153,4362371097),(1156,3221512200),(1157,562985691710357549),(1159,11074158636),(1160,30239791357987),(1161,140202431144114),(1163,563003286043729945),(1164,99517816127620),(1165,4685972943763988004880),(1166,7248027665),(1167,68727664771149),(1168,68727664713805),(1169,8389484604),(1170,3691372552),(1171,4698177561),(1172,436879402505281544),(1173,292766964349345809),(1174,35738154639377),(1175,38387305887873854989656080),(1176,14647277780216490262553),(1177,6051203161248003432509),(1178,972894631594459229),(1179,50583642480708),(1181,101167217672325),(1182,534854480019374285745644019762),(1183,53330676514833),(1184,69823350931503),(1185,247715573772001300),(1186,262472608100382515613655294000),(1187,2324537477657335635976),(1188,14610384323408709820476),(1189,53332488216599),(1190,6510329948),(1191,68725987041340),(1192,33551713289879778467397636),(1194,1769961385082691605),(1195,4612122919273994133529),(1196,12148170884),(1197,175660728110465044),(1198,53332622319625),(1199,7247896585),(1201,436895897461628957),(1202,68726724984883),(1203,563009333223923732),(1204,32989040255012),(1206,68723839320117),(1207,1135012663307706397),(1208,100617327624324),(1209,562997787881611284),(1211,9445881518899301408958),(1212,35738154885167),(1213,4686022498754461417503),(1214,959366237305086084),(1215,66498890031626628634001540),(1216,572025880072536158),(1218,116561924366485),(1220,53332488495121),(1221,999917328065290387),(1222,140754468946155),(1223,1139507474359156876),(1225,14027366544),(1226,7969822186296669536388),(1227,129756667682949),(1228,6510133316),(1229,9445872506202085826686),(1231,218256615186450),(1233,68725986926652),(1234,25993897577256564964868112),(1235,119859586490514),(1236,53327991848977),(1237,572024230804963375),(1238,99517749026964),(1239,990909028023566469),(1240,1992455546986249207812),(1241,9482617362365917110424),(1242,4686004479408149856347),(1243,50583239335955),(1244,9408947493956786774206),(1245,139102986657965),(1247,139104127500461),(1248,572025878663061566),(1249,572025879401078837),(1250,9298023804337721360437),(1251,179226905591825),(1252,14499523677043374071812),(1253,8154415749262129758261),(1254,959372835784401053),(1255,572025878662783005),(1257,436884902009741337),(1258,1153060608667295901),(1259,100617461899412),(1260,74355727132375418844422291),(1261,824258248618221716),(1262,38387490193164662453977092),(1264,117112149655684),(1266,3911115109377887215634),(1267,8117346603139205374085),(1268,382838957232504851),(1270,100617461932185),(1271,139104999022685),(1272,959372835650158745),(1273,68724644610077),(1274,1157531219254452372),(1275,68725651382332),(1276,43985028784145),(1277,35738154696721),(1279,9298212976966775767068),(1280,53332622811168),(1281,7969952822024159518873),(1284,8154447286004326498332),(1286,7969952822021810036768),(1287,129205771018404),(1288,5903669758649777143948),(1289,866596112242180292797012377630),(1290,1062971022390223012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369363 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c37280d51419 0xf8437482b50346 0x400f802b0016 0x1c7c370402b81e2) (w 0x1de435d40f1863e 0x3c406a831f0da2 0x1084015801f0002 0x1bbc1fc89c08003)) (q (w 0x1b5c37d401f8de6 0xc141a6401f803e 0x400f40f18346 0x637b800b0056) (w 0x1bf2005c4af1299 0x98c3f140018002 0xae4fc84de803f 0xd42000c0010e01))) (q (q (w 0x94440f81ab0512 0xe439c41a383de 0x34068893a856b 0x1be4059817e856f) (w 0xae216ec0010d56 0x435543498cca 0x15bc2d388f08747 0xb7616e86fc877f)) (q (w 0x1562210c2a113d1 0x21641a7828d0966 0x119c1e384e0851b 0x13562ea855c8987) (w 0x17322acc95d0235 0xb7437b45678a76 0xd3c149828c85bb 0x175642083a2851b)))) (q (q (q (w 0x1ea427083c70519 0x119c14643c78352 0xe8c0d483c70f52 0x194c18b88a0851b) (w 0xf1e1908323065e 0x3d418b86210c55 0x19c036811b06a2 0x26dc191831f078e)) (q (w 0x6a426e84af09c2 0x3d40338714862f 0xc5c0568117023a 0x26dc26e84e1095e) (w 0xb74191831f0352 0xc5e1d1828d0b6a 0xc5c22c85ff0f35 0x8b42938244862f))) (q (q (w 0x13841e187bd008a 0x2c405686150c2e 0x18b407a880112aa 0x1374257831f10fa) (w 0xc8c190881f136e 0xa344c482850352 0x892022c3170746 0x255427b857503b2)) (q (w 0x1d1c1f688490fc6 0x1fe41918321103e 0x22d40d4845b08ce 0xe8c18b8045050a) (w 0x20da022c6fd051a 0x7c2ee41d9919a 0x15bc1df82d7119e 0x12742b3401f8ae2))))) (q (q (q (q (w 0x9162928728845b 0x1382146c59b05d1 0xc8c33887a9048a 0x11a42d081a90642) (w 0x1142ea86ab0dfe 0x40c21140458002 0x2c446c424587d2 0xd041f58044862f)) (q (w 0x88c41140458ba2 0x17441a083a28447 0x88e111811c8747 0xa9c165809d02fd) (w 0xd0400086ab07f2 0x5fe02281e90ba2 0x1c944df823504a5 0xfda0aec15d0912))) (q (q (w 0x6a411143bf8036 0x40f488e3013a 0x5fc1d183410ba2 0xfac16e86db008a) (w 0x637e85d10682 0x207a022c18b0255 0xc143a6417f834a 0x42618181088447)) (q (w 0x22da16ec01b0cc9 0x64c40943a39212 0x14e4240839e878f 0x13de24887e687db) (w 0x1e7c2e583ed0b91 0x27ea1f6c67d09ee 0x13de33287af078e 0x1aaa0bfc19302fd)))) (q (q (q (w 0x205a2b3c5b705da 0x1756173856508b2 0x242410886410c85 0x846230872d0452) (w 0xa3c1a8886d1246 0xc7c2d089210446 0x1ba22f2c3230642 0xc7c2f286db0ace)) (q (w 0x1e84286456789a2 0xdb449982cb0af6 0x7a436d85230a06 0x8a411585550416) (w 0x62c45c872d0baa 0xd3c2a185490952 0x159c2ec85db0696 0x4268828f0446))) (q (q (w 0x16842e883410bfa 0x62c22c812a8acf 0x4341f5889910da 0x1756442811a8af7) (w 0x8a411589090c3d 0x15ec1a283170076 0x424147831f0642 0x4544848954862f)) (q (w 0xa3c0bf856b1182 0x176c2a481a50326 0x168418b88d70bb2 0xd7428143178ace) (w 0x1594115852303d2 0x1bfa1aec12f0e5a 0xec1d74317862e 0x88c108886c8acf)))))) (q (q (q (q (q (w 0x1ee4292852b06a2 0xbfc2d0800109a2 0xa3c1918321063e 0x24b4230876c8423) (w 0x1ee4292852b0d46 0xc8c19082ff0422 0x762108c31712da 0x7662d385a90ade)) (q (w 0xd3a108c2110dfd 0x13da18bc1a50526 0x2b408b44f7853e 0x233c3f1456b8336) (w 0x7e00f89008af7 0x134400f81931285 0xb6200fc3170002 0x6c1fa45e58bc6))) (q (q (w 0xaec3e9857309ee 0x66c3d244f78166 0x176c46189008bfb 0x15ee2b7857a8bff) (w 0x17230ac19f06a1 0x149c2af4105820a 0x233c231891b0eda 0x1f2a30bc3d7101e)) (q (w 0x187e36582c50eea 0x2744eb46178c2e 0xa3c19183210c2e 0xa9c17687ff0df6) (w 0x187a30bc3190d56 0xbb430b819f0fe2 0x161435586db054e 0xa8415d461787f2)))) (q (q (q (w 0x189643d85cc8c3f 0x15c0ee81e104d1 0x32c174814d001a 0x58c0b387dd017e) (w 0x16b42d7839f00a2 0x231c0eec3410aee 0x279c00641e18632 0x1b2c0f082ad055e)) (q (w 0x27b40e186db0e7a 0x134435586bb092a 0x1ba430b82110002 0x1bd44eb41e1863e) (w 0x3044eb426985da 0x9b410d40c185da 0x9b61f58a088437 0x26e230bc5931145))) (q (q (w 0xd0421c463f8b2a 0x9162ce82448873 0x197219fc029067d 0x12244dd459d8052) (w 0x6060a781808c93 0x7aa0dcc3e10371 0x16840ec41eb8616 0x68e17d81a283b3)) (q (w 0x27220c0c3410301 0x7dc0d1465d8176 0x19f406081808347 0x30433e4181829e) (w 0xa3c1a586db13da 0x269a060c6ab03c2 0x1440b38163017e 0x231c1cf857f03ba))))) (q (q (q (q (w 0x70c24a88910c92 0x3043c387410f3a 0x40f082110682 0x1ec416c40c18d56) (w 0x48a0b8c17302e2 0x1ba2091c549041e 0x15ec2ed40c18182 0x203c3a3868d1196)) (q (w 0xd3c0a88153031e 0xa3c091834b0e5e 0x30400084d103c2 0x22e42b882d882a7) (w 0xd3c1ae817382d6 0x78414780c10246 0x3060a9800109a2 0x3020a9c12f0ac9))) (q (q (w 0x161c10840c18b0e 0xe8c32283c683bb 0x166c01d82cf075e 0x30414783190642) (w 0xe0c28641e1854e 0xd7604e880c8423 0x66c09584950d75 0x40f088d70316)) (q (w 0x3040ee810d07d6 0x25540bf41e18b0e 0x1ae400f81230622 0xd3c0cd81dd0b6a) (w 0x7e060828f0b0e 0x62c00f84950255 0x161c00083f9069e 0x4341f5828f03c2)))) (q (q (q (w 0x17fa00fc1dd0182 0x13440ee85b503b2 0x3042c383170002 0x5fe27b80c08003) (w 0xd14060803b1075 0xc8400f86db02fe 0x7c36d417f8646 0x2cc2fe8000803f)) (q (w 0x6060817f003e 0x7e06882070591 0x1f62060c0230279 0x34c01e40d18416) (w 0x5fe01a82b4807b 0xe7a0ecc769080d 0x103c069800d0fca 0x103a0f0c3e30ed2))) (q (q (w 0x105215ac37b01a6 0x28425342c987ba 0xc4617f8931133e 0x15f42d685af03b1) (w 0xc5e230893683b3 0x32190c2fd0dc9 0x7bc3e843af81ee 0xafa0f7c60d0cca)) (q (w 0x7bc0fbc0bb03ee 0xee61dc88de89ef 0x1f4a190c3050641 0x11cc4fb42dd85ba) (w 0x15a40ed82da8af7 0x15a629885c483b7 0x15a22fec2650abd 0x80c499456988e6))))))) (q (q (q (q (q (q (w 0x18042f545ff901a 0xbdc16346018952 0x19262c488628c8b 0x248c337892b0ed9) (w 0x16da339c57b0a26 0xc7433985b785ee 0xd0408686e90636 0x21fc1c287268cfb)) (q (w 0x3d2351c6fb07ae 0x19c2de811b136e 0x17c42a185630abe 0x9c2033c411098a) (w 0x1324462805d01c2 0x9c62cb85eb0952 0xfac27284e30255 0x150c1e6856289c7))) (q (q (w 0x1bec13884e30be2 0x18b4149889900ce 0xcb402f81a50cb6 0x4167810d0f9a) (w 0x19f42cb82a70632 0x10641ae811680bf 0x16d40b681751132 0x13d2033c67d054e)) (q (w 0x17c138c26104b6 0x18044ab405f80ce 0xc641a0805f0dfa 0x1c0433e85970b6a) (w 0x5b444c405f8002 0x1141a840678ce6 0xfac086806704b6 0xd0c1a2856680cf)))) (q (q (q (w 0x15dc111888300ce 0xc6433e85b10b3e 0x201202fc05f0afe 0x17c37e81a908d2) (w 0x15d202fc0010e02 0x19e4aa85e303b6 0x76e0ba81791189 0x1e4202fc05f0db5)) (q (w 0x5e408f422382da 0x1964138832c823f 0x88c2ef801b04a2 0xaec14f82a10fa6) (w 0x2cc33e82cf0002 0xb8a02fc05f05fe 0x1bf2138c0e105f2 0x1bec3d382939142))) (q (q (w 0x17c38e83190dfe 0xcb645086f085f3 0x1bfa271c5f30d3d 0x145c39244e580be) (w 0x1ae227ac5cb0b92 0x17ac254842703f6 0x434f87f30632 0x1d9435c46018b26)) (q (w 0x43f986f109ea 0x17ac2f484a9084e 0x13d600087f30632 0x13d232cc81d0d75) (w 0x226227ac6010b26 0x1104033460190c2 0xf5c33d84bd0162 0x1a3445080eb0b12))))) (q (q (q (q (w 0xc6c213881f0e8e 0x24b40ed805f0002 0x18040a7832d00cf 0xe7a196c4f50be6) (w 0x138c14944418a2e 0x11042e442938002 0x17cc4bb85e90776 0x180400085970fe6)) (q (w 0xa4e18c832d0526 0xbe4075856b00cd 0xbe414984e480cf 0xbe633484be8527) (w 0xcb63f987a70df5 0x1db4287822d073d 0xbc4a88562845b 0x8b2017c3cf0f76))) (q (q (w 0x74c071802f1226 0x23f408b811d113a 0x130c00087f3013a 0x1ba41a0810d0c8a) (w 0x1eec4f784e0805f 0x7440b2422d879e 0x13740a6845902c2 0x17c431f84a9099a)) (q (w 0xaac47e88d10a86 0xc6c18e802f0552 0x43437d86e90dfa 0x1fcc1a283430682) (w 0xc6414984e5065a 0x21ea017c5930002 0x148c2af85430c7e 0x5e426e84590b9a)))) (q (q (q (w 0x57447e41658632 0x8fc2e682cb0d96 0x157c112852303d2 0x5943e6826504c2) (w 0xa9c37d86fd045a 0xd141a1802f059e 0xa4c272832d0fe6 0xbe2017c0010632)) (q (w 0xc7444e8765045a 0x1aec37480ad0636 0x1fcc1a2815d8dfa 0xc6414984e5065a) (w 0x159a0b2c02f0002 0xd141a183190b2e 0x5720b2c1650526 0xcb40178165054e))) (q (q (w 0x1fcc14983450632 0xbe36d800109ca 0x158c26f85430d25 0x427186fc82bb) (w 0x57426986a282cb 0xd141a18319084e 0x427284110fe6 0x746374802f0526)) (q (w 0x137425488510be1 0x173422c849d0912 0x1f34132855f0a46 0xd140ed8343045a) (w 0x74416783190fe6 0x1394017800102ca 0x1aea0b2c5930526 0x172c22c880f015a)))))) (q (q (q (q (q (w 0x43f986fd0be6 0x7441eb865883a3 0xbe272802f02ca 0x596056846b101d) (w 0x96c11180651075 0x1e9c37e406586a2 0xc6400084e50fe6 0x2cc000806483a3)) (q (w 0x572032c067005e 0x74403283430792 0x13943f983190b2a 0x17f2033c6fb0002) (w 0x1f4c1b681e91056 0x15cc14e87f50f9a 0x64c01780b30576 0x19c1a38345034a))) (q (q (w 0x116412540678002 0x1fcc1598065101e 0x2cc033800109ca 0x148c2fe4065805e) (w 0x1bc43e685f313aa 0x415d829d0d72 0xa41eb811f09ca 0x66c01780b300ce)) (q (w 0xd1c1a281a9034a 0x9c4462411f80ca 0xb7433f847b087a 0xa6c42985df119e) (w 0xd1408f85970576 0xf5c032819b0352 0xc641a0810d00ce 0xbc05982b300be)))) (q (q (q (w 0x1c02017c0010e02 0x1164407405f8002 0xbc3c340658b9a 0x47e14e86e880cf) (w 0x1e2a0aec0ad12e5 0x3843ed41a583ea 0x76e222850283a3 0x19c1a0810d0b6d)) (q (w 0xbc46b422d8dfe 0x17fc1ae8966847f 0x8fc0c5812b08b2 0x8b415383eb021a) (w 0x92e03384390832 0x1f6c08989091175 0xd741f983f711a6 0xbc46b8193051e))) (q (q (w 0x235c0c5804108b2 0x106401783eb021a 0x10e411682a7059e 0x1aea017c24b00ce) (w 0x6a437e4041860a 0x401784e3047e 0x64e2f983ec8227 0xbc0c98861047d)) (q (w 0x438080670226 0x19e1d28478805f 0x15d2089c3e3073d 0xbac1704193810a) (w 0x5dc2ce422d854e 0x92e1a288a8847f 0x32138c4190ded 0x1b43b6429383fe))))) (q (q (q (q (w 0x13841d385a302f2 0x11942e285c3122e 0xc14238889f04b6 0x96c3f1406d8352) (w 0xa4a16ec5d70bba 0x63c33742938192 0xb86232834b069a 0x1aba17cc16d0e59)) (q (w 0x155c3dc432d8002 0x16842c385d90696 0x14b418685c48687 0xa44140876c868b) (w 0xd760588698869b 0x8a21f6c1f10449 0x10e601c84198522 0x1852220c11f0571))) (q (q (w 0x11944f9876d0cde 0xc74170447b9246 0xb864bc89f308f6 0xb6c16b817501e5) (w 0x86010813a82eb 0x4ee1408291065d 0x200a197c4511029 0x12f629485690a26)) (q (w 0x130e29689650fa1 0x130a266c0a10c3d 0x1cb2261c30903e2 0x894115816d04c2) (w 0x1a2c34744d38696 0x169426c806689c3 0x248c2e085c50aca 0x1b407840678a5a)))) (q (q (q (w 0xf8c1ff81da80db 0xffe12c868281e3 0x636073818d022d 0x48a271c0eb0fb5) (w 0xa1c0184123864a 0x139629686908063 0x13d62d2845d0b7d 0x2022170c30505c1)) (q (w 0xdb42fb451780ce 0xf8421684088aaf 0x15a614088d08acf 0x12f22b5c2650ac5) (w 0xb742b141ef83de 0x137c35081911236 0x117c00584af08de 0x1a0c02142dd8792))) (q (q (w 0xf3c14885648b6f 0x4cc41282de8bbf 0xd8413b882101f6 0x134c1a840fb85de) (w 0x2ec05481ee85bf 0x23419741ef8576 0x20e0418414811b 0xd860738195022d)) (q (w 0x283a2acc1a70ab1 0xffc11345fd8406 0xf4a1ffc03b0f26 0xa1c2af43b5876a) (w 0x180605587488bff 0x185625988b909b9 0x66401d84e10231 0x187e183887489c3)))))))) (q (q (q (q (q (q (q (w 0x1ee231fc4690b89 0xc243dc46458616 0x196e2d087508cb3 0xfb2334c3e10ebd) (w 0xab42c143ed850e 0xc6c1a7466f8b36 0xa9c00f434f8506 0x14ec281401f85da)) (q (w 0x1cd2339c5f7073e 0x19ee2e585c90a6a 0x3233ec2f11365 0xc240f7467f9276) (w 0xc0c017851683df 0xabc4ec4517850e 0xa74014821c8d1b 0x32c0268120843b))) (q (q (w 0xbc40934121800e 0x267c05d83488d1f 0x248c4f24349894e 0x10844b485130af6) (w 0x1164447469185fe 0x1a4e1bd86610a06 0x47408c816b1349 0x1a66111897a82d7)) (q (w 0x55c4ae89ab0311 0x4c34c8215095e 0xafc39b8571053e 0x2ac0ce82bb023a) (w 0x4e26680290c02 0x1bf208ec03b0721 0x71c37e45718bf2 0x17ce2f986fc838f)))) (q (q (q (w 0x1bf2246c48d0df9 0x125437e44318862 0x70e0e186fc892b 0x1bf2247c48f0df9) (w 0x124c37e44918922 0x122e24586fc8927 0x1bf2262c4c50df9 0x132437e44c18982)) (q (w 0x131e26386fc8993 0x1bf2217c42f0df9 0x73437e442b8856 0x11fe23f86fc839b) (w 0x1bf2240c4810df9 0x6f437e44838906 0x6ee0dd86fc837b 0x1bf20e7c1cf0df9))) (q (q (w 0x13bc37e44eb89d6 0x13c627886fc89df 0x1bf2276c4ed0df9 0x134426744f389e6) (w 0x10de2688436899f 0x128224fc4d1093d 0x134421944a189a2 0x134626885fa8867)) (q (w 0x5c22fcc30313a5 0x163c09141718b1e 0x5ce0b681728247 0x173a125c16d0495) (w 0x1f427545fb8922 0x73409b407d89de 0x180601786aa826f 0x114e22984550b05))))) (q (q (q (q (w 0x226a226c44d089d 0x16b42d7848d0ae2 0x1bea22ac7ad089f 0x1cd40ec842d05ba) (w 0x1aac3f985ad0052 0x9f40b5444f889e 0xec3c987ab0d96 0xaf415086ab0f96)) (q (w 0x10dc20881e90f16 0x76427e85cf0ae2 0x103406380cf013a 0x16bc3b4857d0e6a) (w 0x1da433986bb0b5a 0x113a0b5c5ad0b5e 0x10320b5c16b08aa 0x15f4013839f092e))) (q (q (w 0x1f2a013c5af0b5a 0xafc2b68741018e 0x1bdc04e81e90db6 0x16bc3b4857d081a) (w 0x7663cf84970b5a 0xa4c0ec816b0db5 0x1e7c2be8497081a 0x16b42d78769004e)) (q (w 0x16bc2d687690ce6 0x5ae2bf82c4804f 0x13b20ecc0270df1 0xfe42ed84a9117a) (w 0xcb4176812d0252 0x76437b8587005e 0x167c0b585cf0cfa 0x140c1d883b70b56)))) (q (q (q (w 0x1fcc013879f0a76 0x140c1db876e8253 0x4a6094879f0a76 0x1fcc0b5c0010df1) (w 0x9f637b81d9804e 0xa4e37c80b90d75 0xb162b983f50df1 0x15dc196c3c90fb1)) (q (w 0x95412982770fbe 0xfb414380d08763 0xec436583c901a3 0xdb41db85cf0ae2) (w 0x1e7c29d87e90a06 0x9f613e85ad0aee 0xe341c980390d05 0x9f436d43b18792))) (q (q (w 0x7a43ae41298252 0x1dcc3ae86aa84fb 0x81c0f486cb001a 0x113e094820303fe) (w 0x1aaa22ac5710bf5 0x15de04e82930fee 0xa1c398854511a1 0x4fc36581d30886)) (q (w 0x13c0b080510412 0x1aac24e81c10aee 0x2cc05480bb0526 0xe840f482bd013a) (w 0x1fcc37c8455023e 0x23e4013844f0252 0x16b41cf844f0db6 0x12c2bb404f8b5e)))))) (q (q (q (q (q (w 0xa4c355849d01d2 0xa1c468404b8166 0x1cc43288545062a 0xb1423583710cca) (w 0xafc44e829f0542 0x16d402582bd1052 0x1be422a83a10682 0x4a40f487f30afe)) (q (w 0x23e43cf804f004e 0x76437b844f0db6 0x12e0b586f6804f 0xb9a027c0630365) (w 0xf243d041298a5a 0x19c132847a827f 0xd440b6852d0abe 0x1d7436440678606))) (q (q (w 0x8263ae86cc83b3 0x1ce407580190231 0x89c1c9829107fe 0xec3c980431252) (w 0xbac0ec800d0102 0xb04161880d03d2 0x7661e4820703fe 0x7a40ec89030411)) (q (w 0x76616082c3101a 0x1fa104c66b0d11 0x2ac30f407f854e 0x1cc427c81928527) (w 0x200c2538665072e 0xc2c15c41938052 0xb0e137805c8583 0x6f60de81cf00b9)))) (q (q (q (w 0xb0a0e7c0270b91 0x954127807102fa 0x96012850280e3 0x171a0bec20b0fad) (w 0x1dd415b42c38922 0xa1c42e42b78f02 0x172a1d0c52d058b 0x73c29a839f0902)) (q (w 0xffe4738491004e 0x110e296830d0f71 0xada161c53b0585 0x14b42af42b785e2) (w 0x115624685c6889f 0x106223dc42109ed 0xa44214037806e 0x203427489188833))) (q (q (w 0x173439a85fd080a 0x80c013853d0ec6 0x1dd409384b489ef 0x7d4057878a824f) (w 0x41e1558106896b 0xf0636c83c10d71 0x13e08b804f0231 0x1a22bbc31f0685)) (q (w 0x12bc0438069895e 0x246c1d48392810f 0x136a2cfc3c9129a 0xc4c120406b80d6) (w 0x18340ea81d70f16 0x11f41f783710a66 0x195c2b286810d2a 0x212430886051006))))) (q (q (q (q (w 0x6ac03083930752 0x2704034895d0342 0x1ca426d84df01da 0x3bc3d882d704c6) (w 0x16a42ee85a70e46 0x186257858b02ae 0x1f8c1d4817f0725 0x98c39484db00c2)) (q (w 0x3b42d485a705ae 0x55c2ee87b101de 0x186257858b0e46 0x75e2b982d10829) (w 0xf7428a803b0b3d 0x3ac20a85590ade 0x18419384af0b16 0x137c0d0847c8483))) (q (q (w 0xeb400542d189b6 0x18419283270fc6 0xfbe45488ee8627 0x22a223ec4af05ba) (w 0x1ca450084db08de 0xb42237c5451236 0xeb41ee86110d02 0x159446284150a22)) (q (w 0xf3c169856309b6 0x12bc23e80870522 0x1841928327063e 0x21e2c582410b6a) (w 0x1db2035c06b09b9 0x22a41e180eb0592 0x137403584db0a22 0xc7c257858b05ce)))) (q (q (q (w 0x9060308325064e 0x11b435581a71165 0x1bfc1b282f108ba 0xc9c18f83190dee) (w 0x23bc0c5808700c2 0x174c0058545095e 0x174404384d100c2 0x157403483128593)) (q (w 0xb241e485150ac6 0xe4c00c873880d3 0x105416d84d907be 0x3ac08c811b0ab2) (w 0x1c4435782410076 0x1840eb8087064e 0x1aca164c58b095e 0x136a168c42708d2))) (q (q (w 0xc4e324887f070a 0x1aaa1c2c64f1005 0x1a436d43ad85e2 0xf0e22c800a80d3) (w 0x102404e895b0f15 0x1c441ea84370786 0x3ac2138419082a 0x21c25784110d66)) (q (w 0x9421eec0690b16 0x156408c865f0066 0xce257841507be 0x3ac01981d50831) (w 0x18404e878b0d56 0x24d2019c0690b16 0x105412083d5086e 0x26044e7841101d6))))))) (q (q (q (q (q (q (w 0x162c03484af07ba 0xac23e41198066 0x103c1b684af0792 0x464120843708b2) (w 0xc9c18f84110066 0x12bc4c08061064a 0x1a41ee89cf0b16 0x12bc16883128057)) (q (w 0x273c01582c9010e 0x162c25783dd1302 0x11a437c402b80d2 0x162c25789810482) (w 0x20d2019c069139e 0x7e428a411983e2 0x10e43b641d58b4e 0xf5c0ea846708b6))) (q (q (w 0x1c4446282d3016e 0xc9419384af0066 0xa742c5808700c2 0xc941f7403380d2) (w 0x2de257831f064e 0xf541c9836d0819 0xf2c21c82d3082a 0x181c22c80b712ba)) (q (w 0xc942c5810d029e 0x12bc030831f064e 0x2de019802b019e 0x162c05b82dd0d89) (w 0x1f8c28a40b7810e 0x75625783cf08de 0x18a405e80850105 0x1ee400b85111092)))) (q (q (q (w 0x1f3a041c2b90576 0x1744268836704ee 0x2f6008822a810b 0x20c2de83190109) (w 0xfac4c0846d08ba 0x273c30380870066 0xa74015810d016e 0xc9c192858b00d2)) (q (w 0x188c2578061063e 0x181c236845d0106 0x18418f8327064a 0xfac05b8981139e) (w 0x21c015810d0066 0x162c2578069053a 0x62c0ea84de8107 0x181c236845d0106))) (q (q (w 0xac08680b7139e 0xc7c193832500d2 0x1d3a030c4af00c2 0x183a041c431091a) (w 0x12f2042c28904f6 0xe9c1c6408788f6 0xc7c10e40b78756 0x159c177810a83ab)) (q (w 0x1e409e81350e9e 0x15e207899300ae 0x1de17682a700ed 0x4da03cc45308ad) (w 0x12143e0410b8862 0x7e6013827e826f 0x26ac03586151151 0x90625685a90f52))))) (q (q (q (q (w 0x1ff213dc2ed1035 0x248c401427f8856 0xa2618584650826 0x19ea164c30b13e6) (w 0xabc2c142d18ae2 0xeac1d3839285a7 0xc4e0c5883a85bb 0x239a18fc0270b05)) (q (w 0xc9c25d43258ae2 0x1a721d3c5d70bb2 0xf3e15183cb8cbe 0x89a1eec2a50cf1) (w 0x200a113c011002e 0xe7a1efc5a30b4a 0x7cc28143ef88fe 0x1432233c3c903e7))) (q (q (w 0x12cc0bd446f8a3a 0xb62073c0e702e2 0x1e2a23dc94b063a 0x4e4128865d077e) (w 0x112e18d844a877f 0x11f61f0842b0811 0xb6a1e5c2510795 0x10720ebc5bb03ae)) (q (w 0x201216dc2f101aa 0x15c41ff44bb833a 0x65419380e687ff 0x6561f0843681cf) (w 0x1592192c49b0649 0x13ec20344bd879a 0xc9619286f689b3 0x1d5428ec5230589)))) (q (q (q (w 0x10340ca840e8ab3 0x1b2c0138558832b 0x1a43704325864a 0x16b44c640698db2) (w 0x1ef432789c68ab3 0x26d4005894d1006 0x148c29785cd08b2 0x23442b285450a92)) (q (w 0x1c4c1e48587050e 0x9c0fc85f50ae2 0x7e636583250e06 0xce38680330dd9) (w 0x79a015c02b0d61 0x341c1821708de 0x1d6c281876906f6 0x15e41f083e507c6))) (q (q (w 0x12544634325854e 0x18241f8446f804e 0x65c0d5881e8adf 0xdce33183728af3) (w 0x167e42481d30c25 0x1b2a2d2c02f0d4d 0x1e641b943318662 0x1ecc1c8801500c6)) (q (w 0x19043b686670702 0x11b448f40158792 0x11744da84f480c7 0x16a610c805c88bb) (w 0x1c322d5c0270ee1 0x1b2a2ddc6b1005e 0x20fc3a341fd83fa 0x5cc0bd45d38966)))))) (q (q (q (q (q (w 0x12cc193894b02e2 0x176617f85768baf 0x9762b2825d0ab9 0x1db22eec48d0b99) (w 0x231c36545fb9246 0x80e10186ca8bfb 0x181e291852d0a06 0x12441cf460986da)) (q (w 0x1f41e944918902 0x21e41b1407d89d6 0xb4e4f082d289d7 0x1b2a30ac0270c49) (w 0xaa44d64625850e 0x89c1ee86268c53 0x14f4312855e844f 0x284c26f43dd8a46))) (q (q (w 0x76e0ed86ca89bf 0x19d229ec7730019 0x1a5429945a78b4e 0x12b44a646258c0a) (w 0x93612686ca8c4f 0xcfa11fc179047d 0x1b2a131c26304ca 0xecc1e945ab8b56)) (q (w 0x21a1d9c4f309de 0x28c42d40878612 0xc2644b86ca8147 0x1b2a14bc2970d95) (w 0x8043654205840a 0x95612a86ca8403 0x1b2a127c24f0d95 0x14fc36543d38a82)))) (q (q (q (w 0x14602886ca89e7 0x8e2129c2530d95 0x8f411b4239847a 0x13602686ca846f) (w 0x1b2a29bc5370d95 0x8d436545398a72 0xa5614a86ca846b 0x1b2a118c2310d95)) (q (w 0x9243654247848e 0x8ce11986ca8493 0x1b2a024c0490d95 0x16436544e989d2) (w 0x14fe41086ca80b3 0x1b2a0a1c23d0285 0x111436545418fca 0x192640686ca888b))) (q (q (w 0x15b232bc23d0f29 0x784365456d847a 0x9c611e827083c3 0x1b2a224c4490d95) (w 0x3c436540fb81f6 0x48609086ca81e3 0x1b2a32ec68f0d95 0x13dc365407180e2)) (q (w 0x198e4cb86ca89ef 0x1b2a093c1270d95 0x263c365446f88de 0x7e611e81f88ccf) (w 0x13a4165820113c1 0x8f6330840d0403 0x198610188ff0a05 0x29e1ed80a707e5))))) (q (q (q (q (w 0x1c4211ac2350a41 0x92a335c6b3005e 0x137403589ab061a 0x1684257838702ae) (w 0x324324406b88d2 0x7f40ed40c98556 0x7b414f82b882af 0x1fc047875a83b7)) (q (w 0x92e01388f311ca 0xa0e1418881069d 0xd3e34180431151 0x1560cb81ab00a9) (w 0x15ec49183491005 0x19c21a4c4210a26 0x821c3c5a30a4a 0x152c2b0402186b6))) (q (q (w 0x18ec34d81af00a6 0x18fc308839702da 0x15ec491890b06a2 0x14b4181828b0a26) (w 0x4c4142806689bb 0x14c01c83a280cf 0xe8e15485828263 0xcfa2b0c57108a9)) (q (w 0x98c2af825904b6 0x71e0e386ba84b7 0x15c2093c2f1024d 0x66c3f845a3905e) (w 0x19ce23786ba8c77 0x79a33ac0ad1059 0x11ba109c2130462 0x1aea33cc5ab117a)))) (q (q (q (w 0x15e4402467d891e 0x14944a7864112f2 0x1a06234863f0a56 0xc1c0fcc1f90d75) (w 0x19544bc81a28d1f 0x68e14e82fb0572 0x224a347c2fb0d1d 0x152e34b860f0a96)) (q (w 0x8343c581110831 0x9c2fe411183da 0x33e06786ba8833 0x23ba0e1c1c30d75) (w 0x1a5e014823f02e6 0x1c0234cc0f71329 0x36c35d469b8b26 0x1bac00086ec81b7))) (q (q (w 0x1a7e29a85208d3b 0x1b62117c029045d 0x1efa350c0290b1e 0x61c37246a38b02) (w 0x1b744e58708830f 0x16ee2dd87048d4b 0x1b7a358c11f0e85 0x1c2235ac0ad0156)) (q (w 0x122c3e4466b8cd6 0x3a4011883c8d6f 0x34c177803d027a 0x72435180e8807b) (w 0x21ec22a403d807a 0x72624386ba827b 0x1164247804110d9 0x121e2d085148083))))))))) (q (q (q (q (q (q (q (q (w 0x123e1f185af00fd 0x1bca28ac4890d75 0x26522d7c71700c2 0x86c29046a381f2) (w 0x26c20182448d73 0x40c1f08453089a 0x100e29b8662848b 0x1aea35ec9cd0d75)) (q (w 0x2844250416782ce 0x8ec03d839b073a 0x95402d82670532 0x10c423f840880f7) (w 0x1cac100426787c6 0x151422742018812 0x11cc29885be8533 0x116e22d862688e7))) (q (q (w 0x2ae05580b303f1 0xf1a0fcc4c50e01 0x1e1c44c83110b72 0xae2188c2ff051e) (w 0x15e219ec2bf067a 0xd1e1e483470ad6 0x56e139815b0df1 0xc6425287250bf9)) (q (w 0x258c35d8593067e 0xbec37c80270952 0x1ba219fc1db0dd2 0x1f3219fc33f041a) (w 0x5e426b81a30ad6 0x20241458421127e 0xa0a0d1c2fb0e42 0x26241df881f04c6)))) (q (q (q (w 0x8fc01385fd08b2 0xcfc0d186e90df2 0x1be436d805f0ba2 0x57c04c83d08347) (w 0x48400680bf055e 0x21cc11a878d0092 0x17c4392887b0672 0x1c92090c4890b2e)) (q (w 0x12a42fe81210a9a 0x17c0d186ab004e 0x1b6c4b186bb005e 0x99444041218df2) (w 0xa2c49f81790f9a 0x48417d87211012 0x17c0d182cf0ba2 0x56c37f86f90db6))) (q (q (w 0x4860ad86fe80bf 0x6ac2bc825f0485 0x186404283510696 0xae414f866504a2) (w 0x7dc4b181f105f6 0x2022042c2fb0842 0x1be417d8085032e 0x48402f87970832)) (q (w 0x17cc380405f8db6 0x125400085cf010b 0x14e43aa86f900be 0x1c742fe41218b5a) (w 0xbec090872505fe 0x1c6417e86bb0566 0x1aec17d83410cf2 0x1be2090c71905fa))))) (q (q (q (q (w 0xc6430b41798c02 0x14dc1cf41978e02 0x6ae26087008347 0x23b20fbc3110dfd) (w 0x7dc237876103e2 0xa3c0fd88990d76 0x198a0c1c1210306 0x7de01786f9088a)) (q (w 0xe0a121c0c30d31 0x4844b4425f8822 0x75e07581d684c7 0x1a7a03ac0750769) (w 0x27844bf42838b5a 0x1c6135807085f7 0x1e1a109c1fd0425 0x9c0e5426b8242))) (q (q (w 0x5c619381708397 0x4f217ec5891021 0x192c280413d804e 0x7861f281e085ff) (w 0x90a0b9c58f02e5 0x60c0094243800e 0x91615782448027 0xe9a0ebc59103ad)) (q (w 0x163c2eb43118b1e 0x1ae2c6806a8673 0x1c0219fc34f0365 0x1654380434f8b2e) (w 0xed62d88700874f 0x1c021dfc5b30e01 0xccc38043c78bea 0xf462a887008667)))) (q (q (q (w 0x1c02237c4cb0e01 0xcd4380433b8676 0xcde19b8700866b 0x1c02244c54d0e01) (w 0x132438043298652 0x12962f687008943 0x1c02260c5e90e01 0x179c38044c58bd6)) (q (w 0x132e2f887008993 0x133a26bc5d10aa5 0x174426844cf8ba2 0x5260a486ba89a3) (w 0x1aea0a2c1450d75 0x127435d4147828e 0x126624c86ba893b 0x1aea028c0510d75))) (q (q (w 0x31435d40cd819a 0x31e06386ba818b 0x1aea05fc0bf0d75 0x70435d449b8936) (w 0x6fe0df86ba8383 0x1aea0e2c1c50d75 0x36435d40d781ae 0x32e06586ba81b3)) (q (w 0x1aea026c04d0d75 0x6dc35d40498092 0x6d60da86ba836f 0x1aea241c4830d75) (w 0x125435d44938926 0x5860b086ba892b 0x1aea0b1c1630d75 0x53c0a5415f82be)))))) (q (q (q (q (q (w 0x53e03a81668297 0x2fe06580bf0019 0x32280c515073d 0x13a06bc0d7018a) (w 0x88e419859d0446 0x132428681f90705 0x127428045318912 0x10940c284ce8a9b)) (q (w 0x150c25484c8830b 0x116425d849a884b 0x146628c82548aa3 0x154e067867d081d) (w 0x159a2b5c1c90efd 0x22443b44579819e 0x8d428384488b13 0x64008882e8b1b))) (q (q (w 0x33c33e84088023 0x9c2e645918862 0x1240b145938936 0x165e10c82368b2b) (w 0x13122cec0c30f8d 0x1721a7c34f0666 0x1c2219ac337066a 0x16b6355802f05ce)) (q (w 0x7e60fc83a70991 0x1be20cdc19b0cf9 0x10144c245b1805e 0x27440580da880b) (w 0x36c33e82008b67 0x3542d986aa8403 0x1ba403086fa8b67 0x173e01385dc8b73)))) (q (q (q (w 0x15a2269c58509a5 0x32c0b345478a8e 0xed43b440cb809a 0xec1bf838e8ad3) (w 0x1ae428645d186da 0x175e34d8489076a 0x10622f3c1830db5 0x1d644d745e98936)) (q (w 0xaac006802f0df2 0x66a2f5c5e70552 0x66e01786f90352 0x1bfa126c5190499) (w 0x19840e4847f00da 0x342f5837b03ee 0x1be42f382a90556 0x9c4404406d805e))) (q (q (w 0xd0403685eb0336 0x1234305849a8337 0x17ac01786f90336 0x334166406d80da) (w 0x7de21787168337 0x7f433182d3121d 0xfec1bd86308553 0xe042568384859b)) (q (w 0x2512169c11d09b6 0x14fc2754385851e 0xcc619881b7038a 0xdc148820d0e7d) (w 0x13c45c811687f7 0x45e1068730809f 0x5ec16a85a7096e 0x12de19388b902e2))))) (q (q (q (q (w 0x14624c805102cd 0x1db439880e31351 0x69c258833e81c7 0xf24402836f09b6) (w 0x20cc3ed44b19062 0x14660d5834e89d7 0x184c293852f1091 0x1fe4072833e8bcf)) (q (w 0x52a2f5c7ab0fb6 0x54a0ddc4ef0376 0x8741a8831b063a 0x14fa0a9c1210306) (w 0x17b61b58365066e 0x14c634d83b50a61 0x175a16fc28f05bd 0x12542e545f18706))) (q (q (w 0x10c404181ba8be7 0x48410e4083891a 0x6ac041854e8377 0x11541e98539073e) (w 0xcc2041c7f3010a 0x6ac1cf421d85de 0x73417885ec8663 0xed41cf43d38652)) (q (w 0x12242604455877e 0xd9a260c69b076a 0x2340b34367838e 0x23aa046c0490b2a) (w 0x20a229cc03b0baa 0x236a2cac0b908d6 0x6d402e444b8896 0x51c0b041bf837e)))) (q (q (q (w 0x1a6c2c141b5836a 0x1aa40c186d88bab 0x17d61e383648bdb 0xcae19585e5103d) (w 0xd8c1b581c50669 0xcd40db8364838b 0xd8e19985f4836f 0x71414b81b70a7d)) (q (w 0x716419832a836f 0xe9c1df846f0989 0x724228816086cb 0x12641bb823c86d7) (w 0x12d41e5423d81b6 0xdde2c3829d0222 0x1cc431981410111 0x10b43b541418c22))) (q (q (w 0x197c43343a787c2 0x61420f43cb8b1e 0x3220fc447030b 0x1bda228c0c701b2) (w 0x3dc085458f860a 0xa4425e410b8186 0xa340a285a8897b 0x5040b88088851b)) (q (w 0x2a415e40898e62 0xbc41e041418542 0xa8c0ba42bd8db2 0xaf43544175841a) (w 0x5d430645a98dd6 0xc5432881758c5a 0x17960e4839e862b 0xe3a2fac1c90819))))))) (q (q (q (q (q (q (w 0x83401b438f806a 0x6e201bc76d01c6 0x10b407f824305ca 0x1a1c26f40e385de) (w 0xe04341864f034e 0x90e23884ba8373 0x32432486930019 0x137e2d086290406)) (q (w 0x100c4d7823d0bc9 0x19240648629001a 0x17961d0823d81b6 0xec4a3891d0365) (w 0x39420a45fd864e 0xec37784bd1212 0x10f421f85db0bfa 0xa642a483a508f2))) (q (q (w 0xc429685a10252 0x2234143844f09ca 0x82c25481d681cb 0x84427886e90df6) (w 0x150c072869b0652 0x1d411e8287089e 0x19f40e3847d02ce 0xd041f580db0bca)) (q (w 0x9fc1b6892680eb 0x11fc202815681cb 0x1a0c35b800d01ca 0x3c437d84110856) (w 0x6340cc820301ba 0x137c04e84e3013a 0x1ba422180c90246 0x13cc1f740c98486)))) (q (q (q (w 0x25642018663135e 0x27c27040e58c92 0x24444f984650e62 0xa1c18680310a52) (w 0x150422a85d4813f 0x374078875912b2 0x1ba404f80e50406 0x1b6c03a82430192)) (q (w 0x27e1e8823880eb 0x32610180db11c5 0x32206ec5f90ded 0x145c37b40c9821a) (w 0x7ec37b40e58192 0x1b6c07280f18b1e 0x5f4114407580ea 0x234401d80430a86))) (q (q (w 0x1c5c2cc80e5850e 0xf8c03c417d80c2 0x1e61df81ab08fe 0x13b203ac0750dfd) (w 0x5843a7832f00ae 0x73421880cf0cfa 0x636284853080af 0x19fa0ebc2db0d55)) (q (w 0x10b435141fb8c52 0x1b6c03a81d68473 0xb6e2bb86f683af 0x8f42c785e10ded) (w 0xcbe17086f6847b 0x10c4374823d0402 0x1d40eb86ab047a 0x19c37b40758db6))))) (q (q (q (q (w 0x1bfc0eb807507d6 0x34157828c80eb 0x134024887911f6 0x71c0b081670122) (w 0xefc28c409188fa 0x135c28641d78652 0x80610b82130892 0xbac18484430d79)) (q (w 0x8f603a86db054e 0xc2418684710bdd 0x2192146c2a705d6 0x9dc35583a58076) (w 0xa3419481bd06d2 0x8b410c82eb0d7a 0xeba0dec59b0666 0xb8c10b81bd003e))) (q (q (w 0x166c11e8333045a 0x1d436d82a705d6 0xe944f886b2803f 0xbac184859b050e) (w 0x1d436d801f054e 0x32407886aa803f 0x42437b40f18d56 0x3c6153827b01e2)) (q (w 0x1da41cf84f30a05 0xed419285828213 0x90c03c81090a6e 0xa9c2cd82030192) (w 0x1fc2b4840c8193 0x86615382ca837b 0x6f41da848b073d 0x86410389e100fe)))) (q (q (q (w 0x166c06480dd00f2 0x3c43558759054e 0xefc1f1807e80f3 0x42622481088193) (w 0x122c13f809f0421 0x3242cd839f0ed2 0xa9c10b81ff03ce 0x12243348210813f)) (q (w 0x166c06e809f076a 0x3240ff82170212 0x19c356409f854e 0x85c08483eb013e) (w 0x1e415380c903fe 0x1e6153827b01e2 0x80c38485b311c5 0x27c06a89da813f))) (q (q (w 0x36c165409f8406 0x1e4c31d81e90193 0x9ec35540db851e 0x1c24153809f01b6) (w 0x1d436d801f00f2 0x1d62288194803f 0x1144006804d02cd 0x103203cc075038e)) (q (w 0x116403c83e5018e 0x168428185230b7e 0x27e41886aa80f3 0x14fc02e8233049d) (w 0x5240a280490ed2 0x19f40e3816102ce 0x13ec00680c7013e 0x1e603c836d06f6)))))) (q (q (q (q (q (w 0xa2206dc65b0a05 0x376185886d08ee 0x1a5c1c6895f0d05 0x96c03083c9105e) (w 0xddc050822281e3 0x20c401d8393079a 0x1ba43558123096a 0x74c1a0850306da)) (q (w 0x39c00d85ea8143 0x1e2c12d834101e2 0x9fc12b804e8037 0x96c04e86ab0036) (w 0xf8c0e486e9081a 0x28429184fb088a 0xa406e807903a6 0x6e00f85a10682))) (q (q (w 0x1e4c040829106ed 0x7a400686e90d56 0x6c0fe8205003e 0x13e1f185f48037) (w 0x196200dc01b0dfd 0x7c00d80798a5a 0x2043b386b28103 0x1bea00dc01f0036)) (q (w 0x20606781c90ace 0x102c1bf836d1331 0xf842168599030a 0x117434b80148143) (w 0xe7c03181230a1e 0x168401480510102 0x273c0e080cf00c2 0x6c00f8079003e)))) (q (q (q (w 0x2784287859e8103 0x119449e876908ee 0x2d4052826710da 0x36c1bd8737013a) (w 0xa742d080570616 0xb042c840a58862 0x7a40fe820513c2 0xa7404080a500f2)) (q (w 0x129a040c01b003e 0x76c4a481930022 0x282008c0631246 0x286067842d0ad6) (w 0x23bc0b685df0311 0x12bc4e085bd0a92 0x284377800b090e 0x11742d083410022))) (q (q (w 0x6c00f89cf0052 0xb2402b40118102 0x278416485908103 0x202050c1fd040a) (w 0x4600d801f0022 0x1bfa00dc21f044d 0x60c37b40118022 0x7c00880a58d56)) (q (w 0x7c2ec86f6816b 0x24fc48d40dd8022 0xc8c2bc86ef090e 0x253c1a1845908da) (w 0x271437589cf0b86 0x168405a801f01ba 0x11142c640dd8022 0x16042be89e103c2))))) (q (q (q (q (w 0x33c2c8867d04ce 0x36c1bd85850862 0x28605082db0dd6 0xb6c37583eb00cd) (w 0x4406e86230142 0x752033c0b5003e 0x19c37987090242 0x93a008c01f0022)) (q (w 0x51c006853f03ca 0x115c4d784fb012e 0x7242378669081a 0x582033c3e1077e) (w 0x34265809700e2 0x175c2c182350836 0x1da427d83b50912 0xf8434d840d06f6))) (q (q (w 0x13ec1f085f080e3 0x28620784090ed2 0x5c1f58373013d 0x268c39b829d0572) (w 0x10da04fc94f1246 0x140a033c56b00ce 0x126420080db8346 0x1aaa038c43700e2)) (q (w 0x3762eb837f0086 0x126406d876909f6 0x19e03380710142 0x12d449287ab0389) (w 0xa400681d30076 0x1aac06c80c706c2 0x27c1858067013a 0x7c00881190682)))) (q (q (q (w 0x524237845680cf 0x7242b5800d086e 0xe7a038c9e1077e 0x13f40ca849901ba) (w 0x274185807109fe 0x1e2c15c81fd040a 0x4403381e9106a 0x17ea033c01f053a)) (q (w 0x195449f894f1346 0x7c37b812112f2 0x6da033c6e900ce 0x1c6164832905ea) (w 0x4403380a50566 0x46400f409f803e 0x7c4131409f813e 0x17b403886ea814b))) (q (q (w 0x7c04f84c30566 0x19e2da80670022 0x128a038c8310d4d 0xce41e4812311ee) (w 0x18420c84590936 0x20c4354409f86da 0x23fc281836d013e 0x27e47f80270bba)) (q (w 0x106401d884b0935 0x96414885b681b7 0x18407388eb0f26 0x201206dc0db0db2) (w 0x116424d878b02a2 0x1a9c14e84190572 0x80c0f480db0d52 0x23fc01385dd013e)))))))) (q (q (q (q (q (q (q (w 0xae01586a8813f 0x1c41b6828708cd 0xa1c1b681f281b7 0x27c06ec3c91062) (w 0x1a3c3a140f1816a 0x3c607886aa8213 0x1aac0f4875d013d 0xaea078c0b501e2)) (q (w 0x60c347829d0156 0x1b62055c3eb0db6 0x27c35580ab0ece 0x1b431d80c88157) (w 0x51e01382d08193 0x27c35580c90ded 0x2d407880ab028e 0x27844be82fe813f))) (q (q (w 0x2ac04f81ff040e 0x27e05a80f1091a 0x16aa033c0670dfd 0x154420c40ab878e) (w 0x32613e80da816b 0x1aac05a827d01b9 0x2d4042867a816b 0x27c03380b5804e)) (q (w 0x147c29f824e80cf 0x91404d839f028a 0xdd41f080c70206 0x4fc457409f8a06) (w 0x84c10b844909ae 0x140c1b6809f001a 0x1d5c33488690b36 0x9140ca409f8cc6)))) (q (q (q (w 0x36e00681c9018e 0xb9c295852505a5 0x139c02140f18792 0x40c04d8145099e) (w 0x7f406d890f018e 0x21a42cd83e1013e 0x19c00f86630eae 0x166c100800c8137)) (q (w 0x1d5c081c90f013f 0x116400586fa828b 0x5141f280c70812 0x198c04d84370706) (w 0x26e00f886900ce 0x135c021837f115d 0x51629b8213042e 0x5461bd80d90329))) (q (q (w 0x11120a2c2ad0289 0x19c2cd814501b6 0xf8c26c40db82a2 0x116406d8437073e) (w 0x148c279853705ce 0x26e00f88690136 0x27842c1851b13fd 0x82c15781950a1a)) (q (w 0x7f4475800d08a2 0xdb41bf850303d2 0xfac33188310086 0x22ba06dc0670b36) (w 0x150c2288437042e 0x15741bf8195080e 0xf2402183e306da 0x14dc4ff839f1062))))) (q (q (q (q (w 0x1eb406d852309e6 0x19c00f83eb0136 0x60c37b801f0ece 0x27a04dc6ab003e) (w 0x340fe85030ba2 0x1d5c33e8091018e 0x58a04fc2c90cc6 0x7f40f384530492)) (q (w 0x3422282ad042e 0x2440e380d9018e 0xb9c3dc84590616 0x1bdc2cd809f0a46) (w 0x7c0c1809b00ce 0x1aac00f87670dfe 0x26e157831e8123 0x198c2cd89e1001a))) (q (q (w 0x44c337409f91fe 0xab410b81fd0892 0x27e013809f0a82 0x3661b6870b0eb9) (w 0x36e355824b00e2 0x516013832500fd 0x6a4142856d06a1 0x27c06d81450dba)) (q (w 0xe7a0b1c0670d56 0x14ec29a86db091e 0x58e033809102c6 0x123c18f806d0db9) (w 0x14d40a3839f07c6 0x1aac0b185cf0a76 0x1b603380910b36 0x9c2b080130b25)))) (q (q (q (w 0xfb44ee85fe8027 0x7c40ed82bf015e 0x4c29182cf099a 0xfac34781830dee) (w 0x244355809f00da 0x11241cf401380ce 0x1504036c21703fa 0x142048c3e313c2)) (q (w 0xe7c29c80c70316 0x140c0ab81e9001a 0x160c1da83bf0ed2 0x166c43487570122) (w 0x27fa04fc6630666 0xabc2068583076a 0x7f4006845113c2 0x20c41b685030f5a))) (q (q (w 0x166c1f58663013e 0x2be1df839e813f 0xe7c00681c902a1 0x166c3378583055e) (w 0x21a4057811300ce 0x19bc03a40af8026 0xf8c1df826d06da 0x2bc1cf87ad1062)) (q (w 0x4c04f84f30a6e 0x22c423407580ce 0x34475848b055e 0x198c28181e9073e) (w 0x22e3b481570b36 0x130404584f3073d 0xccc03a81d70652 0x1bdc00f801300ce)))))) (q (q (q (q (q (w 0x7a033c01f0306 0x2d435580670ece 0x273c10e40138026 0x42c081406789a2) (w 0x7c177875700ce 0x4c07183830cc6 0x191410e40678022 0x191402b407589a2)) (q (w 0x44009801f00ea 0x7c03c80670a46 0x24bc1a140578dfe 0x14ac292893f129e) (w 0x7c37b89c30242 0x7d4398406780ae 0x119414f82a1057e 0x10242c8893d013a))) (q (q (w 0x198c3ab80410122 0x270c291852b0a4a 0x19c21886230dee 0x4400f80570b42) (w 0x134a020c6ff0026 0xa7c4a0822500aa 0x7c4142874306a2 0x10400f86570dee)) (q (w 0x43400882cf00ae 0x6c41740118026 0x268c1b986e90592 0xaec0fa81ed1246) (w 0xfac4a7811f0882 0x6e0148013021a 0xac44878231049d 0x524024853f00ba)))) (q (q (q (w 0x160c22b8167036a 0xf8c1df836b0392 0x14434d85d7073e 0xa600980cf0382) (w 0x14dc27d804f073d 0xe32020c013019e 0xa41bf8383074e 0x70402883c90082)) (q (w 0x4c00d830b019e 0x11fc277401b8566 0x6c04040298356 0xe14374401b8026) (w 0x1bdc4a789231346 0x7c008801b0c46 0x284164867c8083 0x47c15d809d04ce))) (q (q (w 0x6c02084310c46 0x1bfc00f80110026 0x10605286f28037 0x6c027c4c30dfd) (w 0x33c07d401b803e 0xccc00982c90382 0x1bfc00d8011003e 0x44261801e8023)) (q (w 0x19041a340118dfe 0x268c4a7896d1132 0x7c31186f71246 0x242008c6ff0022) (w 0x154c2c8837b0eae 0x1bfa028c0130862 0x14400f80558592 0x7a008c01b0022))))) (q (q (q (q (w 0x1b6a008c011009e 0x1354110401b89ee 0x10b43348683016e 0x23dc22f84a90eda) (w 0x253434b850f0df6 0x1cd403081230792 0x9c2b080130dd2 0x2ac35088ff0b26)) (q (w 0x6c20c845909ee 0x22fc2d5401b8022 0x1e1a00fc01b0022 0x7c2ee405187f2) (w 0x7e00888ff004e 0x1b6c02bc3890ded 0x7c04184f70bd2 0x442f480130036))) (q (q (w 0xb3415485028037 0x6c2cd80270832 0x1b6a00dc01111fe 0x19a414d82b70212) (w 0x6c013801307d6 0x1a3c358401f8022 0xfac00f82b700d2 0x7e008801b0026)) (q (w 0x158409e84fb026d 0x4c00f84310ae2 0x4200fc011004e 0xcdc0a54067839e) (w 0xd943a785790a9e 0x14d41cf848508de 0x4c21680670a76 0x19e008801f078e)))) (q (q (q (w 0x171c4cd85d70e65 0xf2414385650a46 0xf1c00d80270706 0x19e00f80670022) (w 0x10c40e680290279 0x4c00f83c700ce 0x22fc33d401f8022 0xa600f8011004e)) (q (w 0x19e21180fd0295 0x14203ac5850ded 0x164403a86dd0ada 0xa4009801b07c6) (w 0x21ec2ee4051803e 0xa4013805100eb 0x18a417d40518022 0x10c415a805101aa))) (q (q (w 0x440098029091a 0x1d3c033854e8053 0x10b4242846f0af2 0x16243fe405187c2) (w 0x34061823880cf 0x122429081e505e6 0x19c24b839f0a6a 0x1efc0138669003e)) (q (w 0x1a6c028842d07c2 0x7e00980110052 0x7c08383a30019 0x4c21683e10f7e) (w 0xa434d8011004e 0x14606989ae803f 0x1434033c54307b9 0x13ec2ce800d03c6))))))) (q (q (q (q (q (w 0x121418f80510b9a 0x1a6c013801307c6 0xa4008801f0706 0x1e430a801080f3) (w 0x20e29a85d68103 0x1e40408497073e 0x7c01480110706 0xabc028800c803f)) (q (w 0xf8c242866f063e 0xa62cd80270026 0x146008801f0c2a 0x265407082fd0df5) (w 0xc7c01e83d507fa 0x9c2cd8051077a 0x7c07182ef0022 0x2c370403d8026))) (q (q (w 0x1e434782b880f3 0xa6c1cf85f703d2 0x4c1f580e3007a 0xb3424b84590036) (w 0x9c014859b00a2 0x126a01ec01f0022 0x44028803d00ae 0x15c3a586dc80af)) (q (w 0x14422c849b007a 0x280c334403d8022 0x4e009842d07c2 0x148428681df0b2d) (w 0x21ec1cf8a150912 0xa42cd801b063e 0x15e0088497004e 0x122429085970a19)))) (q (q (q (w 0x15c156839f0a6a 0xf40288383092e 0x4c014859b0036 0x4e0088027003e) (w 0x44014887b0289 0x6c00980748037 0x44013801f0052 0x1b7c40386a68023)) (q (w 0x2414a823a8027 0xee41be825504a6 0x44281839d0732 0x6e02186a68013) (w 0x7e2d086710df1 0x1ba434b81230029 0x1684031801f0a4a 0xc1c42a40158022))) (q (q (w 0x1be422d80148053 0x104436d86ff0022 0x4437c40158b72 0xe6c24f812a807b) (w 0xd6414a823b0012 0x954129841d09d2 0x80c13a8025013a 0x19c4028c52d0022)) (q (w 0x15e2d08015007a 0x14b4031c65d0019 0xf433887730f02 0x542d0805705e2) (w 0x140c1b6883080af 0x1d6379817d0406 0x174c40f817311dd 0x19043278381107e))))) (q (q (q (w 0x151429788031092 0x48c22d85630aca 0x1acc09383c9050e 0x15c38886f300ea) (w 0x15e20880150022 0x15c2918011003d 0xd341d484b0803f 0x15742b285451062)) (q (w 0x39c22d83c904ba 0x1c442918341100e 0xb1409340758022 0x7c37980750d66) (w 0x7e00a80570a46 0x11a4173852300a1 0x14600880330b5e 0x1e04031806b0df5))) (q (q (w 0x14408682f10ee6 0x4400f80330b5e 0x3f40994015802a 0x1be40ee86f6803f) (w 0x5600a80338022 0x1892028c1a7067d 0x143c01c85df05ba 0x15e2da854d067e)) (w 0x5541b6870b0f15 0x183c3418413071a 0x31c3c911ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523522113),(2,220454363217924),(4,1062969921536032812),(5,69825498677335),(8,213),(9,7822230218755170271261),(10,138550679953505),(13,810731502320533556),(14,46732264316933),(15,64986551926768805078007944),(16,636366469308185088830714593424),(18,129756600500365),(19,2072827),(20,436895896656257053),(21,7896026202251276853272),(23,5704785945),(24,3020103685),(25,16913006719),(27,2150175605558333522863369635438596),(30,84),(32,9297978736455878877229),(33,6510133273),(34,120960507379745),(36,79724055724060),(37,14228652159),(38,77524495597596),(39,16911867949),(40,240186361887875913019323285529),(42,16911867933),(43,344402477214989870081473982109091300098076),(44,53198639584143957704482860),(45,12886352031),(47,116560312934465),(48,69825498636343),(49,4786888854637882522669150445486109),(50,9335178530952086986772),(51,16980500717),(52,7896026217644439642164),(54,8043699251078608740396),(56,810731502320517172),(59,74356907723997784650727572),(61,2631788778267408174672153503613708022634520620),(62,9445732885817342918752),(63,137453047832757),(65,1139539911630045310),(66,141304223744096),(67,68725181423661),(68,21103644591358426108600951719325802500),(70,8228238736763142897692),(77,1139545959749312659),(81,382836206574133256),(83,50583239368723),(85,139101173956652),(94,26390695157765),(95,89070710726684),(96,65289263105105319632732293),(98,99515802738716),(100,6641512467008602873881),(101,8117288052494147354652),(102,99516071190556),(104,1107929493362090029),(107,99516675170332),(108,129747002957849),(109,626468993623027136973353943085),(110,90166463406105),(111,563003285439946772),(114,135246440144921),(115,572010482681241625),(116,869295345343078544),(120,4686035998008136089625),(128,74356059178275094559613072),(130,968374536876777616),(131,1126035161202729107),(132,1139456888770281517),(135,4686035998007800537113),(136,30240126820377),(139,32039854976024751716319236),(140,68723168157741),(142,5369282585),(144,4362575925),(145,8523276335),(146,995364242830393397),(147,106115020038188),(148,69827377725485),(149,120960507445400),(151,29017208250474767954706456),(152,161631833554961),(156,50583239565331),(157,26911055902),(159,13355458628),(160,46732801245203),(161,12885303341),(167,990906827725242396),(169,32644539197221355856986140),(172,64078972082294801857773621),(173,954862085438447681),(174,562997787881611289),(175,720660612707876892),(176,990879889287708700),(178,436896998315237401),(179,990879888884989980),(181,14228119617),(184,69822679605275),(185,69822679621663),(186,119990241415693147178156036),(188,14228324417),(191,247719421995532297),(192,824242848810901533),(195,9297969729255483219976),(198,1153050710578806880),(203,140753259970623),(204,15944596488209),(205,828761848245592092),(210,30240126697477),(213,122610244370528),(217,29016581061176261829951504),(219,9445602261630898765852),(220,311990209524241791716048486425),(221,35738289102901),(223,95668317397020),(224,106113677860892),(225,88520954478620),(227,106113677393948),(229,9445872476504667373621),(232,10133643284),(236,833265447939612697),(245,572025877857476637),(247,562996686222671917),(251,9298136378389715222614),(252,9445858996502446194784),(253,101167217672338),(254,11074297900),(257,12148056108),(258,11074052140),(260,2875719),(266,25993897523213369436422148),(269,12215214247),(279,12215287927),(281,129204361715756),(282,9224444023324233981996),(283,95668988559405),(287,52230493741087),(288,2576158202832879230024796780855320),(291,94019318292524),(293,139101174423733),(294,1058442680462311468),(296,216056316706820),(297,1062942981554798636),(298,1062946280089681964),(302,7248412719),(303,1630295),(305,35737819324452),(308,12282405017),(309,4362584117),(312,138551350501421),(313,98964435640381),(314,738659064875753492),(321,139104194748586),(329,29140078272537),(330,106114751782956),(331,106114751537196),(332,572025879333830701),(347,12953493657),(350,7121262951700332183580),(353,1153060609606656096),(356,8389042205),(362,34088551759894),(366,7315496968),(367,3542067629115777974296),(368,68723839262749),(370,101167352012950),(371,69827377856604),(380,29016544167688114276597769),(388,101167217917996),(392,866596415396039959632423862327),(393,725126272807804936),(394,168799661850169006064179410719928209260548),(395,68725584339012),(399,139104731414706),(400,1135006066506440733),(404,141300197212256),(405,2555875783254224286026481711316996),(406,1107976774308364336),(407,105561505325085),(408,1053964922042433632),(409,106115691372670),(410,106115691053182),(412,572010485164466207),(413,105015642677374),(414,25389656059906631154204676),(415,25994266512139688893186064),(418,68725651120157),(420,68725181481013),(423,9445858987704877244542),(426,77682560577619534917451926),(427,77682560577619534917410966),(430,50583239335941),(433,9334921797192467611774),(435,9445602264932789518364),(451,68726658179157),(455,4698177541),(459,222658218901580),(464,8389402669),(470,106115288703000),(472,436896447418712094),(473,9445732883614561075296),(474,16846250110),(476,14228693133),(477,140754468946125),(480,828762390618603548),(481,121504558489687),(483,141304224292990),(485,14462819379666749939728),(487,970583378548190218615301210116),(489,7121258448105537011756),(492,12148170917),(494,16980484206),(495,217711691915340),(502,3557138470),(509,136189121980472898792045215748),(511,16980123744),(514,121509726691477),(523,684615869347307573),(524,16980344876),(526,12349513876),(527,609133300449902632736692101217),(528,46733271146515),(530,9445859000894519894111),(531,423386199433338905),(535,119311441272928),(537,119311374647393),(540,311313),(545,69827377340445),(546,15906586668),(547,9076793500193768792262),(549,2555875797460984319976031582928912),(550,135254897287346),(551,68726859104301),(554,16845996158),(557,69825498669141),(569,563017029335490605),(573,35666890761348763844231199),(576,139103053766752),(577,121510732496924),(580,16040943742),(584,139103926198368),(585,121509792972828),(586,139103052759068),(590,139103053651996),(592,122606217838688),(594,1153052361390276734),(597,4353868501142951616581),(602,30240126738437),(603,2576168112699463608074164217462788),(605,53332488200217),(606,884753),(608,140753260494974),(609,8389042221),(610,9445859000900962992254),(611,122609976205408),(612,9445859000902036996222),(613,9224480053219892379774),(622,38085775386720951865671704),(626,8389263405),(628,99516742271020),(629,16624427273292064999211012),(631,9445732885817342558304),(632,9445732885816805687392),(634,68726725288027),(636,222108463161378),(640,1139539363417915420),(645,74357756449884256280567958),(649,68725584339004),(650,139103053766684),(654,15905595437),(664,1153050708364214368),(667,15906725932),(670,869294244757708932),(671,106114751643692),(675,7181443119),(677,14610388818211639771166),(678,139103926198300),(683,139103992840261),(684,17181941995),(695,32039928803544990019239940),(696,141304224292960),(701,68725181620284),(711,105561505374237),(714,436895896656183325),(721,1157564205407698952),(722,810731501515186228),(723,69826908086334),(724,6714903102896732340248),(725,17181941804),(726,76169410870062912071499861),(728,14227611673),(733,963886881375977558),(747,1062978717964746878),(752,53330676514845),(753,216057726263300),(755,4021795556776439070724),(761,1153060609605763100),(763,139103993102500),(769,213857293451268),(770,213862125879372),(771,107764287250541),(772,99514191814725),(773,53330676391965),(774,218255339962372),(775,217706389553168),(776,220459195646028),(777,224852409729028),(778,16980345050),(781,218260172464162),(782,3187039),(783,29140078272532),(784,3219773),(786,4575283480919508877356),(788,12148039828),(798,3350817),(799,563009333559468092),(800,216061149134924),(804,99517748903980),(807,3252551),(815,1765480877145907216),(816,139101375733804),(819,1139507473754980396),(821,1135023667216056444),(824,563017030879158357),(825,139094663725084),(826,6051095056713393610777),(827,117659959255191),(832,4612122914324849590327),(833,387348603703902224),(837,30239589949448),(838,9076626847212990832787),(839,1139456889307177005),(840,562996687028019253),(843,572010482681421855),(845,2023550),(846,954868686333665334),(850,9298154425228381814848),(858,954862078995406869),(860,9224444023324234137767),(867,14831853600),(920,3911115109376611991556),(924,2029317504987400634372),(931,224853215133712),(941,12148056210),(942,3020193817),(947,3557138457),(953,106115020038291),(955,436895897662758932),(957,101167217918105),(958,47834460618772),(960,12349513891),(963,4362584124),(965,30240126828564),(967,9298023787845046935576),(969,3221520409),(971,14831853662),(981,53327991832593),(990,38387305919409498479771664),(994,68725181423645),(998,4648863263041232551952),(999,38387379706383042659860510),(1002,6510133256),(1004,1107976773167513648),(1005,1677901844),(1008,4501537032622934777875),(1014,382835108740366361),(1015,15838257189),(1020,2147688468),(1021,6051095066059242709012),(1025,217710416576588),(1026,6510313504),(1027,53332018438169),(1031,50583374045204),(1038,436895898602283033),(1043,2080579604),(1044,414377898519330836),(1048,6510116889),(1052,7382769729),(1055,6510133265),(1058,139104999932013),(1060,224307486343244),(1066,436895897126084637),(1070,7248551984),(1071,391843405828882440),(1074,74355727132377060191969288),(1078,69827377725500),(1079,67626139820100),(1080,563000536661000252),(1083,32989040255021),(1085,16980484314),(1091,1153027618216861745),(1098,11073355784),(1100,4362567712),(1109,135253218680871),(1112,119311239938145),(1113,314473646127099945392227467280),(1119,141300130111585),(1128,7382769712),(1134,1324087980482478105),(1136,11073355801),(1137,864790645264547988),(1141,2550431769),(1151,16980484140),(1156,3221512200),(1159,11074158636),(1160,30239791357987),(1165,4685972943763988004880),(1168,68727664713805),(1169,8389484604),(1170,3691372552),(1171,4698177561),(1172,436879402505281544),(1190,6510329948),(1196,12148170884),(1204,32989040255012),(1207,1135012663307706397),(1208,100617327624324),(1218,116561924366485),(1220,53332488495121),(1221,999917328065290387),(1231,218256615186450),(1236,53327991848977),(1240,1992455546986249207812),(1250,9298023804337721360437),(1261,824258248618221716),(1274,1157531219254452372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369363 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12b4031810900ad 0x173422c880509b6 0x9c1e486970246 0x1bb414e80610682) (w 0x42447f40578022 0x1bb436f829d00ae 0x143c1cf40578022 0x17342238037093a)) (q (w 0xdfc091837106de 0x6c038845b01ce 0x4e01386a70026 0x94c13b821b0659) (w 0x140c1b683b90cce 0x24c211401b8022 0x25341f484a9063e 0x6c0fe8205001a))) (q (q (w 0x6e2cc841908b2 0xfc41ea813f083d 0x45c1f6403788b2 0x143c12080bb06de) (w 0x7a41cf87ed0f16 0x4e401b836d0a06 0x173422c8515093a 0x4c14e801b0052)) (q (w 0xd0401385991162 0x54008858700ae 0x2cc3d584ea8027 0xac25a81230222) (w 0x5402b801300d2 0x9742a386248027 0x20c4413868306de 0x10441e487670086)))) (q (q (q (w 0x1bba00dc0b30f56 0x2cc22d801b00ca 0x16d400986a90db2 0x4e00a8057004e) (w 0xd6c1af801f0a7d 0xdf420286670046 0x4428183b9076e 0x6e01385c90b9a)) (q (w 0x57c00fc2470505 0xc7c21480970a0a 0x2e405d83148047 0x7a409c89690f16) (w 0x16d420c801b08b2 0x18408685870682 0x1f3c05d85e68057 0xfb4143878b041a))) (q (q (w 0xce4120812303e2 0xa42e684590272 0xd0401386db0056 0xa6086858700ae) (w 0xe414888950a05 0xec4031833f06da 0x173422c8339100a 0x18401480690246)) (q (w 0x6a014c341004e 0x1664281836d01a2 0x3e4011402b8792 0x8e2cc890f07d2) (w 0x1f6401c83ab1235 0x82c11585650ac6 0x27401183ed050e 0x20a41cf84a90966))))) (q (q (q (q (w 0x116428a849d129a 0x7a42ca81c10b9a 0x9c2cc83c90056 0xf0c2e6402388b6) (w 0xa436c80230dde 0x5402b80270026 0x23fc06486a68027 0xa628e88fe8047)) (q (w 0x142009c0150026 0x173422c88050976 0x10ec3e7402b804e 0x14d447f839f050e) (w 0x39c01585230a76 0x18400886af0246 0x10144fa86668057 0x80c3308025076e))) (q (q (w 0x9c2e685c90022 0xfdc08a85a2806f 0x11642e4880501b2 0xa401b80270b9a) (w 0xa61a0802b0d56 0x372015c8ff006d 0xde2cc81070eb6 0x5941e081d901b9)) (q (w 0x1bb435480370dde 0x4415980270052 0xadc00a80130056 0xce43e740138026) (w 0x11640a181230876 0x17242e5852310f6 0x5401388bf0b56 0x44009869d0026)))) (q (q (q (w 0x178c13282d68027 0x83c140863711a2 0x20fc01a833f035a 0x14c0d640158faa) (w 0x19b4327863d0a96 0x6e2014c0150702 0xec0218929124a 0x5bc014402b8792)) (q (w 0xde1e4880509b6 0x13401f81350d55 0x59c21980730cee 0x62c208805902c2) (w 0x2740598805006e 0x1f140f7838701be 0xd0401e8469024a 0x4436d829d045e))) (q (q (w 0x82425f40378026 0xa400a83950702 0xdc37f40158056 0x14042e540298dd2) (w 0x9c1dd80270ab2 0x234421284da806f 0x9c34d82870792 0xf1c01b846b0156)) (q (w 0x4c01480110dbe 0x10e1838876807f 0x10c01bc3c7006d 0x4c01480ab007e) (w 0x72c42a8036807f 0xf1c01f86ed0db2 0xa600980110052 0xde234886f0ce1)))))) (q (q (q (q (q (w 0xd4c1bc84c1073d 0x954004800d06b6 0x442918607004a 0xdbc30840098406) (w 0x13d401b830f0ca6 0x18a415580090c7e 0xe1c04e841d0c92 0x80c159834104ea)) (q (w 0x644d4832a8013 0x217c0758929124a 0x1acc015803b1062 0x162c1a08009024e) (w 0x3340fd4019807a 0x1acc015c2f10ee6 0x1a6c00c83a101ca 0x1bcc1d080088033))) (q (q (w 0x4c00880190dda 0xeb420e40098052 0x80c13a809d015a 0x49c40386b28033) (w 0x14b431f40198032 0x12ac07982d4806f 0x18ac424856f04ca 0x1ce429785270c1e)) (q (w 0x159430682510c26 0x7448880a711a2 0xf2440281910342 0x11ac00c8807050e) (w 0x24374858b007a 0x14742e440098052 0x2401380ab078e 0x97c00a40098026)))) (q (q (q (w 0x6602f86f6802b 0x1fbc3bb401d8022 0x76004801c8053 0x262423d844b1071) (w 0xa6c37f8469070e 0x162c0bc80cd0c92 0x4400e86f90026 0xfe37480090dee)) (q (w 0x1be413886810dfd 0xfc00486f70022 0x1bcc18180368087 0x1be437b803f0086) (w 0x1bfa01bc0110012 0x2401b86f705c2 0x1bac18285e0807f 0x2401b803f0de6))) (q (q (w 0x13a4003807a806f 0xedc202837d04a6 0x80c3308419004a 0x5201fc01111fe) (w 0x201426d85d702de 0x148c42284590a9a 0xfc0a183c90aca 0x2400e8037004e)) (q (w 0x8da00ac58b0026 0x12a414184cb04de 0x127428a84db073e 0x21742a1884508b2) (w 0x33431488390792 0x54017828b0d56 0x1a6c01f80270df2 0x240098037003a))))) (q (q (q (q (w 0x1bda009c6e90022 0x24009803f0c16 0x169a004c037003a 0xf9c18f40138cbe) (w 0x151418840158b32 0xde2d286dc803b 0x10e29285450abd 0xe0418885550239)) (q (w 0x200c308864f0d12 0x24842e089230a26 0xf3c30640518b42 0x249c08e8371079a) (w 0x1944310864f0702 0xec0518051061e 0x2c41fd81b280a3 0x109c42f811b0972))) (q (q (w 0x8bc091805101d6 0x1b7c01d80a30682 0x14636c86a70022 0xc414c84610111) (w 0x11cc34582870252 0x24353803b00a2 0x4436f85a10db2 0xdc41c740518dca)) (q (w 0xa8c152800480a7 0xb6415284b680af 0x197c1e5874702ee 0x14c2aa83910072) (w 0x193c34283810622 0x144c40186411092 0x248409185c11246 0xe5400e40618b42)))) (q (q (q (w 0x5d400187e10c36 0x193c30e838100a6 0x18418786510c9a 0x156c11540038b42) (w 0xd43be8393002e 0x197c16b401786e2 0x76151820d0872 0x7430984f90fc1)) (q (w 0x19041cb8849002e 0x24842e089230a26 0x4c30840358b42 0xdc400b8317097a) (w 0x197a009c5a11242 0x186c16c8525097a 0x15c002857501da 0x194c310801d0026))) (q (q (w 0xf5c01a830f0ca2 0x1b7c1a085a10006 0x221c16b40038022 0x16151820d1222) (w 0x12e40ba838100a5 0x13e432783cb0fc2 0x22cc1cb88030c82 0x12f414c891108c2)) (q (w 0x11cc29682870252 0x1684028810d0006 0x2436f86d90dca 0x11a001c011045e) (w 0xa4425e806f0a56 0x183c0d88039079a 0xeca009c6190c72 0x10bc26380fd0042))))))) (q (q (q (q (q (q (w 0xdc405d877c802f 0x8340f682248043 0xd4021861a806b 0xf5c2ba80210026) (w 0x48c08680170df6 0xa5c29f81690256 0x1684092805904ee 0xa740e383410022)) (q (w 0x8bc001803d0dfe 0x1c42009c6e90012 0x4d200bc6ed0232 0x5ec07080ef03ee) (w 0x8fc193817302e2 0xfb40c3817f005a 0x50435981c7050e 0x1fb43c5809d03e2))) (q (q (w 0x21c379829d03e2 0x240018013002e 0x2ec0d240038022 0x44001804a8027) (w 0x5e35c85308007 0x111422a839f0912 0xd9a010c4830926 0x1284046853f066a)) (q (w 0x53a016c1c70652 0xb427784f1025a 0xca40db82f50042 0x13ba010c009038e) (w 0xd60e38329005a 0x12241da8537002d 0x120c249839e802f 0xc02780208087)))) (q (q (q (w 0x27141a440038db6 0x1be434886f68043 0x4437c80210022 0x1a5428885328043) (w 0x4bc301856305ba 0xc6c18e80a905f2 0x4c1a8815303da 0xa3c13181bb0576)) (q (w 0x1c2414e802f0242 0x4437c80210de6 0x1bdc01080408027 0x2436d80030026) (w 0x190400e87308007 0x7602a86da8027 0xbc40cd40038006 0x4aa017c2030043))) (q (q (w 0xf6c00940218042 0xdf418b83f1001e 0xb9c303852506da 0xbc09584590926) (w 0x24840e385870022 0x44010400f8b42 0x4aa009c12908b2 0x4c0ff82070a7a)) (q (w 0x44007812908b2 0x35a007c1c7007a 0x3c01940138f02 0x12a007c0030012) (w 0x24242b740218022 0xdb4058803b04ee 0x14943fd802504aa 0xb9c43685230c0e))))) (q (q (q (q (w 0x2484101812b08b2 0x962d080110dda 0x15241cb864711b9 0x4a414c844f08c2) (w 0x16a44908025050e 0xacc1a081c7057a 0x1a7400886ed0b42 0xc0048011001e)) (q (w 0x1fec05686aa801f 0x80c2d082e70b86 0x110c01e812708ea 0x1bfc0108003001e) (w 0xaac0628648801f 0x44021812a804b 0x5e1948017038e 0x28c30683df0b7d))) (q (q (w 0xec0188459078a 0x162c09584e5000a 0x5c29686e90d56 0x4419486f9038e) (w 0x80c33a86aa800b 0xd1400886f908ea 0x1be4002801788ea 0xf6416340058022)) (q (w 0xbdc3c080d711c6 0x24001800f000a 0x17143048870805f 0x4437c84750b1e) (w 0x240078005005e 0x11d41a240058006 0x441e986f90056 0xe7c02d824c8057)))) (q (q (q (w 0x57c2418493029a 0x25640e1804d0196 0x33410180250c92 0x43426e86f6804b) (w 0x1401580250df2 0x440018009001e 0x9419786e8804b 0xc00780050056)) (q (w 0x16aa001c6ff0012 0x9c2f940058ae2 0x1304198400f8ae2 0x9c1614025898a) (w 0x1e1c18c80248057 0x9634d86dd0602 0x2400183ff0041 0x171c03384c8805f))) (q (q (w 0x21401384810356 0xce042802b073e 0xcc042818d0105 0x24001802f0d36) (w 0x1a9c08780f08007 0xc4c095400988d2 0x2409286ab0076 0xf437f801102f2)) (q (w 0xf40bc81588013 0x71c36d86ff0022 0x440bc86f70012 0x4416486de8013) (w 0x242409d862e805f 0x574053821501ea 0xd7401d87db104e 0x11d40f586a70d6a)))))) (q (q (q (q (q (w 0x1bfc167802f0022 0xf2004c0090006 0xba2017c6db082e 0x4142bf857d0a16) (w 0xb421a834f094a 0xd9c14a8297006a 0xc199859b0022 0x130402184c30652)) (q (w 0xccc36d802f0652 0x1b6a004c0030012 0x2637f80090592 0x2cc3fc86a50089) (w 0xb637c80370b62 0x19ac016878f0691 0x4400486f9006e 0x3a408089708013))) (q (q (w 0x1640658295052e 0x166c00886f9024a 0x130c0e082ef0682 0x2400186db0dfe) (w 0xb6010801d803a 0x191c017c131035d 0x5b430283970c6a 0x226449185130af6)) (q (w 0x43416782730696 0x1b74008815b051e 0xce00886f90dca 0x94431c8643005d) (w 0x9ac210816d133e 0xb7c1a881f503da 0x6437b8121051e 0x1be408682cf0066)))) (q (q (q (w 0xc0048011003a 0x158c1c582288013 0x63c3e6826504c2 0xd443c38871033e) (w 0x1b7423a8321051e 0x4437c82cf0dca 0x8a41c583f4805f 0x1f3413282610ac6)) (q (w 0x15cc0cf818f04d6 0x1bdc14782bb06a2 0x2401780b912de 0x4400e86f9005a) (w 0xb1a004c003059e 0x1bdc15382eb0026 0x24001801102f2 0x4e001800904d2))) (q (q (w 0xbac15384430611 0xec1438864803b 0xbac184801d0d66 0x1fea00ec2a70b36) (w 0x16b4436830d0406 0x19ac3558475015a 0x76008801d0df2 0x4c00880170df1)) (q (w 0x74417140178012 0x1acc1758333015a 0x7400b87110cd6 0x24153859b0022) (w 0x2413480130006 0x8142ab40098006 0x4e006839f1062 0xd5c0af8507003d))))) (q (q (q (q (w 0x25404c808f06aa 0xe7c1be831f0bee 0x166c0088007055e 0x106424e85150b56) (w 0x4c156806c800f 0x106428a849d000e 0x1b7a009c00f0d56 0x9e44d840178ece)) (q (w 0x1fb43c988eb053e 0x36a00ec1f10282 0xc400e401f8046 0x1aac1678017003e) (w 0xc0098011001e 0x67436340138012 0x2435580050832 0x5c14986da802f))) (q (q (w 0x5e437b86ab0026 0x2f419e40138022 0x1a3c0f88287057e 0x30200bc10d0dbe) (w 0x140c219837d130a 0xc17780110036 0x1c24e890f11fe 0x240e0800f0832)) (q (w 0x1732003c0030026 0xdbc29187bd0f2e 0x1f642b285490a8a 0x82c01c83c911a2) (w 0x7c414383ed0456 0x1c00b86db004e 0x166c00781c106c6 0xc00982ef0022)))) (q (q (q (w 0x142434640078012 0x814254800d1316 0x3fc00d84db05ca 0x166c1e4800b0dc2) (w 0x2ac47f800505de 0x243a002c41908b2 0xdb418f8503055e 0x2e41f983f707aa)) (q (w 0x106422c8005007a 0x187a002c59b11fe 0x1b6c37c800b8172 0x440048007000a) (w 0x26a002c0030026 0x1240af814d0132 0x12a4265833b00ba 0x2fc0df83c909b6))) (q (q (w 0x122429082350466 0x22fc22c854d0a2a 0x166c33985c90b9a 0x140018013004e) (w 0xe7a003c00911fe 0x6042408787032e 0x4042802b0b8e 0x1be401386dd00be)) (q (w 0x1652000c8ff0022 0x4437c80b90052 0x8404285aa801b 0x23fc0038001001a) (w 0x1400180130012 0x4400280188003 0x8404285ca800f 0x240138007092a)))))))) (q (q (q (q (w 0xac0124007800a 0x1b7402f816b010a 0x1c00580270022 0x4400286f90002) (w 0x3dc3ad40018012 0x372002c9db00ee 0x1e01f814311c2 0xf7411483831155)) (q (w 0x18542e68143002a 0xec00384950ce6 0xa9c2cd82690d56 0x1aaa003c24b004e) (w 0x10ca005c6f9103a 0x276c002875b020e 0x1fc1ea80070016 0x166c0048001004e))) (q (q (w 0xfca002c0110006 0xf542358005013a 0x4437c802700fe 0xc0048001000e) (w 0x246c1ee8502800b 0xfcc3ae846303d2 0xdbc33088270332 0x2e05683f506da)) (q (w 0x54226843500f9 0xac15385c710f6 0x166c355800b010a 0x9c03f83d5000e) (w 0x400880030df2 0x16ea006c0050012 0x1244407848903f2 0x2c042800d08b2)))) (q (w 0x92c37c86ab015a 0x1c013807f07aa 0x400480050022 0xbb43bd40058006) (w 0xc00082a7000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h44 h58 h64 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u20 := (R (R (R Z3983 u29 29) u84 84) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u36 := (R (R (R Z4053 u29 29) u93 93) u100 100)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u56 := (R (R (R Z4061 u29 29) u93 93) u120 120)
  have u60 := (R (R (R Z4062 u29 29) u93 93) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z907,Z2154,(R (R Z3316 u120 120) u124 124)⟩,⟨Z387,(R u56 (R u20 Z1189 20) 56),Z2358,Z3746⟩,⟨Z531,Z1514,(R u114 Z2586 114),(R (R Z4064 u29 29) u93 93)⟩,⟨(R u71 Z745 71),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R u121 Z2944 121),(R u71 Z745 71)⟩⟩,⟨⟨(R u65 Z63 65),(R u20 Z976 20),Z2218,Z3386⟩,⟨Z443,(R u57 Z1245 57),Z2377,Z3868⟩,⟨Z576,Z1562,(R Z2748 u113 113),Z576⟩,⟨Z773,Z1905,(R u57 Z3106 57),Z773⟩⟩,⟨⟨Z247,(R Z1097 u150 150),(R u37 Z2290 37),Z3498⟩,⟨Z469,Z1316,Z2411,Z3972⟩,⟨(R (R Z623 u5 5) u29 29),Z1606,Z2799,(R (R Z623 u5 5) u29 29)⟩,⟨Z796,Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190),Z796⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1146 7),Z2335,Z3613⟩,⟨Z493,Z1389,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026⟩,⟨(R Z701 u94 94),(R Z1653 u94 94),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z701 u94 94)⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),Z3240,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z911 u84 84),(R Z2166 u122 122),Z3320⟩,⟨(R Z410 u137 137),Z1196,Z2365,Z3754⟩,⟨(R Z541 u67 67),Z1518,(R u116 (R u115 Z2630 115) 116),Z4077⟩,⟨Z754,(R u36 Z1825 36),(R u60 (R u57 Z3002 57) 60),Z754⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),Z2222,Z3420⟩,⟨Z450,(R u121 Z1270 121),Z2382,Z3943⟩,⟨Z584,(R Z1574 u29 29),Z2762,Z584⟩,⟨Z777,(R u37 Z1910 37),(R u57 Z3117 57),Z777⟩⟩,⟨⟨Z287,Z1112,(R u101 Z2310 101),Z3506⟩,⟨Z476,(R Z1338 u122 122),Z2418,Z4000⟩,⟨Z632,Z1620,(R u56 Z2815 56),Z632⟩,⟨Z801,(R u56 (R u36 Z2028 36) 56),(R (R Z3206 u94 94) u122 122),Z801⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1161 71),Z2341,Z3645⟩,⟨Z500,Z1393,Z2475,(R (R Z4034 u29 29) u93 93)⟩,⟨Z705,Z1657,(R u57 Z2920 57),Z705⟩,⟨Z864,(R u121 Z2106 121),Z3259,Z864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z943 u3 3) u51 51),Z2170,Z3324⟩,⟨(R u65 Z424 65),(R u56 (R u20 Z1201 20) 56),Z2369,Z3773⟩,⟨Z548,(R Z1522 u29 29),(R u37 Z2703 37),Z4138⟩,⟨Z762,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z3015 57),Z762⟩⟩,⟨⟨(R u20 Z155 20),Z1050,Z2262,Z3430⟩,⟨Z455,(R Z1282 u93 93),Z2389,Z3952⟩,⟨Z592,Z1585,Z2773,Z592⟩,⟨Z781,(R u101 Z1932 101),(R u121 Z3142 121),Z781⟩⟩,⟨⟨Z293,(R Z1126 u94 94),(R u101 Z2317 101),Z3601⟩,⟨Z480,Z1353,Z2435,Z4009⟩,⟨Z664,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u115 Z2850 115),Z664⟩,⟨Z809,Z2052,Z3211,Z809⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1172 71),Z2345,Z3663⟩,⟨(R Z514 u3 3),Z1432,Z2485,Z4043⟩,⟨(R u7 Z716 7),(R u36 Z1727 36),(R u57 Z2925 57),(R u7 Z716 7)⟩,⟨(R u20 Z875 20),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3263,(R u20 Z875 20)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u115 Z961 115),Z2198,Z3375⟩,⟨(R u65 Z431 65),(R (R Z1233 u84 84) u120 120),Z2373,Z3823⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1553,(R u101 Z2736 101),Z4146⟩,⟨Z769,(R u101 Z1891 101),(R u121 (R u115 Z3039 115) 121),Z769⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z1073 u69 69) u93 93),(R (R Z2275 u100 100) u124 124),Z3471⟩,⟨Z459,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2401,Z3963⟩,⟨Z596,Z1597,Z2788,Z596⟩,⟨Z790,(R u101 Z1938 101),Z3167,Z790⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1135 7),Z2329,Z3608⟩,⟨Z484,(R (R Z1364 u28 28) u155 155),Z2450,Z4017⟩,⟨Z685,Z1649,(R u56 Z2869 56),Z685⟩,⟨(R u1 Z825 1),(R u57 Z2070 57),(R (R Z3233 u64 64) u191 191),(R u1 Z825 1)⟩⟩,⟨⟨(R u71 Z367 71),(R u20 Z1183 20),Z2351,Z3670⟩,⟨Z523,(R (R Z1446 u84 84) u124 124),(R (R (R Z2511 u33 33) u50 50) u51 51),(R (R Z4056 u29 29) u93 93)⟩,⟨(R u7 Z725 7),(R u114 Z1757 114),(R u121 Z2937 121),(R u7 Z725 7)⟩,⟨(R Z889 u50 50),Z2144,Z3306,(R Z889 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u114 Z908 114),Z2158,Z3317⟩,⟨(R u1 Z389 1),(R u56 Z1191 56),Z2359,Z3750⟩,⟨Z535,Z1515,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4070⟩,⟨(R u71 Z746 71),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R u71 Z746 71)⟩⟩,⟨⟨(R u65 Z65 65),(R u20 Z982 20),Z2219,Z3388⟩,⟨Z444,(R u57 Z1250 57),Z2378,Z3939⟩,⟨Z579,Z1563,Z2753,Z579⟩,⟨Z774,(R u37 Z1906 37),(R u57 Z3110 57),Z774⟩⟩,⟨⟨Z264,(R Z1098 u150 150),(R Z2299 u173 173),Z3500⟩,⟨Z470,Z1328,Z2412,Z3973⟩,⟨(R (R Z625 u5 5) u29 29),Z1608,Z2806,(R (R Z625 u5 5) u29 29)⟩,⟨Z797,(R u36 Z2022 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z797⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1148 7),Z2336,Z3632⟩,⟨Z496,Z1390,Z2464,Z4027⟩,⟨(R Z702 u94 94),(R Z1654 u94 94),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z702 u94 94)⟩,⟨(R u65 Z851 65),(R u121 Z2096 121),Z3241,(R u65 Z851 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z917,(R Z2167 u122 122),Z3321⟩,⟨(R u65 Z415 65),(R u56 Z1197 56),Z2366,Z3756⟩,⟨(R Z545 u67 67),Z1519,(R u115 Z2639 115),Z4078⟩,⟨Z758,(R u36 Z1831 36),(R u60 (R u57 Z3003 57) 60),Z758⟩⟩,⟨⟨Z87,(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),Z2250,Z3424⟩,⟨Z452,(R u121 Z1271 121),Z2383,(R (R Z3944 u29 29) u93 93)⟩,⟨Z586,(R Z1577 u29 29),(R u56 Z2767 56),Z586⟩,⟨Z778,(R u37 Z1911 37),(R u121 Z3132 121),Z778⟩⟩,⟨⟨Z288,Z1121,(R u101 Z2311 101),Z3521⟩,⟨Z477,(R (R Z1339 u94 94) u122 122),Z2420,(R (R Z4001 u29 29) u93 93)⟩,⟨(R (R Z646 u69 69) u93 93),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2832 u39 39) u51 51),(R (R Z646 u69 69) u93 93)⟩,⟨Z802,(R u36 Z2029 36),(R (R Z3207 u94 94) u122 122),Z802⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1163 71),Z2342,Z3647⟩,⟨Z503,Z1421,Z2482,Z4035⟩,⟨(R u7 Z710 7),(R Z1658 u94 94),(R u57 Z2921 57),(R u7 Z710 7)⟩,⟨(R u20 Z865 20),Z2117,Z3260,(R u20 Z865 20)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z954,(R (R Z2191 u44 44) u171 171),Z3327⟩,⟨(R u65 Z427 65),(R u56 Z1202 56),Z2370,Z3774⟩,⟨Z551,(R Z1523 u29 29),(R u37 Z2712 37),Z4139⟩,⟨Z764,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 (R u115 Z3036 115) 121),Z764⟩⟩,⟨⟨(R u36 Z156 36),Z1053,(R (R Z2270 u100 100) u124 124),Z3446⟩,⟨Z456,Z1288,Z2392,Z3958⟩,⟨Z593,Z1586,(R Z2778 u50 50),Z593⟩,⟨Z782,(R u101 Z1933 101),(R u121 Z3143 121),Z782⟩⟩,⟨⟨(R u7 Z305 7),(R Z1127 u94 94),(R u101 Z2320 101),Z3602⟩,⟨Z481,Z1358,Z2437,Z4010⟩,⟨Z668,Z1637,(R (R Z2856 u103 103) u120 120),Z668⟩,⟨Z811,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3226,Z811⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z1174 71),Z2346,Z3665⟩,⟨(R Z515 u3 3),(R (R Z1442 u84 84) u124 124),Z2486,Z4048⟩,⟨(R u7 Z720 7),(R (R Z1737 u33 33) u50 50),(R u57 Z2928 57),(R u7 Z720 7)⟩,⟨(R u20 Z876 20),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3293,(R u20 Z876 20)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z964 u67 67) u84 84),Z2201,Z3382⟩,⟨Z436,Z1235,Z2374,Z3824⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1558,(R u101 Z2740 101),Z4151⟩,⟨Z770,(R u101 Z1892 101),(R u121 (R u115 Z3040 115) 121),Z770⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R (R Z1075 u69 69) u93 93),Z2276,Z3472⟩,⟨Z460,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2404 u39 39),(R (R Z3964 u29 29) u93 93)⟩,⟨Z597,Z1598,(R u114 Z2796 114),Z597⟩,⟨Z791,(R u101 Z1939 101),Z3168,Z791⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1137 7),Z2330,Z3609⟩,⟨Z485,(R (R Z1365 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4018 u29 29) u93 93)⟩,⟨Z693,Z1650,(R u56 Z2875 56),Z693⟩,⟨(R u1 Z827 1),(R u57 Z2074 57),(R (R Z3234 u64 64) u191 191),(R u1 Z827 1)⟩⟩,⟨⟨(R u71 Z368 71),Z1184,Z2353,Z3742⟩,⟨Z525,Z1511,(R u116 (R u114 Z2579 114) 116),(R (R Z4057 u29 29) u93 93)⟩,⟨(R Z728 u143 143),(R u114 Z1758 114),(R u121 Z2938 121),(R Z728 u143 143)⟩,⟨Z895,Z2148,(R (R Z3311 u120 120) u124 124),Z895⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u114 Z909 114),Z2161,Z3318⟩,⟨(R u1 Z396 1),(R u20 Z1193 20),Z2361,Z3752⟩,⟨Z538,Z1516,(R u116 (R u115 Z2626 115) 116),Z4071⟩,⟨(R u71 Z749 71),(R u36 Z1819 36),Z2999,(R u71 Z749 71)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),Z2220,Z3390⟩,⟨Z446,(R u57 Z1251 57),Z2380,Z3941⟩,⟨Z580,Z1571,(R u56 Z2755 56),Z580⟩,⟨Z775,(R u37 Z1907 37),(R u57 Z3111 57),Z775⟩⟩,⟨⟨(R Z269 u5 5),(R Z1099 u150 150),(R u101 Z2304 101),Z3501⟩,⟨Z472,(R (R Z1336 u94 94) u122 122),Z2414,Z3978⟩,⟨Z626,Z1609,(R u56 Z2808 56),Z626⟩,⟨Z798,(R u56 (R u36 Z2023 36) 56),(R (R (R Z3184 u58 58) u64 64) u190 190),Z798⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1149 7),Z2339,Z3633⟩,⟨Z497,Z1391,Z2471,Z4032⟩,⟨(R Z703 u94 94),(R Z1655 u94 94),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z703 u94 94)⟩,⟨(R u65 Z854 65),(R u121 Z2100 121),Z3253,(R u65 Z854 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u20 Z919 20),(R Z2168 u122 122),Z3322⟩,⟨(R u65 Z418 65),(R u20 Z1199 20),Z2367,Z3757⟩,⟨Z546,Z1520,(R u115 (R Z2646 u113 113) 115),Z4132⟩,⟨Z759,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z3011 57),Z759⟩⟩,⟨⟨Z141,Z1030,Z2253,Z3425⟩,⟨Z453,(R u121 Z1276 121),Z2385,Z3945⟩,⟨Z588,(R Z1579 u29 29),(R u56 Z2768 56),Z588⟩,⟨Z779,(R u37 Z1913 37),(R u121 Z3136 121),Z779⟩⟩,⟨⟨Z290,(R Z1123 u94 94),(R u101 Z2313 101),Z3598⟩,⟨Z478,(R (R Z1340 u94 94) u122 122),Z2427,Z4002⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u115 Z2843 115),(R (R Z651 u69 69) u93 93)⟩,⟨Z803,(R u56 (R u36 Z2030 36) 56),(R (R Z3209 u94 94) u122 122),Z803⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1167 71),Z2343,Z3651⟩,⟨Z509,Z1423,Z2483,Z4041⟩,⟨(R u7 Z713 7),Z1712,(R u57 Z2922 57),(R u7 Z713 7)⟩,⟨(R u20 Z866 20),Z2124,Z3261,(R u20 Z866 20)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u115 Z956 115),(R (R Z2193 u44 44) u171 171),Z3328⟩,⟨(R u65 Z428 65),Z1210,Z2371,Z3810⟩,⟨Z557,(R Z1524 u29 29),(R u37 Z2716 37),Z4140⟩,⟨Z765,(R u37 Z1885 37),(R u121 Z3037 121),Z765⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1056,(R (R Z2273 u100 100) u124 124),Z3469⟩,⟨Z457,Z1293,Z2394,Z3961⟩,⟨Z594,Z1588,(R u114 Z2784 114),Z594⟩,⟨Z785,(R u101 Z1935 101),Z3158,Z785⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1128 u94 94),(R u101 Z2322 101),Z3603⟩,⟨Z482,(R (R Z1362 u28 28) u155 155),Z2439,Z4015⟩,⟨Z671,Z1639,(R u56 Z2862 56),Z671⟩,⟨(R u1 Z814 1),Z2064,Z3231,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 Z364 71),Z1177,Z2348,Z3666⟩,⟨(R Z519 u3 3),(R (R Z1444 u84 84) u124 124),Z2487,Z4049⟩,⟨(R u7 Z722 7),(R u114 Z1755 114),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u7 Z722 7)⟩,⟨(R u20 Z878 20),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3294,(R u20 Z878 20)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u20 Z971 20),Z2205,Z3384⟩,⟨Z440,(R u57 Z1239 57),Z2375,Z3854⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1559,(R u101 Z2742 101),Z4152⟩,⟨Z771,(R u101 Z1901 101),(R u121 Z3041 121),Z771⟩⟩,⟨⟨Z178,Z1076,(R u37 Z2278 37),Z3475⟩,⟨Z462,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2406 u39 39),Z3965⟩,⟨Z598,(R Z1603 u93 93),(R u114 Z2797 114),Z598⟩,⟨Z794,(R u101 Z1940 101),Z3178,Z794⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1139 7),Z2332,Z3610⟩,⟨Z486,(R (R Z1366 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4019⟩,⟨Z696,Z1651,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z696⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),(R (R Z3235 u64 64) u191 191),(R u65 Z840 65)⟩⟩,⟨⟨(R u71 Z369 71),(R u56 Z1186 56),Z2354,Z3743⟩,⟨Z526,Z1512,(R u116 (R u114 Z2580 114) 116),(R (R Z4058 u29 29) u93 93)⟩,⟨(R u71 Z739 71),(R (R Z1760 u97 97) u100 100),(R u121 Z2940 121),(R u71 Z739 71)⟩,⟨(R u114 Z897 114),Z2150,(R (R Z3312 u120 120) u124 124),(R u114 Z897 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u114 Z910 114),(R Z2164 u122 122),Z3319⟩,⟨(R u1 Z401 1),(R u56 (R u20 Z1195 20) 56),Z2362,Z3753⟩,⟨(R Z540 u67 67),Z1517,(R u116 (R u115 Z2627 115) 116),Z4072⟩,⟨(R u71 Z751 71),(R u36 Z1822 36),(R u60 (R u57 Z3000 57) 60),(R u71 Z751 71)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148),Z2221,Z3412⟩,⟨Z447,(R u121 Z1265 121),Z2381,Z3942⟩,⟨Z582,Z1572,(R u56 Z2757 56),Z582⟩,⟨Z776,(R u37 Z1908 37),(R u57 Z3116 57),Z776⟩⟩,⟨⟨(R Z272 u5 5),Z1108,(R u101 Z2307 101),Z3505⟩,⟨Z473,(R (R Z1337 u94 94) u122 122),Z2415,Z3979⟩,⟨Z629,Z1614,(R u56 Z2810 56),Z629⟩,⟨Z800,(R u56 Z2025 56),(R Z3205 u122 122),Z800⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1158 71),Z2340,Z3644⟩,⟨Z499,Z1392,Z2473,Z4033⟩,⟨(R Z704 u94 94),(R Z1656 u94 94),(R u57 Z2919 57),(R Z704 u94 94)⟩,⟨(R Z859 u113 113),(R u121 Z2102 121),Z3258,(R Z859 u113 113)⟩⟩⟩,⟨⟨⟨Z35,(R u20 Z922 20),(R Z2169 u122 122),Z3323⟩,⟨(R u65 Z422 65),(R u56 (R u20 Z1200 20) 56),Z2368,Z3769⟩,⟨Z547,(R Z1521 u29 29),Z2700,Z4133⟩,⟨Z761,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z3012 57),Z761⟩⟩,⟨⟨Z152,(R (R Z1049 u5 5) u29 29),Z2256,Z3427⟩,⟨Z454,(R u121 Z1277 121),Z2388,Z3951⟩,⟨Z591,Z1584,(R u56 Z2769 56),Z591⟩,⟨Z780,(R u37 Z1915 37),(R u121 Z3137 121),Z780⟩⟩,⟨⟨Z291,(R Z1124 u94 94),(R u101 Z2316 101),Z3599⟩,⟨Z479,Z1341,(R Z2432 u103 103),Z4008⟩,⟨Z652,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2847,Z652⟩,⟨Z804,(R u56 Z2031 56),(R (R Z3210 u94 94) u122 122),Z804⟩⟩,⟨⟨(R Z360 u136 136),(R u71 Z1169 71),Z2344,Z3661⟩,⟨Z512,Z1426,Z2484,Z4042⟩,⟨(R u7 Z714 7),(R u36 Z1723 36),(R u57 Z2924 57),(R u7 Z714 7)⟩,⟨Z869,Z2135,Z3262,Z869⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u115 Z958 115),(R (R Z2194 u44 44) u171 171),Z3372⟩,⟨(R u65 Z430 65),Z1222,Z2372,Z3821⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1525 u29 29),(R u101 Z2729 101),Z4145⟩,⟨Z768,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3038 121),Z768⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z1070 u69 69) u93 93),(R (R Z2274 u100 100) u124 124),Z3470⟩,⟨Z458,Z1305,Z2398,Z3962⟩,⟨Z595,Z1589,(R u114 Z2786 114),Z595⟩,⟨Z787,(R u101 Z1936 101),Z3166,Z787⟩⟩,⟨⟨(R u71 Z320 71),Z1129,Z2325,Z3604⟩,⟨Z483,(R (R Z1363 u28 28) u155 155),Z2444,Z4016⟩,⟨(R Z675 u142 142),Z1642,(R u56 Z2863 56),(R Z675 u142 142)⟩,⟨(R u1 Z823 1),(R u57 Z2067 57),(R (R Z3232 u64 64) u191 191),(R u1 Z823 1)⟩⟩,⟨⟨(R u71 Z365 71),Z1182,Z2349,Z3668⟩,⟨Z522,(R (R Z1445 u84 84) u124 124),(R u57 Z2506 57),(R (R Z4050 u29 29) u93 93)⟩,⟨(R u7 Z723 7),Z1756,(R u121 Z2935 121),(R u7 Z723 7)⟩,⟨Z881,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3300,Z881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u20 Z973 20),Z2217,Z3385⟩,⟨Z441,(R u57 Z1244 57),Z2376,Z3866⟩,⟨Z575,Z1560,(R u101 Z2746 101),Z4167⟩,⟨Z772,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3105,Z772⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z1094,(R u37 Z2281 37),Z3488⟩,⟨Z467,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u39 39),Z3971⟩,⟨Z599,(R Z1605 u93 93),(R u114 Z2798 114),Z599⟩,⟨Z795,(R u101 Z1941 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z795⟩⟩,⟨⟨Z334,(R u7 Z1143 7),Z2333,Z3611⟩,⟨Z490,Z1388,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4025⟩,⟨(R Z699 u94 94),Z1652,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z699 u94 94)⟩,⟨(R u65 Z843 65),(R u57 Z2080 57),(R (R Z3236 u64 64) u191 191),(R u65 Z843 65)⟩⟩,⟨⟨Z386,(R u20 Z1187 20),Z2356,Z3745⟩,⟨Z529,Z1513,(R u116 (R u114 Z2583 114) 116),(R (R Z4063 u29 29) u93 93)⟩,⟨(R u71 Z742 71),Z1765,(R u121 Z2941 121),(R u71 Z742 71)⟩,⟨(R u114 Z899 114),Z2152,(R (R Z3315 u120 120) u124 124),(R u114 Z899 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
