import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2480544 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362869846) (lf 155653) (lf 155653)) (lf 8486322024707295297670) (lf 15906480325) (lf 16443416757)) (node (lf 1433735) (lf 11879702697) (lf 48934106603545) (lf 3375401)) (node (lf 7895918115861830975622) (lf 106115288703145) (lf 1013431976714764448) (lf 3187075)) (node (lf 106113677910169) (lf 106115691323553) (lf 16040943787) (lf 94569274638376))) (node (node (node (lf 2483200005) (lf 14228774996) (lf 2483200005) (lf 2483200005)) (lf 1400875) (lf 123709085556881) (lf 2056315)) (node (lf 1812111379) (lf 3557187603) (lf 6241869907) (lf 3506487)) (node (lf 7969822186296669536392) (lf 9224227824150620029098) (lf 57731139264549) (lf 12483354682)) (node (lf 11208532131) (lf 1859779) (lf 17114718443) (lf 102266124582956))) (node (node (node (lf 1368199) (lf 125358687682646) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 14430134419) (lf 1148555360443678942)) (node (lf 117108257235091) (lf 1387137825643986964) (lf 121510733455517) (lf 3391829)) (node (lf 88521223348365) (lf 106115557138605) (lf 108203214782563847118569510) (lf 10470227992)) (node (lf 125905424130211) (lf 14027382981) (lf 130857723298000) (lf 13893009460))) (node (node (lf 95117487743109) (lf 11879702695) (lf 9003002018649834291348) (lf 3227913)) (node (lf 1237015) (lf 11437512780695877238806) (lf 123710025162911) (lf 3391845)) (node (lf 10805829787) (lf 140200686117039) (lf 128108608659625) (lf 11275567144)) (node (lf 1368103) (lf 1679555) (lf 2007267) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 2080960) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 15906480269) (lf 974903)) (node (lf 2214731785) (lf 106114751766673) (lf 123709622509781) (lf 3440941)) (node (lf 48929945346069) (lf 864792845495992488) (lf 1859683) (lf 3416479)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 7315742765) (lf 12886278184))) (node (node (node (lf 10000375941) (lf 1835215) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 1712273) (lf 17114816699)) (node (lf 10403111059) (lf 12550840499) (lf 14832853203) (lf 3440955)) (node (lf 1270064574955216914) (lf 9224227823600260169882) (lf 13134568224772871192612) (lf 1695879)) (node (lf 11476983971) (lf 13758931077) (lf 17114718383) (lf 13892943916))) (node (node (node (lf 22541666230281) (lf 15436873830) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125925) (lf 12544200349672429731908) (lf 1148553160883421374)) (node (lf 86321931657349) (lf 101716973625493) (lf 121510330736797) (lf 3359063)) (node (lf 121508719730829) (lf 851282596235411612) (lf 9076870068535266394278) (lf 100065759117336)) (node (lf 95119098552453) (lf 14027366537) (lf 129757943038128) (lf 125356405981236))) (node (node (lf 95118293049477) (lf 12819226795) (lf 103367511432038939215151174) (lf 3244303)) (node (lf 47830836387863) (lf 7010591510958326464662) (lf 140202699579551) (lf 3408231)) (node (lf 10671579287) (lf 140200551866551) (lf 1908965) (lf 12483526714)) (node (lf 56628540203047) (lf 1925327) (lf 2023651) (lf 12482895930)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 909391) (lf 17114783975)) (node (lf 14026940557) (lf 12953460905) (lf 123709622509721) (lf 3424565)) (node (lf 10330573015638421438472) (lf 1531963) (lf 15504023779) (lf 3383707)) (node (lf 123708011454621) (lf 869299194036617376) (lf 15906726061) (lf 116559507521576))) (node (node (node (lf 13221666949) (lf 2080847) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430763) (lf 6107603027) (lf 1007677)) (node (lf 29138736029715) (lf 12282388643) (lf 16846151899) (lf 3211591)) (node (lf 120409073868947) (lf 4094124077) (lf 8707908163813707907236) (lf 14362402902)) (node (lf 29140078370853) (lf 125908377247941) (lf 140203773452463) (lf 125355869110316))) (node (node (node (lf 11342520453) (lf 17047535718) (lf 11342520453) (lf 11342520453)) (lf 8707709976289488486540) (lf 119311307530437) (lf 3293443)) (node (lf 117110136316053) (lf 9002857885867424759956) (lf 995415378645057692) (lf 3178841)) (node (lf 8117414157133615939724) (lf 1432179320012783646) (lf 9076870067985174806694) (lf 10201194520)) (node (lf 125905424130181) (lf 1044953874094915720) (lf 1007715) (lf 12886392886))) (node (node (lf 647185) (lf 16040583343) (lf 9076798002144061571270) (lf 3277079)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 123710025212121) (lf 3309935)) (node (lf 14966579351) (lf 140200551833759) (lf 1925227) (lf 1278031)) (node (lf 100617059377319) (lf 1679437) (lf 2056403) (lf 15033909306)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 1958095) (lf 16577781943)) (node (lf 11879587985) (lf 1466419) (lf 14564368537) (lf 3359031)) (node (lf 119309428007061) (lf 138001528610971) (lf 15504007331) (lf 11275395112)) (node (lf 123708011454609) (lf 811075) (lf 1067481769849749676) (lf 126455112319016))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (lf 59926672416811) (lf 14430150867) (lf 140204578693311)) (node (lf 46732801155093) (lf 6863008549520194945170) (lf 6241869909) (lf 3244363)) (node (lf 88521223397517) (lf 106115557187741) (lf 57731273252903) (lf 15301927012)) (node (lf 55528894341157) (lf 12027664488512300269574) (lf 16040960177) (lf 102266661453876))) (node (node (lf 11342651529) (lf 4228259887) (lf 8117540287063797563540) (lf 3482023)) (node (lf 117110136283269) (lf 1499191) (lf 123710025195735) (lf 3277151)) (node (lf 2080595991) (lf 140200686117051) (lf 7047274537) (lf 15033630744)) (node (lf 125906229436549) (lf 745551) (lf 679987) (lf 116560447045686))) (node (node (lf 1187975) (lf 26941055115281) (lf 9076798002144061472918) (lf 3522841)) (node (lf 118208171532435) (lf 101717107974297) (lf 123710025113761) (lf 3391859)) (node (lf 158331889238032) (lf 106115691421873) (lf 15906726115) (lf 1835164)) (node (lf 127005875364007) (lf 14832771277) (lf 1728691) (lf 1597632))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1835200) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 13758931085) (lf 2023543)) (node (lf 1433759) (lf 12953460911) (lf 5973401625) (lf 3408169)) (node (lf 7896026202252887867526) (lf 106115288703129) (lf 1013431976714698912) (lf 3219847)) (node (lf 123705863954585) (lf 106115557171377) (lf 9224444023324234498218) (lf 98967321215016))) (node (node (node (lf 10000343173) (lf 14362001487) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 14027432081) (lf 1007675)) (node (lf 1812127763) (lf 3959873587) (lf 6241869851) (lf 3522871)) (node (lf 7969822190145161576584) (lf 9224227824150620029082) (lf 13134568226422340206660) (lf 1572999)) (node (lf 11476967587) (lf 1613893) (lf 16040943791) (lf 12886310956))) (node (node (node (lf 1630343) (lf 126458199326806) (lf 1630343) (lf 1630343)) (lf 97318390292621) (lf 8043744303020015894674) (lf 1148555360443678910)) (node (lf 99516339626131) (lf 11363464594523139899412) (lf 123709890928845) (lf 3424597)) (node (lf 121506840682645) (lf 106115557138589) (lf 131407143526599) (lf 92369177608216)) (node (lf 99517413499043) (lf 13356277897) (lf 130857723297968) (lf 116560312827956))) (node (node (lf 95118293082253) (lf 12819243183) (lf 1761367) (lf 3195149)) (node (lf 30238247673875) (lf 11437512784544503480342) (lf 140202833862815) (lf 3457381)) (node (lf 10805829783) (lf 140200686117023) (lf 1908967) (lf 11544002604)) (node (lf 30239724216359) (lf 1794253) (lf 2007251) (lf 17047142454)))) (node (node (node (node (lf 1597573) (lf 1597519) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 8707854109071898083468) (lf 7986798679)) (node (lf 3288473609) (lf 12953460909) (lf 14564384981) (lf 3457325)) (node (lf 48929945346057) (lf 833265998702641304) (lf 6913040483) (lf 3441021)) (node (lf 123705863938201) (lf 869299194305118384) (lf 7315693613) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 15301640271) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 15101206673) (lf 16846250171)) (node (lf 12013723795) (lf 12148170915) (lf 16846135515) (lf 3277119)) (node (lf 102815008792731) (lf 1548349) (lf 13134568226422339960868) (lf 14227767303)) (node (lf 8338730055520019054755) (lf 15369674949) (lf 140203773485287) (lf 116559775957036))) (node (node (node (lf 9739988966106397196292) (lf 2080992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130303739076749) (lf 12544200349672429731860) (lf 3195139)) (node (lf 99516339658901) (lf 134702591025301) (lf 1008927827197329612) (lf 3473751)) (node (lf 6936696433977169445004) (lf 1564735) (lf 8781695141208057757862) (lf 102264782405656)) (node (lf 125905692598437) (lf 1044953874766020804) (lf 974947) (lf 126455917625396))) (node (node (lf 112711552966797) (lf 16040452267) (lf 103367511432038939215151126) (lf 3260687)) (node (lf 47832447000599) (lf 9076653869361651925158) (lf 8265145767599913156766) (lf 3457383)) (node (lf 12819095707) (lf 140200551866543) (lf 15638241449) (lf 1573020)) (node (lf 96218610196643) (lf 1794243) (lf 2023635) (lf 13893058618)))) (node (node (node (node (lf 1597587) (lf 1835075) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 1712335) (lf 17114783959)) (node (lf 10805715081) (lf 11879653521) (lf 14564384921) (lf 3473717)) (node (lf 101715631349911) (lf 94905178124558541550665770) (lf 15772459235) (lf 10201653272)) (node (lf 106113677861009) (lf 869298094524989600) (lf 15906676941) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 2080975) (lf 13221798021) (lf 13221798021)) (lf 1053944578930204834) (lf 6107619411) (lf 892989)) (node (lf 46730922074131) (lf 12282388627) (lf 14967070875) (lf 3227975)) (node (lf 981871590655615122) (lf 4094074925) (lf 9003056068993060733092) (lf 1835015)) (node (lf 55528357437477) (lf 125908377182341) (lf 9372022478413690945710) (lf 126455380754476))) (node (node (lf 92919001391241) (lf 8707709974640019669132) (lf 121510330785989) (lf 3326211)) (node (lf 99516339626117) (lf 9002839869819446395028) (lf 1008927826794610844) (lf 3162463)) (node (lf 8117414155484147122316) (lf 106115691405495) (lf 1908841) (lf 13892780056)) (node (lf 99517413499013) (lf 1044953874766020744) (lf 1007699) (lf 13087719478))) (node (node (lf 647199) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 3375385)) (node (lf 100615985504407) (lf 9076653868811560468630) (lf 123710025212113) (lf 3342703)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 7449976939) (lf 1695900)) (node (lf 127005338443943) (lf 6241755205) (lf 2056371) (lf 125356808634426)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 15101206733) (lf 16577650871)) (node (lf 14027071633) (lf 3691421747) (lf 15101272217) (lf 3408183)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 15772442787) (lf 11543830572)) (node (lf 8264866511433774596240) (lf 1614019) (lf 1957999) (lf 17047027752))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 59926403964965) (lf 14698586323) (lf 140204310388959)) (node (lf 46732801122309) (lf 1482805) (lf 6241820749) (lf 3342667)) (node (lf 121506840682651) (lf 103916399665325) (lf 108203214782563847118798918) (lf 15436144742)) (node (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 16040927409) (lf 12886376500))) (node (node (lf 6198790635083801870468) (lf 4228243495) (lf 9003002018649834406036) (lf 3514795)) (node (lf 6641530511650192507012) (lf 11437260579116744491030) (lf 140202833862875) (lf 3318163)) (node (lf 6375596059) (lf 106115691372719) (lf 7047258153) (lf 125354526933016)) (node (lf 6641602578041397330052) (lf 876623) (lf 13651140118577370775602) (lf 117659958689846))) (node (node (lf 1302673) (lf 106114751783085) (lf 9076798001593970114710) (lf 3277083)) (node (lf 118209782145171) (lf 106115288719529) (lf 123709890961617) (lf 3539315)) (node (lf 88521357631641) (lf 106115691421857) (lf 16846266603) (lf 15302099044)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 9224480056518695862450) (lf 1572943))))) (node (node (node (node (node (lf 1106053) (lf 15302393956) (lf 1106053) (lf 1106053)) (lf 57727112241161) (lf 15906611405) (lf 974951)) (node (lf 927837191354318982) (lf 106114751766697) (lf 5973385241) (lf 3457321)) (node (lf 7896026205551422750854) (lf 101716973658265) (lf 1013431976446263456) (lf 3375485)) (node (lf 123708011454623) (lf 106115557171361) (lf 1941613) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 14362992726) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 1843409) (lf 17114816747)) (node (lf 10134659219) (lf 3691405331) (lf 6376087579) (lf 3359035)) (node (lf 7969822190145161560200) (lf 9224227824150619963546) (lf 13134568226422340206628) (lf 1597575)) (node (lf 12013838499) (lf 14295867589) (lf 17114718439) (lf 13087637548))) (node (node (node (lf 1122313) (lf 17047404630) (lf 1122313) (lf 1122313)) (lf 103915460059301) (lf 1744981) (lf 1148555360443547838)) (node (lf 117108525670547) (lf 1387141674136010772) (lf 123709890928797) (lf 3473749)) (node (lf 121506572181645) (lf 106115557073053) (lf 135805726941383) (lf 94568200896536)) (node (lf 125906229436579) (lf 14564335815) (lf 130857723101360) (lf 117659824472116))) (node (node (lf 112710479126669) (lf 16040468655) (lf 48934106587159) (lf 3162383)) (node (lf 47830433718291) (lf 101717107859607) (lf 140202699612375) (lf 3539301)) (node (lf 12819112095) (lf 105015911309487) (lf 15638257833) (lf 12080873524)) (node (lf 56628540153895) (lf 1925325) (lf 2007219) (lf 12886425658)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 647239) (lf 7986798647)) (node (lf 9731940489) (lf 11879686289) (lf 119311441764505) (lf 3375413)) (node (lf 10330573015638421454868) (lf 864792845495894168) (lf 7181492323) (lf 3473789)) (node (lf 106113677893777) (lf 869299194305118368) (lf 7315497005) (lf 11274936360))) (node (node (node (lf 13221601413) (lf 15302516836) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 1728595) (lf 16846119099)) (node (lf 12013756563) (lf 12148170899) (lf 14832853147) (lf 3350935)) (node (lf 102814874558611) (lf 33539064504365) (lf 9003074085041039229124) (lf 14228185172)) (node (lf 1351717) (lf 14295801989) (lf 131407411994799) (lf 117659287601196))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 6936768500368374268044) (lf 12544182333624451366932) (lf 3227907)) (node (lf 117108525703317) (lf 6936804533563976614036) (lf 1008927827197329564) (lf 3490135)) (node (lf 8117288054694580748428) (lf 34638576148527) (lf 9076843046387410583718) (lf 12886147096)) (node (lf 99517145063557) (lf 972891882010476680) (lf 974931) (lf 17047126068))) (node (node (lf 918828891648401540) (lf 12819226791) (lf 103367511405016791359471638) (lf 3293455)) (node (lf 47832447049751) (lf 9076653869361651925142) (lf 9371954918371161129118) (lf 3539303)) (node (lf 14966579355) (lf 140200551866527) (lf 15638241449) (lf 1278019)) (node (lf 100616656707747) (lf 1925339) (lf 2023603) (lf 116560715481146)))) (node (node (node (node (lf 1597603) (lf 1835203) (lf 1597603) (lf 1597603)) (lf 128105521160357) (lf 1695943) (lf 17114783927)) (node (lf 11879456905) (lf 12953460881) (lf 15101272277) (lf 3506485)) (node (lf 119307817394327) (lf 94905178124558541550665754) (lf 15369789603) (lf 1277959)) (node (lf 123705863905425) (lf 581699) (lf 15906676909) (lf 15033761832))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 5839151123) (lf 1711434935858593852)) (node (lf 29138736029701) (lf 12550824099) (lf 9224371956933029675162) (lf 3293511)) (node (lf 981886983952621714) (lf 106115557187765) (lf 9003074085041038983332) (lf 1835143)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 16040960233) (lf 17047060524))) (node (node (lf 10268844169) (lf 8707709976289488437388) (lf 121510330671253) (lf 3350935)) (node (lf 117108525670533) (lf 9002857884217955877012) (lf 1826911) (lf 3211615)) (node (lf 8117414157133615890572) (lf 106115691405487) (lf 7047274597) (lf 116558433779736)) (node (lf 125906229502117) (lf 1044953874766004360) (lf 1007667) (lf 12214460470))) (node (node (lf 647215) (lf 1450033) (lf 9076798002144061571222) (lf 3408153)) (node (lf 118208171548823) (lf 106115288719541) (lf 123710025212065) (lf 3482023)) (node (lf 8191210140627843104918) (lf 9371810785588483047582) (lf 7181459499) (lf 14228357204)) (node (lf 127005875314855) (lf 5167947789) (lf 1859795) (lf 126456320278586)))) (node (node (node (node (lf 4630585349) (lf 2080963) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 1712333) (lf 974953)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 1794139) (lf 3424567)) (node (lf 7969714099905612644488) (lf 138001260044443) (lf 8634112179769926238370) (lf 12080701492)) (node (lf 2617548835) (lf 1630403) (lf 1648378493627121710) (lf 98967589650476))) (node (node (node (lf 1122439) (lf 17047388244) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 14295916691) (lf 140204310257855)) (node (lf 86321931657363) (lf 1387141674136125476) (lf 123709890978005) (lf 3227987)) (node (lf 121506572230805) (lf 103916399665309) (lf 108203214782563847118798886) (lf 2080775)) (node (lf 95119098552483) (lf 15503909063) (lf 16040730801) (lf 13087703092))) (node (node (lf 1207006482650996740) (lf 7449600047) (lf 9002984002601856041108) (lf 3547567)) (node (lf 7822230218758660702340) (lf 11437512784544503578662) (lf 123710025195679) (lf 3514795)) (node (lf 4228112407) (lf 106115691372703) (lf 15638257893) (lf 126454038577176)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 2023669) (lf 15033876534))) (node (node (lf 1433745) (lf 11879702701) (lf 1777753) (lf 3178785)) (node (lf 118209782210711) (lf 106115288719513) (lf 123709890896033) (lf 3252619)) (node (lf 106113677910173) (lf 106115691389105) (lf 15906726059) (lf 15436316774)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 16443547861) (lf 1695936))))) (node (node (node (node (node (lf 1204357) (lf 15436611686) (lf 1204357) (lf 1204357)) (lf 57727112224777) (lf 14832738445) (lf 974935)) (node (lf 1187857) (lf 11879686313) (lf 1549287205854937112) (lf 3522857)) (node (lf 1253401) (lf 106115288604825) (lf 1013430876934635680) (lf 3391869)) (node (lf 88521223381137) (lf 106115288670369) (lf 7315742821) (lf 102265856147496))) (node (node (node (lf 13221568645) (lf 1835087) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 15101206673) (lf 17114816731)) (node (lf 10403094675) (lf 12282405043) (lf 14967087323) (lf 3391803)) (node (lf 1269787) (lf 9224218816401005428890) (lf 13134550210374361710628) (lf 1105999)) (node (lf 15235063971) (lf 15369609413) (lf 16040911023) (lf 11543371820))) (node (node (node (lf 13745036271621) (lf 15302656100) (lf 13745036271621) (lf 13745036271621)) (lf 95119232770189) (lf 51133264076869) (lf 1148555359906676926)) (node (lf 117110136283283) (lf 101716973740181) (lf 123709890863261) (lf 3490133)) (node (lf 121508719730837) (lf 103915996946589) (lf 9076870068535266394310) (lf 98966247473176)) (node (lf 99517413531813) (lf 14564253833) (lf 130857454665904) (lf 15033860148))) (node (node (lf 112711552868493) (lf 11745452199) (lf 48934106488855) (lf 3211535)) (node (lf 30238650343447) (lf 105015642742935) (lf 140202699612319) (lf 3359079)) (node (lf 14966595743) (lf 105015911309471) (lf 15638257833) (lf 12215091254)) (node (lf 56628540137507) (lf 1794255) (lf 2056439) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 778319) (lf 7986667575)) (node (lf 10805715085) (lf 106114751733905) (lf 15101272279) (lf 3391797)) (node (lf 10330573011789929414664) (lf 864792845361676440) (lf 6913024035) (lf 3539325)) (node (lf 123705863938193) (lf 869299194305052832) (lf 15906726117) (lf 13892911144))) (node (node (node (lf 11074183301) (lf 15436734566) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 5839167571) (lf 1007709)) (node (lf 1220629) (lf 12550856883) (lf 14967070931) (lf 3547567)) (node (lf 120409073885339) (lf 4094124085) (lf 9003074085041039229092) (lf 14362001415)) (node (lf 29140078338083) (lf 15369543813) (lf 140203773485231) (lf 15033794604))) (node (node (node (lf 10268778629) (lf 17047519332) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488486564) (lf 12544200349672429617172) (lf 3252619)) (node (lf 117108257235077) (lf 9002857885867424759972) (lf 1008927827197264028) (lf 3539287)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 9076870068535266164902) (lf 13087473688)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 974899) (lf 102266795671606))) (node (node (lf 918828892453707908) (lf 16040452263) (lf 103367511432038939215052822) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 9076626847213796245654) (lf 9371950412022486253726) (lf 3285391)) (node (lf 12819095703) (lf 140200551833775) (lf 1908905) (lf 1597596)) (node (lf 127004935774371) (lf 1053962173398220994) (lf 2056419) (lf 117660227125306)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 1827023) (lf 16577781975)) (node (lf 14026940553) (lf 7084346957107568115856) (lf 123709622493337) (lf 3522869)) (node (lf 101715094462601) (lf 105015911211163) (lf 15772475619) (lf 1278087)) (node (lf 123708011454617) (lf 680003) (lf 15906480301) (lf 125355600674856))) (node (node (node (lf 73735) (lf 15034122324) (lf 73735) (lf 73735)) (lf 1417261) (lf 102157552558725185994768402) (lf 140204578824415)) (node (lf 46730922074117) (lf 12550824083) (lf 1810525) (lf 3195211)) (node (lf 88521223397525) (lf 106115557187757) (lf 1892455) (lf 15301640199)) (node (lf 29140078338053) (lf 1630279) (lf 16040960209) (lf 100067638165556))) (node (node (lf 11342585993) (lf 1433647) (lf 9003002018649834406084) (lf 3449251)) (node (lf 117110136348821) (lf 9002857885867424645268) (lf 1576312102422429726) (lf 3244383)) (node (lf 6375612447) (lf 106115691405471) (lf 57731273498665) (lf 117657945423896)) (node (lf 125905692565637) (lf 647245) (lf 811059) (lf 13893025846))) (node (node (lf 9961593105864873607174) (lf 26941189365801) (lf 9076770979996205891734) (lf 3490073)) (node (lf 118209782161559) (lf 101717107974313) (lf 123710025179297) (lf 3359091)) (node (lf 1318945) (lf 106115691421881) (lf 16040960235) (lf 14362574934)) (node (lf 127005875298467) (lf 14027432133) (lf 1859763) (lf 17047175226)))) (node (node (node (node (lf 4630618117) (lf 14227767375) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034107016) (lf 15101206733) (lf 7919698008)) (node (lf 1543675923) (lf 3557187619) (lf 6376104027) (lf 3473719)) (node (lf 7969822190145161576596) (lf 7010609527555859234970) (lf 1876069) (lf 12214919222)) (node (lf 6644129827) (lf 1728707) (lf 16040943847) (lf 100067101294636))) (node (node (node (lf 1237127) (lf 15034138710) (lf 1237127) (lf 1237127)) (lf 90673421238059478307602444) (lf 14698602707) (lf 140203773386943)) (node (lf 99516071190675) (lf 1387141674136125460) (lf 123709890977949) (lf 3375445)) (node (lf 121508719730843) (lf 103916399599773) (lf 108203214755541699262988326) (lf 2080903)) (node (lf 99517145063587) (lf 8486466157489704943750) (lf 15906709681) (lf 12080242740))) (node (node (lf 86321394720901) (lf 11879702699) (lf 9003002017000365523092) (lf 3178761)) (node (lf 7822230220957683957892) (lf 11437512784544503578646) (lf 140202833862871) (lf 3375461)) (node (lf 6375858207) (lf 140200686117047) (lf 15638257893) (lf 17046896664)) (node (lf 8412526037914533249156) (lf 1695949) (lf 2056437) (lf 125356540198966))) (node (node (lf 1302663) (lf 106114751783081) (lf 5973401685) (lf 3309861)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 1013431976714764496) (lf 3449251)) (node (lf 123705863954589) (lf 106115691389089) (lf 16040943843) (lf 2080924)) (node (lf 8486322021408760414342) (lf 14832738501) (lf 16443547829) (lf 14228652116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb72429c3ab08ad 0x21560f2853d0bae 0x215e2b281f50439 0x21661a28191071d) (w 0x216e312862707dd 0x217619f831704a1 0x1a3a42fc5530c3d 0x195432948618e12)) (q (w 0xa4c2e346538006 0x195c34848638856 0x87c0d0820090cb 0x6642824867843a) (w 0xfb426848698856 0x21b642f85c690d7 0x1ae2437c47f0c3d 0xc1ee864d0dfa))) (q (q (w 0x1b0638486c08d73 0x1b8a438c29b057d 0x21d634988738dea 0x1936001864f0c99) (w 0x1dc32587030ccd 0x69c28e464f8006 0x1c00881dc8a3b 0x87c04b85c890ef)) (q (w 0x1a6243cc56b0526 0x1c44373487b8e22 0x21fe23e861e90fb 0x1c1a440c42b0a05) (w 0x130c1f747078e12 0x68c11a4883897a 0xafa442c25504a2 0x196c3634887853a)))) (q (q (q (w 0x2226432870a8cb7 0x222e14e8635057e 0x219a446c1b50579 0xd8c148808500a6) (w 0x6640424867860e 0x6a4100488f830a 0x22460dc82bc8403 0x18c04e48938666)) (q (w 0x225e0d882bc912b 0x195603b86550cdd 0xb5244cc06304a9 0x6041c8489b81ae) (w 0x6b4297489d8522 0x9d42dd85b90416 0x228637b85da913f 0x1a52451c1950109))) (q (q (w 0xd7c32248a58cb6 0x1a3c3848674914f 0x11b2455c10f1153 0x11c2456c2e10a72) (w 0x197434b48af8872 0x22ce25f83ee9163 0x79429e48b5898e 0x22e637f869c916f)) (q (w 0x5a45dc5110a91 0x15842a448bd8566 0x197435145618a22 0xab406382d08d47) (w 0x2306262845a917f 0x11462fa84510a65 0x1ada461c3ed099d 0x1dc1ee86670e06))))) (q (q (q (q (w 0x1a6438886728ccf 0x231e14885c6918b 0xc1618183050f11 0x23263c481970f29) (w 0x211a465c5690f91 0x5a466c805032e 0x5a467c7e70e42 0x109428348d18182)) (q (w 0x23562fa845691a7 0x5a46bc42507a5 0xa443d1480d901a 0xef42a648d9850e) (w 0x2376309847491b7 0xa2c46fc4250b91 0x10bc22648e18b2a 0x234422e48e388fe))) (q (q (w 0x23462fe85f50a2a 0xc8a472c43b08b5 0x1c2437048e786b2 0x23a613f80848dc3) (w 0x1a4a345c6f50d15 0xd6c17448eb8cb2 0x23be0b2808491db 0x17b4178426384c6)) (q (w 0x23b6476835b11e3 0x1b1637186f50d89 0xf42479c3570109 0x23d600b839b073a) (w 0x23de1af86150c85 0x23e628585550a4d 0x14ca47dc29b0581 0x201247ec5fd0756)))) (q (q (q (w 0x1bd438648f991f2 0xbb42f383228e1b 0x24060f6801691ff 0x240e1de861708ed) (w 0x212482c6290651 0xdc417649078b52 0x70c16a49098c2a 0x2436288852c9217)) (q (w 0x5a487c2690109 0x1132488c2b7056a 0x7c40424913914a 0x245e1a982ec922b) (w 0x246610e81a1043d 0x246e1b083630109 0x2476212849b0a0d 0xbb248fc41b0a0d))) (q (q (w 0x594487492186d2 0x23ca487c323064e 0x8a419348f386aa 0x24962f884749247) (w 0x191245ec2b11179 0x212493c4df0c26 0xe4a494c36b06da 0x1854176492b8522)) (q (w 0x24be2718644925b 0xc8a1b2c3650641 0x1adc1ee49318676 0x24ce1de847a8d6f) (w 0xd9249ac3ab0a59 0xd9c1914365844e 0xd961b280850256 0x1b0a1b3c4e10109)))))) (q (q (q (q (q (w 0x200a361c70b0dfe 0x171a49bc1890316 0xaf249cc5a90502 0x159c1df487590ea) (w 0x24f628585249277 0x24fe07b83bd08ed 0x250604c82650109 0x130c3a084850ee9)) (q (w 0x107c28284ff032e 0x21a4042494388fa 0x190432285a906c6 0x1dbc38b894310b6) (w 0x137c3b5847d0ee6 0x10a404248698c26 0x21a643487789287 0x1bc1df802d0799))) (q (q (w 0x1542e3809d0ac6 0x1dcc3b78717052a 0x440998328928b 0x158c2f681ff0692) (w 0x9cc18182fd060e 0xe3c1c885c70c86 0x2514042828306c2 0x1dcc38b85910afa)) (q (w 0xa54141808483ff 0x16840ff85c4928b 0x141c2618883128a 0x1c5c212876b032e) (w 0x138c26d87730ede 0x1dd4241874108fa 0x21a43bb877908fe 0xe9422b41ff8c3e)))) (q (q (q (w 0x17c442d84c31107 0x65c28249478bbe 0x251c0ff876b084a 0x11fc3bc87410eea) (w 0x1dbc43487770906 0x1dfc30f847d0ee6 0x19241af876a83ff 0x1dfc30184df0b4a)) (q (w 0x181c3bb86050efa 0x1de40ff86090ece 0x21a61af864283ff 0xf424a3c5ef0c85) (w 0x11724a4c04f075a 0x252e2fe83ab019e 0x14b24a6c1f50a99 0x25462c7894f8a26))) (q (q (w 0x115a4a9c2810109 0x136c32049558876 0x256621f847092af 0x18443bf495b89b2) (w 0x154c28b859f0a8e 0xa443b5495d83fe 0x1dec2c785c912bf 0x1df42ac85550ec2)) (q (w 0x10940ff855312ba 0x16943bf495d8ef2 0x184442d895692c3 0x170420083ef0efe) (w 0x1dbc21283cb12c2 0x7fc3bc85530ee6 0x257c2e3495792ba 0x2140c2850492bf))))) (q (q (q (q (w 0x1dac3bf85a909b6 0xe9c02b83ef12be 0x1dec21283cb07a6 0x1df42ac85550ec2) (w 0x1dbc38b895d12ae 0x7fc3bc85530ee6 0x6140cc890692af 0x1364282877f0ed6)) (q (w 0x15543bd859307de 0x15dc4b0877d077e 0x1dbc38b85c70b92 0x1dfa4afc5530ee6) (w 0x25140c2850509c6 0x257c3b587730e2e 0x255c0ff8779084a 0x25141b1864292af))) (q (q (w 0x18941df85c70c22 0x1dbc38b895d0b42 0x1dac3bf85530ee6 0x7fc4ab848f084a) (w 0x138c324495d8ef2 0x18442e3894506c6 0x44117495f8b4a 0xd240ba83290206)) (q (w 0x12b42f686150602 0x140c3228391071e 0x40e26d818506c6 0x2741e783af00dd) (w 0x40c042819900ae 0x17242c983ef10b6 0x1dec148893911c2 0xefc2ac85550ec2)))) (q (q (q (w 0x10944ae895f0efa 0x123c24d877f0ed6 0x1dcc3b7871712ae 0x7fe3bc81ff0aa6) (w 0x13843b0c0f508e9 0x257626f864092af 0x17f40e883b30a65 0xeac2af853292c3)) (q (w 0xec422b49638a22 0x19ac37786aa92cb 0xa3c18383908d57 0x12b409949678326) (w 0x15f41f74969814e 0xccc15e496b880a 0xabc1a9832292db 0x25c638886c892df))) (q (q (w 0x25124b9c0b90589 0x794105497589c6 0xb5a4bcc55712ef 0xb72166c2cd0bca) (w 0x153216bc60d03ca 0x144430b83bd0abe 0x25f607b82ee92f7 0x47c09180231179)) (q (w 0x228a4bfc0f705de 0xa7444b48a38306 0x17442924981865a 0x1c2c37189838c6a) (w 0x1a4434986570cb2 0x19de36e86768caf 0xbaa4c2c06b04a9 0x15bc2e4498783da))))))) (q (q (q (q (q (q (w 0x262e05c844c9313 0xbb24c6c60510a1 0x3dc23b498f81ee 0x264e20382549323) (w 0x187a4cac6e10d05 0x18243f149978c12 0x266e07d82ee9333 0x173429386c50899)) (q (w 0x14b2362c61f0b96 0x267e1d3899d8ad2 0xbaa4d0c6070c3d 0x97c11849a383ea) (w 0x26962aa861e84bf 0x1a124d3c41d0b91 0x5b409a46598cb2 0x141c1fb84569353))) (q (q (w 0x17c42ef84971357 0x17c42ef89aa935b 0x26be06b82d09357 0x26b24d8c34b0721) (w 0x197433c49ad832e 0x19e638686e28cbb 0x1c36144827b0109 0x26ce075860f05bd)) (q (w 0x1b0e31a86c30895 0x221a342c8eb0d09 0x6d447d4887865e 0x39c071864e91d7) (w 0x26d614d896c8c9f 0xfba4dbc5d30895 0xef44ad85470a2e 0x143428786b89373)))) (q (q (q (w 0x143e02c83d08a1b 0x175c31a86790a49 0x178c23046b98baa 0x2e4088445988b2) (w 0x26ee1a182cc88c3 0x180422e85f905a9 0x25be315896e937b 0xf1e23a83c708f5)) (q (w 0xbbc176826d11dd 0x26fe2f5845691df 0xafa4e0c29b05c1 0x1492088c1111152) (w 0x142c2ab8979132a 0xaa419d82d4932b 0x271635d83dc9387 0x112a4e3c3010599))) (q (q (w 0x272615f88a5914a 0x11dc23c843f09d9 0x18442d285469397 0x18541b88642939b) (w 0x1bf433049cf90b6 0x274602c821c8cc3 0x274e031818702a9 0x166c2d2853d100d)) (q (w 0x17742f0894c93ab 0xa7419782c2929b 0x275e02b821c8587 0x169c2a449d98526) (w 0x7ce2ee85e103e6 0x276e0de82290499 0xf524eec581045d 0x113c02289df8746))))) (q (q (q (q (w 0x1b7433a86c708c2 0x2e434786950e12 0x18541b48644889f 0x1f9440487d10c52) (w 0x1a5415f88870536 0x10bc22586c70dba 0x12dc24784f11002 0x113a230c0b9090a)) (q (w 0x1184227c50502ee 0x137c30f8553084a 0x200440185cd1012 0x1b74363844b085e) (w 0x121425b80b90d2a 0xa4c04244618666 0x13cc27185a90b92 0x18541b486450c86))) (q (q (w 0x16142b588090c52 0x1b0c3e888050f12 0xa6c0dc81b10fca 0xb1444385d50bb2) (w 0x1c8c4018461057e 0xccc24280b90ffa 0x18544974461896e 0x1e1404288f30c52)) (q (w 0x106438c87870f36 0x170414882950506 0x1f9c42d46758b92 0x14bc3ef492f8c52) (w 0x27862f485dd0c2a 0xd641b187210109 0x278432086450b52 0xa441c849e1925e)))) (q (q (q (w 0x23cc4f2c2fb13c7 0x1cfc3fb87e30f36 0x13f420f84f313c2 0x154c33a84130856) (w 0x6c436185850c3e 0x176414d81ad0372 0xb1444385cf0baa 0x19d619984b7057e)) (q (w 0x1cc44f0c9450b91 0x105c27984df09c6 0x210c2ac879293cf 0x154c2e4895f0522) (w 0x27324f4c8250e62 0x10944f449eb8a22 0x27b6247850493d3 0x10c23d49ef911e))) (q (q (w 0xa0c20c89ef007e 0x184c21285c90b82 0x113a4f4c55313d2 0x173430f8553091e) (w 0x1a5436e86c70896 0x27a2227c4850172 0x113a4f3c55313ce 0x112c2178845084a)) (q (w 0x2e434a86dd0d8e 0x2782227c485096e 0x211422784f309c2 0x16144f388330e7e) (w 0x10bc30f86350aa6 0x112c21685cd0ba6 0x1bfc36e870b0d8e 0x12dc33a86910d2a)))))) (q (q (q (q (q (w 0x10b605c84850666 0x113e2e785cd1391 0x132c4a283f90b91 0x212233ac4e509d2) (w 0xa442d287950ab2 0x27262a985c90b82 0x19141b083631285 0x19d44e483f910b6)) (q (w 0x18d441f85850c26 0x112c2a985d3085e 0x1b7438586c70c3e 0x111434886950dfe) (w 0x212c4148735102a 0x5c40cd45d3896e 0x21e417683910672 0xa4417d838b0c8a))) (q (q (w 0xd4c31485850c2a 0x1b0c3ee88470f2a 0x6b40dc81b10fe2 0xa642ea85d90536) (w 0x174c15f82c5110e 0x12dc199844f1096 0x121405c8461085a 0x129c275419b820e)) (q (w 0x17cc07b80f30c8a 0xbc630a82eb05e2 0x8441a481470235 0xbb41c8838d055e) (w 0x7c404280f30302 0xd7c30a896705e2 0xf8c266442d860e 0x6244f1446189a6)))) (q (q (q (w 0x1336183844508c2 0xc4c31a823b1369 0x1c44354870b0d1a 0xb7c34e86990dfe) (w 0xe4c0a3811b01c2 0x214311828f00a6 0xd641b083630fe2 0x182414d84cd0696)) (q (w 0xaec183842d0fba 0x1cd41998237096e 0x111423081891052 0x13362ae88ba885b) (w 0x184442384d38b4a 0x18d40f088490b16 0x1a6438582dd05ae 0x1a3434887110dfe))) (q (q (w 0xa8c31189810c12 0xd641af87f10fba 0x134a2e9c3330696 0x784269c8490c22) (w 0x26722eac2dd05ae 0x17bc2ef885b07fe 0x25dc42445d98c86 0x9d42de85a51392)) (q (w 0x20fc2ac886e8ceb 0x176430886131092 0xe4440a86090cea 0x11410445d99052) (w 0xbc407981e10236 0x211c4a285d90fba 0x1c2c31a85850b16 0x1a4438486ff0d06))))) (q (q (q (q (w 0x1fc431189810d1e 0xe3413a8339028e 0x20a439a83330722 0x6c422284610312) (w 0x12dc21687950ba6 0x1844288854685e3 0x156408e8849078a 0x11407085531392)) (q (w 0x182410482e10416 0x1332104c67504ea 0x7840f288490c22 0x134a104c6750412) (w 0x187a266c1e103ca 0x20fc1fc847f1392 0x111425384e90996 0x4f4104838e89a7))) (q (q (w 0x6242698175027e 0xb84070844508c2 0x4fe304829b099a 0x2142d485690b85) (w 0x2724022820c8413 0x127426583f9013a 0x19bc35686bb07ba 0xd34104808700ee)) (q (w 0xe3c19c81490fe2 0x16342c4813f128a 0x209c40987330b0a 0x11840c488290e6a) (w 0x1a0c25b85d3088a 0xb840ae868f0e12 0x1a6430485d5099a 0x6c44da868d0e22)))) (q (q (q (w 0xbc417e87dd0536 0xc9209fc42d0f2a 0x251411e812b0442 0x1fc419c838f04ea) (w 0x1cd431a86210c46 0x4fc423423d9052 0x624199823d0b16 0x12dc2e9844508c2)) (q (w 0x1a4437f86890e16 0xbc417e87dd136a 0x1d6421687950362 0x132a09fc19b1006) (w 0x11b211ec3e107d6 0x178429842f1885e 0x104c2e343dd8a6a 0xf1404e43e18832))) (q (q (w 0x14c28889cd024a 0xd7c1b0808510ce 0xf84183839106c6 0x46a1e2c2910ad6) (w 0xf14216c03f007a 0xa441c981470292 0x177432043c5860e 0x144c2e0852f09e6)) (q (w 0x6b4402856b0b1e 0x216c14d89b51126 0x131c25f83ef0b42 0x170224ec7fd0ff2) (w 0x154c2d0858f084a 0x126c4ef8528899b 0x18d42e8842500b2 0x133440281b90b16)))))))) (q (q (q (q (q (q (q (w 0x1412266c3330aa6 0x11fc400842509be 0x1b8c266861f08fa 0x1a4c37f86f50e16) (w 0x62c1f7849d0d22 0x4fc25b84c7097e 0x66c3a687fd0ff2 0xf94435418b8c12)) (q (w 0x1f440c5876a893b 0x2140a3842c8317 0xd641b083630692 0x10b618383910726) (w 0x16841f784bf0e81 0x216c48d8647099b 0x13cc216874f0e26 0x104c21584fd083e))) (q (q (w 0x40a269c2910576 0x172420283ef097e 0xa4432286130ade 0x216c26383488207) (w 0xe3c08184fd8c52 0x16a42d0888f010a 0x179c32341038522 0x40e08185298c92)) (q (w 0x1714109896b04e5 0xe4404285a91272 0x40c27a84a709c6 0x16841f741038522) (w 0x17242e38213880a 0x129c3ab847f10be 0x14c63a9874f09be 0x8bc10081c10435)))) (q (q (q (w 0x17b41a4832900ae 0x166432284bf095a 0x1724202885b07de 0x16942d0847d10be) (w 0x6641c785290a0a 0x8dc15d810300fa 0x1d4c389874f0522 0x1332081c7490c12)) (q (w 0x217c2e485c7080a 0xd84447850508fa 0x1d2430485310206 0xa443a787130ea6) (w 0x272081c23709a6 0xf142cc420180a6 0x10b420c83e90b8a 0xd2426381490402))) (q (q (w 0xc1c1c8839306b2 0xa442698103032e 0x66c11b82bb0316 0x1cc40424103827e) (w 0x141420b84df09c6 0x48a0a4c47d08fe 0x138c042803f007a 0x19120c5c505082e)) (q (w 0x3d404243c59236 0x133607b8122885b 0x11d40ca85f911dd 0x16426f80f70246) (w 0x185423e847f1002 0x134e39187fd05fe 0x21442d836f0c89 0x1354282842b083e))))) (q (q (q (q (w 0x1afc38886c908d6 0x3cc400842f0896 0x48c05780e101ee 0x1ff43fc8615024a) (w 0xdc404245318e46 0x3c4480437186de 0x22f41b882ed05d6 0xbfc30a8053009a)) (q (w 0x21407982ec809b 0x14a432285a90be6 0x85a29ac61506e2 0xa4015811b05ce) (w 0x16841f784bf00de 0x101c42d86450c82 0x13c429a82930402 0x185425b853109f6))) (q (q (w 0x1ff4391804d05fe 0x65429a40298ff2 0xbfc11b802909ea 0xa626987230ffa) (w 0x7d423a85f905dd 0x201c24884df01ee 0xa430386051002 0x278a014c2ff0c2a)) (q (w 0xbfc014819706be 0x13614788e88053 0x1be27a84e30722 0x7c41a4888f0719) (w 0x18a442d82eb098e 0xbec03786450be6 0x1d34389875306be 0x40c30a80290e9e)))) (q (q (q (w 0x4fc0cd82370576 0xfbc26387408053 0xe3c27e86430b42 0x13d425384e3128a) (w 0x1c4c3a782370576 0x16ec1c7406f8ea6 0x1d6c2d4852d111e 0x1bfc38586350b16)) (q (w 0xffc20289810d22 0x18a442d84fd0e96 0x19142f785df0c42 0x1d4c1af806f0a52) (w 0x1d3c3a687430e26 0xccc11b84b70576 0x1854014813f0336 0xca4004822e80df))) (q (q (w 0x12744b480df055e 0x48c0a380a50692 0x9940c58095024a 0x190c27984f109c6) (w 0xe341c886150c8a 0x37e1af82fd032e 0xaec27e87251289 0x105c2944103846e)) (q (w 0xbb407981030832 0xe441c680df0be6 0xaec0cb82fd06be 0x37e30a8237088a) (w 0x18d42c5899d1009 0x260434886ff0e16 0x216c3f283ff080a 0x17bc2ef86210c52)))))) (q (q (q (q (q (w 0x1ff43fc8333096e 0x1daa081c0290f12 0x1fe42d083ef098e 0x191432184a70ffa) (w 0x1bc06f81030c2a 0x16944034147827e 0x8062a985590b82 0x11f4132c6050c3d)) (q (w 0x18fc2d28505100e 0xca62b485c085cf 0x2014215820105ce 0x1c2c31a85850b16) (w 0x188c4c086910dfe 0xda41b888a30fca 0xccc25b814706de 0x37c3c487230ffa))) (q (q (w 0x1be014813f00de 0x141432082711145 0x109430984df0c8a 0x1ff423e847f1002) (w 0x129c1f740df8e46 0x80432084050b1e 0x201c21286110b4a 0x187c2ad8559100a)) (q (w 0x1f44081860901be 0x1fe43fe874d0f12 0x1bc014813f0336 0xf402183d281bf) (w 0x126c28284e3128a 0x138c2944103832e 0x2514173c91b028f 0x154c08185c6893b)))) (q (q (q (w 0x105c24d850489a7 0x14a2269c19709a6 0x109426944fb9236 0xe6c1ce83ca89a7) (w 0x129c20283ef0a63 0x126c08185050b92 0x134c20c85a1084a 0x257a269c553032e)) (q (w 0x1d4c2ac875d084a 0x14d62a987430e26 0x18d419c86230fcd 0x101426883ef071e) (w 0x1724253863f0b0a 0x109424d81030a0a 0x168420c8197096e 0x134e26985348b13))) (q (q (w 0x13ea29ac29b112d 0x171227dc42b09e6 0x163627984e3128a 0x13ee2d284fb12bd) (w 0x174602080430a9d 0x104c1f485990b81 0x18442e884fb07be 0x6c43cb45d38b4a)) (q (w 0x162c32b45d58372 0x1ae432b82bc8bb3 0x2732323c58b0bcf 0x174c27d8511082a) (w 0x18442d285630ba2 0x17461a582d689f7 0x1f5c3c7882f0a52 0x1d722e9c419082e))))) (q (q (q (q (w 0x40c3a1874912ee 0xe42324c42504ea 0x1d243ae888f0ba2 0x16243a187130616) (w 0x109432485c70b52 0x11fc42045898ba6 0x141430284df0c3e 0x1d6c466884d0936)) (q (w 0x1c2c2c485690bb2 0x1c2437f86990d06 0x1a3434786910e22 0x12dc22282bb057a) (w 0x13ec212833309a6 0x37c0cd802900de 0x84a269c237027e 0x14142e385c9094e))) (q (q (w 0x23242b4849b0206 0x17543c787430f16 0x1d9a081c4250362 0x138c4a2838f0672) (w 0x65c24d83590a0a 0x1d243eb871f0f9e 0x40c269829b053a 0x1bc014819b084a)) (q (w 0xf2a014c13f01be 0x216c1e2406f8746 0x137c28283f9084e 0xd6c04240df8c26) (w 0xfe41e5410386ba 0x10b423c413f87fe 0xfbc27984270b5a 0x256c09f83d31372)))) (q (q (q (w 0x84e24d8617077a 0xf1625484a708e1 0x185c1de813f0996 0x65c230442d8926) (w 0x15dc1f744d38312 0x13ee2e385c9080a 0x11e402a81f906cd 0x3dc10982fd12fe)) (q (w 0x134c249842d077a 0x1d7c42287e30ac6 0x2634419881d0e7e 0x84e30186070c12) (w 0x11fc05788a50589 0x6c4422811f085e 0x25143cd84e102e2 0x65c39f88330522))) (q (q (w 0x213c2ea864686cf 0xccc2a9856f0ad2 0x11241db806e885b 0x1b7436486c708d2) (w 0x26d434686950e22 0x21143f1842f08fe 0x1e6c27082fd0362 0x13ec148894506ce)) (q (w 0x141426a84a7085a 0x1d7c0cb849b084a 0x212c419881d0e7e 0xccc25b84450426) (w 0xbac079891480df 0x10bc361421385da 0x10b625f84fa86cf 0x66c014806f1011))))))) (q (q (q (q (q (q (w 0x1be25f876a8053 0x200c46c842509f6 0x15bc3fe87f90052 0x25e413a85c48337) (w 0x1c24373868313aa 0xb04346868f0e22 0x201c0da81e50a16 0xa6c2b48563100a)) (q (w 0x25e434282c08893 0x82a2c4c29b036a 0x174616085ad8d0a 0xf741ff806f07dd) (w 0x162440285d1035a 0x16842d2880703ca 0x11242e485c104ea 0x1ff43fc8809084a))) (q (q (w 0x22ca037c29b0c12 0x1bc202876b0b22 0xa43d187fd0ff2 0x9f40c5406f9006) (w 0x16442d080550b8a 0x126c21283ef024a 0x24dc40484c7097e 0x1d343fe87f91006)) (q (w 0x1bc05780b90ed6 0x802037c0290f46 0x16544018809084a 0xc24037855b100a) (w 0x1e8c3e8819b0f12 0xe3a037c0290576 0x246c104834502fa 0x10a423087351096)))) (q (q (q (w 0x15a42e483e111c2 0x19120c5c28b0b2a 0x137c247819b924a 0x9ec1c742018c26) (w 0x62a104c91b010a 0x18c42ed418b888a 0x1a5416082bf0a42 0x1b1c38886dd0dee)) (q (w 0x18244d0844b0d7e 0x187a184c42f0536 0xe4a224c6090ab6 0x16a42944521860e) (w 0x13d40cc888f1236 0x37e24780de8b13 0x1dda2e9c60910bd 0x10b621285d3085a))) (q (q (w 0x174e2d085910b89 0x18242eac85f09f5 0x126c3a045d9884a 0x176425384bf0a0a) (w 0x37c21683090172 0xc262c484b7084a 0x274126805703bd 0xd8448d823500c6)) (q (w 0x1dbc1a2885906b2 0x1624184800b002a 0x10942e9818b0576 0x126c18543098516) (w 0xd140c883930a0a 0x105c1f087730ade 0x1c5a216c4250516 0x10b41848725116a))))) (q (q (q (q (w 0xa2c21285d30576 0x20b445a877a8613 0x174c0c583091032 0x1dda184c28b084a) (w 0x174c45a858901be 0x5222ecc28b084a 0x1e4040871309a6 0x20420a4c485088a)) (q (w 0x16242ec850509be 0x11f423f8149084a 0xaec21684250612 0x1bd4375853c8293) (w 0xb5c2e2869f0b36 0x216445a834b0b22 0x142c3bf81e50516 0x15bc2b1879b10a2))) (q (q (w 0x1094145829b09f6 0x12fc3bf4309903a 0x13ec2a983088bb3 0x176440e84250516) (w 0xaec2168149109e 0x21220a4c18b0c12 0x154c2aa85c70b4a 0xc26145884b132e)) (q (w 0x11d448d81171129 0x12a425584a70c8a 0x45e1a283930c26 0xd842cb84071109) (w 0x45c1c784cb06b2 0x121441f875909a6 0x174c184847d08fe 0x211c41487350516)))) (q (q (q (w 0x11841a2884b0316 0x5f44834117888a 0x246c253838f0a52 0x45c1fc84290996) (w 0x1cd4414884b068a 0x1114145814908c2 0x1e942ea411780de 0xa5424e41498f52)) (q (w 0x12fc45a85a10292 0x10943d4871b0f4a 0x37c3d6847f0ec6 0x1c6c3d487af0b12) (w 0x182408b87b50f4a 0x1d9a06fc06f0052 0xa2c21285d3116a 0x1f8c3e987d70fba))) (q (q (w 0x1bc01480df0f3e 0x158c2d285c680df 0x1f9c45a876881bf 0x5261ac838e822f) (w 0xd2c1c7418b866e 0xed61cd83b48613 0x1712216c53109f5 0x18c0a544618b2e)) (q (w 0x181c30487da893b 0xf7c1f384ca89a7 0x12ac256832287cf 0x52c034891089f7) (w 0x20fa27dc4ad09f6 0xa6c16b453188fe 0xa2c1a2838e8bab 0x18c624287588bb3)))))) (q (q (q (q (q (w 0xc7e19285f3063d 0x19aa192c30b0725 0x1aac03b46478dde 0x17ac23c435186a2) (w 0x104c282447388e6 0x16ac3214479882e 0x1994380867c8c93 0x16942e1466b80ee)) (q (w 0x19d62ca83dc8cdf 0x17b415a89dd0c85 0x2514095831f0646 0x18a41ac83390506) (w 0x1a262c285c48d0b 0x246c1b080631109 0x1a3e1a288b5103a 0x522348c42b0ba5))) (q (q (w 0x17120a4c3390d0a 0x246c342c2950856 0x171234cc58d0a52 0x216c34ec3f9080a) (w 0x21430a85a90c86 0xe3c0c6817d1096 0x8f622283e7047a 0x8f41f3c35f1095)) (q (w 0xa2c0378803068a 0x1d6a11ec8030e6a 0xdc2222c743036a 0x22d439188090d22) (w 0x8f403787fd0ff2 0x1aae2d086428d23 0x1fe4404861510b6 0x131c03786ad8ffa)))) (q (q (q (w 0x8f43fe87f9116a 0xdc440446918d22 0xa3439187fd00de 0x131c35646918d22) (w 0x1ff43fc88b50d22 0xe4a348c06f047a 0x160412846ad85f6 0x1aee031842b0b8a)) (q (w 0x1c8408b81030b22 0x1afe1a983450fd6 0x6b42228595049d 0x221c15e82210172) (w 0x1abc35286970626 0xa74382870f0e22 0x40a222c32f0c46 0xd4c1a2868f0d76))) (q (q (w 0x1614419835f0e7e 0xe4c17e84450c6a 0x1ab41af834b096e 0xcbc3118191068a) (w 0x1a4414588590d7e 0xbb211ec06f047a 0x17cc17544458be6 0x1cfc30a82f28d1f)) (q (w 0x942348c03f0082 0x1912203c405080e 0x1912255c4ab094e 0x3f417646978be6) (w 0x12143ab46ad8c36 0x8f40ff46bb88fe 0x1afe1af87b4847b 0x185427e86ab1169))))) (q (q (q (q (w 0x1e9415d87b50f5e 0x6443d744fd8f52 0x13f635f84fd071e 0x22d44a285a1139d) (w 0x1e943d787b5098e 0x1d8c27e87a90e36 0xa4037823d0f46 0x1be31583208053)) (q (w 0x21211ec2290641 0x228213ec28d04fa 0x16f429444fd8e22 0x1b0e27185030d57) (w 0x13fa363c12b04f9 0x1b2626f8425091e 0xbb2371c4250a05 0x165c12846e781f6))) (q (q (w 0x26604c82628ddf 0x1a34131c7110d49 0x1bde44386a5862a 0xa115c22b049d) (w 0x191c03b464b8c96 0x143e1de850e8c8f 0x1bfe21780eb08d5 0x1c1630b83bd0a8d)) (q (w 0xe42387c4df0a01 0x142c29e471186be 0x1dce09e89688a7b 0x16ca3bdc26b13b9) (w 0xe741df45b38832 0x13ae20b84ea877f 0x1472277c41709dd 0xe7c221451d8742)))) (q (q (q (w 0x13b620b84ec8887 0x7ea298c531106d 0x1040fe41fb8082 0x3fe01f80fe83fb) (w 0x402082c03f0209 0xf402d4101807e 0x1f9e30088be80b7 0x2502416c5fd12c5)) (q (w 0x15940f9485b8832 0x3be01c80ee83e7 0xeea1dcc03b0771 0xdc02543bb8076) (w 0x135e20784d68097 0x10da2cec4110b39 0x15a44704397872e 0x219e1ce893a886f))) (q (q (w 0x2522435c5551279 0x1fac08b48798932 0x224e0cb891c822f 0x62a44ac56f13b1) (w 0xc1c44e48a18516 0x229615788fe913b 0x26b2459c4c31355 0x120437f48b58986)) (q (w 0x22ee1d088d08dff 0x143245ec47f1341 0xabc1b2450d8732 0x193e01c864e86cb) (w 0x84a1f0c3e10859 0x22840a4421385fe 0x10b620b858c8293 0xa27dc3eb09f5))))))))) (q (q (q (q (q (q (q (q (w 0x19a403b40038ca2 0x194633280768b1b 0xe5a03bc66d00ed 0x1be42ed43978d7a) (w 0x176e37d85da8ccb 0x1b32334c6f50dd5 0x1c24353466d8dba 0x199638486648d4f)) (q (w 0x1b4a343c6af0d0d 0x1c0432846af8e02 0x198e38186628ca3 0x1ada325c7030c95) (w 0x1bf435946b78e06 0xe5e37e83968d67 0xa35ac6db0d69 0x1b6c03b40038db6))) (q (q (w 0xe861d0801680ef 0x5a1cdc39b002d 0xe7400b439f873e 0xfae1f58016873b) (w 0x5a35ec80b002d 0x1e2c00b46cd8f4a 0x1b6e40e80168da7 0x5a36ec819002d)) (q (w 0x206c00b46eb8ede 0x1be640880168deb 0x5a37dc7bd002d 0x1f4c00b46fd8ff2) (w 0x1c0e3a780168e03 0xfba00bc815002d 0x2c1f740138026 0x5600a83ee8017)))) (q (q (q (w 0xee21f7c72507dd 0xe541dd43b9872a 0xee620683b8872b 0xefa1cac40d0729) (w 0x10c1ce43bb882a 0xefe39386bc873b 0x219a1f7c72907dd 0x1c6c36646bd882a)) (q (w 0x1b4e38c86d28d9b 0x1b7236dc73f0db5 0x1c5c37546dd8e72 0x1bd639d86f48dd7) (w 0x203237cc7310df1 0x1c7437d47098e5a 0x1bf639186fc8df7 0x1c0a380c71f0e01))) (q (q (w 0x1cd400b47038e26 0x1bfe30786fe802f 0x13ea1b2c33f06c9 0x4c37e44fb867e) (w 0x2c3fe8229045a 0x77a389c7fd045a 0x16442ca80150016 0x1c220efc251049a)) (q (w 0x8b400587178026 0xfaa392c8210452 0x17a42a741318262 0xa6c16e454b8a96) (w 0x1cb614d82de8e53 0x1d3e2ef85f108b9 0xc7a3b7c2b5064d 0x1e2e47980850256))))) (q (q (q (q (w 0x1e9619b827b0512 0xc823dec62911cd 0x7dc36d47d38c52 0xa8432647f9931a) (w 0x17f4429429f853e 0x154214809c9017 0xadc15a83ea901b 0xabc1b4890487d7)) (q (w 0x17f428985fa9023 0x12d631684b4902b 0xafc40cc8610d35 0x1d62396c29b0e5a) (w 0x1be240dc83f0906 0xe3a40ec7030906 0x1bc00a48538516 0x10ac2e4406f8452))) (q (q (w 0x2286215850690cf 0x22fe2ef85f108b5 0x232619f80630499 0x4160b480a90209) (w 0x2336423855b0f29 0x234630885ab0a8d 0x1bfc1a584d50c89 0x5438b48e19366)) (q (w 0x5400988ce8e2f 0x23a62fa847091cf 0x1b3247fc3bd0a8e 0x4d2480c013002a) (w 0x24160aa81510186 0x244615680c305a1 0x245615581c3059d 0x1bf2492c0b9057d)))) (q (q (q (w 0x24ee00a80130016 0x54009800b0df5 0x240600589009283 0x239a4a4c8190581) (w 0x69c2fd48e78016 0x155c285853e92c7 0xe524b4c60d03ca 0x19f24b5c58d0d66)) (q (w 0x55c0bc84d70d5e 0x43437f849f0092 0x19dc336844b021e 0x120434d86a10d82) (w 0x19ca024c0eb085e 0x4c380415792e2 0x127e3eb80150016 0x2502339c1b30a49))) (q (q (w 0x155c292467d8f82 0x19a434946af8a16 0x7c1fa805c8f83 0x7e11f86631316) (w 0xde01c8037021d 0x1c5a02ec7fd1275 0xd744a2423f8016 0x5400986d287eb)) (q (w 0x5e2331c78f0016 0xfcc22641798cd6 0x17ea1f9c6b70896 0xb42226c39f0742) (w 0x1c0a335c2a705ea 0xb3a35bc0c301a6 0x2492167c2a705ea 0x123c3874717853a)))))) (q (q (q (q (q (w 0x250620f85029277 0xb7a11fc821047d 0x137c2814821869e 0xe3c361894492ef) (w 0xe4c1fa838c8d87 0x185c49943f585ea 0x25fe21f85fa9267 0x20ac40b87370ccd)) (q (w 0x205e15687008e6f 0x1de406180d3002d 0xd0c1a08762933b 0x24b61af892c9343) (w 0x26ae3bc83470f5d 0x1eea4d6c2a305ad 0x7dc2a449b9865e 0x27262b186190a32))) (q (q (w 0x1c5638a876d0ccd 0x1db62d086250c81 0x208615180e71041 0x273e06980c30e11) (w 0x246a4eac3430ee9 0x27661c683930512 0x141a44cc2891131 0x212c4228425091e)) (q (w 0x277e1e085c093bb 0x14b24f0c34303fd 0xd342c649e38bc6 0x110448149e7869e) (w 0xd143ce490381f6 0xd143bc49e98eca 0x19b435049ef8f5e 0x27661a089d893e3)))) (q (q (q (w 0x19ca0eac1d50ce9 0xd041c946738b16 0x16bc32149f38516 0x17842fa845c8b5f) (w 0x27d626f88ae8bc3 0x17f41d585e10a65 0x180406889c293ef 0xa34211846093f3)) (q (w 0x1186241861e851b 0x27ee25e84db0a01 0x247a4fec32b071d 0x19a434f49ff8986) (w 0x79416b85411403 0x17e42f689569407 0x244e48982c092af 0x254a48bc2af122d))) (q (q (w 0x27c437f49538526 0x4b419149f19366 0xad411e4a05856e 0x6c00e8912847b) (w 0x7631187ce8037 0x116a489c1cf138d 0x55c0864a078bf2 0xbc1ee4a0988d6)) (q (w 0x13f43464a0b8766 0x1cb605c872c941b 0x231617088c5021d 0x283e0c6828f0725) (w 0x1aba446c29b1119 0x145c2fd46af836a 0x284e21c84569423 0x1ab2234c42f08d1))))) (q (q (q (q (w 0x11dc4e585f902e6 0xffc1da49cb88e6 0x16944a38550942b 0x7dc17949478c22) (w 0xbb250bc2b10c32 0xd0416746978d2e 0x17d42f489909433 0x9342be82349437)) (q (w 0x59c34b423584aa 0x17ac22e469782c6 0x287e2cb88e6943b 0x2ce05980b70c95) (w 0x191205bc0d71181 0x17c422080ff02de 0x192e26f847108e6 0x2492460c3a308ad))) (q (q (w 0x3ac14d80b91156 0x12dc31a48ab8902 0x21643b44a219102 0x25142dd82e68ed3) (w 0x45c37142e7852a 0x288e2d085a9111e 0x28963f587210a52 0x287e3f585d3143d)) (q (w 0x289e26f886f0fdd 0x1fd43028553144a 0x1fdc173842501be 0x1c843f587f10fca) (w 0x1fdc51387f09453 0x28ae43f8504944f 0x28a41b0888f144e 0x109406f87f50c0a)))) (q (q (q (w 0x1fac390855305ce 0x289e3fb87e50fe2 0x1c842128a230b8d 0x1fdc3f287f10fd6) (w 0x45c2814a23944e 0x164c4d287f2822f 0x17243fa85a111ce 0x11fc21280df0b8e)) (q (w 0x136c26f87ef0c0e 0x1fdc3f887eb1446 0x16f408b4a23944e 0x61427185290b42) (w 0x288c14a89451236 0x1f943f887eb0e42 0x162427f4a238fee 0x137c24484250a0a))) (q (q (w 0xd2c16b87ce944f 0x14fa434c64310d2 0x79430f82e108ce 0x21f443486150f9e) (w 0x19cc35c86df10f6 0x15bc28587870366 0xf843f987a10aa6 0x10b44a2858f143e)) (q (w 0x239c28285a109c6 0x130c25e8589125e 0x289c3f78605096e 0x1c843f587e50fee) (w 0x109451187ed092a 0x16a443647878fe2 0x138c4478483128a 0x224c27f85070e96))))))) (q (q (q (q (q (q (w 0x181424a84250f0e 0x288c3f68a270fde 0x1fac3f887e50fee 0x120c42f47878e42) (w 0x107c3a5860712be 0x137c49788b50fde 0x1fac39085290c86 0x37a434c6110b4a)) (q (w 0xd8c48d89450856 0x1fb43c387f510d2 0x1fc43f587211446 0x28aa3c3c7f70fca) (w 0x18242e285530c7e 0x2514447842b10ce 0xd8c1b0891b0f9e 0x1f943f5872106be))) (q (q (w 0x13e429448698b0a 0x21b644785a90b8a 0x1e8245aca250fc9 0x15a43f9858b0ed2) (w 0x219c48385c28ed3 0x1c8445a84e30ed2 0x21a42c287e50fd6 0x10942d081168ed3)) (q (w 0x25140c284e30a52 0x1f943f587210ed2 0x1fc43fb878710d2 0x19040b98642822f) (w 0x24d2390c5a50c22 0x15744f547698bfa 0xe2c34b885a8f0f 0x1a5e1af8615071a)))) (q (q (q (w 0x250a290c1890a41 0x171a42dc0df0e42 0x5f40424869884a 0xa1e1438984916b) (w 0x241e2cf85170a91 0x24be14883010431 0x24d62cf85170e09 0x14aa45ac18d1169)) (q (w 0x184c2384943836a 0xef44fa49eb89be 0x16c41b0864293eb 0x287e2d088f68b63) (w 0xe2a2d8c6110b61 0xd041864a2386be 0x8aa512c2d505a6 0x1254469422b8b22))) (q (q (w 0xe3c4ba852891a7 0x163c2d086851236 0xfbc15c844c92eb 0x36a15cc0130016) (w 0xae2513c0130016 0x26cc3ae42b9802a 0x184c4bf4a2985ae 0x9b40d5497f8c4e)) (q (w 0xef42a741ab84d2 0x25b22a7c6170ace 0x28ae14e86230d4a 0x24c2174c8f105d1) (w 0xacc4cd48f18552 0x266e158839c9263 0x48a013c0270769 0xbba516c11f0046))))) (q (q (q (q (w 0x1912517c2b103ee 0x1162518c4db0c4e 0x402519c0cd0932 0x15c10f4a3582d2) (w 0x28e62bb85b2946f 0x28ee1b085a90c85 0xbac1c881f11169 0xd4c1c54a3d86be)) (q (w 0xf4020821c947f 0x115c063839a9483 0xef41e84a4388b6 0xce445a8388948b) (w 0x29261a1866a948f 0x87a525c4010b91 0x8ba526c05103a2 0x2143c5816912de))) (q (q (w 0x7b45238285051e 0xce417682eb03e2 0x40a0b4c2af06a6 0x2904175821d00ae) (w 0x2a60548a348f17 0x258406a85f508bd 0x261e158898692df 0x8722bfc57f0bf5)) (q (w 0xbaa10ec219004a 0xbba51ac1f106de 0x2a520c03f0082 0x25bc28984c90982) (w 0x13aa4b0c9610766 0x25be321864102e6 0x22d2523c2b30201 0x293e1c9838b06c2)))) (q (q (q (w 0x294619f812d02a5 0xe2c1c6827f1169 0x29562fc847094a7 0x295e08186ad0109) (w 0x283c0814a598bee 0x15b44a74a5b94a6 0x159c3c5494f8756 0x236c2fb85e903ea)) (q (w 0x29623c5c1f50ace 0x1e2c2a6828f04fe 0x159c30c81f5077a 0xd4c15782ea84ff) (w 0x236e1478a368f17 0x274205813b0265 0x91412082490646 0x1840038033004a))) (q (q (w 0x5400986da80c3 0x130c00a42459066 0x19e431a4249897a 0x296604b805a8cf3) (w 0x176a52ec22d064d 0xb822edc9b30d46 0x252614d80b91292 0x9120fec1a903f9)) (q (w 0x1b6a122c8330016 0x5540a78069025a 0x10c1dd4a5f867e 0x1af602186bc8777) (w 0x24023f5c7eb11cd 0x145c46847a98f52 0x1ade06586b691a3 0x27a2473c0d7139d)))))) (q (q (q (q (q (w 0x12444ab49019342 0x24d62b1893492af 0x2662498c61b1261 0xd1444c47f98ff2) (w 0x267e2c9899e9133 0x25724c8c61b1321 0x185451a495d8c26 0x27a62b68a4c939f)) (q (w 0xa1a4a7c5fd129d 0x17f44b042878b2e 0x24fe249893e92c3 0x1ba477ca4111dd) (w 0x1dc438a406f856a 0x28d617d8a5a8e2b 0x290a0b4c2fb02d1 0xbec13f4a438c02))) (q (q (w 0x6e05d801a84ff 0x118205dc60d1405 0x183442a4a038c1e 0x28f630a8a3c90ab) (w 0x293602080430a95 0x18a431286270fd5 0x24fe30d893e8fd7 0x14b251ec2fb1479)) (q (w 0x278a2f0c5fd0bc2 0x4bc25a49e38bea 0x137c2488500896b 0x298617e82ec94b7) (w 0x146447b85b103f5 0x18442a585470bde 0x63402f815494c7 0x299e30984ea94cb)))) (q (q (q (w 0x1edc534c0290fb1 0x29b606980d514d7 0x1c0406180c514d5 0x51412882550346) (w 0x1f72535ca6d0516 0x164424f8a6d897e 0x222431a4a6f880a 0x29bc53542c38586)) (q (w 0xb0e31182c29113 0x1dba535c58f0a5d 0x13143ee476f8c56 0x29c60d381da94df) (w 0x1edc534ca6f14d1 0x29d631287e294e7 0x25742c283670fb5 0x12143f185a10b06))) (q (q (w 0x1f3c00e833114ea 0xfb428d876f0996 0x127c3ec80af096e 0xd9c26387dc86cf) (w 0x30c3a4870114da 0x29cc06980d70196 0x4f6444879f027a 0x8c412f8269071d)) (q (w 0x160434c84ca8463 0x8c41f283ed0afa 0x1f5c06b87e30292 0x4f444481430e3e) (w 0x12fc263849e827b 0x4f609e8a728287 0x1912118c1910fb9 0xac036425f8bde))))) (q (q (q (q (w 0xdf40b582cd0296 0xe3414a891a86cf 0x1dc37844cb8726 0x1606155881680ef) (w 0x293c265817d1289 0x1c062d285288d33 0x156c40bc4d30c3d 0x18942d087df12ba)) (q (w 0x50c38f87d712ea 0x1d2424283010f0a 0x1f740c883930606 0x29bc3ec8a690f6e) (w 0x16840a348898fc6 0xa541b387e3028f 0x50c44489450516 0x1edc3ee84c70322))) (q (q (w 0x1c7c3eb813d14d2 0x50e48d87e2827b 0x140c3ee4367871e 0x1f7436187e29113) (w 0x25d609e871f0fae 0x29a63eb871f0286 0x16942a9893d0fc1 0x1f8249ec5c50b92)) (q (w 0x154c292850b01be 0x24f42cc85770b8e 0x24f63cf851f0b16 0x29b644484db0fb9) (w 0x29be2c785a10b89 0x29b65378a6d093d 0x29b43ef81b91279 0x49c0a880650122)))) (q (q (q (w 0x1a4c1318873062a 0xd2c14e88870d1a 0x5241c787cf003a 0xa5409e871f0fae) (w 0x1e7c19980af14d2 0x127a49ec7b70fc6 0x17142fd80650af2 0x136c31f8443120a)) (q (w 0x10ac26f863d0c72 0x5241c787dd1102 0x30c2c082cb0fc6 0x1f5c49e80d301ae) (w 0xa5403d813d0e3e 0x29a414a839314d2 0x18f6439886a8887 0x2440a784b31111))) (q (q (w 0x29a409e844302aa 0xcc40dc8a2a9113 0x1f7426f8816927b 0x180432087d9090a) (w 0x1d240ee82d50bba 0x24f43db83030602 0x29bc2e387df0aa6 0x4405686250b42)) (q (w 0xd2c4448135093e 0x1a640a4838f0f9e 0x19404881270fc6 0x110c5328155029e) (w 0x1e7c534807b052a 0x19609e871f0fae 0x241425988810fb9 0x8243f1409180c6)))))))) (q (q (q (q (q (q (q (w 0x1c7c3eb816b0122 0x50a048c065027a 0x25d4048815100c6 0x19409e871f0fae) (w 0xc541a585d88123 0x1a341318151024e 0x50e0318366815b 0x1f5c0578887015a)) (q (w 0xa7400e828b0e3e 0x19404887b7065e 0x55200ec7cf027a 0x1c7c3eb801d0286) (w 0x7609e80650516 0x4bc2cb8591093d 0x23cc031815110ba 0xa2c09e871f0fae))) (q (q (w 0x194429801d00ca 0x117c2b489e2803b 0xfec2e140658bfa 0x18a451d40918b8e) (w 0x4f62f98a3a815b 0x720a1c2250499 0xfdc22c401d8462 0x8c61aa831e844b)) (q (w 0x8221b3c3590fa5 0x8261a2815100c6 0x4bc31683eb1245 0xf944614443867e) (w 0x54c047806c8d33 0x35422e47d3829e 0x132422b4817875a 0x165c0ef4889874a)))) (q (q (q (w 0x5ac04241df84a2 0x5428d876f0356 0x6f44ed88c900d6 0x24221833f056a) (w 0x160a461c229001e 0xdd40d582710496 0x1dbc315816b06ca 0x5447989290a36)) (q (w 0xcfc15a806b00c6 0x8a400780090886 0x92e14d89b28357 0x110c13e88c303bd) (w 0x5ac0d5800f0012 0x8a419f8321064e 0x6ac0374365856a 0x24221833f00d6))) (q (q (w 0x1b1c18f406f801e 0xdd6454810c8357 0x285c17581130201 0x44e30c81f70022) (w 0xb6a2c1c0290ffd 0x5216dc2e30b9e 0x3c00484430b22 0xb8c13e825085c7)) (q (w 0x1bc00a876f0256 0x3c00484430452 0x131c40142e3867e 0x70c1b2831902a2) (w 0x264171833f00de 0x165c1294365801e 0xcfc114806f06ca 0x1bc377425385c6))))) (q (q (q (q (w 0xd96171833f0452 0x3c1b282530355 0x1bba0d5c229067e 0x1e94377425384fa) (w 0x3c114806f0356 0x294a037c2e3067e 0x6ae19c8a0f11e6 0xb8e0da88750d5d)) (q (w 0xb821b2c56f125d 0x231a071c2a501c6 0x18f434942a58ade 0x18f62b785c68887) (w 0x104c20c82a50ff9 0x20cc3c3882e854b 0x1e3a363c4150c0a 0xd7c29442a5854a))) (q (q (w 0x1dbe0da820c8ddf 0x11e23c7c19708f1 0x15641c0882910fe 0x1e1c41785c70a52) (w 0x104c20b84191066 0xa943fe86c7082a 0x171c1458598854b 0xfa420983df0832)) (q (w 0x1bba152c2a50ffa 0xe0641984170832 0x20941efc6130c95 0x20a43c787530906) (w 0x182430f847d1066 0x154c20a83810fae 0x187a152c2a50703 0x8dc2cc43e9890a)))) (q (q (q (w 0xa9615287fc882b 0x105e06b86011491 0x1ff223cc1a304a1 0x71c4e343818702) (w 0x12c330858c8c97 0x1b1e30d898e8cc3 0xa9420984190b81 0x18044d742a58702)) (q (w 0x6a60d481fa8703 0xe7a209c0cb1375 0x10660e281d9087a 0x54a377c6011135) (w 0x1cb23a9c0d300d2 0x1acc1dc472d81d6 0x158c21283ca8d67 0x1f5e245880a8f1f))) (q (q (w 0x1ff622b803108b5 0x20962b383bd1299 0x20a615288b50411 0x934203802f02a9) (w 0x12b409a440780d6 0x1ed2256c14b02aa 0xea4522482f8666 0x16543b4405180a2)) (q (w 0xa9404243a98a22 0x20ce15288f2810b 0x257a44dc2a5121d 0xa9444748a9854a) (w 0x228e15288a2911f 0x23ba461c2a51289 0xa9413e48ef854a 0x84e152821284fb)))))) (q (q (q (q (q (w 0x16220a4c2a50291 0xa9448d4589854a 0x2416152892891e7 0x2621b8c2a506e1) (w 0xa940814099854a 0x5615280148207 0x1c323d2c2a50f49 0xa94009470d854a)) (q (w 0x2e152800a8027 0x1b0a1fac2a507e9 0xa944a946c3854a 0x246e15289d8921f) (w 0xb9a45ac2a51169 0xa944e542e7854a 0x216e152885a9247 0x28f2436c2a510d9))) (q (q (w 0xa9451a4929854a 0x25161528960927b 0x5a24a6c2a514ad 0xa9415c4169854a) (w 0x254e1528a268573 0x9224afc2a514a5 0xa942654249854a 0x82615282088997)) (q (w 0x77a4b0c2a5149d 0xa9402641df854a 0x9fe152827e809b 0x1ba129c2a504a5) (w 0xa940d5406f854a 0xa9621c87d68357 0x18343c247d7898a 0x1f64306883a92eb)))) (q (q (q (w 0x26be2d28548931f 0xba24e5c1a103f5 0x23da4ecc03f0082 0x16a404246978d2e) (w 0x191432184e913b7 0x10c23b49e386e2 0xe941224477807e 0x123c1de89350f1e)) (q (w 0x26341de848f12b6 0x283e3018607108a 0x2732513c3ad08b1 0x169441d49cd8ac6) (w 0x27d624a89f4946b 0x17421084c309fd 0x14a4312862706e2 0x122423b85a512ba))) (q (q (w 0x181440386030872 0x200426f86090fa2 0x109c1b84a3d8c0e 0x17c401f84ff0c8a) (w 0xef4247847108e6 0x1f4430288070c06 0x181c40084df0c12 0x28f651e87ff0052)) (q (w 0x2022490c2af1241 0x257251ec803147a 0x10a41f04a458b4a 0x158c5314a49852a) (w 0x23da527c3bd0b4a 0x2c37a4a538b56 0x23da52bc013002a 0x541cd4a658b4a))))) (q (q (q (q (w 0x29b61f78a698026 0x134a1d8c3b30762 0x293c41f4a7394ca 0x21244258607147a) (w 0x5400b4a758c0a 0x1be253bc0130016 0x1be60058013002a 0xd7c47b8a310b56)) (q (w 0x181430184d31086 0xe8c3c74a798c0e 0x121436283bd091e 0xf7a362c83d0172) (w 0x29cc421478f877a 0x29f624488b294f7 0x25ec21381f90109 0x1cfc283850109c2))) (q (q (w 0x181c422898d1332 0x29fe3038845091e 0x2112540c5930489 0x2a0e3bf86070fae) (w 0xa43bf819114fd 0x29d451e8a83107a 0x130c24a891e94ff 0x53419c8134923f)) (q (w 0x130c15c4a8382aa 0x2ac38789fb102a 0xd641b080ff111e 0x17f4493835f06c6) (w 0x122426f88dd08ee 0xae620d84fe8157 0x181c302892714f5 0x1f6421c80aa94f7)))) (q (q (q (w 0x29d453d8a7e8157 0x22040424a7b947a 0x134c38f84df111e 0x29ec1af836306c2) (w 0x182451e8a7514fe 0x29e4261883494f7 0xd7c0554a798c0e 0x29ec0148a79124e)) (q (w 0x29fc08382bb0c06 0x2ae3048a3d14ea 0x1be42ef85ef133d 0x29fc05586270c4a) (w 0x64449d4a798c0e 0x18142d2893b8efa 0x29fc53c84df0a52 0x117253dca3d14ea))) (q (q (w 0x12241d88a8592a6 0x1dd2543c4c3098a 0xa4543823f098e 0x41c15d8a7914f6) (w 0x18942f885df14ea 0x29e653f80ab0c4e 0x10843ec80290a05 0x127c042888f14fa)) (q (w 0xd8c1b084d30e3e 0x189c53c863906be 0x29fc30480ab0c4a 0x29d2055ca75147a) (w 0x156c0da898d0d8a 0x181c42280ab109e 0x294a210ca75141e 0x89428346398c4a))))))) (q (q (q (q (q (q (w 0x137c24482b8844b 0x149417386888573 0x107c43986911152 0x29cc34985f30b4a) (w 0x6d42e585cf0582 0x134c31c86f90ab6 0x180c51886051086 0x64448f42e78c0e)) (q (w 0x210c31c86f90eee 0x18143018a3109a6 0xae44a945cb8c0e 0x189438788bf0322) (w 0xaec2e589270912 0xae63018a31020e 0x210441a80b905cd 0x137c38042e78c0e))) (q (q (w 0x2ac15c82e70d13 0x24ec53a8a3d0842 0x108430282b905ce 0x2ae51e8a750156) (w 0x223c15cc88111e5 0x1824269871f09be 0x1084055835f06c2 0x20d2055ca3d14ea)) (q (w 0x22ba173c6070b96 0x9240058013073a 0x28d4124c4c30912 0x137c49385290c4a) (w 0x18143018a3105ce 0x16ac32042e78052 0x12f42e5c2490c4a 0x134c3f087d909be)))) (q (q (q (w 0x182401482e706be 0x29d421080ab0c0a 0x1e62055ca3d0c06 0x181c3c98605149e) (w 0x2ae055879b147a 0x2222173c2b31335 0x2022210c4390916 0x2634303884504fe)) (q (w 0x9fe055873f1332 0x153a348c12f14ed 0x2a362c5a503ea 0x17dc28c844d00a2) (w 0x153446884e50c6e 0x159c2a7847708e2 0x122c4128903077a 0x20043e881f50872))) (q (q (w 0x18143038609100e 0x14613f80ab0c06 0x7d42a6821d05cd 0x181c421421d8bee) (w 0x1043c544778c0a 0x1f920b4c2fb02d2 0xaec31487019372 0x20fc36287dc8eef)) (q (w 0x181413f80ab1092 0x1fb2362c6090c0e 0xcbc3f7478b865e 0x222600e8766904b) (w 0x22a600680050de9 0x1c02457c6071001 0xda449347018576 0x20243bb88af0e02))))) (q (q (q (q (w 0x18243e847018d8a 0x145c2a847018e02 0x23a42a645ab8b56 0x15362478567077a) (w 0x1c8443189390109 0x29342a485ef084a 0x1dde2d285670c06 0x1b12124c4bd0491)) (q (w 0x202405581f50eee 0x154435e85488eef 0x153626f854c8d7b 0x1b1430189f509a5) (w 0x127a474c7771332 0x256c46883cb0836 0xe8c2478567077a 0x249434a865b1316))) (q (q (w 0x182426987d9090a 0x180c3bb899911d2 0x1b1405585cd0b9e 0x12dc36445cd8e02) (w 0x20ec05c8485089e 0x11dc4c6860500a2 0x14636287010b9a 0xd7c17d868f0c89)) (q (w 0x1314387444f83ea 0x14a22e6c4890322 0x138c523468f91e6 0xbec22782e905d6) (w 0x1e3a380c1f506be 0xa3c3884777891e 0xa3e4e7894d111e 0x1c06301870109a5)))) (q (q (q (w 0x1c0426f844f0eed 0x9fc05581070c06 0xa3a227c0510d8a 0x19144c385f31152) (w 0x1f8426f835f05f6 0x182413f844f08ee 0x2ac36280510c0a 0x139432240518c06)) (q (w 0x9fe4cf800a8157 0x84a147c0550109 0x1412109ca4106e2 0x17c44f18425032a) (w 0x3dc24884df08ea 0x1b164878856889f 0x1b7225ac4fb0969 0x13ee0058013002a))) (q (q (w 0x1c0a0c3c1870109 0x139432047018026 0x3dc48b47778c4e 0x64c0c080848f1f) (w 0x22a63148a0490af 0x1c1402a826f0109 0x9be288855f12f6 0x2542afc4e90109)) (q (w 0x1922382c3910c8a 0x189c05546498c4a 0x17cc07989088157 0x37a474ca651186) (w 0x7d417449098852 0x2f43bf491785fe 0x248c17382ef0ff2 0x266407b860305fa)))))) (q (q (w 0x1443af8607108a 0xd744ab86ac923f 0x1cfc13746ad85fa 0x47c48f86ad0246) (w 0x202407b82fd145a 0x1443af8607108a 0x23b4147426f9332 0x1a4c32c820d03c2)) (q (w 0x213c2ad81b50582 0x173c48f86ad04de 0x2bc09180450e7e 0x211407b8a2d023e) (w 0x266440482fd0c0e 0x137c0510ebe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(13,26599504347338682325344261),(14,869298094390616118),(15,294108573712227039661619953739796023420487598172479504),(19,1026937276964839561),(20,14831755317),(27,1261056275853246471),(36,93997192591342451443310612),(37,1188963496839159812),(38,869292046204256390),(40,7986389017),(45,756688309946753156),(46,128657491853504),(48,22838394147670992534588661047346903572227323732101),(50,8707894648066151055508),(55,102815948365981),(59,13540261456164526620678),(66,95668115996806),(72,130857454641328),(76,105015240040582),(84,117658147291287),(85,1148553159608295614),(86,1148553157863235759),(89,118780098020886115820675078),(91,73752777004220180550033565),(93,272378244514438206082985115689),(111,140203236393136),(113,11437512780695071825939),(119,10256777031044749778962),(127,819742003801809042),(128,963857191877664914),(129,869299743725060230),(130,117659959255191),(136,217895582757101217208311382024),(137,571992982691782074273155522718),(139,12482740282),(152,8080516166485946712196),(158,1148553157863170223),(159,1044956624082018502),(161,56826007564026570526187660),(163,1148547112696791199),(164,9408708775135029731462),(171,2810137),(180,9076667381809801404573),(188,2877899259225504350214),(195,6420192104062886551686),(197,9408708775136103604384),(205,77078097798434753948926102),(212,819750801170038951),(213,7121285486748617646214),(234,1044961020786155693),(239,539798683283568282616250826892),(249,134705677983913),(253,819750800968704162),(254,1035923583283822759),(255,156),(256,1148541614467563670),(260,5172559200885515615945678212251782),(265,631423775762676315617599103120),(270,609136625549169268745078964393),(274,68010194893609954538946708),(277,8670816488142069334179),(280,7121289991997915218074),(282,465521676315952699018382164108),(286,9224227824150619988131),(287,1053962173800874068),(290,139653681987788),(292,74357571995958167096451285),(293,11437373172956055117849),(297,61964385010237664622903430),(303,1148553160145223870),(305,3383611),(306,6980165720),(311,76775312914156494835327017),(318,97318390186118),(319,9003065076192315654277),(323,7564011842069960360093),(326,130855642439825),(327,783713206849839238),(335,14647012061241271173124),(338,125908847091925),(348,631417430304242529850384187526),(353,32644391600752967066877972),(358,846777897163456660),(359,9002880406064719110308),(363,11437445230550093021225),(365,1396149973036613654),(369,32644797613770723155132457),(371,109413689352324),(372,855785096552431766),(376,103367511405016791560798230),(386,101716973527080),(388,869298093987987519),(399,855787295844155546),(402,477901681393104261213775462552),(404,130857723273424),(424,23576378033472625478598662),(434,869294245227577508),(435,9408708775686597656746),(440,1148522920622030982),(442,11400484171913575448596),(448,7859159753297432559773),(458,21878325319),(459,14647120165776485146642),(461,887298196832829572),(462,109412279795844),(463,950348591616016516),(464,1022406185653944452),(468,1044962122512638125),(472,1053968221517553861),(474,1026937276964839556),(476,21878194247),(477,15436792007),(479,89070240825423),(482,9076793500193768792262),(483,9076798001593969721481),(494,1062977070777794724),(495,77077323008161509486805144),(496,8560284665580145475760),(499,123158255886519),(500,64878166056985),(501,986391134744920196),(503,128657491853447),(505,65305221574669726230795419363173744660),(506,7121289989799294533766),(515,507612242114560930430376452229),(521,7121271974300132548761),(522,1067481769849749549),(523,959372835784401053),(524,8449568168490229342342),(528,1098996520874254493),(534,631421359829687645951894233222),(539,125909182455981),(545,1391671665398423588),(546,9261373514976482222230),(548,55531243233321),(550,619044377583409274917980520580),(551,77078097811945000927436934),(552,73753035317186206864400548),(556,990910679573102740),(560,64878166073369),(564,103367511432038939215175750),(569,999917878962077846),(571,15436791927),(572,71333560125763489346379916),(590,56825896815999337094086801),(591,1053962173263822902),(597,1148553159742546110),(598,465521675725584822268471689356),(602,36890519250726862565056394988616843398),(613,9408708775686396182662),(614,65289927187904618030112904),(617,14362787959),(619,192420910940190),(629,1008928926708973726),(630,1144037465621479582),(631,1144036915530088606),(637,1053967671761666148),(638,15237560108916392214578),(646,255045572327589054522597621764),(647,70126220906306276112539801),(654,1053968771944571045),(656,7121289985950198505625),(660,140203706269886),(664,123159665344601),(666,11363464595622852927529),(670,108203214782563847118823462),(677,1071984270166769830),(678,77078097838972098397413542),(679,1071983719336976550),(687,9408843898517953052806),(688,9076870067985375895718),(703,75566940623008305008754866),(704,819754649997312054),(705,121510263521333),(708,9408852909017017884806),(710,14610172612439680614406),(718,201218077835310),(725,9408947492308324499622),(726,11400556238304780271652),(727,9408965512754416304303),(728,1148555359436677295),(729,1144045712696983726),(741,5172623585254272482700431527174357),(742,9408852905719825440925),(744,257507548283359593711190442004),(745,1148547111555825837),(746,11437445230550093045801),(748,869299193298288797),(749,2474746155116667824822939088732185),(752,71335183677956398759051412),(755,32644834507276463230066724),(792,123155503587413),(796,1148547113099468983),(798,130855843791017),(803,14794640053176776130566),(804,1148553160682168510),(805,7121289988699246108820),(806,14647012050793696116740),(807,1582191373794443236556237485244420),(808,14351918195407746891782),(809,15089733908562725355524),(810,15089787958356128956422),(811,93393504530379917767442468),(812,3481897),(813,3514709),(814,3547417),(816,193132549882357630730099539972),(817,1053962173263708200),(818,15385134061506068627506),(819,2150158270771006118235229424582662),(820,3481959),(821,9002880406064719110292),(822,3514711),(823,1148547662922703024),(825,13134550210374361522217),(826,1044961020786090148),(827,3514649),(828,1607852144429072444),(830,1053962173263806516),(834,1071986468787331217),(835,3547433),(836,1148544913673740478),(837,3481901),(839,9408911456361929375878),(840,8634085144975337824411),(843,77078245241767559188373638),(844,129207650459804),(846,130856716443824),(849,3547447),(850,93394020850040255082283034),(851,3416379),(853,1148539964797468849),(855,13134568225872584024105),(857,26642923591),(858,3318087),(859,815240603533221912),(860,32644834507276463230050340),(861,117657945448533),(862,74357719596934553090203814),(863,869299743725289516),(864,3416405),(865,631417430230333954716138209414),(866,69822255308815611099938950),(867,7932955736791659724953),(868,140202833838295),(870,774708206148550700),(873,756693807639068712),(877,139648849559684),(878,1026909785281298532),(880,3416421),(881,123709958095008),(883,74356870862036485904154771),(885,89070912028804),(887,7859159751647963676829),(890,1035916984536039526),(891,302076110149711844191169101844),(892,1053962173935091798),(893,810737003167514676),(894,105563989098628),(895,12617996332616766644249),(896,70730204146695338711875608),(897,729666712316706840),(898,347129557624230646406555369272134771744902),(899,3416445),(900,954852191243370580),(902,869292046472691846),(903,9408852908468806017184),(904,9408708773487305949344),(905,8043699256027015127211),(906,47152018080079915230937104),(907,11363577188362718978073),(912,140204511649951),(914,65894279507321682803384404),(916,11437512784544503603238),(918,292180146544152111757304176665),(923,564532698138107373520033136656),(935,1130522268021588116),(937,66497856869822970247463045),(944,74357129233564152391524505),(948,1062977070778040533),(950,140204243247326),(951,89464348029142592689324040),(953,121506639339669),(955,1148553160883396823),(957,131403183644834),(963,140203236565190),(965,954865381221572661),(967,74356870875548934120857753),(978,58337570675921678262050950),(980,1053962173263740972),(990,9408708775686597656730),(992,2941237),(1001,544755279439118144216222564484),(1003,1031448024156119197),(1011,959370087072440467),(1013,140204578537530),(1020,1144006124372000887),(1022,9003002018649834406021),(1029,1031445275444158674),(1030,792721505616273548),(1032,1148520721598988442),(1034,75566940582470409327886514),(1035,9002984002601855721605),(1036,2548021),(1037,123159664853081),(1038,7895936130260004798553),(1040,11437512782895235981337),(1042,963872580610531381),(1044,5172559200885552567980620787171462),(1046,127008962683044),(1047,139649519951925),(1049,869299743993495686),(1065,869299194305028256),(1066,886458763938104537795170590761),(1067,869290396399902854),(1068,8301904132362797949085),(1069,9408965504504119541894),(1070,584365431650461100515561529484),(1071,15637332056),(1072,3416373),(1073,1071984269763879057),(1074,3449141),(1075,1062977070509195409),(1076,130857454805168),(1077,1603340847884836900),(1078,631420754960805335682658869382),(1079,64878166073429),(1080,1387141674270367764),(1081,3481957),(1082,1607818055877279780),(1083,1026915284316102803),(1084,1044952224827121797),(1085,3383607),(1086,3383655),(1087,14563590248),(1088,1013431976714305681),(1089,9003002018649834406093),(1090,584378427639960483573290868876),(1091,169328750534676),(1092,106115490037814),(1093,36876222409330266118463508),(1094,11363649245956488470569),(1095,1013416030708703366),(1096,11363649245956354228269),(1097,123709823656089),(1098,101166412513425),(1099,11363464594523139973161),(1100,8707732492637753811089),(1101,619026846056096037842839535750),(1102,869299193029845145),(1103,6004197429661833059733218861064230),(1104,1013430876934242449),(1105,1013405584475758726),(1106,57430913249740898260172950),(1107,9408965512753543913655),(1108,9408695264887715373203),(1109,26297272793356932942602248),(1110,465557787926264815280205399265674623598614),(1111,14362869879),(1112,3547445),(1113,9261278953679904940192),(1114,869290396399935622),(1115,886400735498763035597200613417),(1116,3449143),(1117,567045152502920110435027959940),(1118,6980034645),(1119,1130524467246309524),(1120,9003002018649834405957),(1121,106114751643782),(1122,2393542227302386202213211216969736),(1123,1071984268623225001),(1124,56523776100114064710279313),(1125,128105185050676),(1126,125359359328361),(1127,837758600931737658),(1128,1148547113166889158),(1129,123709823819936),(1130,9003033546046450606276),(1131,1044958823105216648),(1132,11879653420),(1133,8560158546095726952593),(1134,9408839395470833500310),(1135,129757943177392),(1136,56830784998207272559928974162472091673),(1137,1531271707766587412),(1138,9003002020299303198868),(1139,815240603533221972),(1140,631419242622898660433909194886),(1141,11363649243207575085076),(1142,7121271975400382447766),(1143,74355727132375418508853392),(1144,9224227823600461521050),(1145,1148524020670529670),(1146,70125667260751747770007684),(1147,1148555359906439351),(1148,13135108706756270260260),(1149,1387138925356941332),(1150,1044961022799683748),(1151,74357719601440902033899735),(1152,106115556081708),(1153,1040450275608289427),(1154,1148522920890466438),(1155,1108014716520554662),(1156,140203236130961),(1157,73751411787513495148585108),(1158,9003074085041173471428),(1159,97318121750662),(1160,9002857885867424587923),(1161,8449478083853298245780),(1162,9002857885867424719011),(1163,8523251546599669833878),(1164,8560118009301034098824),(1165,77076142272406910624071814),(1166,123709823385753),(1168,9408947465916891193494),(1170,11363577188362316300313),(1171,1148555359034204350),(1172,631407757458650414535966695558),(1173,869298094524932256),(1174,9408708773487305965718),(1175,8560158544446459527332),(1176,968375087236694163),(1177,1040453574143393942),(1178,15772475607),(1179,10805813401),(1180,1148545462288375977),(1182,7121289989798489202822),(1183,1040449725516931225),(1184,1013431976714674336),(1185,107598382910851808959569961),(1186,8560320691625230835845),(1187,1148544911861596326),(1188,292179540974397115527594188822),(1189,8449581680390569140357),(1190,532372554352735999789439778950),(1191,1062978720045375657),(1192,1099007517265797316),(1194,9003002020299303198916),(1196,9076798003793396162758),(1198,1148555359906701527),(1199,58337681405931763667280006),(1200,77076142290422958602297478),(1201,75566940622992358264578211),(1202,73752924596188818204934349),(1203,869299193029795985),(1204,13208332683067693391913),(1205,30830486412029406969200646),(1206,1387137825644060708),(1207,77078245480485829914345686),(1208,3383639),(1209,11363577188362316185625),(1210,819747499144962088),(1211,9408852908468738850976),(1212,89464311135655545251635236),(1213,127008962699430),(1214,74356870835014338048475289),(1215,9408938480160462266546),(1216,1387141124380270633),(1217,940942028239799860733904650276),(1218,71334187369106840803901597),(1220,129756332163241),(1222,17047535735),(1223,1035944474742546516),(1224,7969961829224420925593),(1225,71334777741484990446018724),(1226,32644797613767974040444964),(1227,6980042807),(1228,17047142519),(1230,123157450342549),(1231,134155788370125),(1232,106115557138476),(1233,74357461157846844609806505),(1234,64878099079256),(1235,129757943013552),(1236,1004422576154566802),(1237,123157987369004),(1238,11437445230550361497641),(1239,9408947490659057287334),(1240,869295894964731967),(1241,11437373172956055093273),(1242,1387138925357015076),(1243,12544339963460102823956),(1245,7121271974300132548756),(1246,65289853454974268908798100),(1247,9113790571682373214404),(1248,11437512780696078565398),(1249,9002853380617992962196),(1250,15053020595190753755202),(1251,7121289988698977632404),(1252,130857387352227),(1253,819750800968704165),(1254,140203236540614),(1255,9408668240540568248489),(1256,8560118009301034123417),(1257,66497856833785376866992273),(1258,954869236559683668),(1259,8560118009301034123409),(1260,104465954168967),(1261,1148549307223376006),(1262,139652741988438),(1263,1071986469257142469),(1264,12953559221),(1265,77078245480473182778556550),(1266,869299193969451168),(1267,119686534117683002794442758),(1268,1031425481550143621),(1269,9408852906269715611846),(1270,1013431976379154592),(1271,123158255869996),(1272,28412966877252667945926681),(1273,869295895300382880),(1275,8560320693277451124884),(1276,7859155248048000762009),(1277,9408852907919050186912),(1278,869299193499615293),(1279,1013428677710028960),(1280,2941239),(1281,57180443566105),(1282,9224227824150619857043),(1283,9003002018649834152084),(1284,2393557092557860895820887300947988),(1285,8707908163812835106949),(1286,11400637341584805478450),(1288,75566940623006105717063858),(1289,9003002018649968648388),(1290,1026942225304035460),(1291,1040435979809480854),(1292,9002880403315805757604),(1293,8375794705194437501081),(1294,9113790569483148492948),(1295,1148555359705112759),(1296,940902440125317356204613009468),(1297,9408708775686396371120),(1298,4949358608175768619530508869763220),(1299,990910679572709509),(1300,767592343199765657278839406633),(1301,18740564079057115447328794),(1302,7969822190145161576581),(1303,9076838516946373992598),(1305,990909029164490905),(1307,8560118009301034107025),(1308,1144045712898310318),(1309,1148555360443310255),(1311,7121289991998519304368),(1312,1107986675685277831),(1313,544758907139085341769740632196),(1314,1148555359436939479),(1316,8560284665580145352849),(1317,1044949476518174896),(1319,1148544913002471592),(1320,66497819940297229112336524),(1322,9076798002144061472947),(1323,1053968771273293926),(1324,941344691298836612),(1325,9408852908468738457753),(1326,75566534542408513138040986),(1327,628940037776913479627451900052),(1328,74356059205296692592320662),(1329,77077802695573816066187432),(1330,1148555359436677303),(1331,9408951989860101210270),(1332,8634058123378244501636),(1333,9003069581441411858596),(1334,1053962173263945860),(1335,1148547112965374128),(1336,8375632551966338752644),(1339,128657894621388),(1344,1144044613185347802),(1345,4462669912997070385232758757802124),(1346,332154474455812797205619935741225945235608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480544,get4 s2480544 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480544 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c48b80530205 0x3dc39f812304de 0x202417e8607108a 0x124c4cc80510ebe) (w 0x1443af8607108a 0x215c0fc88ec84df 0x9bc40482c185fa 0x1cfc303884501ee)) (q (w 0x9be4cc80510ebe 0x2732356c0510e99 0x23b613783bd1436 0x1f4248fc0cd03fd) (w 0x181c400860911da 0x17c452246ad8d5a 0x189c00a48ed91ba 0x124c3a649238c4a))) (q (q (w 0x1ab645786ad00a2 0x1c0600580150e01 0xd240d880c90d99 0x13a4057870d0ba2) (w 0x1c1432282750236 0x7840fc838d0722 0xba416085f30566 0x3dc3c78a61142e)) (q (w 0x180c1af82fd13b2 0x1ab413782bb0b9e 0x20fc02887590c3a 0xb0630487dd0c0e) (w 0x27640cb88e90721 0x27ec2e545cf85fa 0x65c38780290fb2 0x134c3a484df0922)))) (q (q (q (w 0xb0430480510c06 0x1d5a2e5c6ad04de 0x172c1af85cf0d12 0x181c02886ad0582) (w 0x17e449f42c184de 0x1e2417f81f505de 0x181c301880101ee 0x13944ac42ef8582)) (q (w 0x23441e983f7093e 0xef402c85670a1e 0x157c32243f78926 0x157e303883e8a1f) (w 0x3dc1af89170f29 0x1442af875905de 0x1e12177c2c104de 0xbbc269874907ee))) (q (q (w 0x9bc30480510c06 0x124447642ef8582 0x1d0c3c980f709be 0xb04137860700a2) (w 0x17dc10943f785de 0x16942b286bd10c6 0x180c3ab82ff03ea 0xbbc137860700a2)) (q (w 0x7d42a6455f87ee 0x9bc17783f70abe 0x1d8404243f78c06 0x218c29485f104da) (w 0x16942b28a450a9a 0x1e1438f849109be 0xbbc1fb84d30e92 0x144301826f0582))))) (q (q (q (q (w 0x3343be426d8c12 0x10e42fe83ab08ba 0x10c22740cd891a 0x1f8407b84df08e6) (w 0x1d7423b84910c12 0x21244c6860300a2 0x28ba028c26d0c0a 0x1a4384426d8c32)) (q (w 0xec178872e84df 0x10344b540398072 0xbbe06486fa8583 0xfde256816b0295) (w 0x212227c27d04a9 0x11de006812d093a 0x7f2147c03d051d 0x71400b41fd84ce))) (q (q (w 0x5ec0c344ad83b2 0x32405e801682f7 0x6fc0e680168193 0x15bc4878918830f) (w 0x17e41738990839b 0x47c04988ee85cf 0x24e30d80f70242 0x4861d585690795)) (q (w 0x153628585570ce5 0x157e2b7842907a5 0x1641d5856d07a1 0x7640e286d28b97) (w 0x18762f68a548b9f 0x14f2339c1d305a9 0x2974009453d83ca 0x11ca15bc2b7025a)))) (q (q (q (w 0x5ac099447381ea 0x22ea0b5c321064e 0x106422e4327819e 0xc8220cc3ab105a) (w 0x3ec23a46898552 0x18644d140fb8882 0x10bc23f844a8d5b 0x173e0e785ce8d7b)) (q (w 0x126c02c856f11ad 0xbbe05e82ee8d9b 0x21230bc61711fd 0x1bee2b7890f146e) (w 0x243c37d81f10431 0x18ac00947058ade 0x12fc26382b7856e 0x1e3e3168a048ec3))) (q (q (w 0x1d860968761029d 0x2492431c1d31385 0x186c4be48af8536 0xa8615082be91a3) (w 0x6a22c0c2a70b01 0xc0c20941a984ce 0x104e1a0864a84cf 0x19222d5c6110b55)) (q (w 0x185449046498c22 0x1dde30987768c97 0xbba07dc61b01f5 0x14439440cb8196) (w 0x761a1801c85df 0x1d4a1d4c55d0751 0x17f42284729868e 0xade19f82b688a3)))))) (q (q (q (q (q (w 0xb022afc0570abd 0xcbc161403b8076 0xb0e02889488583 0x1cb2089c2b10225) (w 0x130c11242b18c1e 0x8762f6821c844b 0x14f2109c2ff0425 0xcfc3b0453d8aae)) (q (w 0x1d4e028861e8e5b 0x297a3b0c3311455 0xbf447448d780de 0x23b630a89e291d3) (w 0x106223bc33f08ed 0x155c30f44198bfa 0x176e30785da91df 0x84a030c07b00c1))) (q (q (w 0x183429e42138c2a 0x183630288ee8a7b 0xf32030c3e300c1 0x5422648ef851e) (w 0x1a9c18a444d8016 0x144c2c7876891ff 0x223440c85d4922f 0x24ee019839a9243)) (q (w 0x27da067c0cf144d 0x15b4193c8fd064e 0x144c535493f8756 0x252603788e68a27) (w 0x5a4a9c7fd1485 0x5524abc0c501aa 0x31c00b495981aa 0x164c296495b81b2)))) (q (q (q (w 0xcf619e86ee92d7 0xcf240ac62b1029 0x164c1ee433d8552 0x261e45882c492fb) (w 0x16c012802313ed 0xeac1e883cb012e 0x115c1d28a6c804b 0x79c32740978ffa)) (q (w 0x193e16e82df03d2 0x1c0e00680050e05 0x25b23fec3a712f9 0xa7e326829f035e) (w 0x25f614e8a0d110d 0x1403481d3089d 0x294403582b6889f 0x26463158a5c9317))) (q (q (w 0x249a4cdc0570139 0x1dec32149278c52 0x203c39786668ef7 0x203e2cb844e8ccf) (w 0x266a339c0d30ce5 0x138c4ed499b921e 0x208a4d1c6450c86 0x28224dcc40d08d2)) (q (w 0x25c437f49db81d6 0xdd24fac68d13c7 0x2e4457848101d6 0x199e411866686eb) (w 0x118c01c8157006d 0x103c4dc40378902 0x5b425984ea82af 0x1132502c81109d7))))) (q (q (q (q (w 0x10c4225444d8026 0x112e2ac861e8863 0x2502226c3ef0899 0x2cc1f94941898e) (w 0x15d40cf84d70daa 0xca2059c4a502b6 0xe4059415b8b26 0x1b043368313062a)) (q (w 0x1a8420783990d4e 0xb7c4f885db0d36 0x10bc23180eb0546 0xbaa01cc6230902) (w 0x183c01c40b386d2 0x1f2c15887e08073 0x109426f89ec833f 0xca6312867c8563))) (q (q (w 0x25f21ccc4e70c89 0x15c1e743f38c46 0xa6c14e87ce894b 0x18541b889a289cf) (w 0x15d6214898886e3 0x26920cfc19f1085 0x139423a45db890a 0x23c0a7443f887e)) (q (w 0x12fc1f7408f82a6 0xdbc1794153898e 0x212307c61503e2 0x1b6a336c88500c6) (w 0x2202069c0d30186 0x130453b46a18c7e 0x70410c46c18992 0x1f3e1d8896a8dab)))) (q (q (q (w 0x1b9a442c9870dd9 0x164400546e78566 0x18a43bd881092d7 0x924364477b8c2a) (w 0x204626f86130eda 0x1de20880770b39 0x205415284c10899 0x2da4bec4210872)) (q (w 0x2de21c84890c02 0x261e15382f505d5 0x6860d081a505d5 0x223c1b885f3139d) (w 0x69614887110332 0x1bd436e860d0da5 0x26263128a108da7 0x4024d1c8cd0c3d))) (q (q (w 0x7641ce410182c6 0x258a4e7c82d038a 0x189453b49639246 0x1bd42aa86dc93db) (w 0x283619887e49413 0x189c31280130269 0x7764b181dc941f 0x1e22508c3ab08bd)) (q (w 0x289e40287a30366 0x28ae1f183ed0b31 0x26ba517c4891425 0x28c62b289af8c22) (w 0x8c251ac08b0edd 0x8c619f88b5044e 0x28de11687a504a1 0xd64479805f07ed))))))) (q (q (q (q (q (q (w 0xcb415e405f800e 0x25b2196c29d0372 0x6c414d81e50b5a 0x2ce30a80b287ef) (w 0x10e421e83ad1039 0x16b623e845b08b2 0x289a51ec62b0bf5 0x242a4e1c1ad1386)) (q (w 0x2240bc490b8556 0x291e26f876c948b 0x25a27ec62309f9 0x16ba04bc5f50a36) (w 0xe94534451b8c4a 0x139c15e45af875a 0x26fe2ee89be89cf 0x190a526c08b00ed))) (q (q (w 0x1a122bfc6250afe 0x3ba350c8f30d42 0x3be17082dd02ba 0xe4233cc58b0cf1) (w 0x64c4194a519186 0x1532529c3930716 0x87435646798cf2 0x100c1da421d8aca)) (q (w 0x12cc4d4402d805a 0x2c605882a08acb 0x260a150c5690ed1 0x2a12356c6e10e0e) (w 0x26a62618983897a 0x92626f8a470491 0x291e2c785930015 0x295a52ac5a9111d)))) (q (q (q (w 0x54252ec6270c4a 0x1df252fc33f0462 0x1a44ac4a69898a 0x1bd4062872c92b3) (w 0x644262806f12b2 0x201c3d9877d0fea 0x3161958333065e 0x223a05bc0b70ef9)) (q (w 0xd7c1c5838d0506 0xbd439d88511092 0xd0c3be46f5900e 0x1bd640386f50e5b) (w 0x2566461817d0ef9 0x190a535c0d90599 0x25641c54a6d8c26 0x1df24acc38d0e76))) (q (q (w 0xd644284a738322 0x132a53ac6230fea 0x1cec4288361111e 0x1b224acc9591092) (w 0xf7a2c4c2b10b12 0x136c52b43df8912 0x1a8444085930b1e 0xdee39d837b11e6)) (q (w 0x13de27b84e314a1 0x43a12fc5e904bd 0x129c2684205840a 0x1a8639689588bd3) (w 0x20ea396c359124d 0x120c2428843016e 0x2de35083030eba 0x220639d858910a1))))) (q (q (q (q (w 0x1ecc198863f1441 0x171c4268585086e 0x187c2a9855b10ce 0xa8c4d9869b0e0e) (w 0xd6447987f50856 0xdf41bf8a7510a2 0x18243cc873b0696 0x109424a81208857)) (q (w 0x131c0a38a56924f 0xe3c36188c3097e 0x10ac39d83430322 0x1d7405b88811086) (w 0x1f8435083010606 0x2de428877d0dea 0x2122215c2a906cd 0x1b343cc40b7816e))) (q (q (w 0x2dc40346a18ab6 0xeac24c8326816f 0x89c09c8250864f 0x1b5237ac8b50462) (w 0x4f410941ed83da 0x1c4430a896710ae 0x15d209ec2fb0522 0x1f42b785c71472)) (q (w 0x23cc287407d8852 0xa5441942138c26 0xaf2287c38d0726 0x20ca15ec29d065e) (w 0x1b561c9838d0512 0x133209bc1370461 0xc1c10f44cd8926 0x4bc3e9488180b2)))) (q (q (q (w 0x172e24c85ca8fa7 0xc1c02c84930249 0x22cc52e49598312 0x6ac3fa48b39092) (w 0x1f2c39d832f0efa 0x223c4d84a21816e 0x1b240d28939033e 0xa44212856f10a2)) (q (w 0x1f2c01488490e76 0x1d744038a21016e 0x6ac3be419f9076 0xcb442641ab8e76) (w 0xd14430837b0f66 0x26cc3be869b098a 0xe443f088430696 0xa440d288110996))) (q (q (w 0x1d74424873b10a2 0x6ac3fa829d033e 0x212453980b70f96 0x1624421419f900e) (w 0x1cec30f848310a2 0x1f2c3ae884900a2 0x156c0d5c807016e 0x1b260cf8799109a)) (q (w 0x130c25e891714ad 0x249c1d583bb145e 0x1b2442481ab0aa6 0x13da0d5c6c90bfa) (w 0xf2c28184cb06f6 0x238c3be83a30322 0x1a541dd88430cb6 0xccc42889730b12)))))) (q (q (q (q (q (w 0x154c05c873b0052 0x10dc3d981b1084a 0x187c2ad884d1092 0x20ec403848500a2) (w 0x2dc3e5875d0356 0x1b8a0cfc19f0f32 0x223c434838f0c7e 0x10943cc89390522)) (q (w 0x187c2a9855b10a2 0x121442480510e76 0x1d744268029100e 0x266a0d5c0b70f96) (w 0x15dc0428a570812 0x1e6449c84db09c6 0x237c21286e310d2 0x187c2a9855b10a2))) (q (q (w 0x121442480510e76 0x2dc3e5884d0052 0x67c0d58383070a 0x1b8a0d5c75d100e) (w 0x21b452b837b89b6 0x170c20f88f30b42 0x212439d85c910ce 0x187c2a98029100e)) (q (w 0x1f2c0288851090a 0x1b8a1c2c75d016e 0xae227bc52914aa 0x295c26d84f706fe) (w 0x212439d85930b1e 0x6ac0148807033e 0x6ae05b87cb10a2 0xe0c1be83870d85)))) (q (q (q (w 0xa442881ab070a 0x1f2c424873b100e 0x16ca0cfc19f016e 0x234c41d41ab84e2) (w 0x212215cc849033e 0x67e0cf883b14d2 0x21240cf8a730571 0x1ae444b419f900e)) (q (w 0xeea15cc58b0cae 0x67c42486a10562 0x67c44988068707 0x13de01483859092) (w 0x16ce42486cd033d 0x1af435cc4b71125 0x67c42486950cb6 0xccc16246bd900e))) (q (q (w 0x16cc3cc81b10d7a 0x2dc3e584630776 0x23cc0a388c28b67 0x163c2d086850b86) (w 0x21444fd89ff14ae 0x125c40381970e76 0x20ec2b4819f1092 0x92438741478b66)) (q (w 0x67a124c8510c26 0x296c42840cd819a 0x65c05b87cb0052 0x16ce424819f100e) (w 0x51c42180cd1076 0x16cc124883a819b 0x67c40381970922 0x1ae432b41479092))))) (q (q (q (q (w 0x168447b87e1136a 0xe0c4fd89ff14ae 0x3142c588511166 0x1f2c0dc8807032e) (w 0x67c4248497016e 0x22f441d40c5909a 0xeec3508843018a 0x334426819f028e)) (q (w 0x249c06240cd9092 0x295c2d0895d0776 0x89442888b313f6 0x67c4038197092e) (w 0x31606680af1092 0x1f2c06284f71075 0x1a1434740c5816e 0x295c2d08591085a))) (q (q (w 0xa441d84bd0986 0x1f2c39d8851070a 0x1ecc4038849016e 0xe435b40b7818a) (w 0x1cfa01cc14f11ce 0x21ec4d987310b9a 0x1b6c1af8200818b 0x1401f800d0e6a)) (q (w 0x1cfa066c71f001e 0x51e17e82e906be 0x1400680cd0df9 0xbd452040cd801e) (w 0x67e38f80050b02 0x2dc30f85590e31 0x10401f81468403 0x1c642ac8752828f)))) (q (q (q (w 0x27644a382fb016e 0x51c40e86db06be 0x334391819f0e3a 0x1040078005001a) (w 0x1cfa066c71f0086 0x33638f80cd0c2a 0xfba0a3c291071d 0x5540a7806b025e)) (q (w 0x32c181811a833f 0xf4007803f0e3a 0x12e4218403d8312 0xe34142830a807f) (w 0x291408740cb871e 0xd63938035021a 0x1b4a08dc33f033d 0x251c14885bb0a5a))) (q (q (w 0x17dc2f285ed0c86 0x18a41b38359071e 0x1040078005001a 0x11f439f83390086) (w 0x10241fe84030a0e 0x1c8c19c815500da 0x3c1178079000a 0x15644cb40818102)) (q (w 0xa442b585c8833f 0x1e1c05b819f0e32 0x2822112c0cd0086 0x265c14885530cde) (w 0x89439c84490e32 0x141c0a6847d0812 0x1fc1f1841f026a 0x1400686db019a)))))))) (q (q (q (q (q (q (q (w 0xc1c10b4225801e 0x8941bd83ee842f 0x1400680810db6 0x1400686fd001e) (w 0x15943714081801e 0x46c3918345029e 0x4d2040c00d0102 0xd14429814f06b2)) (q (w 0x2a0a08dc07f001a 0x1c8c36d811b00da 0x1e40078005001a 0x2041f683e500fe) (w 0x340c886fc8103 0x247408dc00f000a 0xd340758034844b 0xf7c0628731103a))) (q (q (w 0x89438180dd1042 0x1a3434a887b0cee 0x1b6c1a1871d10e2 0x3446782a30e46) (w 0xb64021800f000a 0x20405780cd0c12 0x1bf201ac32b0236 0x1400680350672)) (q (w 0x22f44734035801e 0x1c642ac83f70e3a 0x251c13a8291016e 0x1cb41ac8731071e) (w 0x1400687230db6 0x3340218041001e 0x1c6c01a811b0102 0x251c14882008103)))) (q (q (q (w 0x18240218041071e 0x3436d80cd006a 0x11f4391800f000a 0x1c72062c11b0a0e) (w 0x17042a980390ea6 0x11f4062834b0c7e 0x25dc28384090e62 0x4d420f894102a2)) (q (w 0xd408d807f07de 0x2044678331019a 0x1400686db0e36 0x46c1bd4039801e) (w 0x1400680c58db6 0xf9403640dd801e 0x37409a803902a2 0x1e4002800d0102))) (q (q (w 0xe601a811b00fe 0x1b6c14584250ba5 0x1c8c0078005001a 0xd6442940798072) (w 0x1ac0a881350db6 0x3c002800d07de 0x1c8c01a811b00fe 0x31201ac0790072)) (q (w 0x3401a8005001e 0xe62c785c0806b 0x109430f85531412 0x16ac2d08703090a) (w 0x1c8c01486db007a 0xd40a984c50e12 0x1040078005001a 0x5c06686090086))))) (q (q (q (q (w 0x1bac0078005001a 0x16002800d001e 0xa6c44881b90885 0xaa419a87bc801b) (w 0xd643148a6c801f 0xf62ae80b6806b 0x2da020c5370775 0x145c05b40438a22)) (q (w 0x1fe29b851c80f3 0x2da040c545016d 0x151c05b40c58b4a 0x3762a480b6819b) (w 0x2da08dc54b016d 0x158c05b41538aa2 0x89630c80b68403 0x2da117c567016d))) (q (q (w 0x7d405b42498c22 0xba628c80b683eb 0x2da1b3c543016d 0x169c05b437b8b3e) (w 0xe161de80b68707 0x2da0fbc1f7016d 0x7e405b41ef83de 0xeee4bd80b683f3)) (q (w 0x2da1dec82d016d 0x7cc05b40df81be 0xf7e4e480b683e7 0x2da1f7c66f016d) (w 0x1e1c05b43fd9206 0x102639080b68807 0x2da20fc907016d 0x285c05b442d926a)))) (q (q (q (w 0x12e642d80b68863 0x2da27bc5371451 0x153c05b45118b62 0x146649980b68a2f) (w 0x2da28eca63016d 0x44c05b43a98752 0x7f629b81fc8227 0x2da296ca65016d)) (q (w 0x23a405b4543949e 0x151e4e680b68a8b 0x2da2a4c90d016d 0x192405b454b8c72) (w 0x154629b898c8a9f 0x2da2aec6c5016d 0x14dc4c745639212 0x15862b080b68acf))) (q (q (w 0x2da136c26d016d 0x185c05b44198832 0x167e4d780b68b03 0x2da2d2c989016d) (w 0x273c05b45a79462 0x2de10e80b68b57 0x6aa03ec53700f9 0x26dc31a41ab8a6e)) (q (w 0x16a41b08528843b 0x15bc21484a48a6f 0x5c4f5881c894b 0x141cf839d08fa) (w 0x16ce44487d08b63 0xc7418d80610109 0x101c12a885d044e 0x1a4095813b0e1a)))))) (q (q (q (q (q (w 0x1419f83f9080a 0x3dc17e8a2c80c3 0x9840fd413b85ce 0x21600280848637) (w 0x20ca18ec0051175 0x1444d45bb800a 0x184600288a28b9b 0x9f230bc0051185)) (q (w 0x140a4427d800a 0x186600288f28293 0x26231cc0051209 0x140814099800a) (w 0x192600287a48207 0x23d21cfc005073d 0x141d0466f800a 0xe6e002839a8743))) (q (q (w 0xfaa342c0050e19 0x1409843eb800a 0xfd600283f48263 0x246a347c005121d) (w 0x1445a46a1800a 0x12e600284b88d6f 0x24f235cc0051251 0x144a646bd800a)) (q (w 0x1b160028a428d87 0x132a364c00512bd 0x1410444cb800a 0x1b3600289608413) (w 0x20a2026c0050099 0x1412946d3800a 0x1516002854484a7 0x1a5a371c00511d9)))) (q (q (q (w 0x142ae4697800a 0x1bae00288568abb 0x106225ac0050969 0x143824419800a) (w 0x1c0e00289528dfb 0x73237dc0050df5 0x1449f41cd800a 0xdc600283708e0b)) (q (w 0x17a336c0050cd9 0x140d2405f800a 0x1c360028a52834b 0x5ea387c0051275) (w 0x142d7417b800a 0x8c600282308b5f 0x297a38cc005146d 0x142c4471b800a))) (q (q (w 0xc9e00283268b13 0x4f237ac0050de9 0x14109413d800a 0x143e002850e8427) (w 0x4da36ac0050da9 0x1bc0b54005800a 0x198209bc0110452 0x25e43b782590116)) (q (w 0x14417085d502ba 0x29da0b5c1e50536 0xa540814229933e 0x198617e838d0726) (w 0x4f238ec2fd0e21 0xd6c375413d86be 0x92238fc6610716 0xb8417883e90a72))))) (q (q (q (q (w 0x1a3443d897111c2 0xc8a178c0eb090a 0x58c1c747218b76 0x255a391c0ff02de) (w 0x11f4460472780de 0x212396c7530a56 0x29aa1ccc6190732 0x1cc63f38017030e)) (q (w 0x145a39ac81b0c3d 0x190228bc555018a 0x35c3bc4739818a 0x60430b473b8f8e) (w 0x31c20c41818e3e 0xab400b45ab8b56 0x24544ad473f8556 0x90c095871a8ebb))) (q (q (w 0xa7a121c6490d0a 0x139c15f8021013e 0x28c094409f8666 0x27c3468263062a) (w 0x1ccc323858d0cf6 0x188c19988271026 0x2442cc40a38fe2 0x158403c812987de)) (q (w 0x9242d3822f018a 0x7840f181e90f2a 0x27c25186a483c7 0x204c399858d0146) (w 0x1fc43118333104e 0x1e540298216813f 0x1d643b081ad0362 0x78c04f80e702b2)))) (q (q (q (w 0x1ebc16f82ef03c2 0x200c14d82d900a2 0x14e04387f11096 0x5341bb808d043d) (w 0x15ac3bc818d011e 0x211c3ca80af024e 0x225c15f8315035a 0x218435384e71122)) (q (w 0xd2c25b80530d36 0xa6c16c87af0666 0x188c1b186170c32 0x200c42583590fe2) (w 0x29dc21d8a10811b 0x20dc2fe856b0a26 0x128c4e283f10976 0x28431a8653096e))) (q (q (w 0xc4c18a823b0446 0x209c40987330c46 0x224442387070d4e 0x25b40d781b7035a) (w 0xafc05788970f2a 0xccc14d869b10c2 0x314321409f8f5e 0x114422f40a18492)) (q (w 0x28e2fe83ab13ee 0x192073c2911101 0x29dc1d885930992 0xf8c26087d280cb) (w 0x17f4289894500ca 0x2e441b414d8ad6 0x1d643bc8339029a 0xafc2b580e7015e))))))) (q (q (q (q (q (q (w 0x25b40d68891108e 0x1a6c43088970f2a 0x1fc414d87af0666 0x167a04fc803013e) (w 0x1cb2073c03d0086 0x53641b85df0be2 0x23422384b70c86 0x162c224852b0cae)) (q (w 0x3140738847119a 0x1a4c439884b0492 0x1e540d8853505ae 0x78414d87af0666) (w 0x12e20acc09f05de 0x17bc40182911476 0x78442582490b4e 0x78e18389d0835f))) (q (q (w 0x13a453b851b0109 0x292423a841d0c32 0x20dc152843907c2 0x78c40d8631087e) (w 0x384425847d0522 0x206c309884a83d3 0x15ac14881e903c6 0xccc2c5800c83d3)) (q (w 0x188451d8084801b 0x10fc31a84e91492 0x10e424584b708ea 0x29da10bc613054a) (w 0x146c2d4821f8122 0x49c27481748447 0x1fc40298315010a 0x1a3413186b70292)))) (q (q (q (w 0x874046862f0ef2 0x20fc10b88370172 0xa440f187590496 0x196c070856b1096) (w 0x211c0f483330d2a 0x21943858803001a 0xbbc0f08159035e 0x26d414d809f05be)) (q (w 0x88a029c0510f5e 0x14c0bac5a90eee 0x20dc05c821d011a 0x196c0708333042e) (w 0x92c41f86130d2a 0xa442b581e30eb2 0x3442381e91096 0x6bc432870b1006))) (q (q (w 0xb7c17781e102b2 0x1ebc4da829b013e 0x189c53b405380a2 0x16842d4841d0426) (w 0x16142e185c90aea 0x1d64125883f00a6 0xa442b5884b03c6 0x3442381e11006)) (q (w 0x27c1778159035e 0x13a41e340538f5e 0x184c10980850be2 0x212c309861902ea) (w 0x92c327883f010e 0x86410d83070eb2 0x209c40982910ad6 0x3442381e101c2))))) (q (q (q (q (w 0xa6c16f82ef035e 0x6b40db880300a2 0x1ebc04f815900a6 0x17c422b883680a7) (w 0xe8c22384b70bbe 0x3429582b90142 0x1a4c43981b10b16 0x14d430f847d1096)) (q (w 0x211a046c0510666 0x27e2a9808d0ad2 0x121c1e884630081 0x56623e88370756) (w 0x11fc025800101dd 0x197c368867102b2 0x57408586510c8e 0xb8413c8277008a))) (q (q (w 0x7940cf83f7041a 0x14441387330ab2 0x1a3443d81b10536 0xccc29a86930cb2) (w 0x177c31382288003 0x212c050804b8a9e 0xd2c04f80010086 0x232000c7af00a6)) (q (w 0x80c0008847119a 0x63d780530696 0x12dc223814d0141 0x187c29586571096) (w 0x236349887300a2 0xa44062854f0251 0x3411788031096 0x1ebc029834b108e)))) (q (q (q (w 0x87a04fc0010f2a 0x153c40186270522 0x15ac077c0c50142 0x27c029834b1096) (w 0x11720a6c0010f2a 0x10433784390182 0x1c142e581c103a2 0x5661d585fd00b2)) (q (w 0x2924109841d13d9 0xa44255822307c2 0xd2c42586131006 0x1e5404f856b00a6) (w 0x206c15281758002 0x43ca856b02b2 0x6be04f847d029a 0x6de1ff83f907a9))) (q (q (w 0xc1c4ac89190191 0x1de402c88030522 0x16843128a6c8193 0x32431841c19096) (w 0x15ac0d788370a62 0x3260008795013e 0xe42055c6130155 0x24920d7c3070312)) (q (w 0x1de40d7875905e2 0x14431380ab107e 0x200c148884b0666 0x3ac45640ab8536) (w 0x164c4d341af885e 0x20fc0e08a7703a3 0x21ec4b8861f035e 0xa6c02889250d1a)))))) (q (q (q (q (q (w 0x14dc5338222835f 0x1d6444e8967010a 0x200c14880ab035e 0x2ae2b583331096) (w 0x5662b5848d02b1 0x20dc0ac80410b95 0x5661a587950156 0x1de4032c4c100c9)) (q (w 0x6b405785130146 0xa6c19989b5057e 0x11c08740a38bfa 0x1b643268647016a) (w 0x10d40af84d70dae 0x14e4236846f0866 0x19dc170825b03ce 0x1a3434a887b12e2))) (q (q (w 0x204c399861f0146 0x15ac14d8051104e 0xd2c3ca80ab106e 0x3240ac875901d6) (w 0x14c000809f029a 0x122c0ba40478f5e 0x20dc023883f054a 0x27c0a680c90156)) (q (w 0x14c1a580010f2a 0x1dec1a440018f5e 0x1b9c17686b90152 0x7b44f480170566) (w 0xa441af86150716 0xaec401884b05f6 0x11e2b580010fba 0xa4444a8103016d)))) (q (q (q (w 0x200c029c1f505f6 0x211c3a98555013f 0x11e00087dd008e 0x2b43bc86b70291) (w 0x14b2051c9810fe2 0x23342ac80430096 0x200c425835f0c3e 0x1f7402880470f2a)) (q (w 0xb9410d40478002 0x3f4011868f0dfa 0x129c07d847501b6 0x17bc2c9897d14ee) (w 0x6b440a88fd07ba 0x221c16282990fe2 0x17f422e80af057e 0x186c15d83ab054a))) (q (q (w 0x200a025c56f0872 0xcb43f8877902d2 0x186c199804b108e 0x6e4435809e8097) (w 0x12ac524409f8b16 0x1fc4371880306d2 0x186c31a82c10c42 0x6da054c4b71096)) (q (w 0x13a453b808500ae 0x29407d843f0c1e 0x282c2fb81a70b62 0x186c15083dd129e) (w 0xeac22e82a50ade 0x20dc40d84390bfa 0x200a055c47d0c62 0x188c25587f106b2))))) (q (q (q (q (w 0x163c2c9863514ee 0x12dc42580ab0b0a 0xccc04f8847054a 0x1c2c34988730c36) (w 0x18c441b804b10ca 0x150a025c47d1036 0x212c40180a30886 0x1e540d888470b16)) (q (w 0xf745058a70813f 0x1c2c05485850542 0x117405782c510ca 0x15a41d582a50bfa) (w 0x12c3ca81b1013e 0x206c41b861b0872 0xaec023847d0c62 0x43ee87af0666))) (q (q (w 0x12e17e8802808f 0x2cc32281fd1409 0x27e30a82af0c52 0xeac3b488790639) (w 0x16142c588470ad2 0x68443c81da8147 0xb8c4238569064e 0x1d4c23e85310146)) (q (w 0x156404f87f1053a 0xbf41af813d0f2a 0x11c3d783330576 0x10400087dd0c2a) (w 0x9fc173409f9006 0x29840e085f70bca 0x3dc21f880306be 0x1fc2051c6150926)))) (q (q (q (w 0x1b9432588b1065a 0x155428585250096 0x28c423858b0372 0x1f743d7809f01ee) (w 0x151a04fc0470002 0x28e1c284931436 0x200c1af84450a59 0x43ee86150096)) (q (w 0x1572025c09f008e 0x1c42054c2ff00b2 0xf5408a88030a8a 0xb940fc80850852) (w 0x13c10080e7075e 0x3cc06283df002e 0x33c298404f81e2 0xae43a984b708fa))) (q (q (w 0x5c0278847119a 0x6c4051833307be 0x3cc0548795018a 0x1ebc04f804b01e2) (w 0x212c02380010fba 0x11e1a187788003 0xc0c0c483430995 0x200c00087c71096)) (q (w 0x14bc13089ca8097 0x13e073804307de 0x102404fc6170971 0x267c53b86271476) (w 0x13c2c780430492 0x1bac44f8390809f 0x28e12f85370a52 0xd6416b82a30fe1))))))))) (q (q (q (q (q (q (q (q (w 0xf402740a98696 0x12e0258778809f 0x1862055c3350e19 0x2ce265838b0326) (w 0x16b205bc2a309f9 0xd0c1c040c9896e 0x229c07f40cf8602 0x25c03d84e5087e)) (q (w 0x248c51d85fb0426 0x10e40088455074a 0xc04169407b8c26 0x25ba06dc2ab037e) (w 0x3c62f884390876 0x6fc0f7822f125d 0x43e2b488fc81fb 0xeac4a8806508bd))) (q (q (w 0x35c30084ad087a 0x19601e80010f8e 0x1bbc29983b30e7d 0x1804021803d00ca) (w 0x43a032c0010f8e 0x1de41a186ef0bee 0x1172087c0010f8e 0x35c300811590fe)) (q (w 0x43e385590c12 0x43c256843d0756 0x35c489879500ca 0x1de420b83430b66) (w 0x772032c0010f8e 0x184c40b873f019e 0x11f440d84210872 0x1824300884b0c3e)))) (q (q (q (w 0x1de420b83430b66 0x19442385550096 0x19e2067c0010f8e 0x188c198860d0192) (w 0x271c15587f10f2a 0x180406786ef067a 0x1f1c3bc834301ae 0x194423804b0002)) (q (w 0x1adc02f40c98f5e 0x1cfc4258a3b0142 0x35c37785ed0be6 0x43e387790686) (w 0x1c3c08a405f8192 0x33e30085f90556 0xe6c4b183e30b5d 0x1694360845f0066))) (q (q (w 0x180412480c501e2 0x233443b80cf0192 0x16cc304806500be 0x1de406b84170686) (w 0xce42580010f8e 0xcc18080db0e61 0x18043bc80d70686 0x61a019c0010f8e)) (q (w 0xc041a189bb1222 0x17e00087c70ef2 0x19600080470f8d 0x20dc242804f1345) (w 0x182402587590066 0x326425804f8fba 0x1f1c032866b00be 0x1f74304844b0002))))) (q (q (q (q (w 0x17c3ca80650cd6 0x1f1c0198837090a 0x17e02587590002 0x211c01985db106d) (w 0x1f1c304805f0bfe 0x33e02587590002 0xa440f984b91095 0x268c067805f0bbe)) (q (w 0xcc41b84850c12 0x17c2ff804b0eb2 0x212a067c0010f8e 0x1f7402f85df0a5a) (w 0x288c42540db819e 0x33c3ee82f5008e 0x11e14880010f8e 0x36c023860d0f29))) (q (q (w 0x121402f85ff108e 0x43e38033106e 0x1e52023c04b0eb2 0xcc41b84850896) (w 0xce302804b0eb2 0x7ac42586b70995 0xc040238779133a 0x43e380650066)) (q (w 0x1f1c1b280328097 0x6fc4ce405f8002 0x43e3804b00be 0x2672019c033008e) (w 0x7dc4ce404b81fa 0xcc02380010f8e 0x1024288809e80bf 0xcc02785df00cb)))) (q (q (q (w 0x17c425804b009f 0xcc02380010f8e 0x8bc20f81288097 0x924073804f0522) (w 0x12c019884b018a 0x8941f382ea809f 0x1f1c025804f054e 0x322025c0330002)) (q (w 0x11c16580330602 0x12c00087c705ea 0x17340a740019006 0xa142904033811e) (w 0x11e0008803068a 0xd1435b81410285 0x18c30c884a8097 0xe2402fc24d009f))) (q (q (w 0x71c209899d0096 0x200c1a282850602 0x145c0dd408f8002 0xc30f867f1096) (w 0x7840ce8109107e 0xb7416f89b3016a 0x22e40588887057a 0xcbc18986a910ca)) (q (w 0xe4c18087c70c12 0x1ccc11082690d6e 0xa1410182371026 0xa8c31180470eb2) (w 0x41a286bd0fba 0x17a001c34b1006 0x200c0008345050a 0x13c000405f8006)))))) (q (q (q (q (q (w 0x1464272884a809f 0x165c2c8886b14ee 0xa1402782510b0a 0x1a4c43981cb108e) (w 0x110402882df01c2 0x1a3443d89b3107e 0x23c3e381ad057a 0x1f74151834b0006)) (q (w 0x1d6440183450d7a 0x7240de8017008e 0x170a001c00100be 0x16542b5824f04d6) (w 0x854143404f8396 0x184c2728a770446 0x206c4d2405f8002 0x170c2c8805f01de))) (q (q (w 0x13c2d488470ade 0xe3c35b80470a6e 0xc3648609050a 0x41a286bd0fba) (w 0x1a42001c84b1006 0x1bd411885970b22 0x212a023c001068a 0x200c14280470292)) (q (w 0xe00187f10002 0x13e0b181611149 0x1de202fc6270731 0xc0c05940038006) (w 0x200c1458341011f 0xa2c047409f8002 0x2c62ac83e8811f 0x1d6400187950c0a)))) (q (q (q (w 0x158c30c40b3906e 0x27bc145884b071e 0x2cc00082371006 0x189c1008222816b) (w 0xa2c12483610a22 0x1adc42580011006 0x2cc4018779016a 0x2d6145871c8167)) (q (w 0x3260008803126e 0x49c311832f11fd 0x2a436987f10d36 0x5241a5836306c2) (w 0x27bc0c4838f0052 0x1e5400082370516 0x3243ee829b0006 0x20dc42588030ef2))) (q (q (w 0x23c42540c98166 0x1f1c4d58803019f 0x2cc00082370192 0x8dc4f780ce8193) (w 0x159432040cf8002 0x274c14680bd141e 0xe3c1b186190412 0xa412480c50292)) (q (w 0x62406787c71096 0x411b828b13de 0x3240598779106e 0xe1c02540b39006) (w 0x1a141aa838a8097 0xcdc36a817d0d6e 0x33e12086488193 0x36e30080d910c5))))) (q (q (q (q (w 0x1de44f786cd1095 0xc2c000828b046e 0x25fa077c0030576 0xffc34c84cf00fe) (w 0x180424586c508ba 0x40e98017087a 0x155c39a407f8166 0x3f600187950c0a)) (q (w 0x21ec40180a90afd 0x149c03f86df0d82 0x184c51281ad0386 0xe8c1d6873f1096) (w 0x4300845d08b6 0x142c00187950aae 0x1f7407e848b0872 0x200a03fc0b3108e))) (q (q (w 0x1fe03f87c701de 0x1dba077c5dd1439 0x14f402286ed0d0e 0x384321859b023a) (w 0x7942ab80a905c2 0x1bac14d80030f2a 0x2cc3a780ef1476 0x62c3f882bd1032)) (q (w 0x1d3c0778a3b0dd6 0xc3ca81b50166 0x5aa054c0010516 0x1a1c47d876f0032) (w 0x1b7c372887b1162 0x212c05483a30a4e 0x209c39981b51006 0x794302850b0aae)))) (q (q (q (w 0x126408380030f2a 0x27c42540a98166 0x1f7403f80a90f8e 0x27bc38f407f908e) (w 0x8dc404828b05fa 0x16bc3a7409f8002 0x1bac51d851b0c4e 0x185424c80b506be)) (q (w 0x2cc000809f1006 0xe3c0238778813f 0x41458353066e 0x7043608778808f) (w 0xe8c425845906be 0x11f440d88730a4e 0x6d415e87530d26 0xc3ca85570166))) (q (q (w 0x200c02387f10a16 0xd04168409f813e 0x2a630082f5054e 0x200c054809f0f8d) (w 0x211c059800100fe 0x1de439387f080ff 0x27e0598001065e 0x1764025814108f1)) (q (w 0x1de44f789570d9a 0x414580b3046e 0xb8c2c2884b06be 0x27c02387f1053a) (w 0x211c00187950f8e 0xd043ae404780fe 0x2cc000860105ea 0x2932023c07f008e))))))) (q (q (q (q (q (q (w 0xb8429e820d02ba 0x96443d887d0cb2 0x248434686930b0e 0x27c47582e30ba2) (w 0x155c39981b50536 0x1e540f280af0c0a 0x165c4c9404b8006 0x1ec21f8a1314ee)) (q (w 0x1c8c245884b0c26 0x3f439f81c30456 0x34406c895b018e 0x12c3e386010682) (w 0x414580470fba 0x200c03f88470166 0xeac24c831c808f 0x19d40eb87350097))) (q (q (w 0x16542b483ab0542 0x182c2ac80b30002 0x11c001879508c6 0x27c442853e80f7) (w 0x14243e381ad015e 0x122c0ea86750bc2 0x2cc2b483ab0542 0x181441f80010b2a)) (q (w 0x12a03fc04700f6 0xf4401285e10046 0x2d62b483ab0542 0xedc05980010b2a) (w 0x1e54023855900fe 0x1564302887f0006 0x99203fc0030f2a 0x3be00187950ab2)))) (q (q (q (w 0xc3c1ae835f09d9 0x3ec49882f3094e 0x145418e8017014a 0x178450581d50bee) (w 0x15a415283ab0542 0x1f7430d80ef08fa 0x20fc03f81e103ca 0x4023859500f6)) (q (w 0x5e05980030f2a 0x5c05983a90001 0x18642c2808c808f 0xa2c100856307de) (w 0x221c466884b1006 0x1e5400081b5013e 0x11c42380170006 0x1ee059873b015e))) (q (q (w 0x212c31483590141 0x200c03d87f1002e 0x14741e0845c80f7 0x31412480f101be) (w 0xa2c30f884b08fa 0x2cc00080511006 0xc02388cd00f6 0x1cd203fc0170402)) (q (w 0x2a42a1808f09a6 0x5c05980010682 0x11c466884b00f6 0x1fc3e388030006) (w 0xa2c28884b88007 0x5c000884b1006 0x14ea000c0030bbe 0x185a001c40d0822))))) (q (q (q (q (w 0x15a446f850509c2 0x44118197084a 0x1da200bc47d08fe 0x10e44a585690096) (w 0x11c02080b4808f 0x1fec1018017103e 0x1564028861f08fa 0x1fac14a8370802f)) (q (w 0x20c43ea81970e3a 0x26040d889b50002 0x5c2ca85930f4e 0x25444d440178ff6) (w 0xeac15287d70872 0x207c41185fd0ad2 0x1d441f484830002 0x22c430f847d002e))) (q (q (w 0xaec2ac80030dda 0x1f5c4c1401780a2 0x25440208439054a 0x17f41d58927092a) (w 0x1f5417d81a4808f 0x1e9c19988711062 0x207c05c87fb086e 0x130c50980408097)) (q (w 0x11c1d58927092a 0x15ac15d804b0bfa 0x20c2025c001020e 0x207c24281570b12) (w 0xa4446f8593008e 0x144083856b0576 0x12c000868d12e2 0x184415840478ff6)))) (q (q (q (w 0x10441884251272 0x126c02c842507a6 0x11c3a8804b8ad6 0x5e00b878d0002) (w 0x11fc00085891045 0x21644508618808f 0x1dc41458191098a 0x162c0dc852480f7)) (q (w 0x207c000807b0f4e 0x1ba43708831008e 0x144001861f08fa 0x1fec00b882b0aaa) (w 0x1fa40c88148802f 0x1ee3b8832f0ff6 0x1a342c489711371 0x14449284850ff6))) (q (q (w 0x11c3a9407f881e 0x12c3c685590ff6 0x1ec2eb807f0ea2 0x5c285882b1062) (w 0x1042c487fa8097 0x20ac025881f124e 0x441880170a16 0x150450082e0802f)) (q (w 0x22343e0853c8097 0x4c00583be80f7 0xd4275407f802a 0xce40c687210b52) (w 0x14dc3148a3b0bda 0xd60a481910d6e 0x2046c4950001 0x125c000408f8322)))))) (q (q (q (q (q (w 0x2962788000813f 0x2054c18f0001 0x106c00040b3898a 0x3be2638000816b) (w 0x2078c4c30001 0x136c00040fd89be 0x43e26e80008213 0x208ac4e30001)) (q (w 0x13cc000412989c2 0x50627a8000827b 0x20a1c4250001 0x13e40004149884e) (w 0x55e24d8000829b 0x20acc48f0001 0x1224000415f8922 0x5a60cb800082c7))) (q (q (w 0x20bac4bd0001 0x1364000417d897e 0x6160c28000830f 0x20c1c1830001) (w 0x664000417f82fe 0x6460ca8000831f 0x20c9c5070001 0x1404000419589fe)) (q (w 0x6662818000832f 0x56a000c5050001 0x594027415b883a 0x59617e8180809f) (w 0x1f3a0c0c05107e5 0x6c415c419d87c6 0x55c0b481928343 0x185c1c185c6834b)))) (q (q (q (w 0x59c0c781a7810a 0x1fea0d7c1950326 0x3f433341b7859e 0x6f60a185c88377) (w 0x1db20dfc1430329 0x6520e0c61301fa 0x296204dc1970136 0xf2c0e781d901a2)) (q (w 0xeac1de841907a2 0x72601e808d0b56 0x72e05a80f10329 0xdec04c85291061) (w 0x40ba807f07c2 0x72c1008143032a 0x15343c641d5811a 0x174c2e387a70ade))) (q (q (w 0x1fc2d085290132 0x50c0ca800102ea 0x1ba4370808d0396 0x155428580031062) (w 0x7560ea86051056 0x6544a8817500fd 0x72c0a183ab0ad2 0x7560ea85fd011a)) (q (w 0x20c20e2c1c5077d 0x1cc03886070376 0xf6c1ec83d700ea 0x129c25784568377) (w 0x3c446a899e83af 0x15a44a881d700fe 0x7542fe808d0756 0x78e30b83e083bb))))) (q (q (q (q (w 0x47c0c9817102ea 0x50c068830302d2 0x7a602a861883cf 0xc0c0b481250722) (w 0x185c230875101a2 0x7540dd8831022a 0xe285800283d7 0x21fc41181eb0ff5)) (q (w 0x20c20ddc1d50376 0x7540dd81eb81fa 0x171c108811a8377 0x214087807e8237) (w 0xe9408d838306f6 0x7542af83cb07a6 0x64a08dc143011a 0x75c0b3807f01e2))) (q (q (w 0x75402b83c3010a 0xb1c0e64167811a 0x43c47285fb0e06 0x16bc25884a7095e) (w 0xe0c1b3816707aa 0x23430081d50102 0xf52040c11b0286 0xa0408781670b5e)) (q (w 0x75404085c70d1e 0x46c0a1808d0c02 0x171c14887fa8103 0x1e340a1808106f6) (w 0x6ec2a9855b0aaa 0x1fea040c1dd1056 0x20c408a80df0c2e 0x2043df8143002e)))) (q (q (q (w 0x1554001408183aa 0x408a86168007 0x59e0ec81c48237 0x6ee1c281590795) (w 0xd8c0e2c1150a51 0x31406f81cd8c2e 0x7560a188310ff6 0x1c520ebc0fd0329)) (q (w 0x50c00041d98686 0x70c0e983be83bb 0x1ba4370854d0f4e 0x18140b3882b0006) (w 0x59e0ea80170f7e 0xbd41a085df0d2d 0x1e9c41887fb1432 0xc37486e10a9a))) (q (q (w 0x75400b87bf0c0a 0xf5c1ec81d883db 0xf6c038807500e6 0x5c3df85ff036e) (w 0x7b439b87fb03aa 0x1d4039807102ce 0x3ec1ed83d907ae 0x63c00040fb82b2)) (q (w 0x7c44c341678292 0x1fec0b386c30206 0x186c07d878d05ee 0x75400b87bf054e) (w 0x61400040fb82b2 0x11d403f80ff016a 0x19142f886250c4e 0x1fe07d81591062)))))))) (q (q (q (q (q (q (w 0x48c1c880f50099 0x3d60ac805902d2 0x11d407c85a90109 0x1914294807f0be2) (w 0xc0407a88310c26 0x59c0ea80170f7e 0x11c30f407f82b2 0x20440f85591062)) (q (w 0x20c2023c1d50c0a 0x11c3c6807f0c32 0x1fe3fd815902ce 0x1fa023c0470f19) (w 0x614042407f83d6 0x50c1c8893901eb 0x15b446d86190522 0x1cdc4188301039e))) (q (q (w 0x11a436586690006 0x207c03f882308fe 0x1814206840f0102 0x1d41eb83d900e6) (w 0x5c3df83db00e2 0x1fec02387fb03aa 0x5e00e87668007 0x16ea00ec27d04a9)) (q (w 0x5241e6404780c6 0x1ce0b2866080e3 0x76a03ac18f0205 0x1432003c0070022) (w 0xc32a40118006 0x206001817880ff 0xd4207cc00313cd 0xc0b540fb8006)))) (q (q (q (w 0xd3404480808007 0x20844d983751156 0xa7415f868d10f6 0x92439c408180a2) (w 0x213c2c78a808113 0x5962a9855b0b92 0x5ae0c78295071d 0x1da40ba858f0489)) (q (w 0xdec01c417981e2 0xa9c11285fa8073 0x7560be877e836f 0xfa20ecc17d03fd) (w 0x154430f41db80a2 0x181c42241eb8ab2 0x213c2ad861f085a 0x1dfa0f6c1eb0392))) (q (q (w 0x50c0ca81ef8166 0xee435a86f083e3 0x1f8c29e89690b3a 0x17ec36f861b10fa) (w 0x17142c2857b0a46 0x2142b882570b46 0x25c0c783a30b5e 0x1c0c4ee8a130556)) (q (w 0x10e40a1860103de 0x4a430b81870a16 0x25e422855903e2 0x7bc4ee808f0efd) (w 0x120c242883d1012 0x3c40ba824483e7 0x10ec0ba880a83ef 0x82605981fe83fb))))) (q (q (q (q (w 0x1fe206bc0d703fd 0xeec0dd83fd075e 0x181c4cc884502b2 0x61c0b34211807a) (w 0xe9c1d7824500b6 0x5641c281bb07a6 0x16e01e81430072 0x69e0c78185034d)) (q (w 0x9143e685ff133d 0x64c25380290427 0x84a10ac1430002 0x10c41e802903aa) (w 0x1a344f187e283ab 0xccc36d89730862 0x6b400387cd0056 0xf742ff840b0f6a))) (q (q (w 0xe9c145817302e2 0x5942778593133e 0x10c4048203048a 0x1354422803d0072) (w 0x1ac413b801e800f 0x11a407483950076 0x25c432d868b08d6 0xb1434686950d26)) (q (w 0x10bc05c882f0362 0x81416d401f8f6a 0xe3c0a7834b015e 0x1974351877f0686) (w 0x1f8c07586ff0d9e 0x7c3e685ff036e 0x16142ca8085010e 0x185c2e385c90706)))) (q (q (q (w 0x12cc08784af0962 0x7540cc84d5000e 0x187c02d8845034e 0x80c0a180390422) (w 0x10c41e8809020e 0x1e0f981eb007a 0x9a00fc1f9130d 0x6ec0c983d3027e)) (q (w 0x8040ac8385034e 0x23c1fa40278286 0x26643e6877f0686 0x213c2ad83e900a2) (w 0x1e41e8809000e 0x180c4cc8103003d 0x154c0a181a6803f 0x1f32015c1eb0c3e))) (q (q (w 0x2140158051003e 0xae0f5818f030a 0x50c02181790325 0x154c2ad884f011a) (w 0x91201dc1eb0c3e 0x64c0c380f103da 0x181c42281630002 0xac01d80510f9a)) (q (w 0x16e0f980071012 0x16c0a4801f0d85 0x1f3442282a705ea 0xec02886071332) (w 0x7cc0f588090056 0x2fc3fc4007800e 0x234407b8093145a 0x7e4cc82a705f2)))))) (q (q (q (q (q (w 0xe40bc82151079 0x50c0c982010086 0x1f3441781a08057 0x187c23f883d03ce) (w 0x2114015884f0ab6 0xa2c30b87b50252 0x425b84a707c2 0x80440481690326)) (q (w 0x1c3af814302ae 0x48441e403b9332 0x4a4422804108fe 0x425383e10c2e) (w 0x11f40a185690326 0xec404816903d6 0x19e202dc0070ebe 0x1ed4043c32b0c46))) (q (q (w 0x2ac4f983930fee 0x1f3409483030c2e 0x423f8029108a 0x5a423e8193096e) (w 0x119417040939012 0x24c0f7883c817f 0x5a423e81430326 0x16c427875f1012)) (q (w 0xee003803b03d6 0x47c51680c10db5 0x16e17e816904da 0x64c08181751491) (w 0x185c0a182010722 0xbf40b4805b01e6 0xec003875f1012 0x3cc277405b88fa)))) (q (q (q (w 0x25c0688463023e 0x64c0ba81f105fa 0x13ba049c1690286 0xd6c1ae828f099a) (w 0x6843da828b0722 0x12dc0ba80930f9a 0x50c0f8832b0326 0x202417e816900e6)) (q (w 0xec003875f00b6 0x16e427855b08fa 0x4ec02a81030d8d 0x3dc17e81690246) (w 0x11fc422880900e7 0x1d7c23e805b107a 0x7a02dc03b000e 0x181c3e6884502be))) (q (q (w 0x20240b4861f00a2 0x213c2ad805b003f 0x17a202dc0070ebe 0x64c0008121027e) (w 0x15a403981430082 0x20240b481570056 0x1c00f875e8127 0x1c049875e803f)) (q (w 0x28ca049c05b0076 0x11fc41e83ab0166 0x20240398093108a 0xec02d801f08fa) (w 0xaa00fc0070ebe 0x15640ab880902d2 0x1c3af805b003e 0xae0d1870e803f))))) (q (q (q (w 0xce316812f0065 0x9ba02dc4831069 0x1bc0a78155025a 0x203c4b5844e80e7) (w 0x262c384872902c2 0xaa4473803300e6 0x16ea019c06f067e 0xcdc36a838b031e)) (q (w 0x24e34785c680e7 0x25e30980fd0c89 0x1ffa060c56f0379 0x16dc0a485290c32) (w 0x3ce23e800081d3 0x120c033880d0ea9 0x3f4084883509a2 0x52423e80010326))) (q (w 0x17142cb823e81ef 0x14dc084814d0ba6 0xa2c0c280850b52 0x165c2c8823e823f) (w 0x47c2ec87748247 0x13b8c32 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122060287901856),(1,3457018417376734261552372058804909469046194180),(2,7121285480700766822549),(3,17045987353),(5,128657491853445),(6,463926290647785517),(7,1148524020402397338),(8,31133492715769044853112836),(9,128657491853459),(10,128657491853475),(11,106115087376438),(13,26599504347338682325344261),(14,8707709974639616966796),(15,2080809),(18,70126147119328881896915096),(19,1026938926769119334),(20,14831755317),(21,108313372303506),(22,125358554259597),(25,66498742340564505190441044),(26,140200686084253),(27,4353823461293957480455),(28,1058473471150522470),(29,17047142441),(30,15638241382),(31,1531273906991308820),(32,14362927207),(33,15369789542),(35,7121303502796663005325),(36,93997192591342451443310612),(37,2393596711475411548228010010525718),(38,106114751733918),(39,6936818046012461686943),(40,974901),(41,106115154387046),(45,963886874463207449),(46,128657491853504),(47,9408947483509681143952),(48,547231461933678811951114969221),(50,140204511338598),(55,102815948365981),(56,972886384317702280),(57,869297544769175725),(58,106115691372705),(59,4095654591214802567174),(60,15772442726),(61,33249260523578037876727849),(62,1144011073717936231),(63,1841997538375368710),(64,1764780103460438099277397302083590),(66,11678236816),(67,57125545460984556531589161),(68,140204511576166),(70,1777877),(71,12953329821),(72,130857454641328),(73,1071984268623028382),(75,140204511518910),(76,12819243169),(77,122060556402833),(79,14564368537),(80,140204511314022),(81,3300857417942890675122904426641479539131490342),(82,14967087321),(84,10805813393),(85,7121285486749423108249),(86,1148553157863235759),(88,531481386583138329),(89,14832803997),(90,1712333),(91,15237542083521692524599),(93,272378244514438206082985115689),(95,767558490952526705919416221734),(96,15839133865),(98,17114718310),(100,869297544769151133),(101,477902286077384006811490975896),(102,9076870068534930620518),(103,7121285482900595450013),(105,1144013822027341973),(107,14295670933),(109,959369537115234437),(110,9076870068534930358374),(111,140201692627046),(113,11437512780695071825939),(115,140203101831270),(116,9408906952763577606228),(119,14832738461),(120,14832804045),(121,122059750637657),(122,106114550341776),(123,5172539388706952316498005516296276),(124,14610105065593773359110),(125,2324550987356571828230),(126,17114587351),(127,819742003801809042),(128,963858841145106578),(129,106115691372688),(130,117659959255191),(132,17114587355),(135,14967070879),(136,217895582757101217208311382024),(137,64684541936379023288680550),(138,17114587295),(139,12482740282),(141,9408812369473546100896),(143,77076843289209709381419092),(144,1031443076219535558),(145,1067472972682731604),(148,14967038111),(152,986391133604241540),(155,75565907353110007013286051),(157,9408794346827356962900),(158,14967087313),(160,14967087265),(161,209),(163,869299194304995488),(164,1712273),(166,14966988961),(169,9076870065234516426854),(171,1777817),(172,1777879),(173,15973785805),(175,14564384921),(179,122060287778961),(180,12953329817),(181,106115624304785),(186,14832853205),(189,95668317429913),(190,14832853149),(191,10805829789),(192,441397847418904596),(193,10805829785),(194,12953329823),(195,14967070935),(197,9408708775136103604384),(199,12953329809),(200,10805780625),(201,120960776274080),(202,122060556402896),(203,122060556402848),(204,122060556337312),(205,77078097798434753948926102),(206,73753109117679898526916813),(207,56630754861097),(208,31435797966647402495844393),(210,120960239280281),(211,1044949475712573542),(212,100067035119783),(213,1144045712696664167),(215,8560280160880469483622),(223,14899970264),(224,17114685655),(226,140203706007711),(228,125908377051238),(229,122060287942861),(230,140203706032305),(232,127558718431408),(235,1148538865755807952),(236,1810651),(237,57180309331993),(238,14899937440),(239,539798683283568282616250826892),(241,70125851980432551737565342),(244,1148524020670603401),(249,17046380569),(250,100616656707686),(251,139653682012373),(252,100617059360870),(253,819750800968704162),(254,125908779991253),(255,156),(256,1908838),(260,1810645),(279,15637749862),(280,7121285480700766822554),(282,465521676315952699018382164108),(286,9224227824150619988131),(287,1053962173800874068),(289,8117436689976502100125),(290,139653681987788),(292,17114783846),(297,7564011842070027419788),(306,6980165720),(307,869294244891959449),(318,11879686302),(326,130855642439825),(347,8043699253277296402579),(353,25691703047370651400871958),(358,846777897163456660),(359,9002880406064719110308),(363,11437445230550093021225),(365,1396149973036613654),(369,32644797613770723155132457),(372,15235047526),(386,101716973527080),(388,869298093987987519),(397,819752450236145826),(399,855787295844155546),(402,477901681393104261213775462552),(404,9408970000958800429108),(442,26297272793356932942659609),(445,16040943718),(449,16040452198),(459,14647120165776485146642),(461,108312768168068),(462,109412279795844),(463,116009349562500),(464,124805442584708),(474,1026937276964839556),(482,9076793500193768792262),(496,8560284665580145475760),(500,64878166056985),(501,120409074065540),(503,1148547662922252390),(506,869298094457921696),(507,31435871586986662495100969),(513,140203102093414),(515,507612242114560930430376452229),(521,869294245496037524),(522,1067481769849749549),(527,1108014716520022118),(533,9408708775686597681322),(548,55531243233321),(549,64878098972713),(550,75566940623005555088785586),(556,990910679573102740),(560,64878166073369),(569,8191327264457341788313),(571,463042169349179571497212215443),(590,56825896815999337094086801),(591,1053962173263822902),(594,108864805871761),(597,1148553159742546110),(602,4503237213223493965460985716383892),(613,1148524020469530784),(617,14362787959),(635,767568767338502252786396577833),(637,1053967671761666148),(647,869298094726381728),(649,1099007517265797284),(660,140203706269886),(667,140202632290479),(670,13208364209366676987945),(673,1148536115432849510),(676,9003074085041038983270),(677,1148547110549250150),(678,1603338098971090985),(679,140203504681062),(689,140199544889446),(690,122608030015634),(691,954863184547471444),(704,8781695136259584483430),(705,121510263521333),(718,201218077835310),(719,1148545463496261734),(729,12617957430),(733,106115691405456),(743,1031423831544315944),(745,1148547111555825837),(746,11437445230550093045801),(755,32644834507276463230066724),(774,56631627546665),(779,12953460894),(780,140200686117008),(782,999917878962077875),(796,140200551866512),(798,130855843791017),(812,3481897),(813,3514709),(817,1053962173263708200),(818,15385134061506068627506),(820,3481959),(822,4787228079226556281432398797979805),(825,73751411787513495148535941),(827,3514649),(828,36876037982439517922369577),(830,1053962173263806516),(834,106114751766686),(835,3547433),(836,9224227824150620053674),(839,11879653534),(846,130856716443824),(848,9408708773487171707040),(849,3547447),(851,3416379),(853,1148539964797468849),(854,126034501659974905484509220),(855,13134568225872584024105),(857,26642923591),(859,106114550341789),(861,117657945448533),(863,869299743725289516),(870,9408708775686396313757),(877,139648849559684),(878,1026909785281298532),(880,3416421),(887,7859159751647963676829),(890,584366036150313937223810293917),(891,302076110149711844191169101844),(892,1053962173935091798),(893,828758000290529438),(896,1053962173263577112),(899,3416445),(900,954852191243370580),(905,8043699256027015127211),(907,11363577188362718978073),(908,584378730055891841214181515404),(909,66498041364285305107202188),(912,75564985015906321535549584),(914,65894279507321682803384404),(937,6980042805),(950,140204243247326),(951,89464348029142592689324040),(953,121506639339669),(955,140203706245335),(965,954865381221572661),(967,8080529691580627656851),(980,1053962173263740972),(1013,140204578537530),(1022,127558718431396),(1030,792721505616273548),(1038,7895936130260004798553),(1042,963872580610531381),(1047,139649519951925),(1066,886458763938104537795170590761),(1071,15637332056),(1077,1603340847884836900),(1079,64878166073429),(1082,1607818055877279780),(1085,3383607),(1086,3383655),(1087,14563590248),(1089,9003002018649834406093),(1091,169328750534676),(1093,36876222409330266118463508),(1094,11363649245956488470569),(1099,11363464594523139973161),(1100,8707732492637753811089),(1108,9408695264887715373203),(1111,11363577188362450542617),(1112,3547445),(1115,886400735498763035597200613417),(1118,6980034645),(1119,1130524467246309524),(1122,2393542227302386202213211216969736),(1123,1071984268623225001),(1124,56523776100114064710279313),(1125,128105185050676),(1131,76774906955189633609343124),(1132,11879653420),(1134,9408839395470833500310),(1139,815240603533221972),(1141,11363649243207575085076),(1143,65289668996545128644722841),(1144,9224227823600461521050),(1147,1148555359906439351),(1148,13135108706756270260260),(1152,106115556081708),(1157,9002857884217620324500),(1167,14295441557),(1168,31133566376635756515336233),(1173,869298094524932256),(1174,9408708773487305965718),(1179,10805813401),(1180,1148545462288375977),(1185,107598382910851808959569961),(1188,6899897530218219479124),(1192,1099007517265797316),(1194,9003002020299303198916),(1202,73752924596188818204934349),(1210,819747499144962088),(1212,89464311135655545251635236),(1216,1387141124380270633),(1218,71334187369106840803901597),(1224,8670816494189718904986),(1226,32644797613767974040444964),(1231,134155788370125),(1232,106115557138476),(1234,64878099079256),(1238,11437445230550361497641),(1246,65289853454974268908798100),(1247,1112510068736827588),(1248,11437512780696078565398),(1249,604183655027375604965594791973),(1258,954869236559683668),(1259,8560118009301034123409),(1261,2393557092557860895833532154454036),(1262,139652741988438),(1263,1071986469257142469),(1264,12953559221),(1266,869299193969451168),(1272,28412966877252667945926681),(1273,869295895300382880),(1274,11400511223751936237593),(1276,7859155248048000762009),(1278,869299193499615293),(1281,57180443566105),(1283,9003002018649834152084),(1286,105565599014957),(1290,1026942225304035460),(1295,1148555359705112759),(1299,1026926279700840485),(1301,130307430506668),(1306,732891939054736123709190619153),(1309,1148555360443310255),(1310,74357940975877835846017202),(1311,7121289991998519304368),(1315,130307497607301),(1317,1044949476518174896),(1334,1148555359906619582),(1335,1148547112965374128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480544 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe047817d0331 0x1dd20b1c6231115 0xd43ba413f827e 0x23c1c741658f16) (w 0x6243ba41798672 0x68e18183910313 0xf4a0dbc1490001 0x186441e41bb8286)) (q (w 0x19cc4548708837b 0x79e1ac87fe83ab 0x79c190828d0e49 0x12cc19d86290552) (w 0x7ae35b877483cf 0x101438481d304a9 0x7b619d80331152 0x19c00ec1230039))) (q (q (w 0x8b411f8227010a 0xc8c259816d0642 0x7be19d86290552 0x7bc12081ed0ee9) (w 0x89c0428067047a 0xc84116823f02da 0x18a415483230966 0x4b43ba40678676)) (q (w 0x7b60e181d30e12 0x4ca033c63f00cd 0x29e3b980a70066 0x7b40f3863903dd) (w 0x1c3aa41e780ce 0x104c03983030f22 0x29c0f387ff0d0a 0x212039c4b302da)))) (q (q (q (w 0x1272053c185031e 0x9f42e241e791ce 0x8fc146863883db 0x18a4033810911e2) (w 0xcec0398991107a 0x5f400e40678552 0xcc1b6833b038e 0x79a00ec63900c6)) (q (w 0x2324186831702f6 0x2524037833b059a 0x1c2405484768067 0x252400e803303a6) (w 0xda431c836b00de 0x1dd41ac836d04fa 0x17740ea8774803b 0x18a400e8645047a))) (q (q (w 0x20f403382a90676 0x3a409f87fe803b 0xce41e81230212 0x1712033c47d03ad) (w 0x186416b8149018a 0x5ac08f40738696 0x187a074c28b071e 0x1724336855301ee)) (q (w 0x63c0a486090ba6 0xd8430c83630fb2 0xa2c41e80e906be 0x1ffc019801d0682) (w 0xce0c78392803b 0x47e2b7829107c1 0x2ac1c980870fd9 0x21e181801d0f56))))) (q (q (q (q (w 0x21c30b81151079 0x129c08f8791096e 0x50c0b481930002 0x21e3ff883902ae) (w 0x1f208fc56f1271 0xa443ff407d8526 0x27541c541238f22 0x17c1f0413f8c32)) (q (w 0x3f4309806702ce 0x187c23e8483106a 0x20e42aa8605023e 0x1e442b780870eaa) (w 0x50c3ff8123107a 0x19c306883880cf 0x14dc07a800080cf 0x3d60a180fd02ce))) (q (q (w 0x47e0c281290001 0x120c41a80f51079 0x21c3aa806708fa 0xde40e240678ffe) (w 0x158c0de40878c2e 0x62426580870346 0xc0c033883d018a 0x52430c854e8247)) (q (w 0x31404885c70b32 0x120c303885e82d7 0x5ac1f7417b906a 0x1a740c7819882d7) (w 0x14a411f81bd0846 0x5ec07e87770eda 0x314124875502d6 0x19c00e80c5039a)))) (q (q (q (w 0x763ff883d0246 0x100c01e89df0a91 0x189c0324067818a 0x267c033858f047e) (w 0x1ffc00e80430bfe 0x424044401d907a 0x28fc027861680cf 0x13e17a833507ea)) (q (w 0x20f409f818d0ee9 0x22414181ea8113 0xd841b186fa8113 0x48e0e782910722) (w 0x4fe2de887f0001 0x20f404489d50995 0x156430284608113 0x3d60ac80f482d7))) (q (q (w 0x1d5441e816b106a 0x22418087910606 0x21200ec7ff003a 0x50c0c940898152) (w 0x5ee05a823e82d7 0x3a40c7834501ed 0x162c3d5828b0276 0x1d4c3ff82e306be)) (q (w 0x1f0c197829d0aae 0x28d44bc40e9803a 0xd3c1a6865900ee 0x79417185730d26) (w 0x1f6403d888d1242 0x1cac14e832f01d2 0x743e181b5107a 0x22c03f40778aae)))))) (q (q (q (q (q (w 0x25e43b786f301da 0x19642ce883505c2 0xd2c12e8a6d10f6 0x24842cd868d0d26) (w 0x159c395807b111a 0x1f640f2829b107a 0x155c00e87c3036a 0x1fc0b287fe80ff)) (q (w 0x1dc2c387ed0c52 0x1de00e87c3107a 0x1fe2b7814307a9 0x1dfc1a1808f1255) (w 0x144a045c8090602 0xa441e40e9839e 0x3b207bc4c101db 0x1f3407b82450992))) (q (q (w 0xcdc0a5871b01a6 0x912069c06f1012 0x4b409786db080e 0x1a1419b80d3062e) (w 0x18c1aa86b706ae 0x3b603788090b76 0x64a07bc5910e31 0x64a09dc08d03ee)) (q (w 0x5960a1893702ae 0x9120c4c0511381 0x1a411686db0f1e 0x1bc4c28255049e) (w 0x4b403086da831b 0x1bd4069406180de 0x912067c337019e 0x33a030c12f00c2)))) (q (q (q (w 0x18419b831f048e 0xa2c0c640cf81da 0xcdc06788990b76 0x8c40a280d2819f) (w 0x11c0a540d380c2 0x12a425380d3096a 0x8c40678405048a 0x912023c33700c2)) (q (w 0x4e4097822704a6 0x235c11881610d6e 0x212030c047066e 0x95411383fb013a) (w 0x1b6c01784070046 0x1ac0a8812d0256 0xfac390402380de 0x4bc38d806300d2))) (q (q (w 0x1401182450c5a 0xcdc023824300c2 0x1b6c03480f6800b 0x141f283ed056e) (w 0x1fdc3bf833700de 0x1eda002c32f105e 0x5a41c84017802e 0x1d3418087428047)) (q (w 0x50c2e0402f860a 0x962b48024808f 0x5aa030c32f0e8d 0x23c0598069811a) (w 0x2760a1819880df 0xe7a067c191036d 0x60c04240d3887a 0x27c09240ed8322))))) (q (q (q (q (w 0x101437c40f782d2 0x1640ab81ba824b 0x40c02689d68273 0xd22026c2fb06ba) (w 0x5161c8838b011e 0x10f421c810105d9 0x40a080c5f90bd6 0x29c1c8407d80fa)) (q (w 0x186431f81b68207 0x5862d480a70206 0x24dc04f80b3032d 0x10f401583208167) (w 0xae22d88bf08b2 0x48203cc0791479 0x50c04681c90082 0x189c08486448307))) (q (q (w 0x6363d1861506be 0x64635b84c900d1 0x68e05380f100d1 0x16843d481910ec5) (w 0x18542ef8a3b11ee 0x189450f41918f46 0x6ee0468456836f 0x1e8c30a8a3b0345)) (q (w 0x45430b85c48347 0x29c0cc41bd8c6e 0x10040dd41c58a6e 0x2d40e285f1037a) (w 0x6dc3d481a301e2 0x1e8c3d5818d0322 0x8bc026418d8f6a 0x1e8a026c07d03ea)))) (q (q (q (w 0x61430b407d9342 0x40c0b886168323 0x24b405686290c8a 0x1e8c15787b50c2a) (w 0x16f408a8198815b 0x23c0a280870c2e 0x6343d180290f6a 0x1f43b180ad0f3a)) (q (w 0xe340c8838a80fb 0x1e8a081c7a3015b 0x1afc08141918d7e 0x64403e41038f46) (w 0x56c3d4407d8206 0x152c05080c50c4e 0xfa42ad85590f62 0x1d1417d8781031a))) (q (q (w 0xbd43ce805105fa 0x1ed43d1835f00fa 0x28630b838e80fb 0x40e3048559116d) (w 0x1eb43a280eb0311 0x39c2a1816503c2 0x1a3443d861f0ab2 0x112444380290f62)) (q (w 0x1f43cf87810c12 0x1e8c3da80350f42 0x27c430b830881cf 0x7143d684d5022a) (w 0x1f43cf814301ea 0x1f43cf82a30f46 0x784124841e831b 0x22f417085530ab2))))))) (q (q (q (q (q (q (w 0x7043d680eb0092 0x634077817d0f52 0x240426583030e8a 0x1e8415180e70f3a) (w 0x1e04304808f006a 0x1ed43d1807d0f3e 0xa54141805e8093 0x56c01c85c70f52)) (q (w 0x1ec412480c50286 0x17e2a9855b0ab2 0x1e8a024c0490ec5 0xc0409140e781ea) (w 0x42404e80290f3a 0x15543d885930f52 0x30406f85c70aee 0x187c14885530286))) (q (q (w 0x12403e879f0c12 0x13544ed40498f46 0x29c0b485370e8a 0x10bc3d1804902ee) (w 0x1e7c30480e70f5a 0x1b32024c7b500fa 0x1ed446c87631342 0x83206fc7a30602)) (q (w 0x187a00cc0190042 0x1e8c30487b500be 0x1f43cf80df0f02 0x1d1401481648043) (w 0x1e7402487630172 0x186404b40218042 0x179450340498292 0x25c067863880bf)))) (q (q (q (w 0x33e04681fc80fb 0x37e3d1806f0ec5 0x1ed2058c6090161 0x8423f87ad01ea) (w 0x8606f87ab0f46 0x3f404b81670c31 0x18343c140df82b2 0x2260bf808881cf)) (q (w 0x77a091c6051349 0xa2c010416584fa 0x6364d687b882fb 0x12143e1806f0ec9) (w 0x3b400041918f76 0x46e0a1811a81db 0x5400580130739 0x6960a181a48347))) (q (q (w 0x6de1458337071d 0x167c0ddc2d90075 0x7942a9804303c2 0x17bc0328804838b) (w 0x154c0f281e10b3e 0x7fa032c1c50ab6 0x19442741c780de 0x3b2032c55b038a)) (q (w 0x165401040ed8286 0x820e4c5c9038b 0x56402041cd851a 0x8040d341d587aa) (w 0xa8c3a541a78286 0x16a4053800083af 0x5d44df41df8c76 0x165c29187010746))))) (q (q (q (q (w 0x174c0ef85c50b0a 0x77e145847d0286 0x1c041d1817512a9 0x16142cb85910a46) (w 0x14dc0a681bc83cf 0x1ca0dec0a71476 0x6f41c7818b03ae 0x11f430081df03ce)) (q (w 0x1aea039c28b0682 0x1d7c039875501ea 0x1a8c370854d0042 0x14f40cf86ed0dd2) (w 0x1d52039c5590a16 0x1d7a0dec6bb0306 0x1cc3ad81bd01ea 0x1d342ac86090c3e))) (q (q (w 0x84064874080e7 0x1d3403083330e96 0x1d1c16c82030616 0x21ec1a584f680c3) (w 0x3d434681450eae 0x841fb889704ea 0xd404784cb068a 0x15643a0875f0e9a)) (q (w 0xa6c16c82030616 0x18603980610e8e 0x14f41a580ad1009 0x1ce43d887d05ae) (w 0x7fc40280350fe5 0x1cc36f86af000e 0xa6c195832f0c66 0x120c07a8840806b)))) (q (q (q (w 0x213c039c8050c3e 0x1ec2ac86090193 0xb6415d830b006a 0x32201ac0610406) (w 0x3262ac86090a16 0xe3c0a2c08f03fd 0x4ca0dec2d70696 0x3c0c2823d0262)) (q (w 0x31c1ac81b70c52 0x1bbc16a811701b2 0x6b40de82990546 0x74300810b041a) (w 0x15640f28007090a 0x1534010828b0682 0x89c215400f8dc2 0xa8c1c78117014e))) (q (q (w 0x3c16d82e10696 0x1c0f286090516 0x1b842a680210682 0x72c0ba805c801f) (w 0x200407e81c1037e 0x1c039800f018f 0x1ba400e86a30d0e 0x120c24281910dda)) (q (w 0x3240cf810308fa 0x26f2007c5590c12 0x21ac1d181ad01ae 0x1b84319801d0a46) (w 0x1ba423e84850322 0x1564285853d033e 0x1a064c32b00c2 0x1824064855900e6)))))) (q (q (q (q (q (w 0x3e0308035001e 0x102012c47d0049 0x11f4063802501ea 0x20d407a87fe804b) (w 0x1c1f4861f004a 0x1842ac82030c12 0x1564501400f801e 0xa007c061001e)) (q (w 0x743e140038032 0x6403b86ae8033 0x67c374847f0dc2 0x20e2012c2d90a7a) (w 0xd62ac860910de 0x182443781830039 0xc47540618ab2 0x1bb445886a30d0e))) (q (q (w 0xe0f2853d036a 0x83c0d882750391 0x15a41e98045041a 0x7940cf847d0286) (w 0x150201ac0350ab2 0x21ec43e818908ce 0x31e44b868d00e7 0xc01a80730d01)) (q (w 0x41c0cf847f0e56 0x18242ac81e5001e 0x3c42e984fa8007 0x20140d2828b02ea) (w 0x18cc35740358286 0x1b7c01d803500f6 0x213a039c00f05b2 0x21f429e800f006a)))) (q (q (q (w 0x55c0a1812100e6 0x67a001c003001e 0xc0108333018e 0xa6c0f285590c12) (w 0x3ec35980f88007 0x6242ea854102ba 0x9e4346887b10fa 0xccc1fb889704ee)) (q (w 0xa6c0f285590c12 0x50c2b485c8806b 0x1ec420859500e7 0x5a4145818b104a) (w 0xd4010803b1002 0x3c16c80030e5e 0x129c09240038082 0x40c985c514de))) (q (q (w 0xe440b086190292 0xde408a80a2806b 0xc0c26580350c2e 0xec23e880102d2) (w 0x182416c86810c3e 0x3cc0cf40358bfe 0x211404381150b7a 0xc0c1c880ad0c2e)) (q (w 0x21f442a834b02d2 0x794007803510f6 0x8201ac8010ab2 0x1ee0b4830313e6) (w 0x1b8440080878a9a 0xd4420853d0dd2 0xd6001800f0f8a 0xe4406881e901ed))))) (q (q (q (q (w 0x11f423f811b003a 0x156416c861f0076 0x3c0b483030c12 0x174c33e403b806a) (w 0x153408d80f10042 0x1ba437087cd004a 0x69429e8001094e 0xec3e481570286)) (q (w 0x3c0b480350006 0xf8408d87cc8147 0x50c0d28001094e 0x147c01d88cb02ae) (w 0xc00781690146 0xec00187ba8077 0x28c03080348147 0x4c4078871280c3))) (q (q (w 0x23c40e1802b0642 0x18a44fc833b01b6 0xae06886010552 0xa8c31180bf0cc9) (w 0xe8c02280708147 0xac47c820d0c72 0x8405187e51386 0x1a8c34386e10a9a)) (q (w 0x3440cf86ed0dd2 0x142c29e81570c02 0x20143dd8809004a 0x15640f2800f0406) (w 0xd401d80610c12 0x1132001c0410006 0xf142f185f10382 0x15041db861d08e2)))) (q (q (q (w 0x184c2ac869f0cd2 0xd2c0cd402581fa 0x9417082d701c2 0x3f40cb800107f2) (w 0x57c0f286090c26 0x3c0b4829b0006 0xa40cb40258376 0x1dac05989370ffe)) (q (w 0x57c012880901fa 0xca2012c00f0006 0xae30980970956 0xac1a583590319) (w 0x3f40cb800107f2 0x5a4001815f0f9a 0xae01287bb001e 0x3f423885f101bd))) (q (q (w 0x15041db87cd0c26 0x1eec015869f0cd2 0x57c0f285590c12 0x96012800f0006) (w 0x1ba4370800f010e 0x26b43f9402b8a7a 0xf84055834b0ad2 0x47c0c386170046)) (q (w 0x57c0a181a50002 0x3c015830302d2 0x7fa015c0250006 0x9d410581ad04ce) (w 0xee4f08392806b 0xac34f8659006a 0x7942ac81690606 0xae4048025001e)))))))) (q (q (q (q (q (q (q (w 0x57c3f2862900f9 0xc01580fd001e 0xfe43f58048806b 0xd40b48001032e) (w 0xac07e800f02be 0x8e410540358006 0x196418986350476 0x1a6c34f86a70e0e)) (q (w 0x188c15181e505ae 0x1aac01140458662 0x8425b80450696 0xc0c3508001032e) (w 0x12607e815f02d2 0x11c407083b70095 0x11ca025c61311ba 0x9c405d8373076e))) (q (q (w 0x17c404b86410696 0xc4415180490096 0x184c0af81e505b2 0x1564304803501fa) (w 0xc0158025001e 0x3e0c887468007 0x82002c0051011 0xcfc0104025868e)) (q (w 0xd61a280208057 0x82024c2890041 0x165c010404b83a6 0x1c62c8802080c3) (w 0x8203ec2370465 0x8dc14b406b80d6 0x1b611b806c810f 0x8204bc2850041)))) (q (q (q (w 0x18c01040a384f6 0x2ae342802080c7 0x289a059c2350041 0x242c01040bb846e) (w 0x31e11b8a2a817f 0x82064c0cb0041 0x7b401040cb826e 0x860b2802081a3)) (q (w 0x366200840508ad 0x2fc16a804b01a5 0x11540188a148097 0xa6c03b82e28063) (w 0x143a00cc0190fb2 0x20203bc5bb031e 0x1bc40440818172 0x44029406f8efe))) (q (q (w 0x3940c0801b0fc6 0x23c4ee842f0102 0xa401f84bb0efe 0x434060858502c6) (w 0x44434a86770cb6 0x7cc39e829d0e2e 0x20f440482910172 0xdd43f1401180de)) (q (w 0x69c02989dd0037 0xfe037883d1012 0xfc0d581790efd 0x3042e3858f0052) (w 0x20f440482910286 0x443fb856b00de 0x14c00d88448023 0x213c30f8555004e))))) (q (q (q (q (w 0x20240f980510022 0x1e6a008c06f107a 0x140088007800e 0x1f3404580068023) (w 0x7c3cd40118022 0x7e4fa88ae8037 0x5dc17d804d0721 0x7a013c2910022)) (q (w 0xa40cc89dd09aa 0x171c2bb813b107a 0x1f8c0a180c10ade 0x440bb8291004e) (w 0x202404587cd000a 0x23640604005800e 0x4603b80ac800f 0x1d7a013c0ab071d))) (q (q (w 0xd40ff4005800a 0xfe49b81fe806b 0xc2026c20908b5 0x5c4020811d0072) (w 0xf84122868f0252 0x40c983ff094e 0x55c09c814300fe 0x6c01f80590ade)) (q (w 0x6e0338005800a 0x1e22011c6170045 0x160c3dd403193c2 0x6600c879080a7) (w 0x1d4a02cc08903fd 0xa4406040678906 0x15542ac879680df 0x1fe0bf81fe80ef)))) (q (q (q (w 0x272044c0a903fd 0x3c073408b80b2 0x121402d408f8f92 0x7e403e827280b7) (w 0x7fa03ec1130706 0x3c44b240a98672 0x3540ff40bf8bfa 0x4619a801081a7)) (q (w 0x2b206ac1d90331 0x1d617a83f500ea 0x120416182071189 0xa6c03280b901d6) (w 0x36e0aa81fe80cb 0x180422d805f0095 0x17e01481a48097 0x1d6c420806507d1))) (q (q (w 0x1402881a501ea 0x12032c8050052 0x17d405f40df81fa 0x4844a881a3033a) (w 0x2341d581430ad2 0x1205fc5fd019e 0xac0ff40c5818a 0x2d605a8a4a8057)) (q (w 0x7fa067c1090009 0x15a43fe4025804a 0x3962b580e881c3 0x32a01cc03d0071) (w 0x55c076403d856a 0x39e19981a08197 0x12074c6290009 0x184c00240eb8c2a)))))) (q (q (q (q (q (w 0x3d6312800481db 0x1207dc6270009 0xda400240fd8492 0x42631f80048207) (w 0x12085c5a10009 0xd7c002410d8b52 0x44e1ac80048223 0x1208dc36f0009)) (q (w 0xd8c002411f86c2 0x4961b580048243 0x1208ac1150009 0x190c00241298a52) (w 0x4ce32280048263 0x7fa002c6410009 0x4ac0ff412d825a 0x4be09781fe8257))) (q (q (w 0x7fa035c06b03fd 0x2f40ff40c38186 0x18e03181fe817b 0x7fa077c0ef03fd) (w 0x5440ff4137829e 0x4ee0a581fe8273 0x3420a5c10d0261 0x1a3c31e414f80e2)) (q (w 0x15bc05a84a482a3 0x112c3c441558d1e 0x15c05a81d482bb 0x50c042868f02aa) (w 0x22406a40578ade 0x356077805c816b 0x26c0aac07f0109 0x82422c409b832e)))) (q (q (q (w 0x40c0fd4161923e 0x21d44a14103824a 0x247c0264163836a 0x824034404d813e) (w 0x11e100804682cb 0x82a0b8c0630271 0x10142e041758d06 0x3ec07a81a3083a)) (q (w 0x4841748131019a 0x31407e86170636 0x3360d180cc82ef 0x3f42f780fb01ea) (w 0x5fe0b980ca82f3 0x6060a1820107a9 0x4ca0c1c9e100e9 0x185a099c0eb0222))) (q (q (w 0x2b41c9828302fe 0x4a20bfc16913c2 0x3f40664187821a 0x24a00dc1790036) (w 0x14098813d02e6 0x231a049c22f01fa 0x212066c56f0286 0xea09ec121023e)) (q (w 0xc062403b828a 0x6260ec805c82e7 0xec0c5c577080a 0xc331418d8b72) (w 0x101406281d9093e 0xc0417a85770b36 0xe3a0c5c18d0316 0xa4401d418d93c2))))) (q (q (q (q (w 0x10c00d41918602 0x8040c584050b1e 0x3f40bb841e8337 0x66c20a89e100ea) (w 0x33410085c702fa 0x5de0c584050286 0x5400983a102a5 0x5fa0a9c00b0346)) (q (w 0x2c43a5419b8606 0x11625b85b3008a 0x2cc09a82c90275 0x76400a801300c6) (w 0x5dc202804500e2 0xc0c17a8209003a 0x25d41f487428163 0x44c09e811f0162))) (q (q (w 0xdf41bf83770242 0x3340bb82f50606 0x8241a5801d0316 0x4f430b80328163) (w 0x2ce01880338242 0x5dc4f0817f0089 0x460088209003a 0xd2c008817d0075)) (q (w 0x62c06680b10166 0x3340bb818300ee 0xa5409e40118316 0x62c00885690b8e) (w 0x61c05340118286 0x114c03c401d8282 0x2540c083b50c02 0x29408180870012)))) (q (q (q (w 0x1409880dd04c2 0xaa410080fd0b8e 0x6e42f340098286 0x37c0768004808b) (w 0x52409e8128800b 0x1e60b480010b6e 0x5bc02e811101fd 0x11c423d815f0252)) (q (w 0x4c0d180df01da 0x4a409e805c810f 0xf2c1e780a5012a 0x5400985c70736) (w 0x163c2b48a470346 0x17204ac143080a 0x2960a185c702fa 0x179a058c40500b9))) (q (q (w 0x1540da813d13fa 0x1ec0b483cd0cfa 0xe6c0d1814302ae 0x15600a80130016) (w 0x2c402a881d0245 0x16fc100856f0cc6 0x5400980a50aa6 0x12dc20a84fb0016)) (q (w 0x2e04a84050b0a 0x4e008801d0319 0x82402d847f0ea9 0x47c00e40158ea6) (w 0x54047401d814e 0x23bc104802c802b 0x50c09e811f101a 0x20e2016c157003a))))))) (q (q (q (q (q (q (w 0xcac10488bd0032 0xb41c8838f05fa 0x540ab8079022a 0x154c04a8013003a) (w 0x804020856f0b7e 0x3ac08d8130802b 0x82445e87fe8033 0x5600a8553003b)) (q (w 0x423e89a51009 0x54408a81290132 0x171c30381430f12 0x24c3c4402d8286) (w 0x1ab40ba402d805a 0x10610188050176 0xccc50680090f75 0x10142c284b70082))) (q (q (w 0x80c2bc80710af6 0x242ad88048013 0x15e407e80dd03c2 0x260a185c704ea) (w 0xb400485590039 0x45409440098af6 0x2414a8617027a 0x50c00580150b8e)) (q (w 0x45430b4009812a 0x4c00ac1290017 0x156c07387c50022 0x210425b80cd0f26) (w 0x2437c8071012a 0x7640048801080a 0x3ec07a80868013 0x101400480050be2)))) (q (q (q (w 0x234014823e8013 0x50c20283e10cfa 0x62c2dc85770b6a 0x1712004c1d90012) (w 0x4600480010212 0x12a009c0f11105 0x7606b80250412 0x4c2012c2af0fbd)) (q (w 0x4f40bc802d818a 0x4c2020c0fd018a 0x280a025c11101d6 0x4ac19140558aa6) (w 0x3142e340798056 0x80c2a980770286 0x6642b2813880f7 0x2012043c1450186))) (q (q (w 0xce40280ad0066 0xe2c1c680a3014d 0x1ec06280148127 0x2c40240958ab2) (w 0x2440a480408133 0xca020c0c50b8e 0x212019c80513c2 0x72048c7210256)) (q (w 0x166c0b9401d811a 0xe3c0a685c4814b 0x4a404c838e815b 0x1e5c05289e1028a) (w 0xcc17a87df0602 0x242e24099900a 0x524059c1990163 0x280c42080df014a))))) (q (q (q (q (w 0x1e5c17a87df027a 0x2641bf837d0602 0x1ea04cc033100a 0x2643cb809506fa) (w 0xce40280330602 0x1ee09481150045 0x1d6a008c0110325 0xce40280330336)) (q (w 0x4ca043c08701b5 0x4540554099819e 0xc6409580268177 0x13ec03580ef0272) (w 0x514015862d0c56 0x2440328024804f 0x25c02480a30f2e 0xcc3e48113071e))) (q (q (w 0x1b72012c805006a 0x4bc09680d3007a 0xae031817101b6 0x17e4157804d0191) (w 0xe3c05580790bca 0x20e4104802b0b76 0xd40198027004a 0x1bda012c805028a)) (q (w 0x5c406d8127015e 0xa7401a813d00c6 0xcc3e4832f0c46 0x5f41c740278696) (w 0x1f2401480270057 0x9e40280350066 0x1fcc01381651071 0x964028145004a)))) (q (q (q (w 0x9e1c681210155 0xcc3e4805f1009 0x8240d2403d9072 0x15a01ec03d100a) (w 0x42c0cc84fb022a 0x3340a180c7021a 0x154c148804100de 0xa403283e90f2e)) (q (w 0x51401280511072 0xcc3e4875b100a 0x44c0548146804b 0x8bc0204049828a) (w 0x594012404d8522 0x1f7c01e8805028a 0x76c0d2875a804b 0x1e5c41c8029012a))) (q (q (w 0x201408880330f92 0x20140a28165004a 0x51408889e48067 0x940198805007b) (w 0xce08a80ca804b 0x8040238009035d 0x4540cc405f8286 0x3a4092814a80cb)) (q (w 0x47406f810480d7 0x18340234079832e 0x174400810b08fe 0x764077800901be) (w 0x55c0a181930002 0x1ffa023c025007e 0xfc3c4804702ca 0x37c08d8128808f)))))) (q (q (q (q (q (w 0x181c30488010fa2 0x56406f85808123 0x8041f486071002 0x1ffc242860d018a) (w 0x118440040958ab6 0x21406f810d0122 0x23403f8089032a 0x254104814300d2)) (q (w 0x11c3a680250ab6 0x55c0b540478f12 0xce041803280d3 0x1607a810b0009) (w 0x33c05a81550331 0x1c4030810d00ba 0x50c00385c70012 0x1e02388d90ade))) (q (q (w 0x174030c10b0b81 0x1c60ec80ef0012 0x1fe03f81150139 0x43406280570829) (w 0x1a3c0a880c10216 0x15bc0a1807100fe 0x1052003c007008e 0xdc040404781b2)) (q (w 0xc9201bc0510172 0xf2403c405182fa 0x247c0b08193026e 0x8240038145013e) (w 0x51401a801d00a2 0x31402f401d800e 0x64c1e480f680af 0x27c48f82fd02c2)))) (q (q (q (w 0x1a22038c209028a 0x26a03cc33501d2 0x5c405e81190aca 0x54a03fc06301b6) (w 0x2940a481a9029e 0x1fc0ec80ef0042 0x2ac03183930616 0x44c090813d023e)) (q (w 0x3f401a814505b2 0x8601a81450056 0x47c055807f0725 0x5140898121027a) (w 0x1d0c014802b006a 0x8403fc7910f06 0xc2a010c035028a 0x2ac0318393101a))) (q (q (w 0xd40a28121027a 0x2ec0944081800e 0xc2cd8081071e 0x1c01a82d9028a) (w 0x740a2802100fe 0x76003803505b2 0x53c05980cf0e01 0xc0c0528149039a)) (q (w 0x48409e80ab0076 0xd40a2802b028a 0xbc013803a8043 0x51401a801d0042) (w 0x33c33e401d800e 0x7340a780b30043 0x42013c0a50292 0xae0b4813d0292))))) (q (q (q (q (w 0x3f407a837b0261 0x185c43f8010805f 0x1824090813d0292 0x1c0a280250ab6) (w 0x64c067817a8077 0x58c23e8447032e 0xccc01784b70892 0x162c006829b01ce)) (q (w 0x2c4034402f8ab6 0x29401981430c2e 0x1a60038145000e 0x27841c780a50029) (w 0x5940a2802f0e8e 0x1c0a2803b00d2 0xaa00ac025003a 0x17a015c1210c2e))) (q (q (w 0x1e0c00680c502ae 0x9400a87430336 0xaa00ac01d000e 0x4442d9401d88fa) (w 0x24c17e85b28057 0xae00380350056 0xbe0a28035071d 0xac3a4811102fa)) (q (w 0x1d4a015c015000e 0x66c08887b7003a 0x942ad8015000e 0xee0cd87b6803b) (w 0xccc2f384b70349 0x6cc2ad80070b16 0xcc0114069804a 0x54034803b05fa)))) (q (q (q (w 0x7600e802b000e 0x1ec08a85bd0331 0x1c43c880290046 0xe341c880310f06) (w 0x743c2811105fa 0x7600a800702d2 0x1f2011c47d02d5 0x3d406f829d05c6)) (q (w 0x1ac00c81290e96 0x6140538617021a 0x179c3a984b70046 0x6cc2ad858b0666) (w 0x663a1811101d6 0x1d2400c81830e8d 0x540038025003a 0x11f40b340158056))) (q (q (w 0xc2c01a83928033 0x48405581070576 0x21a00ec13d031e 0x2940a480d10012) (w 0xd403185b3004e 0x9e003818f0156 0x4623e81430021 0x48409e801d004d)) (q (w 0xc2a00ec0070226 0x9e1c8838f1342 0xae08a80ab005d 0x434053817d004d) (w 0x1c00e802b0252 0x444017401d820e 0x1c0be8007003a 0x53c331401d802a))))))))) (q (q (q (q (q (q (w 0x4f40848149039a 0x5f401780cf022a 0x5643c94027800e 0x2cc06280771406) (w 0x1e140c781490002 0xae0038111027a 0x740be8027005e 0x187a00ec015000e)) (q (w 0x4f40c7855b0022 0x185c08880df09a6 0x185c05940118242 0x643068149018a) (w 0x48409e818f0022 0x15f400986f88023 0x11f4241805b015a 0x23c306833500f2))) (q (q (w 0x17742f580fd001a 0x4408380a50262 0x185c06780df004a 0x4e0748007022a) (w 0x120c30680fd0059 0x4407480130fb6 0x4e012800701be 0x38c250839701f1)) (q (w 0x9e443d80b705ae 0x7944ca86790dbe 0xcc4311850b0a9a 0x1fbc397805f0546) (w 0x162c23e8483090a 0x156c052861f0366 0x6423087da8033 0x156c06f84d30026)))) (q (q (q (w 0x772009c025000e 0x29c062860d08fa 0x4c00cc129021a 0x4e01280070022) (w 0xccc02284b70045 0xb404780a70c1a 0x1c074804f00d6 0x3ac012855b0b16)) (q (w 0x40407a8046804f 0xbd4300804b0b8a 0x2604053800f021a 0x1b9425b88b10046) (w 0x188c02b854d0cf2 0x16c3f781430662 0x45430b847d0906 0x4400980df004e))) (q (q (w 0x41c00e8025000e 0x8040204013802a 0x45430b80130c1a 0x4400c8025000e) (w 0x171a008c025000e 0x4f4084814900aa 0x45430b80df0f26 0x154c2aa80408027)) (q (w 0x120c30b861f0033 0x182408a80df0f26 0x48430b802a804f 0x4fc1c7402b800e) (w 0x1dc00687830062 0x4a408680c5014e 0x1c30480270056 0xc403a400d804a))))) (q (q (q (q (w 0x1e4c00c8066804f 0xae08a80df0c2e 0x31405380f30245 0x50c0158129021a) (w 0x1e1408880270f06 0x9400e8011001a 0x1ba006c015000e 0x6430f80230012)) (q (w 0x51402686050522 0x1e0128007001a 0x3ec04c400d817e 0x562b680068023) (w 0x1a00cc5ff000d 0x714003401d839e 0x9e2c98006804b 0x1a015c569000d))) (q (q (w 0x173c003402d8b1e 0xc60ad8006805f 0x1a01dca47000d 0x39400340418086) (w 0xe601c80068087 0x1a022c073000d 0x384003404783a2 0x5f401285c8800f)) (q (w 0xe400d40258286 0x31410081430062 0x7640cb401b8082 0x30c1684039819e) (w 0x540124041855a 0x9c01081988097 0x1bc0a18009005a 0x142010c783028a)))) (q (q (q (w 0xd60a280350096 0x9c0cc80cf047d 0x1bc0a18009005a 0x1e42025c145001a) (w 0x1be2025c04b038e 0x45c380849f006e 0x64c0ac8049019e 0x50c01680270332)) (q (w 0xa4199814500de 0x56400f8792804f 0x64c3a1878509aa 0xa40a180270332) (w 0x51401a83330096 0x960158024803f 0x114023802d0cc5 0x66400881150c2e))) (q (q (w 0xa401e81430056 0x514010801f0096 0x1814007861e8023 0x3e00d80110ab2) (w 0x8c1f0800b0001 0xe423e81430056 0x15640a2875308fa 0x6008800f0036)) (q (w 0x2e00981150141 0x240ec80610cc5 0x1d0c005819901de 0x5140c881430056) (w 0x2e15d801713c2 0xbd41678041005d 0x2e00589e10032 0x43c09c803b00d9)))))) (q (q (q (w 0x185c14a819902da 0xc42e085c70012 0xac2d980030b36 0x9400d81450286) (w 0x40c1800b13c2 0xac01981e28003 0xe40ab81a50286 0x60008157028a)) (q (w 0x192001c2650035 0x26140868f00b2 0x17408680cf0115 0x172402385c7005a) (w 0x2600081430012 0x622005c00100a6 0x740008009000e 0x5400580190086))) (q (q (w 0x76406a4007801a 0x1c0ae40098002 0x1ffc3a684850c0a 0x2e00d8001001a) (w 0x3600680010ffd 0x1e22007c5590035 0x440040118002 0x3623f800c8003)) (q (w 0x22005c03f0015 0x340118001000a 0x44005800f0006 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h64 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480544 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4071 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u101 Z1937 101),(R u121 Z2982 121)⟩,⟨(R u71 Z328 71),(R u120 Z1215 120),Z2227,Z3508⟩,⟨Z541,Z1431,(R Z2484 u128 128),Z3866⟩,⟨Z790,Z1640,(R u101 Z2742 101),Z3980⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,Z2052,Z3105⟩,⟨(R u1 Z392 1),(R u57 Z1245 57),(R u37 Z2281 37),Z3578⟩,⟨Z596,Z1495,Z2545,Z3908⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),(R u120 Z2834 120),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,(R u121 Z2106 121),(R Z3258 u128 128)⟩,⟨Z470,(R (R Z1312 u28 28) u58 58),Z2362,Z3708⟩,⟨Z689,Z1537,Z2619,(R Z3939 u14 14)⟩,⟨Z894,(R u100 Z1845 100),(R (R u120 Z2906 120) u128 128),Z4024⟩⟩,⟨⟨Z285,(R u71 Z1161 71),Z2169,Z3353⟩,⟨Z493,(R Z1365 u28 28),Z2415,Z3776⟩,⟨(R u71 Z733 71),Z1588,Z2677,(R Z3960 u14 14)⟩,⟨Z917,(R u101 Z1890 101),(R u121 Z2932 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4078 u32 32) u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z991 u28 28),(R u101 Z1941 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z339 7),Z1222,Z2250,Z3530⟩,⟨Z550,(R Z1442 u124 124),Z2488,Z3875⟩,⟨Z796,Z1653,(R u62 Z2762 62),(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4119 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R u120 (R u100 Z2056 100) 120),(R u121 Z3144 121)⟩,⟨(R u65 Z424 65),(R u121 Z1268 121),(R u101 Z2307 101),Z3593⟩,⟨(R (R Z621 u5 5) u14 14),Z1499,(R Z2566 u58 58),Z3920⟩,⟨(R u65 Z849 65),(R u100 Z1751 100),(R u120 Z2841 120),Z4007⟩⟩,⟨⟨⟨Z158,(R Z4148 u48 48),Z158,Z158⟩,Z1109,(R Z2138 u58 58),(R Z3262 u128 128)⟩,⟨Z477,Z1328,Z2373,Z3716⟩,⟨Z698,(R Z1551 u126 126),Z2642,Z3943⟩,⟨Z902,(R u100 Z1857 100),(R (R u120 Z2911 120) u128 128),Z4028⟩⟩,⟨⟨Z290,(R u71 Z1169 71),Z2191,Z3385⟩,⟨Z500,Z1388,Z2427,Z3786⟩,⟨(R u71 Z742 71),Z1592,(R u120 (R u100 Z2685 100) 120),(R Z3964 u14 14)⟩,⟨Z935,(R u101 Z1896 101),(R u121 Z2936 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121)⟩,⟨(R u71 Z364 71),(R u120 Z1226 120),Z2256,Z3566⟩,⟨(R Z572 u28 28),Z1447,(R u121 Z2516 121),Z3881⟩,⟨Z800,(R Z1657 u128 128),(R u120 Z2783 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1073 u69 69),(R u57 Z2070 57),(R u64 (R u62 Z3162 62) 64)⟩,⟨Z443,(R u121 Z1276 121),(R u101 Z2316 101),Z3644⟩,⟨Z644,(R u62 Z1509 62),Z2590,Z3924⟩,⟨Z875,Z1755,Z2850,Z4011⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4161 u63 63),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1126,Z2145,Z3325⟩,⟨Z482,Z1337,(R Z2380 u126 126),Z3725⟩,⟨Z702,(R (R Z1577 u32 32) u63 63),Z2646,Z3949⟩,⟨Z906,(R u100 Z1868 100),(R u57 Z2923 57),(R Z4035 u32 32)⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1175 71),Z2217,Z3427⟩,⟨Z522,Z1392,Z2462,Z3824⟩,⟨(R u71 Z749 71),Z1598,Z2700,(R Z3969 u14 14)⟩,⟨Z948,Z1905,(R u121 Z2940 121),(R Z4058 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121)⟩,⟨(R u71 Z368 71),Z1235,(R u100 Z2264 100),Z3572⟩,⟨Z588,Z1489,(R u121 Z2529 121),Z3900⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),(R Z2804 u126 126),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1080,(R u121 Z2093 121),Z3253⟩,⟨Z456,Z1282,(R u62 Z2335 62),Z3665⟩,⟨Z680,Z1529,Z2604,Z3928⟩,⟨Z882,(R Z1787 u36 36),(R u120 Z2889 120),Z4018⟩⟩,⟨⟨(R u100 Z187 100),(R u7 Z1137 7),Z2165,Z3335⟩,⟨Z486,Z1341,Z2409,Z3754⟩,⟨(R u7 Z716 7),Z1583,(R u60 Z2656 60),(R Z3953 u48 48)⟩,⟨Z910,(R u37 Z1879 37),(R u57 Z2928 57),Z4041⟩⟩,⟨⟨(R u71 Z319 71),Z1194,Z2221,Z3439⟩,⟨Z532,Z1423,Z2470,Z3835⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z1634,(R u101 Z2732 101),(R (R Z3973 u14 14) u48 48)⟩,⟨Z961,(R u101 Z1933 101),(R u121 Z2944 121),(R Z4066 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4072 u32 32) u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 Z1938 101),Z2999⟩,⟨(R u71 Z330 71),(R u120 Z1217 120),(R u60 Z2233 60),Z3509⟩,⟨Z543,Z1432,(R Z2485 u128 128),Z3868⟩,⟨Z791,Z1643,Z2748,Z3981⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,(R u120 Z2053 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),(R u37 Z2285 37),Z3579⟩,⟨Z597,Z1496,(R Z2562 u58 58),(R Z3910 u32 32)⟩,⟨(R u65 Z843 65),Z1712,(R u120 Z2836 120),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4142,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2112,(R Z3259 u128 128)⟩,⟨Z472,(R Z1313 u58 58),Z2366,Z3710⟩,⟨Z691,Z1538,Z2632,Z3940⟩,⟨Z895,(R u100 Z1848 100),(R (R u120 Z2907 120) u128 128),Z4025⟩⟩,⟨⟨Z287,(R u71 Z1163 71),Z2170,Z3373⟩,⟨Z496,(R Z1366 u28 28),Z2418,Z3780⟩,⟨(R u71 Z736 71),Z1589,(R u120 (R u100 Z2679 100) 120),(R Z3961 u14 14)⟩,⟨Z922,(R u101 Z1891 101),(R u121 Z2933 121),(R Z4049 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),Z1957,(R u57 Z3013 57)⟩,⟨(R u7 Z340 7),(R u120 Z1223 120),(R u100 Z2251 100),Z3531⟩,⟨Z555,(R Z1444 u124 124),(R u57 Z2490 57),Z3876⟩,⟨Z797,(R Z1654 u128 128),(R u62 Z2771 62),Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,(R u120 Z2057 120),(R u121 Z3149 121)⟩,⟨(R u65 Z427 65),(R u121 Z1270 121),(R u101 Z2310 101),Z3610⟩,⟨Z628,Z1500,(R Z2567 u58 58),Z3921⟩,⟨Z859,(R u100 Z1752 100),Z2843,Z4008⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4152 u48 48) u63 63),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1121,(R Z2140 u58 58),Z3319⟩,⟨Z478,Z1330,(R Z2376 u126 126),Z3721⟩,⟨Z699,Z1553,Z2643,Z3944⟩,⟨Z903,(R u100 Z1865 100),(R u57 Z2920 57),Z4029⟩⟩,⟨⟨Z293,(R u71 Z1171 71),Z2193,Z3386⟩,⟨Z503,Z1389,Z2430,Z3789⟩,⟨(R u71 Z745 71),Z1594,(R u120 Z2686 120),(R (R Z3965 u14 14) u32 32)⟩,⟨Z944,(R u101 Z1898 101),(R u121 Z2937 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4089 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1005,(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121)⟩,⟨(R u71 Z365 71),(R u120 Z1227 120),(R u100 Z2258 100),Z3568⟩,⟨Z578,Z1469,(R u121 Z2519 121),Z3896⟩,⟨Z801,(R Z1658 u128 128),(R u120 Z2791 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1074 u69 69),(R u57 Z2076 57),(R u64 (R u62 Z3173 62) 64)⟩,⟨Z444,(R u121 Z1277 121),(R u101 Z2317 101),Z3645⟩,⟨(R Z647 u69 69),(R u62 Z1518 62),Z2591,(R Z3925 u48 48)⟩,⟨Z877,Z1758,Z2858,Z4012⟩⟩,⟨⟨Z184,Z1127,Z2148,Z3327⟩,⟨Z483,Z1338,(R Z2381 u126 126),Z3750⟩,⟨Z703,Z1580,Z2647,Z3950⟩,⟨Z907,(R u100 Z1869 100),(R u57 Z2924 57),Z4037⟩⟩,⟨⟨(R u7 Z315 7),Z1177,Z2218,Z3432⟩,⟨Z525,Z1393,Z2463,Z3825⟩,⟨(R u71 Z751 71),Z1600,(R u37 Z2703 37),(R Z3970 u14 14)⟩,⟨Z950,(R u37 Z1910 37),(R u121 Z2941 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R u100 Z2048 100),(R u121 Z3041 121)⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),(R u100 Z2267 100),Z3574⟩,⟨Z593,Z1490,(R u121 Z2532 121),Z3902⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),Z2806,(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1083,(R u121 Z2096 121),Z3254⟩,⟨Z460,Z1288,(R u62 Z2346 62),Z3670⟩,⟨Z682,Z1531,Z2615,Z3930⟩,⟨Z887,(R Z1788 u36 36),(R u120 Z2892 120),(R Z4019 u32 32)⟩⟩,⟨⟨Z188,(R u7 Z1146 7),Z2166,Z3337⟩,⟨Z487,(R Z1362 u28 28),Z2411,Z3756⟩,⟨(R u7 Z720 7),Z1584,(R u60 Z2662 60),Z3954⟩,⟨Z911,(R u37 Z1880 37),(R (R u57 Z2929 57) u58 58),Z4042⟩⟩,⟨⟨(R u71 Z320 71),Z1210,Z2222,Z3446⟩,⟨Z535,Z1425,Z2472,Z3841⟩,⟨Z785,Z1635,(R u101 Z2734 101),(R Z3974 u14 14)⟩,⟨Z964,(R u101 Z1934 101),(R u121 Z2945 121),(R Z4068 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4073 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1219,(R u60 Z2239 60),Z3512⟩,⟨Z545,Z1434,(R Z2486 u128 128),Z3873⟩,⟨Z794,Z1644,Z2753,Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u120 (R u100 Z2054 100) 120),(R u121 Z3142 121)⟩,⟨(R u65 Z415 65),(R u57 Z1251 57),(R u37 Z2291 37),Z3589⟩,⟨Z598,Z1497,(R Z2563 u58 58),Z3914⟩,⟨(R u65 Z845 65),(R u100 Z1749 100),(R u120 Z2837 120),Z4004⟩⟩,⟨⟨⟨Z141,(R Z4146 u63 63),Z141,Z141⟩,Z1107,Z2117,(R Z3260 u128 128)⟩,⟨Z473,(R (R Z1314 u28 28) u58 58),Z2368,Z3712⟩,⟨Z696,Z1540,Z2637,Z3941⟩,⟨Z899,(R u100 Z1849 100),(R (R u120 Z2909 120) u128 128),Z4026⟩⟩,⟨⟨Z288,(R u71 Z1165 71),Z2174,Z3382⟩,⟨Z497,Z1375,Z2420,Z3783⟩,⟨(R u71 Z739 71),Z1590,(R u120 Z2680 120),(R Z3962 u14 14)⟩,⟨Z926,(R u101 Z1892 101),(R u121 Z2934 121),(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57)⟩,⟨(R u71 Z361 71),(R u120 Z1224 120),Z2253,Z3563⟩,⟨(R Z569 u28 28),(R Z1445 u124 124),(R u57 Z2499 57),Z3877⟩,⟨Z798,(R Z1655 u128 128),(R u62 Z2773 62),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,Z2064,(R u121 Z3150 121)⟩,⟨(R u65 Z430 65),(R u121 Z1271 121),(R u101 Z2311 101),Z3613⟩,⟨Z631,Z1505,Z2588,Z3922⟩,⟨Z864,(R u100 Z1753 100),Z2845,Z4009⟩⟩,⟨⟨⟨Z181,Z4153,Z181,Z181⟩,Z1123,(R Z2141 u58 58),Z3321⟩,⟨Z479,Z1335,(R Z2378 u126 126),Z3722⟩,⟨Z700,Z1564,Z2644,(R Z3945 u32 32)⟩,⟨Z904,(R u100 Z1866 100),(R u57 Z2921 57),(R Z4033 u63 63)⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1172 71),Z2194,Z3388⟩,⟨Z512,Z1390,Z2432,Z3792⟩,⟨(R u71 Z746 71),Z1595,(R u100 Z2689 100),(R Z3966 u14 14)⟩,⟨Z945,(R u101 Z1901 101),(R u121 Z2938 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4090 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1011,(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121)⟩,⟨(R u71 Z366 71),(R u120 Z1228 120),(R u100 Z2260 100),Z3569⟩,⟨Z579,Z1470,(R u121 Z2523 121),(R Z3897 u14 14)⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R Z1075 u69 69),(R u57 Z2080 57),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z454,(R u121 Z1279 121),Z2325,Z3649⟩,⟨(R Z651 u69 69),Z1527,Z2593,(R Z3926 u48 48)⟩,⟨Z879,Z1763,(R u120 Z2886 120),(R Z4016 u63 63)⟩⟩,⟨⟨(R u100 Z185 100),Z1128,Z2161,Z3328⟩,⟨Z484,Z1339,Z2382,Z3752⟩,⟨Z704,Z1581,(R u60 Z2649 60),Z3951⟩,⟨Z908,(R u100 Z1870 100),(R u57 Z2925 57),Z4039⟩⟩,⟨⟨(R u7 Z316 7),Z1182,Z2219,Z3433⟩,⟨Z526,Z1421,Z2465,Z3830⟩,⟨Z754,Z1604,(R u37 Z2719 37),(R Z3971 u14 14)⟩,⟨Z952,(R u37 Z1912 37),(R u121 Z2942 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4102 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u120 (R u100 Z2049 100) 120),(R u64 (R u60 Z3057 60) 64)⟩,⟨Z386,(R u57 Z1242 57),Z2276,Z3575⟩,⟨Z594,Z1493,Z2537,Z3904⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R (R Z2830 u56 56) u63 63),Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4139 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1098,(R u121 Z2100 121),Z3256⟩,⟨Z467,(R (R Z1310 u28 28) u58 58),Z2356,Z3701⟩,⟨Z685,Z1532,Z2616,(R Z3937 u63 63)⟩,⟨Z891,(R u100 Z1799 100),(R u120 Z2895 120),Z4021⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u7 Z1149 7),Z2167,Z3339⟩,⟨Z490,(R Z1363 u28 28),Z2412,Z3763⟩,⟨(R u7 Z722 7),Z1585,(R u120 Z2674 120),Z3955⟩,⟨Z913,(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121),(R Z4043 u48 48)⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1212 120),Z2223,Z3469⟩,⟨Z538,Z1426,Z2476,Z3854⟩,⟨Z787,Z1637,(R u101 Z2736 101),(R Z3975 u14 14)⟩,⟨Z966,(R u101 Z1935 101),(R u121 Z2980 121),(R Z4069 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4074 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,(R u101 Z1940 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z334,(R u120 Z1221 120),(R (R Z2245 u36 36) u48 48),Z3515⟩,⟨Z546,Z1437,(R Z2487 u128 128),Z3874⟩,⟨Z795,Z1649,(R u62 Z2758 62),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4118 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R u100 Z2055 100),(R u121 Z3143 121)⟩,⟨(R u65 Z418 65),(R u121 Z1265 121),(R u101 Z2304 101),Z3591⟩,⟨Z599,Z1498,(R Z2565 u58 58),Z3919⟩,⟨(R u65 Z847 65),(R u100 Z1750 100),(R u120 Z2839 120),Z4006⟩⟩,⟨⟨⟨Z152,(R Z4147 u48 48),Z152,Z152⟩,Z1108,Z2128,(R Z3261 u128 128)⟩,⟨Z476,Z1317,Z2370,Z3713⟩,⟨Z697,Z1543,Z2641,Z3942⟩,⟨Z901,(R u100 Z1853 100),(R (R u120 Z2910 120) u128 128),(R Z4027 u48 48)⟩⟩,⟨⟨Z289,(R u71 Z1167 71),Z2179,Z3384⟩,⟨Z499,Z1384,Z2424,Z3784⟩,⟨(R u71 Z740 71),Z1591,(R u100 Z2683 100),(R Z3963 u14 14)⟩,⟨Z932,(R u101 Z1895 101),(R u121 Z2935 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57)⟩,⟨(R u71 Z362 71),Z1225,(R u100 Z2254 100),Z3564⟩,⟨(R Z570 u28 28),(R Z1446 u124 124),(R u57 Z2503 57),Z3879⟩,⟨Z799,(R Z1656 u128 128),(R u120 Z2780 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),(R u57 Z2067 57),(R u64 (R u62 Z3161 62) 64)⟩,⟨Z440,(R u121 Z1274 121),(R u101 Z2313 101),Z3620⟩,⟨Z635,(R u62 Z1507 62),Z2589,Z3923⟩,⟨Z869,(R u100 Z1754 100),Z2847,(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4157 u63 63),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1124,(R Z2143 u58 58),Z3322⟩,⟨Z481,Z1336,(R Z2379 u126 126),Z3724⟩,⟨Z701,Z1565,Z2645,Z3947⟩,⟨Z905,(R u100 Z1867 100),(R u57 Z2922 57),Z4034⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1174 71),Z2195,Z3390⟩,⟨Z515,Z1391,Z2434,Z3823⟩,⟨(R u71 Z748 71),Z1597,(R u120 (R u100 Z2692 100) 120),(R Z3967 u14 14)⟩,⟨Z947,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121)⟩,⟨(R u71 Z367 71),Z1229,Z2262,Z3570⟩,⟨Z580,Z1487,(R u121 Z2525 121),(R Z3898 u14 14)⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4133 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,Z2086,Z3251⟩,⟨Z455,(R u121 Z1280 121),Z2329,Z3663⟩,⟨Z679,Z1528,Z2594,Z3927⟩,⟨Z881,Z1765,(R u120 Z2888 120),Z4017⟩⟩,⟨⟨(R u100 Z186 100),Z1129,Z2164,Z3333⟩,⟨Z485,Z1340,(R (R Z2406 u48 48) u63 63),Z3753⟩,⟨(R u7 Z714 7),Z1582,Z2651,Z3952⟩,⟨Z909,(R u37 Z1873 37),(R u57 Z2927 57),Z4040⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1183,Z2220,Z3437⟩,⟨Z529,Z1422,Z2468,Z3833⟩,⟨Z758,Z1633,(R u101 Z2729 101),(R Z3972 u14 14)⟩,⟨Z958,(R u101 Z1932 101),(R u121 Z2943 121),(R Z4064 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1022,(R u120 Z2051 120),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨(R u1 Z389 1),(R u57 Z1244 57),(R u37 Z2278 37),Z3577⟩,⟨Z595,Z1494,Z2541,Z3906⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1703 65) 101),(R u120 Z2833 120),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4140 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1102,(R u121 Z2102 121),Z3257⟩,⟨Z469,(R (R Z1311 u28 28) u58 58),Z2359,Z3707⟩,⟨Z688,Z1534,Z2618,(R Z3938 u63 63)⟩,⟨Z892,Z1817,(R u120 Z2898 120),Z4023⟩⟩,⟨⟨Z284,(R u71 Z1158 71),Z2168,Z3351⟩,⟨Z491,(R Z1364 u28 28),Z2414,Z3775⟩,⟨(R u7 Z725 7),Z1586,(R u100 Z2676 100),(R Z3959 u63 63)⟩,⟨Z914,(R u101 Z1889 101),(R u121 Z2931 121),Z4044⟩⟩,⟨⟨(R u71 Z327 71),Z1213,(R u60 Z2226 60),Z3495⟩,⟨Z540,Z1428,(R Z2482 u128 128),Z3861⟩,⟨Z788,Z1638,(R u101 Z2738 101),(R (R Z3979 u14 14) u63 63)⟩,⟨Z967,(R u101 Z1936 101),(R u121 Z2981 121),(R Z4070 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
