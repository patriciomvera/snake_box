import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2472650 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 117660227125306) (lf 141839281831940) (lf 141839281831940)) (lf 90673421238059478307602444) (lf 12618104422856248672326) (lf 17249018073)) (node (lf 1204243) (lf 30239992635415) (lf 69825364451415) (lf 3211543)) (node (lf 103914654638235) (lf 140200686117051) (lf 131407277777095) (lf 3260747)) (node (lf 55528357404707) (lf 876621) (lf 140203773485231) (lf 3506557))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 136903762043081) (lf 208915397443644)) (node (lf 10537312403) (lf 16711606441) (lf 1585320401457348688) (lf 3359011)) (node (lf 6375596059) (lf 1441187618913386528) (lf 13282196222757368004680) (lf 3539287)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 2056437) (lf 92369446043676))) (node (node (node (lf 9887797121270329483268) (lf 1884262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 118209782145171) (lf 35738222026781) (lf 6913040483) (lf 3359031)) (node (lf 35736342749209) (lf 117111747289221) (lf 7449960491) (lf 3391845)) (node (lf 26940786663461) (lf 5704933395) (lf 2040053) (lf 109962437656616))) (node (node (lf 1187857) (lf 1466515) (lf 123709890978005) (lf 3514795)) (node (lf 10404224882845128286226) (lf 35738356244527) (lf 13134568224772871192612) (lf 3440961)) (node (lf 8265006124671624741008) (lf 57729796874311) (lf 7315497005) (lf 3285391)) (node (lf 10994736881380318609451) (lf 1531270608053633044) (lf 16712130791) (lf 125355869110316)))) (node (node (node (node (lf 10872832132) (lf 126456722931776) (lf 10872832132) (lf 10872832132)) (lf 130303739076749) (lf 118211661586583) (lf 1040507)) (node (lf 10134659219) (lf 11437512784544503578662) (lf 12913288357932668993566) (lf 3375385)) (node (lf 121508719730843) (lf 140200551866543) (lf 9076870067985174806694) (lf 3211601)) (node (lf 95119098552483) (lf 1925325) (lf 1007735) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 1753174) (lf 22541666164741) (lf 22541666164741)) (lf 12819226795) (lf 136903762026697) (lf 2089087)) (node (lf 10537312389) (lf 1116998272919339160) (lf 123710025212121) (lf 3227943)) (node (lf 10805829787) (lf 46734143692805) (lf 128108608659625) (lf 3277151)) (node (lf 30239724216359) (lf 15906611405) (lf 2056439) (lf 109961632350236))) (node (node (node (lf 112710479126669) (lf 2080894) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 53332555817045) (lf 141303889002688)) (node (lf 963870386419859607) (lf 35738221912093) (lf 15504023779) (lf 3506487)) (node (lf 53328528777241) (lf 1026937276964839556) (lf 16846266603) (lf 3539301)) (node (lf 26940786647049) (lf 14698586323) (lf 2023543) (lf 125355600674856))) (node (node (lf 5436088337) (lf 12550824099) (lf 123709890928797) (lf 3195149)) (node (lf 102815008792731) (lf 35738356211743) (lf 9003074085041039229092) (lf 3547567)) (node (lf 6644097059) (lf 12101532526851584983048) (lf 130307833233612) (lf 3359091)) (node (lf 129205167038635) (lf 119311307530437) (lf 17114783959) (lf 139649520484396)))) (node (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486540) (lf 9076770979996205891734) (lf 8523833451)) (node (lf 14161240211) (lf 12819292327) (lf 140202833862815) (lf 3490073)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 57731273498665) (lf 3424597)) (node (lf 15369281699) (lf 6241787981) (lf 1007715) (lf 3539327))) (node (node (node (lf 9740205152083120300036) (lf 126458870415456) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 16040583343) (lf 6376087579) (lf 14093884496544902398014)) (node (lf 1237015) (lf 94905178124557991190806554) (lf 141302345490649) (lf 3522857)) (node (lf 10671579287) (lf 11953868503918762827780) (lf 136904835899561) (lf 3375457)) (node (lf 10847144912193109418018) (lf 53331750395921) (lf 2056403) (lf 125354795368476))) (node (node (lf 918828892453732493) (lf 1466419) (lf 6510321749) (lf 3252619)) (node (lf 18143619751945) (lf 106115557187757) (lf 15504007331) (lf 3211583)) (node (lf 35736342700049) (lf 179227241136199) (lf 15772442795) (lf 3506535)) (node (lf 10920940892388331929636) (lf 14698569875) (lf 8121147447) (lf 139649252048936))) (node (node (lf 11879456909) (lf 1548453) (lf 1008927827197264028) (lf 3244303)) (node (lf 120409073885339) (lf 34638576148527) (lf 9003074085041038983332) (lf 3342663)) (node (lf 11476967587) (lf 128107132035271) (lf 1957999) (lf 3449251)) (node (lf 1053944579064430763) (lf 121510330671253) (lf 2039929) (lf 117659958689846)))) (node (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 119311441764553) (lf 17114816699)) (node (lf 15944596496389) (lf 1581239) (lf 1008928926708973726) (lf 3326235)) (node (lf 2214846487) (lf 11806208975238779502624) (lf 66527500738633) (lf 3408215)) (node (lf 125905424130181) (lf 7315497029) (lf 811059) (lf 117657945423896))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 14832853203) (lf 9445881521099734106302)) (node (lf 47830836387863) (lf 9224227824150619963546) (lf 9445746397716005191840) (lf 3375405)) (node (lf 14966579351) (lf 125908377215173) (lf 7449976939) (lf 3490145)) (node (lf 819750800968704162) (lf 123709085556881) (lf 1728691) (lf 139648446742556))) (node (node (lf 1302673) (lf 3959840787) (lf 6241820749) (lf 3326211)) (node (lf 1261025489527668744) (lf 12953559197) (lf 59930162274341) (lf 3326271)) (node (lf 87046200935750735069642768) (lf 15436792007) (lf 59930565189677) (lf 3359083)) (node (lf 1400875) (lf 46734814781461) (lf 7986798679) (lf 109962706092076))) (node (node (lf 11879587985) (lf 2007189) (lf 69825498701915) (lf 3457297)) (node (lf 981886983952621714) (lf 69823216672799) (lf 108203214755541699262988326) (lf 3539273)) (node (lf 8338730055520019054755) (lf 8560226109437932765320) (lf 1648378493627318318) (lf 3391869)) (node (lf 90671650296583557193433100) (lf 9002984002601856041108) (lf 8121139304) (lf 1490998))))) (node (node (node (node (node (lf 1204357) (lf 1523770) (lf 1204357) (lf 1204357)) (lf 95119232770189) (lf 12618104422856248672278) (lf 16712016089)) (node (lf 1543675923) (lf 34638307581975) (lf 69825364418591) (lf 3227927)) (node (lf 121506840682651) (lf 105015911309487) (lf 9076870068535266394310) (lf 3293515)) (node (lf 24741763391493) (lf 876635) (lf 140203773452463) (lf 3539325))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 123709622493385) (lf 208915397312572)) (node (lf 14295408787) (lf 2040001) (lf 1585320401457348640) (lf 3424547)) (node (lf 4228112407) (lf 1613893) (lf 13282196222757368004648) (lf 3490139)) (node (lf 1368103) (lf 14832738501) (lf 2007267) (lf 94568469331996))) (node (node (node (lf 9887797121271134789636) (lf 136354877866086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318524526761) (lf 14967070875) (lf 141304358969569)) (node (lf 118209782210711) (lf 4362575931) (lf 7181475939) (lf 3408183)) (node (lf 53328528793625) (lf 125908377182341) (lf 7181459499) (lf 3424613)) (node (lf 22542605918217) (lf 6107619411) (lf 16443547861) (lf 116559507521576))) (node (node (lf 1140957193) (lf 12550856883) (lf 123709890977949) (lf 3547567)) (node (lf 10404368998033204142098) (lf 35738356244511) (lf 13134568226422339960868) (lf 3473729)) (node (lf 1335331) (lf 57729796874309) (lf 13429720636300764741676) (lf 3309935)) (node (lf 10994736881380318601250) (lf 12544200348022960848916) (lf 16712130775) (lf 126455380754476)))) (node (node (node (node (lf 872488965) (lf 1572928) (lf 872488965) (lf 872488965)) (lf 6936768500368374268044) (lf 9076798002144061571270) (lf 1007723)) (node (lf 10403094675) (lf 11437512784544503578646) (lf 12913288357382577635358) (lf 3408153)) (node (lf 121508719763613) (lf 140200551866527) (lf 1908841) (lf 3260753)) (node (lf 11342749859) (lf 1925339) (lf 974947) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 136353804124246) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 136904298930377) (lf 69826975096895)) (node (lf 117108525670533) (lf 1531963) (lf 123710025212113) (lf 3375401)) (node (lf 10805829783) (lf 55530236715013) (lf 136904835915977) (lf 3293535)) (node (lf 56628003282983) (lf 14832738445) (lf 2023635) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 139654620758136) (lf 95118293049477) (lf 95118293049477)) (lf 864788446912544936) (lf 6510321755) (lf 3187075)) (node (lf 1253401) (lf 4362575917) (lf 15772459235) (lf 3522871)) (node (lf 35736342732817) (lf 1630279) (lf 15906726059) (lf 3359079)) (node (lf 57727112224777) (lf 14295916691) (lf 8523817079) (lf 126455112319016))) (node (node (lf 5436219409) (lf 12550824083) (lf 123709890863261) (lf 3326221)) (node (lf 120407194837147) (lf 69823350956087) (lf 8707908163813707907236) (lf 3178821)) (node (lf 6644129827) (lf 12101532530700077023240) (lf 130307833233580) (lf 3424627)) (node (lf 102816082649251) (lf 121510330785989) (lf 17114783927) (lf 102266795671606)))) (node (node (node (node (lf 4630618117) (lf 125357748158536) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 9076798002144061472918) (lf 8523833403)) (node (lf 7748434236364146507923) (lf 12819292311) (lf 140202699612375) (lf 3522841)) (node (lf 8117414157133615939724) (lf 9371810785588483047582) (lf 66527500755017) (lf 3490133)) (node (lf 11611218085) (lf 7315529805) (lf 1007699) (lf 85772107743256))) (node (node (node (lf 92918464454789) (lf 1835104) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 6107586587) (lf 141304358887615)) (node (lf 30238247673875) (lf 7010609527555859234970) (lf 141302345441441) (lf 3195179)) (node (lf 12819095707) (lf 11953940561512800755716) (lf 136904835670185) (lf 3408225)) (node (lf 127004935774371) (lf 53331750363153) (lf 2056371) (lf 126454307012636))) (node (node (lf 253969) (lf 3959873587) (lf 53332555767837) (lf 3260675)) (node (lf 1261025489527685140) (lf 12685107373) (lf 15772442787) (lf 3244351)) (node (lf 53328528744465) (lf 127008023060679) (lf 9224444023324234498218) (lf 3539303)) (node (lf 10920940888539839889416) (lf 981902380739747986) (lf 8523800679) (lf 100067101294636))) (node (node (lf 10805715081) (lf 1548437) (lf 995415378645057692) (lf 3260687)) (node (lf 120409073868947) (lf 34638576148511) (lf 1892455) (lf 3408201)) (node (lf 15235063971) (lf 128107668906121) (lf 69826438324327) (lf 3187075)) (node (lf 1053944579064422562) (lf 9003002018649834406084) (lf 8121139304) (lf 123157516910646)))) (node (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 136903762043093) (lf 16846250171)) (node (lf 46731190542357) (lf 1499305) (lf 1144037465621479582) (lf 3391773)) (node (lf 4228128799) (lf 1441187619047702576) (lf 66527500738601) (lf 3424599)) (node (lf 11611185285) (lf 5167947789) (lf 679987) (lf 1245208))) (node (node (node (lf 24740152582149) (lf 1867876) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605737) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 47832447000599) (lf 9224218816401005428890) (lf 9445746397715736690848) (lf 3391789)) (node (lf 14966841503) (lf 117111478853765) (lf 7315742819) (lf 3514795)) (node (lf 1035923583082487970) (lf 123709085524113) (lf 9224480056518695862450) (lf 94569274638376))) (node (node (lf 1433745) (lf 1499315) (lf 6241820701) (lf 3350935)) (node (lf 88520954929301) (lf 12684992669) (lf 13134568226422340206660) (lf 3350935)) (node (lf 123705863954589) (lf 1646665) (lf 7315742765) (lf 3457387)) (node (lf 32438613270563) (lf 51132995510293) (lf 7986798647) (lf 116559775957036))) (node (node (lf 14027071633) (lf 1098981675118133396) (lf 69825498701911) (lf 3490065)) (node (lf 1286173) (lf 96114251522628260181950494) (lf 108203214782563847118569510) (lf 3162443)) (node (lf 1351717) (lf 8560262138234951729288) (lf 1648386740300103726) (lf 3416479)) (node (lf 90673421238059478307651620) (lf 9003002017000365523092) (lf 991336) (lf 136351656640566))))) (node (node (node (node (node (lf 1335429) (lf 117660629778496) (lf 1335429) (lf 1335429)) (lf 130303739125925) (lf 12618104419007622332438) (lf 9445854497302812360920)) (node (lf 1812127763) (lf 65425170161687) (lf 12913153249393756520478) (lf 3277079)) (node (lf 121506572230805) (lf 105015911309471) (lf 9076870068535266394278) (lf 3342667)) (node (lf 55528357437477) (lf 181426532859980) (lf 131407344877742) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 136904298930389) (lf 1711434935858593852)) (node (lf 10537345173) (lf 2039977) (lf 1585320401457250336) (lf 3506467)) (node (lf 6375596055) (lf 55530505183301) (lf 136904835916005) (lf 3277149)) (node (lf 30239321546787) (lf 15906480325) (lf 2007251) (lf 100066027552796))) (node (node (node (lf 86321394720901) (lf 139653412798566) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783085) (lf 9224371956933029675162) (lf 141304291852480)) (node (lf 819742003801809042) (lf 4094124077) (lf 6778806307) (lf 3424567)) (node (lf 53330676293663) (lf 954875284611965060) (lf 109412288176133265261609002) (lf 3457381)) (node (lf 26940786663433) (lf 5839151123) (lf 2007269) (lf 117659019165736))) (node (node (lf 2214731785) (lf 12282388643) (lf 121510733455517) (lf 3178761)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 128108474425541) (lf 3506497)) (node (lf 2617548835) (lf 44535120437257) (lf 130307900350637) (lf 3342703)) (node (lf 102816082665643) (lf 1531274456545656852) (lf 16712130743) (lf 1409068)))) (node (node (node (node (lf 2483101701) (lf 136352327729216) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486564) (lf 8191327264458147414166) (lf 1007707)) (node (lf 14161191059) (lf 11437512780695877238806) (lf 140202833862875) (lf 3424537)) (node (lf 6936696433977169445004) (lf 140200551833775) (lf 66527500755045) (lf 3342673)) (node (lf 11611185315) (lf 15705260236) (lf 974931) (lf 3473791))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 9150593986187843141784) (lf 14093884496544902529118)) (node (lf 14295474325) (lf 94905178124558541550665770) (lf 141302345490653) (lf 3408169)) (node (lf 12819112095) (lf 46734412128261) (lf 136904835915945) (lf 3318163)) (node (lf 56628540153895) (lf 15906480269) (lf 2023603) (lf 117658213859356))) (node (node (lf 112711552966797) (lf 864788446912512144) (lf 6241869909) (lf 3195139)) (node (lf 18143619768341) (lf 4362575901) (lf 15369789603) (lf 3359035)) (node (lf 53328528777233) (lf 56630687899719) (lf 16040943843) (lf 3424615)) (node (lf 57727649128457) (lf 14698602707) (lf 8121147495) (lf 1376296))) (node (node (lf 82209907429036952849055752) (lf 1548467) (lf 121510330736797) (lf 3162383)) (node (lf 102814874558611) (lf 69823350956079) (lf 9003056068993060733092) (lf 3227973)) (node (lf 87650737709102135901454371) (lf 119310502125765) (lf 130307833036972) (lf 3539315)) (node (lf 837765199746654370) (lf 117112149942421) (lf 16577781975) (lf 109963377180726)))) (node (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 17114816747)) (node (lf 1220629) (lf 12282290327) (lf 140202699612319) (lf 3195163)) (node (lf 8117414155484147122316) (lf 1581121) (lf 66527500754985) (lf 3539285)) (node (lf 11342749829) (lf 5436448781) (lf 1007667) (lf 92369177608216))) (node (node (node (lf 756688309946753156) (lf 136354475212896) (lf 756688309946753156) (lf 756688309946753156)) (lf 26941189365801) (lf 104576584825608357357961242) (lf 141304358756543)) (node (lf 47830433718291) (lf 9224227824150620029098) (lf 9445746397716005191888) (lf 3309867)) (node (lf 14966579355) (lf 117111747322053) (lf 1049465172316979368) (lf 3440993)) (node (lf 127005875298467) (lf 1513262256791060552) (lf 1859795) (lf 1277980))) (node (node (lf 385041) (lf 3691405347) (lf 6510321741) (lf 3285391)) (node (lf 1261021641035644936) (lf 12685107357) (lf 1053968771944571042) (lf 3277119)) (node (lf 53330676293657) (lf 14362935495) (lf 1941613) (lf 3211625)) (node (lf 10920940892388331929608) (lf 1744981) (lf 8523800663) (lf 102266124582956))) (node (node (lf 11879456905) (lf 1351829) (lf 1826911) (lf 3293455)) (node (lf 837756402579759250) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3424585)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 69826438324271) (lf 3219847)) (node (lf 1417261) (lf 8117540287063797563540) (lf 8121139304) (lf 125356540198966)))) (node (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 4228243499) (lf 123709622509769) (lf 16846119099)) (node (lf 46730922074117) (lf 1499289) (lf 1843297) (lf 3522845)) (node (lf 2080595991) (lf 1441187619047702560) (lf 57731139051561) (lf 3473751)) (node (lf 15369347237) (lf 7315628109) (lf 13651140118577370775602) (lf 136349643374616))) (node (node (node (lf 24740957921293) (lf 136354743648356) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 14832853147) (lf 9445881521099197104318)) (node (lf 10256777044239291965458) (lf 1548349) (lf 9445746396616225063072) (lf 3457325)) (node (lf 1318945) (lf 125907571875973) (lf 7315742763) (lf 3539297)) (node (lf 1035927981531660455) (lf 5839167571) (lf 16712114405) (lf 100066832859176))) (node (node (lf 1433759) (lf 1532083) (lf 6241755165) (lf 3416479)) (node (lf 1269787) (lf 1564735) (lf 13134568226422340206628) (lf 3375425)) (node (lf 123705863938193) (lf 44535120453701) (lf 7315693645) (lf 3309933)) (node (lf 58827831877675) (lf 1531274456545771588) (lf 7986667575) (lf 117659287601196))) (node (node (lf 14027202705) (lf 1499191) (lf 53332690001951) (lf 3358995)) (node (lf 85837127663781805736280084) (lf 106115691405487) (lf 108203214782563297027211302) (lf 3195211)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 1648386740300070958) (lf 3441021)) (node (lf 90673421238059478307651596) (lf 9003002018649834291348) (lf 17249018103) (lf 139650191573046))))) (node (node (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (lf 130303739125901) (lf 12618104422856248573974) (lf 2056315)) (node (lf 82814444134824463330082835) (lf 11437260579116744491030) (lf 12913288357932669026334) (lf 3293463)) (node (lf 103914386186381) (lf 140200551866551) (lf 9076843046387410583718) (lf 3178833)) (node (lf 55528088969221) (lf 1794253) (lf 139654017663150) (lf 3383707))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 123709622493337) (lf 208914457788476)) (node (lf 14295441557) (lf 2039961) (lf 1585320401323032608) (lf 3522851)) (node (lf 6375858207) (lf 55531042054213) (lf 128108608659657) (lf 3211615)) (node (lf 56627600613411) (lf 13758931085) (lf 2007219) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 1810525) (lf 141304291655872)) (node (lf 963857191877664914) (lf 4094124061) (lf 7181459491) (lf 3473719)) (node (lf 35736342732825) (lf 1026932878649892996) (lf 16040960235) (lf 3506533)) (node (lf 57727112241161) (lf 14430150867) (lf 2007253) (lf 123156577386536))) (node (node (lf 3288473609) (lf 12282388627) (lf 123709890928845) (lf 3178765)) (node (lf 87421711769747) (lf 35738356211759) (lf 9003074085041039229124) (lf 3522881)) (node (lf 6644080675) (lf 12101532530700077023300) (lf 130307497500845) (lf 3482023)) (node (lf 102815948431523) (lf 121510599237843) (lf 17114783975) (lf 136350985551916)))) (node (node (node (node (lf 1409392645) (lf 117661166649416) (lf 1409392645) (lf 1409392645)) (lf 8707655931444491223180) (lf 9076798002144061571222) (lf 1007675)) (node (lf 10403111059) (lf 11437512784544503480342) (lf 140202833862871) (lf 3473689)) (node (lf 8117288054694580748428) (lf 140200551833759) (lf 57731273498697) (lf 3391829)) (node (lf 125905692565667) (lf 5436448837) (lf 974899) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 125359358771296) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 6376104027) (lf 14093884496544902529086)) (node (lf 14295408773) (lf 94905178124558541550665754) (lf 123710025212065) (lf 3424553)) (node (lf 14966595743) (lf 55531042021381) (lf 136904835899593) (lf 3342687)) (node (lf 56628540137507) (lf 53331750395977) (lf 2056419) (lf 123155772080156))) (node (node (lf 918828891648401540) (lf 864788446778294416) (lf 6241869853) (lf 3227907)) (node (lf 13745439023113) (lf 4094009373) (lf 15772475619) (lf 3391803)) (node (lf 53330676293661) (lf 179226167279687) (lf 16040943787) (lf 3457383)) (node (lf 10920688686960707141640) (lf 14430134419) (lf 8121147479) (lf 136350717116456))) (node (node (lf 10805715085) (lf 1466533) (lf 1008927827197329612) (lf 3211535)) (node (lf 120407060603027) (lf 69823350956063) (lf 9003074083391570215076) (lf 3227975)) (node (lf 11208532131) (lf 128106595147973) (lf 130307430383788) (lf 3252619)) (node (lf 1053937981860438178) (lf 121510599237829) (lf 16577781943) (lf 116560447045686)))) (node (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 123709622509781) (lf 17114816731)) (node (lf 46730922074131) (lf 9076653868811560468630) (lf 140202699579551) (lf 3277083)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 57731273269289) (lf 3359063)) (node (lf 15369314469) (lf 6241755205) (lf 811091) (lf 100065759117336))) (node (node (node (lf 900812294652559497) (lf 139653010145376) (lf 900812294652559497) (lf 900812294652559497)) (lf 35737416622125) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 30238650343447) (lf 9224227824150620029082) (lf 8302034753247350751392) (lf 3326251)) (node (lf 12819095703) (lf 125907840344261) (lf 1117020816129196200) (lf 3473761)) (node (lf 127005875364007) (lf 1513254010118275088) (lf 1859763) (lf 136349911810076))) (node (node (lf 148437157003280) (lf 3691405331) (lf 6510321693) (lf 3318163)) (node (lf 1261025489527685128) (lf 103916399599773) (lf 59930430971973) (lf 3309887)) (node (lf 53330676293649) (lf 15436677319) (lf 7315742821) (lf 3342697)) (node (lf 10920940892388331913224) (lf 51132995624981) (lf 8523800631) (lf 105564659515436))) (node (node (lf 14026940553) (lf 2007205) (lf 53332690034775) (lf 3326223)) (node (lf 981871590655615122) (lf 69823216672815) (lf 108203214782563847118798886) (lf 3457353)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 69826438291503) (lf 3375485)) (node (lf 59926672416781) (lf 9003002018649834406036) (lf 991350) (lf 126456051843126)))) (node (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 136904298930391) (lf 208915397443676)) (node (lf 10182981046450943836164) (lf 2039991) (lf 53332690051153) (lf 3178785)) (node (lf 4228112411) (lf 1441187619047604256) (lf 66527500509225) (lf 3490135)) (node (lf 15369281669) (lf 7315496973) (lf 2023669) (lf 139648178307096))) (node (node (node (lf 9887797112474236461060) (lf 139653278580836) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605713) (lf 14967070931) (lf 9445881518900173848766)) (node (lf 100615985488019) (lf 35738222026797) (lf 1859683) (lf 3522861)) (node (lf 35736342749213) (lf 125908377247941) (lf 7449960547) (lf 3375461)) (node (lf 1384489) (lf 6107603027) (lf 16712114389) (lf 105564391079976))) (node (node (lf 11678236816) (lf 1466531) (lf 105180088500219139439820828) (lf 3449251)) (node (lf 32437673631771) (lf 35738356244535) (lf 13134550210374361710628) (lf 3408193)) (node (lf 7084274890716363292816) (lf 40136939708425) (lf 7315693613) (lf 3211631)) (node (lf 10994736874783114616866) (lf 1531274456545771540) (lf 17114800375) (lf 123156845821996))) (node (node (lf 7674638256168252833928) (lf 34638307680279) (lf 69825498701855) (lf 3277077)) (node (lf 85837127663781805736230924) (lf 106115691405471) (lf 128108608643271) (lf 3244363)) (node (lf 55528088969251) (lf 745549) (lf 140203773485287) (lf 3473789)) (node (lf 90673421238057828838834188) (lf 1761367) (lf 17249018089) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1012426c33907e5 0x1f32427c5dd0176 0x6540044851854a 0x56c02f418b8316) (w 0x185c1c6419582ba 0x1b0414548538c2a 0x11ce1c5847290ab 0xe14327876f0dfd)) (q (w 0x16c18848578002 0x1dec387485980b2 0x1b9e33186e690b7 0x193a42ec7670e89) (w 0x19ba327c0010ca2 0x402b864d0eea 0x217e3b886e08ca3 0x682430c17309a9))) (q (q (w 0x1b02431c003000e 0x219e36e88658f0e 0x8ec0d683190512 0x1e1c3a548698bb6) (w 0x21ae3bd87788e97 0xc74311886d8dbe 0x21c6436831c90df 0x7ca439c15510dd)) (q (w 0x21d610a821102e2 0x128a330c6610e25 0x196c33b487788ae 0x19de378865b80ae) (w 0x9ea43cc0470429 0x1dcc332487b815a 0xc602b80310cda 0xd12332c7690b39)))) (q (q (q (w 0x116c3114345874a 0x13b41a284e890fb 0x1da43c38776868b 0x1a2a3b4c59d0c46) (w 0xf1c205487f8ef6 0x11ac231838c9103 0x22163c386dc9107 0x1c6a443c3c90b75)) (q (w 0x1b12444c78b0ee2 0x222e3c586c58ee2 0x22360c8819f0011 0x223e098808f0189) (w 0x2246130825f0011 0x1b2a449c7870f09 0x1dc43a646cb8cc6 0x1e1644287848e9b))) (q (q (w 0x1042442c0a30011 0x214c2dd4895878e 0x1dec3994897867e 0x1ce23bcc4a30ef2) (w 0x128c37287398e76 0x226e43683209133 0x13b244ec46907ed 0x1bf21f4c5b507d2)) (q (w 0xe14337889f8eea 0x1e1c34448a180ae 0x4d407b46c18d82 0x229626985ba9147) (w 0x1cc2453c8650d55 0x149430248a99126 0x1dc43a148ab8bc2 0x22b61e580928e87))))) (q (q (q (q (w 0x17d2457c1971025 0x1dd435948b18a1a 0x22ce0c681788d67 0x1aea45ac0a31159) (w 0x1dd434a46bb8ef6 0x103a45bc6810d2b 0x197c39a48b98bd2 0x195e32b86868cbf)) (q (w 0x1af2343c77b0e81 0x1d063bf86bd8ece 0x17a34ec6630d39 0x1e0245dc225025a) (w 0xbfc02f48bd8e76 0x170c19c84ec85ff 0x23063b3877e917f 0x1d0610087410c41))) (q (q (w 0x230e2f085e306b1 0xfe2462c5930c45 0x157c31048c78796 0x17b420848c98c12) (w 0x18e442448cb86a6 0x1a6e3bd869a919b 0x173c3e583530f89 0x63413d48cf8b9a)) (q (w 0x234e26484e691a3 0x2246ac22900bd 0x83246bc26b04d2 0x130426f420d83ce) (w 0x236e2da83f691b3 0x2352121c24300bd 0x4b615b82bb025a 0xbfa46ac47b0c61)))) (q (q (q (w 0x79c15d42fd85fa 0x123c2f4863a85ff 0xc24185805e91bb 0x23862e885f691bf) (w 0x163432e870f07c1 0x197619085f70dbe 0xad2471c2cb0fbd 0xb4c15b43038606)) (q (w 0x239e37e838491cb 0x139a474c4cd09d1 0x79418148eb8672 0x3a418282b68607) (w 0xc0e181805f11db 0xa2a477c5950c45 0x1c42478c5d705ea 0x23ce3be87118ee2))) (q (q (w 0x18c247ac51f0bf5 0xab247bc58f0b2a 0xef420148f98c26 0x4d4221849a91f7) (w 0x23fe304862091fb 0x240615b84430c81 0xe12481c7750c99 0x1dda325c64b0df6)) (q (w 0xbac18d46fb90ca 0x241e2e585f6920b 0x170c0cc834309d9 0xce429384ec8333) (w 0x1d8436a49098992 0x242e02b82fb0ce6 0x2436045843d01ed 0x188238bc7870e2d)))))) (q (q (q (q (q (w 0x74a487c1551136 0x742488c1ad0a2e 0x1882489c511035a 0x245e26e89158b22) (w 0xb7c310886d0635 0x6b414449198c1e 0x149c283491b8bb6 0x247626485ed06a6)) (q (w 0x1896312859109b9 0x13b248fc85f0d19 0x1cec348433d867a 0x248e09880f89243) (w 0x168419a841907e5 0xbc414449258b62 0x195438042f18352 0x1c063928655870a))) (q (q (w 0x45a392c18303ad 0x14a42744927809a 0x24ae01780d89253 0x24aa496c52f0c09) (w 0xc9c1f241498292 0x248e0478922925f 0x1ab2498c15501a5 0x21fc38749338d0e)) (q (w 0x21fe2e885f88e1f 0xe1249ac1470639 0xb0449a46ff8dfe 0x24e642f86f4926f) (w 0xc7c42fc85f0d5d 0x75249ec1d71277 0xb7c0d6891b114e 0xe9c277493f84a6)))) (q (q (q (w 0x250e0ce827a9283 0x75a357c7710d5d 0x1dcc336494590be 0xedc4a3c0570e0e) (w 0x252e29586049293 0x1a4a337c66f00ad 0x1dc434646638cc6 0x1a4645e86908d1b)) (q (w 0x13e2349c8c10e89 0x17741454745869a 0x23cc1ef48c18176 0x2466161891891e7) (w 0x253605b80b30ca1 0x23024a7c59307bd 0x94c18c895190ce 0x11441ef495385be))) (q (q (w 0xfd42d283fc92ab 0xff62dc827a87eb 0xdaa4abc5c707f2 0x108c1fa49598766) (w 0x24cc26e495b88d2 0x244e26085111226 0x257606b891f0641 0x9ea496c5bd1259)) (q (w 0xc724afc25d05a6 0x20fa4b0c8c110ce 0x1c141c249638b8a 0x183c22b86228e0b) (w 0xfd41e3842c92cb 0x1b0406b496787f6 0x1ff24b4c8c10d83 0x1ff24b5c82d0bba))))) (q (q (q (q (w 0x1c6a422c8450bb6 0x16ea32fc4a30cbe 0x1bb238dc5e709a2 0x182431846ed8ede) (w 0x25be3be861e92db 0x25c61e184770801 0x82a4b9c1e702f1 0x7ba4bac18903ce)) (q (w 0x11d420741ef8a9e 0x157c41d49778162 0x13c42d184ea92f3 0x188c2c983dc89d7) (w 0x1c4c45e862689e3 0x11ce1c484728e27 0x16a631f85a90c79 0x18f6186830f00bd))) (q (q (w 0x18fe3e085151029 0x18fc28f85130f95 0x22f644187a08c7f 0x10e621c84370815) (w 0x137a4bdc3bd07bd 0x102a4bec59707b2 0x17443f8497f86a6 0x10f415b49818b9e)) (q (w 0xd2c1bc49838876 0x26161d4846e86f3 0xace15c85b30565 0x104a15cc7610ce5) (w 0x188a339c5ed06a6 0x16ac20949878c12 0x1e1c42a440d881a 0x16ae2bf86388827)))) (q (q (q (w 0x1a7e33687730d3d 0x2156250835d0801 0xf7234fc69f00ad 0x1204450497d92fa) (w 0x7a415a44818906 0x262613184838c36 0x262e13182d70905 0x842479c8f30c45)) (q (w 0x1d7a4c6c3a90756 0xe142bc86fd0eea 0x1d7e30d82b48dfb 0x19924c7c1e70569) (w 0x1e445d46658f0e 0x1b363c386cc9177 0x74a4c8c51b1075 0x19340004993835a))) (q (q (w 0xe1444f87268c9b 0x19024cac485113f 0x1a024cbc5eb0c32 0x15a340c0011206) (w 0x2ec20142b98572 0xd4c2814903877a 0x123c25c49998bda 0x26764a786229337)) (q (w 0x24324cfc4c109ed 0x8ac0f74105820a 0x22ae2de88aa83df 0x265a484c5c31211) (w 0x94c478490d860e 0x22c62e688b091e3 0xc0a480c61d1201 0x1964000430384c6))))))) (q (q (q (q (q (q (w 0x632980008cb3 0x15a329c67100ad 0x19d402b466d8cda 0x19c633d806c80af) (w 0x21a036c67900d9 0x1a8c0b640878cfa 0x19e6350816c8ceb 0x5b233dc6a502d9)) (q (w 0x1c0c1c2416d8d4e 0x10d63918434870b 0x151233ec75b0a89 0x1dac2ce45458eb2) (w 0x16763b6859c8d43 0x19e2043c787010d 0x1e1c2a246798f0e 0x1a8e3b386f68a8b))) (q (q (w 0x1b2352c7670e9d 0x1d9c33e406d8ece 0x1a9e39d871e8cfb 0x10d2338c73b0ce1) (w 0x1dec36744358e76 0x1bd63b886f48d9f 0x1a8233ac7710ce9 0x1ba435f46a18ee2)) (q (w 0x1ac637486b08d7f 0x19b20b6c6e902d9 0x1dd4334466d8ee6 0x19363ba864c8cd3) (w 0x1bba374c77511cd 0x1dbc34146ef8ede 0x1aa63b786a88d07 0x237bc7610e15)))) (q (q (q (w 0x1cb439540018ec2 0x15e39680568e07 0x19aa1c2c72d0709 0x1b6c34c466b8db6) (w 0x1ade36d86b68d33 0x196236cc6db0db1 0x177448146598db6 0xc0e16b83028db7)) (q (w 0x22385c1e90719 0x9ac15d40f381e6 0x3ce30e800901e6 0x1c7e2d385b907f5) (w 0x1c8e2d085b107f1 0x3cc395c2690575 0xaca079c43d0c3a 0x1cb617e805f01d2))) (q (q (w 0x13ba39dc26b1159 0x924396474f8b86 0xad2122c2d1048a 0x98c18382498c32) (w 0x3a418282b285a3 0xdc1b983f8860b 0x13ac3a780250b6a 0xfea275c3430b86)) (q (w 0xfea396c3a9074a 0x1cb44c68211074e 0x81c10280248eb3 0x81e2e1884c840b) (w 0x1d6e2e184cb0b75 0x103420785ed06ad 0xe3430d82b68ec3 0x9ac4c1846d01da))))) (q (q (q (q (w 0x9ac241838c8ecf 0x79c3af838c8907 0x12f431a84b68ebf 0x1dae2d188da897b) (w 0xfda3b6c2d710f1 0x140a3b7c5a10b62 0xa223b8c5e70afe 0x6140eb47738bae)) (q (w 0xf41d986708eeb 0x149426483448ce3 0xd4633b83508ef7 0x19de0d2817d03a5) (w 0x25323c3c2a31015 0xdda426c1a9034a 0x16d4205487986a6 0x239e1a9850311b7))) (q (q (w 0x45c08980a101f1 0x26362f0894a9207 0x18124cbc0a9022d 0x268e29589a18842) (w 0x2a44d2c0a10011 0x1be635886f8934f 0x8024d4c3c107bd 0x21a01ec23d007a)) (q (w 0x362043c3c10166 0x22824d5c02b02a6 0xac24d6c47908fe 0x1ad434b81df01c6) (w 0x24b2158c0570572 0x130427c49af8842 0x26c62ed81ad0a22 0x100246ac5d511a9)))) (q (q (q (w 0x161a4d9c62d1112 0x161e2818507045e 0x26d6264852509d1 0x114e04d845307bd) (w 0x26de0aa81470f5d 0x13724dcc5470b09 0xb9446a49bb830a 0x70419049bd8c26)) (q (w 0xbb417786528383 0x270605a864e937f 0x93249bc2e5126d 0x139a4e1c05d00b2) (w 0xf7a273c3370a4e 0x24b24e2c3bf0892 0x15c428249c78856 0x1a0634080bc9393))) (q (q (w 0x272e1df842f07bd 0x27360a0812501a5 0x273e11c82e10635 0x27460a082e30639) (w 0xe5e1ef839707c1 0xe3c1f249d38dd2 0x96c15443918722 0x112425149d584f6)) (q (w 0x275e05480088893 0x2766015815101b1 0x19ba4edc17f09b9 0x18e217bc2f905ee) (w 0x55418e42f985ba 0x96612c864e93bb 0x277e1e0809707c1 0x752179c2f30515)))))) (q (q (q (q (q (w 0x5940ea41b18362 0x61c0eb49e183ae 0xe7c01f49e38052 0x5f40ed81fb03f2) (w 0x13be26684ee93cb 0xa2a4f3c1510ca5 0x1c92426c289109a 0xf342dd47258052)) (q (w 0x27ae20e84b893d3 0x27b6264852709d1 0x1eba4edc4c513b5 0x47415749ef934e) (w 0x117e380845e93e3 0x50e0a180b701ad 0x1ed4380c2db0fc9 0x9040a8832093e7))) (q (q (w 0x27de4e888a113eb 0x27522bac5750c5d 0x1d724fcc5c5033a 0x246a1c2c563070a) (w 0x964156456384a6 0x1d762bf864084b3 0xc6a061c0c300bd 0x27aa4fdc23905da)) (q (w 0xb0c40549eb891e 0x1bfc262864e93fb 0x28062e887f893ff 0xbce12980b705e5) (w 0x2802178c25305e1 0x24744204a018532 0x1bf2501c8171052 0xb1c43e421b8436)))) (q (q (q (w 0x59c0e94a058c1e 0x27964f2864c82cf 0x46608c81250945 0x27b2092c4c31375) (w 0x13244204a07833a 0xf8419184ed1413 0x17140ce89f9012a 0xf741c783b693f3)) (q (w 0x282e0aa8451094e 0x17dc2c689f91075 0x142c2f8877d0e22 0x281a4fcc51b0a2a) (w 0x20ec40b88410b8a 0x28364d287b2940f 0x27e43108555140d 0x147c28a89fd0c1e))) (q (q (w 0xeec06149f98a36 0x10741a984b7081a 0x20a43fc81b7091e 0x17dc2e785d11406) (w 0x191441d88171082 0x243a061c5f10c92 0x251c50546458476 0x1512487c9f513a2)) (q (w 0x162c3b181dd0afa 0x27442fb80571142 0x1e0c37389f5139e 0x241c30786210eee) (w 0xe3430a85ba83bb 0x44407780910a8b 0x64400482610142 0x15544f684e7033e))))) (q (q (q (q (w 0x113422c87b503ba 0x179c26485c508b6 0x24642089071092 0xf7c04b809d13c9) (w 0x19bc0a3858d0cce 0x274419085f70cda 0x1afc38889f5139e 0x188c3c1877d0dce)) (q (w 0x20ec40b823b0122 0x27f4307880b0fca 0x146c28f851513f2 0xf72048c79b0bf6) (w 0x17da0eec77d0e22 0x23843fc44e79402 0x20842738090928f 0x1b9c4e7890e8123))) (q (q (w 0x1ce43be87110f06 0x114430786230f02 0x114c3da82d91016 0x188c2c6877d0e22) (w 0xaf430784510bee 0x139e2e785f688a7 0x21244f5890f9052 0x205c0618833120e)) (q (w 0x147c28a809108a6 0x17da061c5fb0a36 0x1df438883df0b1a 0x1ed404d845b140a) (w 0x24406182d908a7 0x24640188210f36 0x9ea061c45110e5 0x271a16cc2db0142)))) (q (q (q (w 0x1e92439c5df0c86 0x2a450649c793ae 0x1a9c36449cf8f66 0x190c20f899a93a3) (w 0x11340ee86229337 0x1a6438241dd877e 0xab4157853d01c6 0x35234cc2af010a)) (q (w 0x181206ac3e10e1e 0x6e24f2c5e3083e 0x141c281822f845e 0x157c4dd49eb8bc2) (w 0x175423d862c9377 0x21743bf86208c5b 0x1cd242ec9bb0abe 0x226c31349ed8d1a))) (q (q (w 0x27e632f86da9137 0x168e2d185b507f1 0x27f62e1833909da 0x1932500c1851225) (w 0x1942501c25504ae 0x215a05cc0b9016a 0x4921e1c3c3078a 0x165431741258ab2)) (q (w 0xa404c80d8878b 0x1c8c1d1876e8133 0x1c8e35286c68ab3 0x128a3b7c12b0189) (w 0x248439c80d312ee 0xd3c37786fe9243 0x104334866e8ddf 0x10607e80ff023e)))))))) (q (q (q (q (q (q (q (w 0x1b6a443c5bf110d 0xada4e8c8c113a2 0x263a502c26b01da 0x106c440498f84d2) (w 0x51418e4a078bc6 0x16e41fb4a0b85d2 0x283e37389dc941b 0x1d824a2c9450641)) (q (w 0x22aa508c0b108ea 0x1a8c39b4a138c8e 0x285637083188e6f 0x219e48d8867063d) (w 0x285e05180af0011 0x51c1ef870f01a5 0x26862f189a09433 0x1e2c20085930c59))) (q (q (w 0x13d43a8874d0d4e 0xda40e184f88ea3 0x1a1c35186a509be 0xc7a0e1c7190e3a) (w 0x1c3c4984a1b82aa 0x1784214894a8e1f 0x143c26081c29297 0x166c2c6884c8387)) (q (w 0x100c2c988d4943b 0x1b7438b8893143f 0x165c2704a2193ba 0x23042cd84029447) (w 0x133c2dd44038176 0x289e1e383f2944b 0xfa200c3bd0801 0x287a514c66d0cce)))) (q (q (q (w 0x1b2436286a70f16 0x4e404480c4943f 0xc6a515c4110816 0xbac4384a2d8596) (w 0x22242034a2f91fe 0x254490440792da 0x247c06b4921888e 0x224c4b64a31863a)) (q (w 0x1de63bc86229467 0x228251ac3150c8d 0x228251bc2ed05de 0x1c6223bc47d08ee) (w 0x55c190471990d6 0x55c4504a398482 0xc6c1908a0b05ce 0xe7422586fe9477))) (q (q (w 0x188a1cec6230c42 0x1c643114a3d8c1a 0xa3238cc60d12e2 0x9044a6866f1406) (w 0x74c0ea818702fe 0xba417386cb0d62 0x2b41fe889c947f 0x1932520c2db07fb)) (q (w 0x2272521c097013a 0x2c43b04a45815a 0x10de21b849a948f 0x2254515813907ee) (w 0x106c2df85e3140e 0x22a42514895878e 0x8b40dc48a98c62 0x35c33187909493))))) (q (q (q (q (w 0x19ba525c15511aa 0x11442514a4d9406 0xfda528c155149f 0x18ea529ca2b095a) (w 0xf3c52ac0c5026e 0x123c205840d0b62 0xa342cc84f894af 0x1c8438e86cb0d4a)) (q (w 0x1c8c27c471d8bb6 0x10142cd8597051a 0x176c05d834d0e3a 0x1c7609c80c48b37) (w 0x19424f6c9ed01ad 0x2772328c1a9034a 0x15cc45047858f0a 0x1144462895494b3))) (q (q (w 0x122a462c86b10b6 0xd7c0184a5b8e52 0x29760aa832086bf 0x297e305855b0c41) (w 0x16fc1e3841b07ed 0x6b42cc84f694c3 0x3ac2224a639236 0x173428a85f481d7)) (q (w 0x23ae2e188ea94cb 0x27fa51ec44f1479 0x165c26d49ff8986 0x155c31044db87c2) (w 0xb6c43d4a678c16 0x253c30f4a698b8e 0xeb61d6894094d7 0x250630b85e913d1)))) (q (q (q (w 0x8b6114822d02f1 0x1d442c885971365 0x1d461a685d508f6 0x23924d9c0230011) (w 0x115c3bc48e584ba 0x29b6228862293d3 0xb0c48d86fb0c45 0x4c406346fb84a6)) (q (w 0x29be0aa892a8263 0x1da2538c5df1091 0x1df43a184e107b2 0x11fc3184a738c3e) (w 0xbde2eb82f70cde 0x1c12442c88507ed 0xd2253ac5570aba 0xb744544a77874a))) (q (q (w 0x2405087b094f3 0x116c38983de94f7 0x15dc31743df8136 0x4c2389c5d305da) (w 0x15342dd4131811e 0xfdc1d1834694fb 0x11941c64a7f87f2 0x21ac2784a8188da)) (q (w 0xf4c2dd44f190b6 0x1ec40548a7a9507 0x143c2608744950b 0xb5c07681148e8b) (w 0xecc0ab84a6950f 0x11ec23c86ee9513 0x4ec21f849a8ddf 0x130428784dc887f)))))) (q (q (q (q (q (w 0x12d40ae84728937 0x16141ab83bb0976 0x11ce370831e8777 0x143e0d685170b35) (w 0x1bea545c91f01a5 0xfe237dc60f05be 0x7a415d4a8d8672 0x1cfe39f84de951f)) (q (w 0x167250cc45b1431 0x2932548c8c10d96 0x22526c02b0052 0x45c088804b01da) (w 0x133c3b84a9385ae 0x26be2f189ae8ee3 0x252a4dac5bd1369 0x178c4d1494b8b7e))) (q (q (w 0xb6613082d89347 0x772043c257010d 0x171c52041dd8c1a 0xff62e383fc9483) (w 0x1d7a163c2c712c9 0x534338475f84d2 0x19c62e38884829b 0x100a442c5db14c5)) (q (w 0x11ec51044038bba 0x92c02d824e92cb 0x15ac1c4856e8497 0x1a41c78948849f) (w 0x23ec09184a30942 0x1ce442a88d50442 0x1df438883dd0f02 0x1c5c1de85d508f6)))) (q (q (q (w 0x188c3bb88930c5a 0x21a034c4510c12 0x16f43bd4087812e 0x15ae2ea89648443) (w 0xeea2b7c09b1431 0x29c430243bb80b6 0x1dee0d189c88c5b 0x61c12082391299)) (q (w 0xa3c48881d504aa 0xbc36586b11236 0x1d2242ac1ad0bb6 0xc06248fb8d96) (w 0x2204515813914fe 0x28fc42a4965878e 0x21560d685db005e 0x1dd249dc93b03a9))) (q (q (w 0x2a041fb47758a3a 0x13440c489729393 0x23dc48d497384d2 0x1d34365878b1433) (w 0x6b428884f90ea6 0x200a3a6c4c10bae 0xb7416f863b0c32 0x28563578a149443)) (q (w 0x22820acc69f02b1 0x23fc311855d0896 0x189a34fc60914ce 0x1b7251fc55d08aa) (w 0x1fd2519c9dd1466 0x2f241fc83f05d6 0x1fe2342c2b90d0a 0x3c415b4a6385d6))))) (q (q (q (q (w 0x186c3954a958c3a 0x216c4358a6a8e57 0x1d8e02b876294d7 0x54e0a9802b01ad) (w 0x1c7a54bc19d14d1 0xc041244a998686 0xc0604b89a88493 0x3c430e88d705fd)) (q (w 0xbd43b942ff85ae 0x13e037804e8ee7 0x1fca46bc02d12b1 0x18824acc7fd0c86) (w 0x190c3f449a98b12 0x2ac1fc4a9b8fce 0x11b41f94a9d8676 0x147440b4a9f866a))) (q (q (w 0x9141894aa19076 0x9a4116820b1547 0x2102552c1e705ae 0x2a9e3e6883b0a22) (w 0xe32551c2251545 0x63453445678ace 0xd3405d84069553 0x1ef43e5879508f6)) (q (w 0x101e3e387c10f8a 0x8b411882090aa5 0x186c09983030626 0xbf446f84d30e56) (w 0x9a40268047071a 0x79c00282ff05ae 0x84c2b285668413 0x14ac1ac418f831e)))) (q (q (q (w 0x90a118c37d06ee 0x25ca121c975048e 0x8243af41b38366 0x1417f82d7009a) (w 0xbf605d84848413 0x21e2189c2691551 0x162c14444858842 0xea408945658b32)) (q (w 0x12f621584bc8acf 0x9142ccc18d0415 0x8240f382d7048b 0x13440da88b28f97) (w 0xdf243cc26903ce 0x84a1bec42b0a56 0x79c16b8973831a 0x63c41d4aab8412))) (q (q (w 0x1417f81e70412 0x1a1c26d4aad85ae 0xc9c0ea86ad10b6 0x88c12644db805e) (w 0xa1a126c20b02f2 0x1b7a143c28f0b1e 0x1c6a147ca1b14d6 0x17ea557c3d30b82)) (q (w 0x17044238ab19322 0x24ea559c7cd04f6 0x20cc40b8155005e 0x16ec1e9899b090a) (w 0x179c43f88470b82 0x266455788469277 0x24ec2858aa10a36 0x2acc08280a50f36))))))) (q (q (q (q (q (q (w 0x1c3fc8aa5037a 0xb7430d83130692 0x63c41d87cd0a8e 0x1f403a8233045a) (w 0x68c3af820b1176 0xc540bd824d02f2 0x134c39580e90486 0x82400282ff071a)) (q (w 0xa4413482d703ce 0x9a41c684d302f2 0xbfc3af81e702f6 0x211a557c2d7000a) (w 0x12145504ab38b82 0x1c6c3cd83d31276 0x22ec0d18105014a 0x6f4119807500fa))) (q (q (w 0x8b44af87f9154a 0xa7c1058179049a 0x9a4003818d0b82 0x186c26983130692) (w 0x63c18a875f05ba 0x1cac07482430f9a 0x79c00282ff071a 0x17d203ec2d70412)) (q (w 0x1ab434384dd0b16 0x5e411981a303a2 0x211c4c8818d0416 0x20ec3e68aaf00fa) (w 0x90c269818f04d2 0x8240f3872b01d2 0xbfc1c6855505ae 0x914405407d800a)))) (q (q (q (w 0x1f416b820903ce 0xb5c0f3820912e6 0x41611181bc80fb 0x205a0dec451051d) (w 0x12f441482238a1e 0x211c0de88331336 0x1e6c04a8aa310fe 0x202c42087f91386)) (q (w 0xe8408b8aa71042 0x6fc16b85550752 0x25cc45d823305ba 0xbfc0f38209031e) (w 0x1f418982d7000a 0xea40528116837b 0x22ec0de818d0426 0x1f416b81e70412))) (q (q (w 0x79c1048598837b 0x16bc459422d85ae 0x8b408281bd131e 0x79c16b8269037e) (w 0x3a412187cc820b 0xb5c0f382090566 0x25d43e641bd820a 0xa3e08287cc845b)) (q (w 0x90c10980e90acd 0x8b445d828f0312 0x79c1048105037a 0x824122807d05ae) (w 0x17d2082c2d703ce 0x210442488470ba6 0xbfc0c78aa7053e 0xc1412182d1000a))))) (q (q (q (q (w 0xb5c10481e7020a 0x45c05282a8820b 0x1f344c88846814b 0x93403c80a48313) (w 0x63410582130752 0xb5c0f3820904d2 0x1f2c0d984d100fa 0x1a2a052c10510f2)) (q (w 0x2ec228893114d6 0x12141be88291066 0x205a0dec79b1042 0x1e6c0de8aa109b6) (w 0xc4c53b85551042 0xe8400282ff031e 0x1d40bc81a30466 0x1f45568aab049a))) (q (q (w 0x41426881b30f96 0xa9c0f382090416 0x257c04a826905ae 0x1fe40c680a50b82) (w 0x1f2c405810510f2 0x1f608281b30f9a 0xb2c516886d1191 0xb2c228889a814b)) (q (w 0x241443688fe831f 0x6f60a389528367 0x1ba411b823f0cdd 0x8b611f88a08413) (w 0x295a11bc1bb052d 0x94c3b942438bd2 0x9360d68286848b 0x1422147c23b14b9)))) (q (q (q (w 0x6744af42b391b6 0xbac51942ff8b8a 0xd26165885c860b 0x19e20dcc1750371) (w 0x1c5c201437d898a 0xe8650d86dd10ca 0x21ea242c3cb0011 0x8cc10a44bd8b8e)) (q (w 0x159e2e2894289b7 0x6000867f013d 0x27f204fc1650519 0x17342fa41658852) (w 0x17d623d8a1e8b33 0xe0432681e102d9 0x19ca1c0c58b0b1e 0x2f214ac91d052a))) (q (q (w 0x38e04280e3116e 0xfda103c419040d 0x117a010c3f30042 0xd041fa445f8aba) (w 0x10f407c40ab8156 0x81a1a0c10d022e 0x1c742054207878e 0xf1c4b284108cff)) (q (w 0x1c7630a838c8e37 0x205a1ddc3bb00bd 0x98c2dd472b8a3e 0x1dce1a883688ebf) (w 0xfd23afc6190ebd 0x10744bf47cb8676 0x2ae23680aa90f3 0xe3243dc4cd0b75)))))) (q (q (q (q (q (w 0x146c40948b3867e 0xf3c2dd451f8a3e 0xf1c20c8a9e9027 0x4ac0378160916f) (w 0xa5a464c111022a 0x205a46dc30704c6 0xfea482c83b0a32 0x1d6a1b6c3f706da)) (q (w 0x1764421491d8c2a 0x173c41349319056 0x38a498c9310b9a 0x133c28440e3823a) (w 0x17543f8411d8afe 0x1fda49dc96b0bae 0x21144a1c5d30bae 0x254e0da8506908b))) (q (q (w 0x29b24b2c2910c81 0x190c419496b8b12 0x25d62bf838c92e7 0x8424bfc5d51051) (w 0xe8c23741f383e6 0x270e30c8a048423 0xdea2d5c6150b55 0xcde2938353066e)) (q (w 0x79450fc0e900bd 0x190252bc2b5056e 0x254a536c583061a 0x18ac3bc495389a2) (w 0x5542c484510186 0x1a664f886988c57 0x6344f8c19b0011 0x2a7e0a284a294ef)))) (q (q (q (w 0x1a1c42d897d125d 0x52c329492f864e 0x9044df413f827e 0x25f6304862e8297) (w 0x24165819b0fb9 0x161e2a38586937f 0x11ec0a782cd13d1 0x17ce28d85f293d3)) (q (w 0x2a8e1a081330219 0x2a9614b81750569 0x1282032c06502b1 0x55c39c88a1075e) (w 0x1de438c8781028a 0x516304847b130e 0x22ba0abc1910011 0x20e20acc5130a1a))) (q (q (w 0x5660ac88150a32 0x1122250c16f0011 0x170c546444988f2 0x130428889ba8a1b) (w 0x205646380088a27 0x22be0cf81910672 0x4fc18e814b0641 0x10fc15b413f93f6)) (q (w 0x67c0c888148297 0x1f74260885c887f 0x20563e28827104a 0x205242ec48514fd) (w 0x8c1fc48158c12 0xb2c3e948c794fe 0x1714446827a951b 0xbac17287ea9557))))) (q (q (q (q (w 0x2ab62fd88468fd7 0x286643288931431 0x1f52557c1a90df9 0x17ea3eac2c30596) (w 0x10f41084ab58a3e 0x12c08b810d004a 0x29611d80a48423 0x88255bc2c31005)) (q (w 0x27ac283800502de 0x5bc11742218992 0x28b20b7c5070a06 0x1f44f8422f8476) (w 0x17842928220945b 0x2ae600f83468443 0x261a55dc5f7108d 0x2af6166887190e2))) (q (q (w 0x1fe24f4c60913d1 0x16e40a54abf853a 0x52e33988cb11fa 0x18bc23a85710565) (w 0xa2c0d1859511ee 0x9ea159c5ed050e 0x2c415948f78336 0x224c43283530ce6)) (q (w 0x1f9c516895e8567 0x19ce16182cb1006 0x83247ec907108d 0x27fc26f420d831a) (w 0x267e0d6899e945b 0xe32560c2a711f9 0x9ae13580ed151e 0x18c2110c3550441)))) (q (q (q (w 0x18c630982451116 0x2af207bc13301ed 0x25b2099c14f08ae 0x2194449828b1422) (w 0xe3430d826a9117 0x53c166831c9587 0x28644bb824c958b 0x3dc15d497790ca)) (q (w 0x2ac38540f7856a 0xf241e58009056a 0xc4c16b85b90b62 0x1c2e3bb86228627) (w 0x13410180f308dd 0x2a7a101c10d0222 0x17143f0446f88fe 0x1c4451183dc953f))) (q (q (w 0x2b1e3be8a238e86 0x255a564c55f145d 0x24224abc339087e 0x212221fc339087e) (w 0x82451d4ac19582 0xa406c42099416 0x28ee22d8abc8053 0x1dd2116ca5f0459)) (q (w 0x18442ba4abd8476 0x1c2438386e90cda 0xe4c5114575876e 0x14744974709871e) (w 0xd961b28574925f 0x21322bac00b1451 0x33c1434acb9406 0xd92067c1a9039e))))))))) (q (q (q (q (q (q (q (q (w 0x6a606c83e50722 0x167429c83d909c1 0x148430884c30c5e 0x290c32787550dfe) (w 0x73c0d681a50502 0xd9604b809d03ae 0x22a439885950825 0x55423f846f016e)) (q (w 0x216c34681a88723 0x1b7436f86e11126 0x253a1ecc4a70892 0x22a4399841390b6) (w 0x269a237c47f08de 0x1e843dd84c380fa 0x167616c89d68a43 0x26ac120868d08e5))) (q (q (w 0x165417b447382aa 0xf6217bc84d1596 0x1b9439c815508de 0xa1c45381ce87b3) (w 0x25c06880cd0ca2 0x2a2c18f40d1813a 0x18460ec81fa88df 0x1d5630482cb0185)) (q (w 0x1c262ae870912dd 0x155c1938ac70c3d 0x129c38488a1076e 0x1c3422886090892) (w 0x2b043cd47098cb6 0x55423981a88e1b 0x1b7c42d86dd1126 0xd920d4c6e10d1a)))) (q (q (q (w 0xac54481530762 0x6a404e80cf05ee 0x224c343868d0d5e 0x1b7c37086e710ca) (w 0x129c224831f0dba 0xa2067c39102aa 0x8e417b4029813a 0x198c50d80290482)) (q (w 0x1cf443288930dce 0x1fe20a9c1550e62 0x16742b341a9853e 0x1f9441d807d033a) (w 0x90411c87090f6a 0x4cc2e080cf04ba 0x22a423f82bd0eaa 0x182406182c31006))) (q (q (w 0x6a422881550be2 0x2aec0d481531576 0x33e55d82a50f9a 0x1ec43f0807d14f5) (w 0x18a4067870c82a7 0x33c17581a8819f 0xb543da40cf9576 0x7241ec8a1a85ef)) (q (w 0x130c3db431f88e6 0x18a438643658fce 0x72434280d68763 0x1c444fa8a5d0602) (w 0x1e0c3be86e70cc6 0x5542288069130e 0x28403e89c680d3 0x9ec1ecc7d30f4a))))) (q (q (q (q (w 0x1a415e82cb059a 0xbbc3f587bd04ba 0x1a60bd82eb05da 0x14e426c838f0709) (w 0x1cd431783e5094e 0x1a34449885b14d6 0xc7c06c86890d16 0x97413d80950a42)) (q (w 0xaf416184791006 0x4cc06187551152 0x1704152829f00d2 0x554228860902f6) (w 0x1a606783b111fa 0x1fe4067c29b0f99 0xe164d387b6863f 0x20ca1d8c55709b9))) (q (q (w 0xf44135406980d2 0x2a1c049804d0b62 0x23a2135c0ed1192 0x10c415844498322) (w 0x18bc4fa80850a82 0xbcc47c82af12da 0x224c37388f105e2 0x1ddc3c188650d9a)) (q (w 0x21612982c30c12 0x2194366869911e1 0x69412242b18dba 0x2163bb808510ca) (w 0x224c122877b0c5d 0x544337424590ca 0x62c53b87ba85e7 0x1a1616987e48b3b)))) (q (q (q (w 0x39621983c101c9 0x22f20c5c18b0f9d 0x113431143c19312 0x1a6622c86e88867) (w 0x1202384c2cd10f9 0x17b4473470d8aba 0x1d5643587088e6b 0x24a3bdca050315)) (q (w 0x45a05fc0bf01ce 0x21361c680e788d6 0xd2243ec86d0e11 0x51c51d43498982) (w 0x1a4634880d2914f 0x1e9416c89c712bd 0x118c2358ac2917b 0x4b430e8ac291cf))) (q (q (w 0x2a1c088804d008e 0x66c00480ed11ce 0x4144e788e992be 0x1164226899491f3) (w 0x188c05d80b70ae6 0x2864435824d0c5e 0x1b7436f88651126 0x334479496f8c12)) (q (w 0x188c3bb8865049a 0x932066c44d077e 0xbf64328a1905fa 0x2ec4c4c517069d) (w 0x1a94126888509fa 0x18bc3c8878d0d96 0x116445085390a76 0xbf43bb88ff0c46)))))) (q (q (q (q (q (w 0x196c378872f019a 0x27ec18e89f50282 0x1824034849d12de 0x23a2066c1ad05d6) (w 0x97408282fd934e 0xb2c16187e51006 0x229c3da80cd057a 0xa7c3cd87f905d6)) (q (w 0x210403482a70b82 0xbc0ea40cd8f9a 0x1f454288e8820b 0x1e3612e87b10fc2) (w 0x22163dd852112bd 0x18bc4b684310df9 0x1b3444982f1055e 0xbc6129860910ca))) (q (q (w 0x138237ec2a70f35 0xcbc0c385790a7e 0x19bc565862f0eca 0x219444987430cb6) (w 0x1df40a081510472 0x188451781b30eee 0xbf2197c2eb0c12 0x97416a82fd80fa)) (q (w 0x11344fd89f68a7f 0x21417886230dba 0x155c3f2853f1006 0x20ec19789790aba) (w 0x1ed42e0860900d2 0x200a197c2eb114e 0x1f9404285798a7e 0x182431081b30476)))) (q (q (q (w 0x2163da82eb0b82 0x45408883a7009d 0x200c31180ed088e 0x1b7436f82f110d6) (w 0x2411785610ab6 0x9d40cf82710fca 0x26d44698449033a 0xcbc29280850aaa)) (q (w 0x1fe417588a70f6a 0x18242798069053e 0x14fc3da404f8b82 0xb343f28803010b) (w 0x13c0d9c2cb0586 0x1f3437e80690b82 0x27840d8404f819a 0x3360a089e680d3))) (q (q (w 0x51c04d86910e11 0x1ecc47c87e28363 0x13456142f184ba 0x9d400488e7150e) (w 0x1f4c03e88bd0336 0x932197c7a505aa 0x257a348c6cb0162 0x57409648a78336)) (q (w 0x187407884630222 0x1f445e832f04ea 0x3c63e982db04ba 0x86a096c65914e9) (w 0x22aa197c55d0aae 0x13a110c221083e 0x504179404f854a 0x239e215898c85e7))))) (q (q (q (q (w 0x2212426c1951099 0x15e43f248e9833a 0x23f22bcc2cb0586 0x15e43da48f9809e) (w 0x24025884c8af3 0x23f629f87e4909b 0x2132493c46b124d 0xad450281e503d2)) (q (w 0x2282426c07d152a 0x295a4b7c9cd1396 0xa6c3fc49958b42 0x6e611381b89357) (w 0x2aa2113c3a71571 0x17bc4a943a784be 0x4762f3811c92a7 0x236a2d5c5e70b55))) (q (q (w 0x171422448db8bd6 0x1d7e2f5875e8893 0xfa24e5c5eb14d9 0xb5c56143e98b86) (w 0x836169820c939b 0x23b23a2c5d90e89 0x99c05f426384c6 0x6f616081bc817f)) (q (w 0x267a0acc1590c7d 0x6fc04842678a22 0xb0603e8a928123 0x15d2132c2651549) (w 0x170c21f406380c6 0xbd617a8630887f 0x2a422bac44b0e31 0xb5c42646318bba)))) (q (q (q (w 0xace2eb82b28e33 0x101a426c51d10a9 0x1acc1c044079286 0x5162ea81448703) (w 0xbd2133c5db04cd 0x3c43d242f58bae 0x17560f380f681e3 0xf92359c3bf0869)) (q (w 0x3c43f9432d865a 0x1be637c836890ab 0x219444983c51181 0x64c4af43c58bae) (w 0x23e2476c7e706ca 0x14441a448f98b96 0x137c34986228693 0x154a349c5110982))) (q (q (w 0x10bc4504943849e 0x27ec34f442f8aba 0x1b9c4358a391416 0x273234fc7910f12) (w 0x267e236878988ca 0x1bf442349e784d6 0x235c49c8a3893ef 0x1d442ba8573146e)) (q (w 0x11540a24575869a 0xd343a885750ae6 0xfca0a2c2ed0a2e 0x16c430d861d1166) (w 0xd1c1d2820e8aeb 0x13c410420f844e 0x235c2eb81a891af 0xb2c2af86449273))))))) (q (q (q (q (q (q (w 0xbac05d8a4a8c8b 0x18bc23c832e9417 0x1a7c5198a2f128a 0xcbe17581550c12) (w 0x4b21b4c32b06d1 0x28cc51780b308f2 0x4b617581551462 0x270251cc2cb1591)) (q (w 0x1d1409f80d7034e 0x1e0c3a586e70cc6 0x1a4c4c3832b0eee 0x4fe0a3802f0c12) (w 0x15cc2408a3712d9 0x174c3a5889309ea 0x74c0d380b88657 0x1a24355809901ae))) (q (q (w 0x4fc227845d0656 0x51c4a282390482 0xd3401785110982 0x69e23d8a32827f) (w 0x1d120a2c5d3028a 0x1e0c3a586e70382 0x2d420241c18eee 0x1bfc1e181c30c9e)) (q (w 0x299c51e84d90aba 0x61c0a381c10c42 0xc7205ac34d02fe 0x706175891110be) (w 0xbc0e0813f0fe1 0x95c327413f828e 0x28f443286ff0512 0x1e0c2ae85570dba)))) (q (q (q (w 0x21340d68a2f063a 0x51c2e987f105d6 0x2d409f817f030e 0x2d609f85d30c12) (w 0x299c3118713085d 0x5040a88a190936 0x1aac3a487830f22 0xbac488884d0382)) (q (w 0x4fe01786090fe2 0xff40e0c3cb13e1 0xe9c3f98425113a 0x1e940a280ad05b6) (w 0x5162df850f0fa6 0x155402584db127d 0x257c31080091006 0xe9c0bd878305b2))) (q (q (w 0x4fc42680ad05b6 0x51440a87f10f5a 0x13cc0df85bf016a 0xbc30483490a22) (w 0x178c38d40b593ee 0x25b209fc5bf0836 0x5164fa89fb0e1a 0x1b743c5862114ce)) (q (w 0x1b0c43286c510d6 0x203c17580bb049a 0xa7c09f80b50fda 0x32c27985d306ae) (w 0x2d64fb86091272 0x28c20e1ca450f69 0x1fe441482eb0176 0x1fc4096882283a7))))) (q (q (q (q (w 0x74a096c6291276 0x45a144c02f028e 0x2941fa89f3044e 0xbac0568469027a) (w 0xbc3fc87b503a6 0x20ca0e9c289084a 0x18a449d87f9065e 0x28ca195c02f0a3a)) (q (w 0x11ec056895f0fd6 0xcbe3f987a50fa6 0x4b41978a0b1065 0x5ec0c2818702fe) (w 0x24ec14481d30656 0xbc30485bf0c52 0x1c144f18658825b 0x95412b8a3d0436))) (q (q (w 0x222c43586af0c5e 0x1b7436f86e11126 0x28bc18e855d0aae 0x51c3fc82eb0bae) (w 0xf1c2df81c30c12 0x284451841878836 0x175c41981551466 0xf1c0c387f905d6)) (q (w 0x147414f812d0836 0x2d44fb8939005e 0xbac09940b5902e 0xbac05d856a825b) (w 0x1ef423d8304830f 0x18a449d87c70f8a 0x2d605a885083a7 0xdaa10dc8c70979)))) (q (q (q (w 0x197a12bc4a50e6e 0x26fa144c9710896 0x1f45348a450796 0xc1612e87dd0f5a) (w 0x1f453481c11489 0x70612e87d90f52 0xcae16685bf0af1 0x29a405689e7137d)) (q (w 0xc543ee87ad00fa 0x282a197c25d057a 0x1e943d487af005e 0x66c4f3800886d7) (w 0x2b418a88e300fa 0xf0e15e825d097a 0x18240178a0b0ff1 0xe840e28286885f))) (q (q (w 0xbac05d8a0b0bea 0xf0c23d842f0fda 0x32c195832f06d6 0x24ec16682cb0c12) (w 0x16fc0e1432b8c52 0x7521d0c3c70836 0x1a3435780d70502 0x286c36e86e11116)) (q (w 0x19c2140c5d705d6 0xda4565442f8042 0x1a2434788650d46 0x11d43b080b101ae) (w 0x18241c888a90cde 0x90411c85d705d6 0xda6017851d0502 0x10bc13a81e7041d)))))) (q (q (q (q (q (w 0x111c5308a270042 0x1474140823306d2 0x26dc3d787a3005e 0xf1c2df87a50f52) (w 0x32c09f834b0836 0x83c056821a841f 0x106c2df825d0742 0x27dc14f832b078e)) (q (w 0xb3416582bd1272 0x83e05a82c31006 0x32446481370ecd 0x3b4463873b084a) (w 0x1484442859d0796 0xc5414f82a50f42 0xb3416582bd0b7e 0x17d444484028437))) (q (q (w 0x86e065821a8503 0xa9429088c71109 0xf1c16682cb0b7e 0x200c107821b0836) (w 0x24e44fb80b50586 0x1b7418e40b59076 0x86e4bf88d6841f 0xcae02785d70ff1)) (q (w 0x1fca1b4c4510ef1 0x11d450343918c56 0x11760a3820e8743 0x178c0e1848192ee) (w 0xbac2cd8829078e 0x21043fc8517035a 0x126e21285bd102e 0x1f32252c8e90f75)))) (q (q (q (w 0x15d42dd449b8936 0xbfc27683ed07e2 0xa1a1f6c25d033a 0xd540d183c7148e) (w 0x11d42b885030a0a 0x2194449896d0c5e 0x175c11d831b0dba 0x18243fc87e505d6)) (q (w 0x178429284c907da 0x126c3e685bd084a 0xc141e381c28347 0xc1621285bd0a1e) (w 0xff41e3835502dd 0x13241f687a3148a 0x10942de85e10a4a 0xbc418284a487db))) (q (q (w 0x16f407881c107da 0xb2c16682bd084a 0x2d44fb829f0346 0xe8441440f19272) (w 0x205c0d6850f05ea 0x68e42083570ff2 0x29020e0c5d70489 0x24dc3f287b5033a)) (q (w 0x1fe40e086dd045e 0x68c2f085250992 0x1f3417284250c12 0x27dc0788803053e) (w 0x3c61528939016a 0x178c5038a5313c9 0x29620d1c425078e 0x95c3a883af0766))))) (q (q (q (q (w 0x11ec1a685170512 0x16ec30e88b2848b 0xfa427682578a8e 0x1324281816f136a) (w 0x9143fb85e10a4a 0x1fcc12e802f02aa 0xbb43de87ed0fe2 0xd542de82eb05de)) (q (w 0xa2620d86291276 0x208c3f9850f1061 0x106c41442f19022 0x974056856685eb) (w 0x1a9c1b584030fa6 0xaf416582cd0d96 0x235451987910f1e 0x182417882f508f6))) (q (q (w 0xa2420d86291276 0x9a412b42f5853e 0x27ac27484ed07d2 0x1494264850302de) (w 0x101a12bc5bd0bc2 0x95c065828905ea 0x95e20d8355053e 0x21943f88563104d)) (q (w 0x277451986dd08f6 0x24ec16182e505e2 0x161c4da42698c52 0x1494264850302de) (w 0xa7c0e982690bc2 0xd5412b88030586 0x2d44fb86290836 0x91212bc0f11272)))) (q (q (q (w 0x1fcc3fb802f02aa 0xbb43de87ed0fe2 0x18a449d82eb05de 0x1a9c20187f8848b) (w 0x23543c8878f0d96 0xbc4304882908f6 0x284c0658245080e 0x91614f8629062a)) (q (w 0x22cc1fc827509d9 0x9742dd861b0c3a 0x22541ab85250992 0xa7c12283c70bc6) (w 0x9162de80cb0c52 0xc540e98a1304d1 0xd5a134c2c30c52 0xa7c13488951426))) (q (q (w 0xc5412b82451006 0x2d44fb80cb0c52 0x235205ac0f11272 0x2d2078c47b0502) (w 0x2a1c53b40b5854a 0xe344af846b009a 0xb5c38c8a950b42 0x95e16a84bc848b)) (q (w 0x1f9c3db83650489 0x9144c587e6848b 0x2d605a884684d3 0x28bc18e855d0561) (w 0x94c16182e50c12 0x25b4218845e8503 0x299c47f8987126e 0x21ac36e878b055e)))))))) (q (q (q (q (q (q (q (w 0x1b0c43286c50d9e 0xa2616182e50c12 0xac622683bf11e5 0xb5e2b0855b0e09) (w 0x25c32c42ed8c4e 0xbc6495802905df 0x95a17ac25b152d 0x28543ba425784ba)) (q (w 0x18041fb43058476 0xdae3c289bc869b 0x181215fc2bf0609 0xdaa1d0c5e10a5a) (w 0xbc15f436b85ca 0xcae19587aa857f 0xebe16a82d30f45 0x1f9441d8a390351))) (q (q (w 0x1ed416989f7028e 0x2943e643b385aa 0x200c17282a51076 0xb6c3dd43e98766) (w 0x77c12c43ed8f42 0x26419884df02fe 0x210455387130982 0x184c17280b506b6)) (q (w 0x224c36681471076 0x1a3436f86870dba 0x1f344fb89370dc2 0x1fe43b581c08133) (w 0x1784295829f04e6 0x2620e0c6130856 0x1adc37581c1054a 0x111c382864b0dfe)))) (q (q (q (w 0x18844c38a3d0aba 0x1b7436f886b14ce 0xfa44f9883b126e 0xecc40182e50c26) (w 0x27dc05a83d5057a 0x10ac13989fc8133 0x2d404c82710a5e 0x175c1c840999272)) (q (w 0xb6c3d5404f809e 0x191417587db0266 0x207440d87c30fde 0x70615e8609009e) (w 0x77e04c86291469 0x2644fb829f0381 0x94c14488f08383 0x2943ef82d31006))) (q (q (w 0x20bc3f980bb05d6 0x1e8a12cc9f71046 0x182432287d3025a 0x20fc0d3882485cb) (w 0xb4c17241a78c52 0x11e414042e585aa 0xdac51981330fe2 0x69c17288030fd6)) (q (w 0x27dc0e9825902aa 0x25dc3854259857a 0x1f1c3f9883105d6 0x283c3c142818c12) (w 0xaf417286230fd6 0x25dc36e42e58c12 0x20fc41c87f513ba 0xb9615e862905ca))))) (q (q (q (q (w 0xbac51c813307d9 0x55417287c90f7a 0xd4c1b684470502 0x178c44a83c704e6) (w 0x16fc21482bd0196 0x27dc05a80990382 0x211412c42e58c52 0x2641ea829f05ca)) (q (w 0x70405a894b0c52 0x191c4d741c183be 0x96604c883283bf 0xa7c3fc81871051) (w 0x77c15e89f704b2 0x70404c8629062a 0x1ed204cc2a5016a 0xa1c29f886508ba))) (q (q (w 0x6b417580bb0fca 0x21043fc883b0692 0x23020e0c6091052 0x1fe441d82530512) (w 0x70440187eb1052 0x18a449d849d13ee 0x2bc01a41c18f9a 0xdec1ba807712ae)) (q (w 0x70412cc52f0672 0xf542e083590366 0x26414f821b0852 0x7064fb80cb016a) (w 0x21ac1438a3d155d 0x15742ab8865078a 0xc7451786dd0dbe 0xa2617580bb028e)))) (q (q (q (w 0xf2c1fe83a713e1 0x1f9414481c30f6a 0x1fe441d82eb014a 0x10a42e080991052) (w 0x1f3427989f7016a 0x2960e0829f0436 0x29605285c10365 0x2944848275087d)) (q (w 0x2d410d84290382 0xe9c189842e814b 0x200c3d282dd088e 0x27a451987790fa6) (w 0x55423d864506d6 0x24ec4fb87f30fe2 0x26c20e0c6090c52 0x15cc2ae874b0dde))) (q (q (w 0x27744be8a2f0dba 0x209c34f81551466 0x2d41ad89f71046 0x51447f428985d6) (w 0x21ac36e878b14ce 0x93436188650d8a 0xa2405d81871062 0x24ec4fb81c105d6)) (q (w 0x69c41741458c52 0x24ec4fb81d3028a 0x29e43b341458c52 0x66c004826b088e) (w 0x11ec0568257074e 0x1fcc3e987a502aa 0x61e12e80cb062a 0x2ec07883c30f5d)))))) (q (q (q (q (q (w 0x200c197818705d6 0x182416182cb059a 0x18a449d89f70196 0x3c412c814481e3) (w 0x170404c80cb06b2 0x10a4052829f13ee 0x252a078c0b50436 0x86c05280f10c8e)) (q (w 0x29605a8629062a 0xd400c801713f9 0xce41bd837500ee 0xd60c687e4802f) (w 0x120203bc977041d 0x21043fc81c305d6 0x178c14f87cd078e 0x2d405289390842))) (q (q (w 0x68a078c5c113ee 0x3c42958353053e 0x2944fb80cb1272 0x17040d985c1016a) (w 0x3c120806c81e3 0x127c06c864f135a 0x23bc526839d08aa 0x93448d80b304aa)) (q (w 0x18bc40f85770ae6 0x224c435868d0566 0x1b8c23a847f10ca 0x28cc36e86df0dc2) (w 0x55417585d7063a 0x13c3e1881b0fde 0x1084078829f0c12 0x3e4fb80b5014a)))) (q (q (q (w 0x18a414f884511ad 0x4e421b88c8809f 0x232c2058a2b111e 0x4dc15a40b386a6) (w 0x141c0a580c50372 0x2cc2da85b1079e 0x13c29583530656 0xb0c166880304ba)) (q (w 0x2644fb80cb001e 0x1084078829f0bc6 0xc5431480b5014a 0x1fcc4bb8830801f) (w 0x298c18e81330dba 0x1da027c9f7136e 0x13c3d287b305d6 0x21c2027c9f7136e))) (q (q (w 0x111c140815514c6 0xf1c2f180ad14c2 0x32c007889506a6 0x1084078829f13ee) (w 0x1de31480b5014a 0x1f1c3de812d0f41 0xf1c2f18077009e 0xa7c007889506a6)) (q (w 0x32c314842101e2 0x13e05a80a513ee 0x11d43a98691081d 0x1ecc531874d1362) (w 0x2203bc7b10f4a 0x1f4c04cc07d139a 0x13044bb873e8167 0x2643f1412d8a22))))) (q (q (q (q (w 0x4b404c87e08267 0xc8c53180b30266 0x29841fc817b08ca 0x2b445b8a9d04ae) (w 0x170421085e300ee 0x22541a9834b078e 0x2d44fb80cb0c52 0x16743c48a6080ef)) (q (w 0x221429087bb116e 0xb3440180770f42 0x77c02782c30596 0xc542e0829f001e) (w 0x3c405a80a50c52 0x13e19a838c801f 0x14bc00b407787e6 0x133450b40178852))) (q (q (w 0x3e152800e8133 0x2963db825b04d1 0x1eb2007c00f108d 0x3a059c80105aa) (w 0x186c54740b591f2 0x4b60e480d681e3 0x262c08b804d0719 0x1e843de87bb152a)) (q (w 0x51622c88a08267 0x52e0f28a1f0f49 0x10ca0c3c29b0fa5 0x52c15a41a38c1a) (w 0x257c2d0829b056e 0x17dc2e881870326 0x2541d7825d05ba 0xc0c154414b80c2)))) (q (q (q (w 0x1e843e887bb0c32 0x2f432b86d6830f 0x25742e782fb034f 0xac12085f711c2) (w 0x32c030814b030e 0x25c15580b5062a 0x1744485414b8be2 0xaac05a814b0bee)) (q (w 0x1f1c0ae81328297 0xebc12e87a1030e 0x1f942b3883a8267 0x146c2fd41b984ba) (w 0x114409981b90383 0x2d418a80cb088e 0x70e2f88095075e 0x1ef43e383c10265))) (q (q (w 0x35c2fd81cd0f76 0x188c3bc87830cc6 0x2d418a80cb0386 0x26ac2c485f1075e) (w 0x6e20e1c0950bee 0x111c099c1330a36 0x1b7c435896b0c46 0x26ac0e183210bf6)) (q (w 0x48c09385f70b12 0x32c2f8814b05d2 0xebc16e80b5062a 0x26543db414b812a) (w 0x97415288ed0fce 0x167444241c3875e 0x1e843e885c11386 0xaa20e9c3af0f9e))))))) (q (q (q (q (q (q (w 0x5ec13d81df8b82 0x73e13e8283039e 0x193c4f083610769 0x10c243840100da) (w 0x1bdc0d1845108b2 0x182c1cc865483cb 0x68c311862709e2 0xa7c3fa421b90d6)) (q (w 0x1f4a12cc567107a 0x147412c87e7053e 0x17640368069076a 0x114422c81e50086) (w 0x1bdc38180bd0436 0x1b5c34186a90cd2 0xbec36986d10daa 0xc54065895d039e))) (q (q (w 0x25c1d7825d0556 0x1b8c120802b013a 0x1b7c43586dd0e2e 0x74c4fa86e10d5e) (w 0x52c04a80610386 0x6e2021c0b505ba 0xe941c640698aba 0x1db40f48033040a)) (q (w 0x1f454a82b50012 0x168412389c304ee 0x70c42587e70f6e 0xebc12e82a511da) (w 0x6e453388a08067 0x2f60d1809500db 0x2f20e1c60b1141 0x189a05ec043075e)))) (q (q (q (w 0x2f4034c45900d2 0x28b205ec095075e 0xa1406b81c9039a 0x27fc0e18a030cca) (w 0x11341ed83d70372 0x19bc04e8097012a 0x182c2ab8a728387 0x13140bf816d03c2)) (q (w 0x79604a82ab0372 0x10d40e683b11141 0x6e424480d702fe 0x162c2c685dd050a) (w 0x1ca404a81e50b12 0x194402b86b50572 0x290c04e8a03012e 0x59a0bfc6630cde))) (q (q (w 0xefc0ee876906c6 0xa1405d848b0c1a 0x293c1db802f01ae 0x280c521817f094e) (w 0x27404b81c30ca2 0x1ca433787390d62 0x198c33687070572 0xa14096838082cf)) (q (w 0x280c52181e50cc6 0x3840b384590ca2 0x15c33786970d6a 0x1b9c3a183210572) (w 0x1ddc3c1877d0f02 0x25c1d782ab017a 0x25401981d3013a 0x10c05a82dd0296))))) (q (q (q (q (w 0x2d415580431216 0x170414f88548087 0x20d405287fa817b 0x19e442b40a5817a) (w 0xe6405ec1a311de 0x35c0ec81c9038a 0x164430584f1056a 0x198c39887790c0e)) (q (w 0x21ac22886270e7a 0x1b9c1908a4f0e66 0x49c0528a4f0e7a 0x74c02182e90246) (w 0x25c04e814b0066 0x97416e80b5012a 0x26ac0c34043875e 0x17c418a80cb00c2))) (q (q (w 0x238417d86d50572 0xaa2070c2ab016a 0x17c418a80cb04fa 0x27d2096c0e1037e) (w 0x242a0a5c9d9123e 0x2d4070814b025a 0x6e2070c0430556 0xf8426b87e50986)) (q (w 0x17dc3da858d1352 0x17ec345885b10d6 0xebc070812301a6 0xa941b240e18086) (w 0x1a403640338066 0x155c0f040698346 0x7240e6837d13b6 0x9fc4a681b90642)))) (q (q (q (w 0x34c06c80290506 0x1df437386630e86 0xaac03487770f06 0x1a60a580570d6a) (w 0x2ec245837f076d 0x34c4958a51094e 0x1144462868b0e66 0x13f2036c14b016a)) (q (w 0x26d40b689cf0ea6 0x6742aa85390a7a 0x182c2638a850c42 0x19ea096c16314ce) (w 0x188c2c8894f0cc2 0x4b40f088a108b2 0x24ac0e4834f129a 0x15c35a80d90052))) (q (q (w 0x2ec0d1865b0de2 0x13f44c484f682cf 0x2a140ce89b5139e 0x155429d8539041a) (w 0x5fe533860b0c42 0x61e45084591339 0x1a2c3a5885b02fe 0x9fc3f281670d12)) (q (w 0xaac14282830176 0x1bc416e803303a6 0x8cc0d183650cb6 0x6b42ed817e82cf) (w 0x2a140ce89b5139e 0x182c3108555041a 0x1b6c3f2818714ce 0x1a2c38b874b10b6)))))) (q (q (q (q (w 0x8cc0b380d30d12 0x1bc416e803303a6 0x68c24383650cb6 0x273a0b3c2b90e52) (w 0x72c2aa89b509f2 0x131c542862102f6 0x58c533860b025a 0x9fc4a6834f030e)) (q (w 0x24ac3f282850506 0x1b6c06980d90052 0x1c5c3a5885b0d1a 0xc8436e86df0dc2) (w 0x1bc40d1848702ce 0x1b403483650cb6 0xae4394866d0e0e 0xb7401981d30296))) (q (q (w 0x3841d78043016a 0x1b630c884880d3 0x97433a81d9056a 0xac41cb88a0825b) (w 0x4b42c88597098e 0xa0c13f81c9129a 0xc8406980d90052 0x1df437386630e22)) (q (w 0x52c1d780690f06 0xb74070803303a6 0x52c4858043016a 0xcc0e980430556) (w 0x1a605a82dd01c2 0x4b6306844d0d65 0x21220b3c64311b9 0x1574313417f92e6)))) (q (q (q (w 0x68c53388a108b2 0x2160428832830f 0x6e61d7878d105d 0x70e4628733149d) (w 0xa7c45e807d0f49 0x70c05241c58b82 0x38403482e9024e 0x4ca021c2dd0086)) (q (w 0x17c41d783151356 0x234c22489ce80d3 0xc8c26b81530b8a 0x1a404a80a90cba) (w 0x142c3118555088e 0x16242e6896b1352 0x32c2fb85fb0f6a 0xc8436f886b016a))) (w 0xd3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099206142165107490820),(7,8523808833),(11,75264081839173659937538200),(16,9003002018649834406021),(20,10330559509787811454981),(24,21762362033678585266511876),(25,57430876275156067482435612),(26,11074297900),(30,742796666782169733297973993489),(32,3166831054731319291781066349023288816226664452),(33,31072428567239966823687370316208898073),(39,1053962173867958469),(43,222654191878160),(49,2804112281281264459785),(50,29015916919841163728584713),(52,2118825345177163662430067796622282717445455897),(54,16845856894),(59,604185469449262325870014120137),(62,102815948365981),(66,1098981125026218012),(67,15237393441090730926099),(72,66498742336049359281397801),(76,125909316837525),(79,93696104699460626273296406),(82,57430876054463188637679644),(85,972894631258988677),(89,963874229877948444),(90,8523522113),(92,26295833830209098598187012),(94,37729248299487660878147936573311328609869972520964),(95,7748456757111532191891),(97,36875816549438196097187865),(102,1783461189653897241),(103,1499176),(104,115706307385737793512993606113545685213200),(106,25692699239097478362071048),(113,3320801272524366372887),(114,10404346509174138716187),(115,68009641365157813406564492),(117,75566055071195379098968221),(120,8670816494189718904986),(121,8154447272264659714180),(123,619035913036677177452637946002),(130,89464347903039054343880729),(140,1585320401322631191),(142,1148547113099509926),(146,13134563722822712401961),(150,1932095923296051226),(152,117658147291287),(159,616563056268896739142911049880),(161,10330613560679854186504),(162,32039965719556081901092880),(164,84628386370159656615223316),(165,2398346968101550194705),(166,1062181872851422762905601449992),(171,125905155539076),(172,8486529204583670947945),(178,75264192591702293503836308),(179,9408965514403012862142),(182,130869835760325128897200163),(183,609136625549358428175966994597),(191,141303955308640),(195,114851679488531617689092112),(196,136354744041577),(197,1116983427096051752),(199,32644576180786993046069280),(202,123706736386205),(204,8560320698775009304709),(209,208913316880444),(211,11769410058283475197970),(212,2039862),(216,4501388395689531351062),(217,134155518615613),(220,73752887554018103555096604),(222,26296534919090384597655577),(224,8120999977),(226,9187320816956437086236),(231,27039921418082681581862887654838474647765212389384),(233,470473738409185016668693528604),(239,1103487474037227672),(247,131403183644834),(249,4787228079226556281432398798012556),(257,304928229116605210887152215610155596939396),(259,1031445275377049801),(260,6490633545776634918178734066819117),(262,1062952328209211555),(263,1855518784765788192),(264,37222684218331365459690509017707249797),(269,1878221502869577788),(272,5192913422498307452864467721175208),(273,7379161548077886939161),(275,125357748953229),(278,7707538501566695049199892656660510),(279,1441187619047579689),(280,75263602228335191608819848),(283,4990042272347110940979743367118998),(289,633902377437122862257838407832),(290,5030617005653087781449466722484252),(292,9408708775686597656746),(293,105564995944616),(294,11437445230550092947478),(295,15906668716),(299,117110539059357),(300,56826081341981919260999734),(305,9224218816401340883101),(306,619044375591205964700001263766),(307,13208364209366676987945),(309,304929558425733114329430414417468262088851),(323,1396149973036613654),(327,96717644530287597777657881),(330,69823915691448472776024247),(348,220455168622608),(351,2048704128861886609078791503609881),(352,8117409660681015500948),(355,208913719320605),(360,1148521271623344298),(363,224307687669805),(364,1098973427841343635),(374,15054254582588970074157),(375,15089819476956115279876),(376,1012719580079089366755405201433),(377,1765446791144415257),(378,1031441424938541213),(379,12685107228),(380,9445881521099734106175),(382,73752776878105095184949405),(383,125906632155284),(384,1531274456545304595),(385,9224214310602019152016),(386,2048704128861886613582391130980360),(399,442408),(406,12544200348022624911365),(411,69823915664426324584898696),(414,73753035317191153861034117),(416,465521675725584822268471689356),(418,604184865318429938479321612420),(420,4501469480276449402921),(422,77682671487787901484941460),(424,3763523139640452431888),(431,175808341246192966649061122052),(434,9150427315611925577756),(436,4501442454831736782880),(444,8560226109437798056007),(450,1116981778029936668),(464,9445854496202428186793),(467,117109599527069),(470,9003042556543501631629),(471,103916398542876),(477,42540143930533009022108661474844328094),(492,6899902020616794243100),(495,3984879570973593149465),(506,990910679573102740),(518,999917878962077846),(521,1878068670753316884),(535,9003002018649834406050),(540,9076793500193768792262),(543,8523427205130032324756),(548,129757943210147),(553,702628068028014617),(567,19647332181193240051105812),(569,29318849481630058291560465),(571,32040113316027771239383056),(577,65893984296366659362726035),(578,117112149655684),(592,91820295078020),(606,959370086669648029),(609,102815948316821),(627,991319),(629,39216871074867492154401888424797765765),(631,9003074083389556687011),(632,1878051627853185084),(646,8449581680390569533588),(647,3800421132487614603289),(649,1603338098971090985),(655,1026930674324283433),(674,631423777976479281239706665138),(684,1130522268021661844),(689,11437445230550361497641),(690,1396170314471628838),(691,1031427680707649684),(695,3136315823436142419990),(716,8121024615),(721,1022435876964696212),(724,1153061708313116862),(725,1153061708111863998),(746,5071142199596459437693659790934162),(761,66528373153833),(776,90675745743992145096056868),(786,940942028239799860733904650276),(790,9445854496202495295614),(792,302086991478316143573624832025),(798,140200551833744),(799,1035937876733272169),(802,36875964177433980161040409),(806,216056316706820),(807,218255339962372),(808,16624242828372074685399044),(809,217706389553168),(812,224852409729028),(813,224853215133712),(814,299607181689778798384398991380),(817,3547417),(821,3350797),(822,213858098855952),(823,215507366297616),(825,614092009753489360891675156541),(826,127243058301481241373081635),(827,89464347821972611783745544),(828,124825206662251983023669283),(830,128452869835063674763231274),(831,4990007617582793537179848369430674),(832,25993897523213369436422148),(834,12685107244),(835,3416421),(838,3449113),(842,3219739),(844,1769972933914738773),(845,3416349),(846,3547421),(848,15532708014095745040434),(850,3481959),(851,3514711),(855,3449129),(856,3547433),(861,3416365),(862,3481901),(863,3547437),(864,1400637077976170504),(869,3547447),(870,3383611),(871,3416379),(876,3350847),(877,12617996332616766644249),(883,3547457),(884,216061149134924),(886,3252549),(890,3449161),(892,10957834394281592782856),(893,3800443646087973494825),(894,2039832),(895,217710416576588),(896,12684861484),(898,224307486343244),(900,1711434934314868765),(903,12581116343169574944788),(904,3449173),(907,3383639),(910,140204578652364),(911,990909029164671124),(913,2941239),(914,89464347790447414392070149),(917,109959283810345),(918,9003078578194030895252),(922,71939646596774211337511113),(924,3514721),(928,36876222265208480033177612),(933,3383655),(935,8707894651364685938852),(938,1878068120527577117),(940,4949435369223912697051987509067924),(941,75566940582470409327886514),(942,77078245480484181116698814),(943,9408938480159858057399),(945,201763470950416),(948,36876591371250931803324466),(950,71333523232275341860118673),(951,819743653069250706),(952,1148547113166889158),(953,54500457450346093175650375419341963272),(954,89464237222574612355031048),(957,5071216476603316404333613941719080),(963,2039872),(997,8117540287063193190533),(1002,102266124640317),(1033,75566940623001156840734867),(1063,12617964804669589348377),(1064,2039848),(1065,17114816716),(1067,3911115109376611991556),(1068,864796144299327633),(1069,3416405),(1070,604183655912936424538922713220),(1072,1053968771944571045),(1073,1026915284316102803),(1074,3383607),(1075,255035295425001064963810598944),(1076,2089249140121793214143371439054880),(1077,3416445),(1078,3121473),(1079,4501419920889137823776),(1081,1148554809546907849),(1082,584378427639960483573290868876),(1083,1585320401456857117),(1084,74357461315493724436447433),(1085,75566940623002805772632227),(1086,1445722556300009501),(1087,8121024567),(1088,9076798002144061595846),(1089,128657961754781),(1091,75567051312472798621507762),(1094,15369281682),(1095,100065961246871),(1096,1466500),(1099,5172623589183428988410565947334834),(1100,1445708813008863264),(1101,3984911086825136062496),(1103,192971404951628),(1104,3911115109377417396240),(1105,1004422574141300882),(1106,75566940623006104307515555),(1107,1098981125026644101),(1109,1153058409308528856),(1110,7859114700806403817619),(1111,73752924578172769622335636),(1112,8121016421),(1113,1053968221517553861),(1114,959364587500781715),(1116,9408839395470833500310),(1117,12819243169),(1119,8560320698775009566884),(1120,11437373172956055093273),(1121,16712130759),(1122,1878054376632188948),(1123,604183655912936430039031128212),(1126,9445859000902036734078),(1127,7416487426324184358952),(1128,9002857882568352882836),(1132,13134550211474074664996),(1133,1148520721598955670),(1134,9445881521098324631742),(1135,140200551866512),(1136,991287),(1138,1126004372998037658),(1139,9445854496202428260553),(1141,8707908163813708046537),(1142,74962403669481026197225500),(1146,8120770601),(1147,9002857882568352759941),(1149,2924855),(1150,1099002016687169580),(1152,631423777755086811763161129138),(1153,544759510679549847462653173900),(1154,125357748330601),(1155,1040505),(1156,1040457422299799716),(1157,38083487868852574695440400),(1158,1148548761762881719),(1159,1753209),(1160,89464311009554755215458312),(1161,32644797613767974040444964),(1162,208914457845820),(1163,114861087431616193936982052),(1164,486424497843789872),(1165,11437445230550093021225),(1166,77078097856988695796269234),(1168,71284841293963399286834005649177968665),(1169,119859250946199),(1170,9261256435132012273865),(1171,68009641365164960433545364),(1172,73753182900152593737392292),(1173,10330505466592283009044),(1174,9445854497301805596873),(1175,126034243351505880654094372),(1176,136354878636151),(1177,2924841),(1178,11806208975238779346969),(1182,257511175503540295367609548808),(1184,9408938480160462266546),(1185,75566645434564681091350698),(1186,257511175429753319072771342344),(1187,1491065),(1188,2988714853098133372944),(1189,1153058409308397769),(1190,16624427273292065200537604),(1191,1531291499445788692),(1192,11843201542577665228825),(1193,1044962120432017571),(1194,1531277205324840980),(1196,9482747950257939415094),(1197,8301994210404001357972),(1198,19647258394216945212899336),(1199,1098981125026775188),(1200,215421214167891416914088689689),(1201,139654419431524),(1202,77078245480485829779841191),(1203,5030641764152748955901420025086100),(1204,215420307215227240267938709512),(1205,1711433285852897340),(1207,462830544142499434652760251214294088318992),(1209,141304358969440),(1210,1148549312122929356),(1212,15301713965),(1213,1531274456680013844),(1216,117659958976631),(1217,8154447273364238590130),(1218,1067476271821963476),(1222,9445854496202428186825),(1223,9224227824150619988131),(1224,125352446599209),(1225,89464348038150891455676424),(1227,8117414157133615825029),(1228,8781695141208057897161),(1229,9408960997608910413984),(1231,8154420250116200046739),(1232,9445854496202495287497),(1233,9445854496202428178633),(1234,89070979162244),(1235,10872922261),(1239,1153058409174196425),(1240,13208332683067693391913),(1241,108312969625746),(1242,1121526065091354788),(1244,131407546204334),(1245,13134550210374361522217),(1250,1531277205727518740),(1251,6715344507893325414428),(1252,73753109045613507321766036),(1253,9408965504507206623407),(1254,8043699253277296402579),(1256,28412966877252667945926681),(1257,118789506040538483139428372),(1258,614092011044941602134019997844),(1259,89070979162258),(1263,1531270607113756691),(1264,10920940892388331905032),(1266,9445854496202495369431),(1269,616564265785070709825361739938),(1270,1589788262325731336),(1271,1008895386972848156),(1272,95118830092434),(1273,12683935772),(1276,240188780772717486579109855257),(1280,32644797613767974040477737),(1281,216057726263300),(1282,9224227824150619857043),(1284,15369789542),(1286,9003002018649834152084),(1291,14295515285),(1294,767547911855336759653988171780),(1296,77380661402821417538936887),(1297,127243427466073787505082404),(1298,75566940623006105717063858),(1299,9003002018649968648388),(1300,22971287808256118655918084),(1301,609131789255712101706524459157),(1304,19647332235236435579551752),(1311,1711423390248181820),(1313,1769961385082691605),(1314,9003024536647971258525),(1316,860287595661549730),(1319,1585320401457291296),(1320,12986944728738130567193),(1322,5192928283521803696368466437267602),(1325,14757962764753532796958),(1326,11806353092076122800153),(1327,208914390417453),(1328,1121517267924459668),(1330,8121016361),(1332,959364588775964829),(1335,84628386370172851560062996),(1336,16712130686),(1339,11611185298),(1342,75566940623008305008754866),(1343,604183655912936430039030988932),(1344,128657693253789),(1345,5071211541165059919798140304507026),(1347,66497819940297229112336524),(1348,12986944727637813633041),(1350,819749694543994934),(1354,8080529691580627828893),(1356,8449599694786998206597),(1357,9482639858369324580908),(1358,73752444949314405024374917),(1359,134701717946412),(1360,125357748199465),(1361,472949921383446610264605212812),(1363,126459139391593),(1365,1031427680707444882),(1366,2031720),(1368,15301812265),(1369,2007160),(1370,125357748330537),(1371,12482781245),(1373,2031734),(1374,89464237222583958203867144),(1375,1253430),(1378,1441205211435089949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472650,get4 s2472650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136413d8259153d 0x164430580bd02f6 0x13c418086270726 0x114425380290c46) (w 0x216c1d7825d014a 0xa7c1ec40bd90d6 0xcc0e980bd06ca 0x1b94346873900d2)) (q (w 0xc8436e86df0dc2 0x87c10c821d05ce 0x10e16e80b50086 0x1a2c06c80670571) (w 0x26c17d86d50436 0x164c2b7406988b6 0x86c36f40bd8362 0xbec03486d50642))) (q (q (w 0x48c22d80b511c2 0x16243aa4069817a 0x86419085f70dbe 0xe7c020406980d2) (w 0x36407f80670016 0x253c38a86630d3a 0x116c04d87090c4e 0x2c1cd804081c3)) (q (w 0x36407f83e500ce 0x1df4331869d0e22 0x116c04d80e10f06 0x21ac4a787088017) (w 0x10619086df10b6 0x2e22d809b0016 0x19e3e882a51095 0x2a6c46e40e18c32)))) (q (q (q (w 0x1fa4099c7df0fba 0x1c2406e860711ca 0x116c34d886b01fa 0x2e005804282a7) (w 0x216c462897b02a5 0x54e22d809b016a 0x1b7c00582190641 0x10c155806902a6)) (q (w 0xa6c3fe400b85ba 0xc7a021c6190fa2 0x1a6005823b11c2 0xbec04b81a712b9) (w 0x2d4029814b0056 0x76433a885682a7 0x71c04b806d056a 0x48c4ae80d30396))) (q (q (w 0xc7c01481531216 0x297c3da856105aa 0x21ac34686210346 0x163c2c4858b0b9e) (w 0x17dc2fd86df0dc2 0x2d4034832111c2 0x2c12e82ab05ba 0x19740be82ee80d3)) (q (w 0x1bb401f833303f2 0x1aec16b86ff0cd6 0x157c2b08a5f0346 0x21ac2fb85890c42) (w 0x1a3401488f50dbe 0xb9c18f83210dc2 0x1a402a8219043a 0x176c2be40698016))))) (q (q (q (q (w 0x280c26386a10cfa 0x54e04e83d71486 0xe1453886430c71 0x69e559827b13de) (w 0x25340b181ef00ce 0x18c0ff817b001a 0x7640fa80d301b2 0x18e4b988dc801b)) (q (w 0x76430581530019 0xbdc15a870505ae 0x1134228825d05ba 0x196c3b2866f08b2) (w 0x198c35f806780da 0x8b43c1877d0efe 0x1a405a844d08b2 0x2c11d8219047e))) (q (q (w 0x69c4b140d385d2 0x7bc0bd818104f6 0x290c514816303fe 0x7d40068095013a) (w 0x76433786bf0cc6 0x35c1b38030801b 0x6bc141852306a2 0xf74511859702da)) (q (w 0x5ec0ff83950736 0x19340b181ef034e 0x1afc33181f51406 0x1df438886f50f06) (w 0x76432d87570cde 0xadc06e8087056a 0x97416e806d05ee 0x27419640318eee)))) (q (q (q (w 0x1c443c1800d0062 0x1b417b82b50efa 0x36424825d05ba 0xc62c581690519) (w 0x29c406cc9730c71 0x4b416b800c82a7 0xadc39780dd0912 0xb7403682f70cb6)) (q (w 0x20a2006c78104ba 0x5a642486410bd2 0x3432d81a305d9 0x58c0f7816882db) (w 0x1cbc24589c51486 0x293c32d866f08ea 0x1df43c087110e72 0x189a0b4c1f505ba))) (q (q (w 0x68c11681818ac2 0xb740b482b4835f 0x38400682f704ba 0x35c04e835e801b) (w 0x17744bd840507ba 0x1c4400683bd0176 0x1e0c3be87170cc6 0xba406981af0eee)) (q (w 0x86411f8069016a 0x1eda006c00b0476 0x256431c40d38ef6 0x69c0698a71053e) (w 0xbdc03682b503de 0xa6c3e7416984ba 0x9ec2e087fb0363 0x1b415a816902e2)))))) (q (q (q (q (q (w 0x1fca0b4c25d05ee 0x3620e1c835053e 0x271c0f783850bca 0x2c11d831e81b3) (w 0xa7c425400d801a 0xa943de41c78ffa 0x3640ba88db0ff6 0x4c40e381690116)) (q (w 0x97403682b7056a 0x54c06940d985ee 0x1b415a81ef034e 0x1eda069c25d05ee) (w 0x4a43d787ad1336 0x19c030805f01d2 0x7ac15b868d088e 0xad40fa884901a6))) (q (q (w 0x97416e82f700da 0xf8c00a81f880cf 0x164c42b809d0076 0x226c311816d0ac2) (w 0x21c069816300ce 0xadc15a80dd03b2 0x97416e806d1092 0x1b8c37086dd03ea)) (q (w 0x297c0d1885b0d76 0x3419086df10d6 0x2d403482f70016 0x296a00ac2e905ce) (w 0x542288a4f0436 0x1b9439c80b505d2 0xc8436f886b0346 0x18c4234015801a)))) (q (q (q (w 0xee0e381c301b2 0x293c10d812714b5 0x10c01d806788a2 0xb7405a80cb002a) (w 0x1ce4034800b03ea 0x1b7c43581a30dca 0x86a00ac00d0642 0x1c9c39486e908b2)) (q (w 0x36417486db090e 0x68c16e80b50196 0x9ea021c3ff10d6 0x71c0bd86410b3e) (w 0xd7401f884f03f2 0x76419981ef1512 0x196415a86ed02c6 0x11d430386ff0cd6))) (q (q (w 0x157c16b8095013a 0xc0431184f10ac2 0x63c4628a4f094e 0x541de804308a2) (w 0x97416e80b505ee 0x1b7438b806903ea 0x1b9439c885b0d76 0x1b7c4358a5f0346)) (q (w 0x56005800d0642 0x52c4ae8095039d 0x1b8435783150196 0x228401581bf0642) (w 0xb9c12e82f70087 0x297c0d1845905d2 0xc8436f886b002a 0x10a06cc00b001a))))) (q (q (q (q (w 0xba406c889b0ac2 0x5452f81a305ce 0xc8436f886b05ee 0x10e12e800b001a) (w 0xbc4327833313bd 0x7f40fc855f02fa 0x1bb43358029007e 0x1fec03187f081b3)) (q (w 0x49e14f884680c7 0x18e0e181c700c6 0xb7405a806d0086 0x1ce405a806700d2) (w 0x1b7c43581a30dca 0xae2021c00d0642 0x121c4ae87290056 0xb9c17486db0176))) (q (q (w 0xc8436e8717016a 0x1c1406c86fe8057 0x15402982fa80cf 0x76438280670db2) (w 0x97415582dd056a 0x11642b0889a80a7 0xb54036805280ab 0x1aec05a802b0f6a)) (q (w 0x68c370868d10b6 0xc8436f886b14be 0x54005800d00aa 0xd8c4f0402b8086) (w 0x1bfc3768333005e 0x13c42af82d70cb2 0x11440c784a70602 0x216c00a80290056)))) (q (q (q (w 0x1ce437086af0d1a 0x21ac52f81a30dca 0x3402a83210dbe 0x59c3db400d8016) (w 0xb5405987b90f5e 0x227c24340158556 0xae05a82e90db6 0x19bc34a80e507bd)) (q (w 0x3f407f811f03ee 0x116c04d87830d3a 0x48c05e40438432 0x116c1558043035e) (w 0x2c10c823f001a 0x3422d809b0082 0x7f400881fa8017 0x1e0c04386bf0c9e))) (q (q (w 0x1a64313400d8eee 0x10600681a314be 0xb5c0d1812d0f01 0x7640b180410087) (w 0xadc15a80d301ba 0x97417b806d1092 0xae4394848903ea 0x50406682f30cb6)) (q (w 0x2d40a3815502a2 0x34501809e80a7 0x7ec06682f30022 0x1e0c43286bf03fa) (w 0x514313400d8eee 0x50400681a314be 0xc43b4400d82a2 0x113404e8a431406))))))) (q (q (q (q (q (q (w 0xac4b782f30c1a 0x1c5c33187110db6 0x1ddc3c1877d10ca 0xef4173815502a2) (w 0x2282015c5dd0176 0x15842ad802b0346 0xad406e81d9001a 0x50412e82f7056e)) (q (w 0x2d40a380e102a2 0xb9c02985dd0176 0x3616e800b062e 0x121c1bf83830055) (w 0x1c5c36d82b90e52 0x5440a080b50eee 0xfa015c2e702aa 0x460fe81fb0022))) (q (q (w 0x32c070800d0075 0x5540a382dd016a 0x2452006c1f50016 0x1ae435e86790efe) (w 0x9540be81a503f6 0x3740ec80430082 0x97400a82b7056a 0x19bc394848900da)) (q (w 0x5615c86530cb6 0xa3400881a503c5 0x1884313859508b2 0x1b2c35f82d714be) (w 0x199c24386db0e42 0x19b432d87290d6a 0x177405d82b900ae 0x5dc2dd40118346)))) (q (q (q (w 0x18e415a83d303de 0xc630c8a95140a 0xb9c00a802b0021 0x51c15582dd016a) (w 0xc5c0aa81510282 0x18a006c00d0016 0x18640e3401185ba 0xc43d240118022)) (q (w 0x29c42e0829f12b2 0x9741ea81c7108e 0x441ff82dd03ea 0x1e9414f87b68023) (w 0x2d4006801105aa 0x360058155028e 0x4612e82451069 0x27bc50288f70011))) (q (q (w 0x263c12e81670f5e 0x1344cb40158b82 0x28141c6800908d6 0x1eb4411803b952a) (w 0x263c0f48011002a 0x9741d782b50266 0x263c0f4803a802b 0x5441b87e90f72)) (q (w 0x561d7825d056a 0xb04089808b13ad 0xe3403e846b009a 0x187441b87e90f72) (w 0xee1d786190c36 0x2a6c53885c10061 0x9743d187df0fce 0x17040424031875e))))) (q (q (q (q (w 0xffc01881e90022 0xebc15a83d5002a 0x3401d82dd04ba 0x2c09e814702aa) (w 0x2a42b34011816a 0x28142e081b90012 0x1ee44258187131e 0xb9c01580110fd2)) (q (w 0xebc0a8814104ba 0x554006803b002a 0xb74005813d028e 0xb7400680a5016a) (w 0x360058155028e 0x32008c4590301 0x17141a2401591c2 0x10742fd850b120a))) (q (q (w 0x17c23583b9096e 0x140b88177071a 0x1904115854f03de 0xad40fa83d5091e) (w 0x97415b80e9152a 0xb74419802b8bd2 0x11425681168063 0x17c48686390152)) (q (w 0x99410b81ef0012 0x208c09885eb1216 0x281407480310fe2 0xadc0fa82ab0196) (w 0x1ed412e82dd056a 0x5040a3813d016a 0x34005815502a2 0x67c13d4031802a)))) (q (q (q (w 0x212201fc5c50152 0x51c17b80b50062 0x1b400684e70016 0x271c493400d816a) (w 0x39a018c7f3071a 0x11c004838d0152 0xad40f480310606 0xebc54a8a05131e)) (q (w 0x1db2020c03b04ba 0x66c4c2821100ea 0x1044f78009022e 0x7a40188303008e) (w 0x2a5450287e5131e 0x97401d83af056a 0x55405a83d50f6a 0x3400a813d028e))) (q (q (w 0x1f92005c2dd0016 0x56005800d8596 0x1f8a018c1c10f75 0x142c28a840912a6) (w 0x1eec13c85fb0ebe 0x77c4af403b8536 0xc5401984c314ee 0x281416582cd016a)) (q (w 0x2c15e827d002a 0x18ea019c0cb05ba 0x238401940418c92 0x211c4f881c48067) (w 0x22021c98f140a 0x26440674053940a 0x275c2b385fb0ff2 0x10c12e898f140a)))))) (q (q (q (q (q (w 0xb7400a80330087 0x5600582cd057a 0x54019c2cd0f69 0x2a447b400b8016) (w 0x2d4036800a802b 0x15600a80088017 0x1fe202bc4431145 0x211c14f806385be)) (q (w 0x211a033c00b1006 0x2d442440698352 0x21e005880280eb 0x21ac4b5406380c6) (w 0x22e52e85f70dbe 0x1f34395841d0529 0x17c4420829b0312 0x123c2fb85fb0b9a))) (q (q (w 0x654048409f921e 0x210414d89cb0f9a 0x2942bf8882814b 0x2962f586411082) (w 0x2522059c5cd0bed 0x129c1c7836300d6 0x1e04388873907ba 0x554228808b0efa)) (q (w 0x17ec419858d12d6 0x5541b4408b8bee 0x192431d84751066 0x21c161860f013e) (w 0xb7418a80630bd6 0x2d442480670be2 0x27e20f8242810f 0x210205ec4e70f89)))) (q (q (q (w 0x2102066c58314ca 0x142c28a872b1332 0x2440ca80cd0bf6 0x1f341ea80cb08d6) (w 0x243c40184530536 0x16bc005806310a6 0x22a031c067010e 0x200c16182e105c6)) (q (w 0x2124033800b00c6 0x5841a0400b816a 0x132c2bf899880c7 0x14540c4872b1082) (w 0x19e3e685f10a16 0x21e2a7822b0b09 0x2682045c4d50b75 0x238442340cd8a66))) (q (q (w 0x30c2c485f681a7 0x34e06987f881b3 0x1ca452880b70915 0x219410d87390516) (w 0x183436e86df0dca 0x30c18e85950b12 0x2c05a815508a2 0xc742ca8950816f)) (q (w 0x30e00581550186 0x121c3938a4313a5 0x10c4090854302d6 0x1b3c42d82af055a) (w 0x240a06ec6310d86 0x214a024c46b0092 0x160c42040e188d6 0x3840488a65032a))))) (q (q (q (q (w 0x23742d48619019e 0x39624783d50196 0x17ea024c3870091 0x124231838d00ce) (w 0xc3c31e81950122 0x1260df8307061a 0x32c41480e5019e 0x654015406787aa)) (q (w 0x190416888fd0456 0x292015c5eb091e 0xf54065802b14ca 0x2102015c48f019e) (w 0x9c3958991066e 0x2c451885fb14ca 0x24409e84b3081e 0x16c430c80e110a6))) (q (q (w 0x2c24783d50196 0x9c024802a804f 0x32c0338829019e 0x9e3da85eb07aa) (w 0x20ca015c00b01b1 0x14a013c02b004e 0x139c0134049860e 0x215a013c0d3108e)) (q (w 0x76c071846f012e 0xa440182ad055e 0x188c2238091027a 0x442fb858f0b12) (w 0x21ac34681a314be 0x1b7436f86e10d9a 0xf54065823b045e 0xb544f9800b04fa)))) (q (q (q (w 0x1ed442380cf09ce 0xeea008c02701a6 0xc2c18486370a02 0x279420f848f013e) (w 0x9e30c81670c86 0x2742014c8510021 0x2ec129828b01ba 0xd5a029c60f077a)) (q (w 0x19e32188730442 0xbc19386f90ee9 0x280442089a3102e 0x24641d823b12f2) (w 0x25e48d87231361 0x13405089f30229 0x1f944478137018a 0x214c04888b908d6))) (q (q (w 0x140431b85a90b62 0x20ec12980971082 0x142c1a580670ff2 0x2794247809f1006) (w 0xf540658027083e 0x6fc05a8a710016 0x20a400886430052 0x1fe405b8832804f)) (q (w 0x20ea013c7b5004e 0x23f440b851310e6 0x143c12686c30d0e 0x14a033c0bb1082) (w 0x54406840538bba 0xc140c280d50282 0x23f441d823b064e 0x2ec1de800b005e)))))))) (q (q (q (q (q (q (q (w 0x6fc1ea8221102e 0x2c24e80531006 0x200c03388e7016a 0x127400580b500a6) (w 0xa400887f90c86 0x30c4194029804e 0x1ed401380290ff2 0x1262008c011053e)) (q (w 0x21f418e4027861e 0xa420986de8053 0xc72014c45b063a 0x26c01440539132) (w 0x46008800b028e 0x167c43c40299566 0x14642fd40678b4a 0x210403388170123))) (q (q (w 0x123c014883b0166 0x20ca033c0110b8a 0x170403388470056 0x6ac05c40118022) (w 0x20a2015c9e103aa 0x212401484e70022 0xb640044011816a 0xa60c9807d002a)) (q (w 0x25541f283291439 0x1a24345886510b6 0x55400584731256 0x1c3c4bd406788a2) (w 0x26e18382a8812f 0x1edc1b28673140a 0xb2c16682bd062a 0x27e16188030c32)))) (q (q (q (w 0x8e40a189110ee5 0x1a2c35686f30482 0x9ec0bd892f127a 0xbc0338327012a) (w 0x55400882bd0016 0x23b404f406788a2 0xb0c40182cb059a 0x205c033883a812b)) (q (w 0x544d282ff1542 0x97400882bd00fa 0x2143da87f907fe 0xb2c16688510fca) (w 0x6cc00840678022 0x2161668084813f 0x1a2c06b40a58022 0x20ec0bd80bb125e))) (q (q (w 0x26944af82ff1052 0xbc052815508a2 0x97415e801500fa 0x205c00882cb0fca) (w 0xb3442887b50ff2 0x42033c0670022 0x3c4045400d801a 0x22e03e80ed079e)) (q (w 0xaf44d789a30012 0x1f405a8a710022 0x18d43198734814b 0xbfc502808b0bfe) (w 0x108430c89a70012 0x97415e801500fa 0x4415e8015014a 0x3405a8a710c32))))) (q (q (q (q (w 0xb343da825d00ce 0x200c06580950022 0x252045c0110586 0x29600880cb10a2) (w 0x21600880850019 0x8c4427860306f1 0x273436483a30d4e 0x24c32883d1050e)) (q (w 0x1ec03980c900c2 0x80c18588df013a 0x2814135809708fa 0x27e44af808101da) (w 0x269c00483bd0176 0xf5418a80cb1052 0x1f403386190016 0x4415e800d002a))) (q (q (w 0x214228815504ba 0x1fe400882cd0f6a 0x200c04f808b014a 0x32c00880950586) (w 0x440658095053e 0xf34249840e8017 0x2e559800a80c3 0x2a0a033c4970c81)) (q (w 0x1ce15a8a9502ee 0x4415e82fd0019 0x2384546400d84ba 0x206008800b0536) (w 0x1be08a806f0221 0xaa413282cb0075 0x32c15a807302ee 0x17c415e83d5062a)))) (q (q (q (w 0x2a4004825d0016 0x32c04d80110142 0x20400585f1062a 0x1ce32486388077) (w 0xc1c168817103de 0x20401d89d50552 0x17c415e83150196 0x17da01dc0110016)) (q (w 0xee005803b0b92 0x97400882bd0051 0xa402482a88053 0x2c2f883150196) (w 0xaf401d801500fa 0x36006825d0022 0x1f82014c9470015 0x4400582cb0062))) (q (q (w 0xaf4021400b8536 0x9f407d83070022 0x3401485c50016 0x3655b80108017) (w 0xcc008400b8016 0xb0c3d3400b8016 0x18640064011859a 0x1254075400b8016)) (q (w 0x21d4023805e801b 0x2e00580748053 0x2082018c851108d 0xa9442340338016) (w 0x10e23a8a208077 0xb7c163886d1589 0xd5c298813e8093 0x16fc06683a10c5a)))))) (q (q (q (q (q (w 0x230441440758836 0x94c18e86dd10ca 0xbfa040c7f905be 0x221c2ea40858132) (w 0x21412b80a3142e 0x974169819d05fe 0x1fe44708030810b 0x24e3b1857a8117)) (q (w 0xf1c20b85c71489 0xf2c1e480f8812b 0xa7c14e842c812f 0x26e30b84448133) (w 0x18542dd854d0c81 0x171c456838d0526 0x2404ec5eb04b6 0xa3c41a409f8136))) (q (q (w 0x1b9c558880d0f3a 0x25e40c284e10e92 0x12fc3e687e51076 0x4bc24c84410b76) (w 0xc8c19d8335013e 0x42c1fb83fb085a 0x171c15e82db0202 0xa7c05682990bd6)) (q (w 0x27e12d829b053a 0x22050c6151449 0x58403780a581de 0xcd4429838d001a) (w 0x2a0405083fb0046 0x12f414e80ad0532 0x96c2f580a1013e 0x10b44e4400d8b8e)))) (q (q (q (w 0x17ac2e380a1001a 0x96c14f829d015a 0xa7c4988aba801b 0x2fc004400d801a) (w 0xc3c095823680df 0x1f9a04fc5eb00ba 0x1e7441e8803057e 0x2a640681b11032)) (q (w 0x2a4058c1590bf1 0x6ec46d829705ba 0x2d62f5825b1262 0x2d408e857f12c9) (w 0x31c0cd80ab071a 0x16c02c80090932 0xa6c09e82990bd6 0x341e483cb0b62))) (q (q (w 0x25d205ac42d06aa 0x27c00486410156 0x16c42f5830f025e 0x58204fc3c90796) (w 0x96c216809f016a 0x2ae006829b0532 0x17ac148875d0375 0x2de2cc8808816b)) (q (w 0x2dc3ea80531065 0xd5c0ac841508ea 0x1194236838d0142 0x259c05483c7088e) (w 0x8c0cd81950156 0x17ac12d85c7000a 0xa7c09e80ad0532 0xc3418382dd053a))))) (q (q (q (q (w 0x24c405840058526 0x16ec1e38355023a 0x11942368853071a 0x2a40b9819512ce) (w 0x17ac12d85c70342 0xa6c09e80ad0532 0xc1c16e829d053e 0x14e0028291061a)) (q (w 0x259c08188ad0011 0xa7c056825b0b8e 0xe9c0028293053a 0x14e186819500a6) (w 0x1c45d81f30341 0x11b41d2811501f2 0x89c1a383870712 0xa6c056800500a6))) (q (q (w 0xc3c186830704e2 0x233c28d8824800b 0x14e2fb85fb0b9e 0x200c3f3860f0c89) (w 0x62c3ce8835107a 0x173c2f940a9901a 0x2ae40287bf100e 0xd22058c88d1211)) (q (w 0x2a9c55640b78c1e 0xd0400280728173 0x16ec2a6855105a2 0xa641c6801d0c2a) (w 0x11b423284690bd6 0x2b412d84bd053e 0x106400180590b8e 0x171c05683c707f2)))) (q (q (q (w 0x1ce12d84bd0046 0x1cc31e806700c5 0x16ec2a6855105a2 0x11a42f58299078e) (w 0xc05685c7053a 0x185412d84bd003a 0x18e2368465071a 0x3e455181350c81)) (q (w 0x15342a8810d05a2 0x2b42e385bb001a 0x119423485eb04b6 0x2d414b40678c2a) (w 0x27c0868923026a 0x17ac02e830f04c6 0x11a402040738c2a 0x1402983768083))) (q (q (w 0x18f4054834100f6 0x1cc24c8041060e 0x18c30a806707ce 0x66c1c68019003a) (w 0x17ac14c80030046 0xa7c236846508d2 0x2b414d84bd053a 0x153431b400384b6)) (q (w 0xa641e585bb0c92 0x11941c6829f08d2 0x17ac2e3825b08da 0xe0018008800b) (w 0x15fc55389310bf1 0x5c40b980a91286 0x12f40028003074e 0x11b41c6829d0536))))))) (q (q (q (q (q (q (w 0x11a424c8041060e 0xa642f5829f08ca 0xf2c555400384b6 0x17ac1c680030eb6) (w 0x1194056825b08da 0x1623688528007 0x22b414b801d0941 0x4bc09a8139021a)) (q (w 0x14001830f0082 0x2b414f85eb0532 0x2e2001c25b097a 0xe3430a80a10eb6) (w 0xa7c14d8003078e 0x11942f5825b0b8e 0x30424c400388da 0x2b405f88ad013a))) (q (q (w 0x11b4232846904b6 0xe32002c0030212 0x24c42fb40198142 0xa6c31f8a9d0832) (w 0xe32011c5f10b8e 0x1438e8009114a 0x11b42fd80190046 0x171c12d85eb08ca)) (q (w 0x96c48e838c800b 0x6623684650bd6 0x1f9c42180b71079 0xa6c14f880d0f9e) (w 0x96c2e3838d0142 0x1400c88030bd6 0xb5423684650532 0x1f12002c00305b6)))) (q (q (q (w 0x17dc2e788250a36 0x9c31b40198bf6 0x1d3c2a386490c72 0x9c400c80238bd6) (w 0xe3409385f10536 0x16d42d883c707d6 0x11942368003000a 0x24c2001c29908d2)) (q (w 0x17dc029850b0ee2 0x19143cc40058bf6 0x208c41287dd0f8a 0x2ac2fb85890b9e) (w 0xa6412d8a690033 0x62013c29d0536 0x1ffa00cc29d0536 0x1063ea87d7058a))) (q (q (w 0x9c400c83a700a9 0x96c2e383cb004e 0x18f432040278532 0x17ac24c838d0a9a) (w 0x17ac12d85bb014a 0x44408b804710a6 0xe9c16d800d00de 0x6400180ad0b8e)) (q (w 0xfdc216833b066a 0x2b42e383fb053e 0xa6414e80270006 0x6611d87cc801b) (w 0x2ad43e480910f81 0x171c1fb84190536 0x341e38003015a 0xf24002838c801b))))) (q (q (q (q (w 0x256c19a8423148a 0xa7c14d80ad0b8e 0x2ad405e4005812a 0x3404a829b000a) (w 0x281401f8156800b 0xb54183861904ae 0xdc012400d84b6 0x9e04b810700b2)) (q (w 0x15fc2d584b10c81 0x940ae8036808f 0x11c29b4037821e 0x9c01b83ad071a) (w 0xa7c14d85eb12b6 0xf242d8800d053a 0x2b41fa825b007e 0x171c0cf84ed0006))) (q (q (w 0x92023c5b50686 0x8c1b9838d075a 0x961a184ed085a 0x9c31e8045006d) (w 0xfd4012895b008e 0x2401f8343033e 0x16c41e383cb0792 0x96c05685c70b6a)) (q (w 0xa7c14d80030532 0x262012c00d053a 0x22b404d80c1091a 0xd0c00488b301de) (w 0xfec1fb891d0672 0x96c05685c7004a 0x9600280030bd6 0xce41aa811d0a6d)))) (q (q (q (w 0x152c1e3844909de 0x5e40f886150eb6 0x96c2e3830d0522 0x3414f829b0bd6) (w 0x940c884cd05ea 0x225c1fd4027800a 0x142411581f0806f 0x6d41aa8179023a)) (q (w 0xfe26685eb1212 0x18ec4dc805d0931 0x14dc4ad86490c72 0xa64459874f09da) (w 0xf1c2d8829f0536 0x17ac00180370792 0x1162e380ad04b6 0x8e19c895b0045))) (q (q (w 0x114011863f0bf5 0x16c41e383c9007e 0x13340c88027006e 0x1417a800d004a) (w 0xa6412d80ad0b8e 0xa7c14d80030bd6 0x1a1c2704003824e 0x191414785910dbe)) (q (w 0x138a002c1850abe 0x6142af87751266 0x158a006c51d0476 0x157c48b402385be) (w 0x9e0df808a804b 0xde2e380a312bd 0x289a01fc51d1375 0x106c1aa40458836)))))) (q (q (q (q (q (w 0x14e1508074808f 0x15608e8a490b55 0x41202cc25f11a1 0x134c03b405d8a2e) (w 0x2243b740638b6a 0x29f431c406781b6 0x1324494406f8c2a 0x1d62f380a080e7)) (q (w 0x1de343886b0c49 0x75c08d821f00c9 0x1ac4373831b03a2 0x226297816480cb) (w 0x22e306844b0c3d 0xc82048c2611169 0x1fe2032c6e700ca 0x1e6c3e688290446))) (q (q (w 0x25e0178992812b 0xd6204cc4f306ad 0x133c420409d89e6 0x29627984d4813f) (w 0x2102054c4f310c1 0x140c42040ab89fe 0x2de2798584816b 0x210205cc5271081)) (q (w 0x17bc42040bd8a56 0x3062948840817f 0x2102061c5e11081 0x179c42040c78bda) (w 0x33e2928840819b 0x14d2068c5011081 0x134442040d589e6 0x3662bf884081af)))) (q (q (q (w 0x210206dc3531081 0x22ac42040dd836e 0x38e484884081c3 0x2102072c9b51081) (w 0x252c42040e793d6 0x3ae2798aa681d3 0x2102076c5ab1081 0x10fc42040ef82de)) (q (w 0x3e64c6884081e3 0x2102050c0a11081 0x1d442040b18162 0x1ce039884080eb) (w 0x21a02ac0551081 0xb7c433408789e6 0x19fc20840fd84a6 0xfe2080c41b01ff))) (q (q (w 0x13b2081c5bf0852 0x4162de8a09019e 0x41e4a382991015 0x41c084c2a3108d) (w 0x180c073410b9016 0xf1c06385ba821b 0x44647a8816821f 0x3da089c1f5049d)) (q (w 0x1f600381e700fa 0x2c605880a301e1 0x30c06b888700f9 0x39c00380fe81af) (w 0x229a073c5e301b6 0x11da078c5c7015e 0x1ae25384a300d6 0x16fc07480470c09))))) (q (q (q (q (w 0x46e2158832808f 0x20ca08ec4231065 0x107c419411f884a 0x48e21388328243) (w 0x20ca093c4a91065 0x11a4419412b82ba 0x4be2338832825b 0x20ca098c48f1065)) (q (w 0x12444194133891a 0x50625588328273 0x20ca0a1c4af1065 0x11844194145882e) (w 0x5460ad88328297 0x20ca0a9c4b51065 0x12ec41941578972 0x56e24e849882b3))) (q (q (w 0x5820aec49d08e1 0xb2c1474161893a 0x16165800482c7 0x39a04bc517012d) (w 0x1ec0a940bd817a 0x2824475407b82ae 0x7ac12440e78172 0x4a407a815f00be)) (q (w 0x97c05380ad04e6 0xfdc03d8445000e 0xf240a58157085e 0x2c3cd40078c2e) (w 0xcc437686fe80f7 0x96c05f85ba81eb 0x8d411e894c817f 0x25c02e86770306)))) (q (q (q (w 0x24d202ec1ad005e 0x36c21c4097859a 0xe2c2b440c7818e 0x2dc31b4153870e) (w 0x55e098840a816f 0x102a0afc3110c71 0x25820b2c1310242 0x3fa0b3c2df04a6)) (q (w 0x204a07fc5b904c2 0xcc3cd416984c2 0xf1c2f481568067 0x13c04c4157828a) (w 0x5b6007884882d7 0x3e20b7c0d10c6d 0xf1c0b240f98236 0x10a445780888237))) (q (q (w 0x4bc1c640898b82 0x182c30686fe82e7 0x18e409d815a82eb 0x169c50641798c6e) (w 0xf1c0a283f68303 0x4d609a815a830f 0x171c19d80af07f1 0x63e0a288808317)) (q (w 0x65622b814f1135 0x13e42b882f90ac9 0x176c432874b09f6 0x59c02487ac8343) (w 0x1e5a0d1c7f902aa 0x68e0d187930092 0x260c401880b0586 0x29406380c9026e))))))))) (q (q (q (q (q (q (q (q (w 0x10ec21e85bb0122 0x29fc1d1815d0716 0x170400483cb07f2 0x1e7c37d80a08123) (w 0x20b2052c7950f2e 0x1d604f8075017a 0x219403a891b0061 0xb7c0b3831d0dba)) (q (w 0x2943fc815504a6 0x3c1fc8a7f009e 0x202c027c2c30be2 0x1214004899f1006) (w 0x17f4300809108ca 0xa7c138827504de 0x66c0c6819d054e 0xa8c2e084470326))) (q (q (w 0x79c079807c80eb 0x257c0788619142e 0x21ba048c25d05a6 0x1fe4161860f05be) (w 0xa9c3cd844702aa 0x1e1c04888030006 0x1fe2001c5c100ea 0x1ed414f809f8092)) (q (w 0x170404888030006 0x84a001c78700ea 0x3cc0ae83a90756 0x3c401b800903ce) (w 0x17c40b6407585a6 0x2960748aa08123 0x211a001c0030fc9 0x3c40540bd8f0e)))) (q (q (q (w 0x2c2064c849018f 0x36c41240b18852 0x1f9206dc51b0a3e 0x2e419e40f3833a) (w 0x171c087416d833e 0x240409a8640821f 0x21e15b82b5010e 0x9a09ac20b0fc9)) (q (w 0x17ac42440278536 0x64e10687e4831b 0x41e410800b020d 0x41c3cd88e1157d) (w 0x32615180c8820f 0xa8c405800b0df9 0x67608388471042 0x1f920cdc19b0fc9))) (q (q (w 0x1343f241a5842a 0x69e10987e4809b 0x1420d4c1f503d9 0x12c3f2405183ea) (w 0x6ae0fa856c8097 0x1f920d7c1f503dd 0x120c3f241b18eb2 0x6d654387e48367)) (q (w 0x1f920dbc1f50495 0x159c3f241b9874e 0x5600a87e48377 0x1f92042c0850fc9) (w 0x267c3f240298052 0x16602c87e4837f 0x10201bc0370fc9 0x7d4431404183ea))))) (q (q (q (q (w 0x1f603e87e48387 0x1f9206bc0d70fc9 0x1d43f240f181e2 0x2b408f83f680eb) (w 0x9ea0e2c5c1025a 0x16e41e583f51366 0x71409680ad0372 0x71608f85c10e02)) (q (w 0x3fa0e3c0351365 0xa7c07081bb0132 0x17c406441c9854e 0x8a411281348193) (w 0x72e1ea819c826b 0x3fe2d9816f01fd 0x10342d8808d14a9 0x24b40e4809902ca))) (q (q (w 0xa9c14f89730bbe 0x23609080c90262 0x35a090c19b0909 0x6c41c640d78c32) (w 0x31411482250146 0x28445c81370622 0x4c41e389410b52 0x4c406880ab01fe)) (q (w 0xa8c2ef88290236 0x170431682a7053e 0x72c410811f0c52 0x2172055c0c912e6) (w 0x31607880d7142e 0x3a407080ab04ba 0x72c410811f0b82 0x40a055c0c912e6)))) (q (q (q (w 0xdbc0ac88b900ce 0x46c09883c706e2 0x47c31685df1052 0xa7c06a862912e6) (w 0x170408f862d054a 0x252033c62912e6 0x2ac033892d011a 0xa9c152829f0bbe)) (q (w 0x25cc0e58821023e 0x1504049408d8192 0x6f413382410472 0x18a43da883b01be) (w 0x24c49680948127 0x1a9415682af0f36 0x8c36186c70d9e 0xc42ef825305be))) (q (q (w 0xb0c30783ff0be2 0xd424288c68047 0x1fe2049c2750336 0x71404680238046) (w 0xa940e58821023e 0xa9c14f80c912e6 0x51c36040ab8f0e 0x1ed401780bb1182)) (q (w 0x94c16f88170f36 0xa7c05580e90ff2 0x25cc0e58821038a 0x32415387870062) (w 0x312055c08d0be2 0x47c4b985c101d2 0x177c30c808504ba 0x4cc00340c58192)))))) (q (q (q (q (q (w 0x236447d824c800f 0x1fe43cd883b0176 0xc8c0bd81b305ba 0x241fc827b025e) (w 0x1f450b8485085e 0x3c430c8085018a 0x234055880304ba 0x18b4285829f0bbe)) (q (w 0x17c415380310c52 0x72c410811f000e 0x2362e080c912e6 0x24b404c81570129) (w 0x2ae2ef8973023e 0xa7c055802300cd 0x1a14401880b023e 0xa9c151808d0e02))) (q (q (w 0x3244b9819d054a 0x61c05081728047 0x2ec4b44067878e 0x51c01780671052) (w 0x94c16f879b102e 0x8c07489f30ff2 0x9cc003880b0062 0x67408f829f04da)) (q (w 0x2343428803054e 0x3242ef89730546 0x57a003c5c10be2 0x4fc07f80d1092e) (w 0x18b40748a71062a 0x3842f8800f0b82 0x285c3e540238b66 0x1704214842f090a)))) (q (q (q (w 0x66c4f9827a80cf 0x17042dc8485142e 0x9ec2db810c811b 0xd54057819b13e6) (w 0x19c2e0842f0836 0x55416180808157 0x6d43da4081800e 0x200c30c8085044e)) (q (w 0x2405183fb0102 0x234217841b0156 0x29c403385c10076 0x20637e85f1001e) (w 0x35a055c2c302cd 0x1ed2062c25f0d0a 0x1a040c0810372 0x1fe204fc081013e))) (q (q (w 0x1ce404b88770086 0x53c3a487470dce 0x10c26f883a8087 0x5ec1918aa10f36) (w 0xfec25f80310c02 0x16ec033842f006e 0xa9c2428009142e 0x3c430c8085018a)) (q (w 0x20404f880304ba 0x3c53880070b82 0x2ec4f640378be2 0xc942ab882900d6) (w 0x137c26e841b0472 0x5ec04984bf128a 0x31403a84850b76 0x10c12e80f10c32))))) (q (q (q (q (w 0x205c024802f1006 0x3ec166883b0ff2 0x5542e080e9088e 0xa9c3cd8031014a) (w 0xc2f8800f14e2 0x4d2021c007006e 0x8c00480930096 0xd54130825d0836)) (q (w 0xe3402a80ed0142 0x6e4232846d011a 0xa9407487b513e6 0x3c53882a70b82) (w 0x1c01b80030be2 0xfbc07040238086 0xc01180f3020a 0x8e14f8007006e))) (q (q (w 0xde2da85c10699 0x4640180110345 0x54c0c98071034d 0x4404380f711be) (w 0x2b4051829f04e6 0x5dc2668035014e 0x1c0018037142e 0x17c40078a710046)) (q (w 0x223c04d40438b5e 0x264031849300c2 0x12e20d85b50202 0x29c50b8043053e) (w 0x170400180370146 0x17c40078a71000e 0x15c05b40378046 0x4404382bb0612)))) (q (q (q (w 0x2b40518023000e 0xa9c14f817709a6 0x3c5388a1704e6 0x10e01b85af0be2) (w 0xb0c0d681a1041d 0x55440187f905be 0x3ac3cd80750696 0xc4021804b0202)) (q (w 0xd4266829f054a 0x170405180ad142e 0x16d42d78023000e 0x3c5388037054e) (w 0x6fc40140438be2 0x106c223815d009e 0x18dc09d815b14c2 0xe2c03780090a9a))) (q (q (w 0x9ec054819b0712 0x6ec1528059053e 0x16bc01180070b82 0x29c401b82a70b6a) (w 0x12e02185f1001e 0x3540ae836f0871 0x168c30283a309ca 0x17040298a610836)) (q (w 0x68a027ca71054e 0xaf4029c803054e 0x12c380804f0d0a 0x17c400780370086) (w 0xde14f8023000e 0x6e400a84850a89 0xdc00385c102ba 0x562f8800f14e2))))))) (q (q (q (q (q (q (w 0x52021c617110d 0x1c1d4815d0e02 0x3c53880370086 0x151c0bc40158be2) (w 0x1c742dd838d078e 0x1c0414f80108097 0x541d280450d0a 0xdc02182a70096)) (q (w 0x17c40078a710b82 0x48413d404f800e 0x2b4008405580b2 0x285c03e8057853e) (w 0xe9402285b100aa 0x10c153804b002a 0x3c53885c1006e 0x13e02780070be2))) (q (q (w 0x16ec396861900ad 0x12c1d28045009e 0x10c00385c1002a 0x3c53882a7006e) (w 0x8cc07e40158be2 0x1e6c0d281550ff2 0x40404c89250756 0x200c01180070022)) (q (w 0xd414f80ad0c32 0x2bc004803110a6 0x28c0078a71054e 0x1e401440318be2) (w 0x454094816100b6 0x14c236804d022e 0xe342ac841b0586 0xc540038031053e)))) (q (q (q (w 0x185400a82a70086 0x17042dd86191006 0x17c40078a71006e 0x5741d183f8802b) (w 0x14a014ca610836 0xaf42dd8619053e 0x10c00a87010052 0x17c40078a71006e)) (q (w 0x5413985c1000e 0x3c403e8484802b 0x152014c5b10d0a 0x44018c701015a) (w 0x541e38029053e 0x10c00385c1054e 0x17c40078a71006e 0x460088006802b))) (q (q (w 0x16ec515861502d5 0xf1c530841b008a 0xa42dd40358086 0xd400840298c32) (w 0x1c00a80030046 0x29c401b80430052 0xa7c2e085f1001e 0x2b4018834c8023)) (q (w 0x1c00180110b82 0x602008c2a7002a 0x2bc00380030c02 0x4412f82610012) (w 0x10a401d80948007 0xa9c12d80230836 0x352003c0110be2 0xfe40c582a50686))))) (q (q (q (q (w 0x170400180070c0a 0x16e400480af0046 0x9842f8800f14e2 0x202c048801104be) (w 0x1541fd40038546 0xc0ce40078e3e 0x4601387cc8007 0x6142af82cf00ed)) (q (w 0x8e17488a0802b 0x1ed2014c25f10f5 0x10642864031825a 0x2b43da4035878e) (w 0x241e3818a806f 0x205a01dc7f10fda 0x64445f40438a2e 0x1243fd4045899a))) (q (q (w 0x12e08b87b48093 0x171c1fb818100a9 0x13e0988848809b 0x211a029ca170e59) (w 0x9c0c440558006 0x11e461804680af 0x36a02cca0902d9 0x1714014405b8a2a)) (q (w 0x14e2e380528053 0x42030c0270129 0x171c00340638a36 0x19e1668194800f) (w 0xaa202ec51700b9 0x17a4424406b8006 0x1c630a884880df 0x212203ac6171091)))) (q (q (q (w 0xc344244077819a 0x1f6184884880f3 0x2122040c5811091 0x4e4424408581b2) (w 0x23631d8848810f 0x1ed2048c6371091 0x5443da40938256 0x25e08a87b4812b)) (q (w 0x532028c0fb00a1 0x2fa016c02d047a 0xe3204dc5c51412 0x63a038c07500e2) (w 0x12a027c04f00de 0xc40264075844e 0x20ea04fc03713e6 0x28630780110c8a))) (q (q (w 0x169c0108803023e 0x2454c825d0b72 0x2c4108a1704c2 0x21fc42340a384be) (w 0x28c02b80a58ff2 0x2450b8a9904b6 0x2c410825f04c2 0x169c01389d480af)) (q (w 0x285c38f89b30196 0x97c18a800b1042 0x28e02b800304c2 0x12405581451055) (w 0x4455085fb0ff6 0x96c05189f3028e 0xcec2dc85a70042 0x285c38f80091532)))))) (q (q (q (q (q (w 0x98412f800b1042 0x97440180570006 0x41420d80608043 0xfe40cf825b0112) (w 0x32c13080090686 0x16e42d3825f142e 0x284423800b1042 0x2332024c25d1006)) (q (w 0x16b40d481af0452 0x15e12f825d0b66 0x6c03f8027036d 0x49c02f83f9003e) (w 0x169c0a08143010e 0x9840048a170b72 0x12418a800b1042 0x6e12f8021001e))) (q (q (w 0x7e0a388690021 0x62c13784eb01a9 0x1fec08f862d054a 0xb7442c8051003e) (w 0x214040801b011a 0x9442db80570aa6 0x16e42d985ad0b4e 0xc4020825b142e)) (q (w 0x984004814b071a 0x2c410812f0196 0x840078049062a 0x211a00dc25d04be) (w 0x106007801f82fe 0xd0c048812707f1 0x10400d81130a8e 0x1240a5812f071a)))) (q (q (q (w 0x16e42d985ad0b4e 0x240058821142e 0x3c010825f04c2 0x106401d401b80aa) (w 0x1fd42fd85190fda 0x17dc2e785d11302 0x17c412d80a48043 0xd0c276850b0036)) (q (w 0x16dc2d3800b1042 0x97c1308009033e 0x97c12d801b0042 0x6e005882104c2) (w 0x172c027805b0bf5 0x1c08e80748043 0xee01b809f0062 0x41a020c2a7108d))) (q (q (w 0x27a024c04107aa 0x12602488210246 0x1943a487830049 0x9616581850476) (w 0x42028c1070081 0x202c0248063004a 0x96065883b0082 0x23c03c80dd052d)) (q (w 0x71c02f80971162 0x63404a8093044e 0xec00389d5023a 0xdc2e3804d00d6) (w 0x17c43cd801b13e6 0x202c03d88210062 0x1e41d802500aa 0x200c15a82dd045d))))) (q (q (q (q (w 0x181c30781710dbe 0x8043a080090d76 0x9ec01c81c3003a 0x157c11d81850096) (w 0x7600d82cb1076 0x157c11d891900d1 0x1aec30882b48073 0xc8402f86df00fa)) (q (w 0x7409e80950126 0xe440182f700da 0x20ec2af823b030a 0x171c01b80310596) (w 0x72c410879b0036 0x704012880b000e 0x1e6a003c0111076 0x202c410800b00a2))) (q (q (w 0x2afc28d887e8037 0x8a00ec83b0082 0x4942278319043a 0x54370803d03f6) (w 0x1abc19286bb0d0e 0xbc55e800d0d5a 0x181407c850b102e 0x244c0a382cd023e)) (q (w 0x211c2af823b030a 0x8ec2af891300ee 0x1e6c2e38055030a 0x202c00e883b0036) (w 0x1e00f8069000e 0x3628d85f10149 0x17cc2e780211051 0x4400d883b000e)))) (q (q (q (w 0x211c1518007804e 0x36006883a802b 0x4400a80070532 0x97417b82b4800f) (w 0x4c07a401580da 0x1a1c100803f09c2 0x164410486df0d76 0x297c310808b147e)) (q (w 0xb2c2af81850476 0xb740ec80148037 0x1b9c35f822f03f6 0xa9c3fd801b0f06) (w 0x19c165818507aa 0x1fe200ac23b0abe 0x157c00a88031232 0x20ec00680550476))) (q (q (w 0x1e6c405819d000e 0x36008879b053a 0xfc37680130661 0x1aec34381750402) (w 0x164444d86df08aa 0x157c1658163000a 0x154322823b030a 0x1c0aa800b1076)) (q (w 0x34405883b0382 0x1608480270f9a 0x1e41d81c10021 0x3c05e4005800a) (w 0x2002c007000a 0xc5408540018106 0xcfc04281aa800f 0x65c03984ed016a)))))))) (q (q (q (q (q (w 0x1dc50485c30182 0x1c4087400b800a 0x13b40718355067e 0x170c06081970016) (w 0x66444880051412 0x2e0028a090182 0x12006c907018d 0x14bc002400f8b86)) (q (w 0x561a180048027 0x1200dc33f0009 0x67c002401d8322 0x862768004803f) (w 0x12011c2070009 0x4140024017802e 0x9e0678004804b 0x12018c0e50009))) (q (q (w 0x2e4002403981c6 0xf650480048077 0x1201fc0e70009 0x16400240418112) (w 0x12e07980048093 0x12026c0b10009 0xd400240298052 0x1160228004806b)) (q (w 0x82002c09b0009 0x560078015003e 0x1402985490355 0x114024804b090a) (w 0x3c01f80390076 0x140888010800b 0x22002c0d3108e 0xd541e381690052)))) (q (q (q (w 0x6ac2a38071016a 0x3c01280310036 0x31c026803d002a 0x9c15180030be2) (w 0x1564038401b8186 0x11c1aa860102d2 0x740778a170012 0x31c005804d0036)) (q (w 0xc2f8800f0546 0x30c013803d002a 0xe0ce8005053e 0xd403784191241) (w 0xa002c3c70046 0x1c00640098166 0x2e0048054800f 0x1a02006c009108d))) (q (q (w 0x17408c802b0106 0x1abc39c802d0292 0x1b940be81830d1a 0x58c4ae89450dc2) (w 0x8ec164815508ae 0xc017810b0016 0x25744f08000801f 0xb2c40b802f14de)) (q (w 0x1abc39281550d1a 0x2c08581630dc2 0x10c005801907aa 0x10408582a50022) (w 0x6001800d006e 0x1c00b80050139 0x440b186e502aa 0x2c085800d054a))))) (q (q (w 0x3c40b40058006 0x4400080050086 0x11450b40018006 0x1e6a002c0410026) (w 0x608580330002 0xa7c04c804f00c1 0x4003800d000a 0xa9c08580330006)) (w 0x9108e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h56 h58 h64 h90 h92 h120 h126 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2472650 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4057,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1102,(R Z2191 u44 44),(R u92 Z3097 92)⟩,⟨Z387,Z1355,Z2394,Z3424⟩,⟨Z681,Z1583,Z2626,Z3666⟩,⟨Z871,(R u37 Z1876 37),Z2847,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4136 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1149 7),Z2257,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R u90 Z472 90),(R u92 Z1429 92),(R (R Z2456 u44 44) u64 64),Z3477⟩,⟨(R u7 Z720 7),(R (R Z1632 u28 28) u64 64),(R Z2668 u56 56),Z3724⟩,⟨Z913,(R u101 Z1934 101),(R u121 Z2931 121),Z3960⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4158 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1199,(R u101 Z2316 101),Z3263⟩,⟨Z535,Z1503,(R u57 Z2490 57),Z3572⟩,⟨Z764,Z1756,(R u37 Z2716 37),Z3776⟩,⟨Z971,(R u57 Z2074 57),(R u121 (R u90 Z2976 90) 121),Z3987⟩⟩,⟨⟨Z334,(R u121 (R u90 Z1271 90) 121),Z2356,Z3337⟩,⟨(R Z620 u5 5),Z1555,(R Z2566 u58 58),Z3616⟩,⟨Z809,Z1824,(R u62 Z2773 62),Z3823⟩,⟨(R Z1047 u5 5),(R (R Z2141 u44 44) u58 58),(R u121 Z3027 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4074,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1121,Z2211,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z415 65),(R Z1363 u28 28),(R Z2407 u39 39),Z3432⟩,⟨Z688,Z1594,Z2646,Z3690⟩,⟨Z891,(R u101 Z1892 101),(R u57 Z2919 57),Z3882⟩⟩,⟨⟨⟨Z155,(R (R Z4143 u56 56) u120 120),Z155,Z155⟩,(R u71 Z1169 71),Z2263,Z3211⟩,⟨(R u90 Z483 90),(R u92 Z1445 92),Z2462,Z3501⟩,⟨(R u71 Z733 71),Z1727,Z2677,Z3754⟩,⟨Z922,(R u101 Z1939 101),(R u121 Z2935 121),Z3968⟩⟩,⟨⟨⟨Z288,(R (R Z4164 u56 56) u120 120),Z288,Z288⟩,Z1222,Z2330,(R (R Z3316 u120 120) u126 126)⟩,⟨(R Z544 u67 67),Z1514,(R u121 Z2516 121),Z3578⟩,⟨Z771,(R Z1763 u97 97),(R u101 Z2734 101),Z3783⟩,⟨Z982,(R u121 Z2096 121),Z2999,Z3993⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1279 121),Z2368,Z3373⟩,⟨Z628,Z1559,Z2589,Z3620⟩,⟨(R u1 Z827 1),(R Z1842 u44 44),(R (R Z2800 u120 120) u126 126),Z3833⟩,⟨Z1058,Z2145,(R u121 Z3037 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4107,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1126,Z2220,(R u57 Z3116 57)⟩,⟨(R u65 Z431 65),(R u92 Z1372 92),Z2418,Z3437⟩,⟨Z701,Z1600,Z2651,Z3710⟩,⟨(R u90 Z899 90),(R u37 Z1907 37),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4148,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u71 Z1175 71),(R u37 Z2291 37),(R Z3234 u64 64)⟩,⟨Z493,Z1473,Z2467,Z3515⟩,⟨(R u71 Z742 71),(R Z1734 u33 33),Z2688,Z3758⟩,⟨(R Z943 u3 3),Z2026,(R u121 Z2940 121),Z3974⟩⟩,⟨⟨(R Z297 u69 69),Z1235,(R u62 Z2341 62),Z3322⟩,⟨Z557,Z1528,(R u121 Z2529 121),Z3608⟩,⟨Z775,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2745 101),Z3791⟩,⟨(R Z992 u28 28),(R u121 Z2109 121),(R u57 Z3003 57),Z3998⟩⟩,⟨⟨(R u71 Z363 71),(R u92 (R u90 Z1325 90) 92),(R Z2379 u126 126),Z3385⟩,⟨Z635,Z1564,Z2593,Z3651⟩,⟨(R u65 Z843 65),Z1850,Z2806,Z3861⟩,⟨(R Z1073 u69 69),Z2161,Z3052,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1137 7),Z2251,(R u121 Z3144 121)⟩,⟨Z451,(R u92 (R u90 Z1421 90) 92),(R Z2430 u103 103),Z3449⟩,⟨(R u7 Z710 7),(R Z1627 u28 28),Z2661,Z3718⟩,⟨Z906,(R u37 Z1911 37),(R u57 Z2927 57),Z3952⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,Z1187,(R u101 Z2307 101),Z3259⟩,⟨Z500,Z1497,Z2484,Z3527⟩,⟨(R u71 Z749 71),Z1752,(R u37 Z2703 37),Z3762⟩,⟨(R Z964 u67 67),Z2052,(R u121 Z2944 121),Z3979⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1254 57),(R u62 Z2346 62),Z3327⟩,⟨(R (R Z572 u28 28) u44 44),(R u90 Z1538 90),Z2560,Z3612⟩,⟨Z780,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2760,Z3801⟩,⟨Z1023,Z2126,(R u57 Z3013 57),Z4005⟩⟩,⟨⟨(R u71 Z368 71),(R u92 (R u90 Z1330 90) 92),Z2385,Z3395⟩,⟨(R Z651 u69 69),Z1572,Z2618,Z3660⟩,⟨Z859,Z1867,(R (R Z2829 u39 39) u56 56),Z3874⟩,⟨Z1097,Z2167,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),(R (R Z4046 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4061 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1108,(R Z2193 u44 44),(R u92 Z3098 92)⟩,⟨(R u1 Z389 1),Z1358,Z2401,Z3425⟩,⟨Z682,Z1590,Z2641,Z3668⟩,⟨Z876,(R u37 Z1885 37),Z2850,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),Z2260,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u90 Z476 90),(R u92 (R u90 Z1433 90) 92),(R (R Z2458 u44 44) u64 64),Z3481⟩,⟨(R u7 Z722 7),Z1712,(R Z2669 u56 56),Z3739⟩,⟨Z917,(R u101 Z1936 101),(R u121 Z2932 121),Z3961⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4159,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1209,(R u101 Z2317 101),Z3296⟩,⟨Z538,(R u62 Z1504 62),(R u57 Z2493 57),Z3574⟩,⟨Z765,Z1758,(R u37 Z2719 37),Z3778⟩,⟨Z973,(R u57 Z2076 57),(R u121 Z2980 121),Z3990⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1274 121),Z2359,Z3339⟩,⟨(R Z621 u5 5),Z1556,(R Z2567 u58 58),Z3617⟩,⟨Z811,Z1830,(R Z2776 u56 56),Z3824⟩,⟨(R Z1049 u5 5),(R Z2142 u58 58),(R u121 Z3028 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4075 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1123,Z2217,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u65 Z418 65),(R Z1364 u28 28),(R Z2408 u39 39),Z3433⟩,⟨Z694,Z1595,Z2647,Z3692⟩,⟨(R u90 Z892 90),(R u101 Z1901 101),(R u57 Z2920 57),Z3883⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,(R u71 Z1171 71),Z2266,Z3230⟩,⟨Z484,Z1447,Z2463,Z3508⟩,⟨(R u71 Z736 71),Z1728,Z2681,Z3755⟩,⟨Z924,(R u101 Z1940 101),(R u121 Z2937 121),Z3971⟩⟩,⟨⟨⟨Z290,Z4166,Z290,Z290⟩,(R Z1230 u120 120),(R u62 Z2332 62),Z3318⟩,⟨Z546,(R u62 Z1515 62),(R u121 Z2519 121),Z3579⟩,⟨Z772,Z1765,(R u101 Z2736 101),Z3784⟩,⟨Z986,(R u121 Z2100 121),(R u57 Z3000 57),Z3994⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1280 121),Z2370,Z3380⟩,⟨Z629,Z1560,Z2590,Z3632⟩,⟨(R u1 Z830 1),(R Z1843 u44 44),(R (R Z2801 u120 120) u126 126),Z3837⟩,⟨Z1060,Z2148,(R u121 Z3038 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1127,Z2221,(R u57 Z3118 57)⟩,⟨Z436,(R u92 Z1373 92),Z2420,Z3439⟩,⟨Z702,Z1604,Z2655,Z3713⟩,⟨(R u90 Z901 90),(R u37 Z1908 37),(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨Z179,(R (R Z4149 u56 56) u120 120),Z179,Z179⟩,Z1182,(R u37 Z2294 37),Z3246⟩,⟨Z496,Z1494,Z2480,Z3519⟩,⟨(R u71 Z745 71),(R Z1735 u33 33),Z2693,Z3759⟩,⟨Z947,Z2029,(R u121 Z2941 121),Z3975⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1248 57),Z2342,Z3323⟩,⟨(R (R Z569 u28 28) u44 44),(R u90 Z1531 90),(R u121 Z2532 121),Z3609⟩,⟨Z776,Z1799,Z2748,Z3792⟩,⟨(R Z994 u28 28),(R Z2112 u97 97),(R u57 Z3010 57),Z4000⟩⟩,⟨⟨(R u71 Z365 71),(R u92 (R u90 Z1326 90) 92),(R Z2380 u126 126),Z3386⟩,⟨Z644,Z1565,Z2594,Z3653⟩,⟨(R u65 Z847 65),Z1864,Z2817,Z3866⟩,⟨(R Z1075 u69 69),Z2164,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1139 7),Z2252,(R u121 Z3149 121)⟩,⟨Z453,(R u92 (R u90 Z1422 90) 92),(R Z2432 u103 103),Z3452⟩,⟨(R u7 Z713 7),(R (R Z1628 u28 28) u64 64),Z2662,Z3719⟩,⟨(R u90 Z907 90),(R u37 Z1912 37),(R u57 Z2928 57),(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨⟨Z259,(R (R Z4154 u56 56) u120 120),Z259,Z259⟩,Z1193,(R u101 Z2310 101),Z3260⟩,⟨Z503,Z1498,Z2486,Z3528⟩,⟨(R u71 Z751 71),Z1753,(R u37 Z2706 37),Z3763⟩,⟨(R Z966 u67 67),Z2055,(R u121 Z2945 121),Z3980⟩⟩,⟨⟨(R u71 Z321 71),(R u121 (R u90 Z1265 90) 121),(R u62 Z2348 62),Z3328⟩,⟨Z573,(R u90 Z1543 90),(R Z2562 u58 58),Z3613⟩,⟨Z788,Z1818,(R u62 Z2762 62),Z3806⟩,⟨Z1028,Z2135,(R u57 Z3014 57),Z4008⟩⟩,⟨⟨(R u71 Z369 71),(R u90 Z1339 90),Z2388,Z3397⟩,⟨Z652,Z1579,Z2619,Z3661⟩,⟨Z864,Z1868,(R (R Z2830 u39 39) u56 56),Z3875⟩,⟨Z1098,Z2168,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1109,(R Z2194 u44 44),Z3099⟩,⟨(R u1 Z398 1),Z1360,(R Z2404 u39 39),Z3427⟩,⟨Z685,Z1591,Z2642,Z3670⟩,⟨Z877,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2855 u103 103) u120 120),Z3880⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,(R u71 Z1163 71),Z2261,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u90 Z478 90),(R u92 (R u90 Z1435 90) 92),(R (R Z2460 u44 44) u64 64),Z3485⟩,⟨(R u7 Z723 7),Z1724,Z2675,Z3746⟩,⟨Z919,(R u101 Z1937 101),(R u121 Z2933 121),Z3963⟩⟩,⟨⟨⟨Z284,Z4161,Z284,Z284⟩,Z1210,Z2325,(R (R Z3312 u120 120) u126 126)⟩,⟨(R Z540 u67 67),(R u62 Z1509 62),(R u57 Z2497 57),Z3575⟩,⟨Z768,(R Z1760 u97 97),Z2722,Z3780⟩,⟨Z976,(R u57 Z2080 57),(R u121 (R u90 Z2981 90) 121),Z3991⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1276 121),Z2362,Z3351⟩,⟨(R Z625 u5 5),Z1557,Z2570,Z3618⟩,⟨(R u1 Z814 1),Z1831,Z2786,Z3825⟩,⟨Z1051,(R (R Z2143 u44 44) u58 58),(R u121 Z3029 121),(R (R Z4013 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4076,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1124,Z2218,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z422 65),(R Z1365 u28 28),Z2411,Z3434⟩,⟨Z699,Z1597,Z2649,Z3696⟩,⟨(R u90 Z895 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2921 57),Z3884⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,(R u71 Z1172 71),Z2274,(R Z3232 u64 64)⟩,⟨(R u90 Z485 90),Z1469,Z2464,Z3509⟩,⟨(R u71 Z739 71),Z1730,Z2682,Z3756⟩,⟨Z926,(R u101 Z1941 101),(R u121 Z2938 121),Z3972⟩⟩,⟨⟨Z293,(R Z1233 u120 120),(R u62 Z2335 62),Z3319⟩,⟨Z547,(R u62 Z1516 62),(R u121 Z2523 121),Z3589⟩,⟨Z773,Z1773,(R u101 Z2738 101),Z3787⟩,⟨Z989,(R u121 Z2102 121),(R u57 Z3001 57),(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨Z360,(R u92 (R u90 Z1315 90) 92),Z2373,Z3382⟩,⟨Z631,Z1562,Z2591,Z3635⟩,⟨Z833,Z1846,(R (R Z2803 u120 120) u126 126),Z3841⟩,⟨(R Z1070 u69 69),Z2152,(R u121 Z3039 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4109,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,Z2222,(R u121 Z3142 121)⟩,⟨Z440,(R u92 Z1375 92),Z2424,Z3443⟩,⟨Z703,Z1606,Z2656,Z3715⟩,⟨(R u90 Z904 90),(R u37 Z1909 37),(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4150,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1183,Z2299,Z3247⟩,⟨Z497,Z1495,Z2482,Z3524⟩,⟨(R u71 Z746 71),Z1749,(R Z2696 u120 120),Z3760⟩,⟨Z958,(R (R Z2032 u39 39) u56 56),(R u121 Z2942 121),(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1250 57),(R u62 Z2343 62),Z3324⟩,⟨(R (R Z570 u28 28) u44 44),(R u90 Z1532 90),(R Z2537 u97 97),Z3610⟩,⟨Z777,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2753,Z3794⟩,⟨(R Z995 u28 28),Z2117,(R u57 Z3011 57),Z4001⟩⟩,⟨⟨(R u71 Z366 71),(R u92 (R u90 Z1328 90) 92),Z2382,Z3388⟩,⟨(R Z646 u69 69),Z1566,Z2615,Z3654⟩,⟨(R u65 Z849 65),Z1865,Z2821,Z3868⟩,⟨Z1076,Z2165,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1143 7),Z2254,(R u121 Z3150 121)⟩,⟨Z455,(R u92 (R u90 Z1423 90) 92),Z2435,Z3458⟩,⟨(R u7 Z716 7),(R (R Z1629 u28 28) u64 64),Z2663,Z3721⟩,⟨(R u90 Z908 90),(R u37 Z1913 37),(R (R u57 Z2929 57) u58 58),Z3957⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,Z1194,(R u101 Z2311 101),Z3261⟩,⟨(R Z519 u3 3),Z1500,Z2487,Z3531⟩,⟨Z758,Z1754,(R u37 Z2710 37),Z3764⟩,⟨(R Z968 u67 67),(R u57 Z2067 57),(R u121 Z2974 121),Z3982⟩⟩,⟨⟨(R u71 Z330 71),(R u121 (R u90 Z1268 90) 121),(R u62 Z2349 62),Z3331⟩,⟨Z599,Z1553,(R Z2563 u58 58),Z3614⟩,⟨Z799,Z1819,(R u62 Z2770 62),Z3816⟩,⟨Z1032,(R (R Z2138 u44 44) u58 58),(R u57 Z3015 57),Z4009⟩⟩,⟨⟨(R u71 Z370 71),Z1341,Z2389,Z3401⟩,⟨Z675,Z1581,Z2620,Z3663⟩,⟨Z865,Z1870,(R (R Z2831 u39 39) u56 56),Z3876⟩,⟨Z1100,Z2169,(R u92 Z3085 92),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1112,(R Z2195 u44 44),Z3105⟩,⟨Z410,(R Z1362 u28 28),(R Z2406 u39 39),Z3428⟩,⟨Z686,Z1592,Z2644,Z3689⟩,⟨Z880,(R u101 Z1891 101),(R (R Z2856 u103 103) u120 120),Z3881⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u71 Z1167 71),Z2262,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u90 Z482 90),(R u92 (R u90 Z1436 90) 92),(R (R Z2461 u44 44) u64 64),Z3486⟩,⟨(R u7 Z725 7),Z1726,Z2676,Z3752⟩,⟨Z921,(R u101 Z1938 101),(R u121 Z2934 121),Z3964⟩⟩,⟨⟨⟨Z287,(R (R Z4162 u56 56) u120 120),Z287,Z287⟩,Z1220,Z2329,(R (R Z3314 u120 120) u126 126)⟩,⟨(R Z541 u67 67),(R u62 Z1510 62),(R u57 Z2506 57),Z3577⟩,⟨Z770,(R Z1761 u97 97),(R u101 Z2729 101),Z3782⟩,⟨Z980,(R u121 Z2093 121),(R u121 (R u90 Z2982 90) 121),Z3992⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1277 121),Z2366,Z3372⟩,⟨Z626,Z1558,Z2588,Z3619⟩,⟨(R u1 Z821 1),(R Z1839 u44 44),Z2798,Z3830⟩,⟨Z1054,Z2144,(R u121 Z3036 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4106,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1125,Z2219,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z424 65),(R Z1366 u28 28),Z2414,Z3436⟩,⟨Z700,Z1598,Z2650,Z3708⟩,⟨Z897,(R u37 Z1906 37),(R u57 Z2922 57),Z3885⟩⟩,⟨⟨⟨Z161,Z4147,Z161,Z161⟩,(R u71 Z1174 71),(R u37 Z2278 37),(R Z3233 u64 64)⟩,⟨(R u90 Z486 90),Z1470,Z2465,Z3510⟩,⟨(R u71 Z740 71),Z1732,Z2687,Z3757⟩,⟨Z932,Z2022,(R u121 Z2939 121),Z3973⟩⟩,⟨⟨(R Z296 u69 69),(R Z1234 u120 120),(R u62 Z2339 62),Z3321⟩,⟨Z548,(R u62 Z1520 62),(R u121 Z2525 121),Z3591⟩,⟨Z774,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2742 101),Z3789⟩,⟨(R Z991 u28 28),(R u121 Z2106 121),(R u57 Z3002 57),Z3996⟩⟩,⟨⟨(R u71 Z362 71),(R u92 (R u90 Z1316 90) 92),(R Z2376 u126 126),Z3384⟩,⟨Z632,Z1563,Z2592,Z3645⟩,⟨(R u65 Z840 65),Z1847,(R (R Z2805 u120 120) u126 126),Z3854⟩,⟨(R Z1072 u69 69),Z2154,(R u121 Z3040 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4110 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2250,(R u121 Z3143 121)⟩,⟨Z444,Z1393,Z2427,Z3446⟩,⟨Z704,Z1614,Z2657,Z3716⟩,⟨(R u90 Z905 90),(R u37 Z1910 37),(R u57 Z2926 57),Z3943⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4152,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1184,(R u101 Z2304 101),Z3258⟩,⟨Z499,Z1496,Z2483,Z3525⟩,⟨(R u71 Z748 71),Z1750,(R Z2698 u120 120),Z3761⟩,⟨Z961,(R (R Z2034 u39 39) u56 56),(R u121 Z2943 121),Z3977⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1251 57),(R u62 Z2345 62),Z3326⟩,⟨(R (R Z571 u28 28) u44 44),Z1534,Z2553,Z3611⟩,⟨Z778,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u62 Z2758 62),Z3800⟩,⟨(R Z996 u28 28),Z2124,(R u57 Z3012 57),Z4002⟩⟩,⟨⟨(R u71 Z367 71),(R u92 (R u90 Z1329 90) 92),Z2383,Z3390⟩,⟨(R Z647 u69 69),Z1571,Z2616,Z3656⟩,⟨(R u65 Z856 65),Z1866,Z2824,Z3873⟩,⟨Z1092,Z2166,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1146 7),Z2255,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨(R Z465 u26 26),(R u92 (R u90 Z1424 90) 92),Z2437,Z3469⟩,⟨(R u7 Z719 7),(R (R Z1631 u28 28) u64 64),Z2667,Z3722⟩,⟨(R u90 Z910 90),(R u37 Z1915 37),(R u121 Z2930 121),Z3959⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4157,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1196,(R u101 Z2313 101),Z3262⟩,⟨Z531,Z1502,Z2488,Z3534⟩,⟨Z761,Z1755,(R u37 Z2712 37),Z3775⟩,⟨Z970,(R u57 Z2070 57),(R u121 Z2975 121),Z3984⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 (R u90 Z1270 90) 121),Z2351,Z3333⟩,⟨Z602,Z1554,(R Z2565 u58 58),Z3615⟩,⟨Z805,Z1822,(R u62 Z2771 62),Z3820⟩,⟨(R Z1046 u5 5),(R (R Z2140 u44 44) u58 58),(R u121 Z3026 121),Z4010⟩⟩,⟨⟨Z386,Z1353,Z2392,Z3417⟩,⟨Z678,Z1582,Z2623,Z3665⟩,⟨Z868,(R u37 Z1875 37),Z2843,Z3877⟩,⟨Z1101,Z2170,(R u92 Z3096 92),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
