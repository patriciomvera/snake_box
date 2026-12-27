import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2480411 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 138553498501216) (lf 12013838499) (lf 12013838499)) (lf 140200551833775) (lf 1843297)) (node (node (lf 918828892453732493) (lf 13422878792) (lf 918828892453732493) (lf 918828892453732493)) (lf 3837174995301750325256) (lf 128106595147913) (lf 62129454227497)) (node (node (lf 117108257235077) (lf 123156577386536) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849709) (lf 6107619411) (lf 140203907735783)) (node (node (lf 102815008776339) (lf 548928) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 123709622493385) (lf 8389615675))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (lf 10773348927598900822020) (lf 811075) (lf 6778806307)) (node (node (lf 5436219409) (lf 17046757502) (lf 5436219409) (lf 5436219409)) (lf 1342130966160039970) (lf 1794255) (lf 128108474212521)) (node (node (lf 84023517546408279781031942) (lf 15033794656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840787) (lf 121510330785989) (lf 132507192074417)) (node (node (lf 86322065875085) (lf 14228676692) (lf 86322065875085) (lf 86322065875085)) (lf 101717107974313) (lf 16846119067) (lf 68726792364093))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 117111747322053) (lf 130307497681093)) (node (node (lf 14161191059) (lf 131951596797976) (lf 14161191059) (lf 14161191059)) (lf 130303739076749) (lf 15906611405) (lf 9224444023324234498218)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (lf 270246767524872212) (lf 122610110881943) (lf 679987)) (node (node (lf 10805829783) (lf 125357748158536) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 139103053766869) (lf 1148555360443547838))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 127004935774371) (lf 98531217785703672605851654) (lf 9076870068535266394278)) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 101715631349897) (lf 131953610063926) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091751) (lf 53332287332425) (lf 974935)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 68723570810909) (lf 9298154428528259072156) (lf 8389533761)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 138553766936676) (lf 15235113123) (lf 15235113123)) (lf 1144019320927797406) (lf 123710025179345)) (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (lf 128104984289447) (lf 8560226109437932765320) (lf 7584161865)) (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833297) (lf 14295916691) (lf 131407411994799)) (node (node (lf 837756402579759250) (lf 1695808) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655849) (lf 1008925627905638600) (lf 16980599003))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (lf 99517413499043) (lf 1859779) (lf 15772459235)) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 1053962173398220994) (lf 1080992019110232232)) (node (node (lf 100615985504407) (lf 16912842876) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 990910679573217428) (lf 1085498367919587504)) (node (node (lf 8117288054694580748428) (lf 15301640259) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717040857256) (lf 68725718605909) (lf 16980590812))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 8412526040113757855876) (lf 125907571875973) (lf 1062977070778040484)) (node (node (lf 1220629) (lf 11544002588) (lf 1220629) (lf 1220629)) (lf 1062946280693907596) (lf 647239) (lf 68726792429645)) (node (node (lf 3246879172297385738248) (lf 138550545711156) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101167217918100) (lf 9076798002144061571222) (lf 2023635)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (lf 1126004372998013082) (lf 139103322218709) (lf 1040509))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 46732801122309) (lf 139648446742556) (lf 46732801122309) (lf 46732801122309)) (lf 16040452267) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 7969822186296669536392) (lf 13087752250) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 48933972287513) (lf 7986798647)) (node (node (lf 123705863954589) (lf 131955623329876) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244511) (lf 105785658228184424664121374) (lf 794689)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 139653412798566) (lf 55528088969251) (lf 55528088969251)) (lf 35738356162593) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 128105521160357) (lf 647245) (lf 132506789404901)) (node (node (lf 1237015) (lf 12483657786) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 8043744303020015894674) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 15301640256) (lf 1286173) (lf 1286173)) (lf 4362543157) (lf 6376104027) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 46734143692805) (lf 15772442787)) (node (node (lf 14027202705) (lf 109961363914776) (lf 14027202705) (lf 14027202705)) (lf 129205167055019) (lf 7315497029) (lf 7449960491)) (node (node (lf 118209782145171) (lf 12080119860) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 1761367) (lf 1007735)) (node (node (lf 990879889489035404) (lf 16912449603) (lf 990879889489035404) (lf 990879889489035404)) (lf 1531963) (lf 53332555767837) (lf 69826438225983))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 125908377182341) (lf 1892455)) (node (node (lf 29139004465171) (lf 10469507100) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 1695943) (lf 139104396091627)) (node (node (lf 101715094462613) (lf 13087719478) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 1777753) (lf 2056371)) (node (node (lf 14966841503) (lf 15301640271) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 139103322218653) (lf 1040497))) (node (node (node (lf 7379454317793297612932) (lf 12214255623) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486322024707362447494) (lf 3837319128084159971396) (lf 57731273498697)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 8855446076609906966728) (lf 8855504637150434525356)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 9076626847213796245654) (lf 6510288921) (lf 17114783927)) (node (node (lf 123705863938193) (lf 125358687682646) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148527) (lf 123710025162911) (lf 3195139)))) (node (node (node (node (lf 1409359877) (lf 3277083) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 1597507) (lf 1013430876934635680)) (node (node (lf 1140957193) (lf 16107233392) (lf 1140957193) (lf 1140957193)) (lf 8560118005452542083208) (lf 1695949) (lf 132506789404841)) (node (node (lf 47830836387863) (lf 1409103) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 414379549934633028) (lf 132507192107241)) (node (node (lf 3394471143134332092428) (lf 17046683712) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 35737953443865) (lf 14832853147) (lf 8389615725))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 125905424130181) (lf 55531042021381) (lf 486445941139456068)) (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 15906513101) (lf 16040943843)) (node (node (lf 7896026205551489900678) (lf 12080242740) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 270246767524986916) (lf 4353827965996922093590) (lf 1007715)) (node (node (lf 4228112407) (lf 13422420040) (lf 4228112407) (lf 4228112407)) (lf 4501284809600976371738) (lf 105181121531399715726917660) (lf 140204310388927))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88858040197222780681601030) (lf 8412670172895966150788) (lf 4353927054535982366758)) (node (node (lf 29139004497941) (lf 13892812828) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 62127843418185) (lf 139104127639725)) (node (node (lf 101715631349909) (lf 117659958689846) (lf 101715631349909) (lf 101715631349909)) (lf 4353710855362368127014) (lf 6510288983) (lf 1126035161941164210)) (node (node (lf 18143888220177) (lf 16912449615) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860061) (lf 139103053652125) (lf 8523751489))) (node (node (node (lf 112710479126669) (lf 1105984) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663433) (lf 3837319128084159954952) (lf 7047274569)) (node (node (lf 86321931657349) (lf 11274936360) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446953) (lf 1728595) (lf 110621361578709332567638062)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 119311441764505) (lf 974937)) (node (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 140202699579551) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (lf 140200551833759) (lf 123710025212121)) (node (node (lf 918828892453707908) (lf 647175) (lf 918828892453707908) (lf 918828892453707908)) (lf 3837174995301750308872) (lf 128107668906181) (lf 7047258185)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 5839151123) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 1597504) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 123709622493337) (lf 8255266875))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 1614019) (lf 7181492323)) (node (node (lf 10805715085) (lf 92369177608216) (lf 10805715085) (lf 10805715085)) (lf 96218878664867) (lf 1794243) (lf 132506789159081)) (node (node (lf 87421443301523) (lf 15302230116) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 117112149942421) (lf 132507057660081)) (node (node (lf 121506572230805) (lf 14362001475) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974297) (lf 9224371956933029675162) (lf 563017030879117372))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (lf 8412526040113757855906) (lf 125907840344261) (lf 125909316706469)) (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 792728653582860428) (lf 14832738445) (lf 1941613)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 99517816152213) (lf 122609976533143) (lf 549504032302579762)) (node (node (lf 12819112095) (lf 126457259802696) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 121510733455517) (lf 1148555359906676926))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 8781695141208057757862)) (node (node (lf 29139004465157) (lf 126454307012636) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 6789122479188201341064) (lf 138550679928886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841255) (lf 6510288981) (lf 974903)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 9298167940976408625308) (lf 8389402689)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 139653278580836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356260913) (lf 123710025179297)) (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716168335497) (lf 8560262138234951729288) (lf 7584161833)) (node (node (lf 117110136283269) (lf 139649252048936) (lf 117110136283269) (lf 117110136283269)) (lf 132503030800529) (lf 14698602707) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 14227767360) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655833) (lf 977398781112287384) (lf 16980598971))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (lf 125905692565667) (lf 1613893) (lf 15369789603)) (node (node (lf 14026940553) (lf 102264782405656) (lf 14026940553) (lf 14026940553)) (lf 129204227498147) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 118208171548823) (lf 17047060606) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 972894631594852500) (lf 1085498367919390896)) (node (node (lf 990879889489084564) (lf 15302418532) (lf 990879889489084564) (lf 990879889489084564)) (lf 101717040857240) (lf 51133398294557) (lf 139105000063196))) (node (node (node (lf 22541666164741) (lf 3244383) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 15944596496403) (lf 98966515908636) (lf 15944596496403) (lf 15944596496403)) (lf 1062944631225090188) (lf 778319) (lf 13429734148749317144652)) (node (node (lf 3246879176145877778440) (lf 139650057355316) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 828761849185206420) (lf 9076770979996205891734) (lf 2023603)) (node (node (lf 14966579355) (lf 14227767375) (lf 14966579355) (lf 14966579355)) (lf 1126002723126591642) (lf 123709890928797) (lf 8523849841))) (node (node (node (lf 6198790635083801870468) (lf 1409159) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 83418980732527781374738436) (lf 11544100904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 123709085524113) (lf 130307497500845)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7010591510958326464662) (lf 5973385241) (lf 7986667575)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 123710025195735) (lf 7584096321)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 138554572243056) (lf 55528894275619) (lf 55528894275619)) (lf 4362592305) (lf 1013431976714764448)) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (lf 6789194545579406164104) (lf 745551) (lf 128108608659657)) (node (node (lf 30238247673875) (lf 1409088) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 1744981) (lf 9372026984762097385646)) (node (node (lf 51129505521685) (lf 15435874368) (lf 51129505521685) (lf 51129505521685)) (lf 31339638497305) (lf 14967087323) (lf 16846250171))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 55530236715013) (lf 8634112179769926238370)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167022243) (lf 7315628109) (lf 16040960235)) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 52232641372183) (lf 974947)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (lf 4501284810151336230954) (lf 68725718556749) (lf 140204578824415))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 8412670172896167502018) (lf 4353927054535982596166)) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 1827023) (lf 132507057873069)) (node (node (lf 119307280507029) (lf 109963377180726) (lf 119307280507029) (lf 119307280507029)) (lf 30239992635415) (lf 48934106603593) (lf 1859795)) (node (node (lf 1318945) (lf 15302516836) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 139103053717709) (lf 1040481))) (node (node (node (lf 86321394720901) (lf 12214919222) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707295297670) (lf 3246987285079943315464) (lf 57731273498665)) (node (node (lf 99516339626131) (lf 11274813480) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 117660227125306) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651826838) (lf 5973286937) (lf 16577781975)) (node (node (lf 123705863905425) (lf 126458199326806) (lf 123705863905425) (lf 123705863905425)) (lf 34638576148511) (lf 140202833862815) (lf 3227907)))) (node (node (node (node (lf 2483101701) (lf 3178785) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 565315) (lf 1859683)) (node (node (lf 3288473609) (lf 16912449543) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123400) (lf 1679555) (lf 128108608430249)) (node (node (lf 47832447000599) (lf 1695916) (lf 47832447000599) (lf 47832447000599)) (lf 3691405347) (lf 414379549934632980) (lf 132507192107217)) (node (node (lf 88521223397525) (lf 13423370312) (lf 88521223397525) (lf 88521223397525)) (lf 4362543145) (lf 14967070931) (lf 68727732019293))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (lf 99517413499013) (lf 97926090784102505085681668) (lf 486445941139456036)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 14832738501) (lf 16846282987)) (node (node (lf 7896026205551422750854) (lf 13893009460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 270246767524986900) (lf 4353854988144777674774) (lf 1007699)) (node (node (lf 6375596055) (lf 116561655005256) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 123709890978005) (lf 140203773386943))) (node (node (node (lf 84122371432581) (lf 3309935) (lf 84122371432581) (lf 84122371432581)) (lf 88859811084653856798556166) (lf 1630279) (lf 131407143526599)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 119307817394325) (lf 123157516910646) (lf 119307817394325) (lf 119307817394325)) (lf 4353710855362368126998) (lf 5973401673) (lf 2023543)) (node (node (lf 35736342732825) (lf 16913129596) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 9298167940976811344076) (lf 1024113))) (node (node (node (lf 112711552868493) (lf 1597447) (lf 112711552868493) (lf 112711552868493)) (lf 26940786647049) (lf 114912455614661) (lf 7047274537)) (node (node (lf 99516339658901) (lf 13892911144) (lf 99516339658901) (lf 99516339658901)) (lf 62125695639569) (lf 5839167571) (lf 132507192090855)) (node (node (lf 102814874558611) (lf 131953878499386) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 123709622509769) (lf 2056315)) (node (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3326211))))) (node (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (lf 860289795624386718) (lf 123710025212113)) (node (node (lf 647185) (lf 1105999) (lf 647185) (lf 647185)) (lf 128104447402149) (lf 8560262142083443769540) (lf 7047258153)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 14430150867) (lf 140203907735727)) (node (node (lf 120409073901723) (lf 13422362688) (lf 120409073901723) (lf 120409073901723)) (lf 4362543159) (lf 119311307448473) (lf 17114833147))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (lf 99517145063587) (lf 1630403) (lf 6913024035)) (node (node (lf 14026940557) (lf 11543969816) (lf 14026940557) (lf 14026940557)) (lf 102816082665643) (lf 1925315) (lf 1080992019110461640)) (node (node (lf 100615582834835) (lf 15436447846) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 121510330671253) (lf 132506789224625)) (node (node (lf 121506572230797) (lf 14362894422) (lf 121506572230797) (lf 121506572230797)) (lf 101717107875993) (lf 1810525) (lf 139105000063196))) (node (node (node (lf 1368199) (lf 3178845) (lf 1368199) (lf 1368199)) (lf 8412526037914533249156) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (lf 1062946280693907620) (lf 8707854109071898083468) (lf 68726792478821)) (node (node (lf 48929945346057) (lf 126455917625396) (lf 48929945346057) (lf 48929945346057)) (lf 101716973625493) (lf 9076798002144061571270) (lf 2056439)) (node (node (lf 14966595743) (lf 131954818023496) (lf 14966595743) (lf 14966595743)) (lf 1126004372998078634) (lf 139103053766813) (lf 1148553160883421374))) (node (node (node (lf 110511187435657) (lf 10201653272) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 127008023060679) (lf 9076843046387410583718)) (node (node (lf 46731190509573) (lf 131951865233436) (lf 46731190509573) (lf 46731190509573)) (lf 11745452199) (lf 123709085556881) (lf 132507057627309)) (node (node (lf 7969714099905612644488) (lf 139650191573046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841239) (lf 53332287332377) (lf 8523800631)) (node (node (lf 87046201075363972919820304) (lf 125358553464916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244535) (lf 1826911) (lf 925793)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 35738356260897) (lf 123709622460577)) (node (node (lf 1302673) (lf 14362402902) (lf 1302673) (lf 1302673)) (lf 128105521160359) (lf 8560262142083443769480) (lf 62129453998121)) (node (node (lf 6641530511650192507012) (lf 12081004596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961229026295952) (lf 14430134419) (lf 140203773452463)) (node (node (lf 981886983952629915) (lf 14362001472) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542185) (lf 1008925627905540248) (lf 17114816747))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (lf 125906229436579) (lf 55530505183301) (lf 15772475619)) (node (node (lf 11879587985) (lf 10201071640) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 5436448837) (lf 7449976939)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 990909030104334484) (lf 1085498367650955440)) (node (node (lf 990879889489084556) (lf 15436636262) (lf 990879889489084556) (lf 990879889489084556)) (lf 101717040758936) (lf 53332555767885) (lf 16980476124))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546787) (lf 117111747289221) (lf 1062975421309026468)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (lf 1062946280693858444) (lf 909391) (lf 13429788193594314408012)) (node (node (lf 3246879176145877762056) (lf 102266795671606) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 99517749035156) (lf 9076798002144061472918) (lf 2056419)) (node (node (lf 12819095703) (lf 14228774996) (lf 12819095703) (lf 12819095703)) (lf 9224227823600260169882) (lf 139103322218701) (lf 8523849825))) (node (node (node (lf 7379382255801213173892) (lf 12080021511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6715398561535624495238) (lf 1646665) (lf 62129454243941)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 132505178546321) (lf 139104127393965)) (node (node (lf 7969822190145161560200) (lf 12482895930) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925158) (lf 6510288969) (lf 17114783975)) (node (node (lf 88521223381137) (lf 139652204838996) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211743) (lf 140202833862875) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902597) (lf 139654083887216) (lf 29139809902597) (lf 29139809902597)) (lf 4362592289) (lf 1013431976714698912)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123428) (lf 876623) (lf 128108608659625)) (node (node (lf 47830433718291) (lf 1597612) (lf 47830433718291) (lf 47830433718291)) (lf 3557187619) (lf 46734814781461) (lf 1974385)) (node (node (lf 51131384569877) (lf 16107044928) (lf 51131384569877) (lf 51131384569877)) (lf 3825639465) (lf 14832853203) (lf 16846119099))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063557) (lf 55531042086981) (lf 1876069)) (node (node (lf 1204243) (lf 13892780056) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 14027432133) (lf 15906726115)) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 4353854988144777773126) (lf 974931)) (node (node (lf 2214846487) (lf 17046683715) (lf 2214846487) (lf 2214846487)) (lf 4501284810151336230938) (lf 51132995575837) (lf 140204578824383))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628540137507) (lf 7822338331541218279556) (lf 4353927054535982596134)) (node (node (lf 46732801122323) (lf 13087506460) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 1958095) (lf 139104127639781)) (node (node (lf 101715631349911) (lf 13893025846) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 5973401685) (lf 1859763)) (node (node (lf 18144022470681) (lf 16107044943) (lf 18144022470681) (lf 18144022470681)) (lf 33539064504349) (lf 121510330736797) (lf 1040449))) (node (node (node (lf 95117487743109) (lf 12483354682) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 3837319124235667931144) (lf 7584161895)) (node (node (lf 117108525670547) (lf 13087604776) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (lf 9076653868811560468630) (lf 123709622509781) (lf 16577781943)) (node (node (lf 725166411895472272) (lf 131955757547606) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705591) (lf 140202699612375) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 3244321) (lf 4630585349) (lf 4630585349)) (lf 10773132748219717271556) (lf 581699) (lf 6913040483)) (node (node (lf 5435957257) (lf 16912539772) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034107016) (lf 1794253) (lf 132506789388489)) (node (node (lf 84022336846697872777953286) (lf 14228488276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 396363501956268052) (lf 132507192107185)) (node (node (lf 88521223397517) (lf 647235) (lf 88521223397517) (lf 88521223397517)) (lf 4362543129) (lf 14967070875) (lf 8389501021))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (lf 125906229502117) (lf 97926681079912863791333380) (lf 468429893160960036)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 130304007577771) (lf 15906480325) (lf 16040943787)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 252230719546621972) (lf 119311441748167) (lf 811091)) (node (node (lf 6375858207) (lf 117661166649416) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 139103322218715) (lf 1148555360443678942))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 29138736029701) (lf 117658213859356) (lf 29138736029701) (lf 29138736029701)) (lf 11879702699) (lf 53331750363153) (lf 132507057823949)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 4353683833214512447510) (lf 48934106505241) (lf 1040503)) (node (node (lf 53328528777241) (lf 17046683727) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 8265136760400524181660) (lf 1024097))) (node (node (node (lf 95118293049477) (lf 1105987) (lf 95118293049477) (lf 95118293049477)) (lf 3837174995301750325284) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 11216124835161333678096) (lf 6107603027) (lf 140203907735787)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 123709622509721) (lf 8389615723)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3350935))))) (node (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 131956697071716) (lf 15235080355) (lf 15235080355)) (lf 1144019321196232862) (lf 123710025212065)) (node (node (lf 647199) (lf 1695879) (lf 647199) (lf 647199)) (lf 101716705222823) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 117108525670533) (lf 131952670539816) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 14698586323) (lf 140203773485287)) (node (node (lf 120409073868947) (lf 647232) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 123709622395033) (lf 16980599019))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (lf 125905424130211) (lf 1728707) (lf 15504023779)) (node (node (lf 10805715081) (lf 98966247473176) (lf 10805715081) (lf 10805715081)) (lf 129204361732267) (lf 1925339) (lf 1049465172316979368)) (node (node (lf 118207768879251) (lf 16107536496) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 990910679573217476) (lf 1085498367919587536)) (node (node (lf 720662262378037388) (lf 15033983072) (lf 720662262378037388) (lf 720662262378037388)) (lf 101716973658265) (lf 53332555817045) (lf 16980590828))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (lf 8412526040113556504708) (lf 117111478853765) (lf 1062977070778040516)) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707655931444491223180) (lf 663631) (lf 68727060930661)) (node (node (lf 3246879176145877778452) (lf 131953475846196) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101167217918116) (lf 8191327264458147414166) (lf 2023651)) (node (node (lf 10671579287) (lf 138551887888456) (lf 10671579287) (lf 10671579287)) (lf 1126004372998078618) (lf 123709890928845) (lf 9408965512754617893054))) (node (node (node (lf 110512261177481) (lf 10470088732) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360931) (lf 7896134315035445444742) (lf 9076870068535266164902)) (node (node (lf 46732801187861) (lf 138548935098396) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 132505178579089) (lf 139104127590605)) (node (node (lf 7969822190145161576596) (lf 12482773050) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 5973385289) (lf 7986798679)) (node (node (lf 88521357631641) (lf 126458065109076) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244527) (lf 105784551419033653416149022) (lf 925761)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 138553901154406) (lf 29139809902627) (lf 29139809902627)) (lf 4362592317) (lf 1013431976714764496)) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 101716168319113) (lf 8560262142083443753096) (lf 7047028777)) (node (node (lf 7822230218758660702340) (lf 12215222326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 981886983952621714) (lf 15033172032) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542169) (lf 1794139) (lf 17114816731))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 55531042054213) (lf 15504007331)) (node (node (lf 14027071633) (lf 13087473688) (lf 14027071633) (lf 14027071633)) (lf 102816082649251) (lf 6241755205) (lf 7449960547)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 990910679573102740) (lf 1085497268139327664)) (node (node (lf 990878240020267148) (lf 16107724912) (lf 990878240020267148) (lf 990878240020267148)) (lf 101716906541208) (lf 68725987057749) (lf 2089087))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 125907840311429) (lf 1062977070777794724)) (node (node (lf 46730922074131) (lf 102265050841116) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 1712335) (lf 132507057873125)) (node (node (lf 84122774184073) (lf 12214337590) (lf 84122774184073) (lf 84122774184073)) (lf 101167217803412) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 14966579351) (lf 14362001487) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 123709890863261) (lf 8523849793))) (node (node (node (lf 7379454313395251101828) (lf 12080701492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 40136939708425) (lf 7047274597)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 132506252353681) (lf 9298240007368016167116)) (node (node (lf 1269787) (lf 13893058618) (lf 1269787) (lf 1269787)) (lf 9076653869361651925142) (lf 53332287234073) (lf 17114783959)) (node (node (lf 123705863938201) (lf 123159664394326) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956087) (lf 140202833862871) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 2398355985748246003744) (lf 1013431976446263456)) (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 132506789404873)) (node (node (lf 30238650343447) (lf 13423181896) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 3394471143134332141588) (lf 16912449600) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825639449) (lf 16846135515) (lf 2072701))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 125906229469349) (lf 46734412128261) (lf 59930162520101)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 14832771277) (lf 15906726059)) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661720085) (lf 4353854988144777773078) (lf 974899)) (node (node (lf 2080595991) (lf 17047249022) (lf 2080595991) (lf 2080595991)) (lf 4501275802401721630746) (lf 68725718556701) (lf 140204578693311))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540203047) (lf 8412634141899923931268) (lf 4353900032388126785574)) (node (node (lf 15944596496389) (lf 10469629980) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 1712209) (lf 130307900350637)) (node (node (lf 88520954912905) (lf 116560447045686) (lf 88520954912905) (lf 88520954912905)) (lf 2287648496959042666518) (lf 48934106603545) (lf 1728691)) (node (node (lf 35736342749209) (lf 16107823216) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 139103053717661) (lf 8523751521))) (node (node (node (lf 95118293082253) (lf 524295) (lf 95118293082253) (lf 95118293082253)) (lf 22542605918217) (lf 3837319128084159971336) (lf 62129454243881)) (node (node (lf 117110136283283) (lf 109962437656616) (lf 117110136283283) (lf 117110136283283)) (lf 35737416572945) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 119311441764553) (lf 16577650871)) (node (node (lf 1008894837821472912) (lf 138552827412566) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015911309487) (lf 122610245099679) (lf 3260675)))) (node (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (lf 10773348921001831055364) (lf 680003) (lf 7181475939)) (node (node (lf 3288604689) (lf 17046683655) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 1925325) (lf 132506789388457)) (node (node (lf 84023517438318590189256710) (lf 14362706006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 414379549934518292) (lf 132507192074449)) (node (node (lf 121506840682651) (lf 1597519) (lf 121506840682651) (lf 121506840682651)) (lf 3825541145) (lf 14698569883) (lf 8389500989))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 97926681115943859833552900) (lf 486445941139210276)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 13758931085) (lf 15772442795)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (lf 270245118056103956) (lf 122610110881991) (lf 811059)) (node (node (lf 10805829787) (lf 123158724870216) (lf 10805829787) (lf 10805829787)) (lf 138001528610971) (lf 123709890977949) (lf 1148555360443678910))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707747) (lf 98530627489893313900199942) (lf 9076870068535266394310)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 101553901350691461298487312) (lf 132507057823917)) (node (node (lf 119307280490633) (lf 126456051843126) (lf 119307280490633) (lf 119307280490633)) (lf 4353710855362368028694) (lf 5973401625) (lf 974951)) (node (node (lf 35736342700049) (lf 17047347326) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311901) (lf 9298167940976811344028) (lf 1024065))) (node (node (node (lf 112711552966797) (lf 1597575) (lf 112711552966797) (lf 112711552966797)) (lf 3837174991453258285064) (lf 128107668906183) (lf 7584161893)) (node (node (lf 99516071190661) (lf 117659019165736) (lf 99516071190661) (lf 99516071190661)) (lf 97318524526761) (lf 5704933395) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 3825655861) (lf 119311441666201) (lf 8389615707)) (node (node (lf 11476967587) (lf 131956428636256) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2480411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ffe06c83d506750a2e1b7828b06e92ff628285770a512fee2e085a297f30f7419c4aaf86e20dbc1758aae97ef0d2c3ab852a97eb03640a64bf3872e03840a64bf18e8a0db25f7c4fb0aa62fb6217851c97d701a42454be98c46189451945af8b5e146a5f3c73b0a352f9608b81130fe92f8e10b8be186220cf25efc3d714992f761c7834097b710bc5cf44db89b611e25ecc33d17af1d0428d4bd584960a025e9c217141529fe12f8a7e97a3046c3b5835a979f117432b4b8f8ade2e3a403c80701152f3630e86529797040c1a44bc986260e5c19d4bc78a5a032419d4bc581b20cf25e1c217167d072e0e5818e977b01fc1654af784a62ef251bc785133226dc4ef8af70fce28543708a3717831fa45014bbf8dda2dea5dec31907ca1d8c1ac4bbb86320f941ac4bb984ca0db25dbc7e713312ed62d8851a976712e425b87ac976313ec28d4baf847a0d325d6c6910c912eae098837097531d8c4b248399072125a5d2c6c317492e9e14f83b2974b16943d64ba3841a2e5a5d0c4fb0a312e7e30e8638973b04b42a54b9b8aca078c0a34b7781862dda5ccc0e70b622e525cbc63d0e7a14725cac561172710bc28f4b91825a0dba5c7c1dd17152e362b48b8b80a605325c4c75f14212e1e09683a506dd2e16106833c9707038428e4b818dda1eb25bfc39106752df612f836c9077112c32647f9892e1fe441d4b7b80fe0b321f8c24f07e20d625bcc2e5040a0ae25bbc1c7031d2dd6029857302912dce088814696e30ab41654a6183d629825b7c12d06e128de3d687a70f0e28da5b6c6270ee61194349866494ab1da452a4b6b86220dfc19d4b69807600f41ae4b678a4611525b2c67304a609f25b1c1c703152d86129867d04fd2bd657a87a709762bda124c0e10681090e1218007049120460e280ad012903ae00080eb0fda21844084b5f8896149a5aec627088a1a4c3254b5b847211443254b59825615225abc6d10e4d2d5637d862d0cbd2d4e2f5850b0a892d462f687bc969f0c0c04a4b4d8d9e18a43234b4b820214aa5a4c70104ca19825a3c74d0f7d2d162158aa4957b1e1455e4b4389da025241ac0ad05c602523f7c7ef106a125a5a0c12d08ca152a59fc313079e0ce259ec61d0c752cee43187f0967311ac34d8466966f0f1c2ce87c6966b0c4c1eb833e96671acc38882ef16630ba41e24af58f5a1ea436886e115e91abe2328abb0ea61992356c6ad0d5e18e2597c4fb0a6d027623a809d08e12cb6070856916570cec3a0851c96531c14181872c964f13e42a44b2596320254591c17707f20f1a58cc2a516312c862228646963f1d343d54b1d8eee0dba58dc62b0c9120de41b849696330fdc1e24b1787fa0ffc04a4b1593221b6c4ca4b138bde1dbc3e04b1187ea2662587c74f0a912c3615483ca96170f8c1f78b05078d2c2607e8b078bae14142944b058f161e4450b4b038faa23a2571c3c70796070c5714b0185fe025257fc3fb06dd2bf613183f706d52bee3c287a895f31d4c2944af78f0e2bd63c484a895e71fa43f389fe95e30f3c4884aef84c60252576c3dd11852bae15482c495d30f744944ae7860e08cc14e4ae586660cc400a4ae385ce0252570c22705312b7e313864695bb0f6c1a04adb84520d3256cc23d0dd2192256bc75f0ec2241423288fe95ab08a41a34ad38db61922568c5a50f492b3e18386e30e5d2b361178346959708bc183829c95931dc4201836e958f12f425d87a4958b099414c4ac38f0a1e92560ca13142a1e1455fc6e90f492af638087be879b1e441e64abb88ca1dcc2a5465d8cba1f1a55cc745078d2ade12f832d06e12ad630e866f0c792ace00a8423084a122a1b9c74b06e52ac61708aaf83860252556c225068d2aae193834695531b8c3d34aa78a0e14a2547c7530c562a3c2954aa58aaa2a8e27d851c95431dbc2a44a9f865203bc1a44a9d92260c1c4ca4a9b8dd21e9a54cc58501e205a254bc5b10ac6147a54ac3a7126126864d08014952722244e68094952313a430c4a8f81e20052546c509018d2a2e4b4887500292a261d388f2950f1dbc3de4a858c621d62541c1030e960d22540c08b092e201c431883694ff0db41b881cd026d29f62e5852894f7175c3d44a798f0a1e9a53bc5c90a5129d6282854a94e705bc1da4a71838e030c09a4a6f8a0a1522536c2530ca929ae2e785bf095129a62af89bc94cf14142a24a6581e214242944a63864a0d1a530c1f301291ffe33d89c28e430bc4390871d04fa083432440598116016440288610ffd297e084834c94bb1da432a873f06b9203e08183a7069d1ff604587fd101d296e03b80b294b308141394a578b7e185252ac25306b1294e215851c94a31b7c11e8648949f085c19c4a4d86260cea525c2cd059207fc15c4a4981f60d22523c4ef0c29291603b82cc9487143c3ac4a418d3e0c2c14e80ab0e5d28fe10186328feb000404587f110c6201a3f9c0010fea1fca51ec313067128ee188833a94730c441bf833c946f16f42e684a8946b023404784049467000424b87f310be20e2518c5c90f49289e5138916945f129c2f04a2d89de0c2c3964a27944e1b8c515c9c714531f7c4c24a27930a1f7c3d389c6944b039c19d4a238f1a1e3c2544a2183e207a404a4a1f8d32099414d44a5894a005250ec2570dee195250dc4450a4d28661bc8383114d) (ReplayFast.packedGroup 6 0x132c2f345e9899617a221fc41b087d10ee20d843a80af00e402b405580720152231c03f08c5118601f846088bf00fc22f44df898e137a090c03b0241047e01d811e906b0fec662481189aa20d2269c4d3102113d61938ad488ab108c22a406f808201ba035c04100d5133e26784f489e7133c27944f7899e13da278c4cf09e104de02181368277010c09d4135808604d209cc043027129661728a5884e30114138426f808a09ba387c4d50e1d09b6022826c84e7011413945fd89a617f2288c4270a21114e211845288af108c22b471189aa1c42389c4d50e2528fe2148a3e8c6710a431945ff89a617fa2fdc4d30bf511ae212846a88cf10942334469884a11a2038c04100e130ae1748c2a80db01040364a71808629c2666c61d0ca9332e3b984650cbd332627d8cc7823614da5f5c46517d5202e405808a9677000459d881298df16dc6374cc58ee21e443e34cc3862e0c5410a87f2998313fc3a14cbf81c230c265ec11b06b91fc63f88000997701741494cb984a609fa65bc6850d16281a65ac2ab058929ce53981aa996710bc2384cb1885e18fa558c0ad156132be1d7836c995b18ac1054cab8e9a1982654c73f0c75329e098836e8fdb000410f87ed10c2207a32ec65d06e9329631d8ca38e7e0cf264fc5ef09d215ec3074c9d860a0252649c6c30595322e18483010129320e15483c498871e4c1e241238246143c0634a5b80ca296a61ec2ab041530ee2758610834b06944894c378eee04cc1b74bc98626323a535c4c109860b22511c56b1915177e021804511421dc41ba44998fb6320a0d2c7970a2629ac24c85df034a0cd443c8bc9186e30f451187c913321f6c4ca8a9d06120c041d78095187617cc3a885970f862b2462181331319288e61e81a514d630dc5e487970a2612642ef87c91332324c629887913060c0461d8a61012a165c51185f3096e1f0c30b8c431939324e6518c3d8f92266462981a514d630dc5e489830f2e144c24c8a2f0bbe30ec5118c3d096e1304632c7050e5530f63c88a230982319261dc7c10f7e2c4c2c98c43131930de3b88c92979329ac46880e707c21e5c28984990bbe0694652896706262f244568c3b186e23cc1ca8c4e987721e45308401192530de3cb8a6b10f2144c24c81a5193e3294047808d080e1e5c2898a6b0bbe069461b8063074a234407385a5187a15f461d4ca5834a0fec6494ca1872e0e544514c97825a151a43ac875012a0cac021804506d521d64b7887499071f2450a4a6b834a315c4c4898314d6320c2e787db192e2652641cc831942328e1848c52994321e44c481a5193f30fc6494c839906314a64ec57d1319320e0d28c571312260c5358c830b9e325a64dc32b19331e4c15683c4992f26244c187c913321dc45118c958dfa1efa641cc531312260c53588791906324e3e489989907320c61f4c919146085c45e4c8f81c20cea646c4b709821caa645c0e117b1322610b8a06990f1b7c32741a5834a244a642c74b0789320e2778c6098a303845b541a58f921f6c62b894f13320dfc1888c5106220dfc4ca88791312260c2e78a6b14461bf40d289670f020f5c6418a9d06120c0447980950be61f0c3de83e30eda29544c94c838dfa1b4c63086050f861ef41f18747174e1b020d2ca6b0da60ab40d286c106120c043aa809502ee0f2a0d2ca6b055a1e4c0d282c8990310bc31c4c7f8a2a146240dc08b100a218440d4c7d8dbe08cc327454d87c60d6a2a3c5470e9215322f0c77308ca153224cc4990942178263dc11102cd202e42c880a968f1b0c16643c98e022d1c60c43c387921d441e14ba98eba2ea263cc31114a931de2cb8599078d31d63b0876312b1296e2768a5a98e70c441ac4c7180ee069a625c6e50e5531166228c4a88b3108c22c4c6f87c230524b4c96914d6233a636c69718d71c043964c6989f61554073851a98cf085c59e4c658986292a631c1910bc1318637e86d30e55317e1f080e716d53176188837f149d316e070851a961f1dbc2f7857b161e1f0262cc4fb0aaa146262bc7dd131d2b9610b833c834b01f40d28ae50795145639e85150c793156093854898a71f6c4ca4c5191a2313e1f08a2495df0dbc1b6812915dd3136092816298971cb439784c10d6612a25c4c75d171131261bf839511dd311e3b1895e8fff1ffc347867912093116211842509091ffe3ff88f6988715544c489830b4a1bf425485cf11a2039c5d846bb8ee21f0c3e084d50ea21aec1b682650e1d31061b48292987f10042018094987b05b40b580c9025a30ee5d8898c987313ac30b4c3790f226241d287710aa2159c2aa8985131a01a42f7812d02d615240f98757155d1f16096816a8f871f143a287c2945f127c5174c3589aa133c3964c3389f614e22f1c69d0c8d177e2f1849d0bbd30c639b833a985f189c60c487590ea0252616c7770eb130ae35e82b49853159c5cb4c2784460aa41614c258552082a611c30b00ce0a6a610c07703da06c260fc8610fda000260ec37f129d306e08d81489007217c4014c198eda1c0432f4c178e8a1b843d241578a96153428585fc80db029c012815700d930560738c1397ae0cea608c5d70a5a14bc282858c981f23a41ed8998981b0f744cc483f907e125a605c0d906753026359872c980f0c941a64c058d861eaa601c313079e0cea600c31106b9)) (q (ReplayFast.packedGroup 6 0x6dc1dc487196d221c26a2c6211a89348e31386930c91294e6918d39150126a60648a52912327444d488911501359e2bd86129acb142c3ac4825946e1ea217ec82505f9358e1ac8cef06b53586315864c9abf0a0c0fd828087e70fcc1ad4cf5819e14724e6c9db002600240088884922b273448a48b58f121e1c45a800919e9357636d87a49ab71e1c3c48cfa9ab31e1c3c489d39a92274a6abccfb0dc226526aac4e30c29354e02781d9029934266848d518dc61bb46834d498db61b9c683c9d700260024008801493a7281c4e986e100260024683484d9a921b8c4264d4f86ea092c32a4d4d8ec22cba6a5c4e90c29352649386db1245351e3c387891275223e44789129a8b084431d4d3b809e34ea6a1c217147133d645a87870f1233d26a0c27d00360a0269fc05304fd34f61a6834f06460eb269dc1df029921363748a06908f109c2148758908b146c257851c8b731fe442385b88bcf34dc402880b108a21342f384fb154a146c25785b89a73107c20d851c83af075c0dd81469a6f13f42c8851a9a6b201440388290fe213fc28d851d095e10f240dc81b03c934be28e84390fe12c7e58f864c91f723ec6974d3384760d3a698c0e1180534be00480130022213a696c4fd0b4e146a2f1c4430bc534ae049808d061934a63c386d50f55245600489149a4f092c692c11106e933ee4c48cfa90c300244304d23807600e40a44d038c3a19cc31d493b9276340a690c32305060a04106824b06960dc40648d1f8222052268ec6b30e1d25564aa8013001200444404bb58aca036c5da4d1b86460d1a68cc23d068d345e215863c9a2b10bc31e483f8b4e16b441f4d138fee20ac2304d118ed2094c339861d0cad343e0708387067933c60048cf09a1b1b8c3d64d0b8d861eb20f0c04f03c20532346c0530d1a0a0a684c91b124e1b8467bc00919ed341e008885e9a0b24ec3d687a90da21b843c48d0380260044004886e99f7004c008800910f5223e3d487890f5a1bb436c898919f6004c44747838f060eca679c96f19e53406193888499e733ec6794cff865203cc1a44cfd8a8e1524023850b0a1a004c2134cfb8f521eb43c387890dda002267cc1b1035a03cc0c74cf78022004c41e4cf5802600444324cf38f521eb43c387890dda33c6009801115152186009801110c12456009891499df093c1268be499db192c32484bd08a933ae3b687070cbd33a64fd86851201339e0e380c30275339603b82c299c71d3c2944ce1852e057414a4cdf89de186266ec4ef0e5d336e383862d0d8121d618282ff10e9336619582a90446097c105874706e20db409483f7012a018c18282928ddf114401986ef0599335e1548c43002533561998c990021334e27580b299a3221c2b88864999f1e542d14cc9918a15cc4e44a69999229a44584cc98ab615cc45c456d8ada22ec2b989be8adb15c42b688b0988b151c2a4877308d12fee3148758879b0cac1fd83cc96cf0ccc19884a296732ae453582c9097e14b255cc4c1097a14b252cc75d171209a442c49b782ee0fe41e149b386560fec3c883c4935f017405949ad8e962ae24d5c6210e8525462cc879512a2269e19883ca934b1d3c29549a182da058c2bc813a933f1d5c296499b918e085c470498386220d6a4a8c7950946061c19983ca8cc7198c3a38666830f061c2514935939a0aa41568009122b004443448f58eae0cc446ac4230a59087e60f87f3103e20e4364821e915f0b2416186d30dbe004c0048244912b2624156800913120aa4156888f802221ea444c76b1989005644c8014910f223c4a84885913a24d2432c865115d2206439891490f721e447a486f90de2352434c8891341219e446887a90c72254431486190ce218242fc89310bd21664508858909f21a4427483d90d620f241bc881106d21f63c48bfa906300c45b344d189a22ce2254c8870951209e4428830806f00dc4134425808e109220cc87d083121fe0228a5888d71344235446789a2119a234c4d108d1118e264846288c31324230445f8992117a231c41d08c5118620e846088bf107422f44a990fe12a2009c0130951002600484a8802300442544015935e00524a8c9a7002924d64d98014915f22bc00a491592a2005247ac9830029235649a801490f7269400a4863935a0052430c8d50029217e4d5801490b326dc00a484f91ea005241ec915002920de4cd80149063267c00a482790f60052251c4a30029109621280148833106400a4427884e005224dc49b0029108e2118014885310a400a47fb904e1fea24bc84f092d022e427808a80032164000481590be2052415c85f1061208e43188368fe3218c3f8480d90c620aa402c861100920264308822892f20f424b408b901a022a402c80501151fde404808a80031fdc00047fb8ff60002577c3a515dd30d661a8c4497cb00ec5f24b2586562c925f4c42117d12cce2aa8bb095eb108c57a44d589aa2cca5bac39f16e92cde3ca8b36951f10a4547405980720162662c55719912fce2b58bf28d5f1dcc3574a1d8ed22872611c6a3184525a64b7896897f7141c5fd4b6788462d9a5b8c6d916e12cf63378b3c9673109459c4b1987222cfa57ec32b16312b9e1958afc95b70c9c56d4ad58d3e2b9a12ec03d04b9096601e8258823b00ec08e425b807a096a37cc4cd0df110f620d843c8bcf) (ReplayFast.packedGroup 6 0x5ec0d74bcf8ce218745e744dd89ba11e2519c42d086628ca73dc371039a0db250cce7b143222b2758c03108a93a2e47081051d153abe3c883fb0f7d00a601482929d5b14443ac4eab8b7e168a754c5091d4e1d5c1a54ea7844a08d42134ea58a5614a425d84569d47010c02283709d43098c200836c9d3f0a54013829a94ff0cb453f4e9d860a017474dc23105392df61968b7c9afb35f429c4e998f021e8a74bc0610892122274ac26506e139d60618e749d270184748c23905393a3e25e872e9d1b089411a8858955b0c9c5564e8b90be03cc4704e898f162182743c5a50f513a1625e84589d070cb4197887a9d0314a429380f7084539fe3638e7d8c3a19b431d4a19943222a273dce7b1cfa253a73dc38f1cf539f6498837d115939ee50c892c9cf301a414e4e7780ce0a7257ac6db15ea1e9c3a6864c8adf078c1cc856e9ceb071c09b4a778aea29da739c5ed0f1e1f02738c62d0df619a2737c32d04d20dc2736c167004a05aa735c38d06f6253a2d7c5b70b5d39a619684249bff1a1c6ff4e67940628043e589fe8faf39944cc87d7132939963f187eb1425398e002800f0489398614a80a9053132761708c9c9cbf0f841ed899697570cbc5d548d98c4e08e411384250cc9218619283c686e72364430436b86e60daa333c7730d361194333456f80a615bc0a64e5d8f161e544e64e5b85ce0bac1054e598f1e1dbc6b24aab845a2aaa72bc4a90022004c213842510ce17bc3b7854f0a8a15f409a4e55802200240864a918b022a4265ac6d31969394e28e873d0c712b3e56789669aef187c6bb4e49824a2a62722c12d0eee15e453a4c2986fe3882602c42f185120a6602863a8877307c414843a959f0e441ed8e451c9225c40738c1512ea1f7c3f3897d12f6394c27486a3159e2442729c8f1042e0d02728cb7306e930561ed83910ac616c460a4ac5874a2b12727c4651b2d39263f48e489c9b05b40e081689c9339244ba4e4b9bea14a2724c7df0faa25f42e488249c8f389c4be4e4592d6244472289710fd225d43ef87e70faa25f44bd897f0f0a1b8c5184e4587b60e440738e43885e159c59542d785ae0b4c32a4e418eb61d843b1875d12e625344bf857d04ca0e9409685ef1c7f0dc43ab8aa0957b1db455e4e3d86721cfc31e4e3b84261fca56fc69115bd38e637d862d199538de37d862d0cc138c64b785c51c6138d61838b7a968731b47168b429c671b443d34e318bb233c2617c691185d38be2f787bc9c5b1c043b687bd03a21efa715c311181538a652a82530e7e1952713c7df12cd389622e85349c47146439d87a2965b10bc5964e2186220ce270fc3070e5138761888bd09c37117429d4849909217a23fac24f049a1fd270cc20d0c95384e3b4811b0aba11747094e178e7e195a70ac5ef0a8a151c3a7850d026a07343e04dcf870e373a709c35d1c231d0429c4e0f8d8a08445194e0d8ed2046c705c45d186538260a48e07819e037c3f84355870e0d540a5476584a60fbc3b2838118e538163a4852a9c0703645ee4e0199520ce2633c6c718cd37fe2178ca29bfb169428d4dfb85f21a0410b827c9bf308341a04df7841a37d6064834099870d04661833a9be7009401782989be308c403e82cd05861adc15c4def8a0a286a6f6c0b7023937ae3a98747173937a6196877504d20dd26f3c7ab0e9a19226f2c42f12ed378e2a58545039e02ec09a4c378bae30120abc5470a96055c3ab81d1186d378622e86589b9b37343234ddf820614a26eec4fb0a69376e28285269bb304442a34dd78e7a194a6eac5c10a51374e2238b4a9ba303645c74d03842e340a6e7c7410e6a358a6e6c03308a9372e1888c8e9b9311743294dc78f1217043d44ca381c2328a6e2c327074229fa6e1c6db0f4e2bd43a686469b830e6417c868c9b7708ac11f84a497ef0d2c5fb8329064e36ea6dfc6270cc936f63ab852895a71a7c5694dbb88a2108a6dcc35d06b200040dc8817023d36de1ee83d3125d36d617582ed0f7d36ce3f8882f08bd36b61728dac9b6336bc4428c838662320a6d7c33302f60f1a6d6c20505692d3e1858b4e9b5708bc5314ca38726085c65182170c7936a62938da78a52369601884569b47012c06b814c9b430c8c1d183709b3f14042818a329b3b0cb419784229b37046408a87f498970c242738c4a9b3311146ca864a9b2f17bc5334c958f260fec3b88c949b2b1d4c2954d938e161efa6c8c23d190d363e31c873d0a3136363158a509b170e6406d81db1719361647181051b093626466810511012ec6098850d15752a8e2ab8aa296a703cc1a645af8aae2ec22b2c5650b5d0fd618c83f514a9110e3ad875d0ec22e245d488a113be27244fc862709d215ec5b6846504d2197c2468b53090a1bec0148423088600426c3c75d0ec2280c4e489f909d215ec30c4d8591c603cc43149ab89fe147218fc31f1355360e416843c86430c846604d818c3e18e26bfc9c513ea2db450643f186320fc21f9c319022e0fca0dacb75036a2e326bec73d0cad35ee37e878d0f7935e60798105104d35de41c86210fe5359e2f78d6686ab0d54140416f82de06aa6bac6971ae71dd431782690cc1215e21c8219172d1b2e1e983d71261125e365849710ad35c604f814c9adf13f428c4d6d8c621b026b5c05308e935a62b989ba96d3014c23b43b98372))) (q (q (ReplayFast.packedGroup 6 0x5dc3e686c719061d3441d8f1d0662297c16188af1603083479647d799161f2c48347cd801a309c1828b008d8f0cc452f866d19061d340068007161a335c41d8f1d00fe0aa41e181770d8e032407e87cd0fae32763ef89908faf0cc452f866d19061d340068007161a335c41d8f1d00fe0aa41e181770d8e032407e87cd0f221f5c4cc894b118a0f74649c21717b91f5e1988a5f0cda320c3a6800d000e2c3466b883b1e3a01fc15483c302ee1b1c06480fd0f921f36641874505520cc45048a0f1292085c13a83af1472258c1b68d0303fa324a363c07f0baa1e443a78ab90a5a2ce4165842b1916083424c8a09156a283a336c2c1001a1f5c3e68f21039219b464e8c268cdb0cc452f82c10fae1f3479083bf1e4600340038b0d05523c9c33689650d8e32263ed89088d8f1b1c3f389308d8f085c3634965920e32244a3466d8662297c16087d70f9a3c841df8f23001a001c58682a91e4e25943368c67942628663ef89948cdb00340038b0d05520b04793866d0d8f1f6c504466d801a001c58682a905823c9c1988a5f0f9a3c841df8f230d860b240e482e1012a02c416582030cda0f8c3638909132e2524507839b0c3a31e431e8963085626cc38986c1002628462ea84c492cb1f5c4b283fb1422240c4838e7d1209284650887df1e562652508cf331211259624c8a13141239f450747cd801a001c58682a905823c9c1988a5f15623c7c16188af041a1f3458b83fb03da28644b288ed121223cc47783dd1c4125967988965128e26544b083dd1851259679a8f310fce319a3e6cf2d0f9a07bc51083f714323c943b287cb12ca282c4cc8f1914213cd63f389929e6725246248f248faf1e2c53d47cd9e621f343eb8a029e63265c797c7e714253cb64818909120e39fc4824f2b98ce264a3b2ca15128e1d944ca4c679262319c4c84f25932e284c17c8f248ecb28343b289609e53241c3e5890a9e4f08ac78b82ca9e4b24244b18a0916ca283a791c33105520f141e581c9058200340038b0d19163c7c457483b84561bac41d4f21855200340038b0d035a269c2ea80129e2f1b5c78b42c1855200340038b0d066201fc03b8013162e18c44d3879303922c942048e5b05de0b043604f1f855200340038b0d0662088c6138ce500fe004c31889a71cb6072404a4f1d801a001c586878b0bae1eac78dc6ed0db2004a78cc2f916c922be16486e5115d297e1148a5e9e2f1bac009467785c21022336c66d1cce281433b8a069ccf19cc3408a0c8cdb240c483866d12091f363e68e669e2b269c0094f1387ba0d02788c6c70c7d3c3e3d384c10f511ec633e825308ba1dac2ad8a550cae196439e87b10a693c361928348961b05fc3ca8b6716191a3606f885688671a2c029868d04fe39f431f8d4505ea10cc12ec7f110420972785c5d110493c2627c851a9e0f01fc1644eef9dde258a782c451133d3c0e39684b90e513c06234854e9dff0acc4d34c6b8d2231aa77ec6831ca710bc2b38e529df705fc0d64ef98dfa1f0a77bc07d0599216e027814a8117022c42d49a78f26269a367c6cf0c913bd615282c29de71e54778c17f078d310e35b8c429ddf1f744ad4eed8dc6243a62ac6d112a9202e2f7850d18a90486405881702413bae50583ef12b93ba636e86cf13993b9e2f7857d0c253b96375864c9dc708a411d8884984b0cc4317822318493b861bd83110ed2094c1ae4ec58e0a1ca275dc6e50da6273275bc17f035d1bee15686d30df61b02667c17f199d3ad66ca86469b9f1b8c4954a2f811e28ba377c44d0ddd37160068dc499b3003466c4b418eee2d025ffc39717fd34c61c78d3094ef141453b4d39808a011c3314d359a7234d22f3c4cb0bcd28be0238a2e9ac70e1c6b14d0f8622343a377c02d0ddd28ce1c08af68837106c519437d86fa260a3fac03d0fe9107e20f8dce9c531da47144d9b8076366a6ebc7671bad38d63a98eb698cf19dc633443b883610ea6f8c0071be1380e1ed8e029b8b003c6e24d9f883e367a66cc3a519b1335e1988cd6955f3a8c5574b418afe2d0246cc69511b129fe0068a7e9c1b154c7064d3b8dca38d21e4c76d07912ffe1898bfe87330e6469d48f5866623d2709c3871c2532ee1828cba97b71d2c75d46718ce22f6a74bc6a11d2d3a4e3508e929d431dc47504e2f8ede38ba5cec77717392eb63138bac96a70ca45a945e38dba178a6a6c5551a99296652c8ba897571ddc5d54e398eee3ad26a8c6971c712b7e36d8ade9a931b646a84cf78daa352266dc78d19b533ae3168cea99e3246c67b496f92de33c272ec7931cb9134602384d088d7011c2354469808e11a24efc9df00123b12669c07719a53b7e17c827c981f07bc6074edd8c3a19c468a4edb81fe3b6611a834a9daf393409d4ed5814e01ba769c2ad07953b46055806a9d9f11142954ecd8db21e9a709c2531c253b2e2dd85c700253b26219821b0c793b1e42885e89d8b277c009801110b128be387846909d6185c30781f1145d3b0e36c87ac857701d40028033004e0aec15f83c7016613140cf818a9baf375c29c4ec18e8e192275fc2650eea36fa65dc231197511fe2a7847f0a9130460838c109b7f1a546df4ebd8f0e1b543d34ebb8eae0d9c2a74467808e119a75cc32b04c60fdc1b64eb78a4e14a401880bb085129fe0078a7e9d6b1434098854e9d67) (ReplayFast.packedGroup 6 0xd2a4d3c12506e1246e19183a306911f2e3bb8b90894326243e584a113b5200e2e887ac89431f5425087cf946e1e9a3e6c0d90681015e02b88030fed1f2e3ef89888ecb08f4603471384a60d5a355c2311ded128648d898913ae12846a487df1d7519de3b78e1487eb0e241fa4603842e0dec13f44d586f631e223ec0b706b9044e18e811306b90efe2ec85c500250e06188837906710b064798155870a23ba09bc00d05520b0441d8137066205543c883c507fe0e0423e8a1882ab05441fb82a9058220ec09b87cb184a08a435582ca82a3003415482c1026e05444db81550703322c37282c882ab0aa40a889b3093220ea0a8c137107600340038b0d05520b047938381077e1354558815104461f3416581771675054600683bf0582001c58682a91e4e20ec09b838109aa23cc0a88309162e05520a8c15111e513561548c2705920b0c37282030c06241a1dfc381026e20ec3cb800d000e2c3415482c11e4e320c1e1879102ee1f341df82c905861b9458043bf99163ca21c0c2a90662003413a84d5077e1c441c08c8307861d343c881770416322c1148764877f135409b883b05520b0435582c88703135413a8137001a001c58682a905823c9c1788ab10e260e0416584c10dca06c45038995141a258407d839b12ca2d921c0c00d15620bc426a81371076001c58682a905823c9c1068229070219dc7918791077e06b42e787cf0fc626444c98b65129d1f3e4c787cf14051c4e0068ab105e2135409b883b0906001c58682a905823c9c00786ab059608341148381021e19dc0d3817719151aae3728a1889ab09d419886ab04521352388c2df04e11aae0068007161a0aa41608f27168220ea09bc83b001a001c58682a905823c9c0098cd70c62269c3c981770d560b2c16486c1041a08a41788c8b05c21c4409b871313660e0433b8b418fc23caa33bca0d12c22d9450341378d560aa40068007161a004c4d38177026e19da388c2a9001a001c5868013134e05dc16086ab0592322c16582290f9a18c466b883b1e4e241c30183f711d91aae23e86ab001a001c58680130da62652355c7df1075180e48189050c06083473f460385520cc41058e5b04e226cc794435f8c061ef21abc35f0e6e0d5a26acc07068e03ec1d643f790761f7c1fb899508fb1f6c41d43f784c204dc62483351076120c16082a9001a001c5868f23115e1e4c645801302ee1b941e182cb156208340d381ad01923c4c0aec1a5131505563e7890a82a31f844834137855226dc0068137191620ec50c883b055226cc3e5413786620aa43178269041608a43ba89b304c200340038b0d05823c9c16488af026e054423386ab1ae6135438882ef1bd20db409683ae82a304dc15482c1001a001c58683310c5e09a4105822904c222bc79387750d56199209bc00d000e2c3415483310c5e09a4105822904c20b0445782c90eea26cc09b84650cd21354388874f05de2d04657413782a2057419882a90c5e09a410582290eea26dc24182c1001a001c586800f0a221d6409b83f7077e02540d781ed021d04de3ba8269001e37a41b68155026d0576154800d000e2c34535819f1e29054615482c105921dd4134862f10761e5c241800d000e2c340a88a6b1cd6004c3c986b3164a35cc334815d0902334a0aec331001a001c58682a905823c9c13082690c5e082c11488af02a229ac00982c90d661aac6b94151801a001c58682a9066218bc134820b0452098416088af05921dd44db89b309063c9c00781ad0362043c0a883f7077e025426a8d730cd205741b8812d029e11f4233415d82ba1aac23ec47d016505463ba82691bd205441b64e6b94d6176a33bc2a905820b240068007161a004c66b8cdb0ced0e067358931070224b23e5c7e10f96266259dc4c1035902a6054806a94bf1cfc39983588e231e4c3c88710907700340038b0d1076297c73e87e50fce3c6c3d685d1131d297e5098d490f5a1744579899490770b04154800d000e2c3441d82cb04523c8c3c58b050faa265a41dcf1b1d7519b607480d5167637b2241c00d000e2c3415482c10662297c78e866d04c2120c457883b1e6139f63f3899690770aa41608483001a001c586833114be19b413088af1c41120e24182c1001a2ac479081c9191620ec710c7df18a5340e1cd8b39872a24c241dc00d09060b045588f210392322c78e8f308faf1f7c49844838cda098416087d71e3a0cc452f800d000e2c341548f271906335c1e1874f0f2205dc24181fd04d20b0c1658c8b1572032424c89491412350c4b1448385520f0c0bb800d000e2c3466b85d519061d143a7866d04c20b043eb862f1e3a0cc452f8f270416083441d894914121a141ca8b391916120c0d880c901fa28e41d7836d12c52ce64a482c916721b0c0648ca490770cc4641879114be20ec612c7c9129520ee1988a5f001a001c58682a905823c9c336862f0416083466b85d519061d143a782610fae0e54612883b167130961ca83c302ee1d146458483036220ee06480fd075e0db41a08a3910230f744a744838e8a1d3c408819b0cc2338c29684830d550b060068007161a01fc1608cd684c3098461247d79e3a2424363c7df11e519b678e82a9001a001c586866d1906335c1e1879100fe05dc36387cd121620ec3eb8908907700340038b0d0cda335c03f82a90786)) (q (ReplayFast.packedGroup 6 0x2443340a98fbe1f9c3b187610ebe07745e9813d066a1d6c0548a911aca27ac50789f71426282428285750e02085c7178e030f1a37a478f4d658ebe1d6c3c28d650ec228144fa8a311bdf1b8c48f4a918ec21d7c3ad8a9113d6283c4fb85811c9d2a463af875b0f0a2a446b2c5ef1ac92a463b0875f13c231d44f989f50b02172434b8abd09d21c04548840118da183c69c84d2815302a460885ef1bde27ac4b18a0f142614142ba86270d221c0455087c306d219826f7c5ef0f0a35963de8d5713ce1c044f44d578f0a17243d44c1188ce27cc61789f48153355c2bd8c11015235945094c119822279a6b2c57b0b9237ba6abc9e113ea1604054c44509d21a742478485015211ac28285ef1e7214ac5508025196f02ec08640a996ba31b401380a898b71c043488c2f0e4e116c26b847692031c0434b872683bb2f4c39b81dd18b6278c4c780e112022804651c3dd067524064f180e11202328c57289fa99471d8c4ad87370eb6323c3c283db079e237c4908975157e04dc19583fb0bb2326c7924c5b83ba2f4c39a87e9131623cc0708c5b0acb15944cb4c5b81c21e1462d8ae51321316e2b8873518b6169461bcabf122530661258dfa982327844f48bf588ca30ba5e2c7df12112c1e34b8c1883bb077456b8a010fbe263a56bc7e9120b1f744cb44338f2210ca414c013106d15b61ee83cf102225f4582843386561d620eec1dd06cf23cc3f4890083bb07743af882883bb0d9c5e9890503ba27ec4c782171c063cf446f41dd97a60d9c482813d0ada1d843c2875b0fd226444c6898500a610cc4ca87010f7a17d455d8ac30bae07744684abb932a1b446ab4433842e21dc4c0876315ca036406688d1186e10ca482c13d0ada1d8c3b087850eb6189c482898f137e256c4f780530a0a1d64196832f110e11445fa8c1111bd2416313813d0ec61d843c2875b0fd226344a785050eb20cac196832f12ce21ec2288bff18222342270c68f0d1627121b3cbd3027a0cd43ad836711e624043af876115ae15c40f1890511fe14142bb854b0a8a04442fa8ca312062c1c335867f19d6241c47d87010dc2138439343678ebe0d9c414c9930fd227f21b3c76317a620a42bb8505027a0cd439b875b08ca2aec53381110bea328c65b83671aca27ec10b8f1f0bae2f1446f43678f0a1d6c4c8894f042e3c7c2e98cfb0e0e18b433483670eb135962b881e3160d32de3358685196e257455e87011a2f0da43314b078a0a1ccc0a380c901b22c1c29588e11336345a651c4650aee14142228f190d2614ac2e985d719d63952414c7850e661d7c3b089f3194627c410b868515ca036446e85d71051328e31a86930c4e38545904bd38eba1cdc4cc890b1eaa328c5e989ed1e9a03846b2875d17121f9c50a8ef78d22370a5e9c75d1eaa26647ac875d0ec227e42ba850517122ea4450875b0b9229dc6ed8f21019228dc6ce87591e26189c5e94ca38eba266439b8f5713da03846518d65981a0cea651c75d0ec227e42bd8b8908ca2ea43ad8a370fce285477b8d650856282c3428ca29eaf1d744cc8f571eb31f7c50b4f578ec227e4282857b0b92286c50582171e3d3d563ae8bc1133135966a888a115be189c2f1844913be36746b24f538086011c2a545f9987e1f043df85f91ea31c1404a4dff921237fc4e34f4d9e9a27226ffca091bfe27aa7a7c043008a0daa7a6c90b141637fc4f64f4b946e29ea7a4c9e30ba2236a7a3ca030ba223a27a2c6270466192a7a1ce75078d26262b48988945f011c2f78b130f7a28bc61f4f418f0a2a6a79fc78d13993cf63c28a7a8a431d4c290864c9e77323c4f54f398b9612862828f18877f12841df4137894204da0a8c4a102a10fde25083f69e3b128478e4f1b89423c6a78bc4a11e2d22be25088ae9d971284765483b894220ea241c4a109052bd62508af49cab128472a4e578942395a5a1c4a11685055e25081569b8712846e14b4f89422d3a004c4a100110046250801090eb128443a4cd98942336267ec4a119f9004e2508012956312845584c3f894230fa58bc4a1162d2bbe2508aee991712846454aaf89422aba530c4a114c12b8e2508ae2964b1284592409589420252510c4a114413cde50783dd1325204640889629e67171436c89de9e5b069c0d88599031d29ae03f82c314d600bc0d84f2b92c61dac4fb4ae995d2244a794c107089a14ba793ce5f11ce0f744684c0d981a285a792c4a118ee004400484a9108d33562508c9b19aa00244234f23885614ba790c527006214a26d2c5270a522b1c6d24f1f8e6e3c7c29446fb8c5a1e4c37d4f1f81920cf278cc57714352b9639b8ae49e2b16fc2858cce9e270e4c39b833c940b26f44f08dff13e1270e5028dff138539fe5038e7f13891a06340863a97eb076c5fa4ef78d2e13a42424e7f9bfe27a273ec52900623672735c84d12521b7c5094e5b92c6255c2eb88cc9c3311142974e1593e21ba448f4de993d6239c2ea85c3139934662eb85c10ba60dca66bc7350e6e03845c1833d085638624c4c42f1705128625087e71311016600e8058970f1ddc1958b8699a70e2c5e84caf8ff620ca63cc2351601309e1928d1886fb046c1be4c2580fa06ba5c8c10312352d0606a833a967708b41208b0d8a12109a580c0ff069d276e102826c83bb07745fa49d78e9e153a4dbc3230746) (ReplayFast.packedGroup 6 0x2a43ae87370eb601844fe89e301c20cec4ad898f02620f6c1ee83cf11be2804490897507f60cac6d78261078e326c2ef82bd110d01860308737191e091c3f4898a80c31d8c3af8f5501521d743ad813100c2264c4af8f370fc60f6c1e788e3124a25e441d83fb0656326c6d785df078e218c15ecb2502fe08c41828bbf001104c619a874d0e9e1e143c8856d057901863b180a900c220441328130857b265c365896683c70f3c4be4131848e01b4070876310223d5439a875b0aca03842b881e30fc60f3c728897c80db262c1ee89ea80c315c43b182471eaa02a409e83350e6a1e5c69c806102620eac4a7887312ae0f6c1e780e1119a243c4a68261162e0af44a9806d0d2a26244ae406d92a601dc1828e9d11020ccc0bd83cb055a24d455f8eb3035a25740368683085e2e8c14e42bd90e62c5c18282610d3611940338ceb1d3a0a7449a82bd110104c60308f5507f604c40058003001a21ec1e78a8a8263091c7aa806107f604c4054813d0f2e34e45c18f55187e02a4132869b08ca2db4333806719d61c0478787a70de20c145c2413193160f3c4b840618ec6091c054813d066a1cd409883ab129e21cc4ab83db079e2334487894d04c236bc440807d04622dc449a8abf00c225744c48952926b17142ec895482633d5409e80a90f2e34e4123875d0eb6099449a8b830d36119433287550bbe1d6c05482650d361194332875506ea04cc098862f1eaa199c3868ceb1c6e10a404a805d170a0c1415a89b315e2335e4b383d511a12e0e05485710e6a2e0c4c2898919ae26425c1c0e1015209942b88f550e6a1d6c0f183cf1cb6051c0888f23170637944b54e5b8152335e34a862719ad38de05482651eaa1d6c34d84650cce33ac332870d0eaa18bc1ba8131026610a404a805d00e62e1418280ad01620ad424489b300623cb25c2c0e101521cdc5c282969a731d84734898c926b262c1ed83cf11b624744b8832b136609846d783c70bbe21a40bf8b25046224d418286ed14890af6199817b07960afc3d6406184621a6c0308e9d053a0a6416f809502ee0f0c15e87aa98af1b543264c0b8ebe1d844f948358eaa09943328e9f1c29091e123883518ad2d6e3798eae906b1f7c12345438f1a2fea123c7630ec21d7c7aa80a9066a1d6c2a18993131a253c4cb850504ca1e1441a8b5b132a1a643808e371a7235cc1234b5b8a861f944c748358d2a189c5ad8f190eb1150e3af8f55015204f45798543106a283c6058ac30dc62492605c75f0e6e175c60588e2906b1d8c41a8b438fd2256a41ac0a91eaa20d434c87011a720cd43ad82651ae638dc330874d0c4e091c3f48a00848f17e43de830b0bea1cb43948f0301561b8c0048247052d20d634c87011a721d8463a89f704ca1e1455e86631c5a10042338b4f1685150e3b1875f0eb60f6c1e78e690a0a396c73f82650d321c0471b86610cc634643a687a912fa3c8c2a188349cd31d843af875b18ea27cc4fb82651cd13c9670a87589e3b174c65146898d12281c34189c49cff283c471892512f21e142eb8f1d07f610cc55f8c9b0c65396e282851312c625344668e5b121e1e143d586ed0db239fc4aa4f2387f60cac1ba4e5187f60cac72846898d1219fc4e04f1984ca38546df4d198a2634646f44e698f0a0f3c4b983fb065639a41e34f1384c60252765c44b0c9539fe2fa8cce9cfb06ac0d781c1014607da734ce7506e9393e7278a029cab14343ac4e4f8eba1fa44cc4e15865e39a2701c7db13d137fe2e385751d960024008842514cd37ee72a852a9a3f014c68f4d7f8af6185a6b2c5c90a0a15d478f4d258012004400988669a2f172428285750eb239f46ed4ca380220024009888684d709ac6924c5b8d1e1a144e043d787ae0ce25e9c7e513d1112e228844b152312a4502c0110026108a4e1c62b0eb10f2622586eb0c9d07762ea8f2881531cdc05488f3079223f40708ca303b91de63808e2e83bb02a41e488fd01c207745e9876111fe1d8c47788f312121e1458983fb140a23c21e4c0a903ba2f4c4798d57178902a63bc81dd17a604f419a83af01520f244c580e11386265c54889850ec6253c39b875b16ea0cec08883d712ce2bfe1958afe95231d844c6857b0eb617bc3af899308ca15143a983c91316038457289910d26335a4e1c3c913161d844c685ef0ec6253c3ae87370eb61e143e083fb12ce323c480c3d51e1623421e4c761131a17bc3af89930eb614142ba8a671542116c2328111130a014c3478b750192036446885cb1e4611d2054c73701520f241ee8c8e8bc313a448043c983ba02a43f385130ec21d7c5e9875b079217842f78a911bfe39fc3c287bd0e02270a548c75f0ec2144c2f08a9117ea283c4e387010d1e014c717878f1dd2316a5fac78516af1b6c3d34a918ebe1d8428985e101c21d8c4b08a130f0a2c4c1fd897b140b0f3c61845e1982228121e4cbd303ba1f9c3b187610ebe2a442f7857b16ae2fd44b18a0f14261a5c23285e10e02345c1e44bf583ba15ec5e985ef015203843af87370eb61e143de8bf509d21c0430785d106760f6c4714bf5866a02a43f380e112ca3c4a5abcb57141e2fd45094b578af617bc3c28b1316ae1a746e14b5788da28344b08d7f06d21782548c7610ebe1d6c4fb8c7513e627d43c286970e0213a46b98b570f7a24042f686e10022)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec4f182170a0a39145c285491c9610ac2fa85d30a56328c080862d1e492966512815907b61fa44f18b0911bd28964f78159072a055c3b187610eba1cdc3ad8c7513e2085c51289e115ca032407388dd06722cfc09883dd12e627dc48f83fb065620ec64d85df078e37fc43380a902fe17640044a25842e1d841ca8737144a2fe44fb4a25842e31d41ca81570ec21d7439b833907b60f3c46e891f12e603f42eb83fb0656177c05449ef93de263c48289ef131e1f9477b899493df1f8c357890b8fd21f7c50046af82ae1e143f487e713fe1c0435748ab964a03e402d81ed02c91f8e3b086618cc22632357c6db199519863f489ee82b309d40308159117a32440308763115209d419a83af115a0e540ab87370eb60ce459f816f11560fec1958abd06da3064460415980c21d8c4548761117209d419a83af115a055c3ad862702b217bc3f388c10e021a4471786610f860da43db453d8fbe230a221c6d70c99056603087e91175055e3b0875d00c21d6c5d488c5114227e4096815702b2242c1d282651c3e2eac1b88ab1065a216402f8293046224aa0acc75d00c223143b089f902b215f472741598eba018446281571eaa07bc4748c0f072a1cdc0ac8a2513d905663ae876113f22ea4096875b0a0a152430385291e42056422144998932285a221c75d0ec227e45d4812d0eb639140788e1514b20dc20abc75d0ec227e403088c517521d6c5db8a150886242c0ab85790afe15f44f689c914061f8c51b8e350c4e1a4472a832d04d21d6429e8664888704b445083a504ca1a6441a8e5082af1d742218a0b13320e4439b821714fa1d742218a0b042e2edc50a815713320e4403088c50ec227e45d4812d1aca27b42b286010eba1d844fc8ba91392361c34b8bb11aa21abc2e685bd001229620abc75d00c223143b089f9175204b4450875b14b6242c1d282650d3220d40ab4a5b8eba266450583910e6e085c52d8a7d981a0ce252dc75d1416085c1c888a100c223145d48a7d13da28dc57280e711d22c642b2897f139224ac52d8b2494fb0e443ae876113f201844628737161223a41ed833888871d745db8a1513321d844fc8ba90eb61a4472b8a03088611b47ac8627114229f456f8a371caa2b1c00384549c6f0e9413288351c6d395e3ae876113f22ea43ad87e30db639545d6822b1255395631388a10db62b7c51b8bad006621646ce8e549ca32eac1b8832d10b138de71b8dbe82af055c71bce1506e138d66f28a0a8fc71d744cc87e3142d387e1d2826506d52ede3ae8bb6969711445a54c6d89da31b2701c129159137fe3c88dae9be7114411f864c9bcb085c2b24d738d32387a6b4c78f0bea1ef2665c6270d222b7c66587270e522b1c05884f29aaf07442024d398022219268bc16702da04ac031809499d707b404a4cd7855a336a65fc0091cad1ede3a8874f06de1edc2a44cab84ca0e9461880950eaa1c342684a2f825a15f42f7854708d21524282874f145e17e427481f30c2d30e65308c3894b70c240f68a5a988f0e3439b833881531e440544c319d4630fc5774ae184be2b825fdc23900e600d25dfcbfb08952e8e1f186f30bca1f0a5c2c7330c792e0e07c805b02d92bb60328094906b017c1d2826506d60dc441a8df31562058a549c05f1cda05a4558802f05251596399856494fb172468b8ddb0f0e1e2422549e781da21ea46dc7a91e1e1e9c4748f331255159621786870c7905be57688ac815330845924061872e1cdc2b2816f0ebe236c0b7875f0ec6257c0308b89181617bc054875b0aea14145338f530a9211a409989e70d4613a45a7860f0b7630d24f3c16f00c22e243af8d57141e264c3f08a0c91b7323c4f3416f8aca1cdc0b788db0ec6323c4ab49898f0a1ef246dc16f175201843b1894f1aae1b2e3ef8962848f1c0446d416f8aca05bc3658a7d0152099439b82470e022a4c79d42478eb602a4030898911b6091a5b6c56b1ad12a4e39b833b0fb603844f448db8d32236a4c4c7611311134633484d10cc129f63b086cb02de159403080a914fa26344cb85ef0aea14145508a930e02314a549c761131a09943ad8a930d32314a53eca770fbe018439b833b0a0a15d406480d914fa239a549c5750a0a3d4c3308d730c5a38d42dd8dfe94ef1d844b8c7df13ed236e6558e2e8d9705bc3ae8f59133105be2b287370d9629dc1f1840307f610045b68c8f0aca018430087310e6e2a4c4b8833b019203647a488db076a07c40b749898e6e26225b6cd5700c129de3b080610f0a159439b875b16261efc73987071a4a25e45188989991e27824bcc6ed123d1cd6383862d0cd11b2e3ae85650e6e1b2c3ae876113f2018453b80c918611b2e64789ec8acb1594365875f188d1b2e3ae85651712302c030875b06a204c43af8993079e1b2c4bc45658aca1cd43b188108e6b1d742b280610ec6253c1ed8f0b1199159603080a90eba04f43ad83510aca3034098873503c61b2e1fd8b1283c70cd40f186cb07ba259a0f1c1e3132d1cd63b0898d07ba34e22b2c35100c202a43ae813d0eb61e5c2b281311a722c4c1fd8f0b0ccf335c2b6c3db079e233a2b2c7970c0222844cc83db079e23a47a3892b12fe2c141308b2503e20c1403b81ad02fe05ec42c8231135e2dc427289de857b002c0018862848f32fc70189ea80c31d8c3af82471eaa) (ReplayFast.packedGroup 6 0x248c2178916961324a41e98910960f0904116884e890312042344af186460e945848af1160d2c26034805f0082040c1a58225046e2c347524b07820605a41a58edb0086089475384230a552bc6077812502d12a6654c810108492b16080887a94b7296c4c848d984ca1dd434a88d915892bb60648b32956701a41d286a115c21234245844915663674092816b015e2aba572c59f0a21102e205828292bf05dc4af48bf87a222fa563c4450d3a121254dc777025a29f60b48167014e2aba53bc9670cce293221dc4b108750816195820494e71d5c70a8b9c94b7187452cc66f0cad293e72e8ae29463088c14982ff060a0252517c3d1079e232a512c93f07b623724fec00300be27bc17f823113f7098c14942598fe2208412c49ef80be03e44f1816303ce025246ac42711a9278e03181ed02c526fe0f38cea93373d3c789836a92f3187468a49778dbe322c166496982222cba40bc7c9132d047640b811c92bf079c0d34205840a22ea4a6c03b007e14ea49ac04115d92406005817b18e20252477c6e1127508161ba8205078922fe333892e91770dd41e282e504dd20d607780ff10f5202e0888d4c8fc716c40738b9513211f8656789768ebb03e443747338e6626643e9898e8e671fa43ea8a028e63132468946af807600fc619888a848f12ec123465d87220e6c4764611884a153a2b2c7751cdd14fe47683dd12111346578890c87ef10bc63f8b9486cf36dc0f18948848f2b7c36d845500662eb20acc78b0f4d055e07680f9110901b607680f910cd018607b810b108d011e3ad80610ebe1d8c0368c0b171222fc4af812d02ae27f42f7857d0a8e011c2348a2f0bde04b42be85490e9e151c023898916260bbc61c8c3e82af01b43af87e9132501b63b180610eb6055c036836702b231d445488ef10e6091c1fb8960848f15f42f787010d321de41238a2d0f861d3c1758b5901290fde3b181590fce253a0acc36702ae1d6c2b2826502b217bc1fb812d074a15f471f43f78eb6055c1b3856502b209941238061118201843f388ac82b315941b381570ec201843ad88b907ee05644fa43f7874a0994380869909a228b43aa8c3082b31d844c681590fc227da0acc7610aca263403088b907ee0f8c1b3815707f639040ac83910e621cdc29f89e10676032407388dd03de1744539453f82ae0d9c3c287610eb61594132898d00c222e41fb83fb1c8214fc2338dbf0e6a160c2e48a311b4a141c4bc8d248acb0d9c03681570ec201843ad88a311fe04b42f7857d15421d3c3bc8935120e1ccc64443678ec60d9c2b28eee87ef01843b083f71171159603681570ec61d6c1b38c7511de256c2b287e512c1159643987850e021a647168b4f1e0635a462a872886cf0184308806d0ec21d6c330812d06ce0e941328e1f06e22eac19685650fd21f9443d899500061a6441a461191761fa4456456584ca055c4438003187e32ec490453f80d21a6c562820d16310fde3b0806d11fe09941d281570eb6387c7a78b7d024a04a44338cab1976247a0d4c009002634e2036c15700c201b40d483f70afa22b429e87850ef21f9c46043f787ee263c48283f7035201b403088ad0afe26142bc898b131e055c3ad87850fca265438087bd0a7e30bc6f2899087ef242c0d4806d07ee1fa403088bb13f615e42bf89e31bca26fa1fbc6af035301b40ab87610ebe01844c688b90fc6160c2c389e1137a37944f887e7182105663b083dd07b60f3c1fb89f680db0e540ab87630ec21d7439b875b02b201b42b2898d129e17bc405812d1542151c3ab874f0a0a142c02389350cba262c530840307f630fc0c789010e66265c0d28c4f0676184446880c9014a06a2399c5ef13121c1c399490192ce24040f145658ec605642b2806d0d96055c53b85ef025a2a843a78779115524d638684010f8d22ae3ef8f2e8acb01b40ac81570ec61d6c3c285650bde1ef4383870d0e66010c0968a611dce16f42e689548e6717bc55085470a16011c5308ee70b9a002467e456582b201b42b287610e66266c4f8473382ae1e143b08a9b123d15960ab87850ec61d6c1ed83cf07ee17bc3de87070e1a159443988cd126a298430945658f0a2c4c1e783db07f62bc44b48cf287ef1d843ad8c7511ba247c4b985d11d860fec4018e7302631bb4692406d82b20e540ab87630ec21d7439b875b13de01b44c6894f132204b410b85650672253c0988f2703c62ba41fd832b07ee177c6ff88ab10f515964f7806d1322085c1ca8737067227bc0368991042e05641ca81570e66262c4a6856513092536036898f02b21d844c68763129e055c2328deb160e20ee3f289948e671e143b0898d0ec6253c096875b0a0a2c247a985491e3e199c2fa85d307f60cac4898c8319a901b6485806d144a27bc0ac839502ae1d8c399878510762574342821715ca039c4668b3f0c762534361890f19ae24d43d5483b9076293a4cdc217188d20ee09681570f0a1e5c3ae875b079e266c3f4892112ea0fec195883b0bbe37fc455888693370f6c1ca82750ada23844cd83fb1e461a1455e824b1dbe2392036c9ef02b2055c3b18a5900da293e1ca87370fd2293c4fd406d87ba0f6c03688111e4e078c574889d01fa0fec64d8de90151296651289ef02b20e543b1873714b2296c527895c94b7055c3c2839504ea1d6c09687e919d2)) (q (ReplayFast.packedGroup 6 0x396e3c587a70f523c3c6b48e5a9e77019c0594f258f263c92769cb0d0a39383e2d484210c7a383c31c4eb38f263b4a727c325001603cc7598e4f1ca1394e341842f1ca61e8428f4a4f835e06ac03f8077149d3cde1ef8f369b7f12fc6df4dcd9b9a192262acc55124d3cb61d386a31e5925164a28465127d31561d3822f09ea2a7c62a834e9e6f0f6c4a44d6f9a1a243a2d4c5a91add2b760738adc9e671e9c78787a91cb71b4472d4f2d80d22b2a1adc32307461f2a12ac35906b6095c12a8be49b3308bc1d64a919e42149c2208a90804b11142458485015601ac01380251b313ca63a9862f1d013c9635b83ca9e4704640a54e5586322f422c7c58f089534e603f8e5499cb01dc69c8ce49083201442084de9e3f1b743234f1d8f2a112a78dc6230ca5384608d8e109def3bdc2944f19820e06c2789c6e50e5d3bee77189289c2338445e84e819e423a0277bc5271e4203d421146cf8c521b3a77ac9db08ae12f41634eef8f161eaa774c451020214ba08ec03308450006000811c90071b8c4014ee78baa170c6124ea580d2017c7524e95821603dc4324e8b81fe09041a54e378cf219bc4e04deb846a37aa0efc03f007a195a0dbc6c90c7104863ba826506e902e60db80b9024101660ef80589c6b0e843ba8e948d7f1afc1048632963b0e8458e4da7845e301a1c1c3831cfd2b962bd8468818b03145724d778012004c4234cd5926a121a4d5c9ab01f60e9c1948e8a886f10dc28f4cb181ce0f6c51d42bb893a0aea608c769182121ce43988cc97f71a0c65846958eea1a52511c397144519ce3b4867297d71dc45fd469b8d362faa01cc03919a90aee04682ba98230e2460847b187121ec2618c3a31c6910862108d769527000c54945f98ee217e234ac6951c6d303e0018da693df000c4f746738ce6303a5d4c76b175128c60068a3097f70e9461847b78ee21eda02ec05d17f52fae2bf8bea86fb1dac1be412f865e04ba2a9c7670aa51cc601f873096470cac5914dd38b0a374a5e7c767179d22fe0c888be9db70e9c76d44338ee210ca76fc6951e89260e023898298e7011c639475d81f61d725d8c5c917613b0e3b88f2295ff1dc457f47358eda1cd2735c6351cd53aee3718eba970b1b6c77449db897e2e12172c2e513b53a8e03182929d3f0c5c19d4e8d808604cc04a4e8b909e0d3a73fc1db01b6051a73ec0ff01de221273bc111186538d671a8d1a9a4f349c0a548bb864622ec73a886096df1ddc5b74e6f8d6a18ca414c011001220a2734cb811cd12cbe48b8f1b165d39a63c3878906e52e062e68b809cb716f41b94d698ba22e225a9c05b016521ce4878873064a04dc5a98d69068a1e540bf85bf035607c45714e578476301a6b4c8cd121e04dc5a9823b068a22046c488e39d6601fc6124151864a238c0a889249a730ef40d3492391ce03cc6b4430d864a34e4491830d109d248e69c8c0690bf0c944708923026e3a2c603823b061a217a72aca21035939460bd8d8903553616029828090c7397477889cc861b002c72842bd854a0c320a8c151057a3614603823b10c639460bd8d891d6606ac727c07f00ee2b8c3ca8c249b1316fc2e78c25984a1e4c0084b53919a2d4c6c48c069c97249c11d8229002905d63518b4f1c96098c14a412f825e05d40634e4b8d462d3c73b80949c83097c14a4e3f8b9a1e9271aca9f109d38561c288a882ab2df40aa475d81da1d726f5c225110910d62da84350a31107620e84210ca5154e27d85531c492c1e11b8b0697731dd45dc4de78736228a427c84f1bcb08bc11282351079213e475823b0452213a2f3c1df0bcd2c6e1168b1a8a1f05ec73e8eb3018e01fc3a7850f1849376620681469ad335a44734dd592c60e844844dbf805a115263fcc7f0a3d36de1a3834919fe00bc1148884824300ec0904da7847e25da6c3c6df0e5d35a608288849acb014c347828291a7234c0798105083134e646388eb026e03cc082884e88e70c8c1d0834888c711cc23c867908c534d619183a1159934ce37087ac914b22d437688a49a2b1bb467d4d138dd2379a67ec39711592b7e59283091489091e6ae824715bd33ce27e84ff02e517763d48f0f0bb933ae2e28efa8bbb31dc2ee4ccf838a333a674c6290c91335e2ec86ed0f55335600d80e1042e013c029820f1a692d0618b8b4090a31fec4284b958e9e1e543c98b9496030e9c5568a9f1d1a2c0442c4b3b888a2d7459d852a99971b444ef4caf865203bc1a54c578c52315a524c3a7149132ae2838dd49923369c6ed4c89874e03ec1a7822f123d31fe064834e98f308bc1a74bb782fe17145db4bcd8cde2f321fbc5630d060fda54aca95126229265568a9f18f221ea4d5c3a71491035606a89aa958b0bfc77a448381e22b120eec4830eae1d3c2838509084e0f140ee82ad0011062e1e2818b079531c6224864e98ab03fc00a418b8392062a623c0ff1a6530e6095854694870ccc5214c25866605ec769801098331e2c55f85c50bb201f411f8b7100113046129867b0cb2297422d8dd8981f094c6664aeb84522baa605c45b0cad10e610c843897f308ec1a64bb781f230925d8c5c11e392ea61298bce972b112c2964b898f161ea25c2c02d08ad0b061608b7d87360e244a749e781f2279a5acccaf08c110260e18408965f1b640088009106d10e621c863c961b) (ReplayFast.packedGroup 6 0x4f440583ed079e289448f8973026e36bc4338147022219844ac87710656326c4a08ef3026119861f18daf026e219c60c89f100fa005c00189a3139e0fac51c8d4310c6083410988ff0eae2dc45f28ac519ae025c69280950b8a333c67543ed90161f5401c8a3704de0f8c1f689590ee219843f387bf13ea1bf47bb4941865604841b78ec3040a0a1c355486386220fac1c783e316160f140bb82a5012a025c5f282130679202e3f483e30faa00e451b8b130ede3da457946f186de0dd41d7828d050e1cba206c3c702ee0f1415280951de63aec64584e7148900e613787df007234c47b2403984de03841c7833500720c3c206832b06ce0cea206c7df04de0f8c4b1840d023617ec4fb40398fbe15ac44e826f008e0cd41f1813d00721dc437888e71ece305427d8a0111561f043df8e731ea2179437e8537139a04441b78375075e0a347898dad078a34c44be46f18fbe00e43b8856b113a09bc023833507c6144c09e8f6709f622ac48587c10f7e39cc2f286fd0a6e273408885cf1ebe0ebc1b7403984de03841c787df12c60c4401c8f27067517ee589890a80731f7c4b1826f081a046c01c890a881b15ac070838f1bb20fb61888f6280731f7c4b183e512fa09bc18883ed07d615ac4ec889d01c20e3c1f1833b081a2ba41e283c71bfe320c6d88a3917e60ab415281771eaa01f401c8863012a24242eec4e5060a26ba137c39d04dd166e08d8e7e87d30d346cc8348877f0f944b1426f98ee0fa4137894118ee0fa413783bf125a1dc43ea8a3707c639cc3df87e7128e1bf47ba893a8a231dc43e0851106e90efe63b83e904de0f9408d892f1282155c6b48e7f119509be1df87710faa28dc29883e30a26166c3e087bf0bca2bcc55e870510160c8c1b78375074209ba2cdc7d5146e1dc419183e31ce61efc78787a70d66179a1dfc7d5146e14c41f1859b0de21d2c3b68b4307ca046c2ee87a9077e3c3c3d385c50e2a35342f287c30d661c3c598896e8bbb1f5451b84fb0a2617744ba8bb5119d0efe3d487a70b8a35241df897b0da238c21dfc7a90b8a1e9c74483c5188605dc1df85fb18561f0a378c7d5146e0f8c3e085e511122d0a2cdc7d5146e155c1f18f0b0b361d2c3b686f10e2a396c1f2811b111239fc2f288cf0f860f1435e82e90e1d396e3ea8a37119a036c7438b328de3166c3ea8f0b146e3bec3788c178b7a1ea2378c3e50e961f5451b83e3182e25ec1e28f0f0f4e1adc3784c1782360f942ab83e3182e396c444896f0bca3be272dce7f1cb53bee466896101b635be60b8db50b7a35ba6dac96112aa1b445618da38b4a2cca60bc5cd182d166e3ea8a3707c61f043df8e730bca22242cd480d92c21bf47ba89548bcf12a47b9459b9e1e3dba288cdb504df09bc00782070eb2166c28843e998ee1f7c4a487e707d112ae6ea8db7125110f63798701199a283a1f4c7df0bce1dc42ab8efb0ef61e3c3c68f65139a3c1c4738e7f09560fa41f3832306a21f7c4d889d911360f8c088836f1baa036c0ed87610aae13ec1cc8807101a362c6d18aa3087a0c7c6cd4f079df61f7c2f3855707c6242c4b4c78d0f1e27343c88a130ee21d8444e8f590bca17cc4b48323113a0dd45bc8f0712513bee3ef8a130bce1d8444e855709f60f8c2898efb11ce2e6c5da8a0097370c8c3b885311ea2023c3e087bf1ce61794380853702220dbc1ba83a117353bee3ef85e706460f8c09e890b1bd7284c3b8889d0a62144c7a8808f011a07c427787c10f7e39cc2f286fd0e0227342e7807919be162c79d8d4d02220dd45cdc26f040e003c75645e78fbe258c1f2897d064a3d9408d83ed07d6226c2ab83e3027a2e6c3008d4d1cfe239c6ff83c51e9e0d3406485e7028d2e6e3ef896307ca25f4192811b0aae0f8c09e8a011cfe2e6c47380c91bfe0d346f58efa9e9f07fc6f589231e9d31de2b58c7707ca0f8c7b68f7112b23de43f389f49ef31f543b88a370f7e1bf43308f779ce634947bac6e10b9a2b0a7b8cf6d0fce0f8c3ea8a370fd23dc2378ccf71a921bc27b9c0111aed3dc6589876f1ed227fa7b7c7a70d6625527b6c7df13ee3d9c3f387df0f1e1e344e683e31426242c2f78f5b0f86239c3808b0f022239fa7b5c8e70b9e28027b3c7e907c61f7c4fb8b13140131de3f383e30fbe3d9c57983e30fbe31dc7b38f651ed53bee1d68efb069d31de7b289f7127e25cc1928afb1e1e1e9c63b86d11a4925063f489409ed71fa43b78a011ed31f043df8f0f0bea1bf46514f679eca2c4c4fb89f51e1e1e9c57d86d10b7a34927b2c7850f2225f27b1c0e1071e0cea789c4e706123c4a13cc2790ca9291615d8a4482430cac09083af15fd3d8677980089ebf138c3df87050f8217cc5898f51144201e47aeccdf1e76162a3d9c5f30f66322c3954f5b8bde1f0c7ac870100862c3a7acc4e30b9e3d62783c6e519163c1a7acc7c30c2a1c145104f019442173c5234b0f8bde1d143a78b0f1e013d463e087bf0be63d4279dcb4f1e753d5e3b08ddc9e9f0eb41a44bf9820a2fe25b9cb7315fd3d2619283c71e9214c473a8f4e9eab28840018b1310cd3d4e08288469e9f0c941e2890f0ee23b0c6d687be9e9b1e447798daf0f7e0f142888c2b04121d626d6c6bd1b5910de06f84369e9324ac490891f0f222c4a7a3c041008a0a5a7a2c4210c7939a655488031cd1))) (q (q (ReplayFast.packedGroup 6 0x15ac0e6804d12c227d408d8382809b01c421984cf009a25643ea8a37101a01c406d88cd082a2552026c07118ea10cc3ea8a37101a15ac0268abd0eda1c047168989080a17b4173880b0da2336a026c56b00e2013418c859b12e501363ea8a37101a15ac03880db03b600e41c1811b139e268c4f9804d137a13a44878d250b7a37bc561490f8dfa1b4439588df85e2105a267c7d500e210cc51b80db099e256460b880d1b6923363688da30f49202e40584fb1a49202e2f285ed198e3492267c7d5146e20342b580710706046c2678c171a49133e368815888671f7c2b589f70b36258a0e6c0710faa1dbc2f78433146e2c4c4c482ef1016237c20281cd119a1c1c26785cd0b7a341a267c4cf158523363ea8a371016258458985ef0ede2624177856b01b61c3c46686b31bfa1e9246fcb130bde1dbc4c4853107fe236c60b8cbf0243048449348db8d661e9a405cb130bde1dbc4c482ef1af61de440688db1016101413781cd08d2153c3ab850b0bcd236e406876f0bde35ec589853107fe305c65f480d8dc238fa219c4330fbe284a219c071101a1b2c3b785ef1af615ac06d81db00721f7c44e83830222236c3a7878f0a9e15244e6857b138e11a42198d8b1211236e4be8319136227645898e2f0ef21c14507880b009a09bc4e3480d8d961e4471786f30ef21dbc03880390fbe283c3208909101a38a2320c7911626227458b84ef0ef2283c71786f307fe144c5a788db061e237c4e38c9f0af61a8c033872f186a123c3208e5891bf1cfc3b1856b0cf219541a98e7e91b726c44ec85ef0ad6036c0ed80390706044402689c7193e15ec3518aa10a1630d2026c7630ad60132466c4f9119a2b942a4443389c61c0434c8f030f861c9c5588432809b01340a646418c823a140038e6e919b13e42a78111070501c61ce80708f6715ec61d44cf8ede2c4c2f784cf038626241778404899f1dbc58985ef1ace28d44c486150e3612e426740718f6601c43f488de80e31ecc03887d5146e1ea42e287e70faa28dc78787a70fd2328c36889fe911b33dc4e986d1140d218e3b58e109017070c20247b38faa01c478587350faa01c47858a371e651cd63f388e480e301c43ef88e71216252439a88ab027a1ecc64747cf80ce12223d9c715061e0c4c7b2897d07f637ac3e789f68e6b25246e5896284df13a42f78d7e84ab17942a940518bde14c43c88f15162638bc1ff826e809b01440268254895705ec6c48e4e87db06ec2f442518f220c943de87c10e0a2c5c5108250850f0c94446813717f2219c0798e511bfe0ff451041a187f60db20a1ce071a5d01c60d087df11ce242c191835109560a1c4fb856b113a04f445587e70f66100c20083fb187e288403c807102861e3c79f4143913a10045108c3f06460a1c4fb8771007220341288143082d09461f685bf148d050e3b0856b113a30fc04b84fb136227643b885e50bda202c29a89cd028604fc22d8d210502357c1418aa306c2008c39a8d9b04a2283a406c68f0cf61a144e38a0f141217843808b51170901c6277827505e224a45fc807718c202cc4e680710b7e17b46a547b3864625a46f54287921622743b885ef11561f3c2008c3f14423c0452385bf050e273203cc49d0b9e01e467c455789c61b943d942878f1a0fb20d0c0390faa04f414385570fbe258c08d890b115606841e6ce5512f906862988f2b11ce227427d8513160a0c940d083fd162e2884277880b148e0f3430b85a50b7e27342c586fd0f6a0eb457683489017179429b41a1864a239c44e83c7078a36bc0bb8f4f068e0d341d689230346066c0d082af012a13bc7ae47b58d4628b2378cd4b0b16184a207c90f119a0c94439840e850f0a1c1d887df113a239c4fb890b115617bc3e786610f1e1e343da89cd0de21b9449446618f9e17bc3b7889d0f7a0bbc37e8405144207241e6866113991f3e3b78b131ce63d6c79f46f1879a138c558872a8cc3142c7554287850e1e447138f64850f0a1c72345fb8ede28842f787bd1e2a1acc2f384b90867130430a4287850e0662207c13717f233fc440428787fa0ffc3ef890b1156227447389f71c5e2c5c2f7828687db1ef437e85e7079b173c6aa42879442291c2df8f0104df1bf465f41998bf625c20cbc5bd199504c63f38803142902e61e888da80731f5401c87df142e02e43f38dcf1429026606d8099029902e601c87d50fbe1f3c50b409981b6076c73f81970332026405c41218b9a1bb45614039881e04c42ab84fb0faa00e451b826f071e011c19a83e3027a372c3f487e707da1dc43e087bf0bca14dc0888287024234c44bd41218a62144c0908aff1d860ebc131870f0d721af41e680c508650a1e27d80470aae1f5451b87710f82179429b8111066a04f433082870bda202a143c13d0faa0cd451b838f09f6011c2ab87710f82179429b81110cc21efc37e86f1050e202e69889748de30c3c64745df861e0cea143c771066a177c1b78375051a3d441d782871a123372330c7710f820cac2ef86610b3a0f1a330caff075e3b0c143877106560a343df86fd0cc21bc44058bb31945202e66e8f508cc31b8c6d689b287db00e413780e112b625846b783ec882b16f47768ac287db00e41f187d5146e1efc739880c851b0dbc1ba828d075d04c62b584150faa00e451b826f01c20e3c19a87df07c6) (ReplayFast.packedGroup 6 0xc84020875b0ede1dc448f83ad081e33fc1a48347020a331441e85e503fe0f2c0d1813480830c8419287d5027a016402085cf0b7e02942f340598c020c941a483ad06a20fec7a4404186420c94289813d020a03cc423804100b20fec1d6834703fe080c06283ca80b30f1477982091d5901061908105064a03cc42380c9027a17bc0208a2116260fec58b83ad0f660d1c55582030eb213e42b58ed2803b0c940c8813d003a1d243ad876f0ee21db420780590312173c2df81d7069a04e46f241d7820a03cc0d1883d1dfe004a02cc275032215ac01c8137045e301c14381511af2032408d8cc506ae38340a3814903ae2a9412b8058831306443b8840f064a0c840c4834d1bca05ec6d781af0356028c58b41898ede247c190875b064a144c09e810501e6331441e85e5026b1dbc09a83fd162e28840c441358eda1dbc4d683c50f86066c15982af0de21c3a052c325020a03cc0d18eff108d01061fe83c505d21f1a00ec325003a173c2df85e7008208bc60381a31d65010600e80410b7e0c942e785e70b4a144c7a68321123e0ff45108b1718b210ac59980c9069a0d2411b8235044a0a4414784a502f6069c1e580a50d7a0d7c2478b0c808316fc19285cf0bce17bc3de86b90d7a1d641e5850d03460d3401bc22f06423a9a00ec0410c020c940c8856b00721f5409e813504a204dc69a822f1b562fe41438c07095621cc4698c75019200dc08d8cc519a605240eb8aa51a6e0c7418d801d10a217a2128c3250322144c09e8f4d06420ff41fd8a21162e09442c584eb0c2a179448f8889081d094658b83fd14420c9430986190bda1eec27280a50bce06c40d68365020a03cc1de8d6d094904d619281910bde2c4c3de83fd07fe0fec1288137045e2fe460384ab0192109409a86770a9e15ec3a984f9106e1474217842b10be3b7c68e864c84a32c4c1fe85ef0f7a3c5419285130642288458b85fb0c2a359c27280a50bce06c435c80c9020a03cc3ac845509f23a9c3268ed280830c94289813d063e0ecc020858b0d46094409b822f180e12ac1838f471ea5094618f83251e9a0c8458b82510f761ed21d9c5cf0b7e179c6bd86fd0be618141b2872b07072d3c183832086cb1ad479280c5818a1d62020c31f064a06442898365026e34d41178dab050e301c255830710e631d47a98cc5008201142f282970f7a1c7c30743659e9a0ff41908a2119be2c5a190c00b0006003441e431f84ea17bc78a82511af6002c001800d0952213c69d883c861b352468486d1124d014658b83fd0bde3c04028413982f636bc06383ff02710b5e3c8817b1b1236bc61283fd1a710a36463830d11d5013602682798faa065e3ef8a17146e1fa450187e7142a20343d381970f5109ae3d48b810db216f44ef41898c2a184c275858a8233036c2d74099922e1bb4597404d873a1f54026890b012328dc3f4807195e61e9c3718920809b1f9c026807101b60264048811913ea368c04c87d51049050e55880a7053504863b88095187e1c343df41198faa28dc3b88071032217bc58987bd08060fec08c87070242341c2de850b0b4606241978e390cb6396208cc7d5146e2c4c20087710bde1ef446d870e812301c40c8804d01321f5451b880d01b6076c01c8513027a0244277890f182e1dc42f383230bbe24ea048c119101a1dc415a809103ea050c6bd86f10b7a12a20a1c80d0bda12a4368890f0c0a1e9208cc80d0ee217bc5898d7b0232179c008801300121d5c1b2861082332c4c1fd84030765026603887df0ad60134509889d01321d343a8877b0f1e1e347b289cd04f227dc27d87610232283c380828d0ee230fc3e185e50be614dc135809482331f7c4fb84e31362276444d80db0a2604f408c8a090bc6271c2c58b330b4a095430741198ec213ec2b580db03b600e430e866f063e0c8420b8e7f029a050c04d82d70232201a13cc7df0f1e1e344e6889d0bde09e438087c3187e0a36625892884f31f7c3c7878d139a3d9444e877106a2283c13c84050d862e14260843284f317bc61f8b0f0f861c14746409980e21f7c44e8a13009a036c0ed8039013227dc15a84ef11be09e46368c6b138e2fbc504427980e201343b8856b0fbe284c04c89f70ec2227415a84fb01b6144c507846b051a25f41c18b3301b61f7c01c81db11be09e42d2847f09de27dc289813d0f7a1bc43078719014e162c5a2848888ff17b475d892884f313bc3ef89f70ec2276444d856b01b6076c01c8513027a3374395866b0de61eec59985a50b5616d430784171cfe0534551858b022a00743518be904f224221c1c7df1426227404c89f70ec213ec2b58513173634c44a442b58ee230fc7a8428d93ee22745098771027a32541fd832b173639cc3df87c11ea2273438285e50a6e04447618511051a097c78982b51365026603887df13b222743b88351032214c42f78b130ef217e46bd840307f625f423f89cd070616942b580db013111fe3ef8a0f080a1b0c26086dd0867327c50484158ce2271a202c7df0a6227642b580db080a169404cc41517ce026220ac56b01b62f5a04cc1db0072105c2b581db00720262202c4ef0bde15ac06d8c9f148e11a405184c5085639fc28e811109f2153a1d9c5bd0705026604c82d107650e0e28587790bde327c2d184691c7206220e6c54f08fe11a2026c7e700e2)) (q (ReplayFast.packedGroup 6 0x12ae2228df90c99126e21e8912891312a400980090022108c213852685f70bec140447f8f021d0a230c5e51c3510f636c8d148867046c2af87630d0a085c6a180cd01ba0d7412682530fe220bc23085390e7a18ec21d863c868f3c344b3424f869207fc1a341bd823613ec29c888906ba2f441268253049e06f43988461009e3824417441f8cfa361220cc11b10c6375c5d1853a880b1e4c78e43df8ee614143ac83271d0106863b881a087671bd478d433d8f1e2d4215fc67f1e2109163b8836d184630fa121c7850e65080607080d91316175c46841ff83fe0f7c498802f167223cc2028cfc83ff0f7c49882bf03fe00bc064820d0402090c122841907660cf47938340867b265c064813706790ece3d783b30e6510661ef82bf040200bc122824303fe265420c83df1262107c793813703c5107e1ef8df71261106651b8aa884030f7c49880c9041a244c1008340880b03c420c887a857f103c15f88f2867b2cd44b342bf87be340c49882bf03fe2654064820d0682370c20242bf83fe26541ef89310192083434f88f31a060d0419e84050626259c3c582be8833088c489440f8466244a15fc7a90f4e3c3c2e086d519f507fe1ef8931005e08340ff82bf1226088c43d80f1115a03241cb8340857f07fc489820187be24c4017822310f602f405f80f51e4e199c3c583cb057e1eac2e085d3112907fe1ef893110f207fc100840f083230dc2eb85c10ba6199c67d89131b7602f405f8eb2883323cc1ef80c9041a24c46818340881f07fc017840f10f608ac489440f880a0f7c49880c9041a03c46508340880b0f7c498802f081d08060ff88f304021012207c40f1e4d10161ef8931005e03241068d0306821014207cae901ea08ac43d42018f0e1e2467d85d30dce1eb20ffc8f307be24c401780c9041a264412182451cc607fc100840f01fa04dc650896706260cf2207c0c911a224c443c8d03080a0cf453b83410e7e062c72f868112a21b0c777440591a229dc1a0878b1cbd0f7e01780f707a721ec1148912876717243d687a90f122aea1d5c5c90a4d0e6607b8c0686eb0e5c19c436784be28c21b2c69f1b0d0d7e3b8869916910d1676b8168845b09041168426864300cc1a6431f86460e8476c431b8fbe33ea174c7df10f50b5e5ae822d0482109215ac2b511e60e7c45642b5873a379a159c89d0fbe21e2157c78f0b450a46321875883fb07f4100836c851f07cc399428d8ec2117433c86568507085c141408b899a022c37c428787ca334a135c6dd0e5d09460ac87a90b82352211ac26517721d5433242098b863ada101c07d006a1bbc15682c283af1b5c67441a38ea21f1a0ccc32f194d06263c8832b07f63d0c57f41518d4608cc2228c868273112c78f41358eaa18a42f34131844e0a5205cc1fb0fd901362ba8d96803b02e43ea801d009a252c3f4892b07b623a460681311405031610d8e3a8173007402687d5018a25fc1e98a17146e02e2062c01d0faa2f0400e87d5009a0314474892b07be285c582826b02b10316192801d0faa04f43ef8a17160a24ac09b8cd717f2031442c84ab0a1e1714612410f874231e2062c10501e6216200ec39d003902464888d3511e101e618c8cd280b3231c69a88c8803b016400e87d50121016600e87d5146e1ea43d385bd0fce0c3201cc30d0f4d0076026813d003a1d443c8878f0f1a0d9c58487df12fa27341e888e700721d446db878f0f1a273444e87910e8a1f9c50986e500b2322c201890b0aae3d6202cc07f16f6292c1648ee3068a023c04982e716f20dd406181af034e173c0fb4039809a0f444738db7027a0eb41178d3b11550076026801d007201644be83d111cd01661ef83d3119d00e6026801d1e4e15ac09e87df1292239c0ed80db125200e403c87e714260164485407992920e845b94039803a013479387df11ce24a406d8949136227642b58039027a258c3b18079075a242461387e71412284c342868d1aa639fc20f8cef02362ed421e89f71c5e280203cc90b0fce00743ef896311ce15ac73f801d0fbe284c473811b0c8227da02cc3fb19061dc458987bf0e0222ea00ec04d003a0d9c58480590fbe227448588ab056a02340f8830909de01e463089cd0bda295a052c5ad0b4e145c7a24059921600743ef897d12c60c6401c87e700b2334c4fb40598cc2284a028cf170c990076485801d066a04f402c83af009a14fc1ee889d15d20384028832b07f62bf464d8b2515fe3bcc1e38db1144200240888e750b9e17bc3d98b75138d014600e804d07ba227401c8811014a22ac028837d13ed029600e803901890166485804d003a0f7444e8ae900b20cac1fd8afd19362c947798db11442002403b85dc80b3013400e83dd15d2038419a80390a2604f440883ab014a227458b83ff07fa0cd409e8e1d18e62f844fb824b041a17bc78a8cbb00b20b5c08740a5803a013440883dd00720292062c37d0331029670e8b1313ed016604a8a21060a339200ec01d00871f7c4a4401d803a242a020c1af014606aa00ec325032200e400e8041026e2fe4255828d0832209c44280430946211c24d84a50ede1dc43b68d2512aa0544022c11b0e25010e026828d064a15ac01c813d0086011476183ad081e309c1a483470ec6224c064820d0d0a215c1cc841f1ac6146c3d08ca880830c940c88513027a) (ReplayFast.packedGroup 6 0x9dc400805491af14dc4ee826f0c3a3d044e848039232200c46b83e112d9200e40189d907ba261a4bcc53713ba09bc30e891913a23d043ed89d892db3d044ec453792de09bc30e89d112ea14dc36d815912da1f4c48c807115ea39a4106824292eb0e444c3496f8fa22752137c04704de2744337895a84df011c13789d50cea256a137c96f11f21a7c023895b0cf226e41378dc30a6f1f244ec426f8d3e0cd44ba826f116614dc4bbc9cb003a261a4bac9dd00e21f745fa89d884df1a7c2c3806909d21234235826f107b27742d7c7d5130d09be2748b29107a09ba29bc537088a16bc2c085c71bb611aa29bc4450b5e16045a6846b0a0a128479c853692df011c33d895a92d315cc5b449658ab6389233bc6df09d2161c34e872f0cee211c41e85f30c2d256e26484cd0ca51756504897d178624220eec13703ba2272255c1070e9e39742ea844d0a59125e31484aa818b031424b4959872e0e44456446f88de2ad24a8c4450b0a2032237cb6108de34424a0c10b1cad249637887c08b6b1b0c2da49238ad6304a490c30505fe0252038c071131d010602088390355243e1d2890b824a2bfa1dcc3b91bd923d63518e7891e32de416348eb865e269a038c0710f2e242a46fc2ad0dae0b2a46dc32307420d2a23fc31908fd2366315842891ab189c3ac42d785ae03dc3bc415382a63682469c00d1b85233e3a9864c919b0e8c1918e8a8eb71a943de46638d32198a281cbb1152107660a6814903b22f921eac50308d23912121c31307aa0ce2038ca01131e090c03846038222260a2fdc9ef06f704a404a41b981aa03a4210409b820617ea02bc3350c6a25944838d0f120e0dec19a863512ca2f84483875b066a18d44b2897901d2241c3ad83350c6a25944ea889704a60dec188804706ba13540dc8b650c060b5404d80568317003c15481370315232628286ef0eb117a62f489fe80a313042cc8d068007000c028422d800608b2223c003088d0f7e00183de8883000c22048c7800626fa122c00304890476001811c881b000c20641438006050a090c003024122ee0018a4e9143000c6bb489d80063bda3e2c0030f8905d600181749133000c56f41dd800607723bcc0030ef122560018ea89127000c5594887800625da43fc00311a902a600180a890f3000c68b469580061a52030c00300c121ce0018d9c90d7000c5fb41878006061a434c00311e9108e00184228853000c21444a38006128a252c0030949109e001842690bf000c622485b80062ac242bc003187d21460018b16909f000c57748478006322a269c00309a520f60018a609073000c571481180062c92406c003151d025600180949017175c53d8d590f59201e3ea8f4a8fff113450847cf8aee151235fc7df110a000c252801d10d21f5435f87e917611afe57d885889db1a8c27687ce8ccb1a6435e82650cc90eae00188650846109c2a8856b19a20eac43445b597ce1e8a19ec33d0b69194632886be87bf0f7c2da42d785ae16d21afc35f0b691f1e3288d1c839b19440e64121824216d211ac2350b691f1679485b48f6b2d542da47b39c6a16d23c9cebf0b691de659d85b4848f091c2da44818ca212023bac8d90b69081632882048acb15942da47739ae616d23b6ce1f0b6917862f085b48d371a6c2da46958d2a16d2388c6510e211d6e3288e668df71bec2da426184c216d23a2ce710b691cce6a885b48e632eb42da4713985e16d2387cd230b691c366ba85b48e1319443ff470796ba16d2134c2690b69119623285b48e071c0c2da47018e0e16d237ac7090b6918be31785b484cb09942da46f18eda16d2377c7730b691a6634c85b48d4f194435346bd8eea16d2349c6930b691a5e34b85b48d6b194443f42718ca209c2354c6510e1d09ce32882728cd319a42da46638cc616d2332c6650b69197e32f85b48d4b1c042da46918ca228fa319c6510c6518b631685b48c4f189c2da446b8ca211aa254c6510d4911a632884688567287c2da400d8d2216d2005c6510d51000e15980030f0e3b344354003801a000c00586b50952221c3f48878895316f42e684a88d6b2bec35a88a0867b1db4380833c8d73014c65c4443847a18a422146b58fa22264686886a8a47039c2914681872a0ce233bc3011d8919862b580e11ca62cb232dc68517b22e94652464381d22cac0118340818b031441c46418afe1f1231dc68319520dd2308c05f1d2104c612f81308bf714142bc85288bf31b6c3d645e98b922e222f1c69d1641177e11b864e8bbb1f5451b45b593261f7c50787d5146e3cd45068aa9124916be2748581158d151e53885468b5b076442d45238b6e2cca077c0ef18990146283852300a1169e1d2832d04be3a8c5f5459b8ea21ea22abc07d1e31149e1f08a3a87af0c4c1eb44cf8a4e358462b8507099d152e78b8d6080a31d4c2848051084d14de2dd8dfa822b14dc29a811516b110661c5875f0cf2117420c453b8fb6265a066c0cd1d3d145e2aa8f568a17078c574813713ce142a288c77116b5143e070824914461e84652450b826e06c40d5807d02f621ea281c0690af20e943bb812d1c8a2adc54c81688a031a8463841cb8b3a072a093c50d024e152a20dc5030a02367c20d81b6888f05fc0d78a4f00fa2d9a08fc35d06b206e408f4441888e110450244e58f1a364a267c6e70911))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160c2c08a6488ab13a439342fd818a1eaa126c77905f90766271845483ab085406e8be0819709340ec87330196052c0ea87f48d5b2a7c62384f510b10bee0238c00809f013c17d465389d207bc2c3860a88e30f8c26a430381b20f842db8922813b266404e89ed0fbe285c18187e90b010c0e4cc87df104a285a04ecb01118a00744cc408b88ba1874217855318662f3c3298671013a11c40dd82db0d5a1c5c04542738d4613a424742378c8204b41478aae800f08dc1d3800700be18444668299060609ca097c12501da278c09780948043008c010834089230e9c248496981f203b442c491d8b021e92340c2170d011dd634a81250ee9220e441891c91af19e46e4488391ae1f7c4f587d513da1b8c441496583e2025225ac647096a1c9a4adc0c50f4d24e62f083de90830c8c70145598ab224723c4c5d10a8915662ac884113d51bb635287728ab31bb43d38a370f5a1e1c3c4855912291bb642089eb0dda1b6448a87890f5216f43718bd28ca319443ac49198236297247cc8470e55235e3f389e8916713bc038489187b23a62441c7df14f227aa420c7df13150cf6351833c8f9f1dbc2e887c08f8b0e0c39645e387c2178a3adc0a7012901063ca817f008117f62de85cd0ced16be2ce85fc89931b3c76544bb8a0e16ec50d42d78a0a1bbc23287cf0d2e0b5a207c0c516ad0f7e378875a84871f141ef40c58bba12ec062840f11e503162ee8a370f16259c3c387890cee16bc25d820d018a24c4681824311a213243d640c5897608f4489404d809a03120ecc04d03b106e602681b88837013420d45b9809a16e2052c04d014920fe0268e0e907b01344204827809a3d12210c04d0841208e026883e8feb01343fa481b809a206a402c04d1501200e0268a528fdf01343f747f9809a1fe23fec04d10451fde02687fc8ef301344024733809a33ba383c04d0fed087e026821e8d7301345f4467d809a2f922d0c4e30c1512ee3c487870e9a12ec00880130012108c2d0864c8c8b1f444ca44bb8e9a1b9c32684bb0f59177e51b87890f0e1d34225867d0d7219142ef85d30f59177e3c3878908961c1c51b80110026177a383c7890f0e1d3c01780090ba614b235cc7870f12112c3a685af0c8d19f632686e70cef004400980090bbf1f5443d45af8f121e1c37385a18dd233c22cfcc49067115663e985cc86a71cfc1a986568a6b13ac24344938e3a124a266c04f02920534088809f17aa0dc2265c59f0b421d62264c5d9120a173a263c69f1b191256269860c892717b43e14491846e32ba026c04d13b21f7c4c342d789d211dc2f584650e661104242426f873e2e2a123c5051921090627185c70c190226349847705ae111438387790916121411b824102063b42043c6930c4e2c82042c60f015e183202ac76f0ba235ea026c04d12de021402a87870d710136042804d13ba28dc53c85d10cfa1acc54340858fca27543e98a3700ab2aa448c404d848e013449c8495092612440448087010a131c4e580550cd619ec33c86750cde23e44dc89d51122111436d85de80ab01544e7855904de091a263c9cf00aa15641238767099613246ee4055939e01544c382470ece132c26484c7139613ec2aa8534898f131c2c0860d0faa1f9c4ee8a3713aa2b0c27486db0e3636943a487bc898f091c2a88477137219e41374055907a17842f68247139e01544dc84c7099a09be3b384cb099209ba266c5551002272a263c2470cd619ec33a866f11f227544468383067b13a43974055848e273c33c855b0ece132c02a8616848f16bc4ee8785067a26e426484c71e1e1e9c3d486771396159c266833d0b5e27743c28f0f0f4e1ea433b82470daa27543f2867c8cef16042e087e50cee1b444ea433d867a261a370c5d1192d1ae63c486770b9a34ca33ec7a91e1e16f433b43878b021ea20dec387037910662ae84188c331d9c4b242598cfa1ae201ec03d04b104e624e81388a0711dc281437986f232c230bc7671c490e4e1c98dd08c2b09d44d5453788ee14da300c69f18f91626300858883ef18040fb45db8c02176a2c6c6010b1913ce30084f289ef180427b44f18c0213c22fec6010bf901c630b80708c271854038460f8c2601c2306c60f00e1182e30c807083e707cc03841e983d201c20f5c1eb00e117ae2f580708b7f16fc03845bd8b7a01c22ddc5bb00e1182630580708aeb15d4038457d8afa01c22bdc57b00e1161e2c380708c0f182403846058c1a01c2277c4ef00e113ae275807089d313a403845f38c0e01c22f8c60500e117be2f880708bdb17cc03845e18bda01c22e8c5ef00e1138e27180708b8f171c03845cf8b9e01c22e6c5cd00e1172e2e5807083df07bc03841f183e201c22e4c5d100e1160e2c180708b03172403844778b0201c219ec47700e21f543f389dd13aa178419e86d10dc219da400c0710b92160429b87a88cef004c0088009104d178e1cb8a3a8a6f1d3c3c387890a0513364e88683196511de3f4898684ef1a3c4b4426f8a6a015639e895a809b013403887dd13b2235c48c404d84de186c30e89d10a6e27744bc89d5009a246436f86770bc625dc459404d84de18744e8853713ba25e44ea880312ea189439e873f133a021444184cb099a1324263804708d226e433c8965139e1dbc02689cb0ace0ce432c833b191e2d0423b801f0fe2) (ReplayFast.packedGroup 6 0x1ddc0968ab700e60ec41e783d100b228bc26882cf13fa21ba02cc2750c2a0162039c12d074a09d403987d5013a2bfc0484073874a1ddc0968ab700e624bc268856d059e27f45454073874a04b457f807307b602a63ea894a80e71ddc1d2812d170e0fe475c809500c62bfc147816316060e943bb812d156e1f544b4406d91961d744f1405d85b60e944c6805d017a25cc57f812900e6243c433832b17d61e441fd8275123e30c464d887500ea08c451282cd00da3bc405484c11a4902f61e783d1030224fa02ec05d00e70cb412f80c1123d0176039805d05b61dc44c683a5123e02f4197890b11d62fac4b98063060a038c03d820d045e03fa071c00508ae392422c407b893e12f403d88f0817b01cc08e8423123e0b6c075840700e600b4215805d13e20e9418382b311ea19d430e8b470c7101ce16d8771074a01cc1af89f50d321a8c48f8245017a0a1411888eb10cd02f616d8245060e1ebc4c683a50fd21f7c4fb82350f0a1b8c05e80e301d6219c46e8925113237c2122c223061508d616d83a5127e0c8c5f58edb00c607cc077886681830b6c1d2877111d603ac5f58e7b19760d9c433407385b61ebc4c683a5048a01cc5f5808d00c608d448f8367060a3a7414e8867045e030211ac2db17d6018c1d282de80e70e94197832d10ce0f54197832d10ce0c8c49f824508ce0b6c3b8898d074a215c11a891f106e0bfc0398510848b0914203c9f506bf1f9c4c642df84ca185c14d424585b60e9416f8beb048a13b4235826485bf01a416d898d074a1d54187875706460cbc196835f127e219c23583911ba6122c27689e10b0e0ce460a820d11ba0a7414c82df00e5017602e898d05b61dc4034877508d6224c3f4858681ff2c6449f405d85b61dc41d2805d001e0cb412f80eb1cf628c448f405d88ce1e4c16d87af131a01744338491018302f449f405d80ba0b6c07f893f0472017c2338793131a0e9407188dd018201ce1d285fa80bb017c2338793074a023c02e840711ba231c03689e302da119c3c9840711ba01cc04788c70472017c16d83a50b12185c14e89af0d3e181c62086ba8c2f0c1448f405d81fe24fc233879305b6263430b845100ba144607188dc81633a4c0588e96880f03fc49f82db01c626321eace9d123d0b6e4c687d513f1060664488dc81c711a407187e90afa1b82071c67503021ebc05e83db07222dfc06480e713c20ce410687e901d60e942c18e4d01c506063af83a5061e1cfc18989730342092c288865481c703ac2c180e281d7017c031891710cd038e1d2816d03e60254060c925123d00f616d803c817b0e4449386750ebe0e9409e8275016a0cbc09280bd17d6227c4da80c1030225fc6018b3f01c6007c47482cf13f2156c15781fb0fda022c07542cf865e0e945b7850d04c604ba071c9b5113e049419780b5074a0d4413a80e701c627b41ea8a8d13f20abc12581fb06d600f40e482cf080d0abe1468bcf0c4a1fb20c0c32f030103064da889f016a0e4406480f101da27b44748567018106065738181012a031c1fc874906dd02f60928927074a018c05e892b12160abc0b187e903e50abe064833509a20e4419d8313122102f60318125016a0e441d28275017a227c4da828f02c605ac06480f101da15444f688e901830f6c56e833b0c86390c18a87ec817b0c140318125074a242c1c887e90fce07cc090816302d613bc06480f101da02f4060855101663184441856d00f6304c00885a50bc20aba493c9850faa1f7c3f38197138e27143c28a2683030604573809481ff03fc18f492585fe27ea48bc32d17d5169e3f389c486170cb42d3830b17d520de02f8e9a8ceb0e9433586750cf219bc4e289c1106e2b5448b483780c6017c44b8837065e2fac4e487d5130923961318094912f0e94196825f044e32b409882dd07060c1c094836b07f21b3c15b485989de12a237bc2311219185e078810110cd0ed64a3869f128505c622e87671afa185c146865903761ce437b83b50fee05c4763480780d2161c0b544f18ebe35f2015c031005626bc27884b9096e2c7a3c4c9eb02022212344c03110e512663e8849886f315d4282876f0f110af63ea8a1484a307cc0f5809482f314242134121808e225c3ea87e9115628dc50a8379140e0e1c4f4801d057a23042a885870afa271434489f5085e13ec045851d0192039c28c88e50b4a249c12881ef184206ac3d68961024205e418642bd900e23941ed83790faa28544558a370fd20e4400e80e7118209444b0892510b227d42aa825112c2249c3ea8a15115628dc1c88c130b4a300c3d6897b061a2bf41fd82bc924b281c72189c4900f1f5450a88ab0fd2201c2e489e90f5a007446081ef0c1e1784186490189d6025246fc5cd0b7a341a42cc5d110b2215c3e7485983e613ac03843798faa22ac51b837919ee1e9a3ffc56718250de645587d50fbe1fa42de8ac1124d0af63ea8a150fd2178425388ab10b21aa43e140ab88a201f401a820911be002437587ff177a2dec05582bc84a3249c1c287d50fd222ac51b8a151202230412889e906f22394491c5c90f5109462c182510b0225ec3d28c03061a03245534901803a1fd44f48f3d11c921663ea8a37124a2852412c79101da36bc42883fd07fe07b448047f587b638aa2c5c6130c1e13a42c5477988ee1cce274860a8e2f)) (q (ReplayFast.packedGroup 6 0xa2048c4cb0b45020e233866881030e8c191857d153501ee04a893503e614d40b5845b1ced01ce1b482eb012a24d403d406d87460c8c53e405d8faa0e8c42086ad125500c61d287e900620174486806d00e60242036c05d121a1fa40f98063006201b4015893d09f6250c1d285510b0e24dc039816301922fb2039c063074a02341b3892103e60494058886f04ca3a7403a8083016501763ea894b0ee21fa41d28beb10ae1d44197832d0f7e1f0443785ed00be0254131805c80db0e94036810101e221bc039808102520292041c4eb10b10206039806d020203c443787e90b060e940b581eb014901ce036810101e221bc196806317d602a2036c7e90b060e94036806300e6025409481eb02cd01ce036805f00d21fa42c18031121a01cc43785091d4901ce049892104c60cb411182a304163bd46ca406d8fd2160c1d281691c9a049406086f7074a1fa42c18e4d02da07cc04a8925121900d63ab8749109d00c63f483a500da017c11c8031127a160c0808b4b1dd205b401a85070a42171c2e581f300121b5c0404031806200ac2aa809c8063020c015806d00be1dd43b387e912660e94018866b0d4224dc22e855b01c624f403984fb0fb206cc0f581630192154c1d980c681c7160c080816880e7020c01886a1126e00ac2ad806d00be1dd422e866b0ece1fa449983a5127a13ec3ec80731296154c1d981bb018e03240b181f310ae266a063c8451a6e02f63fe8848806301b400280eb018e01b402f8239074a0a6413180830e2a1dd43f4808d03d6058c018864f0fb21f1c4a585ed0179020e036823900be001431a87e9074a251c1da80eb01c604a40f58163006202a43278403092501b63ea87e910da00ac1d2894b0ee203fc125825f04ca21bc1978125121e2b245f5836f125e025c03181f3012201b41f188070aa2160c0c888bf126e19d449e84fb025e251c277838315aa043c04180b2825f11743b08e1702e1043e31a8947076a0e0c13540ff8fd20e944a58771005623ac437832d156e089c31580ff1d422fac0d08cad0d42018c0f980b1056e1adc49b849f0ab6027449e85830a861934418816c81ff0e9419682271cc22faa075c3a50c2204c443740e3874a0e0c44b861110dd031e490890c8183029443740bd8ee2215c0d18bea816304a409283a500c632ec1b3886e814b0d9c486409d82520494088802b0a620e9403980690d421dd4570846b10de08e405888e5053101ce3b0853108ce24dc705879280bb0b8c37b829280b319bc666403588a208e401a402b8056016402e8777025a0e942be807314e62dbc131826501222abc04a880703a211a464b409180c601ee0f9816a80e701742be80590eee04b41d28e6d152607cc1b18aae80b301743bb812d074a1f2c3ab802b0afa29cc2a48e6d0bde07cc4cd402b8fd201741d28777025a2adc048893100e6016443d80f9005e00c408088d1131601ec4c280a50afa056c04e8469017a1f743e5836b132e1d545ed8b991322315c3258ad30c9a0a2401586e7133617dc67d40bd80ba01cc1d28777025a2adc02c887b014a15f401787dd132e02f44c883a50fa61f944cc8995162a290442b40bd80ba02942be8073074a1ddc0968ab700b221ec080898b012224c403d898501f22e6446840a580ba0e943bb812d156e016443d807b130a01cc080898b01f2234402f80c902d6029454981c304c6099404a846903e62e742b085b11e11029609683a50f961db43ab8469173901ee0398031005e017c09683a50c8215fc03d89911d261a84280885b015a123c4cd8723097213dc0f5407b874a017c320807300621a6c2bf8091126200bc023812d0c3a01ec3e5836b0eae092c5ce845b14b101ee02f83a51526216c0e1824b04c60a7404a866b015e302c243405980ba024449880470eee04b41d2832f175614340cc824b04ca016403486410afe08dc557885b024e1edc057845b14b61a8414e8291091d016602e8091126201cc078898b01da23441d28bab04ca098c3bb81990a1a032402c812d130a11a45ce854f0aa215f40e885b1012a1f744cb8b991322146c3a0833f0fca08344ca8b15148101ce1d28777025a2adc03d887b065e2eac0cc8a9b04c609942bf846900e501ee048893110ee01643bb812d074a005c02f816302d215442be857f0af226144c5807b011e024c1318aaf13360c3c17082930536083411c866b132210bc1fb833f01aa029203dc12d074a017c0b48579131615fc4c280910afa24c44f788d100f6027634a87e280f70e9409689ef11a20274195875700be05a42bc898b012224c4073857f0afa058c02c877708d2153c3ee81c509a6265c04a828f014617d405e807b06d502f63a8805f074a0d8c0a1829304721e9c78784a90da233ea04ec12d074a017c0b485791316024449880e70afe15f40b180590eee2dbc3e58aaf10b60a3c0518aff00f701ec11c803508562a5a03dc96706260cfc1068035122601ec2294091874a1ddc0968ab706461ecc6d08b1d106a098c54d857f08d201cc76d887a80e70e9454d857d025a143409780c71c7207242ce85af15fe063202cc3a50eee04b455b805900e620d4087891280e701643bb812d074a24c40398967170e2bfc75c83f913320254031828f02d61f4c2be407380b20e943bb812d156e0ec43338913059e27f443d4059874a) (ReplayFast.packedGroup 6 0x1d8c0898a5d083a063432c8e290076044408b861b0e72189422d814105aa012c2a88573028a117c13f882f106608343f887f7002e075404b80a9007201ac05080b1088a3b9406040b194d202c43e48cc88183111411a84a90886341a050c56b0aa22db44f484e90d3a1232025c3890cf6094c01d814105aa045c050845f105e20cc3f887f7009600646b840a185aa045c01d82530cf60e2412c809f027e0934208826e813f014c04f80a104de11e400c87fb183e20b440f822101c20cdc21f84b1018100fe1b18135052215cc01f4291826a0a444d8889b009f0e2433d836304a6013c38a822704ea00fc0c68a5d08da014c20f82590c36188c08b800b05ea08343838039056620ac00b802308c61364676864b03ae163c4024291871219ec1b18253009e1c5411382750ec60a4401f841d031a11b420f82590c36002c17a820d19da005c159403f871219ec129804f0ec6044c20e818d0cb22974312803f0282117c08b82f505310a462c08291100211a44de83790fa22722148c715071209d42368259001608346898038826b089c31a8363071209d41a88135052211b412c8469041a0d542c080c51aba27d400585050aea08dc6f18ec1111a17ac2a3887c86ab089c09a829113ee11b42348379142e0e2433d8e2907de265a09ac363026a27ac00e8996826b089c062813516ae089c1b1838904ea27140058259031a083430d8e6b0c9104d6113836304a619ec1c4813513d200744ca4135818a1b6c2fc869d09d21c9c2e685bd0e5e1c843a3813485230d542c080c51aba0a421aac9c713ee284c34e8445046a12845a682f98b8e2732148c9f509422712113c36306aa089c129867b07121d8c1a88e2914ba19cc32c81110236116c4f88425003a3bac05889e4844f15c411382530cf60e2413a8763022638a452e841d031a19cc32c803b0236045c3128623140e28240a082f105aa078422f846d05221a9c42680970e5e2ecc27941e1905e20cc3f887f700320782148c25314ba045c01d86731c5204fc15987f7171e0fdc14842278cf60e243b1842505f2094c113841d009e3504159435586c61f243ee835503190d7612085bb19f50d56129867b07121d8c39f861d1416297c1ae865907c6044408d845b13e21f3c3b785d113ad050620f8d411b6504fe0a0813f00320d5416a867c884b19cc4c8436386c6109446144a98d3a0092249c1a11b71124619480f7091f2ebc01c43638ce622f4247836311890ab61568038891f1f4c0c3448b8faa22b223ec7871c6511ee01c86e314f1061e0c387ad030e22943d441a98db200e20c3c1a90b9a22d40c2cecd007101d63c883c7166e06140c386a9012a01d46074459891e15ec23541a98b7a06a21eac45d07a9114e372803888771b7425a41a98b9a06a221bcc4b00710f7e2e883de884b1f7c456441b959a00e211dc23b0071106669a8038880f13d401c43f9888600e21f8c2f107e10fde06f88231a5a10dc40143f18e5e0fae36f803887ab1d7c5e642d189d20b421dacd0d00710dce1ce8373114d0ece3718038876323e401c4373870a1974018c03112590da611e803886c73d0401c435f8b7e0b5a19fc59300e104360f781e30a1604dc2df85cf184a21ea05fc0bf021908ae1158038865b3b3c70c87570a12141c26088a08643004c004801108490c7600e88bc8617294401c42fb8c5e10a216dc8b9003a2782119c23300710b5e16b85cd1ed50b5e4e685c906e50b4612880708543326401c40e385a20a82054c5510ae2157c49f856b127a15cc49b82db0b0212844a182d71bb610ac29b813d0f4a1b0c07180a9173e1bba071c5370b021e94361893f0942250c16b8ddb08562e7c4a240a98b02376c5fe85370a0a151453a8de30bd602a43448503150a038a16fc5811bb61dbc2e88a6708f6183216dc04312610b5e33782d70cfe251a16ccc9b00710b3e643803883671a1c2b4842f0d1a06cc28c42b7822205a2159c2530ed229b452e86250cf90abe36888ee853b211c457429b87fa0f1214cc82b0e0d0a4e5ff87e085232794504880b11c1077e30e81df0faa022a147c57514cd0a2627e85ab0a310a1606285c9157d09ae0f4896483b313a40ec411f9026047a12dc6e9007105a60b38ed502d1020e31782690d7a1c34041413b8a12141409d40398072244a122c73d0835090e3c387a88473233c5e342378a0a15d4294423588ee12ea113ca1d04ae0fac52f4223820614ba102c85b00e100e63ef89290faa24ac3f38a370fd22bec2de803881af0dfc30181628197052c0a4831907e60fc41ae881b01ae032a0e4c52d15720c8422b41c78bca1862058c76f016106de1bf831102362f4420c82fb05b2096a0d9c73d09fe068e0db883e8033006400f827e83430c7423e419985e20a020c6c7630cf629b20c0c31d198105c606287a882b71a3c0ad416b818a235203dc4fb0b0e023c032807b135205b20adc39f1a7d050e19689c28263092c666826480430ce471e8e01062a0c5c010843a825f2f3c01e88d6817302e41574061946e0e1a01bc5050a121d2419183a1006e0d2c0818a7f00c1043e191834c81ff0fec10240eb89d21832044c4e908ee02242358ac681c7175c44e40c78a5e10ac55a40c1895e1e8a058c57514e9013636286c9009902a67908cb70a5102960e385a2813b15d412140298066))) (q (q (ReplayFast.packedGroup 6 0x1626583834a8aff24e40cb45798b92194a2b7c61b0c3a19922b6c88f0b9a16f46ad849b0f4d15a60f7854285c3078c0288f2681fb03f42a140518b9604dc028889d02f2041c03e843d0a5e09ac01982e08407041c101437b8b96150a0b3c25102da059c031837a8547031453d426784ce0a8c6564285850a150a2b0c3e9075a101c2a3413b80de023409d43cd91860f344fb45398cde19fc35284f2897737142a342df86f215d416f846881ff141c25d40c38fd2247203ac2d906561e443b882c505fe0f1c07f807501862d8a05ec0bd0a71155e1f5873084c305041308547820603dc08586bf1d29150e2a3854311cd152e27183b08a8f23442ee87a707661cd2077c3a301dd083e1078315067101ee03d80948a871f7c46840bd837602f229bc2ef04a114461d983b50f4e28dc3c385108a6b101c41a83488a231f4c2fe40978456025a286c10b09261d54247450383c20cf20cbc197133112c62588908805f0fac16786471d6a00bc40644e789ce176a280c117045e0ab412c44fd918600744f544f7916200744dd44f581b2178a279c18d120d12e600984b8853318c414c86c089d71a7c36744dd8d0a10bc2b3883e89b713fc069851a89b30da412d864c89a71f7444244d1929e255c00e88a8863b0c744f244cb933e0b9c29644c7847608a40bc44bb8e9e117c0c5817885cf0b0c173834c8973004400484b48963258c25888c2896b1afc4324343865208ec1a1887e896327dc70989c685cf08ec0bc42e185ce0b84089431d863a2642180c041091900e618086488047008c01c405780ae00e203ac075007104360868038853b0a7401c44af906e00e2142c285007112a64128038892737cc01c448d91c600e2055c0ab00711216376803888c7311c01c445f928200e222dc4c70071062e0c58038888f248401c4003800600e2130c2610071110e37d8038887f1dcc01c443d8aae00e2212c44700710d9e1b38038828b051401c436586ca00e21f4c3e90071103620680388407080c01c441d958a00e2208cee70071075e0eb8038881f180401c415182a200e21fbc8bb00710fd6759803887e31aac01c43c99e5a00e21b1ccd700710d565db8038866f221c01c432d984a00e2184c3c900710c1e5358038826f04dc01c43059d7600e2180cf1700710bfe641803885770aec01c42f5996a00e216acd9100710b3656c80388597336401c42c9984200e2163cb7100710b1657e803885872b6c01c42bd902200e2159cacb00710a9e153803885470a8c01c42ab861200e2154c30100710a9617f803885330aac01c42918dae00e203ec07d00710a06154803884ff0b2c01c4259858e00e2126c2c9007101fe03f8038847f1bac01c423d858a00e2118c2cd007108be3698038845308a401c4227847e00e2110c30500710786183803883ab319c0d0c99503c217740d081d50f5107863f4899483bb2bac01c41d58b7a0c320d0c7a70f5a1e1c46f418d932a1fa40c64199845e00e20c6c995057a22ac09089470f0a0e1c4f4801d18aa23020a2c631187901de03b80388283369c01c40a98152251a09fc2a50071044e1618038816308c401c409f884614aa044c94f005623ca035c0c901fa3c9c5b5405180a200e2024c7650071008e11e8103088a01ac4d284431c0a0cb43264019807e006402485d1004615f46084049807e012404487d10faa1f244ca8967132e2e243c58e330bf9022604f89990fce1f7c50a840f142d01261c4831914aa0f945884019803200e43e887e7009200fc4cb8999146e29e43d485bd087901462e581dc80931f6c00cc0490162012450c813f009200fc01181130b0e014409f804908d600fc274869d01121214215855904a619ec1c4876306a2155427d818d0a3a006439f8871034214642d485b30d71014602887d7009104fe02481358fbe263208bc84700710146024846b00a2222c4d18023027a094c1c48763031a189408b83dd1319045e18883391476085424940c189d21a74397405180a202a406081138ec619ec1298de11451030601f80230b0e13a456380b18ce63272028c0a9031a187402840a982422652035c7531ba6254202bc6d70dd6341a028c05700a2279202bc763071219ec1298de1007e008c01c86df00a226ec2c384e90d3a1234035872e80a31d8c33d83890622094c6f0803f0046313c3ef804f834a23443298984809311ac01f802304a619ec1c48763009e27dc5098de1138e161c274867314121a74246804907e20a02027c0a9009e251c4ca8389031a1cfc30e8a0714aa2bdc1f1897b1d122e244ad8ebd00a1013e01f827500ae25ec1fa8a150ce6281c027803880af17a44f48057140e05c475e88de815302a4339840f0faa2642054ca3701430ecc3d3409f8ce6282a04bc54b007100fe3f4803e80d701240cc404f9e82284a01fc03f0fba265c025c25b12b500fe33987e91321008e1b1806b007e15c411382530cf60e243b1811314ba10740c686591c5200ec08b861b0c4a050416a81e108be014c12c820d0046013c735804b09ba10ac326404b85aa045c01d813f0ade0932011c38904a619ec52e83630ec61074035803f0ae21964089803b022e06343128e2902820b540f0845f04b2014c39c82270c6a012c04f84db00460aca035c2530cf60e2448c403f86c600fc3ed82270c6a094c33d838904ea) (ReplayFast.packedGroup 6 0x51c4b181110ee23abc76186f30a7204c2046c0151925018e1c78015046a018c24a85cb0b8e150c25c80d9092d01562a885730abe015404e407f8b7612e202ac7df13ee22ac2e8805501d609042dd89cc80c708fc14884b880b7030c1d980418fce048201fc137084a03d408384a2802b09e400a83cf07b6150c1ee8f650fd2248a00ac3db0a860f740f18137011a055c00a805b0082018c03f803f07ed01fe09b817b02ee221404a807d027e0d8a031c13702ae01dc03182c903da08840d380b302fe12dc4e6404187ba02b402d81e307b6150c0468015026e055c0578041139a01fc0d88e6503dd02be1ee83db00b6150c01fc7e9007d02b602d808d03c60f6c2a183dd066a02b468c829b007d02b600a813702ae010416483f7139a05dc03f84e50129016e0f183db0a86023400a83dd026e0cd424f84a7055a0fd41968177110a01f41b1829d1426016c4b182d90931016e1ed854303c604dc1ee849f094e0cb4442807d055a023400a83f502ee0d8c05681ed02ae016c15083e306a2258c19a83a901ad02b61ed854303c6023400a82a110a209e2046c3db0a86078c09b83dd09fa144c2738301110a01f425580ad1bd20ab40578093011a05dc59183c3034e214420440af83c60f7427e851307b602b46f482ad0a86172c09b84e70602221403e8209066a0d8c14e8e64815b07dc1ed854303c604dc1ee84fd09ce0c04442807d02de0cd421e81af037e02ac05380af015a080c1b182b0840704dc2738301110a12ac03e8209055a0f041de89cd081a0aec10142b187b6150c0f1813707ba13f42738301110a10f419a807d035e06fc10485d4815704dc27e84e70602221403e81af087a06fc2558209012a04fc158829d057a089c05542bd857a102a0fbc3db0a86078c1ee813709fa139c180888500fa08240b783350a0a173421e81af037e14b411b8033089a07dc00480ad0a0204dc2738301110a01f40d7843d037e284c29f8113040604fc3ad453f910a083408e80b10a5e14fc2bb85dd9b82271a2eac29d1e5d17361ee84fd07b6150c3f485ca86030ccc18044e7820e03d4442440d881a0a847b044a989c63a3a14dc883003a230c60a85430faa04dc0ab8015032e2c14254829b110a231c03e81b1118e01f44af81a7012a045c0bf84e716a50e461c8837284b31ad412c43df8e260f7c233429b827e0a6a16cc3fb05b117161d38199195d167e3f381d4827308d423b844509d21a745638b4d064204e43a980be8867172c09b80510f2237fc25a843d04d6182409f8c850f81102e1ce801d113626c450489491212258c4fb8685042e0c442cf843319a6014c20545c38ba2065a2d3c75117e115e6491854280eb0fec03a42e78eae0b9a2a0c5291b7a0b9a284c5070b0616ec29444f78ea20d32032c58700c913860d8854280cb01940f9816c835706ac2a144d38b8217e2252c29109250b9617286c0894326541da8816893b17142a143ab80fe150a1aac03f0a850b7e34784e105b70ed44e342a38b86150a05dc91d0dce1b5416d409d945615c45b6813d14d215441aa8581048e0a8c2828f21046e02741d580bb10be17ac6948828813b03142c083b5138a04f4315809d05be1f440cb42a385462db21aac571093a261451489c706aa169a05fc5c716bd027604e8505046e3c8405f88c889130e5c244833a892b286c250858f0ea6142424988668913032406c837b046d11f63ef897c88f713f44cb441d854e1b02208c78f12710eee397872b0d4e1c0a1dac3550b7a0ed21c0c4e90e590d7e27184950b410d5623e847b032e19dc2fe8d32860f09442be887885c7036c28f42db8b02160c24442d791e6007447e42c7842e09362178e3c835316f42e68cfa82c713dc4c2415985b62632013c7d5032e0e0456e85430ca615e401f85d5192a258a00ac3330662009c0ac8197002a1f2425284a30322221416b8b8882b30cc41998027002a21ec3ef84a50946064444282d715f500561998331004e1d4426980a10fca005201fc19106bd009e013816306aa06a40ac402781f201f44af82c7004e00fc0d383c1064a0d8c199832b075226820b1c07d01f2257c01f81a707820cac12682c7004e06c419283bb02c60576498815d132d058e04a807d01f2069c1b187510e961f540cb83a91706058c67385410f81093603e80f9007e06c40d3859907820eec3a8874b049a0d5400485cf060e0b8c3df81970faa2412126c03f01f201f40d383c1049a06a4208424d8ea21d5412686c088230c9407c807d12be00fc0d881a70b320f041b1829d0e961042163c07d01f200fc0d881a70b320f04192895f06c60a743a5827f09820024163841d082310440cb87d50b5f14ec4ca4411811e104220ec07d01f200fc0d881a70b320f0413f84c100120b1c4af836306660c94195809500b60ea40b189a102da339c2ed857c86c7111c0588112807f00fc20e83558ea20d541b18008849b0b8c12644e5827e0a7220ecad703dd104642884e4807f231c0f6803f032e21443a584e4856302c420e403f918e0ac43a88755007e1b040d483f18faa205a01fc8c703de1bcc37f86b305c61bd43858197065600fc4a787d912c100fe01f87d507e223ca15fc4cb069a10ac10682be821304242a1430188220c022d5c45d1af9167609281688b1f111411a809682ab055415a8c310cb9)) (q (ReplayFast.packedGroup 6 0x85636183fd13220fac12d85ae819b03340708249191e08543a087fb0a3a21146c14025915a154404e856b0abe1a4c2ac898d08ca009209bc395026e1b0c163836513210b1e09b87dd04b6265a09bc171115a04dc4c882c70ab203842b88395120a304c0628ad0858f021c4c28393120a0cb417e4137872a085c19c831312ce0d0448281371ddd05c60b8831f132e26541ff82c705d5100e3e4829a85d71f743e4826b0536065c18081d10afe170c1d884e909de138c233809519f60bac3a2435f93b61382163c3ff02e20c7c4cb8995072a0cd43a6840306be15640ae840b009e15a4236868f058e264400684090c8e373406484bf09c1102e0b8831f066a0d7c0ae85590806265c4ca85b70f9231a4133824f131a33ec2be85c309c61832204c995072a37e4398435f82e20ffc201858308060c7c4cb89950f920a6c133824f19f6138c2e3872b05520d7a201c31f12090ffe3618171132a0ff41f5899087fb0e541b2c685042e380218fc995072a0d9418f85590ba617046ad8abb0f4d0c7e4ca831f11a6264218fc3fd0b4a0ed42b183950d020c4c609896701ce127418f844319f50ff61ca83658bf2264434282171a1638020b8c3fd01920ffc2ac80e70fca15a43ed899706ca05c2200c5510aaa183c2e1898c82e305c41ca8339061e0c4c4b3878b035613840bd815700fa21ea1ffc7e50a76160c1fe80c919561604671849b123905c610b817113210ff61ca83fd1476253a1fec395068214ec10b8991041a0e5412d870f130a05ac526896682d71af41958b8902d616943ff855882d72e2412d852102d503d607a810710f50fee1518aa687ef09bc18043f581fa0dec297417f8d6e08c20abc28102ae05fc1e543e78aba306a1efc62d05b2065c33485c308cd0f76168819687b70414079887a81db03e4076887a87ab07a404a438383e20d4c30941c387c60ac415e81c3129e259c03883190af6334c4c640678d4613a404a838307aa019c254845887ab0e0c35184a909d909562e1825513190f3e2f883c1845e0ec21dec2a106010e2623b86070e560e2439743b38de60f5414d439f88a633ea1cbc2a101290e3e27487790d4618340e280ad0706302422043898d4e0a6a1bfc6f3040226321bcc1f1107107d634580a90d1e261433d84a109d20a6c3934191832207d20d3c1a70a8506b60d6854283d307a42a141f183e2150a1b2c5c90a850d8e2e7854286a716fc2a141e783ce150a03bc0770a8501f603e854281f303e42a14107820e150a082c1050a85066e0cd854283db07b42a1432d8bae150a076c0ed0a8503d607a854281e703cc2a140fb81f6150a18fc5d90a8505fe0bf8542833f067c2a1417782ee150a0cec19d0a8505f60be854282f705ec2a143158f5e17fa0cbc7bd032d0c0e3e0819686031efc0cb42f38f86065a16fc5ed032d0b66380819685a31c2c0cb42c987fa065a15ec3ff032d0aee20081968563100c0cb42ad8bea065a150c705032d0a7637e819685371a940cb42918f72065a13cc7bb032d09be1fd819684d71bc40cb42678f1e065a127c78d032d08e63b7819684471dc40cb42218f22065a107c57714dd01ee128807a822b253408a41bd8ed606f20efc76703bd022e3b3808a84130e24237410d821a3c9a01dc03b0cd9018e002806284071d9c2d5407386c201ca100c76711ad07de2858f268177031405d4167874a059a0f7c395041d008e2c28022837f161c1684039845600e2003c69f000d06de1cb830283631cdc1a941af8ae609ba0d0c3970cc1062e1cf8d6481870e4406141898f2a290a0b7c22b04cd055e198818a82ab0ed40d0414d8d3e225a09bc01b040104ce0f08364826318a425240ff864a03fa02bc3eb00ad04be085831e806f1d3c01b40d7873a035a04ec573013904861cd815481bb0ddc3a8824e81af0e2c4a740c39262340c1bf808881731d242f886071b5102be2c1822281571d2c544834a80eb1d246ef406381e2167202dc26b0a85014617983e7082d00fe2e384b880371fa41c78015007e1f7c3f3812100b6033400d89b1113600744418635066a04e44e3805112fa0c4c58c8c030faa1224106819713ee155c03180dd0171014600e88830b9604f402880af0aea07c405540638fce048400e8883007e04e4234813d066a09d41d7805b0fbe271c02982df0036172c1c780631cd600541bc89f7096211740c4847512fa10ac1898b19041a08e200dc7df00b626c444d87e70242018c00e8883007e18d41c780150a8603640ed87d5032e03345ff87f50fd22f7419d814d12fa3d944b1813900360c541ef807504ea1fb202dc05b007d02be09b84e7087a0c0443f405b803a220c2ef805a815b17840cb4063807e0074441813d0aa215cc2b8855f00c6027202ac777026617bc2a4403f811a1fa43ef8279015a01542a1801d110604f42e580af12fa04dc01f84e7091a221421e826b07fa10ca057c7df04f202b402a8543003a220c1c78015062622ac0578375042e086c1098909019a030c20883050909030e44d89b10fe2208402389c70c3a11a41bc89f7036e04ba057c5cb08ee13a407587790bda17841358117060a319202ac055011902b600e88830f0a016a046c7df0fce1fa450483b5140d01563f487e702420ed43ea81970fbe076c06c801d11060e3c00a804700aa02344848a3b0526) (ReplayFast.packedGroup 6 0x12d40da801d0ab21d4414385d30b8206140044287836a010c1918325003a15643ef87e9050e0be62dd82f882ff05fc08942a7877e25f2143c7510e961d543ea88ab02e20a743608301032e0a9c6ab41b580860c942cd847d008600742ac813d064e0ca425a87571e420c8c187801d0ab21f7c3f4857512c60a1c4fb404380861f9c05440438086006c00e81b50ab1010e00d8042863f263400d893e863b0f344be83e5132d0b9613582d9049e0b94334431b8cbe0994233431780fa03e42704315827e0f1217ec35f07e90bb6165814085d72e444b142d382120dec2a042cb85fe151a163caad0a8d08961128e40855f1494758429582e201c43958593062a09e2148c02111e505c602c87c900b21f540b841d18f9201620b0c01d110501661da81d102c20a8414885930b7606fc1388161052216ec1da805902b90a460b080590e3a1acc38c81d109d213041da89cd186a24ec23b8587122a12e40d2416189820584141c2650e9e099c127825e82c307442d282830b26165c2dd857f032e0794235874b052215642aa829517422ccc21580c907d213a42c38071090e05841a44295850616ec1a982910ab216941da815d18d2010a148c98d076a25c2141c22f05050a1611182bb06010a0e1da84c10636273212fc3210b8608e42a2857d03e907461f581d1011b02344c841d18982097c3358e370d06316c14d818303a223da12fc22f076a097c14284c1051e0a4413289bd0ec226ec2d28b33019213ec36182831052164c1a9857f03ca148c30e8b3d12a624dc106847f180e25aa148c25f050a26ec1da85a50d860a0c02c89370fbe0692147c267049e20a2142c25f050a159c2ac4285850a10bc2ac42858d8616946c785588507271c50489eb0d06159c2178d8e84bf16ec12f830484cb170c11c819684bf08bc26085bb063502f63d1877b0e721cec3be877f0c7202f414d81d0817b1d842ad845d085a02f430c425d8b8608e4147415f84460fda0a9c32318590046004832100260044214866881172db42b388b080b3016435986f309820ed40a983a3074e027c04589970492097204fc5bb0b06040c00480130022109c04f408b80b2054c1d383a30d661bcc260840301160d4c4aa801911f5022e0a98059074e0e8c38d84c10d860ed463185930f920a84128807107d6022a0a9c6b3098216941da81f50b2e16642ca85bb06a615640a9829b08f61f7c45680db02be0f641f5896710c20c941e582910ca1057e2ac88ad0ad616d423d41538916007440b405980b20c8c0af8bcb02a60fac02c815f076a1b0c2ac87d505420a6c3ef8a09060a164c0df841482a70fac02c815f0d6613040a9415f876a1acc26086c30b4a07d42c985970b760d4c13889970f92088c181826f1122259a02cc3eb0e3a1acc38c84c1076a057c12f8265049607d42dd84d1063a1d8c02c82718fbe13f202cc6f3132e1f2402c829a84bf057c1f586b30de613041da81f50b761564268831d04be23cc4cb80190805097e379801d0faa228c339829a82bf1c7438c86f3076a057c1768703054209943e4824882bf1c7438c825102be097c132c1990529097e1f5871b0d661bcc26086c3011601c42c9895511f633ec00c825d8faa0a6a045c3b50de615442c1857d0b0e156463a83f105361c24357808b0032254c338895c8117240c47f808b11ed0926484801912c5057e1da815f04e20fc414d415f84a21c6c38c84c1076a0664159834f020603ec0af833f18c508562c1810310d5083e1c88c1c8417035c70a88ac83a31a641358197060217c40e887c4840f1a64132829483eb12e467d41e58446065a0e7c251116602520a9ccfb0b26165c2ca8323076a265c3e482230afe0c0c3ac819705761a44319871b04a226dc103815300e1060e135874d04ce093c190865e814b073c05241238022060c09141b59a0a174c2e08d47055e1e9a0a7c7d3076904a608183a50202120c4988e8304be04a41b882230fa21f4c0a78189932a05c61da8996829f120c12f81011d061e5c07e8e5f03fe0b2c4b38781062604a41b5837107c61d1c5d3820a825304a40a7836681ff264415e82c9012a07cc45681f1076a265c07f85c3010a15442ba857b0ab226140b5c0db0b6e2e4a07fc3b5132e09bc15e82c9012a07cc45680d703e2074c4a783e3131a046c2af84f51262051c0a580c901b615640ad847701fe14a20adc98d0abe046c4c2846700a623cc431835708ba092c0a4c29b0cc504de28285750472170c107885e819b1cbc30981e9022d021e3ed87c9132a0a6c012c69708a900861ca8171115a00944c88685042e021c01082490ab1008643b85130041021e0128991042e1a140b888ad072a260443b837500a631740f7873f062e0a0c0ad8ec905a60972012c215026e09d419a8171075e22b41ca8025019a021c4c280530292259c5ff816b050a265a0b5c39502e222b413a8335075e04dc10a8025019a021c4c280530292259c1eb820d0e62314a0a4c6270926052406480d906f62e54434815710f605ec1bc81aa8293189c0a4834114760cec088820d129e0c3c2b2864d0d7a21ec0bc840503122efa066c27502e2009431a8215026e0cd41d788ad072a260443b855901c207d40f78249191e31445e48cc3019a0834187894f12ce20745c681b50d7a13340b581e518de265a0fac66b03e9)))) (q (q (q (ReplayFast.packedGroup 6 0xb6416880191dba09444a7898500e20ac448040219262085c68183e1052200843e688ac804324c468183e1042e37d404385590b0624c41f087db132a008410b80c6810f24c41f08d030fb626540108523041226344c285c30afa03aa010c797126205742dd85c70b0633ec127829d04ca31744a78223010e0794180825105be17c408b829480230044010812111e5021e16882848083161c39940218022340c15a8b7d01f6246a008c02111e60044451801b11da0b5c1bd810900860d241d68351011a01840438dd5057e13ca010c011004201bc2ac80610082021c3ef8949003602e2043c37b021215041af82e7058634f423b860503d207c41a181c9072e0ec2020c011004201bc2ac8061010e010405c855906f6284c4a481090a8234f423b820d0bb902e60c388c2810f1f7c010406f8a2600740c38270804f041425a4021804e0044046899718a601bc49880870ab20dec084854102ca0d7c17382c31a7a18140f481f106860082043c8ad130221dc289856b0172021c10680cf130a13a406f81e903e20254150837107620f044b3845303ea099c1328285131a134418c81bc81bf184c16f80ad1a7a045c1ed80f301de0bd40e58013075606b2067c42f010e083434288ad0ad6260443b8d3d01920bbc28e40838536020c13485c304ca0514309826709c6004a043c0cf130a13a404381e903e2045c04a82a107621cb43618b3d0d2d021e067898509d21a1405c88ad0ad6260430586130af6179416f898d0ec213ec34688891a9a253c08883230446037c36183b1010e1bcc13c861d1a9d037e3b08685167a351408a40cf8d0a22b42b5898110ee10bc5cb80cf01be2fec36484dc81ff0aec17940b9915a15ac2d2835306c605c40fa824f053a09944c68ba1085e261427483b105be070c179406f932e314c00888ad011a1a1419a82170a1e15641bd8165130a01bc36183d70316259c17880b903d207c407f8113012902e611080b90aea0e2418f861309ae09dc22e826b030902e62d0860b0c1e13bc16f80b904e602520b2c37b0ef213a423b81e903e2183404a80e3815a0a841e0839f076101be19a88ad130a18ec59e81e304d60a6c110830102be09941f1894f06fa0c7a010c1c9067d004601080111212009e51b8578802300842b481b9004e08742ac8219076a2524008858709d2182c038835505be0d5a008c0fb076a02342b489c7085e159c037820d09ee0d3c1d189630ec60dd40d1822912fa0a9c2708a3306320d641d5826b0afe092c1ef801080df0ed44e38567085e03ec4d887150d0a15a409e8edd172e09ac14d818112fa08a427081ab00ee01f403781650afa27dc233876117422fec259863d0c361cfc39c861f0c4219a42dc86cd0496164442a8853177609f46a688151012038c1dc416582da0e8c0b242298b4a0d545d0824f04ca27da10ec37b01fa160c67182d3070e252210cc0210b3e06e2013c08d004206e419a8015042e1f9c05483b5034a27ac1048027138d082610b8685049906e62b68996834b0dec2b4877905f9007e2b3842f0d063bf431f86391b02007c31081b90fde207c10e41a3864a060405b86a709de0aac3964181853609ac19283710442055c0af8443016e09b42bf84370021057e110815e81df08840ab40218fbe008205bc37102ee0252040c177062a0ce4270402191e615a40468021126203ec1af85590fb62654040858709d206943058071129e05c416f83750761020607d88f30ad226142178567016e06044a783a30102118c1a7898d04522e8443d85a501de138403b806e83031b0c4c28567085e23cc342898110ee15a41a8876305de14642d2879b09c206ac03b83ab00fa01bc0b2857d08ce082431b82190302068a104c35111e61a14104863d0c360b9467d833184ce15fa0b2c60f02ca170c67340b7866221dc05b894f07460d3c1068bfa816f159c21783751c4616a42d980b68663159c217898110ee0cc44a783a301020d3c4c6820d17421e845fd43318ace10bc34283750b520bbc28c85b30f4202da177c73d09fe10e40d140b78ec610bc3428bfb1dfa19c431c820d043209ac39f842109ee02dc2a68300834b0e8c111806d08c60d3c09283d2804315a43ed8995004211b42c384e9009e182c1bd8558804302342b488f30fb626543cb8985004215641bd80fd0b0607dc297860f0b420a4422b82df015a00243538117053a08bc3944021842e1e5c0d28edd03ee0082154c2ef057a0252139c22105920ef2034c50300d207441c7827284070aa408b819f85be06fa096c12d026d06762b38c6e807706ec01d419b84460cac137836b06da04441258202827f170c64b4029805214aa08ec6f300320b62089c22105fe04fc18a83c30666067c0ce819b133e047408942fd86f6160c07e82fc82af0cc40ab4295852a182a1bac6f300320a6a1b8c32506290d7e08482d306f6132c23b835e848f15d42e18241048d0dbe1c58763197907f61f1830280eb040c4db83a3015e160c08e807503f90196032809486d7088c137836e86cb0aec1b6428787c60a1a1abc29d07810cfe04a8117077505de11082bd02ed0c5611082c9062905de0bb83c6867301dc04a414f8faa1f240a789968187030c4ac432d8afa0b7c61c42ed81f60d3a143c3ef04420bb20dac3291a01061614d8196808704f402183270652) (ReplayFast.packedGroup 6 0x16dc13a842f0ace007c17188ac803f1a0c2db8567085e2e844c08877027a02243b1801f0a32147c14484db0d8a1b243a080e50a2a087c3fe81fb023d00862ac801d0b6e00441f080e70fb6265454e87ff130a13a435185030e5a08bc22982a119f602b40db81bf11590076008801d06ee00840cc834f155a0f6a010c01d0ab21e5c04680111262057410780c312b214c427d85550ad21f6c4ca804f00821a0c21784670ade32043ce8518803b004404687db132a2a7400e8033130a1a8c27485030e5a074401040338ab209d40cc8033115a15ac4c08877085e00fc00f85a90d861b1436487f9047a08c440c829f00ee01144b38781009a10644a7404d8ad61d8c18c83f3076e33cc67a8172808b0c9405b403f8ab209d40cc8033115a260443b879f0ad6007e21786831b1e16a42d9801e806703ec544834e803b2a744ca85590f2e09d4498815d003a22b40d089850d4613a4281872d004308bc22982a119f602b41c183d50c2500764ca8797130221dc2b4804f03ee1004341842f01aa16a471e804d085e16a400f85b31c45004600888f3003a24241da87e709e500763638011811a00cc0518021003a004403087e7142602144fb8045053a0ecc01f8098808b028c00e80210066018402287e71426088c03f4045804200cc051801d008a02e4021856080ff021c019801d0042004418082f300fe0b7c06c85c70b4210dc0c8407f84ce093c25c403f88ee13a401f824100fe1832043c2bb0562025427780cb015a037a01fc0ad007e01ca03ac0530aba349c20f405d8d621be2022c7df0172006c03089488067007401080a3013e040c3f3808705d628dc1da85810e2e24744b080af097a0e8c02e89b700ea00cc0224087803a0184010801d0146027c3f38a1306ea0d4408185090b06023418280a513ee026c08b81eb05be021c12080710132119c4e68725175209ac3da409b8e561ca427484e308ce1a9c04d89cc813f023401081210146007400887e701520ed44a48f37042e027c4b1812d13ee02cc069c3b5053a0a841d98251138e0be43bc40b382be28f4567409f811a0ed462e894880cb171c04f401d8042156400e806500f71f7c05c406580420e6c03285590042004405187e702aa075403d80a50afa170c37982a10536092464b81bf08d10296041857d0b8608e4132874f04ce1524182825f0256152a03dc08d13ee02944e3858709d2021c03d80a780b20ec203dc5550ec20dd41508963074601ea02cc059060a02b430640a58d0a02942aa84fb086a26c444d842f17de077c1d98ba10512032406980e504d6064c413820d04221fcc42180a7082e0bdc13d84df08f1029e1f18301044226dc15340a587a225f41b88251014a271c2748087126a06fc0208095022e02b406780b30986273204cc9c7146e1e9c3d485bd013102962178bef032a3162051c7df004101960108065071a0dca032c021011a00443ef85590fce07541da8949042e2b72022c2bb00ca115a010c08d00220084022837716fa0ad4191853481270a8407f4045808a06e2039c77909d207140c880ad0146032c14e81f50882114c2624045811a01cc4568011012615646298045010b170c09b85050aea090404181f504ce16ec052860f010a0642041c24f053a0992022cc53011a004403988ad012615644c68045010611dc27487790c1a07140568191014e032c14e829b088211ac24340cb878210dc0fa4083802202340108073115a024c2ac8c53131a032c022898508ce020c06c83b303ca037c133824f09c607d206fc1e505e6099c12782b101bd036616f80ad022e0e2411780d881072614029855f01061794306860f09ae074c13b85330295020e4c2832301c603240ff80f7021606bc43d81d30b42020c6d484f90c31038e111832319c614a457c84f9098e18641a5829b0cd20d8418040cb808a22b42af894f075a046c1ba85ad0196261423b84e90ef218340e280ad0782037e1d880d988a607d2065c11b0abe1d844c0887700a60f9c06580c9068d011645685c70b7607d4127829d019e065c0f282f304d6253c1f18044819f0a7416f83ce812716dc06d8b33131a170c11c898110ee06cc4c2857b0125031e3a78264812715ac3ed8995166626344c0887703662614274807103a6051c28d8111164d01ce0468011004201cc049858302061502049c08d0022008403980930206171c04f87db132a05c448d829d018e13a404383c0818f253c4c6898508ce2ea404dc62d05c9024e0818509025a026c12e894f0b8e0c84127811d04c901ce00885590b6e02340398093131a15545d0842f130a1f6c2c3899509d20104043860d01c60942049c5c30afa1834307825118a6138c150828280e700442ac85b7011a01cc4c68555174210ac21789850b0e1f6c4ca817109d2021c1d882a1053611ac66a40878126067a039c08d002200842e1857d010e253c19183a316de2a6c1ad8c97106a0ac4134807308d1021e2be85c30f2e0044629837504ca0bcc1338c63096e081464640219262340c0108997146e021c0c380d9018e15ac06740878042265c51b89311a06021c063c3870ab1021e04382170d0a039c602898517c6253c11180cf0b0e1554063898c819f085c32d40c7946e170c132860f0a6e0c0a043ca37042e16942c081a90ab231a44c682390b8615f413283030de6)) (q (ReplayFast.packedGroup 6 0x420a9c4d3002104e609c801082a313ac008414d8a1a00420a5c491002105262c48010805f00bc00841478b1e00420a2c4d90021050e0b780108283089c008413784660042099c48f0021008e0118010825f0b34008412d84b60042095c3690021012e025801081830304008411f8926004208ec3090021015e02b8010807300e4008411b8456004208ac3f90021044e0a180108223053400840c5818a0042084c43b0021001e0038010820f08d400840ff8992004207ec45b002103be466801081d7189c008400380060042073ce1900210036006801081cb32b40084097812e0042071c4cf0021037e116801081bb04cc00840d9977e004206acd610021034e0eb801081a3103c00840cb82a20042061cee9002102f658d8010816f0cdc00840b388960042024c049002102be6e1801081570b5400840a7859e0042052c64b0021028e34e8010813f1124008409b889e004204cc23f002102462288010811f1924008408d8c9a0042044c64f0021021e3158010810718a400840818616004203fc3eb002101de34f801080e71114008406f84ce02b42dd8507012101a600884910a260424161848f110a04c46f48f0480ab00441b481091a79004e1278012802301540084067847604141a6401180221f2400887d50fa20622030c2db138901761c8893080b715a40fb40598a8e21ea02ac7d30021013e1938422809b0664407404581de08c403b807d00660cac44040318f4e371c55d402781e6009a008c031002100de3d387a9093a0c32015c323074614d2008c02b0022144441d4035810207b401940318fd20042015cad7002100760818583049e01946714011806a018401a801d002200ac00d8037009a25240188962807b088c25d88da806f0074015804d006a004401b8477115613a402c8502806f04f41a8804300362524022839d138e22ac04289f7008e0c72018c3a1058e11ca015c01d0a7a00740088055009e00c400a80350722023413a804d1362258c1d2802b025a016c3f3818d03c200dc06989c708ce057c2b78acf01660834109821b040e300c146820101a200f202dc3a50b0603f41bd81671b7a008202ac0350b0600441d38103112a3a94294816d00ca09442f9824f05a22a0c0cb404f806a160c00e8011011a01344a4804f0fce063401b805504ba0294234829a80ab271c44d89b10fce06341888015070a1d8c1a889f708ce0ecc614821304360cec06480d10ff6217402a897d054e2eec12581490c3a095c10086f900ba1e0a02ac22100aa0b2415e809509de029a02ac30105e61d2416f85290be2029a027c01d006a0694455404d8fbe0072023c55d04c20a1c22e8862808b04241f44035802200d41da818d0fce007201fc05b0c2500d601a803f003900d60468011003a00d43ef857d0b861f9c0c68037014a0114150829b012a11a4196404583e622ca01ac035007f01bc2ac40358ab21f7c4fb87e7031a00d401bc1e10b0e13a402c833c806b271c34185550766077c21f8331060900ce0bb8315012900a60cc83a705d900861118020803f170c11c822104ca0aa4181401d8372004400e801f033200a41bb8033041604bc46d8037007e03dc06e825d0aea01540a9887b088e0bec112848106cd00ce13a8583020632bc57880ab112a0d2c75285290ea20d1403285c307ba0c1a014c0290022007c0cc801d011a00d445687db132a021401f894f0066261423b84e90a060744039860c807f04bc46d82231b8a03dc43d403388da119c4c683b30ec2157c08d803f06322f44019836e807f11b44c6819912ce088422f8141073221ec06482ff07ce0f8c0ad403594920042014c011003e066400e82d30212160c2ba88db069a0d7c27b88ad131a253c187874b0c1207f4669401f803a02340088931003e00a445687db132a02144c6829309ea08844a7822302be09bc1398303053a0ecc14d82df015a33ec0338984805324c400e80110b0600fc1bb820f044604a40b3808f054a098c15d836d006a00a4741403f803a160c00887db132a00fc0348984807f023443b89811262007c3ed899500222a7401f801d0b0611b4022898d08ce0ecc023894f074a04a40b382630576169c1424047808e0f841888c290426086c29380c9009a1b143cc8637048a1d0a026c3b3009a14a42978af90e9210ac31c861d0d32197a026c5a5017901162e1808306ba091a01fc66b0cde1a0c14d83811309007e498801d00220dec00f8377041e256411181290b06059c6de802184c60d9200fc01d06f624c4023808d10ee004400f88ad0fb626540b28985013a1a0c123898d08ce0ecc01f894f044600842b7808712ce3b2418083130f020f5c5ef874f0e86084c064852d048a10ac3628d80807f011c1888bd106de046c019c3e304960bcc2308662804308840ab837b058a09bc1958177078e02540bd807703e221ec08384e0803f007400881a50fb6063200ec011011a156400e801f06ee00840cc87db132a00cc1058223064600fc4c286a309d2140c0ba82b303a20b7c158828b0382184a01fc559115a15ac0b540338fb626540088a9d011a156400e801f004206641bb85b711ea26142b3842f18fd00862db893118d2030a00fc0211262156400e85b7002202343ed8995003e26142748503079207441178453115a33ec06d80ad166618342bd898c803f) (ReplayFast.packedGroup 6 0x30c671852f1b7a2be443f80b3004e006c11780310b06050c01c829904a21c7c30540278752009a012c01b006214242c180250b0200fc297402580421f9c012404f8036003401885090b06013a012c025121200be3ef8020804b006c01880a90a1201dc0174021803600340188583004209d4012810101e2120c0ff801100a60ed42c080e300e6002c096808e80a7006c006802503fe120c08080c90042340c33d89310ebe00c42c1899705c21f6c054813908d22614029894f1c8a3a0c4c6845d06762f7c39f89670cae0a0412580e480a701ac00d40258036003401082750062160c2848025076a1604027c047018614a457c800b007205e2012c9970fb6003400d8031132e1424054813908d22614012894f1c8a263402785c70f9233ec028c0cf003d013e00d800d006214242c1852f0a5202cc27c86190bca1f2400f4025806204e4498802104ea0d441d4802702e2003400d82750062160c7708025056d009e00d80310b06299411b813a804300c40138020807f090c0594021803623cc498803f1262265c47980210fb602a403b804e8043006c0188583132e23cc0588051129e3a0c0b383a50f920082028c01b0062160c10682e11851013e00d80310a12160c0a880ff01663652017c01b0062160c017813702a202ca018c03101be2b5a018c7e50fd202a43ee8031132d011e00d858501cd010e006801b09e61714003819900ee0e9c0088149009e029201fc06b0252253a01ec13d003500de06c852a804b02446ca811e8037009400d82b50832082a00dc03700aa006c0b087e9017100de00d803f00f60144006801b007e01640ed814b004a00dc06f8055138e11a412e89f7007a2424258804712fa0f44111841300850146006801b00b2076c02a802501be00f4484803f006e052c234825d0962011c4be83d100a2022c3f389c713ee226c20b82f7001a014c22e815704ee12b4791883c808f052c1378074807b003401280df007e00dc02a89c7029611a412e89f70256006c01e8963008e01a203ac0250036052c11082cb0091010e0068043082e0f8c03a406992fa258c153807880b3009400d80df0fbe01a2012c01b004a05843f4807a804b00fc02a8027004901563ef801a807f1fa400d40258282230a00dc025003606e201bc12b00e6041c23b8147022a01646ca80f6804f03141c3401b8fb6006a012c7e50037006c15a88ad01ae256449883770646106a00fc29d049e079200dc00d132a22b40a5801b003e23cc01285590ad6036c01381890b6e06dc08c851f0a3624c40ac842b09f208e42e180ab0146073468f8162804f1f740258996804b0034479807f115a052c01889970fba04e4042809d130a263422e81570856009408a812b01aa016404c85c70b7607d2012c00d115a23cc709894f0cf6052c49883af17fe066c4b3401f8036265445680d10856007c2ac856b01b62a5c28f85b70311007e006899503c204dc03b807f0296032c08e80d3011e11a44c281f50c36007c4cb87dd04ba0dfc394401f82a6265200dc00d132a01fc0a58037132e1f7404388f30036156400f812b0102009469e806701460c8c0138105011a058c04b814303b2095401f401f801a22b42ac8997029624c40ae80e1015a2f7c0b1896704aa2e340e9858b0c2613bc00f401b801a23cc03f88ad029604e41bd805508d2027400d825d063e11740ab842b0179021e4ca807f00ee04dc0f080870a06029a056c07f014613a406080cd05be045a01bc0c5006d021e4ca807f029601dc09b80d10196034c043808f012202cc07a874d0ea60044151810b02fa02b42d1414b8faa053c322408180ce020205ec0bd01ea0262018c0c50e2a00c20a0c15f1291006e49b801b1309031e00689c7049224244fb86f304a6049200cc00d04a6006437981250266170c11c857d018e1512099c9f7076a27d2098c4f3076a2422041c57d065a073a02bc00d04a6006437982f3015a170c16f80570106271409289f481070ec427784e3012a04c40928d250106093c20e4131851e20a4041841c824b003433c875f08ba156c27881b106b20a341f1873d038e0bca045c00d08d229a412e808a821325241da89468117027404588b6810f021c08d808e81bf04b40ad814b029a004205ec11b01a9019e0578755010e019c2144089825601fc05180bd011203ac21140998a5a1d24296899f0ea61d3c2838179023e04c404c85e680db26dc036812501bd03ce28b83ed186503ae04f814101110176107805c801b012c006407d825603ec0578049026606d4004c56900fa0c5c0d3835306c6063c0048d2b02fd009e01383da804b0eb409584071a7a009c012409786a60d8c1578096815f0ca40798132804b0eb469e840707b5003605783f1004a0034798800d1c4100960128f31004a3882006c00d01d5009614d807f004903a621880e9154903ae0b580eb053604240c1416b84d603ac14d831a82d31fac0ea40af95ae02bc3f281d4815f00340574165818a1e9a053c0a71b7e08c209dc0c30a520d1409d816882b704b408f815b0289057e00d899682b704b4062814b0f56108c29282c282af1a3c6b5407780ee0632085c17904ce0a8c1fd84a30b1a05f415685a280b3042c02c40f7816607d404c808c80b303dc02c401191b200420aac215002102fe05f8010817702ec00841318262))) (q (q (ReplayFast.packedGroup 5 0xb423487df12c6009c48440258006004c0ae8931132e2b5c012803111e6340c019801b1cbe016a019c01101922f7c4b381d5068208343e4802d006606744c24031804a00840ea402595ae004c008801b129e265c49880c918be2dac07c810c802f01dc00d800d00fe04dc0f08ce10d6a08f2009c1d500fe05940068011007a075400983510ebe2b5c01a8391002e07e43ea8025002a00b423480370fbe226c4d8806113ee159c27d845d0c3230cc5a0800181d20002016c01b00fe080c060402595ae00e200bc00d002200f401a839103aa004c0108ad706a21d7c0128017005a11a43ea80370072005401887df113626c403089f70ace13ec22e81ef0c3230cc5a080018376000201bc01b0afa04fa019c35100fe0cac02282ab0065009601280358006006c006803d00220754009802115ae0d443af898102ba24c40c488f31a0600dc43d8e8303f2050c12887c9080201046378469130a00d412a896701062f7c4c6855308ba00ec6194037803600440168985033a15a418b4021803601dc0f080d1074a044425784228027075403f816500ba004c56b8021005e010c36581d500fe0dd401f803680872b5c018802f83aa01fc479894f005e0dd401fc4e901461c9a010cad70faa0044006801b075224c40c488f3129e008462f8ee10ad231ea01bc00d00ae0f8c26a803880631f7c098402f801a017449888f3129e11c402b402d80fe028c07540258fbe2212011cad70941008600d800d0afa161c49888f3129e26144c683110f61004e00181d500fe01dc0f080d115ae004c00ec1d901b9004e00d800d026e017c0168259052d00462ac8003801a006c001801300221c540818031004604ac027800b01a60192009c04d0035004600d800d0062000c08185090b06004413a8013076a1c5c2c0830d1c96011c57c800b011d004e006801b003a0044009839b000600c401184690042009c17540218fbe004a00ec7d50027006c0088275000600c42c18189132a04e400983770582055403180ef07a5004e006801b006204e44c284690006040c28485830f92007412e898d0026253c191822300da00da009c00d04a60dd409240118036000c0818031008613cc47983b51789000e01087e7003600bc0128021006202a41da80f102020044289807f0faa1f7c3c48963023603544398003003600c42c180bf044601bc0098112805f006c01f803101520ed40358024804f00640304025803600c428480bb00421f9c00d800d004a00c42848021072202a409c8469004e171c01780610faa273400c805112c500fe018802100731f7c0844027803600c40548139004a09d4284858314ca) (ReplayFast.packedGroup 4 0x2ddc01280710a9e154400881350265006600c801a807b01f400d40098012006a01dce7d003500e654a801a805700ac00d4035862e006a014c029003500465d08010806703ec00d403183ce006a006c8350035000e0018dbe800f006c003800c805f171400d402794660032012c0030bb5008e388800c80432ccc008401f94aa003200ec5b10021005e2b18010802b147c008401388d20032007c5b70021002e005800c800b0e8c00d4001800a1f9c0004005809614ec000c001018a02840ea4001801a004401e801d06a2003c3f48013016a00140ea875f0faa00b400b8469007200dc00a87df113626c4484806113ee159c27d845d0c3207bc0008c32803b003400787e90722004c00281d50faa00b42348017003a007c0638962803f1f7c007401d803615f411c8126801f000c009815d1262265c0108ad711e6340c011800d0022006c197800f03aa1f240168985033a09542b480ed003e024c00e86128047008456b8023005d00864828013000a005c0ea401d89de138c0918094802f000c00e80d080270754288800d0022005c01287e90722004c06481d50ebe008401387d5002a00b423480370fbe226c4d8890900c227dc2b384fb1666117430c859101e6330c4254027804a1fa401c4017801a006c01287e90722004c0ea80170faa)) (q (ReplayFast.packedGroup 3 0x4c004894f021e00dc0648021131900260ea800711e6000403f800912ce1f743e4802d0632015c1f1801e801304ac192804914c6003400281dd0502008c07240078002001c0ea87e700020cd401c4007805e03f406880070845000e000803300520b0c057806700061c54004812f028a002c04f842280130004019812b00061c5405782c3009200a4008803d00120ba2008c00300221c540b440118e2a0004057803305860124095802910f61f940044003800204ac019834d0eae1d2c03380af058601240ea807f011202040468013000610ac211827f016e08c404d82dd00621c9415c8035034e144425385a50396) (q (ReplayFast.packedGroup 2 0xe02580030fce14ec001c1d50a2200240ea8007000204ac005890900061f54016801300c200644b180051a35000e003800b121200240ea807f000600040958017003a0034024810f12fa009c4b1400d819200ec00a842b01a9002e3ef800983aa00242888996801300040ea80030256003c3ee87c9005a) (ReplayFast.packedGroup 0 0x10006001c090802b0581)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480411 : (runProg 6 (evenMask 217) (s2480411,get4 s2480411 0) p2480411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h58 h60 h64 h94 h96 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480411 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z845 65),Z4151,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1597,Z2435⟩,⟨⟨(R Z297 u69 69),Z3916,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z995 u148 148),Z1854,Z2660⟩,⟨⟨Z481,Z3992,Z481,Z481⟩,Z1212,(R u57 Z2076 57),Z2837⟩,⟨⟨Z637,(R Z4065 u96 96),Z637,Z637⟩,Z1399,Z2260,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z889 u22 22),(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z344 7),Z3938,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1046 u5 5) u22 22),(R u101 Z1895 101),Z2689⟩,⟨⟨Z519,(R Z4010 u22 22),Z519,Z519⟩,(R u57 Z1254 57),Z2148,Z2892⟩,⟨⟨Z683,Z4086,Z683,Z683⟩,Z1422,(R u101 Z2322 101),Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,Z1749,Z2573⟩,⟨⟨(R u65 Z422 65),Z3956,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1121,(R u101 Z1939 101),Z2748⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,(R (R Z1314 u58 58) u154 154),Z2203,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z736 71),Z4108,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1490,Z2361,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,Z947,Z1788,Z2642⟩,⟨⟨Z456,Z3974,Z456,Z456⟩,(R u71 Z1163 71),Z2049,Z2793⟩,⟨⟨Z589,Z4046,Z589,Z589⟩,Z1372,Z2234,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,Z1519,Z2380,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4156,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1604 u96 96),Z2466⟩,⟨⟨(R u7 Z316 7),Z3922,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1003,Z1867,(R u60 Z2664 60)⟩,⟨⟨Z485,Z3997,Z485,Z485⟩,Z1224,(R u121 Z2100 121),Z2845⟩,⟨⟨(R Z646 u69 69),(R Z4069 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u60 Z1403 60),(R Z2270 u124 124),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z366 71),Z3943,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R Z2698 u124 124)⟩,⟨⟨Z525,(R Z4015 u22 22),Z525,Z525⟩,(R u121 Z1271 121),(R Z2166 u122 122),(R Z2907 u128 128)⟩,⟨⟨Z700,Z4091,Z700,Z700⟩,(R (R Z1442 u96 96) u124 124),Z2335,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,Z916,Z1754,(R Z2589 u122 122)⟩,⟨⟨Z440,(R Z3961 u22 22),Z440,Z440⟩,(R Z1126 u94 94),(R u37 (R u7 Z1971 7) 37),Z2770⟩,⟨⟨(R Z570 u140 140),Z4032,(R Z570 u140 140),(R Z570 u140 140)⟩,(R (R Z1337 u94 94) u122 122),Z2219,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z745 71),Z4113,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1497 u94 94),Z2367,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,Z958,Z1814,Z2646⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,(R u71 Z1171 71),Z2054,Z2797⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,Z1384,Z2238,(R u57 Z3014 57)⟩,⟨⟨Z788,Z4136,Z788,Z788⟩,Z1556,Z2406,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4161,Z868,Z868⟩,Z1614,Z2483⟩,⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1011,(R u37 Z1873 37),Z2674⟩,⟨⟨Z493,(R Z4001 u22 22),Z493,Z493⟩,(R u57 Z1239 57),Z2112,Z2856⟩,⟨⟨Z652,(R Z4073 u96 96),Z652,Z652⟩,(R u60 Z1407 60),(R u37 Z2278 37),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z370 71),Z3948,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1064,(R u37 Z1911 37),(R u37 Z2716 37)⟩,⟨⟨Z535,(R Z4019 u96 96),Z535,Z535⟩,(R u121 Z1279 121),Z2170,(R u57 Z2919 57)⟩,⟨⟨(R Z704 u94 94),Z4099,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1447,Z2342,Z3231⟩⟩,⟨⟨⟨Z159,Z3757,Z159,Z159⟩,Z924,Z1758,Z2594⟩,⟨⟨Z446,(R Z3965 u96 96),Z446,Z446⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),Z2781⟩,⟨⟨Z575,Z4037,Z575,Z575⟩,Z1341,Z2223,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z751 71),Z4120,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1503,Z2371,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨Z191,Z3905,Z191,Z191⟩,Z968,(R Z1839 u164 164),Z2650⟩,⟨⟨Z470,Z3983,Z470,Z470⟩,Z1182,Z2058,Z2802⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,Z1391,(R u60 Z2242 60),(R u121 Z3038 121)⟩,⟨⟨Z799,Z4141,Z799,Z799⟩,Z1564,Z2415,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3446,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1659,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z335 7),Z3932,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1020,(R u101 Z1889 101),Z2680⟩,⟨⟨Z500,(R Z4006 u22 22),Z500,Z500⟩,(R u57 Z1248 57),(R (R Z2138 u58 58) u170 170),Z2886⟩,⟨⟨(R Z678 u142 142),(R Z4078 u96 96),(R Z678 u142 142),(R Z678 u142 142)⟩,Z1411,(R u101 Z2311 101),(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z906,Z1732,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z398 1),Z3952,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1075 u69 69),(R u101 Z1934 101),(R u101 Z2738 101)⟩,⟨⟨Z544,Z4023,Z544,Z544⟩,(R (R Z1310 u58 58) u154 154),(R Z2194 u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z722 7),Z4103,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1473 u157 157),Z2353,Z3255⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,Z938,Z1763,(R Z2619 u179 179)⟩,⟨⟨Z452,Z3970,Z452,Z452⟩,(R u7 Z1146 7),Z2023,Z2788⟩,⟨⟨Z584,Z4042,Z584,Z584⟩,(R Z1363 u155 155),(R u60 Z2229 60),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z769,Z4128,Z769,Z769⟩,Z1510,Z2375,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z288,(R Z3910 u96 96),Z288,Z288⟩,Z976,(R Z1844 u164 164),(R u60 Z2655 60)⟩,⟨⟨Z477,Z3988,Z477,Z477⟩,Z1200,Z2064,Z2830⟩,⟨⟨Z629,Z4060,Z629,Z629⟩,Z1395,Z2253,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z811,Z4146,Z811,Z811⟩,Z1591,Z2427,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4152,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1598,Z2462⟩,⟨⟨(R Z298 u69 69),Z3917,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z996 u148 148),Z1858,(R u60 Z2661 60)⟩,⟨⟨Z482,Z3993,Z482,Z482⟩,Z1215,(R u57 Z2080 57),Z2839⟩,⟨⟨Z638,(R Z4066 u96 96),Z638,Z638⟩,Z1400,Z2262,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z362 71),Z3940,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1050,(R u101 Z1898 101),Z2692⟩,⟨⟨Z520,(R Z4011 u22 22),Z520,Z520⟩,(R u121 Z1265 121),Z2152,Z2901⟩,⟨⟨Z685,Z4087,Z685,Z685⟩,Z1423,Z2325,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z912,Z1750,Z2577⟩,⟨⟨(R u65 Z424 65),Z3958,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1123 u94 94),(R u101 Z1940 101),Z2753⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,Z1322,Z2214,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z739 71),Z4109,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1494 u94 94),Z2362,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z948,Z1791,Z2643⟩,⟨⟨Z457,Z3975,Z457,Z457⟩,(R u71 Z1165 71),Z2051,Z2794⟩,⟨⟨Z593,Z4048,Z593,Z593⟩,Z1378,(R u60 Z2235 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1553,Z2381,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z4157,Z859,Z859⟩,Z1608,Z2468⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3923,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1004,Z1868,(R u60 Z2665 60)⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,Z1227,(R u121 Z2102 121),Z2847⟩,⟨⟨(R Z647 u69 69),(R Z4070 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u60 Z1404 60),(R Z2273 u124 124),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,Z897,Z1712,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z367 71),Z3944,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1056,Z1905,(R Z2699 u124 124)⟩,⟨⟨Z526,(R Z4016 u22 22),Z526,Z526⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R Z2909 u128 128)⟩,⟨⟨(R Z701 u94 94),Z4092,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1443 u96 96) u124 124),Z2336,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z155,Z3753,Z155,Z155⟩,Z917,Z1755,(R Z2591 u122 122)⟩,⟨⟨Z441,Z3962,Z441,Z441⟩,(R Z1127 u94 94),(R u37 (R u7 Z1973 7) 37),(R Z2776 u22 22)⟩,⟨⟨(R Z571 u140 140),Z4033,(R Z571 u140 140),(R Z571 u140 140)⟩,(R Z1338 u122 122),Z2220,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z746 71),Z4114,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1498 u94 94),Z2368,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z188,(R Z3902 u22 22),Z188,Z188⟩,Z961,Z1817,Z2647⟩,⟨⟨Z462,(R Z3980 u22 22),Z462,Z462⟩,(R u71 Z1172 71),Z2055,Z2798⟩,⟨⟨Z597,Z4053,Z597,Z597⟩,Z1388,(R u60 Z2239 60),(R u57 Z3015 57)⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,Z1558,Z2409,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4163,Z873,Z873⟩,(R u64 Z1615 64),(R Z2484 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3928,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1017,(R u37 Z1879 37),Z2676⟩,⟨⟨Z496,(R (R Z4002 u22 22) u96 96),Z496,Z496⟩,(R u57 Z1242 57),Z2117,Z2857⟩,⟨⟨Z665,(R Z4074 u96 96),Z665,Z665⟩,Z1408,(R u101 Z2304 101),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,Z1728,Z2537⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,Z1067,(R u37 Z1913 37),(R u101 Z2729 101)⟩,⟨⟨Z538,Z4020,Z538,Z538⟩,(R u121 Z1280 121),Z2188,(R u57 Z2920 57)⟩,⟨⟨Z705,Z4100,Z705,Z705⟩,(R Z1469 u157 157),Z2346,Z3251⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,Z926,Z1759,(R Z2615 u179 179)⟩,⟨⟨Z447,Z3966,Z447,Z447⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨Z576,Z4038,Z576,Z576⟩,Z1355,Z2225,(R u121 Z2942 121)⟩,⟨⟨Z758,Z4121,Z758,Z758⟩,Z1504,Z2372,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨Z284,Z3906,Z284,Z284⟩,Z969,(R Z1840 u164 164),Z2651⟩,⟨⟨Z472,(R Z3984 u96 96),Z472,Z472⟩,Z1187,Z2059,Z2806⟩,⟨⟨(R Z621 u5 5),Z4057,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1392,(R u60 Z2243 60),(R u121 Z3039 121)⟩,⟨⟨Z802,Z4142,Z802,Z802⟩,Z1565,Z2418,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3469,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,(R u37 (R u1 Z1666 1) 37),Z2488⟩,⟨⟨(R u7 Z340 7),Z3935,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1021,(R u101 Z1890 101),Z2683⟩,⟨⟨Z503,(R Z4007 u22 22),Z503,Z503⟩,(R u57 Z1250 57),(R (R Z2140 u58 58) u170 170),Z2888⟩,⟨⟨Z679,Z4080,Z679,Z679⟩,(R u60 Z1412 60),(R u101 Z2313 101),Z3166⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z907,Z1734,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z3953,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,(R u101 Z1936 101),(R u101 Z2740 101)⟩,⟨⟨Z545,Z4024,Z545,Z545⟩,(R (R Z1311 u58 58) u154 154),(R Z2195 u171 171),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z723 7),Z4105,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1485,Z2356,Z3257⟩⟩,⟨⟨⟨Z178,Z3824,Z178,Z178⟩,Z940,Z1765,Z2632⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,(R u7 Z1148 7),Z2028,Z2790⟩,⟨⟨Z585,Z4043,Z585,Z585⟩,(R Z1364 u155 155),(R u60 Z2231 60),Z2999⟩,⟨⟨Z770,Z4129,Z770,Z770⟩,Z1512,Z2376,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z289,Z3912,Z289,Z289⟩,Z982,Z1845,(R u60 Z2656 60)⟩,⟨⟨Z478,Z3989,Z478,Z478⟩,Z1201,(R u57 Z2067 57),Z2833⟩,⟨⟨Z631,Z4061,Z631,Z631⟩,Z1396,Z2254,Z3105⟩,⟨⟨(R u1 Z814 1),Z4147,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1592,Z2430,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4153,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1600 u96 96),Z2463⟩,⟨⟨(R u7 Z306 7),Z3919,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1000,Z1865,(R u60 Z2662 60)⟩,⟨⟨Z483,Z3994,Z483,Z483⟩,Z1220,(R u121 Z2093 121),Z2841⟩,⟨⟨Z641,(R Z4067 u96 96),Z641,Z641⟩,(R u60 Z1401 60),Z2264,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,Z892,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z364 71),(R Z3941 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1051,(R u101 Z1899 101),(R Z2694 u124 124)⟩,⟨⟨Z522,(R Z4012 u22 22),Z522,Z522⟩,(R u121 Z1268 121),Z2161,Z2904⟩,⟨⟨Z687,Z4088,Z687,Z687⟩,Z1428,Z2329,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3742,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z914,Z1752,Z2580⟩,⟨⟨(R u65 Z431 65),Z3959,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1124 u94 94),Z1957,Z2758⟩,⟨⟨Z555,Z4029,Z555,Z555⟩,Z1328,Z2217,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z740 71),Z4110,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1495 u94 94),Z2365,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,Z952,Z1799,Z2644⟩,⟨⟨Z458,Z3976,Z458,Z458⟩,(R u71 Z1167 71),Z2052,Z2795⟩,⟨⟨Z594,Z4049,Z594,Z594⟩,Z1379,Z2236,(R u57 Z3012 57)⟩,⟨⟨Z782,Z4134,Z782,Z782⟩,Z1554,Z2382,(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z4158,Z864,Z864⟩,Z1609,Z2479⟩,⟨⟨(R u71 Z320 71),Z3924,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1005,Z1869,Z2666⟩,⟨⟨Z487,(R Z3999 u22 22),Z487,Z487⟩,(R Z1233 u96 96),(R u121 Z2106 121),Z2850⟩,⟨⟨(R Z649 u69 69),(R Z4071 u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1405,(R Z2274 u124 124),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,Z1724,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z368 71),(R Z3945 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,(R u37 Z1906 37),(R u37 Z2703 37)⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,(R u121 Z1276 121),(R Z2168 u122 122),(R Z2910 u128 128)⟩,⟨⟨(R Z702 u94 94),Z4094,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1445 u96 96) u124 124),Z2340,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,Z919,Z1756,(R Z2592 u122 122)⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,(R Z1128 u94 94),(R u37 (R u7 Z1974 7) 37),(R Z2777 u22 22)⟩,⟨⟨(R Z572 u140 140),Z4034,(R Z572 u140 140),(R Z572 u140 140)⟩,(R (R Z1339 u94 94) u122 122),Z2221,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z748 71),Z4115,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1499,Z2369,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z189,Z3903,Z189,Z189⟩,Z964,Z1818,Z2648⟩,⟨⟨Z467,Z3981,Z467,Z467⟩,(R u71 Z1174 71),Z2056,Z2799⟩,⟨⟨Z598,Z4054,Z598,Z598⟩,Z1389,(R u60 Z2240 60),(R u121 Z3036 121)⟩,⟨⟨Z795,Z4139,Z795,Z795⟩,Z1559,Z2411,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4164,Z878,Z878⟩,(R u64 Z1616 64),(R Z2485 u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3930,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1018,(R u37 Z1880 37),Z2677⟩,⟨⟨Z497,(R Z4004 u22 22),Z497,Z497⟩,(R u57 Z1244 57),Z2126,Z2859⟩,⟨⟨Z671,(R Z4075 u96 96),Z671,Z671⟩,(R u60 Z1409 60),(R u101 Z2307 101),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,Z904,Z1729,Z2541⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R u101 Z2732 101)⟩,⟨⟨Z540,Z4021,Z540,Z540⟩,Z1288,(R Z2191 u171 171),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z710 7),Z4101,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1470 u157 157),Z2347,Z3252⟩⟩,⟨⟨⟨Z162,Z3813,Z162,Z162⟩,Z932,Z1760,(R Z2616 u179 179)⟩,⟨⟨Z450,Z3967,Z450,Z450⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),Z2784⟩,⟨⟨Z578,Z4040,Z578,Z578⟩,Z1358,(R u60 Z2226 60),(R u121 Z2943 121)⟩,⟨⟨Z759,Z4124,Z759,Z759⟩,Z1506,Z2373,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨Z285,Z3908,Z285,Z285⟩,Z970,(R Z1842 u164 164),(R u60 Z2652 60)⟩,⟨⟨Z473,Z3986,Z473,Z473⟩,Z1189,Z2060,Z2807⟩,⟨⟨Z626,Z4058,Z626,Z626⟩,Z1393,Z2250,(R u121 Z3040 121)⟩,⟨⟨(R Z805 u96 96),Z4143,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1566,Z2420,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3471,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z885 u22 22),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z341 7),Z3936,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1022,(R u101 Z1891 101),Z2685⟩,⟨⟨Z514,(R Z4008 u22 22),Z514,Z514⟩,(R u57 Z1251 57),(R (R Z2141 u58 58) u170 170),Z2889⟩,⟨⟨Z680,Z4081,Z680,Z680⟩,(R u60 Z1413 60),(R u101 Z2317 101),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z908,Z1735,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z418 65),Z3954,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1106,(R u101 Z1937 101),(R u101 Z2742 101)⟩,⟨⟨Z546,Z4025,Z546,Z546⟩,(R (R Z1312 u58 58) u154 154),Z2198,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z725 7),Z4106,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1487,Z2358,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,Z943,Z1773,Z2639⟩,⟨⟨Z454,Z3972,Z454,Z454⟩,(R u71 Z1158 71),Z2029,Z2791⟩,⟨⟨Z586,Z4044,Z586,Z586⟩,(R Z1365 u155 155),Z2232,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z771,Z4130,Z771,Z771⟩,Z1513,Z2377,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z290,Z3913,Z290,Z290⟩,(R Z992 u148 148),Z1850,Z2657⟩,⟨⟨Z479,Z3990,Z479,Z479⟩,(R Z1206 u22 22),(R u57 Z2070 57),Z2834⟩,⟨⟨Z632,Z4063,Z632,Z632⟩,Z1397,Z2256,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z840 65),Z4148,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1594,Z2432,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4154,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1603 u96 96),Z2465⟩,⟨⟨(R u7 Z315 7),Z3920,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1001,Z1866,Z2663⟩,⟨⟨Z484,Z3995,Z484,Z484⟩,Z1221,(R u121 Z2096 121),Z2843⟩,⟨⟨Z644,(R Z4068 u96 96),Z644,Z644⟩,Z1402,Z2267,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z365 71),Z3942,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1053,(R u101 Z1901 101),(R Z2697 u124 124)⟩,⟨⟨Z523,(R Z4013 u22 22),Z523,Z523⟩,(R u121 Z1270 121),(R Z2164 u122 122),(R Z2906 u128 128)⟩,⟨⟨(R Z699 u94 94),Z4090,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1434,Z2330,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z915,Z1753,(R Z2588 u122 122)⟩,⟨⟨Z436,Z3960,Z436,Z436⟩,Z1125,(R u37 (R u7 Z1962 7) 37),Z2764⟩,⟨⟨(R Z569 u140 140),Z4030,(R Z569 u140 140),(R Z569 u140 140)⟩,(R (R Z1336 u94 94) u122 122),Z2218,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z742 71),Z4112,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1496 u94 94),Z2366,Z3263⟩⟩,⟨⟨⟨Z186,Z3898,Z186,Z186⟩,Z954,Z1813,Z2645⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,(R u71 Z1169 71),Z2053,Z2796⟩,⟨⟨Z595,(R Z4050 u96 96),Z595,Z595⟩,Z1381,(R u60 Z2237 60),(R u57 Z3013 57)⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,Z1555,Z2404,(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z4160,Z866,Z866⟩,(R u64 Z1610 64),(R Z2482 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3926,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1010,Z1870,(R u60 Z2667 60)⟩,⟨⟨Z490,(R Z4000 u22 22),Z490,Z490⟩,Z1235,(R u121 Z2109 121),Z2855⟩,⟨⟨(R Z651 u69 69),(R Z4072 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1406,Z2276,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,Z1726,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z369 71),Z3947,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1060,(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,(R u121 Z1277 121),(R Z2169 u122 122),(R Z2911 u128 128)⟩,⟨⟨(R Z703 u94 94),Z4096,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1446 u96 96) u124 124),Z2341,Z3211⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z922,Z1757,(R Z2593 u122 122)⟩,⟨⟨Z444,Z3964,Z444,Z444⟩,Z1129,(R u101 (R u71 Z1988 71) 101),Z2780⟩,⟨⟨Z574,(R Z4035 u96 96),Z574,Z574⟩,(R (R Z1340 u94 94) u122 122),Z2222,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z749 71),Z4116,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1501,Z2370,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z190,Z3904,Z190,Z190⟩,Z966,Z1822,(R u60 Z2649 60)⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,(R u71 Z1175 71),Z2057,Z2800⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,Z1390,Z2241,(R u121 Z3037 121)⟩,⟨⟨Z797,Z4140,Z797,Z797⟩,Z1560,Z2414,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z879,Z4167,Z879,Z879⟩,(R Z1627 u160 160),(R Z2486 u128 128)⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,Z1019,(R u37 (R Z1888 u5 5) 37),Z2679⟩,⟨⟨Z499,(R Z4005 u22 22),Z499,Z499⟩,(R u57 Z1245 57),Z2135,Z2862⟩,⟨⟨(R Z675 u142 142),(R Z4077 u96 96),(R Z675 u142 142),(R Z675 u142 142)⟩,(R u60 Z1410 60),(R u101 Z2310 101),Z3158⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,Z905,Z1730,Z2548⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1073 u69 69),(R u101 Z1933 101),(R u101 Z2736 101)⟩,⟨⟨Z541,Z4022,Z541,Z541⟩,Z1305,(R Z2193 u171 171),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z716 7),Z4102,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1472 u157 157),Z2348,Z3253⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,Z935,Z1761,(R Z2618 u179 179)⟩,⟨⟨Z451,Z3969,Z451,Z451⟩,(R u7 Z1139 7),Z2011,Z2786⟩,⟨⟨Z583,Z4041,Z583,Z583⟩,(R Z1362 u155 155),Z2227,(R u121 Z2944 121)⟩,⟨⟨Z764,Z4125,Z764,Z764⟩,Z1507,Z2374,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z287,(R Z3909 u96 96),Z287,Z287⟩,Z973,(R Z1843 u164 164),Z2654⟩,⟨⟨Z476,Z3987,Z476,Z476⟩,Z1199,Z2061,Z2813⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,Z1394,Z2251,(R u121 Z3041 121)⟩,⟨⟨(R Z809 u96 96),Z4145,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1590,Z2421,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u22 22),(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z342 7),Z3937,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u101 Z1892 101),Z2686⟩,⟨⟨Z515,(R Z4009 u22 22),Z515,Z515⟩,(R u57 Z1253 57),(R (R Z2143 u58 58) u170 170),Z2891⟩,⟨⟨Z682,Z4083,Z682,Z682⟩,(R u60 Z1414 60),(R u101 Z2320 101),(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,Z1737,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z421 65),Z3955,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,(R u101 Z1938 101),(R u101 Z2745 101)⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,(R (R Z1313 u58 58) u154 154),Z2201,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z733 71),Z4107,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1489,Z2359,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,Z945,Z1787,Z2641⟩,⟨⟨Z455,Z3973,Z455,Z455⟩,(R u71 Z1161 71),Z2035,Z2792⟩,⟨⟨Z587,Z4045,Z587,Z587⟩,(R Z1366 u155 155),(R u60 Z2233 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z775,Z4131,Z775,Z775⟩,Z1516,Z2378,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨Z293,Z3914,Z293,Z293⟩,(R Z994 u148 148),Z1852,(R u60 Z2658 60)⟩,⟨⟨Z480,Z3991,Z480,Z480⟩,Z1209,(R u57 Z2074 57),Z2836⟩,⟨⟨Z635,Z4064,Z635,Z635⟩,(R u60 Z1398 60),Z2258,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z843 65),Z4149,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1595,Z2434,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480411 ok2480411)
