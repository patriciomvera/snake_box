import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2287636 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107823216) (lf 155653) (lf 155653)) (lf 2213825486369090469900) (lf 68725987057749) (lf 3211543)) (node (lf 253959) (lf 4501284810151336230938) (lf 59930162520133) (lf 3195245)) (node (lf 50031738707987) (lf 1630279) (lf 68726792429613) (lf 983064)) (node (lf 123156108132496) (lf 1827023) (lf 8121147479) (lf 126456320278586))) (node (node (node (lf 1089541) (lf 14362116182) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1826911) (lf 3195179)) (node (lf 2214731785) (lf 68723839311901) (lf 127558852591782) (lf 11543830572)) (node (lf 2213753419977885646860) (lf 468418346611146760) (lf 69826438324327) (lf 126454307012636)) (node (lf 55528088969221) (lf 132505178579089) (lf 68726792364093) (lf 983104))) (node (node (node (lf 581639) (lf 131956831289446) (lf 581639) (lf 581639)) (lf 35737416622121) (lf 140202833862815) (lf 3211583)) (node (lf 3422724115) (lf 140200551866543) (lf 66528037642313) (lf 14362001415)) (node (lf 6375612447) (lf 12175328519692063703106) (lf 62129856946257) (lf 819240)) (node (lf 57727649128457) (lf 46734747664404) (lf 140754603065534) (lf 15435874371))) (node (node (lf 9887797112474236461060) (lf 131953275027628) (lf 123709890961569) (lf 3260747)) (node (lf 47830433718291) (lf 680003) (lf 16040943787) (lf 10469212184)) (node (lf 53328528793625) (lf 6241755205) (lf 8892402629997261095088) (lf 11543543852)) (node (lf 96218878664867) (lf 6241869907) (lf 3293443) (lf 126457259802696)))) (node (node (node (node (lf 286739) (lf 1695868) (lf 286739) (lf 286739)) (lf 3984766962290204639244) (lf 68725718556749) (lf 3195163)) (node (lf 9961593105864873607174) (lf 105015911211163) (lf 486445941139456036) (lf 3309935)) (node (lf 87421711769747) (lf 98531217821735768159698950) (lf 110016382146554406048989228) (lf 94568469331996)) (node (lf 3422855203) (lf 62128917192781) (lf 8523849851) (lf 139650460008506))) (node (node (node (lf 4630585349) (lf 14362312790) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 69825498701911) (lf 3326251)) (node (lf 5436088337) (lf 35738356244527) (lf 66527500755045) (lf 1105984)) (node (lf 121506840682651) (lf 128107668971721) (lf 110621361578709332567638062) (lf 139648446742556)) (node (lf 56627600613411) (lf 8855378520966094717072) (lf 563017030879117372) (lf 13423370312))) (node (node (node (lf 1630343) (lf 16107143280) (lf 1630343) (lf 1630343)) (lf 26941055115281) (lf 9371954918371161129118) (lf 3326271)) (node (lf 10403111059) (lf 35738356260913) (lf 132506789404873) (lf 819207)) (node (lf 6375596055) (lf 1925325) (lf 62129722499121) (lf 1015848)) (node (lf 468400752277372936) (lf 531476438915366934) (lf 141304358904033) (lf 983107))) (node (node (lf 95118293082253) (lf 3959840787) (lf 9445746397716005191888) (lf 3211601)) (node (lf 14429642899) (lf 1613893) (lf 68727060930667) (lf 524312)) (node (lf 53328528777241) (lf 14832738501) (lf 974947) (lf 11543740460)) (node (lf 129204227498147) (lf 4501428942933745877018) (lf 3227913) (lf 139651399532616)))) (node (node (node (node (lf 1335429) (lf 15033172052) (lf 1335429) (lf 1335429)) (lf 129754184655018) (lf 105180088500219139439820828) (lf 3211553)) (node (lf 1695889) (lf 12550750362) (lf 61029808365607) (lf 3219847)) (node (lf 120407060603027) (lf 8486466157489704943750) (lf 131957302051020) (lf 13087506460)) (node (lf 3615787041520735256611) (lf 53331750363153) (lf 8523833451) (lf 647232))) (node (node (node (lf 4630683653) (lf 15033368672) (lf 4630683653) (lf 4630683653)) (lf 12819226795) (lf 52232909938719) (lf 3195187)) (node (lf 11879456909) (lf 69823350956063) (lf 66527500755017) (lf 1597575)) (node (lf 120957017759898) (lf 8560262142083443769480) (lf 132507192090799) (lf 548904)) (node (lf 11745419427) (lf 6107619411) (lf 572024230805094494) (lf 688195))) (node (node (node (lf 40134926016521) (lf 17046683772) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 53332689952801) (lf 3227973)) (node (lf 15944596496389) (lf 292768064666468384) (lf 7449976939) (lf 16107044871)) (node (lf 12819112095) (lf 1925315) (lf 508967238012370992) (lf 11543273516)) (node (lf 32438613270563) (lf 122060287959190) (lf 141304291786976) (lf 17046683715))) (node (node (lf 112710479093893) (lf 12752044182) (lf 9445746397715736690848) (lf 3178845)) (node (lf 13745439023113) (lf 55530236715013) (lf 68726792478765) (lf 647192)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 1007699) (lf 13087752250)) (node (lf 129205167022243) (lf 122060556427418) (lf 3326221) (lf 14362992726)))) (node (node (node (node (lf 1335443) (lf 983124) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 123160135155916) (lf 3211559)) (node (lf 1695919) (lf 68723570860077) (lf 131407143297191) (lf 10470088732)) (node (lf 120409073868947) (lf 468418346611163204) (lf 69826572574827) (lf 10469670940)) (node (lf 55528088969251) (lf 101553901283135817486237712) (lf 8255135803) (lf 15033172032))) (node (node (node (lf 1105927) (lf 16107044964) (lf 1105927) (lf 1105927)) (lf 8781505959783715651750) (lf 105785658228184424664121374) (lf 3195197)) (node (lf 14027071633) (lf 11732696719070832476190) (lf 62129454227497) (lf 1105999)) (node (lf 1302559) (lf 745551) (lf 140203773485287) (lf 1695784)) (node (lf 26940786663461) (lf 46734814781461) (lf 572022031244836926) (lf 15033172035))) (node (node (lf 110510650499205) (lf 91882494582086001678942224) (lf 53332488618016) (lf 3342663)) (node (lf 10182728842672787832836) (lf 35738154827808) (lf 7449960491) (lf 1015815)) (node (lf 14966841503) (lf 5436448837) (lf 141303419363537) (lf 13892943916)) (node (lf 10994520702001000833058) (lf 15034163414) (lf 3227907) (lf 13422461000))) (node (node (lf 918828891648401540) (lf 67624193466427) (lf 6778806307) (lf 3277151)) (node (lf 13745371906056) (lf 97926681115943859833552900) (lf 68727060930637) (lf 15033171992)) (node (lf 87046201075363972919820304) (lf 778319) (lf 679987) (lf 12482936890)) (node (lf 59926672416811) (lf 68725718605909) (lf 3260687) (lf 1695844))))) (node (node (node (node (node (lf 286725) (lf 983119) (lf 286725) (lf 286725)) (lf 3984766962290204688420) (lf 53332555767837) (lf 3227927)) (node (lf 385055) (lf 4501284810151336165402) (lf 55531981545509) (lf 3309933)) (node (lf 10404224882845128286226) (lf 56630687899719) (lf 59930162339885) (lf 1015832)) (node (lf 123156108116112) (lf 1958095) (lf 8523800679) (lf 131953878499386))) (node (node (node (lf 872488965) (lf 126458199326806) (lf 872488965) (lf 872488965)) (lf 4228243499) (lf 53332690034775) (lf 3244331)) (node (lf 3288473609) (lf 11658630518499585654812) (lf 130857387475110) (lf 12482723847)) (node (lf 3394471143134332141588) (lf 128107132035271) (lf 69826438324271) (lf 131951865233436)) (node (lf 10773348923200854310916) (lf 132506252353737) (lf 68727664902236) (lf 1015872))) (node (node (node (lf 1122439) (lf 15436021862) (lf 1122439) (lf 1122439)) (lf 62125695688745) (lf 140202699612375) (lf 3244351)) (node (lf 1812127763) (lf 140200551866527) (lf 66528037642281) (lf 14362402902)) (node (lf 2080595991) (lf 1695949) (lf 62129856946225) (lf 15435874344)) (node (lf 216195324652584968) (lf 50583239688212) (lf 140754602934462) (lf 15436636262))) (node (node (lf 9887797121270329483268) (lf 131953275027600) (lf 123709890896033) (lf 3293515)) (node (lf 47830836387863) (lf 811075) (lf 130857723322538) (lf 327704)) (node (lf 53330676293663) (lf 7315497029) (lf 9445818464107209818288) (lf 126455380754476)) (node (lf 102816082665643) (lf 6241869851) (lf 3326211) (lf 131954818023496)))) (node (node (node (node (lf 548883) (lf 17046683727) (lf 548883) (lf 548883)) (lf 97318390292621) (lf 51132995575837) (lf 3277083)) (node (lf 1187975) (lf 104466155389082) (lf 468429893160960036) (lf 3342703)) (node (lf 102815008792731) (lf 127008023060679) (lf 110016824881924623630434348) (lf 102265050841116)) (node (lf 2886000675) (lf 53331750395921) (lf 8389615723) (lf 548928))) (node (node (node (lf 2483134469) (lf 15033204832) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 53332690001951) (lf 3178801)) (node (lf 5436219409) (lf 35738356244511) (lf 57731273498697) (lf 548871)) (node (lf 121506572230797) (lf 8560262142083443769540) (lf 110621361574202983892762670) (lf 11543085096)) (node (lf 56628003282983) (lf 5839167571) (lf 68726725247036) (lf 1695811))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 1843297) (lf 3350935)) (node (lf 10335994003) (lf 35738356260897) (lf 15638249672) (lf 1106020)) (node (lf 6375858207) (lf 1794255) (lf 508967238281003088) (lf 17046683688)) (node (lf 468400752277356552) (lf 531472590289027094) (lf 141304291786976) (lf 1597560))) (node (node (lf 112710479126669) (lf 1378133375235407890) (lf 8302034753247350751392) (lf 3244369)) (node (lf 14429708439) (lf 46734412161093) (lf 62129722712109) (lf 548888)) (node (lf 35736342732817) (lf 15906480325) (lf 974931) (lf 139649520484396)) (node (lf 129205167038635) (lf 14967087323) (lf 3326217) (lf 688207)))) (node (node (node (node (lf 1597573) (lf 819284) (lf 1597573) (lf 1597573)) (lf 1062946280693907596) (lf 105181121531399715726917660) (lf 3326241)) (node (lf 1302663) (lf 35738222026797) (lf 4353927054535982596166) (lf 196615)) (node (lf 120409073885339) (lf 40136939708425) (lf 131957302050988) (lf 109961632350236)) (node (lf 11476983971) (lf 62127843385361) (lf 8523833435) (lf 1695808))) (node (node (node (lf 4630814725) (lf 15033401440) (lf 4630814725) (lf 4630814725)) (lf 16040452267) (lf 69825364451359) (lf 3227955)) (node (lf 10805715081) (lf 69823216705583) (lf 66527500754985) (lf 13422362631)) (node (lf 990879889489084556) (lf 647245) (lf 140203907735783) (lf 1597480)) (node (lf 15503515811) (lf 5839151123) (lf 572024230805094462) (lf 1597524))) (node (node (lf 40134926082057) (lf 62126769446953) (lf 53332622934096) (lf 3211591)) (node (lf 46731190542357) (lf 35738289143856) (lf 7315742819) (lf 16107233392)) (node (lf 10671579287) (lf 1925339) (lf 508966138500743216) (lf 13087637548)) (node (lf 58827831877675) (lf 118761685827734) (lf 17248944352) (lf 17047249022))) (node (node (lf 112711552835717) (lf 1531963) (lf 9445746396616225063072) (lf 3277149)) (node (lf 18143619768329) (lf 55531042086981) (lf 68727060930661) (lf 1695768)) (node (lf 53330676293657) (lf 1695823) (lf 1007667) (lf 109963645616186)) (node (lf 1053937981860438178) (lf 1810525) (lf 3162383) (lf 15033172047)))) (node (node (node (node (lf 1597587) (lf 1015892) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 123160135155868) (lf 3227943)) (node (lf 927837191354318982) (lf 68723570860061) (lf 130857454854342) (lf 327687)) (node (lf 981871590655615122) (lf 360328107062231048) (lf 62129856929839) (lf 117658213859356)) (node (lf 55528357404707) (lf 101553901350691461298487312) (lf 68727732019293) (lf 819264))) (node (node (node (lf 73735) (lf 983140) (lf 73735) (lf 73735)) (lf 1450033) (lf 105785658223678075989245982) (lf 3244349)) (node (lf 7674638256168252833928) (lf 12819325103) (lf 66527500738633) (lf 1695879)) (node (lf 2214846491) (lf 876623) (lf 140203773452463) (lf 688168)) (node (lf 22542605918217) (lf 51132995510293) (lf 141304358756543) (lf 15033983072))) (node (node (lf 79174032212100) (lf 91882494649641645491191824) (lf 141302345490653) (lf 3162443)) (node (lf 10182981046450943836164) (lf 1597507) (lf 7181459499) (lf 1106044)) (node (lf 1318945) (lf 6241787981) (lf 141303419363505) (lf 11543412780)) (node (lf 10994736874783114616866) (lf 14564376776) (lf 3252619) (lf 117661166649416))) (node (node (lf 253969) (lf 33539064487979) (lf 7181492323) (lf 3318163)) (node (lf 17593863946248) (lf 112713432342661) (lf 68727060930605) (lf 819224)) (node (lf 123705863954589) (lf 909391) (lf 549504032302579762) (lf 117660227125306)) (node (lf 59926403964965) (lf 51133398294557) (lf 3293455) (lf 15435874383))))) (node (node (node (node (node (lf 548869) (lf 1695864) (lf 548869) (lf 548869)) (lf 3984712917445207425036) (lf 68725987057741) (lf 3277079)) (node (lf 647199) (lf 4501275802401721630746) (lf 59930162274341) (lf 3211631)) (node (lf 10404368998033204142098) (lf 98530627489893313900199942) (lf 68726792233005) (lf 17046683672)) (node (lf 1335331) (lf 1712209) (lf 8523800663) (lf 12483231802))) (node (node (node (lf 1409359877) (lf 131955757547606) (lf 1409359877) (lf 1409359877)) (lf 7449468971) (lf 69825498701915) (lf 3260715)) (node (lf 5435957257) (lf 11658900734477227884572) (lf 1908841) (lf 12483354682)) (node (lf 3394471143134332092428) (lf 128107668906183) (lf 69826438291503) (lf 10469965852)) (node (lf 1368103) (lf 132505178546321) (lf 68727664902204) (lf 17046683712))) (node (node (node (lf 1237127) (lf 15436054630) (lf 1237127) (lf 1237127)) (lf 62126769446959) (lf 140202699579551) (lf 3277119)) (node (lf 3422740499) (lf 17114325167) (lf 62129453998121) (lf 15033171975)) (node (lf 4228112411) (lf 1679555) (lf 62129856716849) (lf 16107044904)) (node (lf 468400752277372964) (lf 1761367) (lf 1153061708313116862) (lf 16107044931))) (node (node (lf 86321394720901) (lf 131953275011216) (lf 141302345474209) (lf 3342667)) (node (lf 10256777031044682629126) (lf 1614019) (lf 1941613) (lf 11543085080)) (node (lf 18143888220177) (lf 7315628109) (lf 9445818464106941382832) (lf 131952938975276)) (node (lf 129204361732267) (lf 6376087579) (lf 3350935) (lf 13422755912)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047347326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739125901) (lf 68725718556701) (lf 3326235)) (node (lf 1302673) (lf 12752216234) (lf 486445941139210276) (lf 3252619)) (node (lf 120407194837147) (lf 7896134315035445444742) (lf 132507057873069) (lf 10469507100)) (node (lf 3422871587) (lf 62127843418129) (lf 8389615707) (lf 1597504))) (node (node (node (lf 4630618117) (lf 126458870415456) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 69825498701855) (lf 3309873)) (node (lf 2951695242168969035784) (lf 69823350956091) (lf 57731273498665) (lf 1597447)) (node (lf 87971467575436) (lf 7969930299079227113608) (lf 132507192090855) (lf 12482723880)) (node (lf 10847144907794660253702) (lf 6107603027) (lf 2089087) (lf 1597519))) (node (node (node (lf 22541666164741) (lf 1015928) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 53332690051153) (lf 3178821)) (node (lf 46730922074131) (lf 35738356162593) (lf 16108036296) (lf 15435874311)) (node (lf 10805829787) (lf 1925327) (lf 508967238281003056) (lf 102266124582956)) (node (lf 1400875) (lf 122060287959238) (lf 17249059056) (lf 1015875))) (node (node (lf 112711552868493) (lf 1564839) (lf 9445746397716005191840) (lf 3293521)) (node (lf 963857191810515078) (lf 55530505183301) (lf 68726792478821) (lf 1597464)) (node (lf 53330676293661) (lf 15906611405) (lf 974899) (lf 12482773050)) (node (lf 102816082649251) (lf 14832853147) (lf 3178765) (lf 1695828)))) (node (node (node (node (lf 1204359) (lf 15435874388) (lf 1204359) (lf 1204359)) (lf 129753983303820) (lf 123709890977949) (lf 3227941)) (node (lf 1433735) (lf 35738222026781) (lf 4353927054535982596134) (lf 1105944)) (node (lf 102815008776339) (lf 44535120437257) (lf 131957301805228) (lf 10469629980)) (node (lf 11409866915) (lf 62128917192721) (lf 8523833403) (lf 688192))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 69825364418591) (lf 3277107)) (node (lf 11879456905) (lf 69823216705567) (lf 66528037642341) (lf 13422878792)) (node (lf 120956816408716) (lf 745549) (lf 132507192058031) (lf 13422362664)) (node (lf 15503581351) (lf 51132995625029) (lf 572024230804963390) (lf 14362001475))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 53332622934048) (lf 3227975)) (node (lf 46730922074117) (lf 35738289143840) (lf 7315742763) (lf 983047)) (node (lf 12819095707) (lf 1053962173398220994) (lf 141303419363565) (lf 109962706092076)) (node (lf 32438747488291) (lf 122060220711062) (lf 3187075) (lf 13422420040))) (node (node (lf 112711552966797) (lf 34638710399027) (lf 6913040483) (lf 3211615)) (node (lf 18143619751945) (lf 55531042021381) (lf 62129722662989) (lf 688152)) (node (lf 53330676293649) (lf 663631) (lf 811091) (lf 12482895930)) (node (lf 1053944579064422562) (lf 53332555817045) (lf 3211535) (lf 15034081376)))) (node (node (node (node (lf 1597603) (lf 17046683732) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 121510666272924) (lf 3309863)) (node (lf 1187857) (lf 35738221912093) (lf 130857454854310) (lf 1105960)) (node (lf 981886983952621714) (lf 468414498119122952) (lf 69826572574823) (lf 123155772080156)) (node (lf 24741763391493) (lf 132506252353741) (lf 68727732019261) (lf 15435874368))) (node (node (node (lf 188423) (lf 1015908) (lf 188423) (lf 188423)) (lf 26941189365801) (lf 140202833862875) (lf 3277117)) (node (lf 1204243) (lf 12819325087) (lf 66527500738601) (lf 688135)) (node (lf 2214846487) (lf 876611) (lf 8855513644349823500462) (lf 14362001448)) (node (lf 26940786663433) (lf 50583239802948) (lf 140203773386943) (lf 819267))) (node (node (lf 109960357789828) (lf 132503030849709) (lf 141302345490593) (lf 3195211)) (node (lf 1237015) (lf 565315) (lf 4501501009324950700074) (lf 17046683655)) (node (lf 35736342749213) (lf 7315529805) (lf 141303419347177) (lf 117659287601196)) (node (lf 10994736881380318609451) (lf 1794139) (lf 3260675) (lf 123158724870216))) (node (node (lf 385041) (lf 67624059232299) (lf 6913024035) (lf 3342687)) (node (lf 17593863929864) (lf 109964384813188) (lf 62129722466349) (lf 15435874328)) (node (lf 123705863938193) (lf 1712335) (lf 8523817079) (lf 123157785346106)) (node (lf 33538393350181) (lf 68725718605853) (lf 3326223) (lf 15436734566))))) (node (node (node (node (node (lf 286727) (lf 1015887) (lf 286727) (lf 286727)) (lf 3984766962290204688396) (lf 68725987057693) (lf 3326231)) (node (lf 647215) (lf 4501284809600976371738) (lf 486445941139456068) (lf 3285391)) (node (lf 10404369013426501148690) (lf 98531217785703672605851654) (lf 110016824881924623630630988) (lf 10469310492)) (node (lf 2617548835) (lf 53331750395977) (lf 7986798679) (lf 12483264570))) (node (node (node (lf 2483101701) (lf 14362280022) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 53332690034719) (lf 3309867)) (node (lf 3288604689) (lf 1564735) (lf 62129454243941) (lf 524295)) (node (lf 88521223397517) (lf 119310502109321) (lf 110620845065368920025317422) (lf 10469998620)) (node (lf 25841275035683) (lf 132506252353681) (lf 68727664771132) (lf 13422362691))) (node (node (node (lf 1368199) (lf 16107110512) (lf 1368199) (lf 1368199)) (lf 35737416605737) (lf 8265145767599913156766) (lf 3309887)) (node (lf 3025491222364862709779) (lf 17114325151) (lf 66527500509225) (lf 15033491552)) (node (lf 4228112407) (lf 1794253) (lf 62129722695729) (lf 983080)) (node (lf 468396903785332744) (lf 531476438915366982) (lf 140203706269886) (lf 16107724912))) (node (node (lf 95117487743109) (lf 3959840803) (lf 141302345441441) (lf 3178833)) (node (lf 10671546515) (lf 1630403) (lf 62129722712165) (lf 12482723864)) (node (lf 35736342732825) (lf 7315496973) (lf 1007735) (lf 11543707692)) (node (lf 102815948431523) (lf 6107586587) (lf 3178761) (lf 13422788680)))) (node (node (node (node (lf 1106053) (lf 14362001492) (lf 1106053) (lf 1106053)) (lf 96768634470540) (lf 68725718491165) (lf 3178785)) (node (lf 1433745) (lf 12752216218) (lf 1892455) (lf 3187075)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 132507057627309) (lf 10469531676)) (node (lf 6644129827) (lf 62128917192777) (lf 8389615675) (lf 13422362688))) (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 11745452199) (lf 69825364451415) (lf 3326257)) (node (lf 10805715085) (lf 69823350956079) (lf 62129454243881) (lf 1105987)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 140203907735787) (lf 524328)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 69826438225983) (lf 1695939))) (node (node (node (lf 22541666230281) (lf 17046683768) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 53332690051105) (lf 3195205)) (node (lf 46731190509587) (lf 35738221944865) (lf 1925227) (lf 15436144742)) (node (lf 10805829783) (lf 1794243) (lf 508967238280806448) (lf 11543248940)) (node (lf 32438747504683) (lf 999917878962077846) (lf 17249059040) (lf 1597564))) (node (node (lf 95118293049477) (lf 1564823) (lf 9445746397716005126304) (lf 3342673)) (node (lf 18143619768341) (lf 55531042054213) (lf 59930565189677) (lf 13422362648)) (node (lf 35736342700049) (lf 14832738445) (lf 1007715) (lf 12482797626)) (node (lf 129205167055019) (lf 14967070875) (lf 3195149) (lf 14362001487)))) (node (node (node (node (lf 1335431) (lf 16107044948) (lf 1335431) (lf 1335431)) (lf 129754184654988) (lf 123709890863261) (lf 3326245)) (node (lf 1695903) (lf 68723839311931) (lf 4353900032388126785574) (lf 10469212167)) (node (lf 120409073901723) (lf 57729259970569) (lf 1957999) (lf 13892812828)) (node (lf 24741763391523) (lf 101553310987325458780586000) (lf 8255266875) (lf 14362001472))) (node (node (node (lf 107761535877253) (lf 15435874404) (lf 107761535877253) (lf 107761535877253)) (lf 16040452263) (lf 105784551419033653416149022) (lf 3309875)) (node (lf 11879587985) (lf 11732696719620923834398) (lf 62129454227529) (lf 1695751)) (node (lf 120957017759884) (lf 876621) (lf 140203907735727) (lf 647208)) (node (lf 1035923583015338118) (lf 51132995624981) (lf 572024230268092478) (lf 14362894422))) (node (node (lf 79791760605864921497911300) (lf 62126769446929) (lf 53332622835744) (lf 3260743)) (node (lf 46731190509573) (lf 35738289045536) (lf 7449960547) (lf 1106040)) (node (lf 14966579355) (lf 1679437) (lf 141303419363561) (lf 11543371820)) (node (lf 58827831861283) (lf 123709622509769) (lf 3195139) (lf 13893173320))) (node (node (lf 918820095555379332) (lf 34638710399019) (lf 7181475939) (lf 3244383)) (node (lf 17593863946260) (lf 97926681079912863791333380) (lf 62129722662957) (lf 14362001432)) (node (lf 87046200935750735069642768) (lf 647239) (lf 811059) (lf 13893058618)) (node (lf 1417261) (lf 68725987057755) (lf 3244303) (lf 819279)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 123160135041180) (lf 3326247)) (node (lf 1140957193) (lf 68723839311917) (lf 1071984270166769830) (lf 11543085063)) (node (lf 1286173) (lf 468418346611163144) (lf 69826572574767) (lf 10469802012)) (node (lf 55528357437477) (lf 123709085556881) (lf 68727731888189) (lf 16107044928))) (node (node (node (lf 319495) (lf 17046683748) (lf 319495) (lf 319495)) (lf 35737416622125) (lf 140202833862871) (lf 3326269)) (node (lf 1543675923) (lf 17114325179) (lf 57731139051561) (lf 1106004)) (node (lf 4228128799) (lf 876635) (lf 1974385) (lf 15033172008)) (node (lf 26940786647049) (lf 50583239802900) (lf 140754603065566) (lf 1597540))) (node (node (lf 1155085) (lf 132503030833297) (lf 141302345474265) (lf 3244363)) (node (lf 17044108140563) (lf 581699) (lf 16040960235) (lf 17046757502)) (node (lf 35736342749209) (lf 5436448781) (lf 9445818464107210014928) (lf 123156845821996)) (node (lf 10994736881380318601250) (lf 6376104027) (lf 3285391) (lf 13422592072))) (node (node (lf 647185) (lf 4501284810151336230954) (lf 7181459491) (lf 3178861)) (node (lf 1269787) (lf 112163408068740) (lf 68726792429645) (lf 16107044888)) (node (lf 123156108132508) (lf 1695943) (lf 8121147495) (lf 12483067962)) (node (lf 59926672416805) (lf 53332555767885) (lf 3227925) (lf 16107044943))))))
set_option maxRecDepth 524288 in
private def p2287636 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a32343c69d0d0d1a0635086808cf71ad433d43558d760d52331c6b90cc5192e01c864a85cf012417342db8d5e0b6a188c37f06210c361bf830c861f0dfc187466d8d7619b2184c37706110c1e1bb8306860b0ddc182430985be0c22183c2df060d0c1616f830486ab1ac41aa401d803a0d52009c01306a9006e00d8354803f1f1c00f47a98f76007a3c6c7cf003d1bb6376801e8ea71f2c00f47338f1a007a388c7b7003d1ab63e1801e8d231c4400f468f8f7e007a346c7d3003d1a1e399801e8d031d4c00f467b8f52007a336c7af003d198e3d6801e8c971ab400f434f869e007a173c2e7003d0b6e16d801e868b0d1400f42e585ca007a2f1c64b0bc5192632586488c7f192c31f462f8c9618ba314c64b0c51187e325861e8c2f192c30b46138c96184a306c64b0c19181e32586068be3192c2f845eb8c9617aa1a0c67b0681022633d8088801b19ec00646558cf619b22eec6870bb918c634686308c371a3430d46158d1a1852301c68d0c0517fe34685fe8c9f1a3432a45f78d2217da31cc6911155175e34885d68c6f1a4434046358d22193a319c6910c7117be34885ee8be71a3c2f943418cc60d02135c63704d518c6319826a8bf718d413545f78c6209aa044c5fb011117ce2f980888bc317dc044400d8bc200322eec5dd0019178e2f1800c8cbb0dec32e490b85c6242a436c03b10d924a639c89288ee31ddc3b848c5895223120d7c03f035d06b601f81ac8a530dec294439986ea0e6217bc2dd05ed149e1bd85268a570dec295443b86f210ea21bc379086d10e61bc843885f30b7417c40578076015a02ac03b00a90c260208308860f0104183430580820c121cbc375072d0e6e1ba839a81cb00f40724969857e171a02dc04300b50ea61be83a881db011407641b7808e06da29ec3830a7911261c0844885fb0b9417e44478702111a188c2e706210c36173830c861f0b9c187405d8086017248ec233123924fe2e2893f08dd259e28e896588ea12524b1c30b0935258630285f98bf20222461c00d11861802440c4370682220433a45d78bae00324afc4bd098620e24aec1e90421256e28b849492b310042d1422d816e08b224cc49904e1255e12f825d0135255608282848d0b079c146465d8682149c32e86910d09254e144820e92a30db41b78212929f01140238270923f1ddc48f494d83d60a324a5c52f0b8125262c485a2928f02d401b4945886a10bc441494392560ef2307c0890be61a3c30749418a72170249fc3850a2e15422fcc6870bf124f627285a292770db420c49398efa1e24214877a926f01a409648738a1e158a17fc2e505fd1dc63b888730e1524d626485330ac924ce08f841c926314bc2868562925f0c2c1e6492d87560ef2495c5750772122a43ac51710e924a639988730e0d1f863f084c709621d0a3f0c73509661f82493c2c5058e026a492c5a7124715c41de441f87560f2a20dc35308310d1e20f8347083524862c485a6923f1a9404d491d89c207ca48dc5890b69194634686508bd31a342f449198a66126a48bc58f122b101c2d346658cca0d02489c1a504e124462c782970b4d243e1178270921b0a5c42e490b88f611f442f490988020efa483c571077d23d617788f4920b06a424b49038606125a42dc85b011117d62fa80889203091c16c48ff873223f604486670d1e17ca47dc3ab077d239e06988e691f30e3c22c48f7852a23da32fc65f068123de0b382d491eb11d424348f385de12dc24648f1834a0712477c17301ed0476064811c91db122c2ba83c091d70bbc44648e985de0f0a473c16911cb014c07e48e380ea04da470c19d0395237e14982d28cc319cc2efc3410bbe198246ec075042d07d6117819303e904760a9811c91b7014c07c48d98b52235e2b7848891ab07ac10a48d3854e09c2468c4890ade1692467c089057217e43438644919b13cc2d248cb816e026a464c52d0935231e0ad82d48cb70e9404d45d58baa196c1a048c588ea1222461c6910bad230614783ef0b8d060e2c485a482ff05fc0468182917f028c05082d6917b134426b848691770eac1e445b98af20f022dbc5b90ace16da45cc56d0ae616d245bc069116522d62b985a6916722b404d88b1821622be15e828e915b078c45448ab8cba0d02454c2bb0519229e1498786914b20cc14f875e89b7136c14348a3887e170a450c1e70521226e21485b482a30a3c14881511135227e100820909aa077a44ec1e70421226e118809a913314dc04d46578d0e195a1e9c30b07a5225e2c488958a021692449c58f0b4d126624c85c6912311d4254848a845b08b40a8809a911f0df41bf8330911b0eac1e0488b88060f0a304c6910c11188634886208f671ecc00f48898d7e1fb404d48878ee21a9400f46258d0e1892442c1570235220e04483410bea2206348865c90ff100c0b6845490fb094c43dc51d0a9921e6214845490ef059c16c4875884216c2439c417082a0d52438c29f0f1d21be20685a690db022402b85f30d1e179a435c069042d17f632c85e5811217942fe4869880e1152433c2e9078121960b982d490c70e9c23745db801a02242eb86910be9176600685db0bb12186179885f801a0d042ec868d0cbd21762c785a490b717cc347862a90b30a24109485782fa05ec04d48558ee61dfc3bc885385de0ef21a8c351003d) (ReplayFast.packedGroup 6 0x33409b81310bb201a408e892704e206940e4804f01ea28642f042258b3228bc12988070f9a1b642a68553020207240d2849113fa05bc15389b101f504062cc833500a6013c1cb866b0cce17642f9826902020aa411282868b7714fc2e9844b0b9a094c40387cd0db2298c21085bb087e20a42c08a0d11760374078891303912906225825307ba10f45208a63834206645318a6589ea139c24286650bc60ebc06683c094c7094c2a685170b8e0a9c4fe82d70826033407a85d9039208a42f0433f8b320cfc19a8253098a07140e5804d009e12442a883970cd6199c2f982a9034e0b5c51f85d901e609a408080c6892308a404485e10d1214ac2bf8491035215ec530c2690bb1297e2a68553045223f647e83969483271c26281c50396013c507ca4109ea18e433485f5072e283a520c54d13b608a42fa44138a9a154c4b08413130a290252ec809003a004c00d871094b7079410847538fda1d4a52cc24903950596027816501f9295e2c088ba94ab0e8c2374a5387ae1e5a528c24b04a61d3a527c199091129360b08a4b828e03da524c2a7122528ce0278a32932b154c4ca83950be9291e46e801c948b09a41d7857b077e0d8426b844f0c720b5c12882410be9290e4fc83bf14170d845054027838a009c0e44a418bae17642fa851b0cbd28fe0e580f505ad28f61fa84549477039407d4a39807a00ec07d4a37884e115251ac39908b128ce0b780fc94630dd41bd8550945f0aac0af8976942b154c4b0c35b06b20f0a339c9af01ee25dc15489611429104e20986730bf2146c2ef4a2d82e6285a515c04d01f9286e0b988e5143617cc2fc86670cf20e6421d84569453090c113822b038a12142a64a27848615442a98229144b12140e24a23873219ac33485d90c722886133859703ae0a1a26dc4db0af5287e33285d50bc6193450ec2670f5a0bda50dc24114330aa416b4a1786ea0de422b4a1382e6271450185f30bea17e42f0864d0cce19e43028a1506c2284c2cb8638942b0eac1d780e49427271450183c106c218e41cc82f708ae11dc21d857b01c2099c2ec4a1187120ffc2a98363078507560ea81a70321283e11485508067013401981ca86c30efc1b083c0941b280c1d5888d077e0d84505c5df0ce6104a338c9f90be617e43388679086e0eac44683bf06c2104a2e8c2ad13fa280c4ff89af0ba1282630c81ae940f07440c5825b038928164fc843694070b8416e83c093d7057c15582d493cf26bc2f985f90c9a181417b8001009a039407c438f84820aa416942eb898627144f389af0bea17844f885d70c9e014c46d838f06420c7c1d780e105d60c244f5857a940319d421b49ff8b2a27bc15a80f693fb09440b782d693f7057c0a480f693f30eb41ef83be8ba30ab42ca89e90b5a112c0b989a711de174447280fd05ae14fc02682410bf21814072800904d20ebc06189f10af611d44bf49f793ee033406a89e50bad27de4e289d8815b05c405649f5875a0fd421283e893e70eac1d788c39186039215ac59502920ad24f8c5f30bea19342eb83af077e0f041b082f693df04fc0a085b493db183c0bc49eb88f618e24f4c37b06f216c24f3c2e105c615ea056c04f04aa0e5405649e584ce27824f1c595085a0ad24f0c19908f224ac2bd49958aa615341c4899493bf1654159851f0b6527664ec857904ce09a41e082f50bad27664ee89c713b223b24eec1990342175c1d7857b09060f024edc9c7091a2766179863893af0ba401b49d58e72004c00e801b0d0d274e1cc845693a3094c4e7c17305b1273630d81ae939714742c185b09393115c2a285b6938f139c23b8488938b0eb41fa83be93871464273854c856b0ad42da49c1855a237a4dfc25310ed26f614a887693770f5c1e649b98b0a209a4dbc1c5034a12724dac06900b51d4e009875291ef0ab447b49b3834a26c606e827093071e4c4c14973802625ca4d7c03d007603e24d6c2af056217824d5c3991353175433349a78b2a0ab444d49a5833e12224d1c2ef064126860b981670e39267e129899d82e60b5a4cdc0d308060efa4ccc3f507fe19924cbc5170a990e461c2846e870f0e441c38988932b146431c489b8b0a226a4c9c5830a3a16ca4c8c5e1131f193c183498d897e0bbc4764975802625d24b7c01312dd262e04485f90c4e182c0ed8105050d2626212842d1105261e027817101f9131602984c5039525e60098978930b0ebc1df4983803a006c00986b093030f9408248f389ee23ca4bfc5950b660a1c11284d912fb0224344852692f70e24441497980360074340497784a60b5a46fc24711bd25d600e801b110d25ce00e801b0d211d4e00e875292e3108422a496f803a006c367496d8496154a2fec3770bfa0c224b5c4e5091122ae0cf81ca8fa720ac25e873e8f9f1cdc39885da8f971ee43f986c50bb511ce1d385c908e51f1e12284e911051f0e2c4891b05aa0b4c2d3814107be10dc05385e50cf914e629c84e28f7f0b6c33185da8f77253400d47b788da11ac1d185cc8f67083401b47af857e0a323d6c4790af51ea63a084f30e891e363f681e703d6004c3a9c01b0d591b4e0f181e70cda026a00fc6d3003d1cce36387a88e231b6c3c646ed8d2a1bb2367c6d70ea51ac635487328d5b1afc3d946a18d861c4234cc6cf0d591a4634c86908d1f1b2c347468d8dbe)) (q (ReplayFast.packedGroup 6 0x89402f827710790ad60cb81d1040608041b3806084ef1b6440387870a7e02b413b883310a228cc36d8809075211bc21f8829111a0bd415a821904820aa44de88df0e4e0cfc3b443a9870a0e8c3f3805313450cfe220809b05d701a409b42b5900e1f3436c85e50bc217d432c849114c226343f383a308de108421f882907560f1c45d80e1060e176423a82670af509de519817311de239407e804d1426090450c40ad8db620242be85810afe214441488450a6602b447281731066040621f8863124e1712056c8510a6620a43f384c912c5017e38187871092094c4de8727145e201c3e686d90202033406a8131026e017c41e89f704ee1da403480ad10660ad442889df055a27f453942b58e06035406682530db6202440387cd0db20ad404d821914e6013c0b781c901f6069406e88d2856b11040aa893e815b03540668253015a286453942778b0220a42be88510ad215b402f884904a626f43938a2f0db6202440387cd0db227dc3b4807500d201bc4938277106610fc237846d07ae0ea213bc253145e201c3e686d9015a05cc4e88a1912ee09dc2f08a6f0bb1040638187871092094c4de8a2f100e1f3436c8a33020215f42ca89df055a0bac4ee41018e061e1c42488070f9a1b6415a883d05d6094c19f8101066b01340d081ca8203094c517810111b61314177819913e60f02080ca3304a626f45178101138e244c0e2410184a606642098335075a0f0451384850a9a297c08081c888272994209433f85d628cc51785e50922299c23f83ad03420cfa248c5710b2e16641b0866488ff28cc51785f50bc20bac5338a610b750bae5198253145e28440b989d1143227144bb80fd0ce609d42f285f504f201342bd866513b211fc17542b590a228cc1298a2f100e1f3436c85670ad616041e0882900660ad4419843f08de11b41c283d70aa2154c3f384d100a612440e442b58db21f3440384fd0ed215ac1e082e90afe21142c08a3304a626f43938a2f02e62864477897701fa17e406e82a70096181413880e5036602f4388806f006d08964268225052712f441e427d8396061c0e44225909a206c3c382250f461c0c1498a2301a61c9c09880ff026e04e403d808310921b6c40482ab02be174446f82d5047620f43b4807500d201bc04d823904fa21442e78595056a16d407d8421086a014c41487e707ae1eda13ec76901fe034c39380d5019a212440488070f9a1b642e4883309b615cc2b785710b2e166413e86230bb206140cc81910e2212240d481110036139442281e50a71188e335865f14f20ffc1de44db8ed208ec06a80cd0f9a1b644f285d90c4619ac26d8577058a29e42458487037e139407d821101ba243a53cc2f305de0eec51a44db850e076c26a847709b60ee424342398db620242b685670afa15fc1438851108a07344938537036a08e2511c07b1092201c3e686d914ea21442e488330f4605844e28a4d11de27ec4d888e501fa050c22a8457009a0d6c5114a758afa27fa2e8c2ab02be0b5a149c7030526174406980cd01aa1c9c0988137107a1c9c40387cd0db229d43d18a7784a209045394a758db6202440387cd0db215b42b4857d10a21e8c123825104821da42f985e100d201bc33f85d9124e0664537848914db122c0eb8a1b85e6142a2e8c8490ba2201c36c88330b921e8c4288a33048215f42ca88f7055a277633885b48ba3201c36c898714361e8c4c3817311de09042e888e514da03f2149c83d10921c0c40387cd0db2277406680d5052620cc2e487a310a215f42ca82ad13fa0b5c2d98a7301ea08a40e442938e06034c3938131026e0354066829314ea013c0b881c901f6069406e87a311a7234c4fe4a7581aa033440387cd0db229cc3d18a1982e62862539c5e50bc2176423c819913ca122c2cb859905e61992149c8070f9a1b642b685690afe1e8c0b982d905ae0a4c15382a904ee1da40378a6f0bb2175c2f08619009e29c60d781c894df06140cc81910e220694506c0c904e1277642488070f9a1b6453788330b921e8c42889bd146615f42ca82ad0b6a16cc4fc86710452148c50681c5148610dc2bc89dd0ce929be40386d9130e286c53787a294c3066453089dc94df261c0b985d111de0b5c47280fd055229b60268a129437271440386d90ad615f42c0836114361e8a534c07506e108964268787044a1da453487a294d7146c2a649f7849613dc0cf854d098a07140e58489091a08a402785690ade0bcc2fa89f714bd29a61258703100e1b644e08293145e0b641c7816f01121a24534883c89fb0a4c12589bd05b205bc1c78a2f0be617b453589c101121a24534864d0bca237c15389d109fa19941d6833f0782067417b805311b628564d981c889fb13f450a4a6b84960cdc27581d383a6080c103819d00c129a612584f7033e153446289c70a55089611287a294cf17842fa89d914c7033406a89e50bb1276e4e389db09ea18e2520c0c30509283e066885e9363033406f80f6844b20f442687030f0e206c12989bd0e4e14fc2e985cd145e201c3e686d91482089426788e314b9089629f85cd0b5a174c22587870e0628bc12988070f9a1b6411284c5038a072c0278913941e16ee1d6833e844b1b643e688070e061e1c517853f0ba6173412989bd14821c9c2d6844b0db620240d081990b760eb411284850782) (q (ReplayFast.packedGroup 6 0x1ba414b86f10d261bac2c7838f0b4a169c200836507f21be43db86ff0b921c142be82ad11a60b5416984d113de094444147b78dd20a5c2c785a509e61bea330c1e509c5043611c8661021a205c3f587b10d7a163c3ca8297071e27ac4de85a50b4e17941b287b70cca0fdc1ef88110b9220742be82ad12351ede3ca82970b1e169427688128c8f1424306c3410d0504362c788810f3e1e443c586a7021a16942d3840d08020d941fc87990b921e942be82250cca183415b80cd01aa0edc2f182670af6063c142827f028a041215bc3410d06197c31c86650afa263403e804f01fa03e4053827d0392072c4fb850903f606742f1826914810896276879a821b1a9c3c587910f3e163c14c829b0e9e1c3411285a10f3613b427f810d0f3217243d2857d056e033406a89e50262178c07f8665075a0ef41f482ef084210bc3c78a530f6d0ade1df83c3075a0ebc17a8665131a178c027827d014e03f2086c4e50d521e4c353878b0f221e7c22585cf0b5a09ec06680d5026e04c4034806f00ea03fc086809b04320adc027817108b202ac13e81cb0bc612143328617875a0ef215bc27b01aa033415b816108aa11640a4842701f618e4029866907310436086810913061ac4297860783d2138a15bc5f514e602242eb856d0c5a191c0cc82b7140e0a1a13dc9c511f6261c47486390cd219d41cc845908a6058421d422585320a6c353878b0f221e7c2c785a308020fe420487990b921e942be85d1034729d413d86650c72197c3038617131a01f402780fd01f2029c13e81c9039627dc0d18001006608924fbc3350bb209a41d7857b08ea28224c6c6390cea19943098a750afa11fc0bc82b311ca03dc07e85b5009a10dc1d5888d01c2287a2e8c791019a03542e8427b8afa27dc353878b0f22263402780fd014e09f40e4879b08ee0cd424383b50af609a413d85d709ba186429081ae931b29d42be898d13ef0acc4d1c5230b6526364f685f50bc2239407b80fd0c6a180c026898d13e20bdc0048224931b11dc53084889103163c14b838f0b4a169c200836507f226344f589a3137a11fc1db89d113b217244ee857d055a0b542da80ef13ce010435583cb1101279e44187c305be0f2a4eec6dd0fa2220a4ecc6d10f8a220a4e8c6c50f72220a4dec251135305bc16c49a386f61fcc3ff88d30b92202a4c6c58f09a213b44698912927f28cc4d7856d0ad616042bf827f07820aac2f989e70bfa199c029839b063d244e41c882b0b9220fa469c57d055a16ca330c23909b6234c3ca44118cc21042469c58f11a623343cd48e1809a280c33285d50c0e193417b83c1111a15e41d780e5028e050c14048d391a6031c470890f89e61e6a47bc0f504f9238606a80cd0b1e188c2d1854b07f217461dd878b0d4e1e6c2dd85398ba2121a063c29b0b1e188c3c8879b09e614e42d183f9018d234e29f86738896174a311c40909f2168a30ac37506f2114a2b9c2e105ba0ef212ac03305ed031e2dd89af140615cc121825513da04f409d88db01f201340df8489138e12342bb85690aea031c50f46118cce0e5a29cc58f09e6168c20083f9081214e42a5c37506f6152a29cc5bb147214e406680d50776121c17185d188ee217a29cc5bb1472280c29c45bb88f2293a2b9c5530a9a02a42b9813d0276236c07c8397009a19ac2ec8269075e031a2b9c17913da184428d86388a73239407b80fd009a013c06f8243037e12244e3848d0ad215d444189b1143d037e2a9854d072e19ac33486670bb218e406f851b0be5136e26282970b1e233440944c5852e094c2c788cd145e0b640b7838f0b4a169c27d84f909d20fe4518847f01aa03d40e481cb007e061c2f08615034511fe4d78a0311050ea63ab869f0ea2220a13bc7f70f7a1b24441423980be1d22112c88d01c9017e426829300be1e8a056c04d11c1017e42687031036089436d87871012017c05680d30e4e09dc041807b02720aac0af85d111be08ec3b48131026e03fc034883d013608e423f88510b2a278c2da883308420ea4237447f8ed2034c393813700ea04c407f823b0a7e11fc41983a908de24c421e8a5c88ff035406688070f9a1b6426d856f0ae2165c2cc86230bb2066424582f3135229e213bc70301aa033440387cd0db209dc428857d0b2a0ab42da8421098a1c0c16b81730a7220ca13bc70301aa033440387cd0db209dc23f84c594ee20f223fc70308fe20cc262853988de0ea441e44fd82de1782262c421087e20a445d80dd01e203bc0e48a4905ad11fe38180d5019a201c3e686d902e6286416b82a7107a29cc0278413942a03ea13bc70301aa033429f86db1012201c3e686d90ad216042bf8829108a14cc080883302e609dc12882410be6178433385d9107a066453c848a84ef0b5c15385c0815b213440d822500be1c0c3c38a33015a04e44fd82ab02be174453a88e501ee03f411d88510fce038c0a181bf037a09dc41e882911ca23b4179841308ae20cc1d4843f08dd104e3f3853f070a0e6449a866b108a193c23a8367860a125a13bc6db101215fc4228935074a08e404d40ad909a206c112805f0e061e1c40387cd0db202b413b8595055a16d42d9842106ce09041148a19039220cc029846f07461f9a1b3c595055a16d44fc85b311ee28cc2fc86710c0a23bc4d38a4501c909de426881b0e06) (ReplayFast.packedGroup 6 0x1bdc08080eb1131075615581d505a9036e27686fa800f001c08682390f2a136c3ca8297102e27ac4de838f0b1e16942d388130d7a1fac04486270bc217fc1b282970f62163c276850111060ff41fb83e107c62044121827b03b60924142857704d2036c018802f091509ee13387ac8493076c141828504d2176402689550669090e35f87ed0afa16042bf881d101e289c40a423d84d20ebc2bd4225845208840e241fb8b1e0a6c43741d582760a020d1c2210cb905e623b8486818f090c53540078472163c08680c70346001c2d3829705320a6c3cf870d0e9e1e6c27684ff02f20f741d683bd05de1e3c09b813100ea03fc4c183e9084229543cc84250f4a067629785be82f31a9c3c885730cbe180c0bc819d00f6013c0ea80cd01aa17644f2827d0b02029c51d41d5809e0f0c07e848503a3029c0e5419d8ae61e44332862f0cbe1d3c353888304b60cd40ce80cd026e04c42ec806f01fe0614133819908f2281c0c882870d6206941538a0c833b1e7c3c8857314ea1e9413d851b0f3105e62b98179019a03542ec8267033211e40ea41798ae60efc1e189f70af215d41d7848503aa1762003c239018e163c2d0840d08020fe420480070a0213c411287910f161a9c33281d102f2013c124827d039607ec0ce85e304d2033414280c301f1074632f823d019a03542ec826703a20a140a2827e847b199415b813d027e04ec07c8283050201340e882690bc505e633286130be2197c2f28179047a0adc06680d5056a176215bc0fd01ee23944704225937a0e3c4f58276800f08e420483f90802103406385a10346163c26280070f221e2c35387a50afa0894323865f14c60ada357c4d111a5001e2c786a9034616844de838f13d625c400346a986f6234c405400793d60e3c4de840907f21004206858f148211fc4ee83b70afa0ab409882d501fe03bc00386ab13cd131611c8401081a031c0d1810d098a1e4c354879f0e1a1e64517874e8ba3197c23c85d8898b16840d189bd071e27ac2e8840907f2100420685a10b1e1d5c34f8751075217842fc84d309aa13b430584c5019a03542ec8105127d17462d089bd071e27ac2e8840907f210340d1858f12e21abc1b986b90ffe28bc38a46af93b21abc520c6970e1e220a357c13101fe001c3d586af145f04dc03489270b86170429b833e800f220c332803b007e001c51c86290392076c1668282944f14cc080497188120fe4200840d0b42163c19d833d09a6135427684c5019a035438f86c9026217842ec80ff127f099c14244c5935e24fc2f085f90c1613141e0857b04ce09a42ec8105009a00cc1418955859a03f22e8c40907f210043f989d109da20aa262c579075e25520d1c4c5121d031e11c858f021a16942d1829705320a6c20083f908121e443c586a70e9e1c343cc85d1018e1e7c28d87a50afa068a28dc6a90f26146c4b8838507461e3c029832105de1e6a4b8c46f1262097419f451b8a3611bc236838507460f6c3c7805311b60c7c06e830107a9146e21e88e31305031e2c785a5052e168c20483f90ba21004063410d8a3604343b686e70ef208e44b8877f137a1dd43b784f309da13fc3c18a271242169c49287890b1a172431c877d0cd205cc53c827a944f26f43ba876f0d4610041fc877d0b921e2450fc9e11433220c0af82b105a9278612082af05a525c628d810d0eda1b9c3bc823905420a7c2ce85a10e161d343bf84f309da13fc3c18773026e01a4037805b026e01bc03a82ff026203fc034877901aa03343bf84e50eda1dd43b786a30eee1a944c68185033211e45098a231256122c084885505de255c48f82190a6225c43c485cf0afa0e8c4f08561031a13240e2878104a20b2424b85b50602283c217832d07ae1dea507c65f0c9e220c21a830492e31ddc35285c9124e1df42e3817312e126363ba876f0d461ddc35285e3001a199413583dd075a25d41de83e9090210842bd857d0f1214bc49385c68ee71d343ba876f0d4628cc1df83c313ee15e42ba83ad075e121433286290bc60614511813702620424034891f043211fc0ee815f032203f407b81bd028e0b5a28dc10d0ef208e428d87830ee6060c2d58789080217243be4773821a08e43bc876d0dce1dd43b786a305420a7c385877f0b761dcc2b785710b3e162c2c68487077e00c41798a0e8ee71b9c28d87830eda168c20083f908121df42e485398f121dd43b786a30b761dcc06680d5077614e23b9c5bb0afa1d343ba876f0d4628cc4fb898d0ee6287c33286390bc602f45118a270bea0abc2d985170a4a2862513c15f1361288e443806f026d287e3a687750d46133c23b8a13143e13742d885b3044627ec0ec86210be9287e28b852114331e042648a1094271ddc09b813100de01d4443811112e928460d9849c8a371db437387750ede1a8c129854d0a3628264de85a50b560b64169858b0b1a10240af822b1105146e373876d04a6154c3ba876f0d46146c2b8859f0b1616341de83bf00620d6406686650cbe178c32885bb04fa014c17b451b8a7e174c2d1862307f21b9c3b6844b0eea1dbc35180df8efe094c2a683350b76037c06683bb0bc622f433240df8b76094c19a854d0aa628cc4c680df072e03dc334866f02be18e428d85e4931b0bbc46d88e5078204f44f9410d847204344c686f493ef0bd40d088ec931b)))) (q (q (ReplayFast.packedGroup 6 0xde45074a29897228a2178c2dd05e10e1e1bc838691bf0dec46f46af86ea1aba211c3790845176e01e85da928b0de44a247bf8c961efa4c4c379131127ce01e89f293b31ffc4ec49178e2a29023e7c69b0f9d23d614d8916911f16341f044ab895623d201ac035111d27d62c989f48bfb01042fe4a238992288a4bcc75912f125d63bb897492df20144b7431180920c42187c049061d2a1609b813100de043c3464a7b901a004c53d4a83832606da540c4af04a6071253fc1e3051929f60f5829094f7203400e801b0d190c36024830c94f303a41ea4a77821e04d2481c4ab08ea240a178c2ed05e2217a53ac2bf0b8129ce27d818281db032407645258b060abc29285b294df13cc0c14a6b923a171a533c0d3081a0efa531c29f112d29861c183810b7d294e23a84a7092900d61a1837d06fe00d41954a4f8bf2182c44181050b2e0a02076c15301d9292621e85c2806b00d417f4973881a23ea38bc71712e5232e0a688ca846b08c411a819492bb14344ae4a45920e168a517c58b09da16924a5c3c10aea121a2bbc5770911174623b85d087fb0ff44a54a278442087424a4a238a5a258a50fc52d09392836506878494271e143bf84bd0e592836261872c86df04c4096836f00f1196e49a81590cb5282621f85c90b7d056629985bf02b21702278c58b09e21692503c5df0cf210ea4f3c16101f527760b989d1880211524e0c4ed0332217a4c6c77f12f713cc2a64971819a03542eb496787f2220a4aac3f7129716342d3493f8b4e16941b283f70cbd10ae128817505b1108e21584231105244644c8486921307244de82d905a6089c0af88ce85f30be419048f7855e0ac444148e189d223823e3c2450f8e220c470c58b0b49237e28f8519110521a60b4886891a7129c4b348998ade168a440c2e9090d21d614f82d290e7151435785910b651ede2f985ed00c11afe2c886be8f5b0eac1e34773855e091416b46bf8b26220a357c39512f51aa60df80fc8d4b13dc2a6469582c60b5211bc235046e1702092c22f024918be0a286850e210516087828e824b064c0f940d1824604940a280630bde17d2026c04d01a203f209dc4ef027518a60f881948bb7038c07085da8c27097c1d088728b37172415f894a8b0b168c2c5858d0cc90ca6279832905de15bc243453989e6243228dc5011349136e17784bf098b121c2ba83bc87c7034c0b388e487c30fe42d3433f88022442194c4f312b109a620083ab0b0a10a448483c901de1152124c46f065211b200cc2970b49001e00384bd00321dfa121c40d124104f62f2850509e20fe43324019800e12f44098007097a1bec11c8007097a00642c78249027a169c25e84c31072006420083f9081209a4272858f098e1294121833f0f1e1e943cc83a314aa15f443a855e867f163c4de838f13d61aa419f89c109e2277219fc3a90d5e1daa121c4e50966131c25e8242856f1fcc4e842b58fba0c2c40f413d8472001c25e84c3027909fe20085a684d312f400c885c849312f426384b3098600642c781f70b4e169420083f90812139441c879b027a1fdc3de82430c8e1abc41f4243894a1f7c41b87d3074614cc2af413d91021e6a06fc173080211641de83590731006614b879a800f08e409e858d0b1615c4003876d01be1b9c3bc87750ede1a8c121859b124a0efc1b18031019a19942f180190e9a091c47b82d88033001c351877904721b9c09e85710486166c1df80df124a00c43ba876f0b1a162c1b18665019a178c0c280d30e1604c409b85d50cce16243c4876d137a01a4511877f021213cc48f878304320064441877d02be29e2121c007047204f42c487890b1a162c37380df0ef21db44de87750ede1a8c2d5840d080210243be85d50bda076c3c180190e9a091c16c82d3015a057c03088830446081a0edc2531412153209ec0070472037c2d2813d0e9a14043bf413d800e08e43bc86e701be169c200877d081a10241fc85a50eda1dd43b786a3027a07543c480190f0623343bf41d5937a287a09ec4ed0efd04ee23b89a481bf001c37387790eea1dbc351823901be15c42cf858b0b1a16741df83bd019a03543bf810d8b76218206fc00701be1e0c11c876d053e1d34150870b0dce1de43bb86a5021a04f43be877f03aa13b427f84e50b421dcc06680d5026e04c403a806901fe04ec5098a230212247c4ab8a5a83ab001c11c86e70ef21c2c3a6877f0eda168c1fc84090a720066003870b021a1ddc3528019142604dc2978069124e170200cc7770d4a006443189270b85006600c87770d4a10fc220833f01da0b140d88270827b1db414f874d05421c2c37387770d4a05cc20084590b460e141ae84e50efe13b43b980cd01aa04dc098807500d203fc09d8a131446042448f89570a62158a09dc1851319037e00382390eda1b9c3bc87750ede1a8c12980db0aa6037c2b8859f0b1616341df83bd019a03541ac86650efe16ec2f140df800e1b9c3bc876d0eea1dbc35182390c46168c20083f901bd036e279877e800f08e4086800701b5040609e814908a9036e37a86e9052e163c2d3840907f210042d287b70dfe036c1c786f10dd6199431481010556075446f82d504ce076c09d828282031bc437586390cea1be41c786931106027412882d905a6028415382ad03921c1421c81a50de61a5413880dd14ae) (q (ReplayFast.packedGroup 6 0x24627c85aa806b01bc09a400d801a025c40480350a7e0d2c04c8091069a0d0c3c9826307060a8414b829f0e2e25d43ac83350521003600680bd0ff21fb401a88051012130c3d586b706e613cc2dd8aa30b46178c2b7858505e6121a006c3831012201401a8249017a130c3d586b706e6167c2d087f90b761fb41fc8409154600342ec865f0f2605e423b8297076a09ac2bd4383901200d41c184f30ff10e0e4048035012e0d2c1a683430b4a163c4ba828f054e1e4c1c0c25305a50dfe27c840f0b550df611381c484930dfc1c08581089d025e3fc809710121ddc2c78035119a0a5c3c940978de60924146803510120d2c1a683430f26076c38b8145012d076e15089be812f1e4c01a8253012214fc04c8263039a201440484c30f561adc1b9834b012e046c08f83350eb213ec14f84f1040e154c2d585a5139e076c1af858d08210cd601a853f0d76025c048834d06861b4c0378511042d092601a853f0132024415382890f26098c01a8253101214fc1a683430a2221d4108875883ab16ec0d740c188f2064201ac38306fa00d440081d50abe158406087f50de6202411d834b069a0e041a183830f26173c52f89ce818300d4400837d070607542b087391012157c2e4880d0b121e4c40284690de608ec3d586b706e6030449082d913c2060c4de836513de17d43f683f9155e18e2060c1d50de6202440287ed07060df401a88010abe1e4c23485610e721724406858904761eac35b837f06e60e0406087f1155a1ff4292824901ba0f341eb87d700a6236c07d89ef02de1f8413e89710be903063c9829708d21ce42e4880d0b1208ec1bf83830756132c3eb87f90182126c3fe40c186fe0df4259833508ea15ec2fd81c5039206640258515065e030443345fb8352145406080c5130a03e42d081bb118914563d586b70bba17ea265c053098e07240d285150ffa0c0c18e82ef0ff107560ea8808889f29e43f841d5889e1fd43c9834b069a0d0c0ea829f052e0a843ac89750e2e1bcc39c84a5006a200435d8099012e02441378aab0cda0a3434286d300de085c11d84cb034a29840db44cb86fe0e041c184a304e2132c4dd80ec8cdb09b41448195042a01bc3364aab8d76025c048828f05220a9c369806f025a085c0ad823b05ad09be087814504de032a0eac1d50e7111a62be8ab50b9220320eac4690b4a169c3f683f90fea2aac40684690b4e0d943d586b706e61fe427681d50de52abe27687f8955700d4400837d07020e0c2e485630b8a08ec15382d2889f1e4c1c08383089e203455585c7054e0b540b986f295570d2c1a6838106860e0c52fc29712d225d244dc40108a30bbc492444f88961e4c01a880106fa0e0c2d685cf0ac6201425287f904761ce452f844f0fda1bcc1348a910fe20374124444f847616243d586b7089e0b5c1578aab0fda13fc276898913a1113e2c4857d0f561adc1b982cb02e6246c44d85b3084a113c228894909fe13b44c4865f0a4a0894114864f0bd20c240d0848503920c6402a4a5f8f561adc1b982d913c205d40b18a5e94c3072426480530fad09261bf838107a900d601a87390ff21e4c1248759033e2ac2124c8050e721e4c3fc8801006a1574272834b14862acc0cc81a114c21ff455782491019298625287ab0d6e0dcc26487d714c220342c485a30fda0bbc20483f902f2252c32f85d9019a1bca55ac57d14c22032559c4a5118a1ff426487d711e21fb2558c8050ff21294272837f0706091c46287fd038a069425148f185de123201ac8050e721394400834b11e2290c01a880d155f11a455587f50b92298201ac80106961ce440288f114861e4c3fc84bd09ca1eac1bf837306fa16242dd85a3155e11d44628525090e06841748aab0fea1fb425583bb0fae00d41eb832f0fe2012c37980f91466176a557caad0ff923c63c987f9097a13943ac819f048e23143fe88f10a2911a61a5834d07020d0c1c1858f0b1211a44ba4a99849a220a234c9691019092639c8589094a1fe423a848f0f560dcc1be8381100a132c3f68525118a121c2dd85a3155606841f983bb0fea092423483d702b61fc43798a3315312ab61c1837f09352aae4ac87ec86df2a9c00b80110136042c1b74aa9853e10042d5487b8e8a257c42347438e961d0c43d8744954f1a140f3826d03292a9607981c8954712e40d082f5153506ce0f381b29543037407b49cd939a26b2308c5d50c2106ce0d98194864720ec42384f310990c46191849d06212a7e39f8253105d2a762c4889a894f129c54e8837095e20e254ec4ad09722102253c7410e8a129c3a14a9b89e6123254cc5db01ed106e42788310b92211a1a4c349083527de06a89f6930b03344c24a9783c2083a141c0e51521073e0e78282952b07c41484a9388020f0a548c171151f013c07d4a8d81121a22545c113051d2a260328136950f17e430280e4880b13fc20285aa94bf162451781830b4e13fc1fb88828c1f014c07d41778c1e05da455c4bf115508de11b82709487143c2868a5c8a5b07ac286852d09c5290608983f090e70dd44394a31807e28c2507ca03148127ce16f8a0e865312dc19442e185c227ca24fc0470092127a28ac37f0706127a289c4011241099628983490a290986130808f04c91f1e12b87c693e3280c4f84a319462297a338c3790ce129061bc8a42941f) (ReplayFast.packedGroup 6 0x180c337838708ae10a441e84bd08ee122c1dd83b511de15ec06280e4870f0ffc1c388e507311fc6152863d0bf21ede04e83428ee7268c21586be8c4f0abc15886f10dd61a4c38187010dc61624200851312b20b2c164845906ba1bec27984bd101a13b40e580a50cb104162e78773020a0c54216c749048e267218ac29f10c904160b98a39084a041420188e9062a2132212c7490e621cdc2c484010b6a109431341058f6e21944ce823b04a20904439817314722afc3f885b30a2e041414b886d0f0504160b98a39157e1fc42da842d0bf218f43e6884d062a0a941ff810490e709cc4ce824104a208ec432817314722afc3f885b30b6a145c21685f90c7a0a94439886d0f8921ce20085b50b662674120825102e628e44ac84d113120d7422c486d880225642728aab0ac51fc62c487cd109a0c541ff89a28f6f05cc51c899f0e921cc439b858912b216d427c842513911dce37886eb0d261c0c38086e30b121004289895914be16cc560880911be134437d84bd101a13fc11286588c4f202456445b78b6a16dc2b885910b26135c07a85459416241a26bc1c3039608a426184b312f911360e5822501ea19c21c5c2ad05a9008e01187b686370c6c19084b106110e26062857a870f0edc50b85e50cde17d41fa83ff089a0e641c385b1098e03ec0e3892f110625c426b818d0af507761588173130a285c22a84590852077406980f701fa039405289b883bb05cc22a842908b2261415882ad03ba029405580fb05b2039415286330c0107760b984550852116450b89850ae60abc15882ad135a17e404485f50c0618f431380e5054a23bc07d82d912e20e2442d8387037a0cdc1ac81dd077a15e42ba8190871305cc2888772870f1794337885b00a60e6218ac173147a2afc2b98459062a0e244e4431582e628f455f8573070e202422c8ac101a6222c4b080fd062a25fa1c3c17308aa10a422c88090ae62b0451e82d7157e0b543f885b30a8a21cc11088b70bea193c30186330716014c1c3886d05490e2e55f85f50ae625fc19b835907160c1456947f18ae615c43f889a29477180c51d49a38b2a16442c982a50c7e19924bfc3990cd2199c31c85f30b22268a455c247115504162d98173142e10b42fc860b0bc2180c2fa8429147a262455184d7047a04144bf826701ca25c407b49e393c60a92569c4b307860ef44b88575120921b626b823d14751dce15881730ee6115422c898511f210a41ca89ad0c06039407d80f7004a21b24e4c2d704ae272232cc5e5131219bc32c48df89f2237a54cc4f115312b461b284d1056f0fe415b4acf84861c72566c34304be21aa004c9f100120394214888d04c60bda1d0c3a10ac124be16f800b125e039242dc85b04b12ade1ff838908b127263b982d7156e10b44e44acb90120b841df4ac990e616ca49bc937026e01bc3764a5f8b26109452f85b4958f16ec23c859d0af507960f2809a958b0bec01b4ac3853e144a406c4bb10192026216880890e70b5c22c822110e52b060ba82d70156116255fc37b06f216da0b6c16d157b0a8416a438b8d5e149c32e868b0716179255dc40711d11d363b482970e992ae61ae860c956f237c35f85b2956b043c53e801a95670eec2e8848a90e702ac04488730c5a0962013c02700a92ac64bb88488c1b18342854aaf821604c2124c249060d21d62c4862311bd1fc61ac83bc8bff091c43a40d985e624b41b2848c805f0ef432f802f075e17fc06c43ed80de04dc096803707da1fc23aac76105de1d52556c2bb0135090e1508242927311d4256851a916722cc5308939055a1dea555c38508b128f62128a3c94c310a45304aa38b661494290898894c3144c2008a60953b0d3410b4a83845e2a0a53cc2d305aa09440bb4a619236297e1658454948f269c0db49bb801e1a1a49bc015021e24dc04d49b98c0626b24d3c27103260a320dbc271051a08bc0db49158542245249cc58912362a7449c880f052e09fa4c8c45504c60fd431c495788ee134424449359452233a497c4290f59249e1bb8990923300f4020841f0d8123a61508920919706642ec48b78bc226b412082d6916720a44d3878690cf01bc3564857834a08ec0e2480d85de250c474480982c61152402c8051162026a402c1b5057609c2400c9b9109d1ff608780ca8ff301ac09b47e1802600743f043a5874a24d23fac4430b8d1fc61b484188fdb1d9c287850d12dd1f8600d86ec8faf004c00d801d0d1d1eee20a8a5c8f57159c13f479380261bb23bbc4f30e3d1d662b588528e7313440d146f38de615fc2c088228de7209c2c388428983130441c84bb0fc51aee15f82708983130425a87de829f04c409a814f015e060235bc01300360074350466d8036004c00e87328cb7131c25e87de8cb30e6422945fb8a6628222f1c3a30a29167e1eb892e8b0b172442445158a6613242af451184a60b62265c0dd01f5126e264891888d3007433d444586b6170c2e08445089f14dc04d436f854e170a006c00d06dd104600688ca881f003432d4383801a291a009c00d0025006e006801a86e700343dd401d801a0072116c00d04590d6e0068926869b00344ab434b801a22da0a8c00d02a10d0e00688b28137003404d4335801a215a189c09d1359098e22a835b08ad09262f1865881330c4c249400d801a1ce204bc303078d))) (q (ReplayFast.packedGroup 6 0x3c19a44298986094c214432584a616243e486d510760c8c3138311897216240ed872510061b543e486d7055a29bc3c2829f0ece188c2d183f90f6e144a0bbc6e3036e1c042c48623056e094c4af89e90b5a1734017844b094e16cc2da82d70a2e147c210815b13de0e4427986c9106e05dc45f81c9034a128c24e84cd064a0c2c1888470872325242a983f30721129e12986fb0853270c157825309e6252430985bb0aa60fe4332861f035e072401d80a50a250ed64de8967124106de43981b7091e129c017844b0e921b643e68807107a2124129851d13ee234c4e185510a9a06ac0d4835d076a164c32f863914ca176402389b108510ed61ae899313960ac4214848514ca0eb41ef83bc836f123c253802f0b121d0c3a286d10ffe1f144238839076a1d9412187230a4a21b414b8783154e06dc15385b30b6a148426b823b04a212ac272826f0c62085a255c5890cde11d44628949095606e41fc89f3092d135e33787ff0da20b5c0af816f13b20fe41d689f90b460ef407a848509ad06de4568aa7129a2a2c0db8145008a007c1a5887d866a0e1a337c4090cdd21d60db80ed051d21b62c485a5124226f451784ff07f228623a1c589091e129c017844b0a3a21d414b87430e821b243fb877f04a6264c15382af05620b2c52386230aa2037421280fa8e87162424785ad09e621f4436874290fb13cc43e48758b1229bc3a085a50702248428884e909f20abc15883f902de09da439c7030dfe123c253851d0dc6094c4bd86fa90db0b244c944b785de12dc4a58487019a03542e8404782be011a406c48b09aa286a234c01b002611a2402c05311551f3e17e817b001e0d3446e45f7937a27842fa85f7031206340e347cb92c61f9a27ec15f09f91a9613e8a708c7704c409b810f0c6301bc00f46278b660b5c0af816f10ea0fe42d1461385ba0b8c243460f807603d44b084248c03043c1e081308a27094c4e188f689d7014c0e444af95162972214c4af04a62a040e581ab084b013c02988fc87cf01a40a843c1882a105c55a414193c20b540a08a78876b129c41c84750a350e1e0098109882e04da073c0e70212032a18ac24f0d490c4e14f8a72856f0a8443740978756025a0fec475095a26920a7c4fb0e4503161f383af020d00be004802f0e7d011e0b785f4805f00bc00480470bfe20ca023c0090ebe20cc00486f9005e162456785b3008e1df414b892113d627844de8ad10b49011e28b85ad0b9e011c1f980c51291011e55380470e6601bc01a81370216044c0ad818105ae02dc54f82170c26143433640c590561b1c27284f3159a20ba023c10f029e032a017c0090df2011c00482a7055a1df401782b1055e03141218832818b20c437c87b90d8a1b1c3f9871d154e1f4c415834b13ee06640a283430e6602742fa87cb12e20ebc4c283c107e60ba409b80b3006d00be004802f1061011e41982b1055e22943af8921137a13c420482b6805f002441986f90b120ac415787b90d8a1fcc3e9882b005e28cc47682f3008e0fe4441847709da1222023c8fb130a169c10282cb01ed00be00488330df220ac3e989f70f721b143f980cd005e10241fc8ab2805f002441986f90fa620ac49580cd0b120ab436287f30b4e25241de82c9090207140e5857b009e063431889ac801300bc3a480c50012011c017817314721f3440382d5133a077412081fd037e094407e80d3019a20f40cc89710bb217d431d89e2808f00bc3814009805e0ab43c3802f0e920314017870302e628e436d87cd100e077400480d3019a1c9c41e819f03321da42ec8313068500260b981dd05620abc15688e511de261c07e89ad0bea06fc32886030c660b64004819f03320a942018aca805f00bc0b98a39008e0c542128173147210042c481730b6a25242d9899d158215cc22c84d104820d744c44047855a144c14f82a1008e1cb4153840106bf1c1c3958949028a2a9c27287a90d0e0a0e0078acc808f16b4062802f0a260a8415882af055a05cc51c80470eea1dbc459877f078a06641af8971019a180414185f4808f0ac415782a702e628e42008589051e03fc4a4835f13ea03344f48a610ae611641c3835d076a027454880dd01ca09c45238601008e20144b881990e3d0d7e15882af08021624530898711de26144f48204805f100406286eb0de224844a4824314be1bec24284ed09fe00bc1e140c58b5a0312134c69b0f9e099c5274205807a2a1a0eec0d51455041607483d0818b041431380c503ba2b0c3a441dd9586091c0b98a39055e0ac415387cd100e21340ee860f109a0ab43c388070f9a0abc15885e5040a266441e84bd027508161238173054e261422c845508520ed41ae835f040a073414641dd947a130c4ca8ab7039613ac0278882818b05cc51c82af056203143a487310e6e162420089590e8229844c28a3d08b2203427f84ed014a28ec32f40c5818a100c55d817314720772062c173147209a4062480d8802162451e866f0fe3220c3b9c4ed0b4519be27f85a284d310042c48173055e0ac4153851312b20b244f48269130a15cc51e845906ba0e1c1da860f809e2a444d981c2876b0abc15889ad0bca180c33780e50c1e0e621c3c4e90d5d03160b98a39055e0ac415687cd100e1b6c42687690e4e07743c383ff07ea1dcc3f8842b05b214444d688830bca) (q (ReplayFast.packedGroup 6 0xa841e386e485e31bd4004857d02920ab437382a705e21b941d983c78dc218c455380750f6e29dc18dc2fb0dd90bc644b870280a31bec028870305420a7c37a82ad054e00242be814901531b9c37286e10c6201d43db850f0f9e04da028c6f501520f14004857d12320abc37586f10e061bbc2c48921145e12ec33783f911ee18e4371825100a2186417886a48153002434986eb0de21c0c377858905de169444784ff09da18e447b86e30ca6094402882d901520c6a1d9c2430e050c76204864680132064426883b063a20c401780090f0a0a5c3d540098012076c4238583108613242d688010616162436b874315761d9c39284a1159a09b428783b2863b206418e883a860b0c14482431d909a1d1c0ed884700120c7412185ff078e1d9c39283a30dae0d2c553834302fa097c05d860100b21b3a1e3c785052e1c042c488030daa1f244de89e113d617942d383f9081228bc332431d8b120a9c1568785063a21bc44b81b68763059c55e438b830624841b283df0e710c86432883085db285407c4009909a20ec17688310fca206400484010eb10bb63a3881907621e14156883b109a1c043f28053097e0a5c225858910061b543e483e30e4a223c1e38321078a0e2c0ad815f02de0bb42b68281124203fc1f9813085db162448d85b3086e19dc33c864f0bf20c2429182ed0bbd0e2e14b82d486431c043f2884d052e12fc1778053055a16b440083db1236248421083f30716056c235838506410e2e14b838a878f223c2c485a50a4a13fc2768639008e0b521d9c94d151625ba1d8c747107621341d987e5103217fc3b386d703b6090c1d8884710e61c921d9c2a70fca1d1c41d884d10320ec638083e314c606da18ec29f054206de3b381b70e490bb6176831c85e30c0c23a84bf0a82124c0d485af0a420f1c1d883b305e20c7243ec5f30cce0e6a439c2bd05760d3404d833500d2254c096486d8bee15ea429c4d108f6124a3feca8b095e290c46e47e189fe23da3e1c48506391ede1ce850f14d11d0e14f88948da30af455646a984a205aa32cc2af139918ee20b80128c63253454587e08c471c3c4a2871a8083010401f84968c3f187c34545fd882a25ba2b4c4ff090d15160a180c304090c3e1eb830e8627107c07d8053009e1512175c33505d50c4606984cd02ca07140cc85da83b714fc0a4857d0e8e14fc0a4857d109a094c0ed8785055a0a5c16941db8a7e05242be85fd109a076c39286d70b5a20042b5856906220c4c3b38aa710760c8c25c861b0d9e01bc45683430c461f9402c8627910200da311c1db0e4a1b5c4cf885310620fcc19a81368c3703a43fe43118bfa14fc0a4857d109a20ec19183108bfb17f42be870087d30eb41f445fd8a7e0522134c73704d108fe11f85fc83672a9c0d9442586ea109201dc4bb11e1008e01d802284d31cc413446158c2a19622fec29f1531068e2c481a28bd7285c4c84425807610922f1c0e313cd174602089f2813f0dd455c4023813e008a171c2e30ba1161e5538a84812f161c04b45458082249a2a0c5871205147e2e485e28a3b253438b4513807600fc34d825309eb130c0e444d78a9a15441ae8396808b0114075809a82d705ac16c44cd82ce034c07b44b7842223740f181eb06aa0cd2255c66f0b46121c1fc83bb0c7227ec500444d8b1216cc017844b089a0b4c11087c2889b24841fc84090b12246c2d982d305aa10d41108a99014e216a0eac9fb13f211fa0dbcaa70dae2a2c146814503c607ac367833512de01bc08441b3955e24da0d1c5910b2605de2b88544829306dc0a4884903461d2436c87cd100e21340d9883d0986094c16b816f02be059c169802f089605dc2d985b50a3e19c42268047033225c20d9c84d100e1f3436c81b3107a0ac4157825309860a9c1658413009e17d431989ad0c36077415689c309560a940cf84f703aa0712255c9ad05620a9c06980f701ba09c40d281c503321764170898506c20fec47b41b3855a1e1c15882af054e21342618253100e1b64017844b137e26f416c89ad02b6186c2538769107a13dc0d944a78e4e25342578391882e238a0d9c5bb0aa606bc30781c883470524381417782ee13d427b89a282ef15bc4d28553090e0d644d14149836e05243a286ff108e090c39187c50ffe1b442c4802f12be20e4531866f0eca06cc2d985b507220a5c3c181770852056c16b824104a2068c276865d0a4e10cc54641a38cde168c1fc81a308ee05e424483bb0d5105de553817688532a9c31d43918b1219bc517892113c20fe432e41b3854e0ab43c18aa7151625340a288ad003e003c037887c828305042da417787e6105420b83c10b46007c272806f11aa004a0a4c177036616243a386230626090c39b87310d361d043d484b5119a252414b83f90e5a12dc1c885b30b6a146428f86650c7217ac02382d704ae17944fd814901aa015e02b80fa87231c1c3958aa70e6e1cc434d82a70592270c47b809d028a26ec1a141b382ee06dc0d9432584fa25c20d9c5890b5a1734017832513d206cc2c4862304a6130c4f4802f12ee16cc2da82d302b6057c0b785190a3e10841c884f30b42150436487bd04ee13f44a283ad13f219442fe83bd01ea0c7c12a41b38b12188c18981db054e0ab421488370e3e1d843bf81b3129a2a2c3eb841700ea051445681370d1e) (ReplayFast.packedGroup 6 0x1da436d883d001215f401784bd033e041420b806b02a204c2082c769048e1b6c004857d005e01e40be828f02620a9c1f98415147e297447d8a9506a2186c414404980860a7c39580090afa00bc024800f00b601de096817d02a1016e0078065051e22c45564049801215f414f8761097a27dc2c4866f0ea21a7c4f4802f00ee04d409683f3082e118c0be8461130a0bfc02d835f0eaa0544024832c80ef0a7c147826f11620aec13686810c52005c19a809b026201ac20a8978808700242be814900861c9c03b87070a1a143c38b8105022e046408a800f069a083410781e30512026c04e80090afa1c7c25e89f709ca25241fc85890cde1a5c387871502a616cc0bc82e905de00dc02c871282f31504066894a82a7002425e84e505920b2c47b841302f2012c17487b2822b2a9c34841058a1a143c38b800909ca25241f9857d051e0a9c48d842107e101de02180770e0d01ce007806700e6026c08b871680ef00242be80430e4e162438f866f0d2e1c3c38a8149005e12f44fb810502a6082c00a80bd022a04641af834d05de1c4c10b8015069a01dc036809b03c6084203bc3a30e4e162434b80090afa01dc38b841d06e6027405784cf0a5a0a9c390891b0a4a108431183d708d5054e08280090e3e12f4007820d042a085c0f5828904760d340a981170e2e09c40d281c90096014c01b82fb0e250836007806700e622b404d8155022e1472105c691002e22741a6815302aa269a082c0090afa1c7c25e89f70b1219bc34b870f0e2a00bc148839d05d6082c05e820d06be0ba41b883f30b4613b4242848106aa246c2d984210a2e08941e38a3f047609442b1862308be04121aac0090afa162433784bd13ee0d7c1648355039607141dc804f0af626b40c685d886bf02a4171848b1382121a106c29105d6082c036820c86ab002451984bd13ee0ac415782cb01ee04cc102420d802a0832175c00f00e60baa148ca7d001215f438f84bd13ee162433786970e1e1c540ed871707ba0a3c153891b0b661084148820b017a0b8c2a083f105de0fcc2d184ed090a197c11285d9078e19740d48a3f092e09442e84291801e0a44175c217115e0d32148c00f00ce0836368828e841722843484043801215f40a4802f00861434287820d0db6297420a811304150836287850d09ca00242be802f12920fcc10681130216043c0098355069a0d2c175820e841b13944a483f3026a0834148404383ee00242be8149005e010c1f98415082e0f0422683cf07be04ac10a828906bd0f7e004857d005e0f7c004857d005e0f045538686889b2a9c52e871103d601bc10a43cf801215f41f989850ae600bc1e08417154e16244a489e9089a04ac08584a105fe192c173868f097a27dc33784ed08ce246c2d984210a2e150424282ef044a19ec1e383a3147e08ec12882cf0ac6251422f86a1065a0f3c02584ca88cf00242be802f082e1054153894d06aa2a72226c0090afa00bc22683df80de0f7c250444d801215f42c489e907e625244c28573005e0f0420b8aa705fe192c173868f097a27dc33784ed089a246c2d985170a82121417782250cf60f1c1d18a3f0476158c232845f025a26d4196444d801215f434784bd13ee0b9c1f98985005e0a9c15882af05920b2c209804b00a6013c33d87bf07460cbc0cc84c9038a06a434c4043954e00242be8149089a010c233810b021e12843434467954e00242be802f006a1a1c1f3c01514ee0f9c300444d954e1b6c105810b021e1284388420b826a0f9c0984043801215f40178043054e2a2c105810b0942253c545820b021e042c290420b851604d4098820b096d04ce25e8a0311f6176c2d085ba80871624004857d005e246c2d984210a2e010c4d7844d08ce290409982fd94ee01d455a4133806a2a9c34c852d05fa00d41a5813302fa05ec369834d0425119e004857d0b1216cc28b8aa7005e044c085810f09421a64296852305fb0d5424f87b709920bf2021c0090afa246c2108a4101aa0334004857d0b1216cc28b89e9154e00bc0218135006a04c403a806902b62ad417f805b14720b5c173868f05b608ec25e866f0a820bbc33d83a3065a119c2b14043954e042c08784a10c9600242be8589021e2a9c08584a10d1e19bc25e82db05ce035406685b3123627a401785230086150417482ef077619ec4a483a3065a13b424283d7044a1a844a2804f04a2072a2a0c0a9117a0b8c32f88cb0915148e087810b094214861a682eb0696084a175c1e305d61b4a250c00f00de2a72226c0090afa16242d9891b0a4a14841e343df82f604b21e3c0090afa16244f4802f089628cc4fd85f903aa19e420488fb14090ece3a6829f114d0bc6355863880a3014437a41b3882e1f5a0a0c56f0d7e0bcc281848681530fe430b405187661c0c37886eb0d260144178844b01521b9c14b8589001215f40ed8141089902a61d986e10e061624004857d02920144178844b078e0a7c3728aa701520aec15e831b069a0cd404d81b300d20fcc096893d10b10c6e00a800f0dd902a637086e5154e09cc3188075082e1edc53b831b01510f1e1d987030b121bc434980090afa0504371405185e2014437a82a7055a1b9c38183f304862484370829f082e18c437242f1801215f401786f480a31bec02882ad054e00242be86f50dce1c0c0a482f1053e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0ad8063001a248420483f907e6060c2c482cd03b6000c06680d501ea0edc03b8029007e072425e86c880530b3415784fd008e18dc01440778e0e1cac545894d026e01d44ea4029801215f403b8509067a134c2ec857b031a06240e14003801215f4017827300920a9c02d815b00c60034490840907f2060c2c480a9055e0ac422589af08fe17e40448a2f09a6134433c85b1140a0eac446857b0e820abc4d784fd0ca2000c46d80f900520bda001c2af09fa1944158800901e603842fb826b098e000c17b4063894e1da202dc0090afa00341398049054e02a40a482d90476016c2c489e900c502a604e89bd00e31a7438383430e55018e00680090afa00bc0a4827300920a9c16c823b00c6016c0c184e512420edc1dd840907f2162406a80cd14720abc158844b03b6216c2fc85f30cf219fc03880fb037e06f40e080790a12134c26885b1092a0c4c21b407985c6122a038c27301e201dc038876080ef0ac4004857d097a0b8c43640718e3e1b2c5664063801200342be82d904760a9c13980490292016c031858913d1018e004800d124210242be818305b203f40518a0314720abc158802f0896076c0d1885b135a077447281bf037a19441f0847f145e134c26a89f105ee16e40c8405b8e4e1da44a687fc8093090c3a4800d02ce034c16a82b11472090c40382af05b203f405185f90c16016c266890103ba012202dc40b06c2031409140498be617b42fc860b01a2018c1fd81210186041a021cabf140615f40d186710b69003600682a10e92010c16482af054e00242be83e30fce20f425e816703ba0a543c38807099a03740698a03005e09c452381a5062220a41eb83d28087002400682a1107a12f440380d31406059c07e829d03b60b5c0df824111da0bcc021856f0b22164c3068488808700242be84bd11da0bcc51985b30b6a255c0ea4021854e0a3a006c00d00421c2c14b87268043010c07f800d00421e1c2ca82ad0db620f41d980090afa05240178749097a0124003815b02f6049c19a82d7069a085c10784e5039a08bc118828704e215dc06e81bf01f501260048021107a1d2425e804301fe00343c385950afa0ab42da86db07660524017844b082a105c0958a43023a297410a8217099e073411d834d050e0b5c0aa857904e2283c0d280f50391010e004857d001a00843c38595055a16cc28b86db0766052401787490086012402d80068093105420b8a430c0e0072021c0090afa008400687870b2a0ab42da84210b66145c1d98149005e1b6c021817b066a0d34024841508ca118c5218562809300d409a83f10e2201d452186610035010e36d8239025a105420b806f00d2290c52e871109c6039c0f2402180860a5c00683b3001215f40a4802f0e5a008400b8049000e05ec09380708043003414b872d008600242be85890efe19bc3b78a130d4627a41d98149005e0124003815b02fa05ec093891f012a097410b820f0a1a143c117823112ea0084088834e809300242be800d052e284c3bf89f700861624337876f0d4627a41d98149005e0fcc3b8812b130a168c267850d06be120410b848506aa08ec48d85b3147e08941e340438012003414b8a130efe15f42c489e9076605240178049008501c619a834d152d01263968017009204c402dc33503c206c40ca404993ee19bc3b786a307e61dc44c285a303d225741af848510ae0652021c00d052e00242be85890efe19bc3b78a130d4627a41d98149005e1cb44fb8043110e02f41af80150e5a15f42c4866f0ede1a8c4f480e701960374074877b14ae10bc21a804902b60cd407b80fb04320eec02787f080930d34003812d0ee201a42868a5b0135010e007806f006a04b43b883350a1a14c4330400d80860034393829f0e11003602180090afa0524024800d100e1f3436c883d0ed21d24004857d005e112c25e8247033e072c027805b147e0b5c0d1815f0b6e16cc112867080b70024123857d097a067c0e5804f038a04ec4fb82b1055e0b2c0a0805b08f216ec0c685030af60eb4441405b85620abc2fa89ad001215f44b886590bb203dc23a83af0711003614f80090afa043c089802f001a016c4bc8417026e01c4340800f066a0aec0ad80090afa162414f87610cde1d4434f89e90e5612f414681250043008413880dd01ee03ec066804b13ae0d7a038c0090afa00bc00b80770669016e006829f0b12043c08580090afa00bc02d868100e20a9c14485b30a2e01e409b83f30b4613942714079801215f4085800d053e043c017805b0d0201c400782bb066901c6010800f099e0a7c2c480090afa00bc14681ef066a026c09b809d074e0fcc4c285a300e21cac004857d0b1216cc48d809d00421d8433787510d3e27a425e835f0eaa121402c82250176075411d8a3e80e300242c4857d07e6168c4c2829f0ec219bc3a8869f13d226b447b85d9015211e424283550e55016e2be8589002e07c414682a70b66145c27184e512920fcc09b82350669003614f810f0216044c095812700b601ac0388681001a01de0f688a880b70a7c3b0897900b6003c032809b03de22a202dc4cf001215f42c4866f0ea21a7c4f4802f08961a0403c81f1013a0a34153891b0b66108428b886309c615742728a110ec611d42548525128a12aa024c0090afa00bc02486db00ee016c02180490e92) (q (ReplayFast.packedGroup 6 0x22943ae843f0b8e08cc48e80170669000e15380010006056c0b3817300560a3405382a70002000c0ad816702e600ac146828f00f60b340b7815f04e600e446782190456089c03b83c501da03144d086bb15061c1c08289690b8210842e48a570e4603bc07984c305d90416299872301a3130c3bb854c819725a44608884818b0a34545809903d6253c1a18069026e0fcc2d58925018a20ac3e98a250e7d031620b89290fae12f45124099851e042c0a2828d0ebe253c35d89a701360264068868080ef056c0b38173000200e40b7827300c22684387871b11461724391888f11c2003431c87070cd2130c484805309ad0186146828f151605140178685129e0d0c03480610e6604dc49d83ed016a21aa030ca8b028a1a1414681eb129e0d0c0348065114601842e480770a9a13cc0d9813680ef007c31d842880cb042435b40619146172443d84c3125201da017c10b0ebe00bc3ae853f087e253c2e3809b09c224744bc8011082e0e7c035826108d602ec1eb805c80730a3401c869f0d2e1b1434281eb06862a2c0a2864b00d20e1a015c07b00060b340b7815f04e60a9c0008061078a160448c88cf0432088c04084f1111e05bc0b3800100561f44062402b878a0a3c076828d010213c444781f702e605bc0b3806513421c3c33289a70be207cc015859b029d01961e2828f01da0a340fb815b028a042c03286c70136269c0654065851e042c0a283c501da0a340fb815b129e269c04d891d03e625a42e0806506a1018600182cd02de059c1538001051a073403087d1111e13c404080c58cca17c40158501107d0186153828d039a000c166817302de057c0b3815b000203144d0870f0e36228c2e480610e450316153828d051e07dc139814502160314360881f01da253c46789a704322474350809b01a325a42e0806580ca116c09b40c5854e0a340e680c50f72223c27880810cca17c401585011055032e0f9873306922a22062c28f02162a2c14681f7087e171c11984e1123a005c00e80c3813602b620b87f880f7000c0b98167054e01ec02440a7906a1dac39481eb15160e4453d407b80060b340b3800100f6140441d407b911e13c42d5840900f5018627d888f09e2003433285f10057081c101802b00c10266270812480f709cc153828d039a1f2410382030cca00ac2f8864900f60182001c00305b10206204808080f701f403d82b8804710e420f86750cf20b7c31c8409007d000e001824700461d1a040c5050b55009620d85c08047024416c80030002093c126824704e6223c27880230b4e16ac2b3856f0a0a14040ff81f9014e2494040814705ba03ec07b89850682197c012805b0c3a1a2432882f7035a14a418b8098804713c44478273054e10240538081028e052c52b80f70812100444780cd01aa13c40fb828d0046197c2ec8185123a1d2c39f8745015317242e040238f721f443da80230f89029e15c88cf05e21902001c003056e15c453340038006024610f82d880e3223c5178883081213fc2d540438b1a0fe41f440038006292c00182730002010c51988cf007a03da021c27300020ae432280430d3617e2021c09d00e1000e15380030086052c4e8804880b7223c45a819110bd01260db883080870004001827300861b544674043800626f43a3403f911e169c2d589250ae6162c1b185de80070a9c001808100f6051c0a580d5019a000416c8a5701f6274401f8409001a24941798042807f223c01f89250b4e22d42b985ab0b160d0432f828d0c5a17640e680490a7e094c3d440498086096424281bd018100fe1f983bb007e06fc0e080790a22010e410883f1226228c415403f8e0e01c439f817d00ed00be3b5875f0eca1d74011c5c91145000e1398001000628e4467400d88120242001c09d00e2094416c4001807e0034004857d00460b540af816705a6029c0008003005e112c36c87870f9a16542d985b50442010c27e8047019a03542ec860904ce2604140403f801a00242be802305aa057c0b3815b05a6029c00080030b1224840c185b307e60fe4204822109a2001c23f80cd01aa09a4396402d82b600a6003872c8047000415680090f0e003449084090ede1a8c15782b10afa000c3bf8a2f076a1cb2000c00d001215f400082d502be059c0ad82d3014e000c0a4802f0896008c36c87270f9a1d244f08247008613f43b480cd01aa1764553860100c620f438882bd097a066423c896b0941008e00680090afa000416a815f02ce056c16980a70476000c2c48921030616cc1f983f90812139411084d108fe245c06680d5077604dc098810f00460ea453182768047227403782770d0e0b6c32584bd06bd0006004857d0002000e4f48589100d0006001802902de0abc158800d000224842788a6307f2102413b4001800600a4166816f055e0ac41398049001215f4006802f0896076c36c87cd0e9213f4023864f000203d44b8829304f9000604486890c4218dc2f7857d034619c42d88001066e0d842938575075e0eac2598205015a236c18285d6800300fc0308023000200b407c888d040900fe01f84d10a0e12f40cf8201038a062c44f403f8412081c0cb84d903bd00a615782b1001a0b6451c8901049a1d2439b8731124204f40c14003854e09cc02480090afa00bc02d815b00c616244f480090afa00bc1398049054e) (ReplayFast.packedGroup 6 0x1fd2062c217041e14340fa40c38db611142e185c1088614bc52e806b05b208ec12387691486085a05cc2a7000620a4419843f0b8e145c45185850f9a201c36c808702b605bc16680470be6199c3a4823909860fcc4c284d7040a014c19288da8123000c426407d80061e1c03e8091000620cc052c173010d024600182a7105210fc01785c6810f14443a4402f929e0a343a4851102b6059c2538727123a2a2c458802e80fb0a9c001807d1092000c3c38003054e021c069883302e61c9c54588b10e920b641238769148612843174087800620cc00080030e92201c36c81731466293404888ce80fb1614451882880ef097c28788dc80af0de403e402d828e052c52b4029800e056c288400b8476091c2b1850f0ecd001619a841710c5000e001800100ee00143c482a9055600043c4858f052e169c1f9800b05b2056c003874a80171e2414b87d110161b743a5825100e220fa002c07700060a9c01482a9055600142c782970b4e0fcc200800b05b2056c003873e80171b143dc87f30e7e0944038882a800b00140b7815b005a163c14b800b119a223c470800d04ed002e2d383f3000e1d12002c29705b200b42c78297000a002c48c888f0b4e1694204805704ae2334274827680af1ffc3e2874504a201c441c400b8b022094288873c800b00b42c782971146169451c80050ffe144439b4005878a00040438257010a14442a385490be60b7c002800b05ba179c102831900ad021e22587c50e8a09440388912805b163c14b894f0b92029c45185c30b82292421085330a5e1bcc48c81fb0b4e0fcc204807d005a0b640ad80070e0e223c39e8a57006e03bc16f888d010e0ba439587b713a901f61bb87ad0fdd00b6447809d005a05f438780710e3d00b604e853f000e216c398823e805301dc00182a700021a8c3ba80290efa05cc2008a1308b22774210814b0b86171c2e985170a661e043bf857f08ea12540d2822704e2233c06e80a501f500a6153894f00ee000c05c802900fa08ac113821f005a0a8450983b30e16030c4c687828187172405385c1149201a412f852f042e143c4ba402d889600b43c1876f0eea283444788e1001a154431c8669072e13ac396402d8b92170429788770ee200b416c40b980ee000c153813f028e052c52b877b114610fc2e485c70f06145c05c82c91426263205cc0b90f0500a600187750d460a9c000894f00ee233c15c809d02de190c3288603014e1e0c12b80b91426030c3bd80c50052171c28b85510a9a0e3405283930b4213cc07e892d01aa0bda014c45d08b600a2062c5c30842110452b809b01ba08da061c3c5087e171c28b85510a9a02942d080fb130a039205cc5110e59029e2e485c30b821104227408789e208fc4d48882810b223c470800d11061f1c4d44077800201dc427407f8dae026c0768a670e4a0cd420b806b025d01de00182a70f0a01dc0fd872480ef1e142c7829700ee09fc41840778f0a163c14b800100ee169429f832280ef112c20d88470b86170452484410dae14dc297833501360166056896e8007000c4018003054e016451687f280b30004405837706f200dc3f7833b06720ccc043808500fe0dec1ba843f1146171c2e487ff00b20ea403b828f0e2a03fc0b382a101a6103409140778d722a2c0a2828f051a042c11984e101360cd43428069070e198a02cc24f09f6153a01bc5810f5900be0f681f1003a0cd40614003805e1004001829f05420b2c1538001051e0a3401b86df0ed61ca434281eb03c62a2c0a2810b0d1a29ec04d806f00f6212c47c80590fd100de1538003051a0a3c017844b053e0a8416580370e121a140f581e313a210844b485c30ba614cc2aa855b00e701cc34880c9148d01ce0398216806f00bc00182cb05920a9c03b8099051a07ac147810b1516112c053801300f6174c01b85c2814f1a140a28a8b08960b9c347894f06860d141728069083204dc05980b90d0e12f420989d100a6108433d89690b860cbc2ab85d281330a340f58685051e042c0a28a8b10761b3c4b786d700de0d0c03d884706521f9402cc059158901ee28784a080ef0a9c001828f02162a2c146802f08020a7c165827300021a7c3a8894f00c2026c04e8039030a07c44d3801d01ba0d5c3b3872b0ec212f407b80cd01aa25c433480fb06be274422c8053029624d41cc4039851a247401c4061851a08cc01cc969006f10844ee402f80060a7c15082a700020a3401786df106a1dac39481eb03c62a2c53d8335072100be1538003051a0a3c14f82a105960b241398001005e1c3c34b87090e3a07ac0f1894f009200dc38d80ed0d762a0c38381dd007225a42e088c1019610840ab85c90e2e02f452b809b0e460d5c0a3809d09861c7c4678a2906bd00e628b8104806f10fc45189690b92145c39180d10e0d00be146828f053e2a2c0a2810b005e1d7c36388310d0a07ac0f1809b0e6619b4034873f0fa6104c0258053006e0bec3ee402f95160a34147829f0542000401581eb03c6253c0248343066a01a401c802f078a0eac2c080ed0d7606945418137091e0fcc20b89290ae624b447d89850fae12f40ee8413038a0bbc078819904920f2a017c94f066a2a2c0328061087e145c4b4402b851a0a3c4a7802b078a03b435d822f066a0262015ca8b051a0a3c015875d005e10fc11989688057))) (q (ReplayFast.packedGroup 6 0xd3405887470b521d9c1f983f9081a102439280eb025e03b407f81ce804b1b5c053808f0b9201fc0698725004a0674092402580fe010437986d7014e0e9c41385c90006108421e80250b7a1d1c00582d101de22ea012c6d7014e034c392817d089614fc00080250a5e016203fc0410dae029c04788270b9201fc0ce8125023a1c9203fc83b108611d402086f30dae029c046808f104e0eac21e81150a2e14bc2de896f00fe09c40d28747095a125208ac041104e20ec4218421087a1bcc36b80a7074e02743e488030b921d1c00588bb00060b4407984ad111a0bd4022c27d039206ac2ed404180060104022808590920e043a440458082213441e804501ce20ca022c6db0b9210fc2fd8a09014e067442285170a6e0e9c2bf84750952124c18083d501ba1334393817d000a1eec2374041808a0104073882f0f721fcc3628080808301141e2843f022a051c00680410b3e13040a488cd09e615bc309848705de02120a4c7c50ffe05043f1404190821fec36687c101010036001857f08ea12a4088815f00820b4c447814909e600342a586130f8d05262bf84a908ea01043e287ff0279051e41c86c90f7a1fdc0404115808a030e4238003018501161e2853f008a045407387b90fe61b14415813d105a05043ee82b509350506073800305de12ec447892508120b54517816f0cbe1754327866706120e6c18c413d800615fc23a84a90222057c0b782d3144e01c208ac0c9008b10fc2fd81150b92228c15f8a090a6e10fc0ce8045023204440ad886307e6224c3b841258dae0cd400285fd10c5048e27985aa8243239c3a4411d81a625ca053c35b014d04660b38110822b04541ea411784760b4208ac30f07a1044600182d48213165c2cc81768103000c040408580060b540af82d30faa1acc3f182450109041e447856f08ea11ec2d3831d0b49041608783c107cd03c600182d505a6057c0b7802d10b503b60af8501048e011c44185ef03a503ae123800305a103a620a893114b9039e001886481a3231c003400b8476002c123856312de14343b340c980060c82061c3810e8d029652a83db08d9020616a82d302be003444787c6805b0204447823e80070004001802d10a1024607b8987040901d61ca8458805f10ec1b089d2805b01d41d583c500061f34403802f05960b24153884d0b0200b4061883313361c9c41e8091054e2a2c45884470b8602942e340c38006213401688070db61b64153800101861c9c14a829d01a613343c38769111a037414682710e922a0c1f181650fce233c41e8a2910921614053825f0749030e001884d0b0200b41d583c50f9a201c16582c9054e20f403180918f0e09e413a82a904f615ec23a874903ba12f41898413009e176a031c11f0db60a3414780ed04e21d240d2822f097a071419a819f00c501d60018829005e0b2c15380750e4e0a5406987870122030c001802f105201d43938091053a1da414a8787054e0a340f181eb01a60b2c21f85c90b8e14f407b80dd09320f52061c5d30186171c29980c59542291a061c421087e21fc419409180060a9c45185c31066108443f40758122000c41486db005e0b2c16482a7018620f40648517014a1e1c1d982a9055603142e985550ab614dc10b8069008a026c13880e700e903162258585096a1d2420985510a9a0d7421240a5800620f440386db0db20a9c0008273051a22c42708233095e026c04e806b01a220cc2e98533014a21140a5857f0952233c11380c481a3138425782330db60cd408440c9800600bc4148091018620f408f88070db20b2c16482a70b8e0324210843f1066174c29f826308ae03443c382a905561d242098053009e23fa068c2cb08ae098c00187cd05920a9c13987490826014c02783990cd218cc2f5813b0549032625284a909761f2c42240c3823e024400188290f9a201c36c802f05960b2415388a30b86170441984210a2e20f40528849096a115422b83150a9a0fd427389990c7e0a9415482ab0d5d029600182a70a6621142bf84a9018a11540d2827101ba1d2407b80fb077606ec448407d81e603bc176404b88420f22017c07d0756000c15380910b02012c01680c3099a295c05280d10842000c3e688070db20a9c41980c9005e171a064c00300020aa406440d182de095c16c40c98bea179433889710cfa099c21c859907ca15ec0c78284805f00bc3c340c381ba09c43a481a504a614442618aa4809716041e28003054e212406480d10b0a295c41983d9084205cc2e3841f01f6155c2ac85330602012c06140d18b02170c21088ba8193000c41e88490b021f3440386d907560a9c00080dd028e09c43a481a5097a27dc06285c70b8210842c289bd106605cc131845505b20fd410f8883119e176c2cb827a818b145c29989651089030e198884506061f9a05cc3ad077d022625c8087833e071203ec00300fa0aac1548273012202e40b9808704e60aa415580b902e6112c0018829054e21243a482d9018a022406140c582fe0d1c11c408980061d2442488290f9a201c36c82ab055209cc153823b04a2091c04485f50ed21a0c06280bd01d20814138883d034a12f407b897104ce16ec0cc8479101a0642062c7490f9a1b6441e84bd00ea09c406e80eb01ee25c40c285bb0e2213942504075818a01bc03a871112ba064c52e82110aaa) (q (ReplayFast.packedGroup 6 0x4e411c82e3090e0604272886a804705cc00182d7048207744fe88e501ee008c1d58581111a038c2ed83610be6179432684911439008e0b980f711ca000c16b824103ba27f44bb80010a8a008c4d8810113f60ffc22b83990cd619a42ec8a210bd5008e4e288e5012217e42f983af0cf2199c017401f801a00443c380050766047c005800308961d2400f89770986094c0ad815f02de017c1f98417082a2974267802311f624b407a8a3f039220f424282f305de28c2011c00b0986000c4bb816f02be094c22586d90f9a201c0fb8829087e008c07a8a3f04fa072441e89710ca619a42fa82290356153426b83090f85008e4c286d9100e0efc1e189070af215ac2ba83ad0066008c46d87e707ae0f34180830b108a125c0d581a91315008e079827d05c1007e36d88490b0a029c0be825f074e017c05680e880230014006800b00060a5c351876f0eea284c396801f13fa1df40b98401133a25dc0ee89850482008c3bf802d01f6040401585f3075624b43338010805b09042008985000605cc4bb89dd037e014c49580df077a19ac334866705e617642f985bb084e13b431c402b82020812011c005052e000c4ce8241080226144ee817313fa1dd4477802313f6081200fc005052e00340058a130e5a047c015815b059e001c1f98771099e00b406d87830b92007c0ce877b084223ec0778a56805b26143ba876f0d4629142d180d501ea15c42c6827d077a21843bf402b80160014006829714261dd43b786a300060b5c11d872d12ee27f412087830b92007c3bd83ab0b02008c066877f005616ec23c8ac709ca16840c688550746147c2b1895b0f0100ae2c081dd0bae176c32985f501f6295c20f8431037e06f40298421060e03642df890b12b5008e002829700060b5c12081dd13fa1dd407b81330efd007e2e4811f087e2824451819d0a6e0b1c3b8891f02fa001a006c003001a0afc458894f1516007c4a680230e9220cc31784af02e601ec558402380160afc4a78a8b003e00ac2108343129a2774011402b857e25a42e185d30aaa2b32011c82b0fa619b403b85d3153e20bc2e084f3132d007e0028003114a007c2168768803f05cc00288b10f5e0afc0058003053e0184200869f0ea21d5c3b080390e56026c25e8185134e07c44bb809d01ba007407b835713ee03344b8835f08b219a4177839880230bbc06f400d823e002c0068aa7020a22b415f894d129e2a2c19a834b094e04dc20b892900261f5c25e801112d2170c28b85c9003e094c4bd4011857e253420b8013023e24a41f98105154e002c0018421087e116c03288750b8223ec52b853301de25dc00f400d8896002c0028001001a0afc0158011053e10fc3a4883d048e018a008c023066a0a34545828f005a170c0f8810b0022172400e809b04c2099420b806b073e11ac05d8371064e0172016ca6b0519009609a80af0261008e160828d0466171a006c015001e005c36d829f0d01002e002884d05420a7c14b87250ece1e1415f809900910016002800110a20014000883f0e96000400287d110161b7400182d505a626f40af824100e10016005804100fe0014012800d00060212006c58101ce0004006811102be015c4478a2f005a03bc0118a56805b0eac1b088eb1406197c31c864f0cea0c1c21c8036804b051c41e400581ce000c01680050f721fcc36288330222057c0b7807105a6090439f4005805a002c03f83ab0082000c2e4803f000a211401285c90a66170416285bf087a160436d80a7074e012c07781170e92158c2078a430fce20143b440258b9214cc2df84210b021eb4475830109361f9a002c02d00fe011406a80d3001616042e483ab095211d401282bf058a010448c8057007e14fc00180010f9a1b6c3c38727014e0274002804b01de020451382d0800b1b6c19a85c9033a029400287ba810311d425485810756038c2ed85e50bea09ec34585970b3218e429482f3092a061c448404580fe00b400585810952223417a88fb07e6280c2e483ab08ea009415f82c50082015c01f80e700061b6c3c380a7013a04643938109066a09ec052804b0bb6289c3a482d101e6011201fc58101ce0eac000811102b6057c02b8919111e28bc01f8a57006e03bc16f836111d604f44c7865e805b039c4158041001601fc2c0883d00ae04440af815b01ce00042e4803f14ae00dc077830111f60fcc016883709361b2c1ed8473014d00b6005807f0b0220f408880010082039c0ad815f00ae172401f8a5701de00b4040403f911e108421c80a50cf20fcc01f402d857e1724001800b0b020b4c11d80411232015c088815f02b614fc50188fb005a0fcc08380a5000e10842de80f1012e289c2528565074e0e8c35a80a681031724001800b107a01fc2c082d30082246402b811102be14fc1d585c3084200dc16f802d020e0094259874080ff010436087ef0f6a20a4410807f0102209203fc0410f6a002c3f786c1027a208c073881f0d8614fc2e480a70a6605041d380a90fb6145415f84e510ba1dea012c5c30b82108428b802480b30c1c20f4025879226cc24a400b909a030c06485c900821b5c05383a7004a14cc2df843d00b212942648747061a1f9400584a300a606940e440598b92009429985c1057e1e142c786d7014e0e9c046809d10761f2440186d50006157c2b284e5016e) (ReplayFast.packedGroup 6 0x2024120880f0212186c31986ad054a015c250407b8ef20a5c40d40358a1e14343a94025954e00940a682fd0d5a00d4037810b00f6026c10b820f06d6078c3d980b30121026e04d8a7f014901ee3a9878d129a026c107400b80f6002c250414d954e04c409b810f10cd008e1508a2f004500960898024816302ec07180b0824b01e42b040b18ea60fcc3c68a7d0256085405884e512922072058c78d0f5d02860508124800702c40014039816200e20a4c0b11355011e0588046804702c4011414781620d7a0a0c0b110bd01c60588070827b02c443e41398162068a09ac0b1040904ce05882e2825f02c42ed4125816227b2090c0b11105047605889da823302c423f41178162177a08ac0b10c7104460588664821b02c42fc4109816217d2083c0b10be50416058865e811f02c42f0401d80121e8200dc9830027006c00e8013011d04064ae838281ff025410b40f58dca00043a7407d80fa037c19540b181621e42007c295001d03ce22585ca81e3112c2e740ef88961062076c44b02fd03ae2258448815711c405540e988de02aa073c17b0155038e20a80aa81bf0f5c05540db874e02aa06cc3a30155032e22e80aa8193110405540c5887a02aa061c43f015503061ce80aa8177105c05540b78b9202aa05ac17d015502c637880010fd502be15085aa815b06a43298366815702ac4084025804a024c09840ab8df200043cc40a980ca1702053c0650b7d003e155815d05a90036007800c814b003c20840a3801e0d3a04fc00f0689026e007822c8133003c1ad4095801e0d32049c00f02a10246007809a800b001440b403d807a230a047c6ed00021ab2046c57d00110116247804480972324025408b9282012a044ca230095021650f804a810705640254081936e012a03fc1b5009501f6185804a80f314d402540778a76012a039c4c9009501ae24e804a80cb14cc025406387f202e2030c63d0545005e0e280a3038d00560008050801f005c00a800f0d620254049808b06360004444405f8c3e14aa02ec4f31489016e2c683f70b45015e27289488097012c3ce402b805605b2025c81500021bf2024c0490f461e5420086a70f221e2c37489590ae2162c2c68a45130a0ef406a879b097a0432024c7a300921d3c280879a80931e8c3ca84010d4e1e443c5804b098e1e6c374889b13ee16744c2804880971e8c48787a30f3613b402b84ff0095015e25e879503420bd437480d511d9012e02b85ad03ee1e543d1811f0d4e1e443c586e90f36100425e898506be1204242804b00b6017412d81cb00be0e644d58667138a17cc07a8a3680bf11640b0805e80bb18ac31685f30caa058451a405b8802012c4c2808300ba086c10e81c700be0e6433586690bb218cc0c882670546016a02fc45308b203d44e288fb140d01760258985038a072c0d3885f0bb2271433580f51469015e3d1879508021a9c3c8878b0f4a15f42c486e9130a1e6c25e89f70cde0104279804906be12140258057044a16cc10f837c80af100430a898902c22742025c171009e116405581ca809319bc177835e808f23841fe837f11061f1c0b540458e5e1e740fe879a8083162c3b9403f855a0a5c2c480090afa246c2d982d30306150c1c540398b4a169c1b288530c8d00de25a8a9a806712840378035029a04da017c81d00021c12016c24b011100ae0b982a1080e24844e7821f147223d44348459142e052c05588ce8047162415086a907fa1f842d2401f897a067c28088d080230ecc3d1874f05321db2005c50d0025001627988128007197c2c6893e80030004005800500061e2414b88508007002c002800100061ca415088508007002c00088510022000400587d110161b740028003053e1dac00f883502e6100441f874b097a27dc4ce89fd130a2774120802309da13fc0ea8423005a00ac07d4023800605cc4bb84bd0802000400587d10dba29142d185bb09b615c44b8866901bd007e55386df020a1a34037883f06861d2c0be84bd025a161c08983f3082e29ec0f58215041e139405a88990c4d0046000800b109d003610b80690135002e002800d001600443c382950e4d004615082970e15002e002800d0006002c393816701a60a743b482bf115a0a3c3a489771092004441982d70476031415f87270db614cc0908969019623043f3815706e6290c26483a10135002e002800305420a7c38482bf115a253414786850e0e002c4d0871d05ae25dc4ee823b0e4610844b485c30a661554039400b8006002c00282a1053e1c2438389fd0e2a1a5c387844b00221c8c4bb84c304a6057c00f80f5039209f438f897109e617d4114854c803f002c00282a1057e1c1c001872312ee130c129807d13fa1c5434b870f05da236c00f871f09e62914063855308120fe4308401f82be094c00280470c1e18d42a985a109e613e412a83c280230afc34285c9114617042998874801b003400887870db21f344038005076607dc0058003003e20cc0b9874912ee0a4c16b89fd03ba08ec1208023019a20f401980fb005e0eac2c085e30bb609ec2f981990b76165c33f80d90a1500ce06681bf037a014c4958033006e115422c83bd084e0d641718399091219ac04f85d903ae099c0c8403787fe0fd41dd8078806717cc2fa867f0bae099c2dd847914da0302017c02b040a0fcc1ff83f50776)))) (q (q (ReplayFast.packedGroup 6 0x2d605a8134817702ec09a40e381c604d2034c069026901be03781348227044c09a4129825204d2095c12b0269042e0858134824f049c09a410f821e04d2079c5ad01e500be2e3802e828b16fc01740ff8b8600ba078c5c1005d03462e2802e8193032401740c5858200ba05bc2c3005d028e162802e81430b1c017407780ee00ba032c537005d017e297802e80a3019401740278986009a01cc9af0071011e20480a0805712e40514015802a0022014c0090f2900960148134804716542be8225056616ca004c8190012204c39d801f1035002e462805e80131bd440d8813001602c400485390ef10026002867300120a340128a8b004603fa012c0b1026a0a844df873a804702ec01240098012006615f802e80170014004802f016e00ac09a80190ef2041415f80471162051400586ac80330014004802f016e05cc14b82d5052e204c0028009005e02dc3d886bd05560aa45178955080a04844de873a8013002400c881a8013206c00485ad000a173429f80f10046014202bc35906ba1232028c779055a165414b85a707e6034439d40238162001405b802f1036162401184e50b4a168c15083f300ad008e058881b000a02dc01785891026014406281350542008c2d340c5804a038c05d80c50025008e01787b10d7a0fcc012802282a302dc01740c3818600ba09bc1370269049604a81250121053e09787a2829b14fc00e841a827f11dc27784888203091c080879e807f1e8401f872e816702cc397413b8e5e1b8c059c0010e750086010802e809b100405983bd03420132017c02f0f49017e27b819f005a089409d85bb00be06ba09ac1350e3104f62be89de800712f40008002826b1c3400086e081c30a8c31f811080b3038402c412f8e06046e000881a821b1bbc00087d8818b041c07a812b02160254062409f897a0bbc0a340499026027c3cd4025804a012203dc07b0091002e0058048802307dc008410794fa0122082caa7009104060fb8a5081ff1e3402440f992a2012204ac095009103d64a6804880d301a4024406780ce0122075c25f009103a612e804880df01bc02440e583ce012206dc2130091035610b8048818b216402440c18a1a012205ec50f009102ce20089431525000e20080410142226c2d589250856223c0018149090a0bd408a85e908b201d402a82410395007e14f801e81631bfc40b80010f3d02a60278a58814f078c024405780ae0122052c0510dd1028e27b896c81430bcc491866e813f000437d409d8dee0004407409b813e028c077409989f6153201ec0e5007a181423e81a90cae0d9a046c0d5019a04ca045c4bf05de27dc02683bc80fb036403e408381b2123446282e900fb01cc03e407582c605d4084402981ce00a2036c17500e9009e01384f480a7162c2c68104809b15d41d78569028d012607a875a808f0afc545403f80921c3201cc0f7014203e2019c4b509e6252a014c0b50121008606280a6800b00143ad88131032206c3ca829f003e1cea00cc29f112e204a007c14908b1003614f85aa800b206c3ca8033001e006427280210ef20014014808301520254162800c80671c6401087790d7a1ec401988170e760a5c2888381027e0aa40234033801e00843bc858f0032139401480650b7e245406280c900f6036c06087530132022a014c7b1007e2072007c73b103202343ec84b100421de414b858f00321394014838f0b4e0fcc1b2800f0e32204c276809d00661ab405e86f5000e02944f589bd00a6056c1c280fb063e0c0c09a4035825e04d2007c01900421de414b88190b1e02343ec84b10afe169c1b2838f005214fc0fb86bd0f6223d400786a900da0134060810d024219e42678a2f09a21d4c01c8303086e16c437a8035103902360108779052e163c00c86bd0f621cec1c785a706ca023438c800f0d5201b404d408d80421de440c873b00320a5c2c785a706ca00a404684e5102613b4052c3f30ef20a5c1c786bd0f621bd400389eb137a056c09082d505b20fdc156823b016a039c40e85630a6e024204ec779071e1af43d886f5000e27ac4de815b02420b641ee823b020100a63bc82970b1e169c1f98029102d023614b858f0b4e0e3c35e87b101b210ac1fb808d013704845178812811b0aac34a404d852e163c2d3836507e601b400786bd0f620e3c354810d020e04f409086790c9a28bc26884d300721254181880f086e16c440e80c301d2056c16c86f5037a013417c406d85360ff200cc81b00421de42c780190f2900d601583b1018a0dba010c0210f29008e38c80230e750086010881d006a206c002894903060fcc1508057804a1c6201ac81b0042207435e87b10b12204c028873b00461c64553802507e624842d1805709ca0a0c356402380460ec2010c021057e170a010c035084201b440d80210f2a2074046891a80f702542b1406d806a055c1f780eb103610843ca881d1032204c2be86bd0f621cec48d80230e3202c4012403594ea16f414783ef051a07ac3a9815703c602440368685006a046c356802500f60da44a34035851e0fbc0ab828d03d61d4c0f1809100da00d440b881b0f2a043c38c82a10e7626fc37a4035806a03fa03dc02506da085a02bc10f028a01ec553827303ee0a9c08f86bd057a0afc15d881d01220274034802507e604b439d815b016a25dc40b82d710f2) (q (ReplayFast.packedGroup 6 0x1394276801d08ea08f40a38485004205042ec888f075a15ec13a88b9086610bc047803d151d00860018595009212f42be81a904f6279400b83ad13fe046200ec0d900e60492009c09f019a2392007c003002a1e2c024813b097a02942be876d0d4e053c023859513ee00240008037119a04f4279801d033201140ad83f900260eec24189ff001e03f411e804f0069007e00080610002000c0248625022e11dc28c84dd018e0762007c57d027200e2005c8fb00c6050408a80ac8013000c00a87a30006029400a872f0052103400180d3002a1a9c3c5857d009212f401688fb129202c43cb84ed09fe27dc045898501720f0c3c78133022a05041748653060a01f2002c137026201bc09a40018006000429f804909ee053c0028009001e00a401580a4800b16244ac80f3000900260a7800f0e5d0006014800b000601240048001005602ca007c00314c60122004c029000600543c5800f00ae012400580090e5d003e0a780490006298c01f400b814a000a004c4bd033e034c47682f30806239c0b48165138a04fc007400382760024001811b0f45002600180090092000c005878b007e00a400cc40702d2116402080d311ce00b4023806302ca0522001c6e30dd2000c0058049029e056c0148401003e1c0401384bd016215cc19f845908aa0e1421080ed0d261b9c0188105009a00640a98043051e01a417480ff0aaa04a4087811306e21e4a00fc5011551000e37186e90052002c0248701029e1004013801f067e15cc05886930dce000c150803101d60082013c2530972100419484f30e02011c28985730082256402d806d0a9a014c08a85e9004e08a4090807508aa052c4bb402d881a034c02e401d897a13cc466800707e60112009c4b509e600cc04684868017002c09d400d80e601aa005c00d0016012401480010e06004c37f870102a2007400680290002012400580130dfe1c0c150840d08a2043406c81510186037c055815b157a0a9c07f401d854212f4206845100021a4c375809d11f624b42d385ab019e035c17984850b1a163c2c5805302821b9c2f486a900aa071c0aa81a900a1004e000870305421034091400d8f46012400586e900521034069805d0f3e054447d879701861e2c353808b0f1e037c02e879f11f61e5c3c586a701161e3c06c80ab02b603dc06e83d0801704ec024800d00ae002c00f812e80171e8c0248057001a002c0a88501097a067c01481fd00a2004c3c780d900e6159411d8080802714040cf803a801704043cf84bd033e0264280800a801b012402b800d005200043758693029e004c033815b01ce02d40488219003a1b9c14b82d505b20aac12880708027000401786ff02a20fcc07180bb0026017c057809d125a0bbc08680d9023e0324016402f8002053c279890d0dce00c403480b5026e00040a784f3121a1b9c07180bb0086004a006c05700921e8c017802902a2003403380e7016a02440328096801b05441f980e30176003400d805f015e1e5c49682ef0f1e036403d80c901420342017c04900ae1e7c01484f30dd21e2c35384bd00b20fcc01b806701ce02d404880a300ee03c4065802e80ef12f428b80770a9a15fc0dc8a5280cf001c0ab8030806f12f4279805907f20fcc2dd804713ee00dc4e388d1023a0eec08881410c7e0a8c139800702b6039c05a80fd1362024402782190211016602285aa80af01640144031803a00c404840459222168c02082f30b1a163c0704043803203d2010c069026e04b4089810f01de03e401080e5013500e601c89ef01ed00c605b8030803b031400e403182160a3a010c06706da035200ec0a70519004600a87a2801b003427283f300ae00a2004c001001100360418159006202fc06084e50206004405484e507e600340224011804203640a885650476030400e806b01e206941538011097a010c41e401181820044043883c802303040a884e507e616ac0aa8010820713941f98749001a1cba05fc0310182008427283f300e6011405f800d0e9102fe00680a8812f028c078403186da006a010c0830062204c3ef83f309ca00740a28151015e20840108097084200b2010c15106da008407887410fae0a9c06080438bfe1e6a018c01d006212ec32d873480630db40ae835312660304267801d029a054404180af0fb616041f987d9125a23ec2728145006221c446c403185e600c40a880af0fb60eac35987a7033600b421083c9017e05042ee858d0086182c2d481430532040a0aec14d06da020c234815987d600b20a6c151029a0bbc002414d89ca0fcc2628004828b1f9c41e881b09760bbc26240af8186051200ec36d029a02bc4b784df003a055442680af0fda1e8414f84e507e61e142c785a8815f00741f58083005902a60fe883c8107137c2aa836d09ca0fcc00d80e3000a053c04186e901a62912041c4e507e602ba02bc0a50002015a02cc70100021e8202bc9490f4500b60a8814480571e842be878b0d4e12f40cf89f7027e00ac3cf87a30a3614044a48939008e00ec1fc878f022a04cc041865300b21e5a015c19f097a15f405489f709ee23cc125802d0056235c2dd8057072e28c433589ef136217620abc069026d049607380b50249055600c80f082a700640174135821e1ac208fc0c100f503b608f80ec825b04b409a4131826204d2073c0e70269) (ReplayFast.packedGroup 3 0x1e00180a5009204ec25e857d13ee0054353878b00121db42ca814f008e003c058800d000e0fcc05d80e30b46010449089850116006c0a3878f0902121401180130016008449581410bb215ec13a88b9086610bc047803d009e074407d40138d4e1e2c2be8073011202140258797034a0c043d68017128900360018015001e02c40a78049027612f4052857d0eda1e2c3538009008e16544fb815b004a0864009878f003a25242dd800d08ea121c11e83bb0bb227fc07e804f011d003603f8079001900760018015009204ec3c586a7014a12f42be89f7029e011c0ad80130f1e00240128219001e02c43b685950002))) (q (ReplayFast.packedGroup 2 0x2c400084e5020a001405d80e3003603d408382bd0256025406a400d80060054004813b0f16001c139814f001602c400080b5001a02f4060801b0226024a006c00100120094001801502761e2c0038273029e002c05880e9014e036c09382bb0515002e0248003008e162425e88cd09e625242dd83f9003d) (q (ReplayFast.packedGroup 1 0xfc3c580190149000600180150f4200a4001801500120004003814f001a002c4a483f3020a0012005c003027600543c5814f001a002400382730016) (ReplayFast.packedGroup 0 0xa400180110276000c00a80010092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287636 : (runProg 6 (evenMask 217) (s2287636,get4 s2287636 0) p2287636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h64 h90 h91 h92 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287636 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1097 u150 150),Z2341,Z3424⟩,⟨(R u7 Z311 7),(R Z1470 u157 157),Z2547,Z3811⟩,⟨Z618,Z1765,Z2771,(R (R Z3957 u76 76) u124 124)⟩,⟨(R (R Z809 u76 76) u96 96),(R u101 (R u71 Z1999 71) 101),(R u57 Z3002 57),Z4060⟩⟩,⟨⟨⟨Z35,(R Z4141 u114 114),Z35,Z35⟩,(R u7 Z1139 7),Z2382,Z3519⟩,⟨(R u7 Z339 7),Z1516,(R (R Z2644 u113 113) u123 123),Z3902⟩,⟨(R Z673 u142 142),(R (R Z1844 u44 44) u164 164),Z2817,Z3975⟩,⟨Z880,Z2053,Z3178,(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1187,Z2418,Z3608⟩,⟨(R u1 Z395 1),Z1594,Z2664,Z3923⟩,⟨(R u7 Z714 7),(R u37 (R Z1888 u5 5) 37),Z2862,(R (R Z3993 u84 84) u114 114)⟩,⟨Z989,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125),Z4093⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1230 u84 84) u96 96),Z2474,Z3666⟩,⟨Z497,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),(R Z3939 u76 76)⟩,⟨Z765,(R u37 Z1910 37),Z2908,(R Z4011 u114 114)⟩,⟨Z1050,(R u37 Z2281 37),Z3325,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4129 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1102 u150 150),Z2346,Z3443⟩,⟨(R u7 (R Z317 u5 5) 7),Z1487,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨Z626,Z1791,Z2776,Z3961⟩,⟨(R u1 Z819 1),Z2025,(R u57 Z3106 57),Z4064⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4145 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),Z2388,Z3525⟩,⟨(R u7 Z343 7),Z1555,Z2649,(R Z3910 u96 96)⟩,⟨Z682,Z1861,Z2830,Z3979⟩,⟨Z921,Z2060,(R (R Z3183 u58 58) u190 190),Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4163 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1194,Z2432,Z3612⟩,⟨(R u65 Z424 65),Z1608,Z2679,(R Z3927 u114 114)⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z2875,(R (R Z3997 u84 84) u126 126)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2193 u44 44) u171 171),Z3298,(R Z4097 u124 124)⟩⟩,⟨⟨Z287,(R u57 Z1254 57),Z2482,Z3690⟩,⟨(R u91 Z535 91),Z1712,Z2755,(R (R Z3945 u76 76) u96 96)⟩,⟨Z771,(R u101 Z1936 101),(R u57 Z2920 57),(R Z4015 u126 126)⟩,⟨Z1056,(R Z2299 u173 173),Z3353,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4133 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1124 u82 82) u94 94),Z2351,Z3470⟩,⟨(R u71 Z322 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2607,Z3868⟩,⟨Z632,Z1817,(R (R Z2800 u114 114) u126 126),Z3967⟩,⟨(R Z833 u145 145),Z2029,(R u57 Z3116 57),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4150 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1169 71),Z2395,Z3555⟩,⟨(R u71 Z363 71),Z1563,Z2655,Z3914⟩,⟨(R (R Z701 u74 74) u94 94),Z1869,Z2836,(R Z3985 u84 84)⟩,⟨(R u91 Z954 91),(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191),(R Z4085 u106 106)⟩⟩,⟨⟨⟨Z160,(R Z4167 u126 126),Z160,Z160⟩,Z1199,Z2444,Z3635⟩,⟨Z451,(R (R Z1627 u28 28) u160 160),(R u37 Z2703 37),Z3931⟩,⟨(R u71 Z739 71),(R u101 Z1899 101),(R (R Z2884 u64 64) u184 184),Z4003⟩,⟨Z1028,(R (R Z2219 u105 105) u123 123),(R (R Z3315 u96 96) u124 124),Z4101⟩⟩,⟨⟨Z291,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2486,Z3742⟩,⟨Z548,Z1728,Z2762,(R Z3949 u76 76)⟩,⟨Z776,Z1957,(R u57 Z2924 57),Z4052⟩,⟨Z1067,(R (R Z2325 u105 105) u125 125),Z3380,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4137 u106 106) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R (R Z2376 u106 106) u126 126),Z3500⟩,⟨(R u71 Z332 71),Z1509,Z2639,Z3898⟩,⟨Z644,(R (R Z1839 u44 44) u164 164),Z2808,(R Z3971 u106 106)⟩,⟨Z868,Z2034,(R u57 Z3124 57),(R Z4072 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4154 u114 114),Z88,Z88⟩,Z1177,Z2406,Z3599⟩,⟨(R u71 Z369 71),(R Z1579 u27 27),Z2660,Z3919⟩,⟨Z705,(R u37 Z1879 37),Z2843,(R Z3989 u84 84)⟩,⟨Z971,Z2126,(R (R Z3236 u64 64) u191 191),Z4089⟩⟩,⟨⟨Z180,Z1205,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z461 u26 26),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2716 37),(R Z3935 u126 126)⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),Z2893,Z4007⟩,⟨(R Z1044 u5 5),(R (R (R Z2272 u76 76) u106 106) u124 124),Z3321,(R Z4105 u106 106)⟩⟩,⟨⟨(R Z296 u69 69),Z1451,(R u57 Z2497 57),Z3754⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1737,Z2767,(R Z3953 u76 76)⟩,⟨Z782,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),(R Z4056 u106 106)⟩,⟨Z1080,Z2335,Z3386,(R Z4121 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4126 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1098 u150 150),Z2342,Z3425⟩,⟨(R u7 Z314 7),(R Z1471 u157 157),Z2551,Z3816⟩,⟨(R Z620 u5 5),Z1773,Z2772,(R (R Z3958 u76 76) u126 126)⟩,⟨(R (R Z810 u76 76) u96 96),(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57),Z4061⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1143 7),Z2383,Z3521⟩,⟨(R u7 Z340 7),(R Z1521 u26 26),(R (R Z2646 u113 113) u123 123),Z3907⟩,⟨(R Z675 u142 142),Z1850,Z2821,Z3976⟩,⟨(R Z889 u26 26),Z2054,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z4077 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4159 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1189,Z2420,Z3609⟩,⟨(R u1 Z398 1),Z1595,Z2665,Z3924⟩,⟨(R u7 Z716 7),(R u101 Z1889 101),Z2863,(R Z3994 u84 84)⟩,⟨(R (R Z991 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u125 125),Z4094⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1233 u84 84) u96 96),Z2476,Z3668⟩,⟨Z500,(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),(R (R Z3940 u76 76) u84 84)⟩,⟨Z768,(R u37 Z1911 37),Z2909,Z4012⟩,⟨Z1051,(R u37 Z2285 37),Z3327,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,Z2347,Z3446⟩,⟨(R u71 Z319 71),(R (R Z1494 u89 89) u94 94),(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨Z628,Z1799,Z2777,Z3964⟩,⟨(R u1 Z823 1),Z2026,(R u57 Z3110 57),(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4147 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1149 7),Z2389,Z3545⟩,⟨(R u7 Z344 7),Z1556,Z2650,Z3911⟩,⟨Z687,Z1865,Z2832,(R Z3980 u84 84)⟩,⟨Z924,(R u57 Z2067 57),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4082⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,Z1195,Z2435,Z3613⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1609,(R (R (R Z2697 u84 84) u114 114) u124 124),(R Z3928 u114 114)⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),(R (R Z2880 u64 64) u184 184),(R Z3998 u84 84)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R (R Z3311 u124 124) u126 126),(R Z4098 u124 124)⟩⟩,⟨⟨Z288,(R (R Z1256 u26 26) u27 27),Z2483,Z3691⟩,⟨(R u91 Z538 91),Z1723,Z2757,(R Z3946 u76 76)⟩,⟨Z772,(R u101 Z1937 101),(R u57 Z2921 57),Z4016⟩,⟨Z1058,(R u101 Z2304 101),Z3359,(R Z4114 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4134 u106 106) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1126 u94 94),Z2353,Z3475⟩,⟨(R u71 Z327 71),Z1502,(R Z2615 u179 179),(R Z3895 u76 76)⟩,⟨Z635,Z1822,(R (R Z2801 u114 114) u126 126),Z3968⟩,⟨(R u65 Z849 65),Z2030,(R u57 Z3117 57),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4151 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1171 71),Z2398,Z3557⟩,⟨(R u71 Z365 71),Z1568,Z2656,Z3915⟩,⟨(R Z702 u94 94),(R u37 Z1873 37),Z2837,(R Z3986 u84 84)⟩,⟨(R u91 Z958 91),(R u57 Z2080 57),(R (R Z3233 u64 64) u191 191),(R Z4086 u106 106)⟩⟩,⟨⟨Z161,Z1200,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z453,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 Z2706 37),Z3932⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R (R Z2885 u64 64) u184 184),Z4004⟩,⟨Z1032,(R (R Z2220 u105 105) u123 123),(R (R (R Z3316 u96 96) u124 124) u126 126),Z4102⟩⟩,⟨⟨Z292,Z1447,Z2487,Z3746⟩,⟨Z551,Z1729,Z2764,(R Z3950 u76 76)⟩,⟨Z777,Z1958,(R u57 Z2925 57),Z4053⟩,⟨(R Z1072 u69 69),Z2329,Z3382,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4138 u106 106) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),(R (R Z2378 u106 106) u126 126),Z3501⟩,⟨(R u71 (R Z333 u69 69) 71),Z1510,(R (R Z2641 u113 113) u123 123),(R Z3899 u84 84)⟩,⟨(R Z647 u69 69),(R (R Z1840 u44 44) u164 164),Z2810,Z3972⟩,⟨Z871,Z2035,Z3166,(R (R Z4073 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4155 u114 114) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,Z2408,Z3601⟩,⟨Z386,(R u91 Z1590 91),Z2661,Z3920⟩,⟨(R u7 Z707 7),(R u37 Z1880 37),Z2850,(R (R Z3990 u84 84) u106 106)⟩,⟨Z973,Z2135,Z3247,Z4090⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1206,Z2464,Z3661⟩,⟨(R Z465 u26 26),Z1659,(R u37 Z2719 37),(R Z3936 u126 126)⟩,⟨Z758,(R u37 Z1907 37),Z2894,(R Z4008 u106 106)⟩,⟨(R Z1046 u5 5),(R (R (R Z2273 u76 76) u106 106) u124 124),Z3322,Z4106⟩⟩,⟨⟨(R u7 Z304 7),Z1452,(R u57 Z2499 57),Z3756⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1751,Z2768,(R (R Z3954 u76 76) u114 114)⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4057⟩,⟨Z1083,Z2336,Z3388,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4127 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1099 u150 150),Z2343,Z3427⟩,⟨(R u7 Z315 7),(R Z1472 u157 157),Z2560,Z3820⟩,⟨(R Z621 u5 5),Z1787,Z2773,(R Z3959 u76 76)⟩,⟨Z811,Z2011,(R u57 Z3011 57),(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4143,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1145 7),Z2385,Z3522⟩,⟨(R u7 Z341 7),(R Z1525 u26 26),Z2647,Z3908⟩,⟨(R Z678 u142 142),Z1852,Z2824,(R Z3977 u124 124)⟩,⟨Z917,Z2056,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4160 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1191,Z2427,Z3610⟩,⟨(R u1 Z401 1),(R u91 Z1597 91),Z2666,Z3925⟩,⟨(R u7 Z719 7),(R u101 Z1890 101),Z2869,(R Z3995 u84 84)⟩,⟨(R (R Z992 u28 28) u148 148),Z2170,(R Z3262 u123 123),Z4095⟩⟩,⟨⟨Z284,(R (R Z1234 u84 84) u96 96),Z2477,Z3670⟩,⟨(R Z519 u27 27),(R u101 (R u65 Z1692 65) 101),Z2753,(R Z3941 u76 76)⟩,⟨Z769,(R u37 Z1913 37),Z2910,Z4013⟩,⟨Z1053,(R u37 Z2291 37),Z3328,(R Z4111 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1112,Z2348,Z3449⟩,⟨(R u71 Z320 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨Z629,Z1813,Z2783,(R Z3965 u96 96)⟩,⟨(R u1 Z825 1),Z2027,(R u57 Z3111 57),(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1163 71),Z2392,Z3550⟩,⟨(R Z360 u136 136),Z1557,Z2651,Z3912⟩,⟨(R (R Z699 u74 74) u94 94),Z1866,Z2833,(R Z3983 u84 84)⟩,⟨(R Z942 u27 27),(R u57 Z2070 57),Z3211,Z4083⟩⟩,⟨⟨⟨Z155,(R (R Z4165 u124 124) u126 126),Z155,Z155⟩,Z1196,Z2437,Z3632⟩,⟨Z444,Z1614,(R (R (R Z2699 u84 84) u114 114) u124 124),Z3929⟩,⟨(R u71 Z733 71),(R u101 Z1896 101),(R (R Z2881 u64 64) u184 184),Z4001⟩,⟨Z1023,(R (R Z2217 u105 105) u123 123),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z4099 u126 126)⟩⟩,⟨⟨Z289,(R u92 (R u91 Z1372 91) 92),Z2484,Z3694⟩,⟨(R Z541 u76 76),Z1724,Z2758,(R Z3947 u76 76)⟩,⟨Z774,(R u101 Z1939 101),(R u57 Z2922 57),(R Z4050 u96 96)⟩,⟨Z1060,(R u101 Z2311 101),Z3372,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4135 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1127 u82 82) u94 94),Z2359,Z3491⟩,⟨(R u71 Z328 71),Z1503,(R Z2616 u179 179),(R Z3896 u76 76)⟩,⟨Z637,Z1831,(R (R Z2805 u114 114) u126 126),Z3969⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2031,(R u57 Z3118 57),(R (R Z4070 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),Z2401,Z3559⟩,⟨(R u71 Z366 71),Z1569,Z2658,Z3916⟩,⟨(R (R Z703 u74 74) u94 94),(R u37 Z1875 37),Z2839,(R Z3987 u84 84)⟩,⟨(R u91 Z961 91),Z2122,(R (R Z3234 u64 64) u191 191),Z4087⟩⟩,⟨⟨Z163,Z1201,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨Z455,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 Z2710 37),(R Z3933 u124 124)⟩,⟨(R u71 Z745 71),(R u101 (R Z1904 u69 69) 101),Z2887,Z4005⟩,⟨Z1034,(R (R Z2222 u105 105) u123 123),Z3318,Z4103⟩⟩,⟨⟨Z293,Z1448,(R u57 Z2490 57),Z3752⟩,⟨Z557,Z1732,Z2765,(R (R Z3951 u76 76) u106 106)⟩,⟨Z778,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z4054⟩,⟨(R Z1075 u69 69),Z2330,Z3384,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4139 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),(R (R Z2380 u106 106) u126 126),Z3505⟩,⟨Z334,Z1514,(R (R Z2642 u113 113) u123 123),(R Z3900 u84 84)⟩,⟨(R Z651 u69 69),(R (R Z1842 u44 44) u164 164),Z2811,Z3973⟩,⟨Z876,Z2051,Z3167,(R Z4074 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4156 u114 114) u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1183,Z2411,Z3602⟩,⟨Z387,(R u91 Z1591 91),Z2662,(R Z3921 u106 106)⟩,⟨(R u7 Z710 7),(R u37 Z1883 37),Z2855,(R Z3991 u84 84)⟩,⟨Z976,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3257,(R Z4091 u114 114)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z1212,Z2471,Z3663⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),(R Z2722 u181 181),Z3937⟩,⟨Z761,(R u37 Z1908 37),Z2896,Z4009⟩,⟨(R Z1047 u5 5),Z2276,Z3323,Z4107⟩⟩,⟨⟨(R u7 Z305 7),Z1456,(R u57 Z2503 57),Z3757⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1762 u106 106) u114 114),Z2769,(R Z3955 u76 76)⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),(R u57 Z3000 57),Z4058⟩,⟨Z1087,Z2339,Z3390,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4128 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1100 u150 150),Z2345,Z3430⟩,⟨(R u7 Z316 7),(R Z1473 u157 157),(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R Z625 u5 5),Z1788,Z2774,(R Z3960 u84 84)⟩,⟨(R u1 Z814 1),Z2022,(R u57 Z3013 57),(R Z4063 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4144 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1146 7),Z2386,Z3524⟩,⟨(R u7 Z342 7),Z1553,Z2648,(R Z3909 u96 96)⟩,⟨Z680,Z1859,Z2829,(R Z3978 u126 126)⟩,⟨Z918,Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1193,Z2430,Z3611⟩,⟨(R Z410 u137 137),(R u91 Z1598 91),Z2667,Z3926⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z2872,(R (R Z3996 u84 84) u124 124)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2191 u44 44) u171 171),(R (R Z3263 u123 123) u125 125),Z4096⟩⟩,⟨⟨Z285,(R u57 Z1253 57),Z2480,Z3689⟩,⟨(R u91 Z531 91),(R u101 (R u65 Z1698 65) 101),Z2754,(R Z3944 u76 76)⟩,⟨Z770,(R u37 Z1915 37),(R u57 Z2919 57),(R Z4014 u124 124)⟩,⟨Z1054,(R u37 Z2294 37),Z3351,(R Z4112 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1123 u82 82) u94 94),Z2349,Z3469⟩,⟨(R u71 Z321 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2594,Z3866⟩,⟨Z631,Z1814,Z2795,Z3966⟩,⟨(R u1 Z830 1),Z2028,(R u57 Z3112 57),(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1167 71),Z2394,Z3551⟩,⟨(R u71 Z362 71),Z1562,Z2654,Z3913⟩,⟨(R Z700 u74 74),Z1867,Z2834,(R (R Z3984 u84 84) u96 96)⟩,⟨(R Z943 u27 27),(R u57 Z2074 57),Z3231,Z4084⟩⟩,⟨⟨⟨Z158,(R Z4166 u124 124),Z158,Z158⟩,Z1197,Z2439,Z3633⟩,⟨Z447,Z1620,Z2700,Z3930⟩,⟨(R u71 Z736 71),(R u101 Z1898 101),(R (R Z2883 u64 64) u184 184),(R Z4002 u96 96)⟩,⟨Z1025,(R Z2218 u105 105),(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z4100 u126 126)⟩⟩,⟨⟨Z290,(R u92 (R u91 Z1373 91) 92),Z2485,Z3696⟩,⟨Z547,Z1726,Z2760,(R Z3948 u76 76)⟩,⟨Z775,(R u101 Z1940 101),(R u57 Z2923 57),Z4051⟩,⟨Z1064,(R u101 Z2317 101),Z3373,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4136 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1128 u82 82) u94 94),Z2370,Z3496⟩,⟨(R u71 Z331 71),Z1504,(R Z2618 u179 179),Z3897⟩,⟨Z641,Z1834,Z2806,Z3970⟩,⟨Z865,Z2033,(R u57 Z3123 57),(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4153 u114 114),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u71 Z1174 71),Z2404,Z3560⟩,⟨(R u71 Z368 71),(R Z1578 u27 27),Z2659,Z3918⟩,⟨(R (R Z704 u74 74) u94 94),(R u37 Z1876 37),Z2841,(R Z3988 u84 84)⟩,⟨(R Z966 u84 84),Z2124,(R (R Z3235 u64 64) u191 191),Z4088⟩⟩,⟨⟨Z164,Z1202,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨Z458,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2712 37),(R Z3934 u124 124)⟩,⟨(R u71 Z746 71),Z1905,Z2890,Z4006⟩,⟨Z1041,Z2254,Z3319,Z4104⟩⟩,⟨⟨(R Z295 u69 69),Z1449,(R u57 Z2493 57),Z3753⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1735,Z2766,(R Z3952 u76 76)⟩,⟨Z780,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z4055⟩,⟨Z1076,Z2332,Z3385,(R Z4120 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1137 7),(R (R Z2381 u106 106) u126 126),Z3506⟩,⟨(R u7 Z335 7),Z1515,(R Z2643 u113 113),Z3901⟩,⟨Z652,(R (R Z1843 u44 44) u164 164),Z2815,(R Z3974 u114 114)⟩,⟨Z877,Z2052,Z3168,(R Z4075 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4157 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1184,Z2414,Z3604⟩,⟨(R u1 Z389 1),(R u91 Z1592 91),Z2663,(R Z3922 u106 106)⟩,⟨(R u7 Z713 7),(R u37 Z1885 37),Z2859,(R Z3992 u84 84)⟩,⟨Z982,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125),(R Z4092 u114 114)⟩⟩,⟨⟨Z247,Z1224,Z2473,Z3665⟩,⟨Z494,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3938⟩,⟨Z764,(R u37 Z1909 37),Z2906,Z4010⟩,⟨(R Z1049 u5 5),(R u37 Z2278 37),Z3324,(R Z4108 u114 114)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1469 u157 157),(R u57 Z2506 57),Z3810⟩,⟨Z599,(R (R Z1763 u106 106) u114 114),Z2770,(R Z3956 u76 76)⟩,⟨(R (R Z807 u76 76) u96 96),(R u101 (R u71 Z1997 71) 101),(R u57 Z3001 57),(R Z4059 u114 114)⟩,⟨Z1089,Z2340,Z3415,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287636 ok2287636)
