import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1708305 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737416622121) (lf 108203214782563847118569510) (lf 126457259802696)) (node (lf 1946361877) (lf 103916399599773) (lf 679987) (lf 1946361877)) (node (lf 4228112411) (lf 119311039013063) (lf 3244315) (lf 4228112411)) (node (lf 30239321546787) (lf 6107586587) (lf 3359079) (lf 30239321546787))) (node (node (lf 13221798021) (lf 12953460909) (lf 1908937) (lf 13221798021)) (node (lf 10256632915856673923090) (lf 96114251522628260181950494) (lf 208915800211564) (lf 10256632915856673923090)) (node (lf 18143888220177) (lf 15906513101) (lf 3309873) (lf 18143888220177)) (node (lf 1384489) (lf 123160135155916) (lf 3449251) (lf 1384489))) (node (node (lf 95118293082253) (lf 1499191) (lf 15906480301) (lf 95118293082253)) (node (lf 84628054252200188107194376) (lf 140200551833759) (lf 70927023611969) (lf 84628054252200188107194376)) (node (lf 106113677893777) (lf 1522266157846519826) (lf 3277119) (lf 106113677893777)) (node (lf 129205167038635) (lf 140202699612319) (lf 3539327) (lf 129205167038635))) (node (node (lf 11879456905) (lf 31339772715033) (lf 15638077617) (lf 11879456905)) (node (lf 120409073885339) (lf 106115489988768) (lf 3211535) (lf 120409073885339)) (node (lf 2751766563) (lf 48934106505241) (lf 3424599) (lf 2751766563)) (node (lf 1433647) (lf 1013431976714764448) (lf 1376296) (lf 1433647)))) (node (node (node (lf 1335429) (lf 35737416572945) (lf 130857454854310) (lf 2080894)) (node (lf 86321931657363) (lf 35738356244535) (lf 8523800631) (lf 86321931657363)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 3309863) (lf 12819112095)) (node (lf 56628540153895) (lf 122060556427418) (lf 3506535) (lf 56628540153895))) (node (node (lf 40134926016521) (lf 11879653521) (lf 1925227) (lf 40134926016521)) (node (lf 100615985488019) (lf 140200686117051) (lf 2089087) (lf 100615985488019)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 3473717) (lf 53328528777233)) (node (lf 89464347826477860678582280) (lf 53332690034775) (lf 3391869) (lf 89464347826477860678582280))) (node (node (lf 253969) (lf 93696104730989123407757334) (lf 69826438291503) (lf 253969)) (node (lf 119307817394313) (lf 1581121) (lf 3227907) (lf 119307817394313)) (node (lf 123705863905425) (lf 103367511405016791359471638) (lf 3440961) (lf 123705863905425)) (node (lf 11068262641749675245580) (lf 1144036915530088606) (lf 105563317338136) (lf 11068262641749675245580))) (node (node (lf 14027202705) (lf 35737953443865) (lf 130857723101360) (lf 14027202705)) (node (lf 1286173) (lf 13691822212) (lf 3326223) (lf 1286173)) (node (lf 24741763391493) (lf 14564384969) (lf 3244381) (lf 24741763391493)) (node (lf 3154468903) (lf 843875) (lf 102266795671606) (lf 3154468903)))) (node (node (node (lf 2483101701) (lf 11879702701) (lf 7047274537) (lf 139653412798566)) (node (lf 1237015) (lf 35738356211759) (lf 13798732086115580952630) (lf 1237015)) (node (lf 14966579355) (lf 876635) (lf 3457321) (lf 14966579355)) (node (lf 100617059377319) (lf 6241869853) (lf 3309935) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 483379) (lf 130857723322538) (lf 92919001325701)) (node (lf 963857191877664914) (lf 140200686117039) (lf 115457101795695841518534718) (lf 963857191877664914)) (node (lf 53330676293649) (lf 15101206733) (lf 3408183) (lf 53330676293649)) (node (lf 8560081976655523119240) (lf 69825364451415) (lf 3506557) (lf 8560081976655523119240))) (node (node (lf 11678236816) (lf 12752183446) (lf 17114718443) (lf 11678236816)) (node (lf 972865490711134344) (lf 11806492703664705568816) (lf 3326211) (lf 972865490711134344)) (node (lf 2617548835) (lf 119311441649815) (lf 3490121) (lf 2617548835)) (node (lf 103915728511147) (lf 70925010313305) (lf 139648178307096) (lf 103915728511147))) (node (node (lf 1812127763) (lf 11585104749883086422042) (lf 974947) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 14362935495) (lf 3227927) (lf 8117288054694580748428)) (node (lf 3020201989) (lf 14564270233) (lf 3408225) (lf 3020201989)) (node (lf 16040468655) (lf 1603340847951921220) (lf 126456051843126) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 106114751766697) (lf 15638257865) (lf 11074084997)) (node (lf 47830836387863) (lf 69823350956063) (lf 1007707) (lf 47830836387863)) (node (lf 1318945) (lf 15705260236) (lf 3457325) (lf 1318945)) (node (lf 127005875364007) (lf 6241755165) (lf 3391859) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 169328549183524) (lf 893005) (lf 110512261243017)) (node (lf 84626873552489231146975240) (lf 140200551866551) (lf 17114579134) (lf 84626873552489231146975240)) (node (lf 106113677910169) (lf 15101206673) (lf 3522871) (lf 106113677910169)) (node (lf 10994736874783114616866) (lf 140202833862871) (lf 3408255) (lf 10994736874783114616866))) (node (node (lf 5435957257) (lf 3825655849) (lf 140203773452463) (lf 5435957257)) (node (lf 87421711769747) (lf 106115624304816) (lf 3514795) (lf 87421711769747)) (node (lf 11476983971) (lf 122060220711062) (lf 3342667) (lf 11476983971)) (node (lf 130303739076749) (lf 123710025179345) (lf 94569274638376) (lf 130303739076749))) (node (node (lf 84672462880915) (lf 103366643761306) (lf 1007699) (lf 84672462880915)) (node (lf 8117414157133615890572) (lf 44535120453641) (lf 3424537) (lf 8117414157133615890572)) (node (lf 95119098552453) (lf 6241869907) (lf 3391845) (lf 95119098552453)) (node (lf 16040452263) (lf 1892455) (lf 1572928) (lf 16040452263))))) (node (node (node (node (lf 286739) (lf 35737416605737) (lf 108203214782563297027211302) (lf 1753174)) (node (lf 1677893637) (lf 106115557073053) (lf 13651140118577370775602) (lf 1677893637)) (node (lf 4228112407) (lf 119310502125705) (lf 3277083) (lf 4228112407)) (node (lf 56627600613411) (lf 14967087323) (lf 3408231) (lf 56627600613411))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 1908905) (lf 7231862348606289805445)) (node (lf 100615582834835) (lf 106115691405495) (lf 208915800211548) (lf 100615582834835)) (node (lf 35736342732825) (lf 14832738501) (lf 3375413) (lf 35736342732825)) (node (lf 26940786663461) (lf 123160135155868) (lf 3187075) (lf 26940786663461))) (node (node (lf 112710479126669) (lf 93696104730989123407855654) (lf 130307833036972) (lf 112710479126669)) (node (lf 119307280507029) (lf 7084410014100092207262) (lf 8657838145) (lf 119307280507029)) (node (lf 123705863938193) (lf 1761367) (lf 3350935) (lf 123705863938193)) (node (lf 1053937981860438178) (lf 140202699579551) (lf 92369177608216) (lf 1053937981860438178))) (node (node (lf 14026940553) (lf 4362543145) (lf 130857723298000) (lf 14026940553)) (node (lf 102815008776339) (lf 1613893) (lf 3244303) (lf 102815008776339)) (node (lf 3020202019) (lf 53332287234073) (lf 3473751) (lf 3020202019)) (node (lf 3288719403) (lf 1013431976714698912) (lf 126455112319016) (lf 3288719403)))) (node (node (node (lf 1335443) (lf 11215841098488869093392) (lf 127558852591782) (lf 126458199326806)) (node (lf 86321931657349) (lf 35738356244527) (lf 7986798679) (lf 86321931657349)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 3375401) (lf 14966595743)) (node (lf 56628540137507) (lf 1810525) (lf 3539303) (lf 56628540137507))) (node (node (lf 40134926082057) (lf 12953460881) (lf 7449976939) (lf 40134926082057)) (node (lf 118209782145171) (lf 106115691372719) (lf 115457138711704186634747998) (lf 118209782145171)) (node (lf 53330676293661) (lf 53331750395977) (lf 3506485) (lf 53330676293661)) (node (lf 89464347826477860678565896) (lf 69825498701915) (lf 3416479) (lf 89464347826477860678565896))) (node (node (lf 148437157003280) (lf 105015642742935) (lf 1648378493627318318) (lf 148437157003280)) (node (lf 720660063086346376) (lf 35738356162593) (lf 3252619) (lf 720660063086346376)) (node (lf 123708011454617) (lf 103367511432038939215052822) (lf 3522881) (lf 123708011454617)) (node (lf 11068532859376786292772) (lf 1843297) (lf 1245208) (lf 11068532859376786292772))) (node (node (lf 7674638256168252833928) (lf 1531963) (lf 130857454665904) (lf 7674638256168252833928)) (node (lf 10478164982626875818004) (lf 1630279) (lf 3178773) (lf 10478164982626875818004)) (node (lf 3020234789) (lf 14564384921) (lf 3277149) (lf 3020234789)) (node (lf 7449468967) (lf 876643) (lf 105565330604086) (lf 7449468967)))) (node (node (node (lf 1409392645) (lf 106114751783081) (lf 57731273269289) (lf 1409392645)) (node (lf 30238247673875) (lf 35738356211743) (lf 1900760) (lf 30238247673875)) (node (lf 12819095703) (lf 181426532859980) (lf 3522857) (lf 12819095703)) (node (lf 127005338443943) (lf 6510321741) (lf 3342703) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 417827) (lf 1941613) (lf 92919001391241)) (node (lf 1253401) (lf 140200686117023) (lf 140203773386943) (lf 1253401)) (node (lf 87046200935750735069642768) (lf 14027432081) (lf 3424567) (lf 87046200935750735069642768)) (node (lf 1044928033423917192) (lf 52232909938719) (lf 3539325) (lf 1044928033423917192))) (node (node (lf 1187857) (lf 12282282134) (lf 17114718439) (lf 1187857)) (node (lf 972865490711117960) (lf 11806492703664705568800) (lf 3350935) (lf 972865490711117960)) (node (lf 2885984291) (lf 122060287959238) (lf 3195211) (lf 2885984291)) (node (lf 103915460059301) (lf 106390194929471084095537232) (lf 92369446043676) (lf 103915460059301))) (node (node (lf 5570256915) (lf 105015911211163) (lf 974931) (lf 5570256915)) (node (lf 8117414157133615939732) (lf 15436677319) (lf 3277079) (lf 8117414157133615939732)) (node (lf 368677) (lf 1008925627905540248) (lf 3490145) (lf 368677)) (node (lf 11745452199) (lf 1603340847951921188) (lf 139650191573046) (lf 11745452199)))) (node (node (node (lf 13221568645) (lf 97318390276241) (lf 15638257833) (lf 13221568645)) (node (lf 47832447000599) (lf 34638576148511) (lf 1007675) (lf 47832447000599)) (node (lf 35736342749213) (lf 7315529805) (lf 3522861) (lf 35736342749213)) (node (lf 819750800968704162) (lf 12839366271999406604316) (lf 3539315) (lf 819750800968704162))) (node (node (lf 900803498022609028) (lf 169328549183508) (lf 892973) (lf 900803498022609028)) (node (lf 84628054252200188107210772) (lf 140200551866543) (lf 140203706269886) (lf 84628054252200188107210772)) (node (lf 123708011454623) (lf 1008921229187940496) (lf 3359035) (lf 123708011454623)) (node (lf 10994736881380318601250) (lf 123710025162911) (lf 3441023) (lf 10994736881380318601250))) (node (node (lf 3288604689) (lf 3825655833) (lf 1144045712696983726) (lf 3288604689)) (node (lf 102815008792731) (lf 106115624304800) (lf 3547567) (lf 102815008792731)) (node (lf 93469629776035) (lf 1777753) (lf 3227987) (lf 93469629776035)) (node (lf 6936768500368374268044) (lf 123710025179297) (lf 100066832859176) (lf 6936768500368374268044))) (node (node (lf 1220629) (lf 104466155389082) (lf 1007667) (lf 1220629)) (node (lf 1302559) (lf 48933166948361) (lf 3490073) (lf 1302559)) (node (lf 92370051022980) (lf 6241869851) (lf 3424613) (lf 92370051022980)) (node (lf 16040583343) (lf 108203214782563847118798918) (lf 123158187999296) (lf 16040583343))))) (node (node (node (node (lf 141839281831940) (lf 26941055115281) (lf 128108608413863) (lf 1835104)) (node (lf 1946329093) (lf 103916332482716) (lf 8523800679) (lf 1946329093)) (node (lf 6375596055) (lf 128106595147913) (lf 3490077) (lf 6375596055)) (node (lf 30239724216359) (lf 14832853147) (lf 3424615) (lf 30239724216359))) (node (node (lf 1122313) (lf 106114751733905) (lf 15638012073) (lf 1122313)) (node (lf 100615985504407) (lf 106115691405487) (lf 208915397443676) (lf 100615985504407)) (node (lf 53328528777241) (lf 15906480325) (lf 3391797) (lf 53328528777241)) (node (lf 89464347826477860678582308) (lf 123160135041180) (lf 3219847) (lf 89464347826477860678582308))) (node (node (lf 95118293049477) (lf 93696104730989123407855638) (lf 1957999) (lf 95118293049477)) (node (lf 119307817394327) (lf 9371810785588483047582) (lf 3162371) (lf 119307817394327)) (node (lf 123708011454621) (lf 103367511432038939215151174) (lf 3375425) (lf 123708011454621)) (node (lf 1417261) (lf 1008928926708973726) (lf 100065759117336) (lf 1417261))) (node (node (lf 11879587985) (lf 4362543129) (lf 130857723297968) (lf 11879587985)) (node (lf 120409073868947) (lf 5167980613) (lf 3260687) (lf 120409073868947)) (node (lf 303139) (lf 123709622509769) (lf 3490135) (lf 303139)) (node (lf 3288719399) (lf 1013431976446263456) (lf 105564659515436) (lf 3288719399)))) (node (node (node (lf 10872832132) (lf 97318524526761) (lf 1908841) (lf 139652339056726)) (node (lf 83572884127876) (lf 35738356244511) (lf 7986798647) (lf 83572884127876)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 3408169) (lf 10671579287)) (node (lf 10847144912193109418018) (lf 6510321755) (lf 3211631) (lf 10847144912193109418018))) (node (node (lf 9740205152083120300036) (lf 7084346957107568115856) (lf 7315742763) (lf 9740205152083120300036)) (node (lf 118209782210711) (lf 106115691372703) (lf 115457138711704186634747966) (lf 118209782210711)) (node (lf 35736342700049) (lf 53331750363153) (lf 3522869) (lf 35736342700049)) (node (lf 792726454291169416) (lf 69825498701911) (lf 3441021) (lf 792726454291169416))) (node (node (lf 1302673) (lf 104465886920854) (lf 1648386740300103726) (lf 1302673)) (node (lf 972865490711134356) (lf 70922862583841) (lf 3285391) (lf 972865490711134356)) (node (lf 123708011454609) (lf 122610110881991) (lf 3547567) (lf 123708011454609)) (node (lf 11068532859376786243596) (lf 70925010329693) (lf 123155503644696) (lf 11068532859376786243596))) (node (node (lf 1204243) (lf 11585104751532957909034) (lf 129757943038128) (lf 1204243)) (node (lf 121506840682651) (lf 56630687899719) (lf 3227925) (lf 121506840682651)) (node (lf 2751766533) (lf 15101272265) (lf 3318163) (lf 2751766533)) (node (lf 11879702695) (lf 7181492323) (lf 1490998) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 11879702697) (lf 7047028777) (lf 2483200005)) (node (lf 47830433718291) (lf 69823350956087) (lf 1040507) (lf 47830433718291)) (node (lf 14966579351) (lf 1794253) (lf 3195179) (lf 14966579351)) (node (lf 127005875314855) (lf 53332555702301) (lf 3482023) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 417811) (lf 893035) (lf 110511187435657)) (node (lf 18143619768341) (lf 105015911309487) (lf 17114710238) (lf 18143619768341)) (node (lf 106113677910173) (lf 15101206729) (lf 3473719) (lf 106113677910173)) (node (lf 1044931881915957384) (lf 69825364418591) (lf 3359103) (lf 1044931881915957384))) (node (node (lf 2214731785) (lf 104465886920854) (lf 16040911023) (lf 2214731785)) (node (lf 32437673631771) (lf 11806492703664705503264) (lf 3449251) (lf 32437673631771)) (node (lf 2886000675) (lf 122060287959190) (lf 3244363) (lf 2886000675)) (node (lf 130303739125925) (lf 106390194929471084095537184) (lf 1277980) (lf 130303739125925))) (node (node (lf 10134659219) (lf 104466222637226) (lf 974899) (lf 10134659219)) (node (lf 8117414157133615939724) (lf 15436792007) (lf 3375385) (lf 8117414157133615939724)) (node (lf 303109) (lf 1794139) (lf 3514795) (lf 303109)) (node (lf 12819226795) (lf 1603338648525766692) (lf 1523770) (lf 12819226795)))) (node (node (node (lf 10000375941) (lf 11879686313) (lf 15638257865) (lf 10000375941)) (node (lf 47830836371475) (lf 69823216705591) (lf 8523833403) (lf 47830836371475)) (node (lf 35736342749209) (lf 7315497029) (lf 3178801) (lf 35736342749209)) (node (lf 1035923583082487970) (lf 123709890977949) (lf 3228023) (lf 1035923583082487970))) (node (node (lf 900812294652502148) (lf 169328146415636) (lf 7315497005) (lf 900812294652502148)) (node (lf 84628054252196339615170568) (lf 140200551866527) (lf 8658083937) (lf 84628054252196339615170568)) (node (lf 88521223381137) (lf 6107619411) (lf 3391803) (lf 88521223381137)) (node (lf 102816082665643) (lf 140202833862815) (lf 3473791) (lf 102816082665643))) (node (node (lf 10805715085) (lf 35737953558569) (lf 16040960209) (lf 10805715085)) (node (lf 120407194837147) (lf 869299194305052832) (lf 3178761) (lf 120407194837147)) (node (lf 1351717) (lf 53332287348809) (lf 3359063) (lf 1351717)) (node (lf 8707709976289488486540) (lf 123709622460577) (lf 105564391079976) (lf 8707709976289488486540))) (node (node (lf 1677893651) (lf 106115557187757) (lf 811091) (lf 1677893651)) (node (lf 2214846491) (lf 99135754527527676485877828) (lf 3522841) (lf 2214846491)) (node (lf 94569074278532) (lf 8255168603) (lf 3457381) (lf 94569074278532)) (node (lf 1450033) (lf 108203214782563847118798886) (lf 139650862661696) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 35737416605713) (lf 130857454854342) (lf 1884262)) (node (lf 10182728842672787832836) (lf 1564735) (lf 8523800663) (lf 10182728842672787832836)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 3178785) (lf 10805829783)) (node (lf 56628003282983) (lf 14967070875) (lf 3457383) (lf 56628003282983))) (node (node (lf 40134925950981) (lf 12953460905) (lf 15638012073) (lf 40134925950981)) (node (lf 118209782161559) (lf 106115691405471) (lf 208915800096860) (lf 118209782161559)) (node (lf 35736342732817) (lf 15906611405) (lf 3424565) (lf 35736342732817)) (node (lf 89464347826474012186542088) (lf 1826911) (lf 3375485) (lf 89464347826474012186542088))) (node (node (lf 112711552966797) (lf 93696104703966975552176150) (lf 69826438324327) (lf 112711552966797)) (node (lf 119307280507017) (lf 9371806279240076607646) (lf 3195139) (lf 119307280507017)) (node (lf 106113677861009) (lf 103367511432038939215151126) (lf 3408193) (lf 106113677861009)) (node (lf 59926672416811) (lf 1144037465621479582) (lf 102264782405656) (lf 59926672416811))) (node (node (lf 14027071633) (lf 3825541145) (lf 1071986469257216176) (lf 14027071633)) (node (lf 981871590655615122) (lf 4899512325) (lf 3293455) (lf 981871590655615122)) (node (lf 3020234789) (lf 15101272279) (lf 3539287) (lf 3020234789)) (node (lf 7449485359) (lf 1013430876934635680) (lf 1409068) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 106114751783085) (lf 7047274569) (lf 139653010145376)) (node (lf 85771907383428) (lf 69823350956091) (lf 7986667575) (lf 85771907383428)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 3424553) (lf 12819095707)) (node (lf 100616656707747) (lf 53332555816989) (lf 3285391) (lf 100616656707747))) (node (node (lf 92918464454789) (lf 450611) (lf 16040960235) (lf 92918464454789)) (node (lf 819742003801809042) (lf 140200686117047) (lf 115457138711704186634616894) (lf 819742003801809042)) (node (lf 53330676293657) (lf 14027432137) (lf 3359031) (lf 53330676293657)) (node (lf 1044931881915957412) (lf 53332690001951) (lf 3473789) (lf 1044931881915957412))) (node (node (lf 1433745) (lf 12752183462) (lf 16040943847) (lf 1433745)) (node (lf 972861642219094152) (lf 11806208975238511067168) (lf 3293443) (lf 972861642219094152)) (node (lf 8265006124671624741008) (lf 122610110881943) (lf 3408201) (lf 8265006124671624741008)) (node (lf 97318390292645) (lf 53332690051105) (lf 126454038577176) (lf 97318390292645))) (node (node (lf 1812111379) (lf 11585104751532957909018) (lf 1007735) (lf 1812111379)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 3211543) (lf 6936696433977169445004)) (node (lf 335909) (lf 15101272217) (lf 3375457) (lf 335909)) (node (lf 12819243183) (lf 7315431461) (lf 117659958689846) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 12953460911) (lf 1908967) (lf 10000343173)) (node (lf 30238650343447) (lf 69823350956079) (lf 1007723) (lf 30238650343447)) (node (lf 14966841503) (lf 1925339) (lf 3244331) (lf 14966841503)) (node (lf 127005875298467) (lf 6510321693) (lf 3359091) (lf 127005875298467))) (node (node (lf 110512261177481) (lf 3959873587) (lf 7315742765) (lf 110512261177481)) (node (lf 48930482233365) (lf 105015911309471) (lf 17114710206) (lf 48930482233365)) (node (lf 123705863954589) (lf 14027399313) (lf 3506487) (lf 123705863954589)) (node (lf 1044931881915941000) (lf 140202833862875) (lf 3383707) (lf 1044931881915941000))) (node (node (lf 3288473609) (lf 4362543159) (lf 17114718383) (lf 3288473609)) (node (lf 10404368998033204142098) (lf 11806492703664302850080) (lf 3482023) (lf 10404368998033204142098)) (node (lf 11208532131) (lf 118761685827734) (lf 3260747) (lf 11208532131)) (node (lf 130304812884133) (lf 106390194929471083827036192) (lf 117658213859356) (lf 130304812884133))) (node (node (lf 10403111059) (lf 104466222637210) (lf 1007715) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 40136939708425) (lf 3408153) (lf 8117414155484147122316)) (node (lf 95119098552483) (lf 6376104027) (lf 3375461) (lf 95119098552483)) (node (lf 12819226791) (lf 1603340847951675428) (lf 117660227125306) (lf 12819226791)))) (node (node (node (lf 11074183301) (lf 106114751766673) (lf 15638257833) (lf 11074183301)) (node (lf 47832446984211) (lf 69823216672815) (lf 8255266875) (lf 47832446984211)) (node (lf 53330676293663) (lf 7315628109) (lf 3211569) (lf 53330676293663)) (node (lf 1035927981531652258) (lf 123709890863261) (lf 3252619) (lf 1035927981531652258))) (node (node (lf 95117487743109) (lf 169328549068820) (lf 15906726061) (lf 95117487743109)) (node (lf 84628054252200188107210760) (lf 140200551833775) (lf 8658083905) (lf 84628054252200188107210760)) (node (lf 106113677893785) (lf 5839151123) (lf 3522875) (lf 106113677893785)) (node (lf 102815948431523) (lf 140202699612375) (lf 3506559) (lf 102815948431523))) (node (node (lf 10805715081) (lf 35737953558553) (lf 16040927409) (lf 10805715081)) (node (lf 102814874558611) (lf 106115624206496) (lf 3162383) (lf 102814874558611)) (node (lf 24741763391523) (lf 53332287348761) (lf 3408215) (lf 24741763391523)) (node (lf 8707709976289488437388) (lf 1013431976714764496) (lf 109962437656616) (lf 8707709976289488437388))) (node (node (lf 1946329107) (lf 106115557187741) (lf 811059) (lf 1946329107)) (node (lf 6375612447) (lf 99135754527523827993837576) (lf 3195163) (lf 6375612447)) (node (lf 1368103) (lf 6376087579) (lf 3539301) (lf 1368103)) (node (lf 35737416622125) (lf 108203214755541699262988326) (lf 1638472) (lf 35737416622125))))))
set_option maxRecDepth 524288 in
private def p1708305 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x184c298459d857209ea2cdc233046a132a2ccc02f00d516560b785d28b0f08bc12240e581ca00322bac1c1063115b626584390aa915960ee8543887e0c62282c2810a0913462a184d0809715b402540058ada0012248c59f09210d062cf834089e3167c27844ed8b3e13b22a6c5a50d35131e2d284c689bf168c26f45138a9a144a28dc54d0a35138e2d584e28a7b16ac29e455b8aea15922a8c5750aa1139e2ca85868923167424844838b36120a271c59909050d062ad83408097139c02544df89be012a267c4e300950016267800489a31344002470985021c2237fc25b0dfd0b1e02682c68d4f0a04353462f882218ba22ac4250e1d106e20d84548e5f0fa41fe4675855e0b7a326c3b907c11396272804a8bef026c2fb44c7898e00122dbc189034d165e04883568a7f153429f458d84de148c29dc5b70a750f7e032867486cb0ee419a836507bd154e2db85968423088c10880508a0300d432644c981ae0014264850086270c4c22585530b4a1632396c1fb00a11cae05682508c8f093c0c886468e530e0c25c47278502070413a472588a212da329c16f0b850b7613f82dd055209fc32986b08e47114c23245078096137c2d185068b1f125425144e58b1e1392390c22f0d950e161c282768c9b0cdc326471f892a12ba16ec2a905b91c7620c845308d51c6e28881a48d1b094412780a50d19149e24a85268e3311ac2368327085e0c6238bc13f02960e8a38ac01f011d1c4e15682ab00a11166117864e874b0afc16080508327064c22c840887470e9418a83a28b4302441aa45278a4e1684251471181220e9c1aa445583261154204470f845200dc0da423d846208f2386c453083210221d4c33d07520d12385c495097a12ba384c5050d4e04f407c44c58b461314002470783ca090a382c09106911c0e1b8842700720c3a380c453080d1bfe11780810de11bf6308848d0be51bee306848f0be51be61b383548def160428546f589361bce1cb84a28ab3156418946f18476149405c46db8c560b4a363c3e908221b1c36d83f28ddf108434546ed81821bae292823a8213094c12881f702111ba62be83f2859f097c1448237059e18ac33e46e788421b961b684928dc708bc11c46e1812e024c31246d582fe094a337c265047d14463378510831f063c31a467d8136123c122467785da0ffa107c21f041e01422bec67d0af913f61b186d489f719dc27d44db89b613f22fec2650bf91386270804a8dbf149406044d789ae144236ec195049d189e0d5850f8c4e143a055c0ab04a515562aa83128db715e428646d9814e0d5a36bc33107cd1b56092802b018115ae212846c8aaf063c12744cd8ad60c4c26685568da7011c0ef46d18aea13ea27cc62709f11b3e118864e8d9b029c12946cb891a062412142c7809e087c16382de8c930a0c16c82e105661922364c3f308ee1282363c41103120692362c1890826069a361c2df077a1ac2360c4c3025e16a4250455d8b6e15722a0c147044a0b7a150c04b054213942c785408d7f019402844eb800a021c26285a309d51af622784068d77052c1f346b982ba08e235bc29505a116d62da85b70a451ad610a80508d67065420546b18456085c02846af866e01420f8c06503e20142356c23104711aae24a84a08b4316842d646a988ea11ec25746a780821412352c47708f60fd4351c62104711a860fc81f103691a7e23d84a28a0b1414028869d81b60adc13b4505837a141234dc5530625141615a827489b31364282469985760af40284697877212e2153c1bf04f10a9615282a68d2b0eb42574693857209420e6c4270d1507260e481cd085a06ea348c2b1056601420abc1b502ae06da347c2a304a11a360c880508d170dc424946898cd20b5a343c2d70cd208fa342c21d036d1a0e22984b68d03125421d84a08cff126c251467d8b2a16ba33dc18f04a519e615784b6854f0a9c0284673832219ca33bc5750b6119d60f7810982120142339c2ab049919c61098191036919be26b85288a33165428c466d842601422bcc5ab0af119ae0db81b502ae05f227fc5a509fd179610e82270bc919a630985468a2b169428a4667866a0c322bdc5a10af5199632c856e8cc718a428546618222039a32fc0bb0a5f14bc2db84f48cbb012c18984e10b4a154a32dc115097118d61278253022602c22d4c63505ad15ce2ba85728ae30f542d485ab0ae116162d085848a73136c29c46598b6e16d232bc5bb0a67168429946518b7615862d085608a5b136c29645258a4a16ac27b46198c32195432882de8c330abc30c45978b2e120a32ac22702720b7a329c0db04ed13a602081de89a7012c26984e88ca3051c028464f82ce08e2326c04100d5192e0b982388c93050402846478276053402846198566089c02880330c31191611480330369190e11782428c8308c431fc16f047118f611884a5047618ee26a85ac8c7308c411d463785a618d62a386338b5616a2318c33907c518be24683e902d606241f983fd0c5b15dc2c0c5b70b0118ae2a286298b6e14ba313c5a10a911896002804b098e169427044cb800a132626584c88c470fcc310c5290c3f16542be461d845e08ea2a5c4db0a95186e00283130992167c2aa4619836a06dc0ab819e89ab135429346178936128230ac339045211aa309c5ab0a4904de0a1813700a1) (q (ReplayFast.packedGroup 6 0x4343d783030bf91ebe1b483cb0b9617ac2f982af101117ce21384b9049e09440608195022a014417a80b1078a00dc003831505d20cdc18545eb8b9604342f987f30bd504362e5880d0952172c181880880ef01dc08643038606093c22a87128607089c181842703221ffc19b87ae90370db43024819890a0a5c22484ac902f06542c64303884e124c0ca87ad060606d240ac3a500a2196e32d825090270c9423647f3884e124c1b482b1044e20043578037066e1fcc17a830b08da00844074811884e1b92407c32505d117ce12d85f2901b096c2f6480b832a1e92404c2650bf1201e15182d8900b1ffc1294803855e093c16f819102690ac615887f788ae12da3d7c71300a21ebc16f45eb84ca1fdc2f5480180a21a4416f810b09711ffe236846b03f21ff6217845a8ff718cc34047f98b9618141af86028fef096c2e447f5884e00e40db47f3884e189601b81b68a0704c4165826d02a6078c312449f89ca140c32e80d7093e09ba086c10d01611fc61db84b88fdf065c1294017819a005c06845dd8fde177413285c28fdf098c13385c88e2b1c542ee82570bb51c5613182590bd5006e00d82e882f7001c005817a8367107c0ca86b30812094c12781fb022601440d987ef0146029c01982f1036a0dc41ef871501a506ce0d7806103651fbe20f81950d66093c20481fb04a6044c02884930b1b094c1a8858d0c6a06cc0da80070016086c0be47ed8102172a3f5c3970ae11fa624a86f28e730994169458d86060bc22c2c2ed090e0d741d6858508ee11f439c41f58b1a08e20adc1f503ee056a3f3c2af05b11f9624b843509411f8e37486808f870e443e1407f80fe08ea3f0c23908fe0fd23efc165099504d60a081348fbb08743694135826a0142357c71d00b21aba3edc3b90969016622984b5022e12da02ac05900aa0f5a06ec0dd07111f5e26182910526134c26f851d0fae0e341c9855904161f6624b843709411f5e26f851d0946129c24b84990cba10f410547d5825e130c16b46b7897e1ada3e9c22f0912125404d867d0b4614c429980810c6616ec35584a30e3e12b41bb831f085613323e8c4db017d1f3e246809b06c20bb43328349090211f4123878507fd199624685670ac614e4273824708fe0ffa32bc4170e010f56257866507a90926256865704911f360c482950912097432185310c261dea0d1c22f04ba152c296853903460b42398c4890816101c0bf84450e62190a177c2ef0f97107438047c986de1f123ddc36b09250ea624c83a90f76128a3e3c41f09251f1621184928f87126425147c18946128418f838d0aa9068e12181a304710f3e24a85310a6618cc2dd84a3079e1c7a17bc48d03121b1417b83fe8f7f105c24947bd841204c416b47bb8c66157a0b4c44502d11ee6132808102461b7c33747b78cde08e43dac0830b351ece27084cf098e166c03e823a8f63117c33c47af820e09423d3c141026a1c4c3d347ad883e1aca361c2af09720f6c36146a5855e0fde25c834f04a106a6131816f07ee1a940d445718ae2128a385c6590e151eae1c584a28f530eb41d782a0860b0c140a380d08f271e4c1a547a7841e0b6232fc65f0b0d1e5e3cb875a8f3714dc299855b0b761e6a3d2c2f506d20bca3d1c35108151e86173859a8f3f0d1423e83fa8f3b026c1af867d09020d1a27ec08109f91d060b787408f370d1c23c86948f330bb41fd47978cd208ea3bdc22f0c7d16161fd85890b0a156c2dd834508f205a2336c7970ef61c4c09a866d05b11e5e0a0822505c114be123852f01791e562a9852289eb0d1c27a80ba8f27156c2c446278c4e0b5a3c8c27b04ea09fc073478f85261a1e08f82d2811f0344067813d011d03060fb81f9096d0046041868705ae0044060478b83e61e2a3c6c0df04ed1e2e0ac81c28d6b08a435a475b89821d6a323c64705bd1e26117829504891e1e1b383b906a51e1627385348f070cf419f861a87670d241a5833f099602662aa83b3099d025604c80950c491e062d484a682bf09840af46e185060b822d7c261091a06241fe84450eae090a102c73d087606a630f85af094105a624383ad0955057e0158413091a0624362815f048e06a40b482050dc11cf621d873c8eff0cd41b683e68c9b0d9c326477d84c209a42f5477b8e260b6a3bcc44508c51dde1d3871e81fb0a3407e82d28eeb07ac0f381a481fb03f4137418d831a069a3b9c44707f50a6e11b809705351dc623e83fe8edf114425a476d82fe093a3b5c201052e0b423b4c2090cb91d9e11b86ca8ecb082409682d6899b13341cd4763855e09423b0c12d099d1d7e023832885370a6c122475d874e12ba3adc12f05a51d6619883e28eaf0a1c25b47558b3615523a9c20105160b423a8c15504e11d3e00580b08e9b0a1c22284b68e970b8416d82ad041d1d261a882528e8f14440d546898d1218e23a2c4e70a511d0e14b8299099d1d061f4841107e5153e17f83f50af2153a39fc49d051e1a5239ec16b07e513d62ae84f48e77127434a4739895619441a24695890e1a5239bc48d0312104439ac3e907fd1cce22284088e63195c256470f8096164422544f986fe13220c0c4210925057e0c0815f034d097e12e825f0b85030627c80c08d3705ac0d545d38912090a2d5c2810082076a274c28109d1169605282508b4708bc2c3823b0b3f) (ReplayFast.packedGroup 6 0x1fec3d184710f4e178436482af0a22093a238c58d016611c42fe85dc88e31ffc30887a30bf21e9c23883670e5911c63d380b308e211bc23a83730c0a1d2c261812f0d92181c20783f7050e0ae439c85f50a8a151c29d86130af218cc283826f0476073c2c887e5094605941bd807d0ad91ffe3d783690c231f143d387a30ff60bcc3d787870bf211bc30886048ff71b4c3d747dd88ae0142308c4c3025e18423d7c7a70e5917f605785fc8f4f1e9c3d1841708a61c043d784928f6b107c2498815102e1eb23d3c7a306db105c229870100b2124c25a82f106020db41e2871d08c60c5418b821108851e8e2c686088f3b180c24785ec8f370a0c2f3474b8e5a0da42ff47358e6a1d2a308c5e1003205bc16985070a8d1836308848b0c191e5e03b82768e5b181c24586028de7114c20446c98bda1234303460188420bca2f1c6c90de5177e30085df081e178a300c41508221802364c48d0d911bce2f8848f0c151b2624585ee8bb305cc0b785d88d6711bc26186f28c47188c11c458d891217b424286070f2e02cc364841f032a1acc204824f0226163439646c98d9217823cbc4850d921efc3e285e28e43018c03481b48a4f149c11c40bd8da202f2388c52909ae069a1c4c39d07111b2624286c90c0d1b4e1b481808d9312242f68487082e124c36486030da614460bf826708ea05bc2ff802b082a14440d346d38f46094a364c3690c051b1e14782d28d470eb43cd469f85da0d12042c085047d077e0b3823e803b05e400e81de89b308dc26c469584b21b1a337c2590e41174e13e82d88acb081c32e452584ae08bc14a85d288b3096422c4431846210760b786a30e810c3e117825704710c2625f86aa84f314a426a861f0b5a1b220eec525017506fe23f84710485056e31486590ee21c44257410f861e0c2420e82f481c306fc140827504f2043c0ad80e104220772162c4950d290766117867c82b706fc0708281008e010418c82a50d3209e40878505058a056c0fd81d9086107760ee84410ac919a61b5837105e1097612e82d10cd21d222c8c46f0941136614e85d2854f184c319869f04750216042859a81c30a0407082a6864311ac190846484d3166c3e041c1809616420dec36f092505ee11382e0820306f40ed40fb81c209da075c75b0e16151200cc4c304d205bc00c85070cde151c14b82990d86133c3c485b30a5a1eda00cc16f098609a40d0812f016611ec24d8497093208e42fa852b09aa13642a485ad0faa1b0c0fe82010406179c00c865d08720e4c2534019850e03ec08080eb0baa0a04393827504ee038418c801908821b4a00cc1bf02f6006400640eb872e1fb40754019837a01440e08019063119be0b784c3050e09a428385470faa1b0c0fe82010406179c33784d50b5a1f9425084a3086610e41cb838d0baa197407d828d052617d42f6828104ee14143c6827501c213a40df857500320032337c16f050e09a405987490cde1ab42f687ed0bea0a842ea80fb050209dc282878d04ea03840df8575001a11043698019866600623c4c4950fca1aac2518439071a1972283c6130c6619bc11c87b5069905f60be849282c305b40b084ca8267141c099477b850e12e234dc4150d350bde12c816f07d208bc2468189048e14c429a857909ae139c17b83f48ee312243c4473382fe1cca3b2c0e101ed113e0e0843f089e10c21c4c0e107111d2612c877a8693123c1a4473f84ca1e5a17bc41305ed0f3e25e83ce8e6b0a0c3d3465f84b6197a375c48f0f39004613280108c4b095c31246db88821f72361c2690ec903b613080ec8cef02cc056467389821cfa338c15903390e0e1f283830791144628882388ccb070413c46258512168a1a4c2470cca14d41a484e70ee10ca636d864283ab15f425240ed831203b20e9c63b094d073e173817507e903b620987ce81cf0d8437580ba807f0fa420783f2803300fc00380210032074c0e781d504ee01ac19480ed01cd0896112862484270a8c127403b8ce20644109803b003206ba01dc04f007619c2323c7130e56014215ac191056a093a307c7fb0b710d462078734831f002c0c7432d865a0f5a1a7c40f07d219da1a6c7e50f81067e17282e70c35044e1298113049d05f63d681950e920bc2056c0ad1039055e24a84bd09550436232846b0642019c19d40ad821a02bc056880d0b9502b62118227092602b41b3864705e21c4c3d6819f06722012056c423044e124c1b9815702fa0d440cf80ad0f5a0b7c12787ff0322019c028419f844e0aac389824b036a102c031846d0ffa11aa0bec25310160d620abc423044e124c1a7834d0ce6094412987ad055a1c4c3ff83c700c60ccc0338317036e0b8422d846503ae110a057c5cb10121b0c0868423044e0ac424988010fce0dcc30782f3103e11b423586a5015e067c0d781b503ae00640be40af809a002c0ab80af00be0d64410c4b305bd207e113806300ce06d40ab8675033d1b0e40e85cb0846124c361880c903b20242e547f38c5a0fea1edc2b9096d0f661ed83d900d51f9e380845305e21ebe1a684b48c1f108c11387e705620b84400806700be11ac0da815708a6067a2fdc0770b3917ce0c882bf049d17ae10d802f060705e40db410d8bd604342e5842704ca0c0c30786e50bf6124c15783690be5183e408860e8607109c24985eb0b96))) (q (ReplayFast.packedGroup 6 0x30e05380cf019a017c08440798b6a1ab2009c0130391003e304860501f2003c061867b0bf20d6c06283ad0332066c2ea400f801e181c03c80c7014a02441b880f906b603141d685ff05da0d2c21186b50ac606d4273817f069d028621180a08197092c050c6b5036901e62fc80f9001e0284303807904a2094c1b8835b01aa01c409480ca80e3064412080b30066014415b85ff0baa01c42fa40d586d601e42eb812b09820dac1ad8603075a035203cc25303220f4c02880d900f1028607c867b001a00c406580a102530d6c06283ad0232130406ac4850ba903161b58602814303e433d80a100620032050c0c50195005600a84ea80e304ac1d682ed09821274147867304620f542e085bf0b7a0e541c7854b0a7e156c2b984e705aa09bc1a5834502520354038847d014213bc279854d09ca111c0f2840287a700cc09e80ca865711e43ae835881f317e407c860482db1e5435640f9801e182407c82630bc103e61b884c106b60904059836b0c06178430385ff075a0bb4209819b0b0a1754223844908e2179c08f838b01f217d433985c10a9614b429f816c81f3031407c411f892a0eb4260858f0ae20ea42d8811f026215cc32e832b07a5066e260819a88e30eb424a84c10406059c243829908e20d141a58481067e028411c84f109aa16b43e0447182ce159c2af852d0a2618cc32781ab08e21f02243c20305a215142a386590c261aa4327427584ea093c0f9c1f30ce104ce16882d3041204ca07cc28101f1016e24e82310d8e1d4c07e8133051e016c1684255890e09540ac8274890f095413a81f3033911be10182d6865b125425641ad82f20032094c1290659058610487428237046c09384ce810b0584042823881f303840cc84bb01f20114006416d8bea08c424e828f0d8e1ab431c826f05a205b40d643a18ce616e431986810bcd003e00786690f59003e1b5800f0bf21824302835b070b130430183ad0baa066e0958484801f0dc400785f90c12181426084950bc2098c30184870bce0a042fa8231033619ca007c609001e1812189c3130ed6143c3ba43238b8216e429685790fc1003e2fc85e10982098c00785f504620a3c30182c50337066c2e040c5818a11ba007c26309820dc424a8603090e179c07081990976003c00685450a8e011432c8633058a128c143838b04a2031407c41998112022e045800c801f038424a84c10976003400780450a020a1c128824f014a0314063819900a203e4029838b070a1d0c25183a10b3616cc191852d0d72008a280c49509820b1416985b9023218cc3d580f88977028c22a448788ea17fa134c7d904d1112e0b3820304c613043b582d105ae0a6409884d3099e164c2cd82390a46135432c85ad02ae1f642254485892a1faa23ac167082a098c102843b08fe09e2238c0270b3511be09e81088217044408580ee88ab037c03c410f821e12e20d6c06f03590f7e2438504849b0654126436d866e1c72182c2df0d620f0c25d410f87860142034c6e90941007e0a3813900a1002e00585cf08e2007c034810f06d6178c157836b0bc6053e12880c5014a1ac416f410f8b9e11c400f806909261b24060c2af04a219e412780a503f201440a387b105bd01a60a7859107be0dac053849304a21b64389830505e5007e2e7848508a9002e00586c900d2107c00f836d0f76173a034c00b0d9217e400f800b0bc201a406084530fb61812060c4c30e2a11d406081fd021e16cc0cdc52d0c7d043e23784a10866114c20b846481831c5423a810f0a02135411c85d90b2a114c20b8409096e0164060819b01c20b0a280c54905a20a1c341410f825616a4359406980d2178c280870d0bc501a62f185010b9e140c2f180c100b2066c357805100120184034810f101e1062281c5e30cd2195a280c2f10cad121e111813d0a01065e231806908c9064e0cb840a8017007c00581930b9e0dac243860b0925124602883a50e55064e0c9872c88cf0e9434641938326107c0e6817c8327107c0c987b48017007c00584670b1a1e1c37382f288cf1cb400f800b082e119c178870088cf105c372400b803e119c39685cf090e002c179448786d61b62005c0a706d61b3412882bf074a002c0ce446788e2115423385c9090b0dac3df4467882e090400f84a907f211541a184910f7611c423784750bba173432984c3047218ec1a6445586da007a0fbc60306ba17fa0d6c11f0a0500d601a8050803f007c23881ad03ee0dac3df83df8dfa121424485f083ef1bec24484870bdd06b62e884890b89007e22a81f6802f00c400b80cf07be007c0d6445588aa1f242fe445588aa17f41b580a706ae182c366825106aa06440ca811705e60f1c02886b5062e0cdc3fa845b0e06008440784668c17107c21382f28bfb11c422a814f083e17f41b4817c8bfb11c43e3814e88ab164420dc1950f5a106c178811308aa01420fbc5cf03ee16441b5808e83ef07dc202c609090e180a0fbc36b014e1b34249840506ad023e053835705e61b34128835503ee045c0ce80510017002c0048035011d173e23885ca8b23183424284870c15053e2e884850b9d03de15c825480bb03cc07b810700ba053a2c6c4530fb509e613c823883e311b40f884628833114c20c84628a23024405f450784ce1782238c4710f461e9c3d785070d4a1b22283c4930846) (q (ReplayFast.packedGroup 6 0xac0b782650246020412484810de1049e24082790a4e10d41bc84cc823f105417284390351046e21d87e2820b105414b8299097e046c1c883990b661f943b487c30cba00a4093862681ab0cc43bc40d1893a047a043c7490b3e19ba02dc16f04c6125425f800b023616cc2e083090f8612b421c87e5062500062e582c90952092c005805b0bda12a41648001010e0854047c495097e095c14a800b0e92068c29185b30b8218a43f281050265021e00584a9059200043e6821480b7093430187bf00160b2425480010f92002c30384a90592000424a84bf07961784131816f010e179c37385ff01aa09742ea80d100b6163c04785f484bb10440b7826307d212fc03f82490afe162c2d9833d067e0fd40a887e50306067a06ac5e104c6181c143828f049e17d40bf827502a20a0406a858a849b002c25482c900021efc37382f30db1092e1b7800b0001092620a8495097e002c08d857f0b66120c1f981cf0f861f9421c8754842b1f242f040878822021a106c43907e101962448064840b096c3e9407184ae01c20f3c4bd0909072612b81c88043123401040e581c20392038c00b00e107961c683a883a711cc19541a38016068a08fc00b023d07260058328833709943db4129891604a203cc48b00f106661318430832b002c32f41858016168a075c28101d50086208802082fb12f43f4416d82de1a520adc00b0c49055e20982f681a70a0406940558efa01520a8c48b069d012e140804a827b12f416241338016161a095c00b0c8503d611a823a81cb0ad414086a70a0a04dc34e86310bd603d407283c880eb0a5424a84bf0d6e0b4c03a812a819b0bb42ae8705019904c621186e702f9030e08e80c2820b1d2429186290a4a061414a825d095e12b410481050e1d04ae09680168213125429384a308fe16b42bd83f482030e7438c40ef84e603ba07fc11d0ec103462d385b30cb2152c068871e81e704dc07a40eb81be034c07940db8c7608fa069c39d073e012a068c76b05a603fc09940cf85ea032a066c5810daa0d42065c4250ccd030e09684e0814718a432c80a309b1023621a83f280eb07940f3824880bb194435440558cee176a00ec2030d3500662fc80010b96181440484c1025e030c1438295051e17b42fa801d02ba00642f0805502e6179a02ac251012200e401280550baa02043f484fb0171015639382810db603ec18c401d8b96181440480c3052a17b414785f5052e0a6414384c10032178415a82510122015426a85490b5a1f543f483090b1e07f42ea843307160e4c1c680cb0bce0174140801d00ea0232065c7d90ac901762f380170502014c02e80db00a1015614a85ed050e172c302812f09821edc11c87430902014c028872b0ff2180c1d683470ace157426d856f00aa02fa061c49509821d6c07585450a8e0eac32c86130c6612b4184858f08560c7c2aa87b70aaa05940ba856d0b3601f439f40ab854e13da053c41f02f900060008608814b192c21d81d28003000430240158c9618ec340400f82c6131a000c5f9098200042f68295016608bc12b800f014a180c16285c10a5a14e430e8239048600543b840a5800217b42fc8257045e130414a836b014a15142d382d105a61e3c09883cf0e0e1e22052c5f904ae125403840a38e6612b2044c20d020100560a8809f002901c614a815a801f04ac2608397001d019629885a10b0d012e06f8665063100860c4872e802f012c290820a801f18dc2c740018c1217e40078001002e0084302403988461a1200bc017083500860078001004200e417986d9006600c404480a3007207dc12982510c0601c430340218002003c0328021039a07da032c001001e02241c28021814e1b64068860b05e604241aa804d00ca019c1e381b70e060c5401082e88113000405580310066003c00080890186028e05180a500a20ad42fa81910982108c10a81af0c060e840bb800c818719ec0cc8109019902ae0078001015602940658051027a030c06940cb83220282061c0a50332155c21180ca8157033c33d8198811718cc33f4017832a029c055824d0cf6005c006408981860224045412986960bb42ff408b814e030c33d808a80b71ab429184d50a76152402d411f846205b2000c0010c09046e131807e81b311ec23b8622810f0fa4102408589da021a000c0010bf101e61a7835d05da1e4a009c2d30a8a151c32c86130d5208e2000c5e1023602141fc84c10c06098c1d6816f023e01e400985d504d600041ef85e68003098c26080d90d02121c2d98299052e152c000411f892a05bc30183ad04c6130417885ff082a105c203844502ae17042dc83230a5a18cc17382390b360d3208dc00f010a029c3f780c30bc2066400985d4810b17840078085092501e62fa828f00f21cea047c38b02350216210800f011e02142fa828f04c6180c1d6816f0e16148c356408583ee103426082630c0e180c2ff858505da1254223844908ea047c2f3838b023602142ea411b81c2066438441038c021b6207cc103068d004e13180848003059c1018263098211bc09884e10a2a00042d9868080030004296851b002608fa06cc167092a098c260844b0a8e184c31982690471035603f85d4810b130403f85b30fd101fe296854b01aa021411a807e81ab1dac08d82d302c20b5a063c397054d03161f484110e79) (ReplayFast.packedGroup 6 0x5c376401187020dfc1a3400f802217842f3843b001d017633f863b0c7100462f085e70022017403885ec80bb17542f680810c3a148c314822f012e017433e8287019712dc05fc4530c0d017602e8605014b163430140978102187429586d1045e048c1fc805d0686026c17a86ff0176039c012835b0bfe032c302405d8c0a180c1dc806b0ef602440c2404385e618143c386028023179c2f0843b0086003e12084a902e60174302800f0bea004415c80e50c0501760058423092604c440880d10c2a0d9c30385ff088a180c1f4840f05da1fcc01f402d8aaa12643e0401186be130c097802d00221f52016c35f098604bc005820703fe0174016852309aa15742a485ad0e7212843d482a108f203e202ec35f098604bc005847b090212842d385b30aba152c39c87a901f20a82016c00b047608e4041807d02c602543d984c5075e1374016805d094100b61af85a70b6616c42ae84db0ae60d2c05f83d705f200b2007c2310936130c25086c10b4e16cc10381ff0a76152c29680fd0c721ab4270808300fa003a021c0430bd9017624c87d90942129c23d839300b900462a387810d8200443098393071a11ec24b805d8aaa08ec03e805c8087179c0218071814a130c09782d30a8a18a42a3861302661b8c038809702c6081c0ff8128814b0294038c4c3025e1f542a386130c661b8c30e87d902c605c403e84cb09a21f0424c80710c360e4c3c040a585260a4410387d70c7603fa021c043023202942fa85ed0c0a179c24d8237051210ec325852309aa18a42d6867d094a180c1c5864c814b17b42f3826b023202941668605045e192c29186290cfa180c1dc80f302350296052860482ab10ec0b9803e81ff1b8c0b18128814b055408c822f01fe180c326838b014903fe04d81d9030a14c4314807d0106184c07f4155825a0474143829105961a5c301879d09c208bc04d8515087605cc32585230a52135431485190b5a091c0e587d902aa06ea094c6e302e21eca07fc54500ba0b440ff80fe808717842f385ed0c0a002c11780430c96148c31482450cfa02440ba4043850e1dec34b84b70fe20e9c1de860308ae1144229809b00a20c64303814304520e7c02186d70efe0f641ad8129004a1f442b341758c060ee42c6806a81bf180c06dc0db0c390376169862b0265034e0ba87de80b70f0406e404b80a204dc10d805a808f037c069878d00960aec0234023805e05e4011419b888a008200dc8130035063602886990fed01ae1aa87a506b100f601e806a82c30cdc2b540d1874a0342093c22f046217a2061c49b0185046e1dc838901de1f6a084c6cb0f0a1cda082c2b9049d03ce1cf875881df114418c40138666088c00940e588460fdc24940db8136077206ac6b5084611b2068c4b9096e0ef43ee40cd870e198202bc3390b31005e02b8016818708c43ca863880bb132c2cd81630471006604d835f075a0172000c00105920062051c17d0102036a000c6e700010176351867d00ba1baa00cc00b09520062047c16f082a1d1c320407f810201d636f823e80e310f421b855880cb05cc08d4047808e03ca02dc04101de16aa01cc4890145004e220846c800b080c3134001800212a4164800b04ca00641e584bf092a00142f080130c0e00e42f68295045e0814301836700b6187432580710a8a0b4c08e80b500e9016e00585230c2619643bb80648073002c25482c902620062009c5e10bfe004c00581730bce08740ae8423081e12a41648019035e1f1401c817f06b60d9c012860305da05442c185890c66154418483ef05fd004e24a84bf001612a416480190796000400985ed052a081418786030a460d9c0384013801612fc1f4840f0236179c10e842309520b2400c83cb000209943e2835b06ce180c00985d500b60e2c07285f50462034413c8439024d016e00585270b1e120406685a68027099404087b9047e009429181b50b0205fc0a84005800a17b43e6808e800b05bc2ff8415000200ac13282410026181c20b800500fe041402d407f897e047c0b7849508ea179c00584a9059200641e5800104ca01fc214844f099a17d41bd828f046207d203fc265001612a41648019079612fc0b78415023e049c24a84750bce01fc0d48323086610d4266837506ee0c6406a84aa80ff17541c583cb05c60b9c03f80c306ea0c62061c4cd07360fac126856880ff0cc4220875e800b10540b784bf0a4e04242c78233046a0b9c2d980050a96144c284876b0319004e00585ff097e047c25482c9003205bc20a802b092a0f2c13283f907d20bcc10a843501860e2c0b0835b06c2180c03f8127002501fe0b784bf04ca01fc12481a3020a170404881d282c3002c2ff80c30716085421a83e9097e047c25482c9003205bc20a802b092a0f2c13287b9024e092c3018367002713341bb801303360934294861f039d004e00584a9059200641328013023203fc1f383e103c20ce41dd80508027189c0b08012849b002c0cd859b0f29030e20a816f092a12fc13285270212163c119823505ce169c2d984c7099619642a588190d86030c3a187388497099425f816f082a047c01587b9024e085421a800b05da092c2668377068a159c2b0854b0a5a16ec361819b0e861c7a125c41502de042400585270b1e08cc11a85a7033e15741d88344842b0c242be87408347)))) (q (q (ReplayFast.packedGroup 6 0xfe417a40f987f2116a07bc3f905e503d620b860681e70aa425b40f1805616da077c27b04fa070a075c42b07f5039e17082db043e0a9206bc27f01ce050409a82a501ad039e16d82e104560a92072c691021d038619b804f084a11ac3fe816080ff0d8c015807e81af085c16c40af815e003a060c07d01e902e617082d9028e0a92017c0b9005e182406b82af018203660a7849281af1bbc2ff85e10bda096411780d90c060bc406b80dd8cae181a06cc6ef0bfe0dac24984170c0e0bcc2cb8156805f178437785ff005e17b412c822f01b2105c30382f302ae035c048860306d60d5a06cc22f04b21bbc2ff81bd092618141b586690c06035c3038495097a1cc206bc2ed021100be2f085ff082a01bc301849501ae179c06e860506de1efc30383e901b20e2c01740d9829606f41b786bb01b2118406fc71305bd037625e860f0279036624984170c0e0fa403284bd0c0a0ce435d40d78952088406c80d7027e1b8206bc06f0c06175406b860506de052c35d82df06721c4a06cc22100de1c5c17082df05060aac15683a300a20dbc19c8382805f00bc21d81d4818715e427181cf0185035e09e85b90c6605f2061c33f067a1e0c0cf820c8173073411384230f9217fc24987bb017219a430180c3064211ac232833b08661c84019817f036e05740eb8443019e034635e8606819f0544316803e8187073411384230f9202e430287bb088a033c20280c2819f108c11382b108a61862061c609097a0cb42dc863302fa1aac2ea80bb88761e6a05cc2d905c2007c0fd810c816f049c11c408f8056023a034c27901b211fc03440b585da0d22055c45307b502a620981510dee069a052c0af0bb9025e0ae81730bca06da045c27703a209ea044c699031a12e4088827680f7002c1f484110fe61d02038c17f096e0a1c095406f86d6124c20b810280b704940f3405781da180a025c167045e09640c4871b0471012625383930aa9011e118864a808b16740f980f6800300043044043862a0c5c221402f882a1cf2011c2890ecd005e0b781aa8027070422640118ace162c3cf400f801e02cc2f0801700f600443f6808300fa175401782bf0582014401184c30c0a04dc009402380f602cc00785e10fda020c03e802f05820afc02882870baa008c2fa806f023204bc30280138846185419c8013096611441f1839d063100be05985e1001e175401185f5005e180c023804300de046409786050262204402286070bfe01240208251049e01dc0bf80f102a20e2c0458582808f130c30287f1008a108c024801301de12da021c5f5051a0a2c05985e1005e063c3018231001e010c00680470cb601262f98050808f108c2f54045877a12e2021c5e1001e07142f986dd04a2093c30380a902fe014402984e109be131c28e81650472148c26a85810a9205442ff820b10221f54302402f8bc201c4302812f098602e2011c2b9056a0344070828101f612443c680230019004600b807b0bc2003c0e280b30bda00bc301879d01361fb4041807d045e175402185f509360a240ec85310a6e184c29e855b061e09b41378153008a047405b80110991011614481d90a62184c187822f093614f413681530996145c263851f04de0b3c0f181b904160c4402484c8808703841408045023204bc302804301d60aec15e800d02f2012a022c2810c06026c02281d901ba14c426186130c0a0c3c0ae804305760af40254043808612e2022c28101c20a1c3bd878d001a0114021804702160f12023c7290ec9010e07082810f1a00340bc804501121fc41de802300a100be2f680170bc2003c059800b0fda08bc2ea8043005e17d4144806f023204bc05a8605048a1934298838b011500be059807b0fda1754023802f025e1812021c34309861814211821d014a010c1b28335020100be01785ec804701140bc8022805f02cc03d87ed0baa011c30284c3005d008e10d84e9004616ac1928574805f0a040708423043a015c06e81c9012205fc22a800d02f2011436d81b10112076c01785750d320144394805a80af0a1c3bd84b7077e0f0c228845700a2004c18c4047850203841dc869707120aec15e804b008e06b200bc00f038a02cc02b80970c06030c09784c306be005c2fa869301a202442ea80bb072e02aa061c0970c061784007800b0166181409888110c0e17fc20782ed07d2033c091811d025a175406885f5093608c431c80c30a4614a419f833d0a76160430f815107f6073c0f584e109fe131c06b875081a30ae434982810f2d033e04b86030bc2181440885ff0262181c06785f5046218e407385230122160436a8150802f005c03740cf86c2002c15c8693097202441d380e7090213d204bc5e100e21814261812f012e17d405cc06f050e039204bc2b901c901c6098878710220bca02bc5ed00e2180c02b812f06be037a02bc00f0bc217b403886030136056c2fa861d0a4618a40ec82870a561b44302877b096e0ef402b80df01720d6c1b080250bfe114c06740578232048c2ea828101c21e340068179008a0224028821b00ad01c62f6861d09aa16b42a48071025e130c3ea8739050e1f5c02984b9096e0f0c3ee40718bda18141dc877b030a024437c406f8462126c16985450a8e14ec309863304da09bc31c86ad0cfe12840a9842d00de0dec041856c802f0a3414582310d12) (q (ReplayFast.packedGroup 6 0x5ec16c81fb026900fe20783e900160bb40de87cf0a6214d40c580c309ce1dca01dc7ed003e17842118493015a089c2e580110c12014c2f6803b007e11ac236842f01f1014e0c2861d0136135430185ad02fa05c201fc423092602b4113803b007e06e40d081a301bd00fe16481710c8e028c0318096803f172c00580110c12099c0b7841107d2125403a85ff01ee00ac02985ed003e17543f680a3007e08fc30185230a5205c432c84d70c3e0d4c0d380170e820e9c0bf81fd086612c412784450e260684234401f8022182424a826701ae17d4118801f0176107203ac5cb00221824210849310360da402e84bd0c061754032801900d7179c2f6806785061cd2029c267039619ba00fc2310056099c005816f003e17b439a85e70d9e107429185290a76135c13681c70d3500fe015841304ce0bb41b0816f07d2153c11f80a900ea0b9c29581870306048404a80bc803f062411b826101e2198c121401180ce178403582af0bda00442228021017d004603586910456014c03385e10022172c133801f007e1194219816f012501ae00880670bc2007c24984b90562032c25b8445004217b412886a5049e04543a781028023019c2f0801f0d1600bc08085ff09260a1c209835b06d612e406c84b70c060e9c2f6844505da1d24296801080cf089c158880100ce172c01782870a81019e00f849306b6089c1588801007e02cc056807b0bce19242ea839701020494033828705520abc2fa85ed03b6036c0ca84330c0602440cb810b096601aa033c04d044e0b6416f827d00ce17d406a843303b501ee05980ad044e0ac4400804d00a6007c01f81c5087605cc04982d905be12dc03d806700be114414280d5014219ac021878b000e1e42049c00b050e0aa415785f50bda049c05b849b0a461354314853b0b5a0a6c122812b04da129404981e9072e039203dc00b007e03a40b182830bea179c24d823100f6178411382b1100204d40298803087605cc16f85ed050e00bc2e580ad0d5a148c26a86290a7616b414d8245025609b4252809303d203961c68393093d01ee14185e7003e01ec2e5802f020204fc14382df01b210ec0fe816d0bd901ee0b185f50506179c03d85ff02ce007c133802b0d9e14a426b861f018a10540d3817f028101ee24d800b007e1bbc2e582670d9e148c29484d50aba187c2d6843b018a129425080dd02460f341e882eb0c060d2c048809b0ec617b200fc4230bc2039c2f3816b084217fc07a82b100f6007c017828705be117c3d883050bda180c0c4843b019d01ee07385e7084217fc21185e101ea172c072860305da03b42f686790876111403d40e581ea108c2f084210bfe039c2f3802b02d60fa420680e50bda04cc0c482610d8a142c314858107fa16bc222823701e617d2072c2b1007e108c2f084210bfe039c2f380e5045605ac33a8119026a01fc2ea40e7884217fc21185e101ea00fc11082b10c9217540b780e70232007c03f85ca81cf19d416f85ed050e021a01fc2b10326039c0c781d50bce00fc0d540e78562064c25c84b502ae1a4422e8043029a051407385d48327064c25c8147050e1a4415982af005e08ac0a681a10bda172c23681ad01aa10840b880570bc1064e0c986b100a205340d0882108d106ae15881c50086055c0c986b100a205340d0882108d5055e25c876f096a1a4418c845d029a0c9c0d5405780ae17fa01fc4210bfe108c2f080f5087605ac01f857f0a5a055c2fa86cf08b2099c2f685cb0f62052c33a4157855212dc0ab84450c060bb403d40e783560e2c0d6843303b208840ba85cb0102076c07385f483b7126c31e41d984420b7c143802f03af172c0d4c0ad0a0d05160a281a903550756220854282af05e425c4033806606da02ec3970fda172c05184bd02ba05bc0b9805d0bc2179c2fa8427044a055a0e9c3970a4d039e13e80e705b205341524153843211ac19081b300ce054c16341d1903605c417841398bf2084c09c868e8397198c07841c989b2091c2fb85c680ff099c03f40db84b6036a078c41301e1023e132808e8023122c0084019891e00620e1c48b0d3d070613384fc815f02cc05741bd84b607620ddc2630c8106e61e5837283670f2c19d41b187960f120d6c3e50c0906ae1f1860482930524302414d829a181209dc13b0c0906a61ce86048297052c30241a387ba18120d0c3390c09067619a860483270ef4302418f876e18120bcc3b90c09050e0a1860482eb0dbc302417186ce18120a2c1450c09058e16e82b10269040607a80dd0cd2124a038c0f5017e01c40804161837a1812010c7490e8a0082024c7e50091056e0b7841100d100160b3800480730a7401c40b984fa02e208dc0f50236124a0abc27d04320a9416c415384fa05ea019c03308cd053e2868579018902be0d080ae828f02fc25a4117896e12d42328197022e1a640f783a5058504e6151880705b607b408386be8173039c05c8139041d03861fc80e0815702ac303404587f201120a0c6f30c0d01ae1fc806a807300e4303413d87f2095209bc3f90bbd04ce1fc86c882630db4303412d8832181a094c7cb0c0d048e1778606823b064c30340a7814e181a08dc7e70c0d043e0d98606821b0fe43d2405980b2181a085c7230c0d042638e860682070fe40ce41018812181a07fc40b0c0d03f6203860681f7) (ReplayFast.packedGroup 6 0x1542f6862f00e9007e008801f0bf10086003801b002217e42108065001e025c00fc0af0b95006e00386990196063425c83c301f61084032800f002207341b88097061a006c183400f800e003c049808d003e1a640c684b907820c6200fc5f5001e10cc0038421002217e437780a500ca014402c81990011003e0038421003200442fc812d08da00bc0fe86ef014a01d400f816f0bea008c2f6800f0b95007e05186990112022c25c807b01c60332007c4c30faa151c309800f0baa028432085f4801f0204063400783020dc400885f9009a108400c84c3000e028c084846d014a10cc0ad8009801e172a003c01903020dc41b4804d000e06c42e58011014a17e400c84c3015e007c0a3400783020dc400880a50bf2009c1b4804d009e108418a804300be0354231810d00ea1114185802105d217b400380090162040c129402783021084030810908da10cc1b4837100c200dc00885f9014a009c3a081990aee17d42c08057015a17b2013c04d009e00d401b8074803f01d421d815a8033029c00c401d88261e6200cc0190926108c2f085ff0022006402e8493084603dc01f85f9003a172c206860302de0bb401e85ed004e05fc082824f00ce044c2fa8149034206640d68433087612cc00f402785da05bc1f482630016054401d80cf0152162c2c185890412080421c8435004e14b42bc855b04720fd4240859b05f602641a2403d84c6062403b830e803b02cc132800f0c0617fc0b7802b01da0d8400e87b9015217b42ea817f0c6a019c00380410286068404d803c8033002c00885f906b605d40e88171014a03741f480b7015e003c09b86030bfe00640b7802b05da17b42a780a900ae0b941738183030e17d40dd8199011e148c104855d0b02025407583b2816f05d42e540ad88420cdc098819b08d50156164825f00a9029e40d818080ab01542e240318062179a00fc01f0bcd00be01785e68117022c2f34043838a010a051c2110bcd028628285e6808301042f3409b8446179a04bc1c50459024e21f85e6811b11042f3408382ee179a03ec21d0bcd01ee14085e680ef01cc2914057820a0f6c02b81f902b2040a03ac00f0b8501ce24686290b0210041ff84450eae06fa02ec0bf01ba017425a401d829e0072035c0730681019e1d2824e80cb115c23581ef096d018e2ae833d0aa60df40e1405f80b202fc23286b1022d01760bc82f0809315b4024405b857204f202bc5fb0d2500c6018830280530c7418d82fc802f00a41048016805b01a421a86130af218cc11c87e10f4200b2029c43b02e601a2011c0230b3e1ab2025c5ed0c1200843a68086807f05e40b883528077069437b815080730a34343402f843a15aa00fc21108d1006640d817100ad00560058579011a030a008c00b0022182400c80f509260d6c00a8161103607440b885cb03ae17fc06880ff01fa180c0bf81f9005e17543f680390bea00ec2f6822f00a6026c297801f0056178201dc2c905461a3c09c811d00ee03ba01cc5d50fda172c005826b046218e429185290c52135c0e485ed021e1784015816f082a069a017c01901ea124c00a81d101fa111407f817f02e2180c0b081d70b96206c0088609092a002c07480d70bea08c401785ed053a136404d85310a660614309853d0b7601f4041823904de12c40b283b509f100be2ff80a700ce17842f385d9005610543888046802b006407a84930022182401d85d501ae17d400a802f050e0a7406c85ec802b0044304801901ea124c01d85d501ae17d411884bd092a172c0eb80150a46169c11c80c101a60d3200ac231092a00e400a806a807712f424a835b01ea03a40be85a70b66196429684db0076172c3f6805b075a180c1b485ff03821784056810f0c3a17b201dc36b0cd2180c0b480fc803300443048019005e0a1c01d85e1007e17b4117829d04b217d406b80b90baa179c0b3804b05be052c25e81d28097006401780110c1200fc2f6829d0bea02e42f386ef0bfe00ec2f0841303fa012a01fc019005e0a1c01f85a50d6100fe00c806f0c061bbc01782870022182416f8119029604fc0fb83ad03ce175201dc02f050e1bbc11384230a82195416f849302c2014406486a1064206cc23540198b9606a400c82870b960044304801f0bc200ec2f6829d053e17d406b85d50fda00fc2f382210ba500fe0c4822f0016077c29185290c52135c123815f013617fc36986028077006400f85e10076175406b85f50462019c2f3843b083900ee00c801f0bc205bc14387ed007608fc294861f0e82031421985e704420b7c09d803f0bfe10840ce81f0807f0064143801f0bc21fb40b7823f0a52135c20885cb00561db40d3403b8032007c2f0816f0b9600440518608803f0a1c2e580110c120b24113842305b20b7c2498119003e17b41288107049e064409a80510baa053402f80970145007e1ad85cb045e0a742fa827f0baa1fb437680db004a180c0db817102ba028a00cc5cb0022182400f85e1044e108c05684930076038440d83690c0600fc25e8018807f108c249881b015a089c00886090bda1c4c12782df00ba064409a85d48077007c2f080ad0b9617fc01d85d501ae17d4118803f0bda19b414185e70c9618840aa403f8bfe103c1f480110c12035c2fa849d0462108c2498227048200fc3018171097a01942f3828302a6))) (q (ReplayFast.packedGroup 4 0x442fc84c30c0604042ff82ed03ca0fa420780b308ce002411486450bea00cc0bf8231093605740a880cf0b16160c21a84390a5a15e431980150aaa08f40e786f500060212007c00b000e17fc0028019002217e425485e104c6006c2fa8231082a05bc0dd85230a5614a42ae85810aa2135c30f8017001e01bc08081f70c060fa40cc815105da018c00e83f5039e00a42158183030e067c1d9809d0025003e2f080110bf2006c2fa81bb0a4618a413184a9001e17b200dc0110bf2178413184a902de00242f6830f0a4618a4007c04b00e1002600385ff000a006403780ab05721a4c0828603097202440bf83a700f100160038019002217e425485ff0986003c00f85cb0bc204bc13283630056104c002801b00fe175400485f500f6047c025802d00b613dc288400980121ab200dc01f02de1782007c0070235002624d84c30462002c29184d50a7616042a485ad00721d4c3de867f0c2e133c2698393071a156421583ed085a00742a9806b04e1001e003832f066e0604180800f050e0e942f686ef002202942fc8129010e0022007c725096e12e418c845707820142003c6ef002217e400c84c3001e001c2fa80a50876185c2d9852d008d001e0078007084200442fc8699031a032c25b84b9088a0454088801b004211b4219801f008a) (q (ReplayFast.packedGroup 2 0x17e42ff800b001e108c08087bb081e0fa40fb860309860bb40f280030bda095c029807d006200240bf818b036a06bc012815d0106153c034800d05ca0b9c21a806d0c350026207822f00160bb40f283e9016a01cc04f85230aee169c11c81cf0fca034c0b280488007001c00c8005001e108c3dd81f70016) (ReplayFast.packedGroup 0 0x6004400085f88007001400380190022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1708305 : (runProg 6 (evenMask 217) (s1708305,get4 s1708305 0) p1708305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h30 h42 h92 h120 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u26 := (R (R (R Z4025 u42 42) u90 90) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u50 := (R (R (R Z4134 u42 42) u106 106) u114 114)
  have u62 := (R (R (R Z4138 u42 42) u106 106) u126 126)
  have good : Claims4 f s1708305 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1187,Z2619,Z4109⟩,⟨(R u26 Z452 26),Z1534,(R u57 Z2928 57),(R u26 Z452 26)⟩,⟨(R u7 Z719 7),Z1849,Z3445,(R u7 Z719 7)⟩,⟨Z919,(R u37 Z2294 37),Z3784,Z919⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1223 120),(R u124 (R u120 Z2690 120) 124),(R u65 Z71 65)⟩,⟨(R Z514 u3 3),Z1579,(R u62 (R (R Z3180 u30 30) u58 58) 62),(R Z514 u3 3)⟩,⟨Z769,(R u101 Z1934 101),Z3550,Z769⟩,⟨Z970,(R (R Z2376 u106 106) u126 126),Z3861,Z970⟩⟩,⟨⟨Z287,Z1341,(R u120 Z2795 120),Z287⟩,⟨Z572,Z1598,Z3274,Z572⟩,⟨Z798,(R (R Z2086 u33 33) u42 42),Z3610,Z798⟩,⟨Z1058,Z2424,Z3886,Z1058⟩⟩,⟨⟨(R u71 Z366 71),Z1402,(R u120 Z2904 120),(R u71 Z366 71)⟩,⟨Z635,(R (R Z1658 u92 92) u128 128),Z3384,Z635⟩,⟨(R u26 Z866 26),Z2232,Z3719,(R u26 Z866 26)⟩,⟨Z1129,(R Z2484 u128 128),(R (R Z3990 u42 42) u106 106),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1199,(R (R Z2642 u113 113) u123 123),(R (R Z4139 u42 42) u106 106)⟩,⟨Z467,Z1554,(R u57 Z3012 57),Z467⟩,⟨(R u71 Z739 71),Z1866,Z3505,(R u71 Z739 71)⟩,⟨Z926,(R (R Z2325 u105 105) u125 125),Z3791,Z926⟩⟩,⟨⟨Z160,(R u120 Z1227 120),Z2700,Z160⟩,⟨Z531,Z1583,Z3211,Z531⟩,⟨Z773,Z1957,Z3568,Z773⟩,⟨Z995,Z2383,Z3874,Z995⟩⟩,⟨⟨(R u7 Z304 7),Z1366,Z2824,(R u7 Z304 7)⟩,⟨Z590,Z1606,Z3321,Z590⟩,⟨Z802,Z2194,Z3616,Z802⟩,⟨(R Z1097 u30 30),(R Z2434 u103 103),Z3945,(R Z1097 u30 30)⟩⟩,⟨⟨(R u71 Z370 71),Z1411,(R (R u120 Z2909 120) u128 128),(R u71 Z370 71)⟩,⟨Z652,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3390,Z652⟩,⟨Z876,(R u124 Z2257 124),Z3745,Z876⟩,⟨(R u7 Z1141 7),(R u57 (R u50 Z2490 50) 57),Z4034,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1212 120),(R u50 Z2651 50),Z4161⟩,⟨Z493,Z1558,(R Z3024 u60 60),Z493⟩,⟨(R u71 Z746 71),(R u37 Z1885 37),Z3512,(R u71 Z746 71)⟩,⟨Z948,(R u62 Z2339 62),Z3824,Z948⟩⟩,⟨⟨Z181,(R u57 (R u26 Z1242 26) 57),(R (R Z2748 u113 113) u125 125),Z181⟩,⟨(R Z541 u67 67),Z1588,Z3237,(R Z541 u67 67)⟩,⟨Z778,(R u120 Z2051 120),Z3574,Z778⟩,⟨Z1019,Z2394,Z3878,Z1019⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u120 Z2834 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z597 u92 92),(R Z1628 u30 30),Z3327,(R Z597 u92 92)⟩,⟨(R u1 Z814 1),Z2205,Z3658,(R u1 Z814 1)⟩,⟨Z1104,Z2447,Z3959,Z1104⟩⟩,⟨⟨(R u1 Z398 1),(R Z1472 u30 30),(R u57 Z2920 57),(R u1 Z398 1)⟩,⟨Z700,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3425,Z700⟩,⟨(R u26 Z881 26),(R u124 Z2269 124),Z3759,(R u26 Z881 26)⟩,⟨(R u71 Z1165 71),(R (R u50 Z2562 50) u58 58),Z4045,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1219,(R u120 Z2679 120),(R u65 Z64 65)⟩,⟨Z500,Z1563,(R u62 (R u57 Z3111 57) 62),Z500⟩,⟨Z758,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3531,Z758⟩,⟨Z961,(R u62 Z2349 62),Z3835,Z961⟩⟩,⟨⟨Z187,(R (R (R u26 Z1310 26) u30 30) u58 58),(R u62 (R u50 Z2770 50) 62),Z187⟩,⟨Z567,Z1592,(R (R (R Z3260 u123 123) u125 125) u128 128),Z567⟩,⟨Z790,(R u120 Z2057 120),Z3579,Z790⟩,⟨(R Z1046 u5 5),Z2414,Z3882,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z341 7),(R u26 Z1396 26),Z2850,(R u7 Z341 7)⟩,⟨Z626,(R (R Z1654 u92 92) u128 128),Z3337,Z626⟩,⟨(R u65 Z849 65),(R (R Z2222 u105 105) u123 123),Z3670,(R u65 Z849 65)⟩,⟨Z1121,Z2466,Z3980,Z1121⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1498 u89 89) u125 125),(R u57 Z2924 57),(R (R Z436 u89 89) u105 105)⟩,⟨Z704,Z1825,Z3434,Z704⟩,⟨Z902,(R u37 Z2281 37),Z3776,Z902⟩,⟨(R u71 Z1174 71),Z2594,(R (R Z4070 u42 42) u106 106),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1193,Z2620,(R (R Z4132 u42 42) u106 106)⟩,⟨(R u26 Z454 26),Z1540,(R (R u57 Z2929 57) u58 58),(R u26 Z454 26)⟩,⟨(R u7 Z722 7),Z1853,Z3446,(R u7 Z722 7)⟩,⟨Z921,(R u101 Z2304 101),Z3786,Z921⟩⟩,⟨⟨Z87,(R u120 Z1224 120),(R u124 (R u120 Z2691 120) 124),Z87⟩,⟨Z522,Z1580,(R u62 (R (R Z3181 u30 30) u58 58) 62),Z522⟩,⟨Z770,(R u101 Z1936 101),Z3563,Z770⟩,⟨Z971,(R (R Z2378 u106 106) u126 126),Z3866,Z971⟩⟩,⟨⟨Z288,Z1363,(R (R Z2804 u114 114) u126 126),Z288⟩,⟨Z576,Z1600,(R u62 Z3280 62),Z576⟩,⟨Z799,Z2170,Z3613,Z799⟩,⟨(R Z1072 u69 69),Z2427,Z3940,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),(R u26 Z1405 26),(R (R u120 Z2906 120) u128 128),(R u71 Z367 71)⟩,⟨Z637,Z1712,Z3385,Z637⟩,⟨(R u26 Z869 26),Z2241,Z3721,(R u26 Z869 26)⟩,⟨(R u7 Z1132 7),(R Z2485 u128 128),Z3994,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1205 u56 56),(R (R Z2644 u113 113) u123 123),Z4142⟩,⟨Z477,Z1555,(R u57 Z3013 57),Z477⟩,⟨(R u71 Z740 71),Z1867,Z3508,(R u71 Z740 71)⟩,⟨Z932,Z2329,Z3792,Z932⟩⟩,⟨⟨Z161,(R u120 Z1228 120),(R u37 Z2703 37),Z161⟩,⟨Z535,Z1584,Z3232,Z535⟩,⟨Z774,Z2022,Z3569,Z774⟩,⟨Z996,Z2385,Z3875,Z996⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1384,(R (R Z2829 u39 39) u56 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z593 u92 92),Z1614,Z3322,(R Z593 u92 92)⟩,⟨Z803,Z2195,Z3619,Z803⟩,⟨(R Z1098 u30 30),Z2435,(R (R Z3951 u42 42) u106 106),(R Z1098 u30 30)⟩⟩,⟨⟨Z386,Z1447,(R (R u120 Z2910 120) u128 128),Z386⟩,⟨(R Z675 u30 30),Z1765,Z3412,(R Z675 u30 30)⟩,⟨(R u50 Z877 50),(R u124 Z2259 124),Z3746,(R u50 Z877 50)⟩,⟨(R u7 Z1148 7),(R u57 (R u50 Z2493 50) 57),Z4035,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1213,Z2657,(R u1 Z40 1)⟩,⟨Z496,Z1559,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z496⟩,⟨(R u71 Z748 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3515,(R u71 Z748 71)⟩,⟨Z950,(R u62 Z2343 62),Z3825,Z950⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1244 26) 57),Z2753,Z184⟩,⟨Z546,Z1589,Z3257,Z546⟩,⟨Z780,(R u120 Z2053 120),Z3575,Z780⟩,⟨(R Z1020 u92 92),Z2395,Z3879,(R Z1020 u92 92)⟩⟩,⟨⟨Z334,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u120 Z2837 120),Z334⟩,⟨(R Z598 u92 92),(R Z1629 u30 30),Z3328,(R Z598 u92 92)⟩,⟨(R u1 Z817 1),(R (R Z2217 u105 105) u123 123),Z3663,(R u1 Z817 1)⟩,⟨Z1107,Z2456,Z3960,Z1107⟩⟩,⟨⟨(R u1 Z405 1),Z1487,(R u57 Z2921 57),(R u1 Z405 1)⟩,⟨Z701,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3427,Z701⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z2271 u106 106),Z3762,(R u50 (R u26 Z882 26) 50)⟩,⟨(R u71 Z1167 71),(R (R u50 Z2563 50) u58 58),Z4049,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1220,(R u120 Z2680 120),(R u65 Z65 65)⟩,⟨Z503,Z1565,(R u62 (R u57 Z3112 57) 62),Z503⟩,⟨Z761,(R u37 Z1908 37),Z3534,Z761⟩,⟨(R Z964 u67 67),(R Z2351 u42 42),Z3841,(R Z964 u67 67)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R u26 Z1311 26) u30 30) u58 58),(R u62 (R u50 Z2771 50) 62),(R Z189 u67 67)⟩,⟨Z569,Z1594,(R (R Z3262 u123 123) u128 128),Z569⟩,⟨Z794,(R Z2059 u103 103),Z3589,Z794⟩,⟨(R Z1049 u5 5),Z2415,Z3883,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z342 7),(R u26 Z1397 26),(R Z2858 u103 103),(R u7 Z342 7)⟩,⟨Z628,(R (R Z1655 u92 92) u128 128),Z3339,Z628⟩,⟨(R (R Z859 u89 89) u113 113),Z2223,Z3701,(R (R Z859 u89 89) u113 113)⟩,⟨Z1123,Z2468,Z3982,Z1123⟩⟩,⟨⟨Z440,(R (R Z1499 u89 89) u125 125),(R u57 Z2925 57),Z440⟩,⟨Z705,Z1833,Z3437,Z705⟩,⟨(R (R Z914 u90 90) u114 114),(R u37 Z2285 37),Z3778,(R (R Z914 u90 90) u114 114)⟩,⟨(R u71 Z1175 71),Z2615,Z4072,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1194,Z2630,(R (R Z4133 u42 42) u106 106)⟩,⟨(R u26 Z457 26),(R (R Z1551 u90 90) u126 126),(R u57 Z3010 57),(R u26 Z457 26)⟩,⟨(R u7 Z723 7),Z1854,Z3456,(R u7 Z723 7)⟩,⟨Z922,(R u101 Z2311 101),Z3787,Z922⟩⟩,⟨⟨Z141,Z1225,(R u120 Z2692 120),Z141⟩,⟨Z525,Z1581,(R u62 (R (R Z3183 u30 30) u58 58) 62),Z525⟩,⟨Z771,(R u101 Z1937 101),Z3564,Z771⟩,⟨Z992,(R (R Z2381 u106 106) u126 126),Z3868,Z992⟩⟩,⟨⟨Z290,Z1364,Z2806,Z290⟩,⟨Z579,Z1604,Z3317,Z579⟩,⟨Z800,Z2191,Z3614,Z800⟩,⟨Z1076,(R Z2430 u103 103),Z3943,Z1076⟩⟩,⟨⟨(R u71 Z368 71),(R u26 Z1406 26),(R (R u120 Z2907 120) u128 128),(R u71 Z368 71)⟩,⟨Z644,(R u50 Z1724 50),Z3386,Z644⟩,⟨(R u50 (R u26 Z873 26) 50),Z2254,Z3722,(R u50 (R u26 Z873 26) 50)⟩,⟨(R u7 Z1135 7),(R Z2486 u128 128),Z4002,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1209,Z2647,Z4146⟩,⟨(R (R Z490 u90 90) u106 106),Z1556,(R u57 Z3014 57),(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z742 71),Z1869,Z3509,(R u71 Z742 71)⟩,⟨(R Z943 u3 3),(R u62 Z2332 62),Z3820,(R Z943 u3 3)⟩⟩,⟨⟨(R Z164 u3 3),Z1229,(R u37 Z2710 37),(R Z164 u3 3)⟩,⟨Z538,Z1585,Z3233,Z538⟩,⟨Z775,Z2029,Z3570,Z775⟩,⟨(R Z1017 u92 92),Z2388,Z3876,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1388 u89 89) u92 92),(R (R Z2830 u39 39) u56 56),(R u71 Z320 71)⟩,⟨(R Z595 u92 92),Z1616,Z3324,(R Z595 u92 92)⟩,⟨Z804,Z2201,Z3620,Z804⟩,⟨(R Z1102 u30 30),Z2438,Z3953,(R Z1102 u30 30)⟩⟩,⟨⟨Z387,(R Z1469 u30 30),(R (R u120 Z2911 120) u128 128),Z387⟩,⟨Z682,Z1773,Z3415,Z682⟩,⟨(R u26 Z878 26),(R u124 Z2266 124),Z3756,(R u26 Z878 26)⟩,⟨(R u71 Z1161 71),(R u57 Z2499 57),(R (R Z4041 u42 42) u106 106),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1215 120),(R u50 Z2663 50),(R u1 Z43 1)⟩,⟨Z497,Z1560,(R u62 (R u57 Z3106 57) 62),Z497⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z3519,(R u71 Z749 71)⟩,⟨Z952,Z2344,Z3830,Z952⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1245 26) 57),(R u62 (R u50 Z2758 50) 62),Z185⟩,⟨Z547,Z1590,(R (R (R Z3258 u123 123) u125 125) u128 128),Z547⟩,⟨Z787,(R u120 Z2054 120),Z3577,Z787⟩,⟨(R Z1021 u92 92),Z2401,Z3880,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1393 u89 89) u123 123),(R u120 Z2839 120),(R u7 Z339 7)⟩,⟨Z602,(R Z1630 u30 30),Z3333,Z602⟩,⟨(R u1 Z823 1),(R (R Z2219 u105 105) u123 123),Z3665,(R u1 Z823 1)⟩,⟨Z1109,Z2458,(R (R Z3971 u42 42) u106 106),Z1109⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1495 u89 89) u125 125),(R u57 Z2922 57),(R u65 Z415 65)⟩,⟨Z702,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3432,Z702⟩,⟨(R u50 (R u26 Z884 26) 50),Z2276,Z3763,(R u50 (R u26 Z884 26) 50)⟩,⟨(R u71 Z1169 71),(R (R u50 Z2565 50) u58 58),(R (R Z4056 u42 42) u106 106),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z1221 120),(R u124 Z2681 124),(R u65 Z66 65)⟩,⟨Z506,Z1566,(R u57 Z3118 57),Z506⟩,⟨Z764,(R u37 Z1911 37),Z3545,Z764⟩,⟨(R Z966 u67 67),Z2359,Z3853,(R Z966 u67 67)⟩⟩,⟨⟨(R Z191 u67 67),(R (R (R u26 Z1313 26) u30 30) u58 58),(R u62 Z2773 62),(R Z191 u67 67)⟩,⟨Z570,Z1595,(R u62 Z3267 62),Z570⟩,⟨Z795,(R u57 Z2076 57),Z3591,Z795⟩,⟨Z1051,Z2418,Z3884,Z1051⟩⟩,⟨⟨(R u71 Z362 71),Z1399,(R u120 Z2888 120),(R u71 Z362 71)⟩,⟨Z629,(R Z1656 u128 128),Z3351,Z629⟩,⟨Z864,Z2228,Z3716,Z864⟩,⟨Z1126,Z2479,Z3984,Z1126⟩⟩,⟨⟨(R u26 Z443 26),Z1528,(R u57 Z2926 57),(R u26 Z443 26)⟩,⟨(R u7 Z707 7),Z1839,Z3439,(R u7 Z707 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 Z2290 37),Z3780,(R (R Z915 u90 90) u114 114)⟩,⟨Z1182,Z2616,Z4078,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1196,(R (R Z2641 u113 113) u123 123),(R (R Z4135 u42 42) u106 106)⟩,⟨(R Z462 u42 42),Z1553,(R u57 Z3011 57),(R Z462 u42 42)⟩,⟨(R u71 Z736 71),Z1865,Z3469,(R u71 Z736 71)⟩,⟨Z924,(R u101 Z2317 101),Z3789,Z924⟩⟩,⟨⟨Z157,(R u120 Z1226 120),(R u124 Z2693 124),Z157⟩,⟨Z529,Z1582,(R u62 (R (R Z3184 u30 30) u58 58) 62),Z529⟩,⟨Z772,(R u101 Z1939 101),Z3566,Z772⟩,⟨Z994,Z2382,Z3873,Z994⟩⟩,⟨⟨Z293,Z1365,Z2817,Z293⟩,⟨Z581,Z1605,Z3319,Z581⟩,⟨Z801,Z2193,Z3615,Z801⟩,⟨Z1080,(R Z2432 u103 103),Z3944,Z1080⟩⟩,⟨⟨(R u71 Z369 71),(R u26 Z1408 26),(R u120 Z2908 120),(R u71 Z369 71)⟩,⟨(R Z647 u69 69),(R u50 Z1728 50),Z3388,(R Z647 u69 69)⟩,⟨(R u26 Z875 26),(R u124 Z2255 124),Z3724,(R u26 Z875 26)⟩,⟨(R u7 Z1139 7),(R Z2487 u128 128),(R (R Z4008 u42 42) u106 106),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z35,Z1210,(R u50 Z2650 50),Z4152⟩,⟨(R (R Z491 u90 90) u106 106),Z1557,(R u57 Z3015 57),(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z745 71),Z1870,Z3510,(R u71 Z745 71)⟩,⟨Z945,Z2333,Z3823,Z945⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1239 26) 57),(R u101 Z2729 101),Z179⟩,⟨(R Z540 u67 67),Z1586,Z3234,(R Z540 u67 67)⟩,⟨Z777,(R u120 Z2049 120),Z3572,Z777⟩,⟨(R Z1018 u92 92),Z2389,Z3877,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u120 Z2833 120),(R u71 Z321 71)⟩,⟨(R Z596 u92 92),(R Z1627 u30 30),Z3325,(R Z596 u92 92)⟩,⟨Z809,Z2203,Z3653,Z809⟩,⟨Z1103,Z2439,Z3955,Z1103⟩⟩,⟨⟨(R u1 Z392 1),(R Z1470 u30 30),(R u57 Z2919 57),(R u1 Z392 1)⟩,⟨Z699,Z1799,Z3424,Z699⟩,⟨(R u50 (R u26 Z879 26) 50),(R u124 Z2268 124),Z3758,(R u50 (R u26 Z879 26) 50)⟩,⟨(R u71 Z1163 71),(R u50 Z2560 50),Z4042,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1217 120),(R u124 (R u120 Z2678 120) 124),(R u65 Z63 65)⟩,⟨Z499,Z1562,(R u62 (R u57 Z3110 57) 62),Z499⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),Z3521,(R u71 Z751 71)⟩,⟨Z958,(R u62 Z2345 62),Z3833,Z958⟩⟩,⟨⟨Z186,(R u57 Z1248 57),(R u62 Z2762 62),Z186⟩,⟨Z559,Z1591,(R (R (R Z3259 u123 123) u125 125) u128 128),Z559⟩,⟨Z788,(R u120 Z2056 120),Z3578,Z788⟩,⟨(R Z1022 u92 92),Z2411,Z3881,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u26 Z1395 26),(R u120 Z2841 120),(R u7 Z340 7)⟩,⟨(R Z621 u5 5),(R Z1632 u30 30),Z3335,(R Z621 u5 5)⟩,⟨(R u65 Z840 65),(R (R Z2220 u105 105) u123 123),Z3666,(R u65 Z840 65)⟩,⟨Z1120,Z2460,Z3972,Z1120⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1496 u89 89) u125 125),(R u57 Z2923 57),(R u65 Z424 65)⟩,⟨Z703,Z1822,Z3433,Z703⟩,⟨Z891,(R u37 Z2278 37),Z3775,Z891⟩,⟨(R u71 Z1172 71),(R (R u50 Z2567 50) u58 58),Z4057,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1222,(R u124 Z2682 124),(R u65 Z69 65)⟩,⟨Z509,Z1571,(R u57 Z3123 57),Z509⟩,⟨Z768,(R u37 Z1913 37),Z3546,Z768⟩,⟨(R Z969 u67 67),Z2370,Z3854,(R Z969 u67 67)⟩⟩,⟨⟨Z285,(R (R (R u26 Z1314 26) u30 30) u58 58),(R u120 Z2783 120),Z285⟩,⟨Z571,Z1597,(R u62 Z3268 62),Z571⟩,⟨Z796,(R u57 Z2080 57),Z3596,Z796⟩,⟨Z1054,Z2420,Z3885,Z1054⟩⟩,⟨⟨(R u71 Z365 71),Z1400,(R u120 Z2892 120),(R u71 Z365 71)⟩,⟨Z631,(R (R Z1657 u92 92) u128 128),Z3382,Z631⟩,⟨Z865,Z2230,Z3718,Z865⟩,⟨Z1128,(R Z2482 u128 128),Z3987,Z1128⟩⟩,⟨⟨(R u26 Z446 26),Z1529,(R u57 Z2927 57),(R u26 Z446 26)⟩,⟨(R u7 Z714 7),Z1842,Z3443,(R u7 Z714 7)⟩,⟨Z917,(R u37 Z2291 37),Z3783,Z917⟩,⟨Z1184,Z2618,(R (R Z4105 u42 42) u106 106),Z1184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1708305 ok1708305)
