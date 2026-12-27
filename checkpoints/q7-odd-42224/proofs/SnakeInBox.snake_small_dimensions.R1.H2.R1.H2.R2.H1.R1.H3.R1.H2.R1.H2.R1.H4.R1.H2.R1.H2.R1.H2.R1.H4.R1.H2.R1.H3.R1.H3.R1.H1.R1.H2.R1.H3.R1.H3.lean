import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2482338 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13893009460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 44535120437257) (lf 128108474212521)) (node (node (lf 647215) (lf 125357748158536) (lf 647215) (lf 647215)) (lf 15906218149) (lf 5704933395) (lf 2056371)) (node (lf 7822122132367603810436) (lf 1499191) (lf 977398781112287384) (lf 3178785)) (node (lf 10805829783) (lf 34638576148511) (lf 6913024035) (lf 13892780056))) (node (node (node (lf 4630814725) (lf 15033876534) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 8560262138234951729288) (lf 7315742821)) (node (node (lf 9731940489) (lf 125358553464916) (lf 9731940489) (lf 9731940489)) (lf 16040583343) (lf 119311307530437) (lf 7986798647)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 51132995575837) (lf 3211615)) (node (lf 123705863954585) (lf 12953575601) (lf 130307766132901) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 1572931) (lf 1237127) (lf 1237127)) (lf 468400752277372936) (lf 6241755205) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 16913317990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 4353854988144777773126) (lf 17114816747)) (node (lf 119307817394327) (lf 833265998702641304) (lf 52232909938719) (lf 12214255623)) (node (lf 12013854883) (lf 55531042054213) (lf 131407277777063) (lf 109962437656616))) (node (node (node (lf 110511187370117) (lf 14228676692) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 1712335) (lf 1007667)) (node (lf 46732801122309) (lf 12550824099) (lf 5973401673) (lf 1148555359906676926)) (node (lf 981871590655615122) (lf 16980074669) (lf 123710025212065) (lf 15436144742)) (node (lf 55528357404677) (lf 125908377182341) (lf 7047274569) (lf 11543371820)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 8412526040113757855876) (lf 3837319128084159971336) (lf 128108407095464)) (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 14698586323) (lf 9224480056518695862450)) (node (lf 47830433718291) (lf 531458844581576726) (lf 4501428942933745877018) (lf 3211583)) (node (lf 12819095707) (lf 106115691372719) (lf 15772475619) (lf 125354526933016))) (node (node (node (lf 13221568645) (lf 17047142454) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 876635) (lf 7315693613)) (node (node (lf 11879587985) (lf 15034138710) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 117112149942421) (lf 17114783927)) (node (lf 7896026205551489900678) (lf 106115288719541) (lf 139103053766869) (lf 3342703)) (node (lf 123705863938193) (lf 12953460897) (lf 9003074085041039229124) (lf 117658213859356))) (node (node (node (lf 22541666164741) (lf 1695936) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 14832771277) (lf 140203773485287)) (node (lf 46730922074131) (lf 3557187603) (lf 122610110881943) (lf 16846119099)) (node (lf 119307280490633) (lf 549473243359494170) (lf 123710025195679) (lf 1572999)) (node (lf 29139809902627) (lf 55531042021381) (lf 9076870068535266394278) (lf 117659019165736))) (node (node (node (lf 110512261177481) (lf 1835203) (lf 110512261177481) (lf 110512261177481)) (lf 32438613270563) (lf 1712209) (lf 549504032302579762)) (node (lf 117108525670547) (lf 3557179428) (lf 5973385241) (lf 3195139)) (node (lf 1286173) (lf 16980123829) (lf 123709890896033) (lf 2080903)) (node (lf 99517145063587) (lf 1630279) (lf 7047258185) (lf 15033794604)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 119311039013061) (lf 15906726115)) (node (node (lf 1695903) (lf 15301640271) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 14698569875) (lf 16443547861)) (node (lf 47832447049751) (lf 105015777091751) (lf 14967070931) (lf 3342661)) (node (lf 14966841503) (lf 140200686117023) (lf 1876069) (lf 92369446043676))) (node (node (node (lf 13221666949) (lf 13893058618) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 1925325) (lf 130307900350637)) (node (node (lf 1204243) (lf 17047404630) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 121510330671253) (lf 1144050110474928310)) (node (lf 396334361072549908) (lf 106115288719513) (lf 139103322218701) (lf 10200743943)) (node (lf 123708011454617) (lf 680003) (lf 9003074083391570215076) (lf 16912711708))) (node (node (node (lf 40133852274697) (lf 15302393956) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160359) (lf 13758931085) (lf 1144045712696787118)) (node (lf 15944596496389) (lf 3959840803) (lf 9076798002144061571222) (lf 1139548161054703836)) (node (lf 7969822186296669536392) (lf 9224227823600260169882) (lf 140202699612375) (lf 1105999)) (node (lf 29140078370853) (lf 117111747322053) (lf 9076870067985174806694) (lf 16912810024))) (node (node (node (lf 7379454313395251101828) (lf 2064451) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 123709085556937) (lf 2007251)) (node (lf 117108525703317) (lf 3557064724) (lf 119311441764505) (lf 3326211)) (node (lf 8117288054694580748428) (lf 16980025517) (lf 1013431976714698912) (lf 98966247473176)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 57731139051561) (lf 17047060524)))) (node (node (node (node (lf 2483101701) (lf 12214460470) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 119311039013001) (lf 16846282987)) (node (node (lf 3288473609) (lf 2080847) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 414379549934632980) (lf 974951)) (node (lf 100615985504407) (lf 105015642742935) (lf 16846119067) (lf 3195211)) (node (lf 18143888220177) (lf 140200551833775) (lf 486445941139210276) (lf 102265050841116))) (node (node (node (lf 188423) (lf 125356808634426) (lf 188423) (lf 188423)) (lf 22542605918217) (lf 1925315) (lf 130307497500845)) (node (node (lf 14161191059) (lf 2080992) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 9002984002601856041108) (lf 17114833147)) (node (lf 88520954929301) (lf 101716973658265) (lf 139103053717661) (lf 11275395112)) (node (lf 1335331) (lf 1728707) (lf 4353927054535982596134) (lf 100066832859176))) (node (node (node (lf 79791760533807327459983364) (lf 13423370312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289417) (lf 663631) (lf 974947)) (node (lf 46730922074117) (lf 12148170899) (lf 1777753) (lf 140203773386943)) (node (lf 32437673631771) (lf 16980123835) (lf 9371954918371161129118) (lf 1835015)) (node (lf 55528894308389) (lf 117111478853765) (lf 57731273498697) (lf 102266124582956))) (node (node (node (lf 42334217805837) (lf 13422420040) (lf 42334217805837) (lf 42334217805837)) (lf 486415151055323172) (lf 941365585509941392) (lf 2023635)) (node (lf 117108525670533) (lf 12416622757) (lf 123709622493385) (lf 3211535)) (node (lf 4228112407) (lf 1135012671697289372) (lf 6913040483) (lf 10201096216)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 7047028777) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (lf 8412526040113757855906) (lf 3837319128084159971396) (lf 128108541542600)) (node (node (lf 9961593105864873607174) (lf 16913072200) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 6107619411) (lf 1859795)) (node (lf 7822230220957683957892) (lf 30239992635415) (lf 1008925627905540248) (lf 3178789)) (node (lf 12819112095) (lf 1432179320012783646) (lf 15504023779) (lf 116558433779736))) (node (node (node (lf 2508919334607006007301) (lf 125356540198966) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127004935774371) (lf 8560262142083443769480) (lf 7315742765)) (node (node (lf 10805715081) (lf 126458065109076) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 119311307530389) (lf 7986667575)) (node (lf 118209782210711) (lf 9076626847213796245654) (lf 123709890978005) (lf 3244383)) (node (lf 123708011454623) (lf 12953575585) (lf 128108474179749) (lf 10469629980))) (node (node (node (lf 1368199) (lf 1597632) (lf 1368199) (lf 1368199)) (lf 468400752277356552) (lf 7315497029) (lf 7449960551)) (node (node (lf 1220629) (lf 17047535718) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 4353854988144777773078) (lf 17114816731)) (node (lf 88520954912905) (lf 864792845361676440) (lf 1576312102422429726) (lf 12214919222)) (node (lf 8338730055520019054755) (lf 46734143692805) (lf 128108608413863) (lf 11274936360))) (node (node (node (lf 110512261111941) (lf 14362001475) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 1695943) (lf 811091)) (node (lf 86321931657363) (lf 12550824083) (lf 48934106505241) (lf 1148553160883421374)) (node (lf 981886983952629915) (lf 16980074653) (lf 123710025179297) (lf 2064391)) (node (lf 55528894275589) (lf 7822338331541218279556) (lf 7047274537) (lf 13892943916)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 3837319128084159954952) (lf 1925227)) (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14295916691) (lf 16980549861)) (node (lf 30238650343447) (lf 531454995955236886) (lf 14967087323) (lf 3350935)) (node (lf 14966579355) (lf 106115691372703) (lf 15504007331) (lf 126454038577176))) (node (node (node (lf 10000375941) (lf 12886425658) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 12175328519692063703106) (lf 7315497005)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 3288703017) (lf 121510599237829) (lf 16577781975)) (node (lf 7896026205551422750854) (lf 101717107974313) (lf 123709890928845) (lf 3252619)) (node (lf 123708011454621) (lf 869299194036617376) (lf 9003074085041039229092) (lf 15033663516))) (node (node (node (lf 40133852209157) (lf 14228652116) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 15906513101) (lf 140203773485231)) (node (lf 29139004465171) (lf 3959873587) (lf 122609976533143) (lf 16980599021)) (node (lf 6789122479188201341064) (lf 549473243359428634) (lf 140202833862871) (lf 1597575)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 8781695141208057757862) (lf 15033761832))) (node (node (node (lf 110512261243017) (lf 15301640259) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 5436448841) (lf 2023669)) (node (lf 117110136283283) (lf 3557179412) (lf 5973286937) (lf 3227907)) (node (lf 10805813403) (lf 12953428125) (lf 1013431976714764496) (lf 85772107743256)) (node (lf 125905424130211) (lf 56630687899719) (lf 7047258153) (lf 125355869110316)))) (node (node (node (node (lf 1597603) (lf 12886392886) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 128107132035269) (lf 16846266603)) (node (node (lf 1695919) (lf 15436734566) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 8043744303020015894674) (lf 16443547829)) (node (lf 84023517438318590189256710) (lf 105015642841255) (lf 16846151899) (lf 3211591)) (node (lf 8191210140627843104918) (lf 140200551866551) (lf 486445941139456068) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 116560715481146) (lf 13221798021) (lf 13221798021)) (lf 8486322024707362447494) (lf 1794255) (lf 139104127639725)) (node (node (lf 1543675923) (lf 15302656100) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 9003002018649834406084) (lf 2056315)) (node (lf 396330512580509704) (lf 101717107875993) (lf 123709890863261) (lf 10201653272)) (node (lf 123708011454609) (lf 811075) (lf 9003074085041038983332) (lf 17046929436))) (node (node (node (lf 40134926016521) (lf 15436611686) (lf 40134926016521) (lf 40134926016521)) (lf 97318121808009) (lf 15906611405) (lf 1144045712428351662)) (node (lf 29139004497941) (lf 12282405043) (lf 9076770979996205891734) (lf 140204578824415)) (node (lf 7969822190145161576584) (lf 12953542837) (lf 140202699612319) (lf 1695879)) (node (lf 24741763391493) (lf 125907840344261) (lf 1908841) (lf 17047027752))) (node (node (node (lf 7379454317793297612932) (lf 2064579) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053937981860438178) (lf 123709085556881) (lf 2007219)) (node (lf 99516071190661) (lf 12416622771) (lf 123709622509769) (lf 3178761)) (node (lf 1302559) (lf 16980025501) (lf 1013431976446263456) (lf 100065759117336)) (node (lf 125905692598437) (lf 127008023060679) (lf 860233) (lf 100067638165556)))) (node (node (node (node (lf 4630585349) (lf 13893025846) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 5435957257) (lf 2080975) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 396363501956268052) (lf 974935)) (node (lf 118208171548823) (lf 135802505322647) (lf 9224371956933029675162) (lf 3244363)) (node (lf 1297054836638056464) (lf 140200551833759) (lf 130307497681093) (lf 12886179868))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 1925339) (lf 139104127393965)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 9003002017000365523092) (lf 16980599019)) (node (lf 84122774184073) (lf 106115288604825) (lf 8265136760400524181660) (lf 11543830572)) (node (lf 3615787041520735256611) (lf 1859779) (lf 4353900032388126785574) (lf 102265856147496))) (node (node (node (lf 84122371432581) (lf 647235) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 647239) (lf 974931)) (node (lf 46732801155093) (lf 12550856883) (lf 48934106603593) (lf 1148555360443678942)) (node (lf 50031738724379) (lf 12550840477) (lf 9371950412022486253726) (lf 1835143)) (node (lf 55528088969221) (lf 125907571875973) (lf 57731273498665) (lf 12886310956))) (node (node (node (lf 918828891648401540) (lf 116561655005256) (lf 918828891648401540) (lf 918828891648401540)) (lf 486415151055323148) (lf 1728595) (lf 2023603)) (node (lf 117110136348821) (lf 12416622741) (lf 123709622493337) (lf 3244303)) (node (lf 6375596055) (lf 1135009372759752860) (lf 7181475939) (lf 13087473688)) (node (lf 125906229502117) (lf 1646665) (lf 128108608659657) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 3246987285079943315464) (lf 128108541542568)) (node (node (lf 1187975) (lf 17047289928) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 5839151123) (lf 1859763)) (node (lf 1237015) (lf 279253416822489110) (lf 1794139) (lf 3211559)) (node (lf 14966595743) (lf 106115691405495) (lf 15772459235) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 8560262142083443753096) (lf 59930565189677)) (node (node (lf 11879456905) (lf 16913170516) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 121510330785989) (lf 17114783975)) (node (lf 6715326495144419672198) (lf 9076653869361651826838) (lf 139103322218715) (lf 3211631)) (node (lf 106113677893785) (lf 12953526449) (lf 130307497435301) (lf 13892812828))) (node (node (node (lf 1630343) (lf 13423345736) (lf 1630343) (lf 1630343)) (lf 97318121824421) (lf 5167947789) (lf 7449927727)) (node (node (lf 15944596496403) (lf 2081020) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 4353827965996922093590) (lf 17114816699)) (node (lf 101715631349909) (lf 279255615845777434) (lf 123710025195735) (lf 12483354682)) (node (lf 1351717) (lf 55530236715013) (lf 131407143297191) (lf 13892911144))) (node (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 1827023) (lf 811059)) (node (lf 99516071190675) (lf 6863008549520194945170) (lf 5973401625) (lf 9408965512754617893054)) (node (lf 981886983818403986) (lf 12953493677) (lf 123710025113761) (lf 2064519)) (node (lf 88255274414894044026257412) (lf 8412634141899923931268) (lf 57731273269289) (lf 116559775957036)))) (node (node (node (node (lf 1335431) (lf 16912908340) (lf 1335431) (lf 1335431)) (lf 30239321546787) (lf 114912455614661) (lf 4501501009324950700074)) (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 14698602707) (lf 16980549845)) (node (lf 47832447000599) (lf 531458844581478422) (lf 14832853203) (lf 3178821)) (node (lf 12819095703) (lf 140200686117047) (lf 15772442787) (lf 16912678936))) (node (node (node (lf 13221601413) (lf 13087752250) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 1679555) (lf 59930162339885)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 3288702993) (lf 121510599237781) (lf 16577781943)) (node (lf 1253401) (lf 101717107974297) (lf 139103322218709) (lf 3187075)) (node (lf 106113677861009) (lf 565315) (lf 8707908163813707907236) (lf 125354795368476))) (node (node (node (lf 40134925950981) (lf 14362869846) (lf 40134925950981) (lf 40134925950981)) (lf 128104984289447) (lf 14832738501) (lf 140203773452463)) (node (lf 46731190509587) (lf 3691405347) (lf 9076798002144061571270) (lf 16980549853)) (node (lf 7969714099905612644488) (lf 549471593488007194) (lf 123710025162911) (lf 13422878792)) (node (lf 29140078338083) (lf 97926681079912863791333380) (lf 9076843046387410583718) (lf 125355600674856))) (node (node (node (lf 6198790635083801870468) (lf 15302418532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 5436416017) (lf 2056437)) (node (lf 86321931657349) (lf 29140413874196) (lf 123709622509781) (lf 3252619)) (node (lf 10805813397) (lf 16980123821) (lf 8302034753247350751392) (lf 92369177608216)) (node (lf 125905692565667) (lf 98530627489893313900199942) (lf 7047258185) (lf 126455380754476)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 114912455598217) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 2064463) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 1744981) (lf 16443416757)) (node (lf 100615582834835) (lf 105015642841239) (lf 14967070875) (lf 3227975)) (node (lf 1318945) (lf 140200551866543) (lf 486445941139456036) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 117660227125306) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 1925327) (lf 139104127590605)) (node (node (lf 10134659219) (lf 15436873830) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 8117540287063797563540) (lf 8255266875)) (node (lf 396334361072549896) (lf 106115288703145) (lf 139103322218653) (lf 10469212167)) (node (lf 7084274890716363292816) (lf 1614019) (lf 1892455) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 2064576) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 14832738445) (lf 7449976913)) (node (lf 46731190542357) (lf 12550840499) (lf 9076798002144061472918) (lf 140204578693311)) (node (lf 7969822190145161560200) (lf 12953542829) (lf 140202699579551) (lf 14228185172)) (node (lf 55528357437477) (lf 112713432342661) (lf 7047274597) (lf 98967589650476))) (node (node (node (lf 24740957921293) (lf 2080835) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430763) (lf 123709085524113) (lf 2056439)) (node (lf 117108257235077) (lf 12148170917) (lf 123709622509721) (lf 3211529)) (node (lf 4228128799) (lf 16979959965) (lf 1013430876934635680) (lf 102264782405656)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 860201) (lf 102266661453876)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 7969930299079227113608) (lf 9224444023324234498218)) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 414379549934518292) (lf 974903)) (node (lf 118209782161559) (lf 7010591510958326464662) (lf 1810525) (lf 3342667)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 125909316706469) (lf 10469531676))) (node (node (node (lf 581639) (lf 16912957498) (lf 581639) (lf 581639)) (lf 468400752277372964) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 12013756563) (lf 16913301604) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 9003002018649834291348) (lf 16980599003)) (node (lf 119307280507029) (lf 864792845495992488) (lf 9298154428528259072156) (lf 12080021511)) (node (lf 11208532131) (lf 1613893) (lf 4353927054535982366758) (lf 12886278184))) (node (node (node (lf 92918464454789) (lf 1597519) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 778319) (lf 974899)) (node (lf 46731190509573) (lf 12282388643) (lf 5973401685) (lf 1148555360443678910)) (node (lf 10404368998033204142098) (lf 16980074677) (lf 123710025212121) (lf 15301640199)) (node (lf 29140078338053) (lf 125908377247941) (lf 860263) (lf 13087637548))) (node (node (node (lf 918828892453707908) (lf 117661166649416) (lf 918828892453707908) (lf 918828892453707908)) (lf 486415151055273996) (lf 5839167571) (lf 2056419)) (node (lf 117110136283269) (lf 12148056213) (lf 119311307448473) (lf 3277079)) (node (lf 6375858207) (lf 1564735) (lf 6778806307) (lf 109961363914776)) (node (lf 125905692565637) (lf 44535120453701) (lf 128108608659625) (lf 109963242962996))))) (node (node (node (node (node (lf 1335429) (lf 15033860148) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 3837319124235667931144) (lf 128108541313192)) (node (node (lf 1302673) (lf 14227767375) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 14430150867) (lf 1728691)) (node (lf 30238247673875) (lf 531458844581576742) (lf 6376104027) (lf 3326247)) (node (lf 10671579287) (lf 140200686117051) (lf 15369789603) (lf 15033630744))) (node (node (node (lf 11074084997) (lf 16912924726) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 647245) (lf 7315693645)) (node (node (lf 14026940553) (lf 17047388244) (lf 14026940553) (lf 14026940553)) (lf 3288719401) (lf 121510330785941) (lf 17114783959)) (node (lf 7895918115861830975622) (lf 9076653868811560468630) (lf 123709890977949) (lf 3285391)) (node (lf 123705863938201) (lf 12953526433) (lf 134705543946405) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 1572943) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 14027432133) (lf 13503516619794991923246)) (node (lf 29138736029715) (lf 3557187619) (lf 4353854988144777674774) (lf 16846250171)) (node (lf 119307817394325) (lf 549473243359494186) (lf 140202833862875) (lf 1572871)) (node (lf 24741763391523) (lf 55531042086981) (lf 9076870068535266394310) (lf 116559507521576))) (node (node (node (lf 110511187435657) (lf 1835075) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 1958095) (lf 679987)) (node (lf 117108257235091) (lf 1482805) (lf 5973385289) (lf 3162371)) (node (lf 981886983952621714) (lf 12953493661) (lf 123709890961617) (lf 2080775)) (node (lf 95119098552483) (lf 8412670172895966150788) (lf 860261) (lf 117659287601196)))) (node (node (node (node (lf 1335443) (lf 17047126068) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 110514274869385) (lf 16040960235)) (node (node (lf 1433759) (lf 1835087) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 14430134419) (lf 16980549813)) (node (lf 47832446984211) (lf 4353710854812276670486) (lf 16846135515) (lf 3227973)) (node (lf 14966579351) (lf 140200686117039) (lf 8634112179769926238370) (lf 17046896664))) (node (node (node (lf 11074183301) (lf 12482895930) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 1794253) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 16913186902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 119311307415701) (lf 16577650871)) (node (lf 13745439023113) (lf 106115288719529) (lf 123709890928797) (lf 3219847)) (node (lf 123705863905425) (lf 581699) (lf 9003056068993060733092) (lf 126454307012636))) (node (node (node (lf 22541666230281) (lf 1835200) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335497) (lf 15906480325) (lf 1076488969238724782)) (node (lf 46732801122323) (lf 3691405331) (lf 8191327264458147414166) (lf 16980484317)) (node (lf 7969822190145161576596) (lf 12819325107) (lf 140202833862815) (lf 647175)) (node (lf 55528357404707) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 126455112319016))) (node (node (node (lf 7379382255801213173892) (lf 15436636262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 12396576851988690042896) (lf 2007267)) (node (lf 99516339658901) (lf 29140413874196) (lf 119311441764553) (lf 3260675)) (node (lf 14832345237) (lf 16980123805) (lf 1013431976714764448) (lf 94568200896536)) (node (lf 125906229436579) (lf 98531217785703672605851654) (lf 7047258153) (lf 16912842796)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 128106595131529) (lf 16040943843)) (node (node (lf 1187857) (lf 2064591) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 414379549934633028) (lf 2023543)) (node (lf 118207768879251) (lf 100617327796375) (lf 14698569883) (lf 3342663)) (node (lf 18144022470681) (lf 140200551866527) (lf 468429893160960036) (lf 100066027552796))) (node (node (node (lf 73735) (lf 15033909306) (lf 73735) (lf 73735)) (lf 1384489) (lf 1794243) (lf 139104127590573)) (node (node (lf 10403094675) (lf 2064608) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 9003002018649834406036) (lf 8255135803)) (node (lf 396334361072533512) (lf 106115288703129) (lf 139103053717709) (lf 10470088732)) (node (lf 8264866511433774596240) (lf 1630403) (lf 4353927054535982596166) (lf 98967321215016))) (node (node (node (lf 79790579942186610048679940) (lf 2080960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447385737) (lf 15906480269) (lf 495455339618631728)) (node (lf 29138736029701) (lf 12148170915) (lf 9076798001593970114710) (lf 140204310257855)) (node (lf 1269787) (lf 12953542813) (lf 8265145767599913156766) (lf 14362402902)) (node (lf 29139809902597) (lf 125908377215173) (lf 7047274597) (lf 100067101294636))) (node (node (node (lf 24740957888517) (lf 2080963) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 1008921229322191048) (lf 2023651)) (node (lf 117110136316053) (lf 12148170901) (lf 119311441666201) (lf 3162383)) (node (lf 4228112411) (lf 864793395117523100) (lf 1859683) (lf 12886147096)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 7047028777) (lf 12886376500)))) (node (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 96218610196643) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 2951695242168969035784) (lf 15034122324) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452263) (lf 121510599237843) (lf 7986798679)) (node (lf 100615985488019) (lf 9076653869361651925158) (lf 51133398294557) (lf 3211601)) (node (lf 106113677910169) (lf 12953575609) (lf 130307766132933) (lf 13087506460))) (node (node (node (lf 1122439) (lf 17047175226) (lf 1122439) (lf 1122439)) (lf 468396903785332744) (lf 1679437) (lf 1135037413930401964)) (node (node (lf 14161240211) (lf 17047519332) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 1761367) (lf 16980598971)) (node (lf 88520954929289) (lf 864792845495992472) (lf 1826911) (lf 12080701492)) (node (lf 11476983971) (lf 46734412161093) (lf 131407277777095) (lf 13087604776))) (node (node (node (lf 92919001325701) (lf 1695939) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 909391) (lf 1007699)) (node (lf 46732801187861) (lf 12282388627) (lf 48934106603545) (lf 1148555360443547838)) (node (lf 837756402579759250) (lf 12550774941) (lf 123710025212113) (lf 15301927012)) (node (lf 55528894341157) (lf 117111747289221) (lf 7047274569) (lf 109962706092076))) (node (node (node (lf 385041) (lf 15034024008) (lf 385041) (lf 385041)) (lf 15906250925) (lf 6107603027) (lf 2056403)) (node (lf 6641530511650192507012) (lf 9002839869819446395028) (lf 123709622395033) (lf 3244315)) (node (lf 10805829787) (lf 34638576148527) (lf 7181492323) (lf 10201194520)) (node (lf 125906229436549) (lf 40136939708425) (lf 128108608430249) (lf 12080242740))))))
set_option maxRecDepth 524288 in
private def p2482338 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143e354854f12aa1a0436f450b8a1e142c36f4a3994721b7c1128a638d020c7a530c03102051d16418874494bf01ac0aa4a5d858a296e06d82ea94b3037c46b470181061bdc396870094af192436e490f88ca11842b944d5808200fc48744cf899e19e426a4a5584160c1a529c1d90fd5294634d869d103d0f9e1da83e68a7b05a429e4a4f85862382526c3f30999292e08b84d092bb0c8418f811912b9292608a814a948f089418f4a45805e040a286c50d0a161332521c38b07120252520c37d135928fe0ef81d10f9928f633f86da94770744503492f857a24ba51cc6a90dc21b7c23386810c320c7c114864e946f0e641cd8094946b11d42b94a33823a054a466c3eb14611b8e03280ae8dc31b8c33a86e08b6710c446645ad8b6619bc2d64a3188fa13124d0c063134128be32e82ea8e8b1d1404a4a2d8d5e1a22515c61b04e528a627389d884db09b40e14a2780d2098a4c6c66b0cde2632373c72d0dce0002387c72b0e1d289636f837d060d288e114806b04c528861de8496943f1a942c58688943b177c1f58402927b0cbc49e4a0181be2804175471d8d1a14e425d84b5090e140a215c71d0855286e0ec85eb048528661058326942f0b0c1854a158cf212ca509c5290a35284629784f9096924d61918321053a24d2507c31d0642091c33582fe941b1a5417f84bd8d0e12e225ac4b50ce212f2505c675063d28260358420940f0b0c1744a058216041c46d4a038782277a500c667093127fe110890293fb0434351830893f70fac2dd49f985760acc04a46f98df2020a46ac6b910ae23541b4880e91ab1ae435f883f11aa261e06188de92cb1ae44e788a709fa261a46ac6b9139e229c4fc878f0cda1aec43b889b12ca235442b867f096e12ec27e83bd07ba221445f85f306da1fc44a4c1df129127e635c88570d721afc41f836f06d21ecc40789f781a6237a4edc2eb05d2034c0ef89da93eb12ec4f9c0c305d527c60ec80d305d9062e33f866d03150d061b48340831715d422384b282cf062c0b349ef851e09d24f6c229063d27ae23e849893d311442d849e582420c8a4e7c9e5139d279e34e88288e371c6c21549e58d72278e1b4885693c311f424b49df8af2164a4eec11d09a517a61e085e90b31276e3f883750f6527662cb86630935275e08e832093ab1a6446149cf8d7227244e749d3838a0bb24e8c5fd0b55273e35c880f0d7e20fc16287b3139b037c17549cb81b60bb24e4c36f10ad271e0ef82ee938b04fc12d49878d7221dc44d89650d7619fc33689869387088418f49c187ba16c24dfc1d3048526f6108837f060d26ee33f866d07a213bc25949b980aa13ac09949b787b616ba4dac2c511d126ce4cc81f904c216ac2d7844f00520f8a476c1a111d926c608e8322935f160c35583f30bf617324d6c6a104260c1a4d5c5fd04b926a601c803b0615269e2ed82130479269610985e5047d2676294899c8413036c17842038406001c10449a3835a0af419d83aa934307e4130499f87ba12ca4cec4890975266e2c183d70bf616ba4ccc69103f20f842d749978d161ae42c186490c5e172436e861d0b56088c113838703e609c24cac48d0999264e08c809493230714174498f8b0a16a24c6c2290b99262e07a84b8931301841ec8420930f23541e884b2930b15e42ca498387f217fc1fa49818312057a4bfc47d098525f6203809b080525ee23d84d092f30a74131497787ae16a238cc719085525d60fb82fe92e71aa41904397872a0e5c04a49718a961a9c36f496f8a721a3424384b692db1afc36288c492d70b1417749698d0612da0d3c1a5034e213a4b3c4710ae9259635d86bd0879258e1c783910129258613181bd04c9257e1c2832092bb089404a495b8c6e16aa4acc61f0a3a1b424abc56b0aea06140da49558d520e6c1904953889e11343684951845209824a7c6b90da125361f986ab09a5252e24584b88b8b171437249498c5216624a3c69107ae16ba4a2c22105ba0c8a4a1c38d0d521b724a0c015076a0edc210493f85860bb249ec225126724cc1c4893b8cf60c9249cc22105ba0c7249bc293126b060c04a493387120c72498c2b5044a098a497c2b5012924b61328263037a081a495c5790bae165a494c489096d249e0d8814c922b1a443418587122a12e2492c6a709a1248e34686b9119d24861f985cc922303ac488491f8c5224762f3859884bf180412f491b89fa039c0a8491986720cec3fb486190c2005248bc7551112025248ac0e70029244e23e84dd0935244624580c0905b20b43a28014921f13fc0d88152921b0cdc19c87bc92171a3c34a88a49213180419c81f704c1241e0c58160920b020c21586f90e5e1c62481c31f0646063409349018d0612842d748ff8a5a12da47ec48709a523ee2c185fd0b9123e624384d091ef062428d48f5842616e2479c4e510f923c624384cc91df039c24584b691db06bc04a48eb8d4216e4332830a91d3074417448e783be0ba2472c1a303660252471c3bd093523860ec82e891bf0b1417548dd89221a22102c005001e081246dc00101061ba439786f88ddb0004375c6ed0dd5236616282e891af0b0c17548d58a5214dc21e48d3810e02241ce48d1800210ac375872b0e35233e29686d0919b10ec29e443988720052465c2170c8a16e2464c3d70965231e2f385dd1175) (ReplayFast.packedGroup 6 0x16ba58ec54b11e119be337868309712c6e1b387989633192c36e49a580aa17943508213134a2a04185824103a60aa45024b17853e08ba090c121091e253258ac38106fe1bba589c49105b21a22588c57b15750a2e38883cc850b0a2c142823c961f15ec2c949bd859626f2313c2cb0216189a586c6630b75079637381e496171c6c2be86ec9603152c5804b098d5a162c11585c890eb0b2c4d647678ece21d44824b0789d621ea4b9c38d12e52b4602a84088ec30b643b049a995a20f323a0c9a90e81072e2be81ca960b160c2fd85aa95872b0c37c890491c7030c4714b03871a25c2580c4f30add2bfe246868895fb190c2db4afb95f21bb44dfc049137d2be60e3820d04791c0e1838a910611079638181e495ef161c2d84acb8d2622f2313c381061118863108acb0c4e1bda57ac89700260024008879e95e7034c1754af186da1f923fdc8890ff52bbe0278199026d2bb634d897e95d71a743f94ae983b20bb2573c2ab0fb52b961b4882a8397072c2ca4ae386d21dda570c1c50479006611e801904812b7e02a823e95bb16042dd4adb81aa2b661b483730f352b5e1dc83bb0d112b561b48ad386e21f6a568c0490042090a567c4990882126a566c6e90e09142623f815b0a3e141c28446f987620eb424d450788fe141c24c408381061be438686e909021c0624c849b08820f320cdc70103352b2e3108599078e1bda564c7c50012004c008872a8c4318842bd8594958f0f4c2fd85a8958b165411e8577041617223fdc0090ff52a7e4248a9e952b002454a4a5383a2294a561c039006e04ca560c1d10bed2afe2bc85db0b292af631a862f0eab20043aa4abb83aa165255cc2d3048609040e2820b05fe0c8c061810502652ade307864e956b0c7c191818d016a049a559c81b00260024008876095630a741184aaf83fe26da556c5c70b9a0a7c3284aab852a193a554c3c10b2d2a9e37786fb07dd20b6004882c8bef01542fb8242837709a42c081ba954b0aa403a827c952f002454b4aa38556090a550c48109311d56009801100121d5254fc013002200243ab4a9d8c5217a254dc2d70f3d2a6626784d1008a1234247801307712a5e00880130e4d20b6009801110592a5600980110e6d1fee00987fa9527037403b83c3009a074c0114a91842208345024a8f83aa269a546ca0504220a941204a81841a071c11f4a138c3e16524cec5af0b56113c1f14997810e0afa4c1c1d5048525a635286490b8d23ce336867f096d093e0a6824f029d2326337896890ef21dc479877c90ef1384275878490e7133c26886ab07ed21be34885850d1121b617182e1086d21a634888c890cb114c22784ba90c32754115872c90bf15ec334485d8d2216c242cc66d0cfe12e2421c6730d0e12ea40ac2c30611172e2e586770b9d1fee00887528fbb0ed425d47bf8bfa265a26fc6a309bd00563ad80148f3f1d9442c477b8e661dea3b0c74310291d5e3a488428eab1cfc3fd47538eaa21823a6c7570fb91ce63b087be8e6f1cdc3cf472f8ebe1cba396c7690e591cae39c872a8e4f1cec39347198e9a1c623a8c6bd13391d2e2318982887b1d4c21e470b8ea21c2a1dbc045076d0fe623183f887eb118c1fa43f788c60fda38ac7530e290fc622d83f087df116c1f743ed88b60fb21f8c3af07e10fbe1d783ee87db0ebc1f6443d8e9610f2009c01308790026004843c8023004421e401590d2005242cc87300291dee3bd8014902b205400a4843908600523fdc7fb00291f7643280148f7f21bc00a479f8f3e0052397c86d00291cb643b80148e571efc00a47278fba005238cc85900291c5642f80148e17217400a4437886e00521dbc3b700290ee61dc8014885b10b400a43b5876a00521ddc3bb00291bc638586f08e0f1c2c38340018e4e000237dc72b0e291bde39787188dd31cbc37440838e5a1bdc04146ef8df6020a000c6ef00011bc6378800092bb0ccc4ae4a05807228124d9c0091365265e352899693d713744f549158776245226fc4df1501143e1cd850e831714ac0c548cb8d42232a4cec4891425262627e8988930b175c4c24983876e260a498c32f126124260358908843b00ec10e42198076086210dc03b04350f361d683cc8c8f117c323454388ba150a1e7c3ad079d0f2e1d683ca80b300dc02c4057806e015a1f8c03d07e10fbe01e83ee87db00f41f6446f88b211ba089c0390225266e348899a88f31a344ce43e3876a0f8a038c03f00e101b601f806c80df00fc037446188c211e223bc46108ed049e020812682570104095412580820492094c041025108ce02182328463010c118464f88ce193a117c043045d08d602182348ab311942ac44938772124a1f2c3b507c9194623386508ca7119c329458f8776163a2adc4650ab5155e232855687f30edc1fc43f5876e0fd21fbc3b707ed01ce01f807294570a6c5154a8b88ea0252544c5790b712a1e1c683aa950b152c2b74a838d560fcc2e34a8188fa04342614a0987e6282253fc0db145d29f6086830a94f719dc33585b08dd31ba40004a7980ba096a53bc213047d1816302842494eb0b0c1834937815224da539c24b029529c62c381c294df19942ca4a6d82420c82535c8df105517162e2832694d31654533c66505d91bfe082820b06151bae13781c282bb057400086eb0dfd299635781230641)) (q (ReplayFast.packedGroup 6 0x1c1410e4c1388f61262608c3e11085303e2f68bdb8782139c5cd476185ae1d825e2c67d0dbd292e2478a4a977b075c0e486ec97270cc419049838a9613d42b7426d85c2162c0f3826c8be317c44c14b7d8d8e18541a84b7991aa1a3429486d096630cec032814a830f02240c343b187622cc254ac68b152926ce00689b291ff121c47f4b5b8d8a1b04361882c81071be40414187808a061a598c66316612c7e5df8bbc91b700ec46d4a8b8d422de2487c6a3163d150622e85408d6f243c54545098d6e14225a7c69f169d24861978920967b1a545e2411f8016047a1d6c3ad17252a560038b5a9367003c59e44838762120a37ec6910df91d9e44c8766926b2f7449a49a1934226ca501c5fd152927fe00689fe80df0cbc03742d18bf62df20ddc2d10375263e348898e8bb317645014bcf8c022f3a47fc68d11fd2ebe3548bda93bb1abc4ee4ac78b062b1a576c4dd15d9218643089e693cb1abc4f249698b1225a254bc7e3152d20b6418882c95fb010c5d7474b808a1d2a1fcc04507f10fde02283f68b67226c00485b2890311fc24086f10e2e10ac1f68afc955315e42ec8aa8981b19ac33b899c85df037c1774c0b81e630260fa82fe97172e2c0954c07814e01b2602c3d70971300e1098b709803021c03285978256054a0f1c3c503c6165a2d9c89b0026004439641878c9e0fdc23a85730ad606a42d9411386a2061c08944cb8996132420e4bff8bbe0fac5a7cb4f09892ff633b866b0b552fe611486ad16712eee15e8bba94f30af453c4bc3870a0b6c18f49218bfe1ab411483f31242173415e82b517f1248611485ff178624824d0c60113412f0e3428677045217fc5e1498f87ae18044c7471d81f21c725fdc62917e72fcc4064b398bfa2ce25fcc68517ed01be4988225056a01bc013825c92072f7448143f5808a0fd2037c08900de24c25fbca4314ca02525facbab00de09825f9c36d0fa92fc634384cc80bb0af402e826484ff09fc307863e97df001c0128b63006209942d782910b0608d25f6c58b044617224ffc00f13fd27ee2ec857913f52fae01883e297d30414518460d8c8609ac306453b886214ea5f3c62903be26125f2c2df024d2f8e2458be10d0e0bfa5f0c1e903ea0ee25efc4b9096e11341f24bdd8082010c1914bdb844a0e6418f4bd9838a0bfa5ebc25d004e098a4ffc2dd13fd270e16e89c297ab122c05a84ba961b2c342624bd384520c8a5e8c1cd0dd92f0e5e1831f04c601a45214bcf80c62f360fc82648a7710ec29d4bcb889e0f9a5e4c2dd05be1d5a5e3c3f308412f1625b84b301d60ed25e1c03f0086098a08fc2df1486047a5e0c1c105b21d5a08fc11f01292efe23384650db52ef604a89630756061436f411f823e0c825ddc06904c92ee607884fd096923fe27688fe976f151c36186de976b0b741158322976701c40a94bb1829e00940a94baf8b860fda5d6c2dd076d299e2f88a6697570974052826095ff037c069878293cb0b7c4f24a958b0607e40f583b70b9924ee3d28a94863b24ec18e45cf8d5617fc1f985ce947b1b0c3538afe93d3118c23284670d4e28f426b445788ae27a25d1c013174502de24880b70a352ea6008800901fd2e9e3eb8ba583a21ee25d1c011001210f41728ad69743037c4f54b9f83be2d925cec1df0bce2d925cdc49b0cc6164a5cacb95106d2e6616188e69617082c12d457b8af62c2a192c33b057a0ad4521809502320c9247ec11d0d5e13c447e4b9781860bba5c8c6a517212e5641e85e7172e2e543ba4b9790560db43ec81df05d20bc433280c301be1654419861f09f61a3429688f30da12e5641580d305e2077c1b687d89427284c46749938d5a264a514c3c114512e4e373870d07952e46326838f0db92e3e0ec80df05e125461998950963b0fcc58e4b8d866604640a94b8b82aa06040a848cf8d1a233a5c4c3230d0e24925c3c2e90cca165a5c2c3c112252e0e2c18b818d1616a25bfc1d90b312df62c189af162e2a0a4bbc69112ed2dee1618af296f326b410986650b71143e08c850e96ef03544f54b75858627f2390c7210a85236e108820d11b52dce1de84b296e31a8408684e307d60c2c5b7c66709892db609980c901b21ba25b5c0f109692da62c1858704692d9e33c84b896cb29bc1744a678782299a5b1c025005e09825b0c0c3096d2d7e1de859296bb0b74356822b064d2d6e2c385af0b5618d41f14125816a04925acc3eb0b792d1e5a385a896af055405a812a96ab11f42604b538482011c0a94b51890e12ca5a7c6630b6d2d362c48688969714a425b4b4987b2262a55fc1d9157d2d1e01983e2968b0b0c52d4b4387d616da5a0c6f10e212cfe15585f694cf036c5334b3d85ae0cac4ff4b3b8c1e1b4237ec2ff141a0b6416b86fc9673160c2e64b378d0e12da59ac4fd09711bf61f083b482270d441ab816080030c2c183800102f21bf40894b33853a0a7c36e4b318cb611f424085bb165f1ba438983ec84e70a5c0df82728cab1954201495f85b6257a533c1d914ce07642cb4b2d83020492595c4b7165300c41f24a8b8ade15d42a78a8a964f148c2a3856e93270cc4521831f064208b44c94b118c4a2c42592c2d3065a0c8a241c483090a2342591c2dd05be0ed22a0c71b0a821bba590c1d50556269a166c2cd059e1ba258fc10d061919be34883d70cde) (q (ReplayFast.packedGroup 6 0x62c09682e70d2e0f5434e88210452048419789e50f9e22dc1978229071a0c740208123125e0c7c340867313860484243836f06da272c36f83ab036e154426480a30f4a096c29b8009040d1b4e34282290b9a2f5c18b45cf890e17f42c1869113321b4c41387430d720dbc3df8bbf0d122acc2a8875110da173a369c229071a0cbc4ed831e8b9f1b7c0c48b0287ab213c048818b025a1a5c5288229071a0cbc18f831d0d020b7c093818f0dbd0486114848709de1f8c09083f30bfe173c59484cd0b9a25a42a886d30d0a162c56b83d5001128be2fe85831332276c3444a138a6e30a2193c39305b60c9a440c5f30bce22024edc229062e2ce2186c22501290246186809111891f3e348878081231a6c458876913aa279c0c5885701221a5c0968229065e27943468781117e19744ed431785be2eb20c5c18b062e1f443e787cd06de1e441ac89f717291f3e0c583170fa61a743dc86990f9e1f444e5869b0f921a5c1c686b90dbe15445648bbf14fe1f1a4e5c6c11639218646f883a903714ac27c896688cf030c517430d94fe229a0c5c81b062e1a5c18684670d321a6c34e8861104e23044578765071a152c4b88bb70dc219fc360864d15ea20c40c58a4d15d1062e276818a90c31a7409682e70d7221842a5816d12e20e341c8838f104620743a18a671062025440b847509e615ca430c69b0cba22ac0ec85ef10c2272c44e48618d7219645094467862e206c186865d118a22fc34d81d91162119c4e588a688cf14b4346848709da119a186c12d05ce19741868a5b10c12c0e05e815e955b1a2c2988ba890c31a6c430866d0cfe1ae436086c3114a22bc57a8bc709da14ac25948618d3a1a6c4308827160622ba430c69d10c205b44b8838d1039218634d8697113a29445df88cf071a18bc5db846380120044009874c861b231418688850bf201541b684630fe10c364ea85830d3622c44f3869709e617ec4d783f302422ab4430862f061930a600880090026005240dca7f10352cfe0e88b3e903722e440d86b9116d2fde00482009037206c44f4bc787c20f74550c43d13e3004400983b49037206c4f88aa1117927c618b865d06de1eac4f888b28e73004400980090e71206e45c83170cba206c5e38af30f612f1e34e869b0d320c5c34b8bbf0d2222d445488210b06121c1c689430d121b7c32482df05ba15440048014977f1a4429b8ba98c6a253a58ec6491285206e1b788b68e3b161c34445ad87ba18e42d643178f7a1a6c34c831710ae1a5c38e84d909d213ac429884d10962c74422471d862e215c38e869b109a152c34c88530d2e121c27688f1124a0fa41f98105108a01542fc89b90186034c3cd852f1036101a526c4f3149905b6346854b090e13b429688ff124a1f142b780b502da03fa5d1c22b12050c5e18b871d94fe212a18bc31710a911961ec84b4886b004c38c43178f7a0c5c34c8852862f215c18b846510a221140ec85f7086a2b9c06983750f3511962c1812d0d3a1a6c34686b90d2e213440984870d120b6c16e82df10561d5c1f089f70e3a1e6a18bc7bd0d32214c34e8857172e13bc243812d05ce1a5c1f9894d11e21544232868d0d721a5c428881303b2119c29b8a9f0c9216242e883170d1111961f984ef090e1a341eb84650bf612e429b853912d2264a5cbc69b10992ca6020804509a52ba63e88883117a299c4524aa38082010c18e4aa18cba238254cc89f0a6a1e9a529c8b90a6a1eca0bcc1790269290e2c181f30b5d28fe05e851a946f06f41174187808a152c4b886db030e226a4fcca3f14a61ed2490c48708c902460488920925f024449749ab81222a82192c0910649264e0488ba8931b02445d1411f8122047a4b1c09117ed257604889928013024400440118122004249bc09113f124d60488a988027024400948ed8122290a472c091126d226e0488a36872f02441cb48978122258a446c09112b9222604889349093024447648318122239204ac09101290f5603183d5178d0f7e1ef84b490370ef425a4801940626aa3f1c5ff07e626323c0c5fd0f011f162598031096d1e9625984b712a62ca23c0c583140626845fa47158016000c07f45138a261a22233c65d172e12da232c4ef10d1118e0e88aa2886b197457444338bd61652186c3db17050306051806c81270f5c25a409188c62124232846718520df444d830d071a20c440d82cb0fc6200440a8a75020a082c0488889112e0dbc4e687a481230e3440d837d112e119c232830d10620b2c35c8bbf0d4e22344fe87810fc6200433c867b0cee10cc0498091086a1f141b6836f11ae281c13a8163018607140e180c10e291f163e2833b00be03d41d1814a9853226c23284670dc11c5e37887168fc70da444b40d7818e035c37847c58fc61f12613c3eb098130961de85988fc7212444b8c2510620da41b68801136a1f8a612c84906b2225a611c1ef03fe308624583b8837f06fc1174c1f85a60cb417f4c1b822a0c8a4f4c1d105e1275e35789d69127084c182446388c6119423386970d321a7434d889b1126206c44686e1183627a433e83190ba13076059830a98371aa45df4c19859e041c185430d870e1b82182c30d0cba0c1260bc47d021a131238fc6650cb20c1a237c71f08dd09b6111826c938307b431c89c0954318c431c8012819303245504c158dd2) (ReplayFast.packedGroup 6 0x8e03b81e10096008a621cb6317e9212627f8849029e055408c86e4988307a43cf4c3f8a420f1c24b43af875e0ecc2db472b83ee1caa4f6c5790bb62aea202c6ad13d90fc6202840b0bc20fc261ec63b153d29ae3ed836114d530ee1b1879a985f16142d54c2387ae266c61184b8985b03d448a4c2185b2039417f41b78b0a06da5a5c68d09122d2a5f1c5fd05712d7634a8be2960703dc5ae8b030916119e17f81f708cd2cae5958b509563039c5584c058236133a46ec2e311b92a261098a8897e31f6c1b88854976b0fa42dd4bad803201625d3c67b17e1284e2948a1297470bac00f83ce8e2f1c5c1f74b178b9a171c0de8b168e5707fc0f7872a972f2f7c01984b89713077c1784ab385a60ccc5ae8ab316052d76035805f007e03dc34a82ff03d207dc6108bde960703dc34a815105fe302c02081e917c20ed425c4ab381ca04540a8491b923603d41db4ab181ea1d5a51aca3510a1254611486ad0bfa280c4a84aa780d629461eb8601084128d62bc85d78bae16ea4f3c66105d1276e2c2861c93ab037c53549a18d5e0474221c151029e028c44443ad88860eb24cac691180925f6343831713b90ae634585ae8167121405984c48563079c12d82b105720252456cbe70fe108663748705043120960f481f50ead208e07982fe8fbb0ee43ee430d95460c3418e47b995622c92393c363105500e601c803d098d1b9601f89a08d2f039407987568cb32e5441c45c588b62a9a2acc55909ad15563568bb48aa3009c03844678d2a0bfc0fa8bde85df1aec5a64187801e2e8a091c0eb01fa2b5a048c69701221a6434e82ef024627543c58825023a22d42a584f5099e0fdc0c3854b023a13d4268867f099e01143f18971054228d444d42ef8d3a0244173869708ce155417785c514a21dcc3dc854b09ea154437281b1150a15cc224846113460e1c41386cd160d171617784670d2e171411486590a961c9c08e833309ea2e22393c69708ce0bbc2e286590a9622b44f346598b8a119c34d80910d2e1e141998b97071a30cc4d18aa302322c0a2e2c2ef0aaa119c34d80910d2e1db43e4811d0a9613d426789250d0e19fc2e2838d0f790bbe34e872705de209a2e7c40712fa015a177c69d0e4e1a5c2338a5101221dcc2aa87b90aa2205c2f987430d7219644098b9112660e4444b892f00ca0db41b787d70f2e0bbc411862903be1652177c69d0aaa1ee4048877306761a5c2338a510cba17f42e78265103a0714177493393461f9e61686de8aa313dc1f9806b0bfe28244b48423088e2acc2a889948e4f119c2aa80910f0e213c5d3838d023a30cc3e5418b8ce61a14114818b13b51556233869b01221a5c37285550fce24cc1c6878d06621c9c45749338fce1a744134727823a25c427a86d48aab1a74410869b0fce22a404887870dca119c173865d0d2e0e341988aa3023a2eb45c98b5d063a24cc34082df045a0eac61786df02961554061893705da0dec0e880ed0e4d30e63f7836b0f6130de01885ae974f1a6c45447e78fce30dc61c86e5046e1a7432e82e906da2e9a61cc4670dca1ae45c8865d0d2e0e3408e833115462f5c61789f3029530de37280910cba0db4474876e96d700240098b6a8fcf1b9434d865d06da23a43f346e581221b945cb884f09ea1dda372c4670d3a1a6c34b89e7109e2134409854b023a249433f86e510aa24d62a587e30c9224d2372c64d07321b9249ac54b124a133c24680451092260c2988009126930d62d8851d1441262e348898a93cf02443bb44678d3602444f3878f0ed222c408e846710ae24ce1988bd7045a24ca233c0910f1e1a6c458846709ea22e2233c9e701221e3c34d88b110ae04741988467029d1326199822909922ce418b832298670ccc114831c93170f844c54c3184520c9252bc6c114ad30be1d586df014a30b62aa809480f318ac03c827c985708a4192826297cb0f840fe885c97af06b40cf8094976f155c3704baf80522f7a5d6c11d12bd2ea636185510db5256e34581f312b50f4e1e985ae96d700443bd4b29829e055408d806501292c76004801100261cba583c6b90a961f8c29285310c92263236ac6810cfe0c8436a84d0960708a41998a67012a1a14574c64d0e9529fe29c8b6a830f047427a854b099e1344243867f030d28d64248a3494cf2f7444d888c90df21bc5e34a6386fa190429f86e0949b016c0aa49a180ce0252264c05f066608a418e83230da62d8c472814a831717f44d0412180be2ec40a888e5005e096a048c6970316048426486990d3a02445268123104a152c1c6832f0dbe1b8434086c114c5293634e8697031613240488121025a29342a588ad104e1a5c096818b0242132434e8091149a152c45682e70cba05b452d881c949b1a5c5268a5094c72ebc3274a4d84520e3419788ad063a0c7c2a78be4939713b40d5852f150922b6114838d065e298c36f47e38d721b6a3e7c4e9160d1d2e2e8874b0b91132642a865d10ae132452d884a89931a6c090812d05ce05b442643d58c9216242e8412182421a641ea8a7f11450f5634e812107aa29fc40e43d58d2e062c114809107aa0e34197831f0d020c74020865d17221b7c0c7892f012a0eac051899104b50f5632e8a5b0242212a103c00b000600343ab412182421a6445a41b78c5e16c2091c6990d3622b2090c84f0122)))) (q (q (ReplayFast.packedGroup 6 0x11d428a84d589aa1d241cb44d58c1e1b7433d8b7c82e314b427c868d119e06440d8881b087a18bc307894302e20e7c19d83d509aa202c3ea87f310122c843db44d593f20bc20b8c4f9036214b4542856f0a9e1a344778943025615d423a84d502a6225c20a8c7d0db905b6296868d018613e40b8836f132618ec0b6843d0baa0e3c1d187150d6d05b61b7816d0a5a1a3427c895312ce11c463e84b3075206cc24580ff0006009458f841d17220fe22eac359119e183c1ea89430dba31f41de861f0baa3194175463b8d1a14b4467817106de264c1ac84f90322187c06183a7073e206c21e860f07aa250c36e8c7d077a18ec3b787d50f2627dc3ec463b8c761dc43c48c65138d18ee31d85d5901620242bc85d50b2518ee63288e70f5a18164fb883887df183c21e4171919e05c40c341918a5a1a3431d86330879061e1f787da82e313e4296868d119e187c3fb8c81173a214455683d7036e10f207dc7c511aa03dc07d80fd01d6278c467836906e20d7417d82fd05ee2b4c643875709f214b40b8868d119e187c64481c3191610f4317860f030e0ef42548a1f0d121aa40c884750c0a2c9c4efc7bd10a627b442846058aca06d40c186e0832315d44ab8089014602a411982650ba6214c4ef8850830f003427c852d02e231f459986dd0db61adc0c8839d0aca06d4110818701461812645c95312ce11c44ab80a3084a10742e183f899131a0c2c6806c990f14b434684f90c2a09d421e808908e2255a593c00d0a5a1a3427c86b71036087c21e858d0c2a070a3e2c52d09f21224434868d0f8a10ec21788d5119e18f41b8836106ea0db442b8547164e1d4405b80ff0342057a21ec43d0026002400883b5077212ca222c68d169612dc33c85ea84fb18b413e84450b310abe157824098ab18e43188a9e987b1f6c5738b6d83a208f22e2c10f14610fbe3198c3c8423043423e84c509be0c2c4fe820d042608440be85c507de013c5b687128077179401d4c3b85d20bc416280d316df30ec4154b4f94ba20aa531c10d16de2d3c53184c686b70d6c3cd46c78d8e31522adc029171506162b581850ab5311e16d8c4698a7190c6294c85858a239a4bac2d3065625d24c9c3d70a5a13e44678869096a18bc31a848913252b063ed8ae71581320e31c86310021320617e80c3038a0bc43fb4c7f885e10ec31e4c7d8cf219ac29684b2841f0aac10742b184420ac2015c005005604ac5984b8b9716054263dc8510fb607543de4ae9844e2ba263cc1ff18f10c461cc83110386185413a4c7983de0ee2604c2d30656302263bc99b03de07fc1db4c758302049a5a6c6c1169931ce361851a920706f4481459d8b3a1a22638cbd710ad2b2e34d83eb0bc216ea492c2d306520c7a0bcc1d9048505d60ba817882e313b42a58487124a31b42b581811595059e0b881670add31be3188c2e94db0b7c5364c6d89da2a12635c53f098d2b2e05581b4945f114c31f455b8a22156a20fca2f15962032124c2ff0646092420f4c6991ca028c1314c6783be17a2632c2c3058a20425b7c6a316dd318e0c1839c92b317b41e08bdb12b212722a9c5530dbd318636087548a8705ec2a1463b8a6218ec4a74b8392a618d45c145b98bba16e214dc61b0536193a2f5c43d0bd5317e23f84988bd70044533420f8bd6075411e41bb838e083c0dd45338f6214cc45b45f7838a17da62ec45d120f116c5aa888a8a2b14544834b478d262672139c61b04e52a865a385aa81c303840ee82f08ef7002c001877a842f0b4c19689d6842b0c1c1848217042a2812036c7c509660f44550402787ae108420d80a700da009c012866e97b32ad45ec4c418cfe1aec35e8c4098b70b2c4fe4c5985c60eda62bc505178d31563648bc698a715fc2db4b6f821a2dbc4fe4c518f8a2cf2616c3d70c02251c616866e88cb03d42324c4f87c203d425a403380660ed2240c489178e12d407a83b90902004a620cbc70965293607a8a4c985701ac02f8bde984703cc0ff82fe8e5307d462047078e0e1ca25ffc32b08092f4e19586ad17a5299e004801315ad28be345868f1011256e2fe895a878b11f41e2402381a2008a49ac6ab126928263568bfe8af71a542bd46238d2228ba264c6ad09911836311860c8bb71a842ed49c18d52299a0c3c6ad030d196e2ff8a0889031a444e043c58cb61202011c3c500452c1e3558b0692671a9c49944678d2a119a49ac4f512692ffe1978c2a8f4b1a343d24b038d22308a2bdc33916050ece1d9857a8243000c0904a2f8d5a28ba264c5fd0991048e34a812297df1a7c5ff460d8d6a1832544c1f917dd176e2ed8a88856300341584a678666299a618c6ad1861061e16e81868da719ec36946d58d521b52504c4f71411302e0488a1697c7160c5f145c5807a17125a4c4fd169127ee34f89fa97530ce460549018d2224020c5c67b0315290e2fe8a42966306b459849c18b0e270240ac091102929d60488a74942714b450941b78d1606da52bc6a717510c9e354832687ab1a9452b42978d4a0f520dfc297037d1d86169876094470ccc2e988c7144622024adc58312b5033e0678c4d85920baa625c5f50481312607980e50f3d311e356831e93631abc4d84c458b56267431c86310011163e308858e886b18d454b40778022002421a403b80aa090201bc03700760902025c95307cd) (q (ReplayFast.packedGroup 6 0x3142405c0031015277e0018b5c8f17000c3c549af80062f5a4cdc003165124ce00189328eb7000c3ad44c980061322091c003024524be001892e864b000c192497d80062f824b1c00316792576001896292b7000c58f495780062c8a35bc0030d6d1cde00187368dfb000c37e495180062b5a436c00310d924de0018936876b000c1da43bb80060eea21bc003086d250600189408873000c21c43b980060ee2216c003085921ce001887291db000c47648e58006239244dc00311350e5e0018396912f000c44b488d80062232418c003106124560018914812b000c04a494d83aa17a249ac97d023a0cc45d8491d87da2b722dfcaef00aa16fc09945598d5e277408e84f50ab116d62da8aaa8e2b16d438a429b8b6a0a6a2eacc470ba9245e57485d482e305c42ea4417882e175226ac4d50ba923ee2da89de888b11142ea48cf98ee1752463c5b5156d230e5c185d491832fb42ea458f8b6a163a45dcbd30ba9228e5ff85d4880b10142ea486197f21752429c95b0ba9202e58185d490032f8c2ea47ed92a217523dfcb170ba915562aa85d485df0bbc2ea478b986217523c0c8fb0ba9062e0c585d48ef72c1c2ea46d38da617523b4c9350ba91d9661985d487ab0f542ea46238c4617523b0ca430ba9196e32d85d48eb728242ea44c9899217523a5c74b0ba91d2640085d48e8b1e042ea426d84da17523a1cb390ba91cfe50185d48e772e442ea473995061752168c2d10ba91cde4ae85d48e672b1c2ea46b1960a1752356cb090ba91aae56285d48d4b287c2ea465393361752327c9af0ba919363df85d48c9325342ea422d845a1752113c2270ba9170e2e185d48447088c2ea422b845617521f9c3f30ba917062e085d48c0f19342ea46038c9217522c5c58b0ba908a611485d48bff1a942ea45fd8d5617522fdc5fd0ba917462ff85d48b9b1ab42ea45cb8bf61752119c5b5046508c62da82308b9316d432742358b6a08d22e3c5d10ba916e62e585d48b1317242ea45838b9a17521fcc5c70ba90fde2da8652811b16242ea408b8b061752042c5b507f1010e2da8602807f16d41fb400d8b6a181a005c5b50d61000e3b2874906d21cfc3ad80030016003439c8737007e010a020c4e90a2900fe061808d0116021401f804101be034c48b873309f6249a193c2130b71026611e8099047d081e02a8a768087235c3a180430d521da2021c0430e860034001800b040e0c9c39f82c50e5a0e3455183310ef61ce457987368e73081c1b78764864f1d0c001876106522f72021c7430082010c0458085011a1d1419387688bab214c2ea89570fd91756460873b1016218439c88a301be175239cc8c10e721e2a45ac51d13d51e2e39d880b1176077c463862916c91ce6348878b116a13ec42981b10a5a3104467856f0c6a18bc39c85471185218639d880b10c22474429483b858a27323d7c24b06391c1e383864687bf03d41ef478b90a6230448e883b0e76202c3c5836f13ee1eba4e8c04704b5271e035811d123624f45eb49bf8d521ae41c686de932712ac25881548bab17543d7414197ae050449e496989fa2a9a4b3c06b067609924abc36d118124761ac88c0923713dc51947e78d4e225c3f349118bda2d92481c05f179923fe24384f1096d0d36162834c91930b644884849855626fa40dc2ab04791f76085819702611f161c386c512e11ee633b8bc48b2f021c05285968ebf1a9c36e473b90a60da4460404b81e6012c20e471781ca292238ac32d05a6003c08a87b9064118ee1eb8539177117561b788528b7f2a04546455b93562bda084c4c30982042438b45158d3217841f58a6289ab1a945a644d386fa2052233c1c9058e0ba2228c3d71421031e0638c4c888b01ac2ff8260882f160c4e843e780d613c419986af023a23f44a2891b02a10f460e381d311a100b6016845107cd01760fc805c8623123c08b84d285f32ec45d9429797be12e4002855a84070b640758466832319ac50a4185827202d4596416d98ca0ba20b3c3d907a227c207dc6c1163101ee6168601154e26640f583b6808b235402280fb0a5a1a3427c84b70cf212d41e88687088a233c30786dd0db6153c30a8b4b03220f641eb848b119223fc03d836906ba0dcc0b388d3073a023414e87dd038607a417c816d1716105c207896910a2061c40987bd1642214a0b6c61f12ae103414b89df030d059e27c84b507b212dc245868711920e640b382f906221d5a0b3c4f9096a0f6425b848b0cf21a1c17f8bdd1092240c3ee407b89f214b434684b70cf212d41e88687088a233c30786dd09f214b45a584b507ae05b40c8861f0d1a01ec1d18187173a1fda03dc4f9096a0f441ec84b7091615d423a807b030a0e5c44b816706ed061639f8b9d0e7505b63af8851071e0e8c35b414381221a6c40240fb91aa233c27c852d008a12d434684b711aa0f44343844507ae187c31983bd13c61fc445f880f03be2472022c52d09f2235434680c30f8a03ec022880f02da233c0a1835906da10f441f87f10c5e0b144e388be82e3080c0de874a82db03ec46a87c5008a215a0a1c52d0d1a13e44a9896708e212cc5a88184808b030c296868d09f2233c0c8816d01e223bc0b8837709aa10f44a9896708e231f45a881af02861074212804507f216fc1cb86dc89ab14540d081af02c2135228ac5750ade) (ReplayFast.packedGroup 6 0x134c3bf84e109ce005444388990a1f222c423889503621eba269c5f909d62b42228cb41079d086608684c68103005442385dd0f0e1604332845f08b60244269877f0b7a114404087e106d62bcc3d1408190b602043a788e905d2031c0ee821888a3177422d84d30efe22643c3857911221604332885b084e1d3c22c88d714b6030c06980d7110e1e8c38889cb08a22e8c43c88770805134e2ee845f08b60244287881909a60cec3e544d38a1e20640d888990f0e15e4448866509a6023c2a783910dc20eac2da88c70d821b7c4b8888b0fd2264422c8a7b17fa0ef4300887909c228723f4c5dd08be116c04887cb8f86084c2de44d38f0e199426983ab125e24dc3f487c289a71f2c08284d28f9722643c386650f960df444b89ad0f8627cc59847cb875624bc49b87c314761f82287c1b111321e1c3328331150e1f2c3e1850f126e1fa647487e08f970e343548a390a9e24ba3c3c0910bba1e1a3d7c52d18d91eae2708c268f0f116c22f85b68e4f1e6c17582c50e4d1d7e1eb84fd12291d6e3358b668eb326bc11289c51279127e361849e8dc7071446c46bf85be306a337c5cd1785155e57d8241009e1bba2a9c2d306520bfa29dc231063d140e30089b6895b0b4c196893d166226bc4768a0f029512ae2e8806b0eb512961eb869100d627c44b481eb03f202144a084870947039c25c44778b0e0eea232c69107ae19bc48084ba8713022c34442f982320be214bc4af05fd051e46780eb101504e60ea8a9c81670cb41698c22802b213c45b801506d2201a00ac8b70a76274c00a85290d7a1a3436881390f96213c1c48147104202cc26c814193e62d2a059c84f027210ec3e587e9085e18f40a082970712119423b887f0a52141434680910eb2219c44782e903ba073446b80c308f223fc1de83e11152128c1f58c53080602cc23588d089471af4217884f11720dbc2ff873b00fa26bc50f849f912e154c04a44658f0e235c0698a62828f10bc21d863d052e122429486bd0d1a051c17580c3169611e428183e10b361abc0a4c9570d11051e0a383e10b3605221c4c7ab109d0a5e1eb8479018625520a0c4890d7a17742f9862310fe20841eb82c313e611e209cc7e90272213a00ac8b7002a213c3c38a6313ee29da036c68d142601b200ac9d3116e14ec42780150f961fa409cc9b514ed00d62f18213154500563f48015077a00d45e38139116500d600a83bd109e0cec3f486bb006a0504410878b052e22cc5118948852f1734114862309161d220a0c3bd0d1a0b0c09c88b30c5e264420b413983be247a01ac0150fd204e401a8820827304e435d868d028212942558585131605264ab86890d5222e20a0c3bd1166077c4954139827218bc5f388b282731aec34686d0806b1aec3f4868d02721b443f481390282005425284ab09621fa409c82c306021aec427833b0d1a024401a88b9029226bc499899307560a5c1298259185d0526047864b0ebe2eda01ac4ab09620cec1be8309020a0e8c0a740158fd2213c01a8a130d7e00540a48820863707ac0db41398c5e04e20a0ca13131e04e65cc88b2802b0cec00a84ad02822b141d5892f02321ebc0a5401580f6284c19d868d0972039c07a80150b1a0b743448139071223b418d89af00ca054a09cc33b1272046409c892f075501ee19d86870cf2127c253807b02aa0194050c8ed111901ee33c8687135e06b41c4888c806b213c3f4868d006a30a40a48821028e1a0c33c848b094613f403d8465116600540508be70ba1128e3468147091619e419d8477094612d453f80f5002a1b8c09c89448947121c23b848b0cf2128c0a0855706de1b8a2abc33b00be155a371c33b00fa005450f88ed1385051e19d84b3097613f40a380e701ea03c409e847700fa005449c8a1f11d90f7e27e807a82930b0c50388e7038a06dc4594035909e1fa434681490d0619e424584870dc610b41ef80f500be227c4108a07038a077c01a84571165227e19d81410aaf052c08c8557137e22e2371c4310676227c4598b99104208844e1838d071219445f3874a81430cec11089c3064a0e244768961135e028405386e2925b18a45ce4837935e054a0a4c33b0fd21a3417384b3097613f409e80e7029203d4216889f116620dc0ef892d140e24bc410838b1271227e31a81eb15ed20de459804303be155444f46bf8d1a19fc35d86bf142620dc4c384ba93a7213c1b688b6826f04dc0998199140923f62c585cd05ba1a221f3c3e7007e23f244fca07104114ee427853b113e036c45b895585d61eae1628a768a7722dc3c38a850f960cec3d5892f056a274c410836f0f16046445c86b9128625542e488c70ce614ec4a749d394ce227a3d5c89f06de1eac4e98a591041274e1ac8837058a0cec1b787ab113e037c4e983ab158b0e3445c49d3867626bc49e8225027e274c12d4ab791da0eaa555c68b0c5e253a553c8970dbd2a1645b8aa7136a2a12553c8b714ee213a551c2ab16d92a360828814950b0db43f44a8382320c7253bc359106d299e52c8a6386de1eaa524c3330809290e1998229088928ce08c8094943f0af437149c7890e17f434440038006271a0a0c00302811f9e00187e6942b000c6384a11800631e20b3c00302cd00ce001803280f7000c03d4a09800631a2501c00314cd27c60018c2c8903000c24049e38006))) (q (ReplayFast.packedGroup 6 0x270c1c683150ca2052c0178438938b23b44e1c78b134b0ccc4cbc1b10755260e199825b12ef159c4b8c065156d03fe031806b01fd2206040888116c9224627684870d4e2242232c60108c925a60d781a10129256e24583b886ef09dc1bb489b88ea02521cbc6db0dbe226c1cb82a118c5255e0d784750029255623a8546928f152c27f8460927311842a443d989160f641dc49358b16088c0e44933820a302a477c2ed047223ba495c4ff14bd0d6e495835306b524ae58d882a924f0ad44d74923921a1ddc19a876c8a0707e4281491f811616aa48ec7bd0bf6214248ac8030ee21edc3fe89691011241e06189ea920b01ac27e81548fc30d7457247af86a620f2337c0eb01fa10b2323c32f045219ba106c6470cad065e086810b0dde1eac37d891c826f083409b87af018a04d40cb87e0920326bc0aa42af815e0252027c04f055d236e06982eb10ae0b14468c359107d195606d893e8c5b18044a346258d2a001400780eb13c612ec04083e48b6f1abc4768a4712b915f614882348abf0fac2bc83c10b6e19542ec4521923604742af8888895b12b442b442b8c5a1894468401d89ce17b41e0859317b6166458786630afa007406684970de2147c290842a91a3073c3f140dd8b26037406683b2895b0da4462444781ca045425640a1888e028200fc021003e0bc235bc69306721ada467c0ed01c61cb23f6c68d04721b42223c2dd05be1cb2210c423088e1082264c4c9022a1fb245cc5e1168506a60d48094916f149422e87fa89f7068c27d80149167025c10a48a98a96227e224801491331174368430f86fa0e8c1d0815302aa041417e8b0b061d225642583691149063e0c7854a912311c4266488f8bfa0fcc286488b834606cc04a45578b9a155a443c21300aa081c01d8a8103a60a9415487aa90ff1a9c23886de8f0f17343c3487989ca2272433c52508ba2a7a2f2c4ff023a193c1f984cf045a179217cc08705f1216e08e83310362054c49a806711da275a427c0f7066e053a423c0f70d2a0cdc5cb8155175e2832418c4890a4621a2417c0d313d1208616985cd0d112066387871a901723fc4778b8a900f2efc345823915561524260843c8fff23543458bbf04722aac2f547e993d229aa2abc115164901360268556826f013409b45bf809a16fa1e8c04d07a11f8e02688d0842b013410a43b3809a0eca1e2c04d07891f8602688da8907013424147cb809a26923e2c04d1629066e026819a8e0701343814083809a020a3e1c04d1209188602686208f83013456146f7809a1bda215c04d08551ebe0268a908e37013438d46ef809a1bba3d5c04d14090806002800f04011e8e430822913ca0fd23c3c2290f011dfe2f987c08ef71e9c52d876a8ed3023c4cb475982d203fa28cc01317ed0c0e33283030b75144e23a841c8a23144428945178a2e1464344474f89e601ac0d881530756046c497473388ea06cc00a404d809a2252385c2d30bf607dc45182290742097235bc1f71841179627b84fb012a1b9423a84228aeb06c40a74573890e2caa0a3c5cb0102051c1eb86531016108420d81f703fe03dc60345718b96022c4bb456f8a9602ac2a4404d908e01341b487fe8adb11c436d456b89fe06c42a342158d42085228ac4e30a2915a634f87aa840f1794103456786761d62252c4fd094901b6040806c8acb1a7c61345638c52319a2b0c1ad143d000e19880028abf022450a455d84722a6200ac5730029153e2b680148a9b15c400a454b8ade00522a4c56b0029151e2ba8014835f06bc00a41b3836600520cec19d002906860d080148347068c00a45458a8a0052293c5270029149629280148a47148c00a41b18362005229ac563002913b6276801489eb13d400a44f389e6005227fc4ff002914c62b480148a5f159c00a447388e60052296c565002911d623a80148a57158400a450f8abe005227dc54d002913e62a7801489a7152400a44c18a8e0052238c54b0029117e295801488bb14c400a445b88e2005222cc52f002906a60d4801488a314d400a44278aba0052176c4fb002908e62968014835706ac00a408189f20052026c2ed009a21e40408091002a211c44c89cf0bfe1cec41884270a3a14c4292853504721e8c3018ba10fc6152c44544278d6e2c0426c8c5c85db013443c8887008b011400a423b8d1618d4399423980260044004870a839317f41f98582809b02041fd804d0f86005442381c9110e22541b687e1113208ec11c8c67112108e64238081002a225444c81c9110e273c39d82390efe06c41ac84e701220b9c3458c5d13061da408e877a8477187c31488910bf6022c3458aad154108e60e4888709ce211c00a845d0122036c48388df11321f1441741c9908e17cc00a804d0f86020422f84590392187c44c88950bfe1ae41b7868d0a5a1cec3d18359105e195c151823913ee1dfa11cc83118da0cec27d88ef12b62a1c60041c9802a22544918898809b0fec22d8459012217e4269877f0f0e10242018047009a0ef40e48887078231744488015113208e446c882f0f8a211a11cc54b09ea020404881c5047608e41768873020a047450b881885db022c22f84590ce216c430f86568393024442d84270e9e117422d84951132005427d850f0982131c3338485020a0bb40ec81c908a10bb617680c3124e211a3c3c45908b6) (q (ReplayFast.packedGroup 6 0x5260a487ef0d820b143ed838d0d1a250c1ea86170c1e0ba40e289f9036e16ac1eb800c82930b143548a9709121b0c3f7868d0a522de431e89f50b360f840a442458fca1f6c1c6845f0fde1ae434689bf12a62efc3f6887f09f21fac30f844b06b21f6416289f50d0e122c1c28547074e06c4122438585da220409389f9065e25ca1a5c68b08a2253a163c4ed16a1007e1748b8716ca0b1c164801f07590d16243848b0cf21a54169832b12fa0bfc07b89ff02450c961ec84b4863b174449a43198b0e18b218bc36f0f250c563458388861b084c60542ef8c5e10d215ec5290d7a12243d2426585da15d212bc60104c9091e44583aa848b1a1c33c848b090e31d419041f5875606ac1bd41e9865e0e2c476892f144d079e28b851a837b18d43178010830713040bdc5250a9905c61fa85c681c70cb416980e282df025437281af0a26054c1f48be882b70cb4169844282b31a1c33c888c827f2b3c28386f70e4104860ad81590f8504761a28661069502ae16988ba815301940d781528143028427a800301420ccc357811d128a05c43ab80a900be054c0558121030608940d780948157047419989d70eca1a1c01f89dc8153017c08e80030666246c0558851179e239405481a1061902ae199805f123604fc018865b09ee000c0b787f7005e024408e85790156275c18e8687041627741f485d68157017c199812111ca060c105822504ca02542e980ab176a10720b8c0a1000605bc3fb80910d5e047419982df13ca123c536820b045205c4035891b09ee148444488e506221b5405583e9146a180413284250b4e16720b8c0a106662794114848f007e13d44ee413f86661abc08e8945000605c43ab82df027d05c608e833300be13d40a8416f86661abc08e894500060b4c34b80e2827f0ccc071c4f513410286001884c80f71a5460440038666000c0b880a104a604fc4b840038006047427a8246800706f4199824b125e098c050807b02f607ac02183330142038c0d88155048e0454001849502f607a452283330362055412b88ed02de25520bdc0a101c60ccc0d88155005e091c08a807b010a06f4125892f00060714019874d02f61cbc5548719083a11d455b417b80061374050802f022a04140de8333049624bc131807b0d321804466871881c706f4199824b125e098c03d80a103ce091422382df022a1afc49e817b063a25cc33b866b0cea038c1c283f709fe010c0f985a104e218740fa837a83cf02840f581bd0666092c497826303ce01ea122c1bd0666092c497826300f6028412281f903cd09160de8333049624bc2ac41bd814209141998225135e06f418c83aa837b05ec06181bd057a0e141c680a1038a0bba15ec38d095a0e3440741f58da211742928010837b0ccc0508225135e09141d540038666000c0de81f5057a0c943a942bd800624c40508333005e05ec08c892f012a098c18c89a283eb028419981f5005e0c4a0dec0a1066606f418b896084970e2c54141f585da092c15e807b07ce24c44d78333048e2e34082892f12c2098c38c874d041607d2125c07b07ce021415e8931135e0ccc27e8989171a250449789608007092c18a841300f6000c04284fd083a06c423a88ed04ad091e1998246882713f420983330362264c2a343158496180445080a1038a01ec4c2862915e22292125c0a100f6092c2b28315014201ec25587528acb0ccc192c2df022a25cc453424b8142095415e832504961566396838d134912ae0f58042864b01ec050831583f2010a189c1b10955092e05081eb04950af608a80e702f5092e021807a848f24f441b417b866624f44d7814a82e30284199824700ca23b418e40a181420c4c18a83330496054c15e84f511610286125833306260af418a815305da229c1998313062a0eec125807b01420af4192814b02a613641768171074209942e988ed012e0e14061822104162214467883f0f660fac23e869f03ea159462985bd0a122b3c0bd86450ecd05c610583ab064209340b888bf13f622120b8c66b0cee05c2125c32506260ccc032824b156d0eee03584ff02a50c56192822506290c961998983062f24bc1d08a82862b046418c89a301290c4e493856684af0ccc12b83aa857b02844e0838d1345095e5c6892e83eb13841f585e103e31a645864171986e3032050c33302e2028412d856706260eaa0f3c4ff00850286340867b125e0e2c050892f09f21b7a050c92f033e05c41998119029619ec192824d056e0b4c339868500f6028401885af101e22b445f40a18cf60af405041718cf605c4125832482e30ccc4bb407b86661734114878b00f6096c02f80650e6e23b434287650232047404a8917014101ee3c5833300f6019412b86d30e6d01ee11485cd06662714044807b05a6228c22381e903ea26c41c6831680f727140d680890992071411485cd06660c5452489b1071a07c40f3858b02e219443078619077601ec323833306f603c4255c2ed02a90bbe4b5883e80f7173434682ef00f61b421ddc4ab077507c61148333062a26c4524838d0b9a0c8c08a89c5035a022426481c509560c5c01781f102aa0bb41ddc8bf110a229c54e87f0862f10e41dd86510e950c564e281ad010e0ccc34382df05ba0c5408e876502960e340178317086e156218ac2dd05be1a144e281ad011208a42e683330e96) (ReplayFast.packedGroup 6 0x17fc10d8a2487130db41c44149898217742f9873b0bfe1df44458149093d159e0ef8a688acb11443b5877704722bfc1ac88df0ee90f4e34981f707a507ee0fd80fa8ab30d9407d437f83fe172c4db4319810221a2143c4870916256c1fa873f063104761bf8a75050e047229cc8ab100a207c52787c883e718040f98966862b17fc35c83148a6713d40d88487108d148629384468a2f122443441ed83da03ea28ac99501261a1c245848908a6280a27bc013001200441db44038d86130420144d583e603ea262c9610469111e223845d0a65111e57a84511275050e28a84ff0362111c32581430472151c2a5845b09821d520a1c1b1088e0a841d583310fe60d643fa82cb098a1edc1b680fb055613fc46a873b042617741288143100a0fec3fc873d10062c8426e847d047a074c0e3830b1896041408780470de2053438880c30e01111e0d884ff11aa09444028641088e147411c845d08a2149440184d50eaa137423e80850c1e185c24b83bd0a2e0eac1c884f68a2f177419889190fe61edc2ed82131012107c2d8836d038a206c07d451589fe23541288805052a111c28e823908ba114440184d513d6021406183a5036213dc495850786da1da227bc4ff0362025437281530a26059c05a8a6089ab222c2ff86030eaa060c23a849e898b0cec4cb44af8afe18320c5c18b080912ae346823916a21a9c23888f1081b10342a444a189d61ff4274880309ca20143fb880f04a21b04361875508be26ea241c7a304521d12204c6b9177e08e4403840908c213042b7447f84261a8447a88eb0b021eaa214c8750fe9102655e87ec86ab0d5407d436186c203ea203c6fb0ddd100e3998aa688030db447380fa87b31ec43d6834b06d21e521a5cc85067f0db407d42fb93ee196204ec35506da20f2028c0510812027409a41118dda044437742f389da23c20d4c47f0a3e125a0cec63706961e6c1b089d4806306740d4400b871618bc31a8a9f086a18bc31a8a9f09121b3c348803100160f643fb400b8d221b3c3178635153e1224018840105e6030c24a863702ee23541ae80f701d603f417b87570b0e0ae4344800b147a215a005c777108a0c042c8884d021a0bec00589b912390bee2ff84c116e231cc105898114e20a6c37040318d221b3c3178635153e122420082f30186211446a84af0062167c2cd833f08060bec07b82f70eee1a2442b86a7109a300c5b887bd0416310a19fc0c309120cfc201c8d70fed0cfe4b182f70d4a215a179c62f0c6a2a7c24484950c6e05dc3cd88d50d2212ec49483e10b3e166c17984ed05da0fd43bb833f16f61fda19fc33f0bfe215a19fc6891782160a179c68d12521224422830109da0bb4426877718062dc43de820b17ea0cfc17986890a2a002a200cc810b4a12ea1c5c8d50fd90e2649680fa82ef03ec06b817706de21141b783730fee0d8c4158539130e0e2431d8c8510a10e2616288e90f7a1ddc6428c3b10a20714232434d83d60c6218bc60f0b71035e06b817685df07541fd82ab0c522f9c3048a1b05de1aac32084010cad05de1b7884a81af03ec1b1837306de20ac3fb80d70eee0bb429c80f1096a23cc5a58c8510a22f1c31787ec825f17b44a440d781f60dbc1b987f701220d8c41582c510821d1c1fd816909d626d464287bd10a217cc17481c5039a077417580c70186035c37487110e0a0c5c42683f50712057409783eb10c2204c144885682bb0b14214826b0d6a0d341a3817702b90e2642883bd174606dc23c843f153d04be201840708d604bc24184c4862f13b44b742ef83be16620a4c4750a9903ee3f780fb0fca1f6c0a487d707121f5416182eb01be0c5a128c4f308e221fc399889682cf13fc0d8815481f71f6c07d838a81ff0cdc07b8067120103ee3ed82e70fe2094417787eb0fde0dbc35c85e7010208e43f6861f18fe111c39d838f0af22afc43f87b5010a128407d863d00da059c22d848b096a03fc20e44a196be0642223c88b0a96151c27c889a85df1fbc35c87ed086a0bba128c7ef0fbe05243eb87db06de1e4c46b80d30ede08e41284443890e13b425b4435810220c2209cbad18950f9607b84b484af03dc19c890483370ce40358256826f2a340a540d1826a04cc1658627137a0c2c0cd80d1026d0b862c382e10d110f6616189f485cb022c31f85b0857b19cc59b42518fe2104c15e82510fd61a3424482ef129d0af634682ed096d094634685f307f60f641fa81490fae16443f886b90fb60d641b4894f0faa187c46b80c3057a0ef44a9859307ca18f42bc8005000e094417284a109a90af617684b484a31e9433c8683057a1a340a484a912a62a5c1f2860f0052171c1fc880b04a21822212c53f0ad10f663f781490fae1a341ec88fe882705243eb83d9818603dc1ec4289858604344fe851518160a2410d42cf859e30721fbc60100d60eec37f826087cf043460543d991ae1f52193c69d064d0f562fc8ade875b235418a42458dca246a0b7c47d09fe0224033816f11c605520a4c14907121f541d6879301be09121d6c7db06de1fba122c3890faa091446f87d887130e243ed41498fb605241c5c7d507130da43f741e9845217440f4414982921fc21c2c2dd0e3905260a487db00061dbc12287d9058a1fbc1b78af30f2509161c287da829309143ed87e502921f641c2c3590fdd))))) (q (q (q (ReplayFast.packedGroup 6 0xace15980fa80fb09dc03e426f84de03ea15bc2770c7d0aa631980fa854b18c407d428d84ee18f2140c37501f509d615b80fa84e309dc15f423f84ee09c2103c27704e907f631c80fa83a709dc1bc41c784ee0dea0cbc63701f505f614080fa82eb07f407d410b857603ea04cc36b01f501361af80fa80931a9c2b6403b8d3a084c2f18c19000213a401d804d047e02641428049032e224c18582cd02e901361098c1903a6071c3748713009a1c7c18285bb021a0fb2026c1c7042630640e986e9051a05d4185810b0f560aa40264175851a1c243898665059616ec1f684df02fa0e0a01dc21300aa081c443803b1502074c44982a9054a1bb40ba86ee86cb13d42a5433d912e0e3c11a8a78864f0a842e442cf8b1a1baa123c01503cb152c224846082870cec047819f1335010e12d825d00d6010a01ec601094900de1da84b8806b204c05087bc804312843b84001800200d401085e30d3a00dc23884f504260b2c01e867f148221fa01ec6a7099a0fa42de4037800200d4238802109ea00f40d880150a9611245ad8036807b000401a882b0d8a00de43f837d007900d642b8021006a0cdc0d8800109ea084c2f1803d06fa0eac1518241008e054c08288ea806b00d43fb80210362000427a880f08e2152c00a8449006e0df41c38428806f1a9c43f850b18c100d61618021000212fc09682130bc61a741808741075e0c9c2c082ce8003008410985e3000200d44268337100a2a8c23c40358002145446a8021006e0cdc2b4814304721fb41b680fb006a07944078abd0a2e10220a1c021000200dc19b85e30d3a084c5ac814306ca07961098035041e20220a1c5150d161a742f182130042000401b833716b211fc11e81c511aa0e7c1b28035101e101c1f8814308fa137437086dd098219dc55e8c350da100de10985e308fe006411e82410002145434e8037004204b411b830110820cf41b880fb18f6083c57c800b109613745ac83270cca15fc185810f0dd21bc437a87110826026c32b862b07a20f340d48ad88003145423f80210426178c1808001048e06c4120804703ca212c1768b8b001603dc4288a4f0fed079623f85e30426008412381b1109a09040238019047a069c3cd88410002145434e8037060211f426e8b59064e211433285790b0215fc27f8b8b0616030c08789eb0fd22b3c28f83d103c9091e000851511aa11fc01082130bc608dc34e83010ab6090411e8047038a091c42b843902a613fc5ac8844887304ac047818d09f208cc3dc86e10dbe0a6c2e488c70cf619ac0e186d10fda10e428e84511096208c3cd8ba10fed091e23f85e30426156c12080470002145401082370602091c2ba81530256063428383aa8aeb008410985e30d3a13fc5ac8884848f11fc2f182130ab6090402380010a2a008411b8301048e04ac0a983690ad1091e1b682468ab7213428a82130bc611e4551819d86d22012000c5e30d3a11fc01b8021025a084c058819d10c6006419386650b0200020cec5150bc611fc01082130ab6090402385690ace06c442b87f7187a176c428868b033a23bc42545698a2a178c34e8021042613fc2038b5915460cfc422456782a602d40aa455b8a2a11fc01082130bc61a3c5708c208a2b084c34e88550a2a03ec01a880d0ab604141a98565907a0b2c185455b8d3a178c1098021115e156c42a851501f600d44068337036211fc5a9455b89fe2d644414247811e0e443b482468a2b215445785e30d3a084c13b8b5906c911fe109869d055611fc2f18b5908f111fe15580fb004211fc422885510ae25941b887f70bb6214431b819d0fda212a23fc2ab06cb03ec010836d06ca02744418c39101a0b2c27f85db117a2964452846b07ae1a4417488d7038a030c42e875b10b218c428a447981f622bc1b6884c859f0b0c17488d703ae0b3a235c6910d062d243af4407900a2d643fe43f1912a200a153c55b01f5013e348833701ee283450884b8807b178c545402188f2008410985e3021a23aa010c479004213ac01e4021880e21c43b185e308f2084c02785670b2208dc34e803d18320c9c47583fb00aa00ec10385770afe042c443800d054e071437780fb08fe1bec5de801700420fc420f846b133a16bc6378c570f85101e2f184790426013c2b382370d3a1a2c2b4803d075e0c9c1fd803b040e15dc00682a7038a267400b847e807b178c109804f0d3a30641d783270b7a23ac2c0803d0aca0fb408582a7080d15a611c85690aea0f5c21a808110d224840c886870ffe22c22bac03f10fa22444424569842600ec15580fb06da002a2b3c4790bb6159a255c4e909d613641b6884d10ae2114255884a8acf22f442883270426178c34e85bd0b0219943ae886b0426178c34e8c19061604342b282ab067d159601d8019165d11e63c685650ee211e43ba83590eed11e64da847901f515963bb83690f190b3e167800088f30db43bb421b95c6032e3b8877701961a2c3c485e70d1a0dbc1b6876b01f62bfc0f4c6290acd062e0f4818a82af13044df414988e6151a065c5650196047646a86d0819715943bb80910e621de41b7835906da1b2c3b5877501f60b143c783890f1218d43178b6b098205244df88d905d626d43b981c503ba07340618aff01961db4221846508f21d4437487850efa21dc1de81570dea1c142e7811d07d6) (q (ReplayFast.packedGroup 6 0x12fc1fa4517821e2ef2251c95b094500c60188056898313040a040e1889e0ada067c0e1019e2f44174404d809a015a238c471028114561058c0a8a171a0450540d781a6036c06b805686af0d5c02b41af89120bb429184b680cf13fc03381af02a9108e043847500ce108c0a9856707e604aa102c695066e08121b3c36700ad141e0df861c897b03dc17683370df912ae34a84890d7a2082250c4a100ad118e1b4883b0ff9100e3f686350c5e12aa014c0f5066229340aa8737005219cc25e4049908a01240a04251865e16da07dc69108be267a03bc56f1271012627584d901f611c412887cf112200fc02484030a46117c03b44038ade152c44b888b0c0e1b82024c6c10c060122128c0fb08e21a9c27484d904a2100c336867f0d721b04266843d09ee117c452443d8a92116c21e87fa81f7141c272812d09a621dc41a850b00420b1428a88af01f6239c4558bbf086a2aac231451589ca134c11c88ae8a1713941b488ae8a0f1394362838710fe0d6445743658a8a0d92269c4e910f1121640188d71039110e06a80d3100510be26988f6804719a42ca8023090a10ba134c26904d61f8a0c2c223038506060c08185088604a2215c1e1085513164b484f5133512ce0ea8aa8895b1fcc6328ba505d10d2606a850882430d1c1a48267024112ae11c82ed0d1a10f2252c9f70f75111e28e8525088e22dc2528ba10ea91296292845d08c512860b48520893f0ba40e887c6892f28ec3e3448181222baa23fc44b051911e61f58b0c88b31ef41b487d0885f073c376441987ae10d415343df8d261cac17f43d981be2e22140c5670b2d069e0d3805682ef01942b38c0081e303c402b40998132015a0a0c1410f1e0a04256880f118a215c19f817702820f643c7417791ae034c0bb43d9850212b45a2880e82830504462436f8d220f5c1ef80e709162cd20a0c141117e0a04256880f0586100442b4141850212b440782c307b218bc31a85b306de0bb40a0436f914e0a04256880f06de215a1ecc3d911aa1a2c36843d9850212b44078a5304722964453436f86de296402b417782ee015a140c8c505021e3c256880f1392236c02b428790c217ec114808b0b9a188c4cc828685030a043e988290006215a1dfc45900ad0d6e4b48155029e0194519428190ae0a0419f88c4850b0dbc02b428190ae2314256880f136a234203cc2ab03a201e210ec28100ad06ae0d58056841f18a40ea820f050a2c440e5870704390a265ca87bb066a1fd20aecb9503b223620abc33b121a1eda02bc1570f2a015c3cd83d906b5055e3cd805707b21e641aa8057125a1eb202bc7b10f360cfc02b87a70d221e7439a87b30aba2efc1b48359155624ec3ca8799086a055c4da82c50f421e5c0b682eb03ba0734061815d16961ea4176876b018e2b34144434b85ae1c72027c3d70d2213f407b894b009d07ce34885530972122c50840ff811203fa0aec55d088502fe13a81f280af1ec402b83590f35015e02b8ad90f29015e3cd834b0f5a1a2c46a8799058a02441738057092a1e7439a833f017e1e5c51d82e90ef60bac06780e10f661e440e680c30bfe1cec32685fb0dda05744618105131a2cc424f434b8f320d2c3cd43978d6a217a0aec0570e761cd4184837d0f8a1b7c04b853f0fce057202bc0570f350cf6196871682df05bc04a4183810e05ba0aecaed0f51015e3d883590f322b643ca833f017e015c3cb40bf858a12543bd89b500061e4202bc49506b21e6456c8795058a0e5c19f877b136a1e4419d873501c20ba40e6879d019e05740e28a5b0602235434c85dd0f6606c405f83f70f42139c02b893b155606dc28e83bd07c6125c003833d08fa106202bc6e70de614140c187e308d211841df840b012e015a20cc87f0f510e5e1ec83590f310dde29f8aec86e70a844b4431585961c0a153c1ed054d0a5e14b85ae828b05142a34263898a098a12fc00f05be14ea0b5c58d04de1872065c51d097e021426e847d13d62e8406189190abe211424b84ff00d624ac1de8531083902fe345863508ba253a020c0410602234c42b84c110aa149421d842f0d7202fc63986830cf2124436d839714220a840c1854b0b9211842e58411057102fe42a885706e620ac165830100820df44c080bf017a062418a839d0542295c42689fd0eee1adc4d687bc8083215442b86b90d16149436884c1087621fc36f86e1109a19e435485ff0c8231cc40988c70b6a00040058089011e0a7c3de884b01961fdc1b981f702be1adc3bb81b50082060c2a588450832097a065c85710aa1ae426086df0d52204c005884b0dc21a2c29286d10bfe231c044867918e6065c21782e706ee2d3c0b580cb128e060a06cc3c901b22762229c82708a61e32192c325096d114e4578c03110510e634180b9186e0ee2214c44f08a612ca102c205184103ee25580fa83e707cc07d427784ee31fa0bbc27702ed07d613b81f481af09dc06b409d813a03ea172c27705c9104e5f280fa881309dc3b4440784ee1462100c27704010fb63b080fa84db09b407d43d184ee28ba102c27704090ebe62a80fa870709dc56042b1856203ea1bdcc8301f50b3e16780fa86f331bc07d427384ee09ca1bac48101f50dc662280fa86db214c07d436b8b5a03ea1afc9ab01f50c1613b8ae6859b24dc07d42bf84ee28aa15dc27713dd) (ReplayFast.packedGroup 6 0xeaa12ec0030fa20cc413082ab04ba20340e8823d041626d441e84ef1785097600187d1027222f413080b304b90c5e1bb857484bb13bc169838d042e24945c988af0416041408a847904561e7a0e4c00716c615f448140bf800602fc19d836f0c021a4c0cd81f712120a4449789af16d20f4c2d582b706ce10ec29e84ff031e0eea0b3c7d1110622f43008317039224240b341c981161f444418601039209744574317917a1f44441820b0452209c1f388af062e088c300861902cd0c5e3c6810d0d3a0c5c42a43e7917a13cc11488270116088c21c869d0416192442a8105062f0c2c60582cb0f5e2032130c5e70bba17d42f988bd01161f4444183170f1a098410582230452209c207880d07ce22bc27984391266192221cc671091e140c1dc440f8bba17d43e8831704c2088c2f988830bce22f404585d30d2607dc1e9837f123e21543cf833505b2156417f82b70872184c2d68688862f17cc44185f50fa2179c45e85dd062e24241118618862f17cc44185e7117a17d43e885dd0ba6059e406885500d6132441384ff067606c40b383bb0ace041428a844516c607ac3cf42618bba179c45e808b0ba617cc44181c9115e17d43e8825d8f1a09744068855031618344138261114a0d344cc808112b627cc4ca426189ca1a6c0458c1707d216b42c1425d81161a4c0fb83d30b5e247c42a833504ba098413a840f062e0ada30cc6930d6e0dfc3cf460d858a0b0c41e8647104d180e46b885501a602622f2c4ed085115ee040833901ee01ac2ad8b8a896312c45f5446788e2005200fc01f0f790ebe27783990bad0e16238859f02810bce238859f05e50d0e27785e486472ddc457430f85a628b2164c78d117a220c06a8c0e85631f3c273877c851716b42eb42838fa222f44a68882806f148c17680f70d2a00240098011077200da137c7d10002209a0f4c2ed01ee1bf20f1c391071e02520ebc57b0a7a03ba02fc00500be096c0178155029613d409541798d26022c410413b89de0e342ed404d866603d45588bc9044204ec02684ef064504ee07b87f71562088407a8bc90666320406184ef063e25141c98399027609842e9885511aa05e40f4885082f31a341c28a71095206dc103404d823204ec1584027890e13b42cf8471061e21ca00fc26f0eee009c42885ef03b2013400f82091095007e3a38495003d0136013885103b217bc137877710821d1c1748055149e119c33282c902f20f540f182831829009e0eb823705ce09bc1a18777004e0ebc2b8884500aa0a2c026882b13ee0bc610e8854809b022c20982f101a60132178c691011604cc17888d705d604140e288130582155442e85cd0eae256c363858110dd0ebe13787771096082452e81d10c05075e0eb861f0c1a2144145819710a90a2e422826f07061dda0ebc23704de187c3068851004e119c3bb88410e8e0fec0eb884b010210d432983af190220bc1df809283af031c06d820914b6075c33386f109362b3c14540278eee136402484e909ca172c425884d07e6009a306c5ef03b22d92303c60d11d10b3e17680f1077e12da137c60704de212c06f8855059e0ba4306c2c516dd182630f8b64859f074410e426f84de21520b5c16b0b820b3a137c2ed0c0e030c2fa855b0d1a08e425b82bd096a0ef4137860d10a218243148b7e8c1b0bb45a584028c130ba41b082c5105509be0e281d903a221441ba8c4f00161d5c409822b04de29c2303c2f103a20bac162860390560d8442a45ff8a4624a22fcc4c1064d17b607480f90ead17961c985d68ae703c41df84b48853121c214857281db19042e7406180c203b40aa45e3811a16f40a085c708e20fd22ecc5bb028102be23a80ae864f050419385da88a318a42ec41d38cd619cc4468399012905a60b481d2836b05a40da41c782d2071a080c1690201040e0b4810280fb05a403e416182d205820b1c16902c5057e0b4815e82cb05a40b2405788a2015a293c52700ad03b6076805681f303e402b41a5834a015a1b1c36300ad03a6074805681df03bc02b41418db605022edc6df0281175e36e81408b9f1b840a044f989f205022dec603028116ee3258140872b0e540a04391872205021c7c38f02810e661cc814087370e6c0a045b98c0e05021c3c38702810e361c681408b6f1b5c0a045b38db205021c9c393028116b62ff81408b4f1b0c0a045a58d8205022cfc6a7028113be3548140861f13bc47c42ef846e0bba0b7c96902dd04261cf830e807300e408443c58cc60f1209fc6f9027d084635182108b3b139c4ac455f8d3e157a2cdc4e914010a5e349829688f31a7c23c44838a32120a2cbc69f1171165619d874e8057000c015437589160dd2201c8d508050d6e199835a8b1b172c2f2458b89161892181c65d0605161e34588c28407122c10145458d2a15122c0c6c911b91066348841886971a4c1a544398ce210e20c5c32f03150dfe045837e833707dc0cd457f89fe216a2bac4ff12ad15b6197870a8ad31a544f1455d92b6258a037c00300dd14c635d853084970cc4125407b81fa01ea1a2c67f0689156e34688ee81671a4c05944eb8d2625d2024c4eb00910f4e30083d28a8b19bc43241718116051c0b8453b973e1fda223c239088d14c631789da87cb0bb41f245218cd619ec48682fe833b0674426436f88d60dba28cc0a110c2))) (q (ReplayFast.packedGroup 6 0x182c2de83b30332232c3e0404d95b22152025c3c110aa2354025868f15b61672021c03900860bb406684ef066601341ad8089011e08941cc81d30a1622340ac8c2b057a055429585da819b010c01c8091023a03bc09784bf02de033403582ed030e1fdc34a80f70af6095c405816912d200dc29583950b76173a0c3cb99102505be08e80390122204c5cc8918819b033449687f6825f204c02182ed0072024408e884d0b3e11c4525812f046e243406540ef9026010c1768091007204745cc87f71232080c077412f819603be0218039104a06d2065cb990fed01fe27385e70abd012e09787f68087212c01c823701de024408e88410e8e010c27783330142137442a88d502de18a400e884507b21fdc347804b00fe032c0a08b3b064d010e4258039046e03bc048811d10821d1c42a88d50c5205bc00e884509fe0f643fb89190d1e0d740c3884d09ba012c065854b0da215244b4844b051a183c0a085cf0b5a0a4c14e8985038a010a065c5e711aa08dc0778867019616b40a8c5bd0281012e23e868f00d613fc29f8b5509860fa408283bb02a214b402541878b3e11c41c285db0542318c1ce818d077505be222809190aa2b543fb88d5012208743f68361030e13043a8816f05f61dda0b7c23905da156c19e409190aa2b543fb884b01221ddc10e836105f5024642a8ad50fee024408e8039046e087406f81d9102600d423e84dd1742126c28e83c1108a13fc035820d02de06845c6416f8666074c044816e841b13bc46a86d102fa061c15485f91485076642a821d10aa2b540e5ca590fed06d634a823705da03dc6108ab30a42277c17f8c2b096e1a045c5803708e2176426241a3844a0962077c69b0d3a00d2066c237034e03bc486892a807300e43de403788be00da04dc45b051901fe27781410bb615d42dc839b01290166277896d03460e4c12983508073047422481d910aa23543478ad5060a016442587ed04721f8403f821b007211c417984ed058e10342144039823a18a40ea85ef10821d1c42688fb0d3613942078aa504f2212455d8b110b3209f40e582670cc60f2c01c870f0a8101fe02c884b04722b5431481d50bde30941f2405995aa18a418281d511aa21043a38059043617a44f688450b5a01fc4268471070a0fcc27985db0b7a133c433818d036901fe27481d50bde03544ec83c70c5229bc4f685e913d6147c108820f15de1884237865680b32b5418281d511aa21043a3812d003621342cf847109ea0e141b985db10ce0a842de89690966269c4228813065a0e6c122401b8c5207542f784dd0bd227b41218b110b32072c00d80590c421ba428f80cd18bd016637a872500b201fc04d820c836b152c2b781b4899704c424c810512f5076642a88d50fee07642f78b8f109618243f6437391aa11c41c2854b06e6176a1d7c5bb075d11b610d878c88cf1a6c2f78985039600e2224c2f110aa111656c87f7125a04721a1c5ad0b4a178a0d1c96d0685049e1c6832f000613bc0d1888b044a24f418f850b05be04ec2388126887316e44b4440b89de06ac1c6832f075624bc27c85db0b9e101634085a50b6a101208ec11d11790516227844b028a12d208ec11d10a10cf62a581a102bd04761428439023a1b3c19e8003067606c420588a105da156c2a5847109f2300449781e307550d9629281b106c90f3e0f185da823b0f3c08e86bb0fd90cf63e6833d10120cfc1ac89b5107110e63c4833d10120d6430243cf8816228208ec40b11421a341e78b1d0a6e0472205c28506b220e419e883b10110f3e35e8285067a20241ac8839058a102c3688529079d102e19e880906b220e4162868d079f228406f833d05d620221e1c4c102750cf6428836911790ce6052855081ff13f407f431d8d3a29f2076c53f01d909ce2e785a5053e172212cc399063d094e139831e845b0cb435f833d045a1b9210fc4f508cd08663f982190ee1075e27084dd122906e60d8806503c60eac49782b504b2094c27c85cf118e17245fe818f8b4a176a08dc38d09de175a05fc6930d0a2abc16a402d879e2154001882701ca1ca419c80f30f3e06e407b88a501de030c17388710ec600b445784dd08fa27ac24d851d0882147c05f8883170a0f0c45e841f06a611dc41e899d0bf612bc1f585c50fc502fe0d8800309fe0eec0c7812a805b2154072872901ee03cc3cf80ef03ae13d40d8833900d60eec18e811b017e24bc021821f012a11d42b0807d005a1154265854e83af03dc452888309ea21540d880e50e5203cc16a80c305ce102c45e841f08ee26742fd859f08e200fc2a580150a1a11240eb440b8c52303a1e7c69b0d3a028441342d989ea13e460242d585b22a6a15fc4f9125d0a6623885da847f0b5c16a86810cf608fc15f82990bad09062d685bd0b4a141c2e340d1811616b448f82b70b7a16941fc838507e9031626c82ab0d3a20bc40685f7002e001c20788bd0d2a0154130849510e21d8c2df8af90482031437382130e1a022c172885d087e15141e78487081622bc1a9846d021a034441e440f80aa17c21f3c331005206b408583768583203400187d105820d540ae8098858324b440640298052026439b82d3101a000c3e882c111d100a639b82dd05be1e7c0d883e705da00a21f3c73705a6203445280df05820baa1e9c5d7075616e41384377871a) (q (ReplayFast.packedGroup 6 0x41e452811d115213cc31482c881ff24b4406869d09ca043407f85cf020e065444583a90b720a7c3148985038a04264e88134820f1a74496880d021a03fc2e7864109ca0eac15185e70c52195c23480150a9a14745bb88a50102117c2918883025e2bd207fc4e50a7e13e449783ab032a14ac29a897f098604c4452890b08f62d82054c18d0362268c1d5892f09f203fc45780a9020e095c27f892b114a152c06188b4820f18a42f387631106091c176807b114902a60c3882680f301940bb8039005209d42ac809906aa0eac40681b1034101960bb811d007200a4413869d06fa0e1c0f1883d0596179c0c680a90ab2066423880650f1a01e41848105020e009c452834901961e3445280d510e21d8c08e8883059210ac5144065904e1a7403284f5021106660f1818d0722209c1c3883d059606cc1be88af13fa11b402181690332220a015c1b30ac21534015845500f9066645788a50ab2179c3b1862900f502a608e8039005205dc0c681e3070e0df4413880d033202a40d0c2fb0f1902a627a8a8d0151066641388af16ea11b40b4819394b222920c6c82706ce02640c3cb99101905de08e803900520cd4406892d023a00e4014833506761e340bb880d06aa0bea0c0c59f053105de406892d013105be5ca87f482d306cc17680d882c706cc3c288050086077c488887c82c30e7c01c40b78b4e148c24485ff016e057c28d412f97de0372051c4ed08be028a07fc1b1134613d427d859503c9036619d8176805300e4014812f023a03fc06c813b12da20f41c684ef0fa207542f782ab047a082c49289b5101903663e8882701b2173c320826f0b5a03742dc82ab0bb6222c20785a711062bd422d88a90a9a0204279851d09420c8c452412f81fe00a43e8811d10e214fc23888af024317bc27281d5055618a4424840f0866198c23340ff80721564406802901df02644fb809c81b31a742f7887106fa0e1c0f1883d012e01e416589fd115e1c0c18481db01b2041401388a4819713cc399407989b21ccc02440298072047403c802908da209c1c6833103620eac2778409019620341698925042e2e4c14888af020a025405680a501fe005429f80ee81ff136417684ff114a097444140ef82aa03dc57688a481970b9c160402980f200e42368827036213bc1c683310756042c16682b300520464125823105ba2e4a03cc0ef08da00e40d8811d0fa20c0459080791732203419b8037040a032c0644079807201e43e8811d01de2c8406e8629055611b409781b110e21d8c4528283003613fc0ac88af111e14f4238889e80f300e41c3883d0596078c04b80ef08da04bc1be811d0fa221c43b1830100f2203409080ff11490486077811d0c521f44155846d025e21c43b18283003615d423888ae80f307544f3834700f209ac090412f823a00e43e88367025e20342f78b210b5a0374250815905de220a0acc1b109fe15ac2a5845b09822bd2097c80d070e04a64da883c81ff081406540ef807204743e88559149e203206ec5ad0b4a16f42eb40cd88ea15aa02cc1b106620e341d584ef038e10244b682db12be01641e1811502c1032e0d882ed109e021c07f8533025503262d681e307a500de07b82ed0b4a00dc47940bb89f2064a055c4ed014711c401381810a95027e09f84de81230294140407b89b60f0423e8b85035230fc06e404b89821532021c06b09fe2d5c1dd4039809613bc02180910072027c24a885511aa08e434687ed04ee01ec23884ed070a0324214407b823a179c30f82390a7601ec1a289b30a8a162c3ab409f8892012c27780430eee024401c885511aa027c23883850bb60a841c9839b105602544fb87f70d1e0cac05586d10c1e231c1468229089627942a688250146239412d40ab8096010c224884b10aa1ddc27788d5013e11c42ed8393105627dc3fb868f070a0354274851d10ce185c609830e813f047401c80910086012c224884b10aa179c31488d50eee0354277853b109a0b4c347832b00da027c36882770196211405585db02820e6c46380950ba208a423a8a090a9902ae19582d300da13bc4d9853f09f202540348475015602142c786890926001405c80bb17960922055c0ab020a2bb2065c32b05a6114454e822917b1027e45a884c81370e6c532406d89de068a025c09b0096010c0488039023a215446a82390d1a1fb413b809f010201b423882f3081a0b1a036c0810bce23543f6861f0d1a08e424a88130eee14ec426835d0fc20b2c4fe831d06fa082c03685cf0193183c21e406d8eee204c426810d09ca020411c869d0a7e13e4261812902c611ec464806d0ad2209430a861105ae070a04fc11d10aa179c46a804b0fda187c34682390136204c34e80430eee02444208747108a01242f2853b109a1f8408682cb13fa0df4011853f0b9e176c3208bef0b59008e165810d0986131c32f86630046164c3e283ff07fa01d41568199013d012e40980430eee024408e884b10aa03243fb804b009903260ef8654813704740488813009a032a025c11d00861ddc06a85e71026024431484e917360f241e387dd0d1e2354025884501922134086847d09be27ac098853f027e14740ca860b0da2026c2a640c991aa204c2cf847109e60e142ed82a101920d74631854a819311c42cf80d509d2179c3ee87470a3a219c0648c5f0996) (ReplayFast.packedGroup 6 0x1a4403986810d0e0b541f080fd10ba210c08484b880e7001c413808b0b5a0d4c41e82cb025a051c34e8691024201cc07e80eb0f3e031457a80a3115e0434185820b02210316003808b0d2216941a180dd138e082c1be890f115d01ce003808b0b5a04840a38883025a04743e8869105fe0e941cf83a701ba2bd45e3845708be217425a84bb0896031433f854d00e601e427c82ae8243001c34885a70982148c24481e6820f001c0458691020d0476003808b0d2217ec4cc81f7066a16bc16a865317ea0f7417f8297044612a42588568822305c40e185b9040d0426213815107a1041e2d783dd01a103fe2c8800681f311842a640e98ab22032071c6950aba03f419240d9821e0442065c0e7022a0992056c0e901f21e7a055cb7b0131006e00d885481532eec12840a5865a0b4c07189b104561a5a048c409075502361b4888280ff16b404685bd0b1101ee1be88b303c50196095814a80731f1c001881c80532124381402385961f1410a40218d0a08fc30e401d92f2098a00dcad50fed001e08e803900522354011801b06d20a14003833f06b205bc0968629003a0654445812707460ea40c0807917ce1fcc010880505962614086831d038a082c084401d8036008c01488d5007200743f68065075624bc15a84f90b9e176c46385ac80cb00e4014801d0d1a001c096823911aa008c00d805f01560da408e8359050a05bc19f837d0269007601c802911aa008c00d805f000e007408e405f82760afc1bb401d86d20a14221833f11aa00740c083ab125e0ad427c85cf0bb619ac2d688c717ce1b440ce88b507e1007619f862906b20a141b4837d03c604c4238892d0ff21cf41f8801d01961ff2003c01b004600a446a80390436000c0d8800705da1fb411c85470896152c27c84710086036423040078072006c014821b00460da408e81b1067e23540038181075624bc15a84f90b9e176c33585ad118e1b4428e8be707e2201403f87fd120e24aa003c029023a00e4011801b043606c4001828506d223541c8838f0742019403d83650b3e11c427a8a4b098a0e1445481030eaa001c02f82350b7901ee01c811d0052008c00d80a900ca0da40f183910436000c14281b1067e18a40218163023a0fc4314873d00f61ff2015c003036203642978427005501961c8821b06b20da40d8833f0006235403283650b3e11c427a838506e622a4366815d131901960d8800300862e6440e8563102d006e01488d5007204741b4833f050a0d640b7801b0302019409d853f0122048410d4091807200a446a8065027613e408d802303620ddc14a8095015a02440118065007206c41bb802911aa04ec27c811b052a025405283c3003604741b4833f01fe1edc1f88107019a04e43fe410791aa0604402845d084e1d540a980dd020a01fc18b87fc81ff047401483890071024617682390a8d01e62dc828a80cb019401c802906d2047446a801b03020d64142816f067e12b409082cb0a7e14e45cc85db063a1edc10985ac80cb00e401488d50036060419f8023043606c41d5840900ca0bb43f682390ab602442a3812b012a112c2308153052a10540c885d680cb00e4011801b0052086c0d883ab05460da408e88d506b20a1419f8107095a03240328a8f0f6d01961ac8369050a05bc165840080370474014803906b20da4142816f067e008c1be838d0722078c1d180970152120400d89f70f6e1fe43f988490629006e1b48359067e235410d801b06ca167c23884f5070a005445483730c82029c3668153095a263408285bd102a00043db401b8436006c17682390ab6151c09580a702a5006e1b4833f003624b43db401b86b20da4142816f067e12b4165821b03aa006c06680ff05d21fe439e8bfb003a1ff200dc51d00f201945d087f90e7a0aac00d4107815a00e40d980290436087c01c810b023a05bc15184ad05962e6429c80ff0f6e1fe439e801a804700a446a8039023a041c11b833506760cbc10d812f050a0d641cf83a7051206040b087ed04721a340548481125a1fcc010880518b6008c29f85cf0a9a183c23f4023821a1cf43fc86290986008c23d86630ffa164c0408b7282c300e401488d5073e06041ac811d020e08dc1428289025e0cec10d832f066a110c098848109a624b43f9880507e20b2c1c0810d08fa2bb41cb813e826318a42f38b9f02621fd20aecbe70b7904d649681318fe6316c40241078052235401c811d020e0e34198813b0652060410d853f025e0a141ac816f0243047464287b70ff204844024107805200e446a816103020d040148161007204bc46a811d020e04c42ed4107866e16b40838be70fe504c601c833702c200a409788d50bae04d4098814586b212b209ac2ed0fda08e40a2860f051904c608e80290072058446a85d706b20cdc142816f059613e4054812f020e03742dc8131012a033407f8b990a72118c39e8bfb00f504c622e8446825f00a419f8038820f2c845f3815681ff1f1c47083f08153179c08e40798f8e05741f840658f9205744024029807200a4032838d065e049c1bb892f09f2173c202813a80cb047401c802910e21d8c413869d02ee019403c818d01521e34496880d06a620f416580ff115e167c23885db0b9e19b435985a70b4a2bd421f80a3114a041c44585b90bce15e4314801d130a19a40e781e10789)))) (q (q (ReplayFast.packedGroup 6 0x6c406e83ab03ce15cc051805901ee07ca051c0bd0662041c0be811080f301cc05b801f016e01e403980a318ca204c2d680bd140e03c40e2896902c2045e113826481e3022c13381a9017a0b9417685ad023a281c17581c50186058410881a104ca23041fa83b5022e093a05bc07900e6028c17380b702521f42062c343049601fa05bc0bd038e031203cc07305ce028c05b801f016e022c05e85ad05da03c44b6811d03620e1c06e85db00f2079c27c8201012a117c0a440b792da16b408e808b04ce06a405b81610b7a06644ad868910da0b8c0f3842d056e054a05bc08b07f202f408e82e5035223040e483f4814702f408e808b05da02dc0ba8855036208940b782c1014605ac0f6815d09461e7a0b7c16f034a2bd2078c11d0912160415281eb086d02de05e82ed0b5a047404582e504ce06a41688249057e080c07884890b4e130429180b70a36021c0bf84610a9d092608e808b04ce06a416882ad04da080c2c083b4844b1304291854a839331644e341758b5a02f404584fd049609240b587bf03da05d424483b701cf039c1574107817a0b9417c40bd820e072410d80bd044a0e3406e833f11aa0a1c3f683c3050a058c4178ac8844b2354143801e817b041c0e488d50b9a047404580bd0fda0b4c25581fd82c6068c2f541c98f1a01cc08381c903fa007c14b828712da0584371882a83fb072403982e7020e04741c680eb021203743e8822503fa0482112c11d01d61f4414c81208403101c15141fd84920204100840707a2024c225802f0eb206ac2a341c980e607f400f8107011608a4133828705a201fc2d381c883fb041c08e838d01d6042406e81fd02de2bd20fec11d03ce08942e6808b05320b040a381c50fa2220c57a879f07aa117c16f8bd5143106261ac8285105e1292090cb3f1105041e2d6811d0116041c46a87ed02c6068c15e82e700160d64142898d098204842ed8751031207f215ec5ad01160b3c05ec8d50fda074c26081210bb61d441a78189017a1fdc0af8284820f1e34413807305860af4441831b167e1f444c8810686371e343018826857b209c16183fb04920af44748166859f0da4005c00b10250af6125829302d5084613385ad011605841fc41078492099c08341fd817a057a0b5c17503da0b442d6808b023a1efc1db821102a6079c2d285bd0a0e01fa078c2ed0116047407882cf077e06bc343867f12b607f410182bd02d50c6651d87d082c3099c045811d04b206843078161056d080e08e81a10406079a152c6c905490aa62fa877e82fb0a640be824880e701cc42a426b8b9a0cac15441c983ce2a7c0b781b480e701cc40682d30b9a0ca41c68925064208ac0e480b3022a1e7a0e4c3290ab217341c6892504560724441826b08b20aac130811d0f1a012402a8ab88393047414c82a712b605e42a285a5056d001e0e48006837306e400341d788ee001a07fc0ff03ad02fe05f8006862f2d1c003416781fe059a0bcc179000d07a60f4800681a303440034315897a001a07dc0fb000d0c3e2018006860314c400342fb9822001a17cc519000d0106020800685df0f7c0034287850e001a172c36f000d07ce0f98006809f013c00342e18832001a16ec34b000d05d60ba800685a31354003418b8316001a164c46b000d065e0cb800683f707ec00342c786da001a160c413000d0afe1b58006857b0d7c00341ed83da001a15cc319000d0abe4ca8006855b0fb400342a98906001a153c37f000d06f60de8006854b0b8400342a385ca001a150c34d000d0a7e1fb80068337066c003429d875a001a14cc571000d002e0058006852f1e1c0034293886a001a146c58d000d0a2e31680068513119400342838d6e001a140c4c9000d09f6281800684f30c6c003403d807a001a13bc7a3000d02ce0598006847708ec003426b8ada001a133c5fb000d09963c0800684c721840034259882e001a045c08b000d095e2c3800684a71ac400342518e86001a125c5cb000d09263298006847f0b4400340938126001a11cc64f000d08c65388006844b0a9c00342239002001a10fcb81000d085e5088006842b13ac003421186f6001a02ec05d000d083e4378006841b03fc20f420595ee001a101c379000d07fe550800683fb0dd400341f986e2001a0fbca51000d06de0db800683df0ae400341eb9316001a0f3cbc7000d07964c7800683c3115c00341df8e7e001a0edca89000d076654a800683ab03fc4d4408381fe020a0e9cabd000d073e53d8006836b217400341a99332001a0d2c2a5000d068e3178006834316bc003419d8b42001a0ccc1eb000d06560fc8006831b07fc003418783de001a0bbc3db000d05c607f83cc82df07f400341638c6a001a0b0c3dd000d05762d1800682a716a400341518b56001a0a3c5b1000d050e2c28006827707dc00341398d26001a09ac68b000d04c61eb8006825f1804003411d8d22001a088c2f9059904262d383c281d7001c2e6818b065e120a039c0730f1a2154003880d01161a442d68037097a07fc0f7895b01d30bd434440c5800e0dbc04585fb13321a4416780c50cf2256c1fa82230e85031600385fd09e20cec07881a50286053c4cd892f022e089c3a440a3800e022c34885b1123e2f1c1208afd068501ce42a8007101a04b40748367023a1f441558147110617dc00385ad0116) (q (ReplayFast.packedGroup 6 0xcec035882700c2159c161894103320a7a039c36700e5020e00f88710ec6209c01d855880e7203404c80770f1a020c45280db11be01ca041c3bf00ba0a84056407780ee1f4203ec7d1013201de4da807386ae20f2032c67d0d0a050c2f5405d854204c408e8289097606544ad40558c1e07fa014c165023202ea00fc0290b9a01cc045805511aa007c0bc806500ee02cc03c83e300ba01f409a88d502f2173410b82fd033a155c04386d10b82109c0a0407d826a0da4052832d11aa05e40398c1f18421a5c2498555027a01f203bc01f00aa01cc56c88d506d2212c10d80d500ee147443389eb0b7a0e14426407780aa022c00f8073005204d446a80650b9a01e416986d1020e0384288850100ed0196014801f00aa23540bc847b026a0da42e680730116092c032805d077a020c27f828d010e039403e8492810f307c0ad8115042d020e039884b043613a406a849a80bb087c0f7805d042d019600f8ad900a9007e0328029003e025c05140658052007c04b805511aa0d6419f807900ca046c2de8109159226d4416406580f2235408d85bd02121d5200fc07300aa00a42e6821b00ca212c3fb84e901b6020c4fb882b05b60a7423d849b077a007c10481c50445020e02a821b00e6212c06d872700a901960148055043601941c680dd02120d6403c875513ee20b2032c28500ab00a4032805510aa02f42ac808306a60b4c39b81ad010e02242ac80b30b9a022c125822d0f3e061c11586ad0386186c1034055816200a403282d30b9a01cc05788a510aa1e343e88329071a13a406a8321020a031444180550265031616985cd071a0ca418f822b04160c842ac8139054e1e7c05a826105562b842a940b180ca0d9c42a40af85a604e42e6822904d608541958239156901d62a18a3080cb00a4032809700ea028a04bc2f900d60a02041c88300ff139c12e407580ca00a41988003071a20343e883e704c20aac0e8823d041626d42ea883c80cb2154014880d0f1a052403a806500dd01d60c5806f8fa227dc41e882f06a901962e6822904ce098c075806f065e0fd4339895d04ee077c5d5404b8b4e13042ba83ce80631304293854a805300c401483690096019407a80c50b8601d203ec5ad11aa1494260854b08720502032c0791026019454f40758b7a01fc0df830080cb0d74020404b806200a41b488d5026a022c163813b01e2088c0b181a30b5a04441ae8207009601741da82a70012149426085db11a6318c07c405d91aa04d458981bc809704ec04582d7030900a60188029014601e42d688d5026a022c088804b00ea0e744698c6309f205042de898d0a4a10bc2a6854b0922118413e8411086e0664111404b90260d8c03981cb109500a6018833f00ba012c1ac84ad050a00a452c833f18ca0174039849e805301e403a81e3012e0df402e82a9050a0cfc240807310061fe43db87fd0fea0aac1658029152611b457c806480f3235409a8163113101963fa805d0f6e26f4165873d0ff216b446a813500ea0df40f18309060e025c06c820b100a03141b2898c809700c402e85ad026a092c11d835900ea078c1c781b308ea01941178a370382094c08385250095019603a85ad11aa04d404580c50b1226342d9817a805317d4014405d850a0cfc2d688d5026a01cc04582670222095c445835900ea0e440f1892f00f201940ff81a3131a1494260839f00ba10dc2488a3f053901e613e807d00d202ba03ac5ad11aa04d42ed80dd09822632032c19903b1016e2b3810280a71fcc46f8359102100c6018815910aa209c06887d100e60aac34e88a504c221c43b180830f1a0cdc0d8836706a620f4165807911062a4c57c805b038a061c0c682fd04861e7c02380530162052c37681050f8a0c2202dc07304c203443e882ab104e229434e807911062be4041878d03620d4c41e89bd06ce2a4c27382cb066e21c43b1813901160334457847d00b6030c62482f70a12244c56783bd028e187c03280d9021e01d4134827a80cb022c185830904160df406281c305760eaa02dc3370272308417f868105aa0324043805b00c90336039847109ea091c45480150a96029c29e8155087612c4151407981061e340d8833701a201cc45281390116092c27f8079019a108c457851d03c613744f080dd077a0f440a94083904e03443e8807305561a74452826110e21d8c2748af910920d9c06a8aef0b7e1f7404189bd0f5d056642a85590061034642a80f10272099c045813b0342113c19a855901a22eec0ae82b680632034018882700e6064a018c031101a007c406803101320c6441340cd82b203340aec1e301b9045e24b881c8063215408880310b5a045c240835702920cec04c880d18ca209c17580c3098a0fd4128820b060e0c2c1be810514e607d20a4c35700e62034452846d14ba20f208bc3fb022d03862fe848d053901e61258139011608fc39c8079030e16f407081a082530ef40a34117846e059a088c5ad0b72045a078c1390276096205ec2e700e60fc203cc5fd0116092c1f987bf04a501ce03980bd00f203c4187410791aa07f2078c5cd11aa02f408e84890a5223f414e82df01e210da07ac08b03460902078c0f505f501e603c8073017a0bb40d880b7844a0c3a051c01f0fed01e6005807380f2041c051801f00e5028e03c8107017a0cc41c682ed0212) (ReplayFast.packedGroup 6 0x2e9c45486830ce219fc24685eb03fe183c1c2402b800a209c0a2833e804b06c40038013067e0a1400e8a59022d004e00f888304de1f44457864104260092007c01f0ffa20343f987b711aa084c0008641070a00ba002c023001e007c19d800503c60e44497838718ca0e3c1be81b9046e06c4003802b007a209c0098169139a00e201ec01f06761a6417481c514aa096a015c01f067606e40d88285007a209a002c01f067606e40d88007007e268c1d5892f056a13e416c85cf048e190414d85b5118e13641768143086210ec2d285db0cf619ac0ff8255039e0f8c5f58005029604140898c65000e0bac008828501be007c44e8bef10f5004600f888317de22ba007c023101a08345f9800f0021007617680b6801f007c14288d506b20cec0dc81b1000e0e440f1838f0742004c00e802b0da2074c463819d0982050412d8679046a146c007815e8023007c03c88d5000e0cec11b81b1025a00fc4d1818107561184402892f056a03fc27c85cf0bb6091c2a688c70cee0bb428e80111006095423e8a21039d004e00f807911aa00fc17984710b3e13d44cd856f064e0c4400984b1036d00f646b80c3026d00be4028025803e178434c83eb09c207c4181830715960df433184250b9d008e003846d0046009c01280ef031200bc3e84025804a102c01e88d512da071a013c01f021213bc003880d041a235403c81d3004a01943f6800d03fd008e2368023004e034c4fb88d710220d644134027803e010c2368699000e1fe43fe880d06b21fcc3fa82cb004e1edc4de87ca804f007c3f983590fea0b2c03c88d5000e1ff43fc80190d3200fc022837d00f60c244fe8017020a201401384710b3e0f8c26b8327091e09e41dc4045803e1fcc0c0880507d6043410c80ed17dd010e236833f101a02ac4134023803e11b40038019007e0a141ab880d0ec621c44418827107a178404c8b4502da031c45281dd039a0bcc37688af00460fac0868050807b0e3413a8127065e0eaa00cc01f007e21dc1798018805f0484406401980920ac43c14011826a07fc226821e800f001c1b48010802700bc08140118032007c008857f010a0cc400181b109fe004c0038285067e23541c684ef02360ddc021829504be09c437280670a2605dc08140198026001c142833f003200f41ac811714b212b201ec01f002206c427f8013000e01cc1424019803e001c19f8013007a177400881b10d3213fc1fd87f90e7a0d6440187f3100a1fd426e847d0596011410982ab0376312c00c830b008e0414087814d0de2030c388849b159e05c2022c00706b21fd41658011036213fc009828502ae1edc14f806b1256065402d4043833e0242008c00706d2001c10d82850026110c021803d0022235401283c3050a0cfc09a8359008a27dc0e98805116a1b42022c7f5105e1eea008c4430021010e003821b050a004c2218043090a00f4029801f050a0cfc46b87dd06b21fd440284af00bd00f600388d509e600f2021c013000e235426c84d3007b11c40c0873303c5004e022800680230d6440188df1065001e00f8699002213fc0d88013009e0cdc2ac88a5009622bc26e80070306078c1d58271052a0a4414785cf0a7e2bb4082814f18920bf417b8230800f007c0088013009e012c0428337027206c427f8003025e04ec141806b033624ac003804303ae10841d084f902a209fc2e74013803e0044438876300c220340148827007a2294025801301be22bc3e8826f09ba11f4321849b1742110428f871b061a145c49f403d803e0b0c01e87d111d20b2414984ff05c205bc160895b01ce1e7a009c0030115004600f88710ec601841fd878d0022004c45280d509d2177402c87d101060e34277855906a62494155883d0416212428481bb095e0ec424d8acf1032075202cc01f025e004419a813b1776078c1a9883d017e04e417f85590f1a004c45284e900c2035434c84af00b213bc03b806d064222bc04a810508fa05cc09f8aec80b304bc3c688a501aa209c0ed8627020202e405a8059115e017e23e809e80b313cc238859f09a1004e00f801102721e3434c8293010202240318085115e1f44009845f15ea050c2d2806901fa129c16a868909de209c1a98213021a1592008c78d00c2203400888a513ee016441e896d101a29644138025824e0cbc02f4011803e1e34406806101120214012801100dd01663e8882f013900a60d8800306620e3402c84ef02120ddc1aa82b302160b3408f80288117007c0d884ff00c201ce097833b00e5012e0d884ff00c211c42cf854b1152012c29e407380d624ac003805a80d3050c098811d055e1d6c343848b042e06d417f860f073e175a009c06301020a4c098811d0572064404980e30d061a1c33f848b042e03f4102806900e6116c0094073883a03042a34069803e185430781c30236175c1c7823280c70cd4039402581020a4c098811d00c20ae40c880930d0619fc2458759004a00bc289841d036a078c22d83ef0bad004622f8081052604c4030812f054207dc20d806900c6143c0f1895b0b9e0abc3ac80110c1e0792044c081090e03ec14982f308e2167c39984f703c6063a043c5dd003d01ce09d8139054201cc33b867d0d0a048c17f407785a60ca4097813b015101ce09d828a80c30d9c406809900ee007c406869900e613fc0d58003025e))) (q (ReplayFast.packedGroup 5 0x4d411b86d10a3a27ac52c80348047235c01a400587d6001200ec00b0006212a00bc12d0027000c3bb8013002e04e4005884b09d2035442a88d500f200740078a9f00ca068c368851d093a12641de847b01d206da00ec01f00061ddc005884b003a004c27480d510aa005c3f084af09de167c409884d0fba017a005c0030016215200ec00317e2005e00180130eee1fdc069885511aa01e400581351096166c28e86d111ae068c00ac0151025002e001807911aa0e2c00581a3002b13bc0078a9e8027000c026800300261ef43bb87f7003a074442a813511aa01e402b86d10706068c1048845153e0a4c42540138006013400187770fee004c00b884a8027000c1df8013108a007400a8010803b000c178401781b61c9c42a401581ae1c9a009c003054217b402e401180062152003c8450007000c1b480110026000c44a801d000e01fc2ac4011803e000c00382d3065211b41c684ef06420c7c011801d020a082c00888af0bbe138c23c40138006001c19480f7062a0bb406581f3030e00ca008c01f08e209cc0c0400f803e10ec2fc4007800600940018369003e005c0018011046e00540d88007007e0d9c00780128033007c273859713c215dc09440158362000c19b8139000e00dc07b831505da0c4c0d78187031a0ce403880a712b60bd41d58015097216dc10740178006004419b845905060d4c09d8139000e06c42ac81e906d2005c33e86810b4a169c5d48af50f3e0c5c0f080190756078c239856080330aec12681c2802f007c003803f0022000c19b845902760d9c1b481b103d2003c2ac8283002e0e440f1812b005a2cc200bc01f00060cdc22c813b03d206c400383ab125e0ad427c85cf0bb6231c2e48521039e10c45f54011800600940018369003e001c008823708da00340008641000604e401f876310e2114c1798385112a19f42d3803b03f607e2008c00306d2007c00e846d000e00640018139007e21c43e8813b06a60cd441e82cb00220bcc238859f004e00a40c0832700f6050c218860f002e0f8c0a34029803e167c0018139000e00fc340867f0b4a0bfc26b85c9011e0492013c01f0b3e11c40018139000e00fc1c285cf0d0219fc1c882ff024a135a008c01f00060d4c41e8699000e22bc1f5810d18b60df401386410021009e63585ce804b0da4413402386d2000a00ec003000e0232007c4710b3e13d42a588a90a1a14f2002c07516a9000e00f800700460014001800d004e003c00f81b106620ddc08484ef000e04d446a8079003a046c03280550b69003e001802900f9001600f80230362001c01f8005001a003c015802505e611c42cf84f5099a) (q (ReplayFast.packedGroup 4 0x1c1698215008e030c01f8031005e088401d8231077a09e40368206800f0014012813b00220d7409c8023003e01e40038035005a00fc0a181a304f20544097800a800f004403c8005004a04ec01e801711aa000c09c82ef00261a1416b800f0066002413e81a30042001c36886410b76147400c80410051000e00282e70005006e28e804a8033006400e40038006006a025c9e1003901260018304802714840094041898a004a00fc00300810006000801e808f0284009404592d2004a021c245002500fe00980030d2d005e00b8922807b0a0c009403b8936007201cc0b3002500de0098715003d00d60018a9e8067000c3ab403188fa0072017c4dd003900b607980128017002c1f1402b8016124a014c0031099009e109801e801b003400f402580061ef2011c003102500561968012800b00740018011000a1ef43fb801501be27a4001801d0f7a005406f800314d5005610e80030c0d001600e8003004a004446a81350fee00140118ba10a3a1b4403c81a314b20052011c01d0006004c3fb80df046e008a002c0130006007400f88d5026a1d1c420869900ae069c01384dd00f21b441b181a310562a7c16285050062033c27f8723000a2112013c0030026015c42684f50b3e0dca012c00300221fdc009801d0006087406f819711aa) (ReplayFast.packedGroup 2 0x50002008c01c82d3002a001c11b801111aa04e4277803712a20b7403c800f03ae061c01a8107005605441d7809b001a011402140018006001c024801111aa021c00281390002009c3208079070a0d74014802f003e08f401a81c5034606dc36883bd0035001e0088003000a009400b835d0276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482338 : (runProg 6 (evenMask 217) (s2482338,get4 s2482338 0) p2482338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h28 h32 h56 h58 h60 h64 h94 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482338 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,Z1831,Z2689⟩,⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 Z1120 94),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨Z488,Z1341,(R Z2273 u124 124),Z3469⟩,⟨(R u71 Z736 71),Z1565,(R u57 Z2503 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4043 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,Z1868,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z361 71),Z4134,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1175 71),Z2145,(R u57 Z3014 57)⟩,⟨Z535,Z1390,Z2347,Z3752⟩,⟨Z791,(R u94 Z1634 94),Z2580,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4065 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),Z2806⟩,⟨⟨Z436,(R Z4160 u62 62),Z436,Z436⟩,Z1235,(R Z2191 u171 171),(R u121 Z3142 121)⟩,⟨Z579,(R Z1444 u124 124),Z2395,Z3905⟩,⟨(R u65 Z851 65),Z1726,Z2627,Z3987⟩⟩,⟨⟨⟨Z182,Z4086,Z182,Z182⟩,Z1020,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57)⟩,⟨Z460,(R u121 Z1279 121),(R u60 Z2231 60),(R Z3261 u128 128)⟩,⟨(R Z647 u69 69),(R u94 Z1535 94),Z2465,Z3930⟩,⟨Z883,Z1758,(R u60 Z2655 60),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,Z916,(R Z1843 u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨Z497,(R (R Z1364 u28 28) u155 155),(R Z2299 u173 173),Z3608⟩,⟨(R u71 Z745 71),Z1584,(R u121 Z2525 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4049 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,(R u37 Z1885 37),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z368 71),(R Z4140 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,Z2152,(R u121 Z3038 121)⟩,⟨Z544,Z1421,Z2361,Z3825⟩,⟨Z799,(R u94 Z1646 94),Z2588,Z3972⟩⟩,⟨⟨⟨Z155,(R Z4069 u32 32),Z155,Z155⟩,Z1000,(R u101 Z1933 101),Z2843⟩,⟨Z444,(R u57 Z1245 57),Z2203,(R u121 Z3150 121)⟩,⟨Z587,(R (R Z1470 u30 30) u157 157),Z2412,(R Z3910 u32 32)⟩,⟨Z866,Z1732,Z2642,Z3991⟩⟩,⟨⟨⟨Z186,(R Z4090 u48 48),Z186,Z186⟩,Z1028,Z2011,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z473,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u60 Z2239 60),Z3319⟩,⟨Z652,(R u94 Z1539 94),Z2476,(R Z3938 u63 63)⟩,⟨Z892,Z1765,(R u56 Z2659 56),(R Z4010 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1855,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z331 71),Z4120,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u121 Z2980 121)⟩,⟨Z512,Z1372,(R u101 Z2313 101),Z3641⟩,⟨(R u71 Z751 71),Z1589,Z2541,Z3960⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,(R u101 Z1892 101),Z2786⟩,⟨⟨Z387,(R Z4146 u63 63),Z387,Z387⟩,Z1209,Z2161,(R Z3050 u124 124)⟩,⟨(R (R Z569 u28 28) u140 140),Z1426,Z2369,Z3895⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),Z2592,(R Z3978 u62 62)⟩⟩,⟨⟨⟨Z159,(R Z4073 u32 32),Z159,Z159⟩,Z1005,(R u101 Z1938 101),(R Z2856 u120 120)⟩,⟨Z451,(R u57 Z1253 57),Z2219,(R Z3205 u128 128)⟩,⟨Z596,Z1499,Z2420,Z3919⟩,⟨Z875,Z1749,Z2646,(R Z3997 u62 62)⟩⟩,⟨⟨⟨Z190,(R Z4099 u62 62),Z190,Z190⟩,(R Z1070 u69 69),Z2048,(R u121 Z2933 121)⟩,⟨Z479,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2253,Z3327⟩,⟨Z700,(R u94 Z1544 94),(R Z2485 u128 128),Z3942⟩,⟨Z902,Z1791,Z2663,(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,Z938,Z1862,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z340 7),(R Z4130 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R (R Z2140 u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z525,Z1384,(R u101 Z2322 101),Z3663⟩,⟨Z769,Z1597,(R (R Z2567 u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z973,(R u101 Z1899 101),Z2798⟩,⟨⟨(R u65 Z422 65),(R (R Z4152 u48 48) u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1220,Z2167,(R u121 Z3132 121)⟩,⟨Z573,Z1434,Z2374,Z3900⟩,⟨Z811,(R u101 (R u65 Z1703 65) 101),(R Z2616 u179 179),Z3982⟩⟩,⟨⟨⟨Z163,Z4080,Z163,Z163⟩,Z1015,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨Z455,(R u121 Z1271 121),Z2223,Z3257⟩,⟨Z602,(R u94 Z1530 94),Z2432,(R Z3925 u48 48)⟩,⟨Z879,Z1753,Z2650,Z4001⟩⟩,⟨⟨⟨Z267,Z4103,Z267,Z267⟩,(R (R Z1098 u30 30) u150 150),(R Z2060 u120 120),(R u121 Z2937 121)⟩,⟨Z484,(R u94 Z1325 94),Z2260,Z3384⟩,⟨(R u7 Z722 7),(R u94 Z1550 94),(R u57 Z2490 57),Z3946⟩,⟨Z906,Z1817,(R u60 Z2667 60),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,Z912,(R Z1839 u164 164),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4112 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z491,Z1355,(R Z2274 u124 124),Z3488⟩,⟨(R u71 Z739 71),(R (R Z1577 u32 32) u63 63),(R u121 Z2516 121),Z3951⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4044,(R Z61 u130 130),(R Z61 u130 130)⟩,Z947,Z1869,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z365 71),Z4135,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2147,(R u57 Z3015 57)⟩,⟨Z538,Z1391,Z2356,Z3753⟩,⟨Z794,(R u94 Z1635 94),Z2583,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4066 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),(R u56 Z2807 56)⟩,⟨⟨Z440,(R Z4161 u63 63),Z440,Z440⟩,(R u57 Z1239 57),(R Z2193 u171 171),(R u121 Z3143 121)⟩,⟨Z583,(R Z1446 u124 124),(R (R Z2406 u48 48) u63 63),Z3906⟩,⟨Z859,Z1727,Z2630,Z3988⟩⟩,⟨⟨⟨Z183,Z4087,Z183,Z183⟩,Z1021,(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57)⟩,⟨Z467,(R u121 Z1280 121),Z2232,(R Z3262 u128 128)⟩,⟨(R Z649 u69 69),(R u94 Z1536 94),Z2468,(R Z3935 u62 62)⟩,⟨Z884,Z1760,(R u60 Z2656 60),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R Z1844 u164 164),Z2700⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R u121 Z2977 121)⟩,⟨Z499,(R (R Z1365 u28 28) u155 155),(R u101 Z2304 101),Z3613⟩,⟨(R u71 Z746 71),Z1585,(R u121 Z2529 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1195 56),Z2154,(R u121 Z3039 121)⟩,⟨Z545,Z1422,Z2366,Z3854⟩,⟨Z800,(R Z1657 u128 128),Z2589,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z156,(R Z4070 u32 32),Z156,Z156⟩,Z1002,(R u101 Z1934 101),Z2847⟩,⟨Z446,(R u57 Z1248 57),Z2214,(R u94 Z3193 94)⟩,⟨Z593,(R (R Z1471 u30 30) u157 157),Z2414,Z3914⟩,⟨Z868,Z1734,Z2643,(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,Z1032,(R u56 Z2023 56),(R u121 Z2930 121)⟩,⟨Z476,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u60 Z2243 60),Z3321⟩,⟨(R u94 Z681 94),(R u94 Z1540 94),(R Z2482 u128 128),Z3939⟩,⟨Z894,Z1773,(R u56 Z2660 56),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4035 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,Z1856,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z332 71),Z4123,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1163 71),Z2112,(R u121 Z2981 121)⟩,⟨Z515,Z1378,(R u101 Z2316 101),Z3644⟩,⟨Z754,Z1592,(R (R Z2562 u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R u101 Z1895 101),Z2788⟩,⟨⟨(R u1 Z389 1),(R Z4147 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,Z2164,Z3105⟩,⟨(R (R Z570 u28 28) u140 140),Z1428,Z2370,Z3896⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),Z2593,(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z160,(R Z4074 u32 32),Z160,Z160⟩,Z1008,(R u101 Z1939 101),(R Z2857 u120 120)⟩,⟨Z452,(R u121 Z1265 121),Z2220,Z3251⟩,⟨Z597,(R u94 Z1527 94),Z2424,Z3920⟩,⟨Z876,Z1750,Z2647,(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z191,(R Z4100 u62 62),Z191,Z191⟩,(R Z1072 u69 69),Z2052,(R u121 Z2934 121)⟩,⟨Z480,(R u94 Z1315 94),Z2254,Z3351⟩,⟨Z705,(R u94 Z1545 94),(R Z2486 u128 128),Z3943⟩,⟨Z903,Z1799,(R u60 (R u56 Z2664 56) 60),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,Z940,Z1865,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z341 7),(R Z4131 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R (R Z2141 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z526,Z1386,Z2325,Z3665⟩,⟨(R (R Z782 u32 32) u48 48),Z1598,Z2573,(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z982,(R u101 Z1901 101),Z2799⟩,⟨⟨(R u65 Z428 65),Z4153,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1222,Z2168,(R u121 Z3136 121)⟩,⟨Z574,Z1437,Z2377,Z3902⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1704 65) 101),(R Z2618 u179 179),Z3983⟩⟩,⟨⟨⟨Z178,Z4081,Z178,Z178⟩,Z1017,(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨Z456,(R u121 Z1274 121),Z2225,(R Z3258 u128 128)⟩,⟨Z609,(R u94 Z1532 94),Z2434,(R Z3926 u48 48)⟩,⟨Z880,Z1754,Z2651,(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4105,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1100 u30 30) u150 150),Z2064,(R u121 Z2938 121)⟩,⟨Z485,(R u94 Z1326 94),Z2262,Z3385⟩,⟨(R u7 Z723 7),(R u94 Z1551 94),(R u57 Z2493 57),Z3947⟩,⟨Z908,Z1818,Z2676,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,(R Z1840 u164 164),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z4113 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z493,(R (R Z1362 u28 28) u155 155),Z2276,Z3500⟩,⟨(R u71 Z740 71),Z1580,(R u121 Z2519 121),Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,Z1870,Z2760⟩,⟨⟨(R u71 Z366 71),(R Z4138 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,Z2148,(R u121 Z3036 121)⟩,⟨Z540,Z1392,Z2358,Z3820⟩,⟨Z796,(R u94 Z1643 94),Z2586,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4067 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z997,(R u37 Z1912 37),(R u56 Z2813 56)⟩,⟨⟨Z441,(R (R Z4167 u62 62) u63 63),Z441,Z441⟩,(R u57 Z1242 57),(R Z2194 u171 171),(R u121 Z3144 121)⟩,⟨Z584,(R (R Z1468 u30 30) u157 157),Z2409,Z3908⟩,⟨Z864,Z1728,Z2639,Z3989⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,Z1022,(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨Z469,Z1282,(R u60 Z2233 60),Z3263⟩,⟨(R Z650 u69 69),(R u94 Z1537 94),Z2470,(R Z3936 u62 62)⟩,⟨Z889,Z1761,Z2657,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,Z1845,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨Z503,(R (R Z1366 u28 28) u155 155),(R u101 Z2307 101),Z3632⟩,⟨(R u71 Z748 71),Z1586,(R u121 Z2532 121),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4052,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,(R u101 Z1890 101),Z2772⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1198 56),Z2156,(R u121 Z3040 121)⟩,⟨Z546,Z1423,Z2367,Z3866⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),Z2590,Z3974⟩⟩,⟨⟨⟨Z157,(R Z4071 u32 32),Z157,Z157⟩,Z1003,(R u101 Z1936 101),Z2850⟩,⟨Z447,(R u57 Z1250 57),Z2217,(R u94 Z3203 94)⟩,⟨Z594,(R (R Z1472 u30 30) u157 157),Z2415,Z3916⟩,⟨Z869,Z1735,Z2644,Z3993⟩⟩,⟨⟨⟨Z188,Z4092,Z188,Z188⟩,Z1054,(R u56 Z2030 56),(R u121 Z2931 121)⟩,⟨Z477,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3322⟩,⟨(R u94 Z690 94),(R u94 Z1541 94),Z2483,Z3940⟩,⟨Z897,Z1787,(R u60 Z2661 60),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1857,(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4128 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),Z2117,(R u121 Z2982 121)⟩,⟨Z522,Z1379,(R u101 Z2317 101),Z3645⟩,⟨Z758,Z1594,(R (R Z2563 u58 58) u178 178),Z3962⟩⟩,⟨⟨⟨Z87,Z4057,Z87,Z87⟩,Z969,(R u101 Z1896 101),Z2796⟩,⟨⟨(R u65 Z415 65),(R Z4148 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1213,Z2165,(R u57 Z3123 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1431,Z2371,Z3897⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),Z2594,Z3980⟩⟩,⟨⟨⟨Z161,(R (R Z4077 u32 32) u62 62),Z161,Z161⟩,Z1009,(R u101 Z1940 101),(R u56 Z2862 56)⟩,⟨Z453,(R u121 Z1268 121),Z2221,Z3253⟩,⟨Z598,(R u94 Z1528 94),Z2427,Z3922⟩,⟨Z877,Z1751,(R u56 Z2648 56),Z3999⟩⟩,⟨⟨⟨Z261,(R Z4101 u63 63),Z261,Z261⟩,(R Z1073 u69 69),Z2055,(R u121 Z2935 121)⟩,⟨Z481,(R u94 Z1319 94),Z2256,Z3352⟩,⟨(R u7 Z713 7),(R u94 Z1546 94),(R Z2487 u128 128),Z3944⟩,⟨Z904,Z1813,(R u60 (R u56 Z2665 56) 60),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,Z1866,Z2748⟩,⟨⟨(R u7 Z343 7),Z4132,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R (R Z2143 u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z529,Z1388,Z2329,Z3670⟩,⟨Z788,Z1600,Z2577,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4063 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z4156 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1225,Z2169,(R u121 Z3137 121)⟩,⟨Z576,(R Z1442 u124 124),Z2380,Z3903⟩,⟨(R u65 Z840 65),Z1712,(R Z2619 u179 179),(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,Z1018,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨Z458,(R u121 Z1276 121),(R u60 Z2226 60),(R Z3259 u128 128)⟩,⟨(R Z621 u5 5),(R u94 Z1533 94),Z2462,Z3927⟩,⟨Z881,Z1755,(R u60 (R u56 Z2652 56) 60),Z4004⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4106,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1102 u30 30) u150 150),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨Z486,(R u94 Z1331 94),Z2264,Z3427⟩,⟨(R u7 Z725 7),Z1553,(R u57 Z2497 57),Z3948⟩,⟨Z909,Z1819,Z2677,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,(R Z1842 u164 164),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z496,(R (R Z1363 u28 28) u155 155),(R u37 Z2278 37),Z3506⟩,⟨(R u71 Z742 71),Z1583,(R u121 Z2523 121),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4048 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,(R u37 Z1873 37),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z367 71),(R Z4139 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1189 56),Z2150,(R u121 Z3037 121)⟩,⟨Z541,Z1393,Z2359,Z3823⟩,⟨Z797,(R u94 Z1644 94),Z2587,Z3971⟩⟩,⟨⟨⟨Z141,(R Z4068 u32 32),Z141,Z141⟩,Z999,(R u101 Z1932 101),(R Z2832 u63 63)⟩,⟨Z443,(R u57 Z1244 57),(R Z2195 u171 171),(R u121 Z3149 121)⟩,⟨Z585,(R (R Z1469 u30 30) u157 157),Z2411,(R Z3909 u32 32)⟩,⟨Z865,Z1729,Z2641,Z3990⟩⟩,⟨⟨⟨Z185,(R Z4089 u48 48),Z185,Z185⟩,Z1025,(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨Z470,Z1288,(R u60 Z2237 60),Z3317⟩,⟨(R Z651 u69 69),(R u94 Z1538 94),Z2472,(R Z3937 u63 63)⟩,⟨Z891,Z1763,(R u60 (R u56 Z2658 56) 60),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4033 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,Z1848,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z330 71),(R Z4118 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨Z509,(R Z1367 u155 155),(R u101 Z2310 101),Z3635⟩,⟨(R u71 Z749 71),Z1588,Z2537,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4054,(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,(R u101 Z1891 101),Z2784⟩,⟨⟨Z386,(R Z4145 u62 62),Z386,Z386⟩,(R u56 Z1201 56),Z2158,(R u121 Z3041 121)⟩,⟨Z548,Z1425,Z2368,Z3868⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),Z2591,Z3975⟩⟩,⟨⟨⟨Z158,(R (R Z4072 u32 32) u48 48),Z158,Z158⟩,Z1004,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨Z450,(R u57 Z1251 57),Z2218,(R u94 Z3204 94)⟩,⟨Z595,(R u94 Z1474 94),Z2418,Z3917⟩,⟨Z871,Z1737,Z2645,Z3994⟩⟩,⟨⟨⟨Z189,Z4094,Z189,Z189⟩,Z1056,(R Z2033 u48 48),(R u121 Z2932 121)⟩,⟨Z478,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2251,Z3323⟩,⟨(R u94 Z697 94),(R u94 Z1542 94),(R Z2484 u128 128),Z3941⟩,⟨Z899,Z1788,(R u60 Z2662 60),(R Z4015 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z935,Z1860,(R u101 Z2738 101)⟩,⟨⟨Z334,(R Z4129 u62 62),Z334,Z334⟩,(R u71 Z1167 71),(R (R Z2138 u58 58) u170 170),Z2999⟩,⟨Z523,Z1381,(R u101 Z2320 101),Z3651⟩,⟨Z759,Z1595,(R (R Z2565 u58 58) u178 178),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4058 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,(R u101 Z1898 101),Z2797⟩,⟨⟨(R u65 Z418 65),(R (R Z4151 u48 48) u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1219,Z2166,(R u57 Z3124 57)⟩,⟨(R (R Z572 u28 28) u140 140),Z1432,Z2372,Z3898⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),Z3981⟩⟩,⟨⟨⟨Z162,(R (R Z4078 u32 32) u63 63),Z162,Z162⟩,Z1012,(R u101 Z1941 101),(R (R u56 Z2882 56) u184 184)⟩,⟨Z454,(R u121 Z1270 121),Z2222,Z3256⟩,⟨Z599,(R u94 Z1529 94),Z2430,Z3924⟩,⟨Z878,Z1752,(R u60 Z2649 60),Z4000⟩⟩,⟨⟨⟨Z264,(R Z4102 u63 63),Z264,Z264⟩,Z1076,(R Z2058 u120 120),(R u121 Z2936 121)⟩,⟨Z482,(R u94 Z1320 94),Z2258,Z3382⟩,⟨(R u7 Z719 7),(R u94 Z1547 94),Z2488,(R Z3945 u32 32)⟩,⟨Z905,Z1814,(R u56 Z2666 56),(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z944,Z1867,Z2753⟩,⟨⟨(R Z360 u136 136),(R Z4133 u48 48),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1174 71),Z2144,(R u57 Z3013 57)⟩,⟨Z531,Z1389,Z2336,Z3690⟩,⟨Z790,(R u94 Z1633 94),Z2579,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4064 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z994 u28 28) u148 148),Z1905,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z4157 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1231 u120 120),Z2170,(R u121 Z3138 121)⟩,⟨Z577,(R Z1443 u124 124),Z2382,Z3904⟩,⟨(R u65 Z849 65),Z1723,Z2626,Z3986⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57)⟩,⟨Z459,(R u121 Z1277 121),Z2227,(R Z3260 u128 128)⟩,⟨(R Z646 u69 69),(R u94 Z1534 94),Z2463,Z3928⟩,⟨Z882,Z1756,(R u56 Z2653 56),Z4005⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4107 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u94 Z1117 94),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨Z487,Z1338,Z2267,Z3445⟩,⟨(R u71 Z733 71),Z1564,(R u57 Z2499 57),Z3949⟩,⟨Z910,Z1822,Z2683,Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482338 ok2482338)
