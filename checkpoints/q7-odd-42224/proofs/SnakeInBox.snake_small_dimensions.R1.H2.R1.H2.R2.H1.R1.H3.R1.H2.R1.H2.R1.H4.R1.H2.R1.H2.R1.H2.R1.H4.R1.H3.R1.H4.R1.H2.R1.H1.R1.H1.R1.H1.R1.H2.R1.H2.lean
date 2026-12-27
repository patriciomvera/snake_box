import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1723563 : Store4 := (node (node (node (node (node (lf 286725) (lf 3959840787) (lf 9224444023324234498218) (lf 94568469331996)) (node (lf 29138736029715) (lf 69823350956087) (lf 17114816699) (lf 138550679928886)) (node (lf 4228112407) (lf 15906611405) (lf 3375401) (lf 4228112407)) (node (lf 95668720124038) (lf 105180088500219139439820828) (lf 3482023) (lf 95668720124038))) (node (node (lf 13221601413) (lf 846776247694688404) (lf 1135037413930401964) (lf 12885426216)) (node (lf 117108257235077) (lf 140200551833759) (lf 70927023792191) (lf 123158187999296)) (node (lf 35736342732825) (lf 696403) (lf 3473717) (lf 35736342732825)) (node (lf 102816082649251) (lf 139103053652125) (lf 3408255) (lf 102816082649251))) (node (node (lf 84122371432581) (lf 11585104751532957909034) (lf 1007715) (lf 13087637548)) (node (lf 1253401) (lf 1613893) (lf 70927023841345) (lf 16913031292)) (node (lf 2617548835) (lf 120960574849172) (lf 3473729) (lf 2617548835)) (node (lf 8707709976289488437388) (lf 123709958095056) (lf 589831) (lf 8707709976289488437388))) (node (node (lf 927837191354318982) (lf 139100906021037) (lf 7986798647) (lf 123157382692916)) (node (lf 18143888187405) (lf 1794255) (lf 3227913) (lf 16913129596)) (node (lf 55528088969221) (lf 14832853147) (lf 3514795) (lf 55528088969221)) (node (lf 35737416622121) (lf 13134568224772871192612) (lf 98966247473176) (lf 35737416622121)))) (node (node (node (lf 1335429) (lf 12550856883) (lf 68726792478765) (lf 10469531676)) (node (lf 29138736029701) (lf 69823216705591) (lf 68727732019293) (lf 12482838586)) (node (lf 10805829783) (lf 647239) (lf 3522857) (lf 10805829783)) (node (lf 1333088032240467976) (lf 139103053766869) (lf 3252619) (lf 1333088032240467976))) (node (node (lf 188423) (lf 11437512780695877238806) (lf 13503584176538449985582) (lf 647208)) (node (lf 117110136283269) (lf 35738356162593) (lf 115457138711704186634616894) (lf 139650862661696)) (node (lf 53330676293657) (lf 14698586323) (lf 3408183) (lf 53330676293657)) (node (lf 1417261) (lf 6376087583) (lf 10201653272) (lf 1417261))) (node (node (lf 9887797121271134789636) (lf 7010609527555859234970) (lf 679987) (lf 11543543852)) (node (lf 32437673631771) (lf 55531042021381) (lf 3195139) (lf 14227767368)) (node (lf 11476983971) (lf 696393) (lf 3178821) (lf 11476983971)) (node (lf 4228243495) (lf 123709823778976) (lf 14227767303) (lf 4228243495))) (node (node (lf 82209907429036952849055752) (lf 139100905971885) (lf 8389615723) (lf 139650057355316)) (node (lf 103914654638229) (lf 1925339) (lf 3244303) (lf 14227914836)) (node (lf 99517413499043) (lf 1810525) (lf 3457381) (lf 99517413499043)) (node (lf 11215908654132681342992) (lf 13208400242012121219110) (lf 10201096216) (lf 11215908654132681342992)))) (node (node (node (lf 1335443) (lf 1482805) (lf 13429720636300764741676) (lf 10469802012)) (node (lf 83418980732527781374738436) (lf 106115691405471) (lf 1711436586065690716) (lf 12483067962)) (node (lf 12819095707) (lf 1827023) (lf 3391789) (lf 12819095707)) (node (lf 32438747504683) (lf 139103322218709) (lf 3375485) (lf 32438747504683))) (node (node (lf 1237127) (lf 1499317) (lf 16040960209) (lf 819240)) (node (lf 1677910035) (lf 1441222253865205792) (lf 140204578693311) (lf 1695939)) (node (lf 123705863954589) (lf 1744981) (lf 3359035) (lf 123705863954589)) (node (lf 130303739125925) (lf 1008928926708908190) (lf 11543830572) (lf 130303739125925))) (node (node (lf 112711552966797) (lf 9224218816401005428890) (lf 2056371) (lf 102266661453876)) (node (lf 102815008792731) (lf 6912811079) (lf 3293443) (lf 16912449608)) (node (lf 8338730055520019054755) (lf 598041) (lf 3244363) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 7181492323) (lf 1106020) (lf 11745452199))) (node (node (lf 11879587985) (lf 9298023808193998979228) (lf 8523833435) (lf 13087719478)) (node (lf 8117414157133615939724) (lf 5167947789) (lf 3457297) (lf 15033221216)) (node (lf 98967590576260) (lf 68725718605853) (lf 3424615) (lf 98967590576260)) (node (lf 11879686289) (lf 7449976939) (lf 13892780056) (lf 11879686289)))) (node (node (node (lf 1409359877) (lf 169328347742228) (lf 16980484301) (lf 11543085096)) (node (lf 117110136283283) (lf 140200551866551) (lf 139104999932092) (lf 13087801408)) (node (lf 1318945) (lf 123709085556881) (lf 3309873) (lf 1318945)) (node (lf 129204361732267) (lf 139103322218653) (lf 3473789) (lf 129204361732267))) (node (node (lf 22541666230281) (lf 1482905) (lf 130857723101360) (lf 98967589650476)) (node (lf 3691175955) (lf 811075) (lf 140204511576254) (lf 1597540)) (node (lf 123705863938193) (lf 120960574963908) (lf 3350935) (lf 123705863938193)) (node (lf 8707709976289488486564) (lf 53332690051105) (lf 12214919222) (lf 8707709976289488486564))) (node (node (lf 1433745) (lf 103916399665325) (lf 8523800679) (lf 12080185396)) (node (lf 837756402579759250) (lf 12175328519692063703106) (lf 3482023) (lf 819279)) (node (lf 29140078370853) (lf 6376104027) (lf 3490133) (lf 29140078370853)) (node (lf 16040452263) (lf 59930162520133) (lf 17046757502) (lf 16040452263))) (node (node (lf 1812127763) (lf 35738356244511) (lf 16980599003) (lf 116560447045686)) (node (lf 2214846487) (lf 15906513101) (lf 3490077) (lf 17046683748)) (node (lf 56628003282983) (lf 68725987057693) (lf 3162479) (lf 56628003282983)) (node (lf 3557187603) (lf 15906726115) (lf 10201382936) (lf 3557187603))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550840499) (lf 1941613) (lf 98966515908636)) (node (lf 29139004465171) (lf 69823350956079) (lf 16846250171) (lf 139650191573046)) (node (lf 6375596055) (lf 14832738445) (lf 3408169) (lf 6375596055)) (node (lf 26940786663461) (lf 123709890978005) (lf 3359091) (lf 26940786663461))) (node (node (lf 13221666949) (lf 11437260579116744491030) (lf 1957999) (lf 548904)) (node (lf 117110136316053) (lf 7084410014100092207262) (lf 69827243663455) (lf 12885721152)) (node (lf 35736342732817) (lf 5704933395) (lf 3506485) (lf 35736342732817)) (node (lf 1053937981860438178) (lf 9298167940976811278492) (lf 3441023) (lf 1053937981860438178))) (node (node (lf 83572078723204) (lf 11585104751532957909018) (lf 1007667) (lf 11543314476)) (node (lf 10805780629) (lf 55530505183301) (lf 70927023611969) (lf 17047249022)) (node (lf 2885984291) (lf 6376022039) (lf 3506497) (lf 2885984291)) (node (lf 3288719403) (lf 123709958095008) (lf 1105992) (lf 3288719403))) (node (node (lf 2214731785) (lf 139100906021021) (lf 974903) (lf 12080414772)) (node (lf 51129505521685) (lf 1925327) (lf 3244301) (lf 17047347326)) (node (lf 55528894341157) (lf 14967070931) (lf 3375461) (lf 55528894341157)) (node (lf 35737416605737) (lf 1603340847750348836) (lf 100065759117336) (lf 35737416605737)))) (node (node (node (lf 1597573) (lf 12550824099) (lf 68726792429645) (lf 10469572636)) (node (lf 46732801155093) (lf 96114251527134608856825886) (lf 14020102025499227553884) (lf 13893058618)) (node (lf 12819112095) (lf 778319) (lf 3195179) (lf 12819112095)) (node (lf 1333091880732508168) (lf 121510733455517) (lf 3449251) (lf 1333091880732508168))) (node (node (lf 319495) (lf 11437512784544503480342) (lf 17114718443) (lf 1695784)) (node (lf 6641530511650192507012) (lf 1441187619047604256) (lf 115457138711704186097745982) (lf 589891)) (node (lf 53330676293649) (lf 14295916691) (lf 3424567) (lf 53330676293649)) (node (lf 11068262641749675245580) (lf 8523603999) (lf 10469212167) (lf 11068262641749675245580))) (node (node (lf 95118293082253) (lf 9224227824150620029098) (lf 13651140118577370775602) (lf 11543560236)) (node (lf 50029725442067) (lf 97926090784102505085681668) (lf 3227907) (lf 15033172040)) (node (lf 15235080355) (lf 696345) (lf 3195205) (lf 15235080355)) (node (lf 7449468967) (lf 1859683) (lf 14228185172) (lf 7449468967))) (node (node (lf 9731940489) (lf 139100905971869) (lf 8389615707) (lf 102266795671606)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 3260687) (lf 138552693194836)) (node (lf 99517413499013) (lf 68725987057755) (lf 3539301) (lf 99517413499013)) (node (lf 106114751783085) (lf 13208400238163494748198) (lf 13087473688) (lf 106114751783085)))) (node (node (node (lf 1597587) (lf 169328347856932) (lf 16980484331) (lf 10469818396)) (node (lf 86321931657363) (lf 140200686117051) (lf 1711438235534458972) (lf 12483084346)) (node (lf 14966579355) (lf 1958095) (lf 3440941) (lf 14966579355)) (node (lf 10994736874783114616866) (lf 123709890928797) (lf 3391869) (lf 10994736874783114616866))) (node (node (lf 1368199) (lf 1581239) (lf 1958097) (lf 835624)) (node (lf 30238650343447) (lf 12953559201) (lf 140203773386943) (lf 14228676692)) (node (lf 123705863954585) (lf 46734814781461) (lf 3391803) (lf 123705863954585)) (node (lf 130304812884139) (lf 1144036915530023070) (lf 12080021511) (lf 130304812884139))) (node (node (lf 918828891648401540) (lf 9224227823600260169882) (lf 1859795) (lf 105565196386356)) (node (lf 102814874558611) (lf 40136939708425) (lf 3326211) (lf 17046683720)) (node (lf 1351717) (lf 6510256201) (lf 3260747) (lf 1351717)) (node (lf 12819226795) (lf 6913024035) (lf 835591) (lf 12819226795))) (node (node (lf 14027071633) (lf 1564735) (lf 8523833403) (lf 12214403126)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 3178773) (lf 139653010145376)) (node (lf 30239321546787) (lf 68725987057749) (lf 3457383) (lf 30239321546787)) (node (lf 3691421747) (lf 7315742763) (lf 116558433779736) (lf 3691421747)))) (node (node (node (lf 1409392645) (lf 12685058227) (lf 16980484269) (lf 12080021544)) (node (lf 86321931657349) (lf 140200551866543) (lf 1139548160517701820) (lf 12885491776)) (node (lf 35736342749213) (lf 14027432081) (lf 3375413) (lf 35736342749213)) (node (lf 102815948431523) (lf 139103053717709) (lf 3539325) (lf 102815948431523))) (node (node (lf 40134926016521) (lf 1581209) (lf 1007735) (lf 100067101294636)) (node (lf 3691241495) (lf 1614019) (lf 140203706269886) (lf 835651)) (node (lf 123705863905425) (lf 120960574963860) (lf 3375425) (lf 123705863905425)) (node (lf 8707655931444491223180) (lf 106390194929471084095471648) (lf 12483354682) (lf 8707655931444491223180))) (node (node (lf 1695889) (lf 103916399665309) (lf 1040503) (lf 12080242740)) (node (lf 981871590655615122) (lf 1695949) (lf 3514795) (lf 1695844)) (node (lf 55528357437477) (lf 6241869907) (lf 3277149) (lf 55528357437477)) (node (lf 16040583343) (lf 1603340847750594628) (lf 85772107743256) (lf 16040583343))) (node (node (lf 10403111059) (lf 69823350956091) (lf 16980598971) (lf 123157516910646)) (node (lf 4228128799) (lf 14832738501) (lf 3440927) (lf 16912449638)) (node (lf 56628540153895) (lf 68725718556749) (lf 3285391) (lf 56628540153895)) (node (lf 3959873587) (lf 15906726059) (lf 138548666662936) (lf 3959873587))))) (node (node (node (node (lf 1106053) (lf 12148170915) (lf 68726792478821) (lf 100066027552796)) (node (lf 46732801122323) (lf 69823350956063) (lf 16846119099) (lf 105565599039546)) (node (lf 86441664369572614550798358) (lf 8707854109071898083468) (lf 3424553) (lf 86441664369572614550798358)) (node (lf 10920688686960707141640) (lf 139103322218715) (lf 3391859) (lf 10920688686960707141640))) (node (node (lf 13221798021) (lf 11437512784544503578662) (lf 69826438324327) (lf 1597480)) (node (lf 117108525670533) (lf 9371810785588483047582) (lf 115457138711704186634747998) (lf 12885737536)) (node (lf 53330676293661) (lf 745555) (lf 3522869) (lf 53330676293661)) (node (lf 1053944579064430763) (lf 8523620447) (lf 3539327) (lf 1053944579064430763))) (node (node (lf 24740957921293) (lf 105015911211163) (lf 811091) (lf 13892943916)) (node (lf 720660063086346376) (lf 55531042054213) (lf 70926889394241) (lf 647240)) (node (lf 11476967587) (lf 6375923735) (lf 3522881) (lf 11476967587)) (node (lf 4228259887) (lf 1013431976714698912) (lf 1695751) (lf 4228259887))) (node (node (lf 3288473609) (lf 139101174472885) (lf 2056315) (lf 12080431156)) (node (lf 10478164982626875818004) (lf 1794243) (lf 3162383) (lf 123159530176596)) (node (lf 55528894275589) (lf 14967070875) (lf 3391845) (lf 55528894275589)) (node (lf 26941055115281) (lf 61029808365607) (lf 102264782405656) (lf 26941055115281)))) (node (node (node (lf 1204359) (lf 12550824083) (lf 68726792429613) (lf 10469629980)) (node (lf 29139004465157) (lf 106115691405495) (lf 1711438235534573676) (lf 116560715481146)) (node (lf 14966595743) (lf 909391) (lf 3244331) (lf 14966595743)) (node (lf 1333091880732491784) (lf 139103053766813) (lf 3187075) (lf 1333091880732491784))) (node (node (lf 581639) (lf 12819292311) (lf 17114718383) (lf 14227767336)) (node (lf 1237015) (lf 1441222253865320496) (lf 115457138711701987074490430) (lf 1597512)) (node (lf 87046200935750735069642768) (lf 14698569875) (lf 3473719) (lf 87046200935750735069642768)) (node (lf 11068532859376786292772) (lf 140202833862875) (lf 327687) (lf 11068532859376786292772))) (node (node (lf 112711552868493) (lf 9224227824150620029082) (lf 2056419) (lf 139649520484396)) (node (lf 32437673615379) (lf 117111747289221) (lf 3252619) (lf 819272)) (node (lf 12013887651) (lf 794697) (lf 3227973) (lf 12013887651)) (node (lf 12819243183) (lf 6913040483) (lf 15033491552) (lf 12819243183))) (node (node (lf 10805715085) (lf 139100905906333) (lf 8389615675) (lf 105565330604086)) (node (lf 8117288054694580748428) (lf 1679437) (lf 3293455) (lf 139652204838996)) (node (lf 98967590576290) (lf 53332555816989) (lf 3359079) (lf 98967590576290)) (node (lf 11879702701) (lf 13208400242012120989734) (lf 10201137176) (lf 11879702701)))) (node (node (node (lf 1597603) (lf 169328347856916) (lf 15906726061) (lf 138548935098396)) (node (lf 117108257235091) (lf 105015911309487) (lf 139105000063196) (lf 138550948364346)) (node (lf 14966579351) (lf 53331750395921) (lf 3457325) (lf 14966579351)) (node (lf 10994736881380318601250) (lf 139103322218701) (lf 3416479) (lf 10994736881380318601250))) (node (node (lf 22541666164741) (lf 1499289) (lf 1958065) (lf 16912449576)) (node (lf 2080579607) (lf 565315) (lf 140204511707358) (lf 15033983072)) (node (lf 88521223381137) (lf 6241820741) (lf 3522875) (lf 88521223381137)) (node (lf 130303739076749) (lf 1843297) (lf 12080701492) (lf 130303739076749))) (node (node (lf 9961593105864873607174) (lf 106115557187757) (lf 1728691) (lf 12080144436)) (node (lf 120409073885339) (lf 4899512329) (lf 3350935) (lf 14228774996)) (node (lf 29139809902627) (lf 5704851481) (lf 3293515) (lf 29139809902627)) (node (lf 16040452267) (lf 15772442787) (lf 1106022) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 35738356244535) (lf 17114833147) (lf 12214460470)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 3195163) (lf 835684)) (node (lf 56627600613411) (lf 68725987057741) (lf 3539303) (lf 56627600613411)) (node (lf 3959857203) (lf 7449960491) (lf 123155503644696) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 12685058197) (lf 15906480301) (lf 12214255656)) (node (lf 99516339658901) (lf 140200551866527) (lf 139104060407996) (lf 13893107776)) (node (lf 35736342749209) (lf 15101206673) (lf 3391797) (lf 35736342749209)) (node (lf 129204227498147) (lf 121510330736797) (lf 3359103) (lf 129204227498147))) (node (node (lf 40134926082057) (lf 105565331554456) (lf 974947) (lf 102266124582956)) (node (lf 711652314142883974) (lf 1728707) (lf 1148555359906676926) (lf 1597542)) (node (lf 7084274890716363292816) (lf 117112082825364) (lf 3408193) (lf 7084274890716363292816)) (node (lf 8707709976289488486540) (lf 123710025212113) (lf 12886007872) (lf 8707709976289488486540))) (node (node (lf 1695903) (lf 139100906021045) (lf 8523800631) (lf 13893009460)) (node (lf 1286173) (lf 1679555) (lf 3547567) (lf 835663)) (node (lf 29139809902597) (lf 14967087323) (lf 3318163) (lf 29139809902597)) (node (lf 1450033) (lf 1603340847750594596) (lf 10200875032) (lf 1450033))) (node (node (lf 7748434236364146507923) (lf 35738356211759) (lf 17114816747) (lf 12214632502)) (node (lf 6375612447) (lf 15906480325) (lf 3178785) (lf 17046683750)) (node (lf 56628540137507) (lf 68725718556701) (lf 3309935) (lf 56628540137507)) (node (lf 3691405347) (lf 16040943843) (lf 139648178307096) (lf 3691405347))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 59930565189677) (lf 102265050841116)) (node (lf 29139004497941) (lf 34638576148527) (lf 9372081034554964132026) (lf 13087752250)) (node (lf 10805829787) (lf 1695823) (lf 3457321) (lf 10805829787)) (node (lf 1333091880732508196) (lf 123709890977949) (lf 3539315) (lf 1333091880732508196))) (node (node (lf 73735) (lf 11437512784544503578646) (lf 13503516619794991923246) (lf 589864)) (node (lf 117110136348821) (lf 1581121) (lf 115457138711704186634747966) (lf 138551351017536)) (node (lf 35736342700049) (lf 679955) (lf 3359031) (lf 35736342700049)) (node (lf 1053944579064422562) (lf 8523604059) (lf 10200743943) (lf 1053944579064422562))) (node (node (lf 24740957888517) (lf 138001528610971) (lf 811059) (lf 116559775957036)) (node (lf 1269787) (lf 55530236715013) (lf 3162371) (lf 1695816)) (node (lf 15235063971) (lf 794709) (lf 3547567) (lf 15235063971)) (node (lf 7449468971) (lf 123709957996704) (lf 1695879) (lf 7449468971))) (node (node (lf 3288604689) (lf 103915996946589) (lf 8523849851) (lf 138550545711156)) (node (lf 121506840682651) (lf 1925315) (lf 3211535) (lf 14227898452)) (node (lf 88255274378863047984037892) (lf 9224371956933029675162) (lf 3424613) (lf 88255274378863047984037892)) (node (lf 35737416572945) (lf 13208400242012121219142) (lf 105563317338136) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 59930162339885) (lf 116558702215196)) (node (lf 46732801187861) (lf 106115691405487) (lf 1711438235534573660) (lf 123157785346106)) (node (lf 10671579287) (lf 1712335) (lf 3309867) (lf 10671579287)) (node (lf 1400875) (lf 123709890928845) (lf 3219847) (lf 1400875))) (node (node (lf 1122439) (lf 855784546461073558) (lf 1958125) (lf 15033172008)) (node (lf 30238247673875) (lf 1441222253865320480) (lf 140204578824383) (lf 1695811)) (node (lf 88521357631641) (lf 981901281160872082) (lf 3522871) (lf 88521357631641)) (node (lf 11068532859376786243596) (lf 140202833862815) (lf 1105960) (lf 11068532859376786243596))) (node (node (lf 95118293049477) (lf 9224227824150619963546) (lf 2056403) (lf 100067638165556)) (node (lf 10404368998033204142098) (lf 112163408068740) (lf 3285391) (lf 835656)) (node (lf 15235113123) (lf 794649) (lf 3195211) (lf 15235113123)) (node (lf 16040468655) (lf 7181475939) (lf 819207) (lf 16040468655))) (node (node (lf 11879456905) (lf 7084401006900703232156) (lf 8523833451) (lf 12214362166)) (node (lf 8117414157133615939732) (lf 7315497029) (lf 3326223) (lf 15033204832)) (node (lf 98967120789636) (lf 68725718605909) (lf 3408231) (lf 98967120789636)) (node (lf 106114751766673) (lf 1925227) (lf 10201194520) (lf 106114751766673)))) (node (node (node (lf 873787397950718084) (lf 1387137825643986964) (lf 139104127639725) (lf 139648446742556)) (node (lf 117108525670547) (lf 105015911309471) (lf 139105000063164) (lf 139650460008506)) (node (lf 14966841503) (lf 15101206733) (lf 3522861) (lf 14966841503)) (node (lf 102816082665643) (lf 123709890863261) (lf 3441021) (lf 102816082665643))) (node (node (lf 40134925950981) (lf 1581237) (lf 1941713) (lf 17046683688)) (node (lf 3691192343) (lf 680003) (lf 140204511707326) (lf 819267)) (node (lf 123705863938201) (lf 12544200348022960848916) (lf 3277119) (lf 123705863938201)) (node (lf 6936768500368374268044) (lf 53332690051153) (lf 12214255623) (lf 6936768500368374268044))) (node (node (lf 1302673) (lf 139101174472891) (lf 137454121795762) (lf 13087703092)) (node (lf 120409073868947) (lf 876635) (lf 3449251) (lf 15034081376)) (node (lf 55528088969251) (lf 6510157849) (lf 3342667) (lf 55528088969251)) (node (lf 12819226791) (lf 128658095751330) (lf 16912539772) (lf 12819226791))) (node (node (lf 1543675923) (lf 35738356244527) (lf 16980599019) (lf 13893025846)) (node (lf 2214846491) (lf 14832771277) (lf 3326235) (lf 16912449636)) (node (lf 30239724216359) (lf 53332555702301) (lf 3309933) (lf 30239724216359)) (node (lf 3557187619) (lf 16040960235) (lf 10201366552) (lf 3557187619)))) (node (node (node (lf 13221568645) (lf 12148056213) (lf 139104127393965) (lf 12482723880)) (node (lf 117108525703317) (lf 140200551833775) (lf 2089087) (lf 116561118134336)) (node (lf 53330676293663) (lf 1728595) (lf 3424565) (lf 53330676293663)) (node (lf 129205167038635) (lf 139103053717661) (lf 3383707) (lf 129205167038635))) (node (node (lf 79791760533807327459983364) (lf 1531963) (lf 974899) (lf 105564659515436)) (node (lf 819742003734659206) (lf 1859779) (lf 70927023841377) (lf 16912449603)) (node (lf 8265006124671624741008) (lf 990909030104334484) (lf 3440961) (lf 8265006124671624741008)) (node (lf 8707709974640019669132) (lf 123710025212065) (lf 1597575) (lf 8707709974640019669132))) (node (node (lf 1695919) (lf 103916399599773) (lf 974951) (lf 116560312827956)) (node (lf 18143888236565) (lf 1925325) (lf 3383707) (lf 1695846)) (node (lf 55528894308389) (lf 16846135515) (lf 3490145) (lf 55528894308389)) (node (lf 35737416622125) (lf 1603336999258325028) (lf 94568200896536) (lf 35737416622125))) (node (node (lf 1220629) (lf 35738356211743) (lf 17114816731) (lf 12214648886)) (node (lf 2080595991) (lf 13758931085) (lf 3178789) (lf 139654889193596)) (node (lf 56628540203047) (lf 68725718491165) (lf 3342703) (lf 56628540203047)) (node (lf 3691405331) (lf 16040943787) (lf 10469310492) (lf 3691405331))))))
set_option maxRecDepth 524288 in
private def p1723563 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x151e35680168a731ac400b42e585ca005a15ec2bd002d0b7616e801685770aec00b42bf857e005a269c53909a513de29c84f685b3157416c40558aba0152001c55d000513e62c784f88993163c26445338b1e152a272c58d09c9145e2c685788a13151c28444fb8a8e145a274c59509d113c62ca853280d3160403444ed8b0215ca225c587089513a62c2844a85b3155416c410589f60412034c4f100d10156276805489cb139402a44d189d20152001c4d10005134e2698002815f00a4057454f8412153a1e9c2b907a51dae1c78798832f08240cb44bd840a1daa214c1fb0ef1109e186842887af0c3421342cb856a0b2a01fc027007d060614c84bc817b00c405e40bf806202fa019c03303010cbe15e832e859f0aec1674147857e051a1d9c2bf07ad0ec618883b280870c441d8402f805e010a1ffc1d507fd1f561e683e88a3f0df428f44bd890212f23e9c1f903ee057426547d1816e08a2264c4c900051f3e0ce81b88f9b108c1f4459f8e2a0f8a29ac5470a6914c62cf8530821701c408545838b3e160a0f6c1f103da01823e5c19b04951f26241824a8f8f0d7c1ae84b88f8b114c22784008f87082412f8483033e092a3e0c42b096d1efe2ee815f0bed0bde17b830108711ef61d583a70e8d13f602a84e50b1a13f228fc08f0a3d13ae188830f078d0a2e233848e849f0a2c27580548493093c22882488f77057c32447b983e61e4a3dbc35f06c209323dac04b01d51ece20e84388f63119c25447af88561eb620a8438842f15ec28382168667111419983de8957119c25547ab82c60564318429f853e0a84030451f842a12ae28f84ab091d0ffe1ff81a28b13119c25f84a8898f163426380028a9b16242a644e18b1213823d4c56d0a011e9e23687a586f2123a2abc55705b11e8e38087a18e3e0aba3cfc20304b208823cec3cd0af61e5c1ee479b83e608a23b6c39f06751d5e221844709221d4e2b483dc87a70f441e9870a816709d40fd82ab0e3e1c02057c0b3015e1332386c15f03e6085a1edc2c507b5141e3a985068e0302dc23182268d530b441f545698eae15a226fc4750d861b8c38086ed09be1bcc23b870d0eda11e422783390f320bd41e0810d0765139e273805489bf11d426f85278bfa0d5c36944df88ea1aa423d84750d2e1e6c33481f50c6e1be40af87130a3608d426f86830a4e09d43c986fc8f3711d437184770d861c04376870d089e028c19d46a984761aa23ccc44f07920bd419c44d989b2141a38dc34b0bf91c0623a87010da5162e38d818c8a0b162c282471b8e3614122a8c55105b11c0623a870104720d542fe47978aca140a1edc3cd07b51c0623a86c30dc61db420c847508ee11ec34b86c30dc619a437c81f50f32023c30b8701093a09b432681630426148426c85690da60b1432681630f2d1e6623a847b0d2e19a437c86d303ea085429084d90ad218dc162815f0f2f0f7c1e686fc8ab70c5c1e44553883e1272267c55b05b2133c2a9428782ee0a1c11244d78a3e148426b84d90b2e15a4248844107b91e560fa87368f2711840bd82248f2300a401582288f1f0f74220848c8af705ec0c3456182f6062229bc4c50252158424644f387220d020b8c08b043105b60b6800902e113ae275857b0a6d02460018091098e1634279478d84ca12623c5c3ad09691e2614082ac8f0f0ca419c459d8b3a167c28d47858e3a16423c1c31d078d1e061e683dc895b119c24644ab8b16165a21dc4ad087612aa3bfc43f088612a23bec44108860f7c3bdc71704251de622e8289044d1dde221848e8a9f065c030829581a20a5c1264197832e0a5227cc54f05b10a5614a824a89b7136c27c477585360a74030477383360942148c47b09021bfa147c28f05211dc61d284a88357098c24c4195835606bc1f981948edf11d424c476d88ee11e4175476b84d21da60b482208ecf0ac43b2c6b304311d8e1e083c9021a04f23b0c2fd05f612523afc47509291d7624082528eb7119c206848c8eb311b424747578b0216623aac71707bd0a4614880608217073408580608ea7136429045158b0214522b2c5950ac91d4620d849689eb163c27a45118b2a1442359c51d0a79142e2c7850a8d0f1acc00b45138a26159e2c585668b771a1c2dd80168e9f09d4390474d8e3a14023a5c11301b51d260f186428e8f015416c84e70b1e153a3a2c39306751d0e23d8741873e126239fc475092d15c61c8833a8ac31c9c158455f8ac2157a292c5250b3914be2c5857089bb1374297473d8b3e167239dc5a30a57162c29547398652115a292c59f0a7510c626e8524878b10c41e24095812a0cac19d45838b06112a277c0a70441135602a84d509dd1cde0ac82128e6b058c109473383ea1cc60af82128e5f04a4157472d8e0e165a2acc4db0ab11cae0fa82148e5307040de8145034d1c9e29e85938b2a164a392c31d07891c8e2b1856d8b3e15b2390c46103c605ec15582250e3f14ec38ec59f0a4d051e0a383d68e37162c29f44cd80060154264858f09cd132e00184cd09951c661ee87178a421c562c085688e2707d4109471183e6084a387c1f30429151626e85448e1b0e241cd82ea8e17000c16c84cb0b121542384c39109291c1e26b851e8e0b11b4246451d8b2a1472122c25f048a06f2381c13902620182173c2e7002d1c061c683a105d5) (q (ReplayFast.packedGroup 6 0x57c303851b0a4215b426c8715105e20cc24484d707b21a4c418c46102f6158416983ea891320cc16087dd0cd603a434a836906720c7c231883107ba12242c1482f906a1a32414c1e702560ac23eec2350bca1f4e1a886888fa301fc1b4833a8f9b0864109879981120a5a3bec3cd10391dae0af83e30efa1662398c283050a1d1a34bc2190fa60852347c73d0b11069e0e081b707f6069a342c2c7052d15c61c4833a8567057c3c040e981d21a3c2b8869305661a1411c82350c3e1944335846102f61a441e688390c0e09cc140851b0d2e137c2b687cd096d1b0e16883e68c7b049404782b10d660852303c1f30e61167e361863c8ae30d3c2f242b384761794074868f06ae1a22074c2b30d1a03a411d87dc89e705ec3e842f988321272159c0e90d160e44279847908ee0be42dd882f05661daa279c0e90722125424c82b30f3111160f187b281d320f420d80e90d1a1a4441e84030d0a18f4222856b086213cc32882310c3e19ac0ad81e30f3a1a4a279c163042605c441d4445888a18f41f1815b0c3d03a61c8883d05f2126434884030d16187c07485e5047208d4328866b02be07cc10985210e2a0f8c16084f30672027c194826f083e105c2dd40e9872220f417c84990d1603a410e857109e60ca417e882885f31a2c227847908ee0ce417e85ba81d3187c348865102be0e4441e84030d1603a420f841704da16ec3038329010e0ce410c82c10b3e1482074c391107a09bc17c8799107a1a2c0748571065220a217cc39105fa0be427980e9079120f6345882f107a1a341c88495089e11e423b8687067216ec10e82cd05fe0bd43b580c301d21d8c055826f00b201c400881a702de06ea41ec691107a194411c87dc907b1a4c30f83cd02be1a2416283df0ad610c41aa8213107717940f982350cd5043608683b0907308e430f865102be05ec0f982250bd6084a41bc5830a3520d6162883387be20c61e68692888b0b143444337866e11141ef482f8d16125c24e847908ee0e542dd482d8a7e0aaa415c391093120a620985ba8b17162c15848278cd611b4340482584fe208e08f82ae83b3075c0ec84b6834707440d147cb84161f2a0d1c14903451cbe261872e904307cc1408226903f05ec3c983ed0e1713b4296455b80460b3a264c38f0ab5101e2e582fb0d0d0c8e203832287530c94193870a816b15441d484d0816302d405884cc83ff07f40ff84c88f67056c3ce431b83e20c6c3d9481d8fe610342ccc7150b3212323f9c40d0fe513de12180790482090c1f980cf09ee155a3f8c28903f61fc439d870086470f3c3f9420184020c8c274428783f60a1a40dc42b08fa12d22bbc1e105060ab228cc50b09cd10460fd879283d314640f442d988220b642bb44cf83ce049c1584381899e0e0240cc0ff04851e463c885b6806b00d40b0818c8b1f1b8400a800b0026163a40bc4790b2b1b542ca474f88f211dc2f8800b0e9d1f8636d8419002a002c3f04815883e105c3ef481384e612da408c2970aa1203e0fb81f902ba132c3fb474f8be211dc23c874e901b0494157480b84f61de215fc2bd057e115a404c1e104ee0ab207dc0fb01fa12a215cc2b70572160a402c62b1009201e04580b70c492016005801500261552401c53d055916560058594900309cc21184b68fff08cc33945858d3a16123fec72b04f61ff23ddc1590f75141e283818c8ffb1acc15747fb89da14823fcc1590ecd1fde141828509a1152e20d854a8feb11cc13d87e68fbf19743ef47f382b60f722c3c677002a002c00985868fe311cc3f347ef8466179a3f6c3cd0bda1fae16283de8fd308c42f047e788b61dc23f2c4610fc705ec1e683ea8b77002c2dd41e583ca01140d7454b8c8a1064005854a8fc3004c2b947df802a004c00585808b0b0054009800b0b091f761a585e48d871a2c36147db8ef214f428e87368fb3022c10a43d780aa15f41eb47d788c21ede0bd87a3879a1aa2361c7a30d85143e20d849c8007000c28781928f47126424e847708f2107c0054799886e0f222a5c013002a152a3bcc1e305591d760fd82750f451d3e00a80130b191b0e24c849d08ee11e420f85bb802a004c2dd4595802a1652360c43709291af61aa86728d730d5431346b582b60632358c45d04491ab6314862309991a66087807b017d1a1e227833a8ce30c741e4465783361f2400a4641841a1edc1ce80d30026120c126462583e6171c10a85eb8a3a14a22ecc20905321d722ebc20d04160b9214bc1f703f2132a12ac0d1052e09220f7c481049507ae12a81eb03de0a3c03080d10491035e1b0848501ae173610582508b97113c19e433f88aa0cfa2e3c1f3044d16fe0f9822481af121417280d7041a094206bc0d705c91656009859489ff0aec19f4167898e132c27f85510816059a2dec1bd036e105400a800b02dd153e12f854e8b6307ec3a740178b9a005a2c7c5d70b1d16362d4858c8b0f16e42c345858b7a16122c0c5b50b0116562e586868af317542bc45738ba215ca2aec5d90ab915562d785548a9716c42a545478b86151a175c5c705d514e62e3853885d716fc1754015802a0baa005c00b05d5004e00982ea802f1ad400b458f8d82005a2c6c5eb002d161e33880168b0b1a6400b45818cae005a2bcc6bd002d15ce35c80168abb1b0c00b45558c4a005a2a5c641002d) (ReplayFast.packedGroup 6 0x88404c80a90a7112b624684ad08ca06d22e6c403030219dc23086db079a18ac0bd86c704aa158c2b686a884ab0acc152418186220c4c0c086e304aa1666119869c84ab119c36d84c10c5608c432e85990565091e370818f0d16091c34e86df04aa0a9611b865c84ab1b6c2018254848f1b6c345846d08061b7c123865d04ab085c3154247846218ac33b827503f61e4c12084f10a5108b632e821783ea07ae0af877b056506f61cc8498836b0c4c18884b50dc503c615687270eb5002612f800f033606d400480f104aa085a078c00904be003c0cd81b501e207ac0de40f1801e091c12f81b5033608b400480f1054a042c0ee82730c4218740f881ed083a1dd406881bf0c6e03ac0b484c100fe186c15686b30e1d0a960cd81bc848f002412f800f033606d412480d1042f07b40de40f18336097c007821701e2173412442178012097c0cd81b5037b10740de40f18012097c0cd81b501e210740df40f1801e042c0ee8273001208b412f81b502a605a444284650902091c07880eb06d20e5c03f82a50d4e194c352866d03e6085a353c4c50de6199432786a70cd11bce10a88028d4f11642bd85010e7a1dc2152c6a10de6130415245cd81a207b2149c79d0bc5002612f800f00120a4c0cd81b5002a173406886a711011d363a6857a8d4f003c0048293082a005221fc4c1095908ae37a815f0cc9088e115843f0445195e29087070e2a165c3c742918b42129a116c1b50336003c004829304be08b40df81bd02a605a40ee81eb03da221412a847b05221a0433386350d4e107c37d443d888e10f4112441f850215ec3a687b8845b107c2c741b5801e0024149825f00a206d432b406f8222042c0e6806100de03141168698910b082c0cd825f0496094408881b5001e00241498884851f082c348819b001e0024149825f051e195c124805101a222160f685bc851f003c0da828f0216221408881ec910b066c00780090526097c07885cd073a0052152c6ef0c5e198433d887d0d410a3e0da820b0d22066c00780090526097c2de41b58336003c004829304be082c028804b002a0a3c3ba83d50b9a120c088854f054a05440ed81b50801107e20f8417002916f60de841d0b791a460b486909107198c36c86b70cfa1bd434486a2910307b40de487f8aee1e623b3c08702421d9a43ec2ad0d66181a43dc47510f3125c18084988ee70a2435842158a3a164c3bb8214852f0e241cd8586811b023414b429384be035424285d70ee507be14981ee85eb0bd41a0487788ce12fc3f3457d80aa15f243ac47d0f8121ce23387e68b9b120c2e64871873a0e2c2c346bd8bc61af433c486f890a035412647c987f61f2242bc47b092e11ec20c84130b0e0e3424c48318826125a397c6f9050219f2347c72f0d1e14ea3ccc46708d212b4247840b06d61d1a27ec51d0b260864109879910ad05560ae8155099504b627e812c905b1414416452f879a11740bd83eb0aea14bc26e85a303ff1dfc3c940af82f6118401e81ff015d20860af83cd03e611840bd82290a5214b42b284d909da158641883de83fb1174410418b879a11840bd870d0ff60faa057c17b08c200f426e85090f2608ac2b0818b03fa05840f381e1015d163e20e84150b1d21b606a80f290d7137c1c484948b77120423e847f0b7520be015882e816300a4058481f88c2207a05ac30b01691ef618587bc898f0ad426343a9856e0ea2356c5ad0d59195e10586568feb130c3fa45bb8d1616ea42ec6e300162172434c1490065219e26e844a90cb14240c34863833e0942430c01901211e863d085be8f0b11b413a8784892315a4248485f87060e3c00a4165858e05941ef457f89a615fc213485d8dc60054009855c90b701cc182485984be034c079485788d21222391c72307cd21562408299096d214e25b84b510a3045c02142fb867a0cec17d82ce909f0ff422b410f80f6043a426c1250bb5212e23d820304ba0932424c33b0672026415d4847885a12da266c313062212d20e1c1c306960aa61a786e4838717cc1a385f4828704ac15482410286070c266410f821e02f2422c3ad08fe12e23c2c1fb0f261e142474843800e00440b74841811e021c2f941d788ce1e920a8c1d303ae0542107c015041d02ae009800b015520fe31d81590c39083e009800b05d6083c15f47cf882a1f3a348c26709dd11a6234840509190dc61b88690898f131c2a482ca907b0cec19c807f05821d5410c483b8106085241cc213088e0f7a41ac3a10832126a3c4c4b5022e12da204c46908121232380c129098a0ac2312c4c10f110d660f9845d08ce02dc38086250a5214ac04385930b4612b424787b1094e0d6417983f1070120ce1b5837509f120be0bb817309991f4610a87d1091d1f4e160833881d31f4c07447dd814e1d120ffc27f04fa13742848189031605840ab81e7015e139c0ff82288d2b0f642cd848e8d1305ec14084c108ba119c0f985bf07b214a42cd85a50a3a123424784a70f62181c39b82f3084a0d6416c43d983e6151421884dd07b20ab2074c0e90d11187e04f834081d303a430f469188d6123a244c48f091a0bcc1b5855087b308940c182128773117423381f307b208940c182130a361c1c39e859707710f6623385290a56164c2d183b9891e0ee43d840e98bca08e432886910fba19ac0f980e90d2a))) (q (ReplayFast.packedGroup 6 0x1f6c30a80e90c021e5e23d86da87d31d8414084c307d20d1c37588730502130c2d283d90472197a3c7c2390ccd0dce14084c306e51dfe23980af0e7612a23bdc5290a3a181a3bac28107b216943d8454b84c611ec24c8879092e0e34209859487d30e942a5433382be07cc0bd87b9079a14a4296851d0aca13b438683e9066613a22a5c7610502130c2a580e903f611cc25485a509ba1e4c1ec8773847219922a5c76104c611ec2a582390ee320d424c8497071a104c3ef454b89860a0436b847b04c6126424b838d0826152a3b6c20d01a6218c0094761846a0d1c33c4143898611cc25481430b490b260bd87d482c3058416440178712005a3adc08f0e1d088e014802b04451d4e06880ee8d2b0084167437388ce0dcc34a47438502130c07487f507b216923a0c26310ad08961128227017220ba164c2c907bd1c6632482c50c8507fe38e873d03fd1c0e140827b0cd51c0617d8025067907e641984e6812307dc0fc80908de711b422046df813e1db2220c1f50dbd0956221844104a91b9637b86d90b9e1adc0ca86108dc7106c28645f184c218e2288c2af0a7614f439e851d0efe084a286c09f0be1065626181d70237166c022c5450862046a00dc50d0a3a14440f181590dae1cdc14187f703ee01140ca400182b2078c26186b10256139c28580010b3610243ad82d88003000421884fb003608620a1c4c302851ace3fa8650828709ec0a144d181a21aca08dc11b00bb01740fc883a823715dc08d82af09a20ac2370c3cd0fe517c61cf826d0d0e126a00dc01b03290b6626186a70aee119c145848d06ea0dac16c874702561ac227fc1e302b21cdc0c6821903ee07e40138860829308240a4414383ea1514218853502860aba0efc2af055a019c0ef812c894700740484425857a13fa097c12f0be10fa622084a307d10a461e8842509d20a4236fc8370e251b6e13087508b9b11ec2e646d783c60ab429d853d0e7a14743bf873683a3074443446d5855a0abc0f3812c8d6704bc075406380c604b20a4c1490d651b1e00680d30f6a01820a4c22f0292092a359c22f0496074401946b183c60ac2357c2ad055e078c09286008d53026c2c045198a32064a03bc077012113460f387f68237046c09184d080bb055402e46a7850a208a02ec05d0425050e389872b055a05740a14525901a14943fa469d82b2207420684470a711a2e0f187f8828702140a144f7903213da33bc38b073a1f7a32ec45b0da5191604c80a9057d19061cd861f8016005430f462b88fa11fc00a41358136010409a80c4883f1d4c2464311883e0c4230fc0130b1917c609a80608ae7002c00980150ae5173613084968b8b11d425b45bd873e187a20fc41f046a117c2fc4143823e050a2ddc5fd08ba178a2ccc40d09ad005e1cd80168b1f0a64104822e821303bc079810900da04fa2b3c2630499156e1c4885c85eb0bd41e440178026002c00a80168a9f004c00a800b0af1091e1ce82468a73195c10944eb890213aa289c0150a8d13ae104845689c310b403044cd89be1d02256c6e50732183a255c475096911161c881b288430da41a0441f86a2117c367431386a21b3a188c46308be19fa187c7ab0f76186202dc4c50f49002602d8008860f016c2de406f80b601ba171c05b10bd0a3e02d828e8157016c055420f80b6083a005c05b0015004e02d801285c3016c320401580b60052085c05b02150a7e02d829e85b7016c3ba41ed80b607b2152c05b0a9d018602d8060852f016c381428d88b6117c37e42558e32084a123c0a5045b0b341a041b584c61d0a011c33900460cea0d9c33906761d842ad408d8956084a03dc79707bd017e13d82ae80bb023410c405b861e0c4c02d86db00be1a7403d85f1047208d4315865d0cee057c36f843903ba017420f86e280bf08ec03d85f080bb017c02e8311062612ec2668481054506c613a880c807f00fc27084d0835b078c380418182f6088a057c1fb0ee5016e02d86da80f70d44363405b8c5602bc20182e305b6016c322842103021b8c0d682310dbe1974159856b0a8a10c43ca80e900f609cc146869d03c60ab415584c3023213ac36b407b841211ec170805f00ba092c129826301b601ec0088033045d06b633b86df0c8a06c40d6823703c61a720d8c65d03e607aa0d6c6770f66191202dc62b05c2106c2c786df0806016a0d2c15f0311016e36381b103661a7426081ad0cba069436a82d100b61b5c1d282310cee0a04297405b80ba016c187831104720f0427583930279069611c81a483670a940d6c1ad03630b6c37184cd0b761b7c11686e3099a120418883130976017c02e8231046e0a8a0d6c467056615ac2b384310b2e181c2468677098216620d2c3550be1063e0f982810d61060623a84cc8167048405940af85c2017c171818f015e106c2a587e1034a18ac23d840305c61b7c0da84590d8e060424c81ad05660f6c12a865d0daa1a741188445052d06b61e685630ad615b40d6869d046619dc0bd86a8835b13ec0ad81e30359060612b825d0d3a19741598513030102be17182db015e10820c0c1e302b206b2057c6e10db606cc0d8824703361b7c20181810cee173434e862b0a7212b436a86af0b8a0c1c36383db058a15ac3b580af0cba08e42f8453989821b8c24084cc895b18ac33b84ad0b3610c4303865d0406) (q (ReplayFast.packedGroup 6 0xf5a07dc0690bb5022e31c823f08f617340ae8879082e022a034c39900d1022e1c287de810b02141a486d0810b022c35c808b048a03ec30e80f90c52188c2d683b50c660c8404240fb846a1772045c245052213041aa86c50d56170436786cd02be0f340b8852101f61c54045833507bd0a46148824481df130418580ee85230d242f686c50d5608d433986890d9d0a3e2ee828586a2189a122c34b04890a0e1a8865884a305ac3cf424786a21b32122c22306921962111c239025b0d242f640fd81fa04b20ffc231046a17820fec5910b361cf42a281c30f6103be3ba867481a7002407a80ef009e034c2c041d781a6075c077408b8116119c24782150b3614f421884cf0fb2203c0b841df816e06020ebc387072e072e3b684830025070e2bb82af01fa1b520d5c2810a761c742b681ff03020d143f1419f872a12520c9c0930d51049e20587bc8213049c273407d81a6042442c807d00a2113c196876c81f3127c153833101f1060e0ba84d282cf17fc30c87510836127423c8477074220120aec49908f6167a0a1c1e30d69039e13580e70e9e0e8417c4141890a03542eb824c80d311ec0d5403180620522024c4670252130c3e6821909c61fdc04484cf03ce00e429d853d0a8214dc39e8593051612241ba840907e2012425283b700d103ee23384c10a361c1c39e853f0b2e129c1578577099e10fc145811d09ce0bcc1f8836f09f103e600081c281db0e841c6861e81cf20d424c8497071a104c30f401b8d8e03d4027858c8003000400d82390cd1006e11a80010d0618dc37e86d300361be2067c7550e21031e01d882e818b1d343c940ad88ce1304140871d0e7a03142e383430f610216260846703e6147c1408291018a146c29d85910e221c3c056843f05160074042836f06f6059c1e98141089613740c740c583e60a0438e873d0b06063c1f284a6815b0a0415781df01f203ec39d81fc81230ca42b8406f8e2616743fa4001800201bc11c866080df08d4000867b0d4218bc14086f10f7214a428e86070ddd01ae3bb87928003000431082350cda08e432986a30d361a9400dc7b70ff6181a000c23500021874140801b0c6a01ac0eb85fe80d708d4000861d0502006c31a84c302860cc406080dd10e6169421884dd0472014e2d686230c3607cc10981fd031e1c3c0a080b90945000600d84c3046a000402983e9050201ac29d873d10e61bec1d281fe80d70a04261880d06e5014e000801b098608d41f482810f1e014c29d873d10e5014e261801b000208d40a183e905021e3c23380dd0ef2014c0748809055a1a9c0f3823903f60a0426185b30cb61acc1d284e70b4a1dfc27a850b09ba14d40b984290482090c05c809080a7119c11c863910e616842c9828f04be16d404f801f06760cf41b4839d071619dc2458483033e100c3b682bb009e00940df401f851e097c04f8455089e0ca41958077057a091c027800b033e09440378245036e100c01284210915000600d82350002007c14082350036000400f80530a7a147430386e480a7130c406806b0c29007e2db866f0cea1a040ca86048003006c0a18331046a030406e805304e60a0413d828505061c0c3378681003e18ec000853d0a7e147428284fe803f16e404f825f051e01dc19d833d10e20b840cf82bb0492007c34c80e7018901de147825f08aa113c194832b057a092c123805f833e002a000c6750cde16dc261863b00021ac4383812b0b2e1e6420482d880a7050c06e801b066208d4060805303e6017c29d853d0e3a147411181fd031e05cc05681f304261c3c0ae8076815b1afc23382b880bf01ac02f4091819e0b5c0c9406b89860ab41dc82ae80bf0d343684053898616dc33786750d0221cc2d285a10a8a164c15686a70aee079c3cc867c800319d433785b70c7620fc39b80010122086200dc2350036050c0c183a50c3a0a042d686230c52130c02985ff024a20343d0853b0a7a150c38e873d0a3a157c0fe87e7087602e405d846f08e2072c388870f0282007426586ad0aa20ddc18a83ba80a718740f982810986027c2de839f036a03a423987f50b4a151426e853500be07f41218119015a031c06280ef01da007c035826d05fe014a00dc143046a006c30480e90e06143429283728a1b03a426186df065208e435985a50a8a202c31c88150a19182626182390c9e0e94140860d0c1214ec0ff86648c1b08e423d82630ee1006e0a1801b0e8606d43cb860c8223092c08882508c1b07cc26182810fb61abc29d83a503fe192a00dc143046a183438187410c0a0e942618703024a18f429e851d08f609ec33a866f0b6e017400d86108c7b11ec35886118db618ea306c3a509861b5c31d879701d2149437186048c1320343014525898614920ebc1250986075a199c25d01d1050e0a1869f06a61a6a0c1c2390c35050e0a1862d06a6189a0a1c14303060cca0ebc2af0a7a164c0eb45ab8e3a1ee43744183874a0a042618183101a14ec0ff86e88307060c11c83530cb1060e1408125098607cc31e851103061e82199c143046a16dc33786750cf20ccc340819507d1044608880da86670ccc1f4c2390c9d0cce09284c3011e1ff434580e90f2e18ea0a1c76107d2183c0a183730c260a04199861082870fa43b0814306e708e430141438c1e182430685ab0502130c0f983730286) (ReplayFast.packedGroup 6 0x2be0f181e70a3101de01b80c6808f057c188849f054e000419886fb0dba1aec33f847b052a0a040f986070e12184c28d85210806106c38e85150c9606f40f281e3017606bc023822480a7007c016801b00ba019c188849f054e00041e6823500a618d430e839100ee02bc38484990832106c209880504de027c04840af872211dc23c8687100a02b606184c881170b6418f883c80ef0e440e3847b061e1c2438884030832104c29088050e2a0ca43e983e080a70a9c1e68311093e00040af807702be0f340ae868100a60e44074883d08e60c7c16c407785021c0c029c68108f60e44384883d0832104c1948586803f00b400d801f0c620a9c11a8882803f00b400d805d00ce007c11a86330cfe174c36e807c803f00b400d805d00ce119c260831106620f3411a801f0c3a0a040f980ad0a3614ec2c8870f055e0a2c3e880e3063e219c029401f80360c4411a83cd08ce13040af80ef0efa007c34482b5019d007e0af801b00ba0c4424f82a7000208d431d808b107a0c7c17080e90ce60c7c2dc85b70cde0c44077815f08ce130424f82a700020ed403b80d1003e1812045c5b70cde0c44077846709820da41c9848f0236181203bc70304e616e42db866f062203bc0af831f00ee0344302401f83fa007a033c663093e0a9c188800100ce199c33282a7093e0c4400082350c36193c0bd808b0ca202bc29684ed0fae1962045c47b01161c240f184030f65019e332861b098208d4327828108ba16cc32d865503560ab40f38577076a03e43eb82d10ade14bc2c983a70756019c145846906fe1d1a02ec01b00ba0c4400182350cf21b9c31682810622000c30385ab0a3501f623384c105020c4430382d70a36166c2d2871d08d2040c0de405d805a0be432f401b805a17742f0801b0bf601742fa834d0bd9017618880030be60e442fc85f70f7e03c42f785e90b4e0f3441e844f092a100c15982170ad617942a2843109f606d413082190bb6177c02e81e303ca06bc3fb80e10555006e2f082a7047a006c188800300fa17ca00dc311000617cc0628467098217bc2f485a70bee1efc2f6869d0bf2177c1e6883d063e113c19582e10bca03442ed825f0012065c2c6811f000a0a5c00d403184be113c018807681a3119c2608311008a15ac2cd844b07ba05941b8846908162042062c467098217bc2f485a706d20e4c247811b0bb501f62fa85a70bd217bc0ca85db08ce0e942618311054e17dc3df869d00de177c2f2820900fa0314104825f0f8621bc30f407d8012047c12f841d073a014403e80f301ea163406882cd10b604fa08fc097014a1632062c2730b1214442d285a10256047c2a2859310fd00b617c82390be608e406285f5098600b42fd82310bc60a042ee849f0b7617dc17180e7101a176a10fc4190e9d031611c802d0bf6177411885e3072203c410e82690d0e177c2fb8281018a17e2078c499093a113c3a782fd067100b611882390bba00b42fb85f501e2178a0eec07d03870e741c581ca81e30a042f785e90b4e21dc26085a50b4215142c98829104a21fa016c2310472178c2ee849f0b7600b42fc85f70bda0a0407885df076a119c26085ef0bd2169c0d58577055e189408c81e704da0774194861f07de1f5c168856f0a5e164c18581c283bb0cec38083690f3e1e142f2402d8472177411885e3050217dc07885df0982127c2dd80a9005a087c10e81dd05c706ac2fc41dd89820a0415786250232077426487cf059e187c171878681e3078c078430b891e0dfc3de402d815202642c6402b805a00ac1f542f98006127c14640fd8016005415f4067855e0ab403380fc85eb12fc3cc42f3898a13f200dc00900350b8618886f2859311841644245848a0d62112c4630449006e12f801a85b30c4422042d786220f62069c25f01a502b622d80ac81e3130407841d784be075a15bc4c510190a560da854a8523130c353426d871e0bd2122c463100d08fe10482948403117c3d141cb84be072a0ffc47b0acd06f618885c683270c442df409d813a064a00bc391002d059e102869082c30bfc34a412384ba17c2031c1230561006e3a9801a804f009c031411d84d606f2045c5f1011504261fc83b281f305842f64085823a0422001c08500061ae2042c00301f202142ee82350c3a18c431983cd0c4e0b1411c861b019e1eac18781c701d207fc2ff826d02cd07fe2398003046a18740f9808f0e56146c1908582838f11ec13085cd02e2105c24c83851009000e1a58002831f08c433941778026002c2894171872a154a07dc2730e0611ec101884b0496126424b887906c20fec2c34003800603ec11a83490ce61b34367828102bb1dec3dc40fb800617b407c8085066217dc3df82c501f6148438a83df079a17e207dc2190e26210407d80e880070574042877302e2000c0b0c2390cb103160f1815b0f66031420181fb0666125a001c0030472198a0abc497093221e420983850ae5000e0bd8281058a0f3403d817708361734074847303f602bc294852d09e21594274820109da09041ed83df02c20adc3f182c9038e0fcc0ab802d000505de11c863882e308d41f4415d81f202142f0815d0bbe17b42fb82c503fe178c03d85f882bb09a420d8751093a0e543a7407b879a078c0ad807b0af5040e303851b0e3a063c0bb828110fa12a425381e70206)))) (q (q (ReplayFast.packedGroup 6 0xb3407a833f060a01cc089404f8d9e0d4c3744043876a010a025c64b030a00c6325825f0baa013c025805100620b6c0a0418584be027c2ea811b09a207b40e0841d082a153a07bc185075a03da0ecc34f0bf1074611c81cb862617e20e3c0d30ede125c1c281af8826153a022c04f008905e600086fc820b1214241854e819b033437040d185a20342066c40d092102d623e884f096d02c60788212810b0bac00a800b00260aec15e83388073103c0d782f107c500d60f181c706960604290871509b2146c2b6870702c607d418883cd03d60f7c015812b064600d40c382ef056a00e40bc8175098e0b2c2a485330a9a145c21383e70612139404280b1016a09e40668104838f00f403c41bb8a720954223841e832306ec3298239032106ee0dd8235032106ee310866d0d461a9434d81ab82be068e30383cd0a3614842b684d90e2a15820cfc2010f520622089c2db01de12e4089824c832f0c441e687230565065610287688323179c1a8869a804f009c11c85f2831f0e24320418b80fa176a0c2c47f0f1506060fa873482e3049415841618bb207442c7415780021c6c376415585a2062a08ec4090911025e04b811c829702643cf414584ea1042095c15f0319049e186857d084d047e008814f013a094a08ec25f041a077208dc38b10d9040e26282750f4e1c9c15b40ff8aa211ac24440fd82c61c4207dc1630f0103e6394804b00c103de21983c081df018416d8846818f031c15740d38832067a019c299006501a61cc875f00d2034c20980ef041e04c41d688450956076c15140f183e607d433540ef87321d7c03480d30826083c1d683c50955038e215881b10a212da070c413015503463c9870b0fc900ce25c85c5041200cc068810f022a09842ec80bd00220ffa019c2090065034e20c83a10ebd00ce25c8033045d034625b84990f8e21e424b83f701570bac068403383b200cc008814b0155034600980fc818f085429e40c58dc2056c432856a815b12e425b83af09c102ae22b8363065d02761b2874a811b05141ff408786a2151a037c2310d05015e004857880a7087c24e400d811e0862002c00d000a1632023c09d01a5005e4188017093100c63258009039615e2016c2e101d1000e001860304be18e2001c25b04b21802000c0570062000401680e908e6014c188800306a2189c32c86cd0d92057c03786cb0722011c367407982be141c399405380a60d4431380790d96130c3f8818e80f30e4403c80870e9101e611880790ce602cc305408784d2143a03cc11d089e1f72029c08700f2127c1468052810f127c32e80030d9101e61da849f051a000c31686e7007a023432380870242183c256811d04d601e2046c26902e21d4423b8816810f078c41686b480f311dc23c849d08321652016c02d010e01e423d80c1072201a4384844506560ca420c841305d602ac00580150849021e016847b04ba20ac03c40578062000413d80e908f6030424f82a7010e130c250800306a21b2436581b507221c240d9843706521d8c1e080570761021e23d808706a21b6c32140878502021c045c3510ce5021e0d480870622000c13980c106a2189c32c86c903c61eec04587670c15022e104847b073e098c0ff849b0496043c3e481a3045d021e140823104ba03ea03ec20304b613ba03cc351069e1b2a033c3510d95018e3e6815501021a5a018c03101c10126063833a808f0f340454045814a03d2018c0c500fa13041888001093e00c407780450d6e19f43978047048901161a88044808f0c440464045862203bc35585c100f219ca018c001048e01f423384c100020c440af8031015a1b1435585c10d960bcc1d281950a7a1a3c26785770522012439682f4806301f40af8467098200040238331093e0ed405685c30d8a1aac367869d079a019c321840b0062021c305806307260b8441e80e9089e0ca412f80d080631b3c033840508161304233869d0c86170435586c502be0004139827b01d20114305803101c501162608767008a079c2cd83710e61021e09080870eca0aba071c3930e8a20f40118097079a15e4004864a80fb01f4070c0ad0da101f603e80ad0d99037e011884881a308fc0cb82a507620a5c39240c78672008c04b82ba80fb01f4062c0ad0c4d01f603e80ad0d9d01f600084670982116403e80ad0d5617043398281016e0604294871d0a56164c29d85a3091a11a42678577024e1ec2056c351000101f603e8000811b0e94347407d84620a0a03cc68900f900b6188802c80cf10fc2b482b280c7112429c808d080a0d6c1c0405d8586102c3b5405380060aa2023c311000200b6001802786a21b22012c161059e0bf40dd401f83ce018a00dc025057500060238631008e1bd4016801b00ba019c0238311093e0a9c000801f0dee08d433e81f30e5e0e441da87b90a521474278805301d211cc1218241004e106c384847708f21a1c0568572804f1ee429684d90a5214740bd81f30db219243dd81e30e42064410c818501ee037c013405388f6055c384826108261eec3f0821900fe0242023c02d00360174033801f00a608d4319815f0622127c1538001008e03a4381847303ea1c4c28d871d0a621e4412182410df619fc1c88193037a01e407f817302be1c4c28d871d06220a1c36e852109b207d415c808b079e02bc0c680770d9d) (q (ReplayFast.packedGroup 6 0x12520b9c1450bd61c4a0b7c16f0dd6137c0b9416f8dda05bc346848102e7009c32f86790dda0284400815c82df11b4013865f079a057c10b87130816101416c851b0a4215b438a83cd004e197c2e486c902ca08040ba812a829b10ac40d80d5027102b6056800e828309d40a2871f0ef104fe0c387a9040104f613c8822827709a439f4139803e10e209bc27d023504d628e8794826709cc0ae413185a2065a07fc0c701c6161a04dc09b01fd00fe04d803e809f026c027412f81360bca095c09b0751047604d824e8237026c3a341138136155a06cc09b09a9015604d8054813f00042c2409b8136196c11c809e8147031c07b401188fe0ca4071810100ee0cec03983670022081405180a7043a041c06c813d001e06840f741118196031c07c4073820201cc07c410b876a04fa082c3b5074501961e3806482030f0c03240f98782019207bc3c900c903be09d806481d704c403240e582660192071c38300c9037e18e806481bb0efc03240d7877a019206ac3af00c9034e1d6806481970c5c03240c7871e019205fc39700c902be1c98064815b04e403240a58722019204dc09b0019028630387fb0591027e2f783510d89026e362809b06a217ba04dc62906120c4418682350cea05ec1f685750862181c36c409783220004293406790f2126420b855a80cb003431786ef0d96019c330815f00ca068c33d4065846a0192049c0a904a1024628185650dc1019e03382390be9023e13584cc80cb019c2fa403f82f607cc18882290f7204042bd81a5038a019401f40098022066c0048110800b0014097401b800a006a03cc00501f10126002804880ef001406f4069800a1912031c005057d018600282e480bf00141734057800a0af2025c00501ad010600282dc807300140854037800a0a7a018c00505b5007e00281ec801f0184002c5d1001a170c2d7800506a21f5c2d48575047210c430385b4800b007c007800506a2170a00fc2350b7100360e580370dea0744332800d0d26072c03186fb0c661ccc29087150a3614c438e846d03ea0c4436e86bb0ba608d433f86cf04ea06f40c98287048202e405d817300ee01e40f380af105e0f3c0b2400d82f2120400f86f10396003409b81d10cca018c37d85d50c661bd4115803100720da433882db015900e620680388063007c37881cb026e07442ea864b0062097c025800901d613440eb80f501aa07b42bc839700be0c1a006c1d100820a9c031800d04e2175400086fd053a0b6c00f86f1039604ec2ea81ed063a01a433887af09660eb417b854e8083072c00f86f10baa000437e8481015a211425b813b085619c42a7838f00ad00360e8866500c6010437480010dfa1bec309837d001a192c02682990cfe1d6c31986f504561662026c481096e12e402683ff04960924106809c809b0044105809d04990106006864b0396010402680010dfa025424084b709720274124824d029a0ffa026c041003e1bc41c78383020a153c00087c10df901060e8866500c61bec2ea80010dfa0a6416d867f03e601041b486330dea08ac2cc87368083007c37881cb027619c2006c00d0082072c00f86f10baa000437e82db02760c641e384b3063501060e881cb003e1bc42ea80010dfa12043e5841d062e02b40f8813b009a01d40e0804102dd020e050822c80d304ec3c1400d80021bf4006801f0de204142ea80690a9e10ac40d84b7075e0b6c0f6831d0f5901a61c180f6801b184c0e8866500c61bec374837d011e18cc115800d0a4614842ac871503a218cc11586f50d9e0b1419b406380ae007c378839100c611ec38481b30652034c0d7406380c606a415381cb003e1bc40e88001046a1bf426f81c700d209ba031c0010dfa11d400f86f10c96106c38480578dd20d24367404f84f209dc0fc87588097024c04d805680731d5c26b8736806f08ec352401f803e1a943678357047617e200fc6f50c661b3c0258613024a074433286dd0d76057c1ab85f9046a19fc38885210e0e136429f80370106007c32581e30256061c155827f00ed007e0e88665076a00041a386e90c66057c02586130d9e0d5c2fc82350cfe1c44383853f003e0adc02786fa803f0744332815f0e221c1c2cb853f0dba1aec2e9827f04fa09d434987970df61314234837100ba007c3a3403783a219941da8001068e1ba4319815f0096184c09286cf06ae17e411a867f0e221c1c2cb853f0dba1aec2e980370c96013c37d84c506f2031c234837100ba007c412827d0e8d00de0af87110e0e14fc29087150a2a136429184db024a078c01c83230256061c155803b006e072413f882f0e8e0db406580e4809f1bf423a841b0ebe21ac1cd80e28097013c1da80010dfa076404f804b0df611d4048839f092a10bc429404b898a012c349846d03a2199431986cf03ea037436e86bb046a19fc13a86f504560b5c399805d0cae166c28d87590e3a14c41b584f70379012e00086fd03a219942ea8481009e06d437d84c50c66018c11a809f0cfe07cc37a822b0426195c206864b0062012c004825f09a205bc42180ef017e04d2031c3b500021bf4027863303a219940da86fb098a0a9c36e86bb0ba617e404b864b035a14f428e85930e6e018c221811c812f12042ea81a90012097c04b80310af2029408d811301c7038c2a74113814a097c240839d083a) (ReplayFast.packedGroup 6 0x6c053823100b5045e11c801d0212006c0c48116827706540da8220822f045c23e862b0017004c005808a822f02ac1fb81a0821311fc39c4025826e11d409d876f10f60e240db80aa803b009400e813b0372042200ec231001a006c00e814302e202d6074823900b70a3c064805b016a131405940b5819206c4093405b8a7614f438e8593028a1a04413805a803b0094229844d003608840a382e9016a0ff400e84b4804b1134034821d029e05a405484530036066c25b84b5022e062c00f80250671066e21a842f0365049e1a785e28193182c1a885da8117021c2c6401b801a08e400d81370166066c11c82370036050c0b880e9032208c4045401b8336127c11c801b09be005c029834b004d006e11c801b016717ec1a886d08037066c0d480270022006c074820301261204004806900ae0bea008c0d30021006e00680af047208c40cd81a9004e006c045c0b30116178a059c46d051e07ec13a81450a5214b427884ed0482090c0e0849f06a2170430586cd019202cc16481e703c20fd409341c18bee03442f641b582d6015a0d4c34b044500fe0d484b7039e075401f41a983a6073401f419b847202bc00086d306a217f2057c2370321006e0a1819b015e029c0b3845506560d0400d8220833702bc053833a810b113c19c8077010a121c17e82ff02e2066c0da407f85fa0c0419c404b809601fa046c1a9011904e609c807e827704ec03f4045808a01fa0a6c14d00fd0126024807e8127024c03f4009801201fa026c1a90099052e0a5807e832b065403f41bf838601fa03cc07900fd06f63cb807e804b009403f416782ce01fa0ddc7cb00fd069e0d3807e803f007c03f41b9897a01fa0ccc19900fd06760ce807e836f105c03f419b833601fa0dac1bf00fd0146028807e82db06a40b641b3837201fa0cbc41500fd062620e807e830f106c03f417184b201fa0b4c16900fd05ae0b5807e82a7097c03f414384ce01fa098c1a904e1048e28d871d030900fe0db807e803305ec164815f0aea10c426e85090e1a006401f405580aa07a2076c3530bd900ce00687ef0fd217dc00084df0bfa17740768855084610ac019818f0bda125420181308067000426f80330bf903b62fb82110bba000426f85fd054e014c2f282170806125c24a812304de0e3407580ec824700042fe81230b8a10ac0c785f3068e014a09bc26900fd04b638b818080a704dc2fe80010bce04b402985e10286095c2f282330bc61774144800d02ba17da0a1c12d093a10643a7849880a71e341328052826f04b423a875f0832104c217861f01a612d2096c0a5025a17ca091c4750836048c0bc85f3001a04ec14c85e50bee17842ee87bf0e66148438a87ec8247106c23a849f0ebe17b41a985f3031e21ac07541218ede20c4076406b86f20adc262806a82370e6c3af41058df200043514091869617da030c3570da1017e0f180010bfa12042f18331001a05ec16880730a0214ec0c3817102a60482025c2590126052c02f819b009604141808303037d0106020832b05f501060208061020901ce230871d0ada0fb41f58423102610f2001c65900060d442f0404781a6038c0398037097100160488142800708d40cb864f0cc6196400681b30cd2186c11d86530246000c32881fb04ea0342001c17b0cce031403f83cd0caa16cc24084b70972108c2178433085a10ac21a82c90aea15bc284856500061f2c09b81890236180c002804683131f1c3ef83030382054c0c481af85aa0f7a09bc0e501a603dc3ef8349018e197a001c481096e108c164817b0cce031432a85b3000604dc0d7811b8ade164c2ba8545098a0de415b8829104a124c234837104fa046a09bc4b708460b242b785930aea151433386550b661f1c3ef82ed0692197c06384c5056e20a4412846906e204da091c6690c361964331800d0b8a137c211842f08560b2424b875f0aea1f1c26e87df028a0e6c074865f02460b1403d41978cc6065c333864f0cb209cc11d86530c3600340bd80d103f603a43cb807f03c6056c09f41b3800206ca0cbc197036708ec329419784e6193c3318659000219a4006861b02f60d34062807f036606d406f8196836b03e40a680d50966034c3ef841d027106ce0da81b2818b078c06241b58866032c06b84b5103611fc3ef41b3829a06cc06a835d0966007c17b87de836709cc03280ef032f00c432881fb01a1053620a814c80d714ec29e871d0b2601aa04fc17908ee11e404f84de81d710ac0cb881a815b03ac05641af81ca03da0d1c62703d61b320d0c4b5032f12dc00ec1170085006600c801d03110236240808c82930a640a4408d896e0234125415582a6162a03fc07f06a2190a03fc5df00fe08d431d407f801a01fc32385df0c9208e438c83cd0c720c3c067407f8bbe0034321807f047618fa03fc649079a08d431d86190002193411c8639061e0554050815d019e01fc21182730582172c25b411b8816046a0c9c3cd0fd5017e02f806100820414042418b86ba010a072c0ef01ca003a02bc32b00ad04860c585f280cf1bfc26f80a50d82019a086c1bb080a14742b28593042620e4342809a80cf02940d980f701f20ca4086404989be019c24b40458232012411c85fd02ae048430b80af0089012609482390bf901161338167008a0124195855c830b0c443cd4179814a))) (q (q (ReplayFast.packedGroup 6 0x53409c80210966011c088800a80471ccc29087150a3615b410b840302be0f34188849f004a064c2f980350272108c3614007800e008a012c5ed06961b22011c0170039001e43a8017003600440018311079a008425b84b90846034c06a8023000e03a439980250a35001e00b88750022000c00d80210972034c003800a801f0824126810f0291001e43a801f0022000c00d8017004212dc25c823d0412001c06980d5004610b400780df0846057c01780f7005202b40c48419005900be008801f0036005c11e8209000621d401084b9017e00ac22b402d82620132015c11f0765001e06980d5004610b400780df08460044001801b002e00840af80ab086a10bc01480dd018e0c0c03a832f000e00ba014c3cd062203dc036830505820f7c2b180258ada1b0a011c42d001e037c00d80110006057c1e6801f002e08f42f6817706961b2406380f7107a10bc056831f0656046c06d80bd0da20584016402182be0f342278465090211fc0748733042e0b6428d85210ada1c5401085ed02ee0d2c01186c88043057c1e683df05de0c440b280208047031c41e4021879a00ac168820107ce05d41f8812a802f006c0088003003e064411a800d0042008c01483cd02be00942328475090203a40588173042e0b64290866f0b6e1a04202840b064a0c9c38a8017022605940c1402590ea12dc25c8423085a034c06a80e5001e037c07b80250142161a012c0c701420092014c02310ea008401484b7097210b406980e50ae6032c02080f68053004400182350cfa07cc011887500360034010801f0322120423f80e90ae609d40b980cb05a2056440f8189084612ec06a8138804700840068235003600440018273004611f423f84b1095e00a42b980cb008a03e401c82f6805300a40ae80f90196161a011c2730036003401082350022000c00f803f00920b7c01d80230096014422180f1006203bc06f80f706d2033434080a5004901460f58403081a0d24340809f0cf1012e00d8011000608d4006802104e600fc024803b02be0f3440d80d5085605340cb80df01ae003c0cc87c5107a012a01dc81b01aa10ac188867d05a207cc0bd87b900e614b428d84ed07d60f2c39b814d032e037c01d8400807f034c25a842d01ca0404071803f0097127c1a4816e809309cc00682350036004400180490196161c0ae857280930084006823500360044001801f0322011408c80e50072076c14d843901d203c4201820f03d606242d8867c808b09cc07b80290ae60106063803f86921b9a014c02301fe00961a48678804707cc0684021801a08d4060801b0022000c00f81910b8219cc366801982be05cc00c80e90846120409984b68037189c00682850b5a004400183490bba08d4318861d0c5a006c43a8021096e12e4011842d01a603940518804804311fc40280cb018e101c06180f68037008400d847d08fe12c40888804803709cc00d8023004a12d4032842d01c9009606984b3100a031c03f80f7007210e2011c433019612d406988048037188c1f7842b103600a40a6819701ae006c01180950aa90086139862308a6115422783290656008406a84b3004a20141f78029029a065c06f87c500770664007402985a207cc1e68311093e058c07e80cf0a360b1c38e856d00e6089c1f3817d02fe02e42bf40258196031c04180f700c6039401c8151087205b40c440218652113c22a881b022202aa00bc15f079a08040cf856f0aca06ba008c021002208e40048231003e064414781e3001a00940ad8005081a00f41494011802208e40594011847211d4029834b004e005c0bc80110436106407040218472002400f81910c4e17b40f1834b004e003411886730d9a05ec0ad879d018a100c368847502f1007e11b801f00421ffa00fc0030042189c11d85ed001a05ec05b81850a52147400f402586a217da010c02104760074012800d02be0a9c24f803f03e605ec41080290fae034409f819f017615d40e2803b086204740c08054807f08ec11983510bc500961a8823b0bb9008611b8002803f181c11d801d848e17da00ac2e908fa03aa005c0150015006e1ea819d0801004e04886e6801300240138239069603b400d4009815e004c000801d0dfe00240b880e90286185c037810300350026009800104621a0c31b82390036007437f80450042002400f81670c2e009408180e8804b121400681bb04e601aa00fc01b0002004c022801d0dfe08e400f82310042002403b835f00d21c04110402180021a0c2fe84c504061d740744009802600041188683003a006c01080e90126009403e814b00961574004848301090096049801f0026000411c85fd003600740b4808700ee02640df804080430004009801d0dfe08e42fe801b098a01143ae401f8026000411c85fd0036007437f84c5008a1154194805701d208c43ae8682803b04dc00080490027004c102820708aa08e4045816b0152080c228833d0436008401f81a7086a1e2400f4013803a0424012800d0472004c02b823100b2014400d40598286029c09d4057889e05c4049800900ad014602d80e88027006c012801d0026050c22b8481001a08c405a4013803a115c240847d022e08e40848025001a0a9c00d8145032a08c4110816b0116004c05a839d00a203d40798107021601640388078828b12040748239001a) (ReplayFast.packedGroup 5 0x3411a80c1003e064400885c10ce600643134007800e002c012800f06ae17ca007c34b0025002e00a801b001e03a40058007003e0644004800d051e02cc2628141024d006e1188015801a003c074801f0322002c0038003051e00542d385ed0bd217ec00d87bf0e25006e26283110a361c1c2b6853f0b2e04f440488290eb21c1406c837506d6044c1f883d10d8500560058007003e0644147800f001a000c074806106ae11b4262812903ea170435586cd0346057c3998405025e1c1c29e8597099e013c157400f8016001c00f81910902005414c800d041221d425c801b04620074007802b09d604241958043013a04540b0400f853212040a9800e803b000c03084c502520a140d6868b0a7a0224040851d0aca164c39b86e1081207dc3bb85cf0d6e0dd4265809a80370054006800b000e007c0c885ed0bba17ec2628855084617dc00d815b0efa103422186570e6e08c4001401b8bee0f342ee84c50bd2169c004800306221efc02e810d0ade1b0a00ac015003e177411e801f0322001c00580150bf613142f6805f0011005600a800b000e007c0c8800d051e02cc262801b0012080c03e825b035a023429d82730e3a00740ef8672803b078c094803d02a9005e33986cd016e05ec0918606802b002c003801f0322004c006828f019202cc00a800904790056262837908be06b429d853d0e3a164c3bb835709e619ca009c5ed00230d34003400b893e004407481bd0026005c12e8003001621ac20180150066178c2fb80fd02c6148438a87810019005600880e9002a004c24f800b10d6100c19482e9002e09740018475000e003400e8299041213ac01584b8803b0d5c33981f30345002e0098021003a1064005402188ea03ac0034017802611d43b7849710f60e24209800a802b11d4131829506960482009c00d003e004c0c88025002203a40de8007002a009c118828f058a01ec35e4015847a0d5c0194011800e005c019801106ae0092008c0170462005c019828f0006001c00a801d003e0644008800c803b127c435811b001500460fa8403030e068c01e8010802f001c00f8191002e00540108003001a049c13a801d050a17dc0c7875f0806061c09680fa803b057400e4021893e005c003801f03220024006808f051e032409285b1024d005e003801f03221af413a81fb001a006c004802706960a3c07380168037007c11e4017909a1c82003c017000e0072008c15903c6063409a8502800f004400f801b002e08f40068007053203a40018191093e085c010803500a610342fd4021803e064400880030036005c0068007047a0a8414c80e9006e037c01182170806)) (q (ReplayFast.packedGroup 3 0x4119800d000a00240014001801e001c0c88001002500160058007000a00440c8800100ce055a008c00f050a08cc00682370007000c008800e800b0014006401386a21b4a002c007000a000c11882370322041400086830c6e05ec0624005801e001c00982330322041400086370da600f40024013801e0a14008c351002d003e00585f70016001c2fe80010322177400683cd046e000c0af82330bc605ec2dd86070a3614842b684d90e2a0fac0d283df05a617b2005c00b000e08ec0c88105000218dc11c8003001a0644003800103561b4a005c0070476064400082350d05001e00380110d99001e00382390006) (ReplayFast.packedGroup 0 0x400880070016025a000c00f050a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723563 : (runProg 6 (evenMask 217) (s1723563,get4 s1723563 0) p1723563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h43 h44 h58 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1723563 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1254 57),Z2748,Z3961⟩,⟨Z443,Z1560,(R u121 Z3144 121),Z4048⟩,⟨(R u7 Z722 7),(R u101 Z1939 101),Z3508,(R u7 Z722 7)⟩,⟨(R (R Z966 u84 84) u115 115),Z2351,Z3830,(R (R Z966 u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1339 u122 122),(R Z2804 u114 114),(R Z3984 u84 84)⟩,⟨Z481,Z1598,Z3218,Z4072⟩,⟨Z770,(R u57 (R u43 Z2067 43) 57),Z3568,Z770⟩,⟨Z1060,Z2375,Z3882,Z1060⟩⟩,⟨⟨Z178,(R Z1469 u30 30),(R u57 Z2923 57),Z4004⟩,⟨Z546,Z1712,Z3268,Z4100⟩,⟨(R u1 Z814 1),(R (R Z2169 u108 108) u122 122),Z3617,(R u1 Z814 1)⟩,⟨Z1128,(R (R Z2482 u108 108) u128 128),(R Z3915 u100 100),Z1128⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1535,(R u57 Z3014 57),Z4027⟩,⟨Z663,(R u101 Z1895 101),Z3353,Z4129⟩,⟨Z880,(R u101 Z2311 101),Z3763,Z880⟩,⟨Z1187,(R Z2566 u58 58),Z3942,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1274 121),Z2762,Z3966⟩,⟨Z454,Z1566,Z3166,(R Z4053 u100 100)⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z3515,(R u71 Z736 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z2361,Z3854,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1365 u28 28),(R Z2830 u56 56),(R Z3988 u84 84)⟩,⟨Z486,Z1614,Z3234,Z4078⟩,⟨Z777,(R u121 Z2096 121),Z3574,Z777⟩,⟨Z1076,(R u43 Z2395 43),Z3896,Z1076⟩⟩,⟨⟨(R Z272 u5 5),Z1494,(R u57 Z2928 57),(R Z4011 u114 114)⟩,⟨Z602,Z1732,Z3319,(R Z4105 u100 100)⟩,⟨(R u65 Z849 65),(R u44 (R u43 Z2225 43) 44),Z3632,(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),(R (R Z2487 u108 108) u128 128),Z3921,(R u7 Z1146 7)⟩⟩,⟨⟨Z360,Z1544,(R u57 Z3110 57),Z4033⟩,⟨Z690,(R u101 Z1901 101),Z3385,(R Z4135 u115 115)⟩,⟨Z895,Z2329,Z3780,Z895⟩,⟨(R Z1206 u56 56),(R Z2616 u52 52),Z3946,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R Z2776 u56 56),(R Z3974 u114 114)⟩,⟨Z462,Z1582,(R (R Z3183 u30 30) u58 58),(R Z4059 u114 114)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1999 71) 101),Z3528,(R u71 Z745 71)⟩,⟨Z1025,Z2367,Z3873,Z1025⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u124 (R u92 Z1424 92) 124),(R u120 Z2888 120),(R (R Z3993 u84 84) u114 114)⟩,⟨(R u43 Z497 43),(R (R Z1632 u28 28) u30 30),Z3253,Z4084⟩,⟨Z788,Z2117,Z3589,Z788⟩,⟨Z1109,(R Z2430 u107 107),Z3902,Z1109⟩⟩,⟨⟨Z293,Z1498,(R u121 Z2941 121),Z4018⟩,⟨Z628,(R u43 Z1773 43),Z3325,(R Z4112 u100 100)⟩,⟨Z859,(R u44 (R u43 Z2232 43) 44),Z3665,Z859⟩,⟨(R u71 Z1167 71),(R u57 Z2499 57),(R Z3928 u114 114),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1552,(R u57 Z3117 57),Z4037⟩,⟨Z702,(R u37 Z1912 37),Z3395,(R Z4148 u115 115)⟩,⟨(R (R Z916 u84 84) u114 114),Z2339,Z3787,(R (R Z916 u84 84) u114 114)⟩,⟨(R u120 Z1224 120),(R u37 Z2703 37),Z3950,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u120 Z2793 120),(R Z3980 u84 84)⟩,⟨Z476,Z1592,(R (R Z3207 u122 122) u128 128),Z4066⟩,⟨Z758,Z2052,Z3550,Z758⟩,⟨Z1053,Z2371,Z3877,Z1053⟩⟩,⟨⟨Z158,(R u124 (R u92 Z1436 92) 124),(R (R u120 Z2909 120) u128 128),Z3999⟩,⟨(R u43 Z509 43),(R u37 (R u1 Z1678 1) 37),(R (R Z3260 u123 123) u128 128),(R Z4092 u114 114)⟩,⟨Z799,(R (R Z2164 u108 108) u122 122),Z3613,Z799⟩,⟨Z1124,Z2439,Z3906,Z1124⟩⟩,⟨⟨(R u71 Z321 71),Z1531,(R u57 Z3010 57),(R Z4022 u100 100)⟩,⟨(R Z646 u69 69),(R u37 (R Z1888 u5 5) 37),Z3335,(R Z4120 u114 114)⟩,⟨Z875,(R u37 Z2278 37),Z3713,Z875⟩,⟨(R u71 Z1174 71),Z2547,Z3938,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1556,(R u121 Z3137 121),Z4041⟩,⟨(R u7 Z710 7),(R u101 Z1934 101),Z3456,(R Z4157 u114 114)⟩,⟨Z924,Z2345,Z3818,Z924⟩,⟨(R u57 Z1245 57),(R u101 Z2732 101),(R Z3955 u115 115),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1268 121),Z2753,Z3962⟩,⟨Z446,Z1562,(R u121 Z3149 121),Z4049⟩,⟨(R u7 Z723 7),(R u101 Z1940 101),Z3509,(R u7 Z723 7)⟩,⟨Z971,Z2356,Z3833,Z971⟩⟩,⟨⟨(R u65 Z70 65),(R Z1362 u28 28),Z2806,(R Z3985 u84 84)⟩,⟨Z482,Z1600,Z3225,(R Z4073 u114 114)⟩,⟨Z772,(R u57 Z2074 57),Z3569,Z772⟩,⟨(R Z1072 u69 69),Z2379,Z3883,(R Z1072 u69 69)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1470 u30 30),(R u57 Z2925 57),(R Z4005 u100 100)⟩,⟨(R u92 Z584 92),Z1724,Z3274,Z4102⟩,⟨(R u1 Z817 1),(R u43 Z2183 43),Z3618,(R u1 Z817 1)⟩,⟨(R u7 Z1132 7),(R (R Z2484 u108 108) u128 128),(R Z3916 u100 100),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1536,(R u57 (R u43 Z3015 43) 57),(R Z4028 u114 114)⟩,⟨Z665,(R u101 Z1896 101),Z3375,Z4131⟩,⟨Z882,(R u101 Z2313 101),Z3775,Z882⟩,⟨Z1193,(R (R Z2567 u52 52) u58 58),Z3943,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1279 121),Z2770,(R Z3968 u100 100)⟩,⟨Z456,Z1577,(R Z3179 u58 58),Z4055⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),Z3519,(R u71 Z739 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z2362,Z3861,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1366 u28 28),(R u120 Z2834 120),(R Z3989 u84 84)⟩,⟨Z487,(R (R Z1627 u28 28) u30 30),Z3235,(R Z4079 u100 100)⟩,⟨Z778,(R u121 Z2100 121),Z3575,Z778⟩,⟨(R Z1097 u30 30),(R u43 Z2401 43),Z3897,(R Z1097 u30 30)⟩⟩,⟨⟨Z287,Z1495,(R (R u57 Z2929 57) u58 58),(R Z4012 u115 115)⟩,⟨Z606,Z1734,Z3321,(R Z4107 u100 100)⟩,⟨(R u65 Z853 65),(R u44 (R u43 Z2227 43) 44),Z3633,(R u65 Z853 65)⟩,⟨(R u7 Z1148 7),Z2488,Z3922,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1545,(R u57 Z3111 57),Z4034⟩,⟨Z699,(R u101 (R Z1904 u69 69) 101),Z3386,Z4138⟩,⟨Z907,Z2332,Z3783,Z907⟩,⟨Z1210,(R Z2618 u52 52),Z3947,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u120 Z2781 120),(R Z3975 u115 115)⟩,⟨Z467,Z1583,(R (R Z3184 u30 30) u58 58),(R Z4060 u115 115)⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z2000 71) 101),Z3530,(R u71 Z746 71)⟩,⟨(R Z1046 u5 5),Z2368,Z3874,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u124 (R u92 Z1427 92) 124),(R u120 (R u116 Z2891 116) 120),(R (R Z3994 u84 84) u115 115)⟩,⟨Z499,(R u92 Z1644 92),Z3257,Z4086⟩,⟨Z791,Z2126,Z3591,Z791⟩,⟨Z1111,(R Z2434 u107 107),Z3903,Z1111⟩⟩,⟨⟨(R Z296 u69 69),Z1499,(R u121 Z2942 121),Z4019⟩,⟨Z631,Z1822,Z3327,(R Z4113 u100 100)⟩,⟨Z864,(R u44 Z2234 44),Z3666,Z864⟩,⟨(R u71 Z1169 71),(R u57 Z2503 57),(R Z3929 u115 115),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1553,(R u57 Z3118 57),(R Z4038 u100 100)⟩,⟨Z703,(R u37 Z1913 37),Z3412,Z4152⟩,⟨Z919,Z2341,Z3789,Z919⟩,⟨(R u57 Z1239 57),(R u37 Z2710 37),Z3951,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u92 Z1315 92),(R u120 Z2794 120),(R Z3981 u84 84)⟩,⟨Z477,Z1594,(R Z3209 u122 122),(R Z4067 u100 100)⟩,⟨Z761,(R u120 Z2053 120),Z3563,Z761⟩,⟨Z1054,Z2372,Z3879,Z1054⟩⟩,⟨⟨Z160,(R u124 (R u92 Z1439 92) 124),(R u57 Z2919 57),Z4000⟩,⟨(R u43 Z512 43),(R u101 (R u65 Z1692 65) 101),(R (R Z3262 u123 123) u128 128),(R Z4093 u115 115)⟩,⟨Z802,(R (R Z2166 u108 108) u122 122),Z3614,Z802⟩,⟨Z1125,Z2459,Z3908,Z1125⟩⟩,⟨⟨(R u71 Z322 71),Z1532,(R u57 (R u43 Z3011 43) 57),Z4023⟩,⟨(R Z647 u69 69),(R u101 Z1889 101),Z3337,(R Z4121 u114 114)⟩,⟨Z877,(R u37 Z2281 37),Z3746,Z877⟩,⟨(R u71 Z1175 71),(R (R Z2562 u52 52) u58 58),Z3939,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1557,(R u121 Z3138 121),Z4043⟩,⟨(R u7 Z713 7),(R u101 Z1936 101),Z3463,(R Z4160 u115 115)⟩,⟨Z926,Z2346,Z3823,Z926⟩,⟨(R u57 Z1248 57),(R u101 Z2736 101),Z3958,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1270 121),Z2758,Z3963⟩,⟨Z450,Z1563,(R u121 Z3150 121),Z4050⟩,⟨Z728,Z1957,Z3510,Z728⟩,⟨(R Z991 u28 28),Z2358,Z3835,(R Z991 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1363 u28 28),Z2817,(R Z3986 u84 84)⟩,⟨Z484,Z1604,Z3232,(R Z4074 u115 115)⟩,⟨Z774,(R u57 (R u43 Z2076 43) 57),Z3570,Z774⟩,⟨(R Z1073 u69 69),(R u43 Z2388 43),Z3886,(R Z1073 u69 69)⟩⟩,⟨⟨Z261,Z1487,(R u57 Z2926 57),Z4007⟩,⟨(R Z594 u108 108),Z1726,Z3280,(R Z4103 u100 100)⟩,⟨(R u65 Z843 65),(R u43 Z2188 43),Z3619,(R u65 Z843 65)⟩,⟨(R u7 Z1137 7),(R Z2485 u128 128),Z3918,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1539,Z3105,(R Z4029 u115 115)⟩,⟨(R Z675 u30 30),(R u101 Z1898 101),Z3382,Z4133⟩,⟨Z884,(R u101 Z2317 101),Z3776,Z884⟩,⟨Z1194,Z2607,Z3944,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1280 121),Z2771,Z3969⟩,⟨Z457,Z1580,(R (R Z3180 u30 30) u58 58),Z4056⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z3521,(R u71 Z740 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z2365,Z3866,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1373 92),(R u120 Z2841 120),(R Z3990 u84 84)⟩,⟨Z493,(R (R Z1628 u28 28) u30 30),Z3236,(R Z4080 u100 100)⟩,⟨Z780,(R u121 Z2109 121),Z3577,Z780⟩,⟨(R Z1098 u30 30),Z2411,(R Z3899 u84 84),(R Z1098 u30 30)⟩⟩,⟨⟨Z289,Z1496,(R u121 Z2939 121),Z4016⟩,⟨Z611,Z1756,Z3322,(R (R Z4108 u100 100) u114 114)⟩,⟨(R u65 Z854 65),(R u44 (R u43 Z2228 43) 44),Z3635,(R u65 Z854 65)⟩,⟨(R u71 Z1163 71),(R u57 Z2490 57),Z3926,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1546,(R u57 Z3112 57),Z4035⟩,⟨Z700,Z1905,Z3388,Z4139⟩,⟨(R (R Z912 u84 84) u114 114),Z2333,Z3784,(R (R Z912 u84 84) u114 114)⟩,⟨(R u120 Z1212 120),(R Z2619 u52 52),(R Z3948 u100 100),(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u120 Z2783 120),Z3978⟩,⟨Z470,Z1590,(R (R Z3205 u122 122) u128 128),Z4063⟩,⟨(R u71 Z749 71),Z2026,Z3531,(R u71 Z749 71)⟩,⟨(R Z1049 u5 5),Z2369,Z3875,(R Z1049 u5 5)⟩⟩,⟨⟨Z155,(R u124 (R u92 Z1430 92) 124),(R u120 (R u116 Z2892 116) 120),(R Z3997 u84 84)⟩,⟨(R u43 Z500 43),(R u37 (R u1 Z1666 1) 37),(R (R Z3258 u123 123) u128 128),Z4090⟩,⟨Z795,(R u44 Z2128 44),Z3596,Z795⟩,⟨Z1121,Z2435,Z3904,Z1121⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1528,(R u121 Z2944 121),Z4020⟩,⟨Z635,(R u44 Z1833 44),Z3328,Z4115⟩,⟨Z866,(R u44 Z2238 44),Z3668,Z866⟩,⟨(R u71 Z1171 71),(R u121 Z2532 121),(R Z3930 u115 115),(R u71 Z1171 71)⟩⟩,⟨⟨Z386,Z1554,(R u121 Z3132 121),Z4039⟩,⟨Z704,(R u101 Z1932 101),Z3443,(R (R Z4153 u114 114) u115 115)⟩,⟨Z921,Z2343,Z3792,Z921⟩,⟨(R u57 Z1242 57),(R u37 Z2716 37),Z3953,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1326 92),(R u120 Z2795 120),(R Z3982 u84 84)⟩,⟨Z478,Z1595,(R (R Z3210 u122 122) u128 128),Z4069⟩,⟨Z764,(R u120 Z2057 120),Z3564,Z764⟩,⟨Z1056,Z2373,Z3880,Z1056⟩⟩,⟨⟨Z161,(R u92 (R Z1441 u84 84) 92),(R u57 Z2920 57),Z4001⟩,⟨(R Z541 u107 107),(R u101 (R u65 Z1703 65) 101),(R Z3263 u123 123),(R Z4094 u115 115)⟩,⟨Z805,(R (R Z2167 u108 108) u122 122),Z3615,Z805⟩,⟨Z1126,Z2463,Z3910,Z1126⟩⟩,⟨⟨(R u71 Z331 71),Z1533,(R u57 Z3012 57),Z4024⟩,⟨Z652,(R u101 Z1890 101),Z3339,(R Z4122 u115 115)⟩,⟨Z878,(R u101 Z2304 101),Z3756,Z878⟩,⟨Z1182,(R (R Z2563 u52 52) u58 58),(R Z3940 u84 84),Z1182⟩⟩,⟨⟨Z436,Z1558,(R u121 Z3142 121),(R Z4044 u114 114)⟩,⟨(R u7 Z714 7),(R u101 Z1937 101),Z3469,(R Z4161 u115 115)⟩,⟨Z932,Z2348,Z3824,Z932⟩,⟨(R u57 Z1250 57),(R u101 Z2738 101),Z3959,(R u57 Z1250 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),Z2760,Z3964⟩,⟨Z452,Z1564,Z3155,Z4052⟩,⟨(R u71 Z733 71),Z1958,Z3512,(R u71 Z733 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z2359,Z3841,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1364 u28 28),(R Z2829 u56 56),(R (R Z3987 u84 84) u100 100)⟩,⟨Z485,Z1606,Z3233,Z4077⟩,⟨Z775,(R u57 (R u43 Z2080 43) 57),Z3572,Z775⟩,⟨(R Z1075 u69 69),(R u43 Z2394 43),Z3895,(R Z1075 u69 69)⟩⟩,⟨⟨Z264,Z1489,(R u57 Z2927 57),Z4008⟩,⟨Z599,Z1728,Z3317,(R Z4104 u100 100)⟩,⟨(R u65 Z847 65),(R u44 (R u43 Z2224 43) 44),Z3620,(R u65 Z847 65)⟩,⟨(R u7 Z1145 7),(R (R Z2486 u108 108) u128 128),Z3920,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1543,(R u57 Z3106 57),Z4032⟩,⟨Z682,(R u101 Z1899 101),Z3384,(R Z4134 u114 114)⟩,⟨Z887,Z2325,Z3778,Z887⟩,⟨Z1199,(R Z2615 u52 52),Z3945,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1282,Z2772,Z3971⟩,⟨Z459,Z1581,(R (R Z3181 u30 30) u58 58),Z4058⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z3524,(R u71 Z742 71)⟩,⟨Z1023,Z2366,Z3868,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1393 u123 123),(R u120 (R u116 Z2886 116) 120),(R Z3992 u84 84)⟩,⟨Z496,(R (R Z1629 u28 28) u30 30),Z3252,Z4082⟩,⟨Z785,(R Z2112 u107 107),Z3579,Z785⟩,⟨(R Z1102 u30 30),Z2418,(R Z3900 u84 84),(R Z1102 u30 30)⟩⟩,⟨⟨Z290,Z1497,(R u121 Z2940 121),Z4017⟩,⟨(R Z621 u5 5),(R (R Z1761 u100 100) u114 114),Z3324,(R (R Z4109 u100 100) u115 115)⟩,⟨(R u65 Z856 65),(R u44 (R u43 Z2230 43) 44),Z3663,(R u65 Z856 65)⟩,⟨(R u71 Z1165 71),(R u57 Z2493 57),(R Z3927 u114 114),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1547,(R u57 Z3116 57),Z4036⟩,⟨Z701,(R u37 Z1911 37),Z3390,(R Z4147 u114 114)⟩,⟨(R (R Z914 u84 84) u114 114),Z2335,Z3786,(R (R Z914 u84 84) u114 114)⟩,⟨Z1222,Z2700,Z3949,Z1222⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1312 u28 28) u58 58),Z2788,Z3979⟩,⟨Z473,Z1591,(R (R Z3206 u122 122) u128 128),Z4064⟩,⟨(R u71 Z751 71),(R u120 Z2051 120),Z3534,(R u71 Z751 71)⟩,⟨Z1051,Z2370,Z3876,Z1051⟩⟩,⟨⟨Z157,(R u124 (R u92 Z1433 92) 124),(R u120 (R u116 Z2897 116) 120),(R Z3998 u84 84)⟩,⟨(R u43 Z503 43),(R u37 (R u1 Z1677 1) 37),(R (R Z3259 u123 123) u128 128),(R Z4091 u114 114)⟩,⟨Z797,(R Z2142 u58 58),Z3610,Z797⟩,⟨Z1123,Z2437,Z3905,Z1123⟩⟩,⟨⟨(R u71 Z320 71),Z1530,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4021⟩,⟨Z644,(R u37 Z1885 37),Z3333,Z4119⟩,⟨Z868,(R u44 Z2241 44),Z3670,Z868⟩,⟨(R u71 Z1172 71),(R (R Z2537 u114 114) u115 115),Z3936,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1555,(R u121 Z3136 121),Z4040⟩,⟨(R u7 Z707 7),(R u101 Z1933 101),Z3449,(R Z4156 u114 114)⟩,⟨Z922,Z2344,Z3816,Z922⟩,⟨(R u57 Z1244 57),(R u101 Z2729 101),(R Z3954 u114 114),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1328 92),Z2799,(R Z3983 u84 84)⟩,⟨Z479,Z1597,Z3211,Z4070⟩,⟨Z768,Z2064,Z3566,Z768⟩,⟨Z1058,Z2374,Z3881,Z1058⟩⟩,⟨⟨Z163,Z1447,(R u57 Z2922 57),Z4002⟩,⟨(R Z545 u107 107),(R u101 (R u65 Z1704 65) 101),Z3267,Z4099⟩,⟨Z809,(R Z2168 u122 122),Z3616,Z809⟩,⟨Z1127,Z2465,Z3914,Z1127⟩⟩,⟨⟨(R u71 Z332 71),Z1534,(R u57 (R u43 Z3013 43) 57),Z4025⟩,⟨Z653,(R u101 Z1892 101),Z3341,(R Z4123 u115 115)⟩,⟨Z879,(R u101 Z2310 101),Z3762,Z879⟩,⟨Z1184,(R (R Z2565 u52 52) u58 58),Z3941,Z1184⟩⟩,⟨⟨Z440,Z1559,(R u121 Z3143 121),(R Z4045 u115 115)⟩,⟨(R u7 Z716 7),(R u101 Z1938 101),Z3488,Z4167⟩,⟨Z935,Z2349,Z3825,Z935⟩,⟨(R u57 Z1251 57),(R u101 Z2742 101),(R Z3960 u84 84),(R u57 Z1251 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723563 ok1723563)
