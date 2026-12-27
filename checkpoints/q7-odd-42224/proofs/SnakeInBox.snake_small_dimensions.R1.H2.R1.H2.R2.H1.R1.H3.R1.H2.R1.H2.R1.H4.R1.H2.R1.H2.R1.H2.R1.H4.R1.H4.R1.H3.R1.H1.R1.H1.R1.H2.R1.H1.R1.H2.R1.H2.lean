import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1717817 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738221912093) (lf 3391803) (lf 9518817198302440767492)) (node (lf 117108257235091) (lf 1827023) (lf 12483354682) (lf 117108257235091)) (node (lf 106113677893785) (lf 9298167940976811344076) (lf 819240) (lf 106113677893785)) (node (lf 16040583343) (lf 679987) (lf 14227767363) (lf 16040583343))) (node (node (lf 11074183301) (lf 1581121) (lf 3424597) (lf 11074183301)) (node (lf 47830433718291) (lf 102762974726248130400632852) (lf 16912539772) (lf 47830433718291)) (node (lf 55528894308389) (lf 123709823778976) (lf 12080037940) (lf 55528894308389)) (node (lf 3959873587) (lf 16980476124) (lf 16912449608) (lf 3959873587))) (node (node (lf 79174032212100) (lf 55530236715013) (lf 3359079) (lf 79174032212100)) (node (lf 87971199090824) (lf 53332287348821) (lf 10201366552) (lf 87971199090824)) (node (lf 56628540203047) (lf 1925227) (lf 1597494) (lf 56628540203047)) (node (lf 31339772698647) (lf 3514795) (lf 138552693194836) (lf 31339772698647))) (node (node (lf 5435957257) (lf 1925327) (lf 3441021) (lf 5435957257)) (node (lf 990879889489035404) (lf 68725987057693) (lf 10469802012) (lf 990879889489035404)) (node (lf 1417261) (lf 15906480301) (lf 123157785346106) (lf 1417261)) (node (lf 35737953443865) (lf 3522857) (lf 35737953443865) (lf 35737953443865)))) (node (node (node (lf 1597573) (lf 68723570745373) (lf 3547567) (lf 1597573)) (node (lf 99516339658901) (lf 15101206733) (lf 1597575) (lf 99516339658901)) (node (lf 123708011454617) (lf 9298167940976408625308) (lf 11543167020) (lf 123708011454617)) (node (lf 26941055115281) (lf 8389566517) (lf 819267) (lf 26941055115281))) (node (node (lf 188423) (lf 106115624206496) (lf 3359063) (lf 188423)) (node (lf 47832446984211) (lf 121510330671253) (lf 98966247473176) (lf 47832446984211)) (node (lf 99517413499043) (lf 7181492323) (lf 13087703092) (lf 99517413499043)) (node (lf 1482805) (lf 8255299679) (lf 1695830) (lf 1482805))) (node (node (lf 95118293049477) (lf 98530627489893313900199942) (lf 3506535) (lf 95118293049477)) (node (lf 102814874558611) (lf 53332287348761) (lf 94568469331996) (lf 102814874558611)) (node (lf 10920724719606218145800) (lf 130857723322538) (lf 14227767350) (lf 10920724719606218145800)) (node (lf 11437233557518980268054) (lf 3244303) (lf 16912449622) (lf 11437233557518980268054))) (node (node (lf 11879587985) (lf 1053962173398220994) (lf 3441023) (lf 11879587985)) (node (lf 14966595743) (lf 123709890977949) (lf 12080021544) (lf 14966595743)) (node (lf 130303739076749) (lf 7449960551) (lf 13087801408) (lf 130303739076749)) (node (lf 12752216218) (lf 3375413) (lf 12752216218) (lf 12752216218)))) (node (node (node (lf 1597587) (lf 4362592287) (lf 3375433) (lf 1597587)) (node (lf 117110136316053) (lf 5704933395) (lf 1695879) (lf 117110136316053)) (node (lf 93469629776035) (lf 6376087639) (lf 11543371820) (lf 93469629776035)) (node (lf 106114751766673) (lf 1024123) (lf 16913031292) (lf 106114751766673))) (node (node (lf 1237127) (lf 581699) (lf 3539287) (lf 1237127)) (node (lf 84628054252200188107210772) (lf 48934106587159) (lf 10201096216) (lf 84628054252200188107210772)) (node (lf 98967120789636) (lf 13134604257418382426148) (lf 116560312827956) (lf 98967120789636)) (node (lf 93091568007182266614972436) (lf 1024065) (lf 835663) (lf 93091568007182266614972436))) (node (node (lf 9961593105864873607174) (lf 12101460473106039095304) (lf 3391859) (lf 9961593105864873607174)) (node (lf 51129505521685) (lf 48933972287513) (lf 105563585773596) (lf 51129505521685)) (node (lf 32438613270563) (lf 68726792429645) (lf 835638) (lf 32438613270563)) (node (lf 31339772813353) (lf 3424537) (lf 835684) (lf 31339772813353))) (node (node (lf 46730922074131) (lf 15906480325) (lf 10470088732) (lf 46730922074131)) (node (lf 14966841503) (lf 139103322218709) (lf 548904) (lf 14966841503)) (node (lf 1062944631225090188) (lf 130857723101360) (lf 116561118134336) (lf 1062944631225090188)) (node (lf 33539064504349) (lf 3506485) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 10000343173) (lf 106115691405487) (lf 3244363) (lf 10000343173)) (node (lf 117110136283269) (lf 46734814781461) (lf 819207) (lf 117110136283269)) (node (lf 55528894275619) (lf 123709958095056) (lf 123156845821996) (lf 55528894275619)) (node (lf 3691421747) (lf 114852565098911132447113276) (lf 704584) (lf 3691421747))) (node (node (lf 22541666230281) (lf 1613893) (lf 3424613) (lf 22541666230281)) (node (lf 720660063086346376) (lf 12617996333166656897046) (lf 13892780056) (lf 720660063086346376)) (node (lf 56627600613411) (lf 1612349146651181126) (lf 12080431156) (lf 56627600613411)) (node (lf 1482900) (lf 3252619) (lf 14227783764) (lf 1482900))) (node (node (lf 1433735) (lf 1679555) (lf 3449251) (lf 1433735)) (node (lf 121506840682645) (lf 53332555817045) (lf 13892812828) (lf 121506840682645)) (node (lf 129204227498147) (lf 15906726061) (lf 12482838586) (lf 129204227498147)) (node (lf 31339772715033) (lf 3522845) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 46732801155093) (lf 647239) (lf 12080021511) (lf 46732801155093)) (node (lf 53328528744465) (lf 139103322218653) (lf 1695784) (lf 53328528744465)) (node (lf 3154468903) (lf 1007715) (lf 12885737536) (lf 3154468903)) (node (lf 68723570860061) (lf 3473719) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1106053) (lf 33538661785629) (lf 3408193) (lf 1106053)) (node (lf 99516339626131) (lf 1712209) (lf 12886007872) (lf 99516339626131)) (node (lf 106113677893777) (lf 9298167940976811344028) (lf 835624) (lf 106113677893777)) (node (lf 1450033) (lf 13651140117477859147826) (lf 14228676692) (lf 1450033))) (node (node (lf 13221666949) (lf 96716463925156082222497824) (lf 3473749) (lf 13221666949)) (node (lf 30238650343447) (lf 102762974708232082422267924) (lf 85772107743256) (lf 30238650343447)) (node (lf 55528088969221) (lf 6913040483) (lf 102266661453876) (lf 55528088969221)) (node (lf 3691405347) (lf 909407) (lf 14227767375) (lf 3691405347))) (node (node (lf 24740957921293) (lf 55531042021381) (lf 3408231) (lf 24740957921293)) (node (lf 32437673631771) (lf 48934106603593) (lf 10201382936) (lf 32437673631771)) (node (lf 22542605918217) (lf 7449976939) (lf 589878) (lf 22542605918217)) (node (lf 34638307680279) (lf 3547567) (lf 15033172054) (lf 34638307680279))) (node (node (lf 10805715085) (lf 1794243) (lf 3473789) (lf 10805715085)) (node (lf 10805829787) (lf 68725718556701) (lf 10469818396) (lf 10805829787)) (node (lf 90673421238059478307651620) (lf 139104127393965) (lf 12483067962) (lf 90673421238059478307651620)) (node (lf 94905178124558541550665770) (lf 3326251) (lf 94905178124558541550665770) (lf 94905178124558541550665770)))) (node (node (node (lf 1204359) (lf 1564735) (lf 3211591) (lf 1204359)) (node (lf 117108525703317) (lf 15101206673) (lf 589831) (lf 117108525703317)) (node (lf 123708011454609) (lf 1826911) (lf 105564659515436) (lf 123708011454609)) (node (lf 106114751783085) (lf 7852564565) (lf 1597540) (lf 106114751783085))) (node (node (lf 319495) (lf 12953452704) (lf 3408215) (lf 319495)) (node (lf 47832447049751) (lf 14765695172) (lf 10200989720) (lf 47832447049751)) (node (lf 99517413499013) (lf 6913024035) (lf 12080185396) (lf 99517413499013)) (node (lf 93089501971846011145191444) (lf 8255299647) (lf 15034081376) (lf 93089501971846011145191444))) (node (node (lf 112711552966797) (lf 40136939708425) (lf 3539303) (lf 112711552966797)) (node (lf 120409073885339) (lf 48934106505241) (lf 98966515908636) (lf 120409073885339)) (node (lf 10920724719606218129416) (lf 1941613) (lf 704566) (lf 10920724719606218129416)) (node (lf 11437260579666835849238) (lf 3326223) (lf 15033204832) (lf 11437260579666835849238))) (node (node (lf 1543675923) (lf 14027432133) (lf 10200743943) (lf 1543675923)) (node (lf 12819095707) (lf 139103053766869) (lf 442408) (lf 12819095707)) (node (lf 792728653582860428) (lf 7449927727) (lf 12885491776) (lf 792728653582860428)) (node (lf 104466155389082) (lf 3391797) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 1597603) (lf 4228341815) (lf 3457353) (lf 1597603)) (node (lf 99516339626117) (lf 6107619411) (lf 14228185172) (lf 99516339626117)) (node (lf 1351717) (lf 122610177917086) (lf 13892943916) (lf 1351717)) (node (lf 12953460909) (lf 8389615675) (lf 647240) (lf 12953460909))) (node (node (lf 1122313) (lf 680003) (lf 3514795) (lf 1122313)) (node (lf 84628054252196339615170568) (lf 52232641470487) (lf 13087473688) (lf 84628054252196339615170568)) (node (lf 98967590576260) (lf 13134568224772871192612) (lf 12080300084) (lf 98967590576260)) (node (lf 93091568025196665124454420) (lf 794689) (lf 1695846) (lf 93091568025196665124454420))) (node (node (lf 1187975) (lf 12101460473106039078920) (lf 3506547) (lf 1187975)) (node (lf 85837127663781805736280084) (lf 53332287234073) (lf 10469531676) (lf 85837127663781805736280084)) (node (lf 10994736874783114616866) (lf 68726792429613) (lf 16912449590) (lf 10994736874783114616866)) (node (lf 31339772813337) (lf 3473689) (lf 16912449636) (lf 31339772813337))) (node (node (lf 29139004497941) (lf 15906611405) (lf 327687) (lf 29139004497941)) (node (lf 1318945) (lf 123709890928797) (lf 1597480) (lf 1318945)) (node (lf 1062946280693858444) (lf 958563) (lf 12885606464) (lf 1062946280693858444)) (node (lf 68723570860085) (lf 3522869) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13221568645) (lf 106115691405471) (lf 3342667) (lf 13221568645)) (node (lf 7822122132367603810436) (lf 51132995510293) (lf 1106020) (lf 7822122132367603810436)) (node (lf 29140078370853) (lf 123709958095008) (lf 11543543852) (lf 29140078370853)) (node (lf 3959857203) (lf 16980476124) (lf 15033172040) (lf 3959857203))) (node (node (lf 40134926016521) (lf 55530505183301) (lf 3457381) (lf 40134926016521)) (node (lf 87971199107220) (lf 12617969311018801217558) (lf 116558433779736) (lf 87971199107220)) (node (lf 30239724216359) (lf 1612349146651181094) (lf 138550545711156) (lf 30239724216359)) (node (lf 12148048020) (lf 3350935) (lf 123159530176596) (lf 12148048020))) (node (node (lf 1695903) (lf 1794253) (lf 3219847) (lf 1695903)) (node (lf 720662262378037388) (lf 68725718605909) (lf 116558702215196) (lf 720662262378037388)) (node (lf 129205167038635) (lf 139104127639725) (lf 13893058618) (lf 129205167038635)) (node (lf 35737953542185) (lf 3375401) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 46732801187861) (lf 778319) (lf 12080701492) (lf 46732801187861)) (node (lf 106113677910173) (lf 139103053717709) (lf 14227767336) (lf 106113677910173)) (node (lf 12819243183) (lf 1007699) (lf 138551351017536) (lf 12819243183)) (node (lf 35738221977645) (lf 3506487) (lf 35738221977645) (lf 35738221977645))))) (node (node (node (node (lf 1204357) (lf 68723570810925) (lf 3440961) (lf 1204357)) (node (lf 117108525670547) (lf 53331750395977) (lf 1597447) (lf 117108525670547)) (node (lf 123708011454621) (lf 9298167940976811278492) (lf 16912449576) (lf 123708011454621)) (node (lf 26941189365801) (lf 8389566565) (lf 1597526) (lf 26941189365801))) (node (node (lf 1105927) (lf 12953567408) (lf 3490133) (lf 1105927)) (node (lf 47830836387863) (lf 102762974726246480931749908) (lf 10200875032) (lf 47830836387863)) (node (lf 55528894341157) (lf 7181475939) (lf 105565196386356) (lf 55528894341157)) (node (lf 3691405331) (lf 909375) (lf 14228774996) (lf 3691405331))) (node (node (lf 24740957888517) (lf 112163408068740) (lf 3424615) (lf 24740957888517)) (node (lf 32437539397651) (lf 48934106603545) (lf 138548666662936) (lf 32437539397651)) (node (lf 10920724719606218145828) (lf 15906726059) (lf 647222) (lf 10920724719606218145828)) (node (lf 11437260579666835947558) (lf 3211529) (lf 819286) (lf 11437260579666835947558))) (node (node (lf 11879456905) (lf 1925315) (lf 3539325) (lf 11879456905)) (node (lf 10805829783) (lf 123709890978005) (lf 138548935098396) (lf 10805829783)) (node (lf 90673421238059478307602444) (lf 1135037413930401964) (lf 12483084346) (lf 90673421238059478307602444)) (node (lf 94905178124558541550665754) (lf 3457325) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 1335431) (lf 4362592311) (lf 3227975) (lf 1335431)) (node (lf 99516071190661) (lf 5839167571) (lf 1105992) (lf 99516071190661)) (node (lf 1335331) (lf 53332690034775) (lf 11543273516) (lf 1335331)) (node (lf 11879702701) (lf 7852564533) (lf 835651) (lf 11879702701))) (node (node (lf 581639) (lf 1597507) (lf 3473751) (lf 581639)) (node (lf 86871553228934) (lf 14765695124) (lf 102264782405656) (lf 86871553228934)) (node (lf 98967590576290) (lf 59930162520101) (lf 12080242740) (lf 98967590576290)) (node (lf 93091568025198314593337380) (lf 1720442135247568958) (lf 819279) (lf 93091568025198314593337380))) (node (node (lf 918820095555379332) (lf 12101460473106039095364) (lf 3482023) (lf 918820095555379332)) (node (lf 981871590655615122) (lf 53332287332425) (lf 10469425180) (lf 981871590655615122)) (node (lf 1400875) (lf 68726792478821) (lf 15033172022) (lf 1400875)) (node (lf 11437260579116744491030) (lf 3375385) (lf 15033221216) (lf 11437260579116744491030))) (node (node (lf 10403094675) (lf 14027432077) (lf 10201653272) (lf 10403094675)) (node (lf 12819095703) (lf 139103053766813) (lf 12482723880) (lf 12819095703)) (node (lf 1062946280693907620) (lf 1941681) (lf 12885549120) (lf 1062946280693907620)) (node (lf 12550750362) (lf 3424565) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 873787397950718084) (lf 4228309039) (lf 3490121) (lf 873787397950718084)) (node (lf 117108525670533) (lf 5839151123) (lf 1106006) (lf 117108525670533)) (node (lf 24741763391523) (lf 1843297) (lf 116559775957036) (lf 24741763391523)) (node (lf 11879686289) (lf 1007675) (lf 1695816) (lf 11879686289))) (node (node (lf 22541666164741) (lf 811075) (lf 3375461) (lf 22541666164741)) (node (lf 84628054252200188107210760) (lf 47834326425623) (lf 10201137176) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 13134604253569890156580) (lf 123157382692916) (lf 1368103)) (node (lf 93091568025198314593222676) (lf 3195139) (lf 16912449615) (lf 93091568025198314593222676))) (node (node (lf 1302673) (lf 12175328519692063703106) (lf 3539315) (lf 1302673)) (node (lf 85837127663781805736230924) (lf 14832853147) (lf 13087506460) (lf 85837127663781805736230924)) (node (lf 102816082665643) (lf 59930162339885) (lf 105565599039546) (lf 102816082665643)) (node (lf 35737953558569) (lf 3490073) (lf 16912449638) (lf 35737953558569))) (node (node (lf 46731190542357) (lf 14832738445) (lf 1105960) (lf 46731190542357)) (node (lf 35736342732825) (lf 139103322218701) (lf 589864) (lf 35736342732825)) (node (lf 3288719399) (lf 958547) (lf 123158187999296) (lf 3288719399)) (node (lf 33539064438813) (lf 3359031) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 10000375941) (lf 105565935485086) (lf 3375445) (lf 10000375941)) (node (lf 1237015) (lf 102762974726248130400632900) (lf 835591) (lf 1237015)) (node (lf 24741763391493) (lf 1013431976714698912) (lf 11543560236) (lf 24741763391493)) (node (lf 3557187619) (lf 2072812) (lf 819272) (lf 3557187619))) (node (node (lf 40134926082057) (lf 55531042054213) (lf 3506533) (lf 40134926082057)) (node (lf 84122707067016) (lf 12617996333166656798742) (lf 10201251864) (lf 84122707067016)) (node (lf 56628540153895) (lf 1612345298024710182) (lf 12482723894) (lf 56628540153895)) (node (lf 12148048020) (lf 3449251) (lf 14227898452) (lf 12148048020))) (node (node (lf 1695919) (lf 1925325) (lf 3375485) (lf 1695919)) (node (lf 990879889489084564) (lf 53332555767885) (lf 10469687324) (lf 990879889489084564)) (node (lf 129205167022243) (lf 16980484301) (lf 116560715481146) (lf 129205167022243)) (node (lf 35737953542169) (lf 3408169) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 86321931657363) (lf 909391) (lf 442375) (lf 86321931657363)) (node (lf 106113677910169) (lf 139103053717661) (lf 704552) (lf 106113677910169)) (node (lf 12819226795) (lf 811091) (lf 589891) (lf 12819226795)) (node (lf 35738221977629) (lf 3522871) (lf 35738221977629) (lf 35738221977629))))) (node (node (node (node (lf 1335429) (lf 68723570810909) (lf 3522881) (lf 1335429)) (node (lf 117110136283283) (lf 53331750363153) (lf 1105987) (lf 117110136283283)) (node (lf 106113677861009) (lf 9298154428528259072156) (lf 98967589650476) (lf 106113677861009)) (node (lf 35737416605737) (lf 8389566549) (lf 15033983072) (lf 35737416605737))) (node (node (lf 73735) (lf 12953567392) (lf 3539285) (lf 73735)) (node (lf 47832447000599) (lf 102762974726248130400518164) (lf 94568200896536) (lf 47832447000599)) (node (lf 55528894275589) (lf 6778806307) (lf 12080144436) (lf 55528894275589)) (node (lf 3959840803) (lf 778303) (lf 704591) (lf 3959840803))) (node (node (lf 95118293082253) (lf 56630687899719) (lf 3457383) (lf 95118293082253)) (node (lf 102815008792731) (lf 53332287348809) (lf 10469310492) (lf 102815008792731)) (node (lf 10920724715757726105608) (lf 16040943787) (lf 1695798) (lf 10920724715757726105608)) (node (lf 11437260579666835947542) (lf 3211535) (lf 835670) (lf 11437260579666835947542))) (node (node (lf 14026940553) (lf 1925339) (lf 3383707) (lf 14026940553)) (node (lf 12819112095) (lf 139103322218715) (lf 11543085096) (lf 12819112095)) (node (lf 130303739125925) (lf 1957999) (lf 138550948364346) (lf 130303739125925)) (node (lf 12752216234) (lf 3522861) (lf 12752216234) (lf 12752216234)))) (node (node (node (lf 1335443) (lf 4362592303) (lf 3342663) (lf 1335443)) (node (lf 117108257235077) (lf 6107603027) (lf 1105999) (lf 117108257235077)) (node (lf 11476967587) (lf 6510338135) (lf 11543314476) (lf 11476967587)) (node (lf 12953460911) (lf 7852433461) (lf 1597542) (lf 12953460911))) (node (node (lf 1122439) (lf 565315) (lf 3490135) (lf 1122439)) (node (lf 1253401) (lf 14295793812) (lf 105563317338136) (lf 1253401)) (node (lf 94569074278532) (lf 13134604257418382426180) (lf 13893009460) (lf 94569074278532)) (node (lf 93091568025198314593337364) (lf 1024097) (lf 1695844) (lf 93091568025198314593337364))) (node (node (lf 918828891648401540) (lf 12101460469257547055112) (lf 3359091) (lf 918828891648401540)) (node (lf 1286173) (lf 53332287332377) (lf 102265050841116) (lf 1286173)) (node (lf 32438747504683) (lf 59930565189677) (lf 819254) (lf 32438747504683)) (node (lf 35737953558581) (lf 3408153) (lf 138553498501216) (lf 35737953558581))) (node (node (lf 1220629) (lf 14832738501) (lf 10469212167) (lf 1220629)) (node (lf 14966579351) (lf 123709890928845) (lf 12885426216) (lf 14966579351)) (node (lf 1062946280693907596) (lf 1712305) (lf 13893107776) (lf 1062946280693907596)) (node (lf 33539064504365) (lf 3473717) (lf 33539064504365) (lf 33539064504365)))) (node (node (node (lf 2483200005) (lf 4228309023) (lf 3195211) (lf 2483200005)) (node (lf 117110136348821) (lf 1744981) (lf 15033491552) (lf 117110136348821)) (node (lf 55528088969251) (lf 53332690051105) (lf 11543429164) (lf 55528088969251)) (node (lf 12953460881) (lf 2072701) (lf 14227767368) (lf 12953460881))) (node (node (lf 40134925950981) (lf 1614019) (lf 3391845) (lf 40134925950981)) (node (lf 84628054252200188107194376) (lf 12617996333166656897094) (lf 10201194520) (lf 84628054252200188107194376)) (node (lf 30239321546787) (lf 13134604257418382180388) (lf 12080414772) (lf 30239321546787)) (node (lf 1482916) (lf 3227907) (lf 16913129596) (lf 1482916))) (node (node (lf 1302663) (lf 1695949) (lf 3252619) (lf 1302663)) (node (lf 121506572230805) (lf 1810525) (lf 10469572636) (lf 121506572230805)) (node (lf 102815948431523) (lf 16980484331) (lf 13087752250) (lf 102815948431523)) (node (lf 35737953558553) (lf 3522841) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 46730922074117) (lf 15906480269) (lf 11543085063) (lf 46730922074117)) (node (lf 53328528777241) (lf 123709890863261) (lf 647208) (lf 53328528777241)) (node (lf 7449485359) (lf 958515) (lf 12885721152) (lf 7449485359)) (node (lf 68723570860077) (lf 3408183) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 11074117765) (lf 105015844126878) (lf 3391829) (lf 11074117765)) (node (lf 30238247673875) (lf 102762089264516544363790356) (lf 1106022) (lf 30238247673875)) (node (lf 55528357437477) (lf 123709957996704) (lf 138550008840236) (lf 55528357437477)) (node (lf 3557187603) (lf 2072796) (lf 835656) (lf 3557187603))) (node (node (lf 79790579942186610048679940) (lf 46734143692805) (lf 3539301) (lf 79790579942186610048679940)) (node (lf 87971199107208) (lf 12617996332616565440534) (lf 123155503644696) (lf 87971199107208)) (node (lf 56628540137507) (lf 1612349146650951718) (lf 12885426230) (lf 56628540137507)) (node (lf 12148048020) (lf 3482023) (lf 14227914836) (lf 12148048020))) (node (node (lf 927837191354318982) (lf 1794255) (lf 3416479) (lf 927837191354318982)) (node (lf 990879889489084556) (lf 53332555767837) (lf 123155772080156) (lf 990879889489084556)) (node (lf 1053937981860438178) (lf 16980484269) (lf 12482953274) (lf 1053937981860438178)) (node (lf 31339638497305) (lf 3457321) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 99516071190675) (lf 1712335) (lf 1105974) (lf 99516071190675)) (node (lf 123708011454623) (lf 139103053652125) (lf 15033172008) (lf 123708011454623)) (node (lf 12819226791) (lf 811059) (lf 1597512) (lf 12819226791)) (node (lf 68723839311925) (lf 3359035) (lf 68723839311925) (lf 68723839311925))))))
set_option maxRecDepth 524288 in
private def p1717817 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5ae004816a8bbf0cd421f843d07e60f040d8838107d916162e685850b8d12862b784a08b0b0a342c2449180121242206c11b0cd90676206819d049206c419c8211888e0fba028c20f042201422c8c3230661163e03a82df0bd60f3c20f863a896714bc259458b823e0cc2129c23d04a5161e2a380130012004423d4585859e01d416f82a08b07171408f851688370b6416e841a8163029c14682cf07d20fc409683d5078202c22bfc13d0ad30c8c19e40b1876a02c41504541847a1892240c009090114a60cf81b089e700d40a340438312010c0b244d58022114a259c0130022002422f44a18026004400484748937020c0dc449781aa18d224ac1130bbd124e31a85fd02891206009801109011246009801108a905ae009816a891b053c1dc403f81660f3406a803e822b04dc08a814682a305443144489833212140d7819f8bae0fda0cec19d033e0eda243c61100be031c0f544858332071a238c199038905ae0088470826305bc0b58359002600240984015892e0052241c4a109e511b623684b288f711fc26a44758906121222fc47b08bd11c6249858288b7125422d4457893e115a22ac47108a9114e24d8452889b11d42264433891a10ca134c49104d1105e0128416845b121c116424984f208c41244269891209a2009c01304d1002600482688023004413440158b0e0052279c591002912ce259801489ab150400a44858ad2005222fc5290029116e2c2801488af163c00a445589aa0052229c58b002911362798014886715fc00a4417890a0052131c263002908b6116801484b3096400a4237846e0052206c4570819102622d84168003116c00043e188120f821f3c40907cd0f2622f83c88803117c200442f886610ba20ac4330829111e226844688271134209438388a60e0a228c45507050f26228838280a30f2402840d383ea034a04fc029013d18961c5863c8c1b064433345eb859a1922233c38b0c990ef61c283bc889f0e3431943b5858a0ed214cc37505310c4e1c4865885030e242f5403f83421892013c027007d09260168248808300bc02040ad806202b2122c2370489035e140831280db035c03643ff86460cea1dac28d014e0ae2000c3b500010f8e11e824e8777119c1ff406980d218320cac467089d06360ca818d00bd0dc60ab81e682b30564088425584aa0eec1f1427584e609d40b7428b832e0a2c1b84671840e07cc267466f85320a7213fc28104fe0c7a336c1210a3519ae0cc86348cd30b540f44667821608aa332c207035d0f7e0d883df0289198e0c1837085330df414c83348cc30a34150465f82020424181465d81da017a32dc12502361402184c28d05750c0e184825b060519660cd81f303650c36149830d056d195e05380b28cab04b4208439b86ba0e6a329c3f507b517d60d785f50541106e20d82548ca30c8c318864306610fb61c783ec8c9f06640e44287850e0942326c28d058608f4151860f065d027e051809f0771192e0908637833206c22f5c1f30bd5182e0ee81b4862f08f418b43df8c160f7a313c3870732189c1504463814e071a22cc2470679062e0c8818b00bd10ee231843a87af0b4c31b43d188b20f421e1c3c307ad0f1e1e3805087d70fac05b43bf877e0f7a324c0750c6d191e16b829e8833106412a464587be11341e94643886e0f7218bc323065d02c618b80b08c8301ec31fc2df0c7518f619a837d054518ee166863a8c0f08f4303463b847a0a7a31bc0f70c6d18e61688637807a02da1f6c07905450f5621983d4877b0fb41f783bd077e118421d839906f20cc231ac13d038918ce19783370646049428e4631827a0512214c13d028d04ce1c78079036904b62338428800f04b4003813280db01b4317c2d5019918b6034805e8c57065c0c7805e8283071c0e280a9028204fc1dc4061849e01841264629872a078a2f3c5e70359189e230842188b21082312c213038d188e04881bc882f105c12a462182ae07b21ddc3bb0835184610c86108173040405c461f8bea0a8a30cc6190a620e2c29b461d825206da138c27104de0e6a30dc3b3097d18661c6838f0b79185e220833c88c7113423146158bce0cd2309c16b02da09dc02646118436017a307c43b089a108a306c17b01ce017a305c3bf07dd0f661e183d887cb11341f2443788be10da304c35f0739181e14682a28c0b081c17183988c0701fc0dc44038bae100a2c1c5830029155e24985a500bd10e622c84388903155c24080148c03042405f45ff82120c822f0c5e10b2e0e2c2ce45fd81aa0f6a2fdc091037117862ca857f0b3a0e142d0839f073a0d5c2f045f985e60ab217ec2fd073d17de04381b8888b116422243fd87860ff21f9c3c307e50fae1f5845f079d17d61e083f0889f113c1c143cb80a20eec1e545f3823606b22f8c0ff0216017a2f7c121035917b60cd8399035e10962ec846087830f0421245eb833606ba2f4c323023e04f4198833b088310d41fac4670881035623383f4801f0014007812e81a703540698045018a030c1dcc00100a20ed422d83c6876f00041dc83b68bcf0fbc2f2c44d0875178e0cc81ae880f0f0c20345e185d60bec134441f88be107a2efc06f037917760008255076e115c20c45db85e20e6a2ecc3bd07d9175e22f83ea854f15642b1855d047a0a72132c26500290a7e14f8375054d) (ReplayFast.packedGroup 6 0x148424386ab0a1201bc16b828b06020254042847b02ba0c4c29e428b890e0d1c1a2828b01121aac06c847f0a8e089c30886ad0a79177e1d7854d05d20bdc2c340898d56142406c806f05ae0222243c6ab0a12036403782d7090e022604b808909560ee42a9854908fe151c11582270c56086c29e85df03ee152c2a1854f051a0b2c2fa44878d5611fc2a386a9031e065c243853d0d5a1abe1dc85528d5b1484284806f05ae0c4e2a7820506a60494189442586a60e441cc431387260e24189842507311aae0c986a981b208aa353c2ed073d0ee61ce83b905da1a961ab85868cbb00bc115822702f6019432e468d825204ac241407d83a204841c68323033204f40e483f707f210dc1df844700fa0cd2345c3fd087d0846191813d0c96084419e44a186c20d6425044ad85be01ec14682c1095904760ea811c8cdb0e3433645ef83a217ba325c38d0c9519ce1c38672845f08bc3454137805604da050c029014114a60e9852881630e2c058428383fa1a32119c2330505045616181148bdf0e342f74675870a19d2325c1d10c950a9e0ec82a68c93022432446a386be146a294c199071e01e429481c88d1f118c228c3fd08a10c5e11e839d073e0d2c16b867b062d0a8e191838b051a091c161823d067a1a3c15146a18586091c146838b064608f419a8435087a04b420a83c10576093c151869f813a00cc03780bc81cb065421a40ad81ca02b234ec3f50ad1056e0ad81ec88770d6c1ce43cd88760e62153c13d054d02fe05680be86ef0e3412081270669086610c81ed021e057a0dac30f079906ae0d5837703691a6e17f83a08d331a6429081d909d11a660e981df09d51a5e280853703a2153a34ac0750c7d1a4e09682b688b30c8c22c469183820cf2345c23b04821772341c23d07160cd2220c44106710e0e15d831b885e0e0a0ebc54d03ae15d20e6c31b039919ce1cc8461084210e4339462d87160c5a137c2af055a09bc122441988320aea313c389070a14da30fc2ad0556021c11b45f586a6189a2b3c3af0a99158620e812d061e0ed22afc41f0cc115660d082130399155602080be803302ec00c80be8a47148c27781dd0949148e0ed81df095d073e27684ef039e13aa276c1db03a214fa26cc2e30cc105261688148899f01ec03984ba8923136424840e381c618b205bc03d05a602da0bfc17d02fe044210fc05b00ba087a256c38f0be90ede19283b681cb030407280bc82ef0ab4155806f047218540da417582ee05d419d448182420cda1dcc2ff073503ee08180fb00bd0dfe20c82b686f70dec1cc413b820a08aa033c4ed00ce159209bc13b026e0ee21bec2390555019e29e813d00ce07642ac855f054f029c1658247054e0aec1c0837d03920c6e328833c854f10c421683fd088e07241bf833c835f0d3408b85dc822b029c123830880cf156403384ec80fb04f4214824b0679019e256855f0aca1a0c2b38555048e1a0c2b3807d0aba187c084811505e60b940d780c1055e006c020805500ce035c18f41af8d06159c29e813d090201bc048852303a2066433881af07d203541fa8635074a0cfa08ac321055a0aac047826b048901f6123853d027a1a0c2b3828d05861a2c2b08109054e0b5c17181150636133c01980c10c0201f407780ac854f091c2b18323054e0cf4347c44708451a360ee807301ea0fac3054149847a05222aac3b10aa902c60ec80b08d171a0c1d785668d130a3415b4687811206e2342c2b706fa0ce21ebc07307ad19b6090859082870c8c0a145ef833217ba1edc0a703b219b40a580f307b60f7411380d5086e082c198837f08c5050e215842d086e104c2238335049e050c19e46838a7a15942768563027a157c1918559048e0cf422184370cfa12041988113024206dc291468185be0a3415082b70cff107c21540b180f202c4325467d86960e7233dc60f0539052603c814881d303a406b4679832a0fa2153c28d052e12042ac82c3054d12062408567070a158a240c563071615741ce8357073e156c1758480823b091c08e466d8296191405a466386ae0e7230fc3af0ac1120617d84808bbf14f41c9855287a70e2c11e863b0c1e0cda1e6c46306cf19b41da42538042026a0a4c38b03be04842ef837f06fa187c0d840b380ea175428285a10ba60b4401e823d0aa604f40ec81490166029c2e4414986460e2c1e683cf07a60fd421b83bf08260cec197814904a60d9c1a586628bbf0e2c09085de8cab0bcc04582ac8ca3111c1fc449780460912185c2ef05120c82141c293052a1772052c15d0221028605280a10771068e0d181a50001094608f86310ca20f6c1bb8496823b04741bf837d0c6a19b415b411d827a075419e844b08920ff4217863507020ada04fc1d9013d045618d832106160a0c15b865504a1027e01e813d085204540e48149023a062404f4677832608aa33ac3530b1519ce197837d053907860f0807501ea18e2336c42f07f5196627180930cb1198616286608cb3138c041845688330df419e43b788320c9c1db4243886e107c12181230c491936147829c84a70a0c2d0803d04a500d601a8123029512862db801300120044241416b8b4a05aa1aec35d094113562d7835d0026002426a4217842e08541e346498106024c236463389f218ca31ec12b037d18ce0048013002211322f5c3950329)) (q (ReplayFast.packedGroup 6 0x32606480dd05d20bdc0ad435d87620f441d5835d051a100c1ff82c3039f0e2c18b415d839e057427444038a86075427a43ff8a9e075428043d18aa2075428143ab8a0a07542a9435d8a96075427e40d181a20a720b4c28d058605a21acc3230b150d26273812b025211320ebc2210766075c1ac409381261392136c38b06b9024e049848283af100c1d9826d0756075c27f807501ea182428c8201030e088c20283d10c72166a136c3b304da137a0e3c1c7098d097630484e683970ffc2ba834901d60ffc29181cb09de04842bb41cb87fe15c40e582d7073d072e07584af039604cc1f883c1071e01e4330857283970e7c304839d0a16072c12e440381d6186a1ffc3ff03bb0ecc2dd411b83ba061c08d82230806182a1ffc0eb07660e0a1d5c20d0a990e0e25f85cb09fe05242cd4239848e0c8c1e4838308861a42075c23901d60eac2fd8534875703ac2ba835901d615342ba84ff03aa08342e6866b07f20efc231813d03aa061c08d8144847303ac2ba835901d616ec27f85c30b9a182428c82390b950ad60fd85f28473047c350859a81d703ac1d982390bf6149211cc3b30a7e0ffc0cc81cf0ae613bc2bc813d047201bc2bb838d0c9608441f480d507560ad40e44239876613bc29f8579027a03ac1ff8199039e15cc15782390aee0e340908323066a10d406a83f50756072415a857e87ff073c277853f0ae60c3c2bc813d0cd60fe41fd8447085e15ac1bfc2c7048e0dfa199c33306e60cda1d5c32307ea06541d583fe819b079c06681ec83970bb410184d081d70ecc27785710ae615ac13f81ca819b03ac066416b873e036c1ce82ed06ae05aa19dc6090a390a66090838f033204f4335832307ee0fe42eb8437088e192c19d82990791056e064815b00210ffe09e83fe892304f4065427785d609da243c13d08b1072e2bc824706c2050c2bb4029805200ac0e544638c1214620e3c39f01b60e7417683570c6504de0e281c7015204da206c38b0c0d0fb608986a08773048435043a9864619d21bcc29500d60aea1b8c38f00f61a0219dc37907520cea0a1c38b02850d96191823d0cf60cd2136c39d073e036c1ab82ed04d9050e11e814286c30c3c344435d847a10dc20f866f0c750d661d885ce86930ebc2bd4027849e0184013434785f60a2e004801305150c4e08380fd00bd0ab606082af003609ba145c01108d90a1e00480110026114a13fc27f05820b342cc427f8b720b1c2cb427785f609b2139c0090022004c22d426d80220024009801484c30044009800908ad097e009843284bb0d5c1ae417f8c5a183c0bf42578b421824287417f85a205fa121c2f10339087e2cf82cb0b8d016e32d840d09cd011e02d8046843b016c32e40e380b6038a07dc05b01f5002602d80088023016c008418b80b6062a009c05b002501a602d80688433016c31541ff80b617c20f7c05b0c21017e02d805e83d317540ff857883b70e7c06d839d009e0b9c248835b0991008e15580230559067615582ad04e2125a0c6c1490b3d0606321833482ff08f41f64169848e0ada02ec21903d1016e0b4856f00b616ac0bf805d097105fe2ca85b30b5213e4153854680b7016c1d7839d0b6d05a61d885b700b60e720b3c11b035504c617c83a081f304f40e540cb8342032a02ec10904fd016e2d784f900ba0d2c130825702ce0d941b685b30a26151c07c805b0ab60684098852f071a07440f780c68263144c0b48187044a15ba02dc5950b66016c0bf852f026219b207cc5470b66016c105821f02fe14bc07c866c82ff0e7c0f6806d037105a62a3851302fe15bc0ea816882ff151c289825f00b608ac112820b04a2076425c8603020203340f6821e82cf13e412f835f094216cc1a583850646151c2d4813d02ce1654153824709720cf422184370cda164429781130c4505c609081d1028d059e2d4834b0b4a16540afc323048e185c31640df83a219aa02ec25f00ba09840b3835f09aa057c08784f9069616cc2ca813101bd05a6106825082630c8c21a83f50a8e04f4098416784c2095c1b285b30696059c2a385af064613e409e859501be10d41fa8131867a091c2d440df8cda06dc29740c78242179c336404f85f20e7a023c04f02ae011c098836102e1013e0068157008e07b406380df009e0d6400940f983a203e20aec4ed0a4a07542904131825204c2028c32303b6052c01a8039033a0142023c04706e104c60ab81e703da03ac023800d009e0634098404b8332118a023c157001a013c0258047002618440f680eb043a05fc0c08169069104c60b78361026104ee1d785d481f30664345863481bf06340b740db873a09cc1cf403b80760a1a065c213038901de17582fb0b0d013e0658620803f01dc121401d803a041400f854d073e0ebc2a9401d8cee036c115854708fe03e400f862b044e03ac07880df003a013c13b826d0d360c742b3855281f3007c06e80f901d6089a07cc47f0a8e18ac115408986ae0e8200fc47f0a8e02240ae852105160bdc08280f90c56064c0cb801f044d03e609d828a816b03e401c80b481b7065c115401f81d606fc06d801f009d057612e815c851715341d786ae82bb05742a484eb0112151c2a1854f029212ac05d865d0181099e1a9823d0ce5097635782f30acd057635781050acd02261dc85530bbe099c12e85530112) (ReplayFast.packedGroup 6 0x135c101850e804f090c17782e5004e16840c08504804f009c10382050ce2115406684c8804f0e441c681990646067c23984f709e213f4319844d09ea091c1a0810d004e04d401480610856016c22181bb067208ec120823301a5016e089815900b501861c6843707920ddc03041c18a0216742e285370d2e138409e80df048e06641fb83f9028e175c22385cb067a090c1b986650ba50576047806f048a0aa4138826b0bfe006c09b85d3075e172a09bc1370b4214140c0853a826f057409b84c709ae06060e881fc82bb0ebc29a4137840e067c09b401b82761732002c26f055e001400d4147861e0fe41fd8447085e0dfa045c08b02020ab2069c3a3057d018614a8293046608bc0a5402983320c8c12380ab015207042f183e907e20fbc06a83f5032a10542f2833905620a4c1bb8369005208bc030402783320c8c1238459039a110c2248445015210dc1e4841508d20ddc1588293056600041d683c506d208bc0134011871a049410181bb036608ec12083e904661a4a004c269002600240088237055502b6191823d0716060421440718af213bc2b58577015a15cc277852502420e3429f815d054e04f424384af00e2112a056c0ad095e034c29f411b88b2194c0a3407183320fcc1fe83e10c6e072434f8146803f00f4167842907ba007c1c58437083e09b42a080710235083619184410cd907f632583ef0bca0efc090838d06460844214824b066906ee1c68615036502b60dd85fb0ae1006e00d80ac837715dc2b581fd0ae606ec1f6857883fb01bc2bb853f0ae615e4277856b03f704f41514185861e0af20a7c2eb068d034e1538572808703dc17081f5070a0d4c1c9839908ca0f641f3804301a6053c0c28162815b02b405e41e185d618ca0eec43108961a120edc69d0821046e16e82d90536046a0ebc075070e13620eac35709a9061e1c98186839718d4328857e837b0d240db41af85ea0e6a0d5c0db0d4a0e720d3c0510cfe05a208dc11b066905460d3815082d705ac08d8335035e0cba0c3c19b0cf20a020b5c2db0c9904de1d784fe809f0d140f64045826e013c022415b89ba133415384e2826301cc0ad404f809e0e741cf835707660282027c131006a13ec298804f0b2d04c601a813103b9013e2de8121009d059612184fe82b70fac0d5404f844213ec30c85b9039600f4165804f0506136a070c59b0b86153415385cc812b025407041578d1a147a09bc3b10a0a0ec402281338aa616840ad85c881d7008c30f40d18336019a022c157008a088407583b1050e174a022c16b02ae06f40ea83b10266140c110815d01d601140ed81e8808b048411080eb052e17542d8858d0aa2034410681990bde176c27185c707d20fbc1a5835f01aa0f9428e84850086061c0558165008a04da099c3b102d6055c0de81d5044203ac09982430a0904ce110815d064603ac09081d7026607f40ed865509c904ce0908323033e04cc2a9419f8bde067c06f41d7841a154c0ed813385e204ca0eac537076214ec29c822101d605742748521041a0a642ed8187069609420dec157037a00d4110854901d616f41d885c103b613ec10680350bde0fa406a80df0b7d06f60b580350a6105de19184510c6905ae0ab85fb006a13ec2a4820d03aa0ec42e085bf0b7a07ec304851482af129426183b1098a12ac0ea820d098207ec30484a6810f0264043846c805700b4015833c82970d4419740cd82ae03320a0c2c106c104ce1c68176805300a40a0411d87160d9208dc235076d03d61608370818f0e3406340d185fa05aa050c2f104ed0146161840c806b00d408e85010a0613d41c582f709f900d60f081d7023a03441cb804f09ae03d412b81e103ae0d7408e80d1037a167409081db02660fbc1df83e9025a01e41c7818702360e9c1d2820f0242122c2be859300f20e3c1ae859f006a052c0a28051007204e414682c501420ae20f0c1d7023a06f40688149050d06f606881d7023a06f40f0852a84030044004825e837b075c08e81e10a6e075c11e82d1009e06f426541e1852e04c60578130837b01d40f081bd079e0d7c20f8647074106f611e82d100ea07841e7841f086e10342c186248263013c304839f073a036c173835700220024009812f013606f206ec2f506c60e82068c1d7023a0d7406881db01ba150c2ce859f041a19ac0cf85ee81bb076c1c780dd0ba2154411e85ef07de179433e848081bb076c1c780dd041a066433583f70bae17bc2f182b500f61a8c09884e081bb076c1c7854f024208f41918335087e0fcc0d5807b009e1332068c2e9023a0d7406e85390b3e17442a8820d0b8e1a1c271833b05860a3411e838b030e080408f839d06960cdc21f843d080e0f0411180d1081903761cb835d062e083406e859d04ae07ee0c3867d04a1037609e81d706ba0a1c1c5823d03f6182406e4287873a0e7c06d835705ce0a1a06ec50701ba145a18bc5430a9e0e2c2a582f7851a0b0c18b42e9823a182425384b506ba13041c5823d0956130c0fdc323030e047c0c0863083b707f40fd81da8533141c1ce839f01b60d6c17384b2823b0ec42e4811d098a14142d0855302b70a9c2ea411d8762174c1d8850502b616842a985c90baa0834161835d053204720adc5c90a76174c2a985d50b4204f406ec6a1092a0a8a049c2a70a9d020e27280830125))) (q (q (ReplayFast.packedGroup 6 0x25428c806900ce170c146838f047a0b0c14e841d00c20c8c013409783e206ca04ac5c3051a04942cd82c3023a009a048c5cf0117198c050839e810b07442a6406d825a0fd420c4039827a0c8c0e88199071e01e4294863704220f7c05380a307d20fbc12483f5077e103c0ba817100720f2a034c00300b603f402c4003800601a2032c00300c90176001805c80b7000c02d405f800603aa02cc0030315015e001826280a7000c13240418006096201fc003043100c600181ee805f000c02f402583ea010200fc20302cd003629f800b803a1332001c003001a002c219800d0016000c00f845b089a11fc0178031004a11b401380bd0bf6091c229806f0422117a012c00d0016000c036845a803f0034001800b003e11b42268453001a000c005843300a6016402b855708fe00bc01880bd00de009c0fd845a803f000c006800b089a0034005800300a6016402b855708fe076401f8015091e009422984330292117c013801f022606da01fc00d0006002c22d800d0006002c01f8433006200bc300846d00db113423f8047854e009a021c03d085100fe006800b0006011423a4027807e147402185cd008e01142bc849f004d00fe01f806f0086173402380450af2042405d821d018100fe0b080430b9a011c01f85390ba20e34092806d0b7e154432a819909c6080c0d983ef0bca090c2ea8353077a113c16b837c80db1744281859f00da01442e3406d8ba200fc29c842707e6192c2a840278212089c115818b0322009a023c503010a130c02185cd007e14e403680470b7e06342e8406d811600fc29c80850baa0e2403684c30aa2167c2f1803d07e20f542e3821f0cad022e261803f0a7201e42df806f0086173403985f909c5021602185cd010a090c2df40858b3e00fc29c84c30a0605242e8406d898600fc29c81d30aa101a61158227032207ba025c19b03e606b2021c59f007e14e42e885030242012c2b2819b0086138c0f8838d00d206b41f883c107aa01142bc83d70c82130c01482130aa101a601f85390a0607442a8406580ba040c07d81ef01210176113805d0455012e0258043808604ea02ec19703dd012e271804b007e14e4022857903261474101849f0432086c0c781830ba2140c090822701c60c4c0f584c3029a01cc2a8864b07de0f940b1834b06a60e742ea404b89c600fc29c85d10a0604841c680450af2127c112805b0aa2082c261819903a201cc0d883e901aa012c2e3404380860e7a024c2d3007a04c2021c2ed05fe03141ce403f811617442a8806500ba171c05385cd00921474021849f0b3e087c281806903b2047c01e81b90baa01bc1c28353007e0f6c2b281830cce07ba034c1af073e0e7417380c480bb012403280af075e17540db81b9073e0e7406d802106ae098417682eb001e026a024c0690b7e012402e85d505c6010c1c8838b02c2019410585510b62163424f806d0b8e1834053828d03ae07bc20e84210aca03541dd812d08c206840fc8559076a06540f1839906220c9c192817902a60d4412a406d871601b202ec06500d216fc1c5804900ba01b62e685510b8e15842c2405d81ba0e7c1ce82e706b60982027c1b9036e086c036804f00b901a62fb80850c3a02940df4065893e010c2618603012a01942e685d10a3a140c08f820b0052167c166809700d2040402d84e30aca0b7c0fa839504ce17540dc839d00de0d2c1e94097893e010c1158219032e009a032c109045605ec032805f01e20dbc18f406580aa019405f40438086174204ac6030c3a021404a40498092138a021c49f0186140c04b84c3008616fc2a881d9044e127c112818f01f6138c2c7859e812f089c24f83130123063c11240438372140c2fb85b10b1a127c24e806f0132025c048845709c6130c086861d036e174428e810f03ce159406485d50086030e06185cc81930e7c1ce80db05d603161ab826081870894113818f03fd029604c84568087047c0214095837e023422b4085825604a422b40498936187432c863d08ad011e2ea8205040e07cc0f4851d09c6159408282f3008e012422b8085019101260248094811701142bc4061833617aa009c38500260ea202dc22b044a041c0f74041872a079431480c3018a1232014c0070b7a13ec01485bf0b2e16e42a48247090e110c2248437085e08ac08485bb04fe0c3c1d782b70b820dd4304839d0a2a0d2c1ac4029832e063c2ab80fd044e009e076801980321552008c2470395001e0458005011e024400384eb0aa21334290854f071a0c8c008855307220ebc103854d02120c2c12282ab05ae006c33b8508803719d4009c353079900460ce82eb0355001e0028081011e01bc045815d05560b5c00885d10a06115c29c84e303a2192c0cc83e90bb203541dd846108e2121409a809d0036182417d82eb000e14740098111014a080c0a6862900cd006e2e88539071a138c2ea801b0722081c300839900820d4c306851c8023022c002815d05560204047806f03820c8c008853308be14ac2748247090e110c2248437085e009c09b853b021219d433b8506804f0434296847905e2182417d82eb0a6a141c00982c7061e047c1a08185061a0adc0548375045e0cd2008c3230332009c09b860905f60bac014847309ee13f40b28633089a13d426384e7048e0b1c1878341021a0042014c181033e) (ReplayFast.packedGroup 6 0x29426080470a9d005e04f80510846179431680f10696044c02a80a100c60552004c009002d000e001801680c7018c00b406980d2005a027c161009d03ae21d8016801f058400740e78c12005a06fc161025d0366095801681a70fa406a864e806b0e3c1c982e3053e109c21083f308c200d404b40bf80e6074c1c48488806b02fc1968034817f1084230841d0232049c1c78393033600d40ca834d06a204c2052c0c5014319dc00b405780ae158a04cc39f028a0e72048c31b056d021e1cf8663019a02fc14540598c3a005a02bc1510ba5014e0228070809b0e14212404b840612b2020c20b044900be099850480130b5c33b8009013e197c02080eb005e034c06e80df00ce01641128027041605f40db81b9072a09d4089812b00de01340b7834b0096131425e84ab09820e1c14681a10121012e029804b0aa6002c2a7854303f20292029c4fd09ea140414682c50239012e05080b707ee17842af859880831874042849b01b206fc0958040801319dc2fb8009010a06dc1d7868c801319dc0c98225041617dc2fd861d02c206e404c80870012014c06e80030096009c073861300ce044c1a480b70865002604c80088083010402b80ec817b009c05e853281f7076c1f140bd817a14ac25484e9054e1482077c2470286050202ac193002d00f601e80ac8033015407e80ef003102f62908027008a149427480bd0a76048c1098067073a0db402d40bd8a6e011429285330a56121c22184370c4e0ea407d8017042602f2091c5370a5601142928533004e182401484e9002e042e08f86a081f7009c2998391064614ac2938479005213a411e82c3051a1a8424380fb0246110c0d2814a816b0c3c16480a7027a072407c814f08620f0c1f080b50202068c085414b883e10dc0a54109869e0d54084413185220a3c098415d85fa007c2b8414b829603fa0acc08504550556113822501a600fa08bc603037901b634a84230bca19f431640178a2e139c2848017004e0a9c28740178a12005c01381550a2a139c09e839d0a1e145c1a5815f0d4501ae123813d051a0a7420e8423025a0fd40368413061a0cf4054824d049e0cac1948285006e04c200bc5090a3e055428a84a709ce009c09e850d08ee143c28b82c3048e146c0a182a302be1a840b48309002e01ac1a8834d022e0c440984155894e139c28480270a1e146c28b80050bf6091c03782110a0d03ee11c8176812b0b4404a40978336025a078c3230d0500260298057008203ec00440e5875e174a06bc25b0186039407880d682a7030c1224151873e0e7433481d4829f0e040e182b8829b0d5c0f0414586ae053a09bc0c50451010e0ec811f0752190c021402f81d6034c06e8059006200bc0aa827503d60b54183413583ce07b410d862e8203048c27940f3828a194c22c406382e605b403180e781ce04d204fc01f013d037e06980dd005d027e0228570803f009c00f80290416089400f8029041600fc07e8226803f026c25d813701be082c25d809b09f6152410982150aba019426d84cf003e14540c98224803f06642c0801f07d20fbc06a83bf013e165a06fc4fb0976026c2cb85bd024215240ef810101bd026e2cb84fb004e026c112820b005212ec2a482a70b7102de09e81a103b2010c2fe81c48137026c2ae85bd09f6009c0c18193007e145408f80b7044e082c2a48029020612ea05bc18301fa12ec08185488137165c27d8531004e06dc032805d0372044c010806f016e064c01f800f01fa026a05bc0f3044a016c01884bb0a9203740ec80b70c8a010a09dc3930bd904de0ef84fa826b05f401740038006089406e8030809703040648586804b012c0124039809600e207fc04b01fd04c602585dc8253012c117411b8096106a088c04b0465027e025809e8217012c10b410980961022083c04b0795041602583c682070684109813d03b2124a080c5fd0085012e2c985a70a8a009c02585a304f609f413c8169085a13dc223813d067d012e025852d004e13dc2fd85930a8a12dc15385a681c7030c06080e281ff0e140b5402583ea0092024c1df0091006e1c2801a805302bc01440fb862a0c12076c315060103ae18a8302802b0c7c00a40e5863a0052071c31900290386190801481bb042c00a40d381fe0052066c2e7002903261728014818b042400a40c385120052060c2ef002902fe17a801481770bcc00a40a385f20052042c1050029012e013804b0a8a074427b404b89ee02ec051838904fa09e4022856d0b5a0214106812108960d4c1f98511009602f603480668177151425b85a709ee0a9c2c9408586460212051c5b509ee16b413e82790cfa0832042c27904fa0ce200ac5cd010a13fc2e5859b0146005429a81210a9a04f403e809d0b860a9c08d84bf006602f2051c0a300de166c2e584ff03021532042c4ff002a021429a40a3802a14d2048c32301ca164201ac3890c0900560db8091097e17ec2dd8603006a044c05180150d0e06e430e84df00de172c28c82e304120d4c2cd80a5870e08f4199843d08720f04230837b0549028e04884bf011a06e2050c1d9092102561718266806b009c04a85cb064600d429a85cf0b8617ec0dc839d0b7601bc1a584670b35025625f809181c213fa030c0fd007d00960a88024806b02442dd80350122173c2dd857507060e7c2cd85cb05ae)) (q (ReplayFast.packedGroup 6 0x2400680bb0182032416b8027000a001c00083850646004c00b8055002a02f434c800300ce00641a8801d00a2048403980970376061c0c083e90482152c1fa802a803b13ac020805e80330e14063813b00e6131a009c323070a0e441a98013009a13ac319847309fa117423083410596091c053812d07ea10e42b482bd05760cbc0418311052a04a2006c2ab0046091412d80c301c603a4070400b80120004013800f004e00241688005000e0114038823d0016052403c84f108e6003402a80190006131c01a8066801b01e4191823d024a0d4c0dd838102fd002e0048027000e0e440228071017a005c1a9862d086a04b4006800b09fa131c08a801c8017010c0054005800e0114038800502aa019c01880dd00b9003610480948013001c1d7859d001201140388085001a007c05d80e10556008c0a9400d804e0c8c02280710012019403380cf000e0e442f0800102aa003410581a100c50066022807100aa0562004c0090b3100560228071002e015400180d1017900260228071004e001c2f08001096a13d42a181d90b3a029c004801700aa010400180bd0ce2067a004c32306a619d42f4843501aa0e9407c4007808a01c400380150b42006400385430b42009c0008009008a01c4045801f096a13d401680bd00f6005a00cc08501461a9c0aa808901ae080200ac001004e00540238504802b011403880270012001c00080870116039c00f801905a2005427e803d0a9500660898125036e02f200ac28d039d003e01c8500800f001c004c027000201d42804007800e0024007804500e2007c00a82fb073d00561cf814d0739003e00385048013001c28280070012009c0e3806d09e9002600380010949001e0008007098a009c25a8009013212ea004c08d0979001e0228027001202f400385a10b32039c00784d702ba02c4006400f83be080c03f4009800e01140388001002e009c00780cf091615f42cc800900ce150c08f813d03b202d4109810303420fdc1fc818908020efc0808024801f01140388027002e06a4003800f0136002c1c5832303b200540328067072a124410981a107ee072c0da83c9086e08c4124828f0b160424205401583b211bc26984dd016a0c3c1b3400f808a0a5c017815d09ad001e0008007004e003c023801505fa014200ac0bd002e047c0228071004e026c01e800a801f011403880270002011c036801f01b60e741cf835705d601dc1538272801306dc0dc8047001e00841cf80df021e04d2003c0450002009c00380e7008d001e0a48121005e057402880f704060122002c1f303ee005c05e400180020024072800700ce00040298009000a005405e8017004e0ebc2d085c90a0a042c1098028802b00040298009000a0ebc2d085c90a0a0044013400780a6016402d8197006100060298005015e0004003820b042601640334001800a014c0138009003e09fc00a859d0932162428085c5027a0c3c123814702d210b4209844700760cf419f837306560ca41b580190066156405580a9020a041c000811b047e01aa019c0bd002e0e5c0338057073e013c1ce4019861e074407a80cb09c20194033401580a6007c0138009000a0e2c00a80bd033200640e880330b320a3401f806700ca01a402584d6807f084c1ca8176806704840e883b900fa0604056809d00de00ca00cc4fd09ea1a8432d825c802b009c00f801509fa13d418781a7092a1a8200ac017003e0e2c013832304fe047c00c8599051a0e7c1ce82d706960cc421e83c1002a0a8200cc017004e047c078843d07820e7c16b863b002b01bc0dc400980a6031400a822a800b00140298027002a04dc10580290032153c2a184eb017a0024085854a8033153c2a184eb0772152a00ac0c5007e0dbc00c8014800b009c275804500e20014033854f0a86152c046802904160166113806100b500161ca80450a7e153c2a1847d0a960c8c12382c7061e02342a485fb000a02f4037808f0102066c02c838d024206ec0d9847b012208ec12083f3021a04441b481dc811b0b1c0774083827e04e4275407f8a8616742cc80a7027a034c2f7407b836e06e4007825280eb00e42ce402b864600ac1238459067204e41a1811080b3088402c800d0aa6080c07340398b8a024c260403380f600cc05c84dc802304f40e8819902420044079820b03060892016c079042200b4090803880bf129426384fd014e02fa02cc2070019005e0dc80590106023403f843300be027c00481b9010601fc02c80170c92023422a82df08b60b0420b822d00ea0e2c11e802708f601ac08b408380ea06e402c80170c92017c04f806f0012128c0db8113096a18fc21185e501e2130a03ac01700b206e40db80d9098201fc229401780be027c00480af00b206e407383af002d017e0738009036e17dc1d78156808f154c02384c480a3135c0ad84a2808f172415385a0806f08f409e8487048e057c151844301f6050c1a88379083e10dc01b80fe802f131405980828013014c0dc806f036e044c02380270646014402c80a500aa039c00180410012019c02f83950342027c1c58063002e12f405b84fc80c712d42cc84f503b20a34347403d83b200f2028c05300b201441cb800900be027c023802701420314255854b001601d400b854280a3154c1cf80db01d603342c34047808a01c42e285010b3a) (ReplayFast.packedGroup 2 0xe0ebc0018001094a12f40038391001201140388005001612ec01384ab09820034191801105ae02f400d80168017000c00084a5097a001c004802709820b0c258846b006e12aa001c007075e00240008027001e0114038800b003e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717817 : (runProg 5 (evenMask 217) (s1717817,get4 s1717817 0) p1717817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h120 h122 h124
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u123 := (R (R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124) u128 128)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have good : Claims4 f s1717817 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1514,Z3591,(R (R u1 Z18 1) u5 5)⟩,⟨Z470,(R u101 (R u71 Z1999 71) 101),Z3908,Z470⟩,⟨Z796,Z2376,(R (R Z3993 u84 84) u114 114),Z796⟩,⟨(R u71 Z1175 71),(R u57 Z2928 57),Z4085,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z69 65),Z1606,Z3710,(R u65 Z69 65)⟩,⟨Z497,Z2140,Z3936,Z497⟩,⟨Z879,(R (R Z2487 u108 108) u128 128),(R Z4017 u91 91),Z879⟩,⟨(R u57 Z1248 57),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4112 u100 100),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1728,Z3784,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z598 u92 92) u108 108),Z2224,(R Z3954 u114 114),(R (R Z598 u92 92) u108 108)⟩,⟨Z935,Z2700,(R Z4037 u91 91),Z935⟩,⟨Z1349,Z3337,Z4138,Z1349⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1896 101),Z3876,(R u7 Z341 7)⟩,⟨(R Z704 u94 94),Z2345,(R Z3974 u114 114),(R Z704 u94 94)⟩,⟨Z1076,(R u120 Z2795 120),Z4058,Z1076⟩,⟨Z1411,Z3515,Z1411,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1520,Z3620,(R u65 Z23 65)⟩,⟨Z478,(R u120 Z2051 120),Z3914,Z478⟩,⟨Z803,Z2381,(R Z4000 u91 91),Z803⟩,⟨Z1194,(R u57 Z2953 57),(R Z4091 u114 114),Z1194⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1657 u92 92) u128 128),Z3716,(R u7 (R u1 Z99 1) 7)⟩,⟨Z509,Z2161,Z3942,Z509⟩,⟨Z895,(R u57 Z2499 57),Z4021,Z895⟩,⟨Z1288,(R u63 Z3225 63),(R Z4117 u107 107),Z1288⟩⟩,⟨⟨Z290,Z1787,Z3791,Z290⟩,⟨Z631,Z2230,Z3961,Z631⟩,⟨(R Z995 u52 52),(R (R Z2748 u113 113) u125 125),(R Z4041 u91 91),(R Z995 u52 52)⟩,⟨(R Z1365 u59 59),Z3385,(R Z4145 u107 107),(R Z1365 u59 59)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R Z1904 u69 69) 101),Z3883,(R u71 Z368 71)⟩,⟨(R u71 Z740 71),Z2359,(R Z3981 u84 84),(R u71 Z740 71)⟩,⟨Z1121,(R u63 Z2817 63),Z4066,Z1121⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3563,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1563 63),Z3652,(R u65 Z32 65)⟩,⟨Z482,(R u57 Z2074 57),Z3920,Z482⟩,⟨(R (R Z859 u89 89) u113 113),(R u63 Z2394 63),Z4006,(R (R Z859 u89 89) u113 113)⟩,⟨Z1222,(R u63 (R u57 Z3106 57) 63),Z4100,Z1222⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1672 1) 37),Z3724,(R u71 (R u65 Z125 65) 71)⟩,⟨Z569,Z2174,Z3946,Z569⟩,⟨(R (R Z914 u84 84) u114 114),(R Z2563 u52 52),Z4025,(R (R Z914 u84 84) u114 114)⟩,⟨Z1312,(R u64 (R u63 Z3268 63) 64),(R Z4122 u115 115),Z1312⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1843 u52 52),Z3835,(R u7 (R Z317 u5 5) 7)⟩,⟨Z665,Z2238,Z3965,Z665⟩,⟨Z1028,Z2770,(R (R Z4045 u91 91) u115 115),Z1028⟩,⟨Z1396,Z3434,(R (R Z4153 u114 114) u115 115),Z1396⟩⟩,⟨⟨Z444,(R u101 Z1937 101),Z3898,Z444⟩,⟨(R u71 Z751 71),Z2367,(R Z3985 u84 84),(R u71 Z751 71)⟩,⟨(R Z1127 u94 94),(R (R u120 Z2909 120) u128 128),Z4070,(R Z1127 u94 94)⟩,⟨Z1506,Z3569,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1581,Z3665,(R u65 Z63 65)⟩,⟨Z486,Z2126,(R Z3927 u114 114),Z486⟩,⟨Z873,(R (R Z2482 u108 108) u128 128),Z4010,Z873⟩,⟨(R u57 Z1239 57),Z3183,(R (R Z4106 u100 100) u107 107),(R u57 Z1239 57)⟩⟩,⟨⟨Z158,Z1712,Z3778,Z158⟩,⟨(R Z593 u92 92),(R Z2193 u59 59),Z3950,(R Z593 u92 92)⟩,⟨Z921,(R (R Z2615 u52 52) u59 59),(R Z4029 u115 115),Z921⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3322,(R Z4132 u107 107),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1890 101),Z3861,(R u71 Z328 71)⟩,⟨Z691,Z2330,Z3970,Z691⟩,⟨Z1056,(R u120 Z2783 120),(R Z4053 u100 100),Z1056⟩,⟨Z1402,Z3458,Z1402,Z1402⟩⟩,⟨⟨Z456,(R u37 (R u7 Z1971 7) 37),Z3903,Z456⟩,⟨Z776,Z2371,(R Z3989 u84 84),Z776⟩,⟨(R u7 Z1141 7),(R u57 Z2923 57),(R Z4074 u115 115),(R u7 Z1141 7)⟩,⟨Z1510,Z3577,Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1517,Z3615,(R u65 Z19 65)⟩,⟨Z472,Z2011,Z3910,Z472⟩,⟨Z798,Z2378,(R (R Z3994 u84 84) u115 115),Z798⟩,⟨Z1182,(R (R u57 Z2929 57) u59 59),Z4086,Z1182⟩⟩,⟨⟨(R u65 Z70 65),Z1627,Z3712,(R u65 Z70 65)⟩,⟨Z499,Z2141,Z3939,Z499⟩,⟨Z880,(R u57 Z2490 57),Z4018,Z880⟩,⟨(R u57 Z1250 57),(R u64 (R u63 Z3219 63) 64),Z4114,(R u57 Z1250 57)⟩⟩,⟨⟨Z261,Z1732,Z3786,Z261⟩,⟨Z602,Z2225,(R Z3955 u115 115),Z602⟩,⟨Z973,(R u37 Z2703 37),(R (R Z4038 u91 91) u100 100),Z973⟩,⟨Z1353,Z3339,(R Z4140 u107 107),Z1353⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1898 101),Z3877,(R u71 Z362 71)⟩,⟨(R u71 Z733 71),Z2348,(R Z3975 u115 115),(R u71 Z733 71)⟩,⟨Z1098,Z2799,(R Z4059 u114 114),Z1098⟩,⟨Z1469,Z3525,Z1469,Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,Z3644,(R u65 Z25 65)⟩,⟨Z479,(R u120 Z2057 120),(R Z3915 u100 100),Z479⟩,⟨Z804,Z2382,Z4002,Z804⟩,⟨Z1210,(R u57 Z2954 57),(R Z4092 u114 114),Z1210⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3718,(R u7 (R u1 Z100 1) 7)⟩,⟨Z512,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3943 u91 91),Z512⟩,⟨Z907,(R u57 Z2503 57),(R Z4022 u100 100),Z907⟩,⟨Z1309,(R u63 Z3226 63),Z4119,Z1309⟩⟩,⟨⟨Z293,Z1822,Z3792,Z293⟩,⟨Z635,Z2232,Z3962,Z635⟩,⟨(R Z996 u52 52),Z2753,(R (R Z4042 u91 91) u107 107),(R Z996 u52 52)⟩,⟨(R Z1366 u59 59),Z3390,(R Z4147 u114 114),(R Z1366 u59 59)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 Z1932 101),Z3895,(R u1 Z389 1)⟩,⟨(R u71 Z745 71),Z2361,(R (R Z3982 u84 84) u91 91),(R u71 Z745 71)⟩,⟨(R Z1123 u94 94),(R u63 Z2824 63),(R Z4067 u100 100),(R Z1123 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3564,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 Z1566 63),Z3656,(R u65 Z33 65)⟩,⟨Z483,(R u57 Z2076 57),Z3922,Z483⟩,⟨Z864,(R (R Z2434 u107 107) u127 127),Z4007,Z864⟩,⟨(R u120 Z1223 120),(R u57 Z3112 57),(R Z4103 u100 100),(R u120 Z1223 120)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),Z3763,Z141⟩,⟨Z570,Z2183,Z3947,Z570⟩,⟨(R (R Z916 u84 84) u114 114),(R Z2564 u52 52),(R Z4026 u107 107),(R (R Z916 u84 84) u114 114)⟩,⟨Z1313,(R u64 (R u63 Z3274 63) 64),(R Z4123 u115 115),Z1313⟩⟩,⟨⟨(R u71 Z319 71),(R Z1844 u52 52),Z3840,(R u71 Z319 71)⟩,⟨Z675,Z2241,Z3966,Z675⟩,⟨(R Z1046 u5 5),Z2771,(R Z4048 u91 91),(R Z1046 u5 5)⟩,⟨Z1397,Z3436,(R Z4156 u114 114),Z1397⟩⟩,⟨⟨Z452,(R u101 Z1939 101),(R Z3899 u84 84),Z452⟩,⟨Z758,Z2368,(R Z3986 u84 84),Z758⟩,⟨(R Z1128 u94 94),(R u57 Z2916 57),(R Z4071 u107 107),(R Z1128 u94 94)⟩,⟨Z1507,Z3570,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1582,Z3670,(R u65 Z65 65)⟩,⟨Z488,Z2135,(R Z3928 u114 114),Z488⟩,⟨Z875,(R (R Z2484 u108 108) u128 128),(R Z4011 u114 114),Z875⟩,⟨(R u57 Z1242 57),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4107 u100 100),(R u57 Z1242 57)⟩⟩,⟨⟨Z160,Z1724,Z3780,Z160⟩,⟨(R (R Z595 u92 92) u108 108),(R Z2194 u59 59),Z3951,(R (R Z595 u92 92) u108 108)⟩,⟨Z922,(R (R Z2616 u52 52) u59 59),Z4032,Z922⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3328,Z4133,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1891 101),Z3868,(R u71 Z331 71)⟩,⟨(R Z699 u94 94),Z2335,Z3971,(R Z699 u94 94)⟩,⟨Z1058,Z2788,Z4055,Z1058⟩,⟨Z1405,Z3508,Z1405,Z1405⟩⟩,⟨⟨Z459,(R u37 (R u7 Z1973 7) 37),Z3904,Z459⟩,⟨Z787,Z2372,(R Z3990 u84 84),Z787⟩,⟨(R u71 Z1163 71),(R u57 Z2924 57),Z4077,(R u71 Z1163 71)⟩,⟨Z1511,Z3578,Z1511,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1518,Z3616,(R u65 Z21 65)⟩,⟨Z473,Z2022,Z3912,Z473⟩,⟨Z800,Z2379,(R Z3997 u84 84),Z800⟩,⟨Z1183,(R u57 Z2951 57),(R Z4088 u107 107),Z1183⟩⟩,⟨⟨Z88,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3713,Z88⟩,⟨Z500,Z2142,(R Z3940 u84 84),Z500⟩,⟨Z882,(R u57 Z2493 57),Z4019,Z882⟩,⟨(R u57 Z1251 57),(R u64 (R u63 Z3220 63) 64),Z4115,(R u57 Z1251 57)⟩⟩,⟨⟨Z264,(R (R Z1761 u100 100) u114 114),Z3787,Z264⟩,⟨Z605,Z2227,Z3958,Z605⟩,⟨(R Z992 u52 52),(R u101 Z2736 101),(R Z4039 u91 91),(R Z992 u52 52)⟩,⟨(R Z1363 u59 59),Z3352,(R (R Z4141 u107 107) u114 114),(R Z1363 u59 59)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1899 101),Z3879,(R u71 Z366 71)⟩,⟨(R u71 Z736 71),Z2356,Z3978,(R u71 Z736 71)⟩,⟨Z1102,(R Z2804 u114 114),(R Z4060 u115 115),Z1102⟩,⟨Z1470,Z3531,Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z1560 63),Z3645,(R u65 Z26 65)⟩,⟨Z480,(R u57 Z2067 57),(R Z3916 u100 100),Z480⟩,⟨Z811,Z2383,Z4003,Z811⟩,⟨(R u120 Z1212 120),(R u57 Z2955 57),(R Z4093 u115 115),(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1659,Z3721,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z545 u91 91) u107 107),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3944,(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z912 u84 84) u114 114),Z2548,Z4023,(R (R Z912 u84 84) u114 114)⟩,⟨Z1310,(R u63 (R Z3237 u59 59) 63),(R Z4120 u114 114),Z1310⟩⟩,⟨⟨(R Z295 u69 69),(R Z1839 u52 52),Z3830,(R Z295 u69 69)⟩,⟨(R Z647 u69 69),Z2234,(R Z3963 u91 91),(R Z647 u69 69)⟩,⟨Z1023,Z2758,(R Z4043 u91 91),Z1023⟩,⟨(R Z1367 u59 59),Z3432,(R Z4148 u115 115),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1935 101),Z3896,(R u65 Z418 65)⟩,⟨(R u71 Z748 71),Z2365,(R Z3983 u84 84),(R u71 Z748 71)⟩,⟨(R Z1124 u94 94),(R u120 (R u116 Z2898 116) 120),Z4068,(R Z1124 u94 94)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3566,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z1571 63),Z3658,(R (R u65 Z34 65) u69 69)⟩,⟨Z484,(R u57 Z2080 57),(R Z3924 u107 107),Z484⟩,⟨Z865,Z2435,Z4008,Z865⟩,⟨(R u120 Z1224 120),(R u63 (R u57 Z3118 57) 63),(R Z4104 u100 100),(R u120 Z1224 120)⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1678 1) 37),Z3775,Z155⟩,⟨Z571,Z2185,(R Z3948 u100 100),Z571⟩,⟨Z917,(R Z2565 u52 52),Z4027,Z917⟩,⟨Z1314,Z3319,Z4128,Z1314⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R Z1888 u5 5) 37),Z3841,(R u71 Z320 71)⟩,⟨Z678,(R u101 Z2311 101),Z3967,Z678⟩,⟨Z1051,Z2772,Z4050,Z1051⟩,⟨Z1399,Z3437,(R Z4160 u115 115),Z1399⟩⟩,⟨⟨Z453,(R u101 Z1940 101),(R Z3900 u84 84),Z453⟩,⟨Z770,Z2369,(R (R Z3987 u84 84) u100 100),Z770⟩,⟨(R u7 Z1135 7),(R u57 Z2917 57),Z4072,(R u7 Z1135 7)⟩,⟨Z1508,Z3572,Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1604 u91 91) u127 127),Z3707,(R u65 Z66 65)⟩,⟨Z493,Z2138,(R Z3929 u115 115),Z493⟩,⟨Z876,(R Z2485 u128 128),(R Z4012 u115 115),Z876⟩,⟨(R u57 Z1244 57),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R (R Z4108 u100 100) u114 114),(R u57 Z1244 57)⟩⟩,⟨⟨Z161,Z1726,Z3782,Z161⟩,⟨(R (R Z596 u92 92) u108 108),(R Z2195 u59 59),(R Z3952 u107 107),(R (R Z596 u92 92) u108 108)⟩,⟨Z926,(R (R Z2618 u52 52) u59 59),(R Z4034 u91 91),Z926⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3333,(R Z4134 u114 114),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1892 101),Z3873,(R u71 Z332 71)⟩,⟨(R Z701 u94 94),Z2340,(R Z3972 u107 107),(R Z701 u94 94)⟩,⟨Z1067,(R u120 Z2793 120),Z4056,Z1067⟩,⟨Z1406,Z3509,Z1406,Z1406⟩⟩,⟨⟨Z467,(R u37 (R u7 Z1974 7) 37),(R Z3905 u91 91),Z467⟩,⟨Z790,Z2374,(R (R Z3991 u84 84) u107 107),Z790⟩,⟨(R u71 Z1169 71),(R u57 Z2926 57),(R Z4079 u100 100),(R u71 Z1169 71)⟩,⟨Z1512,Z3579,Z1512,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1519,Z3619,(R u65 Z22 65)⟩,⟨Z476,Z2029,Z3913,Z476⟩,⟨Z801,Z2380,Z3999,Z801⟩,⟨Z1193,(R u57 Z2952 57),Z4090,Z1193⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1655 u92 92) u94 94) u128 128),Z3715,(R u7 (R u1 Z89 1) 7)⟩,⟨Z503,Z2143,Z3941,Z503⟩,⟨Z884,(R u57 Z2497 57),Z4020,Z884⟩,⟨(R u57 Z1253 57),(R u64 (R u63 Z3221 63) 64),(R Z4116 u107 107),(R u57 Z1253 57)⟩⟩,⟨⟨Z287,Z1773,Z3789,Z287⟩,⟨Z628,Z2228,(R Z3960 u84 84),Z628⟩,⟨(R Z994 u52 52),(R u101 Z2742 101),(R Z4040 u91 91),(R Z994 u52 52)⟩,⟨(R Z1364 u59 59),Z3384,(R (R Z4142 u107 107) u115 115),(R Z1364 u59 59)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1901 101),Z3881,(R u71 Z367 71)⟩,⟨(R u71 Z739 71),Z2358,(R Z3980 u84 84),(R u71 Z739 71)⟩,⟨Z1109,Z2806,Z4063,Z1109⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3534,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z1562 63),Z3651,(R u65 Z31 65)⟩,⟨Z481,(R u57 Z2070 57),Z3919,Z481⟩,⟨(R u65 Z843 65),(R u63 Z2388 63),(R Z4005 u100 100),(R u65 Z843 65)⟩,⟨(R u120 Z1217 120),(R u57 Z2956 57),(R Z4094 u115 115),(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1666 1) 37),Z3722,(R u71 (R u65 Z115 65) 71)⟩,⟨Z546,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3945,Z546⟩,⟨(R (R Z913 u84 84) u114 114),(R Z2562 u52 52),Z4024,(R (R Z913 u84 84) u114 114)⟩,⟨Z1311,(R u64 (R u63 Z3267 63) 64),(R Z4121 u114 114),Z1311⟩⟩,⟨⟨(R Z296 u69 69),(R Z1842 u52 52),Z3833,(R Z296 u69 69)⟩,⟨Z652,Z2236,Z3964,Z652⟩,⟨Z1025,Z2760,(R (R Z4044 u91 91) u114 114),Z1025⟩,⟨Z1395,Z3433,Z4151,Z1395⟩⟩,⟨⟨Z440,(R u101 Z1936 101),Z3897,Z440⟩,⟨(R u71 Z749 71),Z2366,(R Z3984 u84 84),(R u71 Z749 71)⟩,⟨(R Z1126 u94 94),(R u120 (R u116 Z2904 116) 120),Z4069,(R Z1126 u94 94)⟩,⟨Z1505,Z3568,Z1505,Z1505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z1572 63),Z3663,(R u1 Z43 1)⟩,⟨Z485,Z2117,Z3926,Z485⟩,⟨Z868,Z2439,(R Z4009 u107 107),Z868⟩,⟨(R u120 Z1228 120),Z3158,(R Z4105 u100 100),(R u120 Z1228 120)⟩⟩,⟨⟨Z157,(R u101 (R u65 Z1692 65) 101),Z3776,Z157⟩,⟨Z572,(R Z2191 u59 59),Z3949,Z572⟩,⟨Z919,(R Z2567 u52 52),(R Z4028 u114 114),Z919⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3321,Z4129,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1889 101),Z3854,(R u71 Z327 71)⟩,⟨Z685,Z2329,(R Z3968 u100 100),Z685⟩,⟨Z1054,(R u120 Z2781 120),Z4052,Z1054⟩,⟨Z1400,Z3439,Z1400,Z1400⟩⟩,⟨⟨Z455,(R u101 Z1941 101),Z3901,Z455⟩,⟨Z771,Z2370,(R Z3988 u84 84),Z771⟩,⟨(R u7 Z1139 7),(R u57 Z2918 57),(R Z4073 u114 114),(R u7 Z1139 7)⟩,⟨Z1509,Z3574,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1605 u91 91) u127 127),Z3708,(R u65 Z67 65)⟩,⟨Z496,Z2139,(R Z3930 u115 115),Z496⟩,⟨Z877,(R (R Z2486 u108 108) u128 128),Z4015,Z877⟩,⟨(R u57 Z1245 57),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R (R Z4109 u100 100) u115 115),(R u57 Z1245 57)⟩⟩,⟨⟨Z162,Z1727,Z3783,Z162⟩,⟨(R (R Z597 u92 92) u108 108),(R Z2196 u59 59),Z3953,(R (R Z597 u92 92) u108 108)⟩,⟨Z932,(R (R Z2619 u52 52) u59 59),(R Z4035 u91 91),Z932⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3335,(R Z4135 u115 115),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1895 101),Z3875,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z702 u94 94),Z2342,Z3973,(R Z702 u94 94)⟩,⟨(R Z1072 u69 69),(R u120 Z2794 120),(R Z4057 u107 107),(R Z1072 u69 69)⟩,⟨Z1408,Z3512,Z1408,Z1408⟩⟩,⟨⟨Z469,(R u101 (R u71 Z1988 71) 101),(R Z3906 u91 91),Z469⟩,⟨Z794,Z2375,(R Z3992 u84 84),Z794⟩,⟨(R u71 Z1172 71),(R u57 Z2927 57),(R Z4080 u100 100),(R u71 Z1172 71)⟩,⟨Z1513,Z3589,Z1513,Z1513⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1717817 ok1717817)
