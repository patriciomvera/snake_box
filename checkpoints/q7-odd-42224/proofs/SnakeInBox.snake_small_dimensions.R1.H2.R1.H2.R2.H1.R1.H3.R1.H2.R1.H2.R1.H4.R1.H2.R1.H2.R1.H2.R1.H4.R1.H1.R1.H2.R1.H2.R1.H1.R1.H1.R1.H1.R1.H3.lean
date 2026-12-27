import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1570057 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12550824099) (lf 140202699612375) (lf 3490121)) (node (lf 117108257235091) (lf 69823216672799) (lf 16040943787) (lf 125355600674856)) (node (lf 14966579351) (lf 14027399305) (lf 974899) (lf 14966579351)) (node (lf 32438613270563) (lf 6510272597) (lf 140204511576254) (lf 32438613270563))) (node (node (lf 22541129293829) (lf 1581225) (lf 6913040483) (lf 3424613)) (node (lf 118209782145171) (lf 9371810785588483047582) (lf 139104396091627) (lf 1867876)) (node (lf 123708011454623) (lf 13758931085) (lf 8523800679) (lf 123708011454623)) (node (lf 103915460059301) (lf 16846135515) (lf 3260687) (lf 103915460059301))) (node (node (lf 148437157003280) (lf 35738222026797) (lf 13134604257418382180388) (lf 3457393)) (node (lf 50031738724379) (lf 11953868503918762827780) (lf 62129856897071) (lf 139650862661696)) (node (lf 1351717) (lf 123709085524113) (lf 16980599019) (lf 1351717)) (node (lf 12819226791) (lf 123709890978005) (lf 3227943) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 1892521) (lf 3539325)) (node (lf 103914654638229) (lf 127008023060679) (lf 1657386792662171728) (lf 103914654638229)) (node (lf 56628540203047) (lf 6241820741) (lf 14020088509751603462204) (lf 56628540203047)) (node (lf 97318524526761) (lf 9298167940976811344076) (lf 3391803) (lf 97318524526761)))) (node (node (node (lf 10872832132) (lf 11437512784544503578662) (lf 1843297) (lf 3244363)) (node (lf 117108257235077) (lf 140200686117051) (lf 62129722712165) (lf 139649252048936)) (node (lf 53330676293663) (lf 1794253) (lf 811091) (lf 53330676293663)) (node (lf 10994736874783114616866) (lf 6510272537) (lf 3195139) (lf 10994736874783114616866))) (node (node (lf 84122371432581) (lf 1531963) (lf 6913024035) (lf 3359079)) (node (lf 963870386419851410) (lf 1441187619047702576) (lf 139104127639725) (lf 2080894)) (node (lf 123705863938193) (lf 1712209) (lf 7986798647) (lf 123705863938193)) (node (lf 6936768500368374268044) (lf 9224371956933029675162) (lf 3358995) (lf 6936768500368374268044))) (node (node (lf 11678236816) (lf 35738221912093) (lf 13208400242012121219142) (lf 3359091)) (node (lf 102814874558611) (lf 125907571875973) (lf 13503584176538450182190) (lf 123159664394326)) (node (lf 55528088969221) (lf 1728595) (lf 17114816731) (lf 55528088969221)) (node (lf 1450033) (lf 121510733455517) (lf 3522857) (lf 1450033))) (node (node (lf 10134659219) (lf 35738356244527) (lf 1876137) (lf 3441023)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1657386792527724592) (lf 8117414157133615890572)) (node (lf 1035923583082487970) (lf 117112149942421) (lf 1139548160517701820) (lf 1035923583082487970)) (node (lf 106114751766673) (lf 9298167940976408625308) (lf 3440961) (lf 106114751766673)))) (node (node (node (lf 78582687194285503361908741) (lf 12819292339) (lf 12986944728738600452128) (lf 3342673)) (node (lf 1237015) (lf 105015911309487) (lf 68727060930661) (lf 131952938975276)) (node (lf 35736342700049) (lf 1679437) (lf 2056403) (lf 35736342700049)) (node (lf 102815948431523) (lf 5704851481) (lf 3350935) (lf 102815948431523))) (node (node (lf 1155085) (lf 105015911211163) (lf 15504007331) (lf 3539303)) (node (lf 10268893333) (lf 12953575613) (lf 139104127590605) (lf 126456051843126)) (node (lf 7084274890716363292816) (lf 62127843385361) (lf 8389615723) (lf 7084274890716363292816)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 3408153) (lf 8707709976289488437388))) (node (node (lf 5436088337) (lf 106115557187741) (lf 13208400242012120989734) (lf 3449251)) (node (lf 51131384602653) (lf 125908377182341) (lf 140203773485287) (lf 126458870415456)) (node (lf 125905692565637) (lf 12470404365078758055954) (lf 9372081034554964132026) (lf 125905692565637)) (node (lf 35737416605737) (lf 123709890928797) (lf 3391789) (lf 35737416605737))) (node (node (lf 7748434236364146507923) (lf 69823350956087) (lf 1080990369708572840) (lf 131951596797976)) (node (lf 6375596055) (lf 4899512329) (lf 16175194289) (lf 6375596055)) (node (lf 22542605918217) (lf 120960574849172) (lf 14093884496544902529118) (lf 22542605918217)) (node (lf 1466419) (lf 69825498701855) (lf 3547567) (lf 1466419)))) (node (node (node (lf 13221666949) (lf 855784546461073558) (lf 123709958095008) (lf 3490145)) (node (lf 47832446984211) (lf 140200551866527) (lf 68727060930605) (lf 1638472)) (node (lf 88521357631641) (lf 14832771277) (lf 137454121795762) (lf 88521357631641)) (node (lf 90673421238059478307651620) (lf 6376087579) (lf 3244301) (lf 90673421238059478307651620))) (node (node (lf 95117487743109) (lf 9224227824150620029082) (lf 13134604257418382426180) (lf 3342703)) (node (lf 720660063086346376) (lf 55531042054213) (lf 1957999) (lf 123158187999296)) (node (lf 15235063971) (lf 114912724066449) (lf 8523833435) (lf 15235063971)) (node (lf 12819243183) (lf 68725987057693) (lf 3391773) (lf 12819243183))) (node (node (lf 14026940553) (lf 139100906021021) (lf 1892581) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 1630279) (lf 1144046262788374702) (lf 131956831289446)) (node (lf 56627600613411) (lf 14698602707) (lf 14020088513050675347516) (lf 56627600613411)) (node (lf 35737416572945) (lf 139103053717709) (lf 3424567) (lf 35737416572945))) (node (node (lf 15944596496389) (lf 34638576148511) (lf 16040960235) (lf 94569274638376)) (node (lf 10671579287) (lf 14027399367) (lf 958563) (lf 10671579287)) (node (lf 1333091880732508168) (lf 122060220809366) (lf 14093884494345342271550) (lf 1333091880732508168)) (node (lf 3959840787) (lf 140202833862875) (lf 3342663) (lf 3959840787))))) (node (node (node (node (lf 1204357) (lf 12550824083) (lf 1008928926708973726) (lf 3539273)) (node (lf 117108525670547) (lf 106115691405495) (lf 15772442795) (lf 126455112319016)) (node (lf 1318945) (lf 936859236700815496) (lf 1007715) (lf 1318945)) (node (lf 58827831877675) (lf 5839167561) (lf 140203706269886) (lf 58827831877675))) (node (node (lf 22541666164741) (lf 1581209) (lf 7181475939) (lf 3457381)) (node (lf 118209782210711) (lf 1581121) (lf 132507057873069) (lf 1884262)) (node (lf 88521223381137) (lf 15906611405) (lf 8523800663) (lf 88521223381137)) (node (lf 130303739125925) (lf 14832853147) (lf 3326223) (lf 130303739125925))) (node (node (lf 1302673) (lf 35738222026781) (lf 15906676933) (lf 3482023)) (node (lf 50029859659795) (lf 117111747322053) (lf 69826572574767) (lf 116561655005256)) (node (lf 55528088969251) (lf 132506252353681) (lf 16980599003) (lf 55528088969251)) (node (lf 16040452263) (lf 139103322218715) (lf 3375401) (lf 16040452263))) (node (node (lf 1812127763) (lf 864795044787617948) (lf 1974501) (lf 3359103)) (node (lf 6936696433977169445004) (lf 14362935495) (lf 1657386792662171696) (lf 6936696433977169445004)) (node (lf 10846928735012546469922) (lf 6241820693) (lf 139105000063196) (lf 10846928735012546469922)) (node (lf 106114751783085) (lf 8265136760400524181660) (lf 3522875) (lf 106114751783085)))) (node (node (node (lf 2483101701) (lf 11437512784544503578646) (lf 6510338081) (lf 3293515)) (node (lf 117108525670533) (lf 140200686117047) (lf 68727060930667) (lf 1409068)) (node (lf 35736342732825) (lf 1925325) (lf 811059) (lf 35736342732825)) (node (lf 10994736881380318601250) (lf 5839069209) (lf 3227907) (lf 10994736881380318601250))) (node (node (lf 110511187370117) (lf 94905178124558541550665770) (lf 15772459235) (lf 3408231)) (node (lf 1253401) (lf 1441187619047702560) (lf 139104396091597) (lf 102266795671606)) (node (lf 123708011454621) (lf 62127843418185) (lf 7986667575) (lf 123708011454621)) (node (lf 8707655931444491223180) (lf 1810525) (lf 3522835) (lf 8707655931444491223180))) (node (node (lf 1187857) (lf 68723839311917) (lf 13208400242012121219110) (lf 3391859)) (node (lf 120409073885339) (lf 125908377247941) (lf 140203907735787) (lf 126458199326806)) (node (lf 10773348923200854310916) (lf 5839167571) (lf 17114816699) (lf 10773348923200854310916)) (node (lf 35737416622121) (lf 139103053766813) (lf 3195179) (lf 35737416622121))) (node (node (lf 10403094675) (lf 69823350956091) (lf 1974473) (lf 3473791)) (node (lf 2214846487) (lf 4899528713) (lf 16175194349) (lf 2214846487)) (node (lf 1035927981531660455) (lf 120960574963908) (lf 139104060407996) (lf 1035927981531660455)) (node (lf 132504104607917) (lf 1826911) (lf 3473729) (lf 132504104607917)))) (node (node (node (lf 10000343173) (lf 12282388631) (lf 123710025212113) (lf 3227987)) (node (lf 30238247673875) (lf 105015911309471) (lf 62129722662989) (lf 1490998)) (node (lf 53330676293657) (lf 5167947789) (lf 2056371) (lf 53330676293657)) (node (lf 129205167038635) (lf 6510157849) (lf 3457285) (lf 129205167038635))) (node (node (lf 15944059559941) (lf 138001528610971) (lf 15772442787) (lf 3391851)) (node (lf 10805780631) (lf 12953575585) (lf 130307497500845) (lf 131953610063926)) (node (lf 2617548835) (lf 62128917192721) (lf 8389615707) (lf 2617548835)) (node (lf 7449485359) (lf 68725987057749) (lf 3424537) (lf 7449485359))) (node (node (lf 82209907429036952849055752) (lf 139101174472891) (lf 15504007367) (lf 3187075)) (node (lf 51131384569877) (lf 1026932878649892996) (lf 140203773452463) (lf 131956428636256)) (node (lf 1026913085091496068) (lf 14430150867) (lf 2072701) (lf 1026913085091496068)) (node (lf 26941055115281) (lf 139103322218701) (lf 3522861) (lf 26941055115281))) (node (node (lf 1220629) (lf 69823350956079) (lf 1925227) (lf 94568469331996)) (node (lf 10805829783) (lf 5436416009) (lf 1085498367919390896) (lf 10805829783)) (node (lf 26940786663433) (lf 1761367) (lf 14093884496544902529086) (lf 26940786663433)) (node (lf 3959873587) (lf 69825364451415) (lf 3178821) (lf 3959873587)))) (node (node (node (lf 13221798021) (lf 1581239) (lf 1013431976714698912) (lf 3514795)) (node (lf 47832447049751) (lf 140200551833775) (lf 68726792429645) (lf 1736788)) (node (lf 106113677910173) (lf 15906513101) (lf 8389566565) (lf 106113677910173)) (node (lf 90673421238059478307602444) (lf 6107586587) (lf 3162383) (lf 90673421238059478307602444))) (node (node (lf 95118293082253) (lf 9224227824150619963546) (lf 13134604257418382426148) (lf 3375473)) (node (lf 32437673631771) (lf 55530236715013) (lf 69826572574827) (lf 125357211287616)) (node (lf 11476983971) (lf 132506252353741) (lf 8523833403) (lf 11476983971)) (node (lf 11745452199) (lf 68725718556749) (lf 3178785) (lf 11745452199))) (node (node (lf 11879587985) (lf 106115557073053) (lf 15504023753) (lf 3416479)) (node (lf 88521223397525) (lf 56630687899719) (lf 1144046262788341934) (lf 138553901154406)) (node (lf 30239724216359) (lf 14430134419) (lf 14020088513050675216444) (lf 30239724216359)) (node (lf 62126769446953) (lf 121510330736797) (lf 3473719) (lf 62126769446953))) (node (node (lf 46731190542357) (lf 69823216705591) (lf 15906726115) (lf 1376296)) (node (lf 12819095707) (lf 13490512009) (lf 958515) (lf 12819095707)) (node (lf 1333091880732491784) (lf 118211594469526) (lf 140203773386943) (lf 1333091880732491784)) (node (lf 12550856883) (lf 140202833862871) (lf 3375433) (lf 12550856883))))) (node (node (node (node (lf 1335429) (lf 34638307581975) (lf 1144037465621479582) (lf 3162443)) (node (lf 86321931657349) (lf 106115691405487) (lf 9224444023324234498218) (lf 131952670539816)) (node (lf 35736342749213) (lf 876635) (lf 1007699) (lf 35736342749213)) (node (lf 58827831894059) (lf 5839167513) (lf 3162371) (lf 58827831894059))) (node (node (lf 22541666230281) (lf 1384601) (lf 6778806307) (lf 3506533)) (node (lf 819742003801809042) (lf 35738356260897) (lf 139104127639781) (lf 1966192)) (node (lf 123705863938201) (lf 14832738445) (lf 8523800631) (lf 123705863938201)) (node (lf 130304007577765) (lf 14967070931) (lf 3457297) (lf 130304007577765))) (node (node (lf 1433745) (lf 68723839311931) (lf 1062975421309026468) (lf 3506545)) (node (lf 10404368998033204142098) (lf 112713432342661) (lf 69826438291503) (lf 117661166649416)) (node (lf 55528357404707) (lf 1008921229187940496) (lf 16980598971) (lf 55528357404707)) (node (lf 16040583343) (lf 123709890977949) (lf 3408169) (lf 16040583343))) (node (node (lf 5570256915) (lf 1564735) (lf 16175112393) (lf 3383707)) (node (lf 8117414157133615939732) (lf 15436677319) (lf 13577312605488510795824) (lf 8117414157133615939732)) (node (lf 127004935774371) (lf 102762974726246480931749908) (lf 139105000063164) (lf 127004935774371)) (node (lf 132503030849709) (lf 9298167940976811344028) (lf 3375425) (lf 132503030849709)))) (node (node (node (lf 4630618117) (lf 11437512780695877238806) (lf 53332689952801) (lf 3342667)) (node (lf 702645114753925252) (lf 140200686117039) (lf 68726792478821) (lf 102266124582956)) (node (lf 35736342732817) (lf 1925339) (lf 111830139851395718072385586) (lf 35736342732817)) (node (lf 96218878664867) (lf 6510256201) (lf 3252619) (lf 96218878664867))) (node (node (lf 110511187435657) (lf 94905178124558541550665754) (lf 15369789603) (lf 3424615)) (node (lf 2214797321) (lf 1441187619047604256) (lf 139104396091565) (lf 109963377180726)) (node (lf 123705863905425) (lf 62128917192781) (lf 2056315) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 68725987057755) (lf 3211543) (lf 8707709976289488486540))) (node (node (lf 2214731785) (lf 68723839311901) (lf 13208364209366475784230) (lf 3539315)) (node (lf 981871590655615122) (lf 117111747289221) (lf 140203907735783) (lf 131955757547606)) (node (lf 95119098552483) (lf 6107603027) (lf 16846250171) (lf 95119098552483)) (node (lf 62125695688745) (lf 123709890928845) (lf 3309867) (lf 62125695688745))) (node (node (lf 10403111059) (lf 35738356211759) (lf 1974441) (lf 3539327)) (node (lf 4228128799) (lf 5436416069) (lf 132507192107217) (lf 4228128799)) (node (lf 1384489) (lf 120960574963860) (lf 2089087) (lf 1384489)) (node (lf 132503030833297) (lf 69825498701915) (lf 3506497) (lf 132503030833297)))) (node (node (node (lf 11074084997) (lf 12819292327) (lf 123709958095056) (lf 3391829)) (node (lf 30238650343447) (lf 140200551866551) (lf 62129722662957) (lf 1523770)) (node (lf 53330676293649) (lf 7315628109) (lf 1859795) (lf 53330676293649)) (node (lf 1053944579064422562) (lf 1794139) (lf 3547567) (lf 1053944579064422562))) (node (node (lf 24740957921293) (lf 7010609527555859234970) (lf 1053968771944571042) (lf 3211631)) (node (lf 88520954912905) (lf 869299194305052832) (lf 139104127393965) (lf 139650191573046)) (node (lf 87650737709102135901454371) (lf 12396644407632368042000) (lf 8389615675) (lf 87650737709102135901454371)) (node (lf 7449468971) (lf 68725987057741) (lf 3522841) (lf 7449468971))) (node (node (lf 10805715081) (lf 103916399599773) (lf 16040911047) (lf 3219847)) (node (lf 51131384569869) (lf 1026937276696404100) (lf 1144046262788374758) (lf 138553498501216)) (node (lf 1368103) (lf 14698586323) (lf 68726792364093) (lf 1368103)) (node (lf 62125695672361) (lf 123709890863261) (lf 3359031) (lf 62125695672361))) (node (node (lf 15944596496403) (lf 69823350956063) (lf 7315742763) (lf 1277980)) (node (lf 12819112095) (lf 12101424440460528091144) (lf 974965) (lf 12819112095)) (node (lf 1333091880732508196) (lf 52232641372183) (lf 14093884496544902398014) (lf 1333091880732508196)) (node (lf 3691405347) (lf 69825364418591) (lf 3227973) (lf 3691405347)))) (node (node (node (lf 7231862348606289805445) (lf 1499305) (lf 123709957996704) (lf 3375461)) (node (lf 10256777031044749778962) (lf 140200551833759) (lf 68726792429613) (lf 1753174)) (node (lf 123705863954589) (lf 14832738501) (lf 8389566549) (lf 123705863954589)) (node (lf 97318390292645) (lf 14967087323) (lf 3211535) (lf 97318390292645))) (node (node (lf 95118293049477) (lf 9224218816401005428890) (lf 13134568224772871192612) (lf 3408241)) (node (lf 32437539397651) (lf 55531042086981) (lf 62129856929839) (lf 126456722931776)) (node (lf 15235113123) (lf 123709085556881) (lf 8255135803) (lf 15235113123)) (node (lf 12819226795) (lf 68725718556701) (lf 3359011) (lf 12819226795))) (node (node (lf 14027071633) (lf 139101174472877) (lf 1974503) (lf 3441021)) (node (lf 121506840682651) (lf 179226167279687) (lf 1974385) (lf 138554572243056)) (node (lf 56628003282983) (lf 981902380739747986) (lf 14020088513050138345532) (lf 56628003282983)) (node (lf 62125695639569) (lf 139103053717661) (lf 3522871) (lf 62125695639569))) (node (node (lf 46730922074117) (lf 69823216705567) (lf 15906726059) (lf 117659019165736)) (node (lf 14966579355) (lf 14027399365) (lf 1007735) (lf 14966579355)) (node (lf 11879653543) (lf 122060220711062) (lf 140204511707358) (lf 11879653543)) (node (lf 12282388643) (lf 123710025162911) (lf 3408201) (lf 12282388643))))) (node (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 1144036915530088606) (lf 3195211)) (node (lf 117108525703317) (lf 106115691405471) (lf 1941613) (lf 138549740404776)) (node (lf 35736342749209) (lf 181426532859980) (lf 1007667) (lf 35736342749209)) (node (lf 10994520702001000833058) (lf 6510272585) (lf 3187075) (lf 10994520702001000833058))) (node (node (lf 40134926082057) (lf 105565331456152) (lf 7181492323) (lf 3539301)) (node (lf 963857191877664914) (lf 11806208975238779502624) (lf 130307900350637) (lf 2064508)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 7986798679) (lf 106113677893777)) (node (lf 130303739076749) (lf 14967070875) (lf 3490065) (lf 130303739076749))) (node (node (lf 1433759) (lf 68723570860061) (lf 1892455) (lf 3539313)) (node (lf 102815008792731) (lf 117111478853765) (lf 13503521126143666995246) (lf 123158724870216)) (node (lf 55528357437477) (lf 1080978823225868432) (lf 17114816747) (lf 55528357437477)) (node (lf 8781505959783715651750) (lf 139103053766869) (lf 3424553) (lf 8781505959783715651750))) (node (node (lf 82814444134824463330082835) (lf 35738356244535) (lf 1876169) (lf 3408255)) (node (lf 8117414157133615939724) (lf 15436792007) (lf 1657386792661942320) (lf 8117414157133615939724)) (node (lf 127005875298467) (lf 121510330785989) (lf 139104999932092) (lf 127005875298467)) (node (lf 97318390276241) (lf 9298154428528259072156) (lf 3408193) (lf 97318390276241)))) (node (node (node (lf 4630814725) (lf 11437512784544503480342) (lf 6510223393) (lf 3178833)) (node (lf 954846693886673028) (lf 140200686117023) (lf 59930565189677) (lf 123156845821996)) (node (lf 53330676293661) (lf 15705260236) (lf 2056419) (lf 53330676293661)) (node (lf 102816082665643) (lf 6510256153) (lf 3293443) (lf 102816082665643))) (node (node (lf 756688309946753156) (lf 105015911276699) (lf 15772475619) (lf 3457383)) (node (lf 10330320810210796666888) (lf 1441187618913386528) (lf 132507057627309) (lf 125356540198966)) (node (lf 123708011454609) (lf 62128917192777) (lf 8523849851) (lf 123708011454609)) (node (lf 8707709974640019669132) (lf 68725718605909) (lf 3277079) (lf 8707709974640019669132))) (node (node (lf 3288604689) (lf 106115557187757) (lf 13208400238163494748198) (lf 3252619)) (node (lf 1286173) (lf 125907840311429) (lf 140203907735727) (lf 138552827412566)) (node (lf 125905692565667) (lf 5704933395) (lf 16846119099) (lf 125905692565667)) (node (lf 62126769446959) (lf 139103322218709) (lf 3326251) (lf 62126769446959))) (node (node (lf 12013723795) (lf 35738356211743) (lf 1646761) (lf 1245208)) (node (lf 6375612447) (lf 44535120437257) (lf 16175194321) (lf 6375612447)) (node (lf 26940786663461) (lf 117112082825364) (lf 69827243663455) (lf 26940786663461)) (node (lf 8855301943827497287824) (lf 69825498701911) (lf 3522881) (lf 8855301943827497287824)))) (node (node (node (lf 13221601413) (lf 12819292311) (lf 1013431976714698912) (lf 3318163)) (node (lf 47832447000599) (lf 140200551866543) (lf 68727060930637) (lf 1572928)) (node (lf 87046200935750735069642768) (lf 14027432133) (lf 1728691) (lf 87046200935750735069642768)) (node (lf 1417261) (lf 6376104027) (lf 3178765) (lf 1417261))) (node (node (lf 9887797121270329483268) (lf 9224227824150620029098) (lf 1876069) (lf 3285391)) (node (lf 10268876937) (lf 1613893) (lf 8855504637150434525356) (lf 105565599039546)) (node (lf 11208532131) (lf 123709085556937) (lf 8523833451) (lf 11208532131)) (node (lf 11879702695) (lf 53332555702301) (lf 3195163) (lf 11879702695))) (node (node (lf 11879456905) (lf 139100906021037) (lf 1071983720075411622) (lf 3375485)) (node (lf 85837127663781805736280084) (lf 1026937276964839556) (lf 1080995317913796782) (lf 139653278580836)) (node (lf 30239321546787) (lf 14295916691) (lf 14020088513050675347548) (lf 30239321546787)) (node (lf 62126769446957) (lf 139103322218653) (lf 3408183) (lf 62126769446957))) (node (node (lf 46730922074131) (lf 34638576148527) (lf 109412288176133265261609002) (lf 123155772080156)) (node (lf 14966595743) (lf 13490512069) (lf 1007733) (lf 14966595743)) (node (lf 1333088032240467976) (lf 122060220809414) (lf 14093884496544365527102) (lf 1333088032240467976)) (node (lf 3691405331) (lf 123710025195735) (lf 3227975) (lf 3691405331)))) (node (node (node (lf 1122313) (lf 1499289) (lf 123709823778976) (lf 3391845)) (node (lf 118207768879251) (lf 7084410014100092207262) (lf 59930162339885) (lf 1835104)) (node (lf 123705863954585) (lf 15906480325) (lf 7852564565) (lf 123705863954585)) (node (lf 130304007577771) (lf 14832853203) (lf 3244303) (lf 130304007577771))) (node (node (lf 112711552966797) (lf 1548349) (lf 13134604253569890156580) (lf 3441009)) (node (lf 50029725442067) (lf 55531042021381) (lf 69826572574823) (lf 131954281152576)) (node (lf 8338730055520019054755) (lf 132505178579089) (lf 17114833147) (lf 8338730055520019054755)) (node (lf 16040452267) (lf 68725718491165) (lf 3195173) (lf 16040452267))) (node (node (lf 14027202705) (lf 139101174472861) (lf 1892553) (lf 3473789)) (node (lf 121506572230805) (lf 179227241136199) (lf 62129856716849) (lf 139654889193596)) (node (lf 56628540153895) (lf 1744981) (lf 114852565098911132447113276) (lf 56628540153895)) (node (lf 62126769446929) (lf 139103053652125) (lf 3359035) (lf 62126769446929))) (node (node (lf 86321931657363) (lf 69823216672815) (lf 16040943843) (lf 123156577386536)) (node (lf 12819095703) (lf 13490495625) (lf 974947) (lf 12819095703)) (node (lf 32438747504683) (lf 999917328870719638) (lf 140204511707326) (lf 32438747504683)) (node (lf 12282388627) (lf 140202833862815) (lf 3424585) (lf 12282388627))))))
set_option maxRecDepth 524288 in
private def p1570057 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d36291874c8fdb148425f85728fd714a43f4c15f0842113a3edc02702f5074e0118176806b074c01a819a8d231f6c34847e787221a623f2c38f0d351f8e292815b0986082438985728fc312543c547df83b61a923eec32d0e55000600085cd03111f6e255830e8f1314541bb47858baa1e023b0c1d10f091c1e38d85728ccb159c32dc56b0a82150c25a830e8cab0a8c113464d82b6195213bc2770c9919560ab87a48bf3075427442df8bf20b7a329c1470a3e1e22328c14702f5193e29282088c9b07cc0ad817f041213f4115464b81f201b405446438a220db2320c2550e0d18ce268842f090907860f381e08c5f06442e7830e8c370d04030442b8856146230bc0c7052608d2309c1fb052a07a62a5823683c7093c0f181e90c170a1402480c70469181e100823c8c0314441b745ff835a128c18745f784aa1d82183c617060d000630b800086a3193c1a845c18c9e17022f8c64f0bed178632a86068b1319542c440418ca60102033c5f100cd17262f885c88ba717c42e945bd8ca217fa2cfc65b0b3d11de32d84768b57196c2f045938c36164a2d4c61b0c01014e32180528023190c00845a78c8619022d2c6430c5d04d633281348b3719942cd450d8c9a14322cfc64b0a1911de319847686a3184c1a843078c160c1a09ac5bd0269019e2d580668b3716a403340538b4a014a2c9c5a700a501062cd80408b1f167c02040118b260042000c58f00011d860fd87608f17147c3c54799879a1e620b0c52902c11d660fd87588ecb07cc3b2477781be1dda3ecc4bf0faf108422547d587f6106211dc23b008116262c480008bc717c42f145df8cca177a07ac05b01e91f4e2a782388c93199432441e583da079402447d1832208da2e7c54d046d0a1e0c48307050e173a1d0c3a1073a16023e7c323064a06b23e5c1fb04aa1f2a3e6c1fb0f9715340c982368f930c6419184f28f8f0fd41f9872a8b7701042cd86530b7518de268857e8b7f14bc2ad45a18caa16fa289c2e106f908ee31b85a0846b08ec289823487470e841d182388f8b00ec07147c3851e01240f182b48f8311e4187439f873e0e741bb47bf85360a7402443e786160f9a1f4c32f09d10f961f4830907c91ef604883788f7702441f583788f7305340c881a88f6f064409f47b58a5e15d23d9c03b024603a22c2c6530b0a00022fac64f0be91ec621885188f5f144c108857e816b0dec1be8359080900be02a8013016a00ba3d6c6fb0b851eae1dc855a8c1b1834183476389f61d8a3d4c4210efa1e4421d47a787ba0db23d2c095012616623bfc2450efd1e3e15c878e8f4715643d0c72109d11e7e04b852b04151e7616d844e8f3707a40f180488e6f155c311c7370c4516d628d84910ab116ce32885b28b2b16542da459d8b3a01023ccc511083e0c5c1b547978bd217643c04795807e06ba307c0410c1e194c2cd46f78dee05ea2e3c6510b8d1bde37b85c68f27090c3c946098c120c1a3c9c10b05551e4630f85c48f1f108421c478d8a7e1aa23c5c2b908811e26210849508751e1e12e856a8f0b0904154478382b609dc10447818a52057c104477f8a6a099c2ac86ff05511ce628d87388efb057c0ba477b82be05da3bcc1130e4a15623bbc06b074603323bac51106d615042a1877385960c3a3b8c3f706b20dda3b7c271055118162ea8656811302241b745878b0e1814183476d897e0fbc2bb476b8a5e156226cc47909b207140df82368ed3149413884bf0dc515e607e83a7080915de2bc84fd0aed1d9e28085070ae91d96292827b04151d8e283855a8ec31d64024875f818e0a4c11c4759831e1d623aec4bf09c11d6e39a84e88c0f181c1834759852208da3abc297053201223aac3fb0b011d4e28883788ea3064411e474f810e0f742c8c35306d90a1e2c8860c850b0a14143474d87de15d20f0c1e100911d2e12c85668e93021c05c47478a82150c187474587ba097c2b3472d8e36195a147c28d051e0122314c72d0c511d0e101820100111d0634d851f0d4116e632d85b88263105420f80f702611cfe18f831d0ac51cf629f85628e770b841bd47398a5e12742ac47378c86197a143c287009103d60dc80f500911cd631e861f8cb6187a399c4ad0ac916de32a85b68ba3196c2e847018e02187a2e5c6550b95188632886208e6317542e1472f81fa0332396c6650c751cae02083070b3a1954303472987a20db2393c3cf06d91c9637f82ae8c33186c30c472386a60dea390c6590c791c7e27185710e1f1c6c31d46638e1e198a316c6510c5917762ca85dc8e3b187438dc6650cc51c6631686510cd11c5e07c806d01491c5608582ae8e2719a42ecc6510bb11c461aa85188e1f19942f2470d86a60dda385c3bd0ab51926324850c8e130eac2ab4707807606c22fcc5f90b4701042c885a28e0b00ec02447038dfe0aaa380c65b0bcd1bfe2f386598cb6196237ec61d0df7199431446f98bca175633285d48def19442f44599800201042c486550b39163606c80d7006e02f42cc858b800216342c546f58c86188a2f7c5950bdd1bce145829504c5185632d86148de30f4c18746ef8086011414f46ed80020c1c2c5864f0c111bae1e7856287cf0c341f346e984aa08c40d646e78a920c3a372c129023a0122371c15f0896142c10444c187be0c3a0b0c1610982112a370c1d70551) (q (ReplayFast.packedGroup 6 0x1f4431782350a8a18041ed803f018e021c1b582b7063e0b2c3ca81ad028205340f2879b0d2e1a9c33d866f0d4a23c42e288650d3123c6459861f0d4223be248844091db19bc1c9869891d70b0c1ed836a91d30b1c045836e91cf14fc3a8c5650646159a327c27b0c9d1d0e12a80cb0a9e1d0c3a841e9851207a239ac4bf0e6923961eb878d0acd181e2a6860691c7153c06582388b9f11f42e741278aca049c1e5886c9107220c2f248dd89361caa2ddc8dd0fe9045e2dd811691c31e443c548df84ca099c2c0854b0d29233e210852502be113c318862d0bba19a43dbc7670f0104061008431029a1eda001c3530e1a21f40808561000602920cec04503391c8628f8720851b1524146472786a61c9a146c30d05191b8e29486e28e3f148438f46f58a361bd2305c515119d03e628d80f884a30944305462f840218ba420c51b10810eee28e83ba914f146c45346b790c21ada46ec2450d4d1a4641086908c67151c319461b8076186a46dc1db02e923663cf850d8bba143246bc5c902e923560c9823c8c0b12a42b243e78a6a099c30241a3879a0c3a0d0c8c30d31067626b82e50682107420a812907cd00e613084a90ad5005601c8003003600540d0819d034608e4030832701ba0332387c70f0aed21661f783ed10b1234e32c855691a3020c0044195832a06aa467c36b06da00640348008919b0ecc34d48cb8e9a1a72464c70d0ff2231e184839d118b1644429836a91870e1c34e479d88421e7218ac51b114e0c52460c2b90a3e10fa45fc54b052a15fa439c4b910e51e3e28f878e9177146c1d988bb0f1d22f61ed83c9061d22ee31184f68ac30dbc1b6831d05a5157623f851889ef158427b855c8c5318a427140a78d4622c4350406d80da029a390c4910766138c39085569173148413984c50ae522de2978491112522d628d84911089227e28d889e85af0c7c16b489f8922227c45848b38a361a82458c51b092222be210843a81f3124429785570a4212fc32b86fb0fad029e07c80a6830b18240c2858e915b0fe42a485808c0b07cc12287810c0a156a0a9c003000e054a455c52f0f5521561a983cf10a922a60de81c1027d229e298848d0ab12296284843891170ec444545858b0a17cc160412787be12ac2b4411b824e046c024428d873a0e84146857c8e5b1cb42b948a382260aba42dc85b1143118423782e4913f188c3b5459982b6055c2cc489d8202029244dc3fb06ee0df4288835b014a03fc2c0489986a61c34391887d02020db41ce8404901f203c2b9407d82f21cc4107407780ee01f42c44897815e01d42c5489580e602ba449c7ed097e203a448c08706e1223e32c85c4911b1c6c3f6488b8a66156a18ac55b0ab20c541d686088f4313a43d087a30c8e0eb41da85310bde0aa4157826f04da0454395488983b2045415747a18f421582443c27304ea1caa442c4c309761caa441c71b0f692206041808b00111546184830b0862154428c487f84960aa243ec37b06ee040403480a490f70d4c1b54879885e146243bc3c706d91f7619987dc90eb0b6c224487387d615f2438c32f09cd1a3624a84e28ccb1994346486f82260ab2146c28d09ad21b6250830e8de315ac2a185410de121ae41a84e2908f175437d884690d314fc28c46f98f021be41564867879e159a432c1db0fb51bde37b82ae84df09bc431c109055521861228694906b169c2f546b7906a1ada0e1c1c1038615fa3e8c2010fa1217e10180c90471217622e846b05c9216e1fd837706fa14441ad8755043a03fc052485985ba17c430448578b4a176a42ac36b06da214e00c82d28c03180418e8642891f141c2b94423891e108a0fec1fd03fe0022428c14703aa12543d4484f83ea07dc2c44785828e1df43d485c309f61e12426c51506dd18362ab85310a661832425c7250ac1212629784bf0a4215c4387c70f09c1211e294815f089612e440e8208908b1dac421c72109c51bd6420849d0dea197c2ac45238a460fbc2b847798a3612443bc4841893a200a12dc67504b61a2a38ac1db0e2920fe34c883d88be1a8a3fbc1f304f61e0438987f68ef314d412281db0ef120ee0e887788847108c401434f83f20d3c2cf478383e61e0a13cc1f3012a09e241cc4cb0a8e15f20e5c1cb04e60aa241bc5cb0b3920d61228696904f209c115483383e61e02418c1d902220aba1ddc3bb092e155a40cc425103119e60eb8678905f0824326820a905b008c0a4817a905700f400e482982f604cc0bc427984f2082a413c1f90b15183e3078334904b0fac2ba482382260aaa410c4b5103f12a4187481d84ca15fa40dc28104fe167240cc14308751fbe27487ef0666167240bc243021e0aaa005c175001605e225ec5890b16167425e86088ec309ac3b044298852113a134c1cb04d20aa213ec53b01e209f2076c0ed01de15d23f7c4e909c60cb43f7481584d61fda409c4bf0a4215c2244c4bb0912138a13ec27d0ae91c7e25f871e9023011c02181ee901f1c3c27145978b0e165a3fcc7f906f5203613982750b1d202e1c2869c901312c4252830e900f124c27448058a7609ac3a64803828e10ea400c069014d1ffe35187fd88be1f9a33bc113021619da3fdc69f0652107a39ac73509c51fe6051840506ed1fde29d87ec8feb14ec13587f38552198c3f647f18652106a3f7c4bb0bc1) (ReplayFast.packedGroup 6 0x146c104820f0d52076c40784c306ba22142ce85a3075e213c306888f00150d7607580f111060ab218ec255000a1d0c0c88101029e1a8216ac1010322095416a81ae809b04dc09c804c82cf09540c88617063a0794100843102ce04fc09c80dd000a1d0c080814f0d421a94026867a863b09540028743032204040a788f1003e064412a81ad040210c40b3813f0282037435086a5063a19ea09cc01f0446117c34d87e70cdd013622f8101003e069c0a08139029a095400287430322053c3a082d5034a23c418e84870aa60804003804d0a9608dc14b875706ce0d7404780e90dca23b21aec12306ba1f5434c869f06d30e3434d435d800e0d743d843678f9e0f8418784790afa115c1fd82e2809b1a5c34d87df0d261aa434c852f0a4a09c43c5880f0c3a189c31084c309761c6c2f785c90cba1ed4156817b0aae0eec0778397009a1caa18ec4870436117c34b869b0d321e2c31385c910ca0bf610f866e85ab007c12a81910202069c0d6845d05aa1a94248869b0392111c0a68141043e117c41f88e10fb50b5622e82d50d490b9e0c8810104aa06b40028743061e18bc319831c85ab069c2488191020209540d681c9088e007c0028743029e1d040a082010d260b9c2b6854b0c6608dc18782650eae0c4402f82d50a0e13f428185330a6210ec2f0861d0c4218d42ea863f0412138c0ad84c885ab117c34d84910e820b5434c83270f160eac39b42e78322040412a81ad03c6053422e88110392111c00f80050e86053c3a08141034e0c74354862f0a5e124418886970d361aa4349883f04e214943c5880f0c3a189c310871b0bde172432e87b5055a05ec2ab80ef072e013444241a7800a1d0c0d388210d4d085619180e683cf142c27f8208834f069c35341e18f7615d20d3c2550a8a15920d0c69902fb0e4c34f4165810e1eca080c0050e86095401f81a70c5d03760b2810081b707843dc40598d5214bc3f688930cce076c30f88b10d75007e1008191000a1d0c12a88f311ea068446585150a2208dc11e8265034e03ec0a7817d03ce050417381ad090e117c00f80dd01b60dc415b82b300b20bf42038415088a1aa202cc757052a048c113401f842a007c0c8820104aa06844658511046e069c0f381410a2a05f413288ff00b21d5c1448909005a19ec1b486a480b300143a1820111e623d40d088cb0a22064412a823711fe08f407d81a7029e14540be81e702820b9c0d6821500b20994203828506ce19fc33e86810d0e1a14344868311ee1c744584367834200143a1820111e623d446585110322095411b88ff047a03ec0d3814f0a2a05f40f3814105ce06b410a8059080e0a1400f848704ca0d9c14181410d52129c36786cd0d9614bc20b87ec894f1a9c352852f082e23dc3f686d0882f19b433385c90c3e1a8c0bb88b102be1aba1b3c3670d390a161e8841680b30164142436784ca0d9c353864b06d31a5c0ed817b0b8e17a447d4367843e0d9a10ac2550342232c10081910a2208dc0d3821511ea08f407d82e7035a121c0f38137028214540be80050e86053c13288ff11e60b2c194831b061e11e417c8457050a186c25386130506087c34e836909661b5436f86db0db912ce259864b8da61afc36c867102261b5a259c4b30d721b0438786bc8967076c274863b0d3e1aa438d88f6894f09943258749094e0a2433d86a50d2e076c34f84e9106a12ca253c6a9094e1b5436e86cf0db71b6c387c3ef097e1c3a253c69d0d3e14bc3a6866b0b4e1a8c3ae86a486d319fc33e86870d0a1a2434183ef10910a1624382850bee0d9e482869685cf03d40dc804900ae017c10a82cb8606117c17341e784aa232c28a82010322144411b81a702fa08f407d88f5035222a409f80f503c6012402b81e6842b0da41b380e883cf08543258749044d05f60c88201029a1ee40be813e8343064412a8201059614542888237047a069c07d81a1029a1ee40f388a90091068612a80050e86064410081a10596144411b81a7029e23fc28a83d111ea24244838470829f053c25381ae92130f4414b82950dca03a40438289044d241e1008191046e08f407d8407120e03d40dc841700be0122483c191040206b40d4813709b124163ef89038d4e22cc35086930cf61ea4351490181f603d40dc804900ae02e410b864a91ff08040c88255046e08f407d81a7000a1d0c47ec1e511e1068647a81a10d3d1f7e3ef867a91f712cc34f47db8cde1a643ed867a91db23b434f48f98d3a23de297874c91eb0d4c46544b391ea0ab2253c4a7096523d6089866e89b3146426c845706a60b8a0d3c191000a1d0c12a8201007e00ec18782850eae10cc303854d01f617dc15088a9038a069c24246d78d4a076c15685e50bce1c6c30f876d11621b5a479c0050e8609542a283dd104215a2478c1ad095e17fa259c4b3061d232e002874304020b2c475830f08661c162a685188c031c6c2b0c6a50fda1a8a222c69f0d4e22cc29786a10882187438d88ca863b06e40f182a081bf0dac06f836e85970644002874304aa0804300831d029e10b4454844505960c3c2538607035e03ec3824445885a053c1b5844507b6129c187431d8c020644002874304aa158418e836b07b6037c303830e863b064412a8201000a0b4c18f831d06421e540d6813901ea039c11985188c030644002874304aa))) (q (ReplayFast.packedGroup 6 0x1a2a173c69504821a2a168c8610d4d07fe03f84da81fb205c331880480e307fc1ad80a105ce01c207bc54110f102d605a837d01fa03dc07140b9819201c2014c0850052048c05c408985a20222299c5470c6d14c6042882a8a1f048c0244303821e1c941814501832618ca27fc2570ac913f640f868e830b14fc2bf40bb89fa1404116822b017a030405d858b030913d61ee889089b7021400444d590861562264c1db10e1115e268842f08ad12c643e836e894f0f2c2b3448586a623aa222c3d909621cf2166c3db059901a6034808c833b0674024444389ba15942b384eb09421a441ce857c882f14fc2be440f83ae228a1d1c3cf05050e5e1d5837086cf0fec1bb400386a6000c1bd435d8886158a191c3ab0b210c7644e8376860713f427a87aa85cf15e41bc42cd81160b341b842d787460c3a16ac36b00320db2141c36b06da1cfc429425189fe13d424a880284671e4421f4215910216420f4c5450ad1078e218851505c21cec38687f9073a182a0a7c14f055906e62e0880c836f075c24c8844835b076c15441a78b3208320c8c24d0e2905ae0af87d882cf14bc31d863d0e3619642b883970ab5053e41a84e6829b092c37a413f8f12115a09cc1150b4504de0af8206820307cc32740dd8c3e1e3a06dc76f016f1bfc3b5409383ee024c10640a787ae159a047c32f0eb50166125887f0dfe1ce2026c05701ba19ec02b8167027204fc12a831d05aa12bc34986a50d2e013413282710fa2152c3544057834e09540c880570c26040409f8617018e029c0028743029e007c09b819104aa001408080570c26185c06d813f018e029c00f830b09aa02dc02c82650fa2143c1008007028206bc0db832300b603a410f808e826f1d040e481368237046c35041378d421a9408dc6a30d52124407ac735115d029e12a8191020204fc02b8617018e016413287d10a5a0c2c30984d5034e007c0028743029e08040d487cf026e08640e380f501d21b940c881a90e8205040d684870d4a029c466869e814f155c32e8621014d03d600280070162023a063c1e5095e06b202cc2550202064402b861701b6184c09f830b034e00143a1814f09aa02dc06380590d4a039e24886a0818f09540a086a50352072425340598cf6016422286a4816f0a0c05b40598d7a016435f4057827e0c2c0d3801f04aa00143a181910202053c100805703c607a40d681a9090e12bc0a084d5016e099406386b306ba1aba063c7410d421a9435186a9097e22bc294852f0e0e187205bc19104aa04040f181a9026e04fc0d6831b0f9e007c0028007038e094408d806101d202dc0474057827e09540c8810100ae039c0b580f50372053406d81af018e08520dcc0570cf505ae3dc867a81cf015c12a8191020208d4063816a80af064412a80570372039c11a80c703ca1a920dcc057027e09540c88101037206b2073c057027e09540c8810101ce06bc0dcc4af0d49039e07a81c904ca015c09f8311034e007c12a80050e860644080814f02821a9447f852d0a9608cc07383d50d3e05b42a989030d461a4c34d86a10d521234290842102be1df42e186fb0e36113c2ba838d10b1069607180c703c9015e0d38255000a1d0c0c88101029e06e40d286a303b61a8434980570d5209c445b405784aa00143a181910202053c0dc86a30402069435086930a52057c00f8421027e05040d7831b06460b5c243816d09ba06a440881db0a9608dc11e826501ea1d5c074805706ce1a7c20b869906060b6422786310df617bc31d82ad081e13a20dcc01f04aa00143a181910202053c3a081a70d2e076c298413f834e007c12a80050e860644080814f061e18bc21986070a9a031c09f81af035a12140a081c903ca06e43a084c905ce136c30986a50a631a84351869309221ea2173c13f032209540028743061e181c063816705cd13260c88255000a1d0c1878607018e04040b5c0db0cf504fe0808191027e05ac0d2c255028206a40f1869682d704fc34b816b000a1d0c2438255020206443178265034e007c0a7820103d204e40d244b3876603e21aec6b10d6a22c4297888d0c3906963508741034a22bc35141a58c3a1c6c35186a90a5e1fb20b5c0050e860c3c25186a4827f00143a1830f09461a940028743061e095408081910c0e031c06d867b034e00143a1830f04aa04040c88607018e036c31782650866053c10081db034a0d7409f88a902d6184c253c6a30d4222dc354444585460164351435d84aa04040c880050e860c3c30380c701b6053c25181a5034e0a8c243862f04ca154c0a086a300b2184c48241a5800a1d0c18784a304aa18bc132804d834a08040c882550a9608dc3ab8101063a00143a1843106ba01340d4813f047a0a6400f815500be016c223883f082f1a6c0ed8417071a1a7a20bc36701d20c8c18784790afa0fec34e89010a5619bc013809700f90d9e3bb841e841f107c34f4207841e1404103435d82ce1a4a0d2c31d0272037421881010322095410081a5009a06de0d4813f036e07ba0d2c00504aa1d0c0c88101003e069c18e816702720804022804305421f44317852d0622069402681a8834b012c21881a5027e0554349849103b6146c1ae85d70bb617542ec86590b4e1794334855709c60ab435484890a4a130c2ba80ed072e1caa1aec69b06ba1494354435d8922) (q (ReplayFast.packedGroup 6 0x9c400f4053843e1a4c1388353003e17942ea871b0d4e1ed41f583790122082c27d813f0ce9007e35382e10ce9006e019821f0d2609c404d86a70036179438d88f8803700cc10f802b0d2609c404d86a70a5e033c078801b0d2a091413482a90b8207640f982710d3a04341f7859d0cda102c2db85cb0bba178c0ab8765045608b404c8052803714bc34e868b11ee19b433385dd0cb2006c27d88b30f021a0a00dc01f04aa021c062836d06de0eac1ed83c9117a155c2a68193090e18dc004803d003606ba062c01f04aa021c28b851106aa0d5c0408009059a00f41878193047a240437481a9090e006c1cb85568137087c01580330d2609c404383530b220f6c1e4830f0d4e026c2f285d50e360fc405cc7b50d460fac21785af02a214640f9854d0d29026e043859107920f6c1878473075609c4078868b01360aa415581cb0392076c3ef81090c7202e434a80c508c622ca062c52f04e20f9c2ad84c70e5902e605c8255003e064c004803d0bfd026e297808706a60dbc138823f10c202e400f854d03260024044803d003622cc0d7848708f6155c28c865703e20542040c01f04aa145c288835506ae002411b82cd03260c3a029c0c5060a0622019c67b010200ac10f80330d2a08ec029869d01fa19d2029c6950c3a0d54086866d0bde1d8434588210add00ce34e869307de09c407b81390cea17942f585ed021e175438d82fb0c321d9c3a685770cfe082410585370a72130c0ed81570132026c3ee8411076e2214304858b0066014a07bc6930a8a187427a83dd04b203dc28a851706aa049c2b486a510120c7c32184b70d46173c23e823d01f60a840e0845f09b102d611b80b50479045618f84b681ef18742b7835510410206015874f06a6087c349867504e2043c09c85e50bda175438d83f10c321a8c33f81150d320cbc07b859105aa020400483810d2a078629d81e10ec903de1a983ab078e0f64208830f07d616bc07b4139827219d21f8c5d505f61eec09b43818862080428742e1821e093415541518baa1c6c10587bb0f6904fe08783b90989045639d82e1027d03362d2845080571a5c33d802b0c6a1a6c08a83ef07d6043c066838104e21a8c34e87df055a17940a8864a870309c404e86a4822b1a6c33180cd88d6192a05ac0fb0199027628180b50a0e1e02015c6750d36045431a802b07de1a741c086a5013a0fb622e86a2813b0e041f883eb04e202ac353852f07661474352864b05d21194350809d0bae176c32c85a50aae1fa4246849b10b10e061f883ed04e2076c353852f0766147405a86830d42124439085570986197c2d387ee816b12fc3f685030e321b8a015c3810c6a0454015864e810b117c34c402b84e2057c17d85e50cae00ac205869501721a9c350874107661ed407885bf119e19b4345823f05b21774026813700120244042803d0169102e29d81010e2615d2015c27105f6195c2f284470d4e0ecc28e87b507ce03c42df866d0d2a08fc2ee80b9026e1a2c048804d0012021401e802b05ca02d208ac69b0c6a19c43408695022a07cc138840b0baa17943b082610d161304352440b8f0219fa08ac3ef0d3a1a540f982710a761f8c0ed83f107da102c22d85db0baa17642d385e50cd20ab42b98115081a12ec35088070e55116e3fb876501220fac35185130c95102e34a87f703b60fac138845b081619ca22dc45b0d4519ce33986948d0319c431a827104b2151409386a50d02140c327468184b2151409386810c9d102e2ea85e508160ab2281c5d90cd2176c2d2815f0a061fb2341c4590d451a063528271088e1e043b485070c5a19a42b046738eca02441be845905c919c631a86710ce61a5233fc6a30cfb1174352467384e214ec2ba866d0bba07cc3c0864e8ce318d412c8545024e198e33186a487030e0434e46638c86193e1c6883e8c970e3434c464384e212fc2bb866d0cd617742d287688c6f080c06488d5061d18d610f86928c5f063c02445e182be1f5a2d6c15f0201123e247820880a70084029409d8842057c1b98781026e07dc048809d06fa16b416c884f089e1bf415fc149057d054638d85d502a116be0f885170f7a082a0a8c2e10a2604fe04882070416055428387670ae60fac25c813e805700ac0a840b980fe02e2298c15f0f3909260a387e10e02074412482a88897109c22544c5849a131209cc10f102e0ab41558695047e15142f087330fbd04260848138898b1c0c2df4017802e0b4a05cc203013e02e20fac203017103c60e8887e80171bec2ea827102be1e0417d81370dc607d40fb80f1098a02742d685af00161622093c1270acd0986130868a857f0afc21f42fb8baa1c6c3db423b84e209ac355400b8476076400540b986b602e2164c2fb05c9054616481510a61187604387a68c37095c345456f810e15ba30bc1db0fe9043634a88050d3904160e5810505560434157460d884221022b7c3dd04c2190c2b4450f8a8a146209dc1fb0275090e121867482330464287450586921414412837e8a07140c2b7844a89831ccc25685410a8613042b544ff8a8a13fa0b4c2a90556076408b413b827605a2305c0c90f8a012209dc219027608da2f0c5e10c0f1a2c0ddc2490ce905a610c8237037605a22f0c2a9055607440878672821b07644064105820a04342c745c184ea218a26dc6a70496) (ReplayFast.packedGroup 6 0x5208dc8b3023502b612a80ac829709ec205413984aa182a099c24d0605045e28f82be821b14ac29840fd8a4205aa07dc51b11dd0376293879c802f0c8400b40c7831e071a007c4bf116a076c0764001800211a400786a0807312b427f400f801e20fc000839101e9003e08680fb000211b4210851f01fa000408b846f114208743b886a50d261a6425f80dd0d16039434a80c70cea0f5c1308039001d045e28f80fd022e1a741a58421088e1a9434984bf04e204cc283853b0f3e1a542ea805701ca1794370413384e21a942b088d90cd607cc2d386950316039630d80e4824f1b941fe83f700920c3c1a183d5083d0436086846d0001045e10e8000821b1a9435086a700020874000810d02231184351410d892214bc000869304e21fb4333861f0f1e11bc34c40fb800203d6112866e81db12fc248852f0ed6227c093865703be073c37d871b0fb215cc099827102c5031e0f9826b0a761e4c2f285d50e3619243b280910a090006000867a801f03b418740018002119c000846b001e03f400082e901ea03ec11f80c6820f1d1c25a82e681f71a5417480f681eb0d7c07a40f78d4a185c41f40f58a8a03dc2b280e5090e07443a086a10d4a051c07a883e81ef095c3a086a10d4a1f7c345810d107d000634c8391000103b61e984b50ad5031e34a80ed05cd015e11f80c703760392000c0570cde118c007845d0d4618d434c80fd0d42147c15c800101de08fc34584ad0de21cca000c15f04e2147c15c842101de1a2c25684ff0d2a14ec0f981010bae176c2d5861f069e1694115878f087e0afc2f081b508ea050c00040ef884207440a382330ef9015e17e805701d71a4c34180530d49015e17e800f0d4a1f7c34986a10d3209c407e8057047e03ac34580e50d2a03b612183d70cb6029a072c68b0452151427f80f10ea212a407240eb832e09241738675018f0f5c06d40578ede1c0413880fd00ae1a5406381470d1613fc12b84b5095203c4072c3c3061d031e3c587e1090e00c627f868a801f1a9c33d800f08d600c201fc26504d61a5412a88e3007d01de1c5869c80631f9c018403f8f960954187833b07aa00fc20a841f07fa1b940c780c68063003c231800f08ba003c018852f01fa0bf4351866f0d261a84210814d0d1600f403b80c988d61a6201ec23f049a218433a804d024a07fc05683c507aa08ec1878009032600f40d288f080ef002c29780fd08120aac0e58383006604e40f881690f6a03ac33685dd026d00ce32b80330cc1018e0778116801f003c353405783e614ec0ed82a90bca179c2f585d50bbe1c6c30f85a7091204043c18765045608b42b9857502ae09f41cc806300ae124c24a828680af1e2c274814906620cac25e400f801e1a92028c8e110c9003e02887fd001d014633d851d001e03f420480310cde01dc11f824b048a093434a80570cea0494345804d03fe02b41d58050815b013407480e5007a032400440518a5e155c0ed880f0986195c330865f0e3617bc2d382ad09d203b4028811680ef076c28e82a90bce19643b5805789221164350403184e20bf4349400f8d4e19ec35286a30416087c0ed852f0a3a03f420484bf0b7606dc0b384db0cde00c43f688b7112619b4333866b0916125c2aa85ef0b9218542d382ad09ce041c0888057015a20a40bc815d0b3a1cac2d08077069a052c007836480af076c46d817b02ba061a018c69502ce093433a80570cde08fc29781db097e07ec07e82a304ca0a943e682cd02e2121c2458497059e050413484e70c76191438d881301ee012c0128593006206c40d7818f03dd03de1f582650f9a09cc44380fb0f8e0e5434e830f01ee1e5419e862e84d30a8413a82730812168c3088268859f19bc25f81db059e139c31d86470e36172440987db02f6009444380fb072a0cdc18742cf84ea09cc0ed84090652061c0bd85c30e36204c15080fb87d609cc44387c7072a1a7418780fb07aa00fc19382cf0011061e01280270c1d05c6132852f03b612fc28e81b709c618ec323863d0df616542e486590776155c1d7818702e205e40aa821901220d8c0574171804a05c42258886830f09d413984bf03b6236c0bd8159004a221c2ce842708ee172c0c342cd8a3a1a84248842109c618f430f865908720d842ab41678cde076c093851d097e211429781c10d42125c24581670bce17ac32c85a70ab6139c1d7888705430cc4233869882cf12fc28e81db108a14bc0e0827304ea125c24580fd081220c444385a302ce1844273826987220cd211dc3c507aa18dc2a6830e84171a8c029869283e3072c15580ef02d1002e13885e50bd2175437d82fb0b8e04dc3f48375001506e6210814c836f092c0db41638372058a0e0c1db0fe506a6452836481bb062c24a80dd0c79062e0eb868c82a3126c3e341398a3a09343854127897e22d2086c147092a03d2084c147084620640cc8837031503f634f82a30ada006c1c7866e81f70d6c050837881ef07ec3af80a30ea503c62b385450cc9036e2a2874a818b17dc0f686408037006c354409d86aa21da00dc2250035023e24a81d7011e1f8204dc51b03b6124406d405384e2014a04cc61f087d006e00d869e80a7027432140338b92002a015c7630f01007e21e84f90881006e34b867b006600ac10f801b0d2609c4029801f0bca1c6c47c86a6803f)))) (q (q (ReplayFast.packedGroup 6 0x1a8433a80ed116d026e050809a8147020401f40a1801602ac15182270d4e013c00b856d019e218412684db0cea028c02682930522028402486e506aa0d042038284819f041c00b400f81c2013a000c01708de005c00580ab0546119c1138017001e033c08480010d3611ac072800b047e046c34a826b0d4a208c2f2871b102a20f208dc3530016005c2b681fb0a1e078c11f86a10c361a8c352840f106a12fc0c540cf819e039207bc3890d390396084869e801f005c00780e4819f1a741c4800a801f005c233801708de042426e8017047e117c174800f0d2a03dc33d400f89ba15b400780cf00661a9c350867b0fbe051c08d400f847e003a088c52f0b69003e26e869f0d4e1a843ef86a30cea04cc459800e821b19642da4109802e039400b810908be1a8c23386a1097e11bc26e823f002e0ba4005867b01ee1a5412b82590c3619d40c5883502d5042600b823f020f013c23380e1802e0384072c46b0d490386353801708de14bc35085b50cba188433085d30bde124426e88b3001619ec3ef87151062072c154867504d609d407681090d150166160843f0286062441340338cea09543454017801602ac019801700b2041c070856d043a226423082e481c308740d24017802e041c019800b009e06841e7887b0eea0d7202dc3910d35005e00581a1020e00cc00580ab0546039408683530e4e21541e7828305aa0dac1858799063e005c18b856b01c202340988263000e054c022805b0329043634d83910219039605580e4821b000436141078116002a082c4ab10d903962b682a3009e15141a983a3044e07ec072850f08a60b92080c37f0e2e0ea2064c54d085500f60a380c880671a9c01981a1001500ce0198469007a1a54122803308c619ec35286170d0500f600580ab0546089c0278033020208fc12684db007a19d43ac83d10dca013444080ac8203002c231867b0d4a1f7c22c852f0d46040413281c0807b15342a781a30079040634c852f05ca1a8c080868b014619d438a85e50e36204c1f5838b0e1a1a72080c4bf0a4214bc24c81b70e3e138c27c83eb0c761c3437d88750d3900fe01f836c81db0994135869501470204051403380661a9a075c71b0baa0782064c1d10ded00ce3508059001602ac019808b0cf6087405bc8a1000500ce00580ab054605b4019822681470134050408b80ee1a62019c033048a1a54126823f00b215b4045835309b619d402680a101320a4c10b8379118e101204cc04d042a1f3445e408b8066091434a800b00b21a7404c824d047e136c33a804d07a20284288835700121d6404586e5015902861e88729007f0b544684033806600fc088867a8137002c34e809987121a7a01fc0ed0cf611b435240338d3200cc01f86a308ba1a9404d8692807f002c01980590ada026401f86750d4602840a3868b02fa0d4c1e8872910f60b54041800905a607f402685508143002c050867c807f00fc33f40a18a361244432888f0ed500fe28d8491016e1c52019c00b0a3614bc02c80ab088e148417280330006026435686c504e2025c09b85d70baa176432c85e50cd215644538831039605443da40338d32002c02c803f028605240a0844705ca148428d800f0a5e06e42b6802701320d4c391870d01ca024405080a30d161a940f280c90cea0f4443d82d500120b4c019830b031a049a064c3530a5e02ac06780eb0cc203242ad40eb821617bc2ca88970209026603b800a807f111c172856d007e039404c869881cb0d4c464409987260e2c364403f888e0b94290851b001e14bc0dc84210d321a2c352802700ee1c8c3868091042602841f580e50cea0f4401f887b0f6a0adc04c866681cb0d4c05580cf021602c4064c3ab0b220b5404640b18a3614bc0c385bf056e19841b785951129016600587e70d35014e28d824b093a20ea027c0010d3500ce00b82d3063e06aa005c66f044a002c019866e807b14442a6854f0ee60daa019c15d0cf6087c23180ea8037118c352400b82c619bc35082250ada0a8c0ae801b00161a9c1e7804f043e1a4c33d80330d4619fc22e845f007a1a62027c23f00ae15ac0838566807b076c138856d0546006c3b785e50bd6063c2ea85df0e36056c2d380e509121a540f9853b020208b4115857502ae0fac1cc8189083210542e6812d060e0c441a34033854615b40ae801b043e19ec349827102be014c352885d00661a7401e86950202176c2d2810d019100f62a280e50dd60744243878480671c9c05887228017089433d821f0d2609c402c868b00161a8c019809b0cf900ce430824d0cea049404383d10159002e33d821f0d2609c4292800b00b21a2c02986a5007a0aa40ec81cb10ba102428d846b0d3200cc08682db0c56233c32c83f307ea013c2df88a7077e1caa019c69d00661c8c2df80b10645058e0b1869a834b0d4c39388a110f9064e210850d0f01063e24a81470bce17a42f5861f0b8e169c00f817b05de13a202cc1d100b103b628d852101d9061e28d8421087e188c2ad4171871e1a7a0b5c10b0e2a19e41574169890604f421a4051828e0142000c0010a4220fc1c8816282cf0d8421c41638cde00040aec5250c69056e38d85d50986056c2474063857a124c0d4404f85560aa40278062802b0c2400a414d8a7e110a0a5c5250295014e2908052808714a42f040158086) (q (ReplayFast.packedGroup 6 0x1a7a0c4c3cd0d3d05ae1ea869e827f0f4c34f412b87a21a7a092c1250d3d04a6094869e81ff0f3c34f40a382561a7a046c4a902d5001e02680a2800b001c002808c81e70ddc2c18135027d029605280ff01e60ad20c3c4a50e7902060af87810e62236a01fc081007d05f616e842882e70c741bd417183e6099c37c4083888e020a042c4470109015e02b86a282030404351416d888e0b220b5c5010d4505a629986a282cf115c3514163888e0a320aec6330d45056e26986a282af13443514153888e11c20a8c4550d45050e22384d6827f1334351413d888e10d209dc42f0d4504d622382e48267009c3bd413184ba1812093c1db1145046e2a282530acd03c60cb822904ae03c208bc4990bf1042e2128157030204d2083c51b092210e204fc35b013e0dea076c2db01c903ae12e873281c314fc2b340c58a8e15742bf40bb8d4e091c33a40b7893e066c189801e816b07740bc40b184f603aa053c4210572147c119877a813707cc13c81a68133000c22e82e48117207409b40858a9608dc041857e80db0754036407b84ce20ca02bc54710f100fe0fd804d04aa1f2c01f83db05ad005610e8014803319ec10e867b002b005434e846f00f50056055846f002a11a405b40158d36004e00086a90026022c04280188027022c00080130f1a006411f856711ce00541af82a30156015c1f183a1052a089a045c01300021e3400c823f0ace0f2c053856511ce022c34a8241071e13f2045c01300021e3400c823f0ace0f2c05380b10532022c20180990af9022e00980010f1a026c1518373016902161218694802b11bc3f340138d4e00641688015010a0a540098170810b202c00c82d106be02ac0708170802b0064168854b002e136c11f8675009a02140fd82950c2617dc3e588e310be0c3c004833f095e0054062408582e20a8c055810701da022a03dc38b0d31006600080190d51018e41a82a880a3175409b401982e20e4404283850d3a04c41c28001043a0e4409d813308ce014403d810b0032046c1fd82d905f210541d581270d4e1e343aa8417052a1efc25c869500961a941af87410d461f7c33d86a1054e10842f285e70bbe1bec30a861f08921134031811702b202ea093c38502620e44093813b90ba11ac08d86c482670b9408d83910d89040602487bf09a615fa050c5d50df61b8a04dc259052a026a028c05102e101c61ac84010201014633a807102620004472826101421a940eb801905520004472826101421a940eb83d70e7a121c2f385eb0c3e169c10e867b0266202435080510ca620fa099c3d707f222b420b829b09721b943f884e481430f5c050873c82630a8c05581071015042618d834681430284250830f07f2105c26784ed0dca106a038c6a7021201c4093c7ff0d4a147409385e70c3e19641c8869908ce1a84248842102ce13da093c019055208743ef411b87f60d9c1be8511042e1d52084c2a3015603b43f3410790b6089a076c46f044d039e1c1869c80a3125402840e58f02215c3f540e18a961d541fd889b05320a5c2be84550339006600080190d51033e25a873c816b02ac1c78391044e11bc45086c511361b1a058c4a701320612050c4ab07be1cf204cc8e7013100661c28018813715fc2b383a10ea202663e08564810712040df84d6803300641328001071e1a9c3c6806a80db051c0ba406b8d3a01863aa869e80330004354817100da099403580138aa608fc126886109b6184c33a854b03f61d642fb87cd009a00ec42f88e30dca0c3c00483d5067a02b400c8013064e067c030406b8a3a0994055806b0a2214b4041880b09ba0fec42d83670b061f7c22a84b905ca135423380e681071a94038c46b0fcd01b603682670d2501b60b886950a9601ae132875510150166306814711ae189a027c3a70e5d005e12686a6801f040c157400b83fe02b2000c01708de002c0558655002e117c33d801708ce002c02c8017001e01b4235804f06a60004055856d01061a7c03586950a761a940ed886f0c021792035c35303f6143c03583dd090a07a401f847b009a12da035c1fb0a8a01ac21a8007000a04f4046809d016901ae0fd830d090602d411e806b00e1020e132826b0d2a15140fd850f02d208da036c00b01560a8c113801708be016400b800f08d60004036867b0d3e1a9400581db10de179438d869d0eda1a8a036c00b0156099413586950a8a07ec11c806d027501660078001002e013c1e788670a2215042a1836b00a70b0c187400f8d4e005c04d8001001602ac151804f06a6089c22f800f10c2093426d8675009a23a404c8009042e020c0fa400f8546002c05580170136003c02782270142119c33d835306be002c45980b10d3e208c2f285e70bbe1c6c30f86590b7e0eac43d803f056e1a842df83ad076a14bc00b82e90016014c45386a30d1618241838421117201342fa85cd087e1a540a4805881630d4c00b88e9090a0004132826b0d2a07ec471830f0a9a217c28c84330011028605880a10cf502c623380168143002c0078677054602ac04d822711661a8433a804f06a60004005856d0d3e04fc132826b0d2a07ec05082d90d3e22ac1dc86570cc21bec2f788a30d461484210844f02aa05bc0b98219012202c2050c1fb06a61c343fc85790fa5003e00b804f08d6119c22f800f049a136c35287df0d46) (ReplayFast.packedGroup 6 0x12e413282950d6e07ea002c0450d2e000400e821f0cde004c34d86a90f1a0014011857d0b0211fc23c821110d205d41a980f68047001423980450d2e000400e821f0cde004c34c84670d421aa4237867b08d61a94017826504220a6c3df8295053a085c025869500621cf407084a90d161bcc01180c3024500c61f580450d2e00043c680130d361a64354846f08d61f7c352867b075603fc1ee81130272008c33a824305520d4c1bd85e70bd217b428c82f70b72171c30c884d105a1044039832d01ae03640608597006d00be00280450d2e00043c6801d043e19bc009869b0d32119c35084210d5211bc33d846b0d4a1f7c0c284b908f2159439e8175047e0eac1ee8113024e19d42f285e70bd217ac37d85b90b8e169c41684e30316139c249803106660e2434a869d06a60314109837b05b20bdc226836f02b201cc2c64005808a1a5c000878d003a087c33780130d361a64354846b08de00140a18047038607142c0804f00a60c3c1ec873d10f60dc418d81c1059600bc107404f874a0e74200809d05aa07f44008218800b011434b80010f1a007410f866f00261a6c34c84670d421aa423586a508de19ec0c288bf0f5e15f43df829d042e1a540278055061e06741ce8711013a008c070813d04c2001202ac73f07b20ce443d82ca809f0c0417f805502da0764391830f03820f64107401d8d32011434b80010d5211bc33d846b0d4a1f7c349801d0d4e1e3423386a1009e1a540f9826700f602042ed85d5028e16942f2868b008612e42be808b1042020c2b2408b873a0384041c23f0551013e34c80450d2e0004354846b0d4a007435384670d4211bc3c686930cf61f7c018804f0972020a027c1850afa09943c2868b0c3613fc07888e70952022a018c487092a00c200ec699008a1a5c23784dd0fbe1a6400e804e805b0ee4049401d8d261a64237867b0922020c25c869908de011434b80010d521a4c33d821d0d2a152c248851b0f5205040af80590d16154c34c857f0afa021411382650eae0a6401680bb049a19d408c807f0076013400481ff0052007405680a9058e0b141ce81cb032902ee10a81ad0a0e025608685e68127043c425408b873a0c3a042c2970afe12e40ad80838c52010a022c69908d61a64022804f88ce1a82022c2210cf61a9441f821b0d26057c111866f08420114353804f0d521e34041868b00da21442e184fb108d020e12e813111ce159c0b1830e809f057c07e86310bba17242d6806d0d2a1a2c30d8545023604c43a8830f035e0f1c3f240458d4a088433d883f04361a4c28d88510d1612442108529044619bc022869b0116187c32c8439056e025434a824f0d4a124428d815f009e1aa407c822b075621ec34e404f81260a242c0857f010a020c28b8203046a037c02740958cb214d40f9859f06921c241b540938aa61444296854b0a8e0dac34a83ab117a02ec2af408b8842057c29485d70c56171404980fd02c2009405a808b0d51011635282210cf620fc10d86930a362144210815f0a52088c3378699008a03e409986a90bae18ac2e2809302c2009405a808b811602542a5809b0d29011611480450d5104ce32c84910a36057c07c86a9026614b42ab4133871e0e140eb869c811710840af85290bae18ac2e2804302c2009405a84b9012a022a022c68b07560ecc1de81330cea096c022804701461f0a115c0fd0c5a19a425f852f0a460482114c15f0966048208ec3490415030e08e80c28403047c10741f98d3607e412f869683f31a5c1ee87450a2215ac2a08543061e0c7c1b541df866213a20ebc19500c2077c14741d386ae0d4c05441b983120daa099c1f10372083c0cf8132839f10b41008518822b064c2b585110a8204541b5413b82761c120d2c353043612c2095c0a3025621ec0e78317041d06861a9820a8243057c248852f01fa03e437d862d075618ec334812083030f1c2a18355050505fe07f828280d30b54034836c82fb14d426a417b8842230209cc39d0381047e096811f009104ce0d2804882470694107407f8a96095403f885f0eae0a5c14c81230271025e0a3860d0f2204ca04ac097012a163c3d285f102f902d60a481d2804b009405a417581fe158a038c549073e01c2010c1dd004205ea094c4cb1072067c0fa4121897e204c27080dd87d60ca40db40c382520122020c121034206ea01ec1750f5a0372011c1470482075c24a8113114600f42f285e70bd6063c01280230bbe174430f85a7033202dc00f818b0302060c0bf8585058212e40fc85f3030a161c02082650a7a030c11640bd817a0304376421d848a07cc13382158f2e06b2105c19506ed05c6087817083f7076c0d6849110d507d60f284f283e30484097804883df09b439541c78f92071a0f4c1570af9078e095869a830f111407f8187036e067418741e184421a5a0efc1a5025e06ea0ecc39d074a0daa0e7c353118901760dc805d036d064e07f8566828b14a40c9410b828a042a0e5c40907c1071e20483448383102420141bf88120f920ddc41d0d3d06e620c869e836f105434f412d825a1a7a097c12f0d3d047608e869e823f047c34f412182421a7a0dac3f70d3d06be1e1869e83570f0434f41a9867a1a7a0d3c3430d3d06961a0869e8347104c34f41a187fa1a7a0cfc3ff0d3d06761fc869e832b0fec34f418d8676))) (q (q (ReplayFast.packedGroup 6 0x124429788b30cde009c17483910d36000c09582d90cea0bd4198832b09be206c395884f0762155c330865d0b9218840bc81070c9a16642848075017e019a008c6a111661a4c00086970cde0e2c34e801104f61a5402d86a10cde1a4c29288b3092200742e386211032004413f802504ca16f42d9802705d2000c1a9812b05b219d401680af00e601d403c836f0b120adc40d833105e900b629781030052138c422863d01a2234a014c1c903aa0ad4127868a804b081401280b50f4900462488525003a188440c85b30a5e009c407857303ba0734333866b0cb2169c088855709c20eac194820f0206028c33a80d301aa02bc3d282ed0292004200ec52f0cba18fc334855709c215c41d580dc801700040f04007843e00a434986a1000a0ba400383ed00561aa4236867b04461a5c00e86a71166002c34a82d10a6a07cc133807b028a03b42eb83490d3a16ac32c80f3032a08b41c68315073601941a8400b82be1a9c022868b0842152c2bf8581097213ac27784cf099613c402186310c56172430f802d0fa200cc01b80310cea04640054031802e00c201bc3a1061e0c940d8814102ee0bc421f403380c2047c0ce869d041e0c3c1c181890d3500b62a5857f0972010c0af86a7008a1a2c11f803304aa00b410080318c56196431885ef07720b84444826f09ee229c445826d11b900b62bf84b9008618ac32c86310bde1a9c1d0830f062200b434d818905c2222413788a7111607ba016c35f070606fc035401d8d5211b433d80050d420fb40c2878d097213ac26580430aca1cf431883a10bba0c3c03d83d90d2a1a6c3a0861b057203ba003c02b000a1a8435280290d2602ac17486a9044603d434b867b02a61f7c0b4802d0d4e22cc248877f0d2a152c042857f0b0212e4271863d0cb2001c08f819f033a012418781a9041e0eac0b584f7049a19d2003c6a709220e34197801d0d3600c433a84db117a001a016c6a902d202ac07a867b04461a5c00281850f1a12e40ad8581005a132432385ef006e0e8401c830e806f038401f823f04ce0abc34a810f01b619d2016c11f033e0674024830f035204fc10740298d2602ac350800505d2099401486a700561aa43c6822301ea1a5c33d802d0d4a054c3ef8037032e00ec01e873d01c2011c3778263024a042410740478d4a1a8424a8147032e099414b8757023e0174107819503521a7417184b70a56059c0aa806d0b8617142ea861f03ce082427d843a807b04fc0d780ff061e1a6c0ab857d032a039a01dc147032e023c01f818f0d360aa41ee8606806f1a9434b8265000a0ba43458037065e00fc1d5803b007a1a54473808d061e06041b4403f8e7a0384243823f00c60fa201dc68b00760cbc1d5803d0aca121c25483e9061e191c1e585ef04860aa201ec23f04c20aa433a85ed021e18642088873029d00ee25a873d00730e341ec869a806f1a2c00282e9006e1bbc01c803b027e033a01dc347061e06740d781b6807312a40ab815d0afa06f40cf829e806f1a2c30d808d11ce159c0d7830e805b02ac07a867b04461a5c1328693000a0ba41f6802d028e1a2c0a68039095a08fc13086950dde1cf433a807b0076176c2ea810f0b4a17941538043039212e40e384f2805b001413282230d2e02ac07a867b07da00b434e80370ef61df40e8868b00721a540f982eb01c900de17481350b8617142ea861f026e05ec04887230d3500b60af80ed03e61a5401c868b03a2051c01e402b800200aa014c0290057088c34b40299166099434986a1000a0ba400086a9005200b435283ed08da04d433d815f00560114345803b006e069c3ab86950a6a07cc0768145023a1a7201bc1b7006e067c2bd819d061e12bc0fa403b807e00ea022c1d100b100fe277818d034615f441c86e6807700dc01d819f073a15ec0f287c9061d00ee174813504ca06ec059812d06fa1d5c34e869503e603b201bc4a3025100ae00086a904ca00dc243849d0d1600fc1d583e70d2a1d5c0f6802b05c20aac33a80330206013401d86e903fe038a01fc037093a1a2c00086a904ca00fc1f38695052e1d5c022867505c200ae2f285e70baa19640154045809a095408c803b03fe03a201fc3b3077200fc34d403780021aa445d869b006e0eac1dc803f8cea021c2c888c2806f09941f384f70d2a195c330865d0eae175437d85ef0c42012c3c0804304de0aa4457881903ee06cc2ce81490b1100b63498491005900c626e86930fbe1e82016c4dd00021aa413280ab000a03d433d87df035a1dfc2f385eb0d2a19642d3829709ee0fa427483ab023e1fea014c0010d52154c13280ab0d420014174823f10c2093426d854b052e1d5c14c8675009a01fc01d811903fe002407180e9005208c411780cb015203d433d88fd0d4a00b40b5819502a607a4187402d81221a4c1c6832f03b6124434d84e9117a074c31d805100ad001634c80051079007600b802c800b007434c80450d2e0004354846b0d4a11bc33d8467043e1a8433780130d36001435380310a22152c2a385490d2a014c1878779037100c602286990d2e0004354846b0d4a11bc3ef801d08ce1a8400286a7005e1244459821f0cde004c34d867b0afe12e427186470c7a17bc30f81910c1a19d4345803f0d2a1adc0be402f8d2e00043548265052a1a5435b8535012a0aa2011c57d0b02) (ReplayFast.packedGroup 5 0x4c34e8195000a0ba400785110a8e1524105830f026a05442c1828f056606a40dd401387160012007c00505d21a5c009869b001e1a0c09a8393003d00564048174801f00141c9800d000a0ba434b80150026054c35080ab044e1a943ef869b0016154c24888b3005e05a400c852d0a961524168830f0b6a1e8c0c48661065217bc007820e8033003400282e90d2e005400981530d4a02ac11386a10fbe002c0178169092219ec34d8023003a15fc0cf830f0972056c08081890352138c1078647018617bc0c88674801b001423186a1000e19bc00683930031003623180070cde11b4006867a803319bc010867b00320782010c00507da19bc01080130d2e086c3498097004a07ac345402584360014174866f026a0e2c34e820b032a14441ad858106fa0ac40524021800a0ba434d83ed026a007e0d08076803b06740d5805d0f7e1602006c6a70a7e003421b8011003a1a6c23581750302041200ec6a7001a14fc009869701d6086c3458693028e00141f68027014d00461c98004801b118c350400b886e1a9c174800b0d2e00043c680070cde004c34d817f06a601da005c2a3086e1a9c003821b0cde1a4c00580ff02361a54008800d044219ea008c0ff04ba1e1c25a87470325003601381f301fe0d7c21b84dd0d1607e408a849503aa051c33a823f0ca2170c2e285d50bbe042c2e8861f04ee02dc01a81990336094400f8183001a0adc05e87a506d60dc404d834900e6166a005c69b086e001c1c8866e8007001c3378005001619ec000869704361a84349852502421244001801100421ed41f5801d00ed0086248866d0cce19ac2ee861f0b4e041c00f850b03ce0524417816f03bd007633782e900b614bc459852500021a5c1a9812b06f201a41d581ab0312155c18786570baa02c42d7813b0d2900463508491024214bc45985250cde0adc15c869b07161a741a9887b075606ac0c48557061e195c2ea871b0171000e00884c30d42124434981210a5e22cc00086970cde09ec1408695004200742d886590aae0eac00182b705721a6c43d807680071a8433786930242130c14080030043009c0a482bb01f6189c31285c90b5220b401084df05ea0e2c16f401d84ca130c35084910a5e22cc33780270d261a5c00e82b705721a6c1c5869d06a621ec1b783ab00e6155c330865d0cbe172431085a71032009405782ed020600a4274401d8cde1a5c001c07704ca130c25c86a1092214bc45986930a4a19bc00185fb0c0617f42de85d50b92187c32c863f1032041c00f8557004a142c0a383ab041a1a2c0aa816f09d20ca4020820f0f36031c0f840038d260a0425d84c30d42)) (q (ReplayFast.packedGroup 4 0x1c354801100071a84001800a8023003c337800505d204d400386a900021a5c00680090d36086c34984690cf60e2c0af869d0e1a06941a9872307d606d40b9877300de03240a586948013003c004866e801f001c01586a8801b001c35480010d2e0044009400987220012003c00f0cde002434180068013003c337800500321a5c00686a5044a087c33d87df0d26057c00480150d4e087434a854b0042065434e82db003a170c2f2863b02f2007c34d82f309ce045c25c868b0afe09943ab81ad047e005c33a81e302c900862c0857d11be071425c811f03760ca427380a10c750056004800f0cde001c10f8693044a19ec00c800d0d2e1f7c00282e90a7e005434d801f8a52057c174813507061a740ca837d0afa237c04884b9040e01f42ed82eb0199005629f844501fe061c00a8347033a0172004c00f0cde001c10f8693001a006434b82250fbe19ec00282e9026a007c29f838d070e1a6c34e874f001219d40b88694803f1a9c00c8697001e19bc00686a505d204d41c6869b043e089400386930cf6087434a854b1186002604f83530112073c004401d8a52175437d8451089e12e440e81e68033003c009c2230cdd003e0028393001e004c34e819500321604147812f0376017c02e8319051615f4055802502a2055c038830e8033) (ReplayFast.packedGroup 1 0x16000c352800505d2001c35480010d2e003c33780090d36086c04c80768017006c001c00b0d06001400386a9001a000a005c00d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570057 : (runProg 6 (evenMask 217) (s1570057,get4 s1570057 0) p1570057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h60 h64 h90 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s1570057 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1279 121),Z2420,Z3658⟩,⟨Z470,Z1572,(R u101 Z2742 101),Z3993⟩,⟨(R u71 Z749 71),(R u116 Z1863 116),(R u57 Z2922 57),(R u71 Z749 71)⟩,⟨Z1028,(R u44 Z2224 44),(R (R Z3260 u123 123) u128 128),Z1028⟩⟩,⟨⟨Z153,(R u124 (R u92 Z1438 92) 124),(R u57 Z2490 57),Z3778⟩,⟨Z535,Z1604,Z2781,(R (R Z4028 u26 26) u90 90)⟩,⟨Z794,(R u101 Z1938 101),(R u57 Z3010 57),Z794⟩,⟨Z1107,(R u101 Z2310 101),Z3386,Z1107⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1502,(R Z2567 u52 52),Z3829⟩,⟨Z609,(R Z1734 u33 33),Z2813,Z4078⟩,⟨Z864,Z2055,(R u121 Z3136 121),Z864⟩,⟨(R u71 Z1172 71),Z2356,Z3501,(R u71 Z1172 71)⟩⟩,⟨⟨Z386,Z1546,(R u124 (R u116 Z2682 116) 124),Z3879⟩,⟨Z690,Z1799,(R (R Z2880 u52 52) u64 64),Z690⟩,⟨Z935,(R u44 Z2128 44),(R Z3184 u64 64),Z935⟩,⟨Z1209,Z2376,Z3591,Z1209⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1363 u28 28),Z2435,Z3665⟩,⟨Z481,Z1583,Z2754,Z3998⟩,⟨Z768,(R u101 Z1891 101),(R u57 Z2926 57),Z768⟩,⟨(R Z1046 u5 5),(R u44 Z2230 44),Z3319,(R Z1046 u5 5)⟩⟩,⟨⟨Z178,Z1447,(R u57 Z2503 57),Z3784⟩,⟨(R Z545 u67 67),(R (R Z1628 u28 28) u64 64),Z2788,(R (R Z4033 u26 26) u90 90)⟩,⟨Z799,Z2011,(R u57 Z3014 57),Z799⟩,⟨Z1123,Z2325,Z3401,Z1123⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1514,(R Z2615 u52 52),Z3833⟩,⟨Z631,Z1754,(R Z2832 u39 39),Z4140⟩,⟨Z880,Z2064,(R u121 Z3143 121),Z880⟩,⟨Z1182,Z2362,Z3515,Z1182⟩⟩,⟨⟨(R u65 Z415 65),Z1555,(R u124 (R u116 Z2688 116) 124),Z3883⟩,⟨Z704,Z1818,(R (R Z2885 u52 52) u64 64),Z704⟩,⟨(R Z966 u67 67),Z2152,(R Z3209 u122 122),(R Z966 u67 67)⟩,⟨Z1222,Z2381,Z3616,Z1222⟩⟩⟩,⟨⟨⟨Z61,(R u92 Z1368 92),(R Z2459 u64 64),Z3696⟩,⟨Z493,Z1590,Z2764,Z4013⟩,⟨Z775,Z1905,(R u121 Z2940 121),Z775⟩,⟨Z1054,(R u44 Z2238 44),Z3328,Z1054⟩⟩,⟨⟨Z247,Z1487,(R u121 Z2529 121),Z3792⟩,⟨(R u92 Z575 92),(R u92 Z1633 92),Z2796,Z4045⟩,⟨Z805,Z2030,(R u57 Z3110 57),Z805⟩,⟨Z1128,Z2339,Z3433,Z1128⟩⟩,⟨⟨(R u7 Z343 7),Z1529,(R Z2619 u52 52),Z3861⟩,⟨Z668,Z1758,Z2843,Z4148⟩,⟨Z909,(R Z2086 u33 33),Z3155,Z909⟩,⟨Z1193,Z2368,Z3528,Z1193⟩⟩,⟨⟨Z436,Z1560,(R u116 Z2696 116),Z3956⟩,⟨(R u7 Z723 7),(R u44 Z1833 44),(R u116 Z2892 116),(R u7 Z723 7)⟩,⟨Z973,(R (R Z2169 u108 108) u122 122),(R Z3232 u64 64),Z973⟩,⟨Z1235,Z2392,Z3620,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1393 u123 123),(R (R Z2484 u108 108) u128 128),Z3762⟩,⟨Z509,Z1595,Z2768,(R (R Z4022 u26 26) u90 90)⟩,⟨Z785,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z785⟩,⟨Z1098,(R u37 Z2291 37),Z3375,Z1098⟩⟩,⟨⟨Z285,Z1496,(R Z2562 u52 52),Z3825⟩,⟨(R Z594 u108 108),Z1726,Z2806,Z4072⟩,⟨(R u65 Z847 65),Z2050,(R u57 Z3117 57),(R u65 Z847 65)⟩,⟨(R u71 Z1163 71),Z2345,Z3452,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1536,(R u124 (R u116 Z2675 116) 124),Z3874⟩,⟨Z678,Z1765,(R Z2856 u103 103),Z4158⟩,⟨Z921,(R u121 Z2102 121),(R Z3180 u64 64),Z921⟩,⟨Z1199,Z2372,Z3575,Z1199⟩⟩,⟨⟨Z451,Z1565,(R u101 Z2729 101),Z3980⟩,⟨(R u71 Z742 71),(R u116 Z1850 116),(R u57 Z2916 57),(R u71 Z742 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2219 u108 108) u123 123),(R Z3236 u64 64),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z1254 57),Z2411,Z3651,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),(R Z2430 u103 103),Z3660⟩,⟨Z473,Z1580,(R u101 Z2745 101),Z3994⟩,⟨Z758,(R Z1866 u108 108),(R u57 Z2923 57),Z758⟩,⟨Z1032,(R u44 Z2225 44),(R (R Z3262 u123 123) u128 128),Z1032⟩⟩,⟨⟨Z155,(R u124 (R u92 Z1439 92) 124),(R u57 Z2493 57),Z3780⟩,⟨Z538,Z1606,Z2783,(R (R Z4029 u26 26) u90 90)⟩,⟨Z795,(R u101 Z1939 101),(R u57 Z3011 57),Z795⟩,⟨Z1109,(R u101 Z2311 101),Z3390,Z1109⟩⟩,⟨⟨(R u71 Z320 71),Z1503,(R u116 Z2579 116),Z3830⟩,⟨Z612,Z1749,Z2815,Z4105⟩,⟨Z868,Z2057,(R u121 Z3137 121),Z868⟩,⟨(R u71 Z1174 71),Z2358,Z3508,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1547 u90 90),(R u124 (R u116 Z2684 116) 124),Z3880⟩,⟨Z699,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2881 u52 52) u64 64),Z699⟩,⟨(R Z938 u3 3),(R u44 Z2130 44),(R (R Z3205 u122 122) u128 128),(R Z938 u3 3)⟩,⟨Z1210,Z2377,Z3596,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1364 u28 28),(R u44 Z2442 44),Z3668⟩,⟨Z484,Z1586,Z2755,(R (R Z3999 u26 26) u90 90)⟩,⟨Z770,(R u101 Z1892 101),(R u57 Z2927 57),Z770⟩,⟨(R Z1049 u5 5),(R u44 Z2232 44),Z3321,(R Z1049 u5 5)⟩⟩,⟨⟨Z182,Z1469,(R u121 Z2519 121),Z3786⟩,⟨Z546,(R (R Z1629 u28 28) u64 64),Z2793,Z4034⟩,⟨Z800,Z2023,(R u57 Z3015 57),Z800⟩,⟨Z1125,Z2329,Z3410,Z1125⟩⟩,⟨⟨Z334,Z1515,(R Z2616 u52 52),Z3835⟩,⟨Z635,Z1755,Z2834,Z4142⟩,⟨(R Z889 u26 26),(R u57 Z2067 57),(R u121 Z3144 121),(R Z889 u26 26)⟩,⟨Z1187,Z2365,Z3519,Z1187⟩⟩,⟨⟨(R u65 Z418 65),Z1557,(R u124 (R u116 Z2690 116) 124),Z3884⟩,⟨(R u7 Z710 7),(R u44 Z1827 44),(R u116 Z2886 116),(R u7 Z710 7)⟩,⟨(R Z968 u67 67),(R (R Z2164 u108 108) u122 122),(R (R Z3210 u122 122) u128 128),(R Z968 u67 67)⟩,⟨Z1223,Z2382,Z3617,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1370 92),Z2463,Z3701⟩,⟨Z496,Z1591,Z2765,(R (R Z4017 u26 26) u90 90)⟩,⟨Z777,(R u37 Z1912 37),(R u121 Z2941 121),Z777⟩,⟨Z1058,(R u44 Z2241 44),Z3334,Z1058⟩⟩,⟨⟨Z258,Z1489,(R u121 Z2532 121),Z3803⟩,⟨(R u92 Z578 92),(R u92 Z1638 92),Z2798,Z4046⟩,⟨(R u1 Z814 1),Z2031,(R u57 Z3111 57),(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),Z2341,Z3434,(R u7 Z1139 7)⟩⟩,⟨⟨Z360,Z1530,(R u116 Z2623 116),Z3866⟩,⟨Z671,(R Z1761 u97 97),Z2850,Z4149⟩,⟨(R Z914 u90 90),(R u121 Z2093 121),Z3158,(R Z914 u90 90)⟩,⟨Z1194,Z2369,Z3534,Z1194⟩⟩,⟨⟨Z440,Z1562,Z2700,Z3961⟩,⟨(R u71 Z736 71),(R u44 Z1836 44),(R Z2909 u128 128),(R u71 Z736 71)⟩,⟨Z976,Z2170,(R Z3233 u64 64),Z976⟩,⟨(R u57 Z1248 57),Z2394,Z3632,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R u92 Z1427 92) 124),(R Z2485 u128 128),Z3763⟩,⟨Z512,Z1597,Z2770,(R (R Z4025 u26 26) u90 90)⟩,⟨Z787,(R u101 Z1934 101),(R u57 Z2951 57),Z787⟩,⟨Z1102,(R u37 Z2294 37),Z3382,Z1102⟩⟩,⟨⟨Z287,Z1497,(R Z2563 u52 52),Z3826⟩,⟨Z602,Z1728,Z2808,Z4073⟩,⟨(R u65 Z849 65),Z2051,(R u57 Z3118 57),(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2346,Z3469,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1540,(R u116 Z2676 116),Z3875⟩,⟨Z679,Z1773,(R Z2857 u103 103),Z4160⟩,⟨Z922,(R u121 Z2106 121),(R Z3181 u64 64),Z922⟩,⟨Z1200,Z2373,Z3577,Z1200⟩⟩,⟨⟨Z453,Z1566,(R u101 Z2732 101),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u116 Z1854 116),(R u57 Z2918 57),(R u71 Z745 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2220 u108 108) u123 123),Z3257,(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z1274 121),Z2414,Z3652,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1358,(R Z2432 u103 103),Z3661⟩,⟨Z477,Z1581,Z2748,Z3995⟩,⟨Z761,(R u37 Z1885 37),(R u57 Z2924 57),Z761⟩,⟨Z1038,(R u44 Z2227 44),Z3317,Z1038⟩⟩,⟨⟨Z158,(R u124 (R u92 Z1440 92) 124),(R u57 Z2497 57),Z3782⟩,⟨(R Z540 u67 67),Z1609,Z2784,(R (R Z4030 u26 26) u90 90)⟩,⟨Z797,(R u101 Z1940 101),(R u57 Z3012 57),Z797⟩,⟨Z1115,(R u101 Z2313 101),Z3395,Z1115⟩⟩,⟨⟨(R u71 Z321 71),Z1504,(R Z2592 u122 122),Z3831⟩,⟨(R Z621 u5 5),Z1751,Z2824,Z4106⟩,⟨Z871,(R Z2059 u103 103),(R u121 Z3138 121),Z871⟩,⟨(R u71 Z1175 71),Z2359,Z3509,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z405 1),Z1553,(R u116 Z2685 116),Z3881⟩,⟨Z701,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2882 u52 52),Z701⟩,⟨Z947,Z2142,(R (R Z3206 u122 122) u128 128),Z947⟩,⟨Z1212,Z2378,Z3614,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1365 u28 28),Z2444,Z3670⟩,⟨(R Z487 u90 90),Z1588,Z2758,Z4001⟩,⟨Z772,(R u101 Z1901 101),(R u57 Z2929 57),Z772⟩,⟨Z1050,(R u44 Z2234 44),Z3322,Z1050⟩⟩,⟨⟨Z185,Z1470,(R u121 Z2523 121),Z3787⟩,⟨(R u44 Z564 44),(R (R Z1631 u28 28) u64 64),Z2794,Z4038⟩,⟨Z802,Z2025,Z3105,Z802⟩,⟨Z1126,Z2332,Z3424,Z1126⟩⟩,⟨⟨(R u7 Z339 7),Z1516,(R Z2617 u52 52),Z3841⟩,⟨(R Z647 u69 69),Z1756,Z2837,Z4143⟩,⟨Z891,(R u57 Z2070 57),(R u121 Z3149 121),Z891⟩,⟨Z1189,Z2366,Z3524,Z1189⟩⟩,⟨⟨(R u65 Z424 65),Z1558,(R u124 (R u116 Z2691 116) 124),Z3886⟩,⟨(R u7 Z713 7),(R u44 Z1829 44),Z2888,(R u7 Z713 7)⟩,⟨Z970,(R (R Z2166 u108 108) u122 122),Z3211,Z970⟩,⟨Z1224,Z2385,Z3618,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u92 Z1372 92),(R (R Z2482 u108 108) u128 128),Z3708⟩,⟨Z499,Z1592,Z2766,(R (R Z4018 u26 26) u90 90)⟩,⟨Z778,(R u37 Z1913 37),(R u121 Z2942 121),Z778⟩,⟨(R Z1075 u69 69),Z2276,Z3339,(R Z1075 u69 69)⟩⟩,⟨⟨Z261,Z1494,(R Z2537 u97 97),Z3820⟩,⟨Z583,(R Z1656 u128 128),Z2799,Z4049⟩,⟨Z833,(R Z2033 u39 39),(R u57 Z3112 57),Z833⟩,⟨(R u7 Z1145 7),Z2343,Z3439,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1534,(R u116 Z2626 116),Z3868⟩,⟨Z672,(R Z1762 u97 97),(R Z2853 u103 103),Z4151⟩,⟨Z917,(R u121 Z2096 121),Z3178,Z917⟩,⟨Z1195,Z2370,Z3572,Z1195⟩⟩,⟨⟨Z441,Z1563,(R u37 Z2710 37),(R (R Z3962 u26 26) u90 90)⟩,⟨(R u71 Z739 71),(R Z1841 u52 52),(R u57 Z2914 57),(R u71 Z739 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z2188,(R Z3234 u64 64),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z1250 57),Z2401,Z3635,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨Z87,(R u124 (R u92 Z1429 92) 124),(R (R Z2486 u108 108) u128 128),Z3775⟩,⟨(R Z515 u3 3),Z1598,Z2771,(R (R Z4026 u26 26) u90 90)⟩,⟨Z788,(R u101 Z1936 101),(R u57 Z2952 57),Z788⟩,⟨Z1103,(R u101 Z2304 101),Z3384,Z1103⟩⟩,⟨⟨Z290,Z1498,(R Z2564 u52 52),Z3827⟩,⟨Z605,Z1729,Z2810,Z4074⟩,⟨(R u65 Z856 65),Z2052,(R u57 Z3124 57),(R u65 Z856 65)⟩,⟨(R u71 Z1169 71),Z2348,Z3477,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1541,(R u124 (R u116 Z2678 116) 124),Z3876⟩,⟨Z682,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2859,Z4163⟩,⟨Z924,(R Z2112 u97 97),(R Z3182 u64 64),Z924⟩,⟨Z1201,Z2374,Z3579,Z1201⟩⟩,⟨⟨Z455,Z1569,(R u101 Z2736 101),Z3991⟩,⟨(R u71 Z746 71),(R u116 Z1856 116),(R u57 Z2919 57),(R u71 Z746 71)⟩,⟨(R u92 Z1001 92),(R (R Z2221 u108 108) u123 123),(R (R Z3258 u123 123) u128 128),(R u92 Z1001 92)⟩,⟨(R u121 Z1276 121),Z2415,Z3653,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1362 u28 28),(R Z2434 u103 103),Z3663⟩,⟨Z479,Z1582,Z2753,Z3997⟩,⟨Z764,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2925 57),Z764⟩,⟨(R Z1044 u5 5),(R u44 Z2228 44),Z3318,(R Z1044 u5 5)⟩⟩,⟨⟨Z161,(R u92 (R Z1441 u90 90) 92),(R u57 Z2499 57),Z3783⟩,⟨(R Z541 u67 67),(R Z1627 u28 28),Z2786,(R (R Z4032 u26 26) u90 90)⟩,⟨Z798,Z1957,(R u57 Z3013 57),Z798⟩,⟨Z1121,(R u101 Z2317 101),Z3397,Z1121⟩⟩,⟨⟨(R u71 Z330 71),Z1510,Z2594,Z3832⟩,⟨Z628,Z1753,(R Z2829 u39 39),Z4107⟩,⟨Z877,(R Z2060 u103 103),(R u121 Z3142 121),Z877⟩,⟨Z1177,Z2361,Z3510,Z1177⟩⟩,⟨⟨Z410,Z1554,(R u124 (R u116 Z2687 116) 124),Z3882⟩,⟨Z702,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2884 u52 52) u64 64),Z702⟩,⟨Z958,Z2148,(R (R Z3207 u122 122) u128 128),Z958⟩,⟨Z1220,Z2380,Z3615,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1366 u28 28),(R u44 Z2453 44),Z3689⟩,⟨(R Z490 u90 90),Z1589,Z2760,Z4010⟩,⟨Z774,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2939 121),Z774⟩,⟨Z1051,(R u44 Z2236 44),Z3325,Z1051⟩⟩,⟨⟨(R Z188 u67 67),Z1485,(R u121 Z2525 121),Z3789⟩,⟨(R Z567 u28 28),(R (R Z1632 u28 28) u64 64),Z2795,Z4044⟩,⟨Z804,Z2028,(R u57 Z3106 57),Z804⟩,⟨Z1127,Z2335,Z3427,Z1127⟩⟩,⟨⟨(R u7 Z342 7),Z1528,(R Z2618 u52 52),Z3854⟩,⟨Z652,Z1757,Z2841,Z4145⟩,⟨Z897,(R u57 Z2074 57),(R u121 Z3150 121),Z897⟩,⟨Z1191,Z2367,Z3525,Z1191⟩⟩,⟨⟨(R u65 Z427 65),Z1559,(R u124 (R u116 Z2693 116) 124),(R (R Z3942 u26 26) u90 90)⟩,⟨(R u7 Z714 7),Z1831,(R u116 Z2891 116),(R u7 Z714 7)⟩,⟨Z971,(R (R Z2167 u108 108) u122 122),Z3225,Z971⟩,⟨Z1233,Z2388,Z3619,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1373 92),(R Z2483 u108 108),Z3756⟩,⟨Z503,Z1594,Z2767,(R (R Z4019 u26 26) u90 90)⟩,⟨Z780,(R u101 Z1932 101),(R u121 Z2944 121),Z780⟩,⟨Z1076,(R u37 Z2278 37),Z3372,Z1076⟩⟩,⟨⟨(R Z270 u5 5),Z1495,Z2541,Z3823⟩,⟨(R u92 Z586 92),Z1712,Z2802,Z4050⟩,⟨(R u65 Z840 65),Z2048,(R u57 Z3116 57),(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z2344,Z3443,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1535,(R Z2646 u123 123),Z3873⟩,⟨Z675,(R Z1763 u97 97),(R Z2855 u103 103),Z4157⟩,⟨Z919,(R u121 Z2100 121),(R Z3179 u64 64),Z919⟩,⟨Z1197,Z2371,Z3574,Z1197⟩⟩,⟨⟨Z444,Z1564,Z2722,Z3973⟩,⟨(R u71 Z740 71),(R u116 Z1847 116),(R u57 Z2915 57),(R u71 Z740 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2217 u108 108) u123 123),(R Z3235 u64 64),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z1251 57),Z2409,Z3645,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z141,(R u124 (R u92 Z1430 92) 124),(R (R Z2487 u108 108) u128 128),Z3776⟩,⟨Z523,Z1600,Z2772,(R (R Z4027 u26 26) u90 90)⟩,⟨Z791,(R u101 Z1937 101),(R u57 Z2954 57),Z791⟩,⟨Z1106,(R u101 Z2307 101),Z3385,Z1106⟩⟩,⟨⟨Z293,Z1500,(R Z2565 u52 52),Z3828⟩,⟨Z606,Z1732,Z2811,Z4075⟩,⟨Z859,Z2053,(R u121 Z3132 121),Z859⟩,⟨(R u71 Z1171 71),Z2349,Z3489,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1542,(R u124 (R u116 Z2681 116) 124),Z3877⟩,⟨Z685,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2869,Z4167⟩,⟨Z926,Z2117,Z3183,Z926⟩,⟨Z1202,Z2375,Z3589,Z1202⟩⟩,⟨⟨Z467,Z1571,(R u101 Z2738 101),Z3992⟩,⟨(R u71 Z748 71),(R u116 Z1860 116),(R u57 Z2920 57),(R u71 Z748 71)⟩,⟨Z1025,(R Z2222 u123 123),(R (R Z3259 u123 123) u128 128),Z1025⟩,⟨(R u121 Z1277 121),Z2418,Z3654,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570057 ok1570057)
