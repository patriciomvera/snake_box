import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2304831 : Store4 := (node (node (node (node (node (lf 286725) (lf 98531217785703672605851654) (lf 3522875) (lf 14228111444)) (node (lf 1745043) (lf 122060220711062) (lf 3219847) (lf 1745043)) (node (lf 55528357437477) (lf 66528037642341) (lf 13087506460) (lf 55528357437477)) (node (lf 170428463505446) (lf 17249018081) (lf 15435874362) (lf 170428463505446))) (node (node (lf 319495) (lf 1679555) (lf 3408201) (lf 131956831289446)) (node (lf 153933775577110) (lf 53332555767837) (lf 12214919222) (lf 153933775577110)) (node (lf 10920688686960707141640) (lf 62129722662957) (lf 13087604776) (lf 10920688686960707141640)) (node (lf 16711688361) (lf 3547567) (lf 12885934144) (lf 16711688361))) (node (node (lf 42334217707533) (lf 663631) (lf 3211615) (lf 42334217707533)) (node (lf 990879889489084556) (lf 53332690051153) (lf 15435874311) (lf 990879889489084556)) (node (lf 59926403915789) (lf 69826438324271) (lf 11543314476) (lf 59926403915789)) (node (lf 69823216705591) (lf 3424537) (lf 16644595832) (lf 69823216705591))) (node (node (lf 1695903) (lf 62128917192721) (lf 3285391) (lf 1695903)) (node (lf 53330676293661) (lf 61029808136231) (lf 10201194520) (lf 53330676293661)) (node (lf 62126769446959) (lf 991333) (lf 116560447045686) (lf 62126769446959)) (node (lf 581699) (lf 3457321) (lf 15301640271) (lf 581699)))) (node (node (node (lf 9518817198302440767492) (lf 57729796874309) (lf 3350935) (lf 131955757547606)) (node (lf 116558702772370) (lf 136903762043033) (lf 3408255) (lf 116558702772370)) (node (lf 30239724216359) (lf 66527500738601) (lf 117658213859356) (lf 30239724216359)) (node (lf 104465886920854) (lf 17248821441) (lf 12885450816) (lf 104465886920854))) (node (node (lf 1630343) (lf 6241787981) (lf 3539273) (lf 16107159664)) (node (lf 1777817) (lf 15101304989) (lf 1597575) (lf 1777817)) (node (lf 10920940892388331913224) (lf 16175177933) (lf 116559507521576) (lf 10920940892388331913224)) (node (lf 1414164371814563866) (lf 3326217) (lf 14227767363) (lf 1414164371814563866))) (node (node (lf 112160656195725) (lf 1712335) (lf 3375457) (lf 112160656195725)) (node (lf 10805829783) (lf 1585320401457250336) (lf 16643981319) (lf 10805829783)) (node (lf 129753983303820) (lf 1974385) (lf 123156845821996) (lf 129753983303820)) (node (lf 105565935485086) (lf 3195163) (lf 14227767368) (lf 105565935485086))) (node (node (lf 5435957261) (lf 186923151433796) (lf 3441009) (lf 5435957261)) (node (lf 53330676293649) (lf 130857387475110) (lf 123155503644696) (lf 53330676293649)) (node (lf 35737416572945) (lf 25233924200) (lf 131953610063926) (lf 35737416572945)) (node (lf 46734412161093) (lf 3391789) (lf 16107044943) (lf 46734412161093)))) (node (node (node (lf 1597603) (lf 12101532530700077023240) (lf 3473729) (lf 126458870415456)) (node (lf 47832447000599) (lf 1117015867454554264) (lf 3539327) (lf 47832447000599)) (node (lf 127004935774371) (lf 62129453998121) (lf 131951865233436) (lf 127004935774371)) (node (lf 2039991) (lf 3227907) (lf 13893107776) (lf 2039991))) (node (node (lf 40134925950981) (lf 14832771277) (lf 3342667) (lf 40134925950981)) (node (lf 50031738724379) (lf 1826911) (lf 1695879) (lf 50031738724379)) (node (lf 58827831877675) (lf 15906676909) (lf 126455112319016) (lf 58827831877675)) (node (lf 35738221912093) (lf 3260687) (lf 15033983072) (lf 35738221912093))) (node (node (lf 647215) (lf 1712209) (lf 3514795) (lf 647215)) (node (lf 14966841503) (lf 59930162274341) (lf 92369177608216) (lf 14966841503)) (node (lf 3154468903) (lf 13577312605488510992464) (lf 136350985551916) (lf 3154468903)) (node (lf 1441187619047702576) (lf 3391773) (lf 15435874376) (lf 1441187619047702576))) (node (node (lf 5436219409) (lf 1761367) (lf 3252619) (lf 5436219409)) (node (lf 8265006124671490523280) (lf 62129454243941) (lf 136349643374616) (lf 8265006124671490523280)) (node (lf 91882494582086001678942224) (lf 2105565) (lf 548922) (lf 91882494582086001678942224)) (node (lf 55530236715013) (lf 3359031) (lf 1032271) (lf 55530236715013)))) (node (node (node (lf 4630814725) (lf 745551) (lf 3178821) (lf 126459138850916)) (node (lf 6715326495144419672198) (lf 1810525) (lf 11274616839) (lf 6715326495144419672198)) (node (lf 26940786663433) (lf 7449960491) (lf 100066832859176) (lf 26940786663433)) (node (lf 2040001) (lf 3350935) (lf 125357211287616) (lf 2040001))) (node (node (lf 79791760605864921497911300) (lf 13758931085) (lf 3342673) (lf 79791760605864921497911300)) (node (lf 51129505521691) (lf 105784551419033653416149022) (lf 15033171975) (lf 51129505521691)) (node (lf 11678351531) (lf 69826572574827) (lf 100067101294636) (lf 11678351531)) (node (lf 69823350956087) (lf 3211543) (lf 15436636262) (lf 69823350956087))) (node (node (lf 1695889) (lf 53331750395921) (lf 3506535) (lf 1695889)) (node (lf 53330676293663) (lf 1876164) (lf 105563317338136) (lf 53330676293663)) (node (lf 16040468655) (lf 1153054011731837136) (lf 12214362166) (lf 16040468655)) (node (lf 17248559281) (lf 3309863) (lf 14228774996) (lf 17248559281))) (node (node (lf 14027071633) (lf 122060287959238) (lf 3473785) (lf 14027071633)) (node (lf 11476983971) (lf 62129454243913) (lf 100066027552796) (lf 11476983971)) (node (lf 7084346957107568115856) (lf 210015244632126) (lf 14227767354) (lf 7084346957107568115856)) (node (lf 116561924366530) (lf 3506487) (lf 125358553464916) (lf 116561924366530))))) (node (node (node (node (lf 286739) (lf 98531217821735768159698950) (lf 3195197) (lf 123159664394326)) (node (lf 1286297) (lf 123709622509781) (lf 3416479) (lf 1286297)) (node (lf 55528088969221) (lf 62129454227529) (lf 10469572636) (lf 55528088969221)) (node (lf 170428463505430) (lf 17249018049) (lf 16107044922) (lf 170428463505430))) (node (node (lf 581639) (lf 13826097346) (lf 3424585) (lf 136354877866086)) (node (lf 153933305790472) (lf 53332555702301) (lf 1105978) (lf 153933305790472)) (node (lf 10920940892388331929636) (lf 62129722466349) (lf 11274879016) (lf 10920940892388331929636)) (node (lf 1116998272919339160) (lf 3383707) (lf 589891) (lf 1116998272919339160))) (node (node (lf 24740957888517) (lf 647239) (lf 3277151) (lf 24740957888517)) (node (lf 2080595991) (lf 53332690051105) (lf 15436144742) (lf 2080595991)) (node (lf 90673421238059478307602444) (lf 69826438291503) (lf 13892943916) (lf 90673421238059478307602444)) (node (lf 69823216705583) (lf 3473689) (lf 1597566) (lf 69823216705583))) (node (node (lf 1695919) (lf 101553901283135817486237712) (lf 3309935) (lf 1695919)) (node (lf 35736342700049) (lf 1612349146718330950) (lf 13892780056) (lf 35736342700049)) (node (lf 35737416605737) (lf 991317) (lf 123157516910646) (lf 35737416605737)) (node (lf 1614019) (lf 3522857) (lf 15302516836) (lf 1614019)))) (node (node (node (lf 1204359) (lf 44535120437257) (lf 3375425) (lf 136353804124246)) (node (lf 1237015) (lf 136904298930389) (lf 3441023) (lf 1237015)) (node (lf 56628540153895) (lf 57731139051561) (lf 123155772080156) (lf 56628540153895)) (node (lf 1581239) (lf 141303956250849) (lf 13087801408) (lf 1581239))) (node (node (lf 13745036271621) (lf 5167947789) (lf 3195211) (lf 16644030584)) (node (lf 1269787) (lf 14832804045) (lf 589831) (lf 1269787)) (node (lf 1400875) (lf 16175177901) (lf 117659019165736) (lf 1400875)) (node (lf 35738222026797) (lf 3162383) (lf 14228676692) (lf 35738222026797))) (node (node (lf 112161729937549) (lf 1695943) (lf 3408225) (lf 112161729937549)) (node (lf 12819112095) (lf 1585320401323032608) (lf 16644104312) (lf 12819112095)) (node (lf 129754184654988) (lf 62129856946257) (lf 125355869110316) (lf 129754184654988)) (node (lf 1581121) (lf 3244315) (lf 14362001480) (lf 1581121))) (node (node (lf 2214731785) (lf 14832836821) (lf 3457393) (lf 2214731785)) (node (lf 123708011454621) (lf 15503769766) (lf 125354526933016) (lf 123708011454621)) (node (lf 62126769446953) (lf 17249018073) (lf 136351656640566) (lf 62126769446953)) (node (lf 55530505183301) (lf 3522861) (lf 16107823216) (lf 55530505183301)))) (node (node (node (lf 106663500726406) (lf 12101532530700077006856) (lf 3506497) (lf 131956428636256)) (node (lf 47832446984211) (lf 6376104027) (lf 10200743943) (lf 47832446984211)) (node (lf 1384489) (lf 66527500509225) (lf 136349911810076) (lf 1384489)) (node (lf 12953510057) (lf 3252619) (lf 116561118134336) (lf 12953510057))) (node (node (lf 22541666230281) (lf 15906513101) (lf 3440973) (lf 22541666230281)) (node (lf 10404368998033204142098) (lf 69825498701915) (lf 14227767303) (lf 10404368998033204142098)) (node (lf 58827831861283) (lf 15906480301) (lf 131952670539816) (lf 58827831861283)) (node (lf 1423172670715166748) (lf 3293455) (lf 15301640259) (lf 1423172670715166748))) (node (node (lf 9961593105864873607174) (lf 53331750395977) (lf 3539297) (lf 9961593105864873607174)) (node (lf 1318945) (lf 13134568226422339960868) (lf 94568200896536) (lf 1318945)) (node (lf 7449468971) (lf 13577312605488510992432) (lf 11543756844) (lf 7449468971)) (node (lf 1441187619047702560) (lf 3211559) (lf 16107044936) (lf 1441187619047702560))) (node (node (lf 82209907429036952849055752) (lf 52232641372183) (lf 3375481) (lf 82209907429036952849055752)) (node (lf 1335331) (lf 66527500755045) (lf 10201579544) (lf 1335331)) (node (lf 132503030849709) (lf 17181802716) (lf 1597498) (lf 132503030849709)) (node (lf 46734412128261) (lf 3408183) (lf 1695870) (lf 46734412128261)))) (node (node (node (lf 9592613182895642705925) (lf 876623) (lf 3227975) (lf 131956697071716)) (node (lf 7895918115861830975622) (lf 53332555817045) (lf 11275395112) (lf 7895918115861830975622)) (node (lf 57727649128487) (lf 1630363545496281130) (lf 11274764328) (lf 57727649128487)) (node (lf 1384601) (lf 3391749) (lf 126456722931776) (lf 1384601))) (node (node (lf 1155085) (lf 15906611405) (lf 3391829) (lf 1155085)) (node (lf 10478164998020239958042) (lf 123160269275294) (lf 15033491552) (lf 10478164998020239958042)) (node (lf 11678343330) (lf 69826572574823) (lf 11543199788) (lf 11678343330)) (node (lf 69823350956079) (lf 3277079) (lf 16107044931) (lf 69823350956079))) (node (node (lf 1302663) (lf 62128917192777) (lf 3391851) (lf 1302663)) (node (lf 18143888220177) (lf 15839568068) (lf 10201096216) (lf 18143888220177)) (node (lf 16040452263) (lf 1153054011731837104) (lf 13087719478) (lf 16040452263)) (node (lf 17248559265) (lf 3326247) (lf 14362992726) (lf 17248559265))) (node (node (lf 1812127763) (lf 999917878962077846) (lf 3506553) (lf 1812127763)) (node (lf 11409866915) (lf 62129454243881) (lf 10469457948) (lf 11409866915)) (node (lf 8855234388183685070992) (lf 210015244501054) (lf 14362001466) (lf 8855234388183685070992)) (node (lf 125358017388738) (lf 3522871) (lf 126458065109076) (lf 125358017388738))))) (node (node (node (node (lf 548883) (lf 963883583311200390) (lf 3244349) (lf 125358687682646)) (node (lf 1745049) (lf 136903762043093) (lf 3359103) (lf 1745049)) (node (lf 1368103) (lf 62129454227497) (lf 13892812828) (lf 1368103)) (node (lf 170427993604118) (lf 17248952545) (lf 16643981370) (lf 170427993604118))) (node (node (lf 1237127) (lf 1679437) (lf 3457353) (lf 15436071014)) (node (lf 1261025489527685128) (lf 15101305045) (lf 12885426183) (lf 1261025489527685128)) (node (lf 10920940888539839889416) (lf 16175177957) (lf 11274936360) (lf 10920940888539839889416)) (node (lf 1414164371881812010) (lf 3178761) (lf 1597512) (lf 1414164371881812010))) (node (node (lf 42334217674757) (lf 778319) (lf 3293535) (lf 42334217674757)) (node (lf 6375596059) (lf 53332689952801) (lf 16107044871) (lf 6375596059)) (node (lf 96768634470540) (lf 110620845065368920025317422) (lf 116559775957036) (lf 96768634470540)) (node (lf 69823216705567) (lf 3490073) (lf 647240) (lf 69823216705567))) (node (node (lf 927837191354318982) (lf 1008921229322190992) (lf 3342703) (lf 927837191354318982)) (node (lf 53328528744465) (lf 15973802182) (lf 116558433779736) (lf 53328528744465)) (node (lf 62125695672361) (lf 827477) (lf 125356540198966) (lf 62125695672361)) (node (lf 1630403) (lf 3195179) (lf 15435874383) (lf 1630403)))) (node (node (node (lf 1335431) (lf 12101532530700077023300) (lf 3408193) (lf 14362329174)) (node (lf 30238247673875) (lf 123709622493337) (lf 3473791) (lf 30238247673875)) (node (lf 56628540137507) (lf 66528037642313) (lf 125354795368476) (lf 56628540137507)) (node (lf 1499305) (lf 1157561459784024256) (lf 12885491776) (lf 1499305))) (node (node (lf 22541666164741) (lf 7315628109) (lf 3244363) (lf 22541666164741)) (node (lf 32437673631771) (lf 14832738461) (lf 1105992) (lf 32437673631771)) (node (lf 32438747504683) (lf 132507057627309) (lf 123156577386536) (lf 32438747504683)) (node (lf 35738222026781) (lf 3211535) (lf 14362894422) (lf 35738222026781))) (node (node (lf 647185) (lf 1827023) (lf 3440993) (lf 647185)) (node (lf 14966579355) (lf 9445746397716005126304) (lf 1106046) (lf 14966579355)) (node (lf 3288719399) (lf 62129856716849) (lf 126455380754476) (lf 3288719399)) (node (lf 35738356260897) (lf 3277083) (lf 15033172040) (lf 35738356260897))) (node (node (lf 3288473609) (lf 14564368581) (lf 3482023) (lf 3288473609)) (node (lf 8265006124671624773784) (lf 130857387475110) (lf 126454038577176) (lf 8265006124671624773784)) (node (lf 62125695639569) (lf 17181909208) (lf 12214845494) (lf 62125695639569)) (node (lf 55531042054213) (lf 3178801) (lf 16643981391) (lf 55531042054213)))) (node (node (node (lf 2483101701) (lf 647245) (lf 3522881) (lf 136354475212896)) (node (lf 84023517438318590189256710) (lf 6376087579) (lf 10201653272) (lf 84023517438318590189256710)) (node (lf 22542605918217) (lf 7449976939) (lf 10470015004) (lf 22542605918217)) (node (lf 1581225) (lf 3285391) (lf 117660629778496) (lf 1581225))) (node (node (lf 40133852274697) (lf 14832738501) (lf 3178833) (lf 40133852274697)) (node (lf 10604470418) (lf 69825498701911) (lf 14228185172) (lf 10604470418)) (node (lf 10994736874783114616866) (lf 1080994217999302828) (lf 136350717116456) (lf 10994736874783114616866)) (node (lf 35738356244535) (lf 3326223) (lf 15302418532) (lf 35738356244535))) (node (node (lf 1187975) (lf 62127843418185) (lf 3391845) (lf 1187975)) (node (lf 35736342749209) (lf 15839568068) (lf 100065759117336) (lf 35736342749209)) (node (lf 7449468967) (lf 13577312605488242360368) (lf 12214288438) (lf 7449468967)) (node (lf 1441187619047604256) (lf 3227943) (lf 16643981384) (lf 1441187619047604256))) (node (node (lf 11879456909) (lf 188022797295686) (lf 3424633) (lf 11879456909)) (node (lf 2885984291) (lf 57731273498697) (lf 92369446043676) (lf 2885984291)) (node (lf 132503030833321) (lf 69826438225983) (lf 589882) (lf 132503030833321)) (node (lf 97926681079912863791333380) (lf 3424567) (lf 117661971955796) (lf 97926681079912863791333380)))) (node (node (node (lf 73735) (lf 12175328519692063703106) (lf 3342663) (lf 136354743648356)) (node (lf 1253401) (lf 53332555816989) (lf 11543830572) (lf 1253401)) (node (lf 26940786647049) (lf 1941613) (lf 105564391079976) (lf 26940786647049)) (node (lf 2039977) (lf 3424517) (lf 131954281152576) (lf 2039977))) (node (node (lf 24740152582149) (lf 14832738445) (lf 3490135) (lf 24740152582149)) (node (lf 10478164998020239958028) (lf 122609909481630) (lf 15301640199) (lf 10478164998020239958028)) (node (lf 1417261) (lf 69826572574767) (lf 105564659515436) (lf 1417261)) (node (lf 34638576148527) (lf 3375385) (lf 16107724912) (lf 34638576148527))) (node (node (lf 1433735) (lf 53331750363153) (lf 3211631) (lf 1433735)) (node (lf 35736342732825) (lf 1892455) (lf 13087473688) (lf 35736342732825)) (node (lf 1450033) (lf 1085498367919390896) (lf 12214403126) (lf 1450033)) (node (lf 1153027620231053472) (lf 3375401) (lf 15033172047) (lf 1153027620231053472))) (node (node (lf 1237139) (lf 122060287959190) (lf 3539321) (lf 1237139)) (node (lf 24741763391523) (lf 66527500755017) (lf 105563585773596) (lf 24741763391523)) (node (lf 8855301943827497287824) (lf 1720444884026638398) (lf 15033172026) (lf 8855301943827497287824)) (node (lf 1630279) (lf 3359035) (lf 131955623329876) (lf 1630279))))) (node (node (node (node (lf 548899) (lf 1035941177349128326) (lf 3277117) (lf 126458199326806)) (node (lf 1745053) (lf 136904298930391) (lf 3383707) (lf 1745053)) (node (lf 30239321546787) (lf 66527500738633) (lf 116558702215196) (lf 30239321546787)) (node (lf 1396149973036613654) (lf 17248952513) (lf 1032250) (lf 1396149973036613654))) (node (node (lf 1368199) (lf 5436448837) (lf 3490121) (lf 136355548954736)) (node (lf 153933775577096) (lf 15101305037) (lf 12886007872) (lf 153933775577096)) (node (lf 10920940892388331929608) (lf 132507057823917) (lf 13892911144) (lf 10920940892388331929608)) (node (lf 1414164371881811994) (lf 3227913) (lf 1597519) (lf 1414164371881811994))) (node (node (lf 112711552966797) (lf 909391) (lf 3318163) (lf 112711552966797)) (node (lf 6375596055) (lf 1585320401457348640) (lf 16107233392) (lf 6375596055)) (node (lf 129754184655018) (lf 131957436039342) (lf 117659287601196) (lf 129754184655018)) (node (lf 69823216672815) (lf 3522841) (lf 1695816) (lf 69823216672815))) (node (node (lf 1140957193) (lf 1744981) (lf 3375473) (lf 1140957193)) (node (lf 53330676293657) (lf 15973802150) (lf 117657945423896) (lf 53330676293657)) (node (lf 62126769446957) (lf 2039929) (lf 126456051843126) (lf 62126769446957)) (node (lf 1613893) (lf 3309867) (lf 15436734566) (lf 1613893)))) (node (node (node (lf 1597587) (lf 12101532526851584983048) (lf 3440961) (lf 125359358771296)) (node (lf 30238650343447) (lf 1008925627905638552) (lf 3506559) (lf 30238650343447)) (node (lf 88859811084653856798556166) (lf 66528037642281) (lf 126454307012636) (lf 88859811084653856798556166)) (node (lf 1499289) (lf 3195139) (lf 12885549120) (lf 1499289))) (node (node (lf 40133852209157) (lf 100344827939109294114897932) (lf 3260747) (lf 40133852209157)) (node (lf 32437539397651) (lf 1008927826794610844) (lf 1105999) (lf 32437539397651)) (node (lf 32438613270563) (lf 15906676941) (lf 125355600674856) (lf 32438613270563)) (node (lf 33539064438813) (lf 3244303) (lf 15033172035) (lf 33539064438813))) (node (node (lf 647199) (lf 1958095) (lf 3490145) (lf 647199)) (node (lf 14966579351) (lf 9445746396616225063072) (lf 85772107743256) (lf 14966579351)) (node (lf 7449485359) (lf 62129722499121) (lf 131952938975276) (lf 7449485359)) (node (lf 11806208975238779502624) (lf 3326235) (lf 15301640264) (lf 11806208975238779502624))) (node (node (lf 5435957257) (lf 120960776315076) (lf 3539313) (lf 5435957257)) (node (lf 8265006124671624741008) (lf 130857387475110) (lf 131951596797976) (lf 8265006124671624741008)) (node (lf 62126769446929) (lf 2105581) (lf 12885426234) (lf 62126769446929)) (node (lf 46734143692805) (lf 3309873) (lf 16644694136) (lf 46734143692805)))) (node (node (node (lf 4630585349) (lf 745549) (lf 3547567) (lf 15033417824)) (node (lf 118209782210711) (lf 1558297154291458074) (lf 10470088732) (lf 118209782210711)) (node (lf 57727112241189) (lf 7315742763) (lf 94569274638376) (lf 57727112241189)) (node (lf 1581209) (lf 3293443) (lf 123158187999296) (lf 1581209))) (node (node (lf 40134926082057) (lf 15906480325) (lf 3211601) (lf 40134926082057)) (node (lf 1286173) (lf 69825498701855) (lf 14362402902) (lf 1286173)) (node (lf 96218878664867) (lf 1957999) (lf 11275321384) (lf 96218878664867)) (node (lf 69823350956091) (lf 3457297) (lf 15435874371) (lf 69823350956091))) (node (node (lf 1302673) (lf 62128917192781) (lf 3424615) (lf 1302673)) (node (lf 53328528793625) (lf 1933541) (lf 10201022488) (lf 53328528793625)) (node (lf 12819243183) (lf 13577312604388730732592) (lf 105565330604086) (lf 12819243183)) (node (lf 1441187618913386528) (lf 3260711) (lf 1032264) (lf 1441187618913386528))) (node (node (lf 11879587985) (lf 188022327394326) (lf 3449251) (lf 11879587985)) (node (lf 2886000675) (lf 66528037642343) (lf 94568469331996) (lf 2886000675)) (node (lf 132503030833297) (lf 210015244632158) (lf 1695802) (lf 132503030833297)) (node (lf 125908377247941) (lf 3473719) (lf 123159530176596) (lf 125908377247941)))) (node (node (node (lf 188423) (lf 1695949) (lf 3375433) (lf 15301853284)) (node (lf 18143619768329) (lf 53332555767885) (lf 12214255623) (lf 18143619768329)) (node (lf 57727112224777) (lf 62129722712109) (lf 11274838056) (lf 57727112224777)) (node (lf 2039961) (lf 3482023) (lf 136352327729216) (lf 2039961))) (node (node (lf 24740957921293) (lf 15906480269) (lf 3359067) (lf 24740957921293)) (node (lf 10805813389) (lf 1843297) (lf 15301927012) (lf 10805813389)) (node (lf 33538393350181) (lf 69826438324327) (lf 13087637548) (lf 33538393350181)) (node (lf 34638576148511) (lf 3408153) (lf 16643981379) (lf 34638576148511))) (node (node (lf 1433759) (lf 62127843385361) (lf 3260783) (lf 1433759)) (node (lf 53328528777241) (lf 61029942616103) (lf 10201137176) (lf 53328528777241)) (node (lf 35737416622121) (lf 1153054011731607728) (lf 13893025846) (lf 35737416622121)) (node (lf 565315) (lf 3424553) (lf 15034081376) (lf 565315))) (node (node (lf 1286291) (lf 118761685827734) (lf 3187075) (lf 1286291)) (node (lf 24741763391493) (lf 66527500754985) (lf 10469531676) (lf 24741763391493)) (node (lf 1499191) (lf 17249018097) (lf 15301640250) (lf 1499191)) (node (lf 56630687899719) (lf 3391803) (lf 136353669906516) (lf 56630687899719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac0da816703a1 0x18b62c285510c4e 0xa8e12b82a30595 0x5c41d5847f07d9) (w 0x11c421643ed80a6 0x18be004821d0722 0x10ea318c32505ad 0xaac111443b8906)) (q (w 0x10561d084148c67 0x241c8c3930721 0xe3c24083ac8727 0x2b431ac00900a6) (w 0x2f405d8043015e 0x18de23b840e8177 0x121c1f8463988ea 0x175231ec40b0c77))) (q (q (w 0xc9c16b463f86c6 0x19060cc858c864f 0xe6602983990769 0x11fc1d243b5883a) (w 0x190e02980390756 0xb52322c4870815 0x11dc1fa464783ee 0x172a324c48b07eb)) (q (w 0x22c04882b104fa 0xfc4242818306f6 0x75a1d1c40b0746 0xcbc111464b81ba) (w 0x193616b85a50b8e 0x75223ac47708e9 0x5ac0dc80e70746 0x163426f85230aba)))) (q (q (q (w 0x6442e985d70b9a 0xe0c1b5819f033a 0xd842ea837f0702 0x122a1d1c64d0b9e) (w 0x121222bc45708ee 0xe841fd464d890e 0x1216322848487f7 0x113a322c64d08cd)) (q (w 0x193e209844f88a2 0x2440e9863d0305 0xeb4240842a8ca3 0xef2329c053043a) (w 0xdea1f8c3f1090e 0x58c2a046558382 0x196632684488caf 0x4a1ebc46107ad))) (q (q (w 0x4a2b9c5730946 0x12041f245ab8b56 0x120c1f443e58772 0xf2624083c887d3) (w 0x18e40ea43b98772 0x197631983728cb7 0x19222ac48308a9 0x75a065c1570196)) (q (w 0x120c1e841578c72 0x18e619882d687a3 0x168232fc2b506f5 0x10ac10e46618382) (w 0x19960e081828cc7 0x199e2fe83850bed 0x752334c0cd0575 0x3c2035c06d00d6))))) (q (q (q (q (w 0x88a036c0ed00ae 0xd5a076c3730652 0x742078c16f04c2 0x8d4111466b8372) (w 0x840c2423581da 0x42c0c0466d803e 0xc4412d82108cdf 0x19ce31b83c08ce3)) (q (w 0x6021e2c4510789 0x52a0dec109037a 0xe542174675808e 0x6ac0e84395843a) (w 0x19de07f8128885f 0x29a33cc32f05ad 0x19f606f867b806e 0x52a33fc0e70141))) (q (q (w 0x11b41e1423d847a 0x4a4053868187c2 0x39c341c16b006e 0x1a1e06e81d28d0b) (w 0x1a1a216c42d0439 0x96c1654687835a 0x1a2e31b84228d13 0x96c073821303aa)) (q (w 0x18de31b83de8d1b 0x185a347c12903aa 0x193c16546918702 0x17cc33c82228d27) (w 0xd9430f86958b86 0xf7e23b83de8d2f 0xdca31bc6370251 0xda2118c2330462)))) (q (q (q (w 0xe7c1f0415782ae 0x103c1fa866e873f 0x1a6606680b487c3 0x17c068817b03b9) (w 0xa0c16682bd00ae 0x37406f85a10c2e 0x1452068c0d30be6 0x9bc068817b810e)) (q (w 0x8c40768333046e 0x180431982230cba 0x3462f985c30d2e 0x1972054c0a904dd) (w 0x13cc05480ed846e 0x1804319822301a2 0x44c2f985c30d2e 0x145406e85a081a3))) (q (q (w 0x2a42798087032a 0x170c34b86010c66 0x3b406885370be6 0x18042e185f30446) (w 0xd8430f40a98d2e 0x1a5c042860081a3 0x7760ff82e281db 0x342319c32f0c8d)) (q (w 0x674315469b8d2a 0x18cc30f469d8d36 0x175c34e85370616 0x18042e185f30446) (w 0x17cc32e46338d2e 0x197634b86010b86 0x1a0c34fc1990b41 0x187c2a981010bae)))))) (q (q (q (q (q (w 0xca419783330c52 0x17cc2e182230cba 0x18ac07684f30152 0x14a054c6330d36) (w 0x1a7429b40ed875a 0xf1a054c0a9075b 0x11dc1e043a18742 0xf1e13682d88783)) (q (w 0x84a319c0910305 0x18d232ec03704b6 0x18ca341c08f011a 0x18f60da81cf0c7a) (w 0x75a34dc44d0595 0x87234ec0a50ce6 0xa1c13e44318862 0x1a8e1f880a48d43))) (q (q (w 0x9f21d3c471074d 0x192352c08b0562 0xbfc2e846a78946 0xbf429842ff8a46) (w 0x174217fc2ff0626 0xbb217bc2f7061a 0x11841d842ed866e 0x1a9e2bb86a68763)) (q (w 0xe05980030269 0xd14215848108b9 0xe441e5421d843a 0x1921c8c0b30012) (w 0x32a0b9c17702e6 0x121c1fe40cb80ee 0xf2e20b840082ef 0xd5c19c816d0ca5)))) (q (q (q (w 0xc3c30d43fd86a2 0xe3c00444018612 0x10ae05580c0871f 0x176a1d8c3b100a5) (w 0x934334445d8502 0x81e0f282068cd3 0xaf2102c1e50409 0x93c1a342bd849a)) (q (w 0x7ee0f181fa868f 0x26215dc24d0575 0x9404d4099804a 0x99612482648137) (w 0x2520fcc1e303f1 0x8c1004095803e 0x8e01182028403 0xae201cc01d0071))) (q (q (w 0x91c1a24203848a 0x7d60ef81f48573 0x43a131c24104c5 0x74321410f8042) (w 0x8d60f18234868b 0x1a0a10ec2470439 0xc443424643803e 0x2ee0d780ba8d07)) (q (w 0x6a004c3970011 0xe7400d43978736 0xe6e1d780528037 0x14a1cec3ab00a5) (w 0xedc03940538766 0x8be219822e80e7 0xc6a14bc43f052d 0x121c14b431b88b6))))) (q (q (q (q (w 0xeae2368424852f 0x1ca1d7c46d08d5 0x1144213407388da 0xede228843c8767) (w 0xe5a1ffc48307fd 0x120c18d43978906 0x108e23b84228637 0xfaa00dc4770035)) (q (w 0x105c1f143eb882e 0xe7623f839c87c7 0xe3a201c4810805 0x1204331438f8902) (w 0x106e238841a882f 0x117a1eac47107a9 0x111c222442588c2 0x262238008884f))) (q (q (w 0xea2029c44700a5 0x10241e743a98812 0xf6e20483da879f 0x4a0f1c1e30025) (w 0x79400942218442 0x10262d3801283cb 0x4a219c5a50025 0x1484009443d8a7e)) (q (w 0x11162e18012887f 0x4a223c5b50025 0x16e400944518a02 0x117e2d6801288b7) (w 0x4a230c58b0025 0x1704009446b8ab6 0x11c626e801288db 0x4a23bc5b10025)))) (q (q (q (w 0x3c11140138b7a 0x460088222801f 0x802111c4a90445 0x784011420183c2) (w 0x78612182008047 0x81a011c2430045 0x92c10242018496 0x79601481e4840b)) (q (w 0x88a103c4af0811 0x12b421942238962 0x10ce24e843c8813 0x111221ec49b087d) (w 0x12fc223443f899a 0x111e24b8450888b 0x117a228c4c308b5 0x12d42d5445b896e))) (q (q (w 0x1186253846088bf 0x11b2235c4a108d5 0x1254238446d8996 0x11de25d847688e3) (w 0x1182009c4c70025 0x3c22f447f801e 0x149428f86348903 0x121e08481808907)) (q (w 0x103c1e0867b0b91 0x12a60da868701ba 0x12a4257c1990b25 0x12a6283852909ca) (w 0xdb2258c1010251 0x12a42b044b58702 0xdb2254c5790bfe 0x96c27744b786fe))))))) (q (q (q (q (q (q (w 0xa8425b80e10596 0x104c22784b509d2 0x137c0b181b503a2 0x60225dc4d309ae) (w 0x13362438643020e 0xdc01985a30b8a 0xf0405080a7005a 0x74c205840f0c76)) (q (w 0x140633980a689bb 0x15d40b1803703ae 0x137626e81b50a76 0x12ec278452181ba) (w 0x4b40d244bb8a42 0x4bc0d2453f8c86 0xd429fc53f0ab7 0xf0405080a7005e))) (q (q (w 0x374205840f02ee 0x148c26881b50d0e 0x145c28d85250a3e 0x6c429d44bb8976) (w 0x12ee25d858b835a 0xb6416b823703f1 0x4a4080850d0b4b 0xf7c25b85110622)) (q (w 0x6d401b81d1081e 0x13d428181630356 0x13dc27d8513099e 0x6ac27d44bb8976) (w 0x18aa2c5c58b09ee 0xd5a2d3c2b106f6 0xdc2ae45ab82ce 0x16b620783c1014e)))) (q (q (q (w 0x16c60b180dd03ae 0x14e428c84d509f2 0x12ee254858b0976 0xed612183b50045) (w 0x4922dac1990b2d 0x11a2092c10701fa 0x1a6a2dcc35707be 0x37c33e825b0782)) (q (w 0x165c2ce85bd8542 0xe0c1c0837f0b1a 0x9da2e1c36d0b83 0x15ba2e2c3f9076e) (w 0x66427e46638332 0x9a22e1c5c30d0b 0x2e406d864303de 0x121c0d380a7020e))) (q (q (w 0xf2c1d0843b0302 0xdec248848907f6 0xdc045827d0562 0xfc433240b98382) (w 0x2e430540db8146 0x16fc05480db0122 0x2e62ea80370bda 0xe1c30a85bd0c4d)) (q (w 0x161428980b90712 0x2e62e1859f0baa 0x18d22e1c1070c85 0xfc05d412d825a) (w 0x60424380bd020e 0xef41df863b07a2 0x1a6e0d786848c6b 0x6bc28946a98cc6))))) (q (q (q (q (w 0x13c2354c6a90b0a 0x2e2355c4d90332 0x66429e40b98d52 0x14d2356c5510d53) (w 0x165a357c51d0332 0x11b2358c3830702 0x155a359c011001e 0x2e42b586b58332)) (q (w 0x12ec35586ad0d5e 0xa541c840b98952 0x6940d3837b025e 0xe4607384dc825f) (w 0x18cc28482870a16 0x6d40e8840b0c76 0x58c2c5852109f6 0x1374290851289bb))) (q (q (w 0x6642ca46ab8b16 0x4940de80ba8d5b 0x9a4165803f0412 0x10ec1cf844d017a) (w 0xf0c1e0863b07a2 0xdc33e83bd077e 0x12942c4858f0b1a 0x190205dc0df0542)) (q (w 0x66405d4125806e 0x2ee35682870b6a 0x49404880db0d2d 0x1a6c33186850176) (w 0xf8c24840bb8cc6 0xb3418885a70252 0x4042ea8291006e 0x189c30e8165024b)))) (q (q (q (w 0x1acc194832f0466 0x8261b980a90382 0x14fa2d3c1090b85 0x169c0c083f307fe) (w 0x29c050802d0066 0x70415080df0c6a 0x8241c4862b0c2a 0x17b42c28513035e)) (q (w 0x2ec2cf85bf0992 0x87205dc4a90d56 0x6941bc82b30262 0xb1c129825b09e6) (w 0x136c15080e10596 0xde2104c1b5035e 0xe5a176c64d05da 0x10c0f7803101fe))) (q (q (w 0x4141768696872f 0x13a414382050302 0x113c32684df0412 0x13b40bb84870826) (w 0x744205863b0cde 0x8260da81af02c6 0x824176c19909b1 0x2ec26b84cf09e2)) (q (w 0x16c205dc0b90952 0x155427c86b5035e 0x2ee05d856b09aa 0x1aa427b858b0a41) (w 0x2ec2a884d30a72 0xb2c10582688177 0xa1c291852d0542 0x113c31980a70a56)))))) (q (q (q (q (q (w 0x104c31d843b0782 0x1a1c205840d081e 0x82626881b501ba 0x82427bc1990a39) (w 0x146c28c84f50a6a 0x2e625480b90176 0x19c205dc0110901 0x12a60fe8481806e)) (q (w 0x14fe2d785dd0999 0x9a412081df0999 0xcc29f82a10596 0x14fe05380a1005a) (w 0x103c1e0867b0745 0xdb406e81b50d0e 0x4400784468747 0x16c61b98333088f))) (q (q (w 0xac413d84a90a05 0x19941bd85090116 0x18ec32684230c66 0x5ac0ea840b081e) (w 0x142c28a851101ce 0xe8c2d8838106fe 0x3c2b943a3836a 0xdcc19984a98022)) (q (w 0xf0433e85748ae7 0x6e40b581d5081e 0xdfc2be85870b06 0x13ec06e85730702) (w 0x3c23843a38746 0xdcc19985b58022 0xad41f280948b87 0x2bc0568319026a)))) (q (q (q (w 0xde41bd8109020e 0x19940c081a7034a 0x102c31d81770c9a 0x13cc277816b0cd6) (w 0x170c1c0837f09d2 0x135c26781b5035a 0x17521d1c13d0746 0xf9620783c10cf6)) (q (w 0x144c0da80dd0d0e 0xe8c31ac4f10b0a 0x4400784088747 0xf0433d83730666) (w 0x6d406e8687081e 0x113c29f45b18b62 0x104c31d843b0782 0x1a1c205840d081e))) (q (q (w 0x16c229fc1b501ba 0xdac2b945b186d6 0xdac2e145b18b62 0xe8e1d186350b62) (w 0x13360e084cd0cc9 0x16c61b983330d65 0x162c24b85210929 0x138c26e8542892b)) (q (w 0x5fc24a80b90976 0x10be0b1842e8173 0x17dc1c8c1ab0721 0xffc20644958a8a) (w 0x58c0d581d1034e 0xfa401d8142892f 0x744055840d0182 0x12ee0b181ab092e))))) (q (q (q (q (w 0x4e402580fb0441 0x30402f805700fe 0x3ee13e86690576 0x3ec2a383910c05) (w 0x18cc0c0808b020a 0x75207dc1b50cca 0x153c09cc0e702d6 0xd5a1c8c42f0a92)) (q (w 0x1a5a26ec311063a 0x102c31d849501f6 0x80a07dc1b50722 0xcc071807304c2) (w 0x10941d884410572 0x2cc01d83cd0792 0x2ac14a81310182 0x58c0d58497034a))) (q (q (w 0x15d2055c247016e 0x75420783c10cf6 0x58c07381b90793 0x3ec29d857d0b0e) (w 0x3ee1b6838106fe 0x1ec05983b90129 0x125c06382b50566 0x13a4279866506f6)) (q (w 0x18ec32684b5018f 0x6ac0da81d10816 0x2dc26984d702c6 0x19bc17584c28773) (w 0x6d40e8840b0c76 0x127425181630356 0xee407d80270052 0xde4055837a81f7)))) (q (q (q (w 0x102c20881770c9a 0xcdc17343b9885e 0x193424ac379084b 0x440f2449d8816) (w 0x12d619482eb001e 0xa1c25a849d0721 0x4241dc85470a9a 0x604046808f020a)) (q (w 0x18cc33786650cda 0x4421943b9836a 0xb341c84433801e 0xac421983290466) (w 0x102c245842f06f6 0x2a41dc863b07ea 0x2aa1dcc1b506e6 0xde41bd808d011e))) (q (q (w 0x19bc31986650cda 0x175a055c1b5090e 0x185c073849d8cf6 0x1536073867a8a43) (w 0x148405585410a92 0x18ec0bb864d0782 0xe44205840f0822 0x6d41dc838106fe)) (q (w 0x3fc09740ab81f6 0x199425d807b0186 0xdcc054831d092e 0x5dc31d81ab016e) (w 0x6d4217840b0c9a 0x30c1c080c68187 0x10bc205863b0c9a 0x2ac26984db0926)))))))) (q (q (q (q (q (q (q (w 0x15d2055c0b7036a 0x334166857d0d06 0x304080807f016a 0x8cc11f85830afe) (w 0xdcc2548329065e 0x15f407383c88187 0x30e0b180c30702 0x30c063c1b90b0d)) (q (w 0x2ae055853b09ae 0x12c060807f0169 0x2ac10f805900c2 0xb3429f404b8172) (w 0x93412485d90a0a 0x4d2030c04b0746 0x1412004c00907ce 0xe041d185d90a7e))) (q (q (w 0xe8a030c04b00c2 0x186025806109c6 0x12c03085770745 0xac4166847680c3) (w 0x7541bd825101ce 0xebc205848b06ae 0x2ae1fb863b07ea 0xbbc15d805f068d)) (q (w 0x114408282870502 0x19bc0c0808b08b6 0x2ac0f286650c66 0x4c222816b060a) (w 0x2ae0da800f0022 0x18cc05cc08b08b9 0x754205863b0cca 0xb340b585df01ce)))) (q (q (q (w 0x934124824b0bd6 0x2ac1b640c3836a 0xccc19583310186 0x2ae1b980a9063a) (w 0x19c415881fd04f5 0xdc326842306f6 0x7542e4840b081e 0x17f42fa80e702d6)) (q (w 0x95c32940c38bee 0x9f4173860681f7 0xde41bd83370562 0x80a097c40b0c9a) (w 0x10ec1bd82690526 0x83c20f84210c9a 0xec41da81ef0886 0xdc18880e3099a))) (q (q (w 0x184c0b585cd03aa 0x19bc31985af0bba 0x424332808f0cda 0x83a0f2c1b50302) (w 0x29c0f783c30756 0x17a42dd85a70ba6 0x5ac08d8119076a 0x79407381d502d2)) (q (w 0x41408480c3025e 0x604336808b011e 0x18cc1bf83810cca 0x1272061c1b50cde) (w 0x5ac0ea840f0782 0x30c30b862901ce 0x30e1bf8381036a 0x46e2fb81390bf9))))) (q (q (q (q (w 0xdc18281f504d1 0x41c07a81210246 0xa540d481350002 0x84a000c2170526) (w 0xdc18881e904aa 0x10c4048827703c2 0x110c20e80010406 0xec41cc841907ce)) (q (w 0x354071839d00a6 0xcf419d833903aa 0x12e42d7861302d6 0x282000c247036a) (w 0x4a07ac0b3011a 0xc6409a80f300fe 0xf9c1e680f50352 0x5ac26280530762))) (q (q (w 0xacc0ea816902be 0x91c00080e7056e 0x6d405b837906f6 0x185c09c86288003) (w 0x102c245811b0002 0xe7c1d583c5076e 0x18ec1fa83ff0876 0x6d41f983f707f2)) (q (w 0xdfc1c0813d0186 0x13ca000c0ab06d6 0xc5c1ab40ab892a 0x6a4188825b026a) (w 0x25604a807b09be 0x96c01881ef0425 0xe4c13a81e10622 0x107404a8093056a)))) (q (q (q (w 0xe641cd83e70776 0x3a406c80530762 0xecc1db83af03aa 0x123c24684150796) (w 0x42408380ab0922 0x19940c084ed020a 0x136c0da813d0cde 0xe0427484e10926)) (q (w 0xdfc277816b09e6 0x9a40f484de8063 0xacc16183990862 0x3a406c833d0672) (w 0x122c0ea837906f6 0x18ec1fa843b0816 0x136c0da803107e6 0xe0427484e10926))) (q (q (w 0xdfc277816b09e6 0x427284e30b86 0x6e40b583c88003 0x15f42c3858301ce) (w 0x135c2b9838106fe 0x12c03080010aee 0xc61d583c28003 0xc6402984630571)) (q (w 0x12e1bc81a902a6 0xdc0b583110d19 0x24e03f846c80c3 0x40bf81cb0345) (w 0x60432483788003 0x3b204ac109067a 0x35c07281b30806 0xa7c16540ab81be)))))) (q (q (q (q (q (w 0xce41d8839504c2 0xdec1bc82b70566 0xfe41fa844f0916 0x29c01886708187) (w 0xe4c016858d0063 0x604011808d020e 0x30c319866f0cca 0x129420284070836)) (q (w 0x3b604a858f0b12 0x2ac07685c10365 0x254358858f094a 0xe0c2d0837f0b3a) (w 0xa5418c80028157 0x69c0d2837b06f2 0xfcc1fa83ff0916 0xdec14a80b28007))) (q (q (w 0x107c0bb864d034e 0x23404f858d0ce2 0x18cc33786650046 0xf341f3841d0006) (w 0x3941d880530732 0x163c25280df01ae 0xa5407a4003812a 0xf340d3837b018a)) (q (w 0x30c1ff83c50916 0x8e1f983f907ea 0x199404783b50061 0xec2154031806e) (w 0xf0c0bb8073034e 0xc40b6867b077a 0x19bc2c6803704b6 0x129427e80230c66)))) (q (q (q (w 0x170404a858f0b12 0x16842ce80ab0006 0xe1c186b106fe 0x1644011c01108fd) (w 0xdcc055c3330077 0x164a076c1990187 0x4f407683830006 0xc1c186608007)) (q (w 0xc442c6400381da 0xce4218832306ae 0xdec1bc82b3058a 0xfdc1fa83af0916) (w 0x3b60b2858f0b12 0x19c409483e30851 0x27c07f858d0622 0x19bc33284cd076a))) (q (q (w 0x3941cc80ed0c66 0x163c2c484a501ae 0x163204fc09502ca 0x35e1fc83c50cf6) (w 0xd5a076c3c30cf5 0xebc03981290282 0x96c01880ed073e 0x19bc2c680370622)) (q (w 0x27c018c0d70c66 0x16742d08165012a 0x1ac41bf84a50a7a 0xca401140ed8706) (w 0xdcc054809f0b3a 0x25401840238b22 0xdca018c4a502ca 0x6042cd8105096a))))) (q (q (q (q (w 0xc42ce80d70cde 0x3b429e80230b22 0xdca011c5930d2e 0xb34128858d09ba) (w 0xebc245837b0562 0x14f40b283f707ea 0x27e143836c8063 0xc601886330b2a)) (q (w 0xc9406bc3650b31 0x3b4018859d06e6 0x1a5c01185970b26 0xe0cc80030b26) (w 0x1a7a011c3830b41 0x1112001c0030382 0xca42194031801e 0xbb2076c5430a9e))) (q (q (w 0x190a001c0010006 0x3d605380a10066 0xcc4084c3650c39 0x16f42ea411b8aa2) (w 0x19d400880928243 0x144a091c1d90bde 0x154408d81230242 0xe1c31383890c2a)) (q (w 0xc44094411b8b3e 0xf742ea8121806e 0xdec16283568247 0xfd406d848b023e) (w 0x3d407284cd0c86 0x16fc09180ff01fa 0xef40b280950bda 0x6c11740f588ce)))) (q (q (q (w 0x95c14f804503e6 0x13341cc802d0862 0x18ba00dc665011e 0xf0c0398041007a) (w 0xcc0728261014e 0x3fc00d403d82ca 0x1994046803d099a 0xde408382b30672)) (q (w 0x18ec326818106f6 0x17b426485bf01ea 0x394053401b812a 0xadc329403d8066) (w 0x19c42ea40418566 0x1334047802d076a 0xfec319866f0cca 0x16fc020837b0922))) (q (q (w 0xf404a85ed0992 0x9f2022c3bd083e 0x182c04582b10522 0x1934319866506f6) (w 0xc7c19180450c76 0xe1c313811b0036 0x167c1c486150c56 0x6a2022c5ff09e2)) (q (w 0xf9c1e681350166 0x1542039c0530762 0xdca07ac5ef0b62 0x6e07a801b063a) (w 0xb3a07ec5ef0b61 0xcbc119861d024a 0x18542f783730d66 0x3f42a881650036))))))) (q (q (q (q (q (q (w 0xdca00dc5ff09e2 0xca4359411b8656 0x48e2f78373023f 0x114054801b0c4e) (w 0x6c0e0862a8037 0x1612001c0010006 0x600080030cc6 0xde2001c42308d1)) (q (w 0x7f4106401b8676 0xcdc16a82e503ce 0xebc1ab8355063a 0x64426a40458756) (w 0x9741298040824b 0x744242801a825f 0xcdc1a94135836e 0xa7c2184139863a))) (q (q (w 0x56c1a341418536 0x7520adc2e505d6 0x15b407381b70b5a 0x5b60b583810ac6) (w 0x6ce20783c10a99 0x496092819102d9 0x4940b6c1910aad 0x19ea092c3830002)) (q (w 0x96c1aa846f0742 0x79621d826883c3 0x4940f7c1910aa9 0x6442b441258002) (w 0x496000837f024a 0x5ac07381b303a9 0x44007846a83e7 0xd942b241f58abe)))) (q (q (q (w 0x83e1b981f5065e 0x85e07380dd0a15 0x83a117c1b70cbd 0x49609280010322) (w 0x83e00780110025 0x1582129c1b70d0d 0x4092825d8322 0x4961b782d68003)) (q (w 0x5f213bc64506a5 0x42213dc05f00ae 0x422092c5ff024a 0x17bc3598373065e) (w 0xdea092c5ff024a 0xd341be41c5838a 0x4092427d8592 0x4960db801a8003))) (q (q (w 0xa06008800f0879 0x2cc08783d70799 0x23c0aa80f7052a 0x4941bd8379011a) (w 0x19940c081a5034e 0x102c31d81770c9a 0x102148c1b503a6 0xb2c0aa831900d2)) (q (w 0xdec1bc80bd0546 0xf442278181034a 0x104c31d81770c9a 0xa84343840b081a) (w 0x1a607381b5035a 0xa4e33283f10cfd 0x18e415dc3650a5d 0x1a414881ab0a2e))))) (q (q (q (q (w 0x14b429b853301ce 0xe0c1c0837f0a3a 0x134428f84990a4a 0xa06293828080d3) (w 0x30414380cd0579 0x8c411f82cf059a 0x14b427a83730502 0xa42066c0e701ba)) (q (w 0xccc29985170356 0xaf61b982810652 0x33415e820906d9 0x1a5c28c806909a2) (w 0x14a429a819109ee 0xde2000c0010a36 0x712034c1c3067a 0xacc14b40cd856e))) (q (q (w 0x110410141c58536 0x19bc0254209871e 0xaf623a8368852f 0xc3c0b5865b06d1) (w 0x8a411382688587 0x9041238354844f 0x7c00e80a48453 0xb3e14d82c6858b)) (q (w 0x11c2176c1b7085d 0x19d4008431780fe 0x6b407081d2863f 0xe4627185b486a7) (w 0x14f21cac3630001 0x4401840c38186 0xc630d85e30652 0xcbc107c5eb041d)))) (q (q (q (w 0xccc107439f864a 0xe7c018420f8656 0x2ee2ec80ba8063 0xbb415ec2bd081d) (w 0x17e419780ba8747 0x5f418f43ab86c2 0x2d422f805f00ae 0x176402380c100fe)) (q (w 0x37416140478176 0x72c0db80470a0e 0x52a023c3490af2 0x17e416d823903b2) (w 0x2ec023859306c2 0x15e1d18600808f 0xb6c0f3865d0b91 0xda42fc847b0766))) (q (q (w 0x164c1c485f706c2 0x15e4023854500ae 0x57433a40478c02 0x94c0ea85450a0e) (w 0x39c23e841505da 0xe1c2c98369036e 0x2ec02385fd0cce 0x11e2bc86010756)) (q (w 0x172202bc0e703a5 0x17e2023c0470626 0xeac1b940b586c2 0x41ca84e5008e) (w 0x5f60df8182808f 0x40e01681030251 0xe6a0dfc1f905b5 0x169c0c141d981c6)))))) (q (q (q (q (q (w 0x2cc0d341f98302 0xe56016867685db 0x402383630a51 0x16cc25e86528003) (w 0x91c1a843a38bc2 0x1fc23b43518482 0xd041bc43ab8a16 0x5f6047817c8767)) (q (w 0x15d21dac1fd0421 0xc4c2e743b9806e 0x2c40e243bb8612 0x19bc324801a838b) (w 0x192a1ebc1c10793 0xc10843dd82d6 0xe12082430452 0x19ea108c5c50309))) (q (q (w 0xf04226422981ba 0xf9e01680a68487 0xdb21fbc1fb04dd 0xebc20844038716) (w 0xc343188582880b 0x18dc0eb44078aea 0x18ec06381828833 0x842063c0a5077a)) (q (w 0xcbc254421183fe 0x1a04052441b8aee 0x107618580370252 0x73a210c2a706e5) (w 0xcec2c3442b881e 0xbec0b580e703c2 0xd942d2857e83c3 0x8d416a42fb8af2)))) (q (q (q (w 0x37c0504235864a 0x106c32384a8864b 0x101c0ab441b8aee 0x18e429d858b02ce) (w 0x160c0ca856f01ba 0x21427d84d70c62 0xd8c2bf8579010e 0x55e0ce858506c2)) (q (w 0x31a203c381013d 0x15542b782170122 0xdc0c88199010e 0xa14145857b0aea) (w 0x31e25b81570a36 0x15e41b282350afd 0x31e1bf8577018e 0x28e1e283b90145))) (q (q (w 0x42c2c0820505d5 0x146c2518185020a 0x6162bd809102ae 0x2440c280a307f1) (w 0x7bc2bd81570a36 0x160402283c28147 0x784188867b0afe 0x15d4073836504b6)) (q (w 0x27c142857d0af2 0x55c28d816b06da 0x7541ba82c8808b 0xebc207844d06aa) (w 0xc4405383c30782 0x39c0b5803704b6 0xe042be85870aea 0x28c0cc856f008a))))) (q (q (q (q (w 0x31c2c181570a36 0x15fc20d8578808b 0x1142c2836106c6 0x135c04282fa808b) (w 0xf843354045808a 0x1692051c16b0372 0xedc13a40c784ce 0x7520abc2e308b2)) (q (w 0x193c0ea418581ce 0x3ee13080fa83c3 0x7be0dd816103a9 0xde213ac64f0591) (w 0x1f404c42e3869a 0x1f613f8279019e 0x77204cc25b0591 0x19cc05240cf8676))) (q (q (w 0xce432941dd83a6 0x9dc1bc427f867a 0x27e1c5809e84ef 0xb1a03ec28500f9) (w 0x1242175c37b0cb2 0x39c32f80a50742 0x846048821085f7 0xb1a19ec1750ce9)) (q (w 0x69a1bac29d0566 0x17bc08f438b835e 0x17bc19786b2823f 0xa0c15283f6876f) (w 0x7fc15a81568773 0x7fe1b5837282af 0xbb21b5c505088d 0x2040f142ed879a)))) (q (q (q (w 0xdfc2ce43c384de 0xdfc30943c58706 0x6ec1a1837887c3 0x8cc03c82648377) (w 0x13aa03cc35b06be 0x7c4317423386ca 0x44417341f183d6 0xbe419d81568223)) (q (w 0x816014820482af 0x842132c40f03a9 0x244192410b8216 0x80601482008423) (w 0x1aca024c2390091 0x15dc25442f98bde 0xd0e2a18432864b 0x3b218bc083062d))) (q (q (w 0xcb419e40ed841e 0x33e17880ce865b 0x11a178c4990905 0x91402040478226) (w 0x3ee12080fa8083 0x4ba120c24704fd 0x77c0f8412f848a 0x9fe1a883fc83e3)) (q (w 0xa6013802905d1 0x61a174c1050849 0x12c2052c0a507e2 0xf7c21541878616) (w 0xd4628081d4867b 0x21adc32903e9 0x7040c041db83b6 0x186c18585d287e3))))))))) (q (q (q (q (q (q (q (q (w 0xc1418885ce87f3 0xccc008430587f2 0xc14181852e87f3 0x5ac30943fd8692) (w 0x5641a3441b8a5a 0x14cc200862682b3 0x10961438204868f 0xb92215c2ad0021)) (q (w 0x17ba219c24f0496 0x37431e444186c2 0xc40ce84408887 0x111e1b080308883) (w 0x110429344598bde 0xd7c0cc81788883 0x18c02c8249049e 0x17ac107837f0226))) (q (q (w 0xbba02cc4590882 0x6042f38063820a 0xd7e125824f0cde 0x17aa220c1b506a5) (w 0x17bc1b085e30c62 0x1641bf835888b3 0x11642f5824f0492 0x926202835480b3)) (q (w 0x55c1aac4330bcd 0x171c085835486b3 0x67c27181910abe 0x176c143827886ab) (w 0xd56125824d06aa 0x1016125824d04f1 0x17cc0dc81910abd 0xa242e384e303e6)))) (q (q (q (w 0x1640cc8591080a 0x1641ac85c683e7 0x177c2f981f30bb6 0xf5c02241f386aa) (w 0x17cc0db83248513 0x10540c28355843e 0x177c271836908fa 0x17bc02c816b061e)) (q (w 0x20c1b5435983e6 0xd641aa81d501c2 0x177c1b4847d082a 0x1640b5830f043e) (w 0x11a1acc1f30bde 0xdac1548083010e 0x34c20a81d1035a 0x87c1b482c308fa))) (q (q (w 0x17bc02c816b061e 0xd662bb835903e6 0xd62202c2bd03a1 0x62c2c8435586aa) (w 0x7042f9435586aa 0x11cc31d835f06b3 0x157c02c830f06d2 0x7ce0f985ef06aa)) (q (w 0x93e125824f05dd 0x149c10f81f30649 0x60a0c9c19303e7 0x65c27186330172) (w 0x18ec125824d06b2 0x2e60c9855f08e6 0x15da0c9c0150689 0x6d40e840b98172))))) (q (q (q (q (w 0x92e0c681f2843f 0x179a126c0170689 0x1643268125049e 0x18ec0da8181020a) (w 0x92c2af85770be6 0x2e623980b90b22 0x7520f9c19d03e5 0xc341b442498492)) (q (w 0x17bc02c80b90b8e 0x25c0c4405983e6 0x2e615582f8812f 0x5ca032c05900c9) (w 0x164065417380b2 0x4602c80108197 0xc7a007c059001d 0x16411a41f380b2))) (q (q (w 0x92e02c83f8846b 0x74a02cc0590855 0x141a127c0e704ea 0x114213ac5f70552) (w 0x78a18fc00f0022 0x7dc111800f0022 0x3c008847683ef 0x3c008845a8447)) (q (w 0xc3418085ce864b 0x186c18385d28603 0xaac11143078602 0x6a40958144868b) (w 0x6a615682f8828b 0xb521aac2ad03e9 0x44222435983ee 0xc4c1b4435f801e)))) (q (q (q (w 0x10ae155839087f3 0x6dc1a98485045d 0x36606c82c68867 0x17da0fdc23903f5) (w 0xd8c300423986c6 0x75e0b181d688b3 0x7361bd81cd058d 0xdcc163c2ad0445)) (q (w 0x10222dc37f0656 0x1061bc81bb067e 0x18aa22ec3610c31 0xcac0a5445988b2) (w 0xb3e15982ce88bf 0x164a0ebc1b103ad 0xd84307446386c6 0x11a60b5813488cf))) (q (q (w 0x11ae30e83630bf1 0x1852236c3610c45 0xd842ff44718472 0x11ae235836508ef) (w 0x17fa23fc3630bf5 0xd8c29a44838212 0xd8c2b044858a52 0x118c2cf448d8ad6)) (q (w 0x18e19b806288c7 0x1232204c00f0811 0xd8c283418f831e 0x12561b1859e891b) (w 0x74224bc5a50b31 0x8d224ec1630362 0x2621f0c61307c2 0xb2a0f0c16b03c2)))))) (q (q (q (q (q (w 0x123428944a380de 0x75c2a2448d8106 0x11f42fe8415064e 0x3842e483f90586) (w 0x63c1b180b50372 0x18e42a841d7891a 0xb9c31142c3893a 0x6043378337020a)) (q (w 0x102c31d864d06f2 0x63c0dc81d70586 0x63e0eb8483091a 0x14c17183ef02e1) (w 0x63c242405380e2 0xdfc11a417188c6 0x5c60cf8170831f 0x5c20ebc24106f1))) (q (q (w 0x1a941bd4171810a 0x119412c8398846b 0x3ee07d82b9043a 0x199212cc2370669) (w 0xd8c30a4235846a 0x5c60b884708587 0x5c2171c1b90791 0x74a0b8c085033e)) (q (w 0xdf21e4c0e10362 0x120a1bec247048a 0x66c0b843ef8c62 0x75403882ca82e3) (w 0x53c029407181d2 0x362029c1d50596 0x96c2d540d9856e 0x1162074c3030642)))) (q (q (q (w 0x5c60cf808502e2 0xdea0e6c2b30399 0x14c1bc44598566 0xde419f810e80a7) (w 0x118e31d864d0302 0x9f2238c2b70481 0x9f60ea81d7056e 0x95e14f82570595)) (q (w 0x11c61bc847106f5 0x98c01c83a90871 0x29c03782270416 0x13c21d4c2690596) (w 0x1694119443986c6 0xca41b9448582e2 0xdfc1c882ad091b 0xdc61b88046893b))) (q (q (w 0x9f60ea816f04f9 0xd72252c3630991 0xe721aec379066e 0x10dc21a84170766) (w 0x36402943b384c6 0xfbe1b183ee80a7 0x29a196c32d05f1 0x3f2033c14300ce)) (q (w 0x9840eb40fd8352 0x102c32680d90596 0x104c2278257059e 0x6ac03341a981ce) (w 0xdcc022831d08e2 0xb3c12b81a90532 0x19341f483c1089e 0x102c206840f0826))))) (q (q (q (q (w 0x15440b380e703aa 0x16fc264862701fa 0x12141f7838d06c6 0x6a610583b280cf) (w 0x1544195815d06b9 0xa84165825103aa 0x1752128c51301ce 0xadc0a783ed006e)) (q (w 0x29c03582eb06f2 0x75412884530742 0x121426485ed01ce 0xd8c03385130542) (w 0x89c0d442518692 0xb3c06c82cb00de 0xf042278269014e 0x103420784130876))) (q (q (w 0x16fc2f680e704a2 0x144c15084850992 0x6a61a4806706c6 0xea421a815f0739) (w 0x5c113820b04c6 0x9a406c82cb00e2 0x10ec22781d5014e 0x122424784150742)) (q (w 0x39c1a481a90922 0xa8424284c90bda 0x6a603383630a26 0x94628982530089) (w 0x95c1bc806f0481 0x29c16780d90596 0x103c20983c1089e 0x13242df80e704a2)))) (q (q (q (w 0x19c28982a1090a 0x1be1b181a90c4e 0x1c4344816b0499 0x7bc053826901b2) (w 0xe8421d844f03aa 0x1244244848f082a 0x39c0d4862700de 0x144c15084850bda)) (q (w 0xeca037c06706c6 0xfc0d4c20b08e2 0xb3c06c82cb0456 0x113c05e8269014e) (w 0x19341e8843b0782 0x102c206840f0826 0x39c03781b10792 0x121426485bf0bda))) (q (q (w 0x19c1b185130542 0x1be193861c80cf 0x19c05ec1b70089 0x3660c6853480cf) (w 0xd942d9422b8ad6 0x89c0ef81a8849b 0xb141be80a704d2 0x94615b82ea8353)) (q (w 0x7c00e80210149 0x10ec1e081a8803b 0x102c206840f0c9a 0x29a00fc2cb059e) (w 0x1c03940218486 0xd541bf8372800f 0x7a052c4f90ad2 0xbac15b8413089e))))))) (q (q (q (q (q (q (w 0x1224099831a8353 0xbc428f80530862 0x95c1a6834f0732 0xacc122816102d6) (w 0xb2c0ea82eb056e 0x8941b2835e8267 0xffc245804b0082 0x91426683f307ea)) (q (w 0x5c1344041856e 0xe8421d8133014e 0xa4c2488489011a 0x9140b5851900a6) (w 0x12e07381d505d6 0x18ec0bb864d052d 0x14e01680a7077a 0x39c175824d0081))) (q (q (w 0x23405982d700a6 0xf3407680a50526 0xacc122815f0762 0x94c0ea82eb056e) (w 0xfc2020c0e70352 0x53c0a683790c92 0x12c020851907da 0xbac15b82450322)) (q (w 0x39c02281a903aa 0x7a401c4041833a 0x77c00b816b0482 0x12e07680a48073) (w 0x64401c83ed099a 0x5c0ef839b074e 0xde40538269029e 0x18ec32683a10876)))) (q (q (q (w 0x10422484530896 0xbac15b82b3048a 0x39c0d4825303aa 0x64424f4017808a) (w 0x5e0738017003a 0x5bc130869303a9 0xdcc1568280803b 0x145c299837f0656)) (q (w 0x128c053404189ea 0x103c20983c1089e 0x1ac010807080a7 0x5e073801700a6) (w 0x75c19c8005000d 0x3341bc8069058a 0x5dc32683c106fa 0x512003c40b081e))) (q (q (w 0x12441e683cb0166 0x23c04684710762 0x147c29280bf0526 0x126428c84f50a2e) (w 0x5ac0c8819d0002 0x39c0ea81ef02ba 0x1e2003c0e7000e 0xde419b854f06fe)) (q (w 0x7cc1bf80128043 0x4e010820f06e6 0xfec053811907e1 0x12c00984910742) (w 0x39c0ea815d0322 0x860b8806d0082 0x9ec0bc837f0235 0x4c03b80ef00be))))) (q (q (q (q (w 0x1fc010840b0c9a 0x6740b8800100da 0xa8414c8045000e 0x19c00b829b053e) (w 0x148a009c171090a 0x29c01e8035033a 0x5bc0ea840f0782 0xf04132404b81ce)) (q (w 0xf6073803d02d2 0x12c01e819d0081 0x121400b82a10026 0x7e2009c0bd00ce) (w 0x94400f401786fa 0x7e209844f01ce 0x9041d8800505d9 0xa440ce8518800b))) (q (q (w 0x1a412b8005007a 0xde4066837d02ee 0xf04162840b0c9a 0x104c22782cf081e) (w 0x1607381ab03a6 0x1062b4835b0149 0x14c01a85a30281 0x29c1e683cf0762)) (q (w 0x554098808d0166 0x19941f881a5034e 0x5dc31d80050082 0x19341bc80cd06fa) (w 0x103c1e082c50816 0x74c209844f059e 0x1140c880e70356 0x14e029801e800b)))) (q (q (q (w 0x39c00282a10792 0x19c2428013017a 0x1642468010800b 0x39c02986868027) (w 0xb0a02fc2a1036e 0x4842e64067800a 0x1ae0ea840f07be 0x142c038c2c70001)) (q (w 0x184c20d806b01a6 0x14b4285854908b6 0x1774266804480d7 0x1e6205863b0b5e) (w 0x48418583e10c1d 0x1e2052c1290b9a 0xf7c0528033005a 0x1c2016c1d5081e))) (q (q (w 0x58c285802d01a6 0x1ac0c885630a5a 0x14033848502e2 0x6e40c88562805b) (w 0xcc0ce802c8067 0x1732016c067000a 0x1ae20783c10cf6 0x1c60d88163039e)) (q (w 0xaba035c06b03a9 0xdfc1958373047a 0x2dc035815d0836 0x152203cc52d01ba) (w 0x14b406e807900e2 0x80c21383d880e3 0xcc0ce807080f3 0x12140028067005a)))))) (q (q (q (q (q (w 0x5e0b48016800b 0xb60be86490199 0x160e582670009 0xf408e801f0309) (w 0xa6c14f80068067 0x262003c2990096 0x3ec165404b8cb2 0x69406683790632)) (q (w 0x71422781bd0cde 0x104c31d81770c9a 0x1140d683530816 0x124c05e80e10542) (w 0x67426884e109b6 0x72c0b8819109aa 0x3ec1da84de80cf 0xcdc19c82b305de))) (q (q (w 0xdec0828117022a 0x108c1f880cd06f2 0x102c207863b0c9a 0x13b427084db0926) (w 0x11a038c09505c6 0x1c40ea80d300b2 0x13bc0b58267062e 0x19c2678045093a)) (q (w 0x67426880bd000a 0x72c0b8819109aa 0x5c00c826880cf 0xefc31d864d0876) (w 0x7c0538185077a 0x5e01e80e70066 0x29c0ef81e5077d 0x5e0738033002e)))) (q (q (q (w 0x193414d829f08e1 0x5ac0c2840b003e 0xf424f85590082 0x10bc0b580208033) (w 0x29a010c1cb030a 0x18ec1e083f1022a 0x1fc010840b081e 0x5c14c804700da)) (q (w 0x72c0b882670032 0x6440ce80bd000a 0x19c022805f01ce 0xe840c980a6802f) (w 0x1a2412b827d0922 0x39c00e801f03de 0x29c01c82688033 0x19341d0843b06f2))) (q (q (w 0x6422484530896 0xe940ea82eb0566 0x7400f81ef073a 0xdfc009401981ce) (w 0x1a009c4f50a66 0x4c14880190356 0x5c4133807f087a 0x39c05e80050396)) (q (w 0xb4292851f0932 0x17c27a81910a32 0x5c0ce8067008a 0x72c0b88439000f) (w 0x189c0f6806e8027 0x77c11383b30aa2 0x73413482cb06c6 0x193421d844d06fa))))) (q (q (q (q (w 0xefc1e0813f02d6 0x29c02b8185077a 0x12940198251003e 0x18fa00bc03d01ce) (w 0x6620783c10cf6 0xd8c2a8845f0c4d 0x6140ae813f02d6 0x1b405f801900ae)) (q (w 0x39c00b8299008e 0x2f4003801302e2 0x5e0e58267000a 0x66009805f0089) (w 0x7607e832d0719 0x39c02b813f03a9 0x860738052803f 0x10b41bc834108c5))) (q (q (w 0x541c7839307a6 0xa7c05080a7011a 0x8432683c10536 0x154400f840b081e) (w 0x3cc0c6856b003a 0x17b429a85130126 0x5c07384a50b7e 0x1405e80070026)) (q (w 0x1e1b180190396 0x6e42b181910585 0x8a42e64013800e 0x142c343840f0782) (w 0x11c069806a802b 0x116c1d5841b00b2 0x44c0228015016e 0x99c009817109d2)))) (q (q (q (w 0x4e00385490396 0x19341f882e906f1 0x10bc20580158c76 0xb5c1978222802f) (w 0x1400981010c1e 0x1600382c3000e 0x14296819d0585 0xc2c2ea4005800e)) (q (w 0x6617985ce8027 0x64413385a50211 0x954120401d86c6 0xd5c05880c504be) (w 0x19341d7838b06f6 0x9dc205841102ee 0x48c15382f8803f 0x8a433983dc8043))) (q (q (w 0x38c01a869c805b 0xe6212815a8067 0xf60d280f7021d 0x10616b813905cd) (w 0x8ca029c0d503b1 0xc8c317405f833e 0x1034188801f072e 0x102c32683790672)) (q (w 0x99c2d2805e803f 0xe601c836c80bf 0x14e2033c1910ac9 0x7d420c83330202) (w 0xaa4000837301a6 0xe04133802d09f2 0xb60b58037013a 0xaa41b9833303e9)))))))) (q (q (q (q (q (q (q (w 0x6b40d584f90a72 0x6442b4802d008a 0xb603383050702 0x19e114867304a5) (w 0x1ae153833306e5 0x1812036c58b06d6 0x22c04882b10d42 0x1934022866506f6)) (q (w 0x14335840b0c76 0xd7a037c16b0372 0x1140d5854b00d6 0xe041b2861b00de) (w 0x17c002802d000a 0x23414a8208805b 0xdec31981a7020e 0x1140be83f10cca))) (q (q (w 0x5dc32683df0206 0x19ac205840f0c76 0xafc0c8855d0372 0x168c182805f000a) (w 0x174c0b585cf0956 0xdcc125840880df 0x140c2a082a900d6 0x1bc02281ad0356)) (q (w 0xb60028381005a 0xd94018842106bd 0xb400283810692 0x1444234850e805b) (w 0xcc403581be8063 0x5ac09a845080d7 0xcbc1cf800f0022 0x19c01882a906e6)))) (q (q (q (w 0xc61c08039008a 0xdcc033c32f0685 0x1142c581ab0552 0x1572037c38100d6) (w 0x17442e980a30322 0x1bc31880390062 0xb4018c38104ce 0xaec016c05f000a)) (q (w 0x6c22b80ce80bf 0x59c035851680e3 0x1bc01c8531026a 0x99c1c080450a66) (w 0x18c402f802d000a 0x23c0c1402d80be 0x674016405f8482 0x1ae1528344805b))) (q (q (w 0x82045c1ad0885 0x44c0ed4021870a 0x25612380fa811f 0x26629a819b09e1) (w 0x1752051c63b090d 0x17b42df84c9003e 0x1d4024401f820e 0xcc416d8149028e)) (q (w 0x2dc30e801f0aa2 0x199403d83f106ca 0x2c40d2812b0c76 0x7442058177034e) (w 0x11405e81ad02d6 0x76016801d0ad6 0x7e00e802d0131 0x7a01ec03d07e1))))) (q (q (q (q (w 0x20c289401f86c6 0xd8c00f802d09e2 0x34c1f281d4803f 0x7428982a9008e) (w 0x7c0b5809d04ce 0xd8c05e8005005a 0x12601680d9003b 0x18b403ac6390905)) (q (w 0x199431d840b00f7 0x99c3058091008a 0xb42b5801f0692 0x105403d40998092) (w 0x99c02281250922 0xb42b586230692 0x1e401e407b8092 0x69c034837b0162))) (q (q (w 0x18ec0bb864d02fa 0x11434381ad0816 0xafc0dc801f003a 0x124016856b000a) (w 0x1ec16e809904e2 0x5dc1ea803c80f3 0xa4420580530c76 0xd2409e81ab0c5a)) (q (w 0x1140dc85ed0992 0x296088809280a7 0x1a402980750aa1 0x1e402282dd04ce) (w 0xb400e856b00f6 0x7ca00fc01f0092 0x14e052809302b2 0x18b4029833305f1)))) (q (q (q (w 0x144c00f8491082a 0x14d42b5807b00f2 0xd24024802d003a 0xb4084401d86c6) (w 0xb400e86270c62 0xae41ed8464803f 0xde40aa8319007a 0x5dc32683f1034a)) (q (w 0xd8c00f403d8c76 0x6617e80188093 0xb4c094820b06ad 0x104422a83df075e) (w 0xc84080840d081e 0xa1432f84e680a7 0x8dc13740698c9a 0xa9403ac3730722))) (q (q (w 0x1e60cf828b0702 0x139a034c0690815 0x10cc332837b0d4a 0x193403481b909ae) (w 0x5ac0ea840b0c76 0x1a607084d50372 0x9ac0ff83290721 0x1ec215807480f7)) (q (w 0x133c03484ef06fe 0x6742688191010e 0x13940cf807909d2 0x2142784069833e) (w 0x7e00f80690bfe 0xbea034c1f704dd 0x100a03ac1b90122 0xdc03a40798516)))))) (q (q (q (q (q (w 0x1d627c85030a16 0x5ac240868b0309 0xf7c08181f880f7 0xcc205840f0c76) (w 0x8d2019c30b03a2 0x9ba049c64d0c76 0x41402040a583ce 0x5ac01b8311024e)) (q (w 0x2ce20586868083 0x158c29680170a91 0x24c0594017836e 0x2de04385128167) (w 0x7c0e980c581ba 0xad407381e0819b 0x5ac045825c819f 0xccc029854481ab))) (q (q (w 0xdcc06980bb03aa 0x5ac06a8275008e 0x17e42fa85fd060a 0xafc04e802d0a52) (w 0x24412e40478702 0x141c06e81ad03ba 0xdcc19480ba81a7 0x17d401b80d30552)) (q (w 0xe04023802d0a52 0x34e01685fc808f 0x3560b1833d030d 0x17da06cc02d0b91) (w 0xb429485f5019e 0xa3c25b80cf81a6 0x11e04e80d9008e 0x1b427c80910065)))) (q (q (q (w 0x374284850d09fe 0xe040b5800306a2 0x772001c305006e 0x144404880dd035a) (w 0xdc00186090ad2 0x18ec33240038322 0x146412980910816 0x143a019c52b09ea)) (q (w 0x1b628484f90216 0x64401980790005 0x1992001c047010e 0xdc04880dd0d46) (w 0x14cc30485690a22 0x181406a854681c3 0x1824219851081c7 0x85c1a8816b0836))) (q (q (w 0x11c076c087006e 0x39c02540ef8006 0x14cc29682b5045e 0x12e00180ef0a56) (w 0x38c08d82ab0649 0x38e1bf8509035a 0x10cc0ee80910ac5 0x6440718075035a)) (q (w 0x1d60438037042e 0x46c28b81ab03a5 0xbac2488299082a 0x14b407382b5045e) (w 0x12c1bf80750a56 0x140a001c0470006 0x644043855d0116 0x195a03ac16b0097))))) (q (q (q (q (w 0xdfc152804b0236 0x10cc04385028097 0x1d42e9804b0b9a 0x11c00185230b96) (w 0xe05e801f008a 0x56c03784690bf5 0xd42023c20501a6 0x384036816b01ba)) (q (w 0xb8c2e9404b806e 0x56c025855d0ba2 0x8140238191010e 0x362023c6310062) (w 0x11c076804b819e 0x10cc043851080db 0x172a037c6090c26 0x12c037806d00ea))) (q (q (w 0xca023c18f008e 0xb42948191010e 0x7c0018045008e 0x742e94003817a) (w 0x8dc1b940338b92 0x11e1dc82a504de 0x902025c4070005 0xebc15b82b301e2)) (q (w 0x78412481eb05a2 0x96c03084110d1e 0x16a42fb818501ce 0x740b585f90966) (w 0xc1401980d3006e 0x85c0b5835080c3 0xd4a036c037010e 0x184c288806f8366)))) (q (q (q (w 0x1572036c08700da 0xd4c20581910126 0x21c03685cd0a06 0x12c0228061050a) (w 0x18600f8003017a 0x141a036c1ab01a9 0x46c05d82ad00de 0x17dc073806d0a8a)) (q (w 0xdc1bf802d0bf2 0x2f400f804501b2 0x12da025c04b00c2 0x184001804b050a) (w 0x11c01685288097 0x832023c2870702 0x1a240fe8299014a 0xac4211844f04f2))) (q (q (w 0x1a1c127840f0826 0x39c29983fd04b6 0x13d40d685230a5a 0x11425b8285010e) (w 0x11c0168529050a 0x12c00f80bd0006 0x17f41718560808f 0xe401881910bf6)) (q (w 0x17ea018c381013e 0x9240fe833b02b6 0xc4412d807b01ce 0xb42fe85f702d6) (w 0x11c01880bd0066 0x11c318801f0006 0xa1415280688063 0x157402085688067))))))) (q (q (q (w 0x104400a83df075e 0x162c02b840b081e 0x1f41008639002e 0x21c01980450322) (w 0x12dc00f80bd013a 0xc0238031050a 0x1140598518802f 0x7c043819109ea)) (q (w 0xb42948285017a 0xe0ce8003002e 0x5e09781f10419 0x49a016c0030905) (w 0x19341ef837900c6 0x752018c40b081e 0x1c43118031018a 0x814305862702d6))) (q (q (w 0x14d4185801f006e 0xc016861d0baa 0xc0108045036e 0x11421980b68063) (w 0xc430a802d0c16 0x1a1c05b40318006 0x15ac319863b0816 0xc305801f031a)) (q (w 0xb402281b70062 0x3741f281d2805b 0x1140db8003003e 0xc4045822a8063) (w 0x1140d5860b003e 0xc010862702ce 0x189c04c85ff016e 0x18c0030042)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,990908477529653400),(1,136897721466945),(2,123153825833025),(3,1008876142029611073),(4,2150098839976533167854894152990724),(7,1671315),(8,1671331),(9,1116958685332807721),(10,15238051006221161816119),(11,16471893540717527944030249403075268947802437644155158423289862),(12,125352446599271),(13,1720444884228038718),(14,69826572361793),(15,69827041959960),(16,136355616923768),(17,141303955308608),(20,15973802119),(22,1026938371308453953),(24,8301998673316597473325),(29,13691781184),(30,8376949636931804735936859004657704),(34,58),(36,8523522113),(41,794791661212995920788770365481),(44,14832394397),(47,3456788387992239434457596863935002823998177286),(50,95668115996806),(51,130307497230380),(52,125908847100117),(53,14832803936),(57,234972378682401629920674220171352545369729375154601990),(60,136905372737749),(62,9187446939738518765720),(71,9482617362365916839977),(73,124829560836994047848964151),(74,18445188629502782599727253331441336326),(75,968378385771577503),(76,7895778486678645809217),(77,963857191877664914),(81,1860020734655848489),(84,2097278),(85,130305014210624),(90,125358553636948),(91,136353737015324),(92,136354274648184),(97,1153042463771328556),(99,1876053),(101,105015240040582),(102,792356586402344481472276578364),(104,15301853305),(107,125357211164736),(109,4685738737338488635400),(116,111225344823623436009480237),(122,1153057858813624364),(133,3800421132487614603289),(143,136355617022072),(144,89464679944432381115793433),(145,1153057860223729784),(150,106179065807071620372715647736749119029252),(151,2576128492272047016320048250077190),(171,4685981958111478079561),(172,16108085425),(173,16108019910),(182,136902083084342),(185,1085464828586475654),(187,3383611),(189,14295220252),(190,1396148323769114649),(221,1720444883556638767),(241,108312768168070),(247,11806488226453558517792),(248,2150185509078721673959301611405318),(249,1062946280693850269),(253,15302434957),(256,1884359),(258,1753287),(259,10872832079),(264,10330613578273650876441),(270,277332120402588647808542720046),(271,11806208974139200823344),(272,112710814679174),(273,15034056800),(280,17181581517),(284,123159530381408),(293,15906218147),(297,11806488200064876650521),(300,1080994217999245484),(315,38387564232380474274070576),(317,1080969475564830879),(319,33615953909756450349054972688480033772165342150662),(324,572019281995685929),(337,12987016787980898795549),(350,21542936680),(379,126451958292585),(380,16644669560),(383,126455112474729),(384,125352446664809),(386,131956697014313),(387,131956697145449),(399,15436709990),(419,9150666049826107293801),(425,11806353092076257107997),(428,15839568085),(431,15302492260),(440,1157541663205425193),(442,12987079838376621506589),(453,11584834533905108541466),(458,89464347790447414392070149),(464,3547417),(465,564532698138107373520033136656),(470,1032232),(471,3481969),(475,136355348521080),(476,1026944424528748748),(477,125352446599209),(480,3449113),(481,990910679572824198),(482,141303955193920),(483,15369707733),(484,11806353092076256993309),(491,4685981958108927680553),(497,3547433),(499,1261030437799796741),(501,3547437),(504,1396185707433091110),(507,1026941675816788172),(508,206716306792489),(512,1080989263015518249),(514,4464580475937247166512),(522,3547457),(526,250085952602926880966257614870),(529,3449161),(537,4685909891719199416349),(543,10872832126),(544,11806353092076055748637),(546,125355198398564),(547,15905792112),(551,3514721),(556,1720444883154198590),(558,126459139006566),(560,105563989098560),(563,125359358943328),(565,16644866260),(566,136354877718629),(570,3449209),(571,136353669750868),(575,126458065264742),(576,99136086609449551411879961),(586,136352327442496),(587,116561118265408),(599,136903425425472),(614,51510160895823749418672850371321397252),(678,10330613570577740668953),(685,11584834534455804010531),(722,1876180),(732,10957874945921974403120),(734,34155733455309677091069977),(791,2150158270771006118228631549427716),(792,1974501),(797,3383607),(801,1582191373794443236556237485244420),(806,3383679),(808,26296534932603932728623129),(810,1720444882952609847),(818,1396185707433091094),(821,11806488200064943972400),(823,1396172513494884393),(828,1876173),(829,1261048030589878297),(830,10330613570576129957913),(834,136899667165212),(835,11806208975238712238105),(836,12987016787981905764384),(840,141303955308640),(842,1876094),(843,1032277),(844,14966546578),(847,16711139392),(851,95668115996730),(856,141303955062848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2304831,get4 s2304831 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2304831 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xcc416a826d00d1 0x17fc15280310aa2 0xc01086270132 0x2dc2ff402d805a) (w 0xb430a80070866 0x1e02280030c16 0x14d40c680930ad5 0x1874181816700a6)) (q (w 0x7c343840b0baa 0x21c2898045036e 0x189c00e85ff0506 0xb600180070042) (w 0x52c07c815905cd 0x188c01685510292 0x1a1c205864d0036 0x7ec11b8045036e))) (q (q (w 0x9bc26583c30772 0xa0c0438513054a 0x189c00e85ff000e 0x1a400f80030042) (w 0x742ff82a50506 0x1c00180210c4e 0x4340468016803b 0xbd40dd82e1067e)) (q (w 0x18ec01e83f10cca 0x5e326837906f6 0xc00e80050bfd 0x103c1e0867a800b) (w 0x14d42ea804504a6 0xc00e861501ce 0x1400180b7003e 0x3a415980168043)))) (q (q (q (w 0x193421183af06f6 0x334205840f0822 0x13242df801f0356 0x7430a85d50bda) (w 0x6342b581b90226 0x1140018021000a 0x17c0158212805b 0x4bc00482a30606)) (q (w 0x54418c801703e2 0xde41ba808d01ee 0x19941f881a506f6 0x5dc3268423089e) (w 0x102c20784130c76 0x6e407381ad04a6 0x7c022802d016e 0x17542f684c90b7e))) (q (q (w 0x15ac089801d0c2a 0xc0108005031a 0xedc13682d48013 0x114129840b0126) (w 0x6e4004861d016e 0x84002818d0ad6 0xe0038003003e 0x1600180490169)) (q (w 0xc3c20240078b4a 0x12434b400982d6 0x760c6851a802f 0xdb200fc2d70a95) (w 0x32404d4021850a 0x15441c1853c8057 0xa14137402d8006 0x1ac4145836c8063))))) (q (q (q (q (w 0xe612583728067 0x70c0d2815306f1 0xc00b8600807b 0x11e125814a8083) (w 0x704049841f0901 0xa140fe80450b1a 0x16842cb855700fa 0x31c06b404989b2)) (q (w 0x12c04285928097 0x31c03c859280a7 0x1e42ce40578b3a 0x164c02b80d680bf) (w 0xd942c9405780be 0xdda010c3c50042 0x168417282b5066e 0x15c2cb810b0b36))) (q (q (w 0x17e02984d90aae 0x193402f819d0a39 0x21c27e8211077a 0x165410283650b26) (w 0x155c02984d90042 0x860c880570b2e 0xf1c2cc4057892e 0xf14010805706da)) (q (w 0x5fc02480218b1a 0x24a024c05302da 0x1f42ca40578382 0x842cd820102ae) (w 0x163402985a10b2e 0x56c024820480bf 0x17c01083490a3a 0xce15f80328093)))) (q (q (q (w 0x67401981910091 0x2b4057812c8067 0x48a024c1a7034a 0x842cf405f8172) (w 0x5c04385fa80c3 0x1a6129858080c7 0x103c23a82ff06d1 0x18c287862500d2)) (q (w 0x644311808509da 0x166c003818d0b36 0xc7a003c18b0c4a 0xcbc18f4063854e) (w 0x18e1c4806306e6 0x18c30c819908d9 0x1a6197845c80c7 0x1a41b982ab08fd))) (q (q (w 0x1a60cc8623063e 0xe52036c1c70145 0x394266807302ca 0x199404681c101be) (w 0x23a037c3f1020e 0x1a40cb850f010e 0x9fa038c1950a62 0x16040be86550582)) (q (w 0x1c406f82a3053a 0x193431d85b70982 0x11e41d7847b089e 0xda4239862500da) (w 0x13b40318611061e 0x14c40cc8623032e 0xa640038567032a 0x1bc04a82ca80e3)))))) (q (q (q (q (q (w 0x19541bc82b30672 0x1c42c0817d0382 0x18ec2f285b70982 0x11f41f1864d02ee) (w 0x1894036847b089e 0x1844187836908e6 0x188c0cb84ed00c6 0x159c0ca85310332)) (q (w 0xf9c3174071800e 0xd2c03782cb045a 0x23408382b3062a 0x19941f8865506f2) (w 0x13042c0817d0382 0x5dc31d85e50b6e 0x11f41f183a10c9a 0x1894036847b089e))) (q (q (w 0x13b4187836908e6 0x159c0ca853100e2 0x188c0318611000e 0x1882031c1970332) (w 0x18e0348063070e 0x6d434380870a1d 0x18c2cd80070ace 0x1882003c47d082a)) (q (w 0x1c1b482f70c62 0xd8430c808509da 0x1892003c58108fe 0x18c2cd80070006) (w 0x18e008813a800f 0x10fa034c18b0941 0x622036c00d0016 0x16c01380250392)))) (q (q (q (w 0x9603484a100ba 0x6c013c631098d 0x6e3268361097e 0xcdc00d80290985) (w 0x193401281b906f2 0x704353401b88e6 0x65424d866f00d3 0x15402e805b004a)) (q (w 0x154034406f8c76 0x96012805d00b6 0x941bc83370051 0x6c253806f0986) (w 0x12fc34a84730c9a 0xc34013401b86c2 0xda41b084bf095a 0xc036401b8036))) (q (q (w 0xc21f40258036 0x2c0128460804f 0x54003400b801a 0x1e1738006801b) (w 0x2a00ac01b0995 0x1112005c0150332 0x2c0f1836105b2 0xd9c013401585f2)) (q (w 0x560058221002a 0x19200dc1af0091 0x2c0b940258016 0xa600580ca804f) (w 0x18a2005c00b03c5 0xd9c0d0859d0006 0xdcc19784668093 0x119a02ac22300d6))))) (q (q (q (q (w 0x8e402a836f06b2 0x1540cc861480ab 0x165c001861680b7 0x3202ac05500b6) (w 0x3c103400d8382 0xe2402a405b8022 0x1961c0805480bb 0x152034c0eb00a9)) (q (w 0xe1402a406d8516 0x1c6146805480df 0x152039c2a900a9 0xa0c02a4075854e) (w 0x156166805480f3 0xb6416b823700b5 0x85410c804f0746 0x13610d804d00a2))) (q (q (w 0x17b400181990b1d 0x1362f8804d06c2 0x14f2027c07506e5 0x4dc0124051802e) (w 0x5c0ce8494804b 0x9ec03b802480b7 0xac0148188804b 0x7cc156803906e2)) (q (w 0xae07c813700c6 0x2fc0a580250291 0x602c8000804b 0xaa012c0ab0049) (w 0xa401380f9012e 0x68c12580470292 0x2fc01283490042 0x1fc230808304ce)))) (q (q (q (w 0x20c13380010a3a 0x5c02d807f08c2 0x4400a400180a2 0xb62012c03b001e) (w 0x19e400780110016 0x4602e804e8017 0x18ba013c04d0c85 0x13400d4029809a)) (q (w 0xae036836c8037 0x68c28e83670005 0xee03a80248073 0xa2023c4770bf1) (w 0x1802014c0af0162 0x13e05a804d8006 0x164c05a81990bfd 0x1342c9404f809e))) (q (q (w 0x13e2d2804e809b 0x5ea028c1b50ca1 0x67c279804101ba 0xe842a6405986ce) (w 0x1832031c46f00b7 0xa64018841d04e6 0x1a2416481e705a2 0x10a422984810426)) (q (w 0xdc031835700b6 0x96c181808509e6 0xd9c020805902d6 0xeb41bf86290046) (w 0xd8428640238d22 0xcdc16f80068063 0xd940274007820a 0x6e2ad801a80b3))))))) (q (q (q (q (q (q (w 0x6a02dc1950a69 0x154a00dc043007e 0x6642a8402d805a 0x14f400180a8807f) (w 0x9ba016c02d007e 0x9a01fc37304b2 0x7a013c02f006a 0x152c033802d06c2)) (q (w 0x15fa00fc02d06c2 0x16e4090402d8016 0xd604384ae805f 0x21c01a800b008d) (w 0xe2c2ad8028806b 0x1e402b4029835e 0x11e0e081a48087 0xbe2029c05309b1))) (q (q (w 0x4c30e405780ea 0x187c00185988027 0xc3c31885d280c7 0x2c1b084ea80cf) (w 0xca4012406d8006 0x1ee1fc85ce80ef 0x167400b80870bf9 0x51c00f407d832a)) (q (w 0x102c02186088107 0x3740d6868700a2 0x18a40da807d0a22 0x13bc2b480170bfa) (w 0x16742c1819b031a 0xde40038368802f 0x18ec32684750302 0x1444220840b081e)))) (q (q (q (w 0x6dc024862700fa 0x1c0c68568800f 0x167400b85830c52 0x5d400f4007832a) (w 0x10e195801e802f 0xcd200fc333003d 0x4f401f4049827a 0x8dc11d826e807f)) (q (w 0x19401d80c280a3 0xac020403b8332 0xae03283670076 0x175a01dc09101b5) (w 0x2a403180238046 0xd9c00181cb0016 0x341de867a80c7 0x84022858d07ae))) (q (q (w 0x1a7c042819d0072 0x13f406f81910aae 0x18c0cc8053010e 0x16f42c640398056) (w 0x14c010800109fa 0xd9c020804d0a3a 0xe40cc819d0056 0xae00385328003)) (q (w 0x84001837f0151 0x861b383490332 0x1a1201cc36106bd 0x1061b385150006) (w 0x11a00ac0810029 0x2c01840478256 0x2a2018c0410a26 0x18ac005861f0046))))) (q (q (q (q (w 0x10603480308047 0xc2011c0d10045 0x136043867b01ba 0x42011c00b0045) (w 0x21c0184053803e 0x196001859e80c7 0x222034c349088d 0x1d4035800f032e)) (q (w 0x1bc034837300e6 0x47c00882f8801f 0x1662007c021001e 0x3c3188059000a) (w 0x1ac1b940598046 0x1bc007807700b2 0xc4c03385ce801f 0x8400940598612))) (q (q (w 0x4e02c800b060a 0x1660cb80650d2d 0x16602c80850bfd 0xd4032c1ab0afd) (w 0x58c15e80350cd6 0x8c0098267006a 0xa407f81428027 0x11f40bb83eb0036)) (q (w 0xce41b481c108e6 0xc7400f816504ee 0xd7c0e082250022 0x12f42d980a9005a) (w 0x17400784010c36 0x103c23a807a8023 0x1940b1857f043e 0xc4009846a8037)))) (q (q (q (w 0x6c2cc83670022 0x4e11280248023 0x17fa00dc00b08d5 0x402c401f8002) (w 0x1e0038346804b 0xfa014c02100bd 0x1fc01840358016 0xc60608030807f)) (q (w 0xce0258033009d 0x6a025c05107ed 0xe1c014401b8042 0xdcc15580388053) (w 0xe1c00d80290016 0x6c0148349088e 0x28407980268037 0x11a00ac015014e))) (q (q (w 0xd842bf402782ee 0x11e03180048073 0x136042804d00d9 0xe60db80390005) (w 0x74400781670055 0x1552027c1b10792 0x15d42b8801d002a 0x10541d0825303de)) (q (w 0x1b406e836908fa 0xc1838005010a 0x9c20540158056 0xd4c0d685650106) (w 0x14bc2bf818d002e 0x54007804306c2 0x4c10e40158006 0x16cc0d2803d0632)))))) (q (q (q (q (q (w 0x114180801906f2 0x6c40e5836906c2 0x19340bb800308b2 0x13c20784750816) (w 0xc1c1b44013802a 0x103c23a8013001e 0x4e0018015009e 0x6b400780090ba5)) (q (w 0xe84026857506a6 0xeec1b4847d082a 0xe400280030026 0x1e40254009808e) (w 0x187418185d48027 0x8a003c307000e 0x19ec2e740098012 0x15434c8030802b))) (q (q (w 0x166200bc041007e 0xba00cc0090332 0x1004297401d84b6 0x14bc06f8014804f) (w 0x16640cb819509d6 0x5623e83a10012 0x16640ca802706d1 0x5400c861d0012)) (q (w 0x240ca8598802b 0x240c58598804f 0x166400d80148057 0x18c23540158012) (w 0x11aa00ac019002a 0x6e00c801500d6 0x6bc118823f002d 0x441b9802d0092)))) (q (q (q (w 0x3c00c861d0036 0x242cc801500ba 0xd7a007c02b0aca 0x242cc801500a6) (w 0x3c013852e8013 0x3e1b080098012 0x22008c0330b3d 0x94278401586ca)) (q (w 0xa423540178002 0x13c400e85d48033 0x189c01485fe8037 0xc00c8060803b) (w 0x189a00cc0210046 0x8c00180610332 0x4200cc00f0032 0x86011800300b6))) (q (q (w 0xc840b281970035 0xd2400380210202 0xc00880090032 0x62c2b540078046) (w 0x182c27880370076 0xd4022801300e2 0x1c02e806b06e6 0x4400c83490042)) (q (w 0x11ac2ea80230006 0x8c00180110332 0x1ac07a4007801e 0xe00180108013) (w 0x1c000805d0011 0x3c0014009801e 0x3d2004c0230012 0x1c000805d00ae))))) (q (q (w 0x8c00480050022 0x1c00f4005801e 0x260078063002a 0x36022800d0045) (w 0x175400683bd0cf9 0x15ac00b805b0012 0x3c00180070002 0x72002c023000a)) (q (w 0x16c2b580050512 0xc00a80070002 0xa000c023001e 0x400780230316) (w 0x16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h64 h66 h82 h90 h94 h100 h113 h116 h125 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u28 := (R u92 Z1394 92)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2304831 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1788,Z3596,(R Z4139 u127 127)⟩,⟨(R u90 (R u74 Z476 74) 90),(R (R Z2222 u105 105) u123 123),Z3868,(R u90 (R u74 Z476 74) 90)⟩,⟨Z877,Z2658,Z3967,Z877⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u126 Z3302 126),(R Z4060 u93 93),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1890 101),Z3653,Z4158⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z2342,Z3906,(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z991 u28 28),Z2766,Z3986,(R Z991 u28 28)⟩,⟨(R u92 Z1438 92),Z3339,(R Z4078 u127 127),(R u92 Z1438 92)⟩⟩,⟨⟨Z263,(R u37 (R u7 Z1962 7) 37),Z3752,Z263⟩,⟨(R Z702 u94 94),Z2437,Z3929,(R Z702 u94 94)⟩,⟨Z1095,Z2821,(R Z4005 u100 100),Z1095⟩,⟨Z1566,Z3434,Z4098,Z1566⟩⟩,⟨⟨(R u71 Z331 71),Z2031,Z3823,(R u71 Z331 71)⟩,⟨Z774,Z2613,Z3949,Z774⟩,⟨Z1191,(R u58 (R u57 Z2948 57) 58),Z4041,Z1191⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3512,Z4120,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1830,Z3613,Z4143⟩,⟨(R u74 (R Z488 u66 66) 74),Z2259,Z3882,(R u74 (R Z488 u66 66) 74)⟩,⟨Z922,Z2662,Z3972,Z922⟩,⟨(R (R Z1393 u89 89) u123 123),(R u126 Z3306 126),Z4065,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 Z1907 37),Z3660,(R Z4164 u127 127)⟩,⟨(R u92 (R u74 Z588 74) 92),(R u126 Z2371 126),Z3914,(R u92 (R u74 Z588 74) 92)⟩,⟨(R Z996 u28 28),(R u126 Z2793 126),Z3990,(R Z996 u28 28)⟩,⟨(R (R Z1473 u25 25) u61 61),Z3359,Z4085,(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u101 (R u71 Z1988 71) 101),Z3758,(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z736 71),(R (R Z2460 u44 44) u64 64),Z3933,(R u71 Z736 71)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2859,Z4010,(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z1603 u93 93) u127 127),Z3443,(R Z4105 u100 100),(R (R Z1603 u93 93) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z2139 u10 10) u41 41) u44 44),Z3828,(R u7 Z338 7)⟩,⟨Z778,(R (R Z2643 u113 113) u116 116),Z3953,Z778⟩,⟨Z1199,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4046,Z1199⟩,⟨Z1723,Z3528,Z4124,Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1843 u44 44),Z3617,Z4148⟩,⟨Z503,(R Z2275 u100 100),Z3886,Z503⟩,⟨Z947,Z2666,Z3976,Z947⟩,⟨(R u92 (R u90 Z1424 90) 92),Z3321,Z4069,(R u92 (R u90 Z1424 90) 92)⟩⟩,⟨⟨Z157,(R u101 Z1933 101),Z3670,Z157⟩,⟨Z609,Z2382,Z3920,Z609⟩,⟨Z1032,(R u126 Z2797 126),Z3994,Z1032⟩,⟨Z1514,Z3386,Z4090,Z1514⟩⟩,⟨⟨(R u7 Z316 7),Z2011,Z3763,(R u7 Z316 7)⟩,⟨(R u71 Z751 71),Z2560,Z3940,(R u71 Z751 71)⟩,⟨(R u7 Z1141 7),(R Z2880 u64 64),Z4014,(R u7 Z1141 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3452,(R Z4109 u100 100),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z2170,Z3854,(R u7 Z344 7)⟩,⟨Z810,Z2648,Z3957,Z810⟩,⟨Z1205,(R u126 (R u125 Z3187 125) 126),(R Z4051 u93 93),Z1205⟩,⟨Z1728,Z3572,(R Z4130 u127 127),Z1728⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1879 37),Z3632,Z4153⟩,⟨Z540,Z2329,Z3899,Z540⟩,⟨Z976,(R u37 Z2716 37),Z3982,Z976⟩,⟨(R u92 (R u90 Z1433 90) 92),Z3328,Z4073,(R u92 (R u90 Z1433 90) 92)⟩⟩,⟨⟨Z164,(R u101 Z1938 101),Z3696,Z164⟩,⟨Z656,Z2404,Z3925,Z656⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z2808,Z4000,(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1560,Z3424,Z4094,Z1560⟩⟩,⟨⟨(R u71 Z322 71),Z2026,Z3791,(R u71 Z322 71)⟩,⟨Z768,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3945,Z768⟩,⟨(R u71 Z1165 71),(R Z2906 u116 116),Z4036,(R u71 Z1165 71)⟩,⟨(R u92 Z1650 92),Z3505,Z4115,(R u92 Z1650 92)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2217 u105 105) u123 123),Z3862,(R u71 Z369 71)⟩,⟨(R u65 Z849 65),Z2653,Z3963,(R u65 Z849 65)⟩,⟨Z1229,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4056 u93 93),Z1229⟩,⟨(R (R Z1760 u66 66) u100 100),Z3578,Z4134,(R (R Z1760 u66 66) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1791,Z3599,Z4140⟩,⟨(R u90 (R u74 Z478 74) 90),Z2250,Z3875,(R u90 (R u74 Z478 74) 90)⟩,⟨Z880,Z2659,(R Z3968 u100 100),Z880⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u126 Z3303 126),(R Z4061 u93 93),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3654,Z4159⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z2344,(R Z3908 u93 93),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R Z992 u28 28),Z2769,(R Z3987 u100 100),(R Z992 u28 28)⟩,⟨(R u92 Z1445 92),Z3341,(R Z4079 u100 100),(R u92 Z1445 92)⟩⟩,⟨⟨Z264,(R u37 (R u7 Z1971 7) 37),Z3754,Z264⟩,⟨(R u7 Z716 7),Z2439,Z3930,(R u7 Z716 7)⟩,⟨Z1102,Z2824,Z4007,Z1102⟩,⟨Z1568,Z3436,(R Z4102 u127 127),Z1568⟩⟩,⟨⟨(R u71 Z332 71),Z2034,Z3824,(R u71 Z332 71)⟩,⟨Z775,(R (R Z2615 u49 49) u59 59),Z3950,Z775⟩,⟨Z1193,(R u58 (R u57 Z2949 57) 58),Z4043,Z1193⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3515,Z4121,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1831,Z3614,Z4144⟩,⟨Z493,Z2261,Z3883,Z493⟩,⟨Z926,Z2663,Z3973,Z926⟩,⟨(R u92 (R u90 Z1421 90) 92),Z3307,Z4066,(R u92 (R u90 Z1421 90) 92)⟩⟩,⟨⟨Z152,(R u37 Z1912 37),Z3663,(R Z4166 u127 127)⟩,⟨Z599,(R u126 Z2372 126),(R Z3915 u100 100),Z599⟩,⟨Z1023,(R u126 Z2794 126),Z3991,Z1023⟩,⟨Z1502,Z3382,Z4086,Z1502⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u101 (R u71 Z1997 71) 101),Z3759,(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z739 71),(R (R Z2461 u44 44) u64 64),Z3934,(R u71 Z739 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2862,Z4011,(R (R Z1128 u82 82) u94 94)⟩,⟨Z1606,Z3445,(R Z4106 u100 100),Z1606⟩⟩,⟨⟨(R u7 Z339 7),(R u74 Z2156 74),Z3829,(R u7 Z339 7)⟩,⟨Z800,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3954,Z800⟩,⟨Z1200,(R u92 Z3097 92),Z4047,Z1200⟩,⟨Z1724,Z3534,Z4125,Z1724⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1844 u44 44),Z3618,Z4149⟩,⟨Z509,(R u37 Z2278 37),Z3895,Z509⟩,⟨Z970,Z2667,Z3977,Z970⟩,⟨(R u92 Z1425 92),Z3322,Z4070,(R u92 Z1425 92)⟩⟩,⟨⟨Z158,(R u101 Z1934 101),Z3674,Z158⟩,⟨(R Z621 u5 5),Z2385,Z3921,(R Z621 u5 5)⟩,⟨Z1041,(R u126 Z2799 126),Z3995,Z1041⟩,⟨(R (R Z1526 u26 26) u62 62),Z3388,Z4091,(R (R Z1526 u26 26) u62 62)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2022,Z3764,(R u7 (R Z317 u5 5) 7)⟩,⟨Z758,(R Z2564 u49 49),Z3941,Z758⟩,⟨(R u7 Z1145 7),(R Z2881 u64 64),(R Z4016 u127 127),(R u7 Z1145 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3500,(R Z4110 u100 100),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z360,Z2188,Z3858,Z360⟩,⟨Z811,Z2649,(R Z3959 u127 127),Z811⟩,⟨Z1212,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4052 u93 93),Z1212⟩,⟨Z1730,Z3574,(R Z4131 u127 127),Z1730⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),(R u37 Z1880 37),Z3645,Z4154⟩,⟨Z541,Z2330,Z3900,Z541⟩,⟨Z977,(R (R Z2722 u49 49) u61 61),(R Z3983 u93 93),Z977⟩,⟨(R u92 (R u90 Z1434 90) 92),Z3330,Z4074,(R u92 (R u90 Z1434 90) 92)⟩⟩,⟨⟨Z247,(R u101 Z1939 101),Z3708,Z247⟩,⟨(R Z675 u10 10),(R (R Z2432 u109 109) u127 127),Z3926,(R Z675 u10 10)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z2811,(R Z4001 u93 93),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z1562,Z3427,Z4095,Z1562⟩⟩,⟨⟨(R u71 Z327 71),Z2028,Z3803,(R u71 Z327 71)⟩,⟨Z769,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3946,Z769⟩,⟨(R u71 Z1174 71),(R Z2907 u116 116),Z4037,(R u71 Z1174 71)⟩,⟨(R u92 Z1651 92),Z3506,Z4117,(R u92 Z1651 92)⟩⟩,⟨⟨(R u1 Z398 1),(R Z2218 u105 105),Z3863,(R u1 Z398 1)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2654,(R Z3964 u93 93),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,⟨Z1231,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4057 u93 93),Z1231⟩,⟨(R (R Z1761 u66 66) u100 100),Z3579,Z4135,(R (R Z1761 u66 66) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1813 u100 100),Z3601,Z4141⟩,⟨(R u90 (R u74 Z482 74) 90),Z2252,Z3880,(R u90 (R u74 Z482 74) 90)⟩,⟨Z917,Z2660,Z3970,Z917⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u126 Z3304 126),(R Z4062 u93 93),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1905,Z3656,(R Z4161 u127 127)⟩,⟨(R (R Z571 u28 28) u44 44),(R u126 Z2367 126),Z3909,(R (R Z571 u28 28) u44 44)⟩,⟨(R Z994 u28 28),(R u126 Z2790 126),Z3988,(R Z994 u28 28)⟩,⟨(R (R Z1469 u25 25) u61 61),Z3351,(R Z4080 u100 100),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨Z266,(R u37 (R u7 Z1973 7) 37),Z3755,Z266⟩,⟨(R u7 Z720 7),Z2444,Z3931,(R u7 Z720 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2829,Z4008,(R (R Z1123 u82 82) u94 94)⟩,⟨Z1569,Z3437,(R Z4103 u100 100),Z1569⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2059 u100 100),Z3825,(R u71 (R Z333 u69 69) 71)⟩,⟨Z776,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3951,Z776⟩,⟨Z1195,(R u58 (R u57 Z2954 57) 58),Z4044,Z1195⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3519,Z4122,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1839 u44 44),Z3615,(R Z4146 u127 127)⟩,⟨Z496,Z2262,Z3884,Z496⟩,⟨Z932,Z2664,Z3974,Z932⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z3315 u127 127),(R Z4067 u100 100),(R u92 (R u90 Z1422 90) 92)⟩⟩,⟨⟨Z155,(R u37 Z1913 37),Z3665,Z155⟩,⟨Z602,(R u126 Z2375 126),(R Z3916 u100 100),Z602⟩,⟨Z1025,Z2795,Z3992,Z1025⟩,⟨Z1503,Z3384,Z4088,Z1503⟩⟩,⟨⟨(R u7 Z306 7),(R u101 (R u71 Z1999 71) 101),Z3760,(R u7 Z306 7)⟩,⟨(R u71 Z746 71),Z2485,(R Z3938 u127 127),(R u71 Z746 71)⟩,⟨(R u7 Z1135 7),Z2869,Z4012,(R u7 Z1135 7)⟩,⟨Z1609,Z3446,(R Z4107 u100 100),Z1609⟩⟩,⟨⟨(R u7 Z340 7),(R u74 Z2158 74),Z3830,(R u7 Z340 7)⟩,⟨Z807,(R (R Z2645 u116 116) u123 123),Z3955,Z807⟩,⟨Z1201,(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4049 u127 127),Z1201⟩,⟨Z1726,Z3545,Z4126,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1873 37),Z3619,Z4150⟩,⟨Z515,(R u37 Z2291 37),Z3896,Z515⟩,⟨Z973,(R u37 Z2703 37),(R Z3979 u127 127),Z973⟩,⟨(R u92 (R u90 Z1431 90) 92),Z3324,Z4071,(R u92 (R u90 Z1431 90) 92)⟩⟩,⟨⟨Z159,(R u101 Z1936 101),Z3689,Z159⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z2388,Z3922,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R Z1046 u5 5),(R Z2802 u117 117),Z3996,(R Z1046 u5 5)⟩,⟨Z1554,Z3390,Z4092,Z1554⟩⟩,⟨⟨(R u71 Z319 71),Z2023,Z3776,(R u71 Z319 71)⟩,⟨Z764,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3943,Z764⟩,⟨(R u7 Z1148 7),(R Z2884 u64 64),(R Z4034 u93 93),(R u7 Z1148 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3501,(R Z4111 u100 100),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3860,(R u71 Z363 71)⟩,⟨(R u1 Z817 1),Z2650,Z3960,(R u1 Z817 1)⟩,⟨Z1221,Z3231,(R (R Z4053 u93 93) u100 100),Z1221⟩,⟨Z1735,Z3575,Z4132,Z1735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R Z1888 u5 5) 37),Z3651,Z4155⟩,⟨Z546,Z2333,Z3902,Z546⟩,⟨Z982,Z2753,Z3984,Z982⟩,⟨(R u92 (R u90 Z1435 90) 92),Z3332,Z4075,(R u92 (R u90 Z1435 90) 92)⟩⟩,⟨⟨Z259,(R u101 Z1940 101),Z3722,Z259⟩,⟨(R Z678 u10 10),(R (R Z2434 u109 109) u127 127),Z3927,(R Z678 u10 10)⟩,⟨Z1076,Z2815,Z4002,Z1076⟩,⟨Z1564,Z3432,Z4096,Z1564⟩⟩,⟨⟨(R u71 Z328 71),Z2029,Z3820,(R u71 Z328 71)⟩,⟨Z770,Z2594,Z3947,Z770⟩,⟨Z1182,(R Z2908 u116 116),(R Z4038 u100 100),Z1182⟩,⟨(R Z1656 u94 94),Z3508,Z4118,(R Z1656 u94 94)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z2219 u105 105) u123 123),Z3864,(R u74 (R u65 Z415 65) 74)⟩,⟨Z865,Z2655,Z3965,Z865⟩,⟨Z1233,(R (R Z3236 u59 59) u64 64),(R Z4058 u93 93),Z1233⟩,⟨Z1765,Z3589,Z4136,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1814 u100 100),Z3602,Z4142⟩,⟨(R u90 (R u74 Z485 74) 90),Z2255,Z3881,(R u90 (R u74 Z485 74) 90)⟩,⟨Z919,Z2661,Z3971,Z919⟩,⟨(R (R Z1366 u28 28) u59 59),(R u126 Z3305 126),(R (R Z4064 u93 93) u127 127),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 Z1906 37),Z3658,Z4162⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u126 Z2369 126),Z3910,(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z995 u28 28),Z2792,Z3989,(R Z995 u28 28)⟩,⟨(R (R Z1470 u25 25) u61 61),Z3353,Z4083,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨Z293,(R u37 (R u7 Z1974 7) 37),Z3756,Z293⟩,⟨(R u7 Z723 7),(R (R Z2458 u44 44) u64 64),Z3932,(R u7 Z723 7)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z2856 u117 117) u127 127),Z4009,(R (R Z1124 u82 82) u94 94)⟩,⟨Z1571,Z3439,(R Z4104 u100 100),Z1571⟩⟩,⟨⟨(R u7 Z335 7),Z2117,Z3826,(R u7 Z335 7)⟩,⟨Z777,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3952,Z777⟩,⟨Z1197,Z3052,Z4045,Z1197⟩,⟨Z1712,Z3524,Z4123,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1842 u44 44),Z3616,Z4147⟩,⟨Z499,(R Z2271 u100 100),Z3885,Z499⟩,⟨Z940,Z2665,Z3975,Z940⟩,⟨(R u92 (R u90 Z1423 90) 92),Z3319,Z4068,(R u92 (R u90 Z1423 90) 92)⟩⟩,⟨⟨Z156,Z1931,Z3666,Z156⟩,⟨Z605,(R Z2377 u109 109),Z3919,Z605⟩,⟨Z1028,(R u126 Z2796 126),Z3993,Z1028⟩,⟨Z1508,Z3385,Z4089,Z1508⟩⟩,⟨⟨(R u7 Z315 7),(R u101 (R u71 Z2000 71) 101),Z3762,(R u7 Z315 7)⟩,⟨(R u71 Z749 71),Z2487,Z3939,(R u71 Z749 71)⟩,⟨(R u7 Z1139 7),Z2875,Z4013,(R u7 Z1139 7)⟩,⟨(R Z1627 u28 28),Z3449,(R Z4108 u100 100),(R Z1627 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2164 u105 105) u122 122),Z3832,(R u7 Z341 7)⟩,⟨Z809,(R (R Z2646 u113 113) u123 123),Z3956,Z809⟩,⟨Z1202,(R u126 (R u125 Z3186 125) 126),(R Z4050 u93 93),Z1202⟩,⟨Z1727,Z3550,Z4127,Z1727⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1875 37),Z3620,(R Z4152 u127 127)⟩,⟨Z538,(R (R Z2299 u41 41) u61 61),Z3898,Z538⟩,⟨Z974,(R u37 Z2710 37),Z3980,Z974⟩,⟨(R u92 (R u90 Z1432 90) 92),Z3325,Z4072,(R u92 (R u90 Z1432 90) 92)⟩⟩,⟨⟨Z161,(R u101 Z1937 101),Z3690,Z161⟩,⟨Z652,Z2392,Z3924,Z652⟩,⟨Z1050,Z2806,(R Z3998 u127 127),Z1050⟩,⟨Z1557,Z3395,Z4093,Z1557⟩⟩,⟨⟨(R u71 Z320 71),Z2025,Z3787,(R u71 Z320 71)⟩,⟨Z765,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),(R Z3944 u93 93),Z765⟩,⟨(R u71 Z1163 71),(R Z2885 u64 64),Z4035,(R u71 Z1163 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3503,(R (R Z4113 u100 100) u127 127),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3861,(R u71 Z368 71)⟩,⟨(R u1 Z823 1),Z2652,Z3961,(R u1 Z823 1)⟩,⟨Z1224,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4055 u93 93),Z1224⟩,⟨Z1755,Z3577,Z4133,Z1755⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1889 101),Z3652,(R Z4157 u127 127)⟩,⟨Z551,Z2340,Z3905,Z551⟩,⟨Z986,Z2757,Z3985,Z986⟩,⟨(R u92 (R u90 Z1436 90) 92),Z3335,Z4076,(R u92 (R u90 Z1436 90) 92)⟩⟩,⟨⟨Z261,(R u101 Z1941 101),Z3733,Z261⟩,⟨(R u74 Z689 74),Z2435,Z3928,(R u74 Z689 74)⟩,⟨Z1087,Z2817,Z4004,Z1087⟩,⟨Z1565,Z3433,Z4097,Z1565⟩⟩,⟨⟨(R u71 Z330 71),Z2030,Z3822,(R u71 Z330 71)⟩,⟨Z771,Z2601,(R Z3948 u100 100),Z771⟩,⟨Z1187,(R Z2910 u116 116),Z4040,Z1187⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3510,Z4119,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z2220 u105 105) u123 123),Z3866,(R u90 (R u74 Z472 74) 90)⟩,⟨Z876,Z2656,Z3966,Z876⟩,⟨Z1341,(R u126 Z3301 126),(R Z4059 u93 93),Z1341⟩,⟨Z1773,Z3591,Z4137,Z1773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
