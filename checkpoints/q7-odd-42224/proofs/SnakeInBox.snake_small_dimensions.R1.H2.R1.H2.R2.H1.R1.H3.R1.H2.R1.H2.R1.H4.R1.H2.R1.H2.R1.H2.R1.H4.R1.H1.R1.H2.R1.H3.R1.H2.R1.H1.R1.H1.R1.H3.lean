import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1862813 : Store4 := (node (node (node (node (node (lf 286739) (lf 10920940892388331929636) (lf 1679437) (lf 3350935)) (node (lf 647185) (lf 97318524526761) (lf 123709890977949) (lf 11543085063)) (node (lf 1677910037) (lf 104466222637226) (lf 16040943787) (lf 109962437656616)) (node (lf 88521357631641) (lf 11806492703664705601584) (lf 17114710206) (lf 13422362691))) (node (node (lf 9463472261) (lf 8560118009301034107016) (lf 778319) (lf 3244363)) (node (lf 10805715081) (lf 7084346957107568115856) (lf 140202699579551) (lf 1835143)) (node (lf 50031738724379) (lf 106115557187741) (lf 13503584176538449985582) (lf 11543371820)) (node (lf 7084274890716363292816) (lf 869298094524989600) (lf 3514795) (lf 13422420040))) (node (node (lf 1368199) (lf 59926403964941) (lf 5704933395) (lf 3178861)) (node (lf 1946361877) (lf 34638307680279) (lf 13134550210374361710628) (lf 109961363914776)) (node (lf 121508719730837) (lf 69823350956079) (lf 130857723297968) (lf 12214501430)) (node (lf 2751766533) (lf 112163408068740) (lf 3490073) (lf 983119))) (node (node (lf 92919001391241) (lf 12819243183) (lf 8120885333) (lf 3449251)) (node (lf 47832447000599) (lf 101717107875993) (lf 57731273498665) (lf 109961632350236)) (node (lf 10805829783) (lf 140200686117039) (lf 1941725) (lf 12483067962)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 3457325) (lf 15436873830)))) (node (node (node (lf 1335429) (lf 97318121824421) (lf 7315628109) (lf 3522881)) (node (lf 9961593105864873607174) (lf 11879702697) (lf 15101304989) (lf 12482723847)) (node (lf 88520954929289) (lf 1548349) (lf 59930162339885) (lf 117659019165736)) (node (lf 123705863954585) (lf 11806492703664571285536) (lf 3162371) (lf 1597524))) (node (node (lf 11074117765) (lf 58827831877675) (lf 1827023) (lf 3490133)) (node (lf 14027202705) (lf 417811) (lf 123709958095056) (lf 983047)) (node (lf 102814874558611) (lf 12685107357) (lf 17114718439) (lf 15033794604)) (node (lf 6644097059) (lf 811075) (lf 3227913) (lf 15034024008))) (node (node (lf 22541666164741) (lf 8707709976289488486564) (lf 5704818709) (lf 3211631)) (node (lf 46731190509573) (lf 1396146124410372118) (lf 13208364209916567371846) (lf 15033630744)) (node (lf 8117414155484147122316) (lf 69823216705591) (lf 1007715) (lf 126456051843126)) (node (lf 6778363941) (lf 127008023060679) (lf 3178785) (lf 14362001492))) (node (node (lf 7379454313395251101828) (lf 16040452267) (lf 8120868937) (lf 3219847)) (node (lf 84023517438318590189256710) (lf 101717040758936) (lf 66527500738601) (lf 117658213859356)) (node (lf 12819095707) (lf 140200551866551) (lf 2089087) (lf 12885450816)) (node (lf 127004935774371) (lf 647245) (lf 3391797) (lf 983140)))) (node (node (node (lf 1335443) (lf 97318121824393) (lf 15906480325) (lf 3227973)) (node (lf 927837191354318982) (lf 11879686313) (lf 12913148743045081579550) (lf 13422362631)) (node (lf 720660063086346376) (lf 4094124077) (lf 15906726061) (lf 11275272232)) (node (lf 123705863938201) (lf 106115691389105) (lf 3252619) (lf 1835203))) (node (node (lf 13221798021) (lf 102815948431523) (lf 14027432137) (lf 3375461)) (node (lf 10134659219) (lf 3959840803) (lf 123709823778976) (lf 85772107743256)) (node (lf 981886983952621714) (lf 12684992669) (lf 140203773452463) (lf 139649520484396)) (node (lf 11476983971) (lf 55531042054213) (lf 3260687) (lf 139651399532616))) (node (node (lf 40134926016521) (lf 1433647) (lf 122609976533143) (lf 3342703)) (node (lf 86321931657363) (lf 855785096552431766) (lf 130857454854342) (lf 139648178307096)) (node (lf 4228128799) (lf 69823216672799) (lf 1666398938913718322) (lf 12482797626)) (node (lf 95119098552453) (lf 1646665) (lf 3309863) (lf 983124))) (node (node (lf 86321394720901) (lf 1450033) (lf 14967087323) (lf 3441023)) (node (lf 100615985504407) (lf 94902964506261946789871642) (lf 15638257833) (lf 10469965852)) (node (lf 14966841503) (lf 140200551833759) (lf 69827243663455) (lf 13893107776)) (node (lf 127005875298467) (lf 876611) (lf 3522869) (lf 17046683768)))) (node (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 15906480269) (lf 3342663)) (node (lf 3288604689) (lf 106114751733905) (lf 140202833862871) (lf 1106004)) (node (lf 828750302635262088) (lf 4362575901) (lf 15906480301) (lf 105564659515436)) (node (lf 106113677861009) (lf 869299194305118384) (lf 3350935) (lf 983107))) (node (node (lf 319495) (lf 837765199746654370) (lf 14027399313) (lf 3359079)) (node (lf 1220629) (lf 169328146415636) (lf 6913024035) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 35738356244527) (lf 15906709713) (lf 13087719478)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 3211543) (lf 14362992726))) (node (node (lf 84122371432581) (lf 3154468903) (lf 14430027926) (lf 3252619)) (node (lf 1237015) (lf 855785096552431766) (lf 130857387475110) (lf 102265050841116)) (node (lf 6375596055) (lf 140200686117051) (lf 8523833435) (lf 13893058618)) (node (lf 30239321546787) (lf 99135754491495030974873608) (lf 3457321) (lf 126458199326806))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 1810525) (lf 10469212167)) (node (lf 118209782210711) (lf 94905178115550791936065562) (lf 1925227) (lf 102265856147496)) (node (lf 35736342732825) (lf 1581121) (lf 14093889002892771967038) (lf 12885721152)) (node (lf 1384489) (lf 1925325) (lf 3473719) (lf 1384489))))) (node (node (node (node (lf 9518817198302440767492) (lf 10920940888539839889416) (lf 7315529805) (lf 3375425)) (node (lf 385055) (lf 106114751783085) (lf 14832853149) (lf 11543830572)) (node (lf 1677910025) (lf 104466222637210) (lf 130857723322538) (lf 11274936360)) (node (lf 106113677910173) (lf 11806492703664705601568) (lf 17114579134) (lf 13423370312))) (node (node (lf 10000343173) (lf 1400875) (lf 909391) (lf 3293515)) (node (lf 11879456905) (lf 450611) (lf 8265145767599913156766) (lf 819207)) (node (lf 32437673615379) (lf 12953559227) (lf 16040943847) (lf 13892943916)) (node (lf 8264866511433774596240) (lf 565315) (lf 3522821) (lf 13893173320))) (node (node (lf 1630343) (lf 90673421238059478307602444) (lf 5704933445) (lf 3244397)) (node (lf 46731190542357) (lf 34638307581975) (lf 13134568224772871192612) (lf 10201194520)) (node (lf 6936696433977169445004) (lf 69823350956063) (lf 130857723101360) (lf 117659958689846)) (node (lf 6778331173) (lf 1630279) (lf 3244315) (lf 1695864))) (node (node (lf 110511187435657) (lf 16040468655) (lf 5839167513) (lf 3506553)) (node (lf 30238650327059) (lf 106115288604825) (lf 66527500755017) (lf 10469629980)) (node (lf 12819112095) (lf 140200686117023) (lf 1810621) (lf 126456320278586)) (node (lf 88859811084653856798556166) (lf 1044945627757707400) (lf 3178801) (lf 1835128)))) (node (node (node (lf 1597573) (lf 92919941079177) (lf 14027432133) (lf 3547567)) (node (lf 1302673) (lf 12953460911) (lf 14832738461) (lf 12483354682)) (node (lf 101715631349911) (lf 4362575931) (lf 1639370194860736556) (lf 15033761832)) (node (lf 123708011454623) (lf 106115691421881) (lf 3187075) (lf 14362001475))) (node (node (lf 13221601413) (lf 10994736874783114616866) (lf 1958095) (lf 3277151)) (node (lf 7674638256168252833928) (lf 3959873587) (lf 123709958095008) (lf 1106040)) (node (lf 120409073885339) (lf 106115557073053) (lf 16040911023) (lf 11543543852)) (node (lf 87650737709102135901454371) (lf 1614019) (lf 3162383) (lf 13422592072))) (node (node (lf 40133852209157) (lf 8707709976289488486540) (lf 12544200348022960848916) (lf 3244399)) (node (lf 5704491029) (lf 1396149973036613654) (lf 13208364209916567371814) (lf 10201366552)) (node (lf 8117414157133615890572) (lf 69823216705583) (lf 1007667) (lf 12214796342)) (node (lf 55528357404677) (lf 7896134315035445444742) (lf 3277089) (lf 1835092))) (node (node (lf 1155085) (lf 12819226791) (lf 5704851481) (lf 3416479)) (node (lf 84023517546408279781031942) (lf 105565532782744) (lf 57731139051561) (lf 15033663516)) (node (lf 14966579355) (lf 140200551866543) (lf 70927023825007) (lf 13087801408)) (node (lf 100617059377319) (lf 630851) (lf 3424565) (lf 17046683748)))) (node (node (node (lf 1597587) (lf 128105521160359) (lf 13758931085) (lf 3162439)) (node (lf 1187857) (lf 106114751766673) (lf 123710025195735) (lf 13422878792)) (node (lf 828750302635278484) (lf 4094124061) (lf 1941709) (lf 139649252048936)) (node (lf 106113677893777) (lf 106115557171377) (lf 3260675) (lf 819267))) (node (node (lf 7231862348606289805445) (lf 129205167038635) (lf 15101206733) (lf 3391845)) (node (lf 10403094675) (lf 1387141673934684180) (lf 6913040483) (lf 92369177608216)) (node (lf 1286173) (lf 864795044787617948) (lf 9372022478413690945710) (lf 102266795671606)) (node (lf 93469629776035) (lf 55530236715013) (lf 3293455) (lf 688207))) (node (node (lf 40134926082057) (lf 3288719399) (lf 14899929286) (lf 3482023)) (node (lf 86321931657349) (lf 104465954168998) (lf 130857454854310) (lf 92369446043676)) (node (lf 6375612447) (lf 106115691405495) (lf 8658034793) (lf 13087752250)) (node (lf 92370051022980) (lf 4899528773) (lf 3326247) (lf 17046683732))) (node (node (lf 95117487743109) (lf 35737416622125) (lf 14832853147) (lf 3539327)) (node (lf 118208171548823) (lf 94905178124558541550665770) (lf 128108608430249) (lf 139648446742556)) (node (lf 1318945) (lf 7084410014100092207262) (lf 14093889002893577404510) (lf 12885590080)) (node (lf 127005875364007) (lf 876635) (lf 3359031) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 3490121)) (node (lf 10805715085) (lf 12953460905) (lf 123710025162911) (lf 14362001415)) (node (lf 32437673631771) (lf 35738221912093) (lf 1957999) (lf 11543273516)) (node (lf 123705863905425) (lf 869299194305118368) (lf 3449251) (lf 1597560))) (node (node (lf 581639) (lf 1053937981860438178) (lf 15101206673) (lf 3408231)) (node (lf 1946329107) (lf 1387141673934684180) (lf 55531981545509) (lf 105563317338136)) (node (lf 85837127663781805736230924) (lf 35738356244511) (lf 15906513073) (lf 109963377180726)) (node (lf 6778298403) (lf 97926681079912863791333380) (lf 3227927) (lf 1835087))) (node (node (lf 92918464454789) (lf 7449468971) (lf 122060220711062) (lf 3375481)) (node (lf 30238247673875) (lf 104465886920854) (lf 1908841) (lf 105563585773596)) (node (lf 6375858207) (lf 106115691372719) (lf 8523833403) (lf 12482936890)) (node (lf 56627600613411) (lf 128106595147913) (lf 3522857) (lf 14362280022))) (node (node (lf 918820095555379332) (lf 35737416605713) (lf 51133398294557) (lf 10470088732)) (node (lf 6715326495144419672198) (lf 94905178124557991190806554) (lf 7449976939) (lf 105564391079976)) (node (lf 35736342732817) (lf 70922862583857) (lf 14093884496544365527102) (lf 126456722931776)) (node (lf 26940786663461) (lf 1925315) (lf 3522871) (lf 26940786663461))))) (node (node (node (node (lf 1106053) (lf 10920940892388331929608) (lf 6241755205) (lf 3408193)) (node (lf 647199) (lf 11879702701) (lf 15101305037) (lf 12214255623)) (node (lf 10330320810210796666888) (lf 103366643761306) (lf 1941613) (lf 13892911144)) (node (lf 123705863954589) (lf 96718788228421268288176160) (lf 140203706269886) (lf 1597519))) (node (node (lf 13221568645) (lf 32438747504683) (lf 1712335) (lf 3342667)) (node (lf 11879587985) (lf 483379) (lf 9371950412022486253726) (lf 1106020)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 17114718443) (lf 11543412780)) (node (lf 2617548835) (lf 581699) (lf 3547567) (lf 13422461000))) (node (node (lf 1122313) (lf 130303739076749) (lf 46734814781461) (lf 3309933)) (node (lf 5704458261) (lf 1396149973036711974) (lf 13134568226422339960868) (lf 10201235480)) (node (lf 8117288054694580748428) (lf 34638576148527) (lf 130857454665904) (lf 15033876534)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 3490077) (lf 17046683727))) (node (node (lf 110512261177481) (lf 11745452199) (lf 8120885321) (lf 3539321)) (node (lf 47832446984211) (lf 105565532897448) (lf 66527500754985) (lf 13892812828)) (node (lf 14966595743) (lf 105015911309487) (lf 15906611389) (lf 12483231802)) (node (lf 88859811120685952352403462) (lf 1044949476249747592) (lf 3260721) (lf 17047486590)))) (node (node (node (lf 1204359) (lf 128104447402149) (lf 14832771277) (lf 3178821)) (node (lf 1433745) (lf 106114751766697) (lf 1826911) (lf 12885426183)) (node (lf 101715094462601) (lf 35738222026797) (lf 1941739) (lf 11275108392)) (node (lf 88521223381137) (lf 106115691421873) (lf 3195139) (lf 14362894422))) (node (node (lf 11074183301) (lf 102816082665643) (lf 1712209) (lf 3318163)) (node (lf 1543675923) (lf 3691405347) (lf 1013431976714698912) (lf 17046683655)) (node (lf 102815008776339) (lf 12953559213) (lf 17114718383) (lf 126455380754476)) (node (lf 11208532131) (lf 1630403) (lf 3211535) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 8707709974640019669132) (lf 1761367) (lf 3285391)) (node (lf 5704425477) (lf 105015777091735) (lf 13208337187768711561254) (lf 126454038577176)) (node (lf 2214846491) (lf 69823216705567) (lf 811091) (lf 139650191573046)) (node (lf 6778298373) (lf 8486430125394151096454) (lf 3359011) (lf 819284))) (node (node (lf 24740957921293) (lf 16040452263) (lf 8120868889) (lf 3359103)) (node (lf 100615582834835) (lf 1531963) (lf 66527500509225) (lf 10469802012)) (node (lf 12819095703) (lf 140200551866527) (lf 70927023824959) (lf 109964048269376)) (node (lf 127005338443943) (lf 745551) (lf 3473717) (lf 15436021862)))) (node (node (node (lf 1597603) (lf 97318121808009) (lf 15906611405) (lf 3211591)) (node (lf 2214731785) (lf 12953460909) (lf 140202833862875) (lf 1105999)) (node (lf 828746454143238280) (lf 33539064438813) (lf 1941677) (lf 100067101294636)) (node (lf 123705863938193) (lf 106115557171361) (lf 3293443) (lf 1597540))) (node (node (lf 73735) (lf 129205167055019) (lf 15101206729) (lf 3457381)) (node (lf 10403111059) (lf 169328817618980) (lf 7181475939) (lf 94568200896536)) (node (lf 51129237069837) (lf 1564735) (lf 16040960209) (lf 105565330604086)) (node (lf 1351717) (lf 55531042086981) (lf 3326223) (lf 1695828))) (node (node (lf 79790579942186610048679940) (lf 4228259887) (lf 122060220711062) (lf 3359091)) (node (lf 83572884127876) (lf 104465954168982) (lf 1071984270166769830) (lf 94568469331996)) (node (lf 2080595991) (lf 106115691405487) (lf 206716776947816) (lf 109963645616186)) (node (lf 94569074278532) (lf 4899528713) (lf 3375401) (lf 15034138710))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 14967070875) (lf 10200743943)) (node (lf 118209782161559) (lf 94905178124558541550665754) (lf 15638012073) (lf 94569274638376)) (node (lf 35736342749213) (lf 9371810785588483047582) (lf 14093889002893577404478) (lf 117660629778496)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 3408183) (lf 6715398561535624495238)))) (node (node (node (lf 2483200005) (lf 8560118005452542083208) (lf 663631) (lf 3162443)) (node (lf 11879456909) (lf 11879653521) (lf 140202833862815) (lf 14362402902)) (node (lf 32437539397651) (lf 4094009373) (lf 69826438291503) (lf 13087637548)) (node (lf 123708011454617) (lf 869299194305052832) (lf 3457285) (lf 17046683715))) (node (node (lf 1122439) (lf 1053944579064422562) (lf 5839167571) (lf 3457383)) (node (lf 5704425491) (lf 169328817504276) (lf 13134568226422340206660) (lf 10201096216)) (node (lf 103914654638235) (lf 69823350956091) (lf 15638077617) (lf 12214460470)) (node (lf 3020234789) (lf 112713432342661) (lf 3277079) (lf 819279))) (node (node (lf 92919001325701) (lf 7449468967) (lf 122060220711062) (lf 3408249)) (node (lf 47830433718291) (lf 106115288719529) (lf 66527500755045) (lf 10469531676)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 8255266875) (lf 117660227125306)) (node (lf 30239724216359) (lf 1044949476249747652) (lf 3195179) (lf 139652339056726))) (node (node (lf 918828891648401540) (lf 35737416572945) (lf 51132995575837) (lf 11274616839)) (node (lf 7895918115861830975622) (lf 105016045559979) (lf 7449960491) (lf 11274838056)) (node (lf 35736342700049) (lf 70922862567473) (lf 140203773386943) (lf 12885884992)) (node (lf 26940786663433) (lf 1925339) (lf 3359035) (lf 26940786663433))))) (node (node (node (node (lf 1204357) (lf 10920940892388331913224) (lf 7315497029) (lf 3440961)) (node (lf 647215) (lf 106114751783081) (lf 123709890863261) (lf 12214919222)) (node (lf 84122774184073) (lf 104466155389082) (lf 59930565189677) (lf 11274977320)) (node (lf 106113677910169) (lf 11806492703664705503264) (lf 70927023808577) (lf 688195))) (node (node (lf 10000375941) (lf 32438613270563) (lf 1695943) (lf 3244369)) (node (lf 14027071633) (lf 417827) (lf 123709890896033) (lf 15436144742)) (node (lf 102815008792731) (lf 12685107373) (lf 16040943791) (lf 117659287601196)) (node (lf 2886000675) (lf 680003) (lf 3211529) (lf 117661166649416))) (node (node (lf 22541129293829) (lf 6936768500368374268044) (lf 6241820741) (lf 3162479)) (node (lf 1946329093) (lf 1396149973036711958) (lf 1892455) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 129757943038128) (lf 12214632502)) (node (lf 3020201989) (lf 98531217821735768159698950) (lf 3440927) (lf 17047347326))) (node (node (lf 110512261243017) (lf 12819226795) (lf 8120885273) (lf 3187075)) (node (lf 47832447049751) (lf 105565532897432) (lf 66527500738633) (lf 10469670940)) (node (lf 10671579287) (lf 105015911309471) (lf 15839494332) (lf 139650460008506)) (node (lf 100616656707747) (lf 1044949476249731208) (lf 3375413) (lf 15435874404)))) (node (node (node (lf 1335431) (lf 101716705222823) (lf 14832738501) (lf 3195205)) (node (lf 1433759) (lf 97318390276241) (lf 52232909938719) (lf 12886007872)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 15906726061) (lf 126455112319016)) (node (lf 106113677893785) (lf 106115691421857) (lf 3227907) (lf 1835075))) (node (node (lf 13221666949) (lf 129204361732267) (lf 1513254010252525640) (lf 3514795)) (node (lf 1812127763) (lf 3691405331) (lf 123709957996704) (lf 17046757502)) (node (lf 981871590655615122) (lf 12953559197) (lf 140203773485231) (lf 11543707692)) (node (lf 11476967587) (lf 1613893) (lf 3244303) (lf 13422755912))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 52232641372183) (lf 3309935)) (node (lf 83418980732527781374738436) (lf 105015642742935) (lf 13208364209916567142438) (lf 10201530392)) (node (lf 2214846487) (lf 69823216672815) (lf 811059) (lf 105565599039546)) (node (lf 95119098552483) (lf 8486466157489704943750) (lf 3227943) (lf 15435874388))) (node (node (lf 24740957888517) (lf 16040583343) (lf 8120770585) (lf 3383707)) (node (lf 118207768879251) (lf 67624059232299) (lf 15638257865) (lf 126454307012636)) (node (lf 14966579351) (lf 140200551833775) (lf 70927023726655) (lf 12885549120)) (node (lf 127005875314855) (lf 876623) (lf 3506485) (lf 139653412798566)))) (node (node (node (lf 873787397950718084) (lf 6789194545579406164104) (lf 14832738445) (lf 3227975)) (node (lf 3288473609) (lf 11879686289) (lf 123710025195679) (lf 688135)) (node (lf 828750302635278472) (lf 4362575917) (lf 15906480301) (lf 102266124582956)) (node (lf 123708011454621) (lf 106115557105825) (lf 3326211) (lf 15436636262))) (node (node (lf 188423) (lf 129205167022243) (lf 123709085524113) (lf 3539301)) (node (lf 84672462880915) (lf 169328817618964) (lf 6778806307) (lf 100065759117336)) (node (lf 85835946946058649289785356) (lf 35738356244535) (lf 16040960177) (lf 12214362166)) (node (lf 2751766563) (lf 55531042021381) (lf 3178773) (lf 14362001487))) (node (node (lf 79791760533807327459983364) (lf 7449485359) (lf 14899929238) (lf 3539315)) (node (lf 85771907383428) (lf 101167352037526) (lf 127558852591782) (lf 100066027552796)) (node (lf 4228112407) (lf 106115691405471) (lf 8523833451) (lf 12482895930)) (node (lf 1368103) (lf 4899512329) (lf 3408169) (lf 14362116182))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 122060556427418) (lf 10201653272)) (node (lf 118209782145171) (lf 94905178124558541550600218) (lf 128108541313192) (lf 100066832859176)) (node (lf 35736342749209) (lf 9371806279240076607646) (lf 14093889002893577273406) (lf 15033958464)) (node (lf 8486285992611741450374) (lf 1794253) (lf 3424567) (lf 8486285992611741450374)))) (node (node (node (lf 78582687194285503361908741) (lf 8560118009301034123400) (lf 647239) (lf 3195211)) (node (lf 14026940557) (lf 12953460881) (lf 140202699612375) (lf 1835015)) (node (lf 50029725442067) (lf 11658630518499585654812) (lf 13503516619794991923246) (lf 109962706092076)) (node (lf 123708011454609) (lf 869299194036617376) (lf 3482023) (lf 17047249022))) (node (node (lf 1237127) (lf 1417261) (lf 6107603027) (lf 3539303)) (node (lf 15944596496389) (lf 1499191) (lf 13134568226422340206628) (lf 13087473688)) (node (lf 121506572230805) (lf 69823350956087) (lf 130857723298000) (lf 13893025846)) (node (lf 55528357437477) (lf 109964384813188) (lf 3326231) (lf 1695844))) (node (node (lf 110511187370117) (lf 11879702695) (lf 5839167561) (lf 3424633)) (node (lf 47830836387863) (lf 106115288719513) (lf 57731273498697) (lf 13087506460)) (node (lf 10805829787) (lf 140200686117047) (lf 8255135803) (lf 15033909306)) (node (lf 56628003282983) (lf 936859236700815496) (lf 3309867) (lf 1835108))) (node (node (lf 918828892453707908) (lf 11215841098488869093392) (lf 15101305051) (lf 11275395112)) (node (lf 1253401) (lf 105015911211163) (lf 16040960235) (lf 13087604776)) (node (lf 10625473221738958618640) (lf 11806208975238779502624) (lf 17114710238) (lf 139650862661696)) (node (lf 10920688686960707141640) (lf 1053962173398220994) (lf 3244349) (lf 10920688686960707141640))))))
set_option maxRecDepth 524288 in
private def p1862813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c10b45fd8cde17f2418c0a5106123be2a784be8cab19bc32a4809852e0a14048461f80c620222f2c3f50a3e187c33486488b97179432685ca804f01844778119082e009c03f493188c211b43634415882a105c125492f801a00fc002803d01ae043a496c52d0a8524ae07a8454925300fc02082d0924f019c08c4925864a248e119830092171acc0e186ca881b103420a8542901f0c8448583590642203c44845c98b920222490c4690f51247e27387008b9316ac33385c8923b146c2a0491b811a022c1bb491981e6126c22a48f18d1623c43ae445b8792116a2d8c64d0b61113e22784cc922f11b4364421b836a086a48ac1c30e55244e15188b0922311843ea490f88e60c0a404c4391011240e03a814291ef23dc48143c187560f02486c3350739242e1ac839c921313bc2948544920f0b8c1d0490590b60244141839c888b153422284c090af0b5416980f110ad240e2a28547082a13fc1ff490182da024247fc40f081a0f7247ec35d06b60242478c499095e10dc47848fb839206f438648f98546202a47bc3ab075a0f7247ac4990b0612bc2bf826f102519ae14c866a86e30dbc1b8809091e710dc25748f190b6160a477c061015523ae47584c2884b10ac212854491db0c8418148eb875e0f9a11dc501047523a614e8065043d239e03a818d0295162633385890005184632c861091cb094c16245a98cb216a2471c52909a120b616e882c91c30a341cc48df882e01ea46ec0cb0fa5189631283f491b708ec18348d9854a0c2c15b48d785460b22417c2d705aa09ac4174829838620fa2ecc8290bb123560e187ea85270a4c141809091a7146c2a145ad8b5a0222468c4b30991233e0b581308b3f167c2ec48cd83de0b4a310c62107e9232e31985d6919303d422c48c7808a081a462c0f505a9230e19a82d2918303d417082d4917f20d44434419865e063c2b38419029522f60848216917713d42a348b9861a0e0245bc1dd068a0b122e0c62f0b8122d618888b4849b0c9c119824c916b0a9440548138312204a459c0f505ad22c60f082c4915f00dc01c82c8915b13840f082008feb1fd415a48ab818a0af2454c0b308e604ba446c19905320b8c1cf45b782ca029404840cf8006033c2c486670b6d1146228888d0dc2139c37648a7893215fa452c0f308ad223644684509147149444f48a18a1a148c29f489f8a1a14fa446c6eb09b6223444b86e9079210d41f286e70dda11b427486b100ce1b4a44cc49308a522560788090911b1bbc26e86ec8ff30f2426844518aaa223437985870db61bac22886b108da1b9a228c8990dc210d444a86e50dbe19ec0ce84b10ff21214373850d08c21ba424d88910a86151c280852709ea024403180ab113601fc1e0832d07be092422881d30222227600880d69137009c015811108a20f7a44cc4690dcd2256373846d08d21ac444a86e0911b2234374889788c21b9a44ac435033a12ba449c4350951224614f828b0121223644686ea911f10e4048488d89321b9436f867b0afe160c29685250ff212ac254816308760242445c43b095d187605282630121162e2c5861d07e9222607a8842910f0a9418582b4910b12cc25f48838ab60bca440c54b0aed21fe2a4854b098221f63ff82b490f7070c3f4487986920b1a43bc19d074121d62e2809110e7049c1b383028b8b08b42e248718a2a0922431c61f07e917161b283008b4316842e2436d831e218a1b5c36b06da0242437c4990b0521b60e7821690d708c4182486986520c0a419c35510652156181830502c62152433c36905a921960f5836505a1218e0c8877690c312240c8885f886a12c242ec31706161c5a42dc36106c6024242cc35305a9215e0f5809090ab099c04848538fea1552428c5550fea20fa427c389109b209415e48278522209a425c4a9096205940d0484986e20b52423c1ef04392116294858090870f2422c484183ce0b5a41fc2a3057120f625984dd098120ee1af85809073005c41bc3ab075a0f8a41ac7ff098120ce1ab8090905b07ac416483184c220be0b1809085130a24048482d86b60b42415c28703d6087a414c59f0bd9178632985e08cd70a1c04846338cd618ca0d6c221043e06b40ea4805886a151a304c609100a1552413c5150a8d208e1e484d688630f941f1843107810ace18c8823056620962f4860490470c641bf45dd8cd217723c4c789002d208621a83e48ea71d4c3458016903f067408b481d8536151240dc5f30ba919b60b5812e8bf702241fa85ad0cd2187a2d2c5a50bf51986337866c8cbf198432f481982ce02d407d48178ce217de33085f6902b078426545f18b4a17c2409c19b0121195632a855090230a6c0c3839e901f049c181480d8996153c164461980ea093a2dac6190b3302242cc85b4901706f415a480980ea02aa403c1c9056920162d28664900709c42a3462983860ad211ec5a10c5106be127824b035e08f23d1c7af0afe14a43d286930f461e0c1e6846108a61e9a400c4b3037e078425f84cb0c6218e633786388be719bc2f94591800602242c686690b59163e00185910b1d1ffe2f686358ca618d23fec2a3056d1fee2d286088ff311fc24283fe8fef0ed42f5c00307ea163c32c86208b37166c2f547f58cba17a633585e88bc7022413f85ab0cce178a3f9c4f103de087a1fdc3fb002d) (ReplayFast.packedGroup 6 0x16344d1c0bb056d26862a784b7056e02ec063858e933f0ad42a784c0933b06ec2c7499b838613120c1c19303051fe629187f89333148c26949098a4615020c1c1830121223e4848997111d261e0c7890688570d7c1cd8399130e10aa4cbc5290afe05c42c0499589ca15524c9c8b103c2153c265499185460ad24c7c2910a8126360b9839e931707740ec859090eb258c16444d189ae13440eb851b10ea19fa4c4c25d0a4123be47782b4930f058416a498583e20b6a4c1c40f078126062ab85590bf525fe06c845484c7151c29f82630a6524f60e1893c8c530a8c314497d83260a641d0497b818a1ce24bcc6550bcd25de225854d098125d62de80e892e7073415c497182520c0a4b7c0cb12dd0a2614e828892df0c6419f873892db0a8c19f82c68b6b132c26481df0b6a0f124b5c43507cd25a618c858712cb214c15b481f85be03d44b2881e92cf030418982b692b3152c2ba489585be23f416982d503e62252247c50712b1037e310848f0b39037606f80dd0b21259616f819d00c623f41cf4963855a0abc2c6452f8a5e16024b0c51b09910cae14a832b0739257e07b8842920b216c2c1849d12090d1e1a383450b3925763f2885f0f61256e3d483c90fa9256625a873e92af149c2a1414d867605341c145dd8bba192428f425d84ba095c100414d829a0bd245bc2ab116d2556292857e92a7188425b858e92a3132c0f0873284eb09d41a08380929f17742d6494d89de07c4269422f845e140a457c3490ae90fd61fa8644913711bc3d242fb82ae055417d47bf915e1a12024c049038a081a3cfc51b0a051e5624685768cef1ed433b468f84f2081a312c7bf0a260054005889a8b2f0a943cf420586a20d3c2d6401b8402006c102458b867a1e521d3c3a705561cda1ddc6250b16165c30682b10d1e0eea4a5c27506720e020a8c15102a615da1d3c3a707521952382c2b1037212dc22286548c2f1c1430b49478616251a30bc00b002a004c30b4771865a1dc24a4c5cf03c914de29b85808cef002c33b477187420e6c1ae82928c9b1dc4326494791b20cf44a3462d801618b248ac1bd122917662ec8206928f20941c149458c1e1afc1e282b90992250e2d585ec928306f4427493f86820d0c2ce493d8966138425f46378c6e130245cc515117124ee28987528e7f06fc25f46538e7e005400580130ca524e63eb81bf0e4d23de0f084e1096613323a9c00b0ea51e5e19687968f23002c3c844b9844e12e40d548f18092080a476c27900da090a45cc7230a26184e00586129137004c311464d802a004c005864c90eb205c2ba486386621e5a42bc6050bd2202a3cfc0c5056d1e6e06c882a8f2f14542b345df8006177c115461380260054309479584ee22e23a9c01500261d4a316c015002618b233bc0150ced1e4600a80130cad1e361128590861b1e3436a830d0db11e36187831b0e2d1e260df82068f0b1f7c274870a8f071c0c37e8590848f0c9403a82468c330c9430c476b852a0e7239cc2a30d060adc38ec5e90be90c1e1b483068dff018c21c80aa8dbf04ac47646bf854e0aa42c746af86d20c0234cc05b01551a5625a86548d1f12dc32a46878da6070c376468385460b1a33fc2a3058919ee3da82310466002c33bc0130c8d19be12582470a1e005400581d28cd31d644784667864a21d200bc6a1002d196633b86588caf1aac32b46538d0e194a326c68f0c99191e34c87888c7b1a74323462f8d4e18f2316c67b0c5d188e352862c8c371abc31146178cfe186a309c6830c2d1806349861287ff1a5430043ad80860eb21e7c427079d0f2e21383ca879b109c1e643c7883e0f1a1e2c41f07890f1e1d283c6878b0e941e24015802a0ffa005c00b07fd004e00983fe802f1e4400b46598d7e005a32bc79b002d194e39c80168c9b1dac00b46478f1a005a31ec797002d18be36f80168c5b1e5400b46238f3e005a30dc6ff002d185e38e80168c271e0c00b46018f0a005a1d6c3ad002d0eae1d580168b2f18042cb45d38c02174a1fac62d07e902263168088800718b400145938c9a164a2e7c6590b9d16ee32c85ba8c1f196430b460b8cd2218a2c6c6690b19176e334860e8b47199c2d145cd8cce191a2e3c6670c25007e305801e8b67182c2ed45af8c5e186a2cac6530b2916ae329863c835719bc0d545518cae15421fac62307e906ae2e681aa82bb171c0ae40898b6602222d1c5ab011116762d78088803f168c00f45958b3a007a001c5950005164e2c980028b2f165c001483785c2215a212c42511ed0086010889a8bcb108c2f24431906e10c2400c4e110011066245841890230b8c40848ed86a623b2474c4f511d124460ce885e849b1444126487989ba2212415c2ab10f1187616e882a83cb00e40f241e38072078a290c4230a410eee1d183ba8a3f108c28f4491884212421dcc3a30771015e01a805680ab00d402a43c780760f1a1e2c03b078910be20e842e81d700dc07540e9806e03a2215c42b0c3916de21485b680d300f403440fd807e03f207dc03f01f507de02081f683eb01040fa48a992221f2a1dfc3ab077d129621484a4894710a425143cf875a0f3a1e5c3ad079514ce2158532879b0eb41e6423b84d208ea09fc13f1151206601f8818926f0d7c1cf49358966132a2d8c5b1011116fe2df86010ca116362c680029267)) (q (ReplayFast.packedGroup 6 0x199a419c42710650246213809088e705c40b684568263050c0a584730261276e3dc876492f70cf418583828c1f0cdc1c045918c1e0f12070c0e112f506960d28590818f031c15e48cb9196080a4ecc5a900ad06ae25b81aa83eb06c40fa49d781da0b5a3e1c1bd05791ee624483290acd1ed602b85a90b3910a60f082ca884f1f0c21384290f6a11843dc49cd855627324eac1c30405274e151833f05891ee622987b89397272c2f640db855e036c164487d838621f449e49b18916120c00a4985935626c4048410b904a1ff207ec1f100222614169810b01f9274638389498f9a13a43e8486b8a9e0b1240dc4b3040e01240278945127d19be19f866e8feb0314367466f915a206c4894247929224fa122c633107908c62aa82a30fe906ce118832506020c140b481b3001e21ac40482470cdd06ce118800f10d60c9403c8075002a20cc1b5830502d2199c1ba81b304de091428142478462003c19281cf048e0c140d98169012119be12585170cdd273e0608179109d01f60a38149013601f24e6c3490589031e06386be90d70c94095886a939718d443c41c7838e1afa4e4c4690e75271e2868566846b0d5411a8300938b0e841cd829f10b5270e0958302938314343294901807a0e841cd826101462402075c5b10b7a03aa0e0c7eb067e1d1a0dbc1c1036e163a2e4c5c902fd26fe44088b08f1313ac3c448c789c212cc0e1859f0c6a24f42608505075e151c1f38271118d262e270898a93770c140b889ba931712cc0f0882912861332287c2330a1e148c281497d825611da1ddc3a3077525a6278896892cf00e44c540dd806e037206fc42101bd24ce16e897c8a630e8c29847838cfa1e0a417c041105d1fe6152896689730ac425c4759851e24ca391c4ef0ff1184e39186128ea71d643a947918f861e421e7c043079d0f3602183cc9367099c13785028f8f1f1c00589b2937b06c40fb49bb84ce0dd24dcc471094926de1198304936b0ecc0e684c093671f1c00a80130c3526b625984df097d24ce0e88932904707bc279882292fb26b44be88fc8797010c1e549b183d60d9416949af865e122c2b348e1865a23824d6c39907360a1c0c1445d83d2134a07bc0f708b926ae16b816d05a526a62a384ff0a8922861b4858080e301c40a143078b0215fc0b884a2808300fc02082d6816b02d4183436f83d60dbc169405b851e016c0e88220816b02d4450495386c22546296858089ff13fc29948f580ca0882450c16701f9223e29184d880d301a408b481f8226008c08b4025804a0f023b3c0070022074a37cc3fd0a020c1405a812e8dcb032c06086c48c5b1b94316468b8f86144c28687908367099c13581b28d130c5417a405580aa1d7a331c4b512a510be1718299050e23f404882d981e20b620d1c29b05ba07bc3f988e900ce23f41cf82d902c2068a02ac42f00aa1d3c14d80550e9e1d9421787590d16198c35c82e3033a21dc1cf8309066a1d6c065846908c21d543ae8067103e045c39980d90e71198e33187648cd30b8c196828d10ed10be3b2842f0d72198e236875a885f1d9437c8627085e1d7a2c4c997108a22441b0888e8a63162430683b8885f01543a7819d085e0c2418e871710be1d6c0ce87650eb21a2c242847f08c21d4c3ae86690a2210d43b58295095e05c42a1881f0a4e0dda217c0550e9e1d64217876309de10d4488848508fe228225dc53106c21602217c75b09661d9402a874f038613a406582bd0bce17b431c8635097e1414230875d033a1d643458435095e126c4488543103e146c4a840558eca1d6434586630eb61d7c02a85870ece10d4230846d0eba23d435c40558eca1d6c217876309ba032c02a83190d121d443ab85550cca17c415e82b7038606ec0e682a30df212ec39983350eca1184236875d11821ae2217c75b0196198c18c876513521be427481c3057a17a432e875f0aaa13bc21749a98eb61d944d4846d0d7126a6331806709e61d6c4d4875e885f1d942c38435085d26a63b284610eba0f24410484785c2211a25dc5550cca1fec18c84bb0701269e17080f1022d268617087f292d30b840f7821f023204540b082888cc71d94313c9a70ea912ee18c85550cb6199431c87fb0be20e0c0ba817b085a16742c786bf134510b612b825309950f1e0f782e105a502ee0f782e11165015618c87650d121d442a784b3096e1d8c21686270eaa139c4b4893b0aaa199433187fb0be216bc15b82b50176030406384bb0b1a18542d383c700aa05ec04b8388878f0f6423283c692d31d943aa85870ebe1d9c29488a708ca1d72313c4b30ec613bc313875e9277153c27481c30fea1552313c4350c4d228645087528c4f1d942598763085e161c2a7831906f204cc31388270df213a43ad80cb12d1189e3b2871703920ad42f4875b0cba155427484610df2189c3ae442f8eb21d9c29488a30afe14fc24a893a885b12cc3b187650eb210b421785870ebe1d9c4d485290eaa15fc2778495114624ec29f442f885a12cc3b1876506f204cc21784db09ce13a43aa86f90ebe189c3ae84610eb5189e3ac83c90ff20f7444c83e50ea6019c032840f109510be18c87650d121d442aa86650be2268431384b30ec626a43aa84ef0eca1d643ad84610eba1d7c21783c90ff2100444c875293531d944d3c4690eb526960dd81cd0d7e) (ReplayFast.packedGroup 6 0x86c23085550ab60f4419f87df09ba1f844ad84d080671f8c4b880590e8a0a8c3e587770b0e1f7c01986eb019625bc18c82b701b222a42f4865d0aaa13744d2c8430fc100ce3bb80590e8a0cfc34f87bb01ce03fc09980330e5225ce18b81c91322179c2cd85f30c0e1a0c1c1814f141100ce194806700f206cc4fa801703a201dc1268033077a27c40958483029125c649087ca91a308cc125478f8b5a16744d280c6884313744684403819a25ca1fac423084215e210dc33f0cb619942f987fb0be2274c1c0899103ae09c410d42af86520aba1bac50d13e10ab618b880a81cf03fc3dd878f0d3e01643a2870b0eee1f8c3e5801b0fc2161c17287df0f0a070c2aa88510cb6199405c80cd0be61fec4b680e701b21f5442189208037161c19f84e5132a196c33282ad0b66006a0a1c30102860c12116c40307e9050e0b4812e81a3143433b4079865203440948971060a08cc11683750286051c03c84830025290e28688b8948304a44db801292ff078427284cf101a0f0c4bf493583c224d251fc1e113992566129825712b20b1251dc3190196042e08583829463071451d40e785460cfc4b680d901ce044c072817304fa0e1a4dfc4e1122612cc2fa85e90c6620a422484c088531cbc151842887eb0fd428540b781a202da435c27d02f60e1a42bc27706360e02227c0cb0ff90b2e01b8039059502de07780b688530c5c42b8a2e86eb058c1ba440988121312157c12b14610ab631c85f303c213944df842910d6113a00dc6390be60cfc0f088b1137e10a44c982ad055e056428e80e90b7216f400d858c947b004c005860081cb0b1416380e512cd28ee1db84c0937f17cc33089be942b0cfc19e8732803716c413e801a819f0af44da82a70552033a02cc0590fc90f6e1ed83cc92f3072415e40d385c20a2414e80f1105e269a02cc7e30eee016406986eb0632161c35082e10f9622a449080cb01ea019c08b817311820cd441883830c0a181c2f4865f057a15540da84db0441034e3f1805911520b8451d80d101a5252e144821e91cf13d433340d385c203d451d88c91082034c1d6414d910e179c2cd85fd0c0e0532439c2a512f1199e21c83e480b31f8c3bb858700b21e142aa40598eee1f8c2c3870b0d421a7c3c787bb01fe196c33285fd0ff617c42d981b70dd605343af832910e6252c39485c50366199c4fa88e700b1252e3bb87e30e161a7c3dd87851295268e3fd85f1036d24963328554920717c43fd87b30d2e1e1c0db4059831a240c08c8059002d239e19286a10cce1714439818d11ce240c241848b002e27c402c8a15059a24920dbc319144e06dc15489a2944f09d45128383144e0e2251dc0f5022a044c050882e945712cc3f44a1f862e28aa4bdca1f12f5073e0e7821705020a3c0484a3983d6085a51bc289042d28261c18381013209cc2e449f581a6034400b410f80c20634087418183022822494c92913ea0b422b8c5490ae2132a4bcc979110d28d624189f0937b09944de494b8b0e0c5c13b8a2f037a28ac13a8343040e025604a85c8829b156c152830b12f6252c0a685c9067a02641c04a2d89161f1a4fbca35145900f601e89f6920700340948903012128d616d81b1060128ce18c86d49463120c0a34a2f862e09dc1c04a2d85b60c0413281f6945709dc1c44a2980aa1d824a7c94f0455230e17081ef00ce13cc10f827111860e02513c27d127d28960ba817b0b3906de0db80c69447070c3ef40c7818e0ad2510c0770c8d06a60d481e4943f20944434a1d81a2034c323494184ee25022c5c1bd110e20942c5436583e60d9416d4a1b86320af205bc129016d286644684a18942160a50bc1c90e5110ae1af82df125210aa506c00b002a283250ac0d3031a0442509c369108904c603a813089431284048442f83de10bc10f4a118332061c048485981ea21624c7c4f1131d283e24f857e941b004c32c4a0b8d221e043d087ab133a1672504c18d0121188e0058013002a188a503c0d301a2195a3f9c2890fe5281617082d694030b84500486d8eb20a3c43686568c3f0a5c0c6861e815314fc0548540940707c426b4a0180820dc441b49f780c6024230cc6ab06120c6418b830b0de21cbc3b281b30a2a199c14b80750c32092c11989f711ce034c0e949ff85ba0b4a449c4991125226e236889a89ab13c426a49f993f227f618c830b0db127ee3b9830b0eb527e63a783130db524ce197893293ef120c245879093eb07ac04849f38016004c00a863c93e3004c0058015002d27be27684e90f5518be0098015001618ba4f6c4330f2127ae24289e988fe1e424f3c52909de14fa471c4ef11c5279600a860093c70dc42c18581094214b4048483b879a114a215c42b107527863e584890dcd277e3f284890de5277629484d289ab14a426a49b191f6245437a4427884e26c24c2c4271309240621389008cd7109c33549c5884e27120d9c427036510be213842e9267109c49941a3884e068a4b4c42712d1060e21381828b13109c2c44905884e241244ac42711290a2621382888ee3109c3b8400b884e002a009c42700250a4e2138292802b109c00a48fd884e23f2418c42710610dc6213837086d7109c1b5485b884e216a407c427101d20de21388369013109c404482f884e20ba448c4271121204e213881290ab109c42a4667884e))) (q (q (ReplayFast.packedGroup 6 0x13d441340ad8312269a03bc8130221017e13e81a8806300c41d5405180ce1a841708847043a0f3a026c2e100ce23044668820804715a41bc86cf00661aac01187ed009a1c442788051086a017c29f85450d160a2423f818910bd01462b483790d9e00cc01187ed009a1c4427887e90d5601440e4872f0a2a209c4c7843b0866148c29580910f22204c23f849709550146367856906f200cc3e88389055e179c2f98023009a1c44028874b12da036419f867f03ae1fb4278805d0fb62664269845700be124c4f6405d8fa2117c3d740518fda13c4355810703de25a4502805d01ea03b41e58a030cad013601187ed0fd21f442b483790d9e00cc35587c10d521e640e18389055e179c2f6859b0b3e1784303804d0f5e10d4277805100be14fc282868b0a2a11fc397885f0952090c0b981911026124c1bf8a1f0de209443ed856d11da01bc21e893f067e05da02fc6ab0a4614ac40989eb0961014613882770a8e1454397404d8d9e15a41bc80330fa21fa40e18389055e166c30385ed0c6a167c2f7823d0bce17f42f980230fda1f04354879909d60ec443f84c500ee14142a7854d096a12dc026874b067e19fc4b681dd05ae1cbc02f876505ea0bcc0578155129d01363f486cf0ad20de401987d109d6070c1c483b100ee12dc25a854d0a9e0abc2f68635098a141443f859b0c0e167c2f7823d0b5e179c33085fd00461fb435587c10d521e6415f814d01ea0144397805f0eca0cf417a88c9078611ec25a854d0762070c27584c50196048408e844b045a02b41ec804d0751017e2878327090e27a42b34051876213ac13b878904020114028805f06fe05cc08880b9089611e425884ab0876123424d80910af6094428f85d303c9017e1a0824680471fa42b483790d9e00cc35584c70966017c069874b0712147403384f5086a25ac41383af0e5e07244c885e70bda17cc31a896d09860364282853f04c60fe429383c11026008c088451d8ad21b3c3e884c709660de401983890f5e0f3441183b108be06943ed81c90e5e145428e85e70ffa032c23dc47b0de114762f9896d01b211621c4c30b062e0c643b2872f0de20df628a87b8864b145423d40d38ad20de436780330fd2017c26386ab05c20c9403384f5086a0454413802301a50c9636784c70fa21ebc1e688c9029b117c3ed407789821ffc157405f8ad20de436780330e22017c3a5833f126a0c94185831906fa01dc3b2405f8d9e15a41bc80330fa21c440e184e10966131c30c82af0bce17b42cd86390b3e18d43038a31127a130428283af07621ebc21a88c700be11340a688610d9e15a41bc80330f5e10d428287c10d521bc446483c30cc6146c2b7851d0a8609c4103837f02f62764512414d8ad20de436780330fa21ebc21a82af0b36181c2f6859f0f821aa43cc83890de205344ed43898196289c2d489450a36150c13887510711017e2b483790d9e00cc3e884350fb60f3c21e83df008a017c031820704e209dc39788730eca1ee41938567090e11fc46f88d10f2121ce2ad8872855f221c15e87650172032c37881910f720abc3454825904a26424a7c0e7040e09dc13e894e81cf013407349418a26270249ac6290e3a244a40dc1ef12d2018449a4039807600e42664751840e05ec02b45d38ba61942331c4db1456132201bc155015e00da214c71112821cba1d3c7510ab60e9a0a7c03d07bd01e60a781510a960b1a03bc3790d9e1bc40c88489065210a403c81b3140e01da268c0cb06321ff222dc329064e1b520a9c0f508b502fe1c183810132054a025c20d0095007e05f801e8767138440d404b83de012a00fc3b3003d0fee18b83fa885f0104268441d85ba10ba083c2e1020d08b620e822c87530ea43314941862e250249ac041130919be18c89ce864b070c3374129864a04a2479c4e11269073e00781ce91cf066c4794405864e101242cc06511cd099616f885883eb09940fa49258a9a112a48bc489090a11fc36a89230c5923d605e82a9056d12064d1892483ff121424041a982f60e220bbc5cf0b521afc02b8655035207fa02cc65b0cca17cc3fd85f112da0e0c3fe80591321025601a809480ef052c03b865681d705dc075484d88fe185a31bc01300162792243c4850a32159a16bc3b104ee1e24284837f00a2053c2e485fb01960b5a240c47f141911ee24483310acd0b5e23d844a84bf11fc316415382a617220e5c3a3075212f2094c129028e12042438a4080b3053c02c404b83d608244d4401f80de072c025801f0c6d086627a828904be07ac10c425f89ea0a2447a8090820f07bc35582d71356041c3f9411580ce1a8408a80f5079d034e06981ac843b13d4033821d0442097c144881301e6045a411c7ed070b137c3f4427b863605ec13d838490430f3c350c4f5104113b61e6892b0f4d105e03384f512d5008e011802f12d505f62b48379043503ae0be85ac806f00dc075441589ba139c36688230d81103602984ed040d06be20a8417081a09a40d744d1935628da204c48312f90fee13b81bd109a0dfa126c1b30d4227c4520824d00ee0fea202c5110466092210dc7e30066245c3e540ad880a102202cc01d0d0602b402c403380661f920d2c8351321039e028896680b30e041c1867f0132094c0d240338fc61f2c3bb80590e8a039c2c380330ebe0c2c4b8806709ea) (ReplayFast.packedGroup 6 0x1de376886108d21eaa028c0230b0e05f4070804b006e014438680770cca17c43fd865b0cc21ef43c986a301960c640db82b707020e0c2a5817b02ea15d412b8a25038e178a03bc2e10d4a155426d846108d21f5c3d580f51112087421a8841022a209c01681d480a3008c2c380770cca1fec02886ed0912218c517872a80ef15544ca89ef08c21f9c44487d680a31ef43c986a30046161c4d1404b81c2008c01b817d0b0e15a4025865b0cca197433087fb0be218cc03b81c103fe014418b820f086a218436980d30da9014605f8051041d02fe011858707020e0c04c88f507ea072413982bd056a02e4066854b054e22040a880bf0f061a4417088c30229084e22d8487080a159c3dc825e8383008c2c380cb063206dc15b8381070623d423481cd0392152c0bd817500a215d412b8a0a80ef008c2c3837902ee070c51781b708d20704184820f10c227e436a85c50a2a121c2b3847f122e18b41b38233007a050c182800d01da04fc03b420f8dc20c9438f41c18046161c51784e900a2083c3aa41b78196286a05dc0230b0e0e0413b8051886a008c2c38381070609c40b9885f095e11fc24685790a36290c2a1404b8aaa137427484e708c2012c387870111121c22025c4db05c202ec020843500ce0144056804b12950386011803702fa161c33a86c30d96038432d86650cc21fec2f8814d0d62122443186b5062e07240bfca0907060ad42a58150829b05f437281b681f31fec36186bd0cea008c2c389a3145e1ac419286b481c315542748931082a1aca05dc4e709ba1eb405d87a6819f09fc2e5817e809b008c2c384e9090100de0be8335067a03e43ad803713c21b9c19489c3138e05343dc4037804603e419a833f0e821b143e6817d0b0e00dc070804d0aaa1c1c4818664806f0c6401187870d2e1ecc36280370f4a033c38388c102a711943e440f9867e0cd40be856901f21adc0e08a1501fa1b5c24483290f72271c28989c30ca503f60118587019611a439d80fd0cca155426e84e908c21d2437b874300ce0f2435040fd886a0c6439b86850e7a008c2c385f113460af437b81c909ea209c38a40f980460cf40be80fd01f21d8402a86d910c211a43aa40f982fa0cd407e80230b0e054c35187930f7a084c37681ff0f5610d4026870d134619942aa899509b611843f380f90fad084e244832913861ee44e3862483ff11a4011415382fa0cd407e802303fe054c026822d10c21b4c27482130046161c2aa86650cba17c4319821a82a7008c19a858701960c6421a804d045a0af42f4865d0aaa136c26e84e908c21c3c38480f981f2054a116c1c313620c9c28a8923090e21342b341ff866a05f40ff822d04270c5c1848212845b008c2c380370aaa197431986650be205f410d81c908b6084e48b821284370af4224899e8427116c4e385670a2a22e44e186d4841f070c49d80c3097e0ec428287b90dc107fe18c80230b0e0cd401b85550cca17c41a08343019611a415e87a10f021a4434981c30f1e1c04049883681fb008c19e833502fa161c1bc86cb0d7203f435886e508d21b040db86650aaa137427489310d9a1acc0fec3c90e4607fc12341b78046161c18c84690d8210d436186bd0cea17c44d182bd0d66072427a88270d6903f619487b91386144c5068489138d03e607a849b07920d9401e83e481c301344e840cf8046161c2aa865d0c6619942f887fb038606dc49d80cf0569030e0e1893b098100de26e84e909ce1eb41e3870080471f441168023006e1d2c19f817d086a030c378848910c61cbc1ec838901c226443ed859b0c0e12c4254817309260dfc34580fc818708b43a5817d086a0cfc01187e901fe0de4099817901860b9c1ec82a30712264415985e704e217cc31c82c503ae03e439785150a8e150c27a84ef0a361c4447987ec81f310d407f837907f603f4388868b11d211fc42540378fa208b4011856906f203e410d8389086a0f64455859b0c0e00dc378848910c612c4254872f02e60dfc07e868b0926041623187da806f008c3e883790ad2086c1c4822d086a0f64455859b0c0e17b431a85ef0b4217042f38639018a03e415f87e90f8205e41bf8271041e1f6c15787ed096607f408280d904261cbc28a854709b613d421684c10e22111c13e80370271084e21a80fd0d16124c22b41fd896609c402282130e5e14542a3854309b613d428d84cb03fa1c42109c3fb01fa1c4428284f511d5083e231802281fb09c413b854709ea1c4207cc7d1045a008c2b48379043610d41ec80f9071222aa07cc023045a1f4419a833d0eca0de42b4821b018a10d41ec83a90de203f42b7837b02f21fa435587c10d521e641e880ff0bde17b42e0859f0c6a118c3ed82af041e1fb406c80f909660ecc0828711008a13d414483e70a8e0ebc28284c2841f0abc16a82db05d6084c0f5820f135103f616b843501fe0de409981790cde10a413884f50a8e1a2c286847f0952091c258884b092611d424b83cf01fa023446d43d98fd221ec0e4871101a61cba1d4c3290f72270c34542d78a2a0c9c49184870ace243c3c842af8792257c2778a0307ba0f9432b83bd0049091e21a8859109507960f287ae848711ac3d7422d8f5e008c0f2c46b0fa106a60e184eb0bb205de0e18886829b144c33b410b82f203044a3410782f2030418c810a81a7)) (q (ReplayFast.packedGroup 6 0xc5c4bc403984ee014c01b81cd0bda18d42cf85e70c72166c18881c9054a12cc270887d098200e4094848f0092080420383a3009e077c0ed8531077218342ed86110b8e173429084c9083e0f142d180eb01ba037c19d812302b9014e02981a883f7156c45741ed8b02099c28141d583ae26f43cf84ca819f0dac067858302d60c0a0e7c8350575073615281c906220ad20e5c2d311d20dc20e3c2fd04ce08e20e0c34b05e6096c2ba417f89e22772059c0b3136d056631885e7043505460f381ce829b056434141498336284401941298386081a08ac1ef09a903f60e4899081f300dc3e840e5839226b2071c3250fc903860e6899c81a70c5c51940cd8292026c0a3403788da033401b87f0819b11b4082846d0199033e048836b12a103363f1849912aa27ac4498242818f10e445d40bf85460a9439940bb8a1a1892056c16306e5019603283e0812b10d424c84ae81130da416940798a2a1ca203bc49f081101463db805080b311d433640518f161a6c2fd404b8562089c44140418292051c03a8854806f11b4011400182fa0de400086c500821b9c0c88489006e0c5c4fd830900961c9201bc00100821b9c0be8489006e01364318724806f008c00086c500821b9c3e686970f6600dc0be8587039221843d284e70aaa196c33286610ff617c40bf404b836628740a581291441010600086c5006e05f402583190e0e008c3e687870d2e1ecc2c380410e4a01442aa804d00b21d02028c4db09ce209c21a87a4809b1c1c17087b30d2e04cc01185870aaa196c33286390cc21fec2f88381070605cc0bd8175125e178c12982570aea15e42a5855b0ae20adc02a87cf0172206a020c7cd0e0e008c3c386970f66161c0e4804d0cca155426d84dd09ce1f3c3d280670082034c412874080830b8402080ad0fe501363fd85f107020e0c06382731449012e000801b8f9a1e1c34b87b3009900060be802300021b2c03b800100961d1c01b817d0036014418c80be80a31ef43c986a30632008c2c389a30ce6016422785550b3627bc30380ba8037000402587470f7a1e4c3518023006e05f42c3831b00b2113c2aa859b08d2136c30380d30f550006025817d0ad20de403c8309062e0c2c000848910c6271c2b38717117204ac4be89bb1385000603c817d0002012c01b805100360c5c067830b06121b5436c85150522121c10981ff03a2083c1e0841680f3000404480370096006c028802302fa161c04a80790aaa11442738861041d01e601185870cb619942f986610ff60b2c1fa83810706026406680790a9623942e440cf8dea0c9436940958002022401b804b00360144011817d0b0e033c04a855508a2136c26e84e708c2064424488610f5a12ac25887a70d26124c24d843b086602440f6852b1332117451e40958046161c32d85f30cc20b2c1fa8094819f008c2c387030cfa1b4c04a8861123e155204ac0230b0e196c33285f30cc21fec1c180791411000618c8089006e012c00d80bf011200dc025801b00a2008c0be8587012a07fc067800109ea034c30285e9039206da069c43501a5000601185870f421a4415180cb147625bc3fe81750bce166c23085f30c0e0b141c08253144a16ec2e780e90002078a067c0230b0e13742aa865b0cca19843fd85f10381025601187030cfa1bf40ff8701086a025426d84dd0e1e033c230870881a70e041c1827102e6217c23f8424819f10d439183c9123222641f28617007a144c295853e812b008c2c385550cb6199432e86610ff618cc1c0838304f609cc0b98175095e02543ca40bf81961ff42f3859b0be6198430380be819b02642ba815104ae033a05fc0230b0e0fd41658381070605ec0ba89590bc502562a48981076a142425e4089806e012c028817d01fa02fa00dc051004605f42c384e90aaa196c332865d0be619843fd85f10b6618cc1fa8089017e0b2c04a80d3003615d42a585490aae15641628a3103b2070c41484c1017a1fda00dc02302fa161c27485550cb6014404485f30cc219943fd85b3017e0254069863907ea0b2c00d865d0c6603342a585490aae156416281dd0bca0ed40e184c081a71b741d3837d0e350336011858709d2155432d86390cc20fd40be8051011202fc2f982cb0036197431986650b6617c415181c313a620a4201825d03b202f422280030caa193c25a851e812b008c2c383f509d206fc13b8201070e081c0ee8079012902fe01186d710c22722044c17d00a2008c2c384e90aaa196c33083f50cba18cc33287fb0c7217cc42b886b01fa0b2c00d80bf0aea15e42a585490aae156416382c5146205640ee85b1011218ac322849101ca0fac28581ca817f008c2c384e90aaa196c33080cd0aee0c6405f40cd8046161c27485550cb617cc16586650ff621ac33083f50cba18cc2a585490aae0b1c1628a3103ba076428f86510c9e16640ba80e3070e000c0fd83a3098102fe011858709d2155432d85f3059619943fd886b0cc20fd432e863304ea0e0c0ba85b1011216b4315864f0a3e0fc41f984b5092228c405f401b8046006c1d288f6817f258c0724051804605f42c386750d861adc02880bf0d62122443189730d6902fe0be86b30046161c1bc8133017e053433240bf8aaa137427389310d9a07f43604051804605f42c384e90aaa03e4332404b804605f4070804b00a2) (q (ReplayFast.packedGroup 6 0x25e2015c6c90fc6043445487df12a6128c115829f02621d1451187cb12420d0c37f843900c600ac1ef83c3024d04c616f8936824f23dc4c5863b08920912086ca2303f21b241bc87cb0d3e1eec3f287df0f0a24841e8846111520994197836d098e1d140c98127073a0cd44df8387064204343af836f099604c439480b90f2e106451a410d84fe0b9c1fa810d0ccd049e364832f06f20db42638745144624843f2869f0f760a5414f828b0e52132c093875e89970dbc45a41938d920de41b684c70e8a1a7c3dd819307421d7c14a836f039a1ca2263c2df07360e8414f847484cb07e4364878511521f2c2308a230fbe24841e887e50d3e1eec37580cb0262179c2f6863504ca1d7c1b7874501ea1164190883d0966110c077436f8bce17cc1e8882b0302036417342658d92288c0fc878511521f2c37580cb0262179c2f984610fbe24841e8869f0f7609943a282a3030209fc19082e701b20b240eb8250830317b431a859f0bce17cc41e83b703fd04c641f82b90e8a0a94132875e82470cd434180d90245043e170810f06de28040c0808b0261130e184832d142e073a25ec313057509562f881cc83ff078415182c91226055c45689d504aa025c3da4005800a07fa25dc00512650a660028298832700140c94247800a091a093c005024d08b6002822c845700141154149800a0522067c005019d01060028040830300140c041cb800a072a018c0050061037e00280de8433001410c44a3800a28421dcc005077112860028a18893f00144f143a7800a0e9a248c0050cd5121e00289c4834700140d14183800a060a1a1c00506850d060028340851300141444481800a1dc2149c00505250eae00283aa88f7001441c4475800a23f222ec00510610dc6002837086d700141b54429800a216a20ec005101d105e0028836882b00144044413800a2242202c0050b6d0fee002881287eb00144194091800a024206ec31501b90fce18e87c287e300dc323406589ea10e4032414b8296196212fc52d06c21612002c0050d550876263825e8427131c10e4199898e084a059c19901650fae50980b283ab131c0ea417f82fe02ca1f0c9dd0165045608a80b287b7268405943d9898e26a21e7c8cd01650f3626384ec8793131c1ed43c7898e27da1dcc7f301650ece4f380b28753238c05943a7883a02ca1d2c50f01650e8e44780b2871312ec05941a3834602ca131c4c704c50e1e39180b286fb26640594367908a02ca1b2c99701650d0e2c480b286832254059432192b602ca18dc94d01650b9e42180b283e707cc05941e983d202ca0f8c1f101650b5e1e480b285ab14ac05942cb8a4602ca0f7c1ef01650ace27880b2856313cc05942af898e13da13fc4ef016507de26381f684e71364059425b89a602ca128c4d70165010e29480b2807f131c1e7400f898e0f32006c2a3100e07244e54005800a0034007803f0c8e118434e403f808600fc22c41fd854625920a5c46d0c8d051e32380bf806e0002059c1fd0ef602fc396879703fa1dec12d87e1017e1cb4334870f0fda1f9c3e7832d090e067423f84890ac218bc37780cb08c21f640a382950ed621dc19a82df0e920a8c41485e708d217cc3d682c7086a201406c84af0a8611640b885270a020f6c1bb81110166050a0a3c25b0fc207f43bd80bf0e5a0cb40ce86a7120a1264473883a817f02fc3e780cb0dde02e43f0825b03fa1dec0ce8147065e122420c8272828f02fc3e780cb0dde02e43f0825b03fa1dec0ce832f091210640a3814b0fc2096c0fe877b033a1a9c25884ab013e11d40b580910c5e12941b0852e817f02fc3f64229866a1ce205fc0bf0fb211843e740bf8f9e096c3f087e7039207f43bd819d017e0abc13f87e104b607f43bd819d0d4e123424d8891073e0e7416f830906460af43a487630bce0d242ad866108d215ec3d6851b10be10d42b28542817f09fc2b4825b0fc2113411f81fd0ef6067435382b1091a126c44880bf011a10ec25889a9090a122411484f705c6009a114c6ff004201fa05fc3350fce07240fe877b04b603fc35388fd106602443a480bf0ec6094441f83110ab6179c39c85fd0cc20bd4179857b015e0554114851f0b7e03a2158c7e104b607f43bd819d055f12bc21a84690f5909fe12d87e103fa1dec35387ef093221bc13f885a85330b8c19180df07360a6441942a78b02160c153823b06010a9e0088059060509fe0cd888a84f70ec44bb41fd84f61fbc3f687cf04b61f8435381fd08c2204c3ec827d8a5a229a13dc25b04eb03fc000425b84b61f3a139c4ab0926271c317425f84de14ca12dc6cd08da1fb212bc2eb05d20d4c180425380c22802107c18f05c6249a0c9c321048e064c0c18833041d091e1cd82470741049e4198091024e21a2123c29f106508b617180de8457216c2504227865e261a10ec439011a13d42a284ff018d086e4468a0084270da419488690b06270c10980f5118227da109c16b0945083e145839883ff0e841cd835d0cd5043e17080ed021e28020fec03708c211a400087d90f5a02543f741a98bba08aa0ccc4ef121100ce2298899093e00ca0aec475119d00ae01584130781048e4d2892081df0a942ad865481d703bc22c40df87420e640cc883281bb156c17a8883023604743c64069903e01a2029c71d0ff9010609580408093) (ReplayFast.packedGroup 6 0x122627487ea853f067c14f839c80a3008c2c380bf0eb61c1c2c5872480830144020418180a206020ffc05103fd037602880dc890b01442f540e780a2039a23fc0510f1d117e02889a2889f01444b3444980a216d21a3c051068d08160288204887701442fd43bb80a20eea21cc0510c1510de02885b0886b0144310443380a21672218c6e50d620314373442d8fea1f42211c25d0685107615a82bd054a107220fc173068510763ad80cb0db110663268013002a002c0a3412b8256131a1ffc30707bd0fee22e82da87df1ad401b871887db099422943e9831602421eec307033e005a1d4c26506d9086e16b83dc83470bfc1ee40a7864210a204ac36f014e0db2028c09500a1021e1328954810b09442b3408185fe151a028c05103461e82028c21b0ede1ecc01b80010f821ecc1f78081010e02141f483ed08c201443e282d707510f8e1f283e30816002a1edc2650afd0f3e0488413077b0b542a243a7833a0d0a0e0c55b03810c3e0e189be831b0b8c0c6417d86b205f2095c2df025500ae187802a800b0b7400240fd862e03f20a4c08d0291005e257801686eb12b400b436f8956005a1b6c4a9002d0d0e25880168337066c00b419f833e005a0c2c185002d06260c480168317062c00b433b8926005a0cec19d002d0c962538016864310ec00b4307886e005a17fc435002d0ade24d8016854f127400b427d892e005a135c495002d099624c801684bb10cc00b4251890a005a0c8c191002d06560ca8016846f122400b4197832e005a10dc27f012a1f040d187a1002e10d41268251046e121410d425188fe086e488821a849b0b2c44f424588fe005a11bc0150026002c1ff422d86460a6c116421b8d8611b43d941b385ae09420d1c1b30f810566314894311e502563e0809509661ef204ac7bd09ba068c31c865b0aaa05643b78587002e1f1404a87b3006e118436187b704fa0fea04ac7c503661e8404a87b308c21eda0acc7bd09ba068c31f85f1002e0564390832d064a1ecc371846d01961b0c0ce8669098e1c0c414873c82b31ef426e81a30c7218ec319863f0be207240e688790eae14143dc86e3063a05643d941b388d21eca0d1c41f084613220ccc28f050202420c6c4a303d622f4416417d92a605f4153411585c204541dc8067079505f60c1841c82eb07bc16e88e908ea0f3a0b6c953012105860788068825709140c38412821f0b5c07540b7808615fa03cc2cb0a0501de159829b0a1a0b2c2a040718946045a024c4dd10a60122020c4b30aaa196c33286390ff617c4015878f067210b41c0402b867605d41c140178fc600ac3bb80770e1601c400b8041115214143e5817d0fca00dc3648079056e17b431a85150e52144c1ba87df141e072443c804280831f8c01580770e1601c400b87cb0eee00dc364831906160c5c375875f0e5206cc4fa8040802f1f2c3bb80370d92043c2b384610faa02dc18c830b062e1bac3af80170e51043e18488a9016f1f2c3bb817d0fca03ec3ef84b309ba00dc3648079056e179c31c84690f52019c27a81310a36149426483c3006610c41f183bd13e101e615182a50e8a1d7c1b488c0802f0c9c0d98483091602dc00b824c80e301dc38587cb00561ddc0be87e5006e1b2405c80cb0dd601e409583310ace120c245807113e1005e0e8801680e314944aa80710b02140c0b8810f04ce0dca095c7cb01961bac3bb817d0fca00dc36487e30e521f7c0e480fb025617b431a8449107904ae0e48317110e03f43af81990e8903ee02182b30261033626d813080f31f2c06586eb017200ac3bb817d0fca1f8c3ef80790ebe144c2b08329138e27c409580cd019d010619485110a3227c42b0804080f301e4282817d0fca07240e685ed0c6a21e428980430a1a27c450788a880ef00ac3e587e301f602e406586eb02c21d7c3e5877702fa1f943f1816d0a1a144c4f88077115105b6194877702fa1f9401b86c90ace120c24589f100e3033c292818d0b020c1c28180b705fe08dc038801682c31f2c0fc877702fa1f943ef8785038605dc2f68921089218d44cd883d0a0a048e13f8043026103ee511802b0fc61f2c3bb817d0fca00dc36488a901f620fc46c81b70e8a1d7c375819907d503ee3bb817d0fca03ec490846108d200dc34f87bb0bce17b42f986390fbe058424f87450302048c1b341618c6a167c36480930872018c0b0827f096621e441e8a310a0a0ebc1ef83c30992146c12e84fb0a861484138864b13b204a20b0c8c706420f92098c5810afe1504054817106d609841b8837281f707e43c2402b8f961f8c236802a81bf03ec0b68161073900ae3f186c900561c2c17187cb0536089c09880df0e8a068c10d888d10220e7c494809101ea04243ea861d09ea117c3d4421b85c60a6c122821b0ebe0a9411386eb019611d403083db04261ea43ef84b30762130a122c4c707320d6c251421b864608b20d1c2e309b6068c3d484e3074e0f3c030847483470a6c17180670346187410984a3032711d41cf40df85c60a6c11386eb01be04c43f287cb089e179c2f9821b06461d7c4e681d70325086e14d82e30f960e841cc84a304d6064e490806709ea087a06fc3090626037c3af41318f960a6c11386eb01960b8c09387451152254c25184a10456121c19a806106121ce406c8116824f0d7c10d410d863a))))) (q (q (q (ReplayFast.packedGroup 6 0x128c08b813b800a0b84105806108ea0b42002c2e102760634002811681bb012c06e4005800a04ec17080610422064a0eac067022d063600281eb0319001609d800505c20754248838d05b1063607882cf111a024209dc13b0319077e02a86d8805b0464016860108ca18f20eac2e1042e06340e2c061032506ce0cd8189012106961b489c2815b117c2bf8095015a0dba0d1c23f0665060e183809082fb15fc2c180ad86e20dac13780ac82f7099424f819b060e005a0b4c5f31225054e0f481b282930bfc1a1413b850e128a09cc2dd0536130c1cc40c981920edc4928a3082670ed42424131838a23c2091c2370acd03de07b87d308d21fc208fc32f046e271a07bc7b1046e03dc4e3832f0efe1f4c01b86d102170bfc08540f781ee1f4c3f884690f620bfc08586d1006e1dfc0cb895c821706441a140f7890628b203ac4f505fe0f9a035c06b0e261fac03a81c90e620a4428a808101c71ec404cc4690fa501d62a9806b0e261f4c01b846908c21b443d887dd05fe13d4033882707ce0f9439883af07860b5c18b883d096618c40d286390e9a133417084ca80d71f4c03a87eb0966235424480990e9a125436881f908d211843d887dd05fe03d4071895d06da05cc0a4818903220cec04886f30632032c0db85e70bde17b431c85a10c6a21e441e8505075e111c09d806b08361f1c29381d507f6150a071c4690f6212cc24a879d0d5a11e412889df048a0c6406581b70f8e179c2f785ed09f218e42d0859f0c6a21e441e8a31075e101c071850b04ee080410381df03b601141ef83c30992148432586490b52163c21c8057023e05ec09c40e38f3a1ab43218641128a17344c440a9836e1f4a03ac7eb06f201d42f481c3092a1b443e98469036e1bcc4ef819112b901d63f581c30912125436885d700e9026605485e9013102a615182ad0e62038c37980a189a21f4a04cc4950da20de42eb80990fd6070c03a40998bae17d40f0891306f6235410040758fa611a423087b10fba0bfc13f82d700660e1c10d83e50f8e01142088803040d017e28287d3005607e43a0830900be1d6c4fd83130622254c373872503060a541958487095a10a417480a90c3e0aba02fc3090ace033c02f877302fa0d6414a84ad0b01017e184831706321c9437382970916120c03a867b049500ae3a087d302b224d428d83350b01006e3ad802b0035013612a866480370de402687d30b0e006c4f0810b00010136021857f04ca09ac3e480d1024600e623287a480571d6c01c804d0e4a00ac28d87cd09ba12cc0e681c90bce22fc31c83af09920f0c1e987a509ea068a015c0390056161c3e9805f0afe09ac15380d10512150a02fc02b0b0e0bfc3d287d3026215fa026c0390056161c3e982910a2a013402f85430b020c841b8405f8fa614541488081001e1e942968525095e017c23287c9093e117c132845701160dd407b80f5059a0b3c05086c502a21d641f8404d8056145401c829101021e942c387d306f201342968525095e017c04c813184ca054a04cc583015a0dd202fc25d064219dc048826b08ee05a42c1404d8056145401c82910b0e1f4c1bc854304ba15fc2c0826b054e19dc117837280731d6c01585870e0e00e409984e50fa60c2c1bc82a50f9a070c0bb887d096622fc2f38505075e18e4026872500be1e9415783d312c204c202fc2ff00be12bc1b68265054e1f2401f841f08ce0f7c296803d0d89017e2928955054e107a026c75b02ee17b42cf83af06160a9443e850506f208fc13b83330252159c02283d7098e1e9401f804185fe0f7a01cc4e50dce278443187250f9a245445a8277007212cc45f85ed0d8a167c0c8812906860f5c24e402b80561d6c3e684dd0aaa19942f881cd009900ae01586070cbe0102015c75b005617a432e80418aaa13743e6402b861600ac1c0838301321e1c34b87cd06161374020402b91b21b94015830b067a0cdc19c87d30e8211fc049805f14021c1a23fc6970f0e11fc3e64195832a024226cc3f50601135e17f84d50f9112be12284ae89ab062c15b801687bb0bfc13283dd04be0fa400b4213853a084a269c2610a5d109627a829b0849132e0eb88b2898f09141328955095d130e23a819f000912c608e81210909127617f87a48137093c124809b02c7058c24e44af84a219da20fc4150a850cc60c5819f0121006e011800100360344233889b0f920bfc0bcc33b06d9006e01180010b0e159c0bc86e70216006c3ad83270e4905e601180010f9a161c19483310eb61c9423781c90f4a25ec17f841e8037008c2c385670612006c38387cd000207240bc80c1109e226c138808081a3144c06844ad8f9a146c479863f0b4a07e41968797048a021411b86770a4a14043e98249147e1d9c0a1875a89570bfc1f244a98642005a253c19d073d12861228374893b099c048408189ea020222fc2650b050e9623387c884eb1dcc13a89490ee6161c0fc87cd0aaa19942d9845f066a0cfc3a083a50e4a06fc13b820103ae0bac16943a58ee6117c19e875b074a1454193849b0acd117e3b985871292155433287fb0d2e1e1c22f8a2f009b278402686e689370914128841882c3022c0b0449981ea0b7c0ce811700c611d4462402585fe09fc16b83cf04360d0c1f288ff00490f3e0cf818b079d125e3f8849588da1f4a249c2450f8d) (ReplayFast.packedGroup 6 0x1bc38a8725006e0004398872b0236033438b872f01a60c2422d80cb05fe07f426d84dd08c2228c02183b30e4e283c45c40d38e4a00dc00087310e560de41f780cd0e2e046c03787150e5e0bfc0768151048a1b540698a4301960ecc26e81fc82371c9439785870e6204dc08d8a4308d209ac072871e82371cbc2c3873102a601bc38a83090e56046c28d804302b2069437a411b8e5e161c398811b0afd0626292850305fa160209bc1370e5d054e06687170e5e161c398837907de04dc0a8c1530336033a076c3290311033606682ed10b903360c5806f0e2a054419b82ab0c0617cc16286070cbe19842fe83790322069c39880b701da03320d3c2ab03f6070444184fd034e06a2066c72f008603342aa41918e5e01bc38a8151066e0aac30185f3058a075c2c38731016e0994039418b8e5e01bc38a81510c0617cc19b82ab11621bd40c585870e620694521824503210696397872508c211a4393871f04ca117c17f808108ba005a0c5c72f02a2181c32f855509ba1caa0a8c15104e2062c12282510c261c9405f8731034a290c29282ff0a850696392819982e61cba0c5c18b0e6202fc392418b8316290c0c8c26b0e4a1cbc1bc80ad0229062e39782ed06f2159c392833303160fba0a8c2ed0e5e0de439283ef02a2158c199818b821605ce234871e82a30de4397806f0e2a05442c387310e4a0fbc19b82ed03120c341bf8173026e054a0c4c2370322054e2b38a4304d6026429a857e82a301bc38a82ed10ba183a0a3c79b0e2d050603787150e5e1c942308469061e1c9c012871e803b290c2b340198032007410140c389ca2052037c725018601bc397413b87320e6c0c584128273097c19883748187030c3924137848a094430989550237099408ac4610e4d030e1f787190e5e030c2c3806b0236045438f411b88d21cba061c0c30e550456397846102f61c9a061c7250236045438c872f09d2155433285f102ee1c5c32e863303861c6c34081b700021b543988139018623bc15a83b7076a141435f86430a1613e422d88a10ace04dc357413986121abc0d28a431142159c2928137884e08ea08dc719006e1c9208ac6f50e5e1c941f78461005103b61358a4281cb0bfc1b640dd8562054a05ac0e1086901be236846108d21ad439384990e3d01b64d881fe804f01bc03682ab01b9007e388814101da0454013801e805b02d4433402785ba0d7c0f5811a803f1c44013802d022a03b40a086cf0fe207ac0eb82dd0d521e643f4813906120cbc19683230de21cbc3b280c10392156c0c685e70972007c3d781470235007e06081c9031a17b431a85ef0b42179c2fe82a50966137c072801f0276141c20384b105f21a241208335131a04da0a3c21308e9046e08d83e9073d05060768115005a009c38887d1085a27fc1a98765054a11d416e88e90fd212ec3d784b309be0ec4378813b06261cbc0e78481065a14540da809a82770c44093c1c9039d046e0cf839e822b1c4414d80ed804e1b3c07c877c805b1c4401386cf0fa200dc3be81750485009e01680270e21018627a8114804f05043be80230fe20b84500829d004d00b638881410efa008c3f88a0100c200b204cc26b094101ce1f0804304fe01c61e58272808320f41d78040805b0b8401681730322066c0c48091033205440f58127043e074426d807100e603b40a38a010c3501ce048892910ca0cd41b889fd00e6161c03540738c120e0a038c2e1004601cc49483710fe100b6038802d004628043f8407385c203b4078809102a2049c0e88656805b01c4014844d05c2045c4d380ed012206640a881eb024e087c27a802c80e30b8404583b905c20194076808b02a200a4226803f00e60eac32b83ff08ca01c2039c28f00e6026208ac067095502ae090811b087500c6178854b05ed00a6018802901ea0b8445981eb03de0194417809103aa05c4007892a80cb018409d4031918200a610880050eea0b843eb8029075e00c40f3825301121d7408a84b30fb6137421781b5117d00c6014821105c201944eb8253006210ba032c1ef00ca077c3ed4099864202aa032c2111402022c014806500620b8410c406580520844170800701da21240328219077d019601480650816104410682090a8d019600383c0805300a427a87db00b707143d34029842215a417080651402022c03081150052054402d863d01321f6a014c211140200a41088a0101160a2403082e1035900a6030808b05c20a240148220822b0844500808b0229019610882e11402072c032803f03dd084600287750fba02fc3e441df80e2071623487c8813301c40e28a010131071603080ed05c204ea0c9c1df0ec104ee0cd8116824f0a0451c4071800a1db407f807102121e9c13283cc821311843d2402783360c841a18237004d00a614e819b005101c600087b0800b0b84038813b000a085408481c480e301c407a819280e301c4170820b0922067409381e983d2129c252847108ea0c841a14029864200a2038c00505c2082403882cf094d00a6014869880e30b840f5807084170d7416c419385c2064a0f4c19d094e12a423a4193905a01c20c6c2a5097905060c6819d028106360308475082d05060c6814108ea064a0a0c2e102320634078849101da064c1678139064221b41a18141004d064e17080f10922129a0c6c2e1105a)) (q (ReplayFast.packedGroup 6 0xa8c04480ff03c2139415f88f3038618fc31d85a50b6618cc3df89d5107a0f5c00c403b8ef20a8c044805303c213940ce81030fd604c42fa85f90bee17a42d586710186133c2a483c300760d2445a857b000e123422a80f30526042406d839c8213014c04484e503c2040c3f581310bf216ac26783c30bee19c4061854900760d242bd848d08aa03cc2fa85e905da0a8c15f837704ce036c08187eb026217d42f4803b116a001c029808909ca07842fc85ab099e0f0c2fb8671018615241a4857b091a11540798293033a005c2cf82ff0f5613940f083d5040606d4438403b89ca078409885f90b56133c1e185f50bd202240ce80530076005c22a832105fe03cc048841302120e741aa862682130c2419688f9000d00ee27281e1026217e42d584cf0076030c2a485f70ce202240ce8053091a0adc2bd8413066a0d3c1a88109073904c6044819d0546014c0f082bf0f7e0b2445880d902ae0cd41a78109073a104c14582b70302003c22a410980a611340f084e506120cb400381bd11f2179c2f686390b3e133c1008203012e0f5409b41038546014c0f08265020622c419a85828207099427281018bf216ac26783c308a5017e02984e50202017c2aa865b0c721984061897f0a92123413285730fd500660f088f3038618fc2f885a50b660064414405f89ca040c479405380be04c4029805b80b61194084413183c2161c08089d280a70bfc044856902621dd40ce818f002e08dc12284a50f921ba40b8816b0196046c3ae8a3f0626014a098c13108c21dca098c2ff011215a40ce818f002e091424684a502e205ac230811b0eb628fc1a4855b02a1046e191830280bf046c02f84610f99017e15f88f30c761184319805f1279046e3e4811b0262159c11b87d70dd223cc065863f0be220a2098c7d70612056208dc5050a2a046c3eb4019803207fa081c63902e5040627285f302e5036e184832d1016001a044c17503c2139404485d508da11bc23387cd11e618fc2d2878701b6235c080898a811305d431c88f3011200dc3e6408982ea18e447981e109ca17cc40689930582030c0fc82bf0ef2066c4e6876106460ba404440db8262036c01d83c50c2a258c2c682c90372040c101419b89661fac3bc846f08ce1eac1ee87d6811317cc31c88b111e60cd409d8778805b0224450802d04da06c40fb419186760dba05ac54d0886110421f80b5039d05d60d386d100021aec0cd81a906461ae43cb80070d9e1b2c0e481750d6622d42f385ed0c6a064417f8343034a12cc41e80ef08861b120d2c2ff04fe0f3a0c8c1a50d9d05d60d386d100021aec0cd8797000e1b2c0e486cf03520c8c35c81cd0bce17b43308635034a000435d829b0ab60bfc27a80810a8a141428d8879079e05d41ba81910d6d06a636286cf035a066c2b385130d9e1b144e38a0d02f224c20cdc6cf03821b140cd81c5049a09fc0d441c58d8a1b3c11b86b1038a118436386e50382066c28681a70da2000435d85630d96242c26a84130a86146c280852706620e741d082e9059a095c22c86b9078606340e5c94308410716367819b0a1a1b140d386d100021aec14d80810351070636782ff034906b617f81a988d21b020d3c6cf034e021c49886c4834f06b436781a9034e1b120d4c6cf04d6283412e81a8835b1b3c362819b010e118436341a98d8a24c41d480870335069e23480e50d81066e122819a834b1b0423486c4824f12cc1d881268337094450640b784ca02da0ccc50d0a261062018c3450be617f433f82590061060617f8180815b099405641978a020c020cac251049a09143114191891a0d242bd418f85fe0e9a0c5c0370d95061e36380370f91061612882370c59060e1538016830306cc00b41738cb615520b7c2ab0692220a0a9c481000d054640b857a82930d44102844f10e9051e14a800680d3022c0c3816f00d105061308580826f1644219411b9002001a066c2e3019a128c1b08287073103ee17f80fa822b0bfc2628879075e03ee13f821a81bf0cb400340cd87360e841b1849081731fe451440b386ca010c15980fb09221502058c3150ab61a2402584b080fb06140ca407183e20c6c038406f8ee601bc3d28237032e0522037c7730fa20cbc2328237032e1f242b3836f0676034200ec5670a760d0a003c7250332001c393872508c21cba003c725000e1ad4236872e800f03fc00386d50e5e1c941e880b3019a1c6403787150d021cac18980cb0e2e08b437a89b109d220a40c08024800f02cc18480cd0e3201bc38a801d0906159c00383350172270c35a8717031e0d241ce85370e61001e00e84830e56001c08586b4800f0fdc066871901fe050437a829b000e0cec22b400781660c24066871900de206406f8007016201f205cc72f08da1c9200ec0b3061208dc00e40b380de1c5439782a30e4a11a438f80b30ffa0ad405c89b08167033438c87250e5e11a438f84610e4e0bfc26a84130e4a1cbc066871908da1ad40ce84690e3e01bc38a85e70be6045437a82ff0686094412286131486150c059851b02b21caa08ac0cd0e321c94397846d0d6a0674234871f022a01bc38a82e30532051c0ea41158e5e1c9408a87310e5e1c940b980cd07ba1c6205cc725019a1c6405c80cb018a1b5410786b481db0cc41b78343054e060a069c3fd14850336392872f02e6) (ReplayFast.packedGroup 6 0x42a003c06709ea0e1c16b800700660f8a026c0cb021900ee1a189b9002d00a63f8804d0076020c3e9805f0e2600a435687eb0112034c03580df0ace11e44ef819d019611843ee84690f6220a423481c301fe0a8c2f385ef0bda17cc11e859f0c6a03240ff82e701b203cc16381b1121901ae01d87eb0112034c02f87130386020c3e980290efe01ac428823101960c24091800281131f4c07b8003019600ec041805f0e2600a40e1885108c201ac3ee877f01be067403a87c70212021203ac245032100ee03a831d007501d603a87ea8107017c244871280eb1f4c02f8713037a00a415182b50bd2197423484e90aaa118403587dd0efe06744ae87d300be1c4c23487b109d217b431a859f0bde08f42f385f3037a03fc01486ad08f2277c122825101921f1c0ff838680b30c5c02c405f80520a8c3f5805f0efe0674171829b07420e7c18480df066a201c2f385f30d0603640ea80e280bf1fac035805f0bd219742aa84db09ba139c3d8806705fe01d4126808306da0d0c0b281b305120ef2041c40f0925017e07b8003014200a202cc31d00de000a014c04d00b21c4c3a680290fe211843e940598e9a016402f877f092e1b443f887d308d211843d884990fb9017e03587f080b300ec3f8874d092e1b4402c86650be21fac0e1805f025602a43bf405f80b219942f881c30612237415e405989121552026c4970da100c60fe813a8007000c37340078562019c06e810f08f5000e3788003000e1b5c01886db064604ac0b940318006001c36b8089017e0fac379400781121bb401886f3017e1b6c0b186e90006001c37884e908a2197431986650b6617c432d86610be60bb436e8679054618a44148403018a02f4358804d066a0d3c1a8805f11ae05240ec858f0bfe0c7c13c812901ce1b8416b810f08a6016408d405f83860b0c07489d5040216f404b8436809b19fc34181d903ba163c2c985ff0c9616f418f80e9091e017c28f857b0a92156439f8509090900c60b186e9011202da003c6ed000e1b4c37884510cca17c404480fd017e1bcc08180b2800f1b4c00186db045a05cc37840038dda001c36c86f10006037c026845080071b64152830901121bc436e86790db6068c01b80bf0d621bcc228865b0cca17c40bb8403110e23d436981b50376038400185c30ba200c404d86d6806317f42f982a5066e0b140f1808300620964092855f05e5001e36c80890de21bb415280070db600dc05f86b10de6114432d86650be617c40bb81cd110e1b4c0da809b0dae0cdc16281d702fd026e0f782e11402094c0618216800f1b6437680890de2114433285f1039a026c369815b035a040c03b80070199026e15286f108a219942f88403039a196c2f986dd0cf2070c23682b505721ac405e80c70b1e026c06786f31056054a067c42b01b61b5a063c6f109d21974319865b0e0a033c2ad86d708561bca04dc6f1054a114432d81c30cba18cc27486650be20ae42228133017a11b43588403039a031c04d815382a61b5a063c6b10de213a4228865d0c66196c2fe85f30de6031c21588b70dad04ce2ae8694818f1b7433c8133018d036e04483890de2114432d85f30cf20b1c1a380930456036a063c6dd0cf2177c17d80c6826715242af81330981033e32e86330cb61c140ec82ef0355031e04486f30dba19e42c78433012610a41b3409b8de2114432d85f3116e070c32e863309d20a9433285f10572111405e846d080607342fe86dd0cf2156c077889710561c1425a85df0b260bec4ba40898136059c4fc809b0db600dc00086f30de2065c0b383170612040c04480cf018e05ea0b3c1970de2059c22886650be20a8c3768807038a040c101c089010107160bd86f0832f026c36d80bf0de61bc40b386d30032146c1ed80da82cf1bc436b816702f711a4370416781361b6c05f86f3006e1ac4378817b01b5058e23086f0829b135420940db88c21ba204dc6f10136080c04d83230de21bb4369868708d21144370865d0c6621e4282856701b6094419186f108a2197431988790a0a159c487811b0cca16cc369862d05fe0a7c0cb82350a8602441388167115a0f1c36b40db8de2114432d85f3066a0d4c48986d6819b0914316409b8de2081437681730da60a6c36c86f1000a0b8c22886650be2073408181ad01be071406683a11236058c04d814d01b6237a102c6f108da118423486b10dd21b840c7849905fe091436b84d5030a0064209850d11a5080e116817388da1ac20a9c2df01be054c251835b02e60e620fec3f5033e091a0f4c045025101a60ce84130a7a01a400b4161833a058420981e883f706a4081854683d71b0401b87a4805f00bc4c141af88de1aea0c5c7cd03161de2036c23f00d9001e0d7800683cf107c0034051847e014204dc09b000d071e11f81c683bf26dc00341d190c6001a0e2c8e1000d070611f8938837308fc48a41b18526001a0d6c797000d06a620a800683370a1400341738506001a03fc23f00fd05ae119800682b70a340034157847e0a820a8c23f047105361258006826f09240034131849e001a084c517000d040e28a800682030c9c00340db83a2001a061c28f000d02261488006809f013c347405f82b60532029c73500521bea01dc0f70de5006602981e109ca0a8c02f80190076161c0358265020222c419a845e8033))) (q (q (ReplayFast.packedGroup 6 0xc43b2855b054a0c4c0c685e70bde17b42fe823d0c6a00f42a684b3096e01e411182f305f20d2c1a68121023a00fc225847d026a12c421d80470b2900fe1d883b5076e0eea01ec0ef08861302018c1f90fa20c8c0188235066200f40ba82e908d6118c1a987af0fb60e7417f814c807b14342b3847903861f4406586a901fe04ac3a588290bce17bc2f685f3047a167c31a80c9006e09ec3d7403783860f440ff803385fe09fc126402f85360202015c02b0d161e44128803f010a0c8c3b289af00060c240ba80c10fa209440d687e903920a9415d85ed0c6a00bc2f384010d521e64004802908d602d421187af01de12cc0d2402f896a141c25f402b808207e4015802f035a037c0a3823704a212bc00a800b0026074c1e083ad08da04c40ba807b013e0234045814f00a500be015802f06120c740c28566805f00cc0158045007a11b40ba819d005e0e2c1c88567010a08dc01b875307ea11a437f8636807b0de403784af0ace0c8c0c9402f833a00f4234823704a200bc31b80130ea60bfc08d84d5025d011602a8175033a011401e82510c4501160198041001200a40ce82df007a094401784af002a002c009865308d218041a48935004900f6022842300790156019802b08da11bc2578567072a0116211834305fe18da019c04100560024014803304a2097404289af035a0c241918003008a05d40dc80b90bce17b431c86610b3e013c236846708de108c1b687cd06620e3c1cb848d00aa150c2ad851b05aa09b40ac857b09660b4c342834d0891012e1798689044a02aa022c251007f06742114033802a002c00980330296063c01f4033806606742578185046e002c00a8013075a035c065802f1192044c08c865301b203cc480804b061208a2020c0410056097402282510846067402b8174808b002414d80810a8e150c159821d00860b8c2534043913605d2020c617053600ac040803f8c6e00f62348676806705d423686768057144c00a800b0026052c28980150016004c1d583ad0c4a040c28280d108c211a44f98637119203ec17f806107be25042598617008a1cfc0df81e111950026004802b0066144c01e803f04ca09ac4f9868b08ce05d40c78064807f00f40158139014e160a01ec561006701040158033033a002404c803f04a212bc3c880150016004c1d683ed08c200f201fc02b007e00cc09c818f054e104c04885430a8e010c2be888d055d015e236870680a711a431b4041808200aa019c02b0066010619084290b060a9c0b6402f848a00bc25740338066069c0158009007e0cc404c834304a212bc23586368067069c01583dd00660e943e84037801601fa019c02b05fe00fc0198036807f0a2c496403781220cc40c1403380560f7417f8009011a067c076809904a200be01e84610f2100ae02f804104a2097421185670066015c02981650612099402181b3012200fc0d3818b005e21641758067005600dc3be802d88ce1dd2015c569002200b401540678df600dc383402f805e019c0d7877c80cf061c23280f880a714b40a0854280830024020879100a619da02fc05f00821a2a02fc5130012017c03380e5048a12bc029c0150016004c029406784ca09ac4f984610ced017e289800900be099413589f300cb119431b405f80121e8c2328469095e02b43e4404184d60914019c36f012a05f2004c525001215fa017c1eb0ed900463e8801b0ee5002628685250a060a9c292850d0082150c14484d303ce021c004807303ea07c4450815080130044292850d0082150c15384d30122028c20282890826228c0f380870ad200fc15783df005e260c004815111420b9408c81a7031600cc02c802b0e0d00ce019803708c21df2008c5250a1a01042a182a709a6024404e84050512104c0f388a3010e271c28185810312071c1b981a300220024038815d055e051408580d480830a9c286832103da0242019c3db006601043d3403387b61f6c17f805f0a1a228c2a184f50e1215fc15381e708260704019877480bf0f6c01e80e505fe0f6c135805713e501061ed84690fb500f6122825113e500ce05f802907b600dc0ba846908c21e9c0198003036e17b431a857f05fe0f6c153826b00ae27cc28680410a86134c01e40578a2609442a1842302821012020c2ff0a1a0ecc01f80410fad014e1d6846107da18f2011c0230ef9012e20984a6804f072407f846108d2067402987810d221c0400282e305361cec25383a1054620fc19a83090bce17b439c85fd01b2019408b83f5008a1d542ad82f5009602bc0aa822701d2000c2dc80270b1a0edc2ca4053833a11a423081c9031e0bfc00b8471084a1bf433e870900660944012849909aa000c30b84dd09661bdc209831d09f21434151883f0a8600340e785e70a3614241db84430caa25142ac8434800f072401480bf00be032c18e806b08c20bfc3ba80570df6014c27a8067000e0a8c1f384dd09660ebc0e74057817e11843ba80cb00d60bfc1e8868d0ed2072407f81f909d204342f385ed0bd217c42f986390b3e18d432e81150aaa1414041883d0966231c1db844300da1cd407a808900820f0c21084cd0a3615ac0eb81db0a86154416d827105520984094858d02ae169c049805681130f24464408384fe0b5c2a383e504e207a2035c4690ed9017e01480bf000611a43b68033846e) (ReplayFast.packedGroup 6 0xa4011800b00021dcc0088007020600340354011801e002401480050046000402987728003161c00080bf003603fc3a0833f020e119c001818706761022007c011001e00240148023002711b41d24011801e0024009400d85fe004400282450ace003413f8546802700a401180010ee611843ba400f800a0cec007817501ea115a007c013000a091419d847706de0db4229807d027a0bfc00782d503e6159c29c825a802703fc0028245067611dc1b7815f06de02540d04011801200a40118005048a005c00981030ace04042368010802700141228015003a0024014800b002e09c401180130052161c05f801b0652007a00bc175002a00240148023000a091400580010ee6001c0d4827d06dd005600480290046001412280150ace040c0058019002e05d200cc005048a005400480290ace14ec011817901fe00b42338186802b00240148023002a03fc0d9819b0016005e00080070ee500560028245001200a40ba801502be059423b40158046029414481a903420ca4028801388da1dca002c009005200140cc8005001200a4009849b0ace002c00a8023003209d400b877300221c1c0408587000204041948271003f072433780028033001400480290026106412e849b0016005401180bf08da11a4211836d02ea1db40b2800704fe07ea009c0090052001400a80230066004c00b4015802a0024014800500460084286800b001a159c11b8003003e00842868005002a00342b38237040600640b581df028604b43b381a9026d006600480290046002c26e89f90031003600480290046002c26e8309001a080c0808018801b00240148023001600343b980110b0e0004194804901fe10c2010c01505fe002401480050046106424d85130ace098c18484db09ea002c00c81010652000c00fc00d0ee6161c00080c100910036014800d001500660048029001612cc0118011017e1d3c37d800d0386006420e85e70bda18d401e4015801200a40028017000a005200cc23703a1005e01187731136000200ac0090052008c009c0bf00d50036003805280171de405f87cc800b001426d800b0d16003414d802f0a8e1ebc12e8791070a01da006c00b000a1c4400687e909d61ebc01980250fa21e443ed8251031e0062006c4e10fd1002e002800b001a002c002801304a2005427484e70c2e00cc380401589b6065438682ff13dd004e005800513a2004c38689ef004a063c00c87d68027002c00289d109d2139c3808025031e0064384400d89ba1394386400b800a003403b80170a26189406880150016004c1d583ad09ce180407d806113e600662318174802f003403b829b000a136c017854704ba188c2738636801b001427184dd017600bc3d540058056143408f8003003e00140ba800d005e226a006c175001a00c406f83230612047c001850d09f2226c17f83d1001200a40ba86e500ae06f41f9846d0bce17b434b87870eb617f431c859f0ab60a9402784670f92135420985430f9a146c259887d089214241a6804a801b00cc44d40058056047c001801f0062037c1918309001200a4286800500f201dc1118033001a0c841a08019002e000a00cc9c90e81005e47d841d0bce17f40b78a28801b01dc018850d00660b2c1268543072601a2002c19d0056047c001801f0062037c19183090a1a0fe40048029000a003417f84d5002e104c2a1852701221bfc010807e801b000c0078019001a2724234875501960d243fe85e70be6244c01387aa801b13e434b87870eb61e94152874106921f34259800d039a14242f385ed0bfa18d44da80b080330b7c07a80eb0226207c06b40058056047c001801f0012006400282df02c20b7c002819d023e002417f803b011e03c41058113103e22740fb4019801200a4286811f000600c4184832301be006401a846908c21c2401787a6806b143438387c9005e00e200cc04700321d6c47c871d147d006600c80cb07e606f442885e70ade05a2018c11f0a1a00242b38031008a00d401f839d074226cc01b804302ea04ac020837702e206041e5805900aa011e023874080b3143403c81f50745015600c82af1239011e23087428087002407f82e908ea0d74190803a806f00d42868567007e0e841ce8031023e000c01b817505d211d416683530642150c28d82cb08b20f0c23687cd039602e201bc50d0ace00fc1ce89b3023e00240214035808a14342b38479023e000c1388413028e011c0ba812b00aa05d406581b908c20fcc2f385ef0bda17cc11e859f0c6a081c234803500b21e9c3a187d7019200da02cc2b71149015608f8003008a011c0ba812b028e104c13887cd00b21d040dc86290bda167c10088ad03ae0e8c1be827f0a7a13541e540478826051c13880ff08da1b940dc83f30bda167c20687a508ce135a022c031023e000c3868707008a011c0a3405388da05d2023c0cb001200a4236802702e9011628680310e0e159c08f8009007e0e744d984610e1211b40ba8043825601042398376808300fc1ce83f506ae0c842a185470596140437c82af060a018c09f81108063143414d802f0062010a01fc331064a255a018c19d120d007e015850d0fa2032c018801f0e221d2c14d8077005e0a8c3d7846b02ea067411682e30eca0e8418980df024e1fa2018c7e90a1a1f4406586a90f3213e400480290386)) (q (ReplayFast.packedGroup 2 0x91400083230ace141400682ff035a002c3f481c9001217b431a800f110a0c8c26d84e10e220a6c109881d07b209a426c400f8002003400587d1000e05d40128104801b001c0ba81e50017001c0ba889b000a091417f8179000e004c0ba4007800a0914000819d031e01d402d805d0fb5000600780050012) (q (ReplayFast.packedGroup 1 0x1d9418885970bce1fa417f8343034a12cc077843d02f21f6a001c005048a0004003800b085a06b43f481c90fa2003c026883f00061b7c3a5400f800a) (ReplayFast.packedGroup 0 0x340048029000e05d400587d1000a091400081ad0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862813 : (runProg 6 (evenMask 217) (s1862813,get4 s1862813 0) p1862813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h44 h48 h59 h120 h122 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862813 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z992 u28 28),Z1905,Z3613⟩,⟨(R u7 Z306 7),Z1209,Z2359,Z3901⟩,⟨(R u44 Z550 44),(R (R Z1495 u89 89) u125 125),(R u101 Z2742 101),Z3987⟩,⟨Z785,(R Z1628 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4079⟩⟩,⟨⟨(R u65 Z62 65),Z1022,(R u37 (R u7 Z1973 7) 37),Z3665⟩,⟨(R u71 Z365 71),Z1229,Z2427,(R Z3926 u48 48)⟩,⟨Z609,Z1529,(R Z2830 u56 56),Z4006⟩,⟨Z805,(R Z1658 u128 128),Z3337,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1086,(R u57 Z2074 57),Z3810⟩,⟨(R u26 Z452 26),Z1353,(R Z2565 u58 58),Z3948⟩,⟨Z697,Z1562,(R (R u120 Z2907 120) u128 128),(R Z4041 u106 106)⟩,⟨(R u26 Z878 26),(R (R Z1763 u106 106) u114 114),Z3437,(R Z4126 u124 124)⟩⟩,⟨⟨Z184,(R u71 Z1163 71),(R u44 Z2226 44),Z3861⟩,⟨Z503,Z1428,Z2651,Z3968⟩,⟨(R u71 Z736 71),Z1588,(R u126 (R u122 Z3201 122) 126),(R Z4059 u114 114)⟩,⟨Z926,Z1867,Z3531,(R Z4148 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z997,(R u37 Z1913 37),Z3619⟩,⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1215 120),(R u126 Z2371 126),Z3907⟩,⟨Z577,Z1500,Z2772,Z3991⟩,⟨Z791,(R Z1632 u28 28),Z3317,(R Z4086 u106 106)⟩⟩,⟨⟨(R u65 Z67 65),Z1032,(R u101 (R u71 Z1999 71) 101),Z3713⟩,⟨(R u71 Z370 71),(R u57 (R u26 Z1245 26) 57),(R (R Z2482 u108 108) u128 128),(R Z3933 u124 124)⟩,⟨Z631,(R u126 Z1536 126),(R u120 Z2837 120),(R Z4010 u48 48)⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),Z3353,(R Z4107 u48 48)⟩⟩,⟨⟨Z155,Z1124,(R u44 Z2132 44),Z3820⟩,⟨Z458,(R (R Z1365 u28 28) u59 59),(R Z2615 u59 59),(R Z3953 u48 48)⟩,⟨Z703,Z1566,(R u57 Z2923 57),Z4045⟩,⟨(R u26 Z882 26),Z1799,Z3469,(R Z4132 u106 106)⟩⟩,⟨⟨Z190,(R u71 Z1171 71),(R u44 Z2237 44),Z3868⟩,⟨Z515,(R (R Z1444 u90 90) u124 124),Z2662,Z3972⟩,⟨(R u71 Z745 71),Z1592,Z3211,Z4065⟩,⟨Z947,(R u37 Z1873 37),Z3564,(R (R Z4155 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1002,(R u101 Z1937 101),Z3635⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1221 120),(R Z2404 u48 48),Z3915⟩,⟨(R Z594 u108 108),(R u26 Z1505 26),(R u126 Z2788 126),(R Z3996 u124 124)⟩,⟨Z797,Z1637,Z3322,(R Z4090 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),Z1054,(R u120 Z2049 120),Z3775⟩,⟨(R u65 Z415 65),(R u57 Z1253 57),(R (R Z2487 u108 108) u128 128),Z3939⟩,⟨(R Z651 u69 69),(R u126 Z1546 126),Z2850,Z4016⟩,⟨(R u65 Z849 65),Z1726,Z3386,Z4113⟩⟩,⟨⟨Z160,Z1129,Z2214,Z3825⟩,⟨Z467,(R Z1388 u89 89),(R (R Z2641 u113 113) u123 123),Z3959⟩,⟨(R u7 Z713 7),Z1572,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4051⟩,⟨Z902,Z1818,Z3505,(R (R Z4137 u106 106) u124 124)⟩⟩,⟨⟨Z284,Z1182,(R u101 Z2304 101),Z3883⟩,⟨Z525,Z1468,(R u120 Z2680 120),(R Z3977 u124 124)⟩,⟨(R u71 Z751 71),Z1598,Z3225,Z4069⟩,⟨Z958,(R u37 Z1883 37),Z3570,(R Z4166 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,(R u101 Z1941 101),Z3651⟩,⟨(R u7 Z342 7),Z1225,Z2414,(R Z3922 u106 106)⟩,⟨(R Z598 u108 108),(R u26 Z1512 26),(R u126 Z2799 126),Z4002⟩,⟨Z801,(R Z1654 u128 128),Z3328,(R Z4097 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1070 u69 69),(R u120 Z2056 120),Z3784⟩,⟨Z440,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z2503 57),Z3944⟩,⟨Z675,Z1555,(R u120 Z2897 120),Z4037⟩,⟨Z868,Z1734,Z3424,Z4117⟩⟩,⟨⟨Z178,(R u7 Z1141 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3854⟩,⟨Z493,(R Z1392 u123 123),(R (R Z2646 u113 113) u123 123),Z3964⟩,⟨(R u7 Z723 7),Z1583,(R u57 Z3117 57),Z4055⟩,⟨Z919,Z1841,Z3512,Z4142⟩⟩,⟨⟨Z293,Z1194,Z2329,Z3897⟩,⟨Z538,Z1472,Z2700,Z3983⟩,⟨Z770,Z1606,(R Z3236 u59 59),(R Z4073 u114 114)⟩,⟨Z970,(R u101 Z1892 101),Z3577,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z994 u28 28),(R u37 Z1908 37),Z3614⟩,⟨(R u7 Z314 7),Z1210,(R u126 Z2365 126),Z3902⟩,⟨(R u44 Z555 44),(R (R Z1496 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3988⟩,⟨Z787,(R Z1629 u28 28),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4080⟩⟩,⟨⟨(R u65 Z63 65),Z1023,(R u37 (R u7 Z1974 7) 37),Z3668⟩,⟨(R u71 Z366 71),(R u57 (R u26 Z1239 26) 57),Z2430,(R Z3927 u114 114)⟩,⟨Z611,(R u126 Z1530 126),(R u120 Z2833 120),Z4007⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),Z3338,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1102,(R u44 Z2119 44),Z3813⟩,⟨Z453,Z1358,(R Z2566 u58 58),Z3949⟩,⟨Z699,Z1563,(R (R u120 Z2909 120) u128 128),Z4042⟩,⟨(R u26 Z879 26),Z1765,Z3445,(R Z4127 u124 124)⟩⟩,⟨⟨Z185,(R u71 Z1165 71),(R u44 Z2227 44),Z3863⟩,⟨Z505,Z1437,Z2655,Z3969⟩,⟨(R u71 Z739 71),Z1589,(R u126 (R u122 Z3203 122) 126),Z4060⟩,⟨Z940,(R Z1868 u108 108),Z3545,(R (R Z4150 u48 48) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z999,(R u101 Z1932 101),Z3620⟩,⟨(R u71 Z320 71),(R u120 Z1217 120),(R u126 Z2375 126),Z3908⟩,⟨Z578,(R u26 Z1501 26),(R (R Z2777 u56 56) u62 62),(R Z3992 u48 48)⟩,⟨Z794,Z1633,Z3318,Z4087⟩⟩,⟨⟨(R u65 Z68 65),(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z3754⟩,⟨Z386,(R u57 Z1248 57),(R (R Z2484 u108 108) u128 128),(R Z3934 u124 124)⟩,⟨Z635,Z1540,(R u120 Z2839 120),(R Z4011 u114 114)⟩,⟨Z833,(R u101 (R u65 Z1692 65) 101),Z3382,(R Z4108 u114 114)⟩⟩,⟨⟨Z156,Z1126,(R Z2142 u58 58),Z3821⟩,⟨(R u26 Z459 26),(R (R Z1366 u28 28) u59 59),(R Z2616 u59 59),(R Z3954 u114 114)⟩,⟨Z704,Z1568,(R u57 Z2925 57),(R Z4047 u124 124)⟩,⟨Z883,Z1813,Z3472,(R (R Z4133 u48 48) u106 106)⟩⟩,⟨⟨Z247,(R u71 Z1172 71),(R u44 Z2238 44),Z3875⟩,⟨Z519,(R (R Z1446 u90 90) u124 124),Z2663,(R Z3973 u48 48)⟩,⟨(R u71 Z746 71),Z1594,Z3213,Z4066⟩,⟨Z948,(R u37 Z1874 37),Z3566,(R Z4157 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1005,(R u101 Z1938 101),Z3642⟩,⟨Z334,Z1222,Z2409,Z3916⟩,⟨(R Z595 u108 108),(R u26 Z1506 26),(R u126 (R u120 Z2793 120) 126),Z3998⟩,⟨Z798,Z1643,Z3323,(R Z4091 u114 114)⟩⟩,⟨⟨Z87,Z1058,(R u120 Z2051 120),Z3776⟩,⟨(R u65 Z418 65),(R (R u26 Z1309 26) u28 28),(R u57 Z2490 57),Z3940⟩,⟨Z652,(R Z1547 u90 90),Z2858,Z4034⟩,⟨(R (R Z859 u89 89) u113 113),Z1728,Z3388,(R Z4114 u106 106)⟩⟩,⟨⟨Z161,(R u7 Z1135 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3830⟩,⟨Z477,(R (R Z1389 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),Z3960⟩,⟨(R u7 Z714 7),Z1580,(R u44 Z3069 44),Z4052⟩,⟨(R (R Z914 u90 90) u114 114),(R u44 Z1820 44),Z3506,(R Z4139 u106 106)⟩⟩,⟨⟨Z285,Z1184,(R u101 Z2311 101),Z3886⟩,⟨Z526,Z1469,Z2683,Z3979⟩,⟨Z758,Z1600,(R Z3232 u59 59),(R Z4070 u106 106)⟩,⟨Z961,(R u37 Z1885 37),Z3572,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1019,Z1957,Z3658⟩,⟨(R u71 Z362 71),(R u120 Z1226 120),Z2415,Z3923⟩,⟨Z602,Z1514,Z2806,Z4003⟩,⟨Z802,(R Z1655 u128 128),Z3333,(R Z4098 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1072 u69 69),(R u120 Z2057 120),Z3786⟩,⟨(R u26 Z446 26),(R (R u26 Z1313 26) u58 58),Z2551,Z3945⟩,⟨Z678,Z1556,(R u120 Z2901 120),Z4038⟩,⟨(R u26 Z873 26),Z1735,Z3425,(R Z4118 u48 48)⟩⟩,⟨⟨Z179,(R u7 Z1145 7),(R (R Z2221 u108 108) u123 123),Z3858⟩,⟨Z496,(R (R Z1393 u89 89) u123 123),Z2647,Z3965⟩,⟨(R u7 Z725 7),Z1584,(R u57 Z3118 57),(R Z4056 u106 106)⟩,⟨Z921,Z1854,Z3515,(R Z4144 u124 124)⟩⟩,⟨⟨(R Z295 u69 69),Z1196,Z2336,Z3898⟩,⟨Z540,Z1473,(R u37 Z2703 37),Z3984⟩,⟨Z772,Z1615,(R Z3237 u59 59),Z4074⟩,⟨Z971,(R u101 Z1899 101),Z3579,Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z995 u28 28),(R u37 Z1910 37),Z3615⟩,⟨(R u7 Z315 7),(R u120 Z1212 120),(R u126 Z2369 126),Z3905⟩,⟨(R Z567 u28 28),(R (R Z1498 u89 89) u125 125),Z2753,Z3989⟩,⟨Z788,Z1630,(R (R Z3262 u123 123) u128 128),Z4083⟩⟩,⟨⟨(R u65 Z65 65),Z1025,(R u101 (R u71 Z1988 71) 101),Z3670⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1242 26) 57),Z2434,(R Z3928 u114 114)⟩,⟨(R Z621 u5 5),Z1534,(R u120 Z2834 120),(R Z4008 u106 106)⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z3339,(R Z4105 u106 106)⟩⟩,⟨⟨Z141,Z1121,Z2126,Z3816⟩,⟨(R u26 Z456 26),(R (R Z1363 u28 28) u59 59),(R Z2567 u58 58),(R Z3951 u106 106)⟩,⟨Z700,Z1564,(R (R u120 Z2910 120) u128 128),(R Z4043 u48 48)⟩,⟨Z880,Z1787,Z3456,Z4130⟩⟩,⟨⟨Z186,(R u71 Z1167 71),(R u44 Z2231 44),Z3864⟩,⟨Z509,(R (R Z1442 u90 90) u124 124),Z2656,Z3970⟩,⟨(R u71 Z740 71),Z1590,(R u126 Z3204 126),(R Z4062 u124 124)⟩,⟨Z943,(R Z1869 u108 108),Z3548,(R Z4152 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1000,(R u101 Z1933 101),Z3632⟩,⟨(R u71 Z321 71),Z1219,Z2382,Z3909⟩,⟨Z580,Z1502,(R u126 (R u120 Z2781 120) 126),(R Z3993 u114 114)⟩,⟨Z795,Z1634,Z3319,Z4088⟩⟩,⟨⟨(R u65 Z69 65),Z1051,Z2011,Z3756⟩,⟨(R u1 Z389 1),(R u57 Z1250 57),(R Z2485 u128 128),Z3937⟩,⟨Z637,(R u126 Z1541 126),(R u120 Z2841 120),Z4012⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z3384,Z4109⟩⟩,⟨⟨Z157,Z1127,Z2170,Z3823⟩,⟨(R u26 Z460 26),Z1373,(R Z2618 u59 59),Z3955⟩,⟨(R u7 Z707 7),Z1569,(R u57 Z2926 57),Z4049⟩,⟨(R u26 Z884 26),Z1814,Z3477,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨Z261,(R u71 Z1174 71),(R u44 Z2239 44),Z3880⟩,⟨Z522,Z1447,Z2667,(R Z3974 u114 114)⟩,⟨(R u71 Z748 71),Z1595,Z3215,Z4067⟩,⟨Z950,(R u37 Z1879 37),Z3568,(R Z4159 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1008,(R u101 Z1939 101),Z3644⟩,⟨(R u7 Z339 7),(R u120 Z1223 120),Z2411,Z3919⟩,⟨(R Z596 u108 108),Z1508,(R u126 (R u120 Z2794 120) 126),Z4000⟩,⟨Z799,Z1644,Z3325,(R Z4092 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1064,(R u120 Z2054 120),Z3780⟩,⟨(R u65 Z424 65),(R (R (R u26 Z1310 26) u28 28) u58 58),(R u57 Z2493 57),Z3941⟩,⟨Z661,Z1553,(R u120 Z2888 120),Z4035⟩,⟨Z864,Z1729,Z3390,(R Z4115 u106 106)⟩⟩,⟨⟨Z162,(R u7 Z1137 7),(R (R Z2218 u105 105) u108 108),Z3833⟩,⟨(R (R Z490 u90 90) u106 106),(R (R Z1390 u89 89) u123 123),(R Z2643 u113 113),Z3961⟩,⟨(R u7 Z716 7),Z1581,(R (R (R Z3074 u28 28) u58 58) u59 59),Z4053⟩,⟨(R (R Z915 u90 90) u114 114),(R u44 Z1827 44),Z3508,(R Z4140 u48 48)⟩⟩,⟨⟨Z287,Z1187,(R u101 Z2317 101),Z3895⟩,⟨Z529,Z1470,(R u120 Z2692 120),Z3980⟩,⟨Z761,Z1604,(R Z3233 u59 59),Z4071⟩,⟨Z964,(R u37 (R Z1888 u5 5) 37),Z3574,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1020,(R u37 (R u7 Z1962 7) 37),Z3661⟩,⟨(R u71 Z363 71),(R u120 Z1227 120),Z2418,Z3924⟩,⟨Z605,(R u26 Z1517 26),Z2824,Z4004⟩,⟨Z803,(R Z1656 u128 128),Z3334,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1075 u69 69),(R u57 Z2067 57),Z3789⟩,⟨(R u26 Z450 26),(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2562 u58 58),Z3946⟩,⟨Z681,Z1557,(R u120 Z2904 120),Z4039⟩,⟨(R u26 Z875 26),Z1751,Z3427,(R Z4120 u114 114)⟩⟩,⟨⟨Z181,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3859⟩,⟨Z497,Z1425,Z2649,Z3966⟩,⟨Z728,Z1585,(R u57 Z3123 57),Z4057⟩,⟨Z922,(R Z1865 u108 108),Z3519,Z4146⟩⟩,⟨⟨(R Z296 u69 69),Z1199,Z2347,Z3899⟩,⟨Z541,Z1475,(R u37 Z2716 37),Z3985⟩,⟨Z775,Z1621,Z3257,(R Z4076 u124 124)⟩,⟨Z976,(R u101 Z1901 101),Z3589,Z976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z996 u28 28),(R u37 Z1911 37),Z3616⟩,⟨(R u7 Z316 7),Z1213,Z2370,Z3906⟩,⟨Z574,(R (R Z1499 u89 89) u125 125),Z2760,(R Z3990 u106 106)⟩,⟨Z790,(R Z1631 u28 28),Z3271,(R Z4085 u106 106)⟩⟩,⟨⟨(R u65 Z66 65),Z1028,(R u101 (R u71 Z1997 71) 101),Z3691⟩,⟨(R u71 Z369 71),(R u57 (R u26 Z1244 26) 57),Z2476,Z3930⟩,⟨Z628,(R u126 Z1535 126),(R u120 Z2836 120),Z4009⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),Z3352,Z4106⟩⟩,⟨⟨Z153,Z1123,(R u44 Z2128 44),Z3818⟩,⟨(R u26 Z457 26),(R (R Z1364 u28 28) u59 59),Z2594,Z3952⟩,⟨Z701,Z1565,(R (R u120 Z2911 120) u128 128),(R Z4044 u114 114)⟩,⟨(R u26 Z881 26),Z1791,Z3463,Z4131⟩⟩,⟨⟨Z187,(R u71 Z1169 71),(R u44 Z2233 44),Z3866⟩,⟨Z512,(R (R Z1443 u90 90) u124 124),Z2661,(R Z3971 u106 106)⟩,⟨(R u71 Z742 71),Z1591,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z4064⟩,⟨Z945,(R Z1870 u108 108),Z3563,(R Z4153 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1001,(R u101 Z1936 101),Z3633⟩,⟨(R u71 Z330 71),Z1220,Z2395,Z3910⟩,⟨Z593,Z1503,(R u120 Z2783 120),Z3994⟩,⟨Z796,Z1635,Z3321,(R Z4089 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z1053,(R (R Z2032 u48 48) u56 56),Z3763⟩,⟨(R u1 Z398 1),(R u57 Z1251 57),(R (R Z2486 u108 108) u128 128),Z3938⟩,⟨(R Z647 u69 69),(R u126 Z1542 126),Z2847,(R Z4014 u124 124)⟩,⟨(R u65 Z843 65),Z1712,Z3385,(R Z4111 u124 124)⟩⟩,⟨⟨Z158,Z1128,Z2188,Z3824⟩,⟨Z462,Z1384,(R Z2619 u59 59),(R Z3957 u124 124)⟩,⟨(R u7 Z710 7),Z1571,(R u57 Z2927 57),Z4050⟩,⟨Z891,Z1817,Z3501,(R Z4135 u106 106)⟩⟩,⟨⟨Z264,(R u71 Z1175 71),(R u44 Z2243 44),Z3881⟩,⟨Z523,Z1456,(R u120 Z2679 120),Z3975⟩,⟨(R u71 Z749 71),Z1597,Z3220,Z4068⟩,⟨Z952,(R u37 Z1880 37),Z3569,Z4161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1017,(R u101 Z1940 101),Z3645⟩,⟨(R u7 Z340 7),(R u120 Z1224 120),Z2412,(R Z3921 u106 106)⟩,⟨(R Z597 u108 108),(R u26 Z1511 26),(R u120 Z2795 120),Z4001⟩,⟨Z800,Z1646,Z3327,Z4094⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1067,Z2055,Z3783⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R u26 Z1311 26) u28 28) u58 58),(R u57 Z2497 57),Z3943⟩,⟨Z673,Z1554,(R u120 Z2889 120),Z4036⟩,⟨(R u26 Z866 26),Z1732,Z3412,Z4116⟩⟩,⟨⟨Z163,(R u7 Z1139 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3841⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z1391 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3963⟩,⟨(R u7 Z722 7),Z1582,(R u57 Z3116 57),Z4054⟩,⟨Z917,(R u44 Z1833 44),Z3509,(R Z4141 u114 114)⟩⟩,⟨⟨Z290,Z1193,(R (R Z2325 u105 105) u125 125),Z3896⟩,⟨Z535,Z1471,(R (R Z2697 u114 114) u124 124),Z3982⟩,⟨Z764,Z1605,(R Z3234 u59 59),(R Z4072 u48 48)⟩,⟨Z966,(R u101 Z1891 101),Z3575,Z966⟩⟩⟩,⟨⟨⟨Z61,Z1021,(R u37 (R u7 Z1971 7) 37),Z3663⟩,⟨(R u71 Z364 71),(R u120 Z1228 120),Z2420,(R Z3925 u48 48)⟩,⟨Z606,(R Z1524 u62 62),(R Z2829 u56 56),Z4005⟩,⟨Z804,(R Z1657 u128 128),Z3335,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1076,(R u57 Z2070 57),Z3792⟩,⟨Z451,Z1341,(R Z2563 u58 58),Z3947⟩,⟨Z685,Z1560,(R (R u120 Z2906 120) u128 128),Z4040⟩,⟨Z877,(R (R Z1762 u106 106) u114 114),Z3430,(R Z4121 u114 114)⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R u44 Z2225 44),Z3860⟩,⟨Z500,Z1426,Z2650,Z3967⟩,⟨(R u71 Z733 71),Z1586,(R u57 Z3124 57),(R Z4058 u48 48)⟩,⟨Z924,(R Z1866 u108 108),Z3524,(R (R Z4147 u48 48) u114 114)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1205 u56 56),(R u126 Z2358 126),Z3900⟩,⟨Z546,Z1487,(R u101 Z2729 101),Z3986⟩,⟨(R Z780 u48 48),(R Z1627 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4078⟩,⟨(R Z991 u28 28),(R u101 (R Z1904 u69 69) 101),Z3601,(R Z991 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862813 ok1862813)
