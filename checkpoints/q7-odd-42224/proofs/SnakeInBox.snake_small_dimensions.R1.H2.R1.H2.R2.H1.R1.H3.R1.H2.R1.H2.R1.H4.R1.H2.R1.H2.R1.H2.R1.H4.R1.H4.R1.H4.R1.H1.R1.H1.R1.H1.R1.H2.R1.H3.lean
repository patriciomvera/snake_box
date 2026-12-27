import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2471701 : Store4 := (node (node (node (node (node (lf 1204357) (lf 68725718605853) (lf 138550008840236) (lf 1204357)) (node (lf 12953329809) (lf 132506789388457) (lf 12953329809) (lf 12953329809)) (node (lf 16040583343) (lf 2056439) (lf 16040583343) (lf 16040583343)) (node (lf 12953493661) (lf 3547567) (lf 12953493661) (lf 12953493661))) (node (node (lf 1433759) (lf 1826975) (lf 1433759) (lf 1433759)) (node (lf 125905424130211) (lf 68726792429613) (lf 125905424130211) (lf 125905424130211)) (node (lf 8855234388183685070992) (lf 17114783975) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 106115691405495) (lf 3260747) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1220741) (lf 15504007331) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 1957999) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170917) (lf 17114816747) (lf 12148170917) (lf 12148170917)) (node (lf 15369543813) (lf 3408249) (lf 15369543813) (lf 15369543813))) (node (node (lf 837756402579759250) (lf 9076870068535266394278) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8560118009301034123400) (lf 132507191877809) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953526455) (lf 140204310257855) (lf 12953526455) (lf 12953526455)) (node (lf 16174948557) (lf 1409068) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 11074084997) (lf 16980353243) (lf 131953475846196) (lf 11074084997)) (node (lf 11208532131) (lf 16846266603) (lf 11208532131) (lf 11208532131)) (node (lf 106114751783085) (lf 1126035163149254834) (lf 106114751783085) (lf 106114751783085)) (node (lf 12148121757) (lf 3522857) (lf 12148121757) (lf 12148121757))) (node (node (lf 14026940553) (lf 14967087265) (lf 14026940553) (lf 14026940553)) (node (lf 99517413531813) (lf 132507057873069) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282405043) (lf 16577781943) (lf 12282405043) (lf 12282405043)) (node (lf 106115691372719) (lf 3318163) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 12282224791) (lf 13134568226422340206660) (lf 12282224791) (lf 12282224791)) (node (lf 1035923583082487970) (lf 140203907735787) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1396180759832092722) (lf 16846119099) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1794253) (lf 3539321) (lf 1794253) (lf 1794253))) (node (node (lf 1286173) (lf 860263) (lf 1286173) (lf 1286173)) (node (lf 129205167022243) (lf 9445818464106941382832) (lf 129205167022243) (lf 129205167022243)) (node (lf 12953526441) (lf 9445881521099197104318) (lf 12953526441) (lf 12953526441)) (node (lf 16376365204) (lf 1572928) (lf 16376365204) (lf 16376365204)))) (node (node (node (lf 13221666949) (lf 1810589) (lf 131953610063926) (lf 13221666949)) (node (lf 15235080355) (lf 1941613) (lf 15235080355) (lf 15235080355)) (node (lf 132504104607919) (lf 16443547829) (lf 132504104607919) (lf 132504104607919)) (node (lf 864793395117523100) (lf 3473717) (lf 864793395117523100) (lf 864793395117523100))) (node (node (lf 10403111059) (lf 140752388325536) (lf 10403111059) (lf 10403111059)) (node (lf 125905424130181) (lf 132507057823949) (lf 125905424130181) (lf 125905424130181)) (node (lf 12550856883) (lf 8389615723) (lf 12550856883) (lf 12550856883)) (node (lf 140200686117023) (lf 3539301) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 12282224791) (lf 13134568226422339960868) (lf 12282224791) (lf 12282224791)) (node (lf 1333122667527872548) (lf 140203773485287) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 100617327796375) (lf 208915598884956) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432133) (lf 3416479) (lf 14027432133) (lf 14027432133))) (node (node (lf 8117288054694580748428) (lf 860261) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218149) (lf 974899) (lf 15906218149) (lf 15906218149)) (node (lf 12953542829) (lf 141304358904001) (lf 12953542829) (lf 12953542829)) (node (lf 16510599318) (lf 2064508) (lf 16510599318) (lf 16510599318)))) (node (node (node (lf 11342585993) (lf 23488880730) (lf 131954281152576) (lf 11342585993)) (node (lf 55528357437477) (lf 62129722662957) (lf 55528357437477) (lf 55528357437477)) (node (lf 132503030833297) (lf 974903) (lf 132503030833297) (lf 132503030833297)) (node (lf 35738356244535) (lf 3375425) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1220755) (lf 15504023779) (lf 1220755) (lf 1220755)) (node (lf 6641602578041397330052) (lf 139104127590573) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1482805) (lf 17114833147) (lf 1482805) (lf 1482805)) (node (lf 175926222913568) (lf 3375473) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 101165808402580) (lf 9003074083391570215076) (lf 101165808402580) (lf 101165808402580)) (node (lf 92919941079177) (lf 1974385) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076626847213796245654) (lf 2089087) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906480325) (lf 3359103) (lf 15906480325) (lf 15906480325))) (node (node (lf 12953329823) (lf 860201) (lf 12953329823) (lf 12953329823)) (node (lf 11745452199) (lf 2023669) (lf 11745452199) (lf 11745452199)) (node (lf 12550774941) (lf 17248952513) (lf 12550774941) (lf 12550774941)) (node (lf 16846151899) (lf 102265856147496) (lf 16846151899) (lf 16846151899))))) (node (node (node (node (lf 1335429) (lf 68725718491165) (lf 100067638165556) (lf 1335429)) (node (lf 1319057) (lf 131957033582760) (lf 1319057) (lf 1319057)) (node (lf 35737416605737) (lf 2023651) (lf 35737416605737) (lf 35737416605737)) (node (lf 16980123829) (lf 3383707) (lf 16980123829) (lf 16980123829))) (node (node (lf 11678236816) (lf 17114587295) (lf 11678236816) (lf 11678236816)) (node (lf 99517413499043) (lf 110016382146554406048989228) (lf 99517413499043) (lf 99517413499043)) (node (lf 3691421747) (lf 2089207) (lf 3691421747) (lf 3691421747)) (node (lf 106115691405487) (lf 3293515) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1482901) (lf 15772442787) (lf 1482901) (lf 1482901)) (node (lf 127005875298467) (lf 69826572574823) (lf 127005875298467) (lf 127005875298467)) (node (lf 9002839869819446395028) (lf 17114816731) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 125358017388676) (lf 3424633) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 981871590655615122) (lf 7047274597) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8560118009301034107016) (lf 9445818464107210014896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12416639145) (lf 9445881521099734106334) (lf 12416639145) (lf 12416639145)) (node (lf 16174948497) (lf 1474612) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 13221568645) (lf 16980353243) (lf 138550545711156) (lf 13221568645)) (node (lf 12013838499) (lf 16846282987) (lf 12013838499) (lf 12013838499)) (node (lf 132503030849709) (lf 16980549861) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980025517) (lf 3375413) (lf 16980025517) (lf 16980025517))) (node (node (lf 11879587985) (lf 17248788689) (lf 11879587985) (lf 11879587985)) (node (lf 125905692598437) (lf 139104127639781) (lf 125905692598437) (lf 125905692598437)) (node (lf 12550840499) (lf 2023607) (lf 12550840499) (lf 12550840499)) (node (lf 106115691372703) (lf 3391845) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1302679) (lf 13134568226422340206628) (lf 1302679) (lf 1302679)) (node (lf 1035927981531660455) (lf 132507192090799) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 170432221601842) (lf 2072701) (lf 170432221601842) (lf 170432221601842)) (node (lf 1925325) (lf 3219847) (lf 1925325) (lf 1925325))) (node (node (lf 18143888236565) (lf 7047274537) (lf 18143888236565) (lf 18143888236565)) (node (lf 1053937981860438178) (lf 9445818463007429755056) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 11585104751532957909018) (lf 9445881518900173848766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16376168596) (lf 1867876) (lf 16376168596) (lf 16376168596)))) (node (node (node (lf 13221798021) (lf 16980353229) (lf 138550679928886) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 68727060930667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132503030833321) (lf 2007221) (lf 132503030833321) (lf 132503030833321)) (node (lf 1135012671697289372) (lf 3522869) (lf 1135012671697289372) (lf 1135012671697289372))) (node (node (lf 801725406134829203) (lf 140752388227232) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 125906229502117) (lf 132507057823917) (lf 125906229502117) (lf 125906229502117)) (node (lf 12282388643) (lf 8389615707) (lf 12282388643) (lf 12282388643)) (node (lf 140200551866551) (lf 3359079) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10805764245) (lf 9003074085041039229124) (lf 10805764245) (lf 10805764245)) (node (lf 162734700568612) (lf 140203773485231) (lf 162734700568612) (lf 162734700568612)) (node (lf 7010591510958326464662) (lf 1711436586065690716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832771277) (lf 3441021) (lf 14832771277) (lf 14832771277))) (node (node (lf 12819112095) (lf 7047258153) (lf 12819112095) (lf 12819112095)) (node (lf 8707655931444491223180) (lf 1007715) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16980123835) (lf 17249067201) (lf 16980123835) (lf 16980123835)) (node (lf 16510402710) (lf 2080894) (lf 16510402710) (lf 16510402710)))) (node (node (node (lf 92368641532036) (lf 1827035) (lf 138551351017536) (lf 92368641532036)) (node (lf 55528894308389) (lf 68727060930637) (lf 55528894308389) (lf 55528894308389)) (node (lf 106114751733905) (lf 8523800679) (lf 106114751733905) (lf 106114751733905)) (node (lf 69823350956091) (lf 3522881) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 12147925139) (lf 15772459235) (lf 12147925139) (lf 12147925139)) (node (lf 96218610196643) (lf 139104127393965) (lf 96218610196643) (lf 96218610196643)) (node (lf 169328347856932) (lf 16980599019) (lf 169328347856932) (lf 169328347856932)) (node (lf 9445602264933327044768) (lf 3457393) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 101165137297544) (lf 1892455) (lf 101165137297544) (lf 101165137297544)) (node (lf 6789194545579406164104) (lf 62129856946225) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9076653869361651826838) (lf 14093884496544902529118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13758931085) (lf 3383707) (lf 13758931085) (lf 13758931085))) (node (node (lf 1319071) (lf 132506789404901) (lf 1319071) (lf 1319071)) (node (lf 12819226795) (lf 2056437) (lf 12819226795) (lf 12819226795)) (node (lf 16980074669) (lf 3285391) (lf 16980074669) (lf 16980074669)) (node (lf 14967070875) (lf 126455112319016) (lf 14967070875) (lf 14967070875))))) (node (node (node (node (lf 10872832132) (lf 1567303803656044572) (lf 102266661453876) (lf 10872832132)) (node (lf 1581217) (lf 7449976939) (lf 1581217) (lf 1581217)) (node (lf 62125695672361) (lf 2023603) (lf 62125695672361) (lf 62125695672361)) (node (lf 12953428125) (lf 3408169) (lf 12953428125) (lf 12953428125))) (node (node (lf 10805715081) (lf 14967087313) (lf 10805715081) (lf 10805715081)) (node (lf 125905692565667) (lf 132507057873125) (lf 125905692565667) (lf 125905692565667)) (node (lf 3959857203) (lf 17114783927) (lf 3959857203) (lf 3959857203)) (node (lf 106115691405471) (lf 3277149) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 12282159251) (lf 1876069) (lf 12282159251) (lf 12282159251)) (node (lf 127005875364007) (lf 1648379043718709350) (lf 127005875364007) (lf 127005875364007)) (node (lf 1499191) (lf 17114816699) (lf 1499191) (lf 1499191)) (node (lf 1884359) (lf 3449251) (lf 1884359) (lf 1884359))) (node (node (lf 981886983952629915) (lf 7584161895) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 129205167038635) (lf 8892402629997261095088) (lf 129205167038635) (lf 129205167038635)) (node (lf 12953526453) (lf 9445881521099734106302) (lf 12953526453) (lf 12953526453)) (node (lf 16376365252) (lf 1490998) (lf 16376365252) (lf 16376365252)))) (node (node (node (lf 13221601413) (lf 1810637) (lf 102266795671606) (lf 13221601413)) (node (lf 11476983971) (lf 16040943787) (lf 11476983971) (lf 11476983971)) (node (lf 106114751783081) (lf 2072821) (lf 106114751783081) (lf 106114751783081)) (node (lf 16980025501) (lf 3391797) (lf 16980025501) (lf 16980025501))) (node (node (lf 14027071633) (lf 17248788641) (lf 14027071633) (lf 14027071633)) (node (lf 99517145063557) (lf 139104127639725) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148170915) (lf 25233899624) (lf 12148170915) (lf 12148170915)) (node (lf 140200686117047) (lf 3424613) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1499287) (lf 13134550210374361710628) (lf 1499287) (lf 1499287)) (node (lf 1035927981531652258) (lf 140203907735783) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 170432221659191) (lf 1711436586065690716) (lf 170432221659191) (lf 170432221659191)) (node (lf 15705260236) (lf 3375485) (lf 15705260236) (lf 15705260236))) (node (node (lf 51129505521685) (lf 7584161893) (lf 51129505521685) (lf 51129505521685)) (node (lf 1417261) (lf 1007735) (lf 1417261) (lf 1417261)) (node (lf 9224227823600260169882) (lf 17249067261) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16510599366) (lf 1884262) (lf 16510599366) (lf 16510599366)))) (node (node (node (lf 9731907717) (lf 16980353181) (lf 105565599039546) (lf 9731907717)) (node (lf 1351717) (lf 68726792478821) (lf 1351717) (lf 1351717)) (node (lf 106114751766673) (lf 1040503) (lf 106114751766673) (lf 106114751766673)) (node (lf 1135009372759752860) (lf 3359031) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 1220629) (lf 140752254009504) (lf 1220629) (lf 1220629)) (node (lf 125905692565637) (lf 139104396091597) (lf 125905692565637) (lf 125905692565637)) (node (lf 12282388627) (lf 8389615675) (lf 12282388627) (lf 12282388627)) (node (lf 175926223028272) (lf 3309933) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 10805764233) (lf 9003074085041039229092) (lf 10805764233) (lf 10805764233)) (node (lf 162734700625961) (lf 1080995317913796782) (lf 162734700625961) (lf 162734700625961)) (node (lf 9076653869361651925158) (lf 208915598770268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906513101) (lf 3473789) (lf 15906513101) (lf 15906513101))) (node (node (lf 10671579287) (lf 925801) (lf 10671579287) (lf 10671579287)) (node (lf 11879702695) (lf 1007667) (lf 11879702695) (lf 11879702695)) (node (lf 12550840493) (lf 17249050865) (lf 12550840493) (lf 12550840493)) (node (lf 6376104027) (lf 98967321215016) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 918828892453707908) (lf 17114587355) (lf 131956697071716) (lf 918828892453707908)) (node (lf 55528894341157) (lf 68727060930605) (lf 55528894341157) (lf 55528894341157)) (node (lf 132504104607913) (lf 8523800631) (lf 132504104607913) (lf 132504104607913)) (node (lf 69823350956087) (lf 3547567) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 1286293) (lf 15369789603) (lf 1286293) (lf 1286293)) (node (lf 100616656707747) (lf 9298240007368016167084) (lf 100616656707747) (lf 100616656707747)) (node (lf 169328347856916) (lf 16980599003) (lf 169328347856916) (lf 169328347856916)) (node (lf 1613893) (lf 3482023) (lf 1613893) (lf 1613893))) (node (node (lf 101165808402568) (lf 13208400242012188368994) (lf 101165808402568) (lf 101165808402568)) (node (lf 8560118009301034123428) (lf 13577312605488510992464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12416639157) (lf 14093884496544902529086) (lf 12416639157) (lf 12416639157)) (node (lf 15906611405) (lf 1277980) (lf 15906611405) (lf 15906611405))) (node (node (lf 1319069) (lf 128108608659625) (lf 1319069) (lf 1319069)) (node (lf 12819226791) (lf 2007267) (lf 12819226791) (lf 12819226791)) (node (lf 16980074653) (lf 3449251) (lf 16980074653) (lf 16980074653)) (node (lf 1126021967399051418) (lf 138549740404776) (lf 1126021967399051418) (lf 1126021967399051418))))) (node (node (node (node (lf 10000343173) (lf 1810651) (lf 105565196386356) (lf 10000343173)) (node (lf 12953329809) (lf 16040960235) (lf 12953329809) (lf 12953329809)) (node (lf 62126769446953) (lf 2056371) (lf 62126769446953) (lf 62126769446953)) (node (lf 16980123821) (lf 3457321) (lf 16980123821) (lf 16980123821))) (node (node (lf 11879456905) (lf 17248805085) (lf 11879456905) (lf 11879456905)) (node (lf 125906229436579) (lf 139104396091627) (lf 125906229436579) (lf 125906229436579)) (node (lf 3959873587) (lf 2023655) (lf 3959873587) (lf 3959873587)) (node (lf 140200686117051) (lf 3211615) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1237139) (lf 59930430971941) (lf 1237139) (lf 1237139)) (node (lf 819750800968704162) (lf 132507192090855) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 170428463505458) (lf 16846250171) (lf 170428463505458) (lf 170428463505458)) (node (lf 181426532859980) (lf 3473785) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 981886983952621714) (lf 62129454243881) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 102816082649251) (lf 9445818464107209818288) (lf 102816082649251) (lf 102816082649251)) (node (lf 12416622761) (lf 9445881521099733975230) (lf 12416622761) (lf 12416622761)) (node (lf 14765555860) (lf 1523770) (lf 14765555860) (lf 14765555860)))) (node (node (node (lf 11074183301) (lf 2072797) (lf 105565330604086) (lf 11074183301)) (node (lf 12013854883) (lf 9224444023324234498218) (lf 12013854883) (lf 12013854883)) (node (lf 132503030849705) (lf 2007269) (lf 132503030849705) (lf 132503030849705)) (node (lf 16979959965) (lf 3424565) (lf 16979959965) (lf 16979959965))) (node (node (lf 7674638256168252833928) (lf 140752388325584) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125906229469349) (lf 139104396091621) (lf 125906229469349) (lf 125906229469349)) (node (lf 12148170899) (lf 8523849851) (lf 12148170899) (lf 12148170899)) (node (lf 140200686117039) (lf 3457381) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 12282159251) (lf 13134568224772871192612) (lf 12282159251) (lf 12282159251)) (node (lf 1384489) (lf 132507192058031) (lf 1384489) (lf 1384489)) (node (lf 105015642841255) (lf 208915598884972) (lf 105015642841255) (lf 105015642841255)) (node (lf 7315628109) (lf 3391869) (lf 7315628109) (lf 7315628109))) (node (node (lf 14832345237) (lf 62129454227497) (lf 14832345237) (lf 14832345237)) (node (lf 59926672416805) (lf 974947) (lf 59926672416805) (lf 59926672416805)) (node (lf 12953542837) (lf 17249067249) (lf 12953542837) (lf 12953542837)) (node (lf 14899789974) (lf 1966192) (lf 14899789974) (lf 14899789974)))) (node (node (node (lf 11342520453) (lf 1826911) (lf 138550948364346) (lf 11342520453)) (node (lf 29140078370853) (lf 68727060930661) (lf 29140078370853) (lf 29140078370853)) (node (lf 132504104607917) (lf 974951) (lf 132504104607917) (lf 132504104607917)) (node (lf 1564735) (lf 3359035) (lf 1564735) (lf 1564735))) (node (node (lf 12147925139) (lf 6913040483) (lf 12147925139) (lf 12147925139)) (node (lf 125906229436549) (lf 139104127590605) (lf 125906229436549) (lf 125906229436549)) (node (lf 12550824099) (lf 8523833403) (lf 12550824099) (lf 12550824099)) (node (lf 175926223028256) (lf 3211631) (lf 175926223028256) (lf 175926223028256))) (node (node (lf 828750302433935496) (lf 9003056068993060733092) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1333122667527872548) (lf 1144045712696983726) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 9076653869361651925142) (lf 9445872513900345131228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738501) (lf 3539325) (lf 14832738501) (lf 14832738501))) (node (node (lf 14966579355) (lf 7584161833) (lf 14966579355) (lf 14966579355)) (node (lf 12819243183) (lf 811059) (lf 12819243183) (lf 12819243183)) (node (lf 16980074677) (lf 17249050817) (lf 16980074677) (lf 16980074677)) (node (lf 14967087323) (lf 100066832859176) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 1302673) (lf 2089183) (lf 138554572243056) (lf 1302673)) (node (lf 99517145063587) (lf 68726792429645) (lf 99517145063587) (lf 99517145063587)) (node (lf 132504104607889) (lf 7986798647) (lf 132504104607889) (lf 132504104607889)) (node (lf 69823216705591) (lf 3195211) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 12147925125) (lf 15772475619) (lf 12147925125) (lf 12147925125)) (node (lf 100617059377319) (lf 9298240007367613317292) (lf 100617059377319) (lf 100617059377319)) (node (lf 169328347742228) (lf 16980598971) (lf 169328347742228) (lf 169328347742228)) (node (lf 15369609413) (lf 3375481) (lf 15369609413) (lf 15369609413))) (node (node (lf 101165808386184) (lf 1612353544764842082) (lf 101165808386184) (lf 101165808386184)) (node (lf 8560118005452542083208) (lf 13577312605488510992432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115288719529) (lf 14093884496544902398014) (lf 106115288719529) (lf 106115288719529)) (node (lf 1712209) (lf 1376296) (lf 1712209) (lf 1712209))) (node (node (lf 12953329821) (lf 132506789404841) (lf 12953329821) (lf 12953329821)) (node (lf 16040452263) (lf 2007219) (lf 16040452263) (lf 16040452263)) (node (lf 12953493677) (lf 3482023) (lf 12953493677) (lf 12953493677)) (node (lf 1810525) (lf 102266124582956) (lf 1810525) (lf 1810525))))))
set_option maxRecDepth 524288 in
private def p2471701 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf1e1e38488874301341d0448986320f9221ec04d09110f1e1e3821f009a10f223bc30f038211da12cc48d069d02d60e080b504b1002e00581d6892f09fc24b4463861602ac231449180b2017c02584908937085424d43a9875206fa00ac01500bd12de00b800700b600ac00780da896b0a14162441d84ea09c420e4257837e095a0f2c1bf03c90e461c8813a878f0c541f942ed87a60bb41e344b3837a07fc0f344b1879e04f2218c4310275076600581c2802307940f481d9002107e60fc830886fb0df409d41b7833606da0ccc199036912be13683a4886b0c5c213429b8536080c1aa442f83fe0fea214c12902ba050a1bfc32b06fd0bc604d80d2829b010c1db4149824e052421a832c828f0534178814687230e44214842f07a61212252c4a508e512b6204810707e9114e13b82b70786092c17783c486370a9412a430182c2055a15fc24306010af615e81cb057d099e18d826680770c4c01d43b7861e114a1d2c31906590c0e11c83a4860304dc1db415b8656056a07dc301060603ec080828e89570e2406844a9807e02b40a14493804a006a22cc30305f209521d7c1a90926008a124c1eb03d206f40ff8249075e0d520ebc1eb03d2075c0e140e3853a11ba058c0b101c500ee01d81e88743116400241598266030c0ac433180360172003c059000e01720adc1350741054e0ad8152852b0cc414a834e866712341cd420184020cca062c3290189129e07c83be894b10942374387870e035a226c44d0275128e0b1804900b9120e17782f704e6026c241832c86f709ec1bd44a1858e08fc130449f862e09ac196449d870e034a24bc11305c504f609e849706a1126e01e81e686670ccc1a8449985e6092224bc03503fe07a2149c29306620d3a24ac043091d11a604b80d688cb010c0f44459808207ac005805a8873048c21c44538286114c24740f98766097a075c40d066a104a046c0f9011a03aa21fc13108d10f6e232813c802300440e1439d873a075c17d40c582c206a40aa8157018a11ea03ac32b00e90ede074809285fb0bf40f543b5876a0a8421783d5069d0ed615083da86f708e41db42a3865209040618260833f067c1ae41c78546071c1da420586f608120a5c14b07c90abe18582af06ad06360c683dc82d704940b543bd83360ef221dc2b907c108f611e800487b30b0c18d835a84cf099c16183d887b702641254393866e066c0da839306360b0c1ae43bd820606d2090c01f02410bee17d81e887770bf40f443a9861e08ec1844033807200ca12cc30f04b10e7617d81ea83fb0cf40fe41c78752071a1c4c39d07110e8e1de83ba838f0e8c0e343ad862e0eb21e5c12702910ede188843a874f03e421f4397802e069210cc219038e11641d3438382460e0a07bc3db072d00ae01580f6873f0bdc12541198232042c01142c5838e0b141cf83cb076d124e195805102ad07be02681ee812309dc239408f8122023c184435f86320d7a1fdc32f06a10d7e1af83be871f02fc0aa437d865e0e3a0d4c1ab0352008a1a9c35306fa04ea1b5c27904d20fea086c11b021900be00c802e86d30dac18083688923006401143c584ee0cb21cac123012e122c1c583db072a0c640a5438f871e0f141a8435f87b60e540a54305865e0d7a15ac30105f20ad41ab415f82be0c120fec20b03f9116e0ac815701fa116a247c31303d50d4e17a82f706a612361d7824a8917048c09d445d822a042401143af88ba0eba1e3c297069d0ce619c83f280ef01dc0334387878e0e1a019c04700650e9613d82548743013c0ac4075809a07ca018c03100e90dfe026815680ab015406d437b874a071c1bd83a080eb01d4033437d871e0e441be837f07a60ebc1a982f30495111603d84448913016402e80070349121e0268158890b092c179834e8907108409d4481816a0294002447f83ca0cec19e81bf837e073223ec30f0162070412b447b8092008a23cc19d036911de02081ea8223047c088802288eb0a9c15a81cc88e70c541964471824a04ea237c32f069d0f161e283d282930c740cf8148889b0bd41a841a5826611320d1c1a3034911b619d833d039911ae070808901c511a60d0815688cf02fc011446588420cb2231c2b904a91186054811301c507660ec81d706ad0f1e1bf83c687370cbc150834e83730e6c0dc445f866a0d4222ec3bd07a90f4605e813302b106960d28022860b02fc1e881a902b70c140ad40f781ee116e039802287a306a40a9410d821a008a1d5c3d1075510f619181f087370e6c21e832c875b099419642b7878a0eb2155c2ab056d11661e5839e87b30b7c1ad8455077100ee01d800487270e4c1ec4457889e050a22ac3db07b10f0e1e283c288a707040978451825a0012227c0a7016e0012226c13500090ade15b81cc87270f6c1cc438187020e4a225c291069d112601c81e8888f07a40f2803900220012222c08300450c7e09381990291097618f825d05ee052a221c0790102008a220c09d027510fe04680cc887b0e041e4443b856602cc12a4439813604ea21bc12502790f3e1e883ce886b10cc1df43b387b60eca219c3db072910c61258391085f0ef41d7442d824604f2215c3810735108e104821303990e0e1c1842288530df41c74427869e0cb4212c3cf07a20f02211c395029110861e0838d87a20e3204fc09f0009) (ReplayFast.packedGroup 6 0x354077834e836f10c4196417582ea0f820d6c0af076d062e161816a830f00d425a412784d60c64196812706bd05fe0bf83e082e3111418e414b8246052a0adc2910572056c16f416b84d60c6412e832c82b704141f0415783160f820a9c1350611054610d8230816702cc1f0414f83ea081208dc2b307c1045e140845880170214005410d864e1282052c0a507c102ae05583e0819b11ac06640f985560d5a07bc11707c103a60b883e081cf061c1f0407788da0d5a02dc0590926016a035c03d061a0854035807d05b601dc074849a81a70e2407340c186920a5c13683c1084e0eac24c40bd8086079a033c00100cd027e05e809e817f0e1c1e240bd85fe07a2044c27901a501ce179830b08d10046105833d002101ae03e8211046101761bc84430375015e11f828e804b0574094802480430124010815d02520c4c02e80570086050a02ec04300e601240ae805880af054c0ab80890651001e0b18007090e046c0604007800e01340b1814f07fd001e195804d02c60dfc0d281f1000e08840418466802f0f241c0842b077e03dc0db801700d610da02ac3bf05ee03e200bc337033605aa007c00f009a0152007c01702c60174026832b02b6015c1e8800e8103078c11a405d802e02fc02e80bd008a003c040405d817e110c0b1805c81b306b41f94079810a017a02bc16300ad015600b816301b200640d48152802f01e405f844300aa058c026805d0032005a040c44302c6020423d805880f301540b1848680ab058c1cb807901b601540a8805c80f30e5c0868079094506460768190870b078c0d142db841e112212cc19d05b5037e1bc8085037500fe150809d04b1005e19581a9071e0eba001c0af0622059c0018017016200fc06f810f019900de1888167006d0d5e186820f06ad090610e824081a302640818345070a03420e4c3150391074e11881d30465100618c80d784da0cb41e483890132041406b425d877e10cc1d9825c860b0c5418242af85e60aba0e7c1e30465071e0e781c6803f007c231400b80860c4c0b2805f0016123a12bc30f03ca095a120c32104810e4e10680c9840e0732044c08901910c760f082348243008409042f386160cec211847e84c7078413142bf806a0e4201bc0af006d09be0428058845f0784106822e805b08c4016822e84c7021411a41c9865e12120cfc1c905e501560b48054810305a4131402f810200ba0afc31d033d026e14b826f01360962048c19b07260b6c048414984d6052202ac443017e01540af42638102100211bc263046e0afa1dac483076912fe183830088d308e4184446380920cc201fc15d025200fa120c2cd06c504ce120832902660c2208dc1c500e9039e0828468812704dc0738092805f046c01742bd81da0af207ac3270611031e07a80c684b706940268161000d032e12d80ca87db118c1f6415982b20fb224bc49707d90dee1bd83ec894312841f6430386060fb2062c0c507d90a8e15183ec86d7096c1b540c381860fb2167c2cf07d90b4616883ec858f0b1c1f6424184820fb2060c0c107d90c8619083ec864f0c9c1f6427f84fe0fb213ec27d07d90ca619483ec874f096c1d340c984b6032216ac25b05a9033612d80cc84c309841f642cd859a0fb211fc23f07d908e611c83ec85af096c16b41c584b6071213dc27b07d90a0e12d8282896b048c1c8444184ca10d20fdc1db084207ea127c09d049d0e7e1e483c107020eac220809d05320e7a123c3c7077e091c19640b1802e02c2255c319084d015e0af844300ad12161508426868b0f3c1d58099068910c6212835483f709dc1e38097053a04ec17a842680ef07ec03b43db808e07ca198c007066104960928391878e0f6a12cc39108620bdc12c419f866e067a18dc19b05b70cbc18a83bf07920f0422a842b079e0c141ae81b508de0b6c18d424787160f34123813a856f0494220424f85420e6c1eb83d307020adc127813a869309b4196434585421212158c2b105d50bce0df82f28667048c092840c851b0464173428589560ec205dc34507e50236146808c812702ec0494247848e11ba0bcc3e102f20f72126c09b0499093e17b824e838f0a140e3431b88de0fec0e781f509690afe04e82be85e70ac412942bf85420cca0f2c23b063507060e0804103cd03fe1a3834903c903a60068070802b010400a40cb81d20afc14780ff0195075e00b81d6807f00fc05b814283130f840c483dc84bf0bcc12f446384fa118a0c7c3e1031e0f72229c29708a502b618980ac87070f1c1c14149863a0522008c30d002102b60b380ac83b70f1c1e2404f8656013a006c1db0019118e11c8462897b0cb41e48389096f12dc1ef40a981520f8225bc277020e0352243c32b090d100600c805e87ff12dc0d2400f801e00120bbc177082e062c1ff417782ee1002027c04f03e100de0978037028512c61c084b0815b010c056409f82ce027a056c143015e02b21ccc399097710cc1e5445981561162009c013000912e6139832c801b00340e144a98866052a253c19d0336103204fc0430626050c254809e891b0a5c2134489846e098c253832c88630bd417984308727041c1c9440182ea1002126c4830499116e195804d004b016c02c802508b511c604d847082f705ec1f0446788ce054a0acc32902b10026004801a815b0c4c0a180ad03ad)) (q (ReplayFast.packedGroup 6 0xae010831302ce010c0eb81e900be0e4c222822d045209341698303063e00ac07e80fb01b60acc078418784120e2a0bec3f107d6061c0f983ef02fa0f8a0c3c3e307d605f41f781e1036201f411781c500dd05f618c826d018205b40c384b280c3073410e806103f905de166827f05d1020e04181ce82db09b414b81b680f7084c1964061841e0abc0304067859a0972010c3df07d60fa4010816d00ce09841f4802102da0fac115806780ce096c03d841280cf041c2578401079210ac0cc817680430fa403383eb02da00840f983ef00860c4c0be80cb004a10a40228095002606ce22982ed01ad0086189804303020d2c01083e504e60e941df83c108660d140ba82a907cd06be101829f036d05f60be81ae8043010c18980cb004a00842148045002506be14b831304e606cc02980d7035d06ce1778248835f0d2c0ba80ea82fb0a5c1398145095e0c6425583bf05ea12a20b6c3eb020201ec1f2410184e60f1c19683c901a30e0421c83e28043010c094815d0042032c01280450326018c04640bf82020fba046c0cb017606bc0d9808d02d9004e189801280fb0934164824080e3072c19c81e1048208c4146830c80cf0fac03380d100e20ff400883ef031a03941fa407180ce04041f580d1013209cc03e818d07de0a640c883c7037a094403883b1080e0e040be407d81a2019c20d841f07d60a6404c807d017d0346033818f07e102fe083827304960bbc05f407d820e09cc1424071820e02fa033c3eb07d2019c16d80d107bd019e1f58191037a0f1c03380c107dd019e0c8803d042201f40f9831d046200340e18223043a05e40338070835f02ec0d742bd82c204440ca8049087d05560b080de80f701341924061846201ec0304027843a0caa004c0270011012e025833082970bdc181822302210236046815480af052c1f4801700ae0faa0a5c3c702960cb215bc123033a0e0c123405787820f3c2378291058e0e6c02b831b07cd086e04283790465054e11d815304350ace06482bc823f047c17b81ba854b0f1c159842109710a1e06c82ff0375005e1f8828707c60c5400883ef083a0cb41f580e502f6005a144c0e507d5005e0c7801707cd0a1e1f8825b841e0ad2115c101083d07760078085003e005408841a381920b8c11582e4819300441f8825b052207fc197834d07a60f0c23980c9029709c41f5402f82960f8a00ec195003a068c0f1802e81930a940ee80c884b707cc0ee8207039a0a24143824183c2090c18f41ed838a06c60f0824303d906be06582b6820300441f840cd82ca037a00cc10105ae033400c8023836206bc01141f783e601be193824103990196193831e802b0de404281a903c608cc0fb825b08b601bc04281a90356068400a8065087a01d42438033038a030c002432b81960364186432785be09340e64325848607840f84323807a08440f44321807a07a215bc1b30615064601e821103cd05f60c7817d056e1052034c0690321064e0348192832b01a40ca401d80d20072031c06900c50196034806480c301a4030407180e20f72037c06f07b905f60be83dc85af0d6416b431f86c60fca186c36707e50c2e1b283f286070da41f9422384460fca17fc37307e50b4616883f285a70b4c1f941b183620fca0d7c1af07e5069e0d383f285f30d841f942c985920fca166c2cd07e506ce0d983f285ef0dc41f942e786420fca16fc34307e509361a083f284870c8c1f940cb864a0fca027c135009d016e12180ca8003000402d416384e6093207cc2f301f101660b1805885b709cc1ef40038502000a167c32f06b9015e1a3805681ff0c3c07f42b58626119208bc11b022d0abe18682da854f098420d426385f60e74064426180220fba110c2f908c9016e01c805a843b08741f940518656014411081f083970db41f9419f861e072c0cf421f84f608ec163826084270efc104c43302970f941e3814a81cb09b41e3839f0659015e072805683e70dbc1f941e1843e0fca0c0c20703d105c61e7845e821706041ee404f83f2013a03bc04302ca0eda035c44b0605004e00981ea80a709b4246401180a60dd410482af0021014e1318053042611d41ba8357067e083c0f9806b088a0bec08580430321014e1ba8475041e01dc0f0805305ce0b3c0b8426386ea11d4107831d00ed07ce1ba820f055d014e1ba81c504c6073421182b5061a07a40f980530639098e1ba81cb054e01da109c213054e0cec1584213839a0dd410982628577104c0b583fc80b7011402d41118222037a15cc31108ad090612083f280fb01f41ee403d807a0f72077c0ef07b9084610883dc80b3111402f8059003211ea03fc07f07b90ace23883e685630ddc1ab42ad82360c0a02ec315065e0b04167835d032e0172154c319063d0a36080844481c3078415840cd819a03820f2c28103c9028e0ba817f0829004e0518012822f045c1f04121851a0f8205ac0b507c103b60768120851f0dec1f0425d892e0f82046c0ed011908fe1f683e0843712041f0421588ba0f8208cc11907c1082e23083e08217042c1f0410982120f8200ec0ed0039039607283e0840b0ab41f040b981da02e2079c0f307c107d615d83e0832703b40c9419581da06520c2c2a907c103c607883e08147028c1f0411382260f8208ac11507c103be0c283e081ab127423940898112) (ReplayFast.packedGroup 6 0xd40c040e1853a09d425240db87de09d4006402d805a0f8c094804302ba116a005c23d0015035e0a9800a80d701ac005407780ee002a068c19f0015033607c800a8197087c00540c983ca002a063c2ad0015031615c800a8183038400540bf835a002a055c0ab001502de0ad800a816b10ec00540b38166002a058c23f001502be08b800a815b02d400540a5814a002a039c073001502a6179800a8007000c0054017802e071a053c257001500de01b800a814702c400540a18472002a04ec27b0015026e1d4800a813307040054091889e002a043c4770015020e0df800a81030534005407f8556002a038c0a10015019e05b800a80cb094c005405d84aa002a02bc23b001500fe08d800a807b0a04005403b815e002a019c311001500c6187800a803f007c10a402785fe0b7c013402d87e20f8c018803b005a00cc1f283df04f20fa41d283c9071212dc1f7402d801600b4097812d08ee001201dc3e3006200cc01e803b07ca0c541ef8279065a0f041e780e304b2106201dc00b00860c3c0c08033047209ec12b80b7014e00ec1c9810d058e031c0d140338016010c11c830f04fa11f40b380af006500f60058031062a0f8c1478175007a015c1ef8279065a0efc12c803e80af103c1fb84110122103201ec00b0166010c11c830f04fa11f40b38033806e11440a1403180160f8c187804302ca05340c0826f016e029c0b78141006200cc002402d801608e4187827b033e0c9c07a4021801608e418780ff01e9005e122800a8003003c0b0804d000205641d0401585820482009c2610815003618a807a80170054006800b00420fac18a8273002e004c19683bf078211541d583cf032206240de8179094a058c1fd8295053e00b40a78304802700f40108017001a0fac13980150026012e18a832d084a10ba009c02107d609cc18a8013065a0f241c482f107c5004e01083eb04e60c540058313008611240098175085212e40d783bf078210cc1e7820100960f9425381468097008418a83eb09720f041e78295077e1154005840f01460524162815e807b012c00bc017002b002c0bf800d00420fac139801508e60f2406883e4802b00f4005817f010a00341f5814502c203a41528409018a0de400a404b801a0fac14b82730095003600683eb00ae005c006803d87d600f402bc29704da012e2528020807b002c011c0e707e1003600683de802b06a400a8080801b001c00583ef022602fc011803d0626010c0548167092a015c0f4800d0416036c06480f3074e09fa01ec02107d60f8c15b83e48047008c1f4402d880a066c2034023817e00841f5800b01d20f9c007802306660f9425d8246804700f4005c02300160b6420e804a80470fc40118183002d008e1f18289001700b40058022805b0174010802d07d60b6c0e4405d805a0d2c0118313015a04ac0c9832280af010c0eb405381020cc2025c02103920faa016c02d002d01260938416807f12ec20a402d804600ae0c183f080470f8c01683eb013a008405f834b065e08dc1cd802b079a0f5c1f784550702122c01f837900460fdc08e816904fe065402e80df070a0ba201fc02107d608dc02b839b07ae0e0404e824f027e06f401a839303cd00b61f180bf07d6008412781bd032100ae13983b4802f008400b83e880470ca415e81a1032900860108243041e01c2010c3f1004600ac010802d07de047406f802102d200aa016c02107d601240b7826d007e03a2011c1e10042008c04382ff039e07840108023010e0bfc1f583ef04da0a5c121802d03a608cc0ff81df06aa0f541d182dd05820192024c3e7078e012201fc03f07c5012619a8052807b05fc1f1402b87e20f7c010803d00fe0fac033802b0096020c04c80cb02c2018c0948301009204441f74099880610440b280cd0222052c11182e10435020e04c8273010a0a8417f835303fe0784118404b813206ca015c067007a0084042807f0056026c041816102161024088811f0095026e06083ea805700f4010807f05fe07ec01580838216100a033c07f0106008201ec07f004200f403383f0807b0bfc1fb80cb01b20584042803c80cf01fc01083eb00ce026a062c40301ae102204dc09b010a0bfc0f08303046203940b0832b050e0c1c1268115021203dc16a80c481cb1044164839281af03dc0aa409b852e05fc04282ff0136100c0b080e9050e101408a8215066a11040628223060e0caa033c1a701b203ac1e3805300ce1042041c0d907c901fe1ef80830042021417f81e100fd0306139803e8107020c1f583190042030406b806700161022060c099013f05140c3848a811b0b9c12682d10615020e010817f01060f7a033c2ff00ce008a041c10107d501fe181823105820834103816b05a20732033c1e10105018e17f808502c203640dd80cb057a065407680bb026210fc0468027008a018a02fc043049a098a01ec287042a088c02484bf065500ae108807f007a05840c8823500f207440ec402187d60084015805f00c200441f780e5041e0abc1f18043013d018619c81cb06ae07d4102817b00c1017e00883ef031e063407283e2805700841f5802b02fa0f8c02f806700df001c209406784e200fa02fc02b07c60f1c1f8802107d6017c1f781f302261224033817703aa0614037405f84da0304029816d037a0bd40ff82bf03cd))) (q (q (ReplayFast.packedGroup 5 0x641ec40138002003c161826b019e0c5c0e280e7057603a42398417077e0cdc22a801906b5003e0098023001e007c20f400f8022033c1ca841302c2003a006c001000e033c0e2832f001a00540fd8105053a00841338019842e07ba00ac00d03b60064077400d800209ac00683e3012e0352007c379010a01340ee8052801b000413583e307de000423983bf08aa0cbc18b80f7001a055401f8379032e06ac0d4835d03c60052003c3e3000e003c00080e100e2071403a801f08260ff400083ad07920e040b4808700620214091842d027600d404a8491030207a40f5826f0106083c023819500ae024c002400f81ce0fc40008265038a003c013401980020cbc1df83c108aa0f3c1ec820105260a6c10c400f800200c4007832f075a0f241e08381079e04f40748332800f0f8c00c800107de00440e28071000e0dac1fe8027865e00c403a802707ed001e008803d000d009e2398123079212c41e0401987c6000404283ef06f20c5c0e2801906d601d403d4019800203dc01f81c5007a02bc055800f02d20b8c05183db0376037400c800500620a2c047402581a60f22010c00107ea062c201401d885200940228090800f05a41bc811d0182037c051801c80030084000820f000e02a401880a101ea0ad41908447026e01a2010c001003f083c1bb808502a20332003c00100ca00040c780610002055c0588007078e007c008806b07d201ec2018405095a0e6423c401f82f60002003c0e70003008400f8001005a001c1f4813900a20f1c1f7806b0979000600f8021000e0004013804f00e200b41f483ef07e20f1c1f383df04ee041c196812503720f040368170809f0b9c01880a1059a0274068803f018e0a8c19380ad01ae013c002402785ce00c4050813101760c2200fc021000e00040b080d9004e0bfc042808d0376020c0c8801f092a018a00fc161000e007a010c02d078e0004010809d00f90086035807a8003008400083f1005a001c09c808b00a3027405080d1000e0ca4018804d03e2021c0d281f9014e073405c80c3019500060108001062a014405983ee80a30ca4018809d007e031c0268051014a07c408c8447044e089417540b3800e01ac25e83e880e700c402180b30851000601080310001019605480310266028405a80ad0652001409a8072809f0ca401880a100ca013c041403d807a0fba03ec0a101a207cc03e81f681170fbc0fd83de80e300c4191402187e2008406d802c80d709d41f74021805a0f94018812300d60254245837d07160e340ff8433078211cc04c844904f200141e58071011600841fc406b813a0cbc0508031014e01ac1eb8381085a) (ReplayFast.packedGroup 4 0xad2001c0030017003401a800b07c6000413583170032127a005c00107c6003401a800b00220fbc00783ac803301541c8400b8002002c1d6800d07c600d4007c26507220c5c02a400b87c60f7c1f88001007a003401c8041001600d418b803104d20cb41c883c905ea0e0421a813f0522025402e400d8062006400d83f1000207fc007826b062e0cb41df83c107660f3c006400f8062003c00cc20f03d1003e1ef8019001e006c0378001038a099418b832d07820f3c21781b0801f0004007801987be00041f78031030200f400c809507c607a40f581ff0106027c134801f0826016408782cb0345007e0008317065a0f241e08381079e113200dc03103d100661f7803d0062060406480a701060bf200ac167017d004e0248412801f099418b832d077e10cc0a2802e801b097c1a8400380860f7c00083ef006e000c0b38451018900261f48007801e003406782ff010a001c0b2803300be010c03b80790302019c004801b005205040dd823303d60be404d400d801a00ac003400d8002003c24f83c1079e0f241c4826b065e0224006400f800e05941ef803b010100360bf8007800e07b400040078002001c135800d001e004c00a802508e50056000800f058609ac06781c5081600840b980a9080a0cdc00a83b9016e0ac200ac00108aa)) (q (ReplayFast.packedGroup 2 0x40c13580cf0062002c0218181009606d405e82210892026417d8005033a1294041801d01221034148805a801b00040038003001601cc0ba84a7002600040058003093e0efc18b818907820f3c22a826b059e12941fd8201002d001e0038003054e00040e281b1000209ac18b832d07820f3c00583fb03fe) (q (ReplayFast.packedGroup 1 0x16021801480070004018800b0086060400180cf000a0044157820f00fe02441dd828300b9001600081ed0006001c006822b0002127c1e4842b077a) (ReplayFast.packedGroup 0 0x24000800b000a000c13283170979)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471701 : (runProg 5 (evenMask 217) (s2471701,get4 s2471701 0) p2471701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h28 h44 h58 h64 h94 h100 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u36 := (R (R u3 Z3915 3) u100 100)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u43 := (R u60 (R u44 (R u36 Z2231 36) 44) 60)
  have u42 := (R u60 (R u44 (R u36 Z2237 36) 44) 60)
  have u48 := (R u60 (R u44 (R u36 Z2240 36) 44) 60)
  have u12 := (R u60 (R u44 (R u36 Z2243 36) 44) 60)
  have u76 := (R (R u3 Z3895 3) u12 12)
  have u106 := (R (R u3 Z3921 3) u42 42)
  have u107 := (R (R u3 Z3923 3) u43 43)
  have u112 := (R (R u3 Z3925 3) u48 48)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2471701 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2339,Z4015,(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z2686,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u71 Z1175 71),(R u121 Z2935 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u94 Z1538 94),Z3339,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u112 (R u107 Z2415 107) 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z894,Z2771,Z894,Z894⟩,⟨Z1231,(R u121 Z3036 121),Z1231,Z1231⟩,⟨Z1580,Z3666,Z1580,Z1580⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R u121 Z2529 121),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z952,Z2806,Z952,Z952⟩,⟨(R u94 Z1319 94),(R u121 Z3142 121),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u106 Z1758 106),Z3859,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨(R Z646 u69 69),Z2642,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1021,Z2895,Z1021,Z1021⟩,⟨(R u76 Z1426 76),Z3256,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 Z2051 112),(R u3 Z3901 3),(R u112 Z2051 112),(R u112 Z2051 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u112 Z2358 112),Z4030,(R u65 Z64 65)⟩,⟨(R u65 Z840 65),(R u101 Z2734 101),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1210,(R u121 (R Z2945 u105 105) 121),Z1210,Z1210⟩,⟨(R u94 Z1543 94),Z3515,(R u94 Z1543 94),(R u94 Z1543 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u112 Z2465 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z901,Z2783,Z901,Z901⟩,⟨(R u121 Z1265 121),(R u121 Z3040 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1584,Z3756,Z1584,Z1584⟩⟩,⟨⟨(R u76 Z525 76),(R Z2562 u58 58),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z966 u67 67),Z2834,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1364 u11 11) u28 28),(R u121 Z3150 121),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u101 Z1891 101),Z3864,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z652,(R u60 (R u36 Z2655 36) 60),Z652,Z652⟩,⟨Z1067,Z2910,Z1067,Z1067⟩,⟨(R u76 Z1437 76),Z3261,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R u106 (R Z2166 u105 105) 106) u108 108),(R u3 Z3909 3),(R (R u106 (R Z2166 u105 105) 106) u108 108),(R (R u106 (R Z2166 u105 105) 106) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u112 (R u106 Z2368 106) 112),Z4046,(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z2753,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1217,(R u121 Z2981 121),Z1217,Z1217⟩,⟨(R u94 Z1547 94),Z3568,(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u112 (R Z2484 u108 108) 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z906,Z2791,Z906,Z906⟩,⟨(R u121 Z1274 121),(R u57 Z3110 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1589,Z3783,Z1589,Z1589⟩⟩,⟨⟨(R u107 Z538 107),(R Z2567 u58 58),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z992 u19 19) u28 28),Z2843,(R (R Z992 u19 19) u28 28),(R (R Z992 u19 19) u28 28)⟩,⟨Z1381,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1381,Z1381⟩,⟨(R u101 Z1932 101),Z3875,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z700,(R u60 (R u36 Z2661 36) 60),Z700,Z700⟩,⟨(R u94 Z1120 94),(R u57 Z2922 57),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u94 Z1528 94),Z3299,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R u107 (R Z2219 u105 105) 107) u108 108),(R u3 Z3935 3),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R (R u107 (R Z2219 u105 105) 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R (R Z2404 u15 15) u39 39) u43 43) u48 48),Z4075,(R u76 Z184 76)⟩,⟨Z877,Z2766,Z877,Z877⟩,⟨Z1224,(R u60 (R u57 Z3003 57) 60),Z1224,Z1224⟩,⟨Z1554,Z3614,Z1554,Z1554⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R u121 Z2516 121),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z911,Z2797,Z911,Z911⟩,⟨Z1288,(R u121 Z3132 121),Z1288,Z1288⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3826,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z2592,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z999,Z2859,Z999,Z999⟩,⟨Z1391,Z3211,Z1391,Z1391⟩,⟨(R u101 Z1937 101),Z3880,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u76 Z790 76),(R u60 (R u36 Z2667 36) 60),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z1167 71),(R u121 Z2930 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u94 Z1534 94),(R u112 Z3310 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u101 Z2316 101),Z3983,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2349,Z4017,(R u65 Z22 65)⟩,⟨(R u112 (R u76 Z802 76) 112),(R (R Z2698 u100 100) u124 124),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1193,(R u121 Z2936 121),Z1193,Z1193⟩,⟨(R u94 Z1539 94),Z3341,(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u112 Z2418 112),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z895,Z2776,Z895,Z895⟩,⟨(R u57 Z1239 57),(R u121 (R u107 Z3037 107) 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1581,Z3668,Z1581,Z1581⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R u121 Z2532 121),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨Z958,Z2811,Z958,Z958⟩,⟨Z1338,(R u121 Z3143 121),Z1338,Z1338⟩,⟨(R (R Z1761 u97 97) u100 100),Z3860,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R Z647 u69 69),(R u60 Z2649 60),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1022,Z2907,Z1022,Z1022⟩,⟨(R u76 Z1428 76),Z3258,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u112 Z2057 112),(R u3 Z3903 3),(R u112 Z2057 112),(R u112 Z2057 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u106 Z2361 106),Z4032,(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R u101 Z2740 101),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1212,(R u121 Z2977 121),Z1212,Z1212⟩,⟨(R u94 Z1544 94),Z3563,(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u112 Z2475 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z903,Z2784,Z903,Z903⟩,⟨(R u121 Z1268 121),(R u121 (R u107 Z3041 107) 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1585,Z3776,Z1585,Z1585⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z2563 u58 58),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z968 u67 67),Z2836,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),Z3158,(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,⟨(R u101 Z1892 101),Z3868,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z653,(R u60 Z2656 60),Z653,Z653⟩,⟨(R Z1072 u69 69),Z2911,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1470 u30 30),Z3262,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u106 (R Z2167 u105 105) 106) u108 108),(R u3 Z3927 3),(R (R u106 (R Z2167 u105 105) 106) u108 108),(R (R u106 (R Z2167 u105 105) 106) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 Z2369 112),Z4048,(R u65 Z71 65)⟩,⟨Z859,Z2755,Z859,Z859⟩,⟨Z1221,(R u121 (R u106 Z2982 106) 121),Z1221,Z1221⟩,⟨(R u94 Z1550 94),Z3570,(R u94 Z1550 94),(R u94 Z1550 94)⟩⟩,⟨⟨(R Z436 u105 105),(R u112 (R Z2486 u108 108) 112),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z908,Z2792,Z908,Z908⟩,⟨(R u121 Z1276 121),(R u57 Z3111 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1592,Z3784,Z1592,Z1592⟩⟩,⟨⟨(R u76 Z573 76),Z2588,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z994 u4 4) u19 19) u28 28),Z2847,(R (R (R Z994 u4 4) u19 19) u28 28),(R (R (R Z994 u4 4) u19 19) u28 28)⟩,⟨Z1388,(R (R Z3183 u30 30) u58 58),Z1388,Z1388⟩,⟨(R u101 Z1933 101),Z3876,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u71 Z739 71),(R u60 Z2662 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1125,(R u57 Z2923 57),Z1125,Z1125⟩,⟨(R u94 Z1530 94),(R u112 Z3300 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R u107 (R Z2220 u105 105) 107) u108 108),(R u3 Z3937 3),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R (R u107 (R Z2220 u105 105) 107) u108 108)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R u112 (R u107 Z2409 107) 112),Z4077,(R (R Z190 u67 67) u100 100)⟩,⟨Z879,Z2767,Z879,Z879⟩,⟨Z1225,(R u57 Z3010 57),Z1225,Z1225⟩,⟨Z1557,Z3619,Z1557,Z1557⟩⟩,⟨⟨(R u106 Z476 106),(R u121 Z2519 121),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z944,Z2799,Z944,Z944⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z3136 121),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z1657,Z3829,Z1657,Z1657⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z2594,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1017,Z2863,Z1017,Z1017⟩,⟨Z1392,(R Z3232 u64 64),Z1392,Z1392⟩,⟨(R u101 Z1938 101),Z3881,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z2674,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u71 Z1169 71),(R u121 Z2931 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u94 Z1535 94),Z3324,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u101 Z2317 101),Z3994,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z2351 u42 42) u48 48),Z4018,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u112 (R u76 Z803 76) 112),(R u37 Z2703 37),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1195,(R u121 Z2938 121),Z1195,Z1195⟩,⟨(R u94 Z1540 94),Z3509,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨(R u71 Z365 71),(R u112 Z2463 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z897,Z2780,Z897,Z897⟩,⟨(R u57 Z1242 57),(R u121 Z3038 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1582,Z3746,Z1582,Z1582⟩⟩,⟨⟨(R u76 Z522 76),Z2541,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z961,(R (R Z2829 u23 23) u39 39),Z961,Z961⟩,⟨Z1341,(R u121 Z3144 121),Z1341,Z1341⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3861,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R Z649 u69 69),(R u60 Z2652 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1058,Z2908,Z1058,Z1058⟩,⟨(R u76 Z1432 76),Z3259,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R u106 (R Z2164 u105 105) 106) u108 108),(R u3 Z3905 3),(R (R u106 (R Z2164 u105 105) 106) u108 108),(R (R u106 (R Z2164 u105 105) 106) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u112 (R u106 Z2366 106) 112),Z4034,(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R u101 Z2742 101),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1213,(R u121 (R u106 Z2978 106) 121),Z1213,Z1213⟩,⟨(R u94 Z1545 94),Z3564,(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩,⟨⟨(R u71 Z369 71),(R u112 Z2477 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z904,Z2788,Z904,Z904⟩,⟨(R u121 Z1270 121),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1586,Z3778,Z1586,Z1586⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z2565 u58 58),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z969 u67 67),Z2837,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R Z1366 u11 11) u19 19) u28 28),(R (R Z3179 u58 58) u64 64),(R (R (R Z1366 u11 11) u19 19) u28 28),(R (R (R Z1366 u11 11) u19 19) u28 28)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3873,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z665,(R u60 Z2658 60),Z665,Z665⟩,⟨Z1076,(R u57 Z2919 57),Z1076,Z1076⟩,⟨Z1499,(R u112 Z3293 112),Z1499,Z1499⟩,⟨(R (R u107 (R Z2217 u105 105) 107) u108 108),(R u3 Z3929 3),(R (R u107 (R Z2217 u105 105) 107) u108 108),(R (R u107 (R Z2217 u105 105) 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R u106 Z2374 106),Z4050,(R u76 Z178 76)⟩,⟨Z864,Z2758,Z864,Z864⟩,⟨Z1222,(R u60 (R u57 Z3000 57) 60),Z1222,Z1222⟩,⟨(R u94 Z1551 94),Z3572,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨Z440,(R u112 (R Z2487 u108 108) 112),Z440,Z440⟩,⟨Z909,Z2793,Z909,Z909⟩,⟨(R u121 Z1277 121),(R u57 Z3112 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3816,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z2589,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z995 u4 4) u19 19) u28 28),(R Z2855 u103 103),(R (R (R Z995 u4 4) u19 19) u28 28),(R (R (R Z995 u4 4) u19 19) u28 28)⟩,⟨Z1389,(R (R (R Z3184 u30 30) u58 58) u64 64),Z1389,Z1389⟩,⟨(R u101 Z1934 101),Z3877,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u71 Z742 71),(R u60 (R u36 Z2664 36) 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z1161 71),(R u57 Z2925 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u94 Z1531 94),(R u112 Z3304 112),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u37 Z2278 37),Z3981,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R u112 Z2411 112),Z4154,(R Z298 u69 69)⟩,⟨Z882,Z2768,Z882,Z882⟩,⟨Z1226,(R u57 Z3012 57),Z1226,Z1226⟩,⟨Z1560,Z3620,Z1560,Z1560⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R u121 Z2523 121),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z945,Z2801,Z945,Z945⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z3137 121),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1712,Z3830,Z1712,Z1712⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z2616 u19 19),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1018,(R Z2880 u64 64),Z1018,Z1018⟩,⟨(R u76 Z1423 76),(R Z3233 u64 64),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u101 Z1939 101),(R u3 Z3897 3),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z2677,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u71 Z1172 71),(R u121 Z2932 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u94 Z1536 94),Z3333,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2325 u105 105),Z3997,(R Z2325 u105 105),(R Z2325 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u112 (R u106 Z2356 106) 112),Z4019,(R u65 Z63 65)⟩,⟨(R u112 Z804 112),(R u101 Z2729 101),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1200,(R u121 Z2941 121),Z1200,Z1200⟩,⟨(R u94 Z1541 94),Z3512,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u112 Z2464 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z899,Z2781,Z899,Z899⟩,⟨(R u57 Z1248 57),(R u121 (R u107 Z3039 107) 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1583,Z3752,Z1583,Z1583⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z2554,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z964 u67 67),Z2833,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R (R Z1362 u11 11) u19 19) u28 28),(R u121 Z3149 121),(R (R (R Z1362 u11 11) u19 19) u28 28),(R (R (R Z1362 u11 11) u19 19) u28 28)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3862,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R Z651 u69 69),Z2654,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1060,Z2909,Z1060,Z1060⟩,⟨(R u76 Z1434 76),Z3260,(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u3 Z3907 3),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R (R u106 (R Z2165 u105 105) 106) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u112 (R u106 Z2367 106) 112),Z4035,(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z2748,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1215,(R u121 (R u106 Z2980 106) 121),Z1215,Z1215⟩,⟨(R u94 Z1546 94),Z3566,(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨Z386,(R u112 (R Z2482 u108 108) 112),Z386,Z386⟩,⟨Z905,Z2790,Z905,Z905⟩,⟨(R u121 Z1271 121),(R u57 Z3106 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1588,Z3780,Z1588,Z1588⟩⟩,⟨⟨(R u107 Z535 107),(R Z2566 u58 58),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z970,Z2839,Z970,Z970⟩,⟨Z1378,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1378,Z1378⟩,⟨(R u37 Z1913 37),Z3874,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u94 Z697 94),Z2660,(R u94 Z697 94),(R u94 Z697 94)⟩,⟨Z1089,(R u57 Z2920 57),Z1089,Z1089⟩,⟨(R u94 Z1527 94),(R u112 Z3298 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u3 Z3931 3),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R u107 (R Z2218 u105 105) 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z2382,Z4063,(R u76 Z181 76)⟩,⟨Z875,Z2764,Z875,Z875⟩,⟨Z1223,(R u60 (R u57 Z3001 57) 60),Z1223,Z1223⟩,⟨Z1553,Z3589,Z1553,Z1553⟩⟩,⟨⟨(R u76 Z469 76),(R u57 Z2490 57),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z910,Z2796,Z910,Z910⟩,⟨(R u121 Z1279 121),(R u57 Z3118 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3820,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z2591,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z2858 u103 103),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1390,Z3205,Z1390,Z1390⟩,⟨(R u101 Z1936 101),Z3879,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u71 Z746 71),(R u60 Z2665 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),(R u57 Z2927 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u94 Z1533 94),(R u112 Z3306 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u101 Z2304 101),Z3982,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u112 (R u107 Z2414 107) 112),Z4163,(R u71 Z320 71)⟩,⟨Z892,Z2770,Z892,Z892⟩,⟨Z1228,(R u57 Z3014 57),Z1228,Z1228⟩,⟨Z1566,Z3663,Z1566,Z1566⟩⟩,⟨⟨(R u76 Z480 76),(R u121 Z2525 121),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z948,Z2805,Z948,Z948⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z3138 121),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u106 Z1755 106),Z3858,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z2618 u19 19) u35 35),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1020,(R Z2881 u64 64),Z1020,Z1020⟩,⟨Z1425,(R Z3234 u64 64),Z1425,Z1425⟩,⟨Z2011,(R u3 Z3899 3),Z2011,Z2011⟩⟩,⟨⟨(R u112 Z800 112),Z2680,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u71 Z1174 71),(R u121 Z2934 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u94 Z1537 94),Z3335,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2329,Z4001,Z2329,Z2329⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471701 ok2471701)
